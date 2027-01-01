module

public import PairObserved

@[expose] public section

/-!
# Exact finite formula for the two-point profile

The lower bound uses the preimage of every label cut. The upper
bound checks all measurable events, including nonuniform subsets
of one component.
-/
open Set Filter MeasureTheory IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open TV Pair Flow

variable {I S : Type*} [Fintype I] [MeasurableSpace S] [StandardBorelSpace S]
variable {F : Family I S} {d : Decisions I} {M : Matrix I}
variable {t : ℝ} {f : LabelRule S 2}

omit [StandardBorelSpace S] in
lemma pair_eval (F : Family I S) (m : Measurable f) {B : Set (Cloud S)} (mb : MeasurableSet B) :
    mass F.law f B = ∑ i, ∑ j, F.w i * F.w j *
      ((F.comp i).prod (F.comp j)).real ((f ∘ Cube.duo) ⁻¹' B) := by
  have e : f = asRow (f ∘ Cube.duo) := by
    funext u
    change f u = f (MeasurableEquiv.finTwoArrow.symm (MeasurableEquiv.finTwoArrow u))
    rw [MeasurableEquiv.symm_apply_apply]
  have g : Measurable (f ∘ Cube.duo) := m.comp MeasurableEquiv.finTwoArrow.symm.measurable
  conv_lhs => rw [e,asRow_mass g mb,F.pair_real (mb.preimage g)]

omit [StandardBorelSpace S] in
lemma forced_lower (h : PairOutput F.G f)
    (good : ∀ x y, F.Allowed d (F.label x,F.label y) (F.read f x y))
    (B : Finset (Option I)) :
    forced (Label.squareWeights F.w) (F.Allowed d) B ≤ mass F.law f (F.observed B) := by
  rw [F.pair_eval h.1.meas (F.observed_meas B),forced,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · rename_i z
    have e : (f ∘ Cube.duo) ⁻¹' F.observed B =ᵐ[(F.comp i).prod (F.comp j)] univ := by
      filter_upwards [F.pair_support i j] with p hp
      have a := good p.1 p.2
      rw [hp.1,hp.2] at a
      exact ⟨fun _ => mem_univ _,fun _ => z _ a⟩
    rw [measureReal_congr e,show ((F.comp i).prod (F.comp j)).real univ = 1 by
      simp [Measure.real],mul_one]
    exact le_rfl
  · exact mul_nonneg (mul_pos (F.pos _) (F.pos _)).le measureReal_nonneg

lemma lower_bound (h : PairOutput F.G f) (lo : 0 ≤ t) (hi : t ≤ 1) :
    F.minimum t ≤ pairLoss F.law t f := by
  obtain ⟨d,hg,r⟩ := read_decisions h
  refine ((F.minimizing t).2 (show F.price t d ∈ F.costs t from ⟨d,hg,rfl⟩)).trans ?_
  refine worst_le fun B => ?_
  have a := (le_abs_self _).trans (pair_test (ν := F.law) h lo hi (F.observed_meas B))
  rw [F.observed_binary _ lo hi] at a
  exact (sub_le_sub (forced_lower h r B) le_rfl).trans a

lemma routed_upper (h : F.Routed d M) (g : F.Good d) (lo : 0 ≤ t) (hi : t ≤ 1) :
    pairLoss F.law t (Pair.select (F.winner (F.rate M))) ≤ tv (load M) (F.demand t) := by
  have a := h.rates g
  refine pairLoss_le a.output lo hi fun B m no => ?_
  let f : Option I → ℝ := fun z => z.elim 0 (fun i => (F.comp i).real (single ⁻¹' B))
  have l (z) : 0 ≤ f z := by cases z; exact le_rfl; exact measureReal_nonneg
  have u (z) : f z ≤ 1 := by cases z; exact zero_le_one; exact measureReal_le_one
  have e := test_abs f l u (h.load_total.trans (F.demand_total t).symm)
  rw [Fintype.sum_option,Fintype.sum_option] at e
  simp only [f,Option.elim_none,Option.elim_some,mul_zero,zero_add,demand] at e
  rw [a.mass m no,pointProb_one F.law m,F.law_real (m.preimage measurable_single),
    Finset.mul_sum]
  simpa only [h.amount_eq g,mul_assoc] using e

/-- Proposition 6.4, including both finite minimization and attainment. -/
theorem pair_flow (F : Family I S) (lo : 0 ≤ t) (hi : t ≤ 1) :
    IsLeast {x : ℝ | ∃ f, PairOutput F.G f ∧ pairLoss F.law t f = x} (F.minimum t) ∧
      pairBest F.law F.G t = F.minimum t := by
  obtain ⟨d,g,p⟩ := (F.minimizing t).1
  obtain ⟨M,h,q⟩ := F.optimal_matrix t d
  have a := (h.rates g).output
  have b := le_antisymm ((routed_upper h g lo hi).trans_eq (q.trans p)) (lower_bound a lo hi)
  refine ⟨⟨⟨_,a,b⟩,?_⟩,le_antisymm ((pairBest_le a).trans_eq b)
    (le_pairBest (fun _ h => lower_bound h lo hi))⟩
  rintro _ ⟨u,k,rfl⟩
  exact lower_bound k lo hi

def Cuts (F : Family I S) (t : ℝ) (d : Decisions I) :=
  ∀ B, forced (Label.squareWeights F.w) (F.Allowed d) B ≤ ∑ z ∈ B, F.demand t z

omit [StandardBorelSpace S] in
lemma cuts_iff (F : Family I S) (t : ℝ) (d : Decisions I) :
    F.Cuts t d ↔ ∃ M, F.Routed d M ∧ load M = F.demand t :=
  (exact_iff F.weights.product.nonneg (F.allowed_nonempty d)
    (F.supply_total.trans (F.demand_total t).symm)).symm

theorem profile_zero_iff (F : Family I S) (lo : 0 ≤ t) (hi : t ≤ 1) :
    pairBest F.law F.G t = 0 ↔ ∃ d, F.Good d ∧ F.Cuts t d := by
  constructor
  · intro h
    obtain ⟨d,g,e⟩ := (F.minimizing t).1
    rw [← (F.pair_flow lo hi).2,h] at e
    refine ⟨d,g,fun B => sub_nonpos.mp ?_⟩
    exact (le_worst (cut (Label.squareWeights F.w) (F.Allowed d) (F.demand t)) B).trans_eq e
  · rintro ⟨d,g,c⟩
    have h := (F.minimizing t).2 (show F.price t d ∈ F.costs t from ⟨d,g,rfl⟩)
    rw [(F.pair_flow lo hi).2] at *
    refine le_antisymm (h.trans (worst_le (fun B => sub_nonpos.mpr (c B)))) ?_
    rw [← (F.pair_flow lo hi).2]
    exact pairBest_nonneg

end Family
end Tori
end EquivariantThinning
