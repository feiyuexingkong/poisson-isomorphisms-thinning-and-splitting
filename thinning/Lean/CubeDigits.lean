module

public import CubeMarginals

@[expose] public section

/-!
# Simultaneously fair binary digits from invariant cuts

At every vertex of a countable binary tree, cut the parent cell in two.
A single conull set per coordinate works for all finite strings.
-/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace Cube

variable {Ω : Type*}

def prob (l : List Bool) : ℝ := ((2:ℝ)⁻¹)^l.length

lemma prob_cons (b : Bool) (l : List Bool) : prob (b :: l) = prob l / 2 := by
  simp only [prob,List.length_cons,pow_succ,div_eq_mul_inv]

def cells (s : Set Ω → ℝ → Set Ω) : List Bool → Set Ω
  | [] => univ
  | true :: l => s (cells s l) (prob l)
  | false :: l => cells s l \ s (cells s l) (prob l)

def BalancedTree {I S : Type*} [Fintype I] [MeasurableSpace S]
    (μ : I → Measure S) (G : Set (S ≃ᵐ S)) (C : List Bool → Set (I → S)) :=
  C [] = univ ∧ ∀ l, MeasurableSet (C l) ∧ Stable G (C l) ∧ Flat μ (C l) (prob l) ∧
    C (true :: l) ⊆ C l ∧ C (false :: l) = C l \ C (true :: l)

section
variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable {μ : I → Measure S} [∀ i, IsProbabilityMeasure (μ i)]
variable {G : Set (S ≃ᵐ S)}

theorem exists_tree (hc : Cuts μ G) : ∃ C, BalancedTree μ G C := by
  classical
  have ex (B : Set (I → S)) (a : ℝ) :
      ∃ D, (MeasurableSet B ∧ Stable G B ∧ Flat μ B a) →
        D ⊆ B ∧ MeasurableSet D ∧ Stable G D ∧ Flat μ D (a/2) := by
    by_cases h : MeasurableSet B ∧ Stable G B ∧ Flat μ B a
    · obtain ⟨D,d⟩ := split_flat hc h.1 h.2.1 h.2.2
      exact ⟨D,fun _ => d⟩
    · exact ⟨∅,fun hh => (h hh).elim⟩
  choose s hs using ex
  let C := cells s
  have ok (l : List Bool) : MeasurableSet (C l) ∧ Stable G (C l) ∧ Flat μ (C l) (prob l) := by
    induction l with
    | nil =>
      refine ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl,?_⟩
      simpa [C,cells,prob] using (flat_univ (μ := μ))
    | cons b l ih =>
      obtain ⟨sub,m,s',f⟩ := hs _ _ ih
      rw [prob_cons]
      cases b
      · refine ⟨ih.1.diff m,?_,?_⟩
        · intro g hg x
          exact and_congr (ih.2.1 g hg x) (not_congr (s' g hg x))
        · have fd := flat_diff ih.1 m sub ih.2.2 f
          rw [show prob l - prob l / 2 = prob l / 2 by ring] at fd
          exact fd
      · exact ⟨m,s',f⟩
  refine ⟨C,rfl,fun l => ?_⟩
  exact ⟨(ok l).1,(ok l).2.1,(ok l).2.2,(hs _ _ (ok l)).1,rfl⟩

end

/-- Digits are stored in reverse order, so that extension is List.cons. -/
def history (u : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => u n :: history u n

lemma history_length (u : ℕ → Bool) (n : ℕ) : (history u n).length = n := by
  induction n <;> simp_all [history]

def lit (C : List Bool → Set Ω) (n : ℕ) :=
  {x | ∃ l : List Bool, l.length = n ∧ x ∈ C (true :: l)}

open scoped Classical in
def digits (C : List Bool → Set Ω) (x : Ω) (n : ℕ) : Bool := decide (x ∈ lit C n)

lemma digit_true {C : List Bool → Set Ω} {x : Ω} {n : ℕ} :
    digits C x n = true ↔ x ∈ lit C n := by simp [digits]


section
variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable {μ : I → Measure S} {G : Set (S ≃ᵐ S)}
variable {C : List Bool → Set (I → S)}

lemma lit_meas (h : BalancedTree μ G C) (n : ℕ) : MeasurableSet (lit C n) := by
  have eq : lit C n = ⋃ l : List Bool, ⋃ _ : l.length = n, C (true :: l) := by
    ext x
    simp [lit]
  rw [eq]
  exact MeasurableSet.iUnion (fun l => MeasurableSet.iUnion (fun _ => (h.2 _).1))

lemma digits_meas (h : BalancedTree μ G C) : Measurable (digits C) := by
  apply Measurable.of_eval
  intro n
  apply measurable_to_bool
  have e : (fun x => digits C x n) ⁻¹' {true} = lit C n := by
    ext x
    exact digit_true
  rw [e]
  exact lit_meas h n

lemma digits_move (h : BalancedTree μ G C) (g : S ≃ᵐ S) (hg : g ∈ G) (x : I → S) :
    digits C (move g x) = digits C x := by
  funext n
  have iff' : move g x ∈ lit C n ↔ x ∈ lit C n := by
    simp only [lit,mem_ofPred_eq,fun l => (h.2 l).2.1 g hg x]
  exact Bool.eq_iff_iff.mpr (digit_true.trans (iff'.trans digit_true.symm))

lemma history_cell (h : BalancedTree μ G C) (x : I → S) (n : ℕ) :
    ∀ l : List Bool, l.length = n → (history (digits C x) n = l ↔ x ∈ C l) := by
  induction n with
  | zero =>
    intro l hl
    have := List.eq_nil_of_length_eq_zero hl
    subst l
    simp [history,h.1]
  | succ n ih =>
    rintro (_|⟨b,l⟩) hl
    · simp at hl
    have hl' : l.length = n := Nat.succ.inj hl
    have sub := (h.2 l).2.2.2.1
    have comp := (h.2 l).2.2.2.2
    have tt (hx : x ∈ C l) : digits C x n = true ↔ x ∈ C (true :: l) := by
      rw [digit_true]
      constructor
      · rintro ⟨k,hk,xk⟩
        have ek := (ih k hk).mpr ((h.2 k).2.2.2.1 xk)
        rwa [← (ih l hl').mpr hx,ek]
      · exact fun xh => ⟨l,hl',xh⟩
    simp only [history,List.cons.injEq,ih l hl']
    cases b
    · rw [comp,Set.mem_sdiff]
      by_cases hx : x ∈ C l
      · simp [hx,← tt hx]
      · simp [hx]
    · by_cases hx : x ∈ C l
      · simp [tt hx,hx]
      · simp [hx,mt (@sub x) hx]

end


variable {I S : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace S]
variable {μ : I → Measure S} [∀ i, IsProbabilityMeasure (μ i)]
variable {G : Set (S ≃ᵐ S)}

/-- Every finite cylinder has the fair mass after resampling any single coordinate. -/
def Fair (μ : I → Measure S) (G : Set (S ≃ᵐ S)) (u : (I → S) → ℕ → Bool) :=
  Measurable u ∧ (∀ g ∈ G, ∀ x, u (move g x) = u x) ∧
    ∀ i, ∀ᵐ x ∂Measure.pi μ, ∀ l : List Bool,
      (Measure.pi μ).real {y | history (u (firstFresh i (x,y))) l.length = l} = prob l

theorem fair_of_cuts (hc : Cuts μ G) : ∃ u, Fair μ G u := by
  obtain ⟨C,h⟩ := exists_tree hc
  refine ⟨digits C,digits_meas h,digits_move h,?_⟩
  intro i
  apply ae_all_iff.mpr
  intro l
  have e : ∀ x, history (digits C x) l.length = l ↔ x ∈ C l :=
    fun x => history_cell h x _ l rfl
  simp only [e]
  have m := (h.2 l).1
  filter_upwards [avg_flat i m (h.2 l).2.2.1] with x hx
  exact (avg_real i m x).symm.trans hx

lemma fair_fiber {u : (I → S) → ℕ → Bool} {i : I} {x : I → S}
    (hx : ∀ l : List Bool,
      (Measure.pi μ).real {y | history (u (firstFresh i (x,y))) l.length = l} = prob l)
    (v : ℕ → Bool) :
    ∀ᵐ y ∂Measure.pi μ, u (firstFresh i (x,y)) ≠ v := by
  let A := {y | u (firstFresh i (x,y)) = v}
  have bound (n : ℕ) : (Measure.pi μ).real A ≤ ((2:ℝ)⁻¹)^n := by
    have h := hx (history v n)
    rw [prob,history_length] at h
    rw [← h]
    exact measureReal_mono (fun y hy => congrArg (fun b => history b n)
      (show u (firstFresh i (x,y)) = v from hy))
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
  have zero := le_antisymm (ge_of_tendsto lim (Eventually.of_forall bound)) measureReal_nonneg
  simpa [ae_iff,A] using (measureReal_eq_zero_iff (measure_ne_top _ A)).mp zero

theorem code_of_fair {u : (I → S) → ℕ → Bool} (h : Fair μ G u) :
    ∃ z, Measurable z ∧ Invariant G z ∧ DiffuseCode μ z := by
  let e := embeddingReal (ℕ → Bool)
  refine ⟨e ∘ u,(measurable_embeddingReal _).comp h.1,?_,?_⟩
  · intro g hg x
    simp [Function.comp,h.2.1 g hg x]
  intro i
  filter_upwards [h.2.2 i] with x hx
  intro t
  by_cases hit : ∃ v, e v = t
  · obtain ⟨v,rfl⟩ := hit
    filter_upwards [fair_fiber hx v] with y hy
    exact fun he => hy ((measurableEmbedding_embeddingReal _).injective he)
  · exact ae_of_all _ (fun y he => hit ⟨_,he⟩)

theorem cuts_iff_code [Nonempty I] (hG : ∀ g ∈ G, ∀ i, MeasurePreserving g (μ i) (μ i)) :
    Cuts μ G ↔ ∃ z, Measurable z ∧ Invariant G z ∧ DiffuseCode μ z := by
  constructor
  · intro hc
    obtain ⟨u,hu⟩ := fair_of_cuts hc
    exact code_of_fair hu
  · rintro ⟨z,mz,sz,dz⟩
    exact cuts_of_code hG mz dz sz

theorem cuts_iff_fair [Nonempty I] (hG : ∀ g ∈ G, ∀ i, MeasurePreserving g (μ i) (μ i)) :
    Cuts μ G ↔ ∃ u, Fair μ G u := by
  refine ⟨fair_of_cuts,?_⟩
  rintro ⟨u,hu⟩
  exact (cuts_iff_code hG).mpr (code_of_fair hu)

end Cube
end EquivariantThinning
