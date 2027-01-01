module

public import PairBalance

@[expose] public section

/-!
# From invariant pair cuts to a prescribed singleton law

This file assumes the pair instance of the invariant marginal theorem.
The hypothesis is entirely explicit and quantified over measurable sets.
The conclusion represents a deterministic selector by the set of ordered
pairs on which it selects the first point. There is no external random seed.
-/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace EquivariantThinning

variable {S : Type*} [MeasurableSpace S]
variable {G : Set (S ≃ᵐ S)} {μ : Measure S} [IsProbabilityMeasure μ]

def flag (E : Set S) : S → ℝ := E.indicator (fun _ => (1 : ℝ))

def ValidWeight (G : Set (S ≃ᵐ S)) (h : S × S → ℝ) :=
  Measurable h ∧ (∀ p, 0 ≤ h p ∧ h p ≤ 1) ∧
    ∀ g ∈ G, ∀ x y, h (g x,g y) = h (x,y)

def Residual (D C : Set (S × S)) (h : S × S → ℝ) (p : S × S) :=
  mark C p - mark D p * h p

def PairCuts (μ : Measure S) (G : Set (S ≃ᵐ S)) : Prop :=
  ∀ D, MeasurableSet D → Stable G D →
  ∀ h, ValidWeight G h → ∃ C ⊆ D, MeasurableSet C ∧ Stable G C ∧
    ∀ E, MeasurableSet E →
      (∫ p, Residual D C h p * flag E p.1 ∂μ.prod μ) = 0 ∧
      (∫ p, Residual D C h p * flag E p.2 ∂μ.prod μ) = 0

def SingletonLaw (μ : Measure S) (C : Set (S × S)) (t : ℝ) : Prop :=
  ∀ E, MeasurableSet E →
    2 * (∫ p, mark C p * flag E p.1 ∂μ.prod μ) = t * μ.real E

lemma flag_meas {E : Set S} (e : MeasurableSet E) : Measurable (flag E) :=
  measurable_const.indicator e

omit [MeasurableSpace S] in
lemma flag_bound (E : Set S) (x : S) : ‖flag E x‖ ≤ 1 := by
  by_cases h : x ∈ E <;> simp [flag,h]

omit [IsProbabilityMeasure μ] in
lemma int_flag {E : Set S} {f : S × S → ℝ} (e : MeasurableSet E)
    (hi : Integrable f (μ.prod μ)) {π : S × S → S} (hπ : Measurable π) :
    Integrable (fun p => f p * flag E (π p)) (μ.prod μ) :=
  hi.mul_bdd (((flag_meas e).comp hπ).aestronglyMeasurable)
    (ae_of_all _ fun _ => flag_bound _ _)

lemma int_weighted {D : Set (S × S)} {h : S × S → ℝ}
    (md : MeasurableSet D) (hh : ValidWeight G h) :
    Integrable (fun p => mark D p * h p) (μ.prod μ) :=
  (mark_integrable md).mul_bdd hh.1.aestronglyMeasurable <| ae_of_all _ fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hh.2.1 p).1]
    exact (hh.2.1 p).2

lemma int_residual {D C : Set (S × S)} {h : S × S → ℝ}
    (md : MeasurableSet D) (mc : MeasurableSet C) (hh : ValidWeight G h) :
    Integrable (Residual D C h) (μ.prod μ) :=
  (mark_integrable mc).sub (int_weighted md hh)

lemma swap_null {f : S × S → ℝ} {E : Set S}
    (hz : ∫ p, f p * flag E p.2 ∂μ.prod μ = 0) :
    ∫ p, f p.swap * flag E p.1 ∂μ.prod μ = 0 := by
  exact (Measure.measurePreserving_swap.integral_comp
     MeasurableEquiv.prodComm.measurableEmbedding
     (fun p => f p * flag E p.2)).trans hz

def win (D C : Set (S × S)) := C ∪ Prod.swap ⁻¹' (D \ C)

lemma win_admissible {D C : Set (S × S)} (ad : Admissible G D)
    (sub : C ⊆ D) (mc : MeasurableSet C) (sc : Stable G C) : Admissible G (win D C) := by
  obtain ⟨md,sd,od⟩ := ad
  refine ⟨mc.union (measurable_swap (md.diff mc)), ?_, ?_⟩
  · intro g hg x y
    change ((g x,g y) ∈ C ∨ (g y,g x) ∈ D \ C) ↔ ((x,y) ∈ C ∨ (y,x) ∈ D \ C)
    simp only [Set.mem_sdiff, sd g hg, sc g hg]
  · intro x y hp hq
    rcases hp with hp|hp <;> rcases hq with hq|hq
    · exact od x y (sub hp) (sub hq)
    · exact hq.2 hp
    · exact hp.2 hq
    · exact od y x hp.1 hq.1

omit [MeasurableSpace S] in
lemma win_pointwise {D C : Set (S × S)} {h : S × S → ℝ} (od : OneWay D)
    (sub : C ⊆ D) (flip : ∀ x y, h (x,y) + h (y,x) = 1) (p : S × S) :
    mark (win D C) p - mark (covered D) p * h p =
      Residual D C h p - Residual D C h p.swap := by
  obtain ⟨x,y⟩ := p
  have fl := flip x y
  by_cases a : (x,y) ∈ D
  · have b := od x y a
    have d : (y,x) ∉ C := fun f => b (sub f)
    by_cases c : (x,y) ∈ C <;>
      simp [win,covered,Residual,mark,a,b,c,d]
  · have c : (x,y) ∉ C := fun f => a (sub f)
    by_cases b : (y,x) ∈ D
    · by_cases d : (y,x) ∈ C <;>
        simp [win,covered,Residual,mark,a,b,c,d] <;> linarith
    · have d : (y,x) ∉ C := fun f => b (sub f)
      simp [win,covered,Residual,mark,a,b,c,d]

/-- Purification on the oriented half gives a law on the full ordered space. -/
lemma win_integral {D C : Set (S × S)} {h : S × S → ℝ}
    (ad : Admissible G D) (sub : C ⊆ D) (mc : MeasurableSet C) (sc : Stable G C)
    (hh : ValidWeight G h) (flip : ∀ x y, h (x,y) + h (y,x) = 1)
    {E : Set S} (e : MeasurableSet E)
    (hz : (∫ p, Residual D C h p * flag E p.1 ∂μ.prod μ) = 0 ∧
      (∫ p, Residual D C h p * flag E p.2 ∂μ.prod μ) = 0) :
    (∫ p, mark (win D C) p * flag E p.1 ∂μ.prod μ) =
      ∫ p, mark (covered D) p * h p * flag E p.1 ∂μ.prod μ := by
  have hw := win_admissible ad sub mc sc
  have ir := int_residual (μ := μ) ad.1 mc hh
  have isw : Integrable (fun p => Residual D C h p.swap * flag E p.1) (μ.prod μ) :=
    (int_flag e ir measurable_snd).swap
  apply sub_eq_zero.mp
  rw [← integral_sub (int_flag e (mark_integrable hw.1) measurable_fst)
        (int_flag e (int_weighted (covered_meas ad.1) hh) measurable_fst)]
  calc
    _ = ∫ p, Residual D C h p * flag E p.1 -
              Residual D C h p.swap * flag E p.1 ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [← sub_mul, ← sub_mul, win_pointwise ad.2.2 sub flip]
    _ = 0 := by
      rw [integral_sub (int_flag e ir measurable_fst) isw, hz.1, swap_null hz.2, sub_zero]

def kernel (μ : Measure S) (N : Set (S × S)) (p : S × S) := weight μ N p.1 p.2

lemma kernel_valid {N : Set (S × S)} (hG : ∀ g ∈ G, MeasurePreserving g μ μ)
    (mn : MeasurableSet N) (sn : Stable G N) : ValidWeight G (kernel μ N) := by
  refine ⟨?_, fun p => weight_bounds mn _ _, ?_⟩
  · have hu := degree_measurable (μ := μ) mn
    exact ((measurable_const.add (hu.comp measurable_fst)).sub
      (hu.comp measurable_snd)).div_const 2
  · intro g hg x y
    simp only [kernel,weight,degree_stable hG sn g hg]

lemma kernel_integral {D : Set (S × S)} (hG : ∀ g ∈ G, MeasurePreserving g μ μ)
    (hD : Maximal μ G D) {E : Set S} (e : MeasurableSet E) :
    2 * (∫ p, mark (covered D) p * kernel μ (covered D)ᶜ p * flag E p.1 ∂μ.prod μ) =
      (1 - (μ.prod μ).real (covered D)ᶜ) * μ.real E := by
  have ma := covered_meas hD.1.1
  have sn := uncovered_stable hD.1.2.1
  have hw := kernel_valid hG ma.compl sn
  have ib := balance hG ma.compl sn (maximal_blocked hD)
  have em : (∫ x, flag E x ∂μ) = μ.real E := integral_indicator_one e
  rw [integral_prod _ (int_flag e (int_weighted ma hw) measurable_fst),
    ← em, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ib] with x hx
  change 2 * (∫ y, mark (covered D) (x,y) * weight μ (covered D)ᶜ x y * flag E x ∂μ) = _
  rw [← hx, integral_mul_const, ← mul_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : (x,y) ∈ covered D <;> simp [mark,h]

theorem winner_exists (hG : ∀ g ∈ G, MeasurePreserving g μ μ)
    (hc : PairCuts μ G) {D : Set (S × S)} (hD : Maximal μ G D) :
    ∃ W, Admissible G W ∧ SingletonLaw μ W (1 - (μ.prod μ).real (covered D)ᶜ) := by
  have hh := kernel_valid hG (covered_meas hD.1.1).compl (uncovered_stable hD.1.2.1)
  obtain ⟨C,sub,mc,sc,z⟩ := hc D hD.1.1 hD.1.2.1 _ hh
  refine ⟨win D C,win_admissible hD.1 sub mc sc,?_⟩
  intro E e
  rw [win_integral hD.1 sub mc sc hh (fun x y => weight_flip μ _ x y) e (z E e)]
  exact kernel_integral hG hD e

/-- A second cut thins a winner set to any smaller prescribed mass. -/
theorem scale_winner (hc : PairCuts μ G) {D : Set (S × S)}
    (hD : Admissible G D) {t a : ℝ} (law : SingletonLaw μ D a)
    (h0 : 0 ≤ t) (ht : t ≤ a) :
    ∃ C, Admissible G C ∧ SingletonLaw μ C t := by
  by_cases ha : a = 0
  · have ht0 : t = 0 := by linarith
    rw [ht0]
    refine ⟨∅,⟨MeasurableSet.empty,fun _ _ _ _ => Iff.rfl,fun _ _ hx => False.elim hx⟩,?_⟩
    intro E _
    simp [mark]
  have hp : 0 < a := lt_of_le_of_ne (h0.trans ht) (Ne.symm ha)
  let r := t/a
  have hr : ValidWeight G (fun _ => r) :=
    ⟨measurable_const,fun _ => ⟨div_nonneg h0 hp.le,(div_le_one hp).mpr ht⟩,
      fun _ _ _ _ => rfl⟩
  obtain ⟨C,sub,mc,sc,z⟩ := hc D hD.1 hD.2.1 _ hr
  refine ⟨C,⟨mc,sc,fun x y h k => hD.2.2 x y (sub h) (sub k)⟩,?_⟩
  intro E e
  have he := (z E e).1
  have eq : (∫ p, mark C p * flag E p.1 ∂μ.prod μ) =
            (∫ p, mark D p * r * flag E p.1 ∂μ.prod μ) := by
    apply sub_eq_zero.mp
    rw [← integral_sub (int_flag e (mark_integrable mc) measurable_fst)
       (int_flag e (int_weighted hD.1 hr) measurable_fst)]
    simpa only [Residual,sub_mul] using he
  rw [eq]
  calc
    _ = 2 * ((∫ p, mark D p * flag E p.1 ∂μ.prod μ) * r) := by
      rw [← integral_mul_const]
      congr 1
      apply integral_congr_ae
      filter_upwards with p
      ring
    _ = _ := by
      rw [← mul_assoc,law E e,mul_comm a, mul_assoc, show a * r = t from mul_div_cancel₀ _ ha]
      ring

/-- The pair selection lemma, conditional only on the stated pair-cut property. -/
theorem pair_selection (hG : ∀ g ∈ G, MeasurePreserving g μ μ) (hc : PairCuts μ G) :
    ∃ D, Maximal μ G D ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 - (μ.prod μ).real (covered D)ᶜ →
        ∃ C, Admissible G C ∧ SingletonLaw μ C t := by
  obtain ⟨D,hD⟩ := maximal_exists μ G
  obtain ⟨W,hw,hL⟩ := winner_exists hG hc hD
  exact ⟨D,hD,fun _ h0 ht => scale_winner hc hw hL h0 ht⟩

end EquivariantThinning
