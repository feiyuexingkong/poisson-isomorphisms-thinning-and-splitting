module

public import PairSelection
public import Purification

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace Boxes

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma int_bdd {g : X → ℝ} (mg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ 1) :
    Integrable g μ :=
  Integrable.of_bound mg.aestronglyMeasurable 1 (ae_of_all _ bg)

lemma jensen_two {g : X → ℝ} (mg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ 1) :
    (∫ x, g x ∂μ)^2 ≤ ∫ x, g x * g x ∂μ := by
  let a := ∫ x, g x ∂μ
  have ig := int_bdd (μ := μ) mg bg
  have i2 : Integrable (fun x => g x * g x) μ :=
    ig.mul_bdd mg.aestronglyMeasurable (ae_of_all _ bg)
  have i1 : Integrable (fun x => 2 * a * g x) μ := ig.const_mul _
  have comp : (∫ x, 2 * a * g x ∂μ) ≤ ∫ x, g x * g x + a^2 ∂μ := by
    apply integral_mono i1 (i2.add (integrable_const _))
    intro x
    change 2 * a * g x ≤ g x * g x + a^2
    nlinarith [sq_nonneg (g x-a)]
  rw [integral_const_mul,integral_add i2 (integrable_const _),integral_const] at comp
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at comp
  change 2 * a * a ≤ _ at comp
  change a^2 ≤ _
  linarith

def dup (E : Set (X × Y)) : Set (X × (Y × Y)) :=
  {z | (z.1,z.2.1) ∈ E ∧ (z.1,z.2.2) ∈ E}

lemma dup_meas {E : Set (X × Y)} (me : MeasurableSet E) : MeasurableSet (dup E) :=
  (me.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
    (me.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

omit [IsProbabilityMeasure μ] in
lemma flag_int (E : Set X) (me : MeasurableSet E) :
    ∫ x, flag E x ∂μ = μ.real E := integral_indicator_one me

lemma dup_bound {E : Set (X × Y)} (me : MeasurableSet E) :
    ((μ.prod ν).real E)^2 ≤ (μ.prod (ν.prod ν)).real (dup E) := by
  have de := dup_meas me
  have ei := int_bdd (μ := μ.prod ν) (flag_meas me) (flag_bound E)
  have di := int_bdd (μ := μ.prod (ν.prod ν)) (flag_meas de) (flag_bound _)
  rw [← flag_int E me, ← flag_int _ de,integral_prod _ ei,integral_prod _ di]
  let g (x : X) := ∫ y, flag E (x,y) ∂ν
  have mg : Measurable g :=
    (flag_meas me).stronglyMeasurable.integral_prod_right'.measurable
  have bg : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    calc
      _ ≤ ∫ y, ‖flag E (x,y)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Y, (1:ℝ) ∂ν := by
        have ib : Integrable (fun y => flag E (x,y)) ν :=
          int_bdd ((flag_meas me).comp measurable_prodMk_left) (fun _ => flag_bound _ _)
        exact integral_mono ib.norm (integrable_const _) (fun _ => flag_bound _ _)
      _ = 1 := by simp
  refine (jensen_two mg bg).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with x
  unfold g
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  by_cases a : (x,p.1) ∈ E <;> by_cases b : (x,p.2) ∈ E <;>
    simp [flag,dup,a,b]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma real_pre {f : X → Y} (mp : MeasurePreserving f μ ν)
    {E : Set Y} (me : MeasurableSet E) :
    μ.real (f ⁻¹' E) = ν.real E := by
  simp only [measureReal_def,mp.measure_preimage me.nullMeasurableSet]

end

variable {S : Type*} [MeasurableSpace S]
variable {μ : Measure S} [IsProbabilityMeasure μ]

abbrev Quad (S : Type*) := (S × S) × (S × S)

def regroup (p : Quad S) : Quad S :=
  ((p.1.1,p.2.1),(p.1.2,p.2.2))

def cross (p : Quad S) : Quad S :=
  ((p.1.1,p.2.2),(p.2.1,p.1.2))

lemma preserve_regroup (μ : Measure S) [IsProbabilityMeasure μ] :
    MeasurePreserving regroup ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) := by
  have a := measurePreserving_prodAssoc μ μ μ
  have b := measurePreserving_prodAssoc μ μ (μ.prod μ)
  have c := MeasurePreserving.id μ
  have d : MeasurePreserving (@Prod.swap S S) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have e := a.comp ((d.prod c).comp (a.symm _))
  exact (b.symm _).comp ((c.prod e).comp b)

lemma preserve_cross (μ : Measure S) [IsProbabilityMeasure μ] :
    MeasurePreserving cross ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) := by
  have d : MeasurePreserving (@Prod.swap S S) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have e := preserve_regroup μ
  exact e.comp (((MeasurePreserving.id (μ.prod μ)).prod d).comp e)

def rect (E : Set (S × S)) : Set (Quad S) :=
  {p | p.1 ∈ E ∧ p.2 ∈ E ∧ (cross p).1 ∈ E ∧ (cross p).2 ∈ E}

lemma rect_meas {E : Set (S × S)} (me : MeasurableSet E) : MeasurableSet (rect E) := by
  have mx : Measurable (@cross S) :=
    (measurable_fst.fst.prodMk measurable_snd.snd).prodMk
      (measurable_snd.fst.prodMk measurable_fst.snd)
  exact (me.preimage measurable_fst).inter ((me.preimage measurable_snd).inter
    ((me.preimage mx.fst).inter (me.preimage mx.snd)))

/-- Two applications of Jensen's inequality lower-bound the mass of full rectangles. -/
theorem rect_bound {E : Set (S × S)} (me : MeasurableSet E) :
    ((μ.prod μ).real E)^4 ≤ ((μ.prod μ).prod (μ.prod μ)).real (rect E) := by
  let F := Prod.swap ⁻¹' dup E
  have mf : MeasurableSet F := measurable_swap (dup_meas me)
  have mp : MeasurePreserving (@Prod.swap (S × S) S)
      ((μ.prod μ).prod μ) (μ.prod (μ.prod μ)) := Measure.measurePreserving_swap
  have lower : ((μ.prod μ).real E)^2 ≤ ((μ.prod μ).prod μ).real F := by
    unfold F
    rw [real_pre mp (dup_meas me)]
    exact dup_bound me
  have map : MeasurePreserving (Prod.swap ∘ regroup)
      ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) :=
    Measure.measurePreserving_swap.comp (preserve_regroup μ)
  have eq : rect E = (Prod.swap ∘ regroup) ⁻¹' (dup F) := by
    ext p
    simp only [rect,mem_ofPred_eq,mem_preimage,Function.comp_apply,regroup,cross,
      Prod.swap_prod_mk,dup,F]
    tauto
  rw [eq,real_pre map (dup_meas mf),show (4:ℕ) = 2*2 by rfl,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) lower 2).trans (dup_bound mf)

end Boxes
end EquivariantThinning
