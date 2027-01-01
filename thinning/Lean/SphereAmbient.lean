module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Spherical level sets

A nonzero homogeneous quadratic form has a null zero set under Lebesgue
measure. Translate along a line on which its quadratic coefficient is
nonzero, apply Fubini, and use the finitely many zeros on each line.
The polar definition of surface measure then gives diffuse inner products.
-/
open MeasureTheory Set Filter Metric Module
open scoped ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace EquivariantThinning
namespace Sphere

lemma quadratic_finite (a b c : ℝ) (ha : a ≠ 0) :
    {x : ℝ | a*x^2 + b*x + c = 0}.Finite := by
  by_cases e : ∃ r : ℝ, a*r^2 + b*r + c = 0
  · obtain ⟨r,hr⟩ := e
    refine ((Set.finite_singleton (-b/a-r)).insert r).subset ?_
    intro x hx
    change a*x^2 + b*x + c = 0 at hx
    have h : (x-r) * (a*(x+r) + b) = 0 := by
      calc
        _ = (a*x^2 + b*x + c) - (a*r^2 + b*r + c) := by ring
        _ = 0 := by rw [hx,hr,sub_zero]
    rcases mul_eq_zero.mp h with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · apply Or.inr
      apply Set.mem_singleton_iff.mpr
      rw [eq_sub_iff_add_eq,eq_div_iff ha]
      linarith
  · have h : {x : ℝ | a*x^2 + b*x + c = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => e ⟨x,hx⟩
    rw [h]
    exact Set.finite_empty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev Unit (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
lemma norm_unit (x : Unit E) : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
lemma unit_ne (x : Unit E) : (x : E) ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_unit x).trans_ne one_ne_zero)

def form (x : E) (t : ℝ) (y : E) := ⟪x,y⟫ ^ 2 - t^2 * ⟪y,y⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma form_line (x y v : E) (t a : ℝ) :
    form x t (y + a • v) = form x t v * a^2 +
      (2 * ⟪x,y⟫ * ⟪x,v⟫ - t^2 * (⟪y,v⟫ + ⟪v,y⟫)) * a + form x t y := by
  simp only [form,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma form_scale (x v : E) (t a : ℝ) : form x t (a • v) = a^2 * form x t v := by
  simp only [form,real_inner_smul_left,real_inner_smul_right]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
lemma orthogonal_point (K : Submodule ℝ E) (hk : finrank ℝ K < finrank ℝ E) :
    ∃ v : E, v ∈ Kᗮ ∧ v ≠ 0 := by
  have h : 0 < finrank ℝ Kᗮ := by
    have e := K.finrank_add_finrank_orthogonal
    omega
  have ne : Nontrivial Kᗮ := finrank_pos_iff.mp h
  obtain ⟨v,hv⟩ := exists_ne (0 : Kᗮ)
  exact ⟨v,v.property,fun e => hv (Subtype.ext e)⟩

omit [MeasurableSpace E] [BorelSpace E] in
lemma form_nonzero (hd : 2 ≤ finrank ℝ E) (x : Unit E) (t : ℝ) :
    ∃ v : E, form (x:E) t v ≠ 0 := by
  by_cases z : t = 0
  · refine ⟨x,?_⟩
    simp [form,z]
  obtain ⟨v,hv,ne⟩ := orthogonal_point (ℝ ∙ (x : E))
    (by rw [finrank_span_singleton (unit_ne x)]; omega)
  have e : ⟪(x : E),v⟫ = 0 := hv _ (Submodule.mem_span_singleton_self _)
  exact ⟨v,by simp [form,e,z,ne]⟩

lemma null_lines {A : Set E} (hm : MeasurableSet A) (v : E)
    (lines : ∀ y : E, {s : ℝ | y + s • v ∈ A}.Finite) :
    volume A = 0 := by
  have m : Measurable (fun p : E × ℝ => p.1 + p.2 • v) :=
    (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have a : ∀ᵐ p ∂(volume : Measure E).prod (volume : Measure ℝ),
      p.1 + p.2 • v ∉ A := by
    apply (Measure.ae_prod_iff_ae_ae (hm.preimage m).compl).mpr
    filter_upwards with y
    simpa only [ae_iff,not_not,mem_preimage] using (lines y).measure_zero volume
  have sw : MeasurePreserving Prod.swap ((volume : Measure ℝ).prod (volume : Measure E))
      ((volume : Measure E).prod (volume : Measure ℝ)) := Measure.measurePreserving_swap
  obtain ⟨s,hs⟩ := (Measure.ae_ae_of_ae_prod (sw.quasiMeasurePreserving.ae a)).exists
  rw [← measure_preimage_add_right volume (s • v) A]
  change volume {x : E | x + s • v ∈ A} = 0
  simpa only [ae_iff,Prod.swap_prod_mk,not_not] using hs

lemma form_null (hd : 2 ≤ finrank ℝ E) (x : Unit E) (t : ℝ) :
    volume {y : E | form (x : E) t y = 0} = 0 := by
  obtain ⟨v,hv⟩ := form_nonzero hd x t
  have c : Continuous (form (x : E) t) :=
    ((continuous_const.inner continuous_id).pow 2).sub
      (continuous_const.mul (continuous_id.inner continuous_id))
  apply null_lines (measurableSet_eq_fun c.measurable measurable_const) v
  intro y
  simp only [mem_ofPred_eq,form_line]
  exact quadratic_finite _ _ _ hv

/-- Normalized surface measure from the polar decomposition of Euclidean volume. -/
def surface (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (Unit E) :=
  let m := (volume : Measure E).toSphere
  (m univ)⁻¹ • m

instance surface_probability [Nontrivial E] : IsProbabilityMeasure (surface E) where
  measure_univ := by
    let m := (volume : Measure E).toSphere
    have ne : m univ ≠ 0 := fun e =>
      (Measure.toSphere_ne_zero (volume : Measure E)) (Measure.measure_univ_eq_zero.mp e)
    change ((m univ)⁻¹ • m) univ = 1
    rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel ne (measure_ne_top _ _)]

/-- Each level of the inner product lies over a null quadratic cone. -/
lemma level_null (hd : 2 ≤ finrank ℝ E) (x : Unit E) (t : ℝ) :
    surface E {y : Unit E | ⟪(x:E),(y:E)⟫ = t} = 0 := by
  let A := {y : Unit E | ⟪(x:E),(y:E)⟫ = t}
  have c : Continuous (fun y : Unit E => ⟪(x:E),(y:E)⟫) :=
    continuous_const.inner continuous_subtypeVal
  have m : MeasurableSet A := measurableSet_eq_fun c.measurable measurable_const
  have sub : Ioo (0 : ℝ) 1 • (Subtype.val '' A) ⊆ {y | form (x:E) t y = 0} := by
    intro z hz
    obtain ⟨s,_,_,⟨y,hy,rfl⟩,rfl⟩ := Set.mem_smul.mp hz
    change form (x:E) t (s • (y:E)) = 0
    change ⟪(x:E),(y:E)⟫ = t at hy
    rw [form_scale,form,hy,real_inner_self_eq_norm_sq,norm_unit]
    ring
  have h := measure_mono_null sub (form_null hd x t)
  change (((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere) A = 0
  rw [smul_apply,smul_eq_mul,Measure.toSphere_apply' _ m,h,mul_zero,mul_zero]

lemma surface_diffuse (hd : 2 ≤ finrank ℝ E) : NullSingletonClass (surface E) where
  measure_singleton x := measure_mono_null (Set.singleton_subset_iff.mpr
    (show x ∈ {y : Unit E | ⟪(x:E),(y:E)⟫ = ⟪(x:E),(x:E)⟫} from rfl))
    (level_null hd x _)

end Sphere
end EquivariantThinning
