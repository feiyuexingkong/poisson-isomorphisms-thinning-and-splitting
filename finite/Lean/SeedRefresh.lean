module

public import SeedSelect
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-! # Periodic tests and a conditional integral identity for refreshed coordinates -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


lemma pull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (mp : MeasurePreserving f μ ν)
    {g : Y → ℝ} (mg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← integral_map mp.measurable.aemeasurable mg.aestronglyMeasurable,mp.map_eq]

def wrap (x : ℝ) := if Int.fract x = 0 then 1 else Int.fract x

lemma wrap_range (x : ℝ) : 0 < wrap x ∧ wrap x ≤ 1 := by
  unfold wrap
  split
  · simp
  · next h => exact ⟨lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h),(Int.fract_lt_one x).le⟩

def gate (l r : ℝ) (x : ℝ) := hit (Ioc l r) (wrap x)

lemma gate_meas (l r : ℝ) : Measurable (gate l r) :=
  (hit_meas measurableSet_Ioc).comp (Measurable.ite
    (measurableSet_eq_fun measurable_fract measurable_const) measurable_const measurable_fract)

lemma gate_mean {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hle : l ≤ r) (t : ℝ) :
    (∫ u, gate l r (t+u) ∂unitLaw) = r-l := by
  have per : Periodic (gate l r) 1 := fun x => by simp only [gate,wrap,Int.fract_add_one]
  have trans (f : ℝ → ℝ) : (∫ u, f u ∂unitLaw) = ∫ u in (0:ℝ)..1, f u := by
    rw [intervalIntegral.integral_of_le zero_le_one,unitLaw,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have e : (∫ u, gate l r (t+u) ∂unitLaw) = ∫ u, gate l r u ∂unitLaw := by
    rw [trans,trans,intervalIntegral.integral_comp_add_left,add_zero,per.intervalIntegral_add_eq t 0,
      zero_add]
  rw [e]
  have same : gate l r =ᵐ[unitLaw] hit (Ioc l r) := by
    filter_upwards [unit_seed] with x hx
    simp only [gate,wrap,Int.fract_eq_self.mpr ⟨hx.1.le,hx.2⟩,ite_eq_right hx.1.ne']
  rw [integral_congr_ae same]
  change (∫ u, (Ioc l r).indicator (1 : ℝ → ℝ) u ∂unitLaw) = r-l
  rw [integral_indicator_one measurableSet_Ioc,measureReal_def,unitLaw,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc hl hr),Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

variable {n : ℕ}

lemma tag_good (n : ℕ) : ∀ᵐ z ∂iid bank n, Injective (tags z) :=
  (mp_tuple (bank_eval (0,0,0)) n).quasiMeasurePreserving.ae (ae_injective unitLaw n)

theorem refresh {s : Tags n → Address n} (ms : Measurable s)
    {g h : Tuple Seed n → ℝ} (mg : Measurable g) (ig : Integrable g (iid bank n))
    (mean : ∀ z, Injective (tags z) →
      (∫ u, g (put z (s (tags z)) u) ∂unitLaw) = h z) :
    (∫ z, g z ∂iid bank n) = ∫ z, h z ∂iid bank n := by
  have mp := mp_refresh ms
  rw [← pull mp mg]
  refine (integral_prod _ (mp.integrable_comp_of_integrable ig)).trans ?_
  apply integral_congr_ae
  filter_upwards [tag_good n] with z hz
  have m : Measurable (put z (s (tags z))) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
    unfold put
    split
    · exact measurable_id
    · exact measurable_const
  exact (pull (mp_fresh (s (tags z))) (mg.comp m)).trans (mean z hz)

theorem fresh_factor {s : Tags n → Address n} (ms : Measurable s)
    {p f : Tuple Seed n → ℝ} {r : ℝ} (mp : Measurable p) (bp : ∀ z, ‖p z‖ ≤ 1)
    (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1)
    (mean : ∀ z, Injective (tags z) → (∫ u, p (put z (s (tags z)) u) ∂unitLaw) = r)
    (stable : ∀ z, Injective (tags z) → ∀ u, f (put z (s (tags z)) u) = f z) :
    (∫ z, p z * f z ∂iid bank n) = r * ∫ z, f z ∂iid bank n := by
  rw [← integral_const_mul]
  refine refresh ms (mp.mul mf) (integral_bdd_mul mp bp mf bf) ?_
  intro z hz
  simp only [stable z hz,integral_mul_const,mean z hz]

end Roles
end FinitePoissonSplitting
