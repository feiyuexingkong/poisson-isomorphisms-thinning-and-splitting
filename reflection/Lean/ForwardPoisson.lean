module

public import ForwardLocations
public import PalmStationary
public import PoissonPGFL

@[expose] public section

/-! # Generating functional on every bounded translated window -/

open MeasureTheory Function Set Filter
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Forward

open Hazard Palm Palm.Line


open Palm.Config Poisson

/-- A distributional specification using the probability generating
functional. The test interval in the original coordinates is (s,s+T]. -/
def HomogeneousPoisson (a : ℝ) (P : Measure Config) : Prop :=
  IsProbabilityMeasure P ∧
  ∀ (s T : ℝ), 0 ≤ T → ∀ g : ℝ → ℝ, Measurable g → (∀ y, g y ∈ Icc 0 1) →
    (∫ X, weight g (window 0 T (move s X)) ∂P) =
      Real.exp (-a * ∫ t in Icc 0 T, 1 - g t)

variable {a T : ℝ} {g : ℝ → ℝ}

lemma translate_weight (ha : 0 < a) (s T : ℝ) (mg : Measurable g) :
    (∫ X, weight g (window 0 T (move s X)) ∂stationaryRenewal (exponential a)) =
      ∫ p, weight g (window 0 T (observe p)) ∂renewal (exponential a) id := by
  let := exponential_probability ha
  have h : Measurable (fun x => weight g (window 0 T x)) := (weight_meas mg).comp (window_meas 0 T)
  have m := Config.stationary (exponential_positive ha) s
  have eq := integral_map (μ := stationaryRenewal (exponential a)) m.measurable.aemeasurable
    (f := fun x => weight g (window 0 T x)) h.stronglyMeasurable.aestronglyMeasurable
  rw [m.map_eq] at eq
  rw [← eq]
  exact integral_map (f := fun x => weight g (window 0 T x)) (μ := renewal (exponential a) id)
    observe_meas.aemeasurable h.stronglyMeasurable.aestronglyMeasurable

lemma to_arrivals (ha : 0 < a) (s : ℝ) (mg : Measurable g)
    (hg : ∀ y, g y ∈ Icc 0 1) (tail : ∀ y, T < y → g y = 1) :
    letI := exponential_probability ha
    (∫ X, weight g (window 0 T (move s X)) ∂stationaryRenewal (exponential a)) =
      ∫ x, pg g x ∂stream (exponential a) := by
  let := exponential_probability ha
  rw [translate_weight ha s T mg,← (future_law ha).map_eq,
    integral_map seq_meas.aemeasurable (pg_meas mg).stronglyMeasurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [renewal_valid (len := id) measurable_id (exponential_positive ha)] with p hp
  exact weight_eq hp hg tail _ (fun _ => mem_window)

theorem homogeneous (ha : 0 < a) :
    HomogeneousPoisson a (stationaryRenewal (exponential a)) := by
  let := exponential_probability ha
  refine ⟨Config.probability (exponential_positive ha) (exponential_data ha).finite_mean,?_⟩
  intro s T hT g mg hg
  let u (t : ℝ) := if t ≤ T then g t else 1
  have m : Measurable u := Measurable.ite measurableSet_Iic mg measurable_const
  have b (t : ℝ) : u t ∈ Icc 0 1 := by
    unfold u
    split
    · exact hg t
    · exact ⟨zero_le_one,le_rfl⟩
  have tail (y : ℝ) (h : T < y) : u y = 1 := ite_eq_right (not_le.mpr h)
  have e : (∫ t in Icc 0 T, 1-u t) = ∫ t in Icc 0 T, 1-g t := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp [u,ht.2]
  rw [← e,← pgfl ha hT m b tail,← to_arrivals ha s m b tail]
  apply integral_congr_ae
  filter_upwards with x
  apply Finset.prod_congr rfl
  intro y hy
  exact (ite_eq_left (mem_window.mp hy).2.2).symm

end RenewalSymmetry.Forward
