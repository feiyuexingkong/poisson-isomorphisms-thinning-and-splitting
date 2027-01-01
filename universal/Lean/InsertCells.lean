module

public import SelectPoint
public import SiteCore
public import UniformReal

@[expose] public section

/-!
# A constant relative mass on every open class

After deletion of a single selected point, the points that could be
inserted in its place form a disjoint union of open balls. No Borel
enumeration of the balls as a function of the configuration is needed.
-/
open MeasureTheory Set Function ProbabilityTheory Bornology Metric
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson
open Config Sites

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E] {η : Measure E}

theorem mass_in_cells {V B : Set E} (mb : MeasurableSet B) {c : E → E}
    (inside : ∀ z ∈ V, z ∈ inner (c z))
    (stable : ∀ z ∈ V, ∀ w ∈ inner (c z), w ∈ V ∧ c w = c z)
    {p : ℝ≥0∞} (law : ∀ z ∈ V, η (inner (c z) ∩ B) = η (inner (c z)) * p) :
    η (V ∩ B) = η V * p := by
  let J := c '' V
  have hc (j : J) (w : E) (hw : w ∈ inner j.val) : w ∈ V ∧ c w = j.val := by
    obtain ⟨z,hz,he⟩ := j.property
    rw [← he] at hw ⊢
    exact stable z hz w hw
  have hd : J.PairwiseDisjoint inner := by
    intro a ha b hb hn
    apply disjoint_left.mpr
    intro w hwa hwb
    exact hn ((hc ⟨a,ha⟩ w hwa).2.symm.trans (hc ⟨b,hb⟩ w hwb).2)
  have : Countable J :=
    (hd.countable_of_isOpen (fun _ _ => isOpen_ball)
      (fun a _ => ⟨a,mem_ball_self (by norm_num : (0:ℝ) < 1/4)⟩)).to_subtype
  have hv : V = ⋃ j : J, inner j.val := by
    ext z
    rw [mem_iUnion]
    exact ⟨fun hz => ⟨⟨c z,z,hz,rfl⟩,inside z hz⟩,by
      rintro ⟨j,hj⟩
      exact (hc j z hj).1⟩
  have h : Pairwise (Disjoint on (fun j : J => inner j.val)) := by
    intro a b hn
    exact hd a.property b.property (fun he => hn (Subtype.ext he))
  rw [hv,iUnion_inter,measure_iUnion (fun i j hne =>
    (h hne).mono inter_subset_left inter_subset_left)
    (fun _ => measurableSet_ball.inter mb),measure_iUnion h (fun _ => measurableSet_ball),
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro j
  obtain ⟨z,hz,he⟩ := j.property
  rw [← he,law z hz]

omit [MeasurableSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] in
theorem Config.countable_pts (x : Config E) : x.pts.Countable := by
  cases isEmpty_or_nonempty E with
  | inl he => exact Set.to_countable _
  | inr he =>
    let o := Classical.choice he
    have h : x.pts ⊆ ⋃ n : ℕ, x.pts ∩ shell o n :=
      fun z hz => mem_iUnion.mpr ⟨_,hz,rfl⟩
    exact (countable_iUnion fun n => (x.locallyFinite _ (shell_bound o n)).countable).mono h

variable [StandardBorelSpace E] [Nonempty E] [SFinite η] [NullSingletonClass η]
    {r : ℝ≥0} {μ : Measure (Config E)}

namespace Poisson

def inserted (U : Set (Config E)) (z : Config E → E) (x : Config E) : Set E :=
  {y | addPoint (x,y) ∈ U ∧ z (addPoint (x,y)) = y} \ x.pts

theorem selected_integral (P : Poisson η r μ) {U : Set (Config E)}
    (mu : MeasurableSet U) {z : Config E → E} (mz : Measurable z)
    (sel : ∀ x ∈ U, z x ∈ x.pts) :
    μ U = r * ∫⁻ x, η (inserted U z x) ∂μ := by
  have m : MeasurableSet {p : Config E × E | addPoint p ∈ U ∧ z (addPoint p) = p.2} :=
    (mu.preimage add_meas).inter (measurableSet_eq_fun (mz.comp add_meas) measurable_snd)
  rw [P.selected mu mz sel,Measure.prod_apply m]
  congr 1
  apply lintegral_congr
  intro x
  rw [inserted,measure_sdiff_null (x.countable_pts.measure_zero η)]
  rfl

end Poisson
end UniversalPoisson
