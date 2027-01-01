module

public import EventTransfer

@[expose] public section

/-!
# Nonasymptotic prediction lower bounds

The constant depends only on the rates and the volume of the base
subgroup. It is uniform in the competitor, predictor, site and level.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

open Marked

lemma Marked.risk_function {Ω S Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace Y] [MeasurableSpace Z] [Nonempty Y] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Cloud S} (T : Ω → Y)
    {g : Y → Z} (mg : Measurable g) :
    risk μ X (g ∘ T) ≤ risk μ X T := by
  apply risk_ge
  intro f mf
  apply (risk_le _ (mg.comp mf)).trans
  exact real_mono (ae_of_all _ fun _ h e => h (congrArg g e))

namespace Tower

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] (U : Tower G) (x : G) (k : ℕ)
    {A B : Config G → Config (G × ℝ)}
    {η : Measure G} {a b : ℝ} {μ : Measure (Config G)}

def singleRisk (μ : Measure (Config G)) (A : Config G → Config (G × ℝ)) :=
  risk μ (Config.cut (U.sizeBox x k)) (look (U.sizeBox x 0) A)

def jointRisk (μ : Measure (Config G)) (A B : Config G → Config (G × ℝ)) :=
  risk μ (Config.cut (U.sizeBox x k)) (fun X => (look (U.sizeBox x 0) A X,
    look (U.sizeBox x 0) B X))

lemma first_le_joint [IsProbabilityMeasure μ] :
    U.singleRisk x k μ A ≤ U.jointRisk x k μ A B := by
  have : Nonempty (Cloud (G × ℝ)) := ⟨∅⟩
  exact risk_function (fun X => (look (U.sizeBox x 0) A X,look (U.sizeBox x 0) B X))
    measurable_fst

lemma second_le_joint [IsProbabilityMeasure μ] :
    U.singleRisk x k μ B ≤ U.jointRisk x k μ A B := by
  have : Nonempty (Cloud (G × ℝ)) := ⟨∅⟩
  exact risk_function (fun X => (look (U.sizeBox x 0) A X,look (U.sizeBox x 0) B X))
    measurable_snd

variable [BorelSpace G] [T2Space G] [SecondCountableTopology G] [WeaklyLocallyCompactSpace G]
    [η.IsHaarMeasure]

lemma forced_lower (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hb : 0 < b)
    (hm : Config.Poisson η (a+b) μ) (q : Competitor η a b μ A B)
    (r : Occupancy.Tilt ((a+b) * η.real U.base.H) (b * η.real U.base.H)) :
    (r.d / r.t) * Real.exp (-b * η.real (U.box x k)) ≤ μ.real (U.forcedEvent x k B) := by
  have := hm.probability
  have := U.base.standard
  have := U.base.probability η
  have := U.base.diffuse η hnd
  have hp := add_pos ha hb
  let κ := process (U.base.normalized η) ((a+b) * η.real U.base.H)
  have : IsProbabilityMeasure κ := process_probability _ (mul_pos hp (U.base.volume_pos η)).le
  have z : κ.real {∅} = Real.exp (-((a+b)*η.real U.base.H)) :=
    blank_prob (MeasurePreserving.id κ)
  have e := U.vacant_prob x k q.mb q.second
  have ep : μ.real (U.vacant x k B) =
      Real.exp (-(b*η.real U.base.H) * Fintype.card (U.Sites x k)) := by
    rw [e,U.volume_sites]
    congr 1
    ring
  rw [← e]
  exact Occupancy.fixed_site r (U.row_mp x k η hnd hp hm) z (U.vacant_meas x k q.mb)
    ep (U.transfer x k hm q.mb q.symB)

theorem single_lower (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hb : 0 < b)
    (hm : Config.Poisson η (a+b) μ) (q : Competitor η a b μ A B)
    (r : Occupancy.Tilt ((a+b) * η.real U.base.H) (b * η.real U.base.H)) :
    (r.d / r.t) * Real.exp (-b * η.real (U.box x k)) ≤ U.singleRisk x k μ A := by
  have := hm.probability
  have : Nonempty (Cloud (G × ℝ)) := ⟨∅⟩
  apply (U.forced_lower x k hnd ha hb hm q r).trans
  apply risk_ge
  intro f mf
  exact real_mono (q.forced hnd ha (U.compact_box x k) (U.compact_box x 0)
    (U.base_sub x k) (U.positive_box η x k) mf)

end Tower
end PoissonGroups
