module

public import SiteEvents

@[expose] public section

/-!
# Transferring the joint event between base cosets

The marked color is absent on the entire parent. The unmarked
configuration is nonempty on a specified child. Only the probability
of their intersection is transferred.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

open Marked
namespace Tower

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Tower G) (x : G) (k : ℕ)
    {B : Config G → Config (G × ℝ)}

def vacant (B : Config G → Config (G × ℝ)) := blank (look (U.sizeBox x k) B)

def forcedEvent (B : Config G → Config (G × ℝ)) :=
  U.vacant x k B ∩ (Config.miss (U.box x 0))ᶜ

lemma vacant_iff (X : Config G) : X ∈ U.vacant x k B ↔
    B X ∈ Config.miss (band (U.box x k)) := cut_miss (bound_band (U.sizeBox x k)) (B X)

lemma translate_vacant (i : U.Sites x k) {X : Config G}
    (he : (B (Config.translate (U.base.rep i.val * x⁻¹) X)).pts =
      Prod.map ((U.base.rep i.val * x⁻¹) * ·) (id : ℝ → ℝ) '' (B X).pts) :
    Config.translate (U.base.rep i.val * x⁻¹) X ∈ U.vacant x k B ↔ X ∈ U.vacant x k B := by
  rw [U.vacant_iff,U.vacant_iff]
  simp only [Config.miss,mem_ofPred_eq,he,forall_mem_image,band,mem_prod,
    Prod.map_fst,Prod.map_snd,id_eq,U.translates_parent]

lemma translate_occupied (i : U.Sites x k) (X : Config G) :
    U.row x k (Config.translate (U.base.rep i.val * x⁻¹) X) i ≠ ∅ ↔
      X ∉ Config.miss (U.box x 0) := by
  rw [ne_eq,U.empty_site,Config.translate_eq]
  apply not_congr
  constructor
  · exact fun h y hy hxy => h _ ⟨y,hy,rfl⟩ ((U.translates_patch x k i y).mpr hxy)
  rintro h _ ⟨y,hy,rfl⟩ he
  exact h y hy ((U.translates_patch x k i y).mp he)

variable [MeasurableSpace G] [BorelSpace G] [T2Space G]
    {η : Measure G} [η.IsHaarMeasure] {a : ℝ} {μ : Measure (Config G)}

lemma vacant_meas (mb : Measurable B) : MeasurableSet (U.vacant x k B) := by
  have e : U.vacant x k B = B ⁻¹' Config.miss (band (U.box x k)) :=
    Set.ext fun X => U.vacant_iff x k X
  rw [e]
  exact mb (Config.miss_meas ((U.compact_box x k).measurableSet.prod measurableSet_Icc)
    (bound_band (U.sizeBox x k)))

omit [η.IsHaarMeasure] in
lemma vacant_prob (mb : Measurable B)
    (p : Config.Poisson (η.prod unitLaw) a (μ.map B)) :
    μ.real (U.vacant x k B) = Real.exp (-a * η.real (U.box x k)) := by
  have e : U.vacant x k B = B ⁻¹' Config.miss (band (U.box x k)) :=
    Set.ext fun X => U.vacant_iff x k X
  have md : MeasurableSet (band (U.box x k)) :=
    (U.compact_box x k).measurableSet.prod measurableSet_Icc
  have bd := bound_band (U.sizeBox x k)
  rw [measureReal_def,e,← Measure.map_apply mb (Config.miss_meas md bd),
    p.void _ md bd,ENNReal.toReal_ofReal (Real.exp_pos _).le,measureReal_def,volume_band]
  rfl

lemma transfer (hm : Config.Poisson η a μ) (mb : Measurable B) (s : Stationary μ B)
    (i : U.Sites x k) :
    μ.real (U.vacant x k B ∩ {X | U.row x k X i ≠ ∅}) = μ.real (U.forcedEvent x k B) := by
  let g := U.base.rep i.val * x⁻¹
  have mp : MeasurePreserving (Config.translate g) μ μ := by
    rw [Config.translate_eq]
    exact hm.mp (e := Homeomorph.mulLeft g) (measurePreserving_mul_left η g)
  have md : MeasurableSet {X | U.row x k X i ≠ ∅} := by
    have eq : {X | U.row x k X i ≠ ∅} = (Config.miss (U.patch x k i))ᶜ :=
      Set.ext fun X => not_congr (U.empty_site x k X i)
    rw [eq]
    have cp : IsCompact (U.patch x k i) := U.compact_box _ _
    exact (Config.miss_meas cp.measurableSet (bound cp)).compl
  rw [← mp.measureReal_preimage ((U.vacant_meas x k mb).inter md).nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [s g] with X hx
  exact (and_congr (U.translate_vacant x k i hx) (U.translate_occupied x k i X))

end Tower
end PoissonGroups
