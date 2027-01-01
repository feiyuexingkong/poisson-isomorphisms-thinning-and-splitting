module

public import RainFamily

@[expose] public section

/-! # Joint record data determine the configuration and order the recovered counts -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config Forest

namespace CellsData


variable {T E I : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
    {η : Measure E} [SFinite η] [NullSingletonClass η] {A : T → Set E}
    (d : CellsData η A) {t : I → T} {l : I → ℕ}

variable {P : ℝ≥0 → Measure (Config E)} {r : ℝ≥0}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Config E} {Z : Ω → I → ℝ}
variable {d} [Countable I] {s : ℝ≥0} {Y : Ω → Config E}

theorem Realizes.tests (u : d.Realizes t (P r) μ X Z)
    (hp : ∀ r, 0 < r → Poisson η r (P r)) (h : d.Nested t l) (hr : 0 < r)
    {a : ℕ → I} {j : ℕ → ℕ} (p : d.Path t a j) :
    ∀ᵐ z ∂μ, ∀ᶠ k in atTop, testCount p r (Z z) k = count (A (t (a 0))) (X z) := by
  obtain ⟨Q,e,g⟩ := u.family hp h hr
  have m := family_calibrated hp p g hr
  rw [e] at m
  exact ae_of_ae_map (u.first.measurable.prodMk u.field_mp.measurable).aemeasurable m

theorem Realizes.counts_le (u : d.Realizes t (P r) μ X Z) (v : d.Realizes t (P s) μ Y Z)
    (hp : ∀ r, 0 < r → Poisson η r (P r)) (h : d.Hierarchy t l)
    (hr : 0 < r) (le : r ≤ s) :
    ∀ᵐ o ∂μ, ∀ i, count (A (t i)) (X o) ≤ count (A (t i)) (Y o) := by
  apply ae_all_iff.mpr
  intro i
  obtain ⟨a,j,hi,p⟩ := h.upper i
  subst i
  filter_upwards [u.tests hp h.nested hr p, v.tests hp h.nested (hr.trans_le le) p,
    u.field_mp.quasiMeasurePreserving.ae (d.cascade_seed (t := t) (a := a) (j := j))]
    with o hx hy hm
  obtain ⟨k,hk,lk⟩ := (hx.and hy).exists
  rw [← hk,← lk]
  exact hm _ (Nat.floor_mono (mul_le_mul_of_nonneg_right
    (show (r:ℝ) ≤ (s:ℝ) from le) measureReal_nonneg))

theorem Realizes.unique (u : d.Realizes t (P r) μ X Z) (v : d.Realizes t (P r) μ Y Z)
    (hp : ∀ r, 0 < r → Poisson η r (P r)) (h : d.Hierarchy t l)
    (hr : 0 < r) : X =ᵐ[μ] Y := by
  filter_upwards [u.fits,v.fits,u.counts_le v hp h hr le_rfl,v.counts_le u hp h hr le_rfl]
    with o hx hy hab hba
  refine Config.ext (Set.ext fun z => ?_)
  obtain ⟨i,hi,hm⟩ := h.cover z
  have e := hx i
  rw [le_antisymm (hab i) (hba i)] at e
  have cut_eq : cut (A (t i)) (X o) = cut (A (t i)) (Y o) := by
    simpa only [datum,ite_eq_left hi] using congrArg Prod.fst (e.symm.trans (hy i))
  have b := congrArg (fun w : Config E => z ∈ w.pts) cut_eq
  simpa only [cut,mem_inter_iff,hm,and_true] using Iff.of_eq b

end CellsData

end UniversalPoisson.Tree
