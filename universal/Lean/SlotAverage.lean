module

public import InsertCells

@[expose] public section

/-!
# Exact averaging in a random selected ball

Tests need only be stable under all legal relocations of their own
selected point. They can involve every other point of the process.
-/
open MeasureTheory Set Function ProbabilityTheory Bornology Metric
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson
open Config Sites

variable {E : Type*} [MetricSpace E]

def Config.move (x : Config E) (z w : E) : Config E :=
  addPoint (cut {z}ᶜ x,w)

theorem Config.move_insert {x : Config E} {z : E} (hz : z ∉ x.pts) (w : E) :
    Config.move (addPoint (x,z)) z w = addPoint (x,w) := by
  apply Config.ext
  have e : (insert z x.pts) ∩ {z}ᶜ = x.pts := by
    ext y
    simp only [mem_inter_iff,mem_insert_iff,mem_compl_iff,mem_singleton_iff]
    grind
  exact congrArg (insert w) e

variable [MeasurableSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {η : Measure E} [SFinite η] [NullSingletonClass η]
    {r : ℝ≥0} {μ : Measure (Config E)}

theorem Poisson.average (P : Poisson η r μ) {U D : Set (Config E)}
    (mu : MeasurableSet U) (md : MeasurableSet D) {z c : Config E → E} (mz : Measurable z)
    (sel : ∀ x ∈ U, z x ∈ x.pts) (inside : ∀ x ∈ U, z x ∈ inner (c x))
    (isolated : ∀ x ∈ U, ∀ w ∈ inner (c x), w ∈ x.pts → w = z x)
    (stable : ∀ x ∈ U, ∀ w ∈ inner (c x),
      let y := Config.move x (z x) w
      y ∈ U ∧ z y = w ∧ c y = c x)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (law : ∀ x ∈ U, η (inner (c x) ∩ Config.move x (z x) ⁻¹' D) =
      η (inner (c x)) * p) :
    μ (U ∩ D) = μ U * p := by
  rw [P.selected_integral (mu.inter md) mz (fun x h => sel x h.1),
    P.selected_integral mu mz sel,mul_assoc]
  congr 1
  have eq (x : Config E) :
      η (inserted (U ∩ D) z x) = η (inserted U z x) * p := by
    let a := fun y => addPoint (x,y)
    have ma : Measurable a := add_meas.comp measurable_prodMk_left
    have e : inserted (U ∩ D) z x = inserted U z x ∩ a ⁻¹' D := by
      ext y
      simp only [inserted,mem_sdiff,mem_ofPred_eq,mem_inter_iff,mem_preimage,a]
      tauto
    rw [e]
    apply mass_in_cells (md.preimage ma) (c := c ∘ a)
    · rintro y ⟨⟨hu,he⟩,_⟩
      have hi := inside _ hu
      rw [he] at hi
      exact hi
    · rintro y ⟨⟨hu,he⟩,hn⟩ w hw
      have h := stable _ hu w hw
      dsimp only at h
      rw [he,Config.move_insert hn] at h
      have hw' : w ∉ x.pts := by
        intro hx
        have hh := isolated _ hu w hw (Or.inr hx)
        exact hn (hh.trans he ▸ hx)
      exact ⟨⟨⟨h.1,h.2.1⟩,hw'⟩,h.2.2⟩
    · rintro y ⟨⟨hu,he⟩,hn⟩
      have h := law _ hu
      rw [he,show Config.move (addPoint (x,y)) y = a from funext (Config.move_insert hn)] at h
      exact h
  simp_rw [eq]
  rw [lintegral_mul_const' _ _ hp]

end UniversalPoisson
