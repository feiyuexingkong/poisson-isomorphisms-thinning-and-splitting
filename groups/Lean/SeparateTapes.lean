module

public import TokenLaw

@[expose] public section

/-!
# Independent tapes for exterior points and for their attached balls
-/

open MeasureTheory MeasurableSpace Set Filter Function
open UniversalPoisson.Codes FinitePoissonSplitting IIDCloud
open PoissonGroups PoissonGroups.Binary EquivariantThinning.Cube
open scoped ENNReal

noncomputable section
namespace Homogeneous
variable {E : Type*} [MeasurableSpace E]

lemma swap_middle {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (α : Measure A) (β : Measure B)
    (γ : Measure C) (δ : Measure D) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    [IsProbabilityMeasure γ] [IsProbabilityMeasure δ] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((α.prod β).prod (γ.prod δ)) ((α.prod γ).prod (β.prod δ)) := by
  have h := (MeasurePreserving.symm _ (measurePreserving_prodAssoc α γ β)).comp
    (((MeasurePreserving.id α).prod (Measure.measurePreserving_swap (μ := β) (ν := γ))).comp
      (measurePreserving_prodAssoc α β γ))
  exact (measurePreserving_prodAssoc (α.prod γ) β δ).comp
    ((h.prod (MeasurePreserving.id δ)).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc (α.prod β) γ δ)))

def coins (w : ℕ → ℝ) := fun i => (unpack (w i)).1
def insideTape (n : ℕ → ℕ) (w : ℕ → ℝ) :=
  fun i k => (unpack (w (n i))).2 (0,k)

lemma coins_meas : Measurable coins := (openSeeds_mp ℕ).measurable.fst

lemma inside_meas {X : Type*} [MeasurableSpace X] {n : X → ℕ → ℕ} {w : X → ℕ → ℝ}
    (mn : Measurable n) (mw : Measurable w) :
    Measurable (fun x => insideTape (n x) (w x)) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
  exact (measurable_pi_apply (0,k)).comp
    (unpack_mp.measurable.snd.comp (read_meas mw ((measurable_pi_apply i).comp mn)))

abbrev streams := Measure.infinitePi (fun _ : ℕ => seeds ℕ)

lemma distribute {n : ℕ → ℕ} (inj : Injective n) :
    MeasurePreserving (fun w => (coins w,insideTape n w)) (seeds ℕ)
      ((seeds ℕ).prod streams) := by
  let e (p : ℕ × ℕ) : Address ℕ := (n p.1,0,p.2)
  have he : Injective e := by
    intro i j h
    obtain ⟨u,v⟩ := Prod.ext_iff.mp h
    exact Prod.ext (inj u) (Prod.ext_iff.mp v).2
  have m : MeasurePreserving (MeasurableEquiv.curry ℕ ℕ ℝ).symm streams (seeds (ℕ × ℕ)) :=
    flatten ℕ ℕ
  exact ((MeasurePreserving.id (seeds ℕ)).prod
    ((MeasurePreserving.symm _ m).comp (seeds_projection he))).comp (openSeeds_mp ℕ)

variable {H T : Type*} [MeasurableSpace H] [MeasurableSpace T]
    {μ : Measure T} [IsProbabilityMeasure μ] {δ : Measure H} [IsProbabilityMeasure δ]
    {κ : Measure (Cloud E)} [IsProbabilityMeasure κ]
    {x : T → H} {c : T → ℕ → Cloud E} {w : T → ℕ → ℝ}
    {n : H → ℕ → ℕ}

omit [IsProbabilityMeasure μ] in
theorem distribute_family (mn : Measurable n)
    (h : MeasurePreserving (fun t => ((x t,c t),w t)) μ
      ((δ.prod (Series κ)).prod (seeds ℕ)))
    (inj : ∀ᵐ d ∂δ, Injective (n d)) :
    MeasurePreserving (fun t => ((x t,coins (w t)),(c t,insideTape (n (x t)) (w t)))) μ
      ((δ.prod (seeds ℕ)).prod ((Series κ).prod streams)) := by
  have m : MeasurePreserving
      (fun v : (H × (ℕ → Cloud E)) × (ℕ → ℝ) =>
        (v.1,coins v.2,insideTape (n v.1.1) v.2))
      ((δ.prod (Series κ)).prod (seeds ℕ))
      ((δ.prod (Series κ)).prod ((seeds ℕ).prod streams)) := by
    refine fiber_mp ((coins_meas.comp measurable_snd).prodMk
      (inside_meas (mn.comp measurable_fst.fst) measurable_snd)) ?_
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae inj] with d hd
    exact (distribute hd).map_eq
  exact (swap_middle _ _ _ _).comp (m.comp h)

end Homogeneous
