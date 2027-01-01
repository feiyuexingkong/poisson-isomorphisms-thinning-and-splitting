module

public import WholeList
public import FiniteTapeTest

@[expose] public section

/-!
# Testing all marks through the global sequence of addresses
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

namespace Layout
variable (p : Layout F r) {X Y : Config E} {q y : E}
variable [BorelSpace E] [ProperSpace E] {A B : Config E} {z : E} {V : Set (Cloud E)}

open UniversalPoisson.Codes (unitLaw)
open PoissonGroups.Binary (seeds unpack unpack_mp tape tape_meas decorate decorate_mp)
open PoissonGroups (avoid avoid_meas process_avoid)


lemma accepts_random (hx : X ∈ p.plentiful) (w : ℕ × ℕ → ℝ) (B : Set (E × ℝ)) :
    p.randomScore (X,w) ∈ p.accepts B ↔
      ∀ a : p.ListAt X, (p.location X a,w (p.serial X a)) ∉ B := by
  have e (i : ℕ) : p.chartAt i (p.exterior X) = p.chartAt i X := by
    exact p.chartAt_stable hx (p.edits_exterior X) _
  constructor
  · rintro ⟨hd,hi⟩ (z|⟨i,j⟩)
    · exact hd _ z.property
    have a : (row (p.observations X i) j,w (i+1,j.val)) ∈
        (tape (p.observations X i) ((seriesFrom w).2 i)).pts :=
      (tape_mem _ _ _).mpr ⟨j,rfl⟩
    have b := hi i _ a
    change (p.chartAt i (p.exterior X) (row (p.observations X i) j),w (i+1,j.val)) ∉ B at b
    rw [e] at b
    exact b
  intro h
  refine ⟨fun z hz => h (.inl ⟨z,hz⟩),?_⟩
  intro i z hz
  change z ∈ (tape (p.observations X i) ((seriesFrom w).2 i)).pts at hz
  obtain ⟨j,rfl⟩ := (tape_mem _ _ _).mp hz
  change (p.chartAt i (p.exterior X) (row (p.observations X i) j),w (i+1,j.val)) ∉ B
  rw [e]
  exact h (.inr ⟨i,j⟩)

lemma point_addresses (h : X ∈ p.plentiful) :
    ∃ e : E → ℕ × ℕ, InjOn e X.pts ∧ ∀ a, e (p.location X a) = p.serial X a := by
  classical
  have : Nonempty (p.ListAt X) := by
    obtain ⟨z,hz⟩ := (p.exterior_infinite h).nonempty
    exact ⟨.inl ⟨z,hz⟩⟩
  let i := Function.invFun (p.location X)
  have li : LeftInverse i (p.location X) := Function.leftInverse_invFun (p.location_injective h)
  refine ⟨p.serial X ∘ i,?_,fun a => congrArg _ (li a)⟩
  intro z hz u hu e
  obtain ⟨a,rfl⟩ := p.location_mem.mpr hz
  obtain ⟨b,rfl⟩ := p.location_mem.mpr hu
  exact congrArg _ ((li a).symm.trans ((p.serial_injective X e).trans (li b)))

lemma conditional_test (h : X ∈ p.plentiful)
    {B : Set (E × ℝ)} (m : MeasurableSet B) {A : Set E}
    (ba : IsBounded A) (sub : ∀ z ∈ B, z.1 ∈ A) :
    seeds (ℕ × ℕ) {w | p.randomScore (X,w) ∈ p.accepts B} =
      seeds ℕ {v | tape (cloud A ba X) v ∈ avoid B} := by
  obtain ⟨k,hk,eq⟩ := p.point_addresses h
  have kin : InjOn k ((cloud A ba X).pts : Set E) :=
    hk.mono fun z hz => ((mem_cloud _ _ _).mp hz).1
  rw [← tape_test (cloud A ba X) k kin m]
  apply congrArg
  ext w
  rw [mem_ofPred_eq,p.accepts_random h,mem_ofPred_eq]
  constructor
  · intro hw z hz
    obtain ⟨a,rfl⟩ := p.location_mem.mpr ((mem_cloud _ _ _).mp hz).1
    rw [eq]
    exact hw _
  intro hw a bad
  have hz : p.location X a ∈ X.pts := p.location_mem.mp ⟨a,rfl⟩
  apply hw (p.location X a) ((mem_cloud _ _ _).mpr ⟨hz,sub _ bad⟩)
  rwa [eq]

end Layout
end Homogeneous
