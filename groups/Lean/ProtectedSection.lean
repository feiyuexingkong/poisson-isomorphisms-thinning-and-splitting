module

public import AmbientLaw

@[expose] public section

/-!
# A deterministic outer window for a random selected region

A selected region D sits inside a deterministic window C, with no
points in C \\ D. On a section with fixed exterior of C, erase all
of C. This single empty filling identifies the same D for every
accepted filling. Acceptance is exactly avoidance of C \\ D.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud

variable {E : Type*} [MetricSpace E] {C K : Set E}
  {g : Config E → E ≃ᵢ E} {A : Set (Config E)}

def outsideEq (K : Set E) (X Y : Config E) :=
  ∀ z ∉ K, z ∈ X.pts ↔ z ∈ Y.pts

def region (K : Set E) (g : E ≃ᵢ E) := g.symm ⁻¹' K

lemma region_mem (K : Set E) (g : E ≃ᵢ E) (z : E) :
    g z ∈ region K g ↔ z ∈ K := by simp [region]

lemma region_ball (w : E) (r : ℝ) (g : E ≃ᵢ E) :
    region (closedBall w r) g = closedBall (g w) r := by
  ext z
  obtain ⟨y,rfl⟩ := g.surjective z
  rw [region_mem,mem_closedBall,mem_closedBall,g.isometry.dist_eq]

def Stable (K : Set E) (g : Config E → E ≃ᵢ E) (A : Set (Config E)) :=
  ∀ X ∈ A, ∀ Y, outsideEq (region K (g X)) X Y → Y ∈ A ∧ g Y = g X

def Buffered (C K : Set E) (g : Config E → E ≃ᵢ E) (A : Set (Config E)) :=
  ∀ X ∈ A, region K (g X) ⊆ C ∧ ∀ z ∈ X.pts, z ∈ C → z ∈ region K (g X)

def splice (C : Set E) (X Y : Config E) := replaceIn C (cut C Y,X)

lemma splice_in (X Y : Config E) {z : E} (hz : z ∈ C) :
    z ∈ (splice C X Y).pts ↔ z ∈ Y.pts := by
  simp [splice,replaceIn,Config.join,cut,hz]

lemma splice_out (X Y : Config E) {z : E} (hz : z ∉ C) :
    z ∈ (splice C X Y).pts ↔ z ∈ X.pts := by
  simp [splice,replaceIn,Config.join,cut,hz]

lemma erase_outside (h : Buffered C K g A) (X Y : Config E) (hy : splice C X Y ∈ A) :
    outsideEq (region K (g (splice C X Y))) (splice C X Y) (cut Cᶜ X) := by
  intro z hz
  by_cases m : z ∈ C
  · exact iff_of_false (fun p => hz ((h _ hy).2 _ p m)) (fun p => p.2 m)
  rw [splice_out _ _ m]
  exact (and_iff_left (show z ∈ Cᶜ from m)).symm

lemma section_event (s : Stable K g A) (h : Buffered C K g A) (X : Config E)
    (h0 : cut Cᶜ X ∈ A) :
    splice C X ⁻¹' A = miss (C \ region K (g (cut Cᶜ X))) := by
  ext Y
  rw [mem_preimage,in_miss,eq_empty_iff_forall_notMem]
  constructor
  · intro hy z hz
    have e := (s _ hy _ (erase_outside h X Y hy)).2
    exact hz.2.2 (e.symm ▸ (h _ hy).2 z ((splice_in _ _ hz.2.1).mpr hz.1) hz.2.1)
  intro hy
  apply (s _ h0 _ ?_).1
  intro z hz
  by_cases m : z ∈ C
  · rw [splice_in _ _ m]
    exact iff_of_false (fun p => p.2 m) (fun p => hy z ⟨p,m,hz⟩)
  rw [splice_out _ _ m]
  exact and_iff_left (show z ∈ Cᶜ from m)

lemma section_read (s : Stable K g A) (h : Buffered C K g A) (X Y : Config E)
    (hy : splice C X Y ∈ A) (bk : IsBounded K) :
    inChart K bk (g (splice C X Y)) (splice C X Y) = inChart K bk (g (cut Cᶜ X)) Y := by
  rw [(s _ hy _ (erase_outside h X Y hy)).2]
  ext z
  rw [read_chart,read_chart]
  exact and_congr_left fun hz => splice_in _ _ ((h _ hy).1 ((region_mem _ _ _).mpr hz))

end Homogeneous
