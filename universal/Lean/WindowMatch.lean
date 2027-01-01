module

public import LocalMarks

@[expose] public section

/-! # A local comparison valid for every isometry -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {x y : Process d} {R S : ℝ} {g : Space d ≃ᵢ Space d}

/-- Compare configurations in a ball in the source chart. -/
def Match (g : Space d ≃ᵢ Space d) (R : ℝ) (x y : Process d) :=
  ∀ z, dist z 0 ≤ R → (z ∈ x.pts ↔ g z ∈ y.pts)

namespace Match
variable (h : Match g R x y)
include h

omit [NeZero d] in
theorem shrink (l : S ≤ R) : Match g S x y := fun z hz => h z (hz.trans l)

omit [NeZero d] in
theorem moving {A B : Set (Space d)} (a : A ⊆ closedBall 0 R) (e : g ⁻¹' B = A) :
    cut B y = carry g (cut A x) := by
  rw [← e,← carry_cut]
  apply eq_cut
  intro z hz
  obtain ⟨w,rfl⟩ := g.surjective z
  have hw : w ∈ A := e ▸ (show w ∈ g ⁻¹' B from hz)
  exact (h w (mem_closedBall.mp (a hw))).symm.trans (carry_mem g x w).symm

omit [NeZero d] in
theorem around {c : Space d} {b : ℝ} (l : b + dist c 0 ≤ R) :
    cut (ball (g c) b) (carry g x) = cut (ball (g c) b) y := by
  apply eq_cut
  intro z hz
  obtain ⟨w,rfl⟩ := g.surjective z
  have a := mem_ball.mp hz
  rw [g.isometry.dist_eq] at a
  exact (carry_mem g x w).trans (h w (by linarith [dist_triangle w c 0]))

theorem sites (l : S + 48 ≤ R) : Match g S (centers x) (centers y) := by
  intro z hz
  have a := local_active (R := S+1) (h.around (c := 0) (by simp; linarith))
  rw [active_image] at a
  refine (carry_mem g _ _).symm.trans (eq_on a ?_)
  rw [mem_ball,g.isometry.dist_eq]
  linarith

theorem frame {c : Space d} (m : c ∈ (centers x).pts) (l : 47 + dist c 0 ≤ R) :
    (attached (core y,g c)).val = linear g ∘ (attached (core x,c)).val ∧
    mark y (g c) = mark x c := by
  have n : g c ∈ (centers (carry g x)).pts := by
    rw [centers,active_image]
    exact (carry_mem g _ _).mpr m
  obtain ⟨e,j⟩ := local_frame n (h.around l)
  refine ⟨by rw [← e]; exact frame_image g m,?_⟩
  have u : mark (carry g x) (g c) = mark x c := mark_image g m
  rw [← u]
  unfold mark
  rw [j]
  change (originCell d).code.encode ()
      (coords (g c) (attached (core y,g c)) ((realized d).holder (y,g c))) =
    (originCell d).code.encode ()
      (coords (g c) (attached (core (carry g x),g c)) ((realized d).holder (y,g c)))
  rw [e]

end Match

end UniversalPoisson.Local
