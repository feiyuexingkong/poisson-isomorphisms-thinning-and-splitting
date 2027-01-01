module

public import ClusterCenter
public import FrameCode

@[expose] public section

/-! # Local recognition on the close-point skeleton -/
open MeasureTheory Set Function Metric Bornology
noncomputable section
namespace UniversalPoisson.Clusters
open Frames Sites

variable {d : ℕ} {D D' : Set (Space d)} {p q : Tuple d}

structure Recognized (D : Set (Space d)) (p : Tuple d) : Prop where
  good : Good p
  inside : ∀ i, p i ∈ D
  isolated : ∀ z ∈ D, ∀ i, dist z (p i) ≤ 40 → z ∈ range p

theorem Recognized.image (h : Recognized D p) (g : Space d ≃ᵢ Space d) :
    Recognized (g '' D) (g ∘ p) := by
  refine ⟨h.good.image g,fun i => mem_image_of_mem g (h.inside i),?_⟩
  rintro _ ⟨x,hx,rfl⟩ i hi
  rw [comp_apply,g.isometry.dist_eq] at hi
  obtain ⟨j,rfl⟩ := h.isolated x hx i hi
  exact mem_range_self j

theorem Recognized.subset (a : Recognized D p) (b : Recognized D q) (e : p 0 ∈ range q) :
    range p ⊆ range q := by
  obtain ⟨j,h⟩ := e
  rintro _ ⟨i,rfl⟩
  apply b.isolated _ (a.inside i) j
  rw [h]
  exact (a.good.shape.tiny i 0).le.trans (by norm_num)

theorem Recognized.same (a : Recognized D p) (b : Recognized D q)
    (h : dist (p 0) (q 0) ≤ 40) : p = q := by
  exact unique a.good.shape.inOrder b.good.shape.inOrder (Set.Subset.antisymm
    (a.subset b (b.isolated _ (a.inside 0) 0 h))
    (b.subset a (a.isolated _ (b.inside 0) 0 ((dist_comm _ _).trans_le h))))

variable [NeZero d]

theorem Recognized.far (a : Recognized D p) (b : Recognized D q)
    (h : p ≠ q) : 30 < dist (center p) (center q) := by
  by_contra! h'
  apply h
  apply a.same b
  linarith [dist_triangle (p 0) (center p) (q 0),
    dist_triangle (center p) (center q) (q 0),
    (dist_comm _ _).trans (center_dist a.good),center_dist b.good]

theorem Recognized.vertex (a : Recognized D p) (i : Vertex d) :
    dist (p i) (center p) < 6 := by
  linarith [a.good.shape.tiny i 0,dist_triangle (p i) (p 0) (center p),
    (dist_comm _ _).trans (center_dist a.good)]

theorem Recognized.locality (a : Recognized D p)
    (e : ∀ z, dist z (center p) < 46 → (z ∈ D ↔ z ∈ D')) : Recognized D' p := by
  refine ⟨a.good,fun i => (e _ ((a.vertex i).trans (by norm_num))).mp (a.inside i),?_⟩
  intro z hz i hi
  have h : dist z (center p) < 46 := by
    linarith [dist_triangle z (p i) (center p),a.vertex i]
  exact a.isolated z ((e z h).mpr hz) i hi

def rule (d : ℕ) [NeZero d] : Candidates (Space d) where
  centers D := {y | ∃ p, Recognized D p ∧ center p = y}
  far := by
    rintro D _ ⟨p,a,rfl⟩ _ ⟨q,b,rfl⟩ ne
    have h := a.far b (ne_of_apply_ne center ne)
    linarith

def candidates (x : Process d) : Process d where
  pts := (rule d).centers x.pts
  locallyFinite := by
    intro B hb
    obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0 : Space d)).mp hb
    have h := x.locallyFinite (closedBall 0 (R+6)) isBounded_closedBall
    have u := Set.Finite.pi' (t := fun _ : Vertex d => x.pts ∩ closedBall 0 (R+6)) (fun _ => h)
    apply (u.image center).subset
    rintro _ ⟨⟨p,a,rfl⟩,hy⟩
    refine ⟨p,fun i => ⟨a.inside i,mem_closedBall.mpr ?_⟩,rfl⟩
    linarith [a.vertex i,dist_triangle (p i) (center p) 0,mem_closedBall.mp (hR hy)]

end UniversalPoisson.Clusters
