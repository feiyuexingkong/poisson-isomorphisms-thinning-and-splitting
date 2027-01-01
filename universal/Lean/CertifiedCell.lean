module

public import CoverNet
public import VoronoiObservation

@[expose] public section

/-! # A finite certificate for an entire nearest-site cell -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}

theorem segment_point {c z : Space d} {b : ℝ} (l : 0 < b) (h : b ≤ dist z c) :
    ∃ y, dist y c = b ∧ dist z y + b = dist z c := by
  let t := b / dist z c
  have pos := l.trans_le h
  have ht : 0 ≤ t := (div_pos l pos).le
  have le : t ≤ 1 := (div_le_one pos).mpr h
  have e : t * dist z c = b := div_mul_cancel₀ b pos.ne'
  refine ⟨c + t • (z-c),?_,?_⟩
  · rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,
      ← dist_eq_norm,e]
  · have a : z - (c + t • (z-c)) = (1-t) • (z-c) := by rw [sub_smul,one_smul,sub_add_eq_sub_sub]
    rw [dist_eq_norm z (c + _),a,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr le),
      ← dist_eq_norm]
    nlinarith

/-- A strict competitor on the sphere excludes the whole ray beyond it. -/
theorem inside {c z : Space d} {b : ℝ} {D : Set (Space d)} (l : 0 < b)
    (test : ∀ y, dist y c = b → ∃ x ∈ D, dist y x < b)
    (h : ∀ x ∈ D, dist z c ≤ dist z x) : dist z c < b := by
  by_contra! far
  obtain ⟨y,e,a⟩ := segment_point l far
  obtain ⟨x,hx,bx⟩ := test y e
  linarith [h x hx,dist_triangle z y x]

def Certified (D : Set (Space d)) (c : Space d) (b : ℝ) : Prop :=
  ∀ y, dist y c = b → ∃ x ∈ D, dist y x < b

theorem certificate_local {c : Space d} {b : ℝ} {D E : Set (Space d)}
    (test : Certified D c b) (same : ∀ u, dist u c < 2*b → (u ∈ D ↔ u ∈ E)) :
    Certified E c b := by
  intro y hy
  obtain ⟨x,hx,a⟩ := test y hy
  exact ⟨x,(same x (by linarith [dist_triangle x y c,dist_comm x y])).mp hx,a⟩

theorem local_cell {c : Space d} {b : ℝ} {x y : Process d} (l : 0 < b)
    (test : Certified x.pts c b)
    (same : ∀ u, dist u c < 2*b → (u ∈ x.pts ↔ u ∈ y.pts)) :
    Voronoi.cell x c = Voronoi.cell y c := by
  have sub {a e : Process d} (t : Certified a.pts c b)
      (h : ∀ u, dist u c < 2*b → (u ∈ a.pts ↔ u ∈ e.pts)) :
      Voronoi.cell a c ⊆ Voronoi.cell e c := by
    intro z hz
    rw [Voronoi.mem_cell] at hz ⊢
    have r : dist z c < b := inside l t (fun u hu => by
      by_cases n : u = c
      · rw [n]
      exact (hz u hu n).le)
    intro u hu n
    by_contra! f
    exact (hz u ((h u (by linarith [dist_triangle u z c,dist_comm u z])).mpr hu) n).not_ge f
  exact Set.Subset.antisymm (sub test same)
    (sub (certificate_local test same) (fun u hu => (same u hu).symm))

def live (w : State d) (q : ℝ) := pt w '' {i | w.2 i < q}

theorem certifies {w : State d} {q R a b : ℝ} {c : Space d}
    (h : Covers w q R a) (ab : a ≤ b) (e : b + dist c 0 ≤ R) :
    Certified (live w q) c b := by
  intro y hy
  obtain ⟨i,hi,l⟩ := h y (by linarith [dist_triangle y c 0])
  exact ⟨_,⟨i,hi,rfl⟩,l.trans_le ab⟩

theorem all_certified [NeZero d] (P : Poisson volume r μ) (hr : 0 < r)
    {q : ℝ} (lq : 0 < q) (hq : q ≤ 1) :
    ∀ᵐ w ∂law μ, ∀ c : Space d, ∃ b, 0 < b ∧ Certified (live w q) c b := by
  filter_upwards [cover_large P hr lq hq] with w hw c
  obtain ⟨n,hn⟩ := exists_nat_gt (dist c 0)
  obtain ⟨a,l,h⟩ := hw n
  exact ⟨2*a,by linarith [dist_nonneg (x := c) (y := 0)],certifies h le_rfl
    (by linarith [dist_nonneg (x := c) (y := 0)])⟩

end UniversalPoisson.Levels
