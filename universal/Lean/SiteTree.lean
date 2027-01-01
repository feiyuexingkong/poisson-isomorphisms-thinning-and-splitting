module

public import SiteOwner

@[expose] public section

/-!
# The actual nested regions

At level zero assign points to sites. At every subsequent level
assign each previous site to its nearest survivor, retaining whole
previous regions. Higher Voronoi cells do not cut the leaves.
-/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}

variable {w : State d} {k l i j : ℕ} {x y : Space d}

def parent (w : State d) (k i : ℕ) := owner (k+1) w (pt w i)

def tag (w : State d) (z : Space d) : ℕ → ℕ
  | 0 => owner 0 w z
  | k+1 => parent w k (tag w z k)

def region (w : State d) (k i : ℕ) : Set (Space d) := {z | tag w z k = i}

theorem tag_meas (k : ℕ) : Measurable (fun p : State d × Space d => tag p.1 p.2 k) := by
  induction k with
  | zero => exact owner_meas _
  | succ k ih =>
    exact (owner_meas (k+1)).comp (measurable_fst.prodMk
      (pt_meas.comp (measurable_fst.prodMk ih)))

theorem tag_eq (h : k ≤ l) (e : tag w x k = tag w y k) : tag w x l = tag w y l := by
  induction l, h using Nat.le_induction with
  | base => exact e
  | succ l _ ih => exact congrArg (parent w l) ih

theorem inclusion (h : k ≤ l) (hx : x ∈ region w k i) (hy : x ∈ region w l j) :
    region w k i ⊆ region w l j := fun _ hz =>
  (tag_eq h (Eq.trans hz (Eq.symm hx))).trans hy

theorem laminar (w : State d) (h : k ≤ l) (i j : ℕ) :
    region w k i ⊆ region w l j ∨ Disjoint (region w k i) (region w l j) := by
  by_cases e : Disjoint (region w k i) (region w l j)
  · exact Or.inr e
  obtain ⟨_,a,b⟩ := Set.not_disjoint_iff.mp e
  exact Or.inl (inclusion h a b)

namespace Regular
variable (g : Regular w)
include g

theorem tag_live (k : ℕ) (z : Space d) : tag w z k ∈ active w k := by
  cases k
  · exact (g.owns 0 z).1
  · exact (g.owns _ _).1

theorem unit_owner (a : i ∈ active w k) (hx : dist x (pt w i) < 1) :
    owner k w x = i := by
  by_contra n
  have h := key_distance ((g.owns k x).2 i a)
  linarith [g.far _ _ n,dist_triangle (pt w (owner k w x)) x (pt w i),
    dist_comm x (pt w (owner k w x))]

theorem unit_region (a : i ∈ active w k) : ball (pt w i) 1 ⊆ region w k i := by
  intro z hz
  change tag w z k = i
  induction k with
  | zero => exact g.unit_owner a (mem_ball.mp hz)
  | succ k ih =>
    rw [tag,ih (active_mono (Nat.le_succ _) a)]
    exact g.unit_owner a (by simp)

theorem owner_bound {b : ℝ} (l : 0 < b) (c : Certified (live w (rate d k)) (pt w i) b)
    (e : owner k w x = i) : dist x (pt w i) < b := by
  apply inside l c
  rintro _ ⟨j,hj,rfl⟩
  rw [← e]
  exact key_distance ((g.owns k x).2 j hj)

theorem children (k i : ℕ) : {j | parent w k j = i}.Finite := by
  obtain ⟨b,l,c⟩ := g.certified (k+1) (pt w i)
  exact (g.limited (isBounded_ball (x := pt w i) (r := b))).subset
    (fun _ hj => mem_ball.mpr (g.owner_bound l c hj))

theorem bounded (k i : ℕ) : IsBounded (region w k i) := by
  induction k generalizing i with
  | zero =>
    obtain ⟨b,l,t⟩ := g.certified 0 (pt w i)
    exact (isBounded_ball (x := pt w i) (r := b)).subset
      (fun _ hz => mem_ball.mpr (g.owner_bound l t hz))
  | succ k ih =>
    have b : IsBounded (⋃ j ∈ {j | parent w k j = i}, region w k j) :=
      (isBounded_biUnion (g.children k i)).mpr fun j _ => ih j
    exact b.subset fun z hz => mem_iUnion.mpr ⟨tag w z k,mem_iUnion.mpr ⟨hz,rfl⟩⟩

theorem grows [NeZero d] (x : Space d) (k : ℕ) :
    Tendsto (fun n : ℕ => volume.real (region w (k+n) (tag w x (k+n)))) atTop atTop := by
  refine Tree.growth (x := w.1.1) (host := fun n => pt w (tag w x (k+n)))
    (v := volume.real (ball (0 : Space d) 1)) (fun _ b => b.measure_lt_top.ne)
    (fun _ => g.points _) ?_ (fun _ => g.bounded _ _) ?_ (fun _ => g.unit_region (g.tag_live _ _))
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)
    (fun _ => (Measure.addHaar_real_ball_center volume _ _).ge)
  · intro z hz
    let i := position 0 w.1.1 z
    have e : pt w i = z := numbered_of_mem 0 hz
    filter_upwards [g.dies i] with n hn he
    have eq : tag w x (k+n) = i := g.injective (he.trans e.symm)
    exact hn (eq ▸ active_mono (Nat.le_add_left n k) (g.tag_live (k+n) x))
  · intro m n mn
    exact inclusion (Nat.add_le_add_left mn _) (x := x) rfl rfl

end Regular
end UniversalPoisson.Levels
