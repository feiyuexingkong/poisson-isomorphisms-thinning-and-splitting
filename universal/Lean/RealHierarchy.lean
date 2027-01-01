module

public import ChildRank
public import SiteSampler

@[expose] public section

/-!
# Passing from geometric cells to the count-recovery hypotheses

Children are indexed by their local rank in increasing height.
Each node uses the frame at its host site.
-/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}

abbrev Idx := ℕ × ℕ

def nodes (w : State d) : Set Idx := {p | p.1 ∈ active w p.2}

theorem nodes_meas (p : Idx) : MeasurableSet {w : State d | p ∈ nodes w} :=
  active_meas _ _

abbrev Node (d : ℕ) := {p : State d × Idx // Regular p.1 ∧ p.2 ∈ nodes p.1}

def area (a : Node d) := region a.1.1 a.1.2.2 a.1.2.1

theorem area_meas : MeasurableSet {p : Node d × Space d | p.2 ∈ area p.1} := by
  have m : Measurable (fun x : State d × Space d => tag x.1 x.2) :=
    Measurable.of_eval tag_meas
  have n : Measurable (fun p : Node d × Space d => p.1.val) :=
    measurable_subtypeVal.comp measurable_fst
  exact measurableSet_eq_fun (Tree.nat_select.comp ((m.comp
    (n.fst.prodMk measurable_snd)).prodMk n.snd.snd)) n.snd.fst

theorem area_bdd (a : Node d) : IsBounded (area a) := a.property.1.bounded _ _

theorem area_pos (a : Node d) : volume (area a) ≠ 0 :=
  ((measure_ball_pos volume _ zero_lt_one).trans_le
    (measure_mono (a.property.1.unit_region (i := a.1.2.1) (k := a.1.2.2) a.property.2))).ne'

def childLabel (a : Node d) (z : Space d) :=
  if a.1.2.2 = 0 then 0 else rank a.1.1 (a.1.2.2 - 1) (tag a.1.1 z (a.1.2.2 - 1))

def slot (a : Node d) (j : ℕ) := area a ∩ {z | childLabel a z = j}

theorem slot_meas (j : ℕ) :
    MeasurableSet {p : Node d × Space d | p.2 ∈ slot p.1 j} := by
  have m : Measurable (fun x : State d × Space d => tag x.1 x.2) :=
    Measurable.of_eval tag_meas
  have n : Measurable (fun p : Node d × Space d => p.1.val) :=
    measurable_subtypeVal.comp measurable_fst
  have a : Measurable (fun p : Node d × Space d => p.1.val.2.2 - 1) :=
    (measurable_of_countable (fun k : ℕ => k-1)).comp n.snd.snd
  have b : Measurable (fun p : Node d × Space d => rank p.1.val.1) :=
    Measurable.of_eval fun k => Measurable.of_eval fun i =>
      rank_meas n.fst (fun p => p.1.property.1) k i
  have u := Tree.nat_select.comp ((m.comp (n.fst.prodMk measurable_snd)).prodMk a)
  have t : Measurable (uncurry (childLabel (d := d))) :=
    Measurable.ite (measurableSet_eq_fun n.snd.snd (measurable_const (a := 0)))
      (measurable_const (a := 0)) (Tree.nat_select.comp ((Tree.nat_select.comp (b.prodMk a)).prodMk u))
  exact area_meas.inter (measurableSet_eq_fun t (measurable_const (a := j)))

theorem areaLaw (d : ℕ) : Codes.Cells (volume : Measure (Space d)) area :=
  ⟨area_meas,area_pos,fun t => (area_bdd t).measure_lt_top.ne⟩

def localLabel (a : Node d) : Label (Space d) := (a.1.1.1.2.1,pt a.1.1 a.1.2.1)

theorem localLabel_meas : Measurable (localLabel (d := d)) :=
  measurable_subtypeVal.fst.fst.snd.fst.prodMk
    (pt_meas.comp (measurable_subtypeVal.fst.prodMk measurable_subtypeVal.snd.fst))

def siteAxes [NeZero d] (a : Label (Space d)) := Frames.coords a.2 (attached a)

theorem axes_meas [NeZero d] :
    Measurable (fun p : Label (Space d) × Space d => siteAxes p.1 p.2) :=
  Frames.coords_meas measurable_fst.snd (attached_meas.comp measurable_fst) measurable_snd

def located (d : ℕ) [NeZero d] : Codes.Situated (area (d := d)) :=
  Codes.Situated.usingLabel (areaLaw d) (localLabel_meas (d := d)) (siteAxes (d := d))
    (axes_meas (d := d))

def cells (d : ℕ) [NeZero d] : Tree.CellsData (volume : Measure (Space d)) area where
  cells := areaLaw d
  sampler := (located d).code
  frame t := carry ((located d).coord t)
  frame_meas := (located d).carry_measurable
  injective := (located d).carry_injective
  bdd := area_bdd
  leaves := {a | a.1.2.2 = 0}
  leaf_meas := measurableSet_eq_fun measurable_subtypeVal.snd.snd measurable_const
  slots := slot
  graph := slot_meas
  sub _ _ := inter_subset_left

variable {w : State d}

def label (g : Regular w) (a : nodes w) : Node d := ⟨(w,a.1),g,a.2⟩

theorem nested [NeZero d] (g : Regular w) :
    (cells d).Nested (label g) (fun i => i.val.2) := by
  constructor
  intro i j ne le
  change i.val.2 ≤ j.val.2 at le
  rcases le.eq_or_lt with e|lt
  · left
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hi : tag w x i.val.2 = i.val.1 := hx
    have hj : tag w x j.val.2 = j.val.1 := hy
    rw [e] at hi
    exact ne (Subtype.ext (Prod.ext (hj.symm.trans hi) e.symm))
  rcases laminar w le i.val.1 j.val.1 with h|h
  · right
    refine ⟨h,show j.val.2 ≠ 0 from by omega,fun m => ?_⟩
    change Tree.Compatible (region w i.val.2 i.val.1) (slot (label g j) m)
    by_cases b : Disjoint (region w i.val.2 i.val.1) (slot (label g j) m)
    · exact Or.inr b
    obtain ⟨x,hx,hj⟩ := Set.not_disjoint_iff.mp b
    left
    intro y hy
    refine ⟨h hy,?_⟩
    have e := tag_eq (show i.val.2 ≤ j.val.2 - 1 by omega) (w := w) (x := y) (y := x)
      (Eq.trans hy (Eq.symm hx))
    have L : childLabel (label g j) y = childLabel (label g j) x := by
      change (if j.val.2 = 0 then 0 else rank w (j.val.2 - 1) (tag w y (j.val.2 - 1))) =
        (if j.val.2 = 0 then 0 else rank w (j.val.2 - 1) (tag w x (j.val.2 - 1)))
      rw [e]
    exact L.trans hj.2
  exact Or.inl h

def above (g : Regular w) (x : Space d) (k : ℕ) : nodes w :=
  ⟨(tag w x k,k),g.tag_live k x⟩

theorem from_point [NeZero d] (g : Regular w) (x : Space d) (k : ℕ) :
    (cells d).Path (label g) (fun n => above g x (k+n)) (fun n => rank w (k+n) (tag w x (k+n))) where
  branch n := show k+(n+1) ≠ 0 from by omega
  edge n := by
    change region w (k+(n+1)) (tag w x (k+(n+1))) ∩
      {y | rank w (k+(n+1)-1) (tag w y (k+(n+1)-1)) = rank w (k+n) (tag w x (k+n))} =
        region w (k+n) (tag w x (k+n))
    rw [show k+(n+1)-1 = k+n by omega]
    ext y
    constructor
    · rintro ⟨hy,he⟩
      exact g.rank_unique (g.tag_live (k+n) y) (g.tag_live (k+n) x) hy he
    · intro hy
      exact ⟨tag_eq (Nat.le_succ (k+n)) hy,congrArg (rank w (k+n)) hy⟩
  grows := g.grows x k

theorem hierarchy [NeZero d] (g : Regular w) :
    (cells d).Hierarchy (label g) (fun i => i.val.2) where
  nested := nested g
  cover x := ⟨above g x 0,rfl,rfl⟩
  upper i := by
    let x := pt w i.val.1
    have hx : tag w x i.val.2 = i.val.1 :=
      g.unit_region (k := i.val.2) (i := i.val.1) i.property (mem_ball_self zero_lt_one)
    exact ⟨_,_,Subtype.ext (Prod.ext hx rfl),from_point g x i.val.2⟩

end UniversalPoisson.Levels
