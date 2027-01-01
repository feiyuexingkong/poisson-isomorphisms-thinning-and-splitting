module

public import PalmStationary

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm

namespace Config

/-- Physical observations are re-centered at every nearest input point.
Both candidates are retained at an exact tie. -/
def near (x : Config) (t z : ℝ) : Prop :=
  z ∈ x.pts ∧ ∀ w ∈ x.pts, |t-z| ≤ |t-w|

lemma near_bound {x : Config} {n m : ℕ} {t z w : ℝ} (h : near x t z)
    (hw : w ∈ x.pts) (hm : |w| ≤ m) (ht : |t| ≤ n) : |z| ≤ ((2*n + m : ℕ) : ℝ) := by
  have a := abs_sub_le t 0 w
  rw [sub_zero,zero_sub,abs_neg] at a
  have b := abs_sub_le z t 0
  rw [sub_zero,sub_zero,abs_sub_comm z t] at b
  push_cast
  linarith [h.2 w hw]

lemma exists_near {x : Config} {n m : ℕ} {t w : ℝ}
    (hw : w ∈ x.pts) (hm : |w| ≤ m) (ht : |t| ≤ n) : ∃ z, near x t z := by
  let A := x.finite (2*n+m)
  let B := A.toFinset
  have hw' : w ∈ B := A.mem_toFinset.mpr ⟨hw,
    abs_le.mp (hm.trans (Nat.cast_le.mpr (by omega)))⟩
  obtain ⟨z,hz,he⟩ := B.exists_min_image (fun z => |t-z|) ⟨w,hw'⟩
  refine ⟨z,(A.mem_toFinset.mp hz).1,fun v hv => ?_⟩
  by_cases h : |t-w| ≤ |t-v|
  · exact (he _ hw').trans h
  have a := abs_sub_le t 0 w
  rw [sub_zero,zero_sub,abs_neg] at a
  have b := abs_sub_le v t 0
  rw [sub_zero,sub_zero,abs_sub_comm v t] at b
  apply he
  exact A.mem_toFinset.mpr ⟨hv,abs_le.mp (by push_cast;linarith)⟩

def nearCode (C : Config → Config) (x : Config) (t : ℝ) :=
  ∃ z, near x t z ∧ t-z ∈ (C (move z x)).pts

lemma nearCode_finite (C : Config → Config) (x : Config) (n : ℕ) :
    ({t | nearCode C x t} ∩ Icc (-(n:ℝ)) n).Finite := by
  rcases x.pts.eq_empty_or_nonempty with e|⟨w,hw⟩
  · simp [nearCode,near,e]
  let m := ringNo w
  let b := 2*n + m
  have hm : |w| ≤ (m:ℝ) := Nat.le_ceil _
  apply (Set.Finite.biUnion (x.finite b) (fun z _ =>
    (((C (move z x)).finite (n+b)).image (fun u => u+z)))).subset
  rintro t ⟨⟨z,hz,hc⟩,ht⟩
  have ht' := abs_le.mpr ht
  have hb : |z| ≤ (b:ℝ) := near_bound hz hw hm ht'
  refine mem_iUnion₂.mpr ⟨z,⟨hz.1,abs_le.mp hb⟩,t-z,⟨hc,abs_le.mp ?_⟩,sub_add_cancel _ _⟩
  have a := abs_sub_le t 0 z
  rw [sub_zero,zero_sub,abs_neg] at a
  rw [Nat.cast_add]
  exact a.trans (add_le_add ht' hb)

/-- This anchored version commutes with translations even on exceptional
inputs. Symmetrization below also enforces all reflections. -/
def anchored (C : Config → Config) (x : Config) : Config :=
  ⟨{t | nearCode C x t},nearCode_finite C x⟩

lemma move_add (x : Config) (s t : ℝ) : move t (move s x) = move (s+t) x := by
  apply Config.ext
  ext u
  change u+t+s ∈ x.pts ↔ u+(s+t) ∈ x.pts
  rw [add_assoc,add_comm t s]

lemma mirror_move (x : Config) (s : ℝ) : mirror (move s x) = move (-s) (mirror x) := by
  apply Config.ext
  ext u
  change -u+s ∈ x.pts ↔ -(u + -s) ∈ x.pts
  rw [neg_add,neg_neg]

lemma mirror_mirror (x : Config) : mirror (mirror x) = x := by
  apply Config.ext
  ext u
  change - -u ∈ x.pts ↔ u ∈ x.pts
  rw [neg_neg]

lemma near_move (x : Config) (s t z : ℝ) :
    near (move s x) t z ↔ near x (t+s) (z+s) := by
  constructor
  · intro h
    refine ⟨h.1,fun w hw => ?_⟩
    have hw' : w-s ∈ (move s x).pts := by
      change w-s+s ∈ x.pts
      rwa [sub_add_cancel]
    simpa only [add_sub_add_right_eq_sub, show t+s-w = t-(w-s) by abel] using h.2 _ hw'
  · intro h
    refine ⟨h.1,fun w hw => ?_⟩
    simpa only [add_sub_add_right_eq_sub] using h.2 (w+s) hw

lemma anchored_move (C : Config → Config) (x : Config) (s : ℝ) :
    anchored C (move s x) = move s (anchored C x) := by
  apply Config.ext
  ext t
  change nearCode C (move s x) t ↔ nearCode C x (t+s)
  constructor
  · rintro ⟨z,hz,hc⟩
    refine ⟨z+s,(near_move x s t z).mp hz,?_⟩
    rw [move_add,add_comm s z] at hc
    rwa [add_sub_add_right_eq_sub]
  · rintro ⟨z,hz,hc⟩
    refine ⟨z-s,(near_move x s t (z-s)).mpr (by rwa [sub_add_cancel]),?_⟩
    rw [move_add,add_sub_cancel,show t-(z-s) = t+s-z by abel]
    exact hc

def both (x y : Config) : Config where
  pts := x.pts ∪ y.pts
  finite n := by
    rw [union_inter_distrib_right]
    exact (x.finite n).union (y.finite n)

def symmetric (C : Config → Config) (x : Config) :=
  both (anchored C x) (mirror (anchored C (mirror x)))

lemma symmetric_move (C : Config → Config) (x : Config) (s : ℝ) :
    symmetric C (move s x) = move s (symmetric C x) := by
  rw [symmetric,mirror_move,anchored_move,anchored_move,mirror_move,neg_neg]
  rfl

lemma symmetric_mirror (C : Config → Config) (x : Config) :
    symmetric C (mirror x) = mirror (symmetric C x) := by
  rw [symmetric,mirror_mirror]
  apply Config.ext
  ext u
  change (u ∈ (anchored C (mirror x)).pts ∨ -u ∈ (anchored C x).pts) ↔
    -u ∈ (anchored C x).pts ∨ - -u ∈ (anchored C (mirror x)).pts
  rw [neg_neg,or_comm]

lemma symmetric_commutes (C : Config → Config) (x : Config) :
    Commutes view view (symmetric C) x :=
  ⟨symmetric_move C x,symmetric_mirror C x,fun t =>
    (symmetric_move C (mirror x) t).trans (congrArg (move t) (symmetric_mirror C x))⟩

end Config
end RenewalSymmetry.Palm
