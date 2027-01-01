module

public import CheckedVoid

@[expose] public section

/-!
# The emitted marked positions of a single color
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

open PoissonGroups.Labels (Draw)
variable {I : Type*} {w : I → ℝ} {v : ℝ≥0} (d : Draw w v) (i : I)
    (u : Source E) (f : Cloud E → Cloud E)


def coin (X : Config E) (z : E) := (unpack (p.supply u X z)).1

def emits (X : Config E) (z : E) (m : ℝ) :=
  (z ∈ (p.exterior X).pts ∧ d.label (p.coin u X z) = i ∧ d.mark (p.coin u X z) = m) ∨
    ∃ q, p.selected X q ∧ ((chart (F := F) X q).symm z,m) ∈ (p.piece u f X q).pts

lemma erase_piece (X : Config E) (q z : E) :
    (∃ m, ((chart (F := F) X q).symm z,m) ∈ (p.piece u f X q).pts) ↔
      (chart (F := F) X q).symm z ∈ (f (p.box X q)).pts := by
  unfold piece
  rw [row_range]
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨j,e⟩ := (tape_mem _ _ _).mp h
    exact ⟨j,congrArg Prod.fst e⟩
  rintro ⟨j,e⟩
  exact ⟨_,(tape_mem _ _ _).mpr ⟨j,Prod.ext e rfl⟩⟩

lemma unique_piece {m n : ℝ}
    (h : (z,m) ∈ (p.piece u f X q).pts) (k : (z,n) ∈ (p.piece u f X q).pts) : m = n := by
  obtain ⟨j,a⟩ := (tape_mem _ _ _).mp h
  obtain ⟨l,b⟩ := (tape_mem _ _ _).mp k
  have e := row_inj _ ((congrArg Prod.fst a).trans (congrArg Prod.fst b).symm)
  subst l
  exact congrArg Prod.snd (a.symm.trans b)

omit [BorelSpace E] [ProperSpace E] in
lemma hole_unique (a : p.selected X q) (b : p.selected X y)
    (hq : z ∈ p.hole X q) (hy : z ∈ p.hole X y) : q = y := by
  by_contra n
  exact Set.disjoint_left.mp (p.disjoint_balls X
    ((p.is_site _ _).mpr a) ((p.is_site _ _).mpr b) n) hq hy

variable {f} (sub : ∀ c, f c ⊆ c)
include sub

lemma piece_loc {m : ℝ}
    (h : ((chart (F := F) X q).symm z,m) ∈ (p.piece u f X q).pts) :
    z ∈ X.pts ∧ z ∈ p.hole X q :=
  (p.read_at _ _ _).mp (sub _ ((p.erase_piece u f X q z).mp ⟨m,h⟩))

lemma emit_inside (a : p.selected X q) (hz : z ∈ p.hole X q) (m : ℝ) :
    p.emits d i u f X z m ↔ ((chart (F := F) X q).symm z,m) ∈ (p.piece u f X q).pts := by
  refine ⟨?_,fun h => Or.inr ⟨q,a,h⟩⟩
  rintro (⟨h,_⟩|⟨y,b,k⟩)
  · exact (h.2 q a hz).elim
  rw [p.hole_unique a b hz (p.piece_loc u sub k).2]
  exact k

lemma emit_outside (hz : z ∈ p.openArea X) (m : ℝ) :
    p.emits d i u f X z m ↔
      z ∈ X.pts ∧ d.label (p.coin u X z) = i ∧ d.mark (p.coin u X z) = m := by
  refine ⟨?_,fun h => Or.inl ⟨⟨h.1,hz⟩,h.2⟩⟩
  rintro (⟨h,k⟩|⟨q,a,k⟩)
  · exact ⟨h.1,k⟩
  exact (hz _ a (p.piece_loc u sub k).2).elim

lemma emit_sub {m : ℝ} (h : p.emits d i u f X z m) : z ∈ X.pts := by
  rcases h with ⟨h,_⟩|⟨_,_,h⟩
  · exact h.1
  exact (p.piece_loc u sub h).1

lemma emit_unique {m n : ℝ}
    (h : p.emits d i u f X z m) (k : p.emits d i u f X z n) : m = n := by
  by_cases a : z ∈ p.openArea X
  · rw [p.emit_outside d i u sub a] at h k
    exact h.2.2.symm.trans k.2.2
  unfold openArea at a
  simp only [mem_ofPred_eq,not_forall,not_not] at a
  obtain ⟨q,hy,hz⟩ := a
  rw [p.emit_inside d i u sub hy hz] at h k
  exact p.unique_piece u f h k

omit sub [BorelSpace E] [ProperSpace E] [MetricSpace E] [MeasurableSpace E] in
lemma project_finite {B : Set E} {D : Set (E × ℝ)}
    (fin : B.Finite) (sub : ∀ z ∈ D, z.1 ∈ B)
    (single : ∀ x y, x ∈ D → y ∈ D → x.1 = y.1 → x.2 = y.2) :
    D.Finite :=
  Set.Finite.of_finite_image (fin.subset (by rintro _ ⟨x,hx,rfl⟩; exact sub _ hx))
    (show InjOn Prod.fst D from fun x hx y hy e => Prod.ext e (single x y hx hy e))

def output (sub : ∀ c, f c ⊆ c) (X : Config E) : Config (E × ℝ) where
  pts := {z | p.emits d i u f X z.1 z.2}
  locallyFinite B b := by
    refine project_finite (X.locallyFinite _ (b.image_fst)) ?_ ?_
    · intro z hz
      exact ⟨p.emit_sub d i u sub hz.1,⟨z,hz.2,rfl⟩⟩
    rintro ⟨x,m⟩ ⟨y,n⟩ hm hn e
    change x = y at e
    subst y
    exact p.emit_unique d i u sub hm.1 hn.1

end Layout
end Homogeneous
