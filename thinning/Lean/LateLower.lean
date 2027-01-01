module

public import RareBounds

@[expose] public section

/-!
# Every equivariant rule pays one of the two rare-orbit losses
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

open Necessity Pair
variable {a b : ℝ} {T : Cloud (X p) → Cloud (X p)}

lemma kept_whole (u : Thinning (D.group p) T) {x : X p} (h : x ∈ TV.kept T) :
    (D.model p).w (label x) ≤ (D.law p).real (TV.kept T) := by
  rw [← (D.model p).fibre_mass]
  refine measureReal_mono ?_
  intro y hy
  let z := value y - value x
  have q : translate z x = y := Coordinates.shift_to J _ _ hy _ (fun _ _ => rfl)
  rw [← q]
  exact (kept_stable u _ (D.trans_mem z) _).mpr h

lemma kept_loss (w : Window a b) (u : Thinning (D.group p) T) :
    (D.law p).real (TV.kept T) * (pois a 1 - pois b 1) ≤
      loss (D.law p) (pois a) (pois b) T := by
  let A := onPoints (TV.kept T)
  have m : MeasurableSet A := points_meas (TV.kept_meas u)
  have s : A ⊆ T ⁻¹' A := by
    intro C h
    obtain ⟨x,e⟩ := Finset.card_eq_one.mp h.1
    have q : C = Pair.single x := Cloud.ext e
    rw [q] at h ⊢
    rw [mem_preimage,show T (Pair.single x) = Pair.single x from points_single.mp h]
    exact h
  have e (v : ℝ) (l : 0 ≤ v) :
      (process (D.law p) (pois v)).real A = pois v 1 * (D.law p).real (TV.kept T) := by
    rw [process_support _ (pois_law l) m (n := 1) (fun _ h => h.1),pointProb_one _ m]
    exact congrArg _ (congrArg (D.law p).real (single_preimage _))
  have _ := process_probability (D.law p) (pois_law w.pos.le)
  rw [mul_comm,sub_mul,← e _ w.pos.le,← e _ w.lo]
  exact (sub_le_sub (measureReal_mono s) le_rfl).trans (test_loss (pois_law w.pos.le) (pois_law w.lo) u m)

lemma all_small_empty (u : Thinning (D.group p) T) (z : TV.kept T = ∅) :
    small (X p) 2 ⊆ T ⁻¹' small (X p) 1 := by
  intro C h
  change C.card < 2 at h
  change (T C).card < 1
  by_contra! r
  have q := card_mono (u.sub C)
  have t := eq_of_subset (u.sub C) (by omega)
  obtain ⟨x,e⟩ := Finset.card_eq_one.mp (show C.pts.card = 1 by change C.card = 1; omega)
  have a : x ∈ TV.kept T := by
    change T (Pair.single x) = Pair.single x
    rwa [show Pair.single x = C from (Cloud.ext e).symm]
  rw [z] at a
  exact a

def gapLoss (p : ℕ) (a b : ℝ) := max (pois a 0 + pois a 1 + D.r p * pois a p - pois b 0) 0
def retainedLoss (p : ℕ) (a b : ℝ) := D.r p * (pois a p - pois b p)
def minimum (p : ℕ) (a b : ℝ) := min (D.gapLoss p a b) (D.retainedLoss p a b)

lemma gap_lower (w : Window a b) (u : Thinning (D.group p) T)
    (z : TV.kept T = ∅) (e : ∀ C ∈ D.E p, T C = ∅) :
    D.gapLoss p a b ≤ loss (D.law p) (pois a) (pois b) T := by
  have _ := process_probability (D.law p) (pois_law w.pos.le)
  have q : small (X p) 2 ∪ D.E p ⊆ T ⁻¹' small (X p) 1 :=
    Set.union_subset (D.all_small_empty u z) fun C h => by
      change (T C).card < 1
      rw [e _ h,IIDCloud.card_empty]
      decide
  have r : Disjoint (small (X p) 2) (D.E p) := disjoint_left.mpr fun C h t =>
    (show C.card < 2 from h).not_ge ((Fact.out : p.Prime).two_le.trans_eq (D.size_E t).symm)
  have j := (sub_le_sub (measureReal_mono (μ := process (D.law p) (pois a)) q) le_rfl).trans
    (test_loss (pois_law w.pos.le) (pois_law w.lo) u (small_meas _ 1))
  rw [measureReal_union r (D.E_meas _),D.E_prob _ w.pos.le,cdf _ (pois_law w.pos.le),
    cdf _ (pois_law w.lo)] at j
  simp only [before_succ,before_zero,zero_add] at j
  exact max_le j dist_nonneg

lemma retained_lower (w : Window a b) (u : Thinning (D.group p) T)
    (e : ∀ C ∈ D.E p, T C = C) :
    D.retainedLoss p a b ≤ loss (D.law p) (pois a) (pois b) T := by
  have _ := process_probability (D.law p) (pois_law w.pos.le)
  have q : D.E p ⊆ T ⁻¹' D.E p := fun C h => by rw [mem_preimage,e C h]; exact h
  rw [retainedLoss,mul_sub,← D.E_prob _ w.pos.le,← D.E_prob _ w.lo]
  exact (sub_le_sub (measureReal_mono q) le_rfl).trans
    (test_loss (pois_law w.pos.le) (pois_law w.lo) u (D.E_meas _))

theorem minimum_lower (d : D.a ≤ 1/4) (w : Window a b) (u : Thinning (D.group p) T) :
    D.minimum p a b ≤ loss (D.law p) (pois a) (pois b) T := by
  rcases (TV.kept T).eq_empty_or_nonempty with z|⟨x,h⟩
  · rcases D.rare_decision u with e|e
    · exact (min_le_left _ _).trans (D.gap_lower w u z e)
    exact (min_le_right _ _).trans (D.retained_lower w u e)
  refine le_trans (min_le_right _ _) (le_trans ?_ (D.kept_loss w u))
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ ((pois_law w.lo).nonneg p))
    (D.r_pos p).le) ((D.rare_lt_single d w p).trans
      (mul_le_mul_of_nonneg_right ((D.orbit_mass d _).trans (D.kept_whole u h))
        (sub_nonneg.mpr (w.positive le_rfl).le)))

end Density
end EquivariantThinning.Tori.Late.Cycle
