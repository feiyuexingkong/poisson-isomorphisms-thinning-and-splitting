module

public import CenterDeletion

@[expose] public section

/-!
# A uniform choice of deletion, mark and singleton on every central count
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

open Rounding

def guide_of_series {k : ℕ} (h : 1 ≤ k) (o : D.Series p k) : D.Guide p k where
  remove := D.replace (o.keep (Nat.lt_succ_self k))
  one := o.keep (Nat.succ_le_succ h) ∘ D.core
  coin := o.U ∘ D.core
  remove_ok := D.replace_valid (o.valid _)
  one_ok := thinning_chain (o.valid _) (D.core_valid p)
  coin_meas := o.mu.comp (D.core_meas p)
  coin_inv := fun g hg C => by
    rw [Function.comp_apply,(D.core_valid p).equiv g hg,o.invariant _ hg]
    rfl
  only := fun _ => (o.valid _).sub _
  single z r := by
    have e := D.core_law z
    rw [r] at e
    have w := (MeasurePreserving.mk (o.valid (Nat.succ_le_succ h)).meas
      (o.keep_law (Nat.succ_le_succ h))).comp e
    exact w.quasiMeasurePreserving.ae ((D.model p).position_size none 1)
  joint := fun z r _ => D.deletion_joint o z r

def guide (p : ℕ) [Fact p.Prime] (k : ℕ) : D.Guide p k :=
  if h : 1 ≤ k then
    D.guide_of_series h (order_if_unblocked D.center_preserves (D.center_statistic p)
      (D.center_tau p) (Nat.succ_le_succ h)).some
  else (show 0 = k by omega) ▸ D.guide_zero p

lemma guide_sublevel (z : Vec p) (h : 1 ≤ CircleRows.length z) (t : ℝ) (m : t ∈ Icc (0:ℝ) 1) :
    (D.conditionalLaw (duplicate z none)).real {C | (D.guide p (z none)).coin C < t} = t := by
  have e := (D.guide p _).joint z rfl h t m univ MeasurableSet.univ
  simpa only [preimage_univ,inter_univ,probReal_univ,mul_one] using e

end Density
end EquivariantThinning.Tori.Late.Cycle
