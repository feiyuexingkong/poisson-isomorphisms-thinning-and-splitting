module

public import Book

@[expose] public section

/-! # Balance and conditional position laws of one proper layer -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial

namespace Ledger

variable {n m : ℕ} {L R : Side n} {P : ℝ} {t : Slot n → ℝ}
    {A : Book L R} {B : Book R L} (C : Ledger P t A B)

def earned (A : Book L R) (z : Tuple Seed n) :=
  ∑ i, ∑ π : Perm n, (A.ticket i).win (perm π z)

lemma pool_total (P : ℝ) (A : Book L R) (B : Book R L) (i : Slot n)
    {z : Tuple Seed n} (hz : Injective (tags z)) :
    (∑ π : Perm n, pool P A B i (perm π z)) = num n * P - (earned A z + earned B z) := by
  simp only [pool,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold earned slack
  change num n * _ + _ = _
  linarith [A.receipts i hz,B.receipts i hz]

lemma loss_const (e : Port m n) (r : ℝ) : LossLaw (fun _ => r) e r := by
  intro f hf
  constructor
  · exact (EquivariantThinning.Boxes.int_bdd (hf.1.comp (proj_meas e))
      (μ := iid bank n) (fun _ => hf.2 _)).const_mul r
  · rw [integral_const_mul]
    exact congrArg (r * ·) (Correction.proj_integral e hf.1)

include C

theorem mix_total (hp : 0 < P) {z : Tuple Seed n} (hz : Injective (tags z)) :
    ∑ i, ∑ π : Perm n, mix P t A B i (perm π z) = num n * P := by
  have e (i) : (∑ π : Perm n, mix P t A B i (perm π z)) =
      ((∑ π : Perm n, (A.ticket i).win (perm π z)) +
        ∑ π : Perm n, (B.ticket i).win (perm π z)) +
      share P t A B i * (num n * P - (earned A z + earned B z)) := by
    rw [← pool_total P A B i hz]
    simp only [mix,Finset.sum_add_distrib,Finset.mul_sum]
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,C.sum_share hp]
  change (earned A z + earned B z) + _ = _
  ring

lemma mix_law {i} {e : Port m n} {g : Tuple Seed m → ℝ} {a b : ℝ}
    (hg : Observed g)
    (hA : Moment (iid bank n) (See e g) (A.ticket i).win a)
    (hB : Moment (iid bank n) (See e g) (B.ticket i).win b)
    (lA : ∀ j, LossLaw ((A.ticket j).lose i) e (A.price j - A.amount j))
    (lB : ∀ j, LossLaw ((B.ticket j).lose i) e (B.price j - B.amount j)) :
    Moment (iid bank n) (See e g) (mix P t A B i)
      ((a+b)+rest t A B i * ∫ x, g x ∂iid bank m) := by
  have u := (A.returns_law i lA g hg).plus (B.returns_law i lB g hg)
  have v := (loss_const e (slack P A B) g hg).plus u
  have p : Moment (iid bank n) (See e g) (pool P A B i)
      (space P A B * ∫ x, g x ∂iid bank m) :=
    v.changeValue (by unfold space slack; ring)
  refine ((hA.plus hB).plus (p.scale (share P t A B i))).changeValue ?_
  rw [← mul_assoc,C.share_pays]

end Ledger

def extra (w : Window) {m : ℕ} (f : Tuple Seed m → ℝ) :=
  w.conditional f - ∫ x, f x ∂iid bank m

namespace Ledger
variable {n : ℕ} {P : ℝ} {t : Slot n → ℝ}
    {A : Book (initial n) (terminal n)} {B : Book (terminal n) (initial n)}
    (C : Ledger P t A B)
include C

lemma mix_left {i} (hi : Proper i) {f : Tuple Seed ((initial n).size i) → ℝ} (hf : Observed f) :
    Moment (iid bank n) (See ((initial n).port i) f) (mix P t A B i)
      (t i * (∫ x, f x ∂iid bank ((initial n).size i)) + A.amount i * extra (A.window i) f) := by
  have u := C.mix_law hf ((A.ticket i).own f hf) ((B.ticket i).other f hf)
    (fun j => (A.ticket j).left i hi) (fun j => (B.ticket j).left i hi)
  exact u.changeValue (by unfold extra rest; ring)

lemma mix_right {i} (hi : Proper i) {f : Tuple Seed ((terminal n).size i) → ℝ}
    (hf : Observed f) :
    Moment (iid bank n) (See ((terminal n).port i) f) (mix P t A B i)
      (t i * (∫ x, f x ∂iid bank ((terminal n).size i)) + B.amount i * extra (B.window i) f) := by
  have u := C.mix_law hf ((A.ticket i).other f hf) ((B.ticket i).own f hf)
    (fun j => (A.ticket j).right i hi) (fun j => (B.ticket j).right i hi)
  exact u.changeValue (by unfold extra rest; ring)

end Ledger

end Roles
end FinitePoissonSplitting
