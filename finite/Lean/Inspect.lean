module

public import SeedScan
public import KeyCycle

@[expose] public section

/-! # A finite inspection sequence and the success and failure weights -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


variable {m n : ℕ}

def missing (a : Fin (m+1)) (b j : ℕ) (t : Tags (m+1)) := walk t (b+2*j) a

lemma missing_meas (a : Fin (m+1)) (b j : ℕ) :
    Measurable (missing a b j) := walk_meas _ _

lemma missing_ne (a : Fin (m+1)) {b j : ℕ} (h : 0 < b) (u : b+2*j ≤ m)
    (t : Tags (m+1)) : missing a b j t ≠ a := walk_ne _ _ (by omega) u

lemma missing_distinct (a : Fin (m+1)) {i j : ℕ} (b : ℕ) (h : i < j)
    (u : 2*j+1 < m+1) {t : Tags (m+1)} (ht : Injective t) :
    key (skipAt t (missing a b i t)) ≠ key (skipAt t (missing a b j t)) := by
  have e := key_walk_ne ht (walk t b a) (d := 2*i) (by omega) u
  simpa only [walk_add,missing] using e

namespace Window
variable (w : Window)

def visit (a : Fin (m+1)) (b j : ℕ) (x : Tuple Seed (m+1)) :=
  w.scan (skipAt x (missing a b j (tags x)))

def run (a : Fin (m+1)) (b k : ℕ) (x : Tuple Seed (m+1)) :=
  ∏ j ∈ Finset.range k, w.visit a b j x

def gain (a : Fin (m+1)) (k : ℕ) (x : Tuple Seed (m+1)) :=
  ∑ j ∈ Finset.range k, ((1-w.scan (skipAt x a)) * w.run a 2 j x)

def fail (a : Fin (m+1)) (k : ℕ) := w.run a 1 k

lemma visit_meas (a : Fin (m+1)) (b j : ℕ) : Measurable (w.visit a b j) :=
  by_index (f := fun i x => w.scan (skipAt x i))
    (fun i => w.scan_meas.comp (proj_meas i.succAboveEmb))
    ((missing_meas a b j).comp tags_meas)

lemma run_meas (a : Fin (m+1)) (b k : ℕ) : Measurable (w.run a b k) :=
  Finset.measurable_prod _ fun _ _ => w.visit_meas _ _ _

lemma gain_meas (a : Fin (m+1)) (k : ℕ) : Measurable (w.gain a k) :=
  Finset.measurable_sum _ fun j _ =>
    (measurable_const.sub (w.scan_meas.comp (proj_meas a.succAboveEmb))).mul (w.run_meas _ _ j)

lemma run_binary (a : Fin (m+1)) (b k : ℕ) (x : Tuple Seed (m+1)) :
    w.run a b k x = 0 ∨ w.run a b k x = 1 := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run,Finset.prod_range_succ]
    change w.run a b k x * _ = _ ∨ w.run a b k x * _ = _
    rcases ih with e|e
    · simp [e]
    · simp only [e,one_mul]
      exact w.scan_binary _

lemma run_nonneg (a : Fin (m+1)) (b k : ℕ) (x : Tuple Seed (m+1)) : 0 ≤ w.run a b k x :=
  Finset.prod_nonneg fun _ _ => (w.scan_bounds _).1

lemma run_norm (a : Fin (m+1)) (b k : ℕ) (x : Tuple Seed (m+1)) :
    ‖w.run a b k x‖ ≤ 1 := by
  rcases w.run_binary a b k x with h|h <;> simp [h]

lemma gain_nonneg (a : Fin (m+1)) (k : ℕ) (x : Tuple Seed (m+1)) : 0 ≤ w.gain a k x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sub_nonneg.mpr (w.scan_bounds _).2)
    (w.run_nonneg _ _ _ _)

lemma run_perm (a : Fin (m+1)) (b k : ℕ) (x : Tuple Seed (m+1))
    (hx : Injective (tags x)) (π : Perm (m+1)) :
    w.run a b k (x ∘ π) = w.run (π a) b k x := by
  refine Finset.prod_congr rfl fun j _ => ?_
  have e : tags (x ∘ π) = tags x ∘ π := rfl
  rw [visit,visit,w.scan_skip_perm,e,missing,missing,walk_perm hx]

lemma gain_perm (a : Fin (m+1)) (k : ℕ) (x : Tuple Seed (m+1))
    (hx : Injective (tags x)) (π : Perm (m+1)) :
    w.gain a k (x ∘ π) = w.gain (π a) k x :=
  Finset.sum_congr rfl fun j _ => by rw [w.scan_skip_perm,w.run_perm _ _ _ _ hx]

lemma run_head (a : Fin (m+1)) (k : ℕ) (x : Tuple Seed (m+1)) :
    w.run a 0 (k+1) x = w.scan (skipAt x a) * w.run a 2 k x := by
  rw [run,Finset.prod_range_succ',mul_comm]
  simp only [visit,missing,mul_zero,zero_add,walk_zero]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show 2*(j+1) = 2+2*j by omega]
  rfl

lemma run_shift (a : Fin (m+1)) (b k : ℕ) (x : Tuple Seed (m+1)) :
    w.run a b k x = w.run (walk (tags x) b a) 0 k x :=
  Finset.prod_congr rfl fun j _ => by simp only [visit,missing,zero_add,walk_add]

lemma sum_shift (b k : ℕ) (x : Tuple Seed (m+1)) :
    ∑ a, w.run a b k x = ∑ a, w.run a 0 k x := by
  refine Eq.trans ?_ (Equiv.sum_comp (walk (tags x) b) (fun a => w.run a 0 k x))
  exact Finset.sum_congr rfl fun _ _ => w.run_shift _ _ _ _

theorem total (k : ℕ) (x : Tuple Seed (m+1)) :
    (∑ a, w.gain a k x) + (∑ a, w.fail a k x) = (m+1 : ℝ) := by
  unfold fail
  rw [w.sum_shift]
  induction k with
  | zero => simp [gain,run]
  | succ k ih =>
    have e (a : Fin (m+1)) : w.gain a (k+1) x =
        w.gain a k x + w.run a 2 k x - w.run a 0 (k+1) x := by
      rw [w.run_head,gain,Finset.sum_range_succ,gain]
      ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,sub_add_cancel,w.sum_shift,ih]
end Window

end Roles
end FinitePoissonSplitting
