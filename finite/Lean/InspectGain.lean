module

public import InspectMean
public import TrialIntegral

@[expose] public section

/-! # The successful candidate law and the law on its complement -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial
variable {m n : ℕ} {e : Port (m+1) n} {a : Fin (m+1)} {k : ℕ}
    {f : Tuple Seed n → ℝ}

def Protected (m : ℕ) (i : Fin n) (f : Tuple Seed n → ℝ) :=
  ∀ z (q : Key) u, q.1 = m → f (put z (i,q) u) = f z

lemma Protected.mul {g : Tuple Seed n → ℝ} {i : Fin n}
    (hf : Protected m i f) (hg : Protected m i g) :
    Protected m i (fun x => f x * g x) :=
  fun z q u h => congrArg₂ (· * ·) (hf z q u h) (hg z q u h)

lemma Protected.of_omits {i : Fin n} (h : Omits i f) : Protected m i f :=
  fun z _ u _ => h _ _ fun _ j => put_ne j z u

lemma norm_product {x y : ℝ} (h : ‖x‖ ≤ 1) (k : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul h k (norm_nonneg _) zero_le_one).trans (by simp)

lemma omission (e : Port (m+1) n) (a : Fin (m+1)) (r : Tuple Seed m → ℝ) :
    Omits (e a) (fun z => r (skipAt (z ∘ e) a)) :=
  proj_omits (r := r) (a.succAboveEmb.trans e)
    (fun i => e.injective.ne (a.succAbove_ne i))

def geom (r : ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, r^i

lemma geom_balance (r : ℝ) (k : ℕ) : geom r k * (1-r) = 1-r^k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    unfold geom at *
    rw [Finset.sum_range_succ,pow_succ]
    linarith

namespace Window
variable (w : Window)

lemma avoid_norm (z : Tuple Seed n) : ‖1 - w.scan z‖ ≤ 1 := by
  rcases w.scan_binary z with h|h <;> simp [h]

lemma avoid_meas : Measurable (fun x : Tuple Seed n => 1-w.scan x) :=
  measurable_const.sub w.scan_meas

lemma gain_seen (hk : 2*k ≤ m+1) (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1)
    (hf : Protected m (e a) f) :
    (∫ z, w.gain a k (z ∘ e) * f z ∂iid bank n) =
      geom w.rate k * ∫ z, (1 - w.scan (skipAt (z ∘ e) a)) * f z ∂iid bank n := by
  let g (z : Tuple Seed n) := (1 - w.scan (skipAt (z ∘ e) a)) * f z
  have mg : Measurable g :=
    (w.avoid_meas.comp (proj_meas (a.succAboveEmb.trans e))).mul mf
  have bg (z) : ‖g z‖ ≤ 1 := norm_product (w.avoid_norm _) (bf z)
  have hg : Protected m (e a) g :=
    (Protected.of_omits (omission e a (fun y => 1-w.scan y))).mul hf
  have e' (z : Tuple Seed n) : w.gain a k (z ∘ e) * f z =
      ∑ j ∈ Finset.range k, w.run a 2 j (z ∘ e) * g z := by
    rw [gain,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by unfold g; ring
  simp_rw [e']
  have it (j) (_ : j ∈ Finset.range k) :
      Integrable (fun z => w.run a 2 j (z ∘ e) * g z) (iid bank n) :=
    integral_bdd_mul ((w.run_meas a 2 j).comp (proj_meas e))
      (fun _ => w.run_norm _ _ _ _) mg bg
  rw [integral_finsetSum _ it,geom,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  exact w.run_integral (a := a) (e := e) (b := 2) (k := j) (by omega) mg bg
    (shield_one (by decide) (fun i hi => by omega) hg)

lemma gain_other (hk : 2*k ≤ m+1) (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1)
    {c d : Fin (m+1)} (ne : c ≠ d) (hc : Protected m (e c) f) (hd : Protected m (e d) f) :
    (∫ z, w.gain a k (z ∘ e) * f z ∂iid bank n) =
      (1-w.rate^k) * ∫ z, f z ∂iid bank n := by
  let r (j b : ℕ) (z : Tuple Seed n) := w.run a b j (z ∘ e) * f z
  have it (j b) : Integrable (r j b) (iid bank n) :=
    integral_bdd_mul ((w.run_meas a b j).comp (proj_meas e))
      (fun _ => w.run_norm _ _ _ _) mf bf
  have u (j b : ℕ) (hj : j ≤ k) :
      (∫ z, r j b z ∂iid bank n) = w.rate^j * ∫ z, f z ∂iid bank n :=
    w.run_integral (a := a) (e := e) (b := b) (k := j) (by omega) mf bf (shield_two ne hc hd)
  have e' (z : Tuple Seed n) : w.gain a k (z ∘ e) * f z =
      ∑ j ∈ Finset.range k, (r j 2 z - r (j+1) 0 z) := by
    rw [gain,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by unfold r; rw [w.run_head]; ring
  simp_rw [e']
  have it' (j) (_ : j ∈ Finset.range k) : Integrable (fun z => r j 2 z - r (j+1) 0 z)
      (iid bank n) := (it j 2).sub (it (j+1) 0)
  rw [integral_finsetSum _ it',← geom_balance,geom,
    Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [integral_sub (it j 2) (it (j+1) 0),u j 2 (by omega),u (j+1) 0 hj',pow_succ]
  ring

end Window

end Roles
end FinitePoissonSplitting
