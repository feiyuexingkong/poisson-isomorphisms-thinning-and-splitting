module

public import MixLaw

@[expose] public section

/-! # The full-input tests and the mass remaining for proper decisions -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial
variable {n : ℕ} {A B : Window} {p u v : ℝ} {f g : Tuple Seed n → ℝ}

def need (p u : ℝ) := if 0 < u ∧ u < p then p-u else 0

lemma Window.scan_zero (w : Window) (h : w.rate = 0) (z : Tuple Seed n) : w.scan z = 0 := by
  have e := sub_eq_zero.mp h
  simp [scan,gate,e,hit]

lemma Window.scan_one (w : Window) (h : w.rate = 1) (z : Tuple Seed n) : w.scan z = 1 := by
  have l : w.lo = 0 := by unfold Window.rate at h; linarith [w.left,w.right]
  have r : w.hi = 1 := by unfold Window.rate at h; linarith
  unfold Window.scan gate
  rw [l,r]
  exact Set.indicator_of_mem (wrap_range _) _

lemma Window.cancel (w : Window) (hp : 0 < p) (hu : p*w.rate = u) (hf : Observed f) :
    p * (∫ z, w.scan z * f z ∂iid bank n) - u * (∫ z, f z ∂iid bank n) +
      need p u * extra w f = 0 := by
  subst u
  rcases w.positive.eq_or_lt with h|h
  · simp [w.scan_zero h.symm,h.symm,need]
  rcases w.bounded.eq_or_lt with t|t
  · simp [w.scan_one t,t,need]
  have it := EquivariantThinning.Boxes.int_bdd (μ := iid bank n) hf.1 hf.2
  have it' := integral_bdd_mul (μ := iid bank n) w.scan_meas w.scan_norm hf.1 hf.2
  rw [need,ite_eq_left ⟨mul_pos hp h,mul_lt_of_lt_one_right hp t⟩,extra,Window.conditional]
  simp only [sub_mul,one_mul]
  rw [integral_sub it it']
  field_simp [(sub_pos.mpr t).ne']
  ring

lemma Window.conditional_const (w : Window) [NeZero n] (h : w.rate < 1) :
    w.conditional (m := n) (fun _ => 1) = 1 := by
  have it := EquivariantThinning.Boxes.int_bdd (μ := iid bank n) w.scan_meas w.scan_norm
  unfold Window.conditional
  simp only [mul_one]
  rw [integral_sub (integrable_const _) it,w.mean]
  simp [(sub_pos.mpr h).ne']

structure Ends (A B : Window) : Prop where
  left : A.lo = 0
  right : B.hi = 1
  ordered : A.hi ≤ B.lo

def live (A B : Window) (z : Tuple Seed n) := 1 - (A.scan z + B.scan z)

namespace Ends
variable (h : Ends A B)

lemma live_meas (A B : Window) : Measurable (live A B (n := n)) :=
  measurable_const.sub (A.scan_meas.add B.scan_meas)

lemma live_perm (A B : Window) (π : Perm n) (z : Tuple Seed n) :
    live A B (perm π z) = live A B z := by
  simp only [live,perm,Window.scan_perm]

include h

lemma apart (z : Tuple Seed n) : A.scan z = 0 ∨ B.scan z = 0 := by
  unfold Window.scan gate hit
  by_cases ha : wrap (∑ i, tick (z i) (key (tags z))) ∈ Ioc A.lo A.hi
  · have hb : wrap (∑ i, tick (z i) (key (tags z))) ∉ Ioc B.lo B.hi :=
      fun hb => (ha.2.trans h.ordered).not_gt hb.1
    exact Or.inr (Set.indicator_of_notMem hb _)
  · exact Or.inl (Set.indicator_of_notMem ha _)

lemma live_binary (z : Tuple Seed n) : live A B z = 0 ∨ live A B z = 1 := by
  unfold live
  rcases h.apart z with e|e
  · rcases B.scan_binary z with t|t <;> simp [e,t]
  · rcases A.scan_binary z with t|t <;> simp [e,t]

lemma live_nonneg (z : Tuple Seed n) : 0 ≤ live A B z := by
  rcases h.live_binary z with t|t <;> simp [t]

lemma live_zero (w : A.rate+B.rate = 1) (z : Tuple Seed n) : live A B z = 0 := by
  have e : A.hi = B.lo := by unfold Window.rate at w; linarith [h.left,h.right]
  unfold live Window.scan gate hit
  rw [h.left,h.right,← e]
  let x := wrap (∑ i, tick (z i) (key (tags z)))
  have b : 0 < x ∧ x ≤ 1 := wrap_range _
  by_cases u : x ≤ A.hi
  · rw [Set.indicator_of_mem (show x ∈ Ioc 0 A.hi from ⟨b.1,u⟩),
      Set.indicator_of_notMem (show x ∉ Ioc A.hi 1 from fun t => u.not_gt t.1)]
    ring
  · rw [Set.indicator_of_notMem (show x ∉ Ioc 0 A.hi from fun t => u t.2),
      Set.indicator_of_mem (show x ∈ Ioc A.hi 1 from ⟨not_le.mp u,b.2⟩)]
    ring

omit h in
lemma live_law (A B : Window) (hf : Clean f) (hg : g ∈ Tests (Fin n) Seed) :
    (∫ z, live A B z * (f z * g z) ∂iid bank n) =
      (1-(A.rate+B.rate)) * ∫ z, f z * g z ∂iid bank n := by
  have it : Integrable (fun z => f z * g z) (iid bank n) :=
    hf.integrable.mul_bdd hg.1.aestronglyMeasurable (ae_of_all _ hg.2.1)
  have i (w : Window) : Integrable (fun z => w.scan z * (f z * g z)) (iid bank n) :=
    it.bdd_mul w.scan_meas.aestronglyMeasurable (ae_of_all _ w.scan_norm)
  simp only [live,sub_mul,one_mul,add_mul]
  have i' : Integrable (fun z => A.scan z * (f z * g z) + B.scan z * (f z * g z))
      (iid bank n) := (i A).add (i B)
  rw [integral_sub it i',integral_add (i A) (i B),hf.times_gate A hg,
    hf.times_gate B hg]

end Ends

end Roles
end FinitePoissonSplitting
