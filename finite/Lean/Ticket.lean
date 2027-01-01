module

public import InspectPorts

@[expose] public section

/-! # One reserved trial in an arbitrary proper cell -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial

variable {m n j : ℕ} {e : Port m n} {d : Port j n} {u c : ℝ}

def rounds (m : ℕ) := (m+1)/2
lemma rounds_bound (m : ℕ) : 2 * rounds m ≤ m+1 := by unfold rounds; omega

def chance (r : ℝ) (m : ℕ) := if 0 < r ∧ r < 1 then 1-r^rounds m else 1

lemma chance_positive {r : ℝ} (h : 1 ≤ m) : 0 < chance r m := by
  unfold chance
  split
  · next hr => exact sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 (by unfold rounds; omega))
  · exact zero_lt_one

lemma chance_bound {r : ℝ} : chance r m ≤ 1 := by
  unfold chance
  split
  · next hr => exact sub_le_self _ (pow_nonneg hr.1.le _)
  · exact le_rfl

def Window.conditional (w : Window) (f : Tuple Seed m → ℝ) :=
  (∫ x, (1-w.scan x) * f x ∂iid bank m) / (1-w.rate)

def Observed (f : Tuple Seed m → ℝ) := Measurable f ∧ ∀ z, ‖f z‖ ≤ 1

def See (e : Port m n) (f : Tuple Seed m → ℝ) (z : Tuple Seed n) := f (z ∘ e)

def LossLaw (g : Tuple Seed n → ℝ) (e : Port m n) (r : ℝ) :=
  ∀ f : Tuple Seed m → ℝ, Observed f →
    Moment (iid bank n) (See e f) g (r * ∫ x, f x ∂iid bank m)

structure Ticket (e : Port m n) (d : Port j n) (w : Window) (u c : ℝ) where
  win : Tuple Seed n → ℝ
  lose : Slot n → Tuple Seed n → ℝ
  wins : Clean win
  losses : ∀ k, Clean (lose k)
  balance : ∀ k z, Injective (tags z) →
    (∑ π : Perm n, win (perm π z)) + (∑ π : Perm n, lose k (perm π z)) = num n * c
  own : ∀ f : Tuple Seed m → ℝ, Observed f →
    Moment (iid bank n) (See e f) win (u * w.conditional f)
  other : LossLaw win d u
  left : ∀ k, Proper k → LossLaw (lose k) ((initial n).port k) (c-u)
  right : ∀ k, Proper k → LossLaw (lose k) ((terminal n).port k) (c-u)

lemma Clean.integral {r : ℝ} {g : Tuple Seed n → ℝ} (h : Clean g)
    {f : Tuple Seed m → ℝ} (hf : Observed f)
    (l : (∫ z, g z * f (z ∘ e) ∂iid bank n) = r) :
    Moment (iid bank n) (See e f) g r :=
  ⟨h.integrable.mul_bdd (hf.1.comp (proj_meas e)).aestronglyMeasurable
    (ae_of_all _ fun _ => hf.2 _),l⟩

namespace Ticket
variable {w : Window}

def empty (e : Port m n) (d : Port j n) (w : Window) : Ticket e d w 0 0 := by
  refine ⟨fun _ => 0,fun _ _ => 0,Clean.const le_rfl,fun _ => Clean.const le_rfl,
    by simp,?_,?_,?_,?_⟩
  · intro f hf
    exact (Clean.const le_rfl).integral hf (by simp)
  · intro f hf
    exact (Clean.const le_rfl).integral hf (by simp)
  · intro k _ f hf
    exact (Clean.const le_rfl).integral hf (by simp)
  · intro k _ f hf
    exact (Clean.const le_rfl).integral hf (by simp)

def inspected (ad : Apart e d) (hm : 2 ≤ m) (hj : 0 < j)
    (hr : w.rate < 1) (hc : 0 ≤ c) : Ticket e d w (c * (1-w.rate^rounds m)) c := by
  let E := extendPort ad hj
  have mn : m < n := by
    have h := Fintype.card_le_of_injective E E.injective
    simp only [Fintype.card_fin] at h
    omega
  let T := stretch mn
  let a := Fin.last m
  let k := rounds m
  let W (x : Tuple Seed n) := c * w.gain a k (x ∘ E)
  let L (i : Slot n) (x : Tuple Seed n) := c * w.fail (anchor hm i) k (x ∘ T)
  have cw : Clean W := (w.clean_gain E a k).scale hc
  have cl (i : Slot n) : Clean (L i) := (w.clean_run T (anchor hm i) 1 k).scale hc
  have loss {j : ℕ} (i : Slot n) (v : Port j n) (h : Clear T (anchor hm i) v) :
      LossLaw (L i) v (c-c*(1-w.rate^k)) := by
    intro f hf
    refine (cl i).integral hf ?_
    simp only [L,mul_assoc,integral_const_mul]
    rw [w.fail_integral T _ (rounds_bound m) h hf.1 hf.2]
    ring
  refine ⟨W,L,cw,cl,?_,?_,?_,fun i hi => loss i _ (clear_left hm mn hi),
    fun i hi => loss i _ (clear_right hm mn hi)⟩
  · intro i z hz
    simp only [W,L,← Finset.mul_sum,← mul_add,w.orbit_total hz E T a (anchor hm i) k]
    exact mul_comm _ _
  · intro f hf
    have he : ∀ i, e i ≠ E a := by
      intro i
      change e i ≠ extendPort ad hj (Fin.last m)
      rw [extendPort,appendEnd_last]
      exact ad _ _
    have ho : Protected m (E a) (fun x => f (x ∘ e)) :=
      Protected.of_omits (proj_omits e he)
    refine cw.integral hf ?_
    simp only [W,mul_assoc,integral_const_mul]
    rw [w.gain_seen (k := k) (f := fun x => f (x ∘ e)) (rounds_bound m) (hf.1.comp (proj_meas e)) (fun _ => hf.2 _) ho]
    have ep (z : Tuple Seed n) : skipAt (z ∘ E) a = z ∘ e := extendPort_skip ad hj z
    simp only [ep]
    have proj := Correction.proj_integral (ν := bank) e (w.avoid_meas.mul hf.1)
    change (∫ z, (1-w.scan (z ∘ e)) * f (z ∘ e) ∂iid bank n) =
      ∫ z, (1-w.scan z) * f z ∂iid bank m at proj
    unfold k
    rw [proj,Window.conditional,← geom_balance]
    field_simp [(sub_pos.mpr hr).ne']
  · intro f hf
    let b : Fin m := ⟨0,by omega⟩
    let t : Fin m := ⟨1,by omega⟩
    have ne : b.castSucc ≠ t.castSucc := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    have hp (i : Fin m) : Protected m (E i.castSucc) (fun x => f (x ∘ d)) := by
      apply Protected.of_omits
      refine proj_omits d fun l => ?_
      change d l ≠ extendPort ad hj _
      rw [extendPort,appendEnd_castSucc]
      exact ad.symm _ _
    refine cw.integral hf ?_
    simp only [W,mul_assoc,integral_const_mul]
    rw [w.gain_other (k := k) (a := a) (f := fun x => f (x ∘ d)) (rounds_bound m) (hf.1.comp (proj_meas d)) (fun _ => hf.2 _) ne
      (hp b) (hp t), Correction.proj_integral d hf.1]

def reserve (ad : Apart e d) (hu : 0 ≤ u)
    (h : 0 < u → 2 ≤ m ∧ 0 < j ∧ 0 < w.rate ∧ w.rate < 1) :
    Ticket e d w u (u/chance w.rate m) := by
  by_cases h0 : u = 0
  · rw [h0,zero_div]
    exact empty _ _ _
  obtain ⟨hm,hj,r,s⟩ := h (lt_of_le_of_ne hu (Ne.symm h0))
  have p := chance_positive (r := w.rate) (show 1 ≤ m by omega)
  rw [chance,ite_eq_left ⟨r,s⟩] at p ⊢
  have v := inspected ad hm hj s (div_nonneg hu p.le)
  rw [div_mul_cancel₀ u p.ne'] at v
  exact v

end Ticket

end Roles
end FinitePoissonSplitting
