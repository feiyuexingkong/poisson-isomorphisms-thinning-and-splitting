module

public import ThreeAxis

@[expose] public section

/-!
# Positivity after removing the axes

The three families of interior debits have disjoint supports. Each is
covered by its original mass whenever the product of the other two
means times the first affected count dominates the corresponding mean.
-/

open Real Set Function Filter FinitePoissonSplitting
noncomputable section
namespace PoissonGroups
namespace Three

variable {a b c : ℝ} {m i j k : ℕ} {x : Cell}

lemma line_pos (a : ℝ) (ha : 0 < a) (m j k l : ℕ) (x : Cell) :
    0 ≤ line j k (fun i => cost a m (i+l)) x := by
  unfold line
  split
  · exact cost_pos ha _ _
  exact le_rfl

lemma axis_off (a : ℝ) (hm : 2 ≤ m) (small : x.1 ≤ 1) : axis a m x = 0 := by
  simp [axis,line,cost,show ¬m < x.1 by omega,show ¬m < x.1 + 1 by omega]

lemma axis_wide (a : ℝ) (m : ℕ) (wide : 1 < x.2.1 ∨ 1 < x.2.2) : axis a m x = 0 := by
  have no (j k : ℕ) (hj : j ≤ 1) (hk : k ≤ 1) : x.2 ≠ (j,k) := by
    intro e
    rw [e] at wide
    simp only at wide
    omega
  simp only [axis,line,ite_eq_right (no 0 1 (by decide) le_rfl),
    ite_eq_right (no 1 0 le_rfl (by decide)),ite_eq_right (no 0 0 (by decide) (by decide)),
    ite_eq_right (no 1 1 le_rfl le_rfl),add_zero,sub_zero]

lemma axis_nonneg (ha : 0 < a) (m : ℕ) (ne : x.2 ≠ (0,0)) (nt : x.2 ≠ (1,1)) :
    0 ≤ axis a m x := by
  unfold axis
  rw [show line 0 0 (cost a m) x = 0 from ite_eq_right ne,
    show line 1 1 (fun i => cost a m (i+1)) x = 0 from ite_eq_right nt,sub_zero,sub_zero]
  exact add_nonneg (line_pos _ ha _ _ _ 0 _) (line_pos _ ha _ _ _ 1 _)

lemma axis_available (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (cap : a ≤ (m+1:ℝ) * (b*c)) (x : Cell) :
    0 ≤ base a b c x + axis a m x := by
  rcases x with ⟨i,j,k⟩
  by_cases z : (j,k) = (0,0)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
    simpa [base,axis,line,sub_eq_add_neg] using sub_nonneg.mpr (cost_bound ha m i)
  by_cases t : (j,k) = (1,1)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
    suffices cost a m (i+1) ≤ expTerm a i * (b*c) by
      simpa [base,axis,line,sub_eq_add_neg] using sub_nonneg.mpr this
    rw [cost]
    split
    · next h =>
      have le : (m:ℝ) + 1 ≤ (i:ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ h)
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < i+1 by positivity)
      rw [expTerm_succ,mul_comm a,mul_left_comm ((i:ℝ)+1)]
      exact mul_le_mul_of_nonneg_left (cap.trans (mul_le_mul_of_nonneg_right le
        (mul_pos hb hc).le)) (expTerm_pos ha i).le
    exact (mul_pos (expTerm_pos ha _) (mul_pos hb hc)).le
  exact add_nonneg (base_pos ha hb hc _).le (axis_nonneg ha _ z t)

def cleared (a b c : ℝ) (m : ℕ) : Weight := fun x =>
  base a b c x + axis a m x + axis b m (cycle x) + axis c m (cycle (cycle x))

lemma cleared_rotate (a b c : ℝ) (m : ℕ) (x : Cell) :
    cleared a b c m x = cleared b c a m (cycle x) := by
  simp only [cleared,base,cycle,Equiv.coe_fn_mk]
  ring

lemma cleared_margins (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (m : ℕ) :
    Margins (cleared a b c m) a b c :=
  (((base_margins ha hb hc).add (axis_neutral ha m)).add (axis_neutral hb m).cycle).add
    (axis_neutral hc m).cycle.cycle

structure Size (a b c : ℝ) (m : ℕ) : Prop where
  m2 : 2 ≤ m
  pa : 0 < a
  pb : 0 < b
  pc : 0 < c
  capA : a ≤ (m+1:ℝ) * (b*c)
  capB : b ≤ (m+1:ℝ) * (c*a)
  capC : c ≤ (m+1:ℝ) * (a*b)

lemma Size.rotate (h : Size a b c m) : Size b c a m :=
  ⟨h.m2,h.pb,h.pc,h.pa,h.capB,h.capC,h.capA⟩

lemma cleared_high (a b c : ℝ) (m : ℕ) (h : 1 < x.1) :
    cleared a b c m x = base a b c x + axis a m x := by
  rw [cleared,axis_wide b m (x := cycle x) (.inr h),
    axis_wide c m (x := cycle (cycle x)) (.inl h),add_zero,add_zero]

lemma Size.nonneg_high (h : Size a b c m) (hx : 1 < x.1) :
    0 ≤ cleared a b c m x := by
  rw [cleared_high _ _ _ _ hx]
  exact axis_available h.pa h.pb h.pc h.capA x

lemma Size.nonneg (h : Size a b c m) (x : Cell) : 0 ≤ cleared a b c m x := by
  by_cases hi : 1 < x.1
  · exact h.nonneg_high hi
  by_cases hj : 1 < x.2.1
  · rw [cleared_rotate]
    exact h.rotate.nonneg_high hj
  by_cases hk : 1 < x.2.2
  · rw [cleared_rotate,cleared_rotate]
    exact h.rotate.rotate.nonneg_high hk
  rw [cleared,axis_off a h.m2 (not_lt.mp hi),axis_off b h.m2 (x := cycle x) (not_lt.mp hj),
    axis_off c h.m2 (x := cycle (cycle x)) (not_lt.mp hk),add_zero,add_zero,add_zero]
  exact (base_pos h.pa h.pb h.pc x).le

lemma axis_low (a : ℝ) (low : total x ≤ m) : axis a m x = 0 := by
  have hi : x.1 ≤ m := by unfold total at low; omega
  by_cases h : x.1 + 1 ≤ m
  · simp [axis,line,cost,not_lt.mpr h,not_lt.mpr hi]
  have e : x.2 = (0,0) := by
    unfold total at low
    exact Prod.ext (show x.2.1 = 0 by omega) (show x.2.2 = 0 by omega)
  simp [axis,line,cost,e,not_lt.mpr hi]

lemma cleared_low (a b c : ℝ) (low : total x ≤ m) :
    cleared a b c m x = base a b c x := by
  have e (y) (hy : total y ≤ m) : total (cycle y) ≤ m := by rwa [cycle_total]
  rw [cleared,axis_low a low,axis_low b (e _ low),axis_low c (e _ (e _ low)),
    add_zero,add_zero,add_zero]

lemma cleared_axis (a b c : ℝ) (hm : 2 ≤ m) (hi : m < i) :
    cleared a b c m (i,0,0) = 0 := by
  rw [cleared_high _ _ _ _ (x := (i,0,0)) (show 1 < i by omega)]
  simp [axis,line,base,cost,hi]

def Proper (x : Cell) :=
  first x < total x ∧ second x < total x ∧ third x < total x

lemma cleared_proper (a b c : ℝ) (hm : 2 ≤ m) (hi : m < total x) (bad : ¬ Proper x) :
    cleared a b c m x = 0 := by
  rcases x with ⟨i,j,k⟩
  simp only [Proper,first,second,third,total] at hi bad
  have axis : (j = 0 ∧ k = 0) ∨ (k = 0 ∧ i = 0) ∨ (i = 0 ∧ j = 0) := by omega
  rcases axis with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cleared_axis a b c hm (by omega)
  · rw [cleared_rotate]
    exact cleared_axis b c a hm (i := j) (by omega)
  rw [cleared_rotate,cleared_rotate]
  exact cleared_axis c a b hm (i := k) (by omega)

def Edge (m : ℕ) (x : Cell) := 0 < x.1 ∧
  ((m < x.2.1 ∧ x.2.2 = 0) ∨ (x.2.1 = 0 ∧ m < x.2.2))

lemma Size.reserve (h : Size a b c m) (hx : Edge m x) :
    base a b c x ≤ cleared a b c m x := by
  have hm := h.m2
  unfold Edge at hx
  have nz : x.2 ≠ (0,0) := by
    intro e
    rw [e] at hx
    simp at hx
  have nt : x.2 ≠ (1,1) := by
    intro e
    rw [e] at hx
    simp at hx
  have nb : (cycle x).2 ≠ (0,0) := fun e =>
    (Nat.ne_of_gt hx.1) (congrArg Prod.snd e)
  have nc : (cycle (cycle x)).2 ≠ (0,0) := fun e =>
    (Nat.ne_of_gt hx.1) (congrArg Prod.fst e)
  have tb : (cycle x).2 ≠ (1,1) := fun e => by
    have he : x.2.2 = 1 := congrArg Prod.fst e
    omega
  have tc : (cycle (cycle x)).2 ≠ (1,1) := fun e => by
    have he : x.2.1 = 1 := congrArg Prod.snd e
    omega
  unfold cleared
  exact le_trans (le_add_of_nonneg_right (axis_nonneg h.pa _ nz nt)) (le_trans
    (le_add_of_nonneg_right (axis_nonneg h.pb _ nb tb))
    (le_add_of_nonneg_right (axis_nonneg h.pc _ nc tc)))

end Three
end PoissonGroups
