module

public import ComponentCount

@[expose] public section

/-! # Component bounds between two real windows -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Oscillation


variable {s : Set ℝ} {L H β : ℝ} {κ : ℝ → ℝ}

structure Window (κ : ℝ → ℝ) (L H : ℝ) : Prop where
  left : 2 ≤ L
  ord : L ≤ H
  bounds : ∀ x ∈ Icc L H, x ≤ κ x ∧ κ x ≤ x + 2
  cont : ContinuousOn κ (Icc L H)
  mono : MonotoneOn κ (Icc L H)

lemma Window.upper (W : Window κ L H)
    (pre : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → y < L → Icc x y ⊆ s)
    (post : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → H < x → Icc x y ⊆ s)
    (inside : ∀ x ∈ Icc L H, ∀ y ∈ Icc L H, x ∈ s → y ∈ s → x ≤ y →
      ⌊κ x⌋₊ = ⌊κ y⌋₊ → Icc x y ⊆ s) :
    (components s).Finite ∧ (count s : ℝ) ≤ H-L+6 := by
  let f (x : ℝ) := if x < L then 0 else if H < x then 1 else ⌊κ x⌋₊ + 2 - ⌊L⌋₊
  have q : ⌊L⌋₊ ≤ ⌊H+2⌋₊ := Nat.floor_mono (by linarith [W.ord])
  have endpoints (x : ℝ) (hx : x ∈ Icc L H) :
      ⌊L⌋₊ ≤ ⌊κ x⌋₊ ∧ ⌊κ x⌋₊ ≤ ⌊H+2⌋₊ := by
    obtain ⟨p,r⟩ := W.bounds x hx
    exact ⟨Nat.floor_mono (hx.1.trans p),Nat.floor_mono (by linarith [hx.2])⟩
  have b : ∀ x ∈ s, f x < ⌊H+2⌋₊ + 3 - ⌊L⌋₊ := by
    intro x _
    unfold f
    split
    · omega
    rename_i hl
    split
    · omega
    rename_i hr
    have := endpoints x ⟨le_of_not_gt hl,le_of_not_gt hr⟩
    omega
  have e (x : ℝ) (hx : x ∈ s) (y : ℝ) (hy : y ∈ s) (xy : x ≤ y) (eq : f x = f y) :
      connectedComponentIn s x = connectedComponentIn s y := by
    apply same_component _ xy
    by_cases l : y < L
    · exact pre x hx y hy xy l
    by_cases r : H < x
    · exact post x hx y hy xy r
    have lx : L ≤ x := by
      by_contra! bad
      simp only [f,ite_eq_left bad,ite_eq_right l] at eq
      split at eq
      · omega
      rename_i h
      have := endpoints y ⟨le_of_not_gt l,le_of_not_gt h⟩
      omega
    have tx : x ∈ Icc L H := ⟨lx,le_of_not_gt r⟩
    have ex := endpoints x tx
    have ry : y ≤ H := by
      by_contra! bad
      simp only [f,ite_eq_right lx.not_gt,ite_eq_right l,ite_eq_right r,ite_eq_left bad] at eq
      omega
    have ty : y ∈ Icc L H := ⟨le_of_not_gt l,ry⟩
    have ey := endpoints y ty
    refine inside x tx y ty hx hy xy ?_
    simp only [f,ite_eq_right lx.not_gt,ite_eq_right l,ite_eq_right r,ite_eq_right ry.not_gt] at eq
    omega
  obtain ⟨fin,cn⟩ := labels f b e
  refine ⟨fin, (Nat.cast_le.mpr cn).trans ?_⟩
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith [Nat.floor_le (show 0 ≤ H+2 by linarith [W.ord,W.left]),Nat.lt_floor_add_one L]


lemma Window.lower (W : Window κ L H) (fin : (components s).Finite)
    (lb : 0 < β) (ub : β < 1)
    (yes : ∀ x ∈ Icc L H, ∀ n : ℕ, κ x = n → x ∈ s)
    (no : ∀ x ∈ Icc L H, ∀ n : ℕ, κ x = n + β → x ∉ s) :
    H-L-6 ≤ (count s : ℝ) := by
  classical
  let T := Finset.Icc (⌊L⌋₊+3) (⌊H⌋₊-1)
  have hl := W.bounds L (left_mem_Icc.mpr W.ord)
  have hh := W.bounds H (right_mem_Icc.mpr W.ord)
  have run (n : ℕ) (hn : n ∈ T) : κ L ≤ n ∧ (n:ℝ)+β ≤ κ H := by
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hn
    have d : (⌊L⌋₊:ℝ)+3 ≤ (n:ℝ) := by exact_mod_cast l
    have g : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by push_cast; linarith [W.left,W.ord] : (↑(1:ℕ):ℝ) ≤ H)
    have w : n+1 ≤ ⌊H⌋₊ := by omega
    have f : (n:ℝ)+1 ≤ (⌊H⌋₊:ℝ) := by exact_mod_cast w
    constructor <;> linarith [Nat.lt_floor_add_one L,
      Nat.floor_le (show 0 ≤ H by linarith [W.left,W.ord])]
  have surj := intermediate_value_Icc W.ord W.cont
  have start (n : ℕ) (hn : n ∈ T) : ∃ x ∈ Icc L H, κ x = n := by
    obtain ⟨l,r⟩ := run n hn
    exact surj ⟨l,by linarith⟩
  choose! f hf ef using start
  have hits (n : ℕ) (hn : n ∈ T) : f n ∈ s := yes _ (hf n hn) n (ef n hn)
  have sep (n : ℕ) (hn : n ∈ T) (m : ℕ) (hm : m ∈ T) (nm : n < m) :
      ∃ z, f n ≤ z ∧ z ≤ f m ∧ z ∉ s := by
    obtain ⟨l,r⟩ := run n hn
    obtain ⟨z,hz,ez⟩ := surj (show (n:ℝ)+β ∈ Icc (κ L) (κ H) from ⟨by linarith,r⟩)
    refine ⟨z,?_,?_,no z hz n ez⟩
    · by_contra! bad
      linarith [W.mono hz (hf n hn) bad.le,ef n hn]
    by_contra! bad
    have d : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast nm
    linarith [W.mono (hf m hm) hz bad.le,ef m hm]
  have z := lower_labels fin T f hits sep
  unfold T at z
  rw [Nat.card_Icc] at z
  have q : ⌊H⌋₊ ≤ count s + ⌊L⌋₊ + 3 := by omega
  have w : (⌊H⌋₊:ℝ) ≤ (count s:ℝ) + ⌊L⌋₊ + 3 := by exact_mod_cast q
  linarith [Nat.lt_floor_add_one H,Nat.floor_le (show 0 ≤ L by linarith [W.left])]

end Oscillation
end FinitePoissonSplitting
