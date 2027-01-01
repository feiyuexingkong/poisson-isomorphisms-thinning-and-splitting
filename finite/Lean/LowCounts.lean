module

public import LowLayout
public import Least

@[expose] public section

/-! # The low cells used at the minimum -/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Arms

variable {a b : ℝ} {i j n : ℕ}

def p (a b : ℝ) := P a b 2
def u (a b : ℝ) := exp a + exp b - 2 - (a+b)
def w (a b : ℝ) := p a b - u a b
def D (a b : ℝ) := Q a b 2 - p a b
def d (a b : ℝ) := max 0 (gap a b - D a b)
def e (a b : ℝ) := max 0 (D a b - gap a b)

lemma d_nonneg (a b : ℝ) : 0 ≤ d a b := le_max_left _ _
lemma e_nonneg (a b : ℝ) : 0 ≤ e a b := le_max_left _ _

lemma balance (a b : ℝ) : gap a b - d a b + e a b = D a b := by
  unfold d e
  rcases le_total (gap a b) (D a b) with h|h
  · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
    ring

def q4 (a b : ℝ) (z : ℕ → ℝ) := Q a b 4 - z 7
def r4 (a b : ℝ) (z : ℕ → ℝ) := Q b a 4 - z 9
def r3 (a b : ℝ) (z : ℕ → ℝ) := Q b a 3 - (z 6 + z 7 + z 8)
def q3 (a b : ℝ) (z : ℕ → ℝ) := P a b 4 - gap a b - r3 a b z
def t32 (a b : ℝ) (z : ℕ → ℝ) := P a b 5 - q4 a b z - r4 a b z

def corner (a b : ℝ) (z : ℕ → ℝ) : Table
  | 0,0 => 1
  | 1,0 => 1 + (a+b) - exp b
  | 0,1 => exp b - 1
  | 2,0 => u a b
  | 1,1 => w a b
  | 1,2 => P a b 3 - (w a b - d a b + e a b)
  | 2,1 => w a b - d a b + e a b
  | 2,2 => gap a b
  | 1,3 => r3 a b z
  | 3,1 => q3 a b z
  | 1,4 => r4 a b z
  | 4,1 => q4 a b z
  | 3,2 => t32 a b z
  | _,_ => 0

def total (a b : ℝ) (z : ℕ → ℝ) : Table := fun i j =>
  corner a b z i j + table L a b z i j

lemma small (hi : i+j ≤ 5) (a b : ℝ) (z : ℕ → ℝ) :
    total a b z i j = corner a b z i j := by rw [total,low hi,add_zero]

lemma large (hi : 5 < i+j) (a b : ℝ) (z : ℕ → ℝ) :
    corner a b z i j = 0 := by
  unfold corner
  split <;> first | rfl | omega

lemma corner_high (hi : 5 ≤ i ∨ 5 ≤ j) (a b : ℝ) (z : ℕ → ℝ) :
    corner a b z i j = 0 := by
  unfold corner
  split <;> first | rfl | omega

lemma off (hn : 5 < n) (a b : ℝ) (z : ℕ → ℝ) :
    diag (corner a b z) n = 0 := by
  refine Finset.sum_eq_zero ?_
  intro i hi
  rw [Finset.mem_range] at hi
  exact large (by omega) _ _ _

lemma diagonal (T : Plan a b L) (n : ℕ) : diag (total a b T.z) n = P a b n := by
  by_cases hn : 5 < n
  · unfold total
    rw [diag_add,off hn,zero_add,T.diagonal hn]
  simp only [diag]
  rw [Finset.sum_congr (g := fun i => corner a b T.z i (n-i)) rfl
    (fun i hi => small (by rw [Finset.mem_range] at hi; omega) _ _ _)]
  have eq : P a b 0 = 1 := expTerm_zero _
  have eq' : P a b 1 = a+b := expTerm_one _
  interval_cases n <;> norm_num [Finset.sum_range_succ,corner,q3,t32,w,p,eq,eq']
  ring

lemma even_law (a b : ℝ) (z : ℕ → ℝ) :
    HasSum (diag (evenTable (total a b z))) (cosh a * cosh b) := by
  have point : evenTable (total a b z) = evenTable (corner a b z) := by
    funext i j
    have r := no_even a b z i j
    unfold evenTable at *
    rw [total,add_mul,add_mul,r,add_zero]
  rw [point]
  have h : HasSum (diag (evenTable (corner a b z)))
      (∑ n ∈ Finset.range 6, diag (evenTable (corner a b z)) n) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [Finset.mem_range] at hn
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [evenTable,large (by omega),zero_mul,zero_mul]
  convert h using 1
  norm_num [Finset.sum_range_succ,diag,evenTable,corner,eps,u,gap]
  ring

lemma low_row (T : Plan a b L) (i : ℕ) (hi : i ≤ 4) (ne : i ≠ 1) :
    HasSum (total a b T.z i)
      ((∑ j ∈ Finset.range 6, corner a b T.z i j) + spread L.cut L.h i T.z) := by
  have r := T.row ne
  rw [ite_eq_right (show ¬ L.cut ≤ i by change ¬5 ≤ i; omega)] at r
  have q : HasSum (corner a b T.z i) (∑ j ∈ Finset.range 6, corner a b T.z i j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [Finset.mem_range] at hj
    exact large (by omega) _ _ _
  exact q.add r

lemma low_col (T : Plan a b L) (j : ℕ) (hj : j ≤ 4) (ne : j ≠ 1) :
    HasSum (fun i => total a b T.z i j)
      ((∑ i ∈ Finset.range 6, corner a b T.z i j) + spread L.cut L.g j T.z) := by
  have r := T.col ne
  rw [ite_eq_right (show ¬ L.cut ≤ j by change ¬5 ≤ j; omega)] at r
  have q : HasSum (fun i => corner a b T.z i j) (∑ i ∈ Finset.range 6, corner a b T.z i j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [Finset.mem_range] at hi
    exact large (by omega) _ _ _
  exact q.add r

lemma row (T : Plan a b L) (i : ℕ) (ne : i ≠ 1) (ne' : i ≠ 3) :
    HasSum (total a b T.z i) (Q a b i) := by
  by_cases hi : i ≤ 4
  · have r := low_row T i hi ne
    rw [spread_h hi] at r
    have y := balance a b
    unfold D at y
    convert r using 1
    interval_cases i <;> first | omega |
      norm_num [Finset.sum_range_succ,corner,q4,w]
    all_goals first | exact (by rw [Q,expTerm_zero];ring) | linarith
  have r := T.row ne
  rw [ite_eq_left (show L.cut ≤ i by change 5 ≤ i; omega)] at r
  exact r.congr_fun fun j => by rw [total,corner_high (by omega),zero_add]

lemma col (T : Plan a b L) (j : ℕ) (ne : j ≠ 1) (ne' : j ≠ 2) :
    HasSum (fun i => total a b T.z i j) (Q b a j) := by
  by_cases hj : j ≤ 4
  · have r := low_col T j hj ne
    rw [spread_g hj] at r
    convert r using 1
    interval_cases j <;> first | omega |
      norm_num [Finset.sum_range_succ,corner,r4,r3,u]
    rw [Q,expTerm_zero]; ring
  have r := T.col ne
  rw [ite_eq_left (show L.cut ≤ j by change 5 ≤ j; omega)] at r
  exact r.congr_fun fun i => by rw [total,corner_high (by omega),zero_add]

lemma margins (ha : 0 < a) (hb : 0 < b) (T : Plan a b L)
    (c : ∀ i j, 0 ≤ corner a b T.z i j) : Trial.Margins a b (total a b T.z) := by
  have nn (i j : ℕ) : 0 ≤ total a b T.z i j := add_nonneg (c _ _) (T.entry_nonneg _ _)
  have dc (n : ℕ) : diag (trans (total a b T.z)) n = P b a n := by
    unfold Arms.trans
    rw [diag_flip,diagonal,P,P,add_comm a b]
  exact four_closure ha hb ⟨nn,diagonal T,row T,by decide⟩
    ⟨fun i j => nn j i,dc,col T,by decide⟩ (even_law _ _ _)

end Minimum
end FinitePoissonSplitting
