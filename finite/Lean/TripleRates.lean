module

public import PairTypes

@[expose] public section

/-!
# Choosing between two tested pairs on a triple

The two candidates have types i and j. The allocation matrix has
entries adding to 2N for each pair of opposite orientations. We can
therefore average over just the permutations of the input. The only
denominator in the orientation step is the mass of the second type.
-/
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {α β N : ℝ} {A B : Fin 3 → ℝ}

def avg (α β : ℝ) (f : Fin 3 → ℝ) := ∑ i, freq α β i * f i

lemma avg_three (α β : ℝ) (f : Fin 3 → ℝ) :
    avg α β f = α*f 0 + β*f 1 + (1-α-β)*f 2 := by
  unfold avg
  rw [Fin.sum_univ_three]
  rfl

structure Contest (α β N : ℝ) (A B : Fin 3 → ℝ) : Prop where
  pos : 0 < N
  mid : 0 < β
  left : ∀ i, 0 ≤ A i
  right : ∀ i, 0 ≤ B i
  both : ∀ i, 0 < A i + B i
  total : avg α β A + avg α β B = N
  loA : α*N ≤ A 0 + B 0
  hiA : A 0 + B 0 ≤ (α+2*β)*N
  loR : (1+α-β)*N ≤ A 2 + B 2
  hiR : A 2 + B 2 ≤ (1+α+β)*N

def orient (N x y : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0 => three N x 0
  | 1 => three (2*N-x) N (2*N-y)
  | 2 => three (2*N) y N

lemma orient_opposite (N x y : ℝ) (i j : Fin 3) :
    orient N x y i j + orient N x y j i = 2*N := by
  fin_cases i <;> fin_cases j <;> norm_num [orient,three] <;> ring

def contestMass (α β N : ℝ) (A B : Fin 3 → ℝ) :=
  orient N ((A 0+B 0-α*N)/β) ((A 2+B 2-(1+α-β)*N)/β)

def send (α β N : ℝ) (A B C : Fin 3 → ℝ) (i j : Fin 3) :=
  (C i / (A i+B i)) * contestMass α β N A B i j

namespace Contest
variable (h : Contest α β N A B)

include h

lemma nonneg (i j : Fin 3) : 0 ≤ contestMass α β N A B i j := by
  have p := h.pos
  have l := div_nonneg (sub_nonneg.mpr h.loA) h.mid.le
  have r := div_nonneg (sub_nonneg.mpr h.loR) h.mid.le
  have L : 0 ≤ 2*N - (A 0+B 0-α*N)/β :=
    sub_nonneg.mpr ((div_le_iff₀ h.mid).mpr (by linarith [h.hiA]))
  have R : 0 ≤ 2*N - (A 2+B 2-(1+α-β)*N)/β :=
    sub_nonneg.mpr ((div_le_iff₀ h.mid).mpr (by linarith [h.hiR]))
  fin_cases i <;> fin_cases j
  · exact p.le
  · exact l
  · exact le_rfl
  · exact L
  · exact p.le
  · exact R
  · exact (mul_pos (by norm_num : (0:ℝ) < 2) p).le
  · exact r
  · exact p.le

lemma mean (i : Fin 3) : avg α β (contestMass α β N A B i) = A i + B i := by
  let x := (A 0+B 0-α*N)/β
  let y := (A 2+B 2-(1+α-β)*N)/β
  have a : β*x = A 0+B 0-α*N := mul_div_cancel₀ _ h.mid.ne'
  have b : β*y = A 2+B 2-(1+α-β)*N := mul_div_cancel₀ _ h.mid.ne'
  have w := h.total
  rw [avg_three,avg_three] at w
  change avg α β (orient N x y i) = _
  rw [avg_three]
  fin_cases i
  · change α*N + β*x + (1-α-β)*0 = A 0+B 0
    linarith
  · change α*(2*N-x) + β*N + (1-α-β)*(2*N-y) = A 1+B 1
    apply mul_left_cancel₀ h.mid.ne'
    linarith [congrArg (α * ·) a,congrArg ((1-α-β) * ·) b]
  · change α*(2*N) + β*y + (1-α-β)*N = A 2+B 2
    linarith

lemma send_nonneg {C : Fin 3 → ℝ} (hc : ∀ i, 0 ≤ C i) (i j : Fin 3) :
    0 ≤ send α β N A B C i j :=
  mul_nonneg (div_nonneg (hc _) (h.both _).le) (h.nonneg i j)

lemma send_mean (C : Fin 3 → ℝ) (i : Fin 3) :
    avg α β (send α β N A B C i) = C i := by
  have r := congrArg ((C i / (A i+B i)) * ·) (h.mean i)
  rw [div_mul_cancel₀ _ (h.both i).ne'] at r
  rw [← r]
  unfold avg send
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma opposite (i j : Fin 3) :
    send α β N A B A i j + send α β N A B B i j +
    (send α β N A B A j i + send α β N A B B j i) = 2*N := by
  have e (i j : Fin 3) :
      send α β N A B A i j + send α β N A B B i j = contestMass α β N A B i j := by
    rw [send,send,← add_mul,← add_div,div_self (h.both i).ne',one_mul]
  rw [e,e]
  exact orient_opposite _ _ _ _ _

end Contest
end Trial
end FinitePoissonSplitting
