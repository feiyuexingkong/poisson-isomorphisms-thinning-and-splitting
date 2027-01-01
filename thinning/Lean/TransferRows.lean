module

public import ChoiceSpread

@[expose] public section

/-!
# Capacity of the two rows on a fixed unordered pair
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace CircleRows
open Rounding Bands TV Counts

variable {I : Type*} [Fintype I] {a b : ℝ}
local notation "m" => Fintype.card I

def twins (i j : I) : I → ℕ := duplicate (rowOf {i,j}) i

variable {i j : I}

omit [Fintype I] in
lemma twins_left (i j : I) : twins i j i = 2 := by simp [twins,duplicate,rowOf]

omit [Fintype I] in
lemma twins_right (h : i ≠ j) : twins i j j = 1 := by
  simp [twins,duplicate,rowOf,h.symm]

omit [Fintype I] in
lemma twins_ne (h : i ≠ j) : twins i j ≠ twins j i := by
  intro e
  have t := congrFun e i
  rw [twins_left,twins_right h.symm] at t
  contradiction

lemma twins_support (i j : I) : support (twins i j) = {i,j} := by
  ext k
  by_cases t : k = i
  · subst k
    simp [support_iff,twins_left]
  by_cases p : k = j <;> simp [support_iff,twins,duplicate,rowOf,t,p]

lemma twins_len (h : i ≠ j) : length (twins i j) = 3 := by
  rw [twins,length,show (∑ k, duplicate (rowOf {i,j}) i k) =
    length (rowOf {i,j}) + 1 by simp [duplicate,length,Finset.sum_add_distrib],rowOf_len]
  simp [h]

lemma twins_denom (i j : I) : denominator (twins i j) = 2 := by
  have eq (k : I) : ((twins i j k).factorial : ℝ) = if k = i then 2 else 1 := by
    by_cases t : k = i
    · subst k
      norm_num [twins_left,Nat.factorial]
    rw [twins,duplicate,ite_eq_right t,add_zero,ite_eq_right t]
    unfold rowOf
    split <;> simp
  simp [denominator,eq]

lemma twins_share (h : i ≠ j) : share (twins i j) i = 1/2 ∧ share (twins i j) j = 1/2 := by
  norm_num [share,twins_support,h]

def two (h : i ≠ j) : Many I :=
  ⟨rowOf {i,j},by change 2 ≤ length _; rw [rowOf_len]; simp [h]⟩

lemma two_eq (h : i ≠ j) : two h = two h.symm := by
  apply Subtype.ext
  change rowOf {i,j} = rowOf {j,i}
  rw [Finset.pair_comm]

lemma chosen (h : i ≠ j) : chooseLabel (two h) = i ∨ chooseLabel (two h) = j := by
  have e : chooseLabel (two h) ∈ support (rowOf {i,j}) :=
    (support_iff _ _).mpr (choose_pos (two h))
  simpa only [support_rowOf,Finset.mem_insert,Finset.mem_singleton] using e

lemma twins_booked (h : i ≠ j) :
    twins i j ∈ range reserved ↔ chooseLabel (two h) = i := by
  constructor
  · rintro ⟨y,t⟩
    have p := repeated y
    rw [t] at p
    have a := (support_iff _ _).mpr (lt_of_lt_of_le (by decide : 0 < 2) p)
    rw [twins_support,Finset.mem_insert,Finset.mem_singleton] at a
    rcases a with e|e
    · have q : y = two h := by
        apply Subtype.ext
        funext k
        have l := congrFun t k
        simp only [reserved,e,twins,duplicate,add_left_inj] at l
        exact l
      rwa [← q]
    · rw [e,twins_right h] at p
      contradiction
  · intro e
    exact ⟨two h,by rw [reserved,e]; rfl⟩

lemma twins_value (b : ℝ) (h : i ≠ j) (q : twins i j ∈ range reserved) :
    booked b (twins i j) = orbit m b 2 := by
  have eq : twins i j = reserved (two h) := by rw [reserved,(twins_booked h).mp q]; rfl
  rw [eq,booked_eq]
  change weight b (rowOf {i,j}) = _
  rw [weight,rowOf_len,rowOf_denom,div_one]
  simp [h]

def coeff (i j : I) : ℝ := if twins i j ∈ range reserved then 1/4 else 3/4

lemma coeff_add (h : i ≠ j) : coeff i j + coeff j i = 1 := by
  simp only [coeff,twins_booked h,twins_booked h.symm,← two_eq h]
  rcases chosen h with t|t <;> norm_num [t,h,h.symm]

lemma capacity (ha : Low m a b) (h : i ≠ j) {t : ℝ} (ht : -t ≤ orbit m a 3 / 3) :
    0 ≤ free a b (twins i j) * (1/2) + coeff i j * t := by
  rw [free,large,twins_len h,ite_eq_left le_rfl,weight,twins_len h,twins_denom,coeff]
  split
  · rename_i q
    rw [twins_value b h q]
    linarith only [ht,ha.triple]
  · rename_i q
    rw [booked_zero b q]
    linarith only [ht]

end CircleRows
end Tori
end EquivariantThinning
