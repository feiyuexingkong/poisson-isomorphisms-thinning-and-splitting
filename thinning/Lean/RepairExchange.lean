module

public import SubsetDemands

@[expose] public section

/-!
# Moving a prescribed decision through one or two rows with one distinguished label
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Repair

variable {I L : Type*} [Fintype I] [Fintype L] {c : L}

abbrev Proper (I : Type*) [Fintype I] := {s : Finset I // s ≠ Finset.univ}

scoped instance (priority := high) properFintype : Fintype (Proper I) := inferInstance

abbrev Plain (I : Type*) (c : L) := {x : I → L // ∀ i, x i ≠ c}

lemma missing (s : Proper I) : ∃ i, i ∉ s.val := by
  by_contra! h
  exact s.property (Finset.eq_univ_of_forall h)

def gap (s : Proper I) := (missing s).choose

lemma gap_notin (s : Proper I) : gap s ∉ s.val := (missing s).choose_spec

def swapSet (i j : I) (s : Proper I) : Proper I :=
  ⟨s.val.map (Equiv.swap i j).toEmbedding,by
    intro h
    have eq := congrArg Finset.card h
    rw [Finset.card_map] at eq
    exact s.property (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) eq.ge)⟩

def fresh (x : Plain I c) (i : I) := Function.update x.val i c

omit [Fintype L] [Fintype I] in
lemma fresh_at (x : Plain I c) (i : I) : fresh x i i = c := by simp [fresh]

omit [Fintype L] [Fintype I] in
lemma fresh_other (x : Plain I c) {i j : I} (h : j ≠ i) :
    fresh x i j = x.val j := by simp [fresh,h]

omit [Fintype L] [Fintype I] in
lemma fresh_iff (x : Plain I c) (i j : I) : fresh x i j = c ↔ j = i := by
  by_cases h : j = i
  · subst j
    simp [fresh_at]
  simp [fresh_other x h,x.property j,h]

omit [Fintype L] [Fintype I] in
lemma recover {x y : Plain I c} {i : I} (e : fresh x i = fresh y i) (h : x.val i = y.val i) :
    x = y := by
  apply Subtype.ext
  funext j
  by_cases p : j = i
  · rwa [p]
  exact (fresh_other x p).symm.trans ((congrFun e j).trans (fresh_other y p))

def unitAt {X : Type*} (x y : X) : ℝ := if y = x then 1 else 0

def exchange (x : Plain I c) (s r : Proper I) (y : I → L) (b : Proper I) :=
  unitAt (fresh x (gap r)) y * (unitAt r b - unitAt s b) +
    if gap r ∈ s.val then unitAt (fresh x (gap s)) y *
      (unitAt (swapSet (gap r) (gap s) s) b - unitAt s b)
    else 0

omit [Fintype L] in
lemma exchange_zero (x : Plain I c) (s r : Proper I) (y : I → L) :
    ∑ b, exchange x s r y b = 0 := by
  have e (a : Proper I) : ∑ b, unitAt a b = 1 := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun b _ hb => ite_eq_right hb
  simp only [exchange,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    ← Finset.ite_sum_zero,e,sub_self,mul_zero,ite_self,add_zero]

omit [Fintype L] in
lemma exchange_off (x : Plain I c) (s r : Proper I) {y : I → L}
    (h : ∀ i, y ≠ fresh x i) (b : Proper I) : exchange x s r y b = 0 := by
  simp [exchange,unitAt,h]

omit [Fintype L] in
lemma exchange_bound (x : Plain I c) (s r : Proper I) (y : I → L) (b : Proper I) :
    -unitAt s b ≤ exchange x s r y b := by
  have p : 0 ≤ unitAt s b := by unfold unitAt; split <;> norm_num
  have one (a : Proper I) (u : I → L) : -unitAt s b ≤
      unitAt u y * (unitAt a b - unitAt s b) := by
    have z : 0 ≤ unitAt a b := by unfold unitAt; split <;> norm_num
    by_cases h : y = u
    · rw [show unitAt u y = 1 from ite_eq_left h,one_mul]
      linarith only [z]
    · rw [show unitAt u y = 0 from ite_eq_right h,zero_mul]
      exact neg_nonpos.mpr p
  rw [exchange]
  split
  · rename_i hr
    by_cases t : y = fresh x (gap r)
    · have a : y ≠ fresh x (gap s) := by
        intro h
        have e := (fresh_iff x (gap s) (gap r)).mp (by rw [← h,t,fresh_at])
        exact gap_notin s (e ▸ hr)
      rw [show unitAt _ _ = 0 from ite_eq_right a,zero_mul,add_zero]
      exact one _ _
    · rw [show unitAt _ _ = 0 from ite_eq_right t,zero_mul,zero_add]
      exact one _ _
  · rw [add_zero]
    exact one _ _

end EquivariantThinning.Tori.Late.Repair
