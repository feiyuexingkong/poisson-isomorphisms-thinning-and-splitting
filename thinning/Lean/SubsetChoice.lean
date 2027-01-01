module

public import BalancedChoice

@[expose] public section

/-!
# Balancing a single choice from every fixed-size subset
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Rounding

variable {I X : Type*} [Fintype I] [Fintype X]

abbrev Layer (I : Type*) [Fintype I] (j : ℕ) :=
  ↥((Finset.univ : Finset I).powersetCard j)

variable {j : ℕ}

lemma size (s : Layer I j) : s.val.card = j :=
  (Finset.mem_powersetCard.mp s.property).2

lemma layer_card (I : Type*) [Fintype I] (j : ℕ) :
    Fintype.card (Layer I j) = (Fintype.card I).choose j := by
  unfold Layer
  rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]

def permute (e : I ≃ I) (j : ℕ) : Layer I j ≃ Layer I j where
  toFun s := ⟨s.val.map e.toEmbedding,Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,by rw [Finset.card_map,size s]⟩⟩
  invFun s := ⟨s.val.map e.symm.toEmbedding,Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,by rw [Finset.card_map,size s]⟩⟩
  left_inv s := Subtype.ext (by ext i; simp)
  right_inv s := Subtype.ext (by ext i; simp)

def split (s : Layer I j) (i : I) : ℝ := if i ∈ s.val then 1 / j else 0

lemma split_rows (hj : 0 < j) (s : Layer I j) : ∑ i, split s i = 1 := by
  simp only [split,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,size s,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)

lemma split_columns (i k : I) :
    ∑ s : Layer I j, split s i = ∑ s : Layer I j, split s k := by
  rw [← (permute (Equiv.swap i k) j).sum_comp (fun s => split s k)]
  apply Finset.sum_congr rfl
  intro s _
  simp [split,permute]

/-- The first assertion of Lemma 9.3. The domain contains every
j-subset exactly once. -/
theorem subsets (I : Type*) [Fintype I] (hj : 0 < j) (hm : j ≤ Fintype.card I) :
    ∃ g : Layer I j → I, (∀ s, g s ∈ s.val) ∧ ∀ i k, load g i ≤ load g k + 1 := by
  have h : 0 < Fintype.card I := hj.trans_le hm
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp h
  let u := ∑ s : Layer I j, split s i
  have cols (k : I) : ∑ s : Layer I j, split s k = u := split_columns k i
  have h' : (0:ℝ) < Fintype.card I := by exact_mod_cast h
  have q : 0 < u := by
    have z := real_total (split_rows hj) cols
    have l : (0:ℝ) < Fintype.card (Layer I j) := by
      rw [layer_card]
      exact_mod_cast Nat.choose_pos hm
    rw [z] at l
    exact pos_of_mul_pos_right l h'.le
  have p (s : Layer I j) (k) : 0 ≤ split s k := by unfold split; split <;> positivity
  obtain ⟨g,e,_,v⟩ := balanced p (split_rows hj) cols h' q
  refine ⟨g,fun s => ?_,v⟩
  by_contra b
  have t := e s
  simp [split,b] at t

end EquivariantThinning.Tori.Rounding
