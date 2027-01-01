module

public import LargeSources
public import DesignatedBound

@[expose] public section

/-!
# Enough disjoint extra labels and feasible use of the designated row
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

local notation "M" => Fintype.card I

namespace Pools
variable (R : Anchor I) {y : I → ℕ}

lemma bonus_exists (w : Window M a b) (h : high y) (k : 2*(length y + 2) ≤ M) :
    ∃ f : Fin (demand M a b (length y)) → Finset I, Function.Injective f ∧
      ∀ t, Bonus R y (f t) := by
  by_cases v : (support y).card = 1
  · obtain ⟨i,e⟩ := Finset.card_eq_one.mp v
    have u : demand M a b (length y) ≤ (R.available i).card := by
      have t : 15 * (demand M a b (length y) : ℝ) ≤ 15 * (R.available i).card :=
        (w.spend_solo h.1).trans (R.supply i w.width)
      exact_mod_cast le_of_mul_le_mul_left t (by norm_num)
    obtain ⟨f,p,r⟩ := R.choose i u
    refine ⟨f,p,fun t => ?_⟩
    obtain ⟨x,l,b⟩ := r t
    exact ⟨by rw [e]; exact Finset.singleton_subset_iff.mpr l,by rw [x,v],by simpa [e] using b,
      Or.inl v⟩
  have p := Finset.card_pos.mpr (support_positive (y := y) (by have := h.1; omega))
  have x : 2 ≤ (support y).card := by omega
  let s : Layer I (support y).card := ⟨_,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
  have e := w.spend_many (h.2.resolve_right v) (card_support y) k
  let f := fun t => ((R.extra _).pick s (Fin.castLE e t)).val
  refine ⟨f,fun i j q => Fin.castLE_injective e ((R.extra _).unique s _ s _ (Subtype.ext q)).2,?_⟩
  intro t
  have u : Stamp R.extra (support y) (f t) := ⟨_,x,s,Fin.castLE e t,rfl,rfl⟩
  exact ⟨u.props.2.1,u.props.2.2,R.outside _ _ u,Or.inr u⟩

lemma only_main (w : Window M a b) (k : M < 2*(length y + 2)) :
    CircleRows.weight b y ≤ CircleRows.weight a (main R y) := by
  have n : 3 ≤ length y := by have := w.width; omega
  rw [main,duplicate_weight,CircleRows.weight,
    div_le_div_iff₀ (denominator_pos _) (mul_pos (by positivity) (denominator_pos _)),
    ← mul_assoc,mul_comm (orbit _ _ _)]
  exact mul_le_mul_of_nonneg_right (w.large_source n k (max_entry _ _)) (denominator_pos _).le

def unit (a : ℝ) (y : I → ℕ) := orbit M a (length y+2) / denominator y

lemma small_main (w : Window M a b) (k : 2*(length y + 2) ≤ M) :
    unit a y ≤ CircleRows.weight a (main R y) := by
  rw [main,duplicate_weight,unit,
    div_le_div_iff₀ (denominator_pos _) (mul_pos (by positivity) (denominator_pos _)),
    ← mul_assoc,mul_comm (orbit _ _ _)]
  exact mul_le_mul_of_nonneg_right (w.small_source k (max_entry _ _)) (denominator_pos _).le

lemma leftover (w : Window M a b) (k : 2*(length y + 2) ≤ M) :
    CircleRows.weight b y - demand M a b (length y) * unit a y ∈
      Icc 0 (CircleRows.weight a (main R y)) := by
  obtain ⟨l,u⟩ := w.supply (length y)
  have s : demand M a b (length y) * unit a y ≤ CircleRows.weight b y := by
    rw [unit,← mul_div_assoc]
    exact div_le_div_of_nonneg_right l (denominator_pos _).le
  refine ⟨sub_nonneg.mpr s,le_trans ?_ (small_main R w k)⟩
  rw [sub_le_iff_le_add,unit,← mul_div_assoc,← add_div,CircleRows.weight]
  apply div_le_div_of_nonneg_right _ (denominator_pos _).le
  rw [add_mul,one_mul] at u
  exact u.le.trans_eq (add_comm _ _)

end Pools

end EquivariantThinning.Tori.Large
