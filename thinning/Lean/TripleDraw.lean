module

public import LayerDegrees
public import DistinctRows

@[expose] public section

/-!
# One joint draw of whole triples for every singleton and pair request
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

abbrev Request (I : Type*) [Fintype I] := Layer I 1 ⊕ Layer I 2

def labels : Request I → Finset I
  | .inl x => x.val
  | .inr x => x.val

def need (t d : ℕ) : Request I → ℕ
  | .inl _ => t
  | .inr _ => d

def share (t d : ℕ) : Request I → Layer I 3 → ℝ
  | .inl x => offer 3 t x
  | .inr x => offer 3 d x

structure Draw (I : Type*) [Fintype I] (t d : ℕ) where
  take : (Σ r : Request I, Fin (need t d r)) → Layer I 3
  inj : Function.Injective take
  grows : ∀ r, labels r.1 ⊆ (take r).val

local notation "M" => Fintype.card I

lemma same_load (t d : ℕ) (s v : Layer I 3) :
    ∑ x : Request I, share t d x s = ∑ x : Request I, share t d x v := by
  simp only [Fintype.sum_sum_type,share,offer_load]

lemma fits (h : 3 ≤ M) (b : (M).choose 2 * d + M*t ≤ (M).choose 3) (s : Layer I 3) :
    ∑ x : Request I, share t d x s ≤ 1 := by
  have e (x : Request I) : ∑ u : Layer I 3, share t d x u = need t d x := by
    cases x with
    | inl _ => exact offer_sum t (by decide) h _
    | inr _ => exact offer_sum d (by decide) h _
  have z : (∑ u : Layer I 3, ∑ x : Request I, share t d x u) =
      (∑ _ : Layer I 3, ∑ x : Request I, share t d x s) :=
    Finset.sum_congr rfl (fun u _ => same_load t d u s)
  rw [Finset.sum_comm,Fintype.sum_sum_type] at z
  simp only [e,need,Finset.sum_const,Finset.card_univ,layer_card,Nat.choose_one_right,nsmul_eq_mul] at z
  have p : 0 < ((M).choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  apply le_of_mul_le_mul_left _ p
  rw [← z,mul_one,add_comm]
  exact_mod_cast b

theorem draw (h : 3 ≤ M) (b : (M).choose 2 * d + M*t ≤ (M).choose 3) :
    Nonempty (Draw I t d) := by
  have p (x : Request I) (s) : 0 ≤ share t d x s := by
    cases x <;> simp only [share,offer] <;> split <;> positivity
  have a (x : Request I) (s : Layer I 3) : 0 < share t d x s → labels x ⊆ s.val := by
    cases x <;> simp only [share,offer,labels] <;> split
    all_goals first | exact fun _ => by assumption | exact fun h => (lt_irrefl _ h).elim
  have c (x : Request I) : ∑ s : Layer I 3, share t d x s = need t d x := by
    cases x with
    | inl _ => exact offer_sum t (by decide) h _
    | inr _ => exact offer_sum d (by decide) h _
  obtain ⟨f,i,g⟩ := subset_demands labels (need t d) (share t d) p a c (fits h b)
  exact ⟨f,i,g⟩

end EquivariantThinning.Tori.Large
