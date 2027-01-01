module

public import SupportShares
public import CountTails

@[expose] public section

/-!
# Equal support shares commute with the reservation step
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

lemma columns_large {u : ℝ} {k : ℕ} (hk : 0 < k) (ha : 0 ≤ a)
    (h : HasSum (large (I := I) k a) u) (i : I) :
    HasSum (fun z => large k a z * share z i) (u / m) := by
  let f (j : I) (z : I → ℕ) := large k a z * share z j
  have sm (j) : Summable (f j) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (large_nonneg ha _ _) (share_nonneg _ _))
      (fun z => mul_le_of_le_one_right (large_nonneg ha _ _) (share_le z j)) h.summable
  let w := ∑' z, f i z
  have col (j) : HasSum (f j) w := by
    have eq : ∑' z, f j z = w := by
      let e := Equiv.swap i j
      rw [show w = ∑' z, f i z from rfl,
        ← (e.arrowCongr (Equiv.refl ℕ)).tsum_eq (f i)]
      apply tsum_congr
      intro z
      change _ = large k a (z ∘ e.symm) * share (z ∘ e.symm) i
      rw [reindex_share,large,reindex_length,reindex_weight]
      simp [f,large,e]
    rw [← eq]
    exact (sm j).hasSum
  have all : HasSum (large (I := I) k a) (∑ _j : I, w) := by
    refine (hasSum_sum (f := f) (a := fun _ => w) (fun j _ => col j)).congr_fun fun z => ?_
    simp only [f,← Finset.mul_sum]
    by_cases p : k ≤ length z
    · rw [share_sum (hk.trans_le p),mul_one]
    · simp [large,p]
  have total := h.unique all
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  have mp : 0 < m := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [total,mul_div_cancel_left₀ _ (by positivity : (m:ℝ) ≠ 0)]
  exact col i

lemma sum_many {u : ℝ} {f : (I → ℕ) → ℝ}
    (h : HasSum (fun z => if 2 ≤ length z then f z else 0) u) :
    HasSum (fun y : Many I => f y.val) u := by
  apply (hasSum_subtype_iff_indicator (s := {z : I → ℕ | 2 ≤ length z}) (f := f)).mpr
  exact h.congr_fun fun z => by simp [Set.indicator]

lemma sum_booked {u : ℝ} (hb : 0 ≤ b)
    (h : HasSum (large (I := I) 2 b) u) (i : I) :
    HasSum (fun z => booked b z * share z i) (u / m) := by
  have t : HasSum (fun y : Many I => weight b y.val * share y.val i) (u / m) := by
    apply sum_many (f := fun z => weight b z * share z i)
    exact (columns_large (by decide) hb h i).congr_fun fun z => by simp [large,ite_mul]
  apply (reservation_injective.hasSum_iff (fun z hz => by rw [booked_zero b hz,zero_mul])).mp
  exact t.congr_fun fun y => by rw [Function.comp_apply,booked_eq,reserved_share]

theorem free_columns (h : Low m a b)
    (p : HasSum (large (I := I) 3 a) (tail (pois a) 3))
    (q : HasSum (large (I := I) 2 b) (tail (pois b) 2)) (i : I) :
    HasSum (fun z => free a b z * share z i) (Bands.residual a b / m) := by
  rw [Bands.residual,sub_div]
  exact ((columns_large (by decide) h.pos.le p i).sub (sum_booked h.nonneg q i)).congr_fun
    fun z => by rw [free,sub_mul]

end CircleRows
end Tori
end EquivariantThinning
