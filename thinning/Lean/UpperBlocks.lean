module

public import CoveredBlocks

@[expose] public section

/-!
# A length upper bound using every scale block meeting the parameter range
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

open Real Large
namespace Regime
variable (r : Regime m a)
include r

lemma regular_endpoint : U a ∈ Icc 0 (U a) := ⟨U_nonneg r.pos.le,le_rfl⟩

lemma upper_menu :
    volume.real (menu m a) ≤ (endpoint m a + 1) *
      (cost m a * min 1 (outerWidth m a) / (1-2*a)) := by
  let w := min 1 (outerWidth m a)
  have p : 0 ≤ w := by
    have v := tail_nonneg (pois_law r.pos.le) 3
    have u := r.cost_pos
    change 0 ≤ min 1 (1/2 + tail (pois a) 3 / cost m a)
    positivity
  let J := Fin (⌊endpoint m a⌋₊+1)
  let s := fun i : J => (i.val : ℝ)
  let t := fun i => min (endpoint m a) (s i + w)
  let f := fun i => Icc (back m a (s i)) (back m a (t i))
  have v (i : J) : s i ∈ Icc 0 (endpoint m a) := by
    have h : i.val ≤ ⌊endpoint m a⌋₊ := Nat.lt_succ_iff.mp i.isLt
    exact ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr h).trans (Nat.floor_le r.endpoint_nonneg)⟩
  have l (i) : s i ≤ t i := le_min (v i).2 (le_add_of_nonneg_right p)
  have u (i) : t i ∈ Icc 0 (endpoint m a) :=
    ⟨(v i).1.trans (l i),min_le_left _ _⟩
  have sub : menu m a ⊆ ⋃ i, f i := by
    intro b hb
    have h := r.menu_subset hb
    have c := scale_nonneg r.card r.pos h.1
    have e : scale m a b ≤ endpoint m a :=
      r.order.monotoneOn h r.regular_endpoint h.2
    let i : J := ⟨⌊scale m a b⌋₊,Nat.lt_succ_of_le (Nat.floor_mono e)⟩
    have g : scale m a b - s i ≤ w := by
      have d : Int.fract (scale m a b) ≤ w :=
        le_min (Int.fract_lt_one _).le (outer r.card r.pos r.unit (r.menu_eq ▸ hb))
      rw [Int.fract,← natCast_floor_eq_intCast_floor c] at d
      exact d
    refine mem_iUnion.mpr ⟨i,?_⟩
    constructor
    · apply (r.order.le_iff_le (r.back_spec (v i)).1 h).mp
      rw [(r.back_spec (v i)).2]
      exact Nat.floor_le c
    · apply (r.order.le_iff_le h (r.back_spec (u i)).1).mp
      rw [(r.back_spec (u i)).2]
      exact le_min e (sub_le_iff_le_add'.mp g)
  have cover : ⋃ i, f i ⊆ Icc 0 (U a) :=
    iUnion_subset fun i => Icc_subset_Icc (r.back_spec (v i)).1.1 (r.back_spec (u i)).1.2
  have fin : volume (⋃ i, f i) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono cover) (by rw [Real.volume_Icc]; finiteness)).ne
  have y (i : J) : volume.real (f i) ≤ cost m a * w / (1-2*a) := by
    rw [show f i = Icc _ _ from rfl,volume_real_Icc_of_le ((r.back_le (v i) (u i)).mpr (l i)),
      le_div_iff₀ r.strict,mul_comm]
    exact (r.length_bounds (v i).1 (u i).2 (l i)).2.trans
      (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (min_le_right _ _)) r.cost_pos.le)
  refine (measureReal_mono sub fin).trans ((measureReal_iUnion_fintype_le f).trans
    ((Finset.sum_le_sum (fun i _ => y i)).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have j : (Fintype.card J : ℝ) ≤ endpoint m a + 1 := by
    rw [show Fintype.card J = _ from Fintype.card_fin _,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le r.endpoint_nonneg) _
  exact mul_le_mul_of_nonneg_right j (div_nonneg (mul_nonneg r.cost_pos.le p) r.strict.le)

end Regime

end Tori.Circles
end EquivariantThinning
