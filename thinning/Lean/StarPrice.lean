module

public import StarCross

@[expose] public section

/-!
# Maximum cut error for a fixed assignment
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Flow TV

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

namespace Star

variable {F} (T : F.Star)

def M (s : ℝ) := max 0 (max (2*T.a*s - T.a*(1-T.a)) (s * (2*T.a + s - 1)))

def priceAt (s : ℝ) := max (T.M s) (T.M (T.b - s))

lemma m_nonneg (s) : 0 ≤ T.M s := le_max_left _ _
lemma m_first (s) : 2*T.a*s - T.a*(1-T.a) ≤ T.M s :=
  (le_max_left _ _).trans (le_max_right _ _)
lemma m_second (s) : s * (2*T.a + s - 1) ≤ T.M s :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma scalar_upper {x z s : ℝ} (a : T.a ≤ x) (l : 0 ≤ z) (b : z ≤ 1-x) (u : z ≤ s) :
    x ^ 2 + 2 * (T.a * z) - x ≤ T.M s := by
  by_cases p : x ≤ 1 - T.a
  · refine le_trans ?_ (T.m_first s)
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr p),
      mul_nonneg T.a_pos.le (sub_nonneg.mpr u)]
  have r : 1 - x ≤ x := by linarith only [p,a]
  have k : x ^ 2 + 2 * (T.a * z) - x ≤ z * (2*T.a + z - 1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr (b.trans r))]
  refine k.trans ?_
  by_cases q : 0 ≤ 2*T.a + z - 1
  · exact (mul_le_mul u (by linarith only [u]) q (l.trans u)).trans (T.m_second s)
  · exact (mul_nonpos_of_nonneg_of_nonpos l (le_of_not_ge q)).trans (T.m_nonneg s)

lemma upper_left {B : Finset I} (b : T.hub ∈ B) (h) :
    excess F h B ≤ T.M (F.weight (T.toHub h)) := by
  rw [excess,T.cross_at b]
  refine T.scalar_upper (F.member_weight b) (F.weight_nonneg _) ?_
    (F.weight_mono Finset.sdiff_subset)
  rw [← F.weight_compl]
  exact F.weight_mono fun _ p => Finset.mem_compl.mpr (Finset.mem_sdiff.mp p).2

lemma upper {h : I → I → I} (e : F.Endpoint h) (B : Finset I) :
    excess F h B ≤ T.priceAt (F.weight (T.toHub h)) := by
  by_cases b : T.hub ∈ B
  · exact (T.upper_left b h).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have v := T.upper_left (Finset.mem_compl.mpr b) (reverse h)
  rw [excess_reverse F e,compl_compl,T.reverse_toHub e,F.weight_drop (T.toHub_sub h)] at v
  exact v

lemma lower_left {h : I → I → I} {v : ℝ} (p : ∀ B, excess F h B ≤ v) :
    T.M (F.weight (T.toHub h)) ≤ v := by
  refine max_le ?_ (max_le ?_ ?_)
  · have a := p ∅
    simpa [excess,weight,cross,crossTerm] using a
  · rw [← T.at_hub]; exact p _
  · rw [← T.at_opposite]; exact p _

theorem price_eq {h : I → I → I} (e : F.Endpoint h) :
    worst (excess F h) = T.priceAt (F.weight (T.toHub h)) := by
  refine le_antisymm (worst_le (T.upper e)) (max_le (T.lower_left (le_worst _)) ?_)
  have a := T.lower_left (h := reverse h) (v := worst (excess F h)) (fun B => by
    rw [excess_reverse F e]
    exact le_worst _ _)
  rw [T.reverse_toHub e,F.weight_drop (T.toHub_sub h)] at a
  exact a

end Star

end Family
end Tori
end EquivariantThinning
