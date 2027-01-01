module

public import DeletedCount
public import TripleReduction
public import MatchingScale

@[expose] public section

/-!
# Assembling exact thinnings for arbitrary count laws
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

open TV Counts

def AllCounts :=
  ∀ p q : Counts.Seq, Law p → Law q → Criterion p q 0 → Feasible F.law F.G p q

def AllPairs := ∀ t : ℝ, 0 ≤ t → t ≤ 1 → pairBest F.law F.G t = 0

variable [StandardBorelSpace S] {F}

lemma AllPairs.deliver (a : F.AllPairs) {w : ℝ} {b : Counts.Seq} (s : Schedule 2 b w) :
    ∃ f : LabelRule S 2, Row F.G f ∧ Delivers F.law w b f := by
  have e : b 0 + b 1 = w := by simpa [Fin.sum_univ_two] using s.sum
  let t := b 1 / w
  have lo : 0 ≤ t := div_nonneg (s.nonneg _) s.pos.le
  have hi : t ≤ 1 := (div_le_one s.pos).mpr (by linarith only [e,s.nonneg 0])
  have v : w * t = b 1 := mul_div_cancel₀ _ s.pos.ne'
  have u : w * (1-t) = b 0 := by rw [mul_sub,mul_one,v]; linarith only [e]
  obtain ⟨f,h,p⟩ := (F.exact_iff_zero lo hi).mpr (a t lo hi)
  refine ⟨f,h.1,delivers_finite s.supp ?_⟩
  intro B m
  have d : (iid F.law 2).real (f ⁻¹' B) = (process F.law (binary t)).real B := by
    rw [← p,measureReal_def,measureReal_def,Measure.map_apply h.1.meas m]
  rw [d,binary_prob _ lo hi m,mul_add,← mul_assoc,← mul_assoc,u,v,Fin.sum_univ_two]
  rfl

theorem Arcs.all_counts (a : F.Arcs) (r : F.TripleRule) (u : F.AllPairs) : F.AllCounts := by
  intro p q hp hq hc
  let M := quantile p q
  have hM : Plan p q 0 M := quantile_plan hp hq hc le_rfl zero_le_one
  apply of_rows hp hq hM
  intro n
  rcases lt_or_ge (q n) (p n) with he|he
  · have s : Schedule n (M n) (p n) :=
      ⟨(hq.nonneg n).trans_lt he,hM.nonneg n,hM.row n,hM.drop n he⟩
    rcases n with _|(_|(_|n))
    · exact (he.not_ge (hc.zero_le hp le_rfl)).elim
    · exact ⟨_,Row.erase,deliver_one s⟩
    · exact u.deliver s
    · exact a.smaller r (by omega) s
  · exact ⟨_,Row.keep,delivers_fixed hM he⟩

theorem Arcs.finite_test (a : F.Arcs) (r : F.TripleRule) :
    (Universal F.law F.G ↔ F.AllPairs) ∧ (F.AllCounts ↔ F.AllPairs) := by
  have x : Universal F.law F.G → F.AllPairs := fun z _ l b => universal_pair_test z l b
  have y : F.AllCounts → Universal F.law F.G := universal_of_all_counts
  exact ⟨⟨x,y ∘ a.all_counts r⟩,⟨x ∘ y,a.all_counts r⟩⟩

end Family
end Tori
end EquivariantThinning
