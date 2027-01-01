module

public import Necessary
public import OrderRows

@[expose] public section

/-!
# The full criterion for arbitrary count distributions (Theorem 2.1)

The conclusion is equality of measures on finite simple configurations
equipped with the counting sigma-field. The thinning is a single Borel
map with pointwise inclusion and equivariance, including on exceptional
configurations. The only action assumptions are preservation of the
sampling law and the symmetric diffuse pair statistic.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
open Counts EquivariantThinning.Ordering

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
variable {G : Set (S ≃ᵐ S)} {p q : Counts.Seq}

omit [StandardBorelSpace S] [NullSingletonClass ν] in
lemma deliver_one {w : ℝ} {b : Counts.Seq} (s : Schedule 1 b w) :
    Delivers ν w b (fun _ : Fin 1 → S => ∅) := by
  have h : b 0 = w := by simpa using s.sum
  apply delivers_finite s.supp
  intro B _
  simpa [h] using congrArg (w * ·) (pointProb_zero (n := 1) ν B)

theorem thinning_sufficient (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G) (hp : Law p) (hq : Law q)
    (hc : Criterion p q (tau ν G)) :
    ∃ T, Thinning G T ∧ (process ν p).map T = process ν q := by
  let M := quantile p q
  have hM : Plan p q (tau ν G) M := quantile_plan hp hq hc (tau_unit ν G).1 (tau_unit ν G).2
  apply of_rows hp hq hM
  intro n
  rcases lt_or_ge (q n) (p n) with he|he
  · have s : Schedule n (M n) (p n) :=
      ⟨(hq.nonneg n).trans_lt he,hM.nonneg n,hM.row n,hM.drop n he⟩
    rcases n with _|(_|(_|n))
    · exact (he.not_ge (hc.zero_le hp (tau_unit ν G).1)).elim
    · exact ⟨_,Row.erase,deliver_one s⟩
    · exact Pair.deliver_pair hG hd hq hM he
    · exact smaller_row (by omega) hG hd s
  · exact ⟨_,Row.keep,delivers_fixed hM he⟩

/-- Theorem 2.1. No a priori ordering, count coupling, deletion kernel or auxiliary
randomness is assumed. The reverse implication constructs the entire map. -/
theorem thinning_iff (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G) (hp : Law p) (hq : Law q) :
    (∃ T, Thinning G T ∧ (process ν p).map T = process ν q) ↔
      Criterion p q (tau ν G) :=
  ⟨fun ⟨_,ht,e⟩ => thinning_necessary hp hq ht e,thinning_sufficient hG hd hp hq⟩

/-- The same result displaying both inequalities without the criterion record. -/
theorem thinning_iff_inequalities (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G) (hp : Law p) (hq : Law q) :
    (∃ T, Thinning G T ∧ (process ν p).map T = process ν q) ↔
      (∀ j : ℕ, 1 ≤ j →
        (∑ n ∈ Finset.range (j+1), p n) + (if p (j+1) > q (j+1) then p (j+1) else 0) ≤
        ∑ n ∈ Finset.range (j+1), q n) ∧
      p 0 + (if p 1 > q 1 then p 1 else 0) +
        tau ν G * (if p 2 > q 2 then p 2 else 0) ≤ q 0 := by
  rw [thinning_iff hG hd hp hq]
  exact ⟨fun h => ⟨h.counts,h.empty⟩,fun h => ⟨h.1,h.2⟩⟩

end EquivariantThinning
