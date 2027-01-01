module

public import PriceTransport

@[expose] public section

/-!
# The constant singleton decision in the exact case

The deterministic map constructed from the transport table sends
every singleton to the empty configuration when count one is in excess.
It preserves every singleton otherwise.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts EquivariantThinning.Ordering

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν]
variable {p q : Counts.Seq} {G : Set (S ≃ᵐ S)} {T : Cloud S → Cloud S}

omit [StandardBorelSpace S] in
lemma constant_keep (ν : Measure S) [IsProbabilityMeasure ν]
    (h : ∀ x, T (Pair.single x) = Pair.single x) : Constant ν T := by
  right
  have e : kept T = univ := Set.eq_univ_of_forall h
  simp [e,Measure.real]

omit [StandardBorelSpace S] in
lemma constant_drop (ν : Measure S) [IsProbabilityMeasure ν]
    (h : ∀ x, T (Pair.single x) = ∅) : Constant ν T := by
  left
  have e : kept T = ∅ := by
    ext x
    refine iff_of_false ?_ (by simp)
    intro hx
    have eq := (h x).symm.trans hx
    have c := congrArg Cloud.card eq
    simp at c
  simp [e]

open scoped Classical in
def singleRule (S : Type*) (p q : Counts.Seq) : LabelRule S 1 :=
  if q 1 < p 1 then fun _ => ∅ else sample

lemma singleRule_row (S : Type*) [MeasurableSpace S] [StandardBorelSpace S]
    (G : Set (S ≃ᵐ S)) (p q : Counts.Seq) : Row G (singleRule S p q) := by
  unfold singleRule
  split
  · exact Row.erase
  · exact Row.keep

omit [StandardBorelSpace S] in
lemma singleRule_constant (ν : Measure S) [IsProbabilityMeasure ν]
    (h : ∀ x, T (Pair.single x) = singleRule S p q (fun _ => x)) : Constant ν T := by
  by_cases he : q 1 < p 1
  · exact constant_drop ν fun x => by rw [h,singleRule,ite_eq_left he]
  · exact constant_keep ν fun x => by rw [h,singleRule,ite_eq_right he,Pair.one_sample]

omit [StandardBorelSpace S] in
lemma singleRule_law (ν : Measure S) [IsProbabilityMeasure ν]
    (p q : Counts.Seq) (B : Set (Cloud S)) :
    p 1 * (mass ν (singleRule S p q) B - pointProb ν 1 B) =
      excess p q 1 * (pointProb ν 0 B - pointProb ν 1 B) := by
  unfold singleRule excess
  split
  · rw [pointProb_zero (n := 1)]
    rfl
  · simp [mass,pointProb]

omit [StandardBorelSpace S] in
lemma exact_plan_one [MeasurableEq S] (hq : Law q) {M : ℕ → Counts.Seq} {t : ℝ}
    (hm : Plan p q t M) :
    Delivers ν (p 1) (M 1) (singleRule S p q) := by
  by_cases e : q 1 < p 1
  · rw [singleRule,ite_eq_left e]
    exact deliver_one ⟨(hq.nonneg 1).trans_lt e,hm.nonneg 1,hm.row 1,hm.drop 1 e⟩
  · rw [singleRule,ite_eq_right e]
    exact delivers_fixed hm (le_of_not_gt e)

theorem assembled_exact (hp : Law p) (hq : Law q) {M : ℕ → Counts.Seq} {t : ℝ}
    (hm : Plan p q t M) {F : ∀ n, LabelRule S n}
    (hF : ∀ n, Row G (F n)) (h : ∀ n, Delivers ν (p n) (M n) (F n)) :
    (process ν p).map (assemble F) = process ν q := by
  have ok := assemble_thinning hF
  ext B m
  rw [Measure.map_apply ok.meas m,process_apply ν hp (m.preimage ok.meas),process_apply ν hq m]
  let X (n k : ℕ) := M n k * pointProb ν k B
  have row (n) : HasSum (X n) (p n * pointProb ν n (assemble F ⁻¹' B)) := by
    have eq : sample (n := n) ⁻¹' (assemble F ⁻¹' B) = F n ⁻¹' B := by
      ext x
      simp only [mem_preimage,assemble_sample hF]
    rw [pointProb,eq]
    exact h n B m
  have col (k : ℕ) : HasSum (fun n => X n k) (q k * pointProb ν k B) :=
    (hm.col k).mul_right _
  have sum : Summable (Function.uncurry X) := by
    refine (summable_prod_of_nonneg (fun x =>
      mul_nonneg (hm.nonneg x.1 x.2) measureReal_nonneg)).mpr ⟨fun n => (row n).summable,?_⟩
    change Summable (fun n => ∑' k, X n k)
    simp only [fun n => (row n).tsum_eq]
    exact prob_sum ν hp _
  have e := sum.tsum_comm (f := X)
  simp only [fun k => (col k).tsum_eq,fun n => (row n).tsum_eq] at e
  exact congrArg ENNReal.ofReal e.symm

variable [NullSingletonClass ν]

theorem exact_constant (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G) (hp : Law p) (hq : Law q)
    (hc : Criterion p q (tau ν G)) :
    ∃ T, Thinning G T ∧ Constant ν T ∧ loss ν p q T = 0 := by
  let M := quantile p q
  have hm : Plan p q (tau ν G) M := quantile_plan hp hq hc (tau_unit ν G).1 (tau_unit ν G).2
  have high (k) : ∃ r : LabelRule S (k+2), Row G r ∧ Delivers ν (p (k+2)) (M (k+2)) r := by
    rcases lt_or_ge (q (k+2)) (p (k+2)) with he|he
    · rcases k with _|k
      · exact Pair.deliver_pair hG hd hq hm he
      · exact smaller_row (by omega) hG hd
          ⟨(hq.nonneg _).trans_lt he,hm.nonneg _,hm.row _,hm.drop _ he⟩
    · exact ⟨_,Row.keep,delivers_fixed hm he⟩
  choose H hH law using high
  let F : ∀ n, LabelRule S n := fun n =>
    match n with
    | 0 => sample
    | 1 => singleRule S p q
    | k+2 => H k
  have hF (n : ℕ) : Row G (F n) := by
    rcases n with _|(_|k)
    · exact Row.keep
    · exact singleRule_row S G p q
    · exact hH k
  have good (n : ℕ) : Delivers ν (p n) (M n) (F n) := by
    rcases n with _|(_|k)
    · exact delivers_fixed hm (hc.zero_le hp (tau_unit ν G).1)
    · exact exact_plan_one hq hm
    · exact law k
  refine ⟨_,assemble_thinning hF,singleRule_constant (p := p) (q := q) ν ?_,?_⟩
  · intro x
    have e := assemble_sample hF (fun _ : Fin 1 => x)
    rw [Pair.one_sample] at e
    exact e
  · rw [loss,assembled_exact hp hq hm hF good,dist_self]

end TV
end EquivariantThinning
