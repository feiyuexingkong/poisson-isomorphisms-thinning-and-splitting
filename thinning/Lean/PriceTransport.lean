module

public import PricePost
public import PriceLower

@[expose] public section

/-!
# Assembling policies with arbitrary singleton and pair rows
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts

lemma same_tail3 {a b : Counts.Seq} {x y : ℝ} (sa : HasSum a x) (sb : HasSum b y)
    (h : ∀ k, 3 ≤ k → a k = b k) :
    x - y = (a 0 - b 0) + (a 1 - b 1) + (a 2 - b 2) := by
  have e : HasSum (fun k => a k - b k) (before (fun k => a k - b k) 3) :=
    hasSum_sum_of_ne_finset_zero fun k hk => sub_eq_zero.mpr
      (h k (le_of_not_gt (mt Finset.mem_range.mpr hk)))
  simpa only [before_succ,before_zero,zero_add] using (sa.sub sb).unique e

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν]
variable {p q : Counts.Seq} {G : Set (S ≃ᵐ S)} {L : ℕ → Target S} {M : ℕ → Counts.Seq}

omit [StandardBorelSpace S] [IsProbabilityMeasure ν] in
lemma low_mix (hM : Plan p q 0 M) (he : q 2 < p 2) (pol : Policy ν G L)
    {n : ℕ} (hn : n ≤ 2) (B : Set (Cloud S)) :
    HasSum (fun k => M n k * L k B) (p n * L 0 B) := by
  refine ((hM.row n).mul_right (L 0 B)).congr_fun ?_
  intro k
  rcases k with _|(_|k)
  · rfl
  · rw [pol.low]
  have z : M n (k+2) = 0 := by
    rcases lt_or_eq_of_le hn with l|e
    · rcases lt_or_ge (q n) (p n) with h|h
      · exact hM.drop _ h _ (by omega)
      rw [hM.fixed _ h,ite_eq_right (by omega)]
    · subst n
      exact hM.drop _ he _ (by omega)
  simp [z]

omit [StandardBorelSpace S] in
lemma matrix_mix (hM : Plan p q 0 M) (hp : Law p) (pol : Policy ν G L)
    {B : Set (Cloud S)} (mb : MeasurableSet B) :
    HasSum (fun n => ∑' k, M n k * L k B) (∑' k, q k * L k B) := by
  let X := fun n k => M n k * L k B
  have nonneg (n k : ℕ) : 0 ≤ X n k :=
    mul_nonneg (hM.nonneg n k) (pol.bounds mb k).1
  have le (n k : ℕ) : X n k ≤ M n k :=
    mul_le_of_le_one_right (hM.nonneg n k) (pol.bounds mb k).2
  have row (n : ℕ) : Summable (X n) :=
    Summable.of_nonneg_of_le (nonneg n) (le n) (hM.row n).summable
  have rows : Summable (fun n => ∑' k, X n k) := by
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg (nonneg n)) ?_ hp.total.summable
    exact fun n => hasSum_le (le n) (row n).hasSum (hM.row n)
  have sx : Summable (Function.uncurry X) :=
    (summable_prod_of_nonneg fun z => nonneg z.1 z.2).mpr ⟨row,rows⟩
  have col (k) : ∑' n, X n k = q k * L k B := ((hM.col k).mul_right _).tsum_eq
  have e := sx.tsum_comm (f := X)
  simp only [col] at e
  rw [e]
  exact rows.hasSum

omit [StandardBorelSpace S] in
lemma policy_sum (hq : Law q) (pol : Policy ν G L)
    {B : Set (Cloud S)} (mb : MeasurableSet B) :
    Summable (fun k => q k * L k B) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (hq.nonneg k) (pol.bounds mb k).1)
    (fun k => mul_le_of_le_one_right (hq.nonneg k) (pol.bounds mb k).2) hq.total.summable

def deviation (ν : Measure S) (p q : Counts.Seq) (L : ℕ → Target S)
    (f : LabelRule S 1) (g : LabelRule S 2) (B : Set (Cloud S)) :=
  p 0 * (pointProb ν 0 B - L 0 B) + p 1 * (mass ν f B - L 0 B) +
    p 2 * (mass ν g B - L 0 B) +
    q 0 * (L 0 B - pointProb ν 0 B) + q 1 * (L 0 B - pointProb ν 1 B) +
    q 2 * (L 2 B - pointProb ν 2 B)

lemma policy_deviation (hM : Plan p q 0 M) (hp : Law p) (hq : Law q)
    (he : q 2 < p 2) (pol : Policy ν G L)
    {F : ∀ n, LabelRule S n} (hF : ∀ n, Row G (F n)) (hz : F 0 = sample)
    (high : ∀ n, 3 ≤ n → ∀ B, MeasurableSet B →
      HasSum (fun k => M n k * L k B) (p n * mass ν (F n) B))
    {B : Set (Cloud S)} (mb : MeasurableSet B) :
    (process ν p).real (assemble F ⁻¹' B) - (process ν q).real B =
      deviation ν p q L (F 1) (F 2) B := by
  let R (n : ℕ) := ∑' k, M n k * L k B
  have r (n) (hn : n ≤ 2) : R n = p n * L 0 B :=
    (low_mix hM he pol hn B).tsum_eq
  have s : HasSum (fun n => p n * mass ν (F n) B) ((process ν p).real (assemble F ⁻¹' B)) := by
    refine (process_sum ν hp (mb.preimage (assemble_thinning hF).meas)).congr_fun ?_
    intro n
    have eq : sample (n := n) ⁻¹' (assemble F ⁻¹' B) = F n ⁻¹' B := by
      ext x
      simp only [mem_preimage,assemble_sample hF]
    rw [pointProb,eq]
    rfl
  have sr : HasSum R (∑' k, q k * L k B) := matrix_mix hM hp pol mb
  have a := same_tail3 s sr (fun n hn => (high n hn B mb).tsum_eq.symm)
  have b := same_tail3 (policy_sum hq pol mb).hasSum (process_sum ν hq mb)
    (fun k hk => by rw [pol.high k hk])
  rw [r 0 (by decide),r 1 (by decide),r 2 le_rfl,hz,
    show mass ν (sample (n := 0)) B = pointProb ν 0 B from rfl] at a
  rw [← pol.low] at b
  unfold deviation
  linarith only [a,b]

variable [NullSingletonClass ν]

theorem realize_policy (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : PairStatistic ν G)
    (hp : Law p) (hq : Law q) (hc : Criterion p q 0) (he : q 2 < p 2)
    (pol : Policy ν G L) {f : LabelRule S 1} {g : LabelRule S 2} (hf : Row G f) (hg : Row G g) :
    ∃ T, Thinning G T ∧ (∀ x, T (Pair.single x) = f (fun _ => x)) ∧
      ∀ B, MeasurableSet B → (process ν p).real (T ⁻¹' B) - (process ν q).real B =
        deviation ν p q L f g B := by
  have hM := quantile_plan hp hq hc le_rfl zero_le_one
  choose H hH lH using (fun k => policy_row hG hd hM hq pol (n := k+3) (by omega))
  let F : ∀ n, LabelRule S n := fun n =>
    match n with
    | 0 => sample
    | 1 => f
    | 2 => g
    | k+3 => H k
  have hF (n : ℕ) : Row G (F n) := by
    rcases n with _|(_|(_|k))
    · exact Row.keep
    · exact hf
    · exact hg
    · exact hH k
  have high : ∀ n, 3 ≤ n → ∀ B, MeasurableSet B →
      HasSum (fun k => quantile p q n k * L k B) (p n * mass ν (F n) B) := by
    intro n hn
    rcases n with _|(_|(_|k))
    · omega
    · omega
    · omega
    · exact lH k
  refine ⟨_,assemble_thinning hF,?_,fun _ mb => policy_deviation hM hp hq he pol hF rfl high mb⟩
  intro x
  have e := assemble_sample hF (fun _ : Fin 1 => x)
  rw [Pair.one_sample] at e
  exact e

end TV
end EquivariantThinning
