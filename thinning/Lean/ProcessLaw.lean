module

public import CloudRule
public import CountTransport

@[expose] public section

/-!
# Point process laws and the passage from rows to a single deterministic map
-/
open MeasureTheory Filter Set IIDCloud
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
open Counts

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}
variable {n : ℕ} {p q : Seq} {G : Set (S ≃ᵐ S)} {T : Cloud S → Cloud S}

/-- The unordered iid law mixed over the input count. -/
def process (ν : Measure S) (p : Seq) : Measure (Cloud S) :=
  Measure.sum fun n => ENNReal.ofReal (p n) • (iid ν n).map sample

def pointProb (ν : Measure S) (n : ℕ) (B : Set (Cloud S)) :=
  (iid ν n).real (sample ⁻¹' B)

/-- Each row realizes its assigned mass on every measurable event of configurations. -/
def Delivers (ν : Measure S) (w : ℝ) (b : Seq) (f : LabelRule S n) : Prop :=
  ∀ B, MeasurableSet B → HasSum (fun k => b k * pointProb ν k B)
    (w * (iid ν n).real (f ⁻¹' B))

variable [IsProbabilityMeasure ν]

lemma pointProb_univ (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ) :
    pointProb ν n univ = 1 := by simp [pointProb,Measure.real]

lemma pointProb_zero (ν : Measure S) [IsProbabilityMeasure ν] (B : Set (Cloud S)) :
    pointProb ν 0 B = (iid ν n).real ((fun _ => (∅ : Cloud S)) ⁻¹' B) := by
  have e : sample (S := S) (n := 0) = fun _ => (∅ : Cloud S) := funext sample_empty
  by_cases h : (∅ : Cloud S) ∈ B <;> simp [pointProb,e,Measure.real,h]

lemma prob_sum (ν : Measure S) [IsProbabilityMeasure ν] (hp : Law p) (B : Set (Cloud S)) :
    Summable (fun n => p n * pointProb ν n B) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (hp.nonneg n) measureReal_nonneg)
    (fun n => mul_le_of_le_one_right (hp.nonneg n) measureReal_le_one) hp.total.summable

variable [MeasurableEq S]

lemma process_apply (ν : Measure S) [IsProbabilityMeasure ν] (hp : Law p)
    {B : Set (Cloud S)} (hB : MeasurableSet B) :
    process ν p B = ENNReal.ofReal (∑' n, p n * pointProb ν n B) := by
  rw [process,Measure.sum_apply _ hB,
    ENNReal.ofReal_tsum_of_nonneg (f := fun n => p n * pointProb ν n B)
      (fun n => mul_nonneg (hp.nonneg n) measureReal_nonneg)
      (prob_sum ν hp B)]
  apply tsum_congr
  intro n
  rw [smul_apply,smul_eq_mul,Measure.map_apply measurable_sample hB,
    ENNReal.ofReal_mul (hp.nonneg n),pointProb,measureReal_def,ENNReal.ofReal_toReal
      (measure_ne_top _ _)]

theorem process_probability (ν : Measure S) [IsProbabilityMeasure ν] (hp : Law p) :
    IsProbabilityMeasure (process ν p) where
  measure_univ := by
    rw [process_apply ν hp MeasurableSet.univ]
    simp [pointProb_univ,hp.total.tsum_eq]

theorem process_sum (ν : Measure S) [IsProbabilityMeasure ν] (hp : Law p)
    {B : Set (Cloud S)} (hB : MeasurableSet B) :
    HasSum (fun n => p n * pointProb ν n B) ((process ν p).real B) := by
  rw [measureReal_def,process_apply ν hp hB,
    ENNReal.toReal_ofReal (show 0 ≤ ∑' n, p n * pointProb ν n B from
      tsum_nonneg fun n => mul_nonneg (hp.nonneg _) measureReal_nonneg)]
  exact (prob_sum ν hp B).hasSum

lemma sum_preimage (hp : Law p) (mt : Measurable T)
    {B : Set (Cloud S)} (hB : MeasurableSet B)
    (e : (process ν p).map T = process ν q) :
    HasSum (fun n => p n * pointProb ν n (T ⁻¹' B)) ((process ν q).real B) := by
  rw [← e,measureReal_def,Measure.map_apply mt hB]
  exact process_sum ν hp (hB.preimage mt)

omit [IsProbabilityMeasure ν] [MeasurableEq S] in
lemma delivers_fixed {M : ℕ → Seq} {τ : ℝ} (h : Plan p q τ M) (e : p n ≤ q n) :
    Delivers ν (p n) (M n) (sample (n := n)) := by
  intro B _
  refine (hasSum_ite_eq n (p n * pointProb ν n B)).congr_fun ?_
  intro k
  rw [h.fixed n e k]
  split
  · subst k
    rfl
  · exact zero_mul _

omit [IsProbabilityMeasure ν] [MeasurableEq S] in
lemma delivers_finite {f : LabelRule S n} {w : ℝ} {b : Seq}
    (supp : ∀ k, n ≤ k → b k = 0)
    (law : ∀ B, MeasurableSet B →
      ∑ i : Fin n, b i * pointProb ν i B = w * (iid ν n).real (f ⁻¹' B)) :
    Delivers ν w b f := by
  intro B mB
  rw [← law B mB,← Finset.sum_range (fun i => b i * pointProb ν i B)]
  exact hasSum_sum_of_ne_finset_zero fun k hk => by
    rw [supp k (le_of_not_gt (mt Finset.mem_range.mpr hk)),zero_mul]

variable [StandardBorelSpace S]

theorem of_rows (hp : Law p) (hq : Law q) {τ : ℝ} {M : ℕ → Seq}
    (hM : Plan p q τ M) (h : ∀ n, ∃ f : LabelRule S n,
      Row G f ∧ Delivers ν (p n) (M n) f) :
    ∃ T, Thinning G T ∧ (process ν p).map T = process ν q := by
  choose F hF law using h
  have ok := assemble_thinning hF
  refine ⟨assemble F,ok,?_⟩
  ext B mB
  rw [Measure.map_apply ok.meas mB,process_apply ν hp (mB.preimage ok.meas),
    process_apply ν hq mB]
  let X (n k : ℕ) := M n k * pointProb ν k B
  have row (n : ℕ) : HasSum (X n) (p n * pointProb ν n (assemble F ⁻¹' B)) := by
    have eq : sample (n := n) ⁻¹' (assemble F ⁻¹' B) = F n ⁻¹' B := by
      ext x
      simp only [mem_preimage,assemble_sample hF]
    rw [pointProb,eq]
    exact law n B mB
  have col (k : ℕ) : HasSum (fun n => X n k) (q k * pointProb ν k B) :=
    (hM.col k).mul_right _
  have sum : Summable (Function.uncurry X) := by
    refine (summable_prod_of_nonneg (fun x =>
      mul_nonneg (hM.nonneg x.1 x.2) measureReal_nonneg)).mpr ⟨fun n => (row n).summable,?_⟩
    change Summable (fun n => ∑' k, X n k)
    simp only [fun n => (row n).tsum_eq]
    exact prob_sum ν hp _
  have e := sum.tsum_comm (f := X)
  simp only [fun k => (col k).tsum_eq,fun n => (row n).tsum_eq] at e
  exact congrArg ENNReal.ofReal e.symm

end EquivariantThinning
