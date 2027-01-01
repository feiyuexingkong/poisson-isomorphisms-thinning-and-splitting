module

public import ExteriorLaw

@[expose] public section

/-!
# Available singleton mass outside a prescribed invariant set
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts Pair EquivariantThinning.Ordering

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
variable {G : Set (S ≃ᵐ S)} {K : Set S} {D : Set (S × S)}
variable {p : Counts.Seq} {t : ℝ} {B : Set (Cloud S)}

def capacity (ν : Measure S) (D : Set (S × S)) (K : Set S) : Counts.Seq
  | 0 => 0
  | 1 => 0
  | 2 => available ν D K
  | n+3 => 1 - ν.real K ^ (n+3)

def supply (ν : Measure S) (p : Counts.Seq) (D : Set (S × S)) (K : Set S) :=
  ∑' n, p n * capacity ν D K n

lemma capacity_unit (ν : Measure S) [IsProbabilityMeasure ν] (D : Set (S × S))
    (K : Set S) (n : ℕ) :
    0 ≤ capacity ν D K n ∧ capacity ν D K n ≤ 1 := by
  rcases n with _|(_|(_|n))
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨measureReal_nonneg,measureReal_le_one⟩
  · exact ⟨sub_nonneg.mpr (pow_le_one₀ measureReal_nonneg measureReal_le_one),
      sub_le_self _ (pow_nonneg measureReal_nonneg _)⟩

lemma supply_sum (ν : Measure S) [IsProbabilityMeasure ν] (hp : Law p)
    (D : Set (S × S)) (K : Set S) :
    HasSum (fun n => p n * capacity ν D K n) (supply ν p D K) :=
  (Summable.of_nonneg_of_le
    (fun n => mul_nonneg (hp.nonneg _) (capacity_unit ν D K n).1)
    (fun n => mul_le_of_le_one_right (hp.nonneg _) (capacity_unit ν D K n).2)
      hp.total.summable).hasSum

lemma supply_nonneg (ν : Measure S) [IsProbabilityMeasure ν] (hp : Law p)
    (D : Set (S × S)) (K : Set S) : 0 ≤ supply ν p D K :=
  tsum_nonneg fun n => mul_nonneg (hp.nonneg _) (capacity_unit ν D K n).1

lemma supply_explicit (ν : Measure S) [IsProbabilityMeasure ν] (hp : Law p)
    (D : Set (S × S)) (K : Set S) :
    supply ν p D K =
      p 2 * (ν.prod ν).real (covered D \ K ×ˢ K) +
        ∑' n : ℕ, p (n+3) * (1 - ν.real K ^ (n+3)) := by
  have h := (supply_sum ν hp D K).summable.sum_add_tsum_nat_add 3
  change supply ν p D K = _
  rw [supply,← h]
  simp [Finset.sum_range_succ,capacity,available]

open scoped Classical in
def keepSet (K : Set S) : LabelRule S 1 :=
  fun x => if x 0 ∈ K then sample x else ∅

variable [StandardBorelSpace S]

lemma keepSet_row (k : InvariantSet G K) : Row G (keepSet K) := by
  refine ⟨Measurable.ite (k.meas.preimage (measurable_pi_apply 0))
    measurable_sample measurable_const,?_,?_,?_⟩
  · intro x
    unfold keepSet
    split
    · exact Finset.Subset.refl _
    · exact empty_subset _
  · intro π x
    have eq : perm π x = x := funext fun i => congrArg x (Subsingleton.elim _ _)
    rw [eq]
  · intro g hg x
    by_cases e : x 0 ∈ K <;> simp [keepSet,k.stable _ hg,e,move_sample]

lemma keepSet_mass (ν : Measure S) [IsProbabilityMeasure ν] (k : InvariantSet G K)
    (m : MeasurableSet B) (no : (∅ : Cloud S) ∉ B) :
    mass ν (keepSet K) B = ν.real (K ∩ single ⁻¹' B) := by
  have e : keepSet K ⁻¹' B = (fun x : Fin 1 → S => x 0) ⁻¹' (K ∩ single ⁻¹' B) := by
    ext x
    by_cases h : x 0 ∈ K <;> simp [keepSet,h,no,one_sample]
  rw [mass,e]
  exact (measurePreserving_eval (fun _ : Fin 1 => ν) 0).measureReal_preimage
    (k.meas.inter (m.preimage measurable_single)).nullMeasurableSet

variable [NullSingletonClass ν]

lemma exterior_row (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (stat : PairStatistic ν G) (hd : Maximal ν G D) (k : InvariantSet G K)
    (lo : 0 ≤ t) (hi : t ≤ 1) (n : ℕ) :
    ∃ f : LabelRule S (n+2), Row G f ∧ ∀ B, MeasurableSet B → (∅ : Cloud S) ∉ B →
      mass ν f B = t * capacity ν D K (n+2) * exterior ν K B := by
  rcases eq_or_lt_of_le (show 0 ≤ ν.real Kᶜ from measureReal_nonneg) with z|hp
  · refine ⟨_,Row.erase,fun B _ no => ?_⟩
    rw [exterior,← z,div_zero,mul_zero]
    simp [mass,Measure.real,no]
  rcases n with _|n
  · exact exterior_pair hG stat hd k hp lo hi
  · exact eligible_row hG stat k hp (by omega) lo hi

theorem singleton_map (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (stat : PairStatistic ν G) (hd : Maximal ν G D) (k : InvariantSet G K)
    (hp : Law p) (lo : 0 ≤ t) (hi : t ≤ 1) :
    ∃ T, Thinning G T ∧ kept T = K ∧ ∀ B, MeasurableSet B → (∅ : Cloud S) ∉ B →
      (process ν p).real (T ⁻¹' B) = p 1 * ν.real (K ∩ single ⁻¹' B) +
        t * supply ν p D K * exterior ν K B := by
  choose H hH law using exterior_row hG stat hd k lo hi
  let F : ∀ n, LabelRule S n := fun n =>
    match n with
    | 0 => fun _ => ∅
    | 1 => keepSet K
    | n+2 => H n
  have hF (n : ℕ) : Row G (F n) := by
    rcases n with _|(_|n)
    · exact Row.erase
    · exact keepSet_row k
    · exact hH n
  have ht := assemble_thinning hF
  refine ⟨_,ht,?_,?_⟩
  · ext x
    have e := assemble_sample hF (fun _ : Fin 1 => x)
    rw [one_sample] at e
    change assemble F (single x) = single x ↔ x ∈ K
    rw [e]
    change keepSet K (fun _ => x) = single x ↔ _
    have ne : (∅ : Cloud S) ≠ single x := by
      intro bad
      have l := congrArg Cloud.card bad
      simp at l
    by_cases h : x ∈ K <;> simp [keepSet,h,one_sample,ne]
  · intro B m no
    have a := process_sum ν hp (m.preimage ht.meas)
    have l := (hasSum_ite_eq (1:ℕ) (p 1 * ν.real (K ∩ single ⁻¹' B))).add
      (((supply_sum ν hp D K).mul_left t).mul_right (exterior ν K B))
    refine a.unique (l.congr_fun ?_)
    intro n
    have e : pointProb ν n (assemble F ⁻¹' B) = mass ν (F n) B := by
      have eq : sample (n := n) ⁻¹' (assemble F ⁻¹' B) = F n ⁻¹' B := by
        ext x
        simp only [mem_preimage,assemble_sample hF]
      rw [pointProb,eq]
      rfl
    rw [e]
    rcases n with _|(_|n)
    · simp [F,capacity,mass,no,Measure.real]
    · simp [F,capacity,keepSet_mass ν k m no]
    · have ne : n+2 ≠ 1 := by omega
      simp only [F,ite_eq_right ne,zero_add,law n B m no]
      ring

end TV
end EquivariantThinning
