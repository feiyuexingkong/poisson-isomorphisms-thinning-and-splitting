module

public import PriceLower

@[expose] public section

/-!
# A reference process supported on the empty set and singletons
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts Necessity Pair

def binary (s : ℝ) : Counts.Seq
  | 0 => 1 - s
  | 1 => s
  | _+2 => 0

variable {s t : ℝ} {p q : Counts.Seq}

theorem binary_law (hs : 0 ≤ s) (hs' : s ≤ 1) : Law (binary s) := by
  constructor
  · rintro (_|(_|k))
    · exact sub_nonneg.mpr hs'
    · exact hs
    · exact le_rfl
  · have e : HasSum (binary s) (before (binary s) 2) := by
      refine hasSum_sum_of_ne_finset_zero ?_
      intro k hk
      have a : 2 ≤ k := le_of_not_gt (mt Finset.mem_range.mpr hk)
      rcases k with _|(_|k)
      · omega
      · omega
      · rfl
    simpa [before_succ,binary] using e

lemma Law_le_one (hp : Law p) (i : ℕ) : p i ≤ 1 := by
  have h := before_bound hp.nonneg hp.total (i+1)
  rw [before_succ] at h
  exact (le_add_of_nonneg_left (before_nonneg hp.nonneg i)).trans h

def tail (p : Counts.Seq) (k : ℕ) := 1 - before p k

lemma tail_nonneg (hp : Law p) (k : ℕ) : 0 ≤ tail p k :=
  sub_nonneg.mpr (before_bound hp.nonneg hp.total _)

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν]
variable {G : Set (S ≃ᵐ S)} {T : Cloud S → Cloud S}
variable {B : Set (Cloud S)}

def onPoints (A : Set S) := {c : Cloud S | c.card = 1 ∧ count A c = 1}

omit [StandardBorelSpace S] in
lemma points_meas {A : Set S} (m : MeasurableSet A) : MeasurableSet (onPoints A) :=
  (measurableSet_eq_fun measurable_card measurable_const).inter
    (measurableSet_eq_fun (measurable_count m) measurable_const)

omit [MeasurableSpace S] [StandardBorelSpace S] in
@[simp] lemma points_single {A : Set S} {x : S} : single x ∈ onPoints A ↔ x ∈ A := by
  classical
  by_cases h : x ∈ A
  · have e : count A (single x) = 1 := by
      rw [count, show ((single x).pts.filter (· ∈ A)) = {x} by
        ext y
        simp only [Finset.mem_filter,mem_single,Finset.mem_singleton]
        exact ⟨And.left,fun hy => ⟨hy,hy.symm ▸ h⟩⟩]
      exact Finset.card_singleton _
    exact iff_of_true ⟨card_single x,e⟩ h
  · have e : count A (single x) = 0 := by
      rw [count,Finset.card_eq_zero]
      ext y
      simp only [Finset.mem_filter,mem_single,Finset.notMem_empty,iff_false]
      exact fun a => h (a.1 ▸ a.2)
    exact iff_of_false (fun a => Nat.zero_ne_one (e.symm.trans a.2)) h

omit [MeasurableSpace S] [StandardBorelSpace S] in
@[simp] lemma points_empty {A : Set S} : (∅ : Cloud S) ∉ onPoints A := by
  simp [onPoints]

omit [MeasurableSpace S] [StandardBorelSpace S] in
lemma single_preimage (A : Set S) : single ⁻¹' onPoints A = A := by
  ext
  exact points_single

omit [StandardBorelSpace S] in
lemma point_empty (ν : Measure S) [IsProbabilityMeasure ν] (h : (∅ : Cloud S) ∉ B) :
    pointProb ν 0 B = 0 := by
  rw [pointProb_zero (n := 1)]
  simp [Measure.real,h]

lemma binary_prob (ν : Measure S) [IsProbabilityMeasure ν]
    (hs : 0 ≤ s) (hs' : s ≤ 1) (mb : MeasurableSet B) :
    (process ν (binary s)).real B =
      (1 - s) * pointProb ν 0 B + s * pointProb ν 1 B := by
  have a := process_sum ν (binary_law hs hs') mb
  have b : HasSum (fun k => binary s k * pointProb ν k B)
      (before (fun k => binary s k * pointProb ν k B) 2) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro k hk
    have l : 2 ≤ k := le_of_not_gt (mt Finset.mem_range.mpr hk)
    rcases k with _|(_|k)
    · omega
    · omega
    · simp [binary]
  simpa [before_succ,binary] using a.unique b

lemma binary_noempty (ν : Measure S) [IsProbabilityMeasure ν]
    (hs : 0 ≤ s) (hs' : s ≤ 1) (mb : MeasurableSet B) (h : (∅ : Cloud S) ∉ B) :
    (process ν (binary s)).real B = s * ν.real (single ⁻¹' B) := by
  rw [binary_prob ν hs hs' mb,point_empty ν h,pointProb_one ν mb,mul_zero,zero_add]

lemma binary_points (ν : Measure S) [IsProbabilityMeasure ν]
    (hs : 0 ≤ s) (hs' : s ≤ 1) {A : Set S} (m : MeasurableSet A) :
    (process ν (binary s)).real (onPoints A) = s * ν.real A := by
  rw [binary_noempty ν hs hs' (points_meas m) points_empty,single_preimage]

lemma process_lower (ν : Measure S) [IsProbabilityMeasure ν] (hp : Law p)
    (mb : MeasurableSet B) (k : ℕ) :
    before (fun i => p i * pointProb ν i B) k ≤ (process ν p).real B :=
  before_bound (fun _ => mul_nonneg (hp.nonneg _) measureReal_nonneg) (process_sum ν hp mb) _

lemma process_upper (ν : Measure S) [IsProbabilityMeasure ν] (hp : Law p)
    (mb : MeasurableSet B) (k : ℕ) :
    (process ν p).real B ≤ before (fun i => p i * pointProb ν i B) k + tail p k := by
  have h := before_bound (fun i => sub_nonneg.mpr
    (mul_le_of_le_one_right (hp.nonneg i) (show pointProb ν i B ≤ 1 from measureReal_le_one)))
    (hp.total.sub (process_sum ν hp mb)) k
  change before (fun i => p i - p i * pointProb ν i B) k ≤ _ at h
  rw [before,Finset.sum_sub_distrib] at h
  unfold tail before
  linarith only [h]

lemma test_loss_rev (hp : Law p) (hq : Law q) (ht : Thinning G T) (mb : MeasurableSet B) :
    (process ν q).real B - (process ν p).real (T ⁻¹' B) ≤ loss ν p q T := by
  have h := out_prob ν hp ht
  have h' := process_probability ν hq
  have e := test_rev (μ := (process ν p).map T) (ν := process ν q) mb
  rw [measureReal_def,measureReal_def,Measure.map_apply ht.meas mb] at e
  exact e

theorem kept_test (hp : Law p) (ht : Thinning G T) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (p 1 - s) * ν.real (kept T) ≤ loss ν p (binary s) T := by
  have m := points_meas (kept_meas ht)
  have h := test_loss (η := ν) hp (binary_law hs hs') ht m
  have b := row_bound ν hp (m.preimage ht.meas) 1
  rw [pointProb_one ν (m.preimage ht.meas)] at b
  have sub : kept T ⊆ single ⁻¹' (T ⁻¹' onPoints (kept T)) := by
    intro x hx
    change T (single x) ∈ onPoints (kept T)
    rw [show T (single x) = single x from hx]
    exact points_single.mpr hx
  have a := (mul_le_mul_of_nonneg_left (measureReal_mono sub) (hp.nonneg 1)).trans b
  rw [binary_points ν hs hs' (kept_meas ht)] at h
  rw [sub_mul]
  exact (sub_le_sub a le_rfl).trans h

lemma dist_symm {X : Type*} [MeasurableSpace X] (μ ξ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ] :
    dist μ ξ = dist ξ μ := by
  apply le_antisymm
  · exact dist_le fun _ m => (abs_sub_comm _ _).le.trans (abs_le_dist m)
  · exact dist_le fun _ m => (abs_sub_comm _ _).le.trans (abs_le_dist m)

lemma dist_noempty {X : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ] (x : X) {d : ℝ}
    (h : ∀ B, MeasurableSet B → x ∉ B → |μ.real B - ξ.real B| ≤ d) :
    dist μ ξ ≤ d := by
  refine dist_le fun B m => ?_
  by_cases hx : x ∈ B
  · have e := h _ m.compl (not_not.mpr hx)
    rw [measureReal_compl m,measureReal_compl m,
      show μ.real univ = 1 by simp [Measure.real],show ξ.real univ = 1 by simp [Measure.real],
      sub_sub_sub_cancel_left,abs_sub_comm] at e
    exact e
  · exact h B m hx

end TV
end EquivariantThinning
