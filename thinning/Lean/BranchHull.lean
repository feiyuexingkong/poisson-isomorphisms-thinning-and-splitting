module

public import CloudStandard
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

/-!
# Passing countable covers to measurable hulls and following a compatible branch
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical ENNReal Topology symmDiff
noncomputable section
namespace EquivariantThinning.Retention

variable {μ : Measure ℝ} [SFinite μ]

lemma hull_subset {s t : Set ℝ} (h : s ⊆ t) (m : MeasurableSet t) :
    ∀ᵐ b ∂μ, b ∈ toMeasurable μ s → b ∈ t := by
  rw [ae_iff]
  have e : {b | ¬ (b ∈ toMeasurable μ s → b ∈ t)} = toMeasurable μ s ∩ tᶜ := by
    ext
    simp
  have p : s ∩ tᶜ = ∅ := Set.eq_empty_of_forall_notMem fun _ x => x.2 (h x.1)
  rw [e,Measure.measure_toMeasurable_inter_of_sfinite m.compl,p,measure_empty]

variable {K : ℕ → Type*} [∀ n, Countable (K n)]
  (E : ∀ n, K n → K (n+1) → Set ℝ)

omit [SFinite μ] [∀ n, Countable (K n)] in
lemma branch {b : ℝ} (start : ∃ i j, b ∈ toMeasurable μ (E 0 i j))
    (advance : ∀ n i j, b ∈ toMeasurable μ (E n i j) →
      ∃ k, b ∈ toMeasurable μ (E (n+1) j k)) :
    ∃ d : ∀ n, K n, ∀ n, b ∈ toMeasurable μ (E n (d n) (d (n+1))) := by
  let P := fun n => {v : K n × K (n+1) // b ∈ toMeasurable μ (E n v.1 v.2)}
  obtain ⟨i,j,h⟩ := start
  let seed : P 0 := ⟨(i,j),h⟩
  let next : ∀ n, P n → P (n+1) := fun n v =>
    ⟨(v.val.2,(advance n _ _ v.property).choose),(advance n _ _ v.property).choose_spec⟩
  let path : ∀ n, P n := Nat.rec (motive := P) seed next
  exact ⟨fun n => (path n).val.1,fun n => (path n).property⟩

theorem branch_hull {Y V : Set ℝ} (m : MeasurableSet Y) (sub : V ⊆ Y)
    (cover : V ⊆ ⋃ i, ⋃ j, E 0 i j)
    (next : ∀ n i j, E n i j ⊆ ⋃ k, E (n+1) j k)
    (endpt : ∀ b ∈ Y, ∀ d : ∀ n, K n,
      (∀ n, b ∈ closure (E n (d n) (d (n+1)))) → b ∈ V) :
    NullMeasurableSet V μ := by
  let H := fun n i j => toMeasurable μ (E n i j)
  have a : ∀ᵐ b ∂μ, b ∈ toMeasurable μ V → b ∈ ⋃ i, ⋃ j, H 0 i j := by
    apply hull_subset (cover.trans ?_) (MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => measurableSet_toMeasurable _ _)
    exact iUnion_mono fun _ => iUnion_mono fun _ => subset_toMeasurable _ _
  have y : ∀ᵐ b ∂μ, ∀ n i j, b ∈ H n i j →
      b ∈ closure (E n i j) ∧ b ∈ ⋃ k, H (n+1) j k := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    have e := (next n i j).trans (iUnion_mono fun _ => subset_toMeasurable μ _)
    have q := hull_subset (μ := μ) e (MeasurableSet.iUnion fun _ => measurableSet_toMeasurable _ _)
    filter_upwards [q,hull_subset (μ := μ) (subset_closure (s := E n i j))
      isClosed_closure.measurableSet] with b p c h
    exact ⟨c h,p h⟩
  refine ⟨toMeasurable μ V,measurableSet_toMeasurable _ _,?_⟩
  filter_upwards [a,y,hull_subset (μ := μ) sub m] with b h q p
  refine ⟨fun z => subset_toMeasurable _ _ z,fun z => ?_⟩
  obtain ⟨d,u⟩ := branch (μ := μ) (b := b) E
    (by simpa only [mem_iUnion] using h z)
    (fun n i j v => mem_iUnion.mp (q n i j v).2)
  exact endpt b (p z) d (fun n => (q _ _ _ (u n)).1)

end EquivariantThinning.Retention
