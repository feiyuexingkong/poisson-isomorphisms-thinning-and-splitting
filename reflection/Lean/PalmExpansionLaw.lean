module

public import PalmExpansion

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

open RenewalSymmetry.Segment (Piece stitch offset duration reflected offset_meas
  duration_meas stitch_meas)

variable {A : Type*} [MeasurableSpace A] {len : A → ℝ}
  {E : Set (Series A)} {τ : A → A}

lemma good_meas (hl : Measurable len) : MeasurableSet {x | Good len x} := by
  have eq : {x | Good len x} = {x | ∀ i, 0 < len (x i)} ∩
      ({x | ∀ n : ℕ, ∃ i, (n:ℝ) < pos len x i} ∩
        {x | ∀ n : ℕ, ∃ i, pos len x i < -(n:ℝ)}) := by
    ext x
    refine ⟨fun h => ⟨h.1,fun n => h.2.1 n,fun n => h.2.2 (-n)⟩,?_⟩
    rintro ⟨a,b,c⟩
    refine ⟨a,fun r => ?_,fun r => ?_⟩
    · obtain ⟨n,hn⟩ := exists_nat_gt r
      obtain ⟨i,hi⟩ := b n
      exact ⟨i,hn.trans hi⟩
    · obtain ⟨n,hn⟩ := exists_nat_gt (-r)
      obtain ⟨i,hi⟩ := c n
      exact ⟨i,hi.trans (neg_lt.mp hn)⟩
  rw [eq]
  simp_rw [Set.ofPred_forall,Set.ofPred_exists]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (hl.comp (measurable_pi_apply i))) ?_
  exact (MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (pos_meas hl i)).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun i =>
      measurableSet_lt (pos_meas hl i) measurable_const)

lemma valid_meas (hl : Measurable len) : MeasurableSet {p | Valid len p} :=
  (measurable_fst (good_meas hl)).inter (strip_meas (roof_meas hl))

lemma cuts_meas (hE : MeasurableSet E) : MeasurableSet {y | ExactCuts E y} := by
  unfold ExactCuts
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  let S := {y : Series (Piece A) | roll j (stitch y) ∈ E}
  let T := {y : Series (Piece A) | j ∈ Set.range (offset y)}
  have m : MeasurableSet S := ((roll_meas j).comp stitch_meas) hE
  have m' : MeasurableSet T := by
    change MeasurableSet {y : Series (Piece A) | ∃ k, offset y k = j}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k => measurableSet_eq_fun (offset_meas k) measurable_const
  have eq : {y : Series (Piece A) | roll j (stitch y) ∈ E ↔ j ∈ Set.range (offset y)} =
      (S ∩ T) ∪ Sᶜ ∩ Tᶜ := by
    ext y
    simp only [S,T,mem_inter_iff,mem_union,mem_compl_iff,mem_ofPred_eq]
    tauto
  rw [eq]
  exact (m.inter m').union (m.compl.inter m'.compl)

lemma admitted_meas (hl : Measurable len) (hE : MeasurableSet E) :
    MeasurableSet (Admitted len E) :=
  (measurable_fst ((stitch_meas (good_meas hl)).inter (cuts_meas hE))).inter
    (strip_meas (roof_meas (duration_meas hl)))

lemma expand_meas (hl : Measurable len) : Measurable (expand len) :=
  (center_meas hl).comp ((stitch_meas.comp measurable_fst).prodMk measurable_snd)

variable {F : Measure A} [IsProbabilityMeasure F] {P : Measure (Piece A)}

lemma Parsing.legal (a : Parsing F P E τ) (hl : Measurable len) (hp : ∀ᵐ v ∂F, 0 < len v) :
    ∀ᵐ y ∂iid P, Legal len E y :=
  (a.concatenate.quasiMeasurePreserving.ae
    (pointed_ae (good_ae hl (iid_invariant F) (iid_roof hp)))).and a.cuts

lemma Parsing.full (a : Parsing F P E τ) (hl : Measurable len) (hp : ∀ᵐ v ∂F, 0 < len v) :
    ∀ᵐ p ∂renewal P (duration len), p ∈ Admitted len E :=
  suspend_ae _ (roof_meas (duration_meas hl)) ((a.legal hl hp).mono fun _ h _ hr => ⟨h,hr⟩)

theorem Parsing.expand_mp (a : Parsing F P E τ) (hl : Measurable len)
    (hp : ∀ᵐ v ∂F, 0 < len v) (ht : mean F len ≠ ∞) :
    MeasurePreserving (expand len) (renewal P (duration len)) (renewal F len) :=
  (rebase_mp hl hp ht a.event a.positive).comp
    (suspend_map a.concatenate (roof_meas (duration_meas hl)) (reach_meas hl a.event)
      (a.cuts.mono fun _ h => h.reach_eq len))

variable [IsProbabilityMeasure P]

theorem Parsing.mean_duration (a : Parsing F P E τ) (hl : Measurable len)
    (hp : ∀ᵐ v ∂F, 0 < len v) (ht : mean F len ≠ ∞) :
    mean P (duration len) = mean F len / iid F E := by
  rw [← iid_mean P (duration_meas hl), ← mean_reach hl hp ht a.event a.positive]
  exact mean_of_mp a.concatenate (reach_meas hl a.event) (a.cuts.mono fun _ h => h.reach_eq len)

theorem Parsing.positive_duration (a : Parsing F P E τ) (hl : Measurable len)
    (hp : ∀ᵐ v ∂F, 0 < len v) : ∀ᵐ y ∂P, 0 < duration len y := by
  rw [← (iid_eval P 0).map_eq]
  exact (ae_map_iff (iid_eval P 0).measurable.aemeasurable
    (measurableSet_lt measurable_const (duration_meas hl))).mpr
    ((a.legal hl hp).mono fun _ h => h.good.1 0)

end Line
end RenewalSymmetry.Palm
