module

public import LabelPairs
public import OscillationEndpoint

@[expose] public section

/-!
# Attainable singleton masses on labelled copies

A transitive action on one component forces invariant sets to be
unions of labels. Every subsum of the weights is realized by a Borel
union, including for countably many components.
-/
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace EquivariantThinning
namespace Label
open TV EquivariantThinning.Ordering

variable {I S L : Type*} [MeasurableSpace S] [MeasurableSpace L]
variable {l : I → L} {w : I → ℝ} {ν : Measure S} {G : Set (S ≃ᵐ S)}

def onCopies (L : Type*) [MeasurableSpace L] (G : Set (S ≃ᵐ S)) :=
  {g | ∃ h ∈ G, g = (MeasurableEquiv.refl L).prodCongr h}

lemma onCopies_preserving (l : I → L) (w : I → ℝ)
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) :
    ∀ g ∈ onCopies L G, MeasurePreserving g (law l ν w) (law l ν w) := by
  rintro g ⟨h,hh,rfl⟩
  refine mix_preserving (MeasurableEquiv.measurable _) (fun i => ?_) _
  have a := attach l ν i
  have b := a.comp (hG h hh)
  refine ⟨MeasurableEquiv.measurable _,?_⟩
  rw [← a.map_eq,Measure.map_map (MeasurableEquiv.measurable _) a.measurable]
  exact b.map_eq.trans a.map_eq.symm

variable [IsProbabilityMeasure ν]

lemma law_real (hw : Weights w) {K : Set (L × S)} (m : MeasurableSet K) :
    (law l ν w).real K = ∑' i, w i * ν.real (Prod.mk (l i) ⁻¹' K) := by
  rw [law,mix_real hw m]
  exact tsum_congr fun i => congrArg (w i * ·)
    ((attach l ν i).measureReal_preimage m.nullMeasurableSet).symm

lemma snd_preserving (l : I → L) (hw : Weights w) :
    MeasurePreserving Prod.snd (law l ν w) ν := by
  refine ⟨measurable_snd,?_⟩
  ext A m
  rw [Measure.map_apply measurable_snd m,law,mix_apply hw (m.preimage measurable_snd)]
  have e : (fun i => w i * (labelled l ν i).real (Prod.snd ⁻¹' A)) =
      (fun i => w i * ν.real A) := by
    funext i
    rw [← (attach l ν i).measureReal_preimage (m.preimage measurable_snd).nullMeasurableSet]
    rfl
  rw [e,(hw.total.mul_right _).tsum_eq,one_mul,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem copies_statistic (l : I → L) (hw : Weights w) (h : PairStatistic ν G) :
    PairStatistic (law l ν w) (onCopies L G) := by
  obtain ⟨r,m,d,s,v⟩ := h
  have p := (snd_preserving (ν := ν) l hw).quasiMeasurePreserving
  refine ⟨fun q => r (q.1.2,q.2.2),m.comp ((measurable_snd.comp measurable_fst).prodMk
    (measurable_snd.comp measurable_snd)),?_,fun _ _ => s _ _,?_⟩
  · filter_upwards [p.ae d] with x hx
    exact fun t => p.ae (hx t)
  · rintro _ ⟨g,hg,rfl⟩ x y
    exact v g hg _ _

lemma part_eq (hw : Weights w) {K : Set (L × S)} (m : MeasurableSet K)
    {A : Set I} (h : ∀ i x, (l i,x) ∈ K ↔ i ∈ A) :
    (law l ν w).real K = part w A := by
  rw [law_real hw m]
  refine tsum_congr fun i => ?_
  by_cases hi : i ∈ A
  · have e : Prod.mk (l i) ⁻¹' K = univ := eq_univ_of_forall fun x => (h i x).mpr hi
    simp [e,hi,Measure.real]
  · have e : Prod.mk (l i) ⁻¹' K = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hi ((h i x).mp hx)
    simp [e,hi]

theorem copies_massSet [Countable I] [MeasurableSingletonClass L]
    (hl : Function.Injective l) (hw : Weights w)
    (tr : ∀ x y : S, x ≠ y → ∃ g ∈ G, g x = y) :
    massSet (law l ν w) (onCopies L G) = subsums w := by
  apply Subset.antisymm
  · rintro _ ⟨K,h,rfl⟩
    obtain ⟨x,_⟩ := (show ∀ᵐ _ ∂ν, True from Eventually.of_forall fun _ => trivial).exists
    refine ⟨{i | (l i,x) ∈ K},(part_eq hw h.meas (l := l) ?_).symm⟩
    intro i y
    by_cases e : x = y
    · subst y; exact Iff.rfl
    obtain ⟨g,hg,rfl⟩ := tr x y e
    exact h.stable _ ⟨g,hg,rfl⟩ (l i,x)
  · rintro _ ⟨A,rfl⟩
    let K : Set (L × S) := Prod.fst ⁻¹' (l '' A)
    have m : MeasurableSet K := ((to_countable A).image l).measurableSet.preimage measurable_fst
    refine ⟨K,⟨m,?_⟩,part_eq hw m ?_⟩
    · rintro _ ⟨g,hg,rfl⟩ x
      exact Iff.rfl
    · intro i x
      exact hl.mem_set_image

end Label
end EquivariantThinning
