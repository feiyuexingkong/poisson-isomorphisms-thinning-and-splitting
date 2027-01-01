module

public import SeedSymmetry

@[expose] public section

/-!
# Translation frames for a countable array of disjoint charts

In applications a chart is the left translation of the base subgroup
by one representative of its coset. Any change of representatives
preserving the nested cells induces the required coordinate action.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S L : Type*} [Group S] [MeasurableSpace S] [MeasurableMul₂ S]
  [MeasurableInv S] [StandardBorelSpace S] [Group L] [MeasurableSpace L]
  [MeasurableMul₂ L] [MeasurableInv L] [StandardBorelSpace L]

def pairLabel (P : Tuple S 2) := embeddingReal S ((P 0)⁻¹ * P 1)

lemma pairLabel_meas : Measurable (pairLabel (S := S)) :=
  (measurable_embeddingReal _).comp ((measurable_pi_apply 0).inv.mul (measurable_pi_apply 1))

def translationFrames (c : I → S → L) (mc : ∀ i, Measurable (c i)) :
    Frames I S 2 where
  label := Sum.elim (fun _ => 0) pairLabel
  key i P j x := Sum.elim (fun _ => 0)
    (fun Q : Tuple S 2 => embeddingReal L ((c i (Q 0))⁻¹ * c j x)) P
  label_meas := measurable_fun_sum measurable_const pairLabel_meas
  key_meas i j := by
    classical
    let b : OptFrame S 2 → L := Sum.elim (fun _ => 1) (fun P => c i (P 0))
    have mb : Measurable b := measurable_fun_sum measurable_const
      ((mc i).comp (measurable_pi_apply 0))
    let f := fun p : OptFrame S 2 × S => embeddingReal L ((b p.1)⁻¹ * c j p.2)
    have mf : Measurable f := (measurable_embeddingReal _).comp
      ((mb.comp measurable_fst).inv.mul ((mc j).comp measurable_snd))
    have h : Measurable (fun p : OptFrame S 2 × S =>
        if p.1 ∈ range Sum.inr then f p else 0) := by
      exact Measurable.ite (measurableSet_range_inr.preimage measurable_fst) mf measurable_const
    convert h using 1
    funext p
    rcases p with ⟨_ | _,x⟩ <;> simp [b,f]

variable (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {c : I → S → L} (mc : ∀ i, Measurable (c i))

lemma translation_ready (hc : Injective (uncurry c)) :
    AdequateFrames ν (translationFrames c mc) := by
  constructor
  · intro i
    refine ⟨range Sum.inr,measurableSet_range_inr,
      Eventually.of_forall (fun p => ⟨p,rfl⟩),?_⟩
    rintro _ ⟨P,rfl⟩ ⟨j,x⟩ ⟨k,y⟩ e
    change embeddingReal L ((c i (P 0))⁻¹ * c j x) =
      embeddingReal L ((c i (P 0))⁻¹ * c k y) at e
    exact hc (mul_left_cancel ((measurableEmbedding_embeddingReal _).injective e))
  intro t
  have m : Measurable (fun p : S × S => embeddingReal S (p.1⁻¹ * p.2)) :=
    (measurable_embeddingReal _).comp (measurable_fst.inv.mul measurable_snd)
  have q : ∀ᵐ p ∂ν.prod ν, embeddingReal S (p.1⁻¹ * p.2) ≠ t := by
    apply (Measure.ae_prod_iff_ae_ae (m (measurableSet_singleton t).compl)).mpr
    filter_upwards with x
    have inj : Injective (fun y => embeddingReal S (x⁻¹ * y)) :=
      (measurableEmbedding_embeddingReal _).injective.comp (mul_right_injective _)
    exact measure_eq_zero_iff_ae_notMem.mp
      ((Set.subsingleton_singleton.preimage inj).measure_zero _)
  exact (mp_pair ν (show (0 : Fin 2) ≠ 1 by decide)).quasiMeasurePreserving.ae q

theorem translation_preserves {e : I ≃ I} {g : I → S ≃ᵐ S} (N : Nest I)
    (he : ∀ i k j, e j ∈ N.cell (e i) k ↔ j ∈ N.cell i k)
    (hg : ∀ i, g i ∈ lefts S) (t : L) (hz : ∀ i x, c (e i) (g i x) = t * c i x) :
    Preserves N (translationFrames c mc) (lefts S) e g where
  cell := he
  localMap := hg
  labels i P := by
    rcases P with _ | P
    · rfl
    obtain ⟨s,hs⟩ := hg i
    rw [← hs]
    change embeddingReal S ((s * P 0)⁻¹ * (s * P 1)) =
      embeddingReal S ((P 0)⁻¹ * P 1)
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  keys i P j x := by
    rcases P with _ | P
    · rfl
    change embeddingReal L ((c (e i) (g i (P 0)))⁻¹ * c (e j) (g j x)) =
      embeddingReal L ((c i (P 0))⁻¹ * c j x)
    rw [hz,hz,mul_inv_rev,mul_assoc,inv_mul_cancel_left]


theorem translations [Countable I] [Infinite I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [ν.IsMulLeftInvariant] (hc : Injective (uncurry c)) (N : Nest I)
    {a b : ℝ} (hs : Scale a b) (hle : b ≤ a) :
    ∃ F H A B, BlockSplit ν (lefts S) a b 2 F H ∧
      MarkedHierarchy N ν hs.cpos hs.dpos F H A B ∧
      Equivariant N (translationFrames c mc) (lefts S) A ∧
      Equivariant N (translationFrames c mc) (lefts S) B ∧
      ∀ i k, ExactCell (N.cell i k) (clouds I ν (add_pos hs.cpos hs.dpos)) a b A B := by
  refine equivariant_hierarchy N _ (translation_ready ν mc hc) ?_ (fun _ hn => ⟨groupCode ν hn⟩)
    (le_refl 2) hs.cpos hs.dpos (translationPlan hs hle)
  rintro _ ⟨s,rfl⟩
  exact measurePreserving_mul_left ν s

end Binary
end PoissonGroups
