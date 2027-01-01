module

public import FamilyKernel
public import ConfigStandard
public import Euclidean
public import Mathlib.Probability.Kernel.Disintegration.Unique

@[expose] public section

/-!
# Simultaneous versions of inverses

Choose no measurable family of initial inverses. Instead disintegrate
the single kernel of (output, input). At every parameter its conditional
law is a point mass almost everywhere. A Borel reader of point masses
then supplies the required joint version.
-/
open MeasureTheory MeasurableSpace Set Function ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory
noncomputable section
namespace UniversalPoisson

variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T]
  [StandardBorelSpace X] [Nonempty X]

def atomReader (L : Kernel T X) (t : T) : X :=
  (measurableEmbedding_embeddingReal X).invFun
    ((∫⁻ x, ENNReal.ofReal (embeddingReal X x) ∂L t).toReal -
      (∫⁻ x, ENNReal.ofReal (-embeddingReal X x) ∂L t).toReal)

theorem atomReader_meas (L : Kernel T X) : Measurable (atomReader L) := by
  apply (measurableEmbedding_embeddingReal X).measurable_invFun.comp
  exact (((measurable_embeddingReal X).ennreal_ofReal.lintegral_kernel
    (κ := L)).ennreal_toReal.sub
    ((measurable_embeddingReal X).neg.ennreal_ofReal.lintegral_kernel
      (κ := L)).ennreal_toReal)

theorem read_dirac (L : Kernel T X) (t : T) (x : X) (h : L t = Measure.dirac x) :
    atomReader L t = x := by
  unfold atomReader
  rw [h,lintegral_dirac,lintegral_dirac,ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal']
  have eq : max (embeddingReal X x) 0 - max (-embeddingReal X x) 0 =
      embeddingReal X x := by cases le_total (embeddingReal X x) 0 <;> grind
  rw [eq]
  exact (measurableEmbedding_embeddingReal X).leftInverse_invFun x

variable [StandardBorelSpace Y]

theorem parameter_inverse (K : Kernel T X) [IsMarkovKernel K] {F : T × X → Y}
    (mf : Measurable F) :
    ∃ G : T × Y → X, Measurable G ∧ ∀ t,
      (∃ g : Y → X, Measurable g ∧ ∀ᵐ x ∂K t, g (F (t,x)) = x) →
      ∀ᵐ x ∂K t, G (t,F (t,x)) = x := by
  let f := fun z => (F z,z.2)
  have m : Measurable f := mf.prodMk measurable_snd
  let J := (Kernel.id ×ₖ K).map f
  have hj (t : T) : J t = (K t).map (fun x => (F (t,x),x)) := by
    rw [Kernel.map_apply _ m,Kernel.prod_apply,Kernel.id_apply,
      Measure.dirac_prod,Measure.map_map m measurable_prodMk_left]
    rfl
  have mp (t : T) : Measurable (fun x => (F (t,x),x)) := m.comp measurable_prodMk_left
  have : IsMarkovKernel J := by
    constructor
    intro t
    constructor
    rw [hj,Measure.map_apply (mp t)
      MeasurableSet.univ,preimage_univ,measure_univ]
  have fst (t : T) : (J t).fst = (K t).map (fun x => F (t,x)) := by
    rw [hj,Measure.fst,Measure.map_map measurable_fst (mp t)]
    rfl
  refine ⟨atomReader J.condKernel,atomReader_meas _,?_⟩
  rintro t ⟨g,mg,hg⟩
  have mt : Measurable (fun x => F (t,x)) := mf.comp measurable_prodMk_left
  have he : J t = (J t).fst ⊗ₘ Kernel.deterministic g mg := by
    rw [fst,hj,Measure.compProd_deterministic mg,
      Measure.map_map (show Measurable (fun y => (y,g y)) from measurable_id.prodMk mg) mt]
    apply Measure.map_congr
    filter_upwards [hg] with x hx
    exact Prod.ext rfl hx.symm
  have h1 := eq_condKernel_of_measure_eq_compProd _ he
  have h2 := J.condKernel_apply_eq_condKernel t
  rw [Kernel.fst_apply] at h2
  have h3 : ∀ᵐ y ∂(K t).map (fun x => F (t,x)), J.condKernel (t,y) = Measure.dirac (g y) := by
    rw [← fst]
    filter_upwards [h1,h2] with y hy hy'
    rw [← hy,Kernel.deterministic_apply] at hy'
    exact hy'
  filter_upwards [hg,ae_of_ae_map mt.aemeasurable h3] with x hx hx'
  exact (read_dirac _ _ _ hx').trans hx

theorem joint_inverse (K : Kernel T X) [IsMarkovKernel K] {F : X → Y}
    (mf : Measurable F)
    (hi : ∀ t, ∃ g : Y → X, Measurable g ∧ ∀ᵐ x ∂K t, g (F x) = x) :
    ∃ G : T × Y → X, Measurable G ∧ ∀ t, ∀ᵐ x ∂K t, G (t,F x) = x := by
  obtain ⟨G,m,h⟩ := parameter_inverse K (F := fun z => F z.2) (mf.comp measurable_snd)
  exact ⟨G,m,fun t => h t (hi t)⟩

/-- The positive-rate restriction avoids assuming a process at intensity zero. -/
theorem joint_inverse_euclidean {d : ℕ} {P : ℝ≥0 → Measure (Process d)} (h : Laws P)
    {F : Process d → Process d} (mf : Measurable F)
    (hi : ∀ r, 0 < r → ∃ g : Process d → Process d, Measurable g ∧
      ∀ᵐ x ∂P r, g (F x) = x) :
    ∃ G : Set.Ioi (0 : ℝ≥0) × Process d → Process d, Measurable G ∧
      ∀ r : Set.Ioi (0 : ℝ≥0), ∀ᵐ x ∂P r, G (r,F x) = x := by
  have : Nonempty (Process d) := ⟨Config.ofCloud ∅⟩
  let K := familyKernel (P := fun r : Set.Ioi (0 : ℝ≥0) => P r)
    measurable_subtypeVal (fun r => h r r.property)
  exact joint_inverse K mf (fun r => hi r r.property)

end UniversalPoisson
