module

public import StreamRecord

@[expose] public section

/-!
# Erasing a count with its conditional data

A single proof works for leaf configurations and vectors of child
counts. Count-zero and other zero-mass layers require no division.
-/

open MeasureTheory Set Function Filter
open scoped ENNReal Function
noncomputable section
namespace UniversalPoisson.Codes

variable {Ω X T : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace T]

theorem ext_rows {μ ν : Measure (ℕ × X)}
    (h : ∀ n : ℕ, ∀ A : Set X, MeasurableSet A → μ ({n} ×ˢ A) = ν ({n} ×ˢ A)) : μ = ν := by
  ext S hs
  let R := fun n : ℕ => ({n} : Set ℕ) ×ˢ (Prod.mk n ⁻¹' S)
  have hm (n : ℕ) : MeasurableSet (R n) :=
    (measurableSet_singleton _).prod (hs.preimage measurable_prodMk_left)
  have hd : Pairwise (Disjoint on R) := by
    intro m n hmn
    refine disjoint_left.mpr fun p hp hq => ?_
    exact hmn ((show p.1 = m from hp.1).symm.trans hq.1)
  have eq : S = ⋃ n, R n := by
    ext p
    simp [R]
  rw [eq,measure_iUnion hd hm,measure_iUnion hd hm]
  exact tsum_congr fun n => h n _ (hs.preimage measurable_prodMk_left)

variable {f : (ℕ × T) × Stream → X} (c : Record f) (t : T) (N : Ω → ℕ) (D : Ω → X)

def output (p : Ω × ℝ) : ℝ := c.put ((N p.1,t),D p.1,p.2)

theorem output_meas (mn : Measurable N) (md : Measurable D) :
    Measurable (output c t N D) :=
  c.mp.comp (((mn.comp measurable_fst).prodMk measurable_const).prodMk
    ((md.comp measurable_fst).prodMk measurable_snd))

omit [MeasurableSpace T] in
theorem data_layer {μ : Measure Ω} [IsFiniteMeasure μ] (md : Measurable D) (n : ℕ)
    (h : (μ.restrict (N ⁻¹' {n})).map D = μ (N ⁻¹' {n}) • observed f (n,t)) :
    ((μ.prod unitLaw).restrict ((N ⁻¹' {n}) ×ˢ univ)).map (Prod.map D id) =
      μ (N ⁻¹' {n}) • ((observed f (n,t)).prod unitLaw) := by
  have hh : MeasurePreserving D (μ.restrict (N ⁻¹' {n})) ((μ.restrict (N ⁻¹' {n})).map D) :=
    ⟨md,rfl⟩
  rw [← Measure.restrict_prod_eq_prod_univ,(hh.prod (MeasurePreserving.id unitLaw)).map_eq,
    h,Measure.prod_smul_left]

theorem output_law {μ : Measure Ω} [IsFiniteMeasure μ]
    (mn : Measurable N) (md : Measurable D)
    (h : ∀ n, (μ.restrict (N ⁻¹' {n})).map D = μ (N ⁻¹' {n}) • observed f (n,t)) :
    (μ.prod unitLaw).map (fun p => (N p.1,output c t N D p)) =
      (μ.map N).prod unitLaw := by
  apply ext_rows
  intro n A ha
  let S := (N ⁻¹' {n}) ×ˢ (univ : Set ℝ)
  let G := fun p : X × ℝ => c.put ((n,t),p)
  have mg : Measurable G := c.mp.comp measurable_prodMk_left
  have mp : Measurable (Prod.map D (id : ℝ → ℝ)) := md.prodMap measurable_id
  have mj : Measurable (fun p => (N p.1,output c t N D p)) :=
    (mn.comp measurable_fst).prodMk (output_meas c t N D mn md)
  have data := data_layer t N D md n (h n)
  have he : (((μ.prod unitLaw).restrict S).map (Prod.map D id)).map G =
      μ (N ⁻¹' {n}) • unitLaw := by
    rw [show ((μ.prod unitLaw).restrict S).map (Prod.map D id) = _ from data,
      Measure.map_smul]
    exact congrArg (fun ρ : Measure ℝ => μ (N ⁻¹' {n}) • ρ) (c.law (n,t))
    exact mg.aemeasurable
  have val := congrArg (fun ρ : Measure ℝ => ρ A) he
  rw [Measure.map_apply mg ha,Measure.map_apply mp (ha.preimage mg),
    Measure.restrict_apply ((ha.preimage mg).preimage mp),smul_apply,
    smul_eq_mul] at val
  rw [Measure.map_apply mj ((measurableSet_singleton _).prod ha),Measure.prod_prod,
    Measure.map_apply mn (measurableSet_singleton _),← val]
  congr 1
  ext p
  simp only [mem_preimage,mem_prod,mem_singleton_iff,mem_inter_iff,S,mem_univ,
    and_true,G,output]
  by_cases hn : N p.1 = n <;> simp [hn]
  rfl

theorem output_back {μ : Measure Ω} [IsFiniteMeasure μ]
    (mn : Measurable N) (md : Measurable D)
    (h : ∀ n, (μ.restrict (N ⁻¹' {n})).map D = μ (N ⁻¹' {n}) • observed f (n,t)) :
    ∀ᵐ p ∂μ.prod unitLaw, f ((N p.1,t),word (output c t N D p)) = D p.1 ∧
      c.seed ((N p.1,t),output c t N D p) = p.2 := by
  have each (n : ℕ) : ∀ᵐ p ∂μ.prod unitLaw, N p.1 = n →
      f ((n,t),word (c.put ((n,t),D p.1,p.2))) = D p.1 ∧
        c.seed ((n,t),c.put ((n,t),D p.1,p.2)) = p.2 := by
    let S := (N ⁻¹' {n}) ×ˢ (univ : Set ℝ)
    have hs : MeasurableSet S :=
      ((measurableSet_singleton n).preimage mn).prod MeasurableSet.univ
    have hp : ∀ᵐ z ∂((μ.prod unitLaw).restrict S).map (Prod.map D id),
        f ((n,t),word (c.put ((n,t),z))) = z.1 ∧
          c.seed ((n,t),c.put ((n,t),z)) = z.2 := by
      rw [show ((μ.prod unitLaw).restrict S).map (Prod.map D id) = _
        from data_layer t N D md n (h n)]
      exact Measure.ae_smul_measure (c.back (n,t)) _
    have mp : Measurable (Prod.map D (id : ℝ → ℝ)) := md.prodMap measurable_id
    filter_upwards [(ae_restrict_iff' hs).mp (ae_of_ae_map mp.aemeasurable hp)] with p hp'
    exact fun hn => hp' ⟨hn,mem_univ _⟩
  filter_upwards [ae_all_iff.mpr each] with p hp
  exact hp (N p.1) rfl

end UniversalPoisson.Codes
