module

public import CodeResidual

@[expose] public section

/-! # Jointly measurable lossless compression at fixed total length -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open ProbabilityTheory UniversalPoisson.Codes
open scoped ProbabilityTheory

/-- A genuine isomorphism modulo null sets. The first scalar of the encoded
record is its prescribed total, with no extra variable in the compressed law. -/
structure Compression (μ : Measure E) (s : E → ℝ) where
  write : E → ℝ
  read : ℝ × ℝ → E
  store : MeasurePreserving (fun x => (s x,write x)) μ ((μ.map s).prod unitLaw)
  recover : MeasurePreserving read ((μ.map s).prod unitLaw) μ
  original : ∀ᵐ x ∂μ, read (s x,write x) = x
  scalars : ∀ᵐ p ∂(μ.map s).prod unitLaw, (s (read p),write (read p)) = p

variable {μ : Measure E} {s : E → ℝ}

/-- Disintegrated sampling refreshes the record while retaining the parameter. -/
lemma joint_sample (ν : Measure ℝ) [SFinite ν] (K : Kernel ℝ E) [IsMarkovKernel K]
    (c : Code ℝ E K) :
    MeasurePreserving (fun p : ℝ × ℝ => (p.1,c.sample p.1 p.2))
      (ν.prod unitLaw) (ν ⊗ₘ K) := by
  have mp : Measurable (fun p : ℝ × ℝ => (p.1,c.sample p.1 p.2)) := measurable_fst.prodMk c.ms
  refine ⟨mp,?_⟩
  ext A hA
  rw [Measure.map_apply mp hA,Measure.compProd_apply hA,
    Measure.prod_apply (mp hA)]
  apply lintegral_congr
  intro t
  rw [← c.law t,Measure.map_apply (c.sample_meas t) (measurable_prodMk_left hA)]
  rfl

variable [IsProbabilityMeasure μ] [StandardBorelSpace E]

/-- A jointly measurable conditional sampler is enough to recover the record in
both directions. The graph law also guarantees the exact value of its sum. -/
def compressFromCode (ms : Measurable s) (K : Kernel ℝ E) [IsMarkovKernel K]
    (joint : (μ.map s) ⊗ₘ K = μ.map (fun x => (s x,x))) (c : Code ℝ E K) :
    Compression μ s := by
  let f : E → ℝ × ℝ := fun x => (s x,c.encode (s x) x)
  let g := uncurry c.sample
  have mf : Measurable f := ms.prodMk (c.me.comp (ms.prodMk measurable_id))
  have mg : Measurable g := c.ms
  have m := joint_sample (μ.map s) K c
  rw [joint] at m
  have e : ((μ.map s).prod unitLaw).map g = μ := by
    have eq := congrArg (fun ρ : Measure (ℝ × E) => ρ.map Prod.snd) m.map_eq
    have mi : Measurable (fun x => (s x,x)) := ms.prodMk measurable_id
    rw [Measure.map_map measurable_snd m.measurable,
      Measure.map_map measurable_snd mi] at eq
    exact eq.trans (Measure.map_id (μ := μ))
  have support : ∀ᵐ x ∂μ.map (fun x => (s x,x)), s x.2 = x.1 := by
    apply (ae_map_iff (ms.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (ms.comp measurable_snd) measurable_fst)).mpr
    exact Eventually.of_forall fun _ => rfl
  have re : ∀ᵐ p ∂(μ.map s).prod unitLaw, s (g p) = p.1 :=
    m.quasiMeasurePreserving.ae support
  have rs : ∀ᵐ p ∂(μ.map s).prod unitLaw, c.encode p.1 (g p) = p.2 :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (c.me.comp (measurable_fst.prodMk mg)) measurable_snd)).mpr
      (Eventually.of_forall c.seed)
  have fg : f ∘ g =ᵐ[(μ.map s).prod unitLaw] id := by
    filter_upwards [re,rs] with p hp hq
    change (s (g p), c.encode (s (g p)) (g p)) = p
    rw [hp,hq]
  refine ⟨fun x => c.encode (s x) x,g,⟨mf,?_⟩,⟨mg,e⟩,?_,fg⟩
  · change μ.map f = _
    conv => lhs; rw [← e]
    rw [Measure.map_map mf mg,Measure.map_congr fg,Measure.map_id]
  change ∀ᵐ x ∂μ, g (f x) = x
  rw [← e]
  apply (ae_map_iff mg.aemeasurable (measurableSet_eq_fun (mg.comp mf) measurable_id)).mpr
  exact fg.mono fun p hp => congrArg g hp

/-- Do not assume a conditional law or a conditional inverse. A uniform residual
independent of the scalar statistic suffices to construct both. -/
theorem compression_exists {u : E → ℝ} (ms : Measurable s) (mu : Measurable u)
    (h : μ.map (fun x => (s x,u x)) = (μ.map s).prod unitLaw) :
    Nonempty (Compression μ s) := by
  obtain ⟨v,_⟩ := (show ∀ᵐ _x ∂μ, True from Eventually.of_forall fun _ => trivial).exists
  let : Nonempty E := ⟨v⟩
  obtain ⟨K,m,d,e⟩ := residual_kernel ms mu h
  exact ⟨compressFromCode ms K e (kernelCode K)⟩

end RenewalSymmetry.Segment
