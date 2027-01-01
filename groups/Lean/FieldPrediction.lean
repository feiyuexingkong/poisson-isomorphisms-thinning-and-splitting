module

public import SeedHierarchy

@[expose] public section

/-!
# Limits of prediction from a finite set of blocks

Even knowing the positions on the entire field does not determine
the marks in one nonempty block. The proof redraws the independent
mark tapes while fixing all positions.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S : Type*} {a : ℝ}

open scoped Classical in
def trim (C : Finset I) (X : I → Cloud S) (i : I) := if i ∈ C then X i else ∅

def silent (C : Finset I) : Set (I → Cloud S) := {X | ∀ i ∈ C, X i = ∅}

def strip (Y : I → Cloud (S × ℝ)) (i : I) := Marked.erase (Y i)

variable [MeasurableSpace S] [StandardBorelSpace S]

omit [StandardBorelSpace S] in
lemma trim_meas (C : Finset I) : Measurable (trim (S := S) C) := by
  classical
  refine Measurable.of_eval fun i => ?_
  by_cases h : i ∈ C
  · simp only [trim,ite_eq_left h]
    exact measurable_pi_apply i
  simp only [trim,ite_eq_right h]
  exact measurable_const

lemma strip_meas : Measurable (strip (I := I) (S := S)) :=
  Measurable.of_eval fun i => Marked.measurable_erase.comp (measurable_pi_apply i)

lemma silent_meas (C : Finset I) : MeasurableSet (silent (S := S) C) :=
  MeasurableSet.pi C.countable_toSet (fun _ _ => measurableSet_singleton _)

variable (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]

omit [NullSingletonClass ν] in
lemma prob_clouds (ha : 0 < a) : IsProbabilityMeasure (clouds I ν ha) := by
  have := process_probability ν ha.le
  exact (inferInstance : IsProbabilityMeasure (Measure.infinitePi (fun _ : I => process ν a)))

lemma silent_prob (ha : 0 < a) (C : Finset I) :
    (clouds I ν ha).real (silent C) = Real.exp (-a * C.card) := by
  have hp := process_probability ν ha.le
  have e : (process ν a).real {∅} = Real.exp (-a) :=
    Marked.blank_prob (MeasurePreserving.id (process ν a))
  have h : silent (S := S) C = Set.pi C (fun _ => {∅}) := rfl
  rw [h,measureReal_def]
  unfold clouds
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),ENNReal.toReal_prod]
  simp only [← measureReal_def,e,Finset.prod_const]
  rw [← Real.exp_natCast_mul,mul_comm]

lemma strip_decoration (X : I → Cloud S) (u : I → ℕ → ℝ) :
    strip (decorate I (X,u)) = X := by
  funext i
  let Y : Class S (X i).card := ⟨X i,rfl⟩
  exact (Marked.erase_sample (enum_inj Y) (fun k => u i k.val)).trans (enum_sample Y)

lemma field_unpredictable (ha : 0 < a) (i : I)
    {f : (I → Cloud S) → Cloud (S × ℝ)} (mf : Measurable f) :
    ∀ᵐ Y ∂clouds I (ν.prod unitLaw) ha, Y i ≠ ∅ → f (strip Y) ≠ Y i := by
  have := process_probability ν ha.le
  have := process_probability (ν.prod unitLaw) ha.le
  have d := decorate_mp ν I (r := a)
  have m : MeasurableSet {Y | Y i ≠ ∅ → f (strip Y) ≠ Y i} := by
    simp only [imp_iff_not_or,ne_eq,not_not,ofPred_or]
    exact (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).union
      (measurableSet_eq_fun (mf.comp strip_meas) (measurable_pi_apply i)).compl
  unfold clouds
  rw [← d.map_eq]
  apply (ae_map_iff d.measurable.aemeasurable m).mpr
  apply (Measure.ae_prod_iff_ae_ae (m.preimage d.measurable)).mpr
  filter_upwards with X
  let V := (f X).pts.image Prod.snd
  have hv : ∀ᵐ z ∂unitLaw, z ∉ (V : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (V.finite_toSet.measure_zero _)
  have a := (measurePreserving_eval_infinitePi (fun _ : ℕ => unitLaw) 0).comp
    (measurePreserving_eval_infinitePi (fun _ : I => seeds ℕ) i)
  filter_upwards [a.quasiMeasurePreserving.ae hv] with u hu
  rw [strip_decoration]
  intro ne eq
  have pos : 0 < (X i).card := by
    by_contra! h
    have e := (card_zero.mp (Nat.eq_zero_of_le_zero h))
    have p := congrFun (strip_decoration X u) i
    exact ne (Marked.erase_eq_empty.mp (p.trans e))
  let Y : Class S (X i).card := ⟨X i,rfl⟩
  let k : Fin (X i).card := ⟨0,pos⟩
  have inj : Injective (fun j => (enum Y j,u i j.val)) :=
    fun _ _ e => enum_inj Y (congrArg Prod.fst e)
  have mem : (enum Y k,u i 0) ∈ (decorate I (X,u) i).pts :=
    (mem_sample inj).mpr ⟨k,rfl⟩
  rw [← eq] at mem
  exact hu (Finset.mem_image.mpr ⟨_,mem,rfl⟩)

end Binary
end PoissonGroups
