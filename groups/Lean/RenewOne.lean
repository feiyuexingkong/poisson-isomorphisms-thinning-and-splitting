module

public import MetricPoisson
public import PackCells

@[expose] public section

/-!
# Renewing the location of the unique point in a Poisson cloud
-/

open MeasureTheory Set Function Filter MeasurableSpace ProbabilityTheory
open UniversalPoisson.Codes IIDCloud FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace Homogeneous

variable {E : Type*} [MeasurableSpace E]


def alone : Set (Cloud E) := {c | c.card = 1}
def singletonAt (z : E) : Cloud E := ⟨{z}⟩

omit [MeasurableSpace E] in
lemma in_alone (z : E) : singletonAt z ∈ alone := by
  change ({z} : Finset E).card = 1
  simp

omit [MeasurableSpace E] in
lemma singleton_inj : Injective (singletonAt (E := E)) := by
  intro x y h
  simpa [singletonAt] using congrArg Cloud.pts h

omit [MeasurableSpace E] in
lemma sample_one (x : Fin 1 → E) : sample x = singletonAt (x 0) := by
  have i : Injective x := fun _ _ _ => Subsingleton.elim _ _
  ext y
  simp [mem_sample i,singletonAt,eq_comm]

lemma alone_meas : MeasurableSet (alone (E := E)) :=
  measurable_card (measurableSet_singleton _)

variable [StandardBorelSpace E]

lemma singleton_meas : Measurable (singletonAt (E := E)) := by
  have h : singletonAt (E := E) = sample ∘ (fun z => fun _ : Fin 1 => z) :=
    funext fun x => (sample_one (fun _ => x)).symm
  rw [h]
  exact measurable_sample.comp (Measurable.of_eval fun _ => measurable_id)

def uniquePoint (o : E) : Cloud E → E := by
  let : Nonempty E := ⟨o⟩
  exact (singleton_meas.measurableEmbedding singleton_inj).invFun

lemma unique_eq (o z : E) : uniquePoint o (singletonAt z) = z := by
  have : Nonempty E := ⟨o⟩
  exact (singleton_meas.measurableEmbedding singleton_inj).leftInverse_invFun _

lemma unique_meas (o : E) : Measurable (uniquePoint o) := by
  have : Nonempty E := ⟨o⟩
  exact (singleton_meas.measurableEmbedding singleton_inj).measurable_invFun

lemma singleton_eq (o : E) {c : Cloud E} (h : c ∈ alone) :
    singletonAt (uniquePoint o c) = c := by
  obtain ⟨z,e⟩ := Finset.card_eq_one.mp h
  rw [show c = singletonAt z from Cloud.ext e,unique_eq]

variable {ν : Measure E} [IsProbabilityMeasure ν] [NullSingletonClass ν]
   {a : ℝ}

lemma alone_formula {B : Set (Cloud E)} (m : MeasurableSet B) :
    process ν a (B ∩ alone) =
      ENNReal.ofReal (Real.exp (-a) * a) * ν (singletonAt ⁻¹' B) := by
  have mb := m.inter alone_meas
  rw [process,Measure.sum_apply _ mb,tsum_eq_single 1]
  · rw [smul_apply,smul_eq_mul,expTerm_one,Measure.map_apply measurable_sample mb]
    have e : sample (n := 1) ⁻¹' (B ∩ alone) =
        (fun x : Fin 1 → E => x 0) ⁻¹' (singletonAt ⁻¹' B) := by
      ext x
      simp only [mem_preimage,mem_inter_iff,sample_one,and_iff_left (in_alone _)]
    rw [e,(measurePreserving_eval (fun _ : Fin 1 => ν) 0).measure_preimage
      (m.preimage singleton_meas).nullMeasurableSet]
  intro n ne
  rw [smul_apply,smul_eq_mul,Measure.map_apply measurable_sample mb]
  apply mul_eq_zero_of_right
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_injective ν n] with x hx h
  exact ne ((card_sample hx).symm.trans h.2)

lemma alone_mass (ν : Measure E) [IsProbabilityMeasure ν] [NullSingletonClass ν] (a : ℝ) :
    process ν a alone = ENNReal.ofReal (Real.exp (-a) * a) := by
  simpa using alone_formula (ν := ν) (a := a) MeasurableSet.univ

def renew (point : ℝ → E) (u : Cloud E × ℝ) :=
  if u.1.card = 1 then singletonAt (point u.2) else u.1

theorem renew_mp {point : ℝ → E} (mp : MeasurePreserving point unitLaw ν) (a : ℝ) :
    MeasurePreserving (renew point) ((process ν a).prod unitLaw) (process ν a) := by
  have mr : Measurable (renew point) := Measurable.ite
    (alone_meas.preimage measurable_fst) (singleton_meas.comp (mp.measurable.comp measurable_snd))
    measurable_fst
  refine ⟨mr,?_⟩
  ext D m
  have e : renew point ⁻¹' D = (D \ alone) ×ˢ univ ∪
      alone ×ˢ (point ⁻¹' (singletonAt ⁻¹' D)) := by
    ext u
    simp only [renew,mem_preimage,mem_union,mem_prod,Set.mem_sdiff,mem_univ,and_true,alone,
      mem_ofPred_eq]
    split <;> tauto
  have dis : Disjoint ((D \ alone) ×ˢ univ)
      (alone ×ˢ (point ⁻¹' (singletonAt ⁻¹' D))) :=
    Set.disjoint_left.mpr fun _ h k => h.1.2 k.1
  rw [Measure.map_apply mr m,e,measure_union dis
    (alone_meas.prod (mp.measurable (singleton_meas m))),Measure.prod_prod,Measure.prod_prod,
    mp.measure_preimage (singleton_meas m).nullMeasurableSet,measure_univ,mul_one,
    alone_mass,← alone_formula m,measure_sdiff_add_inter _ alone_meas]

end Homogeneous
