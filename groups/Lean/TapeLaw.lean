module

public import SeedPainting

@[expose] public section

/-!
# Independent marks on Poisson block fields

Conditionally on any cloud, reordering the marks does not change their
joint law. Superposing this calculation over the count strata gives the
marked Poisson process on a block. The construction acts independently
on every member of an arbitrary field of blocks.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {S : Type*} [MeasurableSpace S] {n : ℕ}

def join (p : Tuple S n × Tuple ℝ n) : Cloud (S × ℝ) :=
  sample fun i => (p.1 i,p.2 i)

lemma join_meas [StandardBorelSpace S] : Measurable (join (S := S) (n := n)) :=
  measurable_sample.comp (Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

variable [StandardBorelSpace S] (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma tape_sample {x : Tuple S n} (hx : Injective x) :
    (seeds ℕ).map (tape (sample x)) =
      (iid unitLaw n).map (fun z => join (x,z)) := by
  let X : Class S n := ⟨sample x,card_sample hx⟩
  obtain ⟨π,e⟩ := perm_of_sample_eq hx (enum_inj X) (enum_sample X).symm
  let j : Fin n → ℕ := fun i => (π.symm i).val
  have hj : Injective j := Fin.val_injective.comp π.symm.injective
  have h : MeasurePreserving (fun u : ℕ → ℝ => u ∘ j) (seeds ℕ) (iid unitLaw n) :=
    mp_restrict_iid unitLaw hj
  have eq : tape (sample x) = (fun z => join (x,z)) ∘ (fun u : ℕ → ℝ => u ∘ j) := by
    funext u
    rw [show sample x = X.val from rfl,tape_class,e]
    change _ = sample (fun i => (x i,u (j i)))
    rw [← sample_perm π (fun i => (x i,u (j i)))]
    simp [perm,comp_def,j]
  have m : Measurable (fun z => join (x,z)) := join_meas.comp measurable_prodMk_left
  rw [eq,← Measure.map_map m h.measurable,h.map_eq]

lemma tape_iid (n : ℕ) :
    (((iid ν n).map sample).prod (seeds ℕ)).map (uncurry tape) =
      (iid (ν.prod unitLaw) n).map sample := by
  have e : (((iid ν n).map sample).prod (seeds ℕ)) =
      ((iid ν n).prod (seeds ℕ)).map (Prod.map sample id) :=
    by simpa only [Measure.map_id] using
      (Measure.map_prod_map (iid ν n) (seeds ℕ) measurable_sample measurable_id)
  have mm := (measurable_sample (n := n) (S := S)).prodMap (measurable_id (α := ℕ → ℝ))
  have p := (measurePreserving_arrowProdEquivProdArrow S ℝ (Fin n)
    (fun _ => ν) (fun _ => unitLaw)).symm
  rw [e,Measure.map_map tape_meas mm]
  refine (fibers (ρ := iid unitLaw n) (tape_meas.comp mm) join_meas ?_).trans ?_
  · filter_upwards [ae_injective ν n] with x hx using tape_sample hx
  exact (Measure.map_map measurable_sample p.measurable).symm.trans
    (congrArg (Measure.map sample) p.map_eq)

theorem tape_process (r : ℝ) :
    MeasurePreserving (uncurry tape) ((process ν r).prod (seeds ℕ))
      (process (ν.prod unitLaw) r) := by
  refine ⟨tape_meas,?_⟩
  rw [process,process,Measure.prod_sum_left,Measure.map_sum tape_meas.aemeasurable]
  apply congrArg Measure.sum
  funext n
  rw [Measure.prod_smul_left,Measure.map_smul _ tape_meas.aemeasurable,tape_iid]

variable (I : Type*)

def decorate (x : (I → Cloud S) × (I → ℕ → ℝ)) := fun i => tape (x.1 i) (x.2 i)

lemma decorate_meas : Measurable (decorate (S := S) I) :=
  by
    refine Measurable.of_eval fun i => ?_
    have a : Measurable (fun p : (I → Cloud S) × (I → ℕ → ℝ) => (p.1 i,p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact tape_meas.comp a

theorem decorate_mp {r : ℝ} [IsProbabilityMeasure (process ν r)]
    [IsProbabilityMeasure (process (ν.prod unitLaw) r)] :
    MeasurePreserving (decorate I)
      ((Measure.infinitePi (fun _ => process ν r)).prod (Measure.infinitePi fun _ => seeds ℕ))
      (Measure.infinitePi fun _ => process (ν.prod unitLaw) r) := by
  exact (coords fun _ => tape_process ν r).comp (zip_mp I (process ν r) (seeds ℕ))

end Binary
end PoissonGroups
