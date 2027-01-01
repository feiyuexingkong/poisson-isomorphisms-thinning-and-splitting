module

public import KernelCode
public import WindowSample
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-!
# One variable-length sample from a single infinite word

Every finite injection reads an iid sample. The map to a configuration
is jointly measurable in the count, the spatial parameter and the word.
-/
open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace UniversalPoisson.Codes

section
variable {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]

theorem project {I J : Type*} [Fintype I] {e : I → J}
    (he : Function.Injective e) :
    MeasurePreserving (fun x : J → S => x ∘ e)
      (Measure.infinitePi fun _ => ν) (Measure.pi fun _ => ν) := by
  classical
  have m : Measurable (fun x : J → S => x ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine ⟨m,(Measure.pi_eq fun A hA => ?_).symm⟩
  let B := Function.extend e A (fun _ => Set.univ)
  have be (i : I) : B (e i) = A i := he.extend_apply A _ i
  have eq : (fun x : J → S => x ∘ e) ⁻¹' univ.pi A =
      (↑(Finset.univ.image e) : Set J).pi B := by
    ext x
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,Finset.mem_image,Finset.mem_univ,
      mem_univ,true_and,forall_true_left,Function.comp_apply]
    constructor
    · rintro h _ ⟨i,rfl⟩
      rw [be]
      exact h i
    · intro h i
      rw [← be]
      exact h _ ⟨i,rfl⟩
  have mb : ∀ j ∈ Finset.univ.image e, MeasurableSet (B j) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    rw [be]
    exact hA i
  rw [Measure.map_apply m (MeasurableSet.univ_pi hA),eq,Measure.infinitePi_pi _ mb,
    Finset.prod_image he.injOn]
  simp only [be]

end

abbrev Stream := ℕ → ℝ

def streamLaw : Measure Stream := Measure.infinitePi fun _ => unitLaw

instance : IsProbabilityMeasure streamLaw := by unfold streamLaw; infer_instance

variable {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {K : T → Measure E} (c : Code T E K)

def letters (t : T) (w : Stream) (n : ℕ) : Fin n → E :=
  fun i => c.sample t (w i)

theorem letters_mp (t : T) [IsProbabilityMeasure (K t)] (n : ℕ) :
    MeasurePreserving (fun w => letters c t w n) streamLaw (IIDCloud.iid (K t) n) := by
  have h := project unitLaw (Fin.val_injective (n := n))
  have m : MeasurePreserving (c.sample t) unitLaw (K t) := ⟨c.sample_meas t,c.law t⟩
  exact (measurePreserving_pi (fun _ : Fin n => unitLaw) (fun _ => K t)
    (f := fun _ => c.sample t) (fun _ => m)).comp h

variable [MetricSpace E] [MeasurableEq E]

def readLeaf (p : (ℕ × T) × Stream) : Config E :=
  draw (letters c p.1.2 p.2 p.1.1)

theorem readLeaf_meas : Measurable (readLeaf c) := by
  have m : Measurable (fun p : ℕ × T × Stream =>
      draw (letters c p.2.1 p.2.2 p.1)) := by
    apply measurable_from_prod_countable_right
    intro n
    refine draw_meas.comp (Measurable.of_eval fun i : Fin n => ?_)
    exact c.ms.comp (measurable_fst.prodMk ((measurable_pi_apply (i:ℕ)).comp measurable_snd))
  exact m.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

theorem readLeaf_law (t : T) [IsProbabilityMeasure (K t)] (n : ℕ) :
    streamLaw.map (fun w => readLeaf c ((n,t),w)) = (IIDCloud.iid (K t) n).map draw := by
  have h := letters_mp c t n
  rw [← h.map_eq,Measure.map_map draw_meas h.measurable]
  rfl

end UniversalPoisson.Codes
