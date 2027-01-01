module

public import SpareUniform
public import Marked
public import Ports

@[expose] public section

/-!
# Producing independent marks from one seed

A single uniform real yields any prescribed finite iid list of marks.
Marking a projected ordered tuple is measurable and commutes with moving
the positions by a Borel automorphism.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube ProbabilityTheory
open UniversalPoisson.Codes
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Marked

lemma mark_list (k : ℕ) :
    ∃ g : ℝ → Tuple ℝ k, MeasurePreserving g unitLaw (iid unitLaw k) := by
  let ν := iid unitLaw (k+1)
  have n : NullSingletonClass ν := by
    constructor
    intro x
    rw [show ν = iid unitLaw (k+1) from rfl,Measure.pi_singleton]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (measure_singleton _)
  have : ∀ t : Unit, NullSingletonClass (Kernel.const Unit ν t) := fun _ => n
  let C := kernelCode (Kernel.const Unit ν)
  have h : MeasurePreserving (C.sample ()) unitLaw ν :=
    ⟨C.sample_meas (),C.law ()⟩
  exact ⟨_,(mp_take unitLaw (Nat.le_succ k)).comp h⟩

def marks (k : ℕ) : ℝ → Tuple ℝ k := (mark_list k).choose

lemma mp_marks (k : ℕ) : MeasurePreserving (marks k) unitLaw (iid unitLaw k) :=
  (mark_list k).choose_spec

variable {S : Type*} {k n : ℕ}

def attach (p : Tuple S k × ℝ) : Tuple (S × ℝ) k := fun i => (p.1 i,marks k p.2 i)

lemma erase_attach {x : Tuple S k} (hx : Injective x) (u : ℝ) :
    erase (sample (attach (x,u))) = sample x := erase_sample hx (marks k u)

variable [MeasurableSpace S] {ν : Measure S}

lemma measurable_attach : Measurable (attach (S := S) (k := k)) := by
  exact Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp ((mp_marks k).measurable.comp measurable_snd))

abbrev liftMove (g : S ≃ᵐ S) := g.prodCongr (MeasurableEquiv.refl ℝ)

lemma attach_move (g : S ≃ᵐ S) (x : Tuple S k) (u : ℝ) :
    sample (attach (g ∘ x,u)) = (sample (attach (x,u))).move (liftMove g) :=
  move_sample (liftMove g) (attach (x,u))

lemma attach_mp (ν : Measure S) [IsProbabilityMeasure ν] (k : ℕ) :
    MeasurePreserving attach ((iid ν k).prod unitLaw) (iid (ν.prod unitLaw) k) := by
  have z := (measurePreserving_arrowProdEquivProdArrow S ℝ (Fin k)
    (fun _ => ν) (fun _ => unitLaw)).symm
  exact z.comp ((MeasurePreserving.id _).prod (mp_marks k))

omit [MeasurableSpace S] in
lemma proper_omits (e : Port k n) (lt : k < n) :
    ∃ i, ∀ x y : Tuple S n, (∀ j, j ≠ i → x j = y j) → x ∘ e = y ∘ e := by
  have ns : ¬ Surjective e := fun h => lt.not_ge (by
    simpa using Fintype.card_le_of_surjective _ h)
  obtain ⟨i,hi⟩ := not_forall.mp ns
  exact ⟨i,fun x y same => funext fun j => same (e j) (fun he => hi ⟨j,he⟩)⟩

end Marked
end PoissonGroups
