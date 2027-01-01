module

public import FlatDecision
public import CompactSplit
public import CloudStandard

@[expose] public section

/-!
# Visible and hidden data in a binary splitting

Each side sees its own points and the total count. It sees an ordered
frame on every large stratum. A block containing points of the other
color contributes either a uniform seed or its whole hidden small
sample. The replacement law specifies the joint distribution with all
visible data, including the selected frame.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

abbrev Sight (S : Type*) (m : ℕ) := Cloud S × ℕ × (Unit ⊕ Tuple S m)
abbrev Token (S : Type*) := ℝ × Cloud S
abbrev Report (S : Type*) (m : ℕ) := Sight S m × Token S

variable {S : Type*} {m : ℕ} [MeasurableSpace S]

def carry (g : S ≃ᵐ S) (w : Report S m) : Report S m :=
  ((w.1.1.move g,w.1.2.1,Sum.map id (fun P => g ∘ P) w.1.2.2),w.2.1,w.2.2.move g)

def active (v : Sight S m) := v.1.card < v.2.1

lemma measurable_active : MeasurableSet {v : Sight S m | active v} :=
  measurableSet_lt (measurable_card.comp measurable_fst) measurable_snd.fst

variable (ν : Measure S) [IsProbabilityMeasure ν] [StandardBorelSpace S]
  [NullSingletonClass ν]

open ProbabilityTheory in
lemma sample_source (k : ℕ) :
    ∃ g : ℝ → Cloud S, MeasurePreserving g unitLaw ((iid ν k).map sample) := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure ν
  let μ := iid ν (k+1)
  have n : NullSingletonClass μ := by
    constructor
    intro x
    rw [show μ = iid ν (k+1) from rfl,Measure.pi_singleton]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (measure_singleton _)
  have : ∀ t : Unit, NullSingletonClass (Kernel.const Unit μ t) := fun _ => n
  let C := kernelCode (Kernel.const Unit μ)
  have h : MeasurePreserving (C.sample ()) unitLaw μ :=
    ⟨C.sample_meas (),C.law ()⟩
  have s : MeasurePreserving sample (iid ν k) ((iid ν k).map sample) :=
    ⟨measurable_sample,rfl⟩
  exact ⟨_,s.comp ((mp_take ν (Nat.le_succ k)).comp h)⟩

def draw (k : ℕ) := (sample_source ν k).choose

lemma draw_mp (k : ℕ) : MeasurePreserving (draw ν k) unitLaw ((iid ν k).map sample) :=
  (sample_source ν k).choose_spec

def rebuild (p : Sight S m × ℝ) : Report S m :=
  (p.1,if p.1.1.card < p.1.2.1 then
      if p.1.2.1 ≤ m then (0,draw ν p.1.2.1 p.2) else (p.2,∅)
    else (0,∅))

lemma rebuild_meas : Measurable (rebuild (m := m) ν) := by
  have h : Measurable (uncurry (draw ν)) :=
    measurable_from_prod_countable_right fun k => (draw_mp ν k).measurable
  refine measurable_fst.prodMk (Measurable.ite
    (measurable_active.preimage measurable_fst) (Measurable.ite
      (measurableSet_le measurable_fst.snd.fst measurable_const) ?_
      (measurable_snd.prodMk measurable_const)) measurable_const)
  exact measurable_const.prodMk (h.comp (measurable_fst.snd.fst.prodMk measurable_snd))

lemma rebuild_move_large (g : S ≃ᵐ S) (Y : Cloud S) {n : ℕ} (hn : m < n)
    (P : Tuple S m) (u : ℝ) :
    rebuild ν ((Y.move g,n,Sum.inr (g ∘ P)),u) =
      carry g (rebuild ν ((Y,n,Sum.inr P),u)) := by
  by_cases e : Y.card < n <;> simp [rebuild,carry,e,hn.not_ge]

/-- A joint distribution with a token can be sampled by redrawing that
token from the visible information and an independent uniform seed. -/
def Refresh (μ : Measure (Report S m)) : Prop :=
  μ = ((μ.map Prod.fst).prod unitLaw).map (rebuild ν)

variable {ν}

theorem Refresh.sum {I : Type*} {μ : I → Measure (Report S m)} {w : I → ℝ≥0∞}
    (h : ∀ i, Refresh ν (μ i)) :
    Refresh ν (Measure.sum fun i => w i • μ i) := by
  unfold Refresh
  rw [Measure.map_sum measurable_fst.aemeasurable,Measure.prod_sum_left,
    Measure.map_sum (rebuild_meas ν).aemeasurable]
  apply congrArg Measure.sum
  funext i
  rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.prod_smul_left,
    Measure.map_smul _ (rebuild_meas ν).aemeasurable]
  exact congrArg (w i • ·) (h i)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → Sight S m}

theorem Refresh.of_joint {u : X → ℝ} (mf : Measurable f) (mu : Measurable u)
    (h : μ.map (fun x => (f x,u x)) = (μ.map f).prod unitLaw) :
    Refresh ν (μ.map (fun x => rebuild ν (f x,u x))) := by
  unfold Refresh
  have mr : Measurable (fun x => rebuild ν (f x,u x)) :=
    (rebuild_meas ν).comp (mf.prodMk mu)
  rw [Measure.map_map measurable_fst mr]
  change μ.map (rebuild ν ∘ (fun x => (f x,u x))) = ((μ.map f).prod unitLaw).map _
  rw [← Measure.map_map (rebuild_meas ν) (mf.prodMk mu),h]

theorem Refresh.idle (mf : Measurable f) (h : ∀ᵐ x ∂μ, ¬ active (f x)) :
    Refresh ν (μ.map (fun x => (f x,0,∅))) := by
  have silent : ((μ.map f).prod unitLaw).map (rebuild ν) =
      ((μ.map f).prod unitLaw).map (fun p => (p.1,0,∅)) := by
    apply Measure.map_congr
    have q : ∀ᵐ p ∂(μ.map f).prod unitLaw, ¬ active p.1 :=
      (measurePreserving_fst (μ := μ.map f) (ν := unitLaw)).quasiMeasurePreserving.ae
        ((ae_map_iff mf.aemeasurable measurable_active.compl).mpr h)
    filter_upwards [q] with p hp
    exact Prod.ext rfl (ite_eq_right hp)
  have eq : ((μ.map f).prod unitLaw).map Prod.fst = μ.map f := measurePreserving_fst.map_eq
  unfold Refresh
  rw [Measure.map_map measurable_fst (mf.prodMk measurable_const)]
  change _ = ((μ.map f).prod unitLaw).map _
  rw [silent]
  let r : Sight S m → Report S m := fun v => (v,0,∅)
  have mr : Measurable r := measurable_id.prodMk measurable_const
  change μ.map (r ∘ f) = ((μ.map f).prod unitLaw).map (r ∘ Prod.fst)
  rw [← Measure.map_map mr mf,← Measure.map_map mr measurable_fst,eq]

end Binary
end PoissonGroups
