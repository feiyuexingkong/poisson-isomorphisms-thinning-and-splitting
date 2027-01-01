module

public import SeedAddresses
public import SeedBlock

@[expose] public section

/-!
# Visible routes and independent tokens

Every active site may contribute an independent tag and an independent
array. Unused sites are temporarily filled in by auxiliary randomness,
then eliminated pointwise on the good event.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S : Type*} {m : ℕ} [MeasurableSpace S] [StandardBorelSpace S]
  [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]

abbrev Views (I S : Type*) (m : ℕ) := I → Sight S m
abbrev Reports (I S : Type*) (m : ℕ) := I → Report S m
abbrev Tags (I S : Type*) (m : ℕ) := Views I S m × (I → ℝ)
abbrev Route (I S : Type*) (m : ℕ) := Tags I S m → I → S → Address I

def observed (r : Reports I S m) : Views I S m := fun i => (r i).1
def targets (v : Views I S m) := fun i => (v i).1

omit [StandardBorelSpace S] [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
lemma observed_meas : Measurable (observed (I := I) (S := S) (m := m)) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).fst

omit [StandardBorelSpace S] [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
lemma targets_meas : Measurable (targets (I := I) (S := S) (m := m)) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).fst

def Serves (j : Route I S m) (p : Tags I S m) :=
  Distinct (targets p.1) (j p) ∧
  ∀ i x, x ∈ (targets p.1 i).pts →
    active (p.1 (j p i x).1) ∧
    ∀ t : I → ℝ, (∀ k, active (p.1 k) → t k = p.2 k) → j (p.1,t) i x = j p i x

def readSeeds (j : Route I S m) (p : Tags I S m) :=
  assign (targets p.1) (j (p.1,(openSeeds p.2).1)) (openSeeds p.2).2

variable {j : Route I S m}

def shiftTapes (p : Tags I S m) : Tags I S m × (Address I → ℝ) :=
  ((p.1,(openSeeds p.2).1),(openSeeds p.2).2)

omit [StandardBorelSpace S] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma shift_mp (μ : Measure (Views I S m)) [IsProbabilityMeasure μ] :
    MeasurePreserving shiftTapes (μ.prod (seeds I)) ((μ.prod (seeds I)).prod (seeds (Address I))) := by
  have h := (MeasurePreserving.id μ).prod (openSeeds_mp I)
  exact (measurePreserving_prodAssoc μ (seeds I) (seeds (Address I))).symm.comp h

def RouteMeas (j : Route I S m) : Prop :=
  ∀ i, Measurable (fun p : Tags I S m × S => j p.1 i p.2)

lemma read_meas (mj : RouteMeas j) : Measurable (readSeeds j) := by
  have m : Measurable (shiftTapes (I := I) (S := S) (m := m)) := by
    have a : Measurable (fun p : Tags I S m => openSeeds p.2) :=
      (openSeeds_mp I).measurable.comp measurable_snd
    exact (measurable_fst.prodMk a.fst).prodMk a.snd
  exact (assign_meas (targets_meas.comp measurable_fst) mj).comp m

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
lemma read_unused {v : Views I S m} {u : I → ℝ} (h : Serves j (v,(openSeeds u).1))
    {z : I → ℝ} (same : ∀ i, active (v i) → z i = u i) :
    readSeeds j (v,z) = readSeeds j (v,u) := by
  have labels (k) (a : active (v k)) : (openSeeds z).1 k = (openSeeds u).1 k := by
    simp [openSeeds,same k a]
  funext i
  ext y
  simp only [readSeeds,assign,mem_paint,comp_apply]
  apply and_congr_right
  intro hy
  obtain ⟨ha,e⟩ := h.2 i y.1 hy
  rw [e _ labels]
  change _ = (unpack (z _)).2 _ ↔ _ = _
  rw [same _ ha]
  rfl

variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma read_mp {μ : Measure (Views I S m)} [IsProbabilityMeasure μ]
    {r : ℝ} [IsProbabilityMeasure (process ν r)]
    [IsProbabilityMeasure (process (ν.prod unitLaw) r)]
    (hy : MeasurePreserving targets μ (Measure.infinitePi fun _ => process ν r))
    (mj : RouteMeas j) (h : ∀ᵐ p ∂μ.prod (seeds I), Serves j p) :
    MeasurePreserving (readSeeds j) (μ.prod (seeds I))
      (Measure.infinitePi fun _ => process (ν.prod unitLaw) r) :=
  (assign_mp (hy.comp measurePreserving_fst) mj (h.mono fun _ a => a.1)).comp (shift_mp μ)

abbrev Source (I S : Type*) (m : ℕ) := Views I S m → I → Token S → ℝ

def SourceMeas (f : Source I S m) :=
  ∀ i, Measurable (fun p : Views I S m × Token S => f p.1 i p.2)

def Works (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (f : Source I S m) (v : Views I S m) : Prop :=
  ∀ i, active (v i) →
    MeasurePreserving (fun u => f v i (rebuild ν (v i,u)).2) unitLaw unitLaw

def emit (f : Source I S m) (r : Reports I S m) :=
  fun i => f (observed r) i (r i).2

def reroll (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (p : Tags I S m) := fun i => rebuild ν (p.1 i,p.2 i)

def complete (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (f : Source I S m) (p : Tags I S m) := fun i =>
  if (p.1 i).1.card < (p.1 i).2.1 then emit f (reroll ν p) i else p.2 i

variable {f : Source I S m}

omit [StandardBorelSpace S] [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
lemma emit_meas (mf : SourceMeas f) : Measurable (emit f) :=
  Measurable.of_eval fun i => (mf i).comp
    (observed_meas.prodMk (measurable_pi_apply i).snd)

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
lemma reroll_meas : Measurable (reroll (I := I) (m := m) ν) :=
  Measurable.of_eval fun i => (rebuild_meas ν).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
lemma complete_meas (mf : SourceMeas f) : Measurable (complete ν f) :=
  Measurable.of_eval fun i => Measurable.ite
    (measurable_active.preimage ((measurable_pi_apply i).comp measurable_fst))
    ((measurable_pi_apply i).comp ((emit_meas mf).comp reroll_meas))
    ((measurable_pi_apply i).comp measurable_snd)

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
lemma complete_mp {μ : Measure (Views I S m)} (mf : SourceMeas f)
    (h : ∀ᵐ v ∂μ, Works ν f v) :
    MeasurePreserving (fun p : Tags I S m => (p.1,complete ν f p))
      (μ.prod (seeds I)) (μ.prod (seeds I)) := by
  apply fiber_mp (complete_meas mf)
  filter_upwards [h] with v hv
  let g (i : I) (u : ℝ) :=
    if (v i).1.card < (v i).2.1 then f v i (rebuild ν (v i,u)).2 else u
  have a (i) : MeasurePreserving (g i) unitLaw unitLaw := by
    by_cases e : active (v i)
    · simp only [g,ite_eq_left (show (v i).1.card < (v i).2.1 from e)]
      exact hv i e
    simp only [g,ite_eq_right (show ¬ (v i).1.card < (v i).2.1 from e)]
    exact MeasurePreserving.id _
  exact (coords a).map_eq

def output (j : Route I S m) (f : Source I S m) (r : Reports I S m) :=
  readSeeds j (observed r,emit f r)

lemma output_meas (mj : RouteMeas j) (mf : SourceMeas f) : Measurable (output j f) :=
  (read_meas mj).comp (observed_meas.prodMk (emit_meas mf))

lemma output_mp {μ : Measure (Views I S m)} [IsProbabilityMeasure μ]
    {r : ℝ} [IsProbabilityMeasure (process ν r)]
    [IsProbabilityMeasure (process (ν.prod unitLaw) r)]
    (hy : MeasurePreserving targets μ (Measure.infinitePi fun _ => process ν r))
    (mj : RouteMeas j) (mf : SourceMeas f) (w : ∀ᵐ v ∂μ, Works ν f v)
    (h : ∀ᵐ p ∂μ.prod (seeds I), Serves j p) :
    MeasurePreserving (output j f ∘ reroll ν) (μ.prod (seeds I))
      (Measure.infinitePi fun _ => process (ν.prod unitLaw) r) := by
  let c := complete_mp mf w
  have q := read_mp hy mj h
  have a := measurePreserving_fst.comp ((shift_mp μ).comp c)
  refine ⟨(output_meas mj mf).comp reroll_meas,?_⟩
  refine (Measure.map_congr ?_).trans (q.comp c).map_eq
  filter_upwards [a.quasiMeasurePreserving.ae h] with p hp
  apply read_unused (v := p.1) (u := complete ν f p) hp
  intro i hi
  exact (ite_eq_left hi).symm

end Binary
end PoissonGroups
