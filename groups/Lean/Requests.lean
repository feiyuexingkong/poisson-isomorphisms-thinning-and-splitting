module

public import Renewal

@[expose] public section

/-!
# A list of requests sent only to active balls
-/

open MeasureTheory MeasurableSpace Set Filter Function
open UniversalPoisson.Codes FinitePoissonSplitting IIDCloud
open PoissonGroups PoissonGroups.Binary EquivariantThinning.Cube
open scoped ENNReal

noncomputable section
namespace Homogeneous
variable {E : Type*} [MeasurableSpace E]
variable {T H : Type*} [MeasurableSpace T] [MeasurableSpace H]
    {μ : Measure T} [IsProbabilityMeasure μ]
    {δ : Measure H} [IsProbabilityMeasure δ]
    {κ : Measure (Cloud E)} [IsProbabilityMeasure κ]
    {x : T → H} {c : T → ℕ → Cloud E}


abbrev Requests (H : Type*) := H → (ℕ → ℕ) → ℕ → Address ℕ

def Valid (u : Source E) (j : ℕ → Address ℕ) (L : ℕ → Cloud E) :=
  Injective j ∧ ∀ i, L (j i).1 ∈ u.V

open scoped Classical in
def lights (u : Source E) (L : ℕ → Cloud E) (i : ℕ) : ℕ :=
  if L i ∈ u.V then 1 else 0

open scoped Classical in
def visible (L : Reports ℕ E 2) (i : ℕ) : ℕ := if useful (L i).1 then 1 else 0

lemma lights_meas (u : Source E) : Measurable (lights u) :=
  Measurable.of_eval fun i => Measurable.ite (u.test.preimage (measurable_pi_apply i))
    measurable_const measurable_const

lemma visible_meas : Measurable (visible (E := E)) :=
  Measurable.of_eval fun i => Measurable.ite
    (useful_meas.preimage (measurable_pi_apply i).fst) measurable_const measurable_const

def send (u : ℕ → ℝ) (j : ℕ → Address ℕ) : ℕ → ℝ :=
  (openSeeds u).2 ∘ j

lemma read_meas {I Y : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    [MeasurableSpace Y] {g : T → I → Y} {k : T → I}
    (mg : Measurable g) (mk : Measurable k) :
    Measurable (fun t => g t (k t)) := by
  have e : Measurable (fun d : (I → Y) × I => d.1 d.2) :=
    measurable_from_prod_countable_left fun _ => measurable_pi_apply _
  exact e.comp (mg.prodMk mk)

lemma send_meas {u : T → ℕ → ℝ} {j : T → ℕ → Address ℕ}
    (mu : Measurable u) (mj : Measurable j) : Measurable (fun t => send (u t) (j t)) :=
  Measurable.of_eval fun i => read_meas (g := fun t => (openSeeds (u t)).2) (k := fun t => j t i)
    ((openSeeds_mp _).measurable.snd.comp mu)
    ((measurable_pi_apply i).comp mj)

lemma send_law {j : ℕ → Address ℕ} (inj : Injective j) :
    MeasurePreserving (fun u => send u j) (seeds ℕ) (seeds ℕ) :=
  (seeds_projection inj).comp (measurePreserving_snd.comp (openSeeds_mp ℕ))

def outputs (j : Requests H) (d : H × Reports ℕ E 2) :=
  ((d.1,targets (observed d.2)),
    send (fun i => (d.2 i).2.1) (j d.1 (visible d.2)))

lemma outputs_meas {j : Requests H} (mj : Measurable (uncurry j)) :
    Measurable (outputs (E := E) j) :=
  (measurable_fst.prodMk (targets_meas.comp (observed_meas.comp measurable_snd))).prodMk
    (send_meas (Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).snd.fst)
      (mj.comp (measurable_fst.prodMk (visible_meas.comp measurable_snd))))

variable {u : Source E} {f : Cloud E → Cloud E} {j : Requests H}

def request (j : Requests H) (u : Source E) (x : H) (L : ℕ → Cloud E) :=
  j x (lights u L)

def issued (j : Requests H) (u : Source E) (x : H) (L : ℕ → Cloud E) :=
  send (u.seed ∘ L) (request j u x L)

lemma request_meas (u : Source E) (mj : Measurable (uncurry j))
    (mx : Measurable x) (mc : Measurable c) :
    Measurable (fun t => request j u (x t) (c t)) :=
  mj.comp (mx.prodMk ((lights_meas u).comp mc))

lemma issued_meas (u : Source E) (mj : Measurable (uncurry j))
    (mx : Measurable x) (mc : Measurable c) :
    Measurable (fun t => issued j u (x t) (c t)) :=
  send_meas (Measurable.of_eval fun i =>
    u.measurable.comp ((measurable_pi_apply i).comp mc)) (request_meas u mj mx mc)

end Homogeneous
