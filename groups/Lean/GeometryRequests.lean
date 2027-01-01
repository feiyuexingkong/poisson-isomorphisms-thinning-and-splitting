module

public import Requests
public import FrameRanks

@[expose] public section

/-!
# Reconstructing the live sites from the exterior and the activation indicators
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

namespace Layout
variable (p : Layout F r) {X Y : Config E} {q y : E}
variable [BorelSpace E] [ProperSpace E] {A B : Config E} {z : E} {V : Set (Cloud E)}


def rank (X : Config E) (q : E) := position S.o (p.sites X) q

def available (X : Config E) (l : ℕ → ℕ) :=
  cut {q | l (p.rank X q) = 1} (p.sites X)

def extPoint (_ : Layout F r) (X : Config E) (i : ℕ) : E := by
  have : Nonempty E := ⟨S.o⟩
  exact numbered S.o X i

def address : Requests (Config E) := fun X l i =>
  let z := p.extPoint X i
  let q := p.nearest X (p.available X l) z
  (p.rank X q,p.slot X q X z,0)

lemma rank_meas {T : Type*} [MeasurableSpace T] {f : T → Config E} {u : T → E}
    (mf : Measurable f) (mu : Measurable u) :
    Measurable (fun t => p.rank (f t) (u t)) := by
  have : Nonempty E := ⟨S.o⟩
  exact (position_meas S.o).comp ((p.sites_meas.comp mf).prodMk mu)

lemma available_meas : Measurable (uncurry p.available) := by
  refine Config.variable_cut (A := fun t : Config E × (ℕ → ℕ) =>
    {q | t.2 (p.rank t.1 q) = 1}) (p.sites_meas.comp measurable_fst) ?_
  exact (read_meas measurable_fst.snd (p.rank_meas measurable_fst.fst measurable_snd))
    (measurableSet_singleton 1)

lemma extPoint_meas (i : ℕ) : Measurable (fun X => p.extPoint X i) := by
  have : Nonempty E := ⟨S.o⟩
  exact (numbered_meas S.o).comp (measurable_id.prodMk measurable_const)

lemma address_meas : Measurable (uncurry p.address) := by
  refine Measurable.of_eval fun i => ?_
  have z : Measurable (fun t : Config E × (ℕ → ℕ) => p.extPoint t.1 i) :=
    (p.extPoint_meas i).comp measurable_fst
  have h := p.nearest_meas measurable_fst p.available_meas z
  exact (p.rank_meas measurable_fst h).prodMk
    ((p.slot_meas measurable_fst h measurable_fst z).prodMk measurable_const)

lemma anchor_rank (h : q ∈ (p.sites X).pts) : p.anchor (p.rank X q) X = q := by
  have : Nonempty E := ⟨S.o⟩
  exact numbered_of_mem S.o h

lemma observation_rank (h : q ∈ (p.sites X).pts) :
    p.observations X (p.rank X q) = p.box X q := by
  rw [← p.box_of_anchor,p.anchor_rank h]

omit [BorelSpace E] [ProperSpace E] in
lemma exterior_infinite (h : X ∈ p.plentiful) : (p.exterior X).pts.Infinite :=
  Set.Infinite.mono (fun _ hy => p.outside_site ((p.is_site X _).mp hy)) h

lemma restore (u : Source E) (X : Config E) :
    p.available (p.exterior X) (lights u (p.observations X)) = p.live u.V X := by
  classical
  ext y
  simp only [available,rank,cut,mem_inter_iff,mem_ofPred_eq,
    p.sites_stable (p.edits_exterior X),live]
  apply and_congr_right
  intro h
  change lights u (p.observations X) (p.rank X y) = 1 ↔ _
  unfold lights
  rw [p.observation_rank h]
  by_cases a : p.box X y ∈ u.V <;> simp [a]

lemma host_exterior (h : p.owner V X z q) :
    p.nearest (p.exterior X) (p.live V X) z = q := by
  refine p.nearest_of ⟨h.1,?_⟩
  intro y hy n
  unfold ahead
  rw [← p.label_stable (p.owner_site h) (p.edits_exterior X),
    ← p.label_stable (p.live_iff.mp hy).1 (p.edits_exterior X)]
  exact h.2 _ hy n

lemma sent_to {u : Source E} (h : p.owner u.V X z q) (hz : z ∈ (p.exterior X).pts) :
    request p.address u (p.exterior X) (p.observations X) (position S.o (p.exterior X) z) =
      (p.rank X q,p.slot X q (p.exterior X) z,0)
    := by
  have : Nonempty E := ⟨S.o⟩
  have e := p.edits_exterior X
  have hq := p.owner_site h
  have a : p.extPoint (p.exterior X) (position S.o (p.exterior X) z) = z :=
    numbered_of_mem S.o hz
  have b : p.rank (p.exterior X) q = p.rank X q := by unfold rank; rw [p.sites_stable e]
  have c : p.slot (p.exterior X) q (p.exterior X) z = p.slot X q (p.exterior X) z :=
    (p.slot_agree hq (p.unchanged e (Or.inl hq.1.1)) (fun _ _ => Iff.rfl)).symm
  simp only [request,address,a,p.restore,p.host_exterior h,b,c]

end Layout
end Homogeneous
