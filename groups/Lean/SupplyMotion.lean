module

public import Supplied

@[expose] public section

/-!
# Covariance and measurability of the per-point source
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


open PoissonGroups.Binary (unpack unpack_mp)

lemma supply_meas (u : Source E) {T : Type*} [MeasurableSpace T] {f : T → Config E}
    {w : T → E} (mf : Measurable f) (mw : Measurable w) :
    Measurable (fun t => p.supply u (f t) (w t)) := by
  classical
  let a := p.host_meas u.test mf mw
  let b := p.slot_meas mf a (p.exterior_meas.comp mf) mw
  exact Measurable.ite (p.owner_meas u.test mf mw a)
    (read_meas (unpack_mp.measurable.snd.comp (u.measurable.comp (p.box_meas mf a)))
      (b.prodMk measurable_const)) measurable_const

lemma supply_move (u : Source E) {g : E ≃ᵢ E} (a : g ∈ S.moves)
    (X : Config E) (z : E) :
    p.supply u (carry g X) (g z) = p.supply u X z := by
  classical
  by_cases h : ∃ q, p.owner u.V X z q
  · obtain ⟨q,hq⟩ := h
    have b := p.owner_site hq
    rw [p.supply_at hq,p.supply_at ((p.owner_move a u.test).mpr hq),p.box_move a b,
      p.exterior_move a,p.slot_move a b]
  have n (q : E) : ¬ p.owner u.V X z q := fun hq => h ⟨q,hq⟩
  have k (q : E) : ¬ p.owner u.V (carry g X) (g z) q := by
    obtain ⟨y,rfl⟩ := g.surjective q
    rw [p.owner_move a u.test]
    exact n _
  simp only [supply,n,k,↓reduceIte]

def sequence (u : Source E) (X : Config E) (i : ℕ) :=
  p.supply u X (p.extPoint (p.exterior X) i)

lemma sequence_meas (u : Source E) : Measurable (p.sequence u) :=
  Measurable.of_eval fun i =>
    p.supply_meas u measurable_id ((p.extPoint_meas i).comp p.exterior_meas)

lemma sequence_at (u : Source E) (hz : z ∈ (p.exterior X).pts) :
    p.sequence u X (position S.o (p.exterior X) z) = p.supply u X z := by
  have : Nonempty E := ⟨S.o⟩
  have e : p.extPoint (p.exterior X) (position S.o (p.exterior X) z) = z :=
    numbered_of_mem S.o hz
  rw [sequence,e]

lemma issue_eq {u : Source E} (h : p.Regular u.V X) :
    issued p.address u (p.exterior X) (p.observations X) = p.sequence u X := by
  have : Nonempty E := ⟨S.o⟩
  funext i
  obtain ⟨z,hz,e⟩ := all_positions S.o (p.exterior_infinite h.1) i
  rw [← e,p.supply_eq h hz,p.sequence_at u hz]

end Layout
end Homogeneous
