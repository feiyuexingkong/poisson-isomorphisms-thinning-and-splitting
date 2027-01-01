module

public import RealHierarchy

@[expose] public section

/-! # Congruent node descriptions give identical records -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}

open Codes Frames

theorem move_empty (g : Space d ≃ᵢ Space d) : carry g (ofCloud ∅) = ofCloud ∅ := by
  ext z
  simp [carry,ofCloud]

theorem move_draw (g : Space d ≃ᵢ Space d) {n : ℕ} (x : Fin n → Space d) :
    carry g (draw x) = draw (g ∘ x) := by
  apply Config.ext
  by_cases h : Injective x
  · ext z
    change z ∈ g '' (draw x).pts ↔ _
    rw [mem_draw (g.injective.comp h)]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨i,rfl⟩ := (mem_draw h).mp hu
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,(mem_draw h).mpr ⟨i,rfl⟩,rfl⟩
  have h' : ¬ Injective (g ∘ x) := fun a => h (fun _ _ e => a (congrArg g e))
  simp only [draw,comp_apply,IIDCloud.sample,ite_eq_right h,ite_eq_right h']
  exact congrArg Config.pts (move_empty g)

theorem move_count (g : Space d ≃ᵢ Space d) {A B : Set (Space d)} (e : g ⁻¹' B = A)
    (x : Process d) : count B (carry g x) = count A x := by
  change (g '' x.pts ∩ B).ncard = _
  rw [← image_inter_preimage,e]
  exact Set.ncard_image_of_injective _ g.injective

variable [NeZero d] {a b : Node d} {g : Space d ≃ᵢ Space d}

structure Congruent (a b : Node d) (g : Space d ≃ᵢ Space d) : Prop where
  axes : ∀ z, (located d).coord b (g z) = (located d).coord a z
  level : a.val.2.2 = b.val.2.2
  window : g ⁻¹' area b = area a
  children : ∀ j, g ⁻¹' slot b j = slot a j

namespace Congruent

variable (h : Congruent a b g)
include h

theorem domain : (located d).domain a = (located d).domain b := by
  ext z
  obtain ⟨x,rfl⟩ := ((located d).coord a).surjective z
  simp only [Codes.Situated.domain,mem_preimage,IsometryEquiv.symm_apply_apply]
  rw [← h.axes,IsometryEquiv.symm_apply_apply,← h.window]
  rfl

theorem samples (u : ℝ) :
    (cells d).sampler.sample b u = g ((cells d).sampler.sample a u) := by
  apply ((located d).coord b).injective
  rw [h.axes]
  exact ((located d).common h.domain u).symm

theorem simulated (n : ℕ) (s : Stream) :
    readLeaf (cells d).sampler ((n,b),s) =
      carry g (readLeaf (cells d).sampler ((n,a),s)) := by
  unfold readLeaf
  rw [move_draw]
  exact congrArg draw (funext fun i : Fin n => h.samples (s i))

theorem reframe (x : Process d) :
    (cells d).frame b (carry g x) = (cells d).frame a x := by
  apply Config.ext
  change (located d).coord b '' (g '' x.pts) = (located d).coord a '' x.pts
  rw [image_image]
  exact congrArg (fun f => f '' x.pts) (funext h.axes)

theorem values (n : ℕ) (x : Process d) :
    (cells d).chart (n,b) ((cells d).datum (b,carry g x)) =
      (cells d).chart (n,a) ((cells d).datum (a,x)) := by
  have leaf : a ∈ (cells d).leaves ↔ b ∈ (cells d).leaves := by
    change a.val.2.2 = 0 ↔ b.val.2.2 = 0
    rw [h.level]
  by_cases l : a ∈ (cells d).leaves
  · simp only [Tree.CellsData.datum,ite_eq_left l,ite_eq_left (leaf.mp l)]
    exact Prod.ext (h.reframe x) rfl
  simp only [Tree.CellsData.datum,ite_eq_right l,ite_eq_right (mt leaf.mpr l)]
  have e := move_empty g
  have f := h.reframe (ofCloud ∅)
  rw [e] at f
  exact Prod.ext f (funext fun j => move_count _ (h.children j) x)

theorem put (x y : Process d) (e : cut (area b) y = carry g (cut (area a) x)) (u : ℝ) :
    (cells d).protocol.put b (y,u) = (cells d).protocol.put a (x,u) := by
  have c : count (area b) y = count (area a) x := by
    have l : cut (area b) y = cut (area b) (carry g x) := by rw [e,carry_cut,h.window]
    exact (Tree.count_eq_of_cut l).trans (move_count g h.window x)
  let D := cells d
  let n := count (area a) x
  change D.protocol.recode.put ((count (area b) y,b),D.datum (b,cut (area b) y),u) =
    D.protocol.recode.put ((n,a),D.datum (a,cut (area a) x),u)
  rw [c,e]
  refine framed_eq (readNode_meas D.sampler _ D.datum_meas) D.chart D.chart_meas D.chart_inj
    (t := (n,b)) (s := (n,a)) (x := D.datum (b,carry g (cut (area a) x)))
    (y := D.datum (a,cut (area a) x)) u ?_ ?_
  · intro s
    change D.chart (n,b) (D.datum (b,readLeaf (cells d).sampler ((n,b),s))) = _
    rw [h.simulated]
    exact h.values _ _
  exact h.values _ _

end Congruent
end UniversalPoisson.Levels
