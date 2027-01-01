module

public import SiteRegularity

@[expose] public section

/-! # Site records and the almost sure inverse on marked data -/
open Set Function Metric MeasureTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson

theorem IsoAt.back_again {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] {μ : Measure X} {ν : Measure Y} {f : X → Y} {g : Y → X}
    (h : IsoAt μ ν f) (m : Measurable g) (e : ∀ᵐ x ∂μ, g (f x) = x) :
    ∀ᵐ y ∂ν, f (g y) = y := by
  rw [← h.mp.map_eq]
  apply (ae_map_iff h.mp.measurable.aemeasurable
    (measurableSet_eq_fun (h.mp.measurable.comp m) measurable_id)).mpr
  exact e.mono fun _ hx => congrArg f hx

namespace Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

scoped instance (d : ℕ) : Nonempty (Process d) := ⟨ofCloud ∅⟩

scoped instance (d : ℕ) : StandardBorelSpace (Data (Space d)) :=
  StandardBorelSpace.prod (α := Process d) (β := Process d × Process d)

abbrev centers (x : Process d) := (realized d).active x
abbrev data (x : Process d) := (realized d).describe x
abbrev read (x : Process d) := (euclideanSlots d).display x
abbrev undo (w : State d) := (euclideanSlots d).restore w

def mark (x : Process d) (c : Space d) :=
  (codec d).encode (core x,c) ((realized d).holder (x,c))

def putAt (x : Process d) (c : Space d) (u : ℝ) :=
  (codec d).sample (core x,c) u

theorem read_mark (x : Process d) (i : ℕ) :
    (read x).2 i = mark x (numbered 0 (centers x) i) := rfl

theorem read_undo (P : Poisson volume r μ) (hr : 0 < r) :
    ∀ᵐ w ∂law μ, read (undo w) = w :=
  (site_decomposition P hr).back_again (euclideanSlots d).restore_meas
    (((euclideanSlots d).ae_valid P (plentiful P hr)).mono
      fun _ hx => (euclideanSlots d).restore_valid hx)

structure Rewrite (x y : Process d) : Prop where
  same : data y = data x
  valid : y ∈ (euclideanSlots d).valid

namespace Rewrite
variable {x y : Process d} (h : Rewrite x y)
include h

theorem equal : centers y = centers x := congrArg Prod.fst h.same
theorem skel : core y = core x := congrArg (fun p => p.2.1) h.same
theorem outside : (realized d).erased y = (realized d).erased x :=
  congrArg (fun p => p.2.2) h.same

theorem replacement {c : Space d} (hc : c ∈ (centers x).pts) :
    putAt x c (mark y c) = (realized d).holder (y,c) := by
  have a : c ∈ (centers y).pts := h.equal.symm ▸ hc
  have e := h.valid.2 (position 0 (centers y) c)
  let v := numbered 0 (centers y) (position 0 (centers y) c)
  change putAt y v (mark y v) = (realized d).holder (y,v) at e
  rw [show v = c from numbered_of_mem 0 a] at e
  unfold putAt at e ⊢
  rwa [h.skel] at e
end Rewrite

end Local
end UniversalPoisson
