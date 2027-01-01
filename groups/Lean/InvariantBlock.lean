module

public import AffineOperators
public import Reflections

@[expose] public section

/-!
# Compact open subgroups invariant under a compact linear group

Generate a subgroup from the image of an arbitrarily large disk under
the compact group. The ultrametric inequality keeps the entire generated
subgroup inside a larger compact disk.
-/

open MeasureTheory Set Filter Function TopologicalSpace Metric Multiplicative
open scoped Pointwise Topology ENNReal
noncomputable section
namespace PoissonGroups
namespace Affine

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

def roundBlock (u : Local.Strong E) {r : ℝ} (hr : 0 < r) : Block (V E) where
  H := (Local.disk u hr).toSubgroup
  op := (Local.open_disk u hr).preimage continuous_toAdd
  cp := by
    have h : IsCompact (Local.disk u hr : Set E) := isCompact_closedBall _ _
    have e : ((Local.disk u hr).toSubgroup : Set (V E)) = ofAdd '' (Local.disk u hr : Set E) := by
      ext x
      exact ⟨fun hx => ⟨toAdd x,hx,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact hy⟩
    rw [e]
    exact h.image continuous_ofAdd

lemma inside_round (u : Local.Strong E) {C : Set (V E)} (hc : IsCompact C) :
    ∃ r : ℝ, ∃ hr : 0 < r, C ⊆ (roundBlock u hr).H := by
  obtain ⟨s,hs⟩ := (hc.image continuous_toAdd).isBounded.subset_closedBall 0
  refine ⟨max s 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x hx
  exact closedBall_subset_closedBall (le_max_left _ 1) (hs ⟨x,hx,rfl⟩)

lemma remaining (u : Local.Strong E) : Remaining (V E) := by
  intro C hc op
  obtain ⟨r,hr,sub⟩ := inside_round u hc
  exact (roundBlock u hr).cp.of_isClosed_subset
    ((Subgroup.closure C).isClosed_of_isOpen op) ((Subgroup.closure_le _).mpr sub)

variable [MeasurableSpace E] [BorelSpace E] (η : Measure (V E)) [η.IsHaarMeasure]
  [NoncompactSpace E]

lemma large_round (u : Local.Strong E) (r : ℝ) :
    ∃ s : ℝ, ∃ hs : 0 < s, r ≤ η.real (roundBlock u hs).H := by
  obtain ⟨H,_,hc,hv⟩ := large_block η (remaining u) r
  obtain ⟨s,hs,sub⟩ := inside_round u hc
  exact ⟨s,hs,hv.trans (measureReal_mono sub ((roundBlock u hs).finite_volume η))⟩

variable {F : Type*} [NontriviallyNormedField F] [NormedSpace F E]

lemma invariant_block (u : Local.Strong E) (r : ℝ)
    {M : Subgroup (Operators F E)} (mc : IsCompact (M : Set (Operators F E))) :
    ∃ B : Block (V E), StableBlock M B ∧ r ≤ η.real B.H := by
  obtain ⟨s,hs,vol⟩ := large_round η u r
  let D := roundBlock u hs
  let C := (fun z : Operators F E × V E => lin z.1 z.2) '' ((M : Set _) ×ˢ (D.H : Set _))
  have cp : IsCompact C := (mc.prod D.cp).image lin_cont
  let H := Subgroup.closure C
  have sub : (D.H : Set _) ⊆ H := fun x hx =>
    (Subgroup.subset_closure (k := C)) ⟨(1,x),⟨M.one_mem,hx⟩,rfl⟩
  have op : IsOpen (H : Set (V E)) := H.isOpen_of_mem_nhds (mem_of_superset (D.op.mem_nhds D.H.one_mem) sub)
  let B : Block (V E) := ⟨H,op,remaining u C cp op⟩
  refine ⟨B,?_,vol.trans (measureReal_mono sub (B.finite_volume η))⟩
  intro g hg x hx
  suffices H ≤ H.comap (coordinate g).toMulEquiv.toMonoidHom from this hx
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨k,z⟩,⟨hk,hz⟩,rfl⟩
  exact (Subgroup.subset_closure (k := C)) ⟨(g*k,z),⟨M.mul_mem hg hk,hz⟩,rfl⟩

end Affine
end PoissonGroups
