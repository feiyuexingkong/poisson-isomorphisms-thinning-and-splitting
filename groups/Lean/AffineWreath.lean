module

public import AffineActions

@[expose] public section

/-!
# Intersecting the wreath product with the affine group

On an invariant compact open subgroup, the allowed global affine
symmetries have exactly the prescribed linear parts. A single local
identification on a set of full relative measure determines this part.
-/

open MeasureTheory Set Filter Function TopologicalSpace Multiplicative IIDCloud
open scoped Pointwise ENNReal
noncomputable section
namespace PoissonGroups
namespace Affine

variable {F E : Type*} [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]
  {M : Subgroup (Operators F E)} {B : Block (V E)} {g : Operators F E}

lemma aff_mul (g : Operators F E) (t x y : V E) :
    aff g t (x*y) = aff g t x * lin g y := by rw [aff,aff,lin_mul,mul_assoc]

lemma index_iff (h : StableBlock M B) (hg : g ∈ M) (t x y : V E) :
    B.index (aff g t x) = B.index (aff g t y) ↔ B.index x = B.index y := by
  rw [Block.index,Block.index,Block.index,Block.index,QuotientGroup.eq,QuotientGroup.eq]
  have eq : (aff g t x)⁻¹ * aff g t y = lin g (x⁻¹*y) := by
    change (t * coordinate g x)⁻¹ * (t * coordinate g y) = coordinate g (x⁻¹*y)
    rw [map_mul,map_inv,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  rw [eq,stable_iff h hg]

lemma aff_bij (g : Operators F E) (t : V E) : Bijective (aff g t) :=
  (Equiv.mulLeft t).bijective.comp (coordinate g).bijective

variable [MeasurableSpace E] [BorelSpace E] (η : Measure (V E))

lemma wreath_of_member (h : StableBlock M B) (hg : g ∈ M) (t : V E) :
    B.WreathAE η (actions (action h).Part B.H) (aff g t) := by
  let p (q : V E ⧸ B.H) := B.index (aff g t (B.rep q))
  have e (x : V E) : p (B.index x) = B.index (aff g t x) :=
    (index_iff h hg _ _ _).mpr (B.index_rep _)
  have inj : Injective p := by
    intro q r he
    have z := (index_iff h hg t (B.rep q) (B.rep r)).mp he
    rwa [B.index_rep,B.index_rep] at z
  have surj : Surjective p := by
    intro q
    obtain ⟨x,hx⟩ := (aff_bij g t).2 (B.rep q)
    exact ⟨B.index x,by rw [e,hx,B.index_rep]⟩
  refine ⟨Equiv.ofBijective p ⟨inj,surj⟩,?_⟩
  intro q
  obtain ⟨z,hz⟩ := B.in_range (x := aff g t (B.rep q)) (B.index_rep (p q))
  let k : (action h).Part := ⟨z,⟨g,hg⟩⟩
  refine ⟨MeasurableEquiv.smul k,⟨k,rfl⟩,?_⟩
  filter_upwards with y
  change aff g t (B.rep q * y.val) = B.rep (p q) * ((k • y : B.H) : V E)
  rw [apply_action,aff_mul,show aff k.op.val k.shift.val y.val = k.shift.val * lin k.op.val y.val from rfl,
    ← mul_assoc]
  exact congrArg (· * lin g y.val) hz.symm

variable [ProperSpace E] [ProperSpace F] [FiniteDimensional F E] [η.IsHaarMeasure]

lemma agree_affine {s t : V E} {l : Operators F E}
    (eq : ∀ᵐ z ∂B.normalized η, aff g s z.val = aff l t z.val) :
    g = l := by
  have := B.probability η
  let n := Module.finrank F E + 1
  have all : ∀ᵐ x ∂iid (B.normalized η) n, ∀ i, aff g s (x i).val = aff l t (x i).val :=
    ae_all_iff.mpr fun i => (measurePreserving_eval
      (fun _ : Fin n => B.normalized η) i).quasiMeasurePreserving.ae eq
  obtain ⟨x,hx,he⟩ := ((span_ae (F := F) η B).and all).exists
  apply mapE_inj (s := s) (t := t)
  apply AffineMap.ext_on hx
  rintro _ ⟨i,rfl⟩
  exact congrArg toAdd (he i)

lemma member_of_wreath (h : StableBlock M B) (t : V E)
    (w : B.WreathAE η (actions (action h).Part B.H) (aff g t)) : g ∈ M := by
  obtain ⟨π,hπ⟩ := w
  let q := B.index 1
  obtain ⟨_,⟨k,rfl⟩,he⟩ := hπ q
  suffices g = k.op.val by rw [this]; exact k.op.property
  apply agree_affine (B := B) η (s := aff g t (B.rep q))
    (t := B.rep (π q) * k.shift.val)
  filter_upwards [he] with z hz
  change aff g t (B.rep q * z.val) = B.rep (π q) * ((k • z : B.H) : V E) at hz
  rw [apply_action,aff_mul,show aff k.op.val k.shift.val z.val = k.shift.val * lin k.op.val z.val from rfl,
    ← mul_assoc] at hz
  exact hz

end Affine
end PoissonGroups
