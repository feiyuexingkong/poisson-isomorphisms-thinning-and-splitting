module

public import CompactTheorem
public import Window

@[expose] public section

/-!
# The prescribed block symmetries

The compact construction extends to any compact-open block with the
required invariant statistic. It is equivariant under every permutation
of the cosets combined with independent allowed changes of coordinates
inside the cosets. This file proves inclusion of these symmetries.
-/

open MeasureTheory Set Filter Function TopologicalSpace IIDCloud EquivariantThinning.Cube
open scoped Pointwise

noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {J K : Set (S ≃ᵐ S)}

lemma restrict_thinning {F : Cloud S → Cloud S} (h : Thinning K F) (sub : J ⊆ K) :
    Thinning J F := ⟨h.meas,h.sub,fun g hg => h.equiv g (sub hg)⟩

lemma restrict_split {ν : Measure S} {a b : ℝ} {m : ℕ} {F P : Cloud S → Cloud S}
    (h : BlockSplit ν K a b m F P) (sub : J ⊆ K) : BlockSplit ν J a b m F P :=
  ⟨restrict_thinning h.left sub,restrict_thinning h.right sub,h.part,h.lawA,h.lawB,h.small,h.strict⟩

namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (B : Block G)

/-- The coordinate change between a source and a destination coset. -/
def Wreath (K : Set (B.H ≃ᵐ B.H)) (T : G → G) :=
  ∀ x : G, ∃ y : G, ∃ k ∈ K, ∀ h : B.H, T (B.atPoint x h) = B.atPoint y (k h)

variable {K : Set (B.H ≃ᵐ B.H)} {T : G → G}

omit [BorelSpace G] in
lemma read_transfer (inj : Injective T) {X Y : Config G} (he : Y.pts = T '' X.pts)
    {x y : G} {k : B.H ≃ᵐ B.H}
    (localEq : ∀ h, T (B.atPoint x h) = B.atPoint y (k h)) :
    B.read y Y = (B.read x X).move k := by
  ext h
  rw [B.mem_read,he]
  simp only [Cloud.move,Finset.mem_map,B.mem_read]
  constructor
  · rintro ⟨z,hz,eq⟩
    refine ⟨k.symm h,?_,k.apply_symm_apply h⟩
    have e : B.atPoint x (k.symm h) = z :=
      inj (by rw [localEq,k.apply_symm_apply,eq])
    rwa [e]
  · rintro ⟨g,hg,eg⟩
    change k g = h at eg
    exact ⟨_,hg,(localEq g).trans (congrArg (B.atPoint y) eg)⟩

theorem run_wreath {F : Cloud B.H → Cloud B.H} (hf : Thinning K F)
    (sub : lefts B.H ⊆ K) (inj : Injective T) (w : B.Wreath K T)
    {X Y : Config G} (he : Y.pts = T '' X.pts) :
    (B.run F Y).pts = T '' (B.run F X).pts := by
  have loc := restrict_thinning hf sub
  have e (x) : T x ∈ (B.run F Y).pts ↔ x ∈ (B.run F X).pts := by
    obtain ⟨y,k,hk,l⟩ := w x
    have h1 : B.atPoint x 1 = x := by simp [atPoint]
    have h2 : T x = B.atPoint y (k 1) := by simpa only [h1] using l 1
    rw [h2,← B.mem_read,B.run_read loc,B.read_transfer inj he l,hf.equiv k hk]
    have hx := B.mem_read x (B.run F X) 1
    rw [B.run_read loc,h1] at hx
    rw [← hx]
    simp only [Cloud.move,Finset.mem_map]
    constructor
    · rintro ⟨z,hz,e⟩
      exact (k.injective e) ▸ hz
    · exact fun h => ⟨_,h,rfl⟩
  ext z
  constructor
  · intro hz
    have hz' : z ∈ Y.pts := hz.1
    rw [he] at hz'
    obtain ⟨x,_,rfl⟩ := hz'
    exact ⟨x,(e x).mp hz,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (e x).mpr hx

variable [T2Space G] [WeaklyLocallyCompactSpace G] [SecondCountableTopology G]

theorem prescribed_window (η : Measure G) [η.IsHaarMeasure] (hnd : ¬ DiscreteTopology G)
    (sub : lefts B.H ⊆ K) (hK : ∀ k ∈ K, MeasurePreserving k (B.normalized η) (B.normalized η))
    {m : ℕ} {z : Tuple B.H m → ℝ} (mz : Measurable z) (sz : Invariant K z)
    (hd : DiffuseCode (fun _ : Fin m => B.normalized η) z) (hm : 2 ≤ m)
    {a b : ℝ} (hb : 0 < b) (hle : b ≤ a) (hv : 9*a / b^2 ≤ η.real B.H)
    (hl : (m:ℝ) * (m+2) ≤ b * η.real B.H) :
    ∃ A C, WindowSplit η a b B.H A C ∧
      ∀ T : G → G, Bijective T → B.Wreath K T → ∀ X Y : Config G, Y.pts = T '' X.pts →
        (A Y).pts = T '' (A X).pts ∧ (C Y).pts = T '' (C X).pts := by
  have := B.standard
  have := B.probability η
  have := B.diffuse η hnd
  obtain ⟨scale,le⟩ := scale_from_volume hb hle hv
  have h : Adequate (a * η.real B.H) (b * η.real B.H) m := ⟨scale,le,hl,hm⟩
  obtain ⟨F,P,s⟩ := compact_split (B.normalized η) hK
    (fun _ hn => ⟨Subtuples.extend (by omega) hn mz sz hd⟩) hm h.cpos h.dpos h.plan
  refine ⟨B.run F,B.run P,B.lift_split η hnd (hb.trans_le hle) hb (restrict_split s sub),?_⟩
  intro T bij w X Y e
  exact ⟨B.run_wreath s.left sub bij.1 w e,B.run_wreath s.right sub bij.1 w e⟩

end Block
end PoissonGroups
