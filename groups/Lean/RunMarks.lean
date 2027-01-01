module

public import ThreeSplit
public import GroupPoisson
public import PushConfig

@[expose] public section

/-!
# Lifting marked block rules to the whole group

The output is locally finite even over a compact set of positions with
no restriction on marks. As in the unmarked construction, membership is
defined at the point itself and recovered in every coordinate chart.
-/

open MeasureTheory MeasurableSpace Set Function Filter TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def FinitePositions (Y : Config (G × ℝ)) : Prop :=
  ∀ K : Set G, IsCompact K → (Y.pts ∩ (Prod.fst ⁻¹' K)).Finite

def shiftMarks (t : G) := Prod.map (t * ·) (id : ℝ → ℝ)

namespace Block

variable (B : Block G)
abbrev MarkRule := Cloud B.H → Cloud (B.H × ℝ)

def markSet (F : B.MarkRule) (X : Config G) :=
  {p : G × ℝ | p.1 ∈ X.pts ∧ ((1:B.H),p.2) ∈ (F (B.read p.1 X)).pts}

lemma markSet_finite (F : B.MarkRule) (X : Config G) {K : Set G} (hk : IsCompact K) :
    (B.markSet F X ∩ (Prod.fst ⁻¹' K)).Finite := by
  let U (g : G) := (fun y : B.H × ℝ => (g,y.2)) '' ((F (B.read g X)).pts : Set (B.H × ℝ))
  have hu (g) (_ : g ∈ X.pts ∩ K) : (U g).Finite := Finset.finite_toSet _ |>.image _
  apply ((X.finite K hk).biUnion hu).subset
  rintro ⟨z,u⟩ ⟨⟨hz,hy⟩,h⟩
  exact mem_iUnion₂.mpr ⟨z,⟨hz,h⟩,(1,u),hy,rfl⟩

def runMarks (F : B.MarkRule) (X : Config G) : Config (G × ℝ) where
  pts := B.markSet F X
  finite _ hk := (B.markSet_finite F X (hk.image continuous_fst)).subset
    (fun p hp => ⟨hp.1,p,hp.2,rfl⟩)

lemma finitePositions (F : B.MarkRule) (X : Config G) : FinitePositions (B.runMarks F X) :=
  fun _ => B.markSet_finite F X

lemma runMarks_translate (F : B.MarkRule) (t : G) (X : Config G) :
    (B.runMarks F (X.translate t)).pts = shiftMarks t '' (B.runMarks F X).pts := by
  ext ⟨z,u⟩
  change (t⁻¹*z ∈ X.pts ∧ ((1:B.H),u) ∈ (F (B.read z (X.translate t))).pts) ↔ _
  rw [B.read_translate]
  constructor
  · exact fun h => ⟨(t⁻¹*z,u),h,Prod.ext (mul_inv_cancel_left _ _) rfl⟩
  rintro ⟨⟨y,v⟩,hy,e⟩
  change (t*y,v) = (z,u) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [inv_mul_cancel_left]
  exact hy

lemma read_local {K : Set G} {X Y : Config G}
    (h : X.pts ∩ (K * (B.H : Set G)) = Y.pts ∩ (K * (B.H : Set G))) {z : G}
    (hz : z ∈ K) : B.read z X = B.read z Y := by
  ext y
  rw [B.mem_read,B.mem_read]
  have he : B.atPoint z y ∈ K * (B.H : Set G) := ⟨z,hz,y.1,y.2,rfl⟩
  simpa only [mem_inter_iff,he,and_true] using Set.ext_iff.mp h (B.atPoint z y)

lemma runMarks_local (F : B.MarkRule) (K : Set G) (X Y : Config G)
    (h : X.pts ∩ (K * (B.H : Set G)) = Y.pts ∩ (K * (B.H : Set G))) :
    (B.runMarks F X).pts ∩ (Prod.fst ⁻¹' K) =
      (B.runMarks F Y).pts ∩ (Prod.fst ⁻¹' K) := by
  ext p
  by_cases hp : p.1 ∈ K
  · have sub : p.1 ∈ K * (B.H : Set G) := ⟨_,hp,1,B.H.one_mem,mul_one _⟩
    have e : p.1 ∈ X.pts ↔ p.1 ∈ Y.pts := by
      simpa only [mem_inter_iff,sub,and_true] using Set.ext_iff.mp h p.1
    simp only [mem_inter_iff,runMarks,markSet,mem_ofPred_eq,e,B.read_local h hp]
  simp [hp]

variable [MeasurableSpace G] [BorelSpace G]

structure LocalMarks (F : B.MarkRule) : Prop where
  meas : Measurable F
  sub : ∀ X, Marked.erase (F X) ⊆ X
  equiv : ∀ g ∈ lefts B.H, ∀ X, F (X.move g) = (F X).move (Marked.liftMove g)

variable {B} {F : B.MarkRule}

lemma LocalMarks.atPoint (h : B.LocalMarks F) (g : G) (X : Config G) (y : B.H) (u : ℝ) :
    (B.atPoint g y,u) ∈ (B.runMarks F X).pts ↔ (y,u) ∈ (F (B.read g X)).pts := by
  change (B.atPoint g y ∈ X.pts ∧ ((1:B.H),u) ∈ (F (B.read (B.atPoint g y) X)).pts) ↔ _
  rw [B.read_change,h.equiv _ ⟨y⁻¹,rfl⟩]
  simp only [Cloud.move,Finset.mem_map]
  constructor
  · rintro ⟨_,⟨v,w⟩,hv,e⟩
    change (y⁻¹*v,w) = (1,u) at e
    obtain ⟨e',rfl⟩ := Prod.mk.inj e
    rwa [← inv_mul_eq_one.mp e'] at hv
  intro hy
  have mem := h.sub _ ((Marked.mem_erase _ _).mpr ⟨(y,u),hy,rfl⟩)
  exact ⟨(B.mem_read _ _ _).mp mem,(y,u),hy,Prod.ext (inv_mul_cancel _) rfl⟩

def markChart (B : Block G) (g : G) := Prod.map (B.atPoint g) (id : ℝ → ℝ)

omit [MeasurableSpace G] [BorelSpace G] in
lemma markChart_cont (B : Block G) (g : G) : Continuous (B.markChart g) :=
  (B.at_continuous g).prodMap continuous_id

lemma LocalMarks.void (h : B.LocalMarks F) {U : Set (G × ℝ)}
    {n : ℕ} {r : Fin n → G} (cover : ∀ p ∈ U, ∃ i y, B.atPoint (r i) y = p.1) :
    B.runMarks F ⁻¹' Config.miss U =
      ⋂ i, (F ∘ B.read (r i)) ⁻¹' avoid (B.markChart (r i) ⁻¹' U) := by
  ext X
  rw [mem_iInter]
  constructor
  · intro hx i y hy
    exact hx _ ((h.atPoint (r i) X y.1 y.2).mpr hy)
  rintro hx ⟨z,u⟩ hz hu
  obtain ⟨i,y,e⟩ := cover _ hu
  change B.atPoint (r i) y = z at e
  subst z
  exact hx i (y,u) ((h.atPoint _ _ _ _).mp hz) hu

variable [SecondCountableTopology G] [T2Space G]

lemma LocalMarks.measurable (h : B.LocalMarks F) : Measurable (B.runMarks F) := by
  have := B.countableTopology
  have := B.standard
  apply measurable_generateFrom (s := Config.generators (G × ℝ))
  rintro _ ⟨U,mu,⟨K,hk,sub⟩,rfl⟩
  obtain ⟨n,r,_,cov⟩ := B.cover (hk.image continuous_fst)
  rw [h.void (r := r) (fun p hp => cov _ ⟨p,sub hp,rfl⟩)]
  exact MeasurableSet.iInter fun i => (h.meas.comp (B.read_meas _))
    (avoid_meas (mu.preimage (B.markChart_cont _).measurable))

end Block
end PoissonGroups
