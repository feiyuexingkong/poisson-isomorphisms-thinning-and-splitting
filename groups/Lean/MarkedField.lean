module

public import CosetTower
public import MarkVolume

@[expose] public section

/-!
# Gluing a field of marked blocks

The real-valued mark coordinates are clipped to the closed unit
interval on every input. This change has no effect on their law.
The assembled configuration has finitely many points above each
compact subset of the position space.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

def clipMark (t : ℝ) := max 0 (min t 1)

lemma clipMark_range (t : ℝ) : clipMark t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

lemma clipMark_meas : Measurable clipMark :=
  measurable_const.max (measurable_id.min measurable_const)

lemma clipMark_ae : ∀ᵐ t ∂unitLaw, clipMark t = t :=
  unit_seed.mono fun _ h => by rw [clipMark,min_eq_left h.2.le,max_eq_right h.1.le]

def UniqueMarks {S : Type*} (Y : Cloud (S × ℝ)) :=
  ∀ x u v, (x,u) ∈ Y.pts → (x,v) ∈ Y.pts → u = v

namespace Block
variable {G : Type*} [Group G] [TopologicalSpace G] (B : Block G)

abbrev MarkField := (G ⧸ B.H) → Cloud (B.H × ℝ)

def clipped (i : G ⧸ B.H) (z : B.H × ℝ) := (B.place i z.1,clipMark z.2)

def artwork (Y : B.MarkField) :=
  ⋃ i, B.clipped i '' ((Y i).pts : Set (B.H × ℝ))

variable [IsTopologicalGroup G]

def unroll (X : Config G) : B.Field := fun i => B.read (B.rep i) X

lemma art_finite (Y : B.MarkField) {K : Set G} (hk : IsCompact K) :
    (B.artwork Y ∩ Prod.fst ⁻¹' K).Finite := by
  let J := (B.finite_image hk).toFinset
  refine (J.finite_toSet.biUnion (fun i _ =>
    ((Y i).pts.finite_toSet).image (B.clipped i))).subset ?_
  rintro p ⟨hp,h⟩
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hp
  refine mem_iUnion₂.mpr ⟨i,?_,z,hz,rfl⟩
  change i ∈ (B.finite_image hk).toFinset
  rw [Set.Finite.mem_toFinset]
  exact ⟨B.place i z.1,h,B.index_at i z.1⟩

def sew (Y : B.MarkField) : Config (G × ℝ) where
  pts := B.artwork Y
  finite _ hk := (B.art_finite Y (hk.image continuous_fst)).subset
    fun p hp => ⟨hp.1,p,hp.2,rfl⟩

lemma mem_sew (Y : B.MarkField) (i : G ⧸ B.H) (x : B.H) (u : ℝ) :
    (B.place i x,u) ∈ (B.sew Y).pts ↔ ∃ v, (x,v) ∈ (Y i).pts ∧ clipMark v = u := by
  constructor
  · intro h
    obtain ⟨j,⟨z,v⟩,hz,e⟩ := mem_iUnion.mp h
    have q : (j,z) = (i,x) := B.place_injective (congrArg Prod.fst e)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
    exact ⟨v,hz,congrArg Prod.snd e⟩
  rintro ⟨v,hv,rfl⟩
  exact mem_iUnion.mpr ⟨i,(x,v),hv,rfl⟩

lemma sew_position (Y : B.MarkField) (i : G ⧸ B.H) (x : B.H) :
    (∃ u, (B.place i x,u) ∈ (B.sew Y).pts) ↔ x ∈ (Marked.erase (Y i)).pts := by
  simp only [B.mem_sew,Marked.mem_erase]
  constructor
  · rintro ⟨_,v,hv,_⟩
    exact ⟨(x,v),hv,rfl⟩
  rintro ⟨⟨z,v⟩,hz,eq⟩
  change z = x at eq
  subst z
  exact ⟨_,v,hz,rfl⟩

lemma sew_unique (Y : B.MarkField) (h : ∀ i, UniqueMarks (Y i)) (z : G) (u v : ℝ)
    (hu : (z,u) ∈ (B.sew Y).pts) (hv : (z,v) ∈ (B.sew Y).pts) : u = v := by
  obtain ⟨x,hx⟩ := B.placed z
  rw [← hx,B.mem_sew] at hu hv
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  exact congrArg clipMark (h _ _ _ _ ha hb)

lemma sew_support (Y : B.MarkField) (z : G × ℝ) (hz : z ∈ (B.sew Y).pts) :
    z.2 ∈ Icc (0:ℝ) 1 := by
  obtain ⟨i,p,_,rfl⟩ := mem_iUnion.mp hz
  exact clipMark_range _

lemma sew_void {U : Set (G × ℝ)} {n : ℕ} {p : Fin n → G ⧸ B.H}
    (cov : ∀ z ∈ U, ∃ i y, B.place (p i) y = z.1) :
    B.sew ⁻¹' Config.miss U =
      (fun Y : B.MarkField => Y ∘ p) ⁻¹' univ.pi (fun i => avoid (B.clipped (p i) ⁻¹' U)) := by
  ext Y
  rw [mem_preimage,mem_preimage,mem_univ_pi]
  constructor
  · exact fun h i z hz hu => h _ (mem_iUnion.mpr ⟨p i,z,hz,rfl⟩) hu
  intro h z hz hu
  obtain ⟨q,w,hw,rfl⟩ := mem_iUnion.mp hz
  obtain ⟨i,x,e⟩ := cov _ hu
  change B.place (p i) x = B.place q w.1 at e
  have eq : p i = q := by simpa only [place,B.index_at] using congrArg B.index e
  subst q
  exact h i w hw hu

variable [MeasurableSpace G] [BorelSpace G]

lemma clipped_meas (i : G ⧸ B.H) : Measurable (B.clipped i) :=
  ((B.embedding _).measurable.comp measurable_fst).prodMk (clipMark_meas.comp measurable_snd)

lemma sew_meas : Measurable B.sew := by
  apply measurable_generateFrom (s := Config.generators _)
  rintro _ ⟨U,mu,⟨K,hk,sub⟩,rfl⟩
  obtain ⟨n,p,_,cov⟩ := B.cover_rep (hk.image continuous_fst)
  rw [B.sew_void (p := p) (fun z hz => cov _ ⟨z,sub hz,rfl⟩)]
  exact (Measurable.of_eval fun i => measurable_pi_apply (p i))
    (MeasurableSet.univ_pi fun i => avoid_meas (mu.preimage (B.clipped_meas _)))

variable [T2Space G] [SecondCountableTopology G]

lemma unroll_meas : Measurable B.unroll :=
  Measurable.of_eval fun i => B.read_meas (B.rep i)

end Block
end PoissonGroups
