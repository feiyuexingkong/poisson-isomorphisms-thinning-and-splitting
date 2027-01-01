module

public import BlockGeometry
public import CloudAvoid
public import Ports
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs

@[expose] public section

/-!
# Locally finite simple configurations and the block rule

Use the ordinary avoidance sigma-field on configurations. The rule is
defined intrinsically at each point using its own translate of the block.
The local equivariance identity recovers the same decision from any
representative of that coset.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting
open scoped ENNReal Pointwise Uniformity Topology

noncomputable section
namespace PoissonGroups

structure Config (G : Type*) [TopologicalSpace G] where
  pts : Set G
  finite : ∀ K : Set G, IsCompact K → (pts ∩ K).Finite

namespace Config

variable {G : Type*} [TopologicalSpace G]

@[ext] theorem ext {X Y : Config G} (h : X.pts = Y.pts) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

def miss (U : Set G) : Set (Config G) := {X | ∀ z ∈ X.pts, z ∉ U}

def bounded (U : Set G) : Prop := ∃ K, IsCompact K ∧ U ⊆ K

variable [MeasurableSpace G]

def generators (G : Type*) [TopologicalSpace G] [MeasurableSpace G] : Set (Set (Config G)) :=
  {s | ∃ U : Set G, MeasurableSet U ∧ bounded U ∧ s = miss U}

instance : MeasurableSpace (Config G) := MeasurableSpace.generateFrom (generators G)

lemma miss_meas {U : Set G} (hu : MeasurableSet U) (bu : bounded U) :
    MeasurableSet (miss U) := measurableSet_generateFrom (s := generators G) ⟨U,hu,bu,rfl⟩

/-- The standard void-probability definition on locally finite simple
configurations. All relatively compact Borel sets are tested. -/
structure Poisson (η : Measure G) (a : ℝ) (μ : Measure (Config G)) : Prop where
  probability : IsProbabilityMeasure μ
  void : ∀ U : Set G, MeasurableSet U → bounded U →
    μ (miss U) = ENNReal.ofReal (Real.exp (-a * η.real U))

variable [Group G] [IsTopologicalGroup G]

def translate (g : G) (X : Config G) : Config G where
  pts := {z | g⁻¹ * z ∈ X.pts}
  finite K hk := by
    have fin := X.finite _ (hk.image (continuous_const.mul continuous_id : Continuous
      (fun y => g⁻¹*y)))
    refine (fin.image (fun y => g*y)).subset ?_
    rintro z ⟨hz,zh⟩
    exact ⟨g⁻¹*z,⟨hz,_,zh,rfl⟩,mul_inv_cancel_left _ _⟩

end Config

namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (B : Block G)

lemma local_finite (g : G) (X : Config G) :
    (B.atPoint g ⁻¹' X.pts).Finite := by
  have f := X.finite _ (B.compact_range g)
  exact (f.preimage (B.at_inj g).injOn).subset fun h hx => ⟨hx,h,rfl⟩

def read (g : G) (X : Config G) : Cloud B.H :=
  ⟨(B.local_finite g X).toFinset⟩

lemma mem_read (g : G) (X : Config G) (h : B.H) :
    h ∈ (B.read g X).pts ↔ B.atPoint g h ∈ X.pts := by
  simp only [read,Set.Finite.mem_toFinset,mem_preimage]

lemma read_void (g : G) (U : Set B.H) :
    B.read g ⁻¹' avoid U = Config.miss (B.atPoint g '' U) := by
  ext X
  simp only [mem_preimage,avoid,Config.miss,mem_ofPred_eq,B.mem_read,mem_image]
  constructor
  · rintro h _ hz ⟨z,hu,rfl⟩
    exact h z hz hu
  · exact fun h z hz hu => h _ hz ⟨z,hu,rfl⟩

lemma read_translate (g x : G) (X : Config G) :
    B.read x (X.translate g) = B.read (g⁻¹*x) X := by
  ext h
  simp only [B.mem_read,Config.translate,mem_ofPred_eq,atPoint,mul_assoc]

def run (F : Cloud B.H → Cloud B.H) (X : Config G) : Config G where
  pts := {z | z ∈ X.pts ∧ (1:B.H) ∈ (F (B.read z X)).pts}
  finite _ hk := (X.finite _ hk).subset (fun _ hz => ⟨hz.1.1,hz.2⟩)

lemma run_translate (F : Cloud B.H → Cloud B.H) (g : G) (X : Config G) :
    B.run F (X.translate g) = (B.run F X).translate g := by
  apply Config.ext
  ext z
  change (g⁻¹*z ∈ X.pts ∧ (1:B.H) ∈ (F (B.read z (X.translate g))).pts) ↔
    (g⁻¹*z ∈ X.pts ∧ (1:B.H) ∈ (F (B.read (g⁻¹*z) X)).pts)
  rw [B.read_translate]

lemma run_local (F : Cloud B.H → Cloud B.H) (K : Set G) (X Y : Config G)
    (h : X.pts ∩ (K * (B.H : Set G)) = Y.pts ∩ (K * (B.H : Set G))) :
    (B.run F X).pts ∩ K = (B.run F Y).pts ∩ K := by
  have he (z : G) (hz : z ∈ K * (B.H : Set G)) : z ∈ X.pts ↔ z ∈ Y.pts := by
    simpa only [mem_inter_iff,hz,and_true] using Set.ext_iff.mp h z
  ext z
  by_cases hz : z ∈ K
  · have hread : B.read z X = B.read z Y := by
      ext y
      rw [B.mem_read,B.mem_read]
      exact he _ ⟨z,hz,y.1,y.2,rfl⟩
    have hz' : z ∈ K * (B.H : Set G) := ⟨z,hz,1,B.H.one_mem,mul_one z⟩
    simp only [run,mem_inter_iff,mem_ofPred_eq,he z hz',hread]
  simp [hz]

lemma run_pair {F H : Cloud B.H → Cloud B.H}
    (part : ∀ c, Allocated c (F c) (H c)) (X : Config G) :
    ∀ z, (z ∈ X.pts ↔ z ∈ (B.run F X).pts ∨ z ∈ (B.run H X).pts) ∧
      (z ∈ (B.run F X).pts → z ∉ (B.run H X).pts) := by
  intro z
  have eq := part (B.read z X) 1
  rw [B.mem_read] at eq
  simp only [atPoint,Subgroup.coe_one,mul_one] at eq
  simp only [run,mem_ofPred_eq]
  tauto

variable [MeasurableSpace G] [BorelSpace G]

lemma read_change (g : G) (X : Config G) (h : B.H) :
    B.read (B.atPoint g h) X =
      (B.read g X).move (MeasurableEquiv.mulLeft h⁻¹) := by
  ext z
  rw [B.mem_read]
  simp only [Cloud.move,Finset.mem_map,B.mem_read]
  constructor
  · intro hz
    refine ⟨h*z,?_,?_⟩
    · simpa only [atPoint,Subgroup.coe_mul,mul_assoc] using hz
    · exact inv_mul_cancel_left h z
  · rintro ⟨y,hy,he⟩
    change h⁻¹ * y = z at he
    rw [← he]
    simpa only [atPoint,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_cancel_left] using hy

lemma run_read {F : Cloud B.H → Cloud B.H} (hf : Thinning (lefts B.H) F)
    (g : G) (X : Config G) : B.read g (B.run F X) = F (B.read g X) := by
  ext h
  rw [B.mem_read]
  change (B.atPoint g h ∈ X.pts ∧ (1:B.H) ∈ (F (B.read (B.atPoint g h) X)).pts) ↔ _
  rw [B.read_change, hf.equiv _ ⟨h⁻¹,rfl⟩]
  simp only [Cloud.move,Finset.mem_map]
  constructor
  · rintro ⟨_,y,hy,he⟩
    change h⁻¹ * y = 1 at he
    rwa [← inv_mul_eq_one.mp he] at hy
  · intro hh
    exact ⟨(B.mem_read _ _ _).mp (hf.sub _ hh),h,hh,inv_mul_cancel _⟩

variable [SecondCountableTopology G] [T2Space G]

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [IsTopologicalGroup G] in
lemma countableTopology : SecondCountableTopology B.H :=
  inferInstanceAs (SecondCountableTopology ↥(B.H : Set G))

lemma standard : StandardBorelSpace B.H := by
  have := B.countableTopology
  have : CompactSpace B.H := isCompact_iff_compactSpace.mp B.cp
  let : UniformSpace B.H := IsTopologicalGroup.rightUniformSpace B.H
  have : (𝓤 B.H).IsCountablyGenerated := Filter.comap.isCountablyGenerated
    (𝓝 (1 : B.H)) (fun p : B.H × B.H => p.2 * p.1⁻¹)
  infer_instance

lemma read_meas (g : G) : Measurable (B.read g) := by
  have := B.countableTopology
  have := B.standard
  refine Eq.mpr (congrArg (fun m : MeasurableSpace (Cloud B.H) =>
    @Measurable _ _ inferInstance m (B.read g)) (avoid_generate (S := B.H))) ?_
  apply measurable_generateFrom (s := avoidClass B.H)
  rintro _ ⟨U,hu,rfl⟩
  rw [B.read_void]
  exact Config.miss_meas ((B.embedding g).measurableSet_image' hu)
    ⟨_,B.compact_range g,image_subset_range _ _⟩

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] in
lemma miss_iff (X : Config G) {U : Set G} {n : ℕ} {r : Fin n → G}
    (hr : ∀ x ∈ U, ∃ i h, B.atPoint (r i) h = x) :
    X ∈ Config.miss U ↔ ∀ i, B.read (r i) X ∈ avoid (B.atPoint (r i) ⁻¹' U) := by
  constructor
  · intro h i z hz
    exact h _ ((B.mem_read _ _ _).mp hz)
  · intro h z hz hu
    obtain ⟨i,a,rfl⟩ := hr z hu
    exact h i a ((B.mem_read _ _ _).mpr hz) hu

lemma run_meas {F : Cloud B.H → Cloud B.H} (hf : Thinning (lefts B.H) F) :
    Measurable (B.run F) := by
  apply measurable_generateFrom (s := Config.generators G)
  rintro _ ⟨U,hu,⟨K,hk,sub⟩,rfl⟩
  obtain ⟨n,r,_,hr⟩ := B.cover hk
  have eq : B.run F ⁻¹' Config.miss U =
      ⋂ i, (F ∘ B.read (r i)) ⁻¹' avoid (B.atPoint (r i) ⁻¹' U) := by
    ext X
    rw [mem_preimage,B.miss_iff _ (fun z hz => hr _ (sub hz)),mem_iInter]
    simp only [B.run_read hf,mem_preimage,comp_apply]
  rw [eq]
  exact MeasurableSet.iInter fun i => (hf.meas.comp (B.read_meas _))
    (avoid_meas (hu.preimage (B.embedding _).measurable))

end Block
end PoissonGroups
