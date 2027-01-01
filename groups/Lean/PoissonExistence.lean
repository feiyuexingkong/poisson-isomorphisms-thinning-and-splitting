module

public import GroupPoisson
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-!
# Existence of the global Poisson input law

Independently sample one finite cloud in each left coset. Gluing those
clouds is measurable and always locally finite. The constructed law has
the specified probabilities for all avoidance events.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

lemma mp_restrict_iid {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] {I J : Type*} [Fintype I] {e : I → J}
    (he : Function.Injective e) :
    MeasurePreserving (fun x : J → S => x ∘ e)
      (Measure.infinitePi fun _ => ν) (Measure.pi fun _ => ν) := by
  classical
  have m : Measurable (fun x : J → S => x ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine ⟨m,(Measure.pi_eq fun A hA => ?_).symm⟩
  let B := Function.extend e A (fun _ => Set.univ)
  have be (i : I) : B (e i) = A i := he.extend_apply A _ i
  have eq : (fun x : J → S => x ∘ e) ⁻¹' univ.pi A =
      (↑(Finset.univ.image e) : Set J).pi B := by
    ext x
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,Finset.mem_image,Finset.mem_univ,
      mem_univ,true_and,forall_true_left,Function.comp_apply]
    constructor
    · rintro h _ ⟨i,rfl⟩
      rw [be]
      exact h i
    · intro h i
      rw [← be]
      exact h _ ⟨i,rfl⟩
  have mb (j) (hj : j ∈ Finset.univ.image e) : MeasurableSet (B j) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    rw [be]
    exact hA _
  rw [Measure.map_apply m (MeasurableSet.univ_pi hA),eq,Measure.infinitePi_pi _ mb,
    Finset.prod_image he.injOn]
  simp only [be]


namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (B : Block G)

def index (g : G) : G ⧸ B.H := QuotientGroup.mk g

def rep (q : G ⧸ B.H) : G := (QuotientGroup.mk_surjective q).choose

omit [IsTopologicalGroup G] in
lemma index_rep (q : G ⧸ B.H) : B.index (B.rep q) = q :=
  (QuotientGroup.mk_surjective q).choose_spec

omit [IsTopologicalGroup G] in
lemma index_at (q : G ⧸ B.H) (y : B.H) : B.index (B.atPoint (B.rep q) y) = q :=
  (B.at_class _ _).trans (B.index_rep q)

lemma cover_rep {K : Set G} (hk : IsCompact K) :
    ∃ n : ℕ, ∃ p : Fin n → G ⧸ B.H, Injective p ∧
      ∀ z ∈ K, ∃ i y, B.atPoint (B.rep (p i)) y = z := by
  obtain ⟨n,r,hr,cov⟩ := B.cover hk
  refine ⟨n,B.index ∘ r,hr,?_⟩
  intro z hz
  obtain ⟨i,y,rfl⟩ := cov z hz
  exact ⟨i,B.in_range ((B.index_rep _).trans (B.at_class _ _).symm)⟩

abbrev Field := (G ⧸ B.H) → Cloud B.H

def stitch (Y : B.Field) : Config G where
  pts := ⋃ q, B.atPoint (B.rep q) '' (↑(Y q).pts : Set B.H)
  finite K hk := by
    obtain ⟨n,p,_,cov⟩ := B.cover_rep hk
    have fin : (⋃ i, B.atPoint (B.rep (p i)) '' (↑(Y (p i)).pts : Set B.H)).Finite :=
      Set.finite_iUnion fun _ => (Finset.finite_toSet _).image _
    refine fin.subset ?_
    rintro z ⟨hz,hk'⟩
    obtain ⟨q,hq⟩ := mem_iUnion.mp hz
    obtain ⟨i,y,hy⟩ := cov z hk'
    have eq : p i = q := by
      obtain ⟨w,_,hw⟩ := hq
      simpa only [B.index_at] using congrArg B.index (hy.trans hw.symm)
    exact mem_iUnion.mpr ⟨i,by rw [eq]; exact hq⟩

lemma read_stitch (Y : B.Field) (q : G ⧸ B.H) :
    B.read (B.rep q) (B.stitch Y) = Y q := by
  ext y
  rw [B.mem_read]
  constructor
  · intro hy
    obtain ⟨p,z,hz,eq⟩ := mem_iUnion.mp hy
    have : p = q := by simpa only [B.index_at] using congrArg B.index eq
    subst p
    exact (B.at_inj (B.rep q) eq) ▸ hz
  · exact fun hy => mem_iUnion.mpr ⟨q,y,hy,rfl⟩

lemma stitch_void {U : Set G} {n : ℕ} {p : Fin n → G ⧸ B.H}
    (cov : ∀ z ∈ U, ∃ i y, B.atPoint (B.rep (p i)) y = z) :
    B.stitch ⁻¹' Config.miss U =
      ⋂ i, (fun Y : B.Field => Y (p i)) ⁻¹' avoid (B.atPoint (B.rep (p i)) ⁻¹' U) := by
  ext Y
  rw [mem_preimage,B.miss_iff _ cov,mem_iInter]
  simp only [B.read_stitch,mem_preimage]

variable [MeasurableSpace G] [BorelSpace G]

lemma measurable_stitch : Measurable B.stitch := by
  apply measurable_generateFrom (s := Config.generators G)
  rintro _ ⟨U,hu,⟨K,hk,sub⟩,rfl⟩
  obtain ⟨n,p,_,cov⟩ := B.cover_rep hk
  rw [B.stitch_void (fun z hz => cov z (sub hz))]
  exact MeasurableSet.iInter fun i => measurable_pi_apply (p i)
    (avoid_meas (hu.preimage (B.embedding _).measurable))

variable [T2Space G] [SecondCountableTopology G] [WeaklyLocallyCompactSpace G]
  (η : Measure G) [η.IsHaarMeasure]

def law (a : ℝ) : Measure (Config G) :=
  (Measure.infinitePi (fun _ : G ⧸ B.H =>
    process (B.normalized η) (a * η.real B.H))).map B.stitch

theorem poisson {a : ℝ} (hnd : ¬ DiscreteTopology G) (ha : 0 < a) :
    Config.Poisson η a (B.law η a) := by
  have := B.standard
  have := B.probability η
  let M := process (B.normalized η) (a * η.real B.H)
  have : IsProbabilityMeasure M := process_probability _ (mul_pos ha (B.volume_pos η)).le
  let P := Measure.infinitePi (fun _ : G ⧸ B.H => M)
  change Config.Poisson η a (P.map B.stitch)
  refine ⟨(Measure.isProbabilityMeasure_map_iff B.measurable_stitch.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure P),?_⟩
  rintro W hw ⟨K,hk,sub⟩
  obtain ⟨n,p,hp,cov⟩ := B.cover_rep hk
  let r := B.rep ∘ p
  have hr : Injective (fun i => (QuotientGroup.mk (r i) : G ⧸ B.H)) := by
    intro i j h
    change B.index (B.rep (p i)) = B.index (B.rep (p j)) at h
    rwa [B.index_rep,B.index_rep,hp.eq_iff] at h
  let V : Fin n → Set B.H := fun i => B.atPoint (r i) ⁻¹' W
  have hV (i) : MeasurableSet (V i) := hw.preimage (B.embedding _).measurable
  have eq : B.regions r V = W := by
    apply Set.Subset.antisymm
    · exact iUnion_subset (fun i => image_preimage_subset _ _)
    · intro z hz
      obtain ⟨i,y,rfl⟩ := cov z (sub hz)
      exact mem_iUnion.mpr ⟨i,y,hz,rfl⟩
  have ev : (P.map B.stitch).map (B.vector r) = Measure.pi (fun _ : Fin n => M) := by
    rw [Measure.map_map (B.vector_meas r) B.measurable_stitch,
      show B.vector r ∘ B.stitch = (fun Y : B.Field => Y ∘ p) from
        funext fun Y => funext fun i => B.read_stitch Y (p i)]
    exact (mp_restrict_iid M hp).map_eq
  rw [← eq,← B.vector_void,← Measure.map_apply (B.vector_meas r)
    (MeasurableSet.univ_pi (fun i => avoid_meas (hV i))),ev,Measure.pi_pi,
    B.void_product η hnd ha hr hV]

end Block
end PoissonGroups
