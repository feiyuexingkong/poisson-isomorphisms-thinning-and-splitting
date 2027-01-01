module

public import BlockRestriction

@[expose] public section

/-!
# Transporting configurations block by block

A prescribed permutation and family of local maps only have to describe
the point transformation at points actually present in the configuration.
-/

open MeasureTheory Set Filter Function TopologicalSpace IIDCloud
open scoped ENNReal
noncomputable section
namespace PoissonGroups
namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (B : Block G) {T : G → G} {π : Equiv.Perm (G ⧸ B.H)}
  {L : (G ⧸ B.H) → B.H → B.H} {X Y : Config G}

def OnConfig (T : G → G) (π : Equiv.Perm (G ⧸ B.H)) (L : (G ⧸ B.H) → B.H → B.H)
    (X : Config G) : Prop :=
  ∀ q z, B.place q z ∈ X.pts → T (B.place q z) = B.place (π q) (L q z)

omit [IsTopologicalGroup G] in
lemma place_rep (x : G) : ∃ q z, B.place q z = x :=
  ⟨B.index x,B.in_range (B.index_rep _)⟩

lemma read_ext (eq : ∀ q, B.read (B.rep q) X = B.read (B.rep q) Y) : X = Y := by
  apply Config.ext
  ext x
  obtain ⟨q,z,rfl⟩ := B.place_rep x
  rw [place,← B.mem_read,← B.mem_read,eq]

lemma transport (good : B.OnConfig T π L X) :
    ∃ Y : Config G, Y.pts = T '' X.pts ∧
      ∀ q, B.read (B.rep (π q)) Y = pushed (L q) (B.read (B.rep q) X) := by
  let U : B.Field := fun r =>
    pushed (L (π.symm r)) (B.read (B.rep (π.symm r)) X)
  refine ⟨B.stitch U,?_,fun q => by rw [B.read_stitch]; simp [U]⟩
  ext x
  constructor
  · intro hx
    obtain ⟨r,y,hy,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_pushed.mp (show y ∈ (pushed _ _).pts from hy)
    have p := (B.mem_read _ _ _).mp hz
    exact ⟨_,p,by simpa only [π.apply_symm_apply] using good (π.symm r) z p⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨q,z,rfl⟩ := B.place_rep w
    refine mem_iUnion.mpr ⟨π q,L q z,?_,(good q z hw).symm⟩
    change L q z ∈ (U (π q)).pts
    simp only [U,π.symm_apply_apply]
    exact mem_pushed.mpr ⟨z,(B.mem_read _ _ _).mpr hw,rfl⟩

lemma read_image (good : B.OnConfig T π L X) (hy : Y.pts = T '' X.pts) (q : G ⧸ B.H) :
    B.read (B.rep (π q)) Y = pushed (L q) (B.read (B.rep q) X) := by
  obtain ⟨V,hv,e⟩ := B.transport good
  rw [Config.ext (hy.trans hv.symm)]
  exact e q

variable [MeasurableSpace G] [BorelSpace G] {F : Cloud B.H → Cloud B.H}

lemma run_commutes (hf : Thinning (lefts B.H) F)
    (good : B.OnConfig T π L X) (hy : Y.pts = T '' X.pts)
    (comm : ∀ q c, F (pushed (L q) c) = pushed (L q) (F c)) :
    (B.run F Y).pts = T '' (B.run F X).pts := by
  have also : B.OnConfig T π L (B.run F X) := fun q z h => good q z h.1
  obtain ⟨V,hv,ev⟩ := B.transport also
  suffices eq : B.run F Y = V by rw [eq,hv]
  apply B.read_ext
  intro r
  obtain ⟨q,rfl⟩ := π.surjective r
  rw [B.run_read hf,B.read_image good hy,comm,ev,B.run_read hf]

variable [SecondCountableTopology G] [T2Space G] [WeaklyLocallyCompactSpace G]
  [SigmaCompactSpace G] {η : Measure G} [η.IsHaarMeasure]
  {a : ℝ} {μ : Measure (Config G)}

omit [SecondCountableTopology G] [WeaklyLocallyCompactSpace G] in
lemma ae_transport (hμ : Config.Poisson η a μ)
    (agree : ∀ q, ∀ᵐ z ∂B.normalized η, T (B.place q z) = B.place (π q) (L q z)) :
    ∀ᵐ X ∂μ, B.OnConfig T π L X := by
  have := B.countable_index
  have := hμ.probability
  apply ae_all_iff.mpr
  intro q
  let N := {z | T (B.place q z) ≠ B.place (π q) (L q z)}
  have ne : B.normalized η N = 0 := ae_iff.mp (agree q)
  rw [B.normalized_apply] at ne
  have img : η (B.place q '' N) = 0 := by
    rw [place,B.point_mass]
    exact (mul_eq_zero.mp ne).resolve_left (ENNReal.inv_ne_zero.mpr (B.finite_volume η))
  let U := toMeasurable η (B.place q '' N)
  have hu : MeasurableSet U := measurableSet_toMeasurable _ _
  have hz : η U = 0 := (measure_toMeasurable _).trans img
  have empty : ∀ᵐ X ∂μ, X ∈ Config.miss U := by
    apply ae_iff.mpr
    apply (prob_compl_eq_zero_iff (Config.miss_all hu)).mpr
    rw [hμ.void_finite hu (by rw [hz]; simp)]
    simp [measureReal_def,hz]
  filter_upwards [empty] with X hx
  intro z hz
  by_contra hn
  exact hx _ hz (subset_toMeasurable η _ ⟨z,hn,rfl⟩)

end Block
end PoissonGroups
