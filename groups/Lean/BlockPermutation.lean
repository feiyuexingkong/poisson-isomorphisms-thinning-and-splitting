module

public import NoMixing

@[expose] public section

/-!
# A global symmetry permutes the blocks modulo null sets

Every source block has almost all its points sent into one destination.
Equality of Haar volumes upgrades the inclusion to equality modulo null
sets, which forces the induced map of blocks to be a permutation.
-/

open MeasureTheory Set Filter Function TopologicalSpace IIDCloud
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups
namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (B : Block G) {η : Measure G} [η.IsHaarMeasure]

def fiber (q : G ⧸ B.H) := {x : G | B.index x = q}

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
lemma fiber_eq (q : G ⧸ B.H) : B.fiber q = range (B.atPoint (B.rep q)) := by
  ext x
  constructor
  · intro hx
    exact B.in_range ((B.index_rep q).trans (Eq.symm hx))
  · rintro ⟨z,rfl⟩
    exact B.index_at q z

lemma point_mass (g : G) (V : Set B.H) : η (B.atPoint g '' V) = η (Subtype.val '' V) := by
  have eq : B.atPoint g '' V = g • (Subtype.val '' V : Set G) := by
    change B.atPoint g '' V = (g * ·) '' (Subtype.val '' V)
    rw [image_image]
    rfl
  rw [eq,measure_smul]

lemma fiber_mass (q : G ⧸ B.H) : η (B.fiber q) = η B.H := by
  rw [B.fiber_eq,← image_univ,B.point_mass,image_univ,Subtype.range_coe]

variable [T2Space G] {T : G → G}

lemma fiber_eq_ae (mp : MeasurePreserving T η η) (q k : G ⧸ B.H)
    (h : ∀ᵐ z ∂B.normalized η, B.index (T (B.atPoint (B.rep q) z)) = k) :
    B.fiber q =ᵐ[η] T ⁻¹' B.fiber k := by
  have me (r) : MeasurableSet (B.fiber r) := by
    rw [B.fiber_eq]
    exact (B.compact_range _).measurableSet
  have he := (mp.measure_preimage (me k).nullMeasurableSet).trans (B.fiber_mass k)
  refine ae_eq_of_ae_subset_of_measure_ge ?_ (he.le.trans (B.fiber_mass q).ge)
    (me q).nullMeasurableSet (by rw [he]; exact B.finite_volume η)
  apply ae_subset.mpr
  let V := {z | B.index (T (B.atPoint (B.rep q) z)) ≠ k}
  have hz : B.normalized η V = 0 := ae_iff.mp h
  rw [B.normalized_apply] at hz
  have hv : η (B.atPoint (B.rep q) '' V) = 0 := by
    rw [B.point_mass]
    exact (mul_eq_zero.mp hz).resolve_left (ENNReal.inv_ne_zero.mpr (B.finite_volume η))
  refine measure_mono_null ?_ hv
  rintro x ⟨hx,ht⟩
  rw [B.fiber_eq] at hx
  obtain ⟨z,rfl⟩ := hx
  exact ⟨z,ht,rfl⟩

variable [SecondCountableTopology G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]

theorem symmetry_permutation {μ : Measure (Config G)} {a : ℝ}
    (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hμ : Config.Poisson η a μ)
    {u v : ℝ} {m : ℕ} {F P : Cloud B.H → Cloud B.H}
    (s : BlockSplit (B.normalized η) (lefts B.H) u v m F P) (hm : 2 ≤ m)
    (inj : Injective T) (mp : MeasurePreserving T η η) (symm : Symmetry T (B.run F) μ) :
    ∃ π : Equiv.Perm (G ⧸ B.H), ∀ᵐ x ∂η, B.index (T x) = π (B.index x) := by
  have := B.countable_index
  choose f hf using (fun q => B.maps_one_coset hnd ha hμ s hm inj mp symm (B.rep q))
  have almost : ∀ᵐ x ∂η, ∀ q, B.index x = q ↔ B.index (T x) = f q := by
    apply ae_all_iff.mpr
    intro q
    exact B.fiber_eq_ae mp q _ (hf q)
  have some_in {U : Set G} (hne : η U ≠ 0) :
      ∃ x ∈ U, ∀ q, B.index x = q ↔ B.index (T x) = f q := by
    by_contra hn
    refine hne (measure_mono_null ?_ (ae_iff.mp almost))
    intro x hx h
    exact hn ⟨x,hx,h⟩
  have positive (q) : η (B.fiber q) ≠ 0 := by rw [B.fiber_mass]; exact (B.pos η).ne'
  have i : Injective f := by
    intro p q eq
    obtain ⟨x,hx,h⟩ := some_in (positive p)
    exact (show B.index x = p from hx).symm.trans ((h q).mpr (((h p).mp hx).trans eq))
  have o : Surjective f := by
    intro q
    have me : MeasurableSet (B.fiber q) := by rw [B.fiber_eq]; exact (B.compact_range _).measurableSet
    have ne : η (T ⁻¹' B.fiber q) ≠ 0 := by rw [mp.measure_preimage me.nullMeasurableSet]; exact positive q
    obtain ⟨x,hx,h⟩ := some_in ne
    exact ⟨B.index x,((h _).mp rfl).symm.trans hx⟩
  refine ⟨Equiv.ofBijective f ⟨i,o⟩,?_⟩
  filter_upwards [almost] with x hx using (hx _).mp rfl

end Block
end PoissonGroups
