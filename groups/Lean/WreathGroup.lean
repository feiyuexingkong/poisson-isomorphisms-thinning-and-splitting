module

public import BlockTransport
public import WreathWindow

@[expose] public section

/-!
# Characterization of the full symmetry group

The configuration is almost surely transported according to a single
permutation of the blocks. We then apply the finite-block detection
result to the restriction of the transformation on each source block.
-/

open MeasureTheory Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting
open scoped ENNReal
noncomputable section
namespace PoissonGroups
namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (B : Block G)
  {T : G → G} {η : Measure G} {J : Set (B.H ≃ᵐ B.H)}
  {a : ℝ} {μ : Measure (Config G)} {F P : Cloud B.H → Cloud B.H}

/-- Wreath-product action in fixed coset coordinates, modulo null sets. -/
def WreathAE (η : Measure G) (J : Set (B.H ≃ᵐ B.H)) (T : G → G) :=
  ∃ π : Equiv.Perm (G ⧸ B.H), ∀ q, ∃ k ∈ J,
    ∀ᵐ z ∂B.normalized η, T (B.place q z) = B.place (π q) (k z)

omit [IsTopologicalGroup G] [BorelSpace G] in
lemma push_move (k : B.H ≃ᵐ B.H) (c : Cloud B.H) :
    pushed k c = c.move k := by
  ext z
  rw [mem_pushed,Cloud.move,Finset.mem_map]
  rfl

variable [SecondCountableTopology G] [T2Space G] [WeaklyLocallyCompactSpace G]
  [SigmaCompactSpace G] [η.IsHaarMeasure]

omit [SecondCountableTopology G] [WeaklyLocallyCompactSpace G] in
lemma wreath_symmetry (hμ : Config.Poisson η a μ) (hf : Thinning J F)
    (sub : lefts B.H ⊆ J) (w : B.WreathAE η J T) : Symmetry T (B.run F) μ := by
  obtain ⟨π,hπ⟩ := w
  choose k hk he using hπ
  let L (q : G ⧸ B.H) : B.H → B.H := k q
  have ae := B.ae_transport hμ (π := π) (L := L) he
  filter_upwards [ae] with X hx
  obtain ⟨Y,hy,_⟩ := B.transport hx
  refine ⟨Y,hy,B.run_commutes (restrict_thinning hf sub) hx hy ?_⟩
  intro q c
  unfold L
  rw [B.push_move,B.push_move]
  exact hf.equiv _ (hk q) c

lemma local_symmetry (hnd : ¬ DiscreteTopology G) (ha : 0 < a)
    (hμ : Config.Poisson η a μ) (hf : Thinning (lefts B.H) F)
    (sym : Symmetry T (B.run F) μ)
    {π : Equiv.Perm (G ⧸ B.H)} {L : (G ⧸ B.H) → B.H → B.H}
    (mp : ∀ q, MeasurePreserving (L q) (B.normalized η) (B.normalized η))
    (agree : ∀ q, ∀ᵐ z ∂B.normalized η, T (B.place q z) = B.place (π q) (L q z))
    (q : G ⧸ B.H) :
    ∀ᵐ c ∂process (B.normalized η) (a * η.real B.H),
      F (pushed (L q) c) = pushed (L q) (F c) := by
  have := B.standard
  have := B.countableTopology
  have ml := measurable_pushed (mp q).measurable
  apply B.outside_transfer η hnd ha hμ (B.rep q) MeasurableSet.empty
    (by simp) (by simp)
    (measurableSet_eq_fun (hf.meas.comp ml) (ml.comp hf.meas))
  filter_upwards [sym,B.ae_transport hμ agree] with X hx good
  obtain ⟨Y,hy,e⟩ := hx
  intro _
  have good' : B.OnConfig T π L (B.run F X) := fun r z h => good r z h.1
  have eq := B.read_image good' e q
  rw [B.run_read hf,B.run_read hf,B.read_image good hy] at eq
  exact eq

theorem symmetry_wreath (hnd : ¬ DiscreteTopology G) (ha : 0 < a)
    (hμ : Config.Poisson η a μ) {u v : ℝ} {m : ℕ}
    (s : BlockSplit (B.normalized η) (lefts B.H) u v m F P) (hm : 2 ≤ m)
    (det : Detects (B.normalized η) J (a * η.real B.H) F)
    (inj : Injective T) (mp : MeasurePreserving T η η) (sym : Symmetry T (B.run F) μ) :
    B.WreathAE η J T := by
  obtain ⟨π,hπ⟩ := B.symmetry_permutation hnd ha hμ s hm inj mp sym
  choose L ml agree using B.restrict_map mp hπ
  refine ⟨π,?_⟩
  intro q
  obtain ⟨g,hg,eq⟩ := det (L q) (ml q) (B.local_symmetry hnd ha hμ s.left sym ml agree q)
  refine ⟨g,hg,?_⟩
  filter_upwards [agree q,eq] with z hz he
  rw [hz,he]

end Block
end PoissonGroups
