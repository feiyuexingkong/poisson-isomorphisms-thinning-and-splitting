module

public import WreathGroup
public import WindowLaws

@[expose] public section

/-!
# Splitting with exactly the prescribed wreath-product symmetry

We test all injective Haar-preserving Borel point maps. The exceptional
null set may depend on the map. The characterization applies to either
of the two complementary rules.
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud EquivariantThinning.Cube
open scoped Pointwise Uniformity Topology
noncomputable section
namespace PoissonGroups
namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    (B : Block G) {η : Measure G} {a b : ℝ}
    {A C : Config G → Config G} {T : G → G} {μ : Measure (Config G)}

lemma complement_symmetry (s : WindowSplit η a b B.H A C) (inj : Injective T)
    (sym : Symmetry T A μ) : Symmetry T C μ := by
  filter_upwards [sym] with X hx
  obtain ⟨Y,hy,e⟩ := hx
  refine ⟨Y,hy,?_⟩
  have test (x : G) : T x ∈ (C Y).pts ↔ x ∈ (C X).pts := by
    have h1 := s.part Y (T x)
    have h2 := s.part X x
    rw [hy,e,inj.mem_set_image,inj.mem_set_image] at h1
    tauto
  ext z
  constructor
  · intro hz
    have p := (s.part Y z).1.mpr (Or.inr hz)
    rw [hy] at p
    obtain ⟨x,_,rfl⟩ := p
    exact ⟨x,(test x).mp hz,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (test x).mpr hx

/-- Full symmetry within the class of injective Haar-preserving Borel
maps, in particular within the Borel automorphisms of the paper. -/
def FullSymmetry (η : Measure G) (J : Set (B.H ≃ᵐ B.H)) (r : ℝ)
    (A C : Config G → Config G) :=
  ∀ μ : Measure (Config G), Config.Poisson η r μ → ∀ T : G → G,
    Injective T → MeasurePreserving T η η →
    (Symmetry T A μ ↔ B.WreathAE η J T) ∧ (Symmetry T C μ ↔ B.WreathAE η J T)

variable [SecondCountableTopology G] [T2Space G] [BorelSpace G]
  [WeaklyLocallyCompactSpace G] [η.IsHaarMeasure]

omit [WeaklyLocallyCompactSpace G] in
lemma regular_normalized (η : Measure G) [η.IsHaarMeasure] :
    (B.normalized η).WeaklyRegular := by
  have := B.probability η
  have := B.countableTopology
  let : UniformSpace B.H := IsTopologicalGroup.rightUniformSpace B.H
  have : (𝓤 B.H).IsCountablyGenerated := Filter.comap.isCountablyGenerated
    (𝓝 (1 : B.H)) (fun p : B.H × B.H => p.2 * p.1⁻¹)
  infer_instance

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MulAction K B.H] [ContinuousSMul K B.H] {m : ℕ}

theorem exact_of_order_codes (hnd : ¬ DiscreteTopology G)
    (sub : lefts B.H ⊆ actions K B.H)
    (hK : ∀ k ∈ actions K B.H, MeasurePreserving k (B.normalized η) (B.normalized η))
    (codes : ∀ n, m < n → Nonempty (OrderCode (B.normalized η) (actions K B.H) n))
    (hm : 2 ≤ m) (hb : 0 < b) (hle : b ≤ a) (hv : 9*a / b^2 ≤ η.real B.H)
    (hl : (m:ℝ) * (m+2) ≤ b * η.real B.H) :
    ∃ A C, WindowSplit η a b B.H A C ∧ B.FullSymmetry η (actions K B.H) (a+b) A C := by
  have := B.standard
  have := B.countableTopology
  have := B.probability η
  have := B.diffuse η hnd
  have := B.regular_normalized η
  have : CompactSpace B.H := isCompact_iff_compactSpace.mp B.cp
  obtain ⟨scale,le⟩ := scale_from_volume hb hle hv
  have h : Adequate (a * η.real B.H) (b * η.real B.H) m := ⟨scale,le,hl,hm⟩
  obtain ⟨F,P,s,det⟩ := rigid_split (B.normalized η) K hK codes h
  rw [← add_mul] at det
  have w := B.lift_split η hnd (hb.trans_le hle) hb (restrict_split s sub)
  refine ⟨B.run F,B.run P,w,?_⟩
  intro μ hμ T inj mp
  have up := B.symmetry_wreath hnd (add_pos (hb.trans_le hle) hb) hμ
    (restrict_split s sub) hm det inj mp
  exact ⟨⟨up,B.wreath_symmetry hμ s.left sub⟩,
    ⟨fun sym => up (B.complement_symmetry w.swap inj sym),B.wreath_symmetry hμ s.right sub⟩⟩

theorem exact_window (hnd : ¬ DiscreteTopology G)
    (sub : lefts B.H ⊆ actions K B.H)
    (hK : ∀ k ∈ actions K B.H, MeasurePreserving k (B.normalized η) (B.normalized η))
    {z : Tuple B.H m → ℝ} (mz : Measurable z) (sz : Invariant (actions K B.H) z)
    (hd : DiffuseCode (fun _ : Fin m => B.normalized η) z) (hm : 2 ≤ m)
    (hb : 0 < b) (hle : b ≤ a) (hv : 9*a / b^2 ≤ η.real B.H)
    (hl : (m:ℝ) * (m+2) ≤ b * η.real B.H) :
    ∃ A C, WindowSplit η a b B.H A C ∧ B.FullSymmetry η (actions K B.H) (a+b) A C := by
  have := B.probability η
  have := B.diffuse η hnd
  exact B.exact_of_order_codes hnd sub hK
    (fun _ hn => ⟨Subtuples.extend (by omega) hn mz sz hd⟩) hm hb hle hv hl

theorem exact_translations (hnd : ¬ DiscreteTopology G) (hb : 0 < b)
    (hle : b ≤ a) (hv : 9*a / b^2 ≤ η.real B.H) :
    ∃ A C, WindowSplit η a b B.H A C ∧ B.FullSymmetry η (lefts B.H) (a+b) A C := by
  have : CompactSpace B.H := isCompact_iff_compactSpace.mp B.cp
  have := B.standard
  have := B.countableTopology
  have := B.probability η
  have := B.diffuse η hnd
  have := B.left_invariant η
  have e : actions B.H B.H = lefts B.H := by
    unfold actions lefts
    apply congrArg Set.range
    funext k
    ext x
    rfl
  have large : ((2:ℕ):ℝ) * (((2:ℕ):ℝ)+2) ≤ b * η.real B.H := by
    have h := (scale_from_volume hb hle hv).1.dmin
    norm_num
    linarith
  rw [← e]
  refine B.exact_of_order_codes (K := B.H) hnd e.ge ?_ ?_ (le_refl 2) hb hle hv large
  · rw [e]
    rintro _ ⟨k,rfl⟩
    exact measurePreserving_mul_left (B.normalized η) k
  · rw [e]
    exact fun _ hn => ⟨groupCode _ hn⟩

end Block
end PoissonGroups
