module

public import AffineCollapse
public import SplittingObstruction
public import BallSymmetries

@[expose] public section

/-!
# Classification of affine symmetries over a non-Archimedean local field

We use invertible continuous linear maps with the operator topology.
The linear subgroup is required to preserve Haar measure. No closure
or countability hypothesis on the subgroup is imposed.
-/

open MeasureTheory Set Filter Function TopologicalSpace Multiplicative
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups
namespace Affine

variable {F E : Type*} [NontriviallyNormedField F] [NormedAddCommGroup E]
  [NormedSpace F E] [MeasurableSpace E] [BorelSpace E]
  {η : Measure (V E)} {M : Subgroup (Operators F E)} {a b : ℝ}

def Splitting (η : Measure (V E)) (M : Subgroup (Operators F E)) (a b : ℝ) :=
  ∃ μ A C, Config.Split η a b μ A C ∧ Equivariant M A μ ∧ Equivariant M C μ

omit [BorelSpace E] in
lemma commutes {T : V E → V E} {A : Config (V E) → Config (V E)}
    {μ : Measure (Config (V E))} (sym : Block.Symmetry T A μ) : Config.Commutes T A μ := by
  filter_upwards [sym] with X h
  obtain ⟨Y,hy,ey⟩ := h
  intro Z hz
  rwa [Config.ext (hz.trans hy.symm)]

variable [ProperSpace E] [η.IsHaarMeasure] [Nontrivial E]

lemma splitting_of_exact (ha : 0 < a) (hb : 0 < b)
    (ex : Exact η M.topologicalClosure a b) : Splitting η M a b := by
  obtain ⟨B,A,C,s,ex⟩ := ex
  let μ := B.law η (a+b)
  have pm := B.poisson η (nondiscrete F) (add_pos ha hb)
  obtain ⟨la,lc⟩ := s.laws μ pm
  refine ⟨μ,A,C,⟨pm,s.measA,s.measB,la,lc,ae_of_all _ s.part⟩,?_,?_⟩
  · intro g hg t
    exact commutes (((ex μ pm g t).1.mpr (M.le_topologicalClosure hg)).2)
  intro g hg t
  exact commutes (((ex μ pm g t).2.mpr (M.le_topologicalClosure hg)).2)

lemma thinning_of_splitting (ha : 0 < a) (hb : 0 < b) (s : Splitting η M a b) :
    Thinning η M (a+b) := by
  have := group_standard (V E)
  have := haar_diffuse η (nondiscrete F)
  obtain ⟨μ,A,C,s,left,_⟩ := s
  refine ⟨μ,A,s.input,s.measF,?_,left,a,ha,lt_add_of_pos_right _ hb,s.lawF.intensity ha.le⟩
  filter_upwards [s.part] with X h
  exact fun z hz => (h z).1.mpr (.inl hz)

variable [ProperSpace F] [FiniteDimensional F E]

theorem classification (u : Local.Strong E) (mp : Preserving η M)
    (ha : 0 < a) (hb : 0 < b) :
    List.TFAE [IsCompact (M.topologicalClosure : Set (Operators F E)),
      Exact η M.topologicalClosure a b, Splitting η M a b, Thinning η M (a+b)] := by
  apply List.tfae_of_cycle
  · exact .cons_cons (fun h => positive η u h ha hb)
      (.cons_cons (splitting_of_exact ha hb) (List.isChain_pair.mpr (thinning_of_splitting ha hb)))
  exact necessary u mp (add_pos ha hb)

section Coordinates
variable [MeasurableSpace F] [BorelSpace F] {d : ℕ} [NeZero d]
  {ν : Measure (V (Fin d → F))} [ν.IsHaarMeasure]
  {Γ : Subgroup (Operators F (Fin d → F))}

/-- The four assertions of the affine theorem in dimension d ≥ 1. -/
theorem affine (u : Local.Strong F) (mp : Preserving ν Γ) (ha : 0 < a) (hb : 0 < b) :
    List.TFAE [IsCompact (Γ.topologicalClosure : Set (Operators F (Fin d → F))),
      Exact ν Γ.topologicalClosure a b, Splitting ν Γ a b, Thinning ν Γ (a+b)] :=
  classification (strong_pi d u) mp ha hb

end Coordinates
end Affine
end PoissonGroups
