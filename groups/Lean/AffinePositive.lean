module

public import AffineWreath
public import InvariantBlock

@[expose] public section

/-!
# Prescribing the affine symmetry group over a local field

The realized action on a compact open block consists of all its
translations combined with the specified compact linear group.
An orbit code on d+2 points gives the required diffuse statistic.
-/

open MeasureTheory Set Filter Function TopologicalSpace Multiplicative IIDCloud
open FinitePoissonSplitting
open scoped Pointwise Topology
noncomputable section
namespace PoissonGroups
namespace Affine

variable {F E : Type*} [NontriviallyNormedField F] [NormedAddCommGroup E]
  [Nontrivial E] [NormedSpace F E]

lemma nondiscrete (F : Type*) [NontriviallyNormedField F] [NormedSpace F E] :
    ¬ DiscreteTopology (V E) := by
  intro hd
  have op : IsOpen ({0} : Set E) :=
    (isOpen_discrete ({1} : Set (V E))).preimage continuous_ofAdd
  exact (Module.punctured_nhds_neBot F E 0).ne
    ((isOpen_singleton_iff_punctured_nhds 0).mp op)

variable [MeasurableSpace E] [BorelSpace E]
  {M : Subgroup (Operators F E)} {B : Block (V E)}
  (η : Measure (V E)) {a b : ℝ}

def Exact (η : Measure (V E)) (M : Subgroup (Operators F E)) (a b : ℝ) :=
  ∃ B : Block (V E), ∃ A C, WindowSplit η a b B.H A C ∧
    ∀ μ : Measure (Config (V E)), Config.Poisson η (a+b) μ →
      ∀ (g : Operators F E) (t : V E),
        (MeasurePreserving (lin g) η η ∧ Block.Symmetry (aff g t) A μ ↔ g ∈ M) ∧
        (MeasurePreserving (lin g) η η ∧ Block.Symmetry (aff g t) C μ ↔ g ∈ M)

variable [ProperSpace E] [ProperSpace F] [FiniteDimensional F E] [η.IsHaarMeasure]

abbrev arity (F E : Type*) [NontriviallyNormedField F] [NormedAddCommGroup E]
    [NormedSpace F E] := Module.finrank F E + 2

def threshold (a b : ℝ) (m : ℕ) := max (9*a / b^2) ((m:ℝ) * (m+2) / b)

lemma realize_ordered (h : StableBlock M B) (mc : IsCompact (M : Set (Operators F E)))
    (hb : 0 < b) (le : b ≤ a)
    (hv : threshold a b (arity F E) ≤ η.real B.H) :
    ∃ A C, WindowSplit η a b B.H A C ∧
      B.FullSymmetry η (actions (action h).Part B.H) (a+b) A C := by
  have : CompactSpace M := isCompact_iff_compactSpace.mp mc
  have : CompactSpace B.H := isCompact_iff_compactSpace.mp B.cp
  have := B.countableTopology
  have := B.probability η
  have := B.diffuse η (nondiscrete F)
  let K := (action h).Part
  let m := arity F E
  have hl : (m:ℝ) * (m+2) ≤ b * η.real B.H := by
    rw [mul_comm b]
    exact (div_le_iff₀ hb).mp ((le_max_right _ _).trans hv)
  exact B.exact_window (nondiscrete F) (action h).includes (action_preserving η h)
    (Frame.measurable_code K) (Frame.invariant_code K)
    (Frame.diffuse_code K _ (frame η h)) (by omega) hb le
    ((le_max_left _ _).trans hv) hl

lemma realize (h : StableBlock M B) (mc : IsCompact (M : Set (Operators F E)))
    (ha : 0 < a) (hb : 0 < b)
    (hv : threshold (max a b) (min a b) (arity F E) ≤ η.real B.H) :
    ∃ A C, WindowSplit η a b B.H A C ∧
      B.FullSymmetry η (actions (action h).Part B.H) (a+b) A C := by
  rcases le_total b a with le|le
  · rw [max_eq_left le,min_eq_right le] at hv
    exact realize_ordered η h mc hb le hv
  rw [max_eq_right le,min_eq_left le] at hv
  obtain ⟨C,A,s,w⟩ := realize_ordered η h mc ha le hv
  rw [add_comm b a] at w
  exact ⟨A,C,s.swap,fun μ pm T inj mp => (w μ pm T inj mp).symm⟩

theorem positive (u : Local.Strong E) (mc : IsCompact (M : Set (Operators F E))) (ha : 0 < a) (hb : 0 < b) :
    Exact η M a b := by
  have := NormedSpace.noncompactSpace F E
  obtain ⟨B,h,hv⟩ := invariant_block η u (threshold (max a b) (min a b) (arity F E)) mc
  obtain ⟨A,C,s,w⟩ := realize η h mc ha hb hv
  refine ⟨B,A,C,s,?_⟩
  intro μ pm g t
  have e (mp : MeasurePreserving (lin g) η η) := w μ pm (aff g t) (aff_bij _ _).1
    ((measurePreserving_mul_left η t).comp mp)
  constructor
  · refine ⟨fun z => member_of_wreath η h t ((e z.1).1.mp z.2),fun hg => ?_⟩
    have mp := stable_mp η h hg
    exact ⟨mp,(e mp).1.mpr (wreath_of_member η h hg t)⟩
  · refine ⟨fun z => member_of_wreath η h t ((e z.1).2.mp z.2),fun hg => ?_⟩
    have mp := stable_mp η h hg
    exact ⟨mp,(e mp).2.mpr (wreath_of_member η h hg t)⟩

end Affine
end PoissonGroups
