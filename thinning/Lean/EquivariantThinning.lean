module

public import CubeIff
public import ThinningIff
public import PoissonUniversal
public import SphereCriteria
public import PriceOptimal
public import Profile
public import ThirdOrder
public import CompactAction
public import FlatTorus
public import PairTest
public import FlowCuts
public import OscillationEndpoint
public import SphereRealization
public import ThreeSpheres
public import TorusPair
public import MatchingScale
public import TwoCircles
public import FiveTori
public import TorusBridge
public import RationalCertificate
public import StarLimit
public import EqualCircles
public import ProductMixture
public import SubsetDemands
public import ReserveRows
public import ComponentLaw
public import ReserveDeletion
public import OrderCloud
public import CountTails
public import SupportShares
public import BalancedRows
public import CircleBands
public import Directions
public import ResidualRule
public import ChamberSum
public import FirstObstruction
public import ChannelMass
public import LateEndpoint
public import LargeReservation
public import InnerBlocks
public import TargetProportions
public import StarComplexityFull
public import PaperCorollaries

@[expose] public section

/-!
# Equivariant thinning of finite point processes

The complete criterion is `EquivariantThinning.thinning_iff` in ThinningIff.
All imported theorems are available from this module.

## Exact deterministic pair selection

The chosen point is represented by the first coordinate of an ordered pair.
The law is tested against every measurable set of points.
-/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace EquivariantThinning

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
variable {G : Set (S ≃ᵐ S)} {z : S × S → ℝ}

/-- The two orders contribute equal mass, without double counting. -/
lemma coverage_mass {C : Set (S × S)} (h : Admissible G C) :
    (μ.prod μ).real (covered C) = 2 * (μ.prod μ).real C := by
  have hd : Disjoint C (Prod.swap ⁻¹' C) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h1 h2
    exact h.2.2 x y h1 h2
  have mp : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  rw [covered,measureReal_union hd (measurable_swap h.1),Boxes.real_pre mp h.1,two_mul]

lemma law_mass {C : Set (S × S)} {t : ℝ} (h : Admissible G C)
    (hl : SingletonLaw μ C t) : t = (μ.prod μ).real (covered C) := by
  have eq := hl univ MeasurableSet.univ
  have em : ∫ p, mark C p ∂μ.prod μ = (μ.prod μ).real C := integral_indicator_one h.1
  rw [coverage_mass h,← em]
  simpa [flag,Measure.real] using eq.symm

/-- Pair selection is possible at exactly the rates from zero to maximal coverage.
This is a statement over probability spaces, with no inferred group topology. -/
theorem exact_pair_selection (hG : ∀ g ∈ G, MeasurePreserving g μ μ)
    (mz : Measurable z) (hd : Boxes.Diffuse μ z) (sym : ∀ x y, z (x,y) = z (y,x))
    (sz : ∀ g ∈ G, ∀ x y, z (g x,g y) = z (x,y)) :
    ∃ D, Maximal μ G D ∧ ∀ t : ℝ,
      (∃ C, Admissible G C ∧ SingletonLaw μ C t) ↔
        0 ≤ t ∧ t ≤ 1 - (μ.prod μ).real (covered D)ᶜ := by
  obtain ⟨D,maxD,exist⟩ := Boxes.selection_of_diffuse hG mz hd sym sz
  refine ⟨D,maxD,fun t => ⟨?_,fun h => exist t h.1 h.2⟩⟩
  rintro ⟨C,ad,law⟩
  rw [law_mass ad law,measureReal_compl (covered_meas maxD.1.1)]
  have univ : (μ.prod μ).real Set.univ = 1 := by simp [Measure.real]
  rw [univ,sub_sub_cancel]
  exact ⟨measureReal_nonneg,maxD.2 C ad⟩

end EquivariantThinning
