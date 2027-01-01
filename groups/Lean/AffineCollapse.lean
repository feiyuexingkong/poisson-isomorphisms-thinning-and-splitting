module

public import AffinePositive
public import OperatorEscape
public import EscapingThinning
public import Intensity
public import WindowLaws

@[expose] public section

/-!
# Unbounded linear symmetries force trivial thinnings

For an affine action with noncompact linear closure, equivariance
of a measurable thinning forces an almost sure identity or an almost
sure empty configuration. In particular no intermediate intensity
can occur.
-/

open MeasureTheory Set Filter Function TopologicalSpace Multiplicative
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups
namespace Affine

variable {F E : Type*} [NontriviallyNormedField F] [NormedAddCommGroup E]
  [NormedSpace F E] [MeasurableSpace E] [BorelSpace E]
  {η : Measure (V E)} {M : Subgroup (Operators F E)} {a : ℝ}
  {μ : Measure (Config (V E))} {A : Config (V E) → Config (V E)}

def Equivariant (M : Subgroup (Operators F E))
    (A : Config (V E) → Config (V E)) (μ : Measure (Config (V E))) :=
  ∀ g ∈ M, ∀ t : V E, Config.Commutes (aff g t) A μ

def Thinning (η : Measure (V E)) (M : Subgroup (Operators F E)) (a : ℝ) :=
  ∃ μ A, Config.Poisson η a μ ∧ Measurable A ∧
    (∀ᵐ X ∂μ, (A X).pts ⊆ X.pts) ∧ Equivariant M A μ ∧
    ∃ r, 0 < r ∧ r < a ∧ Config.Intensity η r (μ.map A)

def Preserving (η : Measure (V E)) (M : Subgroup (Operators F E)) :=
  ∀ g ∈ M, MeasurePreserving (lin g) η η

variable [ProperSpace F] [ProperSpace E] [FiniteDimensional F E] [η.IsHaarMeasure]

lemma escape_windows (h : ¬ IsCompact (M.topologicalClosure : Set (Operators F E))) :
    ∃ g : ℕ → Operators F E, (∀ n, g n ∈ M) ∧
      Config.Escapes η (fun n => (coordinate (g n)).toHomeomorph) := by
  obtain ⟨g,mg,esc⟩ := escape η h
  refine ⟨g,mg,?_⟩
  rintro W ⟨K,cp,sub⟩
  obtain ⟨C,bc⟩ := cp.exists_bound_of_continuousOn continuous_toAdd.continuousOn
  filter_upwards [esc] with z hz
  filter_upwards [hz.eventually (eventually_gt_atTop C)] with n hn
  exact fun hw => hn.not_ge (bc _ (sub hw))

variable [Nontrivial E]

theorem collapse (h : ¬ IsCompact (M.topologicalClosure : Set (Operators F E)))
    (mp : Preserving η M) (ha : 0 < a) (hm : Config.Poisson η a μ)
    (ma : Measurable A) (sub : ∀ᵐ X ∂μ, (A X).pts ⊆ X.pts) (eq : Equivariant M A μ) :
    (∀ᵐ X ∂μ, A X = X) ∨ (∀ᵐ X ∂μ, (A X).pts = ∅) := by
  have := group_standard (V E)
  have := haar_diffuse η (nondiscrete F)
  obtain ⟨g,mg,esc⟩ := escape_windows (η := η) h
  have tr (t : V E) : Config.Commutes (t * ·) A μ := eq 1 M.one_mem t
  have act (n) : Config.Commutes (coordinate (g n)) A μ := by
    have e : aff (g n) 1 = (coordinate (g n) : V E → V E) :=
      funext fun x => one_mul (lin (g n) x)
    rw [← e]
    exact eq _ (mg n) 1
  exact hm.collapse ha ma sub tr (fun n => coordinate (g n)) esc (fun n => mp _ (mg n)) act

theorem necessary (u : Local.Strong E) (mp : Preserving η M) (ha : 0 < a)
    (th : Thinning η M a) :
    IsCompact (M.topologicalClosure : Set (Operators F E)) := by
  by_contra h
  obtain ⟨μ,A,hm,ma,sub,eq,r,hr,lt,ir⟩ := th
  have := group_standard (V E)
  have := haar_diffuse η (nondiscrete F)
  let B := roundBlock u zero_lt_one
  let D : Set (V E) := B.H
  have md : MeasurableSet D := B.cp.measurableSet
  have bd : Config.bounded D := ⟨_,B.cp,Subset.rfl⟩
  have pos : 0 < η.real D := B.volume_pos η
  have e := ir D md bd
  have me : Measurable (fun X => (Config.count D X : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (Config.measurable_count md bd)
  rw [lintegral_map me ma] at e
  rcases collapse h mp ha hm ma sub eq with keep|drop
  · have v : (∫⁻ X, (Config.count D (A X) : ℝ≥0∞) ∂μ) = ENNReal.ofReal (a * η.real D) := by
      rw [← hm.intensity ha.le D md bd]
      apply lintegral_congr_ae
      filter_upwards [keep] with X hx
      rw [hx]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos ha pos)).mpr
      (mul_lt_mul_of_pos_right lt pos) |>.ne (e.symm.trans v)
  have v : (∫⁻ X, (Config.count D (A X) : ℝ≥0∞) ∂μ) = 0 := by
    rw [← lintegral_zero (μ := μ)]
    apply lintegral_congr_ae
    filter_upwards [drop] with X hx
    simp [Config.count,hx]
  exact (ENNReal.ofReal_pos.mpr (mul_pos hr pos)).ne' (e.symm.trans v)

end Affine
end PoissonGroups
