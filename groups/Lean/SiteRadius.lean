module

public import VolumeTail
public import MarkedRadius

@[expose] public section

/-!
# Distance to a nearby active site and its coding radius
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

namespace Layout
variable (p : Layout F r) {X Y : Config E} {q y : E}
variable [BorelSpace E] [ProperSpace E] {A B : Config E} {z : E} {V : Set (Cloud E)}


open StationarySites

def search (V : Set (Cloud E)) (X : Config E) : ℝ := by
  have : Nonempty E := ⟨S.o⟩
  exact dist (numbered S.o (p.live V X) 0) S.o

def radius (V : Set (Cloud E)) (X : Config E) := p.reach 1 (p.search V X)

lemma search_nonneg (V : Set (Cloud E)) (X : Config E) : 0 ≤ p.search V X := dist_nonneg

lemma found (h : p.Regular V X) : ∃ y ∈ (p.live V X).pts, dist y S.o ≤ p.search V X := by
  have : Nonempty E := ⟨S.o⟩
  exact ⟨_,(numbered_good S.o h.2.1 0).1,le_rfl⟩

lemma too_far (h : p.Regular V X) {t : ℝ} (e : t < p.search V X) :
    X ∈ emptyAt (p.live V) t S.o := by
  have : Nonempty E := ⟨S.o⟩
  apply empty_iff.mpr
  intro y hy
  by_contra! no
  have w := position_lt S.o (p.live V X) hy
    (q := numbered S.o (p.live V X) 0) (Or.inl (no.trans_lt e))
  rw [(numbered_good S.o h.2.1 0).2] at w
  omega

lemma radius_meas (m : MeasurableSet V) : Measurable (p.radius V) := by
  have : Nonempty E := ⟨S.o⟩
  have d : Measurable (p.search V) :=
    ((numbered_meas S.o).comp ((p.live_stationary m).meas.prodMk
      measurable_const)).dist measurable_const
  exact measurable_const.add (measurable_const.mul d)

lemma radius_positive (V : Set (Cloud E)) (X : Config E) : 0 < p.radius V X := by
  unfold radius reach
  linarith [p.span_pos,p.b_pos,p.search_nonneg V X]

theorem bounded_radius [IsFiniteMeasureOnCompacts η]
    {μ : Measure (Config E)} [IsProbabilityMeasure μ]
    (m : MeasurableSet V) (good : ∀ᵐ X ∂μ, p.Regular V X)
    {a d : ℝ} (ha : 0 < a) (_hd : 0 < d)
    (tail : ∀ x u, d ≤ u →
      μ.real (emptyAt (p.live V) u x) ≤ Real.exp (-a*S.vol (u/2))) :
    VolumeTail S μ (p.radius V) := by
  refine tail_of_large (p.radius_meas m) (fun X => (p.radius_positive V X).le) ha
    (by norm_num : (0:ℝ) < 1/8) zero_lt_one
    (max (4*d) (2*(p.span+4*p.b+3))) ?_
  intro t ht
  rw [one_mul,show (1:ℝ)/8*t = t/4/2 by ring]
  have ht := max_le_iff.mp ht
  refine le_trans ?_ (tail S.o (t/4) (by linarith [ht.1]))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [good] with X hx hX
  apply p.too_far hx
  change t < p.reach 1 (p.search V X) at hX
  unfold reach at hX
  linarith [ht.2]

end Layout
end Homogeneous
