module

public import Reliable
public import ProductMotion

@[expose] public section

/-!
# Local coverage tests and their volume tails
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}

lemma absorb {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 0 ≤ x →
      (x/c)^n * Real.exp (-a*x) ≤ M * Real.exp (-(a/2)*x) := by
  let C := 2 / a / c
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C^n * n.factorial,by positivity,?_⟩
  intro x hx
  have eq : x/c = C * (a/2*x) := by unfold C; field_simp
  have t := (div_le_iff₀ (show (0:ℝ) < n.factorial by positivity)).mp
    (Real.pow_div_factorial_le_exp _ (show 0 ≤ a/2*x by positivity) n)
  rw [eq,mul_pow]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left t (pow_nonneg hC.le _)) (Real.exp_pos _).le).trans
  rw [show -(a/2)*x = a/2*x + -a*x by ring,Real.exp_add]
  exact le_of_eq (by ring)

variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

namespace Layout
variable (p : Layout F r) {X Y : Config E} {q y : E}
open StationarySites

structure Covered (X : Config E) (t : ℝ) : Prop where
  big : 36 ≤ t
  far : p.b ≤ t
  span_le : p.span ≤ t
  full : ∀ x : E, dist x S.o ≤ 20*t →
    ∃ q ∈ (p.active X).pts, dist q x ≤ t/2

variable [BorelSpace E] [ProperSpace E] [IsFiniteMeasureOnCompacts η] [η.IsOpenPosMeasure]

def netAt (S : Scene η) (t : ℝ) := (S.net zero_lt_one (20*t)).choose

def failed (t : ℝ) : Set (Config E) :=
  ⋃ z ∈ netAt S t, emptyAt p.active (t/3) z

def pass (n : ℕ) : Set (Config E) :=
  {X | (36:ℝ) ≤ n ∧ p.b ≤ n ∧ p.span ≤ n ∧ X ∉ p.failed n}

lemma pass_meas (n : ℕ) : MeasurableSet (p.pass n) := by
  have m : MeasurableSet (p.failed n) := MeasurableSet.biUnion
    (netAt S n).countable_toSet (fun z _ => (p.live_stationary alone_meas).measurable_empty _ z)
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter m.compl))


lemma enough {n : ℕ} (h : X ∈ p.pass n) : p.Covered X n := by
  obtain ⟨a,b,c,d⟩ := h
  refine ⟨a,b,c,?_⟩
  intro x hx
  have hnet := (S.net zero_lt_one (20*n)).choose_spec
  obtain ⟨z,hz,g⟩ := mem_iUnion₂.mp (hnet.2.2.1 (mem_closedBall.mpr hx))
  have e : X ∉ emptyAt p.active (n/3) z := fun k => d (mem_iUnion₂.mpr ⟨z,hz,k⟩)
  rw [empty_iff] at e
  push Not at e
  obtain ⟨q,hq,f⟩ := e
  exact ⟨q,hq,by linarith [mem_closedBall.mp g,dist_triangle_right q x z]⟩

variable [NoncompactSpace E] [NullSingletonClass η]

theorem reliable {μ : Measure (Config E)} {a : ℝ≥0} (geo : Geodesic E)
    (t : Pattern p) (P : Poisson η a μ) (ha : 0 < a) : Reliable S μ p.pass := by
  have := P.prob
  obtain ⟨c,hc,d,_,tail⟩ := t.live_tail P ha alone_meas (p.alone_pos ha)
  obtain ⟨M,hM,abs⟩ := absorb hc (S.vol_pos zero_lt_one) 240
  refine ⟨p.pass_meas,c/2,by positivity,M,hM,max (3*d) (max 36 (max p.b p.span)),?_⟩
  intro n hn
  rcases max_le_iff.mp hn with ⟨nd,hn⟩
  rcases max_le_iff.mp hn with ⟨ng,hn⟩
  rcases max_le_iff.mp hn with ⟨nb,ns⟩
  have eq : (p.pass n)ᶜ = p.failed n := by
    ext X
    simp [pass,ng,nb,ns]
  rw [eq]
  have t' (z : E) : μ.real (emptyAt p.active (n/3) z) ≤ Real.exp (-c * S.vol (n/6)) := by
    rw [show (n:ℝ)/6 = n/3/2 by ring]
    exact tail _ _ (by linarith)
  have k := (S.net zero_lt_one (20*n)).choose_spec
  have u : ((netAt S n).card:ℝ) ≤ (S.vol (n/6) / S.vol 1)^240 :=
    S.net_bound geo ng k.1 k.2.1
  refine (measureReal_biUnion_finset_le (μ := μ) (netAt S n)
    (emptyAt p.active (n/3))).trans ?_
  refine (Finset.sum_le_sum (s := netAt S n)
    (fun z _ => t' z)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right u (Real.exp_pos _).le).trans (abs _ (S.vol_nonneg _))


end Layout
end Homogeneous
