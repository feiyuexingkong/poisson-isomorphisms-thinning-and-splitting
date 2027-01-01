module

public import TrialTable

@[expose] public section

/-! # Point process laws with arbitrary finite count measures -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {p q r : ℕ → ℝ}
    {t : Table} {F G : Cloud S → Cloud S}

def mixture (ν : Measure S) (p : ℕ → ℝ) : Measure (Cloud S) :=
  Measure.sum fun n => ENNReal.ofReal (p n) • positions ν n

structure Realizes (ν : Measure S) (p q r : ℕ → ℝ) (t : Table)
    (F G : Cloud S → Cloud S) : Prop extends Partitions F G where
  first : (mixture ν p).map F = mixture ν q
  second : (mixture ν p).map G = mixture ν r
  joint : ∀ i j, mixture ν p {x | (F x).card = i ∧ (G x).card = j} = ENNReal.ofReal (t i j)

variable [MeasurableEq S] [IsProbabilityMeasure ν]

lemma mixture_apply (hp : ∀ n, 0 ≤ p n) (sp : Summable p)
    {U : Set (Cloud S)} (hu : MeasurableSet U) :
    mixture ν p U = ENNReal.ofReal (∑' n, p n * (iid ν n).real (sample ⁻¹' U)) := by
  let f (n : ℕ) := p n * (iid ν n).real (sample ⁻¹' U)
  have hn (n) : 0 ≤ f n := mul_nonneg (hp n) measureReal_nonneg
  have hs : Summable f := Summable.of_nonneg_of_le hn
    (fun n => mul_le_of_le_one_right (hp n) measureReal_le_one) sp
  rw [mixture,Measure.sum_apply _ hu,ENNReal.ofReal_tsum_of_nonneg hn hs]
  apply tsum_congr
  intro n
  unfold positions f
  rw [smul_apply,smul_eq_mul,Measure.map_apply measurable_sample hu,ENNReal.ofReal_mul (hp n),
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

omit [IsProbabilityMeasure ν] [MeasurableEq S] in
lemma base_event {U : Set (Cloud S)} (hu : MeasurableSet U) [MeasurableEq S] (n : ℕ) :
    base ν U n = (iid ν n).real (sample ⁻¹' U) := by
  have w : (score U : Tuple S n → ℝ) = (sample ⁻¹' U).indicator (1 : Tuple S n → ℝ) := by
    ext x
    by_cases h : sample x ∈ U <;> simp [score,hit,h]
  rw [PoissonGroups.base,w,integral_indicator_one (hu.preimage measurable_sample)]

lemma mixture_map (hp : ∀ n, 0 ≤ p n) (sp : Summable p) (hq : ∀ n, 0 ≤ q n)
    (sq : Summable q) (mf : Measurable F)
    (h : ∀ U, MeasurableSet U →
      HasSum (fun n => outcome ν (p n) (F ∘ sample (n := n)) U)
        (∑' i, q i * base ν U i)) :
    (mixture ν p).map F = mixture ν q := by
  ext U hu
  have e (n : ℕ) : outcome ν (p n) (F ∘ sample (n := n)) U =
      p n * base ν (F ⁻¹' U) n := by
    unfold outcome PoissonGroups.base
    congr 1
  have v := (h U hu).tsum_eq
  simp_rw [e,base_event (mf hu),base_event hu] at v
  rw [Measure.map_apply mf hu,mixture_apply hp sp (mf hu),mixture_apply hq sq hu,v]

lemma mixture_joint [NullSingletonClass ν] (hp : ∀ n, 0 ≤ p n) (sp : Summable p)
    (H : Partitions F G) (i j : ℕ) :
    mixture ν p {x | (F x).card = i ∧ (G x).card = j} =
      ENNReal.ofReal (outcome ν (p (i+j)) (F ∘ sample (n := i+j)) {x | x.card = i}) := by
  let U := {x : Cloud S | (F x).card = i ∧ (G x).card = j}
  let V := {x : Cloud S | x.card = i}
  have mv : MeasurableSet V := measurableSet_eq_fun measurable_card measurable_const
  have mu : MeasurableSet U := (H.left mv).inter
    (H.right (measurableSet_eq_fun measurable_card measurable_const))
  change mixture ν p U = ENNReal.ofReal (p (i+j) * base ν (F ⁻¹' V) (i+j))
  rw [mixture_apply hp sp mu,base_event (H.left mv),tsum_eq_single (i+j)]
  · have e : sample ⁻¹' U =ᵐ[iid ν (i+j)] sample ⁻¹' (F ⁻¹' V) := by
      filter_upwards [ae_injective ν (i+j)] with x hx
      have y := H.card (sample x)
      rw [card_sample hx] at y
      change ((F (sample x)).card = i ∧ (G (sample x)).card = j) ↔ (F (sample x)).card = i
      omega
    rw [measureReal_congr e]
  · intro n hn
    have e : sample ⁻¹' U =ᵐ[iid ν n] ∅ := by
      filter_upwards [ae_injective ν n] with x hx
      have y := H.card (sample x)
      rw [card_sample hx] at y
      change ((F (sample x)).card = i ∧ (G (sample x)).card = j) ↔ False
      exact iff_false_intro (fun h => hn (y.trans (congrArg₂ (· + ·) h.1 h.2)))
    rw [measureReal_congr e,measureReal_empty,mul_zero]

end Roles
end FinitePoissonSplitting
