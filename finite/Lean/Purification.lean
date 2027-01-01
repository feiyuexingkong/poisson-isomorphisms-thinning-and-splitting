module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-!
# Purification by an objective with uniform local improvement

A direct Borel--Cantelli version of the maximizing-sequence argument.
The local gain on each positive region, and only that part of the proof,
will be supplied separately.
-/
noncomputable section
namespace EquivariantThinning
namespace Purify

def mid {Ω : Type*} (g h : Ω → ℝ) (x : Ω) := (g x + h x) / 2

def margin (n : ℕ) : ℝ := (1/2 : ℝ)^n / 8

lemma margin_bounds (n : ℕ) : 0 < margin n ∧ margin n ≤ 1/8 := by
  have h : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold margin
  exact ⟨by positivity,by linarith⟩

lemma margin_zero : Tendsto margin atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).div_const 8
  rw [zero_div] at h
  exact h

/-- Outside the middle band, two successive values agree on the side of 1/2. -/
lemma stable_tail (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1)
    (hm : ∀ᶠ n in atTop, ¬(margin n ≤ (v n + v (n+1))/2 ∧
            (v n + v (n+1))/2 ≤ 1 - margin n)) :
    (Tendsto v atTop (𝓝 0) ∧ ¬(∀ᶠ n in atTop, 1/2 < v n)) ∨
    (Tendsto v atTop (𝓝 1) ∧ (∀ᶠ n in atTop, 1/2 < v n)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hm
  have step (n : ℕ) (hn : n ≥ N) : (1/2 < v n) ↔ (1/2 < v (n+1)) := by
    have h := (margin_bounds n).2
    have a := hv n
    have b := hv (n+1)
    constructor <;> intro hp <;> by_contra hq <;>
      apply hN n hn <;> constructor <;> linarith
  have same (n : ℕ) (hn : n ≥ N) : (1/2 < v N) ↔ (1/2 < v n) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (step n hn)
  by_cases h : 1/2 < v N
  · right
    have ht : ∀ᶠ n in atTop, 1/2 < v n := eventually_atTop.2
      ⟨N,fun n hn => (same n hn).mp h⟩
    refine ⟨?_,ht⟩
    have lo : Tendsto (fun n => 1 - 2 * margin n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub (margin_zero.const_mul 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    · filter_upwards [ht,eventually_ge_atTop N] with n h1 hn
      have b := hv (n+1)
      have h2 := (margin_bounds n).2
      by_contra h3
      exact hN n hn ⟨by linarith,by linarith⟩
    · exact Eventually.of_forall fun n => (hv n).2
  · left
    have ht : ∀ᶠ n in atTop, ¬1/2 < v n := eventually_atTop.2
      ⟨N,fun n hn h' => h ((same n hn).mpr h')⟩
    refine ⟨?_,fun hy => ?_⟩
    · have hi : Tendsto (fun n => 2 * margin n) atTop (𝓝 0) := by
        simpa using margin_zero.const_mul 2
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
      · exact Eventually.of_forall fun n => (hv n).1
      · filter_upwards [ht,eventually_ge_atTop N] with n h1 hn
        have b := hv (n+1)
        have h2 := (margin_bounds n).2
        by_contra h3
        exact hN n hn ⟨by linarith,by linarith⟩
    · obtain ⟨n,h1,h2⟩ := (ht.and hy).exists
      exact h1 h2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def chosen (f : ℕ → Ω → ℝ) := {x | ∀ᶠ n in atTop, 1/2 < f n x}

lemma chosen_meas {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n)) :
    MeasurableSet (chosen f) := by
  have h : chosen f = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {x | 1/2 < f n x} := by
    ext
    simp only [chosen,mem_ofPred_eq,mem_iUnion,mem_iInter,eventually_atTop]
  rw [h]
  exact .iUnion fun _ => .iInter fun n => .iInter fun _ =>
    measurableSet_lt measurable_const (hf n)

def middle (g : Ω → ℝ) (ε : ℝ) := {x | ε ≤ g x ∧ g x ≤ 1 - ε}

lemma ae_limit {f : ℕ → Ω → ℝ} (h : ∀ n x, 0 ≤ f n x ∧ f n x ≤ 1)
    (small : ∀ n, μ (middle (mid (f n) (f (n+1))) (margin n)) ≤
        ((2:ℝ≥0∞)⁻¹)^n) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop
        (𝓝 ((chosen f).indicator (fun _ => (1 : ℝ)) x)) := by
  have fin : (∑' n, μ (middle (mid (f n) (f (n+1))) (margin n))) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum small) ?_)
    rw [ENNReal.tsum_geometric_two]
    exact ENNReal.ofNat_lt_top
  filter_upwards [ae_eventually_notMem fin] with x hx
  rcases stable_tail (fun n => f n x) (fun n => h n x) hx with ⟨ht,hn⟩|⟨ht,hy⟩
  · rw [indicator_of_notMem (show x ∉ chosen f from hn)]
    exact ht
  · rw [indicator_of_mem (show x ∈ chosen f from hy)]
    exact ht


def UniformGain (μ : Measure Ω) (K : Set (Ω → ℝ)) (F : (Ω → ℝ) → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∀ δ : ℝ≥0∞, 0 < δ →
    ∃ b : ℝ, 0 < b ∧ ∀ g ∈ K, δ < μ (middle g ε) →
      ∃ k ∈ K, F g + b ≤ F k

/-- From feasible near maximizers to a sequence with summable middle bands. -/
lemma choose_sequence (K : Set (Ω → ℝ)) (F : (Ω → ℝ) → ℝ)
    (ex : K.Nonempty) (ub : BddAbove (F '' K))
    (conv : ∀ g ∈ K, ∀ h ∈ K, mid g h ∈ K)
    (aff : ∀ g ∈ K, ∀ h ∈ K, F (mid g h) = (F g + F h)/2)
    (gain : UniformGain μ K F) :
    ∃ f : ℕ → Ω → ℝ, (∀ n, f n ∈ K) ∧ ∀ n,
      μ (middle (mid (f n) (f (n+1))) (margin n)) ≤ ((2:ℝ≥0∞)⁻¹)^n := by
  have small (n : ℕ) := gain (margin n) (margin_bounds n).1
    ((margin_bounds n).2.trans (by norm_num)) (((2:ℝ≥0∞)⁻¹)^n) (by rw [← ENNReal.inv_pow]; exact ENNReal.inv_pos.mpr (by finiteness))
  choose b bp gain' using small
  let M := sSup (F '' K)
  have approx (n : ℕ) : ∃ g ∈ K, M - min (b n) (b (n-1)) < F g := by
    have lo : M - min (b n) (b (n-1)) < M := sub_lt_self _ (lt_min (bp n) (bp _))
    obtain ⟨_,⟨g,hg,rfl⟩,lt⟩ := exists_lt_of_lt_csSup (ex.image F) lo
    exact ⟨g,hg,lt⟩
  choose f hf lim using approx
  refine ⟨f,hf,?_⟩
  intro n
  by_contra! h
  obtain ⟨k,hk,imp⟩ := gain' n _ (conv _ (hf n) _ (hf (n+1))) h
  rw [aff _ (hf n) _ (hf (n+1))] at imp
  have maxk : F k ≤ M := le_csSup ub ⟨k,hk,rfl⟩
  have left := lim n
  have right := lim (n+1)
  rw [Nat.add_sub_cancel] at right
  linarith [min_le_left (b n) (b (n-1)),min_le_right (b (n+1)) (b n)]

/-- Constraints are tested against integrable functions, without an invariance assumption. -/
def Feasible (μ : Measure Ω) (G : Set (Ω → Ω)) (B : Set Ω) (T : Set (Ω → ℝ))
    (h : Ω → ℝ) : Set (Ω → ℝ) :=
  {g | Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x ∉ B, g x = 0) ∧
    (∀ σ ∈ G, ∀ x, g (σ x) = g x) ∧
    ∀ φ ∈ T, ∫ x, g x * φ x ∂μ = ∫ x, h x * φ x ∂μ}

lemma norm01 {a : ℝ} (h : 0 ≤ a ∧ a ≤ 1) : ‖a‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

lemma int01 {g φ : Ω → ℝ} (mg : Measurable g) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hφ : Integrable φ μ) : Integrable (fun x => g x * φ x) μ :=
  hφ.bdd_mul mg.aestronglyMeasurable (ae_of_all _ (fun x => norm01 (hg x)))

lemma int_mid {g h φ : Ω → ℝ}
    (hg : Integrable (fun x => g x * φ x) μ) (hh : Integrable (fun x => h x * φ x) μ) :
    ∫ x, mid g h x * φ x ∂μ =
      ((∫ x, g x * φ x ∂μ) + (∫ x, h x * φ x ∂μ))/2 := by
  simp only [mid,div_mul_eq_mul_div,add_mul]
  rw [integral_div,integral_add hg hh]

variable {G : Set (Ω → Ω)} {B : Set Ω} {T : Set (Ω → ℝ)} {h : Ω → ℝ}

lemma feasible_mid (hi : ∀ φ ∈ T, Integrable φ μ)
    (g : Ω → ℝ) (hg : g ∈ Feasible μ G B T h)
    (k : Ω → ℝ) (hk : k ∈ Feasible μ G B T h) :
    mid g k ∈ Feasible μ G B T h := by
  obtain ⟨mg,bg,og,sg,tg⟩ := hg
  obtain ⟨mk,bk,ok,sk,tk⟩ := hk
  refine ⟨(mg.add mk).div_const _,?_,?_,?_,?_⟩
  · intro x
    unfold mid
    constructor <;> linarith [bg x,bk x]
  · intro x hx
    simp [mid,og x hx,ok x hx]
  · intro σ hσ x
    simp only [mid,sg σ hσ,sk σ hσ]
  · intro φ hp
    rw [int_mid (int01 mg bg (hi _ hp)) (int01 mk bk (hi _ hp)),tg φ hp,tk φ hp]
    ring

lemma pure_limit (f : ℕ → Ω → ℝ) (hf : ∀ n, f n ∈ Feasible μ G B T h)
    (hi : ∀ φ ∈ T, Integrable φ μ)
    (small : ∀ n, μ (middle (mid (f n) (f (n+1))) (margin n)) ≤
        ((2:ℝ≥0∞)⁻¹)^n) :
    chosen f ⊆ B ∧ MeasurableSet (chosen f) ∧
      (∀ σ ∈ G, ∀ x, σ x ∈ chosen f ↔ x ∈ chosen f) ∧
      ∀ φ ∈ T, ∫ x, (chosen f).indicator (fun _ => (1:ℝ)) x * φ x ∂μ =
                      ∫ x, h x * φ x ∂μ := by
  refine ⟨?_,chosen_meas (fun n => (hf n).1),?_,?_⟩
  · intro x hx
    by_contra hx'
    obtain ⟨n,hn⟩ := (show ∀ᶠ n in atTop, 1/2 < f n x from hx).exists
    rw [(hf n).2.2.1 x hx'] at hn
    linarith
  · intro σ hσ x
    simp only [chosen,mem_ofPred_eq,fun n => (hf n).2.2.2.1 σ hσ x]
  · intro φ hφ
    have lim := ae_limit (fun n => (hf n).2.1) small
    have cv : Tendsto (fun n => ∫ x, f n x * φ x ∂μ) atTop
        (𝓝 (∫ x, (chosen f).indicator (fun _ => (1:ℝ)) x * φ x ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖)
        (fun n => (int01 (hf n).1 (hf n).2.1 (hi _ hφ)).aestronglyMeasurable)
        (hi _ hφ).norm
      · intro n
        filter_upwards with x
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm01 ((hf n).2.1 x))
      · filter_upwards [lim] with x hx
        exact hx.mul_const (φ x)
    have eq : (fun n => ∫ x, f n x * φ x ∂μ) = fun _ => ∫ x, h x * φ x ∂μ :=
      funext fun n => (hf n).2.2.2.2 φ hφ
    rw [eq] at cv
    exact tendsto_nhds_unique cv tendsto_const_nhds

/-- The local perturbation property used in the manuscript. -/
def LocalGain (μ : Measure Ω) (G : Set (Ω → Ω)) (T : Set (Ω → ℝ)) (cost : Ω → ℝ) :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ b : ℝ, 0 < b ∧
  ∀ E : Set Ω, MeasurableSet E → (∀ σ ∈ G, ∀ x, σ x ∈ E ↔ x ∈ E) → δ < μ E →
  ∃ u : Ω → ℝ, Measurable u ∧ (∀ x, ‖u x‖ ≤ 1) ∧ (∀ x ∉ E, u x = 0) ∧
    (∀ σ ∈ G, ∀ x, u (σ x) = u x) ∧
    (∀ φ ∈ T, ∫ x, u x * φ x ∂μ = 0) ∧ b ≤ ∫ x, u x * cost x ∂μ

def score (μ : Measure Ω) (cost : Ω → ℝ) (g : Ω → ℝ) :=
  ∫ x, g x * cost x ∂μ

lemma shifted_integral {g u φ : Ω → ℝ} (mg : Measurable g) (bg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (mu : Measurable u) (bu : ∀ x, ‖u x‖ ≤ 1) (hp : Integrable φ μ) (ε : ℝ) :
    ∫ x, (g x + ε * u x) * φ x ∂μ =
      (∫ x, g x * φ x ∂μ) + ε * ∫ x, u x * φ x ∂μ := by
  have iu : Integrable (fun x => u x * φ x) μ :=
    hp.bdd_mul mu.aestronglyMeasurable (ae_of_all _ bu)
  simp only [add_mul,mul_assoc]
  rw [integral_add (int01 mg bg hp) (iu.const_mul ε), integral_const_mul]

lemma gain_of_local {cost : Ω → ℝ} (hc : Integrable cost μ)
    (hi : ∀ φ ∈ T, Integrable φ μ) (gain : LocalGain μ G T cost) :
    UniformGain μ (Feasible μ G B T h) (score μ cost) := by
  intro ε he _ δ hd
  obtain ⟨b,hb,imp⟩ := gain δ hd
  refine ⟨ε*b,mul_pos he hb,?_⟩
  intro g hg large
  obtain ⟨mg,bg,og,sg,tg⟩ := hg
  have me : MeasurableSet (middle g ε) :=
    (measurableSet_le measurable_const mg).inter (measurableSet_le mg measurable_const)
  have se : ∀ σ ∈ G, ∀ x, σ x ∈ middle g ε ↔ x ∈ middle g ε := by
    intro σ hσ x
    simp only [middle,mem_ofPred_eq,sg σ hσ]
  obtain ⟨u,mu,bu,ou,su,tu,hu⟩ := imp _ me se large
  refine ⟨fun x => g x + ε * u x, ⟨mg.add (measurable_const.mul mu),?_,?_,?_,?_⟩,?_⟩
  · intro x
    by_cases hx : x ∈ middle g ε
    · obtain ⟨l,r⟩ := hx
      obtain ⟨u1,u2⟩ := abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (bu x))
      constructor <;> nlinarith
    · simpa [ou x hx] using bg x
  · intro x hx
    have out : x ∉ middle g ε := fun hm => (not_le.mpr he) ((og x hx) ▸ hm.1)
    simp [og x hx,ou x out]
  · intro σ hσ x
    simp only [sg σ hσ,su σ hσ]
  · intro φ hφ
    rw [shifted_integral mg bg mu bu (hi φ hφ),tg φ hφ,tu φ hφ,mul_zero,add_zero]
  · unfold score
    rw [shifted_integral mg bg mu bu hc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hu he.le) _

/-- Measurable everywhere-invariant purification preserving all tested integrals. -/
theorem cut_of_local_gain {cost : Ω → ℝ} (hc : Integrable cost μ)
    (hi : ∀ φ ∈ T, Integrable φ μ) (hh : h ∈ Feasible μ G B T h)
    (gain : LocalGain μ G T cost) :
    ∃ D ⊆ B, MeasurableSet D ∧ (∀ σ ∈ G, ∀ x, σ x ∈ D ↔ x ∈ D) ∧
      ∀ φ ∈ T, ∫ x, D.indicator (fun _ => (1:ℝ)) x * φ x ∂μ =
                      ∫ x, h x * φ x ∂μ := by
  have ub : BddAbove (score μ cost '' Feasible μ G B T h) := by
    refine ⟨∫ x, ‖cost x‖ ∂μ, ?_⟩
    rintro _ ⟨g,hg,rfl⟩
    apply integral_mono (int01 hg.1 hg.2.1 hc) hc.norm
    intro x
    calc
      _ ≤ ‖g x * cost x‖ := le_abs_self _
      _ ≤ ‖cost x‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm01 (hg.2.1 x))
  have aff : ∀ g ∈ Feasible μ G B T h, ∀ k ∈ Feasible μ G B T h,
      score μ cost (mid g k) = (score μ cost g + score μ cost k)/2 :=
    fun _ hg _ hk => int_mid (int01 hg.1 hg.2.1 hc) (int01 hk.1 hk.2.1 hc)
  obtain ⟨f,hf,small⟩ := choose_sequence _ _ ⟨h,hh⟩ ub (feasible_mid hi) aff
    (gain_of_local hc hi gain)
  exact ⟨chosen f,pure_limit f hf hi small⟩

end Purify
end EquivariantThinning
