module

public import CubeCost

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace EquivariantThinning
namespace Purify

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {G : Set (Ω → Ω)} {T : Set (Ω → ℝ)} {cost : Ω → ℝ}

/-- Multiplying tests by a common weight. -/
def weigh (w : Ω → ℝ) (T : Set (Ω → ℝ)) : Set (Ω → ℝ) :=
  (fun φ x => w x * φ x) '' T

variable [IsProbabilityMeasure μ]

/-- A positive invariant weight can be arbitrarily close to zero.
Restrict a proposed region to where it stays uniformly positive,
then divide the perturbation by the weight on that region. -/
theorem LocalGain.weighted (gain : LocalGain μ G T cost)
    {w : Ω → ℝ} (mw : Measurable w) (bw : ∀ x, 0 < w x ∧ w x ≤ 1)
    (sw : ∀ σ ∈ G, ∀ x, w (σ x) = w x) :
    LocalGain μ G (weigh w T) (fun x => w x * cost x) := by
  intro δ hd
  by_cases top : δ = ⊤
  · refine ⟨1,one_pos,?_⟩
    intro E _ _ h
    exact False.elim (not_lt_of_ge le_top (top ▸ h))
  have pos := ENNReal.toReal_pos hd.ne' top
  have ph : 0 < δ.toReal / 2 := by positivity
  obtain ⟨a,ha,sm⟩ := Boxes.small_ball (ν := μ) mw
    (ae_of_all _ fun x => (bw x).1.ne') _ ph
  obtain ⟨b,hb,run⟩ := gain _ (ENNReal.ofReal_pos.mpr ph)
  refine ⟨a*b,mul_pos ha hb,?_⟩
  intro E me se mass
  let B := {x | w x ^ 2 ≤ a}
  have mb : MeasurableSet B := measurableSet_le (mw.pow_const _) measurable_const
  have cover : E ⊆ (E \ B) ∪ B := by
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  have lb := (measureReal_mono (μ := μ) cover).trans (measureReal_union_le _ _)
  have st : ∀ σ ∈ G, ∀ x, σ x ∈ E \ B ↔ x ∈ E \ B := by
    intro σ hσ x
    simp only [Set.mem_sdiff, B, mem_ofPred_eq, se σ hσ, sw σ hσ]
  have sm' : μ.real B < δ.toReal / 2 := sm
  have ml : δ.toReal < μ.real E := (ENNReal.toReal_lt_toReal top (measure_ne_top _ _)).mpr mass
  have large : ENNReal.ofReal (δ.toReal / 2) < μ (E \ B) := by
    apply (ENNReal.ofReal_lt_iff_lt_toReal ph.le (measure_ne_top _ _)).mpr
    change δ.toReal / 2 < μ.real (E \ B)
    linarith
  obtain ⟨u,mu,bu,off,su,tu,hu⟩ := run _ (me.diff mb) st large
  let v := fun x => (a * u x) / w x
  have law (φ : Ω → ℝ) :
      (∫ x, v x * (w x * φ x) ∂μ) = a * ∫ x, u x * φ x ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [v]
    rw [← mul_assoc,div_mul_cancel₀ _ (bw x).1.ne',mul_assoc]
  refine ⟨v,(measurable_const.mul mu).div mw,?_,?_,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ E \ B
    · have h : a < w x ^ 2 := lt_of_not_ge hx.2
      have hw := bw x
      simp only [v,norm_div,norm_mul,Real.norm_eq_abs a,Real.norm_eq_abs (w x),
        abs_of_pos ha,abs_of_pos hw.1]
      apply (div_le_one hw.1).mpr
      exact (mul_le_of_le_one_right ha.le (bu x)).trans (by nlinarith)
    · simp [v,off x hx]
  · intro x hx
    simp [v,off x (fun h => hx h.1)]
  · intro σ hσ x
    simp only [v,su σ hσ,sw σ hσ]
  · rintro _ ⟨φ,hφ,rfl⟩
    rw [law,tu φ hφ,mul_zero]
  · rw [law]
    exact mul_le_mul_of_nonneg_left hu ha.le

/-- Each measurable label weight is nonnegative and exactly invariant. -/
structure Label (G : Set (Ω → Ω)) (g : Ω → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  stable : ∀ σ ∈ G, ∀ x, g (σ x) = g x

/-- All the required integrals of a weight. -/
def Same (μ : Measure Ω) (T : Set (Ω → ℝ)) (u g : Ω → ℝ) : Prop :=
  ∀ φ ∈ T, ∫ x, u x * φ x ∂μ = ∫ x, g x * φ x ∂μ

/-- Split the joint weight of two labels so that no point has both.
A label that was absent remains absent, even on null sets. -/
theorem separate_pair (gain : LocalGain μ G T cost) (hc : Integrable cost μ)
    (hi : ∀ φ ∈ T, Integrable φ μ) {g h : Ω → ℝ}
    (hg : Label G g) (hh : Label G h) (bd : ∀ x, g x + h x ≤ 1) :
    ∃ u v, Label G u ∧ Label G v ∧ (∀ x, u x + v x = g x + h x) ∧
      Same μ T u g ∧ Same μ T v h ∧ (∀ x, g x = 0 → u x = 0) ∧
      (∀ x, h x = 0 → v x = 0) ∧ (∀ x, u x = 0 ∨ v x = 0) := by
  classical
  let B := {x | 0 < g x} ∩ {x | 0 < h x}
  have mb : MeasurableSet B := (measurableSet_lt measurable_const hg.meas).inter
    (measurableSet_lt measurable_const hh.meas)
  have sb : ∀ σ ∈ G, ∀ x, σ x ∈ B ↔ x ∈ B := by
    intro σ hσ x
    simp only [B, mem_inter_iff, mem_ofPred_eq, hg.stable σ hσ, hh.stable σ hσ]
  let w := B.piecewise (fun x => g x + h x) (fun _ => (1:ℝ))
  have mw : Measurable w := (hg.meas.add hh.meas).piecewise mb measurable_const
  have bw (x : Ω) : 0 < w x ∧ w x ≤ 1 := by
    by_cases hx : x ∈ B
    · rw [show w x = g x + h x by simp [w,hx]]
      exact ⟨add_pos hx.1 hx.2,bd x⟩
    · simp [w,hx]
  have sw (σ : Ω → Ω) (hσ : σ ∈ G) (x : Ω) : w (σ x) = w x := by
    simp only [w, Set.piecewise, sb σ hσ, hg.stable σ hσ, hh.stable σ hσ]
  have bw' (x : Ω) : 0 ≤ w x ∧ w x ≤ 1 := ⟨(bw x).1.le,(bw x).2⟩
  let k := fun x => B.indicator g x / w x
  have mk : Measurable k := (hg.meas.indicator mb).div mw
  have bk (x : Ω) : 0 ≤ k x ∧ k x ≤ 1 := by
    by_cases hx : x ∈ B
    · have a : 0 < h x := hx.2
      have b : 0 < g x := hx.1
      simp only [k, indicator_of_mem hx, w, Set.piecewise, ite_eq_left hx]
      exact ⟨by positivity,(div_le_one (add_pos b a)).mpr (by linarith)⟩
    · simp [k,hx]
  have sk (σ : Ω → Ω) (hσ : σ ∈ G) (x : Ω) : k (σ x) = k x := by
    by_cases hx : x ∈ B
    · simp [k,sw σ hσ,(sb σ hσ x).mpr hx,hg.stable σ hσ,hx]
    · simp [k,hx,mt (sb σ hσ x).mp hx]
  have ti : ∀ φ ∈ weigh w T, Integrable φ μ := by
    rintro _ ⟨φ,hφ,rfl⟩
    exact int01 mw bw' (hi φ hφ)
  have feasible : k ∈ Feasible μ G B (weigh w T) k :=
    ⟨mk,bk,fun x hx => by simp [k,hx],sk,fun _ _ => rfl⟩
  obtain ⟨D,sub,md,sd,law⟩ := cut_of_local_gain (int01 mw bw' hc) ti
    feasible (gain.weighted mw bw sw)
  let u := fun x => D.indicator w x + Bᶜ.indicator g x
  let v := fun x => g x + h x - u x
  have mu : Measurable u := (mw.indicator md).add (hg.meas.indicator mb.compl)
  have su (σ : Ω → Ω) (hσ : σ ∈ G) (x : Ω) : u (σ x) = u x := by
    simp only [u,indicator,mem_compl_iff,sd σ hσ,sb σ hσ,sw σ hσ,hg.stable σ hσ]
  have ways (x : Ω) :
      (u x = g x ∧ v x = h x ∧ (g x = 0 ∨ h x = 0)) ∨
      (0 < g x ∧ 0 < h x ∧ ((u x = g x + h x ∧ v x = 0) ∨
        (u x = 0 ∧ v x = g x + h x))) := by
    by_cases hx : x ∈ B
    · right
      refine ⟨hx.1,hx.2,?_⟩
      by_cases dx : x ∈ D
      · left
        simp [u,v,w,Set.piecewise,hx,dx]
      · right
        simp [u,v,hx,dx]
    · left
      have dx : x ∉ D := fun h => hx (sub h)
      refine ⟨by simp [u,hx,dx],by simp [v,u,hx,dx],?_⟩
      by_cases gx : g x = 0
      · exact Or.inl gx
      · right
        exact le_antisymm (le_of_not_gt fun hy =>
          hx ⟨lt_of_le_of_ne (hg.nonneg x) (Ne.symm gx),hy⟩) (hh.nonneg x)
  have bu (x : Ω) : 0 ≤ u x ∧ u x ≤ 1 := by
    rcases ways x with ⟨a,-,-⟩ | ⟨-,-,⟨a,-⟩ | ⟨a,-⟩⟩
    · rw [a]
      exact ⟨hg.nonneg x, by linarith [bd x,hh.nonneg x]⟩
    · rw [a]
      exact ⟨add_nonneg (hg.nonneg x) (hh.nonneg x),bd x⟩
    · simp [a]
  have sum (x : Ω) : u x + v x = g x + h x := by unfold v; ring
  have nn (x : Ω) : 0 ≤ v x := by
    rcases ways x with ⟨-,a,-⟩ | ⟨-,-,⟨-,a⟩ | ⟨-,a⟩⟩
    · rw [a]; exact hh.nonneg x
    · rw [a]
    · rw [a]; exact add_nonneg (hg.nonneg x) (hh.nonneg x)
  have bv (x : Ω) : 0 ≤ v x ∧ v x ≤ 1 :=
    ⟨nn x,by linarith [sum x, (bu x).1, bd x]⟩
  have bg (x : Ω) : 0 ≤ g x ∧ g x ≤ 1 :=
    ⟨hg.nonneg x,by linarith [hh.nonneg x,bd x]⟩
  have bh (x : Ω) : 0 ≤ h x ∧ h x ≤ 1 :=
    ⟨hh.nonneg x,by linarith [hg.nonneg x,bd x]⟩
  have mv : Measurable v := (hg.meas.add hh.meas).sub mu
  have L : Same μ T u g := by
    intro φ hφ
    have cut := law _ ⟨φ,hφ,rfl⟩
    have eq : (∫ x, D.indicator w x * φ x ∂μ) = ∫ x, B.indicator g x * φ x ∂μ := by
      calc
        _ = ∫ x, D.indicator (fun _ => (1:ℝ)) x * (w x * φ x) ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          by_cases hx : x ∈ D <;> simp [hx]
        _ = _ := cut
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with x
          dsimp [k]
          rw [← mul_assoc,div_mul_cancel₀ _ (bw x).1.ne']
    have ind (A : Set Ω) (ha : MeasurableSet A) (f : Ω → ℝ) (mf : Measurable f)
        (bf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
        Integrable (fun x => A.indicator f x * φ x) μ := by
      apply int01 (mf.indicator ha) _ (hi φ hφ)
      intro x
      by_cases hx : x ∈ A
      · simpa [hx] using bf x
      · simp [hx]
    have off := ind _ mb.compl _ hg.meas bg
    simp only [u,add_mul]
    rw [integral_add (ind D md _ mw bw') off, eq,
      ← integral_add (ind _ mb _ hg.meas bg) off]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ B <;> simp [hx]
  refine ⟨u,v,⟨mu,fun x => (bu x).1,su⟩,⟨mv,nn,?_⟩,sum,L,?_,?_,?_,?_⟩
  · intro σ hσ x
    simp only [v,hg.stable σ hσ,hh.stable σ hσ,su σ hσ]
  · intro φ hφ
    apply add_left_cancel (a := ∫ x, u x * φ x ∂μ)
    have p := int01 mu bu (hi φ hφ)
    have q := int01 mv bv (hi φ hφ)
    have r := int01 hg.meas bg (hi φ hφ)
    have s := int01 hh.meas bh (hi φ hφ)
    rw [← integral_add p q,L φ hφ,← integral_add r s]
    apply integral_congr_ae
    filter_upwards with x
    rw [← add_mul,← add_mul,sum]
  · intro x hx
    rcases ways x with ⟨hu,-,-⟩ | ⟨hp,-,-⟩
    · exact hu.trans hx
    · exact (hp.ne' hx).elim
  · intro x hx
    rcases ways x with ⟨-,hv,-⟩ | ⟨-,hp,-⟩
    · exact hv.trans hx
    · exact (hp.ne' hx).elim
  · intro x
    rcases ways x with ⟨hu,hv,zo⟩ | ⟨-,-,⟨-,h0⟩ | ⟨h0,-⟩⟩
    · rwa [hu,hv]
    · exact Or.inr h0
    · exact Or.inl h0

end Purify
end EquivariantThinning
