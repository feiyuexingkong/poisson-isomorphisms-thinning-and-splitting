module

public import PalmFlow
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

/-- Divergence from stationarity alone. A finite terminal distance would
strictly decrease after the next step, yet have the same distribution. -/
lemma escapes {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X → X} (hF : MeasurePreserving F μ μ)
    (u : X → ℕ → ℝ) (hu : ∀ n, Measurable (fun x => u x n))
    (h : ∀ᵐ x ∂μ, ∃ d : ℝ, 0 < d ∧ ∀ n, 0 ≤ u (F x) n ∧ u (F x) n + d = u x (n+1)) :
    ∀ᵐ x ∂μ, ∀ r, ∃ n, r < u x n := by
  let v (x : X) := ⨆ n, ENNReal.ofReal (u x n)
  let g (x : X) := (1 + v x)⁻¹
  have mv : Measurable v := Measurable.iSup fun n => (hu n).ennreal_ofReal
  have mg : Measurable g := (measurable_const.add mv).inv
  have loft : ∀ᵐ x ∂μ, ∃ d, d ≠ 0 ∧ v (F x) + d ≤ v x := by
    filter_upwards [h] with x hx
    obtain ⟨d,hd,hn⟩ := hx
    refine ⟨ENNReal.ofReal d,(ENNReal.ofReal_pos.mpr hd).ne',?_⟩
    rw [show v (F x) = ⨆ n, ENNReal.ofReal (u (F x) n) from rfl,
      ENNReal.iSup_add]
    refine iSup_le fun n => ?_
    rw [← ENNReal.ofReal_add (hn n).1 hd.le,(hn n).2]
    exact le_iSup (fun i => ENNReal.ofReal (u x i)) (n+1)
  have le : g ≤ᵐ[μ] (g ∘ F) := by
    filter_upwards [loft] with x hx
    obtain ⟨d,_,hd⟩ := hx
    exact ENNReal.inv_le_inv.mpr (add_le_add_right (le_trans le_self_add hd) _)
  have fin : (∫⁻ x, g x ∂μ) ≠ ∞ := by
    have hi : (∫⁻ x, g x ∂μ) ≤ ∫⁻ _x, (1:ℝ≥0∞) ∂μ :=
      lintegral_mono fun _ => ENNReal.inv_le_one.mpr le_self_add
    exact (hi.trans_lt (by simp)).ne
  have eq := ae_eq_of_ae_le_of_lintegral_le le fin (mg.comp hF.measurable).aemeasurable
    (hF.lintegral_comp mg).le
  filter_upwards [loft,eq] with x hx he
  intro r
  by_contra! hbound
  have hv : v x < ∞ := lt_of_le_of_lt (iSup_le fun n => ENNReal.ofReal_le_ofReal (hbound n))
    ENNReal.ofReal_lt_top
  obtain ⟨d,hd,hd'⟩ := hx
  have ht : v (F x) ≠ ∞ := ((le_trans le_self_add hd').trans_lt hv).ne
  have hlt : g x < g (F x) := ENNReal.inv_lt_inv.mpr
    (ENNReal.add_lt_add_left ENNReal.one_ne_top ((ENNReal.lt_add_right ht hd).trans_le hd'))
  exact hlt.ne he

variable {A : Type*} [MeasurableSpace A] {len : A → ℝ} {μ : Measure (Series A)}

def Invariant (μ : Measure (Series A)) := ∀ n, MeasurePreserving (roll n) μ μ

theorem good_ae [IsProbabilityMeasure μ] (hl : Measurable len)
    (hμ : Invariant μ) (hp : ∀ᵐ x ∂μ, 0 < roof len x) : ∀ᵐ x ∂μ, Good len x := by
  have g : ∀ᵐ x ∂μ, ∀ i, 0 < len (x i) := by
    rw [ae_all_iff]
    intro i
    simpa [roof,roll] using (hμ i).quasiMeasurePreserving.ae hp
  have mono : ∀ᵐ x ∂μ, StrictMono (pos len x) := by
    filter_upwards [g] with x hx
    exact strictMono_int_of_lt_succ fun i => by rw [pos_succ]; exact lt_add_of_pos_right _ (hx i)
  have fwd := escapes (hμ 1) (fun x n => pos len x (n:ℤ)) (fun n => pos_meas hl n)
  have bwd := escapes (hμ (-1)) (fun x n => -pos len x (-(n:ℤ)))
    (fun n => (pos_meas hl (-(n:ℤ))).neg)
  have f : ∀ᵐ x ∂μ, ∀ r, ∃ n : ℕ, r < pos len x n := by
    apply fwd
    filter_upwards [g, (hμ 1).quasiMeasurePreserving.ae mono] with x hx hy
    refine ⟨roof len x,hx 0,fun n => ⟨?_,?_⟩⟩
    · simpa using hy.monotone (show (0:ℤ) ≤ n by omega)
    · rw [pos_roll,pos_one,sub_add_cancel,Nat.cast_add,Nat.cast_one,add_comm]
  have b : ∀ᵐ x ∂μ, ∀ r, ∃ n : ℕ, r < -pos len x (-(n:ℤ)) := by
    apply bwd
    filter_upwards [g, (hμ (-1)).quasiMeasurePreserving.ae mono] with x hx hy
    refine ⟨len (x (-1)),hx (-1),fun n => ⟨?_,?_⟩⟩
    · exact neg_nonneg.mpr (by simpa using hy.monotone (show -(n:ℤ) ≤ 0 by omega))
    · have he : pos len x (-1) = -len (x (-1)) := by simpa using pos_pred len x 0
      rw [pos_roll,he,show (-1:ℤ) + -(n:ℤ) = -((n+1:ℕ):ℤ) by omega]
      abel
  filter_upwards [g,f,b] with x hx hf hb
  refine ⟨hx,fun r => ?_,fun r => ?_⟩
  · obtain ⟨n,hn⟩ := hf r
    exact ⟨n,hn⟩
  · obtain ⟨n,hn⟩ := hb (-r)
    exact ⟨-(n:ℤ), neg_lt_neg_iff.mp hn⟩

end Line
end RenewalSymmetry.Palm
