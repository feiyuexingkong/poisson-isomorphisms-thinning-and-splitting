module

public import PriceExact
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The higher-count policy and the price parameters
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν]
variable {p q : Counts.Seq} {G : Set (S ≃ᵐ S)}

def postLaw (ν : Measure S) (z : LabelRule S 1) (r : LabelRule S 2) : ℕ → Target S
  | 0 => mass ν z
  | 1 => mass ν z
  | 2 => mass ν r
  | k+3 => pointProb ν (k+3)

omit [IsProbabilityMeasure ν] in
lemma postPolicy (ν : Measure S) {z : LabelRule S 1} {r : LabelRule S 2}
    (hz : Row G z) (hr : Prefix G r) : Policy ν G (postLaw ν z r) := by
  refine ⟨rfl,?_,?_⟩
  · intro k hk
    rcases k with _|(_|(_|k)) <;> first | omega | rfl
  · intro n hn i
    rcases i with ⟨_|(_|(_|k)),hi⟩
    · exact ⟨⟨1,by omega⟩,z,Prefix.ofRow hz,fun _ _ => rfl⟩
    · exact ⟨⟨1,by omega⟩,z,Prefix.ofRow hz,fun _ _ => rfl⟩
    · exact ⟨⟨2,by omega⟩,r,hr,fun _ _ => rfl⟩
    · exact ⟨⟨k+3,hi⟩,_,Prefix.ofRow Row.keep,fun _ _ => rfl⟩

omit [StandardBorelSpace S] in
lemma alternative_deviation (ν : Measure S) [IsProbabilityMeasure ν]
    (p q : Counts.Seq) (B : Set (Cloud S)) :
    deviation ν p q (postLaw ν (fun _ => ∅) sample) sample (fun _ => ∅) B =
      (p 1 - q 1) * (pointProb ν 1 B - pointProb ν 0 B) := by
  change p 0 * (pointProb ν 0 B - mass ν (fun _ : Fin 1 → S => ∅) B) +
    p 1 * (pointProb ν 1 B - mass ν (fun _ : Fin 1 → S => ∅) B) +
    p 2 * (mass ν (fun _ : Fin 2 → S => ∅) B - mass ν (fun _ : Fin 1 → S => ∅) B) +
    q 0 * (mass ν (fun _ : Fin 1 → S => ∅) B - pointProb ν 0 B) +
    q 1 * (mass ν (fun _ : Fin 1 → S => ∅) B - pointProb ν 1 B) +
    q 2 * (pointProb ν 2 B - pointProb ν 2 B) = _
  rw [show mass ν (fun _ : Fin 1 → S => ∅) B = pointProb ν 0 B from
      (pointProb_zero ν B).symm,
    show mass ν (fun _ : Fin 2 → S => ∅) B = pointProb ν 0 B from
      (pointProb_zero ν B).symm]
  ring

theorem alternative [NullSingletonClass ν] (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G) (hp : Law p) (hq : Law q) (hc : Criterion p q 0)
    (he : q 2 < p 2) (h1 : q 1 < p 1) :
    ∃ T, Thinning G T ∧ Constant ν T ∧ loss ν p q T ≤ p 1 - q 1 := by
  have pol : Policy ν G (postLaw ν (fun _ => ∅) sample) :=
    postPolicy ν Row.erase (Prefix.ofRow Row.keep)
  obtain ⟨T,ht,one,h⟩ := realize_policy hG hd hp hq hc he pol Row.keep Row.erase
  refine ⟨T,ht,constant_keep ν ?_,loss_le hp hq ht ?_⟩
  · intro x
    rw [one,Pair.one_sample]
  · intro B m
    rw [h B m,alternative_deviation]
    have a : pointProb ν 1 B ≤ 1 := measureReal_le_one
    have b : 0 ≤ pointProb ν 0 B := measureReal_nonneg
    exact mul_le_of_le_one_right (sub_nonneg.mpr h1.le) (by linarith)

structure Parameters (p q : Counts.Seq) (t b γ : ℝ) : Prop where
  b_unit : 0 ≤ b ∧ b ≤ 1
  g_unit : 0 ≤ γ ∧ γ ≤ 1
  empty : p 0 + excess p q 1 + p 2 * (t - b * t) - q 0 = 0
  tilt : p 2 * γ - q 2 * b = 0
  value : basePrice p q t = (p 2 - q 2) * (b * t)

theorem parameters {t : ℝ} (hq : Law q) (hc : Criterion p q 0)
    (he : q 2 < p 2) (hd : 0 < delta p q t) :
    ∃ b γ, Parameters p q t b γ := by
  have p2 : 0 < p 2 := (hq.nonneg 2).trans_lt he
  have lim : delta p q t ≤ p 2 * t := by
    have e := hc.empty
    rw [zero_mul,add_zero] at e
    unfold delta
    linarith
  have tp : 0 < t := pos_of_mul_pos_right (hd.trans_le lim) p2.le
  let b := delta p q t / p 2 / t
  let γ := q 2 / p 2 * b
  have b0 : 0 ≤ b := div_nonneg (div_nonneg hd.le p2.le) tp.le
  have b1 : b ≤ 1 := by
    rw [show b = delta p q t / p 2 / t from rfl,div_le_iff₀ tp,one_mul,div_le_iff₀ p2,
      mul_comm t]
    exact lim
  have g0 : 0 ≤ γ := mul_nonneg (div_nonneg (hq.nonneg 2) p2.le) b0
  have g1 : γ ≤ 1 :=
    (mul_le_of_le_one_left b0 ((div_le_one p2).mpr he.le)).trans b1
  have eq : b * t = delta p q t / p 2 := div_mul_cancel₀ _ tp.ne'
  refine ⟨b,γ,⟨b0,b1⟩,⟨g0,g1⟩,?_,?_,?_⟩
  · rw [mul_sub,eq,mul_div_cancel₀ _ p2.ne',delta]
    ring
  · rw [show γ = q 2 / p 2 * b from rfl,← mul_assoc,mul_div_cancel₀ _ p2.ne',sub_self]
  · rw [eq,basePrice,max_eq_left hd.le,← div_self p2.ne',← sub_div]
    ring

lemma cancellation {t b γ : ℝ} (par : Parameters p q t b γ)
    {P₀ P₁ Z X J : ℝ}
    (h1 : p 1 * (Z-P₁) = excess p q 1 * (P₀-P₁)) :
    p 0 * (P₀ - P₁) + p 1 * (Z - P₁) +
    p 2 * (J + ((1-t+γ*t) * P₁ - γ * X) + (t-b*t) * P₀ - P₁) +
    q 0 * (P₁ - P₀) + q 1 * (P₁ - P₁) + q 2 * (b * X - J) =
      (p 2 - q 2) * (J - b * t * P₁) := by
  linear_combination h1 + (P₀-P₁) * par.empty + (t*P₁-X) * par.tilt

end TV
end EquivariantThinning
