module

public import DirectionBands

@[expose] public section

/-!
# Fixed positive targets and fixed positive target ratios
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

def atTarget (m : ℕ) (hm : 2 ≤ m) (b : ℝ) :=
  {x ∈ Ioc b (1 / (m:ℝ)) | Feasible (equal hm).law (equal hm).G (pois x) (pois b)}

def atRatio (m : ℕ) (hm : 2 ≤ m) (r : ℝ) :=
  {x ∈ Ioc 0 (1 / (m:ℝ)) | Feasible (equal hm).law (equal hm).G (pois x) (pois (r*x))}

theorem target_blocks (hm : 2 ≤ m) (hb : 0 < b) (t : b < upper m (cap m) 0) :
    Blocks m (atTarget m hm b) := by
  let f := fun _ : ℝ => b
  have d : Direction m f := ⟨hm,continuous_const,fun _ _ => hb,monotone_const,
    fun _ _ h l => div_le_div_of_nonneg_left hb.le h l,t⟩
  have e : atTarget m hm b = sectionAt hm f := by
    ext x
    change (x ∈ Ioc b (cap m) ∧ _) ↔ (x ∈ Ioc 0 (cap m) ∧ b ∈ Ico 0 x ∧ _)
    exact ⟨fun h => ⟨⟨hb.trans h.1.1,h.1.2⟩,⟨hb.le,h.1.1⟩,h.2⟩,
      fun h => ⟨⟨h.2.1.2,h.1.2⟩,h.2.2⟩⟩
  rw [e]
  exact direction_bands d

theorem ratio_blocks (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r)
    (t : r < upper m (cap m) 0 / cap m) : Blocks m (atRatio m hm r) := by
  let f := fun x => r*x
  have d : Direction m f := by
    refine ⟨hm,by unfold f; fun_prop,fun _ h => mul_pos hr h,
      fun _ _ h => mul_le_mul_of_nonneg_left h hr.le,?_,(lt_div_iff₀ (cap_pos hm)).mp t⟩
    intro x y hx h
    rw [show f y = r*y from rfl,show f x = r*x from rfl,
      mul_div_cancel_right₀ _ (hx.trans_le h).ne',mul_div_cancel_right₀ _ hx.ne']
  have u : r < 1 := (mul_lt_mul_iff_left₀ (cap_pos hm)).mp
    (show r * cap m < 1 * cap m by rw [one_mul]; exact d.target_small)
  have e : atRatio m hm r = sectionAt hm f := by
    ext x
    change (x ∈ Ioc 0 (cap m) ∧ _) ↔ (x ∈ Ioc 0 (cap m) ∧ f x ∈ Ico 0 x ∧ _)
    exact and_congr_right fun h => ⟨fun y =>
      ⟨⟨(d.pos _ h.1).le,mul_lt_of_lt_one_left h.1 u⟩,y⟩,And.right⟩
  rw [e]
  exact direction_bands d

/-- Corollary 10.1 with the direction sets specified in the original
source-intensity variable. -/
theorem directions (hm : 2 ≤ m) :
    (∀ b ∈ Ioo 0 (upper m (1 / m) 0), Blocks m (atTarget m hm b)) ∧
    (∀ r ∈ Ioo 0 (upper m (1 / m) 0 / (1 / m)), Blocks m (atRatio m hm r)) :=
  ⟨fun _ h => target_blocks hm h.1 h.2,fun _ h => ratio_blocks hm h.1 h.2⟩

end Tori.Circles
end EquivariantThinning
