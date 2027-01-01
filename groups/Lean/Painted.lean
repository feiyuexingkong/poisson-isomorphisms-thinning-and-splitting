module

public import OutputLaw

@[expose] public section

/-!
# Marked thinnings and their covariance
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}

variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

abbrev MarkedMap (E : Type*) [MetricSpace E] := Config E → Config (E × ℝ)

def present (Y : MarkedMap E) (X : Config E) (z : E) := ∃ m, (z,m) ∈ (Y X).pts

def agrees (Y : MarkedMap E) (x : E) (s : ℝ) (X Z : Config E) :=
  ∀ z, dist z x ≤ s → ∀ m, ((z,m) ∈ (Y X).pts ↔ (z,m) ∈ (Y Z).pts)

structure Painted (S : Scene η) (Y : MarkedMap E) : Prop where
  meas : Measurable Y
  sub : ∀ X z m, (z,m) ∈ (Y X).pts → z ∈ X.pts
  single : ∀ X z m n, (z,m) ∈ (Y X).pts → (z,n) ∈ (Y X).pts → m = n
  equiv : ∀ g ∈ S.moves, ∀ X z m, (g z,m) ∈ (Y (carry g X)).pts ↔ (z,m) ∈ (Y X).pts

def Parts (Y Z : MarkedMap E) :=
  ∀ X z, (z ∈ X.pts ↔ present Y X z ∨ present Z X z) ∧
    (present Y X z → ¬ present Z X z)

namespace Layout
variable (p : Layout F r) {X Z : Config E} {q z : E}
  [BorelSpace E] [ProperSpace E]
open PoissonGroups.Labels (Draw)
variable {I : Type*} {w : I → ℝ} {v : ℝ≥0} (d : Draw w v) (i : I)
    (u : Source E) {f : Cloud E → Cloud E}

lemma coin_move {g : E ≃ᵢ E} (a : g ∈ S.moves) (X : Config E) (z : E) :
    p.coin u (carry g X) (g z) = p.coin u X z := by rw [coin,coin,p.supply_move u a]

lemma emits_move {g : E ≃ᵢ E} (a : g ∈ S.moves) (m : ℝ) :
    p.emits d i u f (carry g X) (g z) m ↔ p.emits d i u f X z m := by
  unfold emits
  rw [p.exterior_move a,carry_mem,p.coin_move u a]
  apply or_congr_right
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨y,rfl⟩ := g.surjective q
    rw [p.selected_move a] at hq
    rw [p.chart_inv_move a hq,p.piece_move u f a hq] at h
    exact ⟨y,hq,h⟩
  rintro ⟨q,hq,h⟩
  exact ⟨_,p.selected_forward a hq,by rwa [p.chart_inv_move a hq,p.piece_move u f a hq]⟩

lemma painted (sub : ∀ c, f c ⊆ c) (mf : Measurable f) :
    Painted S (p.output d i u sub) :=
  ⟨p.output_meas d i u sub mf,fun _ _ _ => p.emit_sub d i u sub,
    fun _ _ _ _ => p.emit_unique d i u sub,fun _ a _ _ => p.emits_move d i u a⟩

lemma present_inside (sub : ∀ c, f c ⊆ c) (h : p.selected X q) (hz : z ∈ p.hole X q) :
    present (p.output d i u sub) X z ↔
      (chart (F := F) X q).symm z ∈ (f (p.box X q)).pts := by
  rw [← p.erase_piece u f X q z]
  exact exists_congr (p.emit_inside d i u sub h hz)

lemma present_outside (sub : ∀ c, f c ⊆ c) (h : z ∈ p.openArea X) :
    present (p.output d i u sub) X z ↔ z ∈ X.pts ∧ d.label (p.coin u X z) = i := by
  change (∃ m, p.emits d i u f X z m) ↔ _
  simp [p.emit_outside d i u sub h]

theorem parts {g : Cloud E → Cloud E} (hf : ∀ c, f c ⊆ c) (hg : ∀ c, g c ⊆ c)
    (k : ∀ c, PoissonGroups.Allocated c (f c) (g c))
    {w : Bool → ℝ} (d : Draw w v) :
    Parts (p.output d true u hf) (p.output d false u hg) := by
  intro X z
  by_cases h : z ∈ p.openArea X
  · rw [p.present_outside d true u hf h,p.present_outside d false u hg h]
    cases d.label (p.coin u X z) <;> simp
  unfold openArea at h
  simp only [mem_ofPred_eq,not_forall,not_not] at h
  obtain ⟨q,hq,hz⟩ := h
  rw [p.present_inside d true u hf hq hz,p.present_inside d false u hg hq hz]
  have e := k (p.box X q) ((chart (F := F) X q).symm z)
  rwa [p.read_at,and_iff_left hz] at e

end Layout
end Homogeneous
