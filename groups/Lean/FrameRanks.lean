module

public import Owners

@[expose] public section

/-!
# Ranks computed in a selected frame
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


def slot (_ : Layout F r) (X : Config E) (q : E) (A : Config E) (z : E) :=
  position S.o (carry (chart (F := F) X q).symm A) ((chart (F := F) X q).symm z)

lemma slot_inj (X : Config E) (q : E) (A : Config E) : InjOn (p.slot X q A) A.pts := by
  intro z hz y hy e
  apply (chart (F := F) X q).symm.injective
  exact position_inj _ _ ((carry_mem _ _ _).mpr hz) ((carry_mem _ _ _).mpr hy) e

lemma slot_meas {T : Type*} [MeasurableSpace T]
    {f g : T → Config E} {u v : T → E} (mf : Measurable f) (mu : Measurable u)
    (mg : Measurable g) (mv : Measurable v) :
    Measurable (fun t => p.slot (f t) (u t) (g t) (v t)) := by
  have : Nonempty E := ⟨S.o⟩
  exact (position_meas S.o).comp
    ((carry_meas (reverse_meas F (mf.comp measurable_fst) (mu.comp measurable_fst)
      measurable_snd) mg).prodMk (reverse_meas F mf mu mv))

omit [BorelSpace E] [ProperSpace E] in
lemma chart_inv_move {g : E ≃ᵢ E} (a : g ∈ S.moves) (h : p.selected X q) (z : E) :
    (chart (F := F) (carry g X) (g q)).symm (g z) =
    (chart (F := F) X q).symm z := by
  apply (chart (F := F) (carry g X) (g q)).injective
  rw [IsometryEquiv.apply_symm_apply,p.chart_move a h.1.1,IsometryEquiv.apply_symm_apply]

lemma slot_move {g : E ≃ᵢ E} (a : g ∈ S.moves) (h : p.selected X q)
    (A : Config E) (z : E) :
    p.slot (carry g X) (g q) (carry g A) (g z) = p.slot X q A z := by
  have e : carry (chart (F := F) (carry g X) (g q)).symm (carry g A) =
      carry (chart (F := F) X q).symm A := by
    apply Config.ext
    change _ '' (g '' A.pts) = _
    rw [image_image]
    exact Set.image_congr (fun z _ => p.chart_inv_move a h z)
  rw [slot,slot,p.chart_inv_move a h,e]

lemma slot_agree (h : p.selected X q) (e : Agree q p.R X Y)
    (m : Agree q (dist z q) A B) : p.slot X q A z = p.slot Y q B z := by
  unfold slot position Config.count
  rw [← p.chart_agree e]
  congr 1
  ext w
  obtain ⟨t,rfl⟩ := (chart (F := F) X q).symm.surjective w
  rw [mem_inter_iff,mem_inter_iff,carry_mem,carry_mem]
  apply and_congr_left
  intro ht
  apply m
  have he (y : E) : dist ((chart (F := F) X q).symm y) S.o = dist y q := by
    rw [← (chart (F := F) X q).isometry.dist_eq,IsometryEquiv.apply_symm_apply,
      p.chart_origin h]
  have k : dist ((chart (F := F) X q).symm t) S.o ≤
      dist ((chart (F := F) X q).symm z) S.o :=
    ht.elim (fun a => a.le) (fun a => a.1.le)
  rwa [he,he] at k

lemma sites_agree {s : ℝ} (e : Agree q (s+p.span) X Y) : Agree q s (p.sites X) (p.sites Y) := by
  intro z hz
  exact p.stationary.local_test (e.within (by linarith))

omit [BorelSpace E] [ProperSpace E] in
lemma outside_agree (e : Agree z (p.span+p.b) X Y) :
    z ∈ p.openArea X ↔ z ∈ p.openArea Y := by
  suffices ∀ x y, Agree z (p.span+p.b) x y → z ∈ p.openArea y → z ∈ p.openArea x from
    ⟨this _ _ e.symm,this _ _ e⟩
  intro x y a b u hu hz
  have d := p.guard_dist hu.1.1 ((p.hole_sub _ _) hz)
  have eq : Agree u p.span x y := a.within (by linarith [dist_comm z u])
  apply b u (p.selected_of eq hu)
  unfold hole center at *
  rwa [← p.chart_agree (p.small_range eq)]

omit [BorelSpace E] [ProperSpace E] in
lemma exterior_agree {s : ℝ} (e : Agree q (s+p.span+p.b) X Y) :
    Agree q s (p.exterior X) (p.exterior Y) :=
  fun _ hz => and_congr (e _ (by linarith [p.span_pos,p.b_pos]))
    (p.outside_agree (e.within (by linarith)))

end Layout
end Homogeneous
