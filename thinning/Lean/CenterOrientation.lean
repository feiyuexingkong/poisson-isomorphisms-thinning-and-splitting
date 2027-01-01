module

public import TorusPhase
public import OrderPairs

@[expose] public section

/-!
# The all-torus component admits a cyclically invariant order
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]

namespace Density
variable (D : Density)

lemma gap_invariant : ∀ g ∈ D.group p, ∀ x y, gap (g x,g y) = gap (x,y) := by
  rintro _ ⟨h,_,⟨z,rfl⟩,rfl⟩ x y
  exact (gap_rot h (translate z x) (translate z y)).trans (gap_trans z x y)

lemma gap_diffuse {x : X p} (hx : label x = none) (t : ℝ) :
    ∀ᵐ y ∂(D.model p).comp none, gap (x,y) ≠ t := by
  have h := (measurePreserving_sub_right haar (phase x)).comp (phase_preserves p)
  have e : ∀ᵐ y ∂(D.model p).comp none, turn (phase y - phase x) ≠ t :=
    h.quasiMeasurePreserving.ae (turn_diffuse t)
  filter_upwards [e,(D.model p).support none] with y u hy
  rwa [gap,ite_eq_left (show label x = none ∧ label y = none from ⟨hx,hy⟩)]

lemma inverse_gap {x y : X p} (hx : label x = none) (hy : label y = none) :
    gap (x,y) = turn (-(gap (y,x) : UnitAddCircle)) := by
  simp only [gap,hx,hy,and_self,ite_true,turn_back,neg_sub]

theorem center_statistic (p : ℕ) [Fact p.Prime] :
    PairStatistic ((D.model p).comp none) (D.group p) := by
  refine ⟨fun q => min (gap q) (gap q.swap),gap_meas.min (gap_meas.comp measurable_swap),?_,
    fun x y => min_comm _ _,fun g hg x y =>
      congrArg₂ min (D.gap_invariant g hg x y) (D.gap_invariant g hg y x)⟩
  filter_upwards [(D.model p).support none] with x hx
  intro t
  filter_upwards [(D.model p).support none,D.gap_diffuse hx t,
    D.gap_diffuse hx (turn (-(t : UnitAddCircle)))] with y hy s r
  intro e
  change min (gap (x,y)) (gap (y,x)) = t at e
  rcases min_choice (gap (x,y)) (gap (y,x)) with q|q
  · exact s (q.symm.trans e)
  apply r
  rw [← q.symm.trans e]
  exact inverse_gap hx hy

theorem center_tau (p : ℕ) [Fact p.Prime] :
    tau ((D.model p).comp none) (D.group p) = 0 := by
  let μ := (D.model p).comp none
  let H := {q : X p × X p | gap q < gap q.swap}
  have a : Admissible (D.group p) H := by
    refine ⟨measurableSet_lt gap_meas (gap_meas.comp measurable_swap),?_,?_⟩
    · intro g hg x y
      simp only [H,mem_ofPred_eq,Prod.swap_prod_mk,D.gap_invariant g hg]
    exact fun x y e f => lt_asymm (show gap (x,y) < gap (y,x) from e) f
  have e : covered H =ᵐ[μ.prod μ] univ := by
    have j : ∀ᵐ q ∂μ.prod μ, q ∈ covered H := by
      apply (Measure.ae_prod_iff_ae_ae (covered_meas a.1)).mpr
      filter_upwards [(D.model p).support none] with x hx
      filter_upwards [(D.model p).support none,D.gap_diffuse hx 1,D.gap_diffuse hx (1/2)] with y hy u v
      have k : gap (x,y) ≠ gap (y,x) := by
        intro k
        have w : gap (x,y) = turn (phase y - phase x) := ite_eq_left ⟨hx,hy⟩
        have l := inverse_gap (p := p) (x := y) (y := x) hy hx
        rw [w,turn_back] at l
        rw [w,l] at k
        exact (Coordinates.turn_tie _ k).elim (fun r => u (w.trans r)) (fun r => v (w.trans r))
      exact lt_or_gt_of_ne k
    filter_upwards [j] with x hx
    exact iff_of_true hx (mem_univ _)
  have b := covered_bound μ a
  rw [measureReal_congr e,probReal_univ] at b
  exact le_antisymm (by change tau μ _ ≤ 0; linarith only [b]) (tau_unit _ _).1

end Density

end EquivariantThinning.Tori.Late.Cycle
