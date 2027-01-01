module

public import VolumePack

@[expose] public section

/-!
# Polynomial volume comparison on homogeneous geodesic spaces
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
/-- Every pair admits an exact intermediate point at every distance. -/
def Geodesic (E : Type*) [MetricSpace E] :=
  ∀ x y : E, ∀ d : ℝ, 0 ≤ d → d ≤ dist x y →
    ∃ z : E, dist x z = d ∧ dist z y = dist x y - d

namespace Scene
variable (S : Scene η)
  [BorelSpace E] [ProperSpace E] [IsFiniteMeasureOnCompacts η] [η.IsOpenPosMeasure]
  (geo : Geodesic E)
include geo


lemma expand {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    S.vol (s+t) ≤ (S.vol (s+1) / S.vol 1) * S.vol (t+2) := by
  obtain ⟨T,sep,sub,cov,_⟩ := S.net zero_lt_one s
  have h : closedBall S.o (s+t) ⊆ cover (t+2) T := by
    intro x hx
    have hy : ∃ z ∈ closedBall S.o s, dist x z ≤ t := by
      rcases le_total (dist x S.o) s with u|u
      · exact ⟨x,mem_closedBall.mpr u,by rwa [dist_self]⟩
      rw [dist_comm] at u
      obtain ⟨z,hz,d⟩ := geo S.o x s hs u
      exact ⟨z,mem_closedBall.mpr (by rw [dist_comm,hz]),by
        linarith [dist_comm x z,dist_comm x S.o,mem_closedBall.mp hx]⟩
    obtain ⟨z,hz,d⟩ := hy
    obtain ⟨y,e,k⟩ := mem_iUnion₂.mp (cov hz)
    exact mem_iUnion₂.mpr ⟨y,e,mem_closedBall.mpr
      ((dist_triangle x z y).trans (by linarith [mem_closedBall.mp k]))⟩
  have fin : IsBounded (cover (t+2) T) :=
    (isBounded_biUnion_finset _).mpr fun _ _ => isBounded_closedBall
  refine (measureReal_mono h fin.measure_lt_top.ne).trans ((S.cover_upper _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (S.vol_pos zero_lt_one)).mpr
    (S.pack_bound sep sub)) (S.vol_nonneg _)

theorem raise {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    S.vol ((n:ℝ)*s+1) / S.vol 1 ≤ (S.vol (s+3) / S.vol 1)^n := by
  have a := S.vol_pos zero_lt_one
  induction n with
  | zero => simp [a.ne']
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_assoc,pow_succ]
    refine (div_le_div_of_nonneg_right (S.expand geo
      (show 0 ≤ (n:ℝ)*s by positivity) (show 0 ≤ s+1 by positivity)) a.le).trans ?_
    rw [show s+1+2=s+3 by ring,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right ih (div_nonneg (S.vol_nonneg _) a.le)

theorem net_bound {s : ℝ} (hs : 36 ≤ s) {T : Finset E}
    (sep : pack 1 T) (sub : (T : Set E) ⊆ closedBall S.o (20*s)) :
    (T.card:ℝ) ≤ (S.vol (s/6) / S.vol 1)^240 := by
  have a := S.vol_pos zero_lt_one
  have e := S.raise geo (show 0 ≤ s/6-3 by linarith) 240
  rw [sub_add_cancel] at e
  refine (le_div_iff₀ a).mpr (S.pack_bound sep sub) |>.trans
    ((div_le_div_of_nonneg_right (S.vol_mono ?_) a.le).trans e)
  norm_num
  linarith

end Scene
end Homogeneous
