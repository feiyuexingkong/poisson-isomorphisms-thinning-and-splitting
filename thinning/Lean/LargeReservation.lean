module

public import LedgerRealization
public import OscillationRadii

@[expose] public section

/-!
# Larger outputs and same-circle doublets for arbitrary growth of the number of circles
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

open Large CircleRows
open scoped Topology

theorem large (hm : 2 ≤ m) (h : 48 ≤ m) (p : 0 < a) (l : a ≤ 1/16)
    (u : 0 ≤ b) (q : b ≤ U a) :
    (equal hm).DeliversRows a b Large.high Large.usable := by
  have w : Large.Window (Fintype.card (Fin m)) a b := ⟨by simpa using h,p,l,u,q⟩
  obtain ⟨_,r⟩ := high_ledger (I := Fin m) w
  exact (equal hm).realize_ledger (orders hm) (weights_eq hm) w.card p u r

theorem large_eventually {N : ℕ → ℕ} {A : ℕ → ℝ} (hm : Tendsto N atTop atTop)
    (ha : Tendsto A atTop (𝓝[>] 0)) :
    ∀ᶠ n in atTop, ∃ h : 2 ≤ N n, ∀ b ∈ Icc 0 (U (A n)),
      (equal h).DeliversRows (A n) b Large.high Large.usable := by
  filter_upwards [hm.eventually (eventually_ge_atTop 48),
      ha.eventually (right_small (by norm_num : (0:ℝ) < 1/16))] with i h u
  exact ⟨by omega,fun _ v => large _ h u.1 u.2.le v.1 v.2⟩

end Tori.Circles
end EquivariantThinning
