module

public import CompleteLedger
public import LargeReservation

@[expose] public section

/-!
# The inner inclusion for every admissible scale block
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

lemma scale_range (m : ℕ) (ha : 0 < a) :
    Icc 0 (scale m a (U a)) ⊆ scale m a '' Icc 0 (U a) := by
  have t : ContinuousOn (scale m a) (Icc 0 (U a)) := by
    have p : Continuous fun z : ℝ => pois z 1 := by simp only [pois_one]; fun_prop
    exact (p.div_const _).continuousOn
  have e : scale m a 0 = 0 := by simp [scale]
  simpa only [e] using intermediate_value_Icc (U_nonneg ha.le) t

theorem feasible_block (hm : 2 ≤ m) (w : Large.Window m a b) (e : 2*k < m)
    (v : scale m a b ∈ Icc (k:ℝ) (k + innerWidth m a)) :
    b ∈ feasible hm a := by
  have x : Large.Window (Fintype.card (Fin m)) a b := by simpa only [Fintype.card_fin] using w
  obtain ⟨_,l⟩ := complete_ledger (I := Fin m) x
    (by simpa only [Fintype.card_fin] using e) (by simpa only [Fintype.card_fin] using v)
  obtain ⟨T,s,_,r⟩ := (equal hm).realize_ledger (orders hm) (weights_eq hm) x.card w.pos w.lo l
  refine ⟨⟨w.lo,w.hi.trans_lt (U_lt_self w.pos)⟩,T,s,
    (equal hm).law_from_nonempty w.pos.le w.lo s.meas (fun B z no => ?_)⟩
  have q : {C ∈ B | Large.live (Family.counts ((equal hm).parts C))} = B := by
    ext C
    refine and_iff_left_of_imp fun c => ?_
    rw [Large.live,(equal hm).card_parts]
    exact Nat.pos_of_ne_zero fun h => no ((card_zero.mp h) ▸ c)
  rw [r B z no,q]

theorem inner (hm : 2 ≤ m) (h : 48 ≤ m) (p : 0 < a) (l : a ≤ 1/16) (e : k ≤ (m-1)/2) :
    Icc (k:ℝ) (k + innerWidth m a) ∩ Icc 0 (scale m a (U a)) ⊆
      scale m a '' feasible hm a := by
  intro s q
  obtain ⟨b,w,rfl⟩ := scale_range m p q.2
  exact ⟨b,feasible_block hm ⟨h,p,l,w.1,w.2⟩ (by omega : 2*k < m) q.1,rfl⟩

theorem inner_eventually {N : ℕ → ℕ} {A : ℕ → ℝ} (hm : Tendsto N atTop atTop)
    (ha : Tendsto A atTop (𝓝[>] 0)) :
    ∀ᶠ n in atTop, ∃ h : 2 ≤ N n, ∀ k ≤ (N n-1)/2,
      Icc (k:ℝ) (k + innerWidth (N n) (A n)) ∩ Icc 0 (scale (N n) (A n) (U (A n))) ⊆
        scale (N n) (A n) '' feasible h (A n) := by
  filter_upwards [hm.eventually (eventually_ge_atTop 48),
      ha.eventually (right_small (by norm_num : (0:ℝ) < 1/16))] with i h u
  exact ⟨by omega,fun _ v => inner _ h u.1 u.2.le v⟩

end Tori.Circles
end EquivariantThinning
