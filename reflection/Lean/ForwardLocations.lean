module

public import ForwardSequence
public import PoissonBase
public import PalmObserve

@[expose] public section

/-! # Relating the generating functional to the observed point set -/

open MeasureTheory Function Set Filter
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Forward

open Hazard Palm Palm.Line


open Poisson Palm.Packet
def weight (g : ℝ → ℝ) (c : Cloud ℝ) : ℝ := ∏ y ∈ c.pts, g y

lemma weight_meas {g : ℝ → ℝ} (mg : Measurable g) : Measurable (weight g) := by
  apply measurable_on_classes
  intro n
  have e : weight g ∘ (Subtype.val : Class ℝ n → Cloud ℝ) =
      fun u => ∏ i : Fin n, g (enum u i) := by
    funext u
    change weight g u.val = _
    rw [← enum_sample u,weight,sample,ite_eq_left (enum_inj u)]
    exact Finset.prod_image (enum_inj u).injOn
  rw [e]
  exact Finset.measurable_prod _ fun i _ =>
    mg.comp ((measurable_pi_apply i).comp measurable_enum)

lemma locations (p : State ℝ) (n : ℕ) :
    arrival (seqRight p) n = point id p ((n:ℤ)+1) := by
  induction n with
  | zero =>
    rw [arrival,Finset.sum_range_one,point,Nat.cast_zero,pos_succ,pos_zero,zero_add]
    rfl
  | succ n ih =>
    unfold arrival at *
    rw [Finset.sum_range_succ,ih,point,point,Nat.cast_succ,pos_succ id p.1 ((n:ℤ)+1)]
    simp only [seqRight,id]
    ring

lemma positive_iff {p : State ℝ} (hp : Valid id p) (i : ℤ) :
    0 < point id p i ↔ 0 < i := by
  have m := point_strict (p := p) hp.1
  have j : point id p 0 ≤ 0 := by simpa [point] using hp.2.1
  have k : 0 < point id p (0+1) := by
    rw [point,pos_succ,pos_zero,zero_add]
    exact sub_pos.mpr hp.2.2
  exact ⟨fun h => lt_of_not_ge fun l => (not_lt_of_ge ((m.monotone l).trans j)) h,
    fun h => lt_of_lt_of_le k (m.monotone (by omega))⟩

theorem weight_eq {p : State ℝ} (hp : Valid id p) {T : ℝ} {g : ℝ → ℝ}
    (hg : ∀ t, g t ∈ Icc 0 1) (tail : ∀ t, T < t → g t = 1)
    (c : Cloud ℝ) (mc : ∀ t, t ∈ c.pts ↔ t ∈ (Config.observe p).pts ∧ t ∈ Ioc 0 T) :
    weight g c = pg g (seqRight p) := by
  classical
  obtain ⟨k,hk⟩ := hp.1.2.1 (T+p.2)
  have hkt : T < point id p k := lt_sub_iff_add_lt.mpr hk
  have m := point_strict (p := p) hp.1
  apply tendsto_nhds_unique _ (product_limit hg _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k.toNat] with n hn
  let P (i : ℕ) := arrival (seqRight p) i ≤ T
  have same : product g (seqRight p) n =
      ∏ i ∈ (Finset.range n).filter P, g (arrival (seqRight p) i) := by
    rw [product,Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ => by
      split
      · rfl
      · rename_i h
        exact tail _ (lt_of_not_ge h)
  change weight g c = product g (seqRight p) n
  rw [same,weight]
  symm
  apply Finset.prod_bij (fun i _ => arrival (seqRight p) i)
  · intro i hi
    rw [mc]
    have a := (Finset.mem_filter.mp hi).2
    refine ⟨(Config.mem_observe hp.1).mpr ⟨_,(locations p i).symm⟩,?_,a⟩
    rw [locations]
    exact (positive_iff hp _).mpr (by omega)
  · intro i _ j _ h
    rw [locations,locations] at h
    have := m.injective h
    omega
  · intro t ht
    obtain ⟨a,b,d⟩ := (mc t).mp ht
    obtain ⟨j,rfl⟩ := (Config.mem_observe hp.1).mp a
    have j0 := (positive_iff hp j).mp b
    have jk : j < k := lt_of_not_ge fun e => (not_lt_of_ge d) (hkt.trans_le (m.monotone e))
    let i := (j-1).toNat
    have ee : arrival (seqRight p) i = point id p j := by
      rw [locations,show (i:ℤ)+1 = j by unfold i;omega]
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold i;omega),
      show arrival (seqRight p) i ≤ T by rw [ee];exact d⟩,ee⟩
  · intro i _
    rfl

end RenewalSymmetry.Forward
