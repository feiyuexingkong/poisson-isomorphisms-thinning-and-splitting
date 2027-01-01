module

public import PoissonHit
public import ReadPoints
public import SingletonLower

@[expose] public section

/-!
# Label-by-label singleton bounds and integrality of mixed pair decisions
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Flow TV

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

open IIDCloud Pair Necessity Counts Bands
variable {F} {a b : ℝ} {T : Cloud S → Cloud S}
variable [StandardBorelSpace S]

lemma singleton_sum (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : Thinning F.G T)
    (law : (process F.law (pois a)).map T = process F.law (pois b)) (i : I) :
    HasSum (fun n => pois a n * pointProb F.law n (T ⁻¹' onPoints {x | F.label x = i}))
      (pois b 1 * F.w i) := by
  have h := sum_preimage (pois_law ha) ht.meas (points_meas (F.fibre i)) law
  rw [process_support F.law (pois_law hb) (points_meas (F.fibre i))
    (n := 1) (fun _ h => h.1),pointProb_one F.law (points_meas (F.fibre i)),
    single_preimage,F.fibre_mass] at h
  exact h

lemma singleton_slots (ha : 0 < a) (u : a ≤ 1) (hb : 0 ≤ b) (l : b < a)
    (ht : Thinning F.G T) (law : (process F.law (pois a)).map T = process F.law (pois b))
    (i : I) :
    let d := pois a 2 * mass F.law (limitPair T) (F.observed {some i})
    d ≤ pois b 1 * F.w i ∧ pois b 1 * F.w i ≤ d + hit a (F.w i) := by
  rw [F.read_mass]
  let A := {x | F.label x = i}
  let g := fun n => pois a n * pointProb F.law n (T ⁻¹' onPoints A)
  have hp := pois_law ha.le
  have hq := pois_law hb
  have p : HasSum g (pois b 1 * F.w i) := singleton_sum ha.le hb ht law i
  have k := (hasSum_nat_add_iff' 3).mpr p
  have z : pointProb F.law 0 (T ⁻¹' onPoints A) = 0 :=
    point_empty _ (by rw [mem_preimage,ht.empty]; exact points_empty)
  have y : pointProb F.law 1 (T ⁻¹' onPoints A) = 0 := by
    apply point_zero
    filter_upwards [excess_drop hp hq ht law (low_single ha u l)] with x hx
    exact fun e => hx.ne e.1
  have d : ∑ n ∈ Finset.range 3, g n = g 2 := by
    change before g 3 = _
    simp only [before_succ,before_zero,g,z,y,mul_zero,zero_add]
  rw [d] at k
  have v : F.w i ≤ 1 := by rw [← F.fibre_mass i]; exact measureReal_le_one
  have f (n : ℕ) : g n ≤ pois a n * (1 - (1 - F.w i)^n) := by
    have e := outside_high_bound F.law ht (F.fibre i).compl n
    rw [compl_compl,measureReal_compl (F.fibre i),F.fibre_mass,
      show F.law.real univ = 1 by simp [Measure.real]] at e
    exact mul_le_mul_of_nonneg_left e (hp.nonneg _)
  have m := hasSum_le (fun n => f (n+3)) k (hit_sum ha.le v)
  have t : g 2 ≤ pois b 1 * F.w i := d ▸ before_bound
    (fun n => mul_nonneg (hp.nonneg _) measureReal_nonneg) p 3
  exact ⟨t,by change _ ≤ g 2 + _; linarith only [m]⟩

theorem slots (ha : 0 < a) (u : a ≤ 1) (hb : 0 ≤ b) (l : b < a)
    (f : Feasible F.law F.G (pois a) (pois b)) :
    ∃ r, F.Rates r ∧
      (∀ i, pois a 2 * F.amount r i ≤ pois b 1 * F.w i ∧
        pois b 1 * F.w i ≤ pois a 2 * F.amount r i + hit a (F.w i)) ∧
      pois a 0 + pois a 1 + pois a 2 * (1 - ∑ i, F.amount r i) ≤ pois b 0 := by
  obtain ⟨T,t,e⟩ := f
  obtain ⟨r,p,z,w⟩ := observed_rates (limit_ok t)
  refine ⟨r,p,fun i => ?_,?_⟩
  · rw [z]
    exact singleton_slots ha u hb l t e i
  · rw [← w]
    exact read_empty_bound (pois_law ha.le) (pois_law hb) t e (low_single ha u l)
      (low_excess ha u hb l _ (by decide))

end Family
end Tori
end EquivariantThinning
