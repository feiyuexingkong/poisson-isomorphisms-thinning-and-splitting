module

public import PalmAnchorMeas

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm

namespace Config

variable {r : ℕ → Config → ℕ} {n R : ℕ} {x y : Config}

def seen (m : ℕ) (x : Config) : Prop := ∃ w ∈ x.pts, |w| ≤ (m:ℝ)

/-- Test a proposed input radius using a witness point in a smaller ball.
No nearest neighbor of the target window lies beyond 2*n+m. -/
def covers (r : ℕ → Config → ℕ) (n R : ℕ) (x : Config) : Prop :=
  ∃ m : ℕ, seen m x ∧ 2*n+m ≤ R ∧
    ∀ z ∈ x.pts, |z| ≤ ((2*n+m:ℕ):ℝ) → r (n+(2*n+m)) (move z x) + (2*n+m) ≤ R

lemma covers_meas (mr : ∀ k, Measurable (r k)) (n R : ℕ) :
    MeasurableSet {x | covers r n R x} := by
  unfold covers
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro m
  let b := 2*n+m
  have ms : MeasurableSet {x | seen m x} := exists_meas (x := id)
    (P := fun _ w => |w| ≤ (m:ℝ)) measurable_id
    fun _ mw => measurableSet_le (continuous_abs.measurable.comp mw) measurable_const
  have mb : MeasurableSet {x : Config | b ≤ R} := by by_cases h : b ≤ R <;> simp [h]
  have bad : MeasurableSet {x : Config | ∃ z ∈ x.pts,
      |z| ≤ (b:ℝ) ∧ R < r (n+b) (move z x) + b} :=
    exists_meas (x := id) (P := fun x z => |z| ≤ (b:ℝ) ∧ R < r (n+b) (move z x) + b)
      measurable_id fun _ mz =>
      (measurableSet_le (continuous_abs.measurable.comp mz) measurable_const).inter
        (measurableSet_lt measurable_const
          (((mr _).comp (move_joint.comp (mz.prodMk measurable_id))).add measurable_const))
  have eq : {x : Config | ∀ z ∈ x.pts, |z| ≤ (b:ℝ) → r (n+b) (move z x) + b ≤ R} =
      {x : Config | ∃ z ∈ x.pts, |z| ≤ (b:ℝ) ∧ R < r (n+b) (move z x) + b}ᶜ := by
    ext x
    simp
  have h := bad.compl
  rw [← eq] at h
  exact ms.inter (mb.inter h)

lemma covers_exists (r : ℕ → Config → ℕ) (n : ℕ) (hx : x.pts.Nonempty) :
    ∃ R, covers r n R x := by
  obtain ⟨w,hw⟩ := hx
  let m := ringNo w
  let b := 2*n+m
  obtain ⟨R,hR⟩ := ((x.finite b).image (fun z => r (n+b) (move z x) + b)).bddAbove
  refine ⟨max b R,m,⟨w,hw,Nat.le_ceil _⟩,le_max_left _ _,fun z hz hb => ?_⟩
  exact (hR ⟨z,⟨hz,abs_le.mp hb⟩,rfl⟩).trans (le_max_right _ _)

lemma same.move (h : same R x y) {n b : ℕ} (hr : n + b ≤ R) {z : ℝ}
    (hz : |z| ≤ (b:ℝ)) : same n (Config.move z x) (Config.move z y) := by
  intro t ht
  apply h (t+z)
  have hr' : (n:ℝ) + b ≤ R := by exact_mod_cast hr
  exact abs_le.mp ((abs_add_le t z).trans ((add_le_add (abs_le.mpr ht) hz).trans hr'))

lemma same.mirror (h : same R x y) : same R (Config.mirror x) (Config.mirror y) :=
  fun t ht => h (-t) (abs_le.mp (by rw [abs_neg];exact abs_le.mpr ht))

lemma same.near_one (h : same R x y) {m : ℕ} {t z w : ℝ} (hr : 2*n+m ≤ R)
    (hw : w ∈ x.pts) (hm : |w| ≤ m) (ht : |t| ≤ n) (hz : near x t z) :
    near y t z := by
  have hb : ((2*n+m:ℕ):ℝ) ≤ R := Nat.cast_le.mpr hr
  refine ⟨(h _ (abs_le.mp ((near_bound hz hw hm ht).trans hb))).mp hz.1,fun v hv => ?_⟩
  by_cases he : |t-w| ≤ |t-v|
  · exact (hz.2 w hw).trans he
  have a := abs_sub_le t 0 w
  rw [sub_zero,zero_sub,abs_neg] at a
  have b := abs_sub_le v t 0
  rw [sub_zero,sub_zero,abs_sub_comm v t] at b
  apply hz.2 v
  exact (h _ (abs_le.mp (le_trans (by push_cast;linarith) hb))).mpr hv

lemma covers.determine {C : Config → Config}
    (h : covers r n R x)
    (det : ∀ z ∈ x.pts, ∀ k, ∀ y, same (r k (move z x)) (move z x) y →
      same k (C (move z x)) (C y)) (hxy : same R x y) :
    same n (anchored C x) (anchored C y) := by
  obtain ⟨m,⟨w,hw,hm⟩,hr,cert⟩ := h
  let b := 2*n+m
  have hm' : |w| ≤ R := hm.trans (Nat.cast_le.mpr (by omega))
  have hw' := (hxy _ (abs_le.mp hm')).mp hw
  intro t ht
  have ht' := abs_le.mpr ht
  have eq (z : ℝ) (hz : near x t z) :
      t-z ∈ (C (move z x)).pts ↔ t-z ∈ (C (move z y)).pts := by
    have hb : |z| ≤ (b:ℝ) := near_bound hz hw hm ht'
    apply det z hz.1 (n+b) _ (hxy.move (cert z hz.1 hb) hb)
    have a := abs_sub_le t 0 z
    rw [sub_zero,zero_sub,abs_neg] at a
    rw [Nat.cast_add]
    exact abs_le.mp (a.trans (add_le_add ht' hb))
  constructor
  · rintro ⟨z,hz,hc⟩
    exact ⟨z,hxy.near_one hr hw hm ht' hz,(eq z hz).mp hc⟩
  · rintro ⟨z,hz,hc⟩
    have nz := hxy.symm.near_one hr hw' hm ht' hz
    exact ⟨z,nz,(eq z nz).mpr hc⟩

end Config
end RenewalSymmetry.Palm
