module

public import TrialLayer

@[expose] public section

/-! # Whole-input events are preserved by the finite decision rule -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n m : ℕ}
    {U : Set (Cloud S)}

namespace Layer
variable (D : Layer n)

lemma accepted (i) {z : Tuple Seed n} (hz : Injective (tags z)) (h : 0 < D.raw i z) :
    D.A.scan z = (if i = tail n then 1 else 0) ∧ D.B.scan z = (if i = head n then 1 else 0) := by
  by_cases hi : Proper i
  · rw [D.middle hi,share] at h
    rw [ite_eq_right (proper_ne hi).1,ite_eq_right (proper_ne hi).2]
    have l : live D.A D.B z = 1 := (D.ends.live_binary z).resolve_left fun e => by
      rw [e,zero_mul,mul_zero] at h
      exact lt_irrefl _ h
    unfold live at l
    constructor <;> linarith [(D.A.scan_bounds z).1,(D.B.scan_bounds z).1]
  rcases (nonproper _).mp hi with rfl|rfl
  · rw [D.right hz] at h
    have ne : D.B.scan z ≠ 0 := fun e => by simp [e] at h
    rw [ite_eq_right (head_tail D.hn),ite_eq_left rfl]
    exact ⟨(D.ends.apart z).resolve_right ne,(D.B.scan_binary z).resolve_left ne⟩
  · rw [D.left hz] at h
    have ne : D.A.scan z ≠ 0 := fun e => by simp [e] at h
    rw [ite_eq_right (head_tail D.hn).symm,ite_eq_left rfl]
    exact ⟨(D.A.scan_binary z).resolve_left ne,(D.ends.apart z).resolve_left ne⟩

variable {D} {d : Source ν} {F : Decision ν ∅ n (Slot n)}

structure Performs (D : Layer n) (d : Source ν) (F : Decision ν ∅ n (Slot n)) : Prop where
  law : Implements (D.batch d) F
  supported : ∀ i π x, x ∈ F.D i π → 0 < (D.batch d).w i (perm π x)

theorem performs [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (D : Layer n) (d : Source ν) : ∃ F, D.Performs d F := by
  have : NeZero n := ⟨D.hn.ne'⟩
  obtain ⟨F,h,s⟩ := Trial.supported ν (D.batch d)
  exact ⟨F,h,s⟩

lemma event_hit {i π x} (h : x ∈ F.D i π) (k : Slot n) :
    hit (F.event k) x = (if i = k then 1 else 0) := by
  by_cases e : i = k
  · subst k
    simp [hit,show x ∈ F.event i from ⟨π,h⟩]
  · have ex : x ∉ F.event k := by rintro ⟨τ,v⟩; exact e (F.unique _ _ _ _ _ h v).1
    simp [hit,e,ex]

lemma Performs.selected (r : D.Performs d F) [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂iid ν n,
      hit (F.event (tail n)) x = D.A.scan (d.read ∘ x) ∧
      hit (F.event (head n)) x = D.B.scan (d.read ∘ x) := by
  filter_upwards [F.cover,d.good n] with x hx hg
  obtain ⟨i,π,h⟩ := hx
  have hp := r.supported i π x h
  change 0 < D.checked i ((d.read ∘ x) ∘ π) at hp
  have hz : Injective (tags ((d.read ∘ x) ∘ π)) := hg.comp π.injective
  rw [D.checked_good _ hz] at hp
  have l := D.accepted i hz hp
  rw [D.A.scan_perm,D.B.scan_perm] at l
  exact ⟨(event_hit h _).trans l.1.symm,(event_hit h _).trans l.2.symm⟩

end Layer

namespace Source
variable (d : Source ν)

def observed (U : Set (Cloud S)) (n : ℕ) (z : Tuple Seed n) :=
  score U (d.write ∘ z)

variable [MeasurableEq S] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
lemma observe_ok (hU : MeasurableSet U) (n : ℕ) : Observed (d.observed U n) :=
  ⟨(score_meas hU).comp (Measurable.of_eval fun i =>
    d.pack.measurable.comp (measurable_pi_apply i)),fun _ => score_bound _ _⟩

lemma observe_integral (hU : MeasurableSet U) (n : ℕ) :
    (∫ z, d.observed U n z ∂iid bank n) = base ν U n :=
  pull (mp_tuple d.pack n) (score_meas hU)

lemma batch_law (D : Layer n) (i : Slot n) (e : Port m n) (hU : MeasurableSet U) :
    (∫ x, (D.batch d).w i x * score U (x ∘ e) ∂iid ν n) =
    ∫ z, D.raw i z * See e (d.observed U m) z ∂iid bank n := by
  refine (pull (mp_tuple d.pack n)
    (((D.batch d).meas i).mul ((score_meas hU).comp (proj_meas e)))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [tag_good n,d.restore n] with z hz hr
  change D.checked i (d.read ∘ d.write ∘ z) * d.observed U m (z ∘ e) =
    D.raw i z * d.observed U m (z ∘ e)
  rw [hr,D.checked_good i hz]

lemma full_law {F : Decision ν ∅ n (Slot n)} (L : Side n) (w : Window)
    (hU : MeasurableSet U)
    (h : ∀ᵐ x ∂iid ν n, hit (F.event L.all) x = w.scan (d.read ∘ x)) :
    F.cell L U L.all = ∫ z, w.scan z * d.observed U n z ∂iid bank n := by
  rw [F.cell_all L U hU]
  refine (pull (mp_tuple d.pack n)
    ((hit_meas (F.event_meas _)).mul (score_meas hU))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [(mp_tuple d.pack n).quasiMeasurePreserving.ae h,d.restore n] with z hz hr
  change hit _ (d.write ∘ z) = w.scan (d.read ∘ d.write ∘ z) at hz
  rw [hr] at hz
  exact congrArg (· * d.observed U n z) hz

end Source

end Roles
end FinitePoissonSplitting
