module

public import InspectOrbit

@[expose] public section

/-! # Conditional moments of the inspected candidates -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


variable {m n : ℕ} {z : Tuple Seed n} {e : Port (m+1) n}
    {a : Fin (m+1)} {b k : ℕ} {f : Tuple Seed n → ℝ}

/-- The observation ignores a usable coordinate of each test. -/
def Shield (e : Port (m+1) n) (a : Fin (m+1)) (b k : ℕ) (f : Tuple Seed n → ℝ) : Prop :=
  ∀ j < k, ∃ h : Tags (m+1) → Fin (m+1), Measurable h ∧
    (∀ t, h t ≠ missing a b j t) ∧ ∀ z (q : Key) u, q.1 = m →
      f (put z (e (h (tags z ∘ e)),q) u) = f z

lemma Shield.shorten (h : Shield e a b (k+1) f) : Shield e a b k f :=
  fun i hi => h i (by omega)

lemma shield_one (lb : 0 < b) (ub : ∀ j < k, b+2*j ≤ m)
    (st : ∀ z (q : Key) u, q.1 = m → f (put z (e a,q) u) = f z) : Shield e a b k f :=
  fun j hj => ⟨fun _ => a,measurable_const,
    fun t => (missing_ne a lb (ub j hj) t).symm,st⟩

lemma shield_two {c d : Fin (m+1)} (ne : c ≠ d)
    (sc : ∀ z (q : Key) u, q.1 = m → f (put z (e c,q) u) = f z)
    (sd : ∀ z (q : Key) u, q.1 = m → f (put z (e d,q) u) = f z) : Shield e a b k f := by
  intro j _
  refine ⟨fun t => if missing a b j t = c then d else c,
    Measurable.ite (measurableSet_eq_fun (missing_meas a b j) measurable_const)
      measurable_const measurable_const,?_,?_⟩
  · intro t
    dsimp only
    split <;> grind
  · intro z q u h
    dsimp only
    split
    · exact sd z q u h
    · exact sc z q u h

def address (e : Port (m+1) n) (a : Fin (m+1)) (b j : ℕ)
    (h : Tags (m+1) → Fin (m+1)) (t : Tags n) : Address n :=
  (e (h (t ∘ e)),key (skipAt (t ∘ e) (missing a b j (t ∘ e))))

lemma address_meas (e : Port (m+1) n) (a : Fin (m+1)) (b j : ℕ)
    {h : Tags (m+1) → Fin (m+1)} (mh : Measurable h) :
    Measurable (address e a b j h) :=
  ((measurable_of_countable e).comp (mh.comp (proj_meas e))).prodMk
    (by_index (f := fun i t => key (skipAt (t ∘ e) i))
      (fun i => key_meas.comp ((proj_meas i.succAboveEmb).comp (proj_meas e)))
      ((missing_meas a b j).comp (proj_meas e)))

namespace Window
variable (w : Window)

lemma mean_visit (e : Port (m+1) n) (a : Fin (m+1)) (b j : ℕ)
    {h : Tags (m+1) → Fin (m+1)} (ne : ∀ t, h t ≠ missing a b j t)
    (z : Tuple Seed n) :
    (∫ u, w.visit a b j (put z (address e a b j h (tags z)) u ∘ e) ∂unitLaw) = w.rate := by
  let d := missing a b j (tags z ∘ e)
  let p := d.succAboveEmb.trans e
  simp only [visit,tags_proj_put]
  refine w.scan_mean z p _ rfl ?_
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (ne (tags z ∘ e))
  exact ⟨i,congrArg e hi⟩

set_option maxHeartbeats 600000 in
lemma quiet_run (e : Port (m+1) n) (a : Fin (m+1)) (b j : ℕ)
    {h : Tags (m+1) → Fin (m+1)} (ub : 2*(j+1) ≤ m+1)
    (z : Tuple Seed n) (hz : Injective (tags z)) (u : ℝ) :
    w.run a b j (put z (address e a b j h (tags z)) u ∘ e) = w.run a b j (z ∘ e) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  have e' : tags (z ∘ e) = tags z ∘ e := rfl
  simp only [visit,tags_proj_put,e']
  let d := missing a b i (tags z ∘ e)
  have r := missing_distinct (t := tags z ∘ e) a b (i := i) (j := j)
    (Finset.mem_range.mp hi) (by omega) (hz.comp e.injective)
  exact w.scan_quiet z (d.succAboveEmb.trans e) (address e a b j h (tags z)) u r

lemma run_integral (hk : 2*k ≤ m+1) (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1)
    (hf : Shield e a b k f) :
    (∫ z, w.run a b k (z ∘ e) * f z ∂iid bank n) = w.rate ^ k * ∫ z, f z ∂iid bank n := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    obtain ⟨h,mh,ne,st⟩ := hf k (by omega)
    let r (z : Tuple Seed n) := w.run a b k (z ∘ e) * f z
    have mr : Measurable r := ((w.run_meas a b k).comp (proj_meas e)).mul mf
    have br (z) : ‖r z‖ ≤ 1 := by
      unfold r
      rw [norm_mul]
      exact (mul_le_mul (w.run_norm a b k _) (bf _) (norm_nonneg _) zero_le_one).trans (by simp)
    have hv := fresh_factor (address_meas e a b k mh)
      ((w.visit_meas a b k).comp (proj_meas e)) (fun _ => w.scan_norm _)
      mr br (fun z _ => w.mean_visit e a b k ne z)
      (fun z hz u => congrArg₂ (· * ·) (w.quiet_run e a b k (h := h) hk z hz u)
        (st z _ u rfl))
    have ev (z : Tuple Seed n) : w.run a b (k+1) (z ∘ e) * f z =
        (w.visit a b k ∘ fun z => z ∘ e) z * r z := by
      rw [run,Finset.prod_range_succ]
      unfold r run
      simp only [comp_apply]
      ring
    simp_rw [ev]
    rw [hv,show (∫ z, r z ∂iid bank n) = _ from ih (by omega) hf.shorten,pow_succ']
    ring

end Window

end Roles
end FinitePoissonSplitting
