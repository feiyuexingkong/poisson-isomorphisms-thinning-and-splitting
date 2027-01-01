module

public import PalmVisibility

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm

namespace Config

open Line Completion

abbrev plain := Line.view (A := ℝ) id id

variable {μ ν : Measure (State ℝ)} {S : Set (State ℝ)} {f : State ℝ → State ℝ}

def regular (S : Set (State ℝ)) (f : State ℝ → State ℝ) :=
  S ∩ {p | Valid id p} ∩ f ⁻¹' {p | Valid id p}

lemma regular_meas (a : On plain plain μ ν f S) : MeasurableSet (regular S f) :=
  (a.meas.inter (valid_meas measurable_id)).inter
    (a.mp.measurable (valid_meas measurable_id))

lemma regular_full (a : On plain plain μ ν f S)
    (hm : ∀ᵐ p ∂μ, Valid id p) (hn : ∀ᵐ p ∂ν, Valid id p) :
    ∀ᵐ p ∂μ, p ∈ regular S f :=
  (a.full.and hm).and (a.mp.quasiMeasurePreserving.ae hn)

lemma regular_stable (a : On plain plain μ ν f S) : Stable plain (regular S f) := by
  constructor
  · intro x hx t
    refine ⟨⟨a.stable.1 _ hx.1.1 t,move_valid hx.1.2 t⟩,?_⟩
    rw [mem_preimage,a.moves _ hx.1.1]
    exact move_valid hx.2 t
  · intro x hx
    refine ⟨⟨a.stable.2 _ hx.1.1,mirror_valid hx.1.2⟩,?_⟩
    rw [mem_preimage,a.flips _ hx.1.1]
    exact mirror_valid hx.2

/-- Pointwise certificates on an invariant Borel set, with *every*
locally finite configuration allowed as a completion. -/
structure Lift (S : Set (State ℝ)) (f : State ℝ → State ℝ) where
  code : Config → Config
  rad : ℕ → Config → ℕ
  meas : Measurable code
  rad_meas : ∀ n, Measurable (rad n)
  correct : ∀ p ∈ regular S f, code (observe p) = observe (f p)
  determines : ∀ n, ∀ p ∈ regular S f, ∀ y, same (rad n (observe p)) (observe p) y →
    same n (code (observe p)) (code y)

theorem lift_exists (a : On plain plain μ ν f S) : Nonempty (Lift S f) := by
  obtain ⟨r,mr,dr⟩ := a.localOn
  let R (k : ℕ) (x : State ℝ) := readRadius (r k x) x
  have mR (k : ℕ) : Measurable (R k) := by
    have m : Measurable (fun p : ℕ × State ℝ => readRadius p.1 p.2) :=
      measurable_from_prod_countable_right readRadius_meas
    have h := m.comp ((mr k).prodMk measurable_id)
    simp only [Function.comp_def,id_eq] at h
    exact h
  let C (k n : ℕ) := regular S f ∩ {x | R k x = n}
  have mC (k n : ℕ) : MeasurableSet (C k n) :=
    (regular_meas a).inter (measurableSet_eq_fun (mR k) measurable_const)
  have cover (k : ℕ) (x : State ℝ) (hx : x ∈ regular S f) : ∃ n, x ∈ C k n :=
    ⟨R k x,hx,rfl⟩
  have det (k n : ℕ) (x : State ℝ) (hx : x ∈ C k n) (y : State ℝ) (hy : y ∈ regular S f)
      (e : observeWindow n (observe x) = observeWindow n (observe y)) :
      shell k (observe (f x)) = shell k (observe (f y)) := by
    have he := (same_iff_read n _ _).mpr e
    have heq : R k x = n := hx.2
    rw [← heq] at he
    have eq := dr k _ hx.1.1.1 _ hy.1.1 (agree_of_same (k := r k x) hx.1.1.2 hy.1.2 he)
    exact (same_shell _ _ _).mp (same_of_agree hx.1.2 hy.2 eq) k le_rfl
  have dns : ∀ n x y, view.agree n x y → ∀ j ≤ n, observeWindow j x = observeWindow j y :=
    fun n x y h j hj => (same_iff_read j x y).mp (down n x y h j hj)
  choose A ha using fun k => reader observeWindow_meas dns observe_meas (regular_meas a)
    ((shell_meas k).comp (observe_meas.comp a.mp.measurable)) (mC k)
    (fun _ _ h => h.1) (cover k) (det k)
  let code (x : Config) := assemble fun k => (A k).value x
  let rad (n : ℕ) (x : Config) := ⨆ k : Fin (n+1), (A k).radius x
  refine ⟨⟨code,rad,assemble_meas.comp (Measurable.of_eval fun k => (A k).value_meas),
    fun n => Measurable.iSup fun k : Fin (n+1) => (A k).radius_meas,?_,?_⟩⟩
  · intro p hp
    have eq : (fun k => (A k).value (observe p)) = fun k => shell k (observe (f p)) :=
      funext fun k => (ha k _ hp).2
    exact (congrArg assemble eq).trans (recover _)
  · intro n p hp y h
    refine shells.agree n (fun j => (A j).value (observe p)) (fun j => (A j).value y) ?_
    intro j hj
    have le : (A j).radius (observe p) ≤ rad n (observe p) :=
      le_ciSup (finite_range (fun k : Fin (n+1) => (A k).radius (observe p))).bddAbove
        (⟨j,by omega⟩ : Fin (n+1))
    exact (A j).determines _ (ha j _ hp).1 y (down _ _ _ h _ le)

end Config
end RenewalSymmetry.Palm
