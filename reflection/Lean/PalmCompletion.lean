module

public import PalmReader

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Completion

open scoped Classical

variable {A Z Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
  {V : View A} {W : View Z} {μ : Measure A}

/-- Output pieces can be assembled in shells even on non-typical inputs. -/
structure Shells (W : View Z) (Y : Type*) [MeasurableSpace Z] [MeasurableSpace Y] where
  piece : ℕ → Z → Y
  assemble : (ℕ → Y) → Z
  piece_meas : ∀ k, Measurable (piece k)
  assemble_meas : Measurable assemble
  recover : ∀ z, assemble (fun k => piece k z) = z
  agree : ∀ n u v, (∀ j ≤ n, u j = v j) → W.agree n (assemble u) (assemble v)

def radius (R : ℕ → Reader V Y) (n : ℕ) (x : A) : ℕ∞ :=
  if ∀ j : Fin (n+1), x ∈ (R j).success then
    ↑(⨆ j : Fin (n+1), (R j).radius x)
  else ⊤

lemma radius_meas (R : ℕ → Reader V Y) (n : ℕ) : Measurable (radius R n) := by
  apply Measurable.ite _ _ measurable_const
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j => (R j).success_meas)
  · exact (measurable_of_countable (fun k : ℕ => (k : ℕ∞))).comp
      (Measurable.iSup (fun j : Fin (n+1) => (R j).radius_meas))

variable [MeasurableSpace Z]

theorem assemble_local (D : Shells W Y) (R : ℕ → Reader V Y)
    (down : ∀ n x y, V.agree n x y → ∀ j ≤ n, V.agree j x y)
    (hr : ∀ᵐ x ∂μ, ∀ k, x ∈ (R k).success) :
    Local V W μ (fun x => D.assemble (fun j => (R j).value x)) := by
  refine ⟨radius R, radius_meas R, ?_, ?_⟩
  · intro n
    filter_upwards [hr] with x hx
    have h : ∀ j : Fin (n+1), x ∈ (R j).success := fun _ => hx _
    simp [radius,h]
  intro n x y h
  apply D.agree
  intro j hj
  unfold radius at h
  split at h
  · next h' =>
      rw [View.sees_coe] at h
      let i : Fin (n+1) := ⟨j,by omega⟩
      have le : (R j).radius x ≤ ⨆ k : Fin (n+1), (R k).radius x :=
        le_ciSup (finite_range (fun k : Fin (n+1) => (R k).radius x)).bddAbove i
      exact (R j).determines x (h' i) y (down _ x y h _ le)
  · rw [View.sees_top] at h
    exact congrArg _ h

variable {X B : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace B] [MeasurableSpace.CountablySeparated B]
  [StandardBorelSpace Y] [Nonempty Y]

/-- Any local-on-S rule with measurable witnesses extends Borel measurably
to all completions. Neither inspection of a completion's certificate nor a
full-sample validity test enters the output. -/
theorem extend (D : Shells W Y) {w : ℕ → A → B} (mw : ∀ n, Measurable (w n))
    (reads : ∀ n x y, V.agree n x y ↔ w n x = w n y)
    (down : ∀ n x y, V.agree n x y → ∀ j ≤ n, V.agree j x y)
    {a : X → A} (ma : Measurable a) {S : Set X} (ms : MeasurableSet S)
    {P : Measure X} (hP : ∀ᵐ x ∂P, x ∈ S)
    {f : X → Z} (mf : Measurable f)
    {C : ℕ → ℕ → Set X} (mc : ∀ k n, MeasurableSet (C k n))
    (cs : ∀ k n, C k n ⊆ S) (covers : ∀ k, ∀ x ∈ S, ∃ n, x ∈ C k n)
    (h : ∀ k n, ∀ x ∈ C k n, ∀ y ∈ S, V.agree n (a x) (a y) →
      D.piece k (f x) = D.piece k (f y)) :
    ∃ G : A → Z, Measurable G ∧ (∀ x ∈ S, G (a x) = f x) ∧ Local V W (P.map a) G := by
  have dns : ∀ n x y, V.agree n x y → ∀ j ≤ n, w j x = w j y :=
    fun n x y hn j hj => (reads j x y).mp (down n x y hn j hj)
  choose R r using fun k => reader mw dns ma ms ((D.piece_meas k).comp mf)
    (mc k) (cs k) (covers k) (fun n x hx y hy e => h k n x hx y hy ((reads n _ _).mpr e))
  refine ⟨fun z => D.assemble fun k => (R k).value z,
    D.assemble_meas.comp (Measurable.of_eval fun k => (R k).value_meas),?_,?_⟩
  · intro x hx
    have e : (fun k => (R k).value (a x)) = fun k => D.piece k (f x) :=
      funext fun k => (r k x hx).2
    exact (congrArg D.assemble e).trans (D.recover _)
  · apply assemble_local D R down
    rw [ae_all_iff]
    intro k
    exact (ae_map_iff ma.aemeasurable (R k).success_meas).mpr
      (hP.mono fun x hx => (r k x hx).1)

end Completion
end RenewalSymmetry.Palm
