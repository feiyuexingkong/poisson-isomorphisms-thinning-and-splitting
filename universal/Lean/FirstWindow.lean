module

public import WindowTest

@[expose] public section

/-! # First successful window and a common extension for locally dominated laws -/
open MeasureTheory Filter Function Set
open scoped Classical
noncomputable section
namespace UniversalPoisson.Windows

variable {Ω I D : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace D]
    {ν μ : Measure Ω} {X : ℕ → Ω → I} (W : Windows X ν) {f : Ω → D}
    [IsProbabilityMeasure ν] [StandardBorelSpace D] [Nonempty D] [StandardBorelSpace I]

def Works (W : Windows X ν) (f : Ω → D) (x : Ω) (n : ℕ) : Prop :=
  X n x ∈ W.success f n

def stops (W : Windows X ν) (f : Ω → D) (n : ℕ) (x : Ω) : Prop :=
  W.Works f x n ∨ ¬ ∃ k, W.Works f x k

omit [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D] [StandardBorelSpace I]
  [IsProbabilityMeasure ν] in
theorem any_stop (f : Ω → D) (x : Ω) : ∃ n, W.stops f n x := by
  by_cases h : ∃ k, W.Works f x k
  · exact ⟨_,Or.inl h.choose_spec⟩
  exact ⟨0,Or.inr h⟩

def first (W : Windows X ν) (f : Ω → D) (x : Ω) := Nat.find (W.any_stop f x)

variable (mf : Measurable f)

def extend (W : Windows X ν) (mf : Measurable f) (x : Ω) :=
  W.tests mf (W.first f x) (X (W.first f x) x)

theorem extension_meas : Measurable (W.extend mf) := by
  have a (n : ℕ) : MeasurableSet {x | W.Works f x n} := (W.success_meas mf n).preimage (W.cut n)
  have b : MeasurableSet {x | ∃ k, W.Works f x k} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion a
  have c (n : ℕ) : MeasurableSet {x | W.stops f n x} := (a n).union b.compl
  exact Measurable.find (f := fun n x => W.tests mf n (X n x))
    (fun n => (W.tests_meas mf n).comp (W.cut n)) c (W.any_stop f)

omit [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D] [StandardBorelSpace I]
  [IsProbabilityMeasure ν] in
theorem first_le {x : Ω} {n : ℕ} (a : W.Works f x n) :
    W.first f x ≤ n ∧ W.Works f x (W.first f x) :=
  ⟨Nat.find_min' (W.any_stop f x) (Or.inl a),
    (Nat.find_spec (W.any_stop f x)).resolve_right fun b => b ⟨n,a⟩⟩

theorem on_window {x : Ω} {n : ℕ} (a : W.Works f x n)
    (y : Ω) (e : X n y = X n x) : W.extend mf y = W.extend mf x := by
  have eq (k) (h : k ≤ n) : X k y = X k x := by
    rw [← W.agree n k h y x,e,W.agree n k h x x]
  have y' : W.Works f y n := by unfold Works; rw [e]; exact a
  obtain ⟨i,hi⟩ := W.first_le a
  obtain ⟨j,hj⟩ := W.first_le y'
  have ix : W.Works f y (W.first f x) := by
    unfold Works
    rw [eq _ i]
    exact hi
  have jy : W.Works f x (W.first f y) := by
    unfold Works
    rw [← eq _ j]
    exact hj
  unfold extend
  rw [le_antisymm (W.first_le ix).1 (W.first_le jy).1,eq _ i]

theorem reads_on (ac : LocalAC X μ ν) :
    ∀ᵐ x ∂μ, ∀ n, W.fixes f n (X n x) (f x) →
      W.extend mf x = f x ∧ ∀ y, X n y = X n x → W.extend mf y = W.extend mf x := by
  have a : ∀ᵐ z ∂μ.prod ν, ∀ n k, W.Works f (W.splice n z) k →
      f (W.splice n z) = W.tests mf k (X k (W.splice n z)) :=
    ae_all_iff.mpr fun n => (W.splice_ac ac n).ae (ae_all_iff.mpr (W.passed mf))
  filter_upwards [Measure.ae_ae_of_ae_prod a] with x hx n h
  obtain ⟨z,hz,he⟩ := (hx.and (show ∀ᵐ z ∂ν, f (W.splice n (x,z)) = f x from h)).exists
  have q : W.Works f x n := ⟨_,h⟩
  refine ⟨?_,W.on_window mf q⟩
  obtain ⟨j,ok⟩ := W.first_le q
  have b := hz n (W.first f x)
  unfold Works at b
  rw [he,show X (W.first f x) (W.splice n (x,z)) = X (W.first f x) x from
    W.agree n _ j x z] at b
  exact (b ok).symm

theorem complete_on (ac : LocalAC X μ ν) {S : Set Ω} (h : ∀ᵐ y ∂ν, y ∈ S) :
    ∀ᵐ x ∂μ, ∀ n, (∀ y ∈ S, X n y = X n x → f y = f x) →
      W.extend mf x = f x ∧ ∀ y, X n y = X n x → W.extend mf y = W.extend mf x := by
  have a : ∀ᵐ z ∂μ.prod ν, ∀ n, W.splice n z ∈ S :=
    ae_all_iff.mpr fun n => (W.splice_ac ac n).ae h
  filter_upwards [Measure.ae_ae_of_ae_prod a,W.reads_on mf ac] with x hx ok n b
  exact ok n (hx.mono fun z hz => b _ (hz n) (W.agree n n le_rfl x z))

end UniversalPoisson.Windows
