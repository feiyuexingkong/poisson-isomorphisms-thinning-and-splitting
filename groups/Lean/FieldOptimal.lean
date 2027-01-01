module

public import FieldPrediction

@[expose] public section

/-!
# Exact simultaneous errors on a finite cell

The predictor sees the input inside the cell extended by empty clouds.
Every measurable predictor on those data is allowed. The explicit
predictor runs the same algorithm on that extension.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S Y Ω : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace Y] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def risk (μ : Measure Ω) (X : Ω → Ω) (T : Ω → Y) :=
  sInf {r : ℝ | ∃ f : Ω → Y, Measurable f ∧ r = μ.real {w | f (X w) ≠ T w}}

structure Optimal (μ : Measure Ω) (X : Ω → Ω) (T : Ω → Y) (E : Set Ω) : Prop where
  meas : Measurable T
  lower : ∀ f : Ω → Y, Measurable f → E ≤ᵐ[μ] {w | f (X w) ≠ T w}
  upper : {w | T (X w) ≠ T w} ⊆ E

variable {X : Ω → Ω} {T : Ω → Y} {E : Set Ω}

lemma Optimal.exact_risk (h : Optimal μ X T E) : risk μ X T = μ.real E := by
  have ub := Marked.real_mono (μ := μ) (Eventually.of_forall h.upper)
  apply le_antisymm
  · refine (csInf_le ?_ (show _ ∈ {r : ℝ | ∃ f : Ω → Y, Measurable f ∧
        r = μ.real {w | f (X w) ≠ T w}} from ⟨T,h.meas,rfl⟩)).trans ub
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact measureReal_nonneg
  apply le_csInf
  · exact ⟨_,T,h.meas,rfl⟩
  rintro _ ⟨f,mf,rfl⟩
  exact Marked.real_mono (h.lower _ mf)

omit [IsProbabilityMeasure μ] in
lemma Optimal.both {D : Set Ω} {U : Ω → Y} (a : Optimal μ X T E) (b : Optimal μ X U D) :
    Optimal μ X (fun w => (T w,U w)) (E ∪ D) where
  meas := a.meas.prodMk b.meas
  lower f mf := by
    filter_upwards [a.lower _ mf.fst,b.lower _ mf.snd] with w hw hz
    rintro (h|h) e
    · exact hw h (congrArg Prod.fst e)
    exact hz h (congrArg Prod.snd e)
  upper := by
    intro w hw
    by_cases e : T (X w) = T w
    · exact Or.inr (b.upper (show w ∈ _ from fun h => hw (Prod.ext e h)))
    exact Or.inl (a.upper e)

def forced (C : Finset I) (B : Coloring I S) := B ⁻¹' silent C \ silent C

variable {A B : Coloring I S} {N : Nest I}

omit [MeasurableSpace S] [StandardBorelSpace S] in
lemma trim_mem {C : Finset I} {i : I} (hi : i ∈ C) (X : I → Cloud S) :
    trim C X i = X i := by
  classical
  simp [trim,hi]

omit [MeasurableSpace S] [StandardBorelSpace S] in
lemma silent_sub (p : ∀ X i, Allocated (X i) (Marked.erase (A X i)) (Marked.erase (B X i)))
    (C : Finset I) : silent C ⊆ B ⁻¹' silent C := by
  intro X h i hi
  have q := p X i
  have he := h i hi
  rw [he] at q
  apply Marked.erase_eq_empty.mp
  ext x
  have e := (q x).1
  simp only [pts_empty,Finset.notMem_empty,false_iff,not_or] at e
  simp [e.2]

variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν] {a b : ℝ}
  {w : Measure (I → Cloud S)} [IsProbabilityMeasure w]

omit [IsProbabilityMeasure w] in
lemma optimal [Countable I] (ha : 0 < a)
    (p : ∀ X i, Allocated (X i) (Marked.erase (A X i)) (Marked.erase (B X i)))
    (aw : MeasurePreserving A w (clouds I (ν.prod unitLaw) ha))
    (ans : AnswersCell N A B) (i : I) (k : ℕ) :
    Optimal w (trim (N.cell i k)) (trim (N.cell i k) ∘ A) (forced (N.cell i k) B) := by
  classical
  let C := N.cell i k
  refine ⟨(trim_meas _).comp aw.measurable,?_,?_⟩
  · intro f mf
    have h (j : I) : ∀ᵐ X ∂w, A X j ≠ ∅ →
        f (trim C (strip (A X))) j ≠ A X j :=
      aw.quasiMeasurePreserving.ae (field_unpredictable ν ha j
        ((measurable_pi_apply j).comp (mf.comp (trim_meas C))))
    filter_upwards [ae_all_iff.mpr h] with X hx
    rintro ⟨hb,hx'⟩ eq
    have e (j : I) (hj : j ∈ C) : X j = strip (A X) j :=
      Marked.alone (p X j) (hb _ hj)
    have u : trim C (strip (A X)) = trim C X := by
      funext j
      by_cases hj : j ∈ C
      · rw [trim_mem hj,trim_mem hj,e j hj]
      simp [trim,hj]
    apply hx'
    intro j hj
    rw [e j hj]
    apply Marked.erase_eq_empty.mpr
    by_contra ne
    apply hx j ne
    rw [u]
    have z : f (trim C X) j = trim C (A X) j := congrFun eq j
    exact z.trans (trim_mem hj _)
  intro X hx
  have yes : X ∈ B ⁻¹' silent C → X ∉ silent C → X ∈ forced C B := fun h a => ⟨h,a⟩
  by_contra no
  apply hx
  change trim C (A (trim C X)) = trim C (A X)
  funext j
  by_cases hj : j ∈ C
  · rw [trim_mem hj,trim_mem hj]
    symm
    apply ans X (trim C X) j k
    · rw [N.same hj]
      exact fun d hd => (trim_mem hd X).symm
    by_cases he : A X j = ∅
    · exact Or.inl he
    right
    rw [N.same hj]
    by_contra! n
    apply no
    refine yes n fun a => he ?_
    exact silent_sub (fun X i => Marked.swap_part (p X i)) C a j hj
  simp [trim,hj]

end Binary
end PoissonGroups
