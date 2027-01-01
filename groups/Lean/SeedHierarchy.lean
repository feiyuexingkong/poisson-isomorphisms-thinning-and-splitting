module

public import SeedLocal

@[expose] public section

/-!
# The deterministic marked split on the hierarchy

The rules are defined on all fields of finite input clouds. Even off
the conull event, a cell containing both colors answers every request
inside it. The two product-law assertions refer to separate marginals.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S : Type*} [MeasurableSpace S] {m : ℕ} [StandardBorelSpace S]
  {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
  {G : Set (S ≃ᵐ S)} {F H : Cloud S → Cloud S}
  {R : Cloud S → Report S m} {a b : ℝ}

def clouds (I : Type*) (ν : Measure S) [IsProbabilityMeasure ν] {a : ℝ} (ha : 0 < a) :=
  let _ := process_probability ν ha.le
  Measure.infinitePi (fun _ : I => process ν a)

abbrev Coloring (I S : Type*) := (I → Cloud S) → I → Cloud (S × ℝ)

def AnswersCell (N : Nest I) (A B : Coloring I S) :=
  ∀ (X Y : I → Cloud S) i k, (∀ d ∈ N.cell i k, X d = Y d) →
    (A X i = ∅ ∨ ∃ d ∈ N.cell i k, B X d ≠ ∅) → A X i = A Y i

structure MarkedHierarchy (N : Nest I) (ν : Measure S) [IsProbabilityMeasure ν]
    (ha : 0 < a) (hb : 0 < b) (F H : Cloud S → Cloud S) (A B : Coloring I S) : Prop where
  part : ∀ X i, Allocated (X i) (Marked.erase (A X i)) (Marked.erase (B X i))
  first : ∀ X i, Marked.erase (A X i) = F (X i)
  second : ∀ X i, Marked.erase (B X i) = H (X i)
  left : MeasurePreserving A (clouds I ν (add_pos ha hb)) (clouds I (ν.prod unitLaw) ha)
  right : MeasurePreserving B (clouds I ν (add_pos ha hb)) (clouds I (ν.prod unitLaw) hb)
  hereA : AnswersCell N A B
  hereB : AnswersCell N B A

variable (N : Nest I) (K : Frames I S m)

lemma color_erase (h : Detail ν G m F R) (X : I → Cloud S) (i : I) :
    Marked.erase (color N K ν R X i) = F (X i) :=
  (erase_paint _ _).trans (h.actual _)

lemma color_answer (h : Detail ν G m F R) (sm : SmallRule F m)
    (part : ∀ X, Allocated X (F X) (H X))
    {B : Coloring I S} (eB : ∀ X i, Marked.erase (B X i) = H (X i)) :
    AnswersCell N (color N K ν R) B := by
  intro X Y i k e a
  by_cases no : color N K ν R X i = ∅
  · have q := color_erase N K h X i
    rw [no,Marked.erase_empty,e i (N.self _ _)] at q
    rw [no]
    exact (Marked.erase_eq_empty.mp ((color_erase N K h Y i).trans q.symm)).symm
  obtain ⟨d,hd,hb⟩ := a.resolve_left no
  have v : F (X i) ≠ ∅ := by
    rw [← color_erase N K h]
    exact mt Marked.erase_eq_empty.mp no
  have u : H (X d) ≠ ∅ := by
    rw [← eB]
    exact mt Marked.erase_eq_empty.mp hb
  have t := (donor_iff (part (X d))).mpr u
  apply N.output_local K ν (r := compileReports R X) (s := compileReports R Y) (k := k)
  · exact fun j hj => congrArg R (e j hj)
  · refine ⟨d,hd,?_⟩
    change (R (X d)).1.1.card < (R (X d)).1.2.1
    rwa [h.actual,h.size]
  rcases sm with hs|hs
  · refine ⟨d,hd,?_⟩
    change m < (R (X d)).1.2.1
    rw [h.size]
    exact lt_of_not_ge fun le => by rw [hs _ le] at t; exact lt_irrefl _ t
  · refine ⟨i,N.self i k,?_⟩
    change m < (R (X i)).1.2.1
    rw [h.size]
    exact lt_of_not_ge fun le => v (hs _ le)

variable [Countable I] [Infinite I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem hierarchy_of_details (q : AdequateFrames ν K)
    (ha : 0 < a) (hb : 0 < b)
    (b0 : BlockSplit ν G a b m F H)
    {D : Cloud S → Report S m} (h : Detail ν G m F R) (d : Detail ν G m H D) :
    MarkedHierarchy N ν ha hb F H (color N K ν R) (color N K ν D) := by
  have := process_probability ν (add_pos ha hb).le
  have := process_probability ν (add_pos hb ha).le
  have := process_probability (ν.prod unitLaw) ha.le
  have := process_probability (ν.prod unitLaw) hb.le
  have x := color_erase N K h
  have y := color_erase N K d
  have s : SmallRule F m := Or.inl b0.small
  have t : SmallRule H m := by
    right
    intro X hx
    by_contra ne
    have p := (donor_iff (b0.part X)).mpr ne
    rw [b0.small X hx] at p
    exact lt_irrefl _ p
  have p := fun X => swap_alloc (b0.part X)
  refine ⟨?_,x,y,?_,?_,color_answer N K h s b0.part y,color_answer N K d t p x⟩
  · intro X i
    rw [x,y]
    exact b0.part _
  · exact color_mp N K q h ha hb b0.lawA ⟨b0.right.meas,b0.lawB⟩ b0.part s
  have rev := color_mp N K q d hb ha (by rw [add_comm]; exact b0.lawB)
    ⟨b0.left.meas,by rw [add_comm]; exact b0.lawA⟩ p t
  have eq : clouds I ν (add_pos ha hb) = clouds I ν (add_pos hb ha) := by
    have e : a+b = b+a := add_comm a b
    exact congrArg (fun r : {r : ℝ // 0 < r} => clouds I ν r.property) (show (⟨a+b,add_pos ha hb⟩ : {r : ℝ // 0 < r}) = ⟨b+a,add_pos hb ha⟩ from Subtype.ext e)
  rw [eq]
  exact rev

theorem hierarchy (q : AdequateFrames ν K)
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (codes : ∀ n, m < n → Nonempty (OrderCode ν G n))
    (hm : 2 ≤ m) (ha : 0 < a) (hb : 0 < b) (T : CountPlan a b m) :
    ∃ F H A B, BlockSplit ν G a b m F H ∧ MarkedHierarchy N ν ha hb F H A B := by
  obtain ⟨F,H,p,⟨_,h⟩,_,d⟩ := prepared_split ν hG codes hm ha hb T
  exact ⟨F,H,_,_,p,hierarchy_of_details N K q ha hb p h d⟩

end Binary
end PoissonGroups
