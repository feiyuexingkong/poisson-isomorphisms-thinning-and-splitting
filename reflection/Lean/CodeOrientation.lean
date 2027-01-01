module

public import SegmentCoordinates

@[expose] public section

/-! # Orienting every gap by its two neighbours preserves the full iid law -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open RenewalSymmetry.Palm.Line

lemma iid_wise {B : Type*} [MeasurableSpace B] {μ : Measure E} [IsProbabilityMeasure μ]
    {ν : Measure B} [IsProbabilityMeasure ν] (f : ℤ → E → B)
    (m : ∀ i, MeasurePreserving (f i) μ ν) :
    MeasurePreserving (fun x : Series E => fun i => f i (x i)) (iid ℤ μ) (iid ℤ ν) := by
  have g : Measurable (fun x : Series E => fun i => f i (x i)) :=
    measurable_pi_iff.mpr fun i => (m i).measurable.comp (measurable_pi_apply i)
  refine ⟨g,Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  rw [Measure.map_apply g (MeasurableSet.pi s.countable_toSet ht)]
  change iid ℤ μ (Set.pi (↑s : Set ℤ) (fun i => f i ⁻¹' t i)) = _
  rw [iid,Measure.infinitePi_pi _ (fun i hi => (m i).measurable (ht i hi))]
  exact Finset.prod_congr rfl fun i hi => (m i).measure_preimage (ht i hi).nullMeasurableSet

lemma choose_on_event {μ : Measure E} {f : E → E} {A : Set E} (m : MeasurePreserving f μ μ)
    (ma : MeasurableSet A) (fix : f ⁻¹' A = A) [DecidablePred (· ∈ A)] :
    MeasurePreserving (A.piecewise f id) μ μ := by
  have g : Measurable (A.piecewise f id) := Measurable.piecewise ma m.measurable measurable_id
  refine ⟨g,?_⟩
  ext B mb
  rw [Measure.map_apply g mb,← measure_inter_add_sdiff (A.piecewise f id ⁻¹' B) ma,
    ← measure_inter_add_sdiff B ma]
  have e : (A.piecewise f id ⁻¹' B) ∩ A = f ⁻¹' (B ∩ A) := by
    rw [preimage_inter,fix]
    ext x
    by_cases h : x ∈ A <;> simp [h]
  have d : (A.piecewise f id ⁻¹' B) \ A = B \ A := by
    ext x
    by_cases h : x ∈ A <;> simp [h]
  rw [d,e,m.measure_preimage (mb.inter ma).nullMeasurableSet]

/-- Look to the right precisely when the right neighbour is shorter. -/
def lookRight (s : E → ℝ) (x : Series E) (i : ℤ) : Prop := s (x (i+1)) < s (x (i-1))

open Classical in
def orient (s : E → ℝ) (φ : E → E) (x : Series E) (i : ℤ) :=
  if lookRight s x i then φ (x i) else x i

def orientAt (s : E → ℝ) (φ : E → E) (i : ℤ) (x : Series E) (j : ℤ) :=
  if j = i then orient s φ x j else x j

variable {s : E → ℝ} {φ : E → E}

lemma lookRight_meas (ms : Measurable s) (i : ℤ) :
    MeasurableSet {x : Series E | lookRight s x i} :=
  measurableSet_lt (ms.comp (measurable_pi_apply _)) (ms.comp (measurable_pi_apply _))

lemma orient_meas (ms : Measurable s) (mf : Measurable φ) : Measurable (orient s φ) := by
  classical
  apply measurable_pi_iff.mpr
  intro i
  exact Measurable.ite (lookRight_meas ms i) (mf.comp (measurable_pi_apply i))
    (measurable_pi_apply i)

variable {μ : Measure E} [IsProbabilityMeasure μ]

lemma orientAt_law (ms : Measurable s) (mf : MeasurePreserving φ μ μ) (i : ℤ) :
    MeasurePreserving (orientAt s φ i) (iid ℤ μ) (iid ℤ μ) := by
  classical
  let f := fun j : ℤ => if j = i then φ else id
  let F := fun x : Series E => fun j => f j (x j)
  have pm : MeasurePreserving F (iid ℤ μ) (iid ℤ μ) := by
    apply iid_wise
    intro j
    unfold f
    split
    · exact mf
    exact MeasurePreserving.id _
  let A := {x : Series E | lookRight s x i}
  have a : F ⁻¹' A = A := by
    ext x
    simp [A,lookRight,F,f,show i-1 ≠ i by omega]
  have e : orientAt s φ i = A.piecewise F id := by
    funext x j
    by_cases h : j = i
    · subst j
      by_cases t : lookRight s x i <;> simp [orientAt,orient,A,t,F,f]
    by_cases t : lookRight s x i <;> simp [orientAt,A,t,F,f,h]
  rw [e]
  exact choose_on_event pm (lookRight_meas ms i) a

/-- Only finitely many flips are needed to determine any cylinder. Decisions
are unchanged after any earlier flip because they use only the lengths. -/
lemma orient_finite (ms : Measurable s) (mf : MeasurePreserving φ μ μ)
    (h : ∀ x, s (φ x) = s x) (J : Finset ℤ) :
    ∃ f : Series E → Series E, MeasurePreserving f (iid ℤ μ) (iid ℤ μ) ∧
      ∀ x i, f x i = if i ∈ J then orient s φ x i else x i := by
  induction J using Finset.induction_on with
  | empty => exact ⟨id,MeasurePreserving.id _,by simp⟩
  | @insert j J hj ih =>
    obtain ⟨f,p,e⟩ := ih
    refine ⟨orientAt s φ j ∘ f,(orientAt_law ms mf j).comp p,?_⟩
    intro x i
    have v (k : ℤ) : s (f x k) = s (x k) := by
      rw [e]
      by_cases hk : k ∈ J
      · simp only [ite_eq_left hk,orient]
        split <;> simp [h]
      simp [hk]
    by_cases hi : i = j
    · subst i
      have t : lookRight s (f x) j = lookRight s x j := by simp only [lookRight,v]
      simp only [orientAt,comp_apply,Finset.mem_insert,
        true_or,orient]
      rw [show f x j = x j by simp [e,hj]]
      by_cases q : lookRight s x j
      · have v' : lookRight s (f x) j := by rw [t];exact q
        simp [q,v']
      have v' : ¬lookRight s (f x) j := by rw [t];exact q
      simp [q,v']
    simp [orientAt,hi,e]

theorem orient_law (ms : Measurable s) (mf : MeasurePreserving φ μ μ)
    (h : ∀ x, s (φ x) = s x) :
    MeasurePreserving (orient s φ) (iid ℤ μ) (iid ℤ μ) := by
  have g := orient_meas ms mf.measurable
  refine ⟨g,Measure.eq_infinitePi _ ?_⟩
  intro J t ht
  obtain ⟨f,p,e⟩ := orient_finite ms mf h J
  have m := MeasurableSet.pi J.countable_toSet ht
  have eq : orient s φ ⁻¹' Set.pi (↑J : Set ℤ) t = f ⁻¹' Set.pi (↑J : Set ℤ) t := by
    ext x
    change (∀ i ∈ J, orient s φ x i ∈ t i) ↔ ∀ i ∈ J, f x i ∈ t i
    exact forall_congr' fun i => forall_congr' fun hi => by rw [e,ite_eq_left hi]
  rw [Measure.map_apply g m,eq,p.measure_preimage m.nullMeasurableSet,
    iid,Measure.infinitePi_pi _ ht]

end RenewalSymmetry.Segment
