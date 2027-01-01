module

public import PalmCoordinates

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


open scoped Classical

def pick (P : ℤ → Prop) : ℤ := if h : ∃! i, P i then h.exists.choose else 0

lemma pick_eq {P : ℤ → Prop} (hp : ∃! i, P i) {i : ℤ} (hi : P i) : pick P = i :=
  (dite_eq_left hp).trans (hp.unique hp.exists.choose_spec hi)

lemma pick_meas {X : Type*} [MeasurableSpace X] {P : X → ℤ → Prop}
    (hm : ∀ i, MeasurableSet {x | P x i}) : Measurable (fun x => pick (P x)) := by
  let Q (x : X) (i : ℤ) := P x i ∧ ∀ j, P x j → j = i
  have mq (i : ℤ) : MeasurableSet {x | Q x i} := by
    change MeasurableSet ({x | P x i} ∩ {x | ∀ j, P x j → j = i})
    rw [Set.ofPred_forall]
    refine (hm i).inter (MeasurableSet.iInter fun j => ?_)
    by_cases h : j = i
    · simp [h]
    · simp only [h, imp_false]
      exact (hm j).compl
  have me : MeasurableSet {x | ∃! i, P x i} := by
    change MeasurableSet {x | ∃ i, Q x i}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion mq
  apply measurable_to_countable'
  intro i
  have eq : (fun x => pick (P x)) ⁻¹' {i} =
      {x | Q x i} ∪ {x | ∃! j, P x j}ᶜ ∩ {x | (0:ℤ) = i} := by
    ext x
    change pick (P x) = i ↔ Q x i ∨ ¬(∃! j, P x j) ∧ (0:ℤ) = i
    by_cases h : ∃! j, P x j
    · simp only [h, not_true_eq_false, false_and, or_false]
      refine ⟨fun h' => ?_,fun hi => pick_eq h hi.1⟩
      rw [← h', pick, dite_eq_left h]
      exact ⟨h.exists.choose_spec,fun j hj => h.unique hj h.exists.choose_spec⟩
    · have hn : ¬Q x i := fun hi => h ⟨i,hi⟩
      simp [pick,h,hn]
  rw [eq]
  refine (mq i).union (me.compl.inter ?_)
  by_cases h : (0:ℤ) = i <;> simp [h]

namespace Line

variable {A : Type*} (len : A → ℝ)

/-- Left-closed convention at every endpoint, including time 0. -/
def index (p : State A) : ℤ :=
  pick (fun i => p.2 ∈ Ico (pos len p.1 i) (pos len p.1 (i+1)))

def change (i : ℤ) (p : State A) : State A :=
  (roll i p.1,p.2 - pos len p.1 i)

def center (p : State A) : State A := change len (index len p) p

def translate (s : ℝ) (p : State A) : State A := center len (p.1,p.2+s)

variable {len} {p : State A}

lemma index_eq (h : Good len p.1) {i : ℤ}
    (hi : p.2 ∈ Ico (pos len p.1 i) (pos len p.1 (i+1))) : index len p = i :=
  pick_eq (h.tile _) hi

lemma index_hit (h : Good len p.1) : p.2 ∈
    Ico (pos len p.1 (index len p)) (pos len p.1 (index len p + 1)) := by
  obtain ⟨i,hi,_⟩ := h.tile p.2
  rwa [index_eq h hi]

lemma center_valid (h : Good len p.1) : Valid len (center len p) := by
  have hi := index_hit (p := p) h
  refine ⟨h.roll _,?_⟩
  change p.2 - pos len p.1 (index len p) ∈ Ico 0 (len (p.1 (index len p + 0)))
  rw [add_zero]
  exact ⟨sub_nonneg.mpr hi.1, sub_lt_iff_lt_add'.mpr (by rw [← pos_succ]; exact hi.2)⟩

lemma center_id (h : Valid len p) : center len p = p := by
  have hi : index len p = 0 := index_eq h.1 (by simpa using h.2)
  simp [center,hi,change]

lemma change_add (p : State A) (n k : ℤ) :
    change len k (change len n p) = change len (n+k) p := by
  simp only [change,roll_add,pos_roll]
  congr 1
  abel

lemma center_change (h : Good len p.1) (n : ℤ) :
    center len (change len n p) = center len p := by
  have hi := index_hit (p := p) h
  have hj : index len (change len n p) = index len p - n := by
    apply index_eq (h.roll n)
    simp only [change,pos_roll,← add_assoc,add_sub_cancel,mem_Ico,sub_le_sub_iff_right,
      sub_lt_sub_iff_right]
    exact hi
  rw [center,hj,change_add,add_sub_cancel]
  rfl

lemma translate_center (h : Good len p.1) (s : ℝ) :
    translate len s (center len p) = translate len s p := by
  let q : State A := (p.1,p.2+s)
  have hm : ((center len p).1,(center len p).2+s) = change len (index len p) q := by
    simp only [center,change,q]
    congr 1
    abel
  rw [translate,hm]
  exact center_change (p := q) h _

lemma translate_add (h : Good len p.1) (s t : ℝ) :
    translate len t (translate len s p) = translate len (s+t) p := by
  change translate len t (center len (p.1,p.2+s)) = _
  rw [translate_center (p := (p.1,p.2+s)) h]
  simp only [translate, add_assoc]

lemma translate_point (h : Good len p.1) (i : ℤ) :
    translate len (point len p i) p = (roll i p.1,0) := by
  have hi : index len (p.1,p.2 + point len p i) = i := by
    apply index_eq (p := (p.1,p.2 + point len p i)) h
    simp only [point, add_sub_cancel, mem_Ico, le_refl, true_and]
    exact h.mono (by omega)
  rw [translate,center,hi]
  simp [change,point]

lemma shift_indices (p : State A) (s : ℝ) (i : ℤ) :
    point len (translate len s p) (i - index len (p.1,p.2+s)) = point len p i - s := by
  simp only [translate,center,change,point,pos_roll,add_sub_cancel]
  abel

variable [MeasurableSpace A]

lemma index_meas (hl : Measurable len) : Measurable (index len) := by
  apply pick_meas
  intro i
  exact (measurableSet_le ((pos_meas hl i).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd ((pos_meas hl (i+1)).comp measurable_fst))

lemma center_meas (hl : Measurable len) : Measurable (center len) := by
  have m : Measurable (fun p : State A × ℤ => change len p.2 p.1) :=
    measurable_from_prod_countable_left fun i => ((roll_meas i).comp measurable_fst).prodMk
      (measurable_snd.sub ((pos_meas hl i).comp measurable_fst))
  exact m.comp (measurable_id.prodMk (index_meas hl))

def system (hl : Measurable len) : Points (State A) where
  shift := translate len
  atIndex := point len
  shift_meas := (center_meas hl).comp
    (measurable_snd.fst.prodMk (measurable_snd.snd.add measurable_fst))
  point_meas := point_meas hl

theorem equivariant (hl : Measurable len) {P : Measure (State A)}
    (hv : ∀ᵐ p ∂P, Valid len p) : (system hl).Equivariant P := by
  filter_upwards [hv] with p hp
  refine ⟨translate_add hp.1,?_,fun s => ?_⟩
  · change translate len 0 p = p
    simpa [translate] using center_id hp
  · exact ⟨Equiv.subRight _,shift_indices p s⟩

end Line
end RenewalSymmetry.Palm
