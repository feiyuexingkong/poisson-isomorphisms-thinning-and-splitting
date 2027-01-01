module

public import PairProfile

@[expose] public section

/-!
# Comparison of the full problem with the two-point problem

This comparison needs no invariant statistic. The lower estimate uses
events avoiding the retained singleton inputs. It does not assume that
the original thinning makes a constant decision there.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts Pair Necessity

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)}
variable {T : Cloud S → Cloud S} {p : Counts.Seq} {s t : ℝ} {B : Set (Cloud S)}

def limitPair (T : Cloud S → Cloud S) : LabelRule S 2 :=
  fun x => if (T (sample x)).card = 1 then T (sample x) else ∅

lemma limit_ok (ht : Thinning G T) : PairOutput G (limitPair T) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · exact Measurable.ite (measurableSet_eq_fun
      (measurable_card.comp (ht.meas.comp measurable_sample)) measurable_const)
      (ht.meas.comp measurable_sample) measurable_const
  · intro x
    unfold limitPair
    split
    · exact ht.sub _
    · exact empty_subset _
  · intro π x
    rw [limitPair,sample_perm,limitPair]
  · intro g hg x
    rw [limitPair,move_sample,ht.equiv g hg,card_move,limitPair]
    split <;> simp
  · intro x
    unfold limitPair
    split
    · rename_i h
      exact h.le
    · simp

def unretained (T : Cloud S → Cloud S) (B : Set (Cloud S)) :=
  {c ∈ B | c.card = 1 ∧ T c ≠ c}

lemma unretained_meas (ht : Thinning G T) (m : MeasurableSet B) :
    MeasurableSet (unretained T B) :=
  m.inter ((measurableSet_eq_fun measurable_card measurable_const).inter
    (measurableSet_eq_fun ht.meas measurable_id).compl)

omit [StandardBorelSpace S] in
lemma limit_le (ν : Measure S) [IsProbabilityMeasure ν] (T : Cloud S → Cloud S)
    (no : (∅ : Cloud S) ∉ B) :
    mass ν (limitPair T) B ≤ pointProb ν 2 (T ⁻¹' B) := by
  refine measureReal_mono ?_
  intro x hx
  simp only [mem_preimage,limitPair] at hx
  split at hx
  · exact hx
  · exact (no hx).elim

lemma exterior_supply (hp : Law p) (ht : Thinning G T) (m : MeasurableSet B) :
    (process ν p).real (T ⁻¹' unretained T B) ≤
      p 2 * mass ν (limitPair T) B + tail p 3 := by
  let A := T ⁻¹' unretained T B
  have ma : MeasurableSet A := (unretained_meas ht m).preimage ht.meas
  have z : pointProb ν 0 A = 0 := by
    refine point_empty ν ?_
    simp [A,unretained,ht.empty]
  have o : pointProb ν 1 A = 0 := by
    have e : single ⁻¹' A = ∅ := by
      ext x
      refine iff_of_false ?_ (by simp)
      intro h
      change T (single x) ∈ unretained T B at h
      have k : T (single x) = single x := eq_of_subset (ht.sub _) (by rw [h.2.1,card_single])
      have bad := h.2.2
      exact bad (congrArg T k)
    rw [pointProb_one ν ma,e]
    simp
  have b : pointProb ν 2 A ≤ mass ν (limitPair T) B := by
    refine measureReal_mono ?_
    intro x hx
    change T (sample x) ∈ unretained T B at hx
    rw [mem_preimage,limitPair,ite_eq_left hx.2.1]
    exact hx.1
  have h := process_upper ν hp ma 3
  simp only [before_succ,before_zero,z,o,mul_zero,zero_add] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left b (hp.nonneg 2)) le_rfl)

lemma exterior_deficit (hp : Law p) (ht : Thinning G T) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (m : MeasurableSet B) :
    s * pointProb ν 1 B - p 2 * mass ν (limitPair T) B ≤
      loss ν p (binary s) T + s * ν.real (kept T) + tail p 3 := by
  let A := unretained T B
  have ma : MeasurableSet A := unretained_meas ht m
  have no : (∅ : Cloud S) ∉ A := by simp [A,unretained]
  have sub : single ⁻¹' B ⊆ single ⁻¹' A ∪ kept T := by
    intro x hx
    by_cases k : x ∈ kept T
    · exact Or.inr k
    · exact Or.inl ⟨hx,card_single x,k⟩
  have a := mul_le_mul_of_nonneg_left ((measureReal_mono
    (μ := ν) sub).trans (measureReal_union_le _ _)) hs
  have b := test_loss_rev (ν := ν) hp (binary_law hs hs') ht ma
  have c : (process ν p).real (T ⁻¹' A) ≤ p 2 * mass ν (limitPair T) B + tail p 3 :=
    exterior_supply hp ht m
  rw [binary_noempty ν hs hs' ma no] at b
  rw [pointProb_one ν m]
  linarith only [a,b,c]

lemma raw_comparison (hp : Law p) (ht : Thinning G T) (pos : 0 < p 2)
    (lo : 0 ≤ t) (hi : t ≤ 1) :
    p 2 * pairBest ν G t ≤ loss ν p (binary (t * p 2)) T +
      (t * p 2) * ν.real (kept T) + tail p 3 := by
  let s := t * p 2
  have hs : 0 ≤ s := mul_nonneg lo pos.le
  have hs' : s ≤ 1 := (mul_le_of_le_one_left pos.le hi).trans (Law_le_one hp 2)
  have hf := limit_ok ht
  rw [mul_comm (p 2),← le_div_iff₀ pos]
  refine (pairBest_le hf).trans (pairLoss_le hf lo hi ?_)
  intro B m no
  rw [le_div_iff₀ pos,show |mass ν (limitPair T) B - t * pointProb ν 1 B| * p 2 =
      |(mass ν (limitPair T) B - t * pointProb ν 1 B) * p 2| by rw [abs_mul,abs_of_pos pos],abs_le]
  have de := exterior_deficit (ν := ν) hp ht hs hs' m
  have row := (mul_le_mul_of_nonneg_left (limit_le ν T no) pos.le).trans
    (row_bound ν hp (m.preimage ht.meas) 2)
  have test := test_loss (η := ν) hp (binary_law hs hs') ht m
  rw [binary_prob ν hs hs' m,point_empty ν no,mul_zero,zero_add] at test
  have u := mul_nonneg hs (show 0 ≤ ν.real (kept T) from measureReal_nonneg)
  have v := tail_nonneg hp 3
  unfold s at de test u
  constructor <;> linarith only [de,row,test,u,v]

theorem lower_comparison (hp : Law p) (ht : Thinning G T) (pos : 0 < p 2)
    (lo : 0 ≤ t) (hi : t ≤ 1) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (e : r * p 1 = t * p 2) :
    (1 - r) * (p 2 * pairBest ν G t - tail p 3) ≤ loss ν p (binary (t * p 2)) T := by
  have hs := mul_nonneg lo pos.le
  have hs' := (mul_le_of_le_one_left pos.le hi).trans (Law_le_one hp 2)
  have a := mul_le_mul_of_nonneg_left (raw_comparison (ν := ν) hp ht pos lo hi)
    (sub_nonneg.mpr r1)
  have b := mul_le_mul_of_nonneg_left (kept_test (ν := ν) hp ht hs hs') r0
  have c := congrArg (fun x => x * ν.real (kept T)) e
  linarith only [a,b,c]

theorem upper_comparison (hp : Law p) (pos : 0 < p 2) (lo : 0 ≤ t) (hi : t ≤ 1) :
    best ν G p (binary (t * p 2)) ≤ p 2 * pairBest ν G t := by
  have hs := mul_nonneg lo pos.le
  have hs' := (mul_le_of_le_one_left pos.le hi).trans (Law_le_one hp 2)
  rw [mul_comm (p 2) (pairBest ν G t),← div_le_iff₀ pos]
  refine le_pairBest fun f hf => ?_
  rw [div_le_iff₀ pos]
  have ht := assemble_thinning (pairRows_ok hf.1)
  refine (best_le ht).trans ?_
  have a := out_prob ν hp ht
  have b := process_probability ν (binary_law hs hs')
  refine dist_noempty ∅ fun B m no => ?_
  have e := pair_test (ν := ν) hf lo hi m
  rw [binary_prob ν lo hi m,point_empty ν no,mul_zero,zero_add] at e
  rw [binary_prob ν hs hs' m,point_empty ν no,mul_zero,zero_add,
    measureReal_def,Measure.map_apply ht.meas m]
  change |(process ν p).real (assemble (pairRows f) ⁻¹' B) - _| ≤ _
  rw [embedded_mass hp hf.1 m no,
    show p 2 * mass ν f B - t * p 2 * pointProb ν 1 B =
      (mass ν f B - t * pointProb ν 1 B) * p 2 by ring,
    abs_mul,abs_of_pos pos]
  exact mul_le_mul_of_nonneg_right e pos.le

end TV
end EquivariantThinning
