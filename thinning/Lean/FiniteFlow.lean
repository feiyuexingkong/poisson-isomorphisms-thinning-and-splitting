module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite transportation with permitted destinations

A quadratic minimizer exists on the compact set of nonnegative
allocations. At a minimizer no positive entry can be moved within
a row to a permitted destination with a strictly smaller excess.
The cut formula follows in FlowCuts.
-/
open Set
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Flow

variable {R I : Type*} [Fintype R] [Fintype I]
variable {p : R → ℝ} {A : R → I → Prop} {M : R → I → ℝ}
variable {q : I → ℝ} {r : R} {i j : I} {d : ℝ}

structure Allocation (p : R → ℝ) (A : R → I → Prop) (M : R → I → ℝ) : Prop where
  nonneg : ∀ r i, 0 ≤ M r i
  row : ∀ r, ∑ i, M r i = p r
  forbid : ∀ r i, ¬ A r i → M r i = 0

def load (M : R → I → ℝ) (i : I) := ∑ r, M r i

def excess (M : R → I → ℝ) (q : I → ℝ) (i : I) := load M i - q i

def energy (q : I → ℝ) (M : R → I → ℝ) := ∑ i, excess M q i ^ 2

omit [Fintype R] in
lemma Allocation.bound (h : Allocation p A M) (r : R) (i : I) : M r i ≤ p r := by
  rw [← h.row r]
  exact Finset.single_le_sum (f := M r) (fun j _ => h.nonneg r j) (Finset.mem_univ i)

omit [Fintype R] in
lemma exists_allocation (hp : ∀ r, 0 ≤ p r) (ha : ∀ r, ∃ i, A r i) :
    ∃ M, Allocation p A M := by
  choose f hf using ha
  refine ⟨fun r i => if f r = i then p r else 0,?_,?_,?_⟩
  · intro r i
    split
    · exact hp _
    · exact le_rfl
  · intro r
    simp
  · intro r i h
    exact ite_eq_right (show f r ≠ i from fun e => h (e ▸ hf r))

omit [Fintype R] in
lemma closed_allocations (p : R → ℝ) (A : R → I → Prop) :
    IsClosed {M | Allocation p A M} := by
  have coord (r : R) (i : I) : Continuous (fun M : R → I → ℝ => M r i) :=
    (continuous_apply i).comp (continuous_apply r)
  have e : {M | Allocation p A M} =
      (⋂ r, ⋂ i, {M : R → I → ℝ | 0 ≤ M r i}) ∩
      (⋂ r, {M | ∑ i, M r i = p r}) ∩
      (⋂ r, ⋂ i, ⋂ _ : ¬A r i, {M | M r i = 0}) := by
    ext M
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
    exact ⟨fun h => ⟨⟨h.nonneg,h.row⟩,h.forbid⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [e]
  exact ((isClosed_iInter fun r => isClosed_iInter fun i =>
      isClosed_le continuous_const (coord r i)).inter
    (isClosed_iInter fun r => isClosed_eq
      (continuous_finsetSum _ (fun i _ => coord r i)) continuous_const)).inter
    (isClosed_iInter fun r => isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_eq (coord r i) continuous_const)

omit [Fintype R] in
lemma compact_allocations (p : R → ℝ) (A : R → I → Prop) :
    IsCompact {M | Allocation p A M} := by
  refine (isCompact_Icc (a := fun _ : R => fun _ : I => (0:ℝ)) (b := fun r _ => p r)).of_isClosed_subset
    (closed_allocations p A) ?_
  intro M h
  have b : Allocation p A M := h
  exact ⟨b.nonneg,b.bound⟩

lemma energy_continuous (q : I → ℝ) : Continuous (energy (R := R) q) := by
  refine continuous_finsetSum _ fun i _ => Continuous.pow (Continuous.sub ?_ continuous_const) _
  exact continuous_finsetSum _ fun r _ => (continuous_apply i).comp (continuous_apply r)

def shift (i j : I) (d : ℝ) (l : I) :=
  (if j = l then d else 0) - (if i = l then d else 0)

def reroute (M : R → I → ℝ) (r : R) (i j : I) (d : ℝ) (u : R) (l : I) :=
  M u l + if r = u then shift i j d l else 0

omit [Fintype R] in
lemma Allocation.reroute (h : Allocation p A M) (hj : A r j) (d0 : 0 ≤ d) (di : d ≤ M r i) :
    Allocation p A (Flow.reroute M r i j d) := by
  constructor
  · intro u l
    by_cases hr : r = u
    · subst u
      by_cases hi : i = l
      · subst l
        simp only [Flow.reroute,shift,ite_true]
        split <;> linarith
      · simp only [Flow.reroute,shift,ite_true,ite_eq_right hi,sub_zero]
        split <;> linarith [h.nonneg r l]
    · simpa only [Flow.reroute,ite_eq_right hr,add_zero] using h.nonneg u l
  · intro u
    by_cases hr : r = u
    · subst u
      simp [Flow.reroute,shift,Finset.sum_add_distrib,Finset.sum_sub_distrib,h.row]
    · simp only [Flow.reroute,ite_eq_right hr,add_zero,h.row]
  · intro u l hl
    by_cases hr : r = u
    · subst u
      have ne : j ≠ l := fun e => hl (e ▸ hj)
      rw [Flow.reroute,h.forbid r l hl,ite_eq_left rfl,shift,ite_eq_right ne]
      split
      · rename_i e
        subst l
        rw [h.forbid _ _ hl] at di
        simp [le_antisymm di d0]
      · ring
    · simp only [Flow.reroute,ite_eq_right hr,add_zero,h.forbid u l hl]

omit [Fintype I] in
lemma excess_reroute (M : R → I → ℝ) (q : I → ℝ) (r : R) (i j l : I) (d : ℝ) :
    excess (reroute M r i j d) q l = excess M q l + shift i j d l := by
  simp [excess,load,reroute,Finset.sum_add_distrib]
  ring

lemma energy_reroute (M : R → I → ℝ) (q : I → ℝ) (r : R) (d : ℝ) (ne : i ≠ j) :
    energy q (reroute M r i j d) =
      energy q M + 2 * d * (d - (excess M q i - excess M q j)) := by
  have h (l : I) : excess (reroute M r i j d) q l ^ 2 = excess M q l ^ 2 +
      (if j = l then 2*d*excess M q j + d^2 else 0) +
      (if i = l then -2*d*excess M q i + d^2 else 0) := by
    rw [excess_reroute,shift]
    by_cases hi : i = l
    · subst l
      simp only [ite_eq_right ne.symm,ite_true]
      ring
    by_cases hj : j = l
    · subst l
      simp only [ite_eq_right hi,ite_true]
      ring
    simp [hi,hj]
  simp only [energy,h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

def Balanced (A : R → I → Prop) (q : I → ℝ) (M : R → I → ℝ) :=
  ∀ r i j, 0 < M r i → A r j → excess M q i ≤ excess M q j

theorem balanced_exists (hp : ∀ r, 0 ≤ p r) (ha : ∀ r, ∃ i, A r i) (q : I → ℝ) :
    ∃ M, Allocation p A M ∧ Balanced A q M := by
  obtain ⟨M,hM,minM⟩ := (compact_allocations p A).exists_isMinOn
    (exists_allocation hp ha) (energy_continuous q).continuousOn
  refine ⟨M,hM,?_⟩
  intro r i j pos hj
  by_contra! lt
  have ne : i ≠ j := fun e => lt.ne (congrArg _ e.symm)
  let d := min (M r i) ((excess M q i - excess M q j) / 2)
  have d0 : 0 < d := lt_min pos (half_pos (sub_pos.mpr lt))
  have di : d ≤ M r i := min_le_left _ _
  have d1 : d - (excess M q i - excess M q j) < 0 := by
    have e : d ≤ (excess M q i - excess M q j) / 2 := min_le_right _ _
    linarith
  have b : Allocation p A M := hM
  have h : energy q M ≤ energy q (reroute M r i j d) := minM (b.reroute hj d0.le di)
  rw [energy_reroute _ _ _ _ ne] at h
  linarith only [h,mul_neg_of_pos_of_neg (show 0 < 2*d by positivity) d1]

end Flow
end EquivariantThinning
