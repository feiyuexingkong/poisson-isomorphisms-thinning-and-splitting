module

public import ActiveBorel
public import RepairOutput

@[expose] public section

/-!
# Purifying finite distributions by an active omission or by a forced choice
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late
open Cube EquivariantThinning.Ordering Repair

variable {I S : Type*} [Fintype I] [MeasurableSpace S] {n : ℕ}
variable (F : Family I S)

variable {J : Type*} [Fintype J] {l : Fin n → I}

structure ChamberChoice (l : Fin n → I) (c : ℝ) (p : J → ℝ) (f : J → LabelRule S n)
    (g : LabelRule S n) : Prop where
  meas : Measurable g
  sub : ∀ x ∈ F.cell l, g x ⊆ sample x
  move : ∀ a ∈ F.G, ∀ x, g (a ∘ x) = (g x).move a
  law : ∀ B, MeasurableSet B → ∅ ∉ B →
    c * (iid F.law n).real (F.cell l ∩ g ⁻¹' B) =
    ∑ j, p j * (iid F.law n).real (F.cell l ∩ f j ⁻¹' B)

variable {F} {c : ℝ} {p : J → ℝ} {f : J → LabelRule S n}

lemma choose_blind [MeasurableEq S] (a : F.Arcs)
    (hc : 0 < c) (hp : ∀ j, 0 ≤ p j) (tot : ∑ j, p j = c)
    (fm : ∀ j, Measurable (f j))
    (fs : ∀ j, ∀ x ∈ F.cell l, f j x ⊆ sample x)
    (fi : ∀ j, ∀ a ∈ F.G, ∀ x, f j (a ∘ x) = (f j x).move a)
    (blind : ∀ j, 0 < p j → ∀ B, ∃ i, F.Active l i ∧ Blind i (f j ⁻¹' B)) :
    ∃ g, ChamberChoice F l c p f g := by
  obtain ⟨u,h⟩ := a.active_uniform l
  obtain ⟨A,un,m,r⟩ := Family.channels hc hp tot.le
  let U j := if 0 < p j then u ⁻¹' A j else ∅
  have t (j) {x} (h : x ∈ U j) : 0 < p j ∧ u x ∈ A j := by
    unfold U at h
    split at h
    · exact ⟨‹_›,h⟩
    · contradiction
  have e : UniqueCell U := fun x i j z v => un _ _ _ (t i z).2 (t j v).2
  have b (j) : MeasurableSet (U j) := by
    unfold U
    split
    · exact (m j).preimage h.meas
    · exact MeasurableSet.empty
  refine ⟨_,patch_meas e b fm ∅,?_,?_,?_⟩
  · intro x hx
    by_cases q : ∃ j, x ∈ U j
    · obtain ⟨j,q⟩ := q
      rw [patch_on e _ _ q]
      exact fs j x hx
    rw [patch_off _ _ q]
    exact empty_subset _
  · intro g hg x
    have w (j) : g ∘ x ∈ U j ↔ x ∈ U j := by
      unfold U
      split
      · rw [mem_preimage,mem_preimage,show u (g ∘ x) = u x from h.stable g hg x]
      · simp
    by_cases q : ∃ j, x ∈ U j
    · obtain ⟨j,q⟩ := q
      rw [patch_on e _ _ q,patch_on e _ _ ((w j).mpr q),fi j g hg]
    have v : ¬∃ j, g ∘ x ∈ U j := by simpa only [w] using q
    rw [patch_off _ _ q,patch_off _ _ v]
    exact (move_empty _).symm
  · intro B mb no
    let W j := F.cell l ∩ (U j ∩ f j ⁻¹' B)
    have dis : Pairwise (Function.onFun Disjoint W) := fun _ _ n =>
      disjoint_left.mpr fun _ a b => n (e _ _ _ a.2.1 b.2.1)
    have q : ((fun _ : Fin n → S => (∅ : Cloud S)) ⁻¹' B) = ∅ := by ext; simp [no]
    rw [patch_preimage e,q,inter_empty,union_empty,inter_iUnion,measureReal_iUnion_fintype dis
      (fun j => (F.cell_meas l).inter ((b j).inter (mb.preimage (fm j)))),Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases z : 0 < p j
    · obtain ⟨i,ei,d⟩ := blind j z B
      rw [show W j = F.cell l ∩ (u ⁻¹' A j ∩ f j ⁻¹' B) by simp only [W,U,ite_eq_left z],
        active_test h (m j) (mb.preimage (fm j)) ei d,← mul_assoc,r]
    simp [W,U,show p j = 0 from le_antisymm (not_lt.mp z) (hp j)]

lemma choose_fixed {d : LabelRule S n} (hp : ∀ j, 0 ≤ p j) (tot : ∑ j, p j = c)
    (fm : Measurable d) (fs : ∀ x ∈ F.cell l, d x ⊆ sample x)
    (fi : ∀ a ∈ F.G, ∀ x, d (a ∘ x) = (d x).move a)
    (fixed : ∀ j, 0 < p j → ∀ x ∈ F.cell l, f j x = d x) :
    ChamberChoice F l c p f d := by
  refine ⟨fm,fs,fi,fun B _ _ => ?_⟩
  rw [← tot,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rcases (hp j).eq_or_lt with z|z
  · rw [← z,zero_mul,zero_mul]
  have e : F.cell l ∩ f j ⁻¹' B = F.cell l ∩ d ⁻¹' B := by
    ext x
    simp only [mem_inter_iff,mem_preimage]
    exact and_congr_right fun h => by rw [fixed j z x h]
  rw [e]

end EquivariantThinning.Tori.Late
