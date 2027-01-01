module

public import CircleWinner
public import ThirdSupply

@[expose] public section

/-!
# The only all-circle list without a usable directed edge or cyclic label
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

open Necessity

def core (C : Cloud (X p)) := (D.model p).parts C none

def pure (p : ℕ) [Fact p.Prime] := {C : Cloud (X p) | 2 ≤ C.card ∧ (D.core C).card = 0}

def ordinary (p : ℕ) [Fact p.Prime] := D.pure p \ D.E p

lemma core_meas (p : ℕ) [Fact p.Prime] : Measurable (D.core (p := p)) :=
  (measurable_pi_apply none).comp (D.model p).parts_meas

lemma pure_meas (p : ℕ) [Fact p.Prime] : MeasurableSet (D.pure p) :=
  (measurableSet_le measurable_const measurable_card).inter
    (measurableSet_eq_fun (measurable_card.comp (D.core_meas p)) measurable_const)

lemma ordinary_meas (p : ℕ) [Fact p.Prime] : MeasurableSet (D.ordinary p) :=
  (D.pure_meas p).diff (D.E_meas p)

lemma E_pure : D.E p ⊆ D.pure p := fun C h =>
  ⟨(Fact.out : p.Prime).two_le.trans_eq (D.size_E h).symm,
    congrFun (show counts ((D.model p).parts C) = once from h) none⟩

lemma pure_avoid : D.pure p ⊆ avoid {x : X p | label x = none} := by
  intro C h x hx u
  have k : x ∈ (D.core C).pts := ((D.model p).mem_parts C _ x).mpr ⟨hx,u⟩
  rw [card_zero.mp h.2] at k
  exact Finset.notMem_empty _ k

lemma complete {x : Fin n → X p} (hx : Function.Injective x) (a : sample x ∈ D.pure p)
    (h : Function.Injective ((D.model p).labels x)) (s : p ≤ n) : sample x ∈ D.E p := by
  have v (i) : ∃ j, label (x i) = some j :=
    Option.ne_none_iff_exists'.mp (D.pure_avoid a _ ((mem_sample hx).mpr ⟨i,rfl⟩))
  choose f u using v
  have hf : Function.Injective f := fun i j e => h (show label (x i) = label (x j)
    by rw [u,u,e])
  have q : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,le_antisymm (Fintype.card_le_of_injective f hf)
      (by rw [Fintype.card_fin,ZMod.card]; exact s)⟩).2
  change counts ((D.model p).parts (sample x)) = once
  funext i
  cases i with
  | none => exact a.2
  | some j =>
    obtain ⟨k,rfl⟩ := q j
    apply Finset.card_eq_one.mpr
    refine ⟨x k,?_⟩
    ext y
    rw [(D.model p).mem_parts,mem_sample hx,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i,rfl⟩,b⟩
      exact congrArg x (h (b.trans (u k).symm))
    rintro rfl
    exact ⟨⟨k,rfl⟩,u k⟩

lemma valid_exists {x : Fin n → X p} (hx : Function.Injective x) (a : sample x ∈ D.ordinary p) :
    ∃ z, valid ((D.model p).labels x) z := by
  let l := (D.model p).labels x
  have t : 2 ≤ n := a.1.1.trans_eq (card_sample hx)
  have v : ∀ i, l i ≠ none := fun i =>
    D.pure_avoid a.1 _ ((mem_sample hx).mpr ⟨i,rfl⟩)
  by_cases h : Function.Injective l
  · have k : n < p := lt_of_not_ge (fun u => a.2 (D.complete hx a.1 h u))
    let i : Fin n := ⟨0,by omega⟩
    exact ⟨(i,i),v,rfl,iff_of_true rfl ⟨h,k⟩⟩
  obtain ⟨i,j,r,d⟩ := Function.not_injective_iff.mp h
  exact ⟨(i,j),v,r,iff_of_false d (fun g => h g.1)⟩

end Density
end EquivariantThinning.Tori.Late.Cycle
