module

public import RepairLemma
public import RowUniform

@[expose] public section

/-!
# Retaining the points named by an index subset
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late
open Cube EquivariantThinning.Ordering Repair

variable {I S : Type*} [Fintype I] [MeasurableSpace S] {n : ℕ}
variable (F : Family I S)

def indices (s : Rows n) : Fin s.val.card ↪o Fin n := s.val.orderEmbOfFin rfl

def kept (s : Rows n) (x : Fin n → S) : Cloud S := sample (x ∘ indices s)

lemma indices_mem (s : Rows n) (i : Fin s.val.card) : indices s i ∈ s.val :=
  Finset.orderEmbOfFin_mem _ _ _

lemma onto (s : Rows n) {i} (h : i ∈ s.val) : ∃ j, indices s j = i := by
  change i ∈ range (s.val.orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  exact h

omit [MeasurableSpace S] in
lemma mem_kept {x : Fin n → S} (hx : Function.Injective x) (s : Rows n) (a : S) :
    a ∈ (kept s x).pts ↔ ∃ i ∈ s.val, x i = a := by
  rw [kept,mem_sample (hx.comp (indices s).injective)]
  constructor
  · exact fun ⟨j,t⟩ => ⟨_,indices_mem s j,t⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,rfl⟩ := onto s hi
    exact ⟨j,rfl⟩

omit [MeasurableSpace S] in
lemma kept_subset {x : Fin n → S} (hx : Function.Injective x) (s : Rows n) :
    kept s x ⊆ sample x := by
  intro a ha
  obtain ⟨i,_,q⟩ := (mem_kept hx s a).mp ha
  exact (mem_sample hx).mpr ⟨_,q⟩

lemma kept_meas [MeasurableEq S] (s : Rows n) : Measurable (kept s (S := S)) :=
  measurable_sample.comp (Measurable.of_eval fun j => measurable_pi_apply (indices s j))

lemma kept_move (s : Rows n) (g : S ≃ᵐ S) (x : Fin n → S) :
    kept s (g ∘ x) = (kept s x).move g := move_sample _ _

omit [MeasurableSpace S] in
lemma kept_blind (s : Rows n) (π : P n) (B : Set (Cloud S)) {i}
    (h : π.symm i ∉ s.val) : Blind i ((kept s ∘ perm π) ⁻¹' B) := by
  intro x y e
  have q : perm π x ∘ indices s = perm π y ∘ indices s := by
    funext j
    apply e
    intro t
    apply h
    rw [← t,Equiv.symm_apply_apply]
    exact indices_mem _ _
  simp only [mem_preimage,Function.comp_apply,kept,q]

omit [MeasurableSpace S] in
lemma kept_perm {x : Fin n → S} (hx : Function.Injective x) (π : P n)
    {s t : Rows n} (h : ∀ i, i ∈ s.val ↔ π i ∈ t.val) :
    kept s (perm π x) = kept t x := by
  ext a
  rw [mem_kept (show Function.Injective (perm π x) from hx.comp π.injective),mem_kept hx]
  constructor
  · exact fun ⟨i,hi,q⟩ => ⟨_,(h i).mp hi,q⟩
  · rintro ⟨i,hi,q⟩
    obtain ⟨j,rfl⟩ := π.surjective i
    exact ⟨_,(h j).mpr hi,q⟩

variable [StandardBorelSpace S]

lemma iid_kept (ν : Measure S) [IsProbabilityMeasure ν] (s : Rows n) {B : Set (Cloud S)}
    (h : MeasurableSet B) :
    (iid ν n).real (kept s ⁻¹' B) = pointProb ν (Repair.size s) B :=
  (mp_proj ν (indices s).injective).measureReal_preimage
    (h.preimage measurable_sample).nullMeasurableSet

def event (B : Set (Cloud S)) (l : Fin n → I) (s : Rows n) :=
  (F.components l).real (kept s ⁻¹' B)

lemma projection {B : Set (Cloud S)} (h : MeasurableSet B) (l : Fin n → I) (s : Rows n) :
    event F B l s = (F.components (l ∘ indices s)).real (sample ⁻¹' B) :=
  (mp_project (fun i => F.comp (l i)) (indices s).injective).measureReal_preimage
    (h.preimage measurable_sample).nullMeasurableSet

end EquivariantThinning.Tori.Late
