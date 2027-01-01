module

public import SeedRouting

@[expose] public section

/-!
# Nested finite sets of sites

A request is answered at the first level containing an eligible site.
If the minimum is tied we fall back to the requester. All definitions
remain equivariant on exceptional inputs.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I T : Type*}

structure Nest (I : Type*) where
  cell : I → ℕ → Finset I
  self : ∀ i k, i ∈ cell i k
  same : ∀ {i j k}, j ∈ cell i k → cell j k = cell i k
  mono : ∀ i, Monotone (cell i)
  cover : ∀ i j, ∃ k, j ∈ cell i k

theorem exists_default (p : ℕ → Prop) : ∃ k, p k ∨ ¬ ∃ j, p j := by
  by_cases h : ∃ j, p j
  · exact ⟨_,Or.inl h.choose_spec⟩
  exact ⟨0,Or.inr h⟩

open scoped Classical in
def seek (p : ℕ → Prop) : ℕ := Nat.find (exists_default p)

lemma request {p : ℕ → Prop} (h : ∃ j, p j) : p (seek p) := by
  classical
  exact (Nat.find_spec (exists_default p)).resolve_right (not_not.mpr h)

lemma seek_le {p : ℕ → Prop} {k : ℕ} (h : p k) : seek p ≤ k := by
  classical
  exact Nat.find_min' (exists_default p) (Or.inl h)

lemma seek_agree {p q : ℕ → Prop} {k : ℕ} (hp : p k)
    (e : ∀ j, j ≤ k → (p j ↔ q j)) : seek p = seek q := by
  have hq := (e k le_rfl).mp hp
  exact le_antisymm
    (seek_le ((e _ (seek_le hq)).mpr (request ⟨_,hq⟩)))
    (seek_le ((e _ (seek_le hp)).mp (request ⟨_,hp⟩)))

lemma seek_meas [MeasurableSpace T] {p : T → ℕ → Prop}
    (mp : ∀ k, MeasurableSet {t | p t k}) : Measurable (fun t => seek (p t)) := by
  classical
  have h (k) : MeasurableSet {t | p t k ∨ ¬ ∃ j, p t j} := by
    have e : {t | p t k ∨ ¬ ∃ j, p t j} =
        {t | p t k} ∪ (⋃ j, {t | p t j})ᶜ := by ext; simp
    rw [e]
    exact (mp k).union (MeasurableSet.iUnion mp).compl
  exact Measurable.find (f := fun k (_ : T) => k) (fun _ => measurable_const)
    h (fun t => exists_default (p t))

def Least (C : Finset I) (p : I → Prop) (s : I → ℝ) (j : I) :=
  j ∈ C ∧ p j ∧ ∀ k ∈ C, p k → k ≠ j → s j < s k

open scoped Classical in
def winner (d : I) (C : Finset I) (p : I → Prop) (s : I → ℝ) : I :=
  if h : ∃ j, Least C p s j then h.choose else d

variable {C D : Finset I} {p q : I → Prop} {s t : I → ℝ} {i j : I}

lemma Least.unique (hi : Least C p s i) (hj : Least C p s j) : i = j := by
  by_contra ne
  exact (hi.2.2 j hj.1 hj.2.1 (Ne.symm ne)).not_ge (hj.2.2 i hi.1 hi.2.1 ne).le

lemma Least.chosen (d : I) (hi : Least C p s i) : winner d C p s = i := by
  have h : ∃ j, Least C p s j := ⟨i,hi⟩
  rw [winner,dite_eq_left h]
  exact Least.unique h.choose_spec hi

lemma wins (d : I) (hp : ∃ i ∈ C, p i)
    (hs : ∀ i j, p i → p j → s i = s j → i = j) :
    Least C p s (winner d C p s) := by
  classical
  have ne : (C.filter p).Nonempty := by
    obtain ⟨i,hi,pi⟩ := hp
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,pi⟩⟩
  obtain ⟨i,hi,mi⟩ := Finset.exists_min_image (C.filter p) s ne
  obtain ⟨hi,pi⟩ := Finset.mem_filter.mp hi
  have w : Least C p s i := by
    refine ⟨hi,pi,fun j hj pj ne => ?_⟩
    exact lt_of_le_of_ne (mi j (Finset.mem_filter.mpr ⟨hj,pj⟩))
      (fun h => ne (hs _ _ pi pj h).symm)
  rw [w.chosen d]
  exact w

lemma winner_transport (e : I ≃ I) (d : I)
    (hc : ∀ k, e k ∈ D ↔ k ∈ C)
    (hp : ∀ k ∈ C, q (e k) ↔ p k)
    (hs : ∀ k ∈ C, p k → t (e k) = s k) :
    winner (e d) D q t = e (winner d C p s) := by
  have eq (k) : Least D q t (e k) ↔ Least C p s k := by
    constructor
    · rintro ⟨hk,pk,h⟩
      have a := (hc _).mp hk
      have b := (hp _ a).mp pk
      refine ⟨a,b,fun r ar br ne => ?_⟩
      rw [← hs _ a b,← hs _ ar br]
      exact h _ ((hc _).mpr ar) ((hp _ ar).mpr br) (e.injective.ne ne)
    rintro ⟨a,b,h⟩
    refine ⟨(hc _).mpr a,(hp _ a).mpr b,?_⟩
    intro r
    obtain ⟨l,rfl⟩ := e.surjective r
    intro hl pl ne
    have u := (hc _).mp hl
    have v := (hp _ u).mp pl
    rw [hs _ a b,hs _ u v]
    exact h _ u v (fun h => ne (congrArg e h))
  by_cases h : ∃ k, Least C p s k
  · obtain ⟨k,hk⟩ := h
    rw [hk.chosen d,((eq k).mpr hk).chosen]
  have h' : ¬ ∃ l, Least D q t l := by
    rintro ⟨l,hl⟩
    obtain ⟨k,rfl⟩ := e.surjective l
    exact h ⟨k,(eq _).mp hl⟩
  rw [winner,winner,dite_eq_right h,dite_eq_right h']

lemma winner_agree (d : I) (hp : ∀ k ∈ C, q k ↔ p k)
    (hs : ∀ k ∈ C, p k → t k = s k) :
    winner d C q t = winner d C p s :=
  winner_transport (Equiv.refl I) d (fun _ => Iff.rfl) hp hs

variable [MeasurableSpace T]

lemma winner_meas [Countable I] [MeasurableSpace I] (d : I) (C : Finset I)
    {p : T → I → Prop} {s : T → I → ℝ} (mp : ∀ i, MeasurableSet {a | p a i})
    (ms : ∀ i, Measurable (fun a => s a i)) :
    Measurable (fun a => winner d C (p a) (s a)) := by
  classical
  have ml (i) : MeasurableSet {a | Least C (p a) (s a) i} := by
    have eq : {a | Least C (p a) (s a) i} = {a : T | i ∈ C} ∩ {a | p a i} ∩
        ⋂ k ∈ C, ⋂ _ : k ≠ i, ({a | p a k}ᶜ ∪ {a | s a i < s a k}) := by
      ext
      simp only [Least,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_union,mem_compl_iff]
      grind
    rw [eq]
    exact ((MeasurableSet.const _).inter (mp i)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => (mp k).compl.union (measurableSet_lt (ms i) (ms k)))
  intro U _
  have e : (fun a => winner d C (p a) (s a)) ⁻¹' U =
      (⋃ i ∈ U, {a | Least C (p a) (s a) i}) ∪
        ((⋃ i, {a | Least C (p a) (s a) i})ᶜ ∩ {a : T | d ∈ U}) := by
    ext a
    simp only [mem_preimage,mem_union,mem_inter_iff,mem_iUnion,mem_ofPred_eq,mem_compl_iff]
    by_cases h : ∃ i, Least C (p a) (s a) i
    · obtain ⟨i,hi⟩ := h
      rw [hi.chosen d]
      exact ⟨fun hu => Or.inl ⟨i,hu,hi⟩,by
        rintro (⟨k,hk,e⟩|⟨ne,_⟩)
        · rwa [hi.unique e]
        exact (ne ⟨i,hi⟩).elim⟩
    rw [winner,dite_eq_right h]
    exact ⟨fun hu => Or.inr ⟨h,hu⟩,by
      rintro (⟨i,_,hi⟩|⟨_,hu⟩)
      · exact (h ⟨i,hi⟩).elim
      exact hu⟩
  rw [e]
  exact (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => ml i).union
    ((MeasurableSet.iUnion ml).compl.inter (MeasurableSet.const _))

end Binary
end PoissonGroups
