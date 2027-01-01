module

public import ReserveLayers

@[expose] public section

/-!
# A support-dependent choice avoiding the added labels' target set
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Rounding

variable {I X : Type*} [Fintype I] [Fintype X]

def Stamp (E : ∀ r, Extra I r) (A C : Finset I) : Prop :=
  ∃ (r : ℕ) (_ : 2 ≤ r) (s : Layer I r) (i : Fin (quota (Fintype.card I) r)),
    A = s.val ∧ C = ((E r).pick s i).val

variable {E : ∀ r, Extra I r} {A B C : Finset I}

lemma Stamp.unique (u : Stamp E A C) (v : Stamp E B C) : A = B := by
  obtain ⟨r,_,s,i,rfl,rfl⟩ := u
  obtain ⟨k,_,t,q,rfl,e⟩ := v
  have h : r+2 = k+2 := by rw [← size ((E r).pick s i),e,size]
  obtain rfl : r = k := Nat.add_right_cancel h
  rw [((E r).unique _ _ _ _ (Subtype.ext e)).1]

lemma Stamp.props (u : Stamp E A C) : 2 ≤ A.card ∧ A ⊆ C ∧ C.card = A.card + 2 := by
  obtain ⟨r,l,s,i,rfl,rfl⟩ := u
  rw [size,size]
  exact ⟨l,(E r).contains s i,rfl⟩

lemma Stamp.outside (u : Stamp E A C) : ∃ i ∈ C, i ∉ A := by
  by_contra! h
  have b := Finset.card_le_card (show C ⊆ A from fun i v => h i v)
  have := u.props.2.2
  omega

structure Anchor (I : Type*) [Fintype I] where
  extra : ∀ r, Extra I r
  index : Finset I → I
  member : ∀ C, C.Nonempty → index C ∈ C
  balanced : ∀ i j, load (fun C : Layer I 3 => index C.val) i ≤
                    load (fun C : Layer I 3 => index C.val) j + 1
  outside : ∀ A C, Stamp extra A C → index C ∉ A

theorem anchor (I : Type*) [Fintype I] (h : 3 ≤ Fintype.card I) : Nonempty (Anchor I) := by
  obtain ⟨g,t,l⟩ := subsets I (by decide : 0 < 3) h
  let E := fun r => Classical.choice (extra I r)
  have p : 0 < Fintype.card I := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp p
  have q (C : Finset I) : ∃ j, (C.Nonempty → j ∈ C) ∧
      (∀ s : Layer I 3, C = s.val → j = g s) ∧
      (∀ A, Stamp E A C → j ∉ A) := by
    by_cases r : C.card = 3
    · let s : Layer I 3 := ⟨C,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,r⟩⟩
      refine ⟨g s,fun _ => t s,fun w e => congrArg g (Subtype.ext e),fun A v => ?_⟩
      obtain ⟨a,_,b⟩ := v.props
      omega
    have z (s : Layer I 3) : C ≠ s.val := fun e => r (e ▸ size s)
    by_cases u : ∃ A, Stamp E A C
    · obtain ⟨A,w⟩ := u
      obtain ⟨j,v,jA⟩ := w.outside
      exact ⟨j,fun _ => v,fun s e => (z s e).elim,fun B f => (w.unique f) ▸ jA⟩
    push Not at u
    by_cases b : C.Nonempty
    · exact ⟨b.choose,fun _ => b.choose_spec,fun s e => (z s e).elim,fun A f => (u A f).elim⟩
    exact ⟨i,fun d => (b d).elim,fun s e => (z s e).elim,fun A f => (u A f).elim⟩
  choose f m k o using q
  have e : (fun C : Layer I 3 => f C.val) = g := funext fun s => k _ s rfl
  exact ⟨E,f,m,by rw [e]; exact l,fun A C => o C A⟩

end EquivariantThinning.Tori.Rounding
