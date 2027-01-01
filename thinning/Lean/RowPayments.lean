module

public import TwoFresh

@[expose] public section

/-!
# Delivering a target with whole input rows and fractional marked deletions
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

def Allowed (a : ℝ) (y z : I → ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ((c = CircleRows.weight a z ∧ ∀ i, y i = 0 ∨ z i = y i) ∨
    (c ≤ CircleRows.weight a z ∧ ∃ i, 0 < y i ∧ z = duplicate y i))

def Payment (a : ℝ) (y : I → ℕ) (w : ℝ) (S : Set (I → ℕ)) : Prop :=
  ∃ f : (I → ℕ) → ℝ, HasSum f w ∧ ∀ z, f z ≠ 0 → z ∈ S ∧ Allowed a y z (f z)

namespace Payment

variable {y z : I → ℕ} {x w : ℝ} {S T V : Set (I → ℕ)}

lemma widen (s : Payment a y w S) (h : S ⊆ T) : Payment a y w T := by
  obtain ⟨f,q,k⟩ := s
  exact ⟨f,q,fun z e => ⟨h (k z e).1,(k z e).2⟩⟩

lemma add (p : Payment a y x S) (q : Payment a y w T)
    (h : Disjoint S T) : Payment a y (x+w) (S ∪ T) := by
  obtain ⟨f,s,r⟩ := p
  obtain ⟨g,t,u⟩ := q
  refine ⟨_,s.add t,?_⟩
  intro z e
  by_cases k : f z = 0
  · simp only [k,zero_add] at e ⊢
    exact ⟨Or.inr (u z e).1,(u z e).2⟩
  have l : g z = 0 := by
    by_contra c
    exact disjoint_left.mp h (r z k).1 (u z c).1
  rw [l,add_zero]
  exact ⟨Or.inl (r z k).1,(r z k).2⟩

lemma cut {i : I} (p : 0 < y i) (v : z = duplicate y i)
    (l : 0 ≤ x) (u : x ≤ CircleRows.weight a z) : Payment a y x {z} := by
  refine ⟨_,hasSum_ite_eq z x,fun j e => ?_⟩
  by_cases t : j = z
  · subst j
    rw [ite_eq_left rfl]
    exact ⟨rfl,l,Or.inr ⟨u,i,p,v⟩⟩
  exact (e (ite_eq_right t)).elim

lemma whole (l : 0 ≤ a) (f : Fin d → I → ℕ) (u : Function.Injective f)
    (m : ∀ t, CircleRows.weight a (f t) = x)
    (h : ∀ t i, y i = 0 ∨ f t i = y i) : Payment a y (d*x) (range f) := by
  let g : Fin d → ℝ := fun _ => x
  have e := hasSum_fintype g
  simp only [g,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  refine ⟨_,(hasSum_extend_zero u (f := g)).mpr e,?_⟩
  intro z t
  by_cases s : z ∈ range f
  · obtain ⟨i,rfl⟩ := s
    rw [u.extend_apply]
    have p : 0 ≤ x := (weight_nonneg l (f i)).trans_eq (m i)
    exact ⟨⟨i,rfl⟩,p,Or.inl ⟨(m i).symm,h i⟩⟩
  exact (t (Function.extend_apply' _ _ _ s)).elim

end Payment

end EquivariantThinning.Tori.Large
