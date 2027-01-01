module

public import SubsetDemands

@[expose] public section

/-!
# Numbers of sublayers and superlayers at every label set
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Rounding

variable {I X : Type*} [Fintype I] [Fintype X]

variable {r j : ℕ}
local notation "m" => Fintype.card I

lemma lower_card (C : Finset I) (r : ℕ) :
    (Finset.univ.filter (fun s : Layer I r => s.val ⊆ C)).card = C.card.choose r := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun s _ => s.val) (fun s h => Finset.mem_powersetCard.mpr
    ⟨(Finset.mem_filter.mp h).2,size s⟩) (fun _ _ _ _ e => Subtype.ext e) ?_
  intro s h
  obtain ⟨p,q⟩ := Finset.mem_powersetCard.mp h
  exact ⟨⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,q⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,rfl⟩

lemma upper_card (A : Finset I) (h : A.card ≤ j) :
    (Finset.univ.filter (fun s : Layer I j => A ⊆ s.val)).card =
      (m - A.card).choose (j - A.card) := by
  have e : (Finset.univ \ A).card = m - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  rw [← e,← Finset.card_powersetCard]
  refine Finset.card_bij (fun s _ => s.val \ A) ?_ ?_ ?_
  · intro s t
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _),
      by rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp t).2,size]⟩
  · intro s hs t ht w
    apply Subtype.ext
    rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hs).2,w,
      Finset.sdiff_union_of_subset (Finset.mem_filter.mp ht).2]
  · intro s t
    obtain ⟨p,q⟩ := Finset.mem_powersetCard.mp t
    have d : Disjoint s A := Finset.disjoint_left.mpr fun _ i => (Finset.mem_sdiff.mp (p i)).2
    have k : (s ∪ A).card = j := by rw [Finset.card_union_of_disjoint d,q,Nat.sub_add_cancel h]
    refine ⟨⟨s ∪ A,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,k⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.subset_union_right⟩,?_⟩
    change (s ∪ A) \ A = s
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun u => u.1.resolve_right u.2,fun u => ⟨Or.inl u,Finset.disjoint_left.mp d u⟩⟩

def offer (j : ℕ) (d : ℕ) (s : Layer I r) (t : Layer I j) : ℝ :=
  if s.val ⊆ t.val then d / ((m-r).choose (j-r) : ℝ) else 0

lemma offer_sum (d : ℕ) (h : r ≤ j) (u : j ≤ m) (s : Layer I r) :
    ∑ t : Layer I j, offer j d s t = d := by
  have e := upper_card s.val ((size s).le.trans h)
  rw [size] at e
  have p : 0 < ((m-r).choose (j-r) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [show (∑ t : Layer I j, offer j d s t) =
      ∑ t : Layer I j, if s.val ⊆ t.val then d / ((m-r).choose (j-r) : ℝ) else 0 from rfl,
    ← Finset.sum_filter,Finset.sum_const,e,nsmul_eq_mul,mul_div_cancel₀ _ p.ne']

lemma offer_load (d : ℕ) (t : Layer I j) :
    ∑ s : Layer I r, offer j d s t =
      (j.choose r : ℝ) * (d / ((m-r).choose (j-r) : ℝ)) := by
  simp only [offer,← Finset.sum_filter,Finset.sum_const,lower_card,size,nsmul_eq_mul]

end EquivariantThinning.Tori.Rounding
