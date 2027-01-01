module

public import TailWeights

@[expose] public section

/-!
# Matching an arbitrary prescribed obstruction

A positive finite head adjusts the total mass and squared mass after
the infinite tail has been chosen. Below the least head weight, the
subsum sets of the combined sequence and the tail coincide.
-/
open Set Filter
open scoped Topology Classical
noncomputable section
namespace EquivariantThinning
namespace Label

variable {I : Type*} [Fintype I] {u : I → ℝ} {v : ℕ → ℝ} {ε η τ : ℝ}

lemma joined_part (u : I → ℝ) (hv : Summable v) (A : Set (I ⊕ ℕ)) :
    part (Sum.elim u v) A = part u (Sum.inl ⁻¹' A) + part v (Sum.inr ⁻¹' A) := by
  have e : (A.indicator (Sum.elim u v) ∘ Sum.inr) = (Sum.inr ⁻¹' A).indicator v := by
    ext n
    simp [Set.indicator]
  have a : Summable (A.indicator (Sum.elim u v) ∘ Sum.inr) := by
    rw [e]; exact hv.indicator _
  rw [part,Summable.tsum_sum (hasSum_fintype _).summable a]
  simp [part,Set.indicator]

lemma joined_energy (u : I → ℝ) (hv : Summable (fun n => v n ^ 2)) :
    energy (Sum.elim u v) = energy u + energy v := by
  exact Summable.tsum_sum (f := fun i => Sum.elim u v i ^ 2) (hasSum_fintype _).summable hv

omit [Fintype I] in
lemma joined_weights (hu : ∀ i, 0 ≤ u i) (hs : HasSum u (1-ε)) (t : Tail ε η) :
    Weights (Sum.elim u t.w) := by
  refine ⟨?_,?_⟩
  · rintro (i|n)
    · exact hu _
    · exact (t.pos n).le
  · have h := HasSum.sum (f := Sum.elim u t.w) hs t.total
    rwa [sub_add_cancel] at h

lemma joined_lower (u : I → ℝ) (hv : Summable v) :
    subsums v ⊆ subsums (Sum.elim u v) := by
  rintro _ ⟨A,rfl⟩
  refine ⟨Sum.inr '' A,?_⟩
  rw [joined_part u hv]
  have e : Sum.inl ⁻¹' (Sum.inr '' A : Set (I ⊕ ℕ)) = ∅ := by ext; simp
  have f : Sum.inr ⁻¹' (Sum.inr '' A : Set (I ⊕ ℕ)) = A := by ext; simp
  simp [e,f,part]

lemma joined_upper (h : Weights (Sum.elim u v)) (hv : Summable v) {r : ℝ}
    (hr : ∀ i, r ≤ u i) {k : ℝ} (p : k ∈ subsums (Sum.elim u v)) (q : k < r) :
    k ∈ subsums v := by
  obtain ⟨A,rfl⟩ := p
  have e : Sum.inl ⁻¹' A = ∅ := by
    refine eq_empty_of_forall_notMem fun i hi => q.not_ge ?_
    exact (hr i).trans (h.le_part (i := Sum.inl i) hi)
  refine ⟨Sum.inr ⁻¹' A,?_⟩
  rw [joined_part u hv,e]
  simp [part]

lemma choose_tail_mass (h : 0 < τ) (k : τ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε^2 < τ ∧ ε < 1 ∧ τ < (1-ε)^2 := by
  let ε := min τ ((1-τ)/4)
  have a := lt_min h (show 0 < (1-τ)/4 by linarith)
  have b : ε ≤ τ := min_le_left _ _
  have c : ε ≤ (1-τ)/4 := min_le_right _ _
  exact ⟨ε,a,by nlinarith,b.trans_lt k,by nlinarith [sq_nonneg ε]⟩

theorem joined_exists (h : 0 < τ) (k : τ < 1) (a : 0 ≤ η) (b : η ≤ 1) :
    ∃ (ε : ℝ) (t : Tail ε η) (n : ℕ) (w : Fin (n+1) ⊕ ℕ → ℝ) (r : ℝ),
      0 < r ∧ Weights w ∧ energy w = τ ∧ subsums t.w ⊆ subsums w ∧
        ∀ k ∈ subsums w, k < r → k ∈ subsums t.w := by
  obtain ⟨ε,p,q,s,d⟩ := choose_tail_mass h k
  obtain ⟨t⟩ := tail_exists p a b
  have l := t.energy_bounds
  obtain ⟨n,u,r,pr,fr,hs,en⟩ := finite_head (sub_pos.mpr s)
    (show 0 < τ-energy t.w by linarith only [l.2,q]) (by linarith only [l.1,d])
  have hw := joined_weights (fun i => pr.le.trans (fr i)) hs t
  exact ⟨ε,t,n,_,r,pr,hw,by rw [joined_energy u t.squares,en,sub_add_cancel],
    joined_lower u t.total.summable,fun _ => joined_upper hw t.total.summable fr⟩

end Label
end EquivariantThinning
