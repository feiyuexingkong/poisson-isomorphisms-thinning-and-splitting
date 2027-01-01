module

public import TrialLow

@[expose] public section

/-! # Retaining the support of every assignment in a purified layer -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n : ℕ} {P : ℝ}

theorem supported [StandardBorelSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] [NeZero n] (W : Batch S n P) :
    ∃ D : Decision ν ∅ n (Slot n), Implements W D ∧
      ∀ k π x, x ∈ D.D k π → 0 < W.w k (perm π x) := by
  let C := plainCode ν n
  let w := W.weights
  have stable (u : Slot n × Perm n) : Invariant ∅ (localWeight C w u) := by
    intro g hg
    exact False.elim hg
  have pos (u : Slot n × Perm n) (x : Tuple S n) : 0 ≤ localWeight C w u x :=
    mul_nonneg (hit_bounds _ _).1 (w.nonneg _ _)
  obtain ⟨D,md,sd,sub,unique,positive,law⟩ :=
    finite_decisions (fun _ hg _ => False.elim hg) C.meas C.diffuse C.stable
      (chart C) (localWeight C w) (localWeight_meas C w) stable pos (localWeight_total C w)
  let R : ChartDecision C w :=
    ⟨D,md,sd,sub,unique,fun u f hf => law u f hf.1 hf.2.2 ⟨1,hf.2.1⟩⟩
  refine ⟨R.decision,⟨?_⟩,?_⟩
  · intro k π f hf
    change num n*P*(∫ x, hit (R.event k π) x * f x ∂iid ν n) = _
    rw [R.event_law _ _ _ hf]
    simp only [w,Batch.weights,div_mul_eq_mul_div,integral_div,
      mul_div_cancel₀ _ (mul_pos (num_pos n) W.pos).ne']
  · rintro k π x ⟨τ,v⟩
    have q := positive (k,τ⁻¹*π) (perm τ x) v
    simp only [localWeight,w,Batch.weights,perm_mul,mul_inv_cancel_left] at q
    have z := pos_of_mul_pos_right q (hit_bounds _ _).1
    simpa only [zero_mul] using (lt_div_iff₀ (mul_pos (num_pos n) W.pos)).mp z

variable [IsProbabilityMeasure ν] {D : Decision ν ∅ n (Slot n)}

omit [IsProbabilityMeasure ν] in
lemma event_complement {k j : Slot n} (ne : j ≠ k)
    (cover : ∀ i π x, x ∈ D.D i π → i = k ∨ i = j) :
    ∀ᵐ x ∂iid ν n, hit (D.event j) x = 1 - hit (D.event k) x := by
  filter_upwards [D.cover] with x hx
  obtain ⟨i,π,hπ⟩ := hx
  rcases cover _ _ _ hπ with rfl|rfl
  · have v : x ∉ D.event j := by
      rintro ⟨τ,hτ⟩
      exact ne (D.unique _ _ _ _ _ hτ hπ).1
    simp [hit,v,show x ∈ D.event _ from ⟨π,hπ⟩]
  · have v : x ∉ D.event k := by
      rintro ⟨τ,hτ⟩
      exact ne (D.unique _ _ _ _ _ hπ hτ).1
    simp [hit,v,show x ∈ D.event _ from ⟨π,hπ⟩]

lemma event_const (h : ∀ᵐ x ∂iid ν n, hit (D.event (terminal n).all) x =
    1 - hit (D.event (initial n).all) x)
    [MeasurableEq S] {U : Set (Cloud S)} (hu : MeasurableSet U) :
    D.cell (terminal n) U (terminal n).all =
      base ν U n - D.cell (initial n) U (initial n).all := by
  rw [D.cell_all _ _ hu,D.cell_all _ _ hu,PoissonGroups.base]
  have v := integral_bdd_mul (μ := iid ν n) (hit_meas (D.event_meas (initial n).all))
    (hit_norm _) (score_meas hu) (fun _ => score_bound U _)
  rw [← integral_sub (EquivariantThinning.Boxes.int_bdd (score_meas hu)
    (fun _ => score_bound U _)) v]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx,sub_mul,one_mul]

lemma Implements.invariant_weight {W : Batch S n P} (h : Implements W D) (k : Slot n)
    (u : Tuple S n → ℝ) (hu : ∀ π x, W.w k (perm π x) = u x)
    (f : Tuple S n → ℝ) (hf : f ∈ Tests (Fin n) S) :
    P * (∫ x, hit (D.event k) x * f x ∂iid ν n) =
      ∫ x, u x * f x ∂iid ν n := by
  have it (π : Perm n) (_ : π ∈ Finset.univ) :
      Integrable (fun x => hit (D.D k π) x * f x) (iid ν n) :=
    integral_bdd_mul (hit_meas (D.meas _ _)) (hit_norm _) hf.1 hf.2.1
  simp_rw [D.event_sum,Finset.sum_mul]
  rw [integral_finsetSum _ it]
  have eq (π : Perm n) : num n * P * (∫ x, hit (D.D k π) x * f x ∂iid ν n) =
      ∫ x, u x * f x ∂iid ν n := by rw [h.law k π f hf]; simp only [hu]
  apply mul_left_cancel₀ (num_pos n).ne'
  rw [← mul_assoc,Finset.mul_sum]
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl

end Trial
end FinitePoissonSplitting
