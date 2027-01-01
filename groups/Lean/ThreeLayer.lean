module

public import ThreeRow

@[expose] public section

/-!
# Marked assignments on every input size

Each nonempty decision stratum uses its own bisection seed. Only a
proper list of positions is required for any marked marginal.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal
noncomputable section
namespace PoissonGroups
namespace Three

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}
  {G : Set (S ≃ᵐ S)} {a b c : ℝ} {n m : ℕ}

structure Layer (ν : Measure S) (G : Set (S ≃ᵐ S)) (T : Plan a b c m) (n : ℕ) where
  rule : Tuple S n → Output S
  meas : Measurable rule
  partition : ∀ x, Partition (sample x) (rule x)
  labels : ∀ π x, rule (perm π x) = rule x
  equiv : ∀ g ∈ G, ∀ x, rule (g ∘ x) = transport g (rule x)
  left : RowLaw T ν ν first (Prod.fst ∘ rule)
  middle : RowLaw T ν (ν.prod unitLaw) second (fun x => (rule x).2.1)
  right : RowLaw T ν (ν.prod unitLaw) third (fun x => (rule x).2.2)

variable [StandardBorelSpace S] (T : Plan a b c m)

lemma small_layer [IsProbabilityMeasure ν] (hn : n ≤ m) : Nonempty (Layer ν G T n) := by
  have e (j : T.Menu n) : j.val = (n,0,0) :=
    (T.low _ j.property.2 (j.property.1.le.trans hn)).trans
      (by rw [j.property.1])
  refine ⟨⟨intact,intact_meas,partition_intact,?_,?_,?_,?_,?_⟩⟩
  · intro π x
    simp only [intact,sample_perm]
  · exact fun g _ x => intact_move g x
  · intro U _
    have s (j : T.Menu n) : first j.val = n := congrArg Prod.fst (e j)
    rw [← T.sum n,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [s j]
    rfl
  · intro U _
    have s (j : T.Menu n) : second j.val = 0 := congrArg second (e j)
    rw [← T.sum n,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [s j]
    have z : (sample (S := S × ℝ) (n := 0)) = fun _ => ∅ := funext sample_empty
    rw [z]
    by_cases h : (∅ : Cloud (S × ℝ)) ∈ U <;> simp [intact,h,measureReal_def]
  intro U _
  have s (j : T.Menu n) : third j.val = 0 := congrArg third (e j)
  rw [← T.sum n,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [s j]
  have z : (sample (S := S × ℝ) (n := 0)) = fun _ => ∅ := funext sample_empty
  rw [z]
  by_cases h : (∅ : Cloud (S × ℝ)) ∈ U <;> simp [intact,h,measureReal_def]

variable [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma large_layer (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (ha : 0 < a+(b+c))
    (hn : m < n) (C : OrderCode ν G n) : Nonempty (Layer ν G T n) := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hn)⟩
  obtain ⟨D,flat,u,seed⟩ := flat_decision C hG (fun j => (fee_pos ha j).le)
    (total_fee T ha n)
  let V (j : T.Menu n) (x : Tuple S n) := assignment j.property.1 x (u j x)
  have mv (j) : Measurable (V j) := assignment_meas _ (seed j).meas
  have pr (j : T.Menu n) : first j.val < n ∧ second j.val < n ∧ third j.val < n := by
    have p := T.proper _ j.property.2 (hn.trans_eq j.property.1.symm)
    unfold Proper at p
    rwa [j.property.1] at p
  refine ⟨⟨D.select V intact,D.select_meas V intact mv intact_meas,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    by_cases h : x ∈ D.live
    · obtain ⟨j,π,hj⟩ := h.2
      rw [D.select_on V intact h.1 hj,← sample_perm π x]
      exact partition_assignment _ (h.1.comp π.injective) _
    rw [D.select_off V intact h]
    exact partition_intact x
  · exact D.select_labels V intact fun π x => by simp [intact,sample_perm]
  · intro g hg
    apply D.select_move V intact g hg _ (intact_move g)
    intro j x
    have e : u j (g ∘ x) = u j x := (seed j).stable g hg x
    unfold V
    rw [e]
    exact assignment_move _ _ _ _
  · apply large_output (D := D) ha V mv first Prod.fst measurable_fst
      (fun j x => x ∘ onePort j.property.1) (fun _ => proj_meas _) _ (fun _ _ => rfl)
    exact fun j => flat.proj _ (pr j).1 j
  · apply large_output (D := D) ha V mv second (fun y => y.2.1) measurable_snd.fst
      (fun j x => Marked.attach (x ∘ twoPort j.property.1,u j x))
      (fun j => Marked.measurable_attach.comp ((proj_meas _).prodMk (seed j).meas))
      _ (fun _ _ => rfl)
    exact fun j => flat.marked _ (pr j).2.1 (seed j)
  apply large_output (D := D) ha V mv third (fun y => y.2.2) measurable_snd.snd
    (fun j x => Marked.attach (x ∘ threePort j.property.1,u j x))
    (fun j => Marked.measurable_attach.comp ((proj_meas _).prodMk (seed j).meas))
    _ (fun _ _ => rfl)
  exact fun j => flat.marked _ (pr j).2.2 (seed j)

end Three
end PoissonGroups
