module

public import OscillationContinuity
public import CloudStandard

@[expose] public section

/-!
# A pointwise equivariant limit for sequences of eventually constant thinning decisions
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical ENNReal Topology symmDiff
noncomputable section
namespace EquivariantThinning.Retention

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  {G : Set (S ≃ᵐ S)} {T : ℕ → Cloud S → Cloud S} {C : Cloud S} {n : ℕ}

def fixed (T : ℕ → Cloud S → Cloud S) (C : Cloud S) (n : ℕ) :=
  ∀ j, T (n+j) C = T n C

def settle (T : ℕ → Cloud S → Cloud S) (C : Cloud S) : Cloud S :=
  if h : ∃ n, fixed T C n then T h.choose C else ∅

omit [MeasurableSpace S] [StandardBorelSpace S] in
lemma settled (e : fixed T C n) : settle T C = T n C := by
  have v : ∃ n, fixed T C n := ⟨n,e⟩
  rw [settle,dite_eq_left v,← v.choose_spec n,Nat.add_comm, e _]

omit [MeasurableSpace S] [StandardBorelSpace S] in
lemma fixed_of_adjacent (e : ∀ᶠ n in atTop, T n C = T (n+1) C) :
    ∀ᶠ n in atTop, settle T C = T n C := by
  obtain ⟨N,p⟩ := eventually_atTop.mp e
  filter_upwards [eventually_ge_atTop N] with n h
  apply settled
  intro j
  induction j with
  | zero => rfl
  | succ j v => exact (p (n+j) (by omega)).symm.trans v

lemma fixed_meas (t : ∀ n, Measurable (T n)) (n : ℕ) :
    MeasurableSet {C | fixed T C n} := by
  have e : {C | fixed T C n} = ⋂ j, {C | T (n+j) C = T n C} := by ext; simp [fixed]
  rw [e]
  exact MeasurableSet.iInter fun _ => measurableSet_eq_fun (t _) (t _)

lemma settle_meas (t : ∀ n, Measurable (T n)) : Measurable (settle T) := by
  intro A m
  let F := fun n => {C | fixed T C n}
  have e : settle T ⁻¹' A = (⋃ n, F n ∩ T n ⁻¹' A) ∪
      ((⋃ n, F n)ᶜ ∩ (fun _ : Cloud S => (∅:Cloud S)) ⁻¹' A) := by
    ext C
    simp only [F,mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion,mem_ofPred_eq]
    constructor
    · intro p
      by_cases h : ∃ n, fixed T C n
      · obtain ⟨n,y⟩ := h
        exact Or.inl ⟨n,y,settled y ▸ p⟩
      · rw [settle,dite_eq_right h] at p
        exact Or.inr ⟨h,p⟩
    · rintro (⟨n,h,y⟩ | ⟨h,y⟩)
      · rwa [settled h]
      · rwa [settle,dite_eq_right h]
  rw [e]
  exact (MeasurableSet.iUnion fun n => (fixed_meas t n).inter (t n m)).union
    ((MeasurableSet.iUnion (fixed_meas t)).compl.inter (measurable_const m))

theorem settle_thinning (t : ∀ n, Thinning G (T n)) : Thinning G (settle T) := by
  refine ⟨settle_meas (fun n => (t n).meas),fun C => ?_,fun g h C => ?_⟩
  · unfold settle
    split
    · exact (t _).sub _
    · exact IIDCloud.empty_subset _
  · have p (n) : fixed T (C.move g) n ↔ fixed T C n := by
      simp only [fixed,fun j => (t j).equiv g h C,(Pair.move_inj g).eq_iff]
    by_cases v : ∃ n, fixed T C n
    · obtain ⟨n,q⟩ := v
      rw [settled ((p n).mpr q),settled q,(t n).equiv g h C]
    · have u : ¬ ∃ n, fixed T (C.move g) n := by simpa only [p] using v
      rw [settle,dite_eq_right u,settle,dite_eq_right v,move_empty]

end EquivariantThinning.Retention
