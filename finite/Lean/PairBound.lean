module

public import PairForced

@[expose] public section

/-! # The total variation obstruction for the two-size model -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {p : ℝ}
    {F G : Cloud S → Cloud S} {U : Set (Cloud S)}

omit [MeasurableSpace S] in
lemma subpair {x : Tuple S 3} (hx : Injective x) {c : Cloud S}
    (hc : c.card = 2) (h : c ⊆ sample x) :
    ∃ i j : Fin 3, i ≠ j ∧ c = sample ![x i,x j] := by
  classical
  obtain ⟨a,b,ne,e⟩ := Finset.card_eq_two.mp hc
  obtain ⟨i,hi⟩ := (mem_sample hx).mp (h (show a ∈ c.pts by simp [e]))
  obtain ⟨j,hj⟩ := (mem_sample hx).mp (h (show b ∈ c.pts by simp [e]))
  subst a b
  have d : Injective ![x i,x j] := by
    intro l r eq
    fin_cases l <;> fin_cases r <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim
  refine ⟨i,j,fun h => ne (congrArg x h),?_⟩
  apply Cloud.ext
  ext t
  rw [e,mem_sample d]
  simp [Fin.exists_fin_two,eq_comm]

variable [MeasurableEq S]

lemma tri_hit (mf : Measurable F) {z : Tuple S 3} {c : Cloud S} (hz : Injective z)
    (hc : c.card = 2) (h : c ⊆ sample z) :
    (graph mf).tri z ≤ hit (keeps F) c := by
  obtain ⟨i,j,hij,rfl⟩ := subpair hz hc h
  let E := graph mf
  have h1 := E.b (z 0) (z 1)
  have h2 := E.b (z 0) (z 2)
  have h3 := E.b (z 1) (z 2)
  have l : E.tri z ≤ E.edge (z 0) (z 1) := by
    rw [Graph.tri,mul_assoc]
    exact mul_le_of_le_one_right h1.1
      ((mul_le_of_le_one_right h2.1 h3.2).trans h2.2)
  have m : E.tri z ≤ E.edge (z 0) (z 2) := by
    rw [Graph.tri]
    exact (mul_le_of_le_one_right (mul_nonneg h1.1 h2.1) h3.2).trans
      (mul_le_of_le_one_left h2.1 h1.2)
  have r : E.tri z ≤ E.edge (z 1) (z 2) := by
    rw [Graph.tri]
    exact mul_le_of_le_one_left h3.1 ((mul_le_of_le_one_right h1.1 h2.2).trans h1.2)
  change E.tri z ≤ E.edge (z i) (z j)
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | exact l | exact m | exact r |
      exact l.trans_eq (E.symm _ _) | exact m.trans_eq (E.symm _ _) |
      exact r.trans_eq (E.symm _ _)

variable [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma kept_pair (p : Partitions F G) :
    chanceOf ν F (keeps F) 2 = (graph p.left).density ν := by
  apply integral_congr_ae
  filter_upwards [ae_injective ν 2] with z hz
  have l := p.card (sample z)
  rw [card_sample hz] at l
  change hit _ _ = (graph p.left).paired z
  rw [graph_pair]
  by_cases e : (F (sample z)).card = 2
  · have b := p.whole (sample z) (by omega)
    rw [b]
    rfl
  · simp [hit,keeps,Set.indicator,score,sizeSet,e]

lemma target_kept (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (h : Range p) (mf : Measurable F) :
    (targetA ν p).real (keeps F) = p * (graph mf).density ν := by
  have e : base ν (keeps F) 2 = (graph mf).density ν :=
    integral_congr_ae (ae_of_all _ fun z => (graph_pair mf z).symm)
  have z : base ν (keeps F) 1 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_injective ν 1] with x hx
    change score _ x = (0 : ℝ)
    simp [score,hit,keeps,Set.indicator,sizeSet,card_sample hx]
  rw [targetA,blend_real ν h.pos.le h.high.le (keeps_meas mf),e,z,mul_zero,add_zero]

theorem tv_lower (h : Range p) (C : CountSplit ν p F G) :
    loss p ≤ tv ((input ν p).map F) (targetA ν p) := by
  have a : (graph C.left).density ν * (2*(graph C.left).density ν-1) ≤
      chanceOf ν F (keeps F) 3 := by
    refine (graph C.left).goodman.trans (integral_mono_ae (graph C.left).tri_it
      (chance_it ν C.left (keeps_meas C.left) 3) ?_)
    filter_upwards [C.triple h,ae_injective ν 3] with z hc hz
    exact tri_hit C.left hz hc (fun _ hy => (C.cover _ _).mpr (Or.inl hy))
  rw [C.density_eq h] at a
  have : IsProbabilityMeasure ((input ν p).map F) :=
    (Measure.isProbabilityMeasure_map_iff C.left.aemeasurable).mpr (h.input_prob ν)
  have := h.target_prob ν
  refine le_trans ?_ (tv_ge _ _ (keeps_meas C.left))
  rw [input_real h C.left (keeps_meas C.left),target_kept ν h C.left,kept_pair C.toPartitions,
    add_sub_cancel_left,loss,mul_assoc]
  exact mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h.high.le)

lemma loss_pos (h : Range p) (hp : 2/3 < p) : 0 < loss p := by
  have q : 1/2 < rho p := (lt_div_iff₀ h.pos).mpr (by linarith)
  exact mul_pos (mul_pos (sub_pos.mpr h.high) (by linarith)) (by linarith)

theorem exact_necessary (h : Range p) (a : exactSplit ν p) : p ≤ 2/3 := by
  obtain ⟨F,G,H,hF,hG⟩ := a
  have c : CountSplit ν p F G := ⟨H,fun _ => by rw [hF],fun _ => by rw [hG]⟩
  have u := tv_lower h c
  rw [hF] at u
  exact le_of_not_gt fun hp => (loss_pos h hp).not_ge (u.trans (tv_same _))

end Pairs
end FinitePoissonSplitting
