module

public import RegularMean
public import TripleContest

@[expose] public section

/-! # Realization on pairs, with no auxiliary randomness -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {E : Graph S}
    {r : ℝ} {U : Set (Cloud S)}

def single (U : Set (Cloud S)) (x : S) := score U ![x]
def marked (ν : Measure S) (E : Graph S) (U : Set (Cloud S)) :=
  ∫ z, E.paired z * score U z ∂iid ν 2

omit [MeasurableSpace S] in
lemma single_norm (U : Set (Cloud S)) (x : S) : ‖single U x‖ ≤ 1 := score_bound _ _

lemma single_meas [MeasurableEq S] (hu : MeasurableSet U) : Measurable (single U) :=
  (score_meas hu).comp (one_vertex measurable_id)

omit [MeasurableSpace S] in
lemma single_eta (z : Tuple S 1) : ![z 0] = z := by funext i; fin_cases i; rfl

omit [MeasurableSpace S] in
lemma single_proj {n : ℕ} (e : Port 1 n) (x : Tuple S n) :
    score U (x ∘ e) = single U (x (e 0)) :=
  congrArg (score U) (single_eta (x ∘ e)).symm

def pairWeights (E : Graph S) (k : Slot 2) (x : Tuple S 2) :=
  if k = 2 then E.paired x else if k = 1 then 1-E.paired x else 0

def pairBatch (E : Graph S) : Batch S 2 1 where
  w := pairWeights E
  meas k := by
    fin_cases k
    · exact measurable_const
    · exact measurable_const.sub (E.at_index _ _)
    · exact E.at_index _ _
  nonneg k x := by
    fin_cases k
    · exact le_rfl
    · exact sub_nonneg.mpr (E.b _ _).2
    · exact (E.b _ _).1
  total x := by
    rw [Finset.sum_comm]
    have e (z : Tuple S 2) : ∑ k, pairWeights E k z = 1 := by
      change (∑ k : Fin 3, pairWeights E k z) = _
      rw [Fin.sum_univ_three]
      change 0 + (1-E.paired z) + E.paired z = 1
      ring
    simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,num]
  pos := zero_lt_one

lemma pair_perm (E : Graph S) (π : Perm 2) (x : Tuple S 2) :
    E.paired (perm π x) = E.paired x := by
  have h : π 0 ≠ π 1 := π.injective.ne (by decide)
  unfold Graph.paired perm
  simp only [comp_apply]
  generalize π 0 = i, π 1 = j at *
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim | exact E.symm _ _

variable [MeasurableEq S] [IsProbabilityMeasure ν]

lemma single_base (ν : Measure S) [IsProbabilityMeasure ν] (hu : MeasurableSet U) :
    (∫ x, single U x ∂ν) = base ν U 1 := by
  rw [← avg_vertex (ν := ν) (0 : Fin 1) (single_meas hu)]
  simp only [single,single_eta,PoissonGroups.base]

lemma Regular.half (H : Regular ν E r) (hu : MeasurableSet U) (i : Fin 2) :
    (∫ z, (1-E.paired z) * single U (z i) ∂iid ν 2) = (1-r)*base ν U 1 := by
  have m := single_meas hu
  have b := single_norm U
  have it : Integrable (fun z => single U (z i)) (iid ν 2) :=
    EquivariantThinning.Boxes.int_bdd (m.comp (measurable_pi_apply _)) fun _ => b _
  have jt : Integrable (fun z => E.paired z * single U (z i)) (iid ν 2) :=
    E.pair_it.mul_bdd (m.comp (measurable_pi_apply _)).aestronglyMeasurable
      (ae_of_all _ fun _ => b _)
  have e : (∫ z, E.paired z * single U (z i) ∂iid ν 2) = r * ∫ x, single U x ∂ν := by
    fin_cases i
    · exact H.first m b
    · exact H.second m b
  simp only [sub_mul,one_mul]
  rw [integral_sub it jt,e,avg_vertex _ m,single_base ν hu]

def PairLaw (ν : Measure S) (E : Graph S) (r : ℝ) (T : Outputs S 2) :=
  ∀ U, MeasurableSet U →
    (∫ z, hit U (T.f z) ∂iid ν 2) = (1-r)*base ν U 1 + marked ν E U ∧
    (∫ z, hit U (T.g z) ∂iid ν 2) = (1-r)*base ν U 1 + r*base ν U 0

omit [MeasurableEq S] in
lemma pair_layer [StandardBorelSpace S] [NullSingletonClass ν] (H : Regular ν E r) :
    ∃ T, PairLaw ν E r T := by
  obtain ⟨F,h,s⟩ := supported ν (pairBatch E)
  have u : ∀ᵐ x ∂iid ν 2, hit (F.event 2) x = E.paired x := by
    filter_upwards [F.cover] with x hx
    obtain ⟨i,π,v⟩ := hx
    have l := s i π x v
    rw [Layer.event_hit v]
    unfold pairBatch pairWeights at l
    simp only [pair_perm] at l
    have b : E.paired x = 0 ∨ E.paired x = 1 := E.binary _ _
    rcases b with e|e <;> fin_cases i <;> norm_num [e] at l <;> norm_num [e]
  refine ⟨realized F,?_⟩
  intro U hu
  have w {L R : Side 2} (p : Partners L R) (f : LabelRule S 2) :
      (∫ z, hit U (F.respond L f z) ∂iid ν 2) =
      1*F.cell L U 1 + 1*F.cell L U 2 := by
    rw [F.response_integral L U f hu]
    change (∑ i : Fin 3, F.cell L U i) = _
    have z := h.skip p (by decide) hu 0 (fun _ => rfl)
    rw [one_mul] at z
    rw [Fin.sum_univ_three,z,zero_add,one_mul,one_mul]
  constructor
  · change (∫ z, hit U (F.respond (initial 2) sample z) ∂iid ν 2) = _
    rw [w (initial_terminal 2) sample,
      h.proper_cell (initial_terminal 2) hu 1 (by decide),one_mul]
    have l : F.cell (initial 2) U 2 = marked ν E U := by
      change F.cell (initial 2) U (initial 2).all = _
      rw [F.cell_all _ _ hu]
      exact integral_congr_ae (u.mono fun x ex => congrArg (· * score U x) ex)
    rw [l]
    exact congrArg (· + marked ν E U) ((integral_congr_ae
      (ae_of_all _ fun x => congrArg ((1-E.paired x) * ·)
        (single_proj (U := U) ((initial 2).port 1) x))).trans (H.half hu 0))
  · change (∫ z, hit U (F.respond (terminal 2) (fun _ => ∅) z) ∂iid ν 2) = _
    rw [w (initial_terminal 2).swap (fun _ => ∅),
      h.proper_cell (initial_terminal 2).swap hu 1 (by decide),
      h.proper_cell (initial_terminal 2).swap hu 2 (by decide)]
    apply congrArg₂ (· + ·)
    · exact (integral_congr_ae (ae_of_all _ fun x => congrArg ((1-E.paired x) * ·)
        (single_proj (U := U) ((terminal 2).port 1) x))).trans (H.half hu 1)
    · have g (x : Tuple S 2) : score U (x ∘ (terminal 2).port 2) = hit U ∅ :=
        congrArg (hit U) (sample_empty _)
      have j : base ν U 0 = hit U ∅ := by simp [PoissonGroups.base,score,sample_empty]
      simp_rw [g,j,integral_mul_const]
      exact congrArg (· * hit U ∅) H.density

end Pairs
end FinitePoissonSplitting
