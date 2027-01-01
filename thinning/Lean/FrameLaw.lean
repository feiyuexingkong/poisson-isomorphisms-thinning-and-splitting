module

public import FrameTransport

@[expose] public section

/-!
# The exact law of the cyclically equivariant selection
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]

def Realizes (ν : Measure S) (v : Fin n → ℝ) (T : LabelRule S n) :=
  ∀ B, MeasurableSet B → (iid ν n).real (T ⁻¹' B) = ∑ i, v i * pointProb ν i B

lemma realizes_of_nonempty [MeasurableEq S] {ν : Measure S} [IsProbabilityMeasure ν]
    {v : Fin n → ℝ} (tv : ∑ i, v i = 1) {T : LabelRule S n} (t : Measurable T)
    (h : ∀ B, MeasurableSet B → ∅ ∉ B →
      (iid ν n).real (T ⁻¹' B) = ∑ i, v i * pointProb ν i B) : Realizes ν v T := by
  intro B m
  by_cases z : ∅ ∈ B
  · have q := h _ m.compl (notMem_compl_iff.mpr z)
    simp only [pointProb,preimage_compl,measureReal_compl (m.preimage t),
      measureReal_compl (m.preimage measurable_sample),probReal_univ,mul_sub,mul_one,
      Finset.sum_sub_distrib,tv] at q
    unfold pointProb
    linarith only [q]
  exact h _ m z

namespace Action
variable {F : Family (L p) S} (R : Action F) [StandardBorelSpace S]
variable {T U : LabelRule S n} {K : Kernel (L p) n} {v : Fin n → ℝ}

theorem combine_law (hn : n < p) (tv : ∑ i, v i = 1) (k : Balanced K) (q : Matches F K v)
    (d : ∀ s, K (fun _ => none) s = Repair.uniform v s)
    (t : Row F.G T) (e : Tracks F K T) (u : Row R.group U) (z : Realizes (F.comp none) v U) :
    Realizes F.law v (R.combine T U) := by
  apply realizes_of_nonempty tv (R.combine_rule hn t u).meas
  intro B m no
  have f (i) : (iid F.law n).real (binRow F i ∩ R.branch T U i ⁻¹' B) =
      portion F K (binSet i) B := by
    cases i with
    | none => exact R.center_portion d u (fun _ h _ => z _ h) m no
    | some h => exact R.turn_tracks k t e h _ (bin_symmetric _) _ m no
  rw [combine,patch_real bin_unique bin_meas (fun i => (R.branch_rule t u i).meas) _
    (Eventually.of_forall fun x => ⟨bin (F.labels x),rfl⟩) m,← q B m]
  simp only [f,portion]
  rw [Finset.sum_comm,expectation]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_eq_single (bin l)]
  · exact ite_eq_left (show l ∈ binSet (bin l) from rfl)
  · intro j _ h
    exact ite_eq_right (show l ∉ binSet j from Ne.symm h)
  · simp

theorem repaired_rule (a : F.Arcs) (hn : 2 ≤ n) (np : n < p)
    (m : (1-F.w none) * 2^n ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (tv : ∑ i, v i = 1) (u : Row R.group U)
    (z : Realizes (F.comp none) v U) :
    ∃ T : LabelRule S n, Row R.group T ∧ Realizes F.law v T := by
  have r : 0 < n := by omega
  obtain ⟨s,y⟩ := repair r F.pos F.total m hv tv
  obtain ⟨K,q,t,e,x,b,c⟩ := y (prescribed s) fun _ => cheapest_size s _
  have k : Balanced K := fun h => b (shift h) (shift_none _) (R.mass _) (prescribed_shift r np s h)
  choose f hf using fun l => chamber_choice a (show Distribution K from ⟨q,t⟩)
    (ranked_choice e F R.center hn l)
  have o := rollout_rule a hf
  exact ⟨_,R.combine_rule np o u,R.combine_law np tv k (repaired_output F v x)
    (c (Fin.nontrivial_iff_two_le.mpr hn)) o (fun _ h _ p => rollout_mass a hf h p) u z⟩

end Action

end EquivariantThinning.Tori.Late.Cycle
