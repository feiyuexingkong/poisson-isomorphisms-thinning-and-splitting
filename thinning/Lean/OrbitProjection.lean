module

public import OrbitAverage

@[expose] public section

/-!
# The law of a singleton produced on any invariant input event
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

open Pair

variable {a : ℝ}

lemma input_move {g : X p ≃ᵐ X p} (hg : g ∈ D.group p) (h : 0 ≤ a)
    {B : Set (Cloud (X p))} (m : MeasurableSet B) :
    D.input p a (Cloud.move g ⁻¹' B) = D.input p a B := by
  rw [input,process_apply _ (pois_law h) (m.preimage (move_measurable _)),
    process_apply _ (pois_law h) m]
  refine congrArg _ (tsum_congr fun n => congrArg _ ?_)
  have f : MeasurePreserving (fun x => g ∘ x) (iid (D.law p) n) (iid (D.law p) n) :=
    measurePreserving_pi (fun _ => D.law p) (fun _ => D.law p) (f := fun _ => ⇑g)
      (fun _ => D.group_preserves g hg)
  rw [pointProb,pointProb,← f.measureReal_preimage (m.preimage measurable_sample).nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_preimage,move_sample]

theorem singleton_on (h : 0 ≤ a) {A : Set (Cloud (X p))} (i : D.Invariant A)
    {T : Cloud (X p) → Cloud (X p)} (r : Thinning (D.group p) T) {t : Bool}
    (s : ∀ᵐ C ∂D.input p a, C ∈ A → ∃ x, T C = single x ∧ (label x = none ↔ t = true))
    {B : Set (Cloud (X p))} (m : MeasurableSet B) :
    (D.input p a).real (A ∩ T ⁻¹' B) = D.mean t B * (D.input p a).real A := by
  let _ : Nonempty (X p) := ⟨point none 0⟩
  have _ := D.prob p h
  have j : MeasurableEmbedding (single (S := X p)) := measurable_single.measurableEmbedding single_inj
  let f := j.invFun ∘ T
  have mf : Measurable f := j.measurable_invFun.comp r.meas
  let H := {q : Cloud (X p) × Randomizer p | q.1 ∈ A ∧ single (send q.2 (f q.1)) ∈ B}
  have mh : MeasurableSet H := (i.meas.preimage measurable_fst).inter
    ((m.preimage measurable_single).preimage (send_meas.comp ((mf.comp measurable_fst).prodMk measurable_snd)))
  have k (u : Randomizer p) :
      D.input p a ((fun C => (C,u)) ⁻¹' H) = D.input p a (A ∩ T ⁻¹' B) := by
    rw [← D.input_move (D.send_mem u) h (i.meas.inter (m.preimage r.meas))]
    apply measure_congr
    filter_upwards [s] with C e
    simp only [H,mem_preimage,mem_ofPred_eq,mem_inter_iff,i.stable _ (D.send_mem u),r.equiv _ (D.send_mem u)]
    by_cases c : C ∈ A
    · obtain ⟨x,hx,_⟩ := e c
      simp only [f,Function.comp_apply,hx,j.leftInverse_invFun x,move_single]
    simp only [c,false_and]
  have e : (fun C => randomLaw p (Prod.mk C ⁻¹' H)) =ᵐ[D.input p a]
      A.indicator (fun _ => ENNReal.ofReal (D.mean t B)) := by
    filter_upwards [s] with C e
    by_cases c : C ∈ A
    · obtain ⟨x,hx,hv⟩ := e c
      have a : Prod.mk C ⁻¹' H = {u | single (send u x) ∈ B} := by
        ext u
        simp [H,c,f,hx,j.leftInverse_invFun x]
      rw [Set.indicator_of_mem c,a,← D.random_point m x hv,measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp [Set.indicator_of_notMem c,show Prod.mk C ⁻¹' H = ∅ by ext; simp [H,c]]
  have y := (Measure.prod_apply_symm (μ := D.input p a) (ν := randomLaw p) mh).symm.trans
    (Measure.prod_apply mh)
  rw [lintegral_congr_ae e] at y
  simp only [k,lintegral_const,measure_univ,mul_one,lintegral_indicator i.meas,
    Measure.restrict_apply_univ] at y
  have u : 0 ≤ D.mean t B := by
    unfold mean
    split
    · exact measureReal_nonneg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
  rw [measureReal_def,y,ENNReal.toReal_mul,ENNReal.toReal_ofReal u,measureReal_def]

end Density
end EquivariantThinning.Tori.Late.Cycle
