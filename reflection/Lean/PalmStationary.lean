module

public import PalmRealize
public import PalmEnumeration

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm

namespace Config

open Line Packet

lemma move_joint : Measurable (fun q : ℝ × Config => move q.1 q.2) := by
  apply meas_of_cover (u := fun d q => atSlot d q.2 - q.1)
  · exact fun d => ((atSlot_meas d).comp measurable_snd).sub measurable_fst
  · intro q t ht
    obtain ⟨d,_,hd⟩ := (slots q.2 (t+q.1)).mp ht
    exact ⟨d,by rw [← hd,add_sub_cancel_right]⟩
  · intro d
    change MeasurableSet {q : ℝ × Config | atSlot d q.2 - q.1 + q.1 ∈ q.2.pts}
    exact mem_meas measurable_snd
      ((((atSlot_meas d).comp measurable_snd).sub measurable_fst).add measurable_fst)

lemma move_meas (s : ℝ) : Measurable (move s) :=
  move_joint.comp (measurable_const.prodMk measurable_id)

lemma mirror_meas : Measurable mirror := by
  apply meas_of_cover (u := fun d q => -atSlot d q)
  · exact fun d => (atSlot_meas d).neg
  · intro q t ht
    obtain ⟨d,_,hd⟩ := (slots q (-t)).mp ht
    exact ⟨d,by rw [← hd,neg_neg]⟩
  · intro d
    change MeasurableSet {q : Config | - -atSlot d q ∈ q.pts}
    exact mem_meas (x := id) measurable_id (atSlot_meas d).neg.neg

lemma finite_Ioc (a b : ℝ) (x : Config) : (x.pts ∩ Ioc a b).Finite := by
  apply (x.finite ⌈max (-a) b⌉₊).subset
  have h := Nat.le_ceil (max (-a) b)
  rintro _ ⟨hx,ha,hb⟩
  exact ⟨hx,(neg_le.mp ((le_max_left _ _).trans h)).trans ha.le,
    hb.trans ((le_max_right _ _).trans h)⟩

def window (a b : ℝ) (x : Config) : Cloud ℝ := ⟨(finite_Ioc a b x).toFinset⟩

@[simp] lemma mem_window {a b t : ℝ} {x : Config} :
    t ∈ (window a b x).pts ↔ t ∈ x.pts ∧ t ∈ Ioc a b :=
  (finite_Ioc a b x).mem_toFinset

lemma window_meas (a b : ℝ) : Measurable (window a b) := by
  apply cloud_meas_of_cover (u := atSlot) atSlot_meas
  · intro x t ht
    obtain ⟨d,_,hd⟩ := (slots x t).mp (mem_window.mp ht).1
    exact ⟨d,hd.symm⟩
  · intro d
    simp only [mem_window]
    exact (mem_meas measurable_id (atSlot_meas d)).inter ((atSlot_meas d) measurableSet_Ioc)

variable {F : Measure ℝ} [IsProbabilityMeasure F]

theorem probability (hp : ∀ᵐ t ∂F, 0 < t) (ht : mean F id ≠ ∞) :
    IsProbabilityMeasure (stationaryRenewal F) := by
  let := renewal_probability (len := id) measurable_id hp ht
  constructor
  rw [stationaryRenewal,Measure.map_apply_of_aemeasurable observe_meas.aemeasurable
    MeasurableSet.univ,preimage_univ,measure_univ]

theorem stationary (hp : ∀ᵐ t ∂F, 0 < t) (s : ℝ) :
    MeasurePreserving (move s) (stationaryRenewal F) (stationaryRenewal F) := by
  have hm : MeasurePreserving (translate id s) (renewal F id) (renewal F id) :=
    renewal_stationary measurable_id hp s
  refine ⟨move_meas s,?_⟩
  rw [stationaryRenewal,Measure.map_map (move_meas s) observe_meas]
  have e : move s ∘ observe =ᵐ[renewal F id] observe ∘ translate id s :=
    (renewal_valid (len := id) measurable_id hp).mono fun _ h => (observe_move h s).symm
  rw [Measure.map_congr e,← Measure.map_map observe_meas hm.measurable,hm.map_eq]

theorem reflection (hp : ∀ᵐ t ∂F, 0 < t) :
    MeasurePreserving mirror (stationaryRenewal F) (stationaryRenewal F) := by
  have hm : MeasurePreserving (reflect id id) (renewal F id) (renewal F id) :=
    renewal_reflection measurable_id (fun _ => rfl) hp (MeasurePreserving.id _)
  refine ⟨mirror_meas,?_⟩
  rw [stationaryRenewal,Measure.map_map mirror_meas observe_meas]
  have e : mirror ∘ observe =ᵐ[renewal F id] observe ∘ reflect id id :=
    (renewal_valid (len := id) measurable_id hp).mono fun _ h => (observe_mirror h).symm
  rw [Measure.map_congr e,← Measure.map_map observe_meas hm.measurable,hm.map_eq]

end Config
end RenewalSymmetry.Palm
