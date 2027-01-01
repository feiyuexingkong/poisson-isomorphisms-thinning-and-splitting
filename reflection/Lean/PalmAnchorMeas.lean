module

public import PalmAnchors

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm

namespace Config

variable {X : Type*} [MeasurableSpace X] {x y : X → Config}
  {t z : X → ℝ} {C : Config → Config}

lemma near_meas (mx : Measurable x) (mt : Measurable t) (mz : Measurable z) :
    MeasurableSet {a | near (x a) (t a) (z a)} := by
  have eq : {a | near (x a) (t a) (z a)} =
      {a | z a ∈ (x a).pts} ∩ {a | ∃ w ∈ (x a).pts, |t a - w| < |t a - z a|}ᶜ := by
    ext a
    simp [near]
  rw [eq]
  exact (mem_meas mx mz).inter (exists_meas (P := fun a w => |t a - w| < |t a - z a|) mx (fun _ mw =>
    measurableSet_lt (continuous_abs.measurable.comp (mt.sub mw))
      (continuous_abs.measurable.comp (mt.sub mz)))).compl

lemma nearCode_meas (mC : Measurable C) (mx : Measurable x) (mt : Measurable t) :
    MeasurableSet {a | nearCode C (x a) (t a)} := by
  have eq : {a | nearCode C (x a) (t a)} = {a | ∃ z ∈ (x a).pts,
      near (x a) (t a) z ∧ t a - z ∈ (C (move z (x a))).pts} :=
    Set.ext fun _ => ⟨fun ⟨z,h,e⟩ => ⟨z,h.1,h,e⟩,fun ⟨z,_,h,e⟩ => ⟨z,h,e⟩⟩
  rw [eq]
  exact exists_meas mx fun _ mz => (near_meas mx mt mz).inter
    (mem_meas (mC.comp (move_joint.comp (mz.prodMk mx))) (mt.sub mz))

lemma anchored_meas (mC : Measurable C) : Measurable (anchored C) := by
  let u (d : Index × Index) (x : Config) :=
    atSlot d.2 (C (move (atSlot d.1 x) x)) + atSlot d.1 x
  have mu (d : Index × Index) : Measurable (u d) :=
    ((atSlot_meas d.2).comp (mC.comp
      (move_joint.comp ((atSlot_meas d.1).prodMk measurable_id)))).add (atSlot_meas d.1)
  apply meas_of_cover mu
  · rintro x t ⟨z,hz,hc⟩
    obtain ⟨i,_,rfl⟩ := (slots _ _).mp hz.1
    obtain ⟨j,_,hj⟩ := (slots _ _).mp hc
    exact ⟨(i,j), (eq_sub_iff_add_eq.mp hj.symm)⟩
  · exact fun d => nearCode_meas mC measurable_id (mu d)

lemma both_meas (mx : Measurable x) (my : Measurable y) :
    Measurable (fun a => both (x a) (y a)) := by
  let u (d : Index ⊕ Index) (a : X) := Sum.elim (fun i => atSlot i (x a))
    (fun i => atSlot i (y a)) d
  have mu (d : Index ⊕ Index) : Measurable (u d) := by
    cases d with
    | inl i => exact (atSlot_meas i).comp mx
    | inr i => exact (atSlot_meas i).comp my
  apply meas_of_cover mu
  · intro a t ht
    rcases ht with h|h
    · obtain ⟨i,_,hi⟩ := (slots _ _).mp h
      exact ⟨.inl i,hi.symm⟩
    · obtain ⟨i,_,hi⟩ := (slots _ _).mp h
      exact ⟨.inr i,hi.symm⟩
  · exact fun i => (mem_meas mx (mu i)).union (mem_meas my (mu i))

lemma symmetric_meas (mC : Measurable C) : Measurable (symmetric C) :=
  both_meas (anchored_meas mC) (mirror_meas.comp ((anchored_meas mC).comp mirror_meas))

lemma anchored_correct {x : Config} (hx : x.pts.Nonempty)
    (move_eq : ∀ s, C (move s x) = move s (C x)) : anchored C x = C x := by
  obtain ⟨w,hw⟩ := hx
  apply Config.ext
  ext t
  have hz : ∃ z, near x t z := exists_near (n := ringNo t) (m := ringNo w)
    hw (Nat.le_ceil _) (Nat.le_ceil _)
  have hit (z : ℝ) : t-z ∈ (C (move z x)).pts ↔ t ∈ (C x).pts := by
    rw [move_eq]
    change t-z+z ∈ (C x).pts ↔ _
    rw [sub_add_cancel]
  constructor
  · rintro ⟨z,_,hc⟩
    exact (hit z).mp hc
  · obtain ⟨z,hz⟩ := hz
    exact fun ht => ⟨z,hz,(hit z).mpr ht⟩

lemma symmetric_correct {x : Config} (hx : x.pts.Nonempty)
    (h : Commutes view view C x) : symmetric C x = C x := by
  have hm : (mirror x).pts.Nonempty := by
    obtain ⟨w,hw⟩ := hx
    exact ⟨-w,show - -w ∈ x.pts by rwa [neg_neg]⟩
  have hc : C (mirror x) = mirror (C x) := h.2.1
  have he (s : ℝ) : C (move s (mirror x)) = move s (C (mirror x)) :=
    (h.2.2 s).trans (congrArg (move s) hc.symm)
  rw [symmetric,anchored_correct hx h.1,anchored_correct hm he,hc,mirror_mirror]
  exact Config.ext (union_self _)

end Config
end RenewalSymmetry.Palm
