module

public import LocalActions
public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

/-!
# Local reflections and translations on ultrametric balls

The strong triangle inequality is written explicitly. On a ball about
zero, inner translations and reflections extend by the identity to
surjective isometries of the ambient additive group.
-/

open MeasureTheory Set Filter Function TopologicalSpace Metric
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Local

variable {S : Type*} [NormedAddCommGroup S] {r : ℝ}

def Strong (S : Type*) [NormedAddCommGroup S] : Prop :=
  ∀ x y z : S, dist x z ≤ max (dist x y) (dist y z)

def disk (u : Strong S) (hr : 0 < r) : AddSubgroup S where
  carrier := closedBall 0 r
  zero_mem' := mem_closedBall_self hr.le
  add_mem' {x y} hx hy := by
    apply mem_closedBall.mpr
    apply (u (x+y) x 0).trans
    apply max_le _ (mem_closedBall.mp hx)
    simpa [dist_eq_norm] using (mem_closedBall.mp hy)
  neg_mem' {x} hx := by simpa [mem_closedBall,dist_eq_norm] using (mem_closedBall.mp hx)

lemma open_disk (u : Strong S) (hr : 0 < r) : IsOpen (disk u hr : Set S) := by
  apply AddSubgroup.isOpen_of_mem_nhds
  exact closedBall_mem_nhds 0 hr

lemma dist_across (u : Strong S) {x y : S} (hx : x ∈ closedBall (0:S) r)
    (hy : y ∉ closedBall (0:S) r) : dist x y = dist 0 y := by
  have a := mem_closedBall.mp hx
  have b : r < dist 0 y := by rw [dist_comm]; exact lt_of_not_ge (mt mem_closedBall.mpr hy)
  apply le_antisymm ((u x 0 y).trans (max_le (a.trans b.le) le_rfl))
  by_contra! h
  have c := u 0 x y
  rw [dist_comm 0 x] at c
  exact (lt_irrefl _) (c.trans_lt (max_lt (a.trans_lt b) h))

open scoped Classical in
def localize (D : AddSubgroup S) (f : S → S) (z : S) :=
  if z ∈ D then f z else z

lemma on_disk {D : AddSubgroup S} (f : S → S) {z : S} (hz : z ∈ D) :
    localize D f z = f z := ite_eq_left hz

lemma off_disk {D : AddSubgroup S} (f : S → S) {z : S} (hz : z ∉ D) :
    localize D f z = z := ite_eq_right hz

lemma isometry_local (u : Strong S) (hr : 0 < r) (f : S → S)
    (hf : ∀ x y, dist (f x) (f y) = dist x y)
    (hd : ∀ x ∈ disk u hr, f x ∈ disk u hr) :
    Isometry (localize (disk u hr) f) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  by_cases hx : x ∈ disk u hr
  · rw [on_disk _ hx]
    by_cases hy : y ∈ disk u hr
    · rw [on_disk _ hy,hf]
    rw [off_disk _ hy,dist_across u (hd x hx) hy,dist_across u hx hy]
  rw [off_disk _ hx]
  by_cases hy : y ∈ disk u hr
  · rw [on_disk _ hy,dist_comm x (f y),dist_comm x y,
      dist_across u (hd y hy) hx,dist_across u hy hx]
  rw [off_disk _ hy]

variable (D : AddSubgroup S)

def trans (t : D) : S → S := localize D (fun z => (t:S)+z)
def refl (t : D) : S → S := localize D (fun z => (t:S)-z)

lemma trans_fix (t : D) (z : S) (hz : z ∉ (D : Set S)) : trans D t z = z := off_disk _ hz
lemma refl_fix (t : D) (z : S) (hz : z ∉ (D : Set S)) : refl D t z = z := off_disk _ hz

lemma trans_onto (t : D) : Surjective (trans D t) := by
  intro z
  by_cases hz : z ∈ D
  · exact ⟨z-(t:S),by rw [trans,on_disk _ (D.sub_mem hz t.2)]; abel⟩
  exact ⟨z,trans_fix D t _ hz⟩

lemma refl_onto (t : D) : Surjective (refl D t) := by
  intro z
  by_cases hz : z ∈ D
  · exact ⟨(t:S)-z,by rw [refl,on_disk _ (D.sub_mem t.2 hz),sub_sub_cancel]⟩
  exact ⟨z,refl_fix D t _ hz⟩

lemma trans_iso (u : Strong S) (hr : 0 < r) (t : disk u hr) :
    Isometry (trans (disk u hr) t) := by
  apply isometry_local
  · intro x y
    simp [dist_eq_norm]
  · exact fun _ hz => AddSubgroup.add_mem _ t.2 hz

lemma refl_iso (u : Strong S) (hr : 0 < r) (t : disk u hr) :
    Isometry (refl (disk u hr) t) := by
  apply isometry_local
  · intro x y
    rw [dist_eq_norm,dist_eq_norm,show (t:S)-x-((t:S)-y) = -(x-y) by abel,norm_neg]
  · exact fun _ hz => AddSubgroup.sub_mem _ t.2 hz

variable [MeasurableSpace S] [BorelSpace S] (η : Measure S) [η.IsAddHaarMeasure]

def probability : Measure D := (η D)⁻¹ • η.comap (Subtype.val : D → S)

omit [BorelSpace S] [η.IsAddHaarMeasure] in
lemma prob_apply (md : MeasurableSet (D : Set S)) (U : Set D) :
    probability D η U = (η D)⁻¹ * η (Subtype.val '' U) := by
  rw [probability,smul_apply,smul_eq_mul]
  exact congrArg (_ * ·) ((MeasurableEmbedding.subtypeVal md).comap_apply η U)

lemma prob_total (od : IsOpen (D : Set S)) (cd : IsCompact (D : Set S)) :
    IsProbabilityMeasure (probability D η) where
  measure_univ := by
    rw [prob_apply D η od.measurableSet,image_univ,Subtype.range_coe]
    exact ENNReal.inv_mul_cancel (od.measure_pos η ⟨0,D.zero_mem⟩).ne' cd.measure_lt_top.ne

lemma prob_left (md : MeasurableSet (D : Set S)) :
    (probability D η).IsAddLeftInvariant where
  map_add_left_eq_self g := by
    apply Measure.ext
    intro U hu
    rw [Measure.map_apply (measurable_const_add g) hu,prob_apply D η md,prob_apply D η md]
    have eq : (Subtype.val : D → S) '' ((fun y => g+y) ⁻¹' U) =
        (fun y => (g:S) + y) ⁻¹' (Subtype.val '' U) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨g+z,hz,rfl⟩
      · rintro ⟨z,hz,he⟩
        refine ⟨-g+z,?_,?_⟩
        · change g + (-g+z) ∈ U
          rwa [add_neg_cancel_left]
        · change -(g:S) + (z:S) = y
          rw [he,neg_add_cancel_left]
    rw [eq,measure_preimage_add]

lemma interchange (md : MeasurableSet (D : Set S)) :
    Config.Interchanges D (probability D η) (refl D) (trans D) := by
  have := prob_left D η md
  intro x hx y hy
  let t : D := ⟨x+y,D.add_mem hx hy⟩
  refine ⟨refl D t,?_,?_,refl_fix D t,(t + ·),measurePreserving_add_left _ t,?_⟩
  · rw [refl,on_disk _ hx]
    change x+y-x = y
    abel
  · rw [refl,on_disk _ hy]
    change x+y-y = x
    abel
  intro k z
  by_cases hz : z ∈ D
  · rw [refl,on_disk _ hz,refl,on_disk _ hz,trans,on_disk _ (D.sub_mem t.2 hz)]
    change (t:S) + (k:S) - z = (k:S) + ((t:S) - z)
    abel
  rw [refl_fix D _ _ hz,refl_fix D _ _ hz,trans_fix D _ _ hz]

variable [SecondCountableTopology S]

lemma trans_meas (md : MeasurableSet (D : Set S)) :
    Measurable (fun p : D × S => trans D p.1 p.2) := by
  classical
  exact Measurable.ite (md.preimage measurable_snd)
    ((measurable_subtypeVal.comp measurable_fst).add measurable_snd) measurable_snd

lemma refl_meas (md : MeasurableSet (D : Set S)) :
    Measurable (fun p : D × S => refl D p.1 p.2) := by
  classical
  exact Measurable.ite (md.preimage measurable_snd)
    ((measurable_subtypeVal.comp measurable_fst).sub measurable_snd) measurable_snd

end Local
end PoissonGroups
