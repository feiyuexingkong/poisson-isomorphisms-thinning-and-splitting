module

public import PriceBalance
public import PricePost

@[expose] public section

/-!
# The two uses of a pair

A pair received as a strict ordered prefix has a distinguished first
coordinate. A genuine two-point input has no such coordinate. Both
maps here give subsets pointwise, including on repeated coordinates.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Pair

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
variable {G : Set (S ≃ᵐ S)} {W N J : Set (S × S)} {b : ℝ}
variable {B : Set (Cloud S)}

lemma hit_winner (hw : Admissible G W) (m : MeasurableSet (single ⁻¹' B)) :
    (ν.prod ν).real (pick W ⁻¹' B ∩ covered W) = 2 * firstMass ν W (single ⁻¹' B) := by
  let A := W ∩ Prod.fst ⁻¹' (single ⁻¹' B)
  have ma : MeasurableSet A := hw.1.inter (m.preimage measurable_fst)
  have eq : pick W ⁻¹' B ∩ covered W = A ∪ Prod.swap ⁻¹' A := by
    ext ⟨x,y⟩
    by_cases hx : (x,y) ∈ W
    · simp [A,covered,pick,hx,hw.2.2 x y hx]
    · by_cases hy : (y,x) ∈ W <;> simp [A,covered,pick,hx,hy]
  have dj : Disjoint A (Prod.swap ⁻¹' A) :=
    disjoint_left.mpr fun ⟨x,y⟩ ha hb => hw.2.2 x y ha.1 hb.1
  have sw : MeasurePreserving Prod.swap (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
  rw [eq,measureReal_union dj (ma.preimage measurable_swap),
    sw.measureReal_preimage ma.nullMeasurableSet,← two_mul]
  rfl

lemma mass_split {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {Y : Type*} [MeasurableSpace Y] {A : Set X} {B : Set Y}
    (ma : MeasurableSet A) {r f g : X → Y} (mg : Measurable g) (mb : MeasurableSet B)
    (onA : ∀ x ∈ A, r x = f x) (offA : ∀ x ∉ A, r x = g x) :
    μ.real (r ⁻¹' B) = μ.real (A ∩ f ⁻¹' B) + μ.real (Aᶜ ∩ g ⁻¹' B) := by
  have e : r ⁻¹' B = A ∩ f ⁻¹' B ∪ Aᶜ ∩ g ⁻¹' B := by
    ext x
    by_cases h : x ∈ A
    · simp [h,onA x h]
    · simp [h,offA x h]
  have dj : Disjoint (A ∩ f ⁻¹' B) (Aᶜ ∩ g ⁻¹' B) :=
    disjoint_left.mpr fun _ a b => b.1 a.1
  rw [e,measureReal_union dj (ma.compl.inter (mb.preimage mg))]

def asRow (r : S × S → Cloud S) : LabelRule S 2 := r ∘ MeasurableEquiv.finTwoArrow

lemma asRow_mass {r : S × S → Cloud S} (mr : Measurable r) (mb : MeasurableSet B) :
    mass ν (asRow r) B = (ν.prod ν).real (r ⁻¹' B) := by
  rw [mass,asRow,Set.preimage_comp,(measurePreserving_finTwoArrow ν).measureReal_preimage
    (mb.preimage mr).nullMeasurableSet]

open scoped Classical in
def ordered (J : Set (S × S)) (p : S × S) : Cloud S :=
  if p ∈ J then single p.1 else two p

open scoped Classical in
def unordered (J W : Set (S × S)) (p : S × S) : Cloud S :=
  if p ∈ J then two p else pick W p

def bothMass (ν : Measure S) (J : Set (S × S)) (B : Set (Cloud S)) :=
  (ν.prod ν).real (J ∩ two ⁻¹' B)

lemma bothMass_le (ν : Measure S) [IsProbabilityMeasure ν] (J : Set (S × S))
    (B : Set (Cloud S)) : bothMass ν J B ≤ (ν.prod ν).real J :=
  measureReal_mono inter_subset_left

variable [MeasurableEq S]

lemma proper_slice [NullSingletonClass ν] (h : Slice ν G N J b) :
    ∃ K, Slice ν G N K b ∧ ∀ x y, (x,y) ∈ K → x ≠ y := by
  let K := J ∩ {p : S × S | p.1 ≠ p.2}
  have mp : MeasurePreserving Cube.duo (ν.prod ν) (iid ν 2) :=
    (measurePreserving_finTwoArrow ν).symm _
  have ae : ∀ᵐ p ∂ν.prod ν, p.1 ≠ p.2 := by
    filter_upwards [mp.quasiMeasurePreserving.ae (ae_injective ν 2)] with p hp
    exact hp.ne (by decide : (0 : Fin 2) ≠ 1)
  refine ⟨K,⟨h.meas.inter (measurableSet_eq_fun measurable_fst measurable_snd).compl,?_,?_,
    fun _ a => h.sub a.1,?_⟩,fun _ _ a => a.2⟩
  · intro g hg x y
    exact and_congr (h.stable g hg x y) g.injective.ne_iff
  · intro x y
    exact and_congr (h.symm x y) ne_comm
  · intro E e
    rw [← h.law E e]
    apply measureReal_congr
    filter_upwards [ae] with p hp
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,hp⟩,a.2⟩⟩

lemma ordered_meas (m : MeasurableSet J) : Measurable (ordered J) :=
  Measurable.ite m (measurable_single.comp measurable_fst) measurable_two

lemma unordered_meas (m : MeasurableSet J) (mw : MeasurableSet W) :
    Measurable (unordered J W) :=
  Measurable.ite m measurable_two (pick_meas mw)

omit [IsProbabilityMeasure ν] in
lemma ordered_prefix (h : Slice ν G N J b) (ok : ∀ x y, (x,y) ∈ J → x ≠ y) :
    Prefix G (asRow (ordered J)) := by
  refine ⟨(ordered_meas h.meas).comp MeasurableEquiv.finTwoArrow.measurable,?_,?_⟩
  · intro x
    have e : two (x 0,x 1) = sample x := by
      change sample (MeasurableEquiv.finTwoArrow.symm (MeasurableEquiv.finTwoArrow x)) = _
      rw [MeasurableEquiv.symm_apply_apply]
    change ordered J (x 0,x 1) ⊆ sample x
    rw [← e]
    by_cases a : (x 0,x 1) ∈ J
    · rw [ordered,ite_eq_left a]
      exact Finset.singleton_subset_iff.mpr ((mem_two (ok _ _ a)).mpr (Or.inl rfl))
    · rw [ordered,ite_eq_right a]
      exact fun _ hy => hy
  · intro g hg x
    change ordered J (g (x 0),g (x 1)) = (ordered J (x 0,x 1)).move g
    by_cases a : (x 0,x 1) ∈ J <;> simp [ordered,h.stable _ hg,a,move_single,move_two]

omit [IsProbabilityMeasure ν] in
lemma unordered_row (h : Slice ν G N J b) (hw : Admissible G W) :
    Row G (asRow (unordered J W)) := by
  refine ⟨(unordered_meas h.meas hw.1).comp MeasurableEquiv.finTwoArrow.measurable,?_,?_,?_⟩
  · intro x
    change unordered J W (x 0,x 1) ⊆ sample x
    by_cases a : (x 0,x 1) ∈ J
    · rw [unordered,ite_eq_left a]
      change sample (MeasurableEquiv.finTwoArrow.symm (MeasurableEquiv.finTwoArrow x)) ⊆ _
      rw [MeasurableEquiv.symm_apply_apply]
      exact fun _ hy => hy
    · rw [unordered,ite_eq_right a]
      exact (pick_row hw).sub x
  · intro π x
    change unordered J W (x (π 0),x (π 1)) = unordered J W (x 0,x 1)
    have d := π.injective.ne (by decide : (0:Fin 2) ≠ 1)
    have e : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by omega
    rcases e with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    · rw [a,b,unordered,unordered,h.symm (x 1) (x 0),two_flip,pick_flip hw.2.2]
  · intro g hg x
    change unordered J W (g (x 0),g (x 1)) = (unordered J W (x 0,x 1)).move g
    have e : pick W (g (x 0),g (x 1)) = (pick W (x 0,x 1)).move g :=
      (pick_row hw).equiv g hg x
    by_cases a : (x 0,x 1) ∈ J <;> simp [unordered,h.stable _ hg,a,e,move_two]

lemma prob_two (mb : MeasurableSet B) :
    pointProb ν 2 B = (ν.prod ν).real (two ⁻¹' B) := by
  have mp : MeasurePreserving Cube.duo (ν.prod ν) (iid ν 2) :=
    (measurePreserving_finTwoArrow ν).symm _
  exact (mp.measureReal_preimage (mb.preimage measurable_sample).nullMeasurableSet).symm

lemma ordered_law (h : Slice ν G N J b) (mb : MeasurableSet B) :
    mass ν (asRow (ordered J)) B - pointProb ν 2 B =
      b * firstMass ν N (single ⁻¹' B) - bothMass ν J B := by
  rw [asRow_mass (ordered_meas h.meas) mb,prob_two mb,
    ← h.law _ (mb.preimage measurable_single)]
  have a := mass_split (μ := ν.prod ν) h.meas (r := ordered J)
    (f := single ∘ Prod.fst) measurable_two mb
    (fun p hp => by simp [ordered,hp]) (fun p hp => by simp [ordered,hp])
  have c := mass_split (μ := ν.prod ν) h.meas (r := two) (f := two)
    measurable_two mb (fun _ _ => rfl) (fun _ _ => rfl)
  rw [a]
  conv_lhs => rhs; rw [c]
  rw [add_sub_add_right_eq_sub]
  rfl

lemma unordered_law (h : Slice ν G N J b) (hw : Admissible G W) (e : N = (covered W)ᶜ)
    (mb : MeasurableSet B) :
    mass ν (asRow (unordered J W)) B =
      bothMass ν J B + 2 * firstMass ν W (single ⁻¹' B) +
        ((ν.prod ν).real N - (ν.prod ν).real J) * pointProb ν 0 B := by
  subst N
  rw [asRow_mass (unordered_meas h.meas hw.1) mb,
    ← hit_winner hw (mb.preimage measurable_single)]
  have a := mass_split (μ := ν.prod ν) h.meas (r := unordered J W)
    (f := two) (pick_meas hw.1) mb
    (fun p hp => by simp [unordered,hp]) (fun p hp => by simp [unordered,hp])
  have off (p : S × S) (hp : p ∉ covered W) : pick W p = ∅ := by
    simp only [covered,mem_union,mem_preimage,not_or] at hp
    simp [pick,hp.1,hp.2]
  let A := pick W ⁻¹' B ∩ covered W
  let R := (covered W)ᶜ \ J
  have m : MeasurableSet R := (covered_meas hw.1).compl.diff h.meas
  have dj : Disjoint A R := disjoint_left.mpr fun _ ha hr => hr.1 ha.2
  have q : Jᶜ ∩ pick W ⁻¹' B = A ∪ {p ∈ R | (∅ : Cloud S) ∈ B} := by
    ext p
    by_cases hp : p ∈ covered W
    · have hn : p ∉ J := fun hj => h.sub hj hp
      simp [A,R,hp,hn]
    · simp [A,R,hp,off p hp,and_comm]
  rw [a,q]
  by_cases hv : (∅ : Cloud S) ∈ B
  · have eq : {p ∈ R | (∅ : Cloud S) ∈ B} = R := by ext; simp [hv]
    have r : (ν.prod ν).real R = (ν.prod ν).real (covered W)ᶜ - (ν.prod ν).real J :=
      measureReal_sdiff h.sub h.meas
    rw [eq,measureReal_union dj m,r,pointProb_zero (n := 1)]
    simp [hv,Measure.real,A,bothMass,add_assoc]
  · have eq : {p ∈ R | (∅ : Cloud S) ∈ B} = ∅ := by ext; simp [hv]
    rw [eq,union_empty,pointProb_zero (n := 1)]
    simp [hv,Measure.real,A,bothMass]

end TV
end EquivariantThinning
