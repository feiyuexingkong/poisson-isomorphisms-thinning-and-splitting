module

public import ProcessLaw
public import CubeIff

@[expose] public section

/-!
# Choosing from a pair and the obstruction at count two

The upper bound applies to an arbitrary measurable equivariant thinning,
without a diffuse invariant statistic. For the converse we use the
balanced ordered-pair law and verify the entire output measure on
unordered configurations, including empty outputs.
-/
open MeasureTheory Filter Set IIDCloud
noncomputable section
namespace EquivariantThinning
open Counts

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
variable {G : Set (S ≃ᵐ S)} {T : Cloud S → Cloud S} {C D : Set (S × S)}

/-- The pair obstruction defined by the supremum over admissible orientations. -/
def tau (ν : Measure S) (G : Set (S ≃ᵐ S)) :=
  1 - sSup {t : ℝ | ∃ D, Admissible G D ∧ (ν.prod ν).real (covered D) = t}

lemma tau_maximal (hD : Maximal ν G D) :
    tau ν G = (ν.prod ν).real (covered D)ᶜ := by
  have h : IsGreatest {t : ℝ | ∃ D, Admissible G D ∧ (ν.prod ν).real (covered D) = t}
      ((ν.prod ν).real (covered D)) := by
    refine ⟨⟨D,hD.1,rfl⟩,?_⟩
    rintro _ ⟨E,hE,rfl⟩
    exact hD.2 E hE
  rw [tau,h.csSup_eq,measureReal_compl (covered_meas hD.1.1)]
  simp [Measure.real]

lemma tau_unit (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S)) :
    0 ≤ tau ν G ∧ tau ν G ≤ 1 := by
  obtain ⟨D,hD⟩ := maximal_exists ν G
  rw [tau_maximal hD]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

lemma covered_bound (ν : Measure S) [IsProbabilityMeasure ν] (hC : Admissible G C) :
    (ν.prod ν).real (covered C) ≤ 1 - tau ν G := by
  obtain ⟨D,hD⟩ := maximal_exists ν G
  rw [tau_maximal hD,measureReal_compl (covered_meas hD.1.1),
    show (ν.prod ν).real univ = 1 by simp [Measure.real],sub_sub_cancel]
  exact hD.2 C hC

/-- Paper hypothesis (D). -/
def PairStatistic (ν : Measure S) (G : Set (S ≃ᵐ S)) : Prop :=
  ∃ r : S × S → ℝ, Measurable r ∧ Boxes.Diffuse ν r ∧
    (∀ x y, r (x,y) = r (y,x)) ∧ ∀ g ∈ G, ∀ x y, r (g x,g y) = r (x,y)

theorem pair_winner (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 - tau ν G) :
    ∃ C, Admissible G C ∧ SingletonLaw ν C t := by
  obtain ⟨r,mr,dr,sr,ir⟩ := hd
  obtain ⟨D,hD,rule⟩ := Boxes.selection_of_diffuse hG mr dr sr ir
  rw [tau_maximal hD] at h1
  exact rule t h0 h1

namespace Pair
open Cube

def single (x : S) : Cloud S := ⟨{x}⟩

omit [MeasurableSpace S] in
@[simp] lemma mem_single {x y : S} : y ∈ (single x).pts ↔ y = x :=
  Finset.mem_singleton

omit [MeasurableSpace S] in
@[simp] lemma card_single (x : S) : (single x).card = 1 := Finset.card_singleton _

omit [MeasurableSpace S] in
lemma single_inj : Function.Injective (single (S := S)) := by
  intro x y e
  have h : x ∈ (single y).pts := e ▸ mem_single.mpr (rfl : x = x)
  exact mem_single.mp h

lemma move_single (g : S ≃ᵐ S) (x : S) : (single x).move g = single (g x) := by
  apply Cloud.ext
  exact Finset.map_singleton _ _

lemma move_inj (g : S ≃ᵐ S) : Function.Injective (Cloud.move g) := by
  have inv (a : Cloud S) : (a.move g).move g.symm = a := by
    ext x
    simp [Cloud.move]
  exact Function.LeftInverse.injective (g := Cloud.move g.symm) inv

omit [MeasurableSpace S] in
lemma one_sample (x : Fin 1 → S) : sample x = single (x 0) := by
  apply Cloud.ext
  ext y
  rw [mem_sample (Function.injective_of_subsingleton (f := x)),mem_single]
  simp [eq_comm]

lemma measurable_single [MeasurableEq S] : Measurable (single (S := S)) := by
  have e : single = sample ∘ (fun x : S => fun _ : Fin 1 => x) :=
    funext fun x => (one_sample (fun _ => x)).symm
  rw [e]
  exact measurable_sample.comp (Measurable.of_eval fun _ => measurable_id)

lemma pointProb_one [MeasurableEq S] (ν : Measure S) [IsProbabilityMeasure ν]
    {B : Set (Cloud S)} (hB : MeasurableSet B) :
    pointProb ν 1 B = ν.real (single ⁻¹' B) := by
  rw [pointProb,← (measurePreserving_eval (fun _ : Fin 1 => ν) 0).measureReal_preimage
    (hB.preimage measurable_single).nullMeasurableSet]
  apply congrArg
  ext x
  simp only [mem_preimage,one_sample,Function.eval]

def two (p : S × S) : Cloud S := sample (duo p)

lemma duo_inj {x y : S} (h : x ≠ y) : Function.Injective (duo (x,y)) := by
  change ∀ ⦃u v : Fin 2⦄, duo (x,y) u = duo (x,y) v → u = v
  simp only [Fin.forall_fin_two]
  exact ⟨⟨fun _ => trivial,fun e => (h e).elim⟩,⟨fun e => (h e.symm).elim,fun _ => trivial⟩⟩

lemma mem_two {x y z : S} (h : x ≠ y) : z ∈ (two (x,y)).pts ↔ z = x ∨ z = y := by
  rw [two,mem_sample (duo_inj h),Fin.exists_fin_two]
  exact or_congr eq_comm eq_comm

lemma two_flip (x y : S) : two (x,y) = two (y,x) := by
  by_cases h : x = y
  · rw [h]
  ext z
  rw [mem_two h,mem_two (Ne.symm h),or_comm]

lemma move_two (g : S ≃ᵐ S) (x y : S) :
    two (g x,g y) = (two (x,y)).move g := by
  rw [two,duo_move]
  exact move_sample g _

lemma measurable_two [MeasurableEq S] : Measurable (two (S := S)) :=
  measurable_sample.comp MeasurableEquiv.finTwoArrow.symm.measurable

open scoped Classical in
def pick (C : Set (S × S)) (p : S × S) :=
  if p ∈ C then single p.1 else if p.swap ∈ C then single p.2 else ∅

def select (C : Set (S × S)) : LabelRule S 2 := pick C ∘ MeasurableEquiv.finTwoArrow

omit [MeasurableSpace S] in
lemma pick_flip (h : OneWay C) (x y : S) : pick C (x,y) = pick C (y,x) := by
  by_cases hx : (x,y) ∈ C
  · simp [pick,hx,h x y hx]
  · by_cases hy : (y,x) ∈ C <;> simp [pick,hx,hy]

lemma pick_sub (h : OneWay C) (p : S × S) : pick C p ⊆ two p := by
  rcases p with ⟨x,y⟩
  by_cases hx : (x,y) ∈ C
  · have he : x ≠ y := fun e => h x y hx (by simpa only [e] using hx)
    rw [pick,ite_eq_left hx]
    exact Finset.singleton_subset_iff.mpr ((mem_two he).mpr (Or.inl rfl))
  · by_cases hy : (y,x) ∈ C
    · have he : y ≠ x := fun e => h y x hy (by simpa only [e] using hy)
      rw [pick_flip h,two_flip,pick,ite_eq_left hy]
      exact Finset.singleton_subset_iff.mpr ((mem_two he).mpr (Or.inl rfl))
    · simp only [pick,Prod.swap_prod_mk,ite_eq_right hx,ite_eq_right hy]
      exact empty_subset _

lemma pick_meas [MeasurableEq S] (h : MeasurableSet C) : Measurable (pick C) :=
  Measurable.ite h (measurable_single.comp measurable_fst)
    (Measurable.ite (h.preimage measurable_swap) (measurable_single.comp measurable_snd)
      measurable_const)

lemma pick_row [MeasurableEq S] (h : Admissible G C) : Row G (select C) where
  meas := (pick_meas h.1).comp MeasurableEquiv.finTwoArrow.measurable
  sub := by
    intro x
    have e := pick_sub h.2.2 (MeasurableEquiv.finTwoArrow x)
    rw [two,duo,MeasurableEquiv.symm_apply_apply] at e
    exact e
  labels := by
    intro π x
    change pick C (x (π 0),x (π 1)) = pick C (x 0,x 1)
    have d := π.injective.ne (by decide : (0:Fin 2) ≠ 1)
    have e : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by omega
    rcases e with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    · rw [a,b,pick_flip h.2.2]
  equiv := by
    intro g hg x
    change pick C (g (x 0),g (x 1)) = (pick C (x 0,x 1)).move g
    by_cases h0 : (x 0,x 1) ∈ C <;> by_cases h1 : (x 1,x 0) ∈ C <;>
      simp [pick,h.2.1 g hg,h0,h1,move_single]

lemma pick_hit {t : ℝ} (h : Admissible G C) (law : SingletonLaw ν C t)
    {B : Set (Cloud S)} (m : MeasurableSet (single ⁻¹' B)) :
    (ν.prod ν).real (pick C ⁻¹' B ∩ covered C) = t * ν.real (single ⁻¹' B) := by
  let A := C ∩ Prod.fst ⁻¹' (single ⁻¹' B)
  have ma : MeasurableSet A := h.1.inter (m.preimage measurable_fst)
  have eq : pick C ⁻¹' B ∩ covered C = A ∪ Prod.swap ⁻¹' A := by
    ext ⟨x,y⟩
    by_cases hx : (x,y) ∈ C
    · simp [A,covered,pick,hx,h.2.2 x y hx]
    · by_cases hy : (y,x) ∈ C <;> simp [A,covered,pick,hx,hy]
  have dj : Disjoint A (Prod.swap ⁻¹' A) :=
    disjoint_left.mpr fun ⟨x,y⟩ ha hb => h.2.2 x y ha.1 hb.1
  have sw : MeasurePreserving Prod.swap (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
  rw [eq,measureReal_union dj (ma.preimage measurable_swap),
    sw.measureReal_preimage ma.nullMeasurableSet,← two_mul,← law _ m,← Boxes.flag_int A ma]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ C <;> by_cases e : single p.1 ∈ B <;>
    simp [A,mark,flag,hp,e]

lemma pick_law [MeasurableEq S] {t : ℝ} (h : Admissible G C) (law : SingletonLaw ν C t)
    {B : Set (Cloud S)} (m : MeasurableSet B) :
    (iid ν 2).real (select C ⁻¹' B) =
      (1-t) * pointProb ν 0 B + t * pointProb ν 1 B := by
  have hit := pick_hit h law (m.preimage measurable_single)
  have tot := pick_hit (B := univ) h law (MeasurableSet.univ.preimage measurable_single)
  simp [Measure.real] at tot
  have e : (ν.prod ν).real (covered C) = t := tot
  have en : (ν.prod ν).real (covered C)ᶜ = 1 - t := by
    rw [measureReal_compl (covered_meas h.1),e]
    simp [Measure.real]
  rw [select,Set.preimage_comp,(measurePreserving_finTwoArrow ν).measureReal_preimage
    (m.preimage (pick_meas h.1)).nullMeasurableSet,pointProb_one ν m,← hit,
    pointProb_zero (n := 2)]
  have off (p : S × S) (hp : p ∉ covered C) : pick C p = ∅ := by
    simp only [covered,mem_union,mem_preimage,not_or] at hp
    simp [pick,hp.1,hp.2]
  by_cases z : (∅ : Cloud S) ∈ B
  · have eq : pick C ⁻¹' B = (covered C)ᶜ ∪ (pick C ⁻¹' B ∩ covered C) := by
      ext p
      by_cases hp : p ∈ covered C
      · simp [hp]
      · simp [hp,off p hp,z]
    have dj : Disjoint (covered C)ᶜ (pick C ⁻¹' B ∩ covered C) :=
      disjoint_left.mpr fun _ ha hb => ha hb.2
    conv_lhs => rw [eq,measureReal_union' dj (covered_meas h.1).compl,en]
    simp [Measure.real,z]
  · have eq : pick C ⁻¹' B = pick C ⁻¹' B ∩ covered C := by
      ext p
      by_cases hp : p ∈ covered C
      · simp [hp]
      · simp [hp,off p hp,z]
    conv_lhs => rw [eq]
    simp [Measure.real,z]

def choosesFirst (T : Cloud S → Cloud S) :=
  {p : S × S | p.1 ≠ p.2 ∧ T (two p) = single p.1}

lemma admissible_first [StandardBorelSpace S] (h : Thinning G T) :
    Admissible G (choosesFirst T) := by
  refine ⟨(measurableSet_eq_fun measurable_fst measurable_snd).compl.inter
    (measurableSet_eq_fun (h.meas.comp measurable_two) (measurable_single.comp measurable_fst)),
    ?_,?_⟩
  · intro g hg x y
    change (g x ≠ g y ∧ T (two (g x,g y)) = single (g x)) ↔
      x ≠ y ∧ T (two (x,y)) = single x
    rw [move_two,h.equiv g hg,← move_single,(move_inj g).eq_iff,g.injective.ne_iff]
  · intro x y h1 h2
    have a : T (two (y,x)) = single y := h2.2
    rw [two_flip] at a
    exact h1.1 (single_inj (h1.2.symm.trans a))

lemma first_covers_one (h : Thinning G T) {x y : S}
    (he : (T (two (x,y))).card = 1) : (x,y) ∈ covered (choosesFirst T) := by
  have hxy : x ≠ y := by
    intro eq
    subst y
    have bad : ¬ Function.Injective (duo (x,x)) := fun hx =>
      (by decide : (0:Fin 2) ≠ 1) (hx (by rfl))
    simp [two,sample,bad,h.empty] at he
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp he
  have e : T (two (x,y)) = single z := Cloud.ext hz
  have hz' : z ∈ (two (x,y)).pts :=
    h.sub _ (by rw [e]; exact mem_single.mpr rfl)
  rcases (mem_two hxy).mp hz' with rfl|rfl
  · exact Or.inl ⟨hxy,e⟩
  · exact Or.inr ⟨hxy.symm,(congrArg T (two_flip _ _)).trans e⟩

/-- No invariant orientation, statistic, or independence hypothesis on the output
is required for the upper bound. -/
theorem singleton_upper [StandardBorelSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (h : Thinning G T) :
    pointProb ν 2 (T ⁻¹' {c | c.card = 1}) ≤ 1 - tau ν G := by
  have mp : MeasurePreserving duo (ν.prod ν) (iid ν 2) :=
    (measurePreserving_finTwoArrow ν).symm _
  have m : MeasurableSet (sample (n := 2) ⁻¹' (T ⁻¹' {c | c.card = 1})) :=
    ((measurableSet_eq_fun measurable_card measurable_const).preimage h.meas).preimage
      measurable_sample
  rw [pointProb,← mp.measureReal_preimage m.nullMeasurableSet]
  exact (measureReal_mono fun ⟨_,_⟩ he => first_covers_one h he).trans
    (covered_bound ν (admissible_first h))

theorem deliver_pair [MeasurableEq S] (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G) {p q : Counts.Seq} {M : ℕ → Counts.Seq}
    (hq : Law q) (hM : Plan p q (tau ν G) M) (he : q 2 < p 2) :
    ∃ f : LabelRule S 2, Row G f ∧ Delivers ν (p 2) (M 2) f := by
  have pos : 0 < p 2 := (hq.nonneg _).trans_lt he
  let t := M 2 1 / p 2
  have t0 : 0 ≤ t := div_nonneg (hM.nonneg _ _) pos.le
  have t1 : t ≤ 1 - tau ν G := (div_le_iff₀ pos).mpr (hM.pair he)
  obtain ⟨C,hC,law⟩ := pair_winner hG hd t0 t1
  have hm : M 2 0 + M 2 1 = p 2 := by
    have s : HasSum (M 2) (before (M 2) 2) :=
      hasSum_sum_of_ne_finset_zero fun k hk => hM.drop 2 he _ (le_of_not_gt (mt Finset.mem_range.mpr hk))
    simpa [before_succ,before_zero] using s.unique (hM.row 2)
  have one : p 2 * t = M 2 1 := mul_div_cancel₀ _ pos.ne'
  refine ⟨select C,pick_row hC,delivers_finite (hM.drop 2 he) ?_⟩
  intro B hB
  rw [pick_law hC law hB,Fin.sum_univ_two]
  change M 2 0 * pointProb ν 0 B + M 2 1 * pointProb ν 1 B = _
  rw [mul_add,← mul_assoc,← mul_assoc,one,mul_sub,mul_one,one,← hm,add_sub_cancel_right]

end Pair
end EquivariantThinning
