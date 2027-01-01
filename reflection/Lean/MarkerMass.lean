module

public import MarkerCut

@[expose] public section

/-! # The next marker is finite, with a fresh independent tail -/

open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Marker

open RenewalSymmetry.Segment (Piece mk_meas front drop front_meas drop_meas product
  iid finite Colors select_meas halves combine halves_iid halves_meas combine_iid
  backward backward_meas backward_twice turn turn_preserves sigma_meas relabel reflected
  offset accumulated acc_step offset_step offset_zero offset_mono cover stitch stitch_point
  stitch_meas stitch_roll stitch_pos duration duration_meas mirror )


variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {L R : Set E}
variable [IsProbabilityMeasure μ]

def conditioned (μ : Measure E) [IsProbabilityMeasure μ] (L R : Set E) :=
  (μ L * μ R)⁻¹ • (iid ℕ μ).restrict (start L R)

lemma start_mass (l : MeasurableSet L) (r : MeasurableSet R) (μ : Measure E)
    [IsProbabilityMeasure μ] : iid ℕ μ (start L R) = μ L * μ R := by
  change iid ℕ μ ((fun x => (x 0,x 1)) ⁻¹' (L ×ˢ R)) = _
  rw [← Measure.map_apply (by fun_prop) (l.prod r),
    Measure.infinitePi_map_eval_prod (show (0:ℕ) ≠ 1 by decide), Measure.prod_prod]

lemma hit_mass (c : Colors μ L R) :
    iid ℕ μ (hit L R 0) = (μ R * μ L) * (μ L * μ R) := by
  let V := {x : Fin 2 → E | x 0 ∈ R ∧ x 1 ∈ L}
  have m : MeasurableSet V := by
    have f (i : Fin 2) : Measurable (fun x : Fin 2 → E => x i) := measurable_pi_apply _
    exact (f 0 c.right).inter (f 1 c.left)
  have t : iid ℕ μ (start R L) = finite μ 2 V := by
    have k := product μ 2 m (MeasurableSet.univ (α := ℕ → E))
    rwa [Set.preimage_univ,Set.inter_univ,measure_univ,mul_one] at k
  have d : hit L R 0 = front 2 ⁻¹' V ∩ drop 2 ⁻¹' start L R := by
    ext x
    change (x 0 ∈ R ∧ x 1 ∈ L ∧ x 2 ∈ L ∧ x 3 ∈ R) ↔
      (x 0 ∈ R ∧ x 1 ∈ L) ∧ x 2 ∈ L ∧ x 3 ∈ R
    tauto
  rw [d,product μ 2 m (start_meas c.left c.right),← t,start_mass c.right c.left,
    start_mass c.left c.right]
 

lemma missed_null (c : Colors μ L R) : iid ℕ μ (missed L R) = 0 := by
  let N := {y : Fin 4 → E | y 0 ∈ R ∧ y 1 ∈ L ∧ y 2 ∈ L ∧ y 3 ∈ R}
  have mn : MeasurableSet N := by
    have e (i : Fin 4) : Measurable (fun y : Fin 4 → E => y i) := measurable_pi_apply _
    exact (e 0 c.right).inter ((e 1 c.left).inter ((e 2 c.left).inter (e 3 c.right)))
  have pos : finite μ 4 N ≠ 0 := by
    have h : iid ℕ μ (hit L R 0) = finite μ 4 N := by
      have k := product μ 4 mn (MeasurableSet.univ (α := ℕ → E))
      rw [Set.preimage_univ,Set.inter_univ,measure_univ,mul_one] at k
      exact k
    rw [← h,hit_mass c]
    exact mul_ne_zero (mul_ne_zero c.pr c.pl) (mul_ne_zero c.pl c.pr)
  have small : finite μ 4 Nᶜ < 1 :=
    lt_of_le_of_ne prob_le_one (fun h => pos ((prob_compl_eq_one_iff mn).mp h))
  have sub : missed L R ⊆ front 4 ⁻¹' Nᶜ ∩ drop 4 ⁻¹' missed L R := by
    intro x hx
    refine ⟨hx 0,?_⟩
    intro n hn
    apply hx (4+n)
    simpa only [hit,mem_ofPred_eq,drop,Nat.add_assoc] using hn
  have h := measure_mono (μ := iid ℕ μ) sub
  rw [product μ 4 mn.compl (missed_meas c.left c.right)] at h
  by_contra bad
  have e := ENNReal.mul_lt_mul_left bad (measure_ne_top _ _) small
  rw [one_mul] at e
  exact e.not_ge h

lemma conditioned_prob (c : Colors μ L R) : IsProbabilityMeasure (conditioned μ L R) := by
  constructor
  rw [conditioned,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    start_mass c.left c.right,ENNReal.inv_mul_cancel (mul_ne_zero c.pl c.pr)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]

lemma conditioned_apply {s : Set (ℕ → E)} (l : MeasurableSet L) (r : MeasurableSet R) (μ : Measure E)
    [IsProbabilityMeasure μ] :
    conditioned μ L R s = (μ L * μ R)⁻¹ * iid ℕ μ (s ∩ start L R) := by
  rw [conditioned,smul_apply,smul_eq_mul,Measure.restrict_apply' (start_meas l r)]

lemma partition (c : Colors μ L R) {U : Set (ℕ → E)} (hu : MeasurableSet U) :
    iid ℕ μ (U ∩ start L R) = ∑' n, iid ℕ μ (U ∩ event L R n) := by
  have h : ⋃ n, U ∩ event L R n = (U ∩ start L R) \ missed L R := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_inter_iff,event_iff c.disjoint,Set.mem_sdiff]
    exact ⟨fun ⟨_,a,b,e,_⟩ => ⟨⟨a,b⟩,e⟩,fun ⟨⟨a,b⟩,e⟩ => ⟨_,a,b,e,rfl⟩⟩
  rw [← measure_sdiff_null (missed_null c),← h]
  apply measure_iUnion
  · intro i j neq
    apply Set.disjoint_left.mpr
    intro x a b
    have e := ((event_iff c.disjoint).mp a.2).2.2
    exact neq (e.symm.trans ((event_iff c.disjoint).mp b.2).2.2)
  exact fun _ => hu.inter (event_meas c.left c.right _)

omit [IsProbabilityMeasure μ] in
lemma cell (c : Colors μ L R) (A : Set (Piece E)) (B : Set (ℕ → E)) (n : ℕ) :
    ((fun x => (take L R x, remain L R x)) ⁻¹' (A ×ˢ B)) ∩ event L R n =
    (front (n+2) ⁻¹' ((fun y => (⟨n,y⟩ : Piece E)) ⁻¹' A ∩ good L R n)) ∩
    (drop (n+2) ⁻¹' (B ∩ start L R)) := by
  ext x
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    have j := ((event_iff c.disjoint).mp e).2.2
    change (⟨cut L R x,front (cut L R x+2) x⟩ : Piece E) ∈ A at a
    change drop (cut L R x+2) x ∈ B at b
    rw [j] at a b
    exact ⟨⟨a,e.1⟩,b,e.2⟩
  rintro ⟨⟨a,e⟩,b,d⟩
  have f : x ∈ event L R n := ⟨e,d⟩
  have j := ((event_iff c.disjoint).mp f).2.2
  refine ⟨⟨?_,?_⟩,f⟩
  · change (⟨cut L R x,front (cut L R x+2) x⟩ : Piece E) ∈ A
    rw [j];exact a
  change drop (cut L R x+2) x ∈ B
  rw [j];exact b

theorem first_rectangle (c : Colors μ L R) {A : Set (Piece E)} {B : Set (ℕ → E)}
    (a : MeasurableSet A) (b : MeasurableSet B) :
    conditioned μ L R ((fun x => (take L R x, remain L R x)) ⁻¹' (A ×ˢ B)) =
      law μ L R A * conditioned μ L R B := by
  have q := (take_meas c.left c.right).prodMk (remain_meas c.left c.right)
  rw [conditioned_apply c.left c.right,partition c (q (a.prod b)),conditioned_apply c.left c.right,law,
    Measure.sum_apply _ a,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [cell c A B n,product μ (n+2) ((mk_meas n a).inter (good_meas c.left c.right _))
    (b.inter (start_meas c.left c.right)),Measure.map_apply (mk_meas n) a,
    Measure.restrict_apply (mk_meas n a)]
  ac_rfl

theorem law_prob (c : Colors μ L R) : IsProbabilityMeasure (law μ L R) := by
  have := conditioned_prob c
  constructor
  simpa using (first_rectangle c MeasurableSet.univ MeasurableSet.univ).symm

theorem first_fresh (c : Colors μ L R) :
    MeasurePreserving (fun x => (take L R x, remain L R x))
      (conditioned μ L R) ((law μ L R).prod (conditioned μ L R)) := by
  have := conditioned_prob c
  have := law_prob c
  have m := (take_meas c.left c.right).prodMk (remain_meas c.left c.right)
  refine ⟨m,(Measure.prod_eq ?_).symm⟩
  intro s t a b
  rw [Measure.map_apply m (a.prod b)]
  exact first_rectangle c a b

end RenewalSymmetry.Marker
