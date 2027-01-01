module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

/-!
# Pair balancing for equivariant thinning

The blocked set is the part of the ordered pair space on which a maximal
invariant partial choice cannot be extended on a set of positive measure.
No countability or topology is assumed on the set of transformations.
-/
noncomputable section
namespace EquivariantThinning

variable {S : Type*} [MeasurableSpace S]

def Stable (G : Set (S ≃ᵐ S)) (N : Set (S × S)) : Prop :=
  ∀ g ∈ G, ∀ x y, (g x, g y) ∈ N ↔ (x,y) ∈ N

def OneWay (D : Set (S × S)) : Prop :=
  ∀ x y, (x,y) ∈ D → (y,x) ∉ D

def Blocked (μ : Measure S) (G : Set (S ≃ᵐ S)) (N : Set (S × S)) : Prop :=
  ∀ D ⊆ N, MeasurableSet D → Stable G D → OneWay D → (μ.prod μ) D = 0

def mark (N : Set (S × S)) : S × S → ℝ := N.indicator (fun _ => (1 : ℝ))

def degree (μ : Measure S) (N : Set (S × S)) (x : S) : ℝ :=
  ∫ y, mark N (x,y) ∂μ

def weight (μ : Measure S) (N : Set (S × S)) (x y : S) : ℝ :=
  (1 + degree μ N x - degree μ N y) / 2

variable {G : Set (S ≃ᵐ S)} {N : Set (S × S)} {μ : Measure S} [IsProbabilityMeasure μ]

lemma mark_measurable (hN : MeasurableSet N) : Measurable (mark N) :=
  measurable_const.indicator hN

lemma mark_integrable (hN : MeasurableSet N) : Integrable (mark N) (μ.prod μ) :=
  (integrable_const (1 : ℝ)).indicator hN

lemma degree_measurable (hN : MeasurableSet N) : Measurable (degree μ N) :=
  (mark_measurable hN).stronglyMeasurable.integral_prod_right'.measurable

lemma degree_integrable (hN : MeasurableSet N) : Integrable (degree μ N) μ :=
  (mark_integrable hN).integral_prod_left

lemma degree_mean (hN : MeasurableSet N) :
    ∫ x, degree μ N x ∂μ = (μ.prod μ).real N := by
  unfold degree
  rw [← integral_prod (mark N) (mark_integrable hN)]
  exact integral_indicator_one hN

lemma mark_section (hN : MeasurableSet N) (x : S) :
    Integrable (fun y => mark N (x,y)) μ := by
  exact (integrable_const (1 : ℝ)).indicator (measurable_prodMk_left hN)

lemma degree_bounds (hN : MeasurableSet N) (x : S) :
    0 ≤ degree μ N x ∧ degree μ N x ≤ 1 := by
  constructor
  · exact integral_nonneg fun y => indicator_nonneg (fun _ _ => zero_le_one) _
  · calc
      _ ≤ ∫ _ : S, (1 : ℝ) ∂μ :=
        integral_mono (mark_section hN x) (integrable_const _) (by
          intro y
          by_cases h : (x,y) ∈ N <;> simp [mark, h])
      _ = 1 := by simp

omit [IsProbabilityMeasure μ] in
lemma degree_stable (hG : ∀ g ∈ G, MeasurePreserving g μ μ)
    (sN : Stable G N) (g : S ≃ᵐ S) (hg : g ∈ G) (x : S) :
    degree μ N (g x) = degree μ N x := by
  unfold degree
  rw [← (hG g hg).integral_comp' (fun y => mark N (g x, y))]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : (x,y) ∈ N <;> simp [mark, sN g hg x y, h]

lemma weight_bounds (hN : MeasurableSet N) (x y : S) :
    0 ≤ weight μ N x y ∧ weight μ N x y ≤ 1 := by
  obtain ⟨a,b⟩ := degree_bounds (μ := μ) hN x
  obtain ⟨c,d⟩ := degree_bounds (μ := μ) hN y
  unfold weight
  constructor <;> linarith

lemma weight_flip (μ : Measure S) (N : Set (S × S)) (x y : S) :
    weight μ N x y + weight μ N y x = 1 := by
  unfold weight
  ring

omit [IsProbabilityMeasure μ] in
/-- An invariant real score cannot distinguish the ends of blocked pairs. -/
theorem blocked_scores (hN : MeasurableSet N) (sN : Stable G N) (hB : Blocked μ G N)
    (u : S → ℝ) (hu : Measurable u) (su : ∀ g ∈ G, ∀ x, u (g x) = u x) :
    ∀ᵐ p ∂μ.prod μ, p ∈ N → u p.1 = u p.2 := by
  have ha : (μ.prod μ) (N ∩ {p : S × S | u p.1 < u p.2}) = 0 := by
    apply hB _ inter_subset_left
    · exact hN.inter (measurableSet_lt (hu.comp measurable_fst) (hu.comp measurable_snd))
    · intro g hg x y
      simp only [mem_inter_iff, mem_ofPred_eq, sN g hg, su g hg]
    · intro x y hp hq
      exact lt_asymm (show u x < u y from hp.2) hq.2
  have hb : (μ.prod μ) (N ∩ {p : S × S | u p.2 < u p.1}) = 0 := by
    apply hB _ inter_subset_left
    · exact hN.inter (measurableSet_lt (hu.comp measurable_snd) (hu.comp measurable_fst))
    · intro g hg x y
      simp only [mem_inter_iff, mem_ofPred_eq, sN g hg, su g hg]
    · intro x y hp hq
      exact lt_asymm (show u y < u x from hp.2) hq.2
  rw [ae_iff]
  apply measure_mono_null _ (measure_union_null ha hb)
  intro p hp
  change ¬ (p ∈ N → u p.1 = u p.2) at hp
  have h := not_imp.mp hp
  rcases lt_or_gt_of_ne h.2 with hlt | hgt
  · exact Or.inl ⟨h.1, hlt⟩
  · exact Or.inr ⟨h.1, hgt⟩

/-- The singleton density is constant, even for inhomogeneous blocked sections. -/
theorem balance (hG : ∀ g ∈ G, MeasurePreserving g μ μ)
    (hN : MeasurableSet N) (sN : Stable G N) (hB : Blocked μ G N) :
    ∀ᵐ x ∂μ, ∫ y, 2 * (1 - mark N (x,y)) * weight μ N x y ∂μ =
      1 - (μ.prod μ).real N := by
  have h := blocked_scores hN sN hB (degree μ N) (degree_measurable hN) (degree_stable hG sN)
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  calc
    _ = ∫ y, ((1 + degree μ N x) - degree μ N y) - mark N (x,y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hx] with y hy
      by_cases hp : (x,y) ∈ N
      · simp only [mark, indicator_of_mem hp, weight, hy hp]
        ring
      · simp only [mark, indicator_of_notMem hp, weight]
        ring
    _ = _ := by
      have hi : Integrable (fun y => (1 + degree μ N x) - degree μ N y) μ :=
        (integrable_const _).sub (degree_integrable hN)
      rw [integral_sub hi (mark_section hN x),
          integral_sub (integrable_const (1 + degree μ N x)) (degree_integrable hN),
          degree_mean hN, integral_const]
      change (μ.real univ • (1 + degree μ N x) - (μ.prod μ).real N) - degree μ N x = _
      simp [Measure.real]
      ring


/-- All pairs on which the partial orientation makes a decision. -/
def covered (D : Set (S × S)) := D ∪ Prod.swap ⁻¹' D

lemma covered_meas {D : Set (S × S)} (h : MeasurableSet D) :
    MeasurableSet (covered D) :=
  h.union (measurable_swap h)

lemma covered_stable {D : Set (S × S)} (h : Stable G D) :
    Stable G (covered D) := by
  intro g hg x y
  change ((g x,g y) ∈ D ∨ (g y,g x) ∈ D) ↔ (x,y) ∈ D ∨ (y,x) ∈ D
  rw [h g hg,h g hg]

omit [MeasurableSpace S] in
lemma covered_flip (D : Set (S × S)) (x y : S) :
    (x,y) ∈ covered D ↔ (y,x) ∈ covered D :=
  or_comm

/-- Take the first defined choice in a countable list, respecting both orders. -/
def firstDefined (D : ℕ → Set (S × S)) : Set (S × S) :=
  ⋃ n, D n \ ⋃ k : ℕ, ⋃ (_ : k < n), covered (D k)

lemma first_meas {D : ℕ → Set (S × S)} (hm : ∀ n, MeasurableSet (D n)) :
    MeasurableSet (firstDefined D) :=
  .iUnion (fun n => (hm n).diff (.iUnion (fun k => .iUnion (fun _ => covered_meas (hm k)))))

omit [MeasurableSpace S] in
lemma first_mem {D : ℕ → Set (S × S)} {x y : S} :
    (x,y) ∈ firstDefined D ↔
      ∃ n, (x,y) ∈ D n ∧ ∀ k < n, (x,y) ∉ covered (D k) := by
  simp [firstDefined]

lemma first_stable {D : ℕ → Set (S × S)} (hs : ∀ n, Stable G (D n)) :
    Stable G (firstDefined D) := by
  intro g hg x y
  simp only [first_mem, fun n => hs n g hg x y,
    fun k => covered_stable (hs k) g hg x y]

omit [MeasurableSpace S] in
lemma first_oneWay {D : ℕ → Set (S × S)} (ha : ∀ n, OneWay (D n)) :
    OneWay (firstDefined D) := by
  intro x y h h'
  obtain ⟨n,hn,hne⟩ := first_mem.mp h
  obtain ⟨m,hm,hme⟩ := first_mem.mp h'
  rcases lt_trichotomy n m with hl | he | hg
  · exact hme n hl (Or.inr hn)
  · subst m
    exact ha n x y hn hm
  · exact hne m hg (Or.inr hm)

omit [MeasurableSpace S] in
lemma first_covers (D : ℕ → Set (S × S)) (k : ℕ) :
    covered (D k) ⊆ covered (firstDefined D) := by
  classical
  rintro ⟨x,y⟩ h
  have e : ∃ n, (x,y) ∈ covered (D n) := ⟨k,h⟩
  have he := Nat.find_spec e
  have hm := @Nat.find_min _ _ e
  rcases he with f | b
  · exact Or.inl (first_mem.mpr ⟨_,f,fun j hj => hm hj⟩)
  · apply Or.inr
    change (y,x) ∈ firstDefined D
    apply first_mem.mpr
    exact ⟨Nat.find e,b,fun j hj h => hm hj ((covered_flip _ y x).mp h)⟩

def Admissible (G : Set (S ≃ᵐ S)) (D : Set (S × S)) :=
  MeasurableSet D ∧ Stable G D ∧ OneWay D

def Maximal (μ : Measure S) (G : Set (S ≃ᵐ S)) (D : Set (S × S)) :=
  Admissible G D ∧ ∀ E, Admissible G E →
    (μ.prod μ).real (covered E) ≤ (μ.prod μ).real (covered D)

theorem maximal_exists (μ : Measure S) [IsProbabilityMeasure μ] (G : Set (S ≃ᵐ S)) :
    ∃ D, Maximal μ G D := by
  let V : Set ℝ := {t | ∃ D, Admissible G D ∧ (μ.prod μ).real (covered D) = t}
  have e : V.Nonempty := by
    have ha : Admissible G (∅ : Set (S × S)) :=
      ⟨MeasurableSet.empty, fun _ _ _ _ => Iff.rfl, fun _ _ hx => False.elim hx⟩
    exact ⟨_,∅,ha,rfl⟩
  have b : BddAbove V := by
    refine ⟨1, ?_⟩
    rintro a ⟨D,_,rfl⟩
    exact measureReal_le_one
  obtain ⟨v,_,hv,hm⟩ := exists_seq_tendsto_sSup e b
  have hd : ∀ n, ∃ D, Admissible G D ∧ (μ.prod μ).real (covered D) = v n := hm
  choose D hD hw using hd
  refine ⟨firstDefined D, ⟨first_meas (fun n => (hD n).1),
     first_stable (fun n => (hD n).2.1), first_oneWay (fun n => (hD n).2.2)⟩, ?_⟩
  intro E hE
  refine le_trans (b := sSup V) (le_csSup b ⟨E,hE,rfl⟩) (le_of_tendsto hv ?_)
  filter_upwards with n
  rw [← hw]
  exact measureReal_mono (first_covers D n)

omit [IsProbabilityMeasure μ] in
lemma uncovered_stable {D : Set (S × S)} (sD : Stable G D) :
    Stable G (covered D)ᶜ := by
  intro g hg x y
  exact not_congr (covered_stable sD g hg x y)

theorem maximal_blocked {D : Set (S × S)} (h : Maximal μ G D) :
    Blocked μ G (covered D)ᶜ := by
  rcases h with ⟨⟨md,sd,od⟩,maximal⟩
  intro E sub me se oe
  have adm : Admissible G (D ∪ E) := by
    refine ⟨md.union me, ?_, ?_⟩
    · intro g hg x y
      simp only [mem_union, sd g hg, se g hg]
    · intro x y hxy hyx
      rcases hxy with hxy|hxy <;> rcases hyx with hyx|hyx
      · exact od x y hxy hyx
      · exact sub hyx (Or.inr hxy)
      · exact sub hxy (Or.inr hyx)
      · exact oe x y hxy hyx
  have hd : Disjoint (covered D) E :=
    disjoint_left.mpr (fun _ h1 h2 => sub h2 h1)
  have incl : covered D ∪ E ⊆ covered (D ∪ E) := by
    rintro p ((h|h)|h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
  have hle := (measureReal_mono incl).trans (maximal _ adm)
  rw [measureReal_union hd me] at hle
  apply (measureReal_eq_zero_iff).mp
  exact le_antisymm (by linarith) ENNReal.toReal_nonneg

/-- A maximizing orientation exists and its entire complement admits the balancing formula. -/
theorem maximal_balance (μ : Measure S) [IsProbabilityMeasure μ]
    (hG : ∀ g ∈ G, MeasurePreserving g μ μ) :
    ∃ D, Maximal μ G D ∧
      ∀ᵐ x ∂μ, ∫ y, 2 * (1 - mark (covered D)ᶜ (x,y)) *
        weight μ (covered D)ᶜ x y ∂μ = 1 - (μ.prod μ).real (covered D)ᶜ := by
  obtain ⟨D,hD⟩ := maximal_exists μ G
  exact ⟨D,hD,balance hG (covered_meas hD.1.1).compl (uncovered_stable hD.1.2.1)
    (maximal_blocked hD)⟩

end EquivariantThinning
