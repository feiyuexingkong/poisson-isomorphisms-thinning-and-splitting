module

public import ConditionalOrder

@[expose] public section

/-!
# Every distribution on strictly smaller counts

Use an interval of length b(k)/w for the requested count k. The test
on the first k coordinates in order ρ omits the coordinate ρ(k).
This proves the product law at each count before the order is forgotten.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace Ordering
open Counts Cube

variable {S : Type*} [MeasurableSpace S] {n : ℕ}
variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)}
variable {E : P n → Set (Fin n → S)} {v : (Fin n → S) → ℝ}
variable {b : Counts.Seq} {w : ℝ}

def initial (i : Fin n) (ρ : P n) (x : Fin n → S) :=
  take i.isLt.le (perm ρ x)

lemma meas_initial (i : Fin n) (ρ : P n) : Measurable (initial (S := S) i ρ) :=
  Measurable.of_eval fun j => measurable_pi_apply (ρ (Fin.castLE i.isLt.le j))

lemma mp_initial (ν : Measure S) [IsProbabilityMeasure ν] (i : Fin n) (ρ : P n) :
    MeasurePreserving (initial i ρ) (iid ν n) (iid ν i) :=
  (mp_take ν i.isLt.le).comp (mp_perm ν ρ)

omit [MeasurableSpace S] in
lemma initial_blind (i : Fin n) (ρ : P n) (A : Set (Fin i.val → S)) :
    Blind (ρ i) (initial i ρ ⁻¹' A) := by
  intro x y he
  have e : initial i ρ x = initial i ρ y := by
    funext j
    exact he _ (ρ.injective.ne (fun h => j.isLt.ne (congrArg Fin.val h)))
  rw [mem_preimage,mem_preimage,e]

lemma slice (o : Conditional ν G E v) (ρ : P n) {a c : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1) {H : Set (Fin n → S)}
    (mh : MeasurableSet H) (bh : ∃ i, Blind i H) :
    (iid ν n).real ((E ρ ∩ {x | v x ∈ Ioc a c}) ∩ H) =
      ((c-a) / size n) * (iid ν n).real H := by
  let D (s : ℝ) := E ρ ∩ {x | v x ≤ s} ∩ H
  have sub : D a ⊆ D c := fun _ h => ⟨⟨h.1.1,le_trans h.1.2 hac⟩,h.2⟩
  have m : MeasurableSet (D a) :=
    ((o.meas ρ).inter (measurableSet_le o.vmeas measurable_const)).inter mh
  have eq : (E ρ ∩ {x | v x ∈ Ioc a c}) ∩ H = D c \ D a := by
    ext x
    simp only [D,mem_inter_iff,mem_ofPred_eq,mem_Ioc,Set.mem_sdiff]
    constructor
    · rintro ⟨⟨h,lt,le⟩,k⟩
      exact ⟨⟨⟨h,le⟩,k⟩,fun r => lt.not_ge r.1.2⟩
    · rintro ⟨⟨⟨h,le⟩,k⟩,z⟩
      exact ⟨⟨h,lt_of_not_ge (fun a => z ⟨⟨h,a⟩,k⟩),le⟩,k⟩
  rw [eq,measureReal_sdiff sub m]
  unfold D
  rw [o.joint ρ c (ha.trans hac) hc H mh bh,o.joint ρ a ha (hac.trans hc) H mh bh]
  ring

structure Schedule (n : ℕ) (b : Counts.Seq) (w : ℝ) : Prop where
  pos : 0 < w
  nonneg : ∀ k, 0 ≤ b k
  total : HasSum b w
  supp : ∀ k, n ≤ k → b k = 0

lemma Schedule.sum (s : Schedule n b w) : ∑ i : Fin n, b i = w := by
  rw [← Finset.sum_range b]
  exact (hasSum_sum_of_ne_finset_zero (f := b) (s := Finset.range n) fun k hk =>
    s.supp k (le_of_not_gt (mt Finset.mem_range.mpr hk))).unique s.total

def cut (b : Counts.Seq) (w : ℝ) (k : ℕ) := before b k / w

lemma Schedule.mono (s : Schedule n b w) : Monotone (cut b w) :=
  fun _ _ h => div_le_div_of_nonneg_right (before_mono s.nonneg h) s.pos.le

lemma Schedule.lo (s : Schedule n b w) (k : ℕ) : 0 ≤ cut b w k :=
  div_nonneg (before_nonneg s.nonneg k) s.pos.le

lemma Schedule.hi (s : Schedule n b w) (k : ℕ) : cut b w k ≤ 1 :=
  (div_le_one s.pos).mpr (before_bound s.nonneg s.total k)

def slot (E : P n → Set (Fin n → S)) (v : (Fin n → S) → ℝ) (b : Counts.Seq)
    (w : ℝ) (z : Fin n × P n) :=
  E z.2 ∩ {x | v x ∈ Ioc (cut b w z.1) (cut b w (z.1.val+1))}

omit [IsProbabilityMeasure ν] in
lemma slot_meas (o : Conditional ν G E v) (z : Fin n × P n) :
    MeasurableSet (slot E v b w z) :=
  (o.meas z.2).inter (measurableSet_Ioc.preimage o.vmeas)

omit [IsProbabilityMeasure ν] in
lemma slot_unique (o : Conditional ν G E v) (s : Schedule n b w) :
    UniqueCell (slot E v b w) := by
  rintro x ⟨i,ρ⟩ ⟨j,σ⟩ a c
  refine Prod.ext (Fin.ext ?_) (o.unique x ρ σ a.1 c.1)
  apply le_antisymm
  · by_contra! h
    exact a.2.1.not_ge (c.2.2.trans (s.mono h))
  · by_contra! h
    exact c.2.1.not_ge (a.2.2.trans (s.mono h))

lemma slot_prob (o : Conditional ν G E v) (s : Schedule n b w)
    (i : Fin n) (ρ : P n) {A : Set (Fin i.val → S)} (ma : MeasurableSet A) :
    (iid ν n).real (slot E v b w (i,ρ) ∩ initial i ρ ⁻¹' A) =
      (b i / w / size n) * (iid ν i).real A := by
  have h := slice o ρ (s.lo i) (s.mono (Nat.le_succ _)) (s.hi _)
    (ma.preimage (meas_initial i ρ)) ⟨_,initial_blind i ρ A⟩
  rw [(mp_initial ν i ρ).measureReal_preimage ma.nullMeasurableSet,
    show cut b w (i.val+1) - cut b w i = b i / w by
      rw [cut,cut,before_succ,add_div,add_sub_cancel_left]] at h
  exact h

lemma sum_slots {n : ℕ} (b : Counts.Seq) (w : ℝ) (Y : Fin n → ℝ) :
    ∑ z : Fin n × P n, (b z.1 / w / size n) * Y z.1 =
      (∑ i : Fin n, b i * Y i) / w := by
  rw [Fintype.sum_prod_type,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change size n * (b i / w / size n * Y i) = _
  rw [← mul_assoc,mul_div_cancel₀ _ (size_pos n).ne']
  ring

lemma slot_full (o : Conditional ν G E v) (s : Schedule n b w) :
    ∀ᵐ x ∂iid ν n, ∃ z, x ∈ slot E v b w z := by
  have m (z) : MeasurableSet (slot E v b w z) := slot_meas o z
  have p (z : Fin n × P n) : (iid ν n).real (slot E v b w z) = b z.1 / w / size n := by
    simpa [Measure.real] using slot_prob o s z.1 z.2 MeasurableSet.univ
  have one : (iid ν n).real (⋃ z, slot E v b w z) = 1 := by
    rw [measureReal_iUnion_fintype (slot_unique o s).disjoint m]
    simp only [p]
    simpa [s.sum,div_self s.pos.ne'] using sum_slots b w (fun _ : Fin n => (1:ℝ))
  have z : (iid ν n).real (⋃ z, slot E v b w z)ᶜ = 0 := by
    rw [measureReal_compl (MeasurableSet.iUnion m),one]
    simp [Measure.real]
  rw [ae_iff,show {x | ¬ ∃ z, x ∈ slot E v b w z} = (⋃ z, slot E v b w z)ᶜ by
    ext x; simp]
  exact (measureReal_eq_zero_iff).mp z

def output (z : Fin n × P n) : LabelRule S n := sample ∘ initial z.1 z.2

def serve (E : P n → Set (Fin n → S)) (v : (Fin n → S) → ℝ)
    (b : Counts.Seq) (w : ℝ) : LabelRule S n :=
  patch (slot E v b w) output ∅

omit [IsProbabilityMeasure ν] in
lemma slot_relabel (o : Conditional ν G E v) (κ : P n) (x : Fin n → S) (i : Fin n) (ρ : P n) :
    perm κ x ∈ slot E v b w (i,ρ) ↔ x ∈ slot E v b w (i,κ * ρ) := by
  simp only [slot,mem_inter_iff,mem_ofPred_eq,o.relabel,o.vlabel]

omit [IsProbabilityMeasure ν] in
lemma slot_stable (o : Conditional ν G E v) (z : Fin n × P n) :
    Cube.Stable G (slot E v b w z) := by
  intro g hg x
  simp only [slot,mem_inter_iff,mem_ofPred_eq,o.stable _ g hg,o.vstable g hg]

lemma output_meas [MeasurableEq S] (z : Fin n × P n) :
    Measurable (output (S := S) z) :=
  measurable_sample.comp (meas_initial _ _)

omit [IsProbabilityMeasure ν] in
theorem serve_row [MeasurableEq S] (o : Conditional ν G E v) (s : Schedule n b w) :
    Row G (serve E v b w) := by
  have un := slot_unique o s
  refine ⟨patch_meas un (slot_meas o) output_meas _,?_,?_,?_⟩
  · intro x
    by_cases h : ∃ z, x ∈ slot E v b w z
    · obtain ⟨⟨i,ρ⟩,hx⟩ := h
      rw [serve,patch_on un _ _ hx]
      have hi := o.simple ρ x hx.1
      have sub := sample_take i.isLt.le
        (show Function.Injective (perm ρ x) from hi.comp ρ.injective)
      rw [sample_perm] at sub
      exact sub
    · rw [serve,patch_off _ _ h]
      exact empty_subset _
  · intro κ x
    by_cases h : ∃ z, perm κ x ∈ slot E v b w z
    · obtain ⟨⟨i,ρ⟩,hx⟩ := h
      have hh := (slot_relabel o κ x i ρ).mp hx
      rw [serve,patch_on un _ _ hx,patch_on un _ _ hh]
      rfl
    · have h' : ¬∃ z, x ∈ slot E v b w z := by
        rintro ⟨⟨i,ρ⟩,hx⟩
        refine h ⟨(i,κ⁻¹ * ρ),(slot_relabel o κ x i _).mpr ?_⟩
        rwa [mul_inv_cancel_left]
      rw [serve,patch_off _ _ h,patch_off _ _ h']
  · intro g hg x
    by_cases h : ∃ z, x ∈ slot E v b w z
    · obtain ⟨z,hx⟩ := h
      have hm : g ∘ x ∈ slot E v b w z := (slot_stable o z g hg x).mpr hx
      rw [serve,patch_on un _ _ hm,patch_on un _ _ hx]
      exact move_sample g _
    · have h' : ¬∃ z, g ∘ x ∈ slot E v b w z := by
        rintro ⟨z,hx⟩
        exact h ⟨z,(slot_stable o z g hg x).mp hx⟩
      rw [serve,patch_off _ _ h',patch_off _ _ h,move_empty]

theorem serve_law [MeasurableEq S] (o : Conditional ν G E v) (s : Schedule n b w) :
    Delivers ν w b (serve E v b w) := by
  apply delivers_finite s.supp
  intro B mb
  have h (z : Fin n × P n) : (iid ν n).real (slot E v b w z ∩ output z ⁻¹' B) =
      (b z.1 / w / size n) * pointProb ν z.1 B :=
    slot_prob o s z.1 z.2 (mb.preimage measurable_sample)
  rw [serve,patch_real (slot_unique o s) (slot_meas o) output_meas _ (slot_full o s) mb]
  simp only [h]
  rw [sum_slots b w (fun i : Fin n => pointProb ν i B),mul_div_cancel₀ _ s.pos.ne']

theorem smaller_row [MeasurableEq S] [NullSingletonClass ν] (hn : 3 ≤ n)
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : PairStatistic ν G)
    (s : Schedule n b w) :
    ∃ f : LabelRule S n, Row G f ∧ Delivers ν w b f := by
  obtain ⟨E,v,o⟩ := conditional_order hG hd hn
  exact ⟨serve E v b w,serve_row o s,serve_law o s⟩

end Ordering
end EquivariantThinning
