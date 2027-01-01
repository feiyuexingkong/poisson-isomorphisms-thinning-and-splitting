module

public import Recovery

@[expose] public section

/-!
# Allocation from relative order alone

The number of visits to B among the first n arrivals in A can be
defined without choosing any enumeration. Take the largest B count
at a time when the A count is at most n. Rational times are enough.
This convention counts whole ties and remains well-defined on every
locally finite input.
-/
open MeasureTheory Set Filter Function Metric Bornology
open scoped NNReal ENNReal Topology

noncomputable section
namespace UniversalPoisson
namespace Rain
open Config

variable {E : Type*} [MetricSpace E] {A B : Set E} {x : Config (E × ℝ)}

theorem next_cut (ba : IsBounded A) (x : Config (E × ℝ)) (t : ℝ) :
    ∃ q : ℚ, t < (q:ℝ) ∧ arrivals A q x = arrivals A t x := by
  let S := Prod.snd '' (x.pts ∩ region A (t+1))
  have fin : S.Finite := (x.locallyFinite _ (region_bdd ba (t+1))).image _
  have h : t ∈ (S ∩ Ioi t)ᶜ := fun ht => (lt_irrefl t) ht.2
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp
    (fin.inter_of_left _).isClosed.isOpen_compl t h
  obtain ⟨q,hl,hr⟩ := exists_rat_btwn (show t < min (t+1) (t+ε) from
    lt_min (by linarith) (by linarith))
  obtain ⟨hq,hq'⟩ := lt_min_iff.mp hr
  refine ⟨q,hl,le_antisymm ?_ (arrivals_mono ba x hl.le)⟩
  apply Set.ncard_le_ncard _ (x.locallyFinite _ (region_bdd ba t))
  rintro z ⟨hz,hzA,hzt,hzq⟩
  refine ⟨hz,hzA,hzt,le_of_not_gt fun ho => ?_⟩
  have hz' : z.2 ∈ ball t ε := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  exact hb hz' ⟨⟨z,⟨hz,hzA,hzt,hzq.trans hq.le⟩,rfl⟩,ho⟩

theorem spatial_mono (ba : IsBounded A) (sub : B ⊆ A)
    (x : Config (E × ℝ)) (t : ℝ) : arrivals B t x ≤ arrivals A t x :=
  ncard_le_ncard (fun _ h => ⟨h.1,sub h.2.1,h.2.2⟩)
    (x.locallyFinite _ (region_bdd ba t))

def options (A B : Set E) (x : Config (E × ℝ)) (n : ℕ) : Set ℕ :=
  {j | ∃ q : ℚ, arrivals A q x ≤ n ∧ j = arrivals B q x}

def dispatch (A B : Set E) (x : Config (E × ℝ)) (n : ℕ) : ℕ :=
  sSup (options A B x n)

theorem opt_ne (A B : Set E) (x : Config (E × ℝ)) (n : ℕ) :
    (options A B x n).Nonempty := by
  refine ⟨_,(0:ℚ),?_,rfl⟩
  simp [arrivals,count,region]

theorem opt_bd (ba : IsBounded A) (sub : B ⊆ A) (x : Config (E × ℝ)) (n : ℕ) :
    BddAbove (options A B x n) := by
  refine ⟨n,?_⟩
  rintro _ ⟨q,h,rfl⟩
  exact (spatial_mono ba sub x _).trans h

theorem dispatch_mono (ba : IsBounded A) (sub : B ⊆ A) (x : Config (E × ℝ)) :
    Monotone (dispatch A B x) := by
  intro n m h
  apply csSup_le_csSup (opt_bd ba sub x m) (opt_ne A B x n)
  rintro j ⟨q,hq,he⟩
  exact ⟨q,hq.trans h,he⟩

theorem nested_count (ba : IsBounded A) (sub : B ⊆ A)
    {s t : ℝ} (h : arrivals A s x ≤ arrivals A t x) :
    arrivals B s x ≤ arrivals B t x := by
  rcases le_total s t with hst | hts
  · exact arrivals_mono (ba.subset sub) x hst
  have he : x.pts ∩ region A t = x.pts ∩ region A s :=
    eq_of_subset_of_ncard_le
      (fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.trans hts⟩) h
      (x.locallyFinite _ (region_bdd ba s))
  apply ncard_le_ncard _ (x.locallyFinite _ (region_bdd (ba.subset sub) t))
  rintro z ⟨h0,h1,h2⟩
  have hm : z ∈ x.pts ∩ region A t := by
    rw [he]
    exact ⟨h0,sub h1,h2⟩
  exact ⟨h0,h1,hm.2.2⟩

theorem dispatch_actual (ba : IsBounded A) (sub : B ⊆ A)
    (x : Config (E × ℝ)) (t : ℝ) :
    dispatch A B x (arrivals A t x) = arrivals B t x := by
  refine le_antisymm (csSup_le (opt_ne A B x _) ?_) ?_
  · rintro _ ⟨q,hq,rfl⟩
    exact nested_count ba sub hq
  · obtain ⟨q,hq,eq⟩ := next_cut ba x t
    have ho : arrivals B q x ∈ options A B x (arrivals A t x) := ⟨q,eq.le,rfl⟩
    exact le_trans (arrivals_mono (ba.subset sub) x hq.le) (le_csSup (opt_bd ba sub x _) ho)

/-- Consecutive prefix instructions compose exactly, even with ties.
Thus the direct record is computable along any chain of children. -/
theorem dispatch_comp {C : Set E} (ba : IsBounded A) (ab : B ⊆ A)
    (bc : C ⊆ B) (x : Config (E × ℝ)) :
    dispatch A C x = dispatch B C x ∘ dispatch A B x := by
  funext n
  have ha : dispatch A B x n ∈ options A B x n :=
    Nat.sSup_mem (opt_ne _ _ _ _) (opt_bd ba ab _ _)
  obtain ⟨q,hq,he⟩ := ha
  rw [comp_apply,he,dispatch_actual (ba.subset ab) bc]
  apply le_antisymm
  · apply csSup_le (opt_ne A C x n)
    rintro _ ⟨p,hp,rfl⟩
    apply nested_count (ba.subset ab) bc
    have hl : arrivals B p x ≤ dispatch A B x n :=
      le_csSup (opt_bd ba ab x n) (show arrivals B p x ∈ options A B x n from ⟨p,hp,rfl⟩)
    exact hl.trans he.le
  · exact le_csSup (opt_bd ba (bc.trans ab) x n)
      (show arrivals C q x ∈ options A C x n from ⟨q,hq,rfl⟩)

variable [MeasurableSpace E] {η : Measure E} {ρ : Measure (Config (E × ℝ))}

theorem dispatch_meas (P : Poisson (base η) 1 ρ)
    (ma : MeasurableSet A) (ba : IsBounded A) (sub : B ⊆ A) (mb : MeasurableSet B)
    (n : ℕ) : Measurable (fun x => dispatch A B x n) := by
  apply measurable_of_Ioi
  intro m
  have he : (fun x => dispatch A B x n) ⁻¹' Ioi m =
      ⋃ q : ℚ, {x | arrivals A q x ≤ n} ∩ {x | m < arrivals B q x} := by
    ext x
    simp only [mem_preimage,mem_Ioi,dispatch,lt_csSup_iff (opt_bd ba sub x n)
      (opt_ne A B x n),mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,he⟩
      exact ⟨q,hq,he⟩
    · rintro ⟨q,hq,he⟩
      exact ⟨_,⟨q,hq,rfl⟩,he⟩
  rw [he]
  refine MeasurableSet.iUnion fun q => MeasurableSet.inter ?_ ?_
  · exact (P.mcount _ (region_meas ma q) (region_bdd ba q)) measurableSet_Iic
  · exact (P.mcount _ (region_meas mb q) (region_bdd (ba.subset sub) q)) measurableSet_Ioi

theorem recover_count (P : Poisson (base η) 1 ρ) {A : ℕ → Set E}
    (ma : ∀ k, MeasurableSet (A k)) (ba : ∀ k, IsBounded (A k))
    (hg : ∀ k, (2:ℝ)^k ≤ η.real (A k))
    (mb : MeasurableSet B) (sub : ∀ k, B ⊆ A k)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂ρ, ∀ᶠ k in atTop,
      dispatch (A k) B x ⌊r * η.real (A k)⌋₊ = arrivals B r x := by
  filter_upwards [recover P ma ba hg mb ((ba 0).subset (sub 0)) hr] with x hx
  exact hx (fun k => dispatch (A k) B x)
    (fun k => dispatch_mono (ba k) (sub k) x)
    (fun k t _ => dispatch_actual (ba k) (sub k) x t)

end Rain
end UniversalPoisson
