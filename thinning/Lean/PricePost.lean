module

public import TotalVariation

@[expose] public section

/-!
# Postprocessing prefixes supplied by the higher counts

The transport table is computed with no symmetry penalty. When row
n ≥ 3 requests count k < n, one may read any specified strict prefix
of the ordered sample. A deterministic equivariant function of the
prefix need not be invariant under relabelling the prefix itself.
The assembled rule on the original input remains label independent.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts EquivariantThinning.Ordering

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν]
variable {p q : Counts.Seq} {G : Set (S ≃ᵐ S)} {n : ℕ}
variable {b : Counts.Seq} {w : ℝ}
variable {E : P n → Set (Fin n → S)} {v : (Fin n → S) → ℝ}

abbrev Target (S : Type*) := Set (Cloud S) → ℝ

def mass (ν : Measure S) (f : LabelRule S n) (B : Set (Cloud S)) :=
  (iid ν n).real (f ⁻¹' B)

structure Prefix (G : Set (S ≃ᵐ S)) (f : LabelRule S n) : Prop where
  meas : Measurable f
  sub : ∀ x, f x ⊆ sample x
  equiv : ∀ g ∈ G, ∀ x, f (g ∘ x) = (f x).move g

omit [StandardBorelSpace S] in
lemma Prefix.ofRow {f : LabelRule S n} (h : Row G f) : Prefix G f :=
  ⟨h.meas,h.sub,h.equiv⟩

structure Policy (ν : Measure S) (G : Set (S ≃ᵐ S)) (L : ℕ → Target S) : Prop where
  low : L 0 = L 1
  high : ∀ k, 3 ≤ k → L k = pointProb ν k
  realize : ∀ n, 3 ≤ n → ∀ i : Fin n, ∃ j : Fin n, ∃ f : LabelRule S j,
    Prefix G f ∧ ∀ B, MeasurableSet B → mass ν f B = L i B

variable {L : ℕ → Target S}

omit [StandardBorelSpace S] in
lemma Policy.bounds (h : Policy ν G L) {B : Set (Cloud S)} (mb : MeasurableSet B) (k : ℕ) :
    0 ≤ L k B ∧ L k B ≤ 1 := by
  obtain ⟨j,f,_,l⟩ := h.realize (k+3) (by omega) ⟨k,by omega⟩
  change ∀ B, MeasurableSet B → mass ν f B = L k B at l
  rw [← l B mb]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

def piece (j : Fin n → Fin n) (f : ∀ i : Fin n, LabelRule S (j i)) (z : Fin n × P n) :=
  f z.1 ∘ initial (j z.1) z.2

def implement (E : P n → Set (Fin n → S)) (v : (Fin n → S) → ℝ) (b : Counts.Seq) (w : ℝ)
    (j : Fin n → Fin n) (f : ∀ i : Fin n, LabelRule S (j i)) : LabelRule S n :=
  patch (slot E v b w) (piece j f) ∅

variable {j : Fin n → Fin n} {f : ∀ i : Fin n, LabelRule S (j i)}

omit [StandardBorelSpace S] in
lemma piece_meas (h : ∀ i, Prefix G (f i)) (z : Fin n × P n) :
    Measurable (piece j f z) := (h z.1).meas.comp (meas_initial _ _)

omit [StandardBorelSpace S] [IsProbabilityMeasure ν] in
theorem implement_row (o : Conditional ν G E v) (s : Schedule n b w)
    (h : ∀ i, Prefix G (f i)) : Row G (implement E v b w j f) := by
  have un := slot_unique o s
  refine ⟨patch_meas un (slot_meas o) (piece_meas h) _,?_,?_,?_⟩
  · intro x
    by_cases a : ∃ z, x ∈ slot E v b w z
    · obtain ⟨⟨i,ρ⟩,hx⟩ := a
      rw [implement,patch_on un _ _ hx]
      have hi := o.simple ρ x hx.1
      have sub := sample_take (j i).isLt.le
        (show Function.Injective (perm ρ x) from hi.comp ρ.injective)
      rw [sample_perm] at sub
      exact fun _ hy => sub ((h i).sub _ hy)
    · rw [implement,patch_off _ _ a]
      exact empty_subset _
  · intro κ x
    by_cases a : ∃ z, perm κ x ∈ slot E v b w z
    · obtain ⟨⟨i,ρ⟩,hx⟩ := a
      have hh := (slot_relabel o κ x i ρ).mp hx
      rw [implement,patch_on un _ _ hx,patch_on un _ _ hh]
      rfl
    · have a' : ¬∃ z, x ∈ slot E v b w z := by
        rintro ⟨⟨i,ρ⟩,hx⟩
        refine a ⟨(i,κ⁻¹ * ρ),(slot_relabel o κ x i _).mpr ?_⟩
        rwa [mul_inv_cancel_left]
      rw [implement,patch_off _ _ a,patch_off _ _ a']
  · intro g hg x
    by_cases a : ∃ z, x ∈ slot E v b w z
    · obtain ⟨z,hx⟩ := a
      have hm : g ∘ x ∈ slot E v b w z := (slot_stable o z g hg x).mpr hx
      rw [implement,patch_on un _ _ hm,patch_on un _ _ hx]
      exact (h z.1).equiv g hg _
    · have a' : ¬∃ z, g ∘ x ∈ slot E v b w z := by
        rintro ⟨z,hx⟩
        exact a ⟨z,(slot_stable o z g hg x).mp hx⟩
      rw [implement,patch_off _ _ a',patch_off _ _ a,move_empty]

omit [StandardBorelSpace S] in
lemma piece_law (o : Conditional ν G E v) (s : Schedule n b w)
    (h : ∀ i, Prefix G (f i)) (z : Fin n × P n)
    {B : Set (Cloud S)} (mb : MeasurableSet B) :
    (iid ν n).real (slot E v b w z ∩ piece j f z ⁻¹' B) =
      (b z.1 / w / size n) * mass ν (f z.1) B := by
  have k := slice o z.2 (s.lo z.1) (s.mono (Nat.le_succ _)) (s.hi _)
    ((mb.preimage (h z.1).meas).preimage (meas_initial (j z.1) z.2))
      ⟨_,initial_blind (j z.1) z.2 _⟩
  rw [(mp_initial ν _ _).measureReal_preimage (mb.preimage (h z.1).meas).nullMeasurableSet,
    show cut b w (z.1.val+1) - cut b w z.1 = b z.1 / w by
      rw [cut,cut,before_succ,add_div,add_sub_cancel_left]] at k
  exact k

omit [StandardBorelSpace S] in
lemma implement_law (o : Conditional ν G E v) (s : Schedule n b w)
    (h : ∀ i, Prefix G (f i)) (law : ∀ i : Fin n, ∀ B, MeasurableSet B → mass ν (f i) B = L i B)
    {B : Set (Cloud S)} (mb : MeasurableSet B) :
    HasSum (fun k => b k * L k B) (w * mass ν (implement E v b w j f) B) := by
  have eq : ∑ i : Fin n, b i * L i B = w * mass ν (implement E v b w j f) B := by
    rw [mass,implement,patch_real (slot_unique o s) (slot_meas o) (piece_meas h) _
      (slot_full o s) mb]
    simp only [fun z => piece_law o s h z mb,fun i => law i B mb]
    rw [sum_slots b w (fun i : Fin n => L i B),mul_div_cancel₀ _ s.pos.ne']
  rw [← eq,← Finset.sum_range (fun i => b i * L i B)]
  exact hasSum_sum_of_ne_finset_zero fun k hk => by
    rw [s.supp k (le_of_not_gt (mt Finset.mem_range.mpr hk)),zero_mul]

variable [NullSingletonClass ν]

theorem policy_row (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : PairStatistic ν G)
    {M : ℕ → Counts.Seq} (hM : Plan p q 0 M) (hq : Law q)
    (pol : Policy ν G L) (hn : 3 ≤ n) :
    ∃ r : LabelRule S n, Row G r ∧ ∀ B, MeasurableSet B →
      HasSum (fun k => M n k * L k B) (p n * mass ν r B) := by
  rcases lt_or_ge (q n) (p n) with he|he
  · obtain ⟨E,v,o⟩ := conditional_order hG hd hn
    have s : Schedule n (M n) (p n) :=
      ⟨(hq.nonneg _).trans_lt he,hM.nonneg _,hM.row _,hM.drop n he⟩
    choose j f hf law using pol.realize n hn
    exact ⟨_,implement_row o s hf,fun _ mb => implement_law o s hf law mb⟩
  · refine ⟨_,Row.keep,fun B _ => ?_⟩
    refine (hasSum_ite_eq n _).congr_fun ?_
    intro k
    rw [hM.fixed n he k]
    split
    · subst k
      rw [pol.high _ hn]
      rfl
    · exact zero_mul _

end TV
end EquivariantThinning
