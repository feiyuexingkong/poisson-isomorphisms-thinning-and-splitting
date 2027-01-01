module

public import CodeRadius

@[expose] public section

/-! # Measurable domains and certificates for the radius one lift -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open RenewalSymmetry.Palm RenewalSymmetry.Palm.Line
namespace RadiusOne

variable {B : Type*} {s : E → ℝ} {t : B → ℝ} {φ : E → E} {ψ : B → B}
    {S : Set (Series E)} {f : Series E → Series B}

lemma regular_series (ms : Measurable s) : MeasurableSet {x | Good s x} := by
  let H := {x : Series E | ∀ n : ℕ, ∃ i, (n:ℝ) < pos s x i}
  let L := {x : Series E | ∀ n : ℕ, ∃ i, pos s x i < -(n:ℝ)}
  have a : MeasurableSet H := by
    unfold H
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun n => ?_
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (pos_meas ms i)
  have b : MeasurableSet L := by
    unfold L
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun n => ?_
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_lt (pos_meas ms i) measurable_const
  have eq : {x | Good s x} = {x : Series E | ∀ i, 0 < s (x i)} ∩ (H ∩ L) := by
    ext x
    refine ⟨fun h => ⟨h.1,fun n => h.2.1 n,fun n => h.2.2 (-n)⟩,?_⟩
    rintro ⟨p,u,l⟩
    refine ⟨p,fun z => ?_,fun z => ?_⟩
    · obtain ⟨n,hn⟩ := exists_nat_gt z
      obtain ⟨i,hi⟩ := u n
      exact ⟨i,hn.trans hi⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (-z)
    obtain ⟨i,hi⟩ := l n
    exact ⟨i,hi.trans (neg_lt.mp hn)⟩
  rw [eq]
  refine MeasurableSet.inter ?_ (a.inter b)
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_lt measurable_const
    (ms.comp (measurable_pi_apply _))

lemma domain_meas (ms : Measurable s) (m : MeasurableSet S) : MeasurableSet (domain s S) :=
  ((measurable_fst (regular_series ms)).inter (strip_meas (roof_meas ms))).inter
    (measurable_fst m)

variable {μ : Measure E} [IsProbabilityMeasure μ]

lemma domain_full (ms : Measurable s) (p : ∀ᵐ x ∂μ, 0 < s x)
    (u : ∀ᵐ x ∂Palm.Line.iid μ, x ∈ S) :
    ∀ᵐ x ∂renewal μ s, x ∈ domain s S := by
  have e : ∀ᵐ x ∂renewal μ s, x.1 ∈ S :=
    suspend_ae _ (roof_meas ms) <| u.mono fun _ h _ _ => h
  exact (renewal_valid ms p).and e

def cert (s : E → ℝ) (S : Set (Series E)) (n k : ℕ) :=
  domain s S ∩ {p : State E | ∃ l u : ℤ, point s p l < -(n:ℝ) ∧ (n:ℝ) < point s p u ∧
    -(k:ℝ) ≤ point s p (l-1) ∧ point s p (u+1) ≤ k}

lemma cert_meas (ms : Measurable s) (m : MeasurableSet S) (n k : ℕ) :
    MeasurableSet (cert s S n k) := by
  apply (domain_meas ms m).inter
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro l
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro u
  exact (measurableSet_lt (point_meas ms l) measurable_const).inter
    ((measurableSet_lt measurable_const (point_meas ms u)).inter
      ((measurableSet_le measurable_const (point_meas ms (l-1))).inter
        (measurableSet_le (point_meas ms (u+1)) measurable_const)))

omit [MeasurableSpace E] in
lemma cert_cover (n : ℕ) (p : State E) (hp : p ∈ domain s S) : ∃ k, p ∈ cert s S n k := by
  obtain ⟨l,hl⟩ := hp.1.1.2.2 (-(n:ℝ)+p.2)
  obtain ⟨u,hu⟩ := hp.1.1.2.1 ((n:ℝ)+p.2)
  obtain ⟨k,hk⟩ := exists_nat_gt (max (-point s p (l-1)) (point s p (u+1)))
  have ⟨a,b⟩ := max_lt_iff.mp hk
  exact ⟨k,hp,l,u,sub_lt_iff_lt_add.mpr hl,lt_sub_iff_add_lt.mpr hu,(neg_lt.mp a).le,b.le⟩

lemma locality (r : RadiusOne s t φ ψ S f) (ms : Measurable s) (m : MeasurableSet S) :
    LocalOn (view s φ) (view t ψ) (domain s S) (lift f) := by
  apply LocalOn.of_certificates (cert_meas ms m) (domain_meas ms m) cert_cover
  rintro n k p ⟨hp,l,u,hl,hu,al,au⟩ q hq a
  have z := zero_interval hp.1
  have d := point_strict (p := p) hp.1.1
  have lo : l < 1 := d.lt_iff_lt.mp ((hl.trans_le (by simp)).trans z.2)
  have up : 0 < u := d.lt_iff_lt.mp ((z.1.trans (by simp)).trans_lt hu)
  have e := (show Agree s k p q from a).block hp.1 hq.1 (by omega : l-1 ≤ 0)
    (by omega : 0 < u+1) al au
  exact agree_of_block (r.trim hp hq e) (r.target_good hp.2 hp.1.1)
    (r.target_good hq.2 hq.1.1) (by rw [r.points hp.2];exact hl) (by rw [r.points hp.2];exact hu)

variable [MeasurableSpace B] {ν : Measure B}

theorem toOn (r : RadiusOne s t φ ψ S f) (ms : Measurable s) (mt : Measurable t)
    (p : ∀ᵐ x ∂μ, 0 < s x) (m : MeasurableSet S) (u : ∀ᵐ x ∂Palm.Line.iid μ, x ∈ S)
    (e : MeasurePreserving f (Palm.Line.iid μ) (Palm.Line.iid ν)) :
    On (view s φ) (view t ψ) (renewal μ s) (renewal ν t) (lift f) (domain s S) where
  mp := suspend_map e (roof_meas ms) (roof_meas mt) (u.mono fun x hx => r.length x hx 0)
  meas := domain_meas ms m
  full := domain_full ms p u
  stable := r.stable
  moves := fun _ hp => r.moves hp
  flips := fun _ hp => r.flips hp
  localOn := locality r ms m

end RadiusOne

end RenewalSymmetry.Segment
