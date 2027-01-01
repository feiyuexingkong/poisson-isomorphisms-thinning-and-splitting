module

public import TrialCancel
public import CountMixture

@[expose] public section

/-! # The prescribed joint count law survives purification -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial
variable {S : Type*} [MeasurableSpace S] [MeasurableEq S] {ν : Measure S}
  [IsProbabilityMeasure ν] [NullSingletonClass ν] {d : Source ν}
  {n : ℕ} {p q r : ℕ → ℝ} {t f g : Table}

def sizeSet (S : Type*) (i : ℕ) := {x : Cloud S | x.card = i}

lemma size_meas (S : Type*) [MeasurableSpace S] (i : ℕ) : MeasurableSet (sizeSet S i) :=
  measurableSet_eq_fun measurable_card measurable_const

lemma base_size (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν] (i n : ℕ) :
    base ν (sizeSet S i) n = if n = i then 1 else 0 := by
  have h : (score (sizeSet S i) : Tuple S n → ℝ) =ᵐ[iid ν n]
      fun _ => if n = i then 1 else 0 := by
    filter_upwards [ae_injective ν n] with z hz
    simp [score,hit,Set.indicator,sizeSet,card_sample hz]
  rw [PoissonGroups.base,integral_congr_ae h]
  simp

lemma err_size [NeZero n] (d : Source ν) (i : ℕ) {w : Window} (hw : w.rate < 1) :
    err d (sizeSet S i) n w = 0 := by
  have h : d.observed (sizeSet S i) n =ᵐ[iid bank n] fun _ => if n = i then 1 else 0 := by
    filter_upwards [(mp_tuple d.pack n).quasiMeasurePreserving.ae (ae_injective ν n)] with z hz
    simp [Source.observed,score,hit,Set.indicator,sizeSet,card_sample hz]
  have l := integral_congr_ae (μ := iid bank n)
    (h.mono fun z hz => congrArg ((1 - w.scan z) * ·) hz)
  rw [err,extra,d.observe_integral (size_meas S i),base_size,Window.conditional,l]
  by_cases e : n = i
  · rw [ite_eq_left e]
    exact sub_eq_zero.mpr (w.conditional_const (n := n) hw)
  · simp [e]

lemma count_outcome (H : TableLaw p q r t) (hf : Credits p (rowEnd t) f)
    (d : Source ν) (i j : ℕ) {F : LabelRule S (i+j)}
    (h : Rule d p t f H.lower (i+j) F) :
    outcome ν (p (i+j)) F (sizeSet S i) = t i j := by
  have u := h _ (size_meas S i)
  have v : diag (fun a b => t a b * base ν (sizeSet S i) a) (i+j) = t i j := by
    rw [diag,Finset.sum_eq_single i]
    · simp [base_size]
    · intro a _ ha
      simp [base_size,ha]
    · intro hi
      exact (hi (Finset.mem_range.mpr (by omega))).elim
  have zero (a b : ℕ) : delta d f H.lower (sizeSet S i) a b = 0 := by
    unfold delta
    rcases (hf.nonneg a b).eq_or_lt with e|e
    · rw [← e,zero_mul]
    obtain ⟨l,_,_,r⟩ := H.starts hf e
    have : NeZero a := ⟨by omega⟩
    rw [err_size d i ((H.lower_rate a).trans_lt r),mul_zero]
  have z (n : ℕ) : need (p n) (t n 0) * err d (sizeSet S i) n (H.lower n) = 0 := by
    unfold need
    split
    · next e =>
      have : NeZero n := ⟨fun h => by subst n; exact e.2.ne H.p0⟩
      have l : (H.lower n).rate < 1 :=
        (H.lower_rate n).trans_lt ((div_lt_one (e.1.trans e.2)).mpr e.2)
      rw [err_size d i l,mul_zero]
    · exact zero_mul _
  have q0 : diag (delta d f H.lower (sizeSet S i)) (i+j) = 0 :=
    Finset.sum_eq_zero fun _ _ => zero _ _
  rw [v,q0,z,neg_zero,add_zero] at u
  exact sub_eq_zero.mp u

omit [MeasurableEq S] in
theorem Rule.realize [StandardBorelSpace S] (H : Plan p q r t f g)
    (d : Source ν) (T : ∀ n, Outputs S n)
    (l : ∀ n, Rule d p t f H.toTableLaw.lower n (T n).f)
    (r' : ∀ n, Rule d p (fun i j => t j i) (fun i j => g j i)
      H.toTableLaw.upper n (T n).g) :
    ∃ F G, Realizes ν p q r t F G := by
  let F := assemble (fun n => (T n).f)
  let G := assemble (fun n => (T n).g)
  have mf : Measurable F := (assemble_thinning (fun n => (T n).fr)).meas
  have mg : Measurable G := (assemble_thinning (fun n => (T n).gr)).meas
  have ef (n : ℕ) : F ∘ sample (n := n) = (T n).f :=
    funext (assemble_sample (fun i => (T i).fr))
  have eg (n : ℕ) : G ∘ sample (n := n) = (T n).g :=
    funext (assemble_sample (fun i => (T i).gr))
  have a (c : Cloud S) : Allocated c (F c) (G c) := by
    have s := (T c.card).part (enum (⟨c,rfl⟩ : Class S c.card))
    rw [enum_sample] at s
    exact s
  have part : Partitions F G :=
    ⟨mf,mg,fun c => Finset.disjoint_left.mpr fun y hy => (a c y).2 hy,
      fun c y => (a c y).1⟩
  refine ⟨F,G,part,?_,?_,?_⟩
  · refine mixture_map H.p_nonneg H.sp H.q_nonneg H.sq mf (fun U hu => ?_)
    exact (Rule.sum H.toTableLaw H.left l hu).congr_fun fun n => by rw [ef]
  · refine mixture_map H.p_nonneg H.sp H.r_nonneg H.sr mg (fun U hu => ?_)
    exact (Rule.sum H.toTableLaw.swap H.right r' hu).congr_fun fun n => by rw [eg]
  · intro i j
    rw [mixture_joint H.p_nonneg H.sp part,ef]
    exact congrArg ENNReal.ofReal (count_outcome H.toTableLaw H.left d i j (l _))

omit [MeasurableEq S] in
/-- Deterministic realization, including joint counts and both configuration laws. -/
theorem trial [StandardBorelSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] (H : Plan p q r t f g) :
    ∃ F G, Realizes ν p q r t F G := by
  choose T a b using H.layer_rules (source ν)
  exact Rule.realize H (source ν) T a b

end Roles
end FinitePoissonSplitting
