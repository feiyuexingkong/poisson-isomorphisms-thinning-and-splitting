module

public import FixedBias

@[expose] public section

/-!
# From unordered tests to equality almost surely

For each rational number q compare the events on which a symmetric
statistic and its transform exceed q. The difference of their indicators,
multiplied by the original statistic minus q, is nonnegative. Its mean
is zero by invariance of the ordinary and perturbed distributions.
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud EquivariantThinning.Cube
open FinitePoissonSplitting
noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {G : Set (S ≃ᵐ S)}
    {a b : ℝ} {m i : ℕ} {R : Signal a b m} {W : History ν G} {T : S → S}
    {F : Cloud S → Cloud S}

namespace Correction

variable (A : Correction ν G i) [StandardBorelSpace S]

def Symmetric := ∀ π : Perm i, ∀ x, A.v (perm π x) = A.v x

def upper (q : ℝ) : Set (Cloud S) :=
  Subtype.val '' {c : Class S i | q < A.v (enum c)}

lemma upper_meas (q : ℝ) : MeasurableSet (A.upper q) :=
  (MeasurableEmbedding.subtypeVal
    (measurableSet_eq_fun measurable_card (measurable_const (a := i)))).measurableSet_image'
    (measurableSet_lt measurable_const (A.meas.comp measurable_enum))

lemma upper_card (q : ℝ) : ∀ c ∈ A.upper q, c.card = i := by
  rintro _ ⟨c,_,rfl⟩
  exact c.property

lemma upper_score (sym : A.Symmetric) {x : Tuple S i} (hx : Injective x) (q : ℝ) :
    score (A.upper q) x = if q < A.v x then 1 else 0 := by
  have eq (c : Class S i) (e : c.val = sample x) : A.v (enum c) = A.v x := by
    obtain ⟨π,p⟩ := perm_of_sample_eq hx (enum_inj c) ((enum_sample _).trans e).symm
    rw [p,sym]
  by_cases h : q < A.v x
  · have mem : sample x ∈ A.upper q :=
      ⟨⟨sample x,card_sample hx⟩,by change q < A.v (enum _); rwa [eq _ rfl],rfl⟩
    simp [score,hit,mem,h]
  have mem : sample x ∉ A.upper q := by
    rintro ⟨c,hc,e⟩
    exact h ((eq c e) ▸ (show q < A.v (enum c) from hc))
  simp [score,hit,mem,h]

end Correction

namespace Signal

variable [TopologicalSpace S] [SecondCountableTopology S] [T1Space S]
  [BorelSpace S] [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem Identified.detect (h : R.Identified W F)
    (hf : Thinning G F) (mp : MeasurePreserving T ν ν)
    (sym : ∀ᵐ c ∂process ν (a+b), F (pushed T c) = pushed T (F c))
    (hi : a < i) (symm : (W i).Symmetric) :
    ∀ᵐ x ∂iid ν i, (W i).v (T ∘ x) = (W i).v x := by
  let A := W i
  have one (q : ℚ) : ∀ᵐ x ∂iid ν i, (A.v x - q) *
      ((if (q:ℝ) < A.v x then 1 else 0) - (if (q:ℝ) < A.v (T ∘ x) then 1 else 0)) = 0 := by
    let U := A.upper q
    let V := back T i U
    have hu := A.upper_meas q
    have hv := back_meas mp.measurable i hu
    have card := A.upper_card q
    let f (x : Tuple S i) := (A.v x - q) * (score U x - score V x)
    have eq : ∀ᵐ x ∂iid ν i, f x = (A.v x - q) *
        ((if (q:ℝ) < A.v x then 1 else 0) - (if (q:ℝ) < A.v (T ∘ x) then 1 else 0)) := by
      filter_upwards [score_back mp card,ae_injective ν i,
        (tuple_mp mp i).quasiMeasurePreserving.ae (ae_injective ν i)] with x he hx ht
      unfold f V U
      rw [he,A.upper_score symm hx,A.upper_score symm ht]
    have nn : ∀ᵐ x ∂iid ν i, 0 ≤ f x := by
      filter_upwards [eq] with x hx
      rw [hx]
      split_ifs <;> linarith
    have iu := EquivariantThinning.Boxes.int_bdd (μ := iid ν i) (score_meas hu) (score_bound _)
    have iv := EquivariantThinning.Boxes.int_bdd (μ := iid ν i) (score_meas hv) (score_bound _)
    have pu := integral_bdd_mul (μ := iid ν i) A.meas A.bound (score_meas hu) (score_bound _)
    have pv := integral_bdd_mul (μ := iid ν i) A.meas A.bound (score_meas hv) (score_bound _)
    have rep : f = fun x => (A.v x * score U x - A.v x * score V x) -
        (q:ℝ) * (score U x - score V x) := by funext x; unfold f; ring
    have it : Integrable f (iid ν i) := by
      rw [rep]
      exact (pu.sub pv).sub ((iu.sub iv).const_mul _)
    have z : ∫ x, f x ∂iid ν i = 0 := by
      have i1 : Integrable (fun x => A.v x * score U x - A.v x * score V x) (iid ν i) := pu.sub pv
      have i2 : Integrable (fun x => (q:ℝ) * (score U x - score V x)) (iid ν i) :=
        (iu.sub iv).const_mul _
      rw [rep,integral_sub i1 i2,integral_sub pu pv,
        integral_const_mul,integral_sub iu iv]
      change bias A U - bias A V - (q:ℝ) * (base ν U i - base ν V i) = 0
      unfold V
      rw [base_back mp hu card,h.fixed_bias hf mp sym hi hu card]
      ring
    filter_upwards [eq,(integral_eq_zero_iff_of_nonneg_ae nn it).mp z] with x e hx
    rw [← e]
    exact hx
  filter_upwards [ae_all_iff.mpr one] with x hx
  change A.v (T ∘ x) = A.v x
  by_contra hn
  rcases lt_or_gt_of_ne hn with hs|hs
  · obtain ⟨q,h1,h2⟩ := exists_rat_btwn hs
    have e := hx q
    rw [ite_eq_left h2,ite_eq_right (not_lt.mpr h1.le)] at e
    linarith
  · obtain ⟨q,h1,h2⟩ := exists_rat_btwn hs
    have e := hx q
    rw [ite_eq_left h2,ite_eq_right (not_lt.mpr h1.le)] at e
    linarith

end Signal
end PoissonGroups
