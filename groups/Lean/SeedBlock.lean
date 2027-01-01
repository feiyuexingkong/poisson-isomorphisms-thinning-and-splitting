module

public import SeedLayers

@[expose] public section

/-!
# Augmenting the deterministic two-sided block rule

The original partition is retained. A separate visible report for each
side has the replacement law. On every large block a chosen frame has a
law absolutely continuous relative to the iid frame law.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
  {G : Set (S ≃ᵐ S)} {m n : ℕ} {a b : ℝ}

structure Detail (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (G : Set (S ≃ᵐ S)) (m : ℕ) (F : Cloud S → Cloud S) (R : Cloud S → Report S m) :
    Prop where
  meas : Measurable R
  equiv : ∀ g ∈ G, ∀ X, R (X.move g) = carry g (R X)
  actual : ∀ X, (R X).1.1 = F X
  size : ∀ X, (R X).1.2.1 = X.card
  fresh : ∀ r : ℝ, Refresh ν ((process ν r).map R)
  frame : ∀ r : ℝ, ∀ D : Set (Unit ⊕ Tuple S m), MeasurableSet D →
    (∀ᵐ t ∂iid ν m, Sum.inr t ∈ D) →
    ∀ᵐ X ∂process ν r, m < (R X).1.2.1 → (R X).1.2.2 ∈ D

variable {f : ∀ n, LabelRule S n} {R : ∀ n, Tuple S n → Report S m}

def descend (R : ∀ n, Tuple S n → Report S m) (X : Cloud S) :=
  R X.card (enum (⟨X,rfl⟩ : Class S X.card))

lemma descend_class (X : Class S n) : descend R X = R n (enum X) := by
  rcases X with ⟨X,rfl⟩
  rfl

variable (h : ∀ n, Stage ν G m (f n) (R n))
include h in
lemma descend_sample {x : Tuple S n} (hx : Injective x) : descend R (sample x) = R n x := by
  let X : Class S n := ⟨sample x,card_sample hx⟩
  obtain ⟨π,he⟩ := perm_of_sample_eq hx (enum_inj X) (enum_sample X).symm
  exact (descend_class X).trans ((congrArg (R n) he).trans ((h n).labels π x))

include h in
lemma detail : Detail ν G m (assemble f) (descend R) := by
  have md : Measurable (descend R) := by
    apply measurable_on_classes
    intro n
    simp only [comp_def,descend_class]
    exact (h n).meas.comp measurable_enum
  have q (n) : descend R ∘ sample =ᵐ[iid ν n] R n := by
    filter_upwards [ae_injective ν n] with x hx using descend_sample h hx
  refine ⟨md,?_,fun X => (h X.card).actual _,fun X => (h X.card).size _,?_,?_⟩
  · intro g hg X
    let Y : Class S X.card := ⟨X,rfl⟩
    have e := descend_sample h (g.injective.comp (enum_inj Y))
    rw [move_sample,enum_sample,(h X.card).equiv g hg] at e
    exact e
  · intro r
    rw [process,Measure.map_sum md.aemeasurable]
    simp only [Measure.map_smul _ md.aemeasurable]
    apply Refresh.sum
    intro n
    rw [Measure.map_map md measurable_sample,Measure.map_congr (q n)]
    exact (h n).fresh
  · intro r D mD hD
    have mb : MeasurableSet {X | ¬ (m < (descend R X).1.2.1 → (descend R X).1.2.2 ∈ D)} := by
      simp only [not_imp,ofPred_and]
      exact (measurableSet_lt measurable_const md.fst.snd.fst).inter
        (md.fst.snd.snd mD).compl
    rw [ae_iff,process,Measure.sum_apply _ mb,tsum_eq_zero_iff]
    intro n
    rw [smul_apply,smul_eq_mul,Measure.map_apply measurable_sample mb]
    apply mul_eq_zero_of_right
    change (iid ν n) {x | ¬ (m < (descend R (sample x)).1.2.1 →
      (descend R (sample x)).1.2.2 ∈ D)} = 0
    rw [← ae_iff]
    by_cases lt : m < n
    · filter_upwards [q n,(h n).frame _ hD lt] with x hx ht
      change descend R (sample x) = R n x at hx
      rw [hx]
      obtain ⟨t,e,ht⟩ := ht
      rw [e]
      exact fun _ => ht
    filter_upwards [q n] with x hx
    change descend R (sample x) = R n x at hx
    rw [hx,(h n).size]
    exact fun h => (lt h).elim

theorem prepared_with_seed (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (codes : ∀ n, m < n → Nonempty (OrderCode ν G n))
    (hm : 2 ≤ m) (ha : 0 < a) (hb : 0 < b) (T : CountPlan a b m) :
    ∃ F H, BlockSplit ν G a b m F H ∧ ∃ R W,
      Detail ν G m F R ∧ Detail ν G m H W ∧
      ∀ X, (F X).card < X.card → (H X).card < X.card → (R X).2.1 = (W X).2.1 := by
  obtain ⟨X,h⟩ := prepared_layers hG codes hm ha hb T
  have coh (n) := (h n).coh
  let F := assemble (fun n => (X n).f)
  let H := assemble (fun n => (X n).g)
  have hf : Thinning G F := assemble_thinning (fun n => (X n).fr)
  have hh : Thinning G H := assemble_thinning (fun n => (X n).gr)
  have ef (n : ℕ) : F ∘ sample (n := n) = (X n).f :=
    funext (assemble_sample (fun i => (X i).fr))
  have eh (n : ℕ) : H ∘ sample (n := n) = (X n).g :=
    funext (assemble_sample (fun i => (X i).gr))
  refine ⟨F,H,⟨hf,hh,?_,?_,?_,?_,?_⟩,?_⟩
  · intro c
    have part := (X c.card).part (enum (⟨c,rfl⟩ : Class S c.card))
    rw [enum_sample] at part
    exact part
  · refine map_process ha hb (T.left ha hb) (fun i => (X i).A) F hf.meas ?_
    intro n
    rw [ef]
    exact (coh n).left
  · rw [add_comm a b]
    have mb := T.right ha hb
    rw [add_comm a b] at mb
    refine map_process hb ha mb (fun i => (X i).B) H hh.meas ?_
    intro n
    rw [eh]
    have e := (coh n).right
    rwa [add_comm a b] at e
  · intro c hc
    exact ((coh c.card).keep hc (enum (⟨c,rfl⟩ : Class S c.card))).trans (enum_sample _)
  · have hp := expTerm_pos (add_pos ha hb) (m+1)
    refine ⟨T.t (m+1) 0 / expTerm (a+b) (m+1),div_nonneg (T.nonneg _ _) hp.le,
      (div_lt_one hp).mpr T.strict,?_⟩
    rw [ef]
    intro w hw
    have e := (coh (m+1)).whole (Nat.lt_succ_self _) w hw
    rw [one_mul,div_mul_eq_mul_div,eq_div_iff hp.ne',mul_comm]
    exact e
  · choose R W k j e using fun n => (h n).pair
    refine ⟨_,_,detail k,detail j,?_⟩
    intro c a b
    unfold F at a
    unfold H at b
    rw [← (detail k).actual c] at a
    rw [← (detail j).actual c] at b
    exact e c.card (enum (⟨c,rfl⟩ : Class S c.card)) a b

theorem prepared_split (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (codes : ∀ n, m < n → Nonempty (OrderCode ν G n))
    (hm : 2 ≤ m) (ha : 0 < a) (hb : 0 < b) (T : CountPlan a b m) :
    ∃ F H, BlockSplit ν G a b m F H ∧ (∃ R, Detail ν G m F R) ∧ ∃ R, Detail ν G m H R := by
  obtain ⟨F,H,h,R,W,hR,hW,_⟩ := prepared_with_seed ν hG codes hm ha hb T
  exact ⟨F,H,h,⟨R,hR⟩,W,hW⟩


end Binary
end PoissonGroups
