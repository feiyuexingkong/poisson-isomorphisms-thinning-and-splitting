module

public import CodedLaws

@[expose] public section

/-!
# Reading a prescribed perturbation from one input and output count

On each selected pair of counts we can test against every measurable
event in the unordered kept sample. This exposes the perturbation to
any transformation commuting with the splitting map.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open FinitePoissonSplitting
noncomputable section
namespace PoissonGroups
namespace Signal

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {G : Set (S ≃ᵐ S)}
    {a b : ℝ} {m i n : ℕ} (R : Signal a b m) (W : History ν G)

def Identified (F : Cloud S → Cloud S) : Prop :=
  ∀ i : ℕ, a < i → ∀ U : Set (Cloud S), MeasurableSet U → (∀ c ∈ U, c.card = i) →
    expTerm (a+b) (i+R.J) * (∫ x, hit U (F (sample x)) ∂iid ν (i+R.J)) =
      R.h.plan.t i R.J * (base ν U i - R.amp i R.J * bias (W i) U)

variable [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma off_card (A : Correction ν G n) {U : Set (Cloud S)} (hu : ∀ c ∈ U, c.card = i)
    (hne : n ≠ i) : base ν U n = 0 ∧ bias A U = 0 := by
  have hz : ∀ᵐ x ∂iid ν n, score U x = 0 := by
    filter_upwards [ae_injective ν n] with x hx
    have h : sample x ∉ U := fun h => hne ((card_sample hx).symm.trans (hu _ h))
    simp [score,hit,h]
  exact ⟨integral_eq_zero_of_ae hz,integral_eq_zero_of_ae (by
    filter_upwards [hz] with _ hx
    rw [hx,mul_zero]
    rfl)⟩

lemma identified {X : Layers ν G} (coh : ∀ n, Tuned R W X n)
    (F : Cloud S → Cloud S) (ef : ∀ n, F ∘ sample (n := n) = (X n).f) :
    R.Identified W F := by
  intro i hi U hu hc
  have hp := R.h.dpos.trans R.col
  have hj : 0 < R.J := by exact_mod_cast hp
  have hn : i ≠ i+R.J := by omega
  let V := fun r => (X r).A
  change expTerm (a+b) (i+R.J) * (∫ x, hit U ((F ∘ sample) x) ∂iid ν (i+R.J)) = _
  rw [ef,(coh _).left U hu,R.tune_self,(off_card _ hc hn.symm).2,mul_zero,zero_add,diag]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [show i+R.J-i = R.J by omega,tune,ite_eq_left ⟨by omega,hi⟩,Correction.bias_scale,
      show i+R.J-i = R.J by omega]
  · intro k _ ne
    rw [(off_card _ hc ne).2,(off_card (V k) hc ne).1,sub_self,mul_zero]

theorem split (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (codes : ∀ n, m < n → Nonempty (OrderCode ν G n)) :
    ∃ F H, BlockSplit ν G a b m F H ∧ R.Identified W F := by
  have ha := R.h.cpos
  have hb := R.h.dpos
  let T := R.h.plan
  obtain ⟨X,coh⟩ := R.layers W hG codes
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
  · refine R.map_process W (fun i => (X i).A) F hf.meas (fun i => (coh i).high) ?_
    intro n
    rw [ef]
    exact (coh n).left
  · rw [add_comm a b]
    have mb := T.right ha hb
    rw [add_comm a b] at mb
    refine PoissonGroups.map_process hb ha mb (fun i => (X i).B) H hh.meas ?_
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

  · exact R.identified W coh F ef

end Signal
end PoissonGroups
