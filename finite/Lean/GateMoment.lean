module

public import TrialLayer

@[expose] public section

/-! # The position law for every non-full output cell -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {m n : ℕ} {U : Set (Cloud S)}

lemma Observed.test {f : Tuple Seed m → ℝ} (hf : Observed f) {e : Port m n}
    {j : ℕ} {d : Port j n} (h : Apart e d) (hj : 0 < j) : See e f ∈ Tests (Fin n) Seed :=
  ⟨hf.1.comp (proj_meas _),fun _ => hf.2 _,d ⟨0,hj⟩,proj_omits e fun _ => h _ _⟩

namespace Layer
variable (D : Layer n)

lemma exhausted {i} (h : D.P = 0) :
    D.T i = 0 ∧ D.L.amount i = 0 ∧ D.R.amount i = 0 := by
  have e := Finset.single_le_sum (f := D.T) (fun j _ => D.plan.t_nonneg j)
    (Finset.mem_univ i)
  rw [D.plan.total,h] at e
  have l := D.L.nonneg i
  have r := D.R.nonneg i
  have b := D.plan.cell i
  exact ⟨le_antisymm e (D.plan.t_nonneg i),by linarith,by linarith⟩

lemma regular {i : Slot n} (hi : Proper i) {f : Tuple Seed n → ℝ} (hf : f ∈ Tests (Fin n) Seed)
    {r : ℝ} (q : Moment (iid bank n) f (D.inside i) r) (h : D.P = 0 → r = 0) :
    (∫ z, D.raw i z * f z ∂iid bank n) = r := by
  have c : Clean (D.inside i) := D.plan.clean_mix i
  simp only [D.middle hi,share,mul_assoc,integral_const_mul,Ends.live_law D.A D.B c hf,q.value]
  by_cases hp : D.P = 0
  · simp [h hp]
  · rw [← mul_assoc,div_mul_eq_mul_div,D.gates,div_self hp,one_mul]

lemma left_law {i} (hi : 0 < ((terminal n).size i).val)
    {f : Tuple Seed ((initial n).size i) → ℝ} (hf : Observed f) :
    (∫ z, D.raw i z * See ((initial n).port i) f z ∂iid bank n) =
      D.t i * (∫ x, f x ∂iid bank ((initial n).size i)) +
      D.L.amount i * extra (D.L.window i) f := by
  have h := hf.test ((initial_terminal n).apart i) hi
  by_cases p : Proper i
  · rw [← D.ordinary i p]
    exact D.regular p h (D.plan.mix_left p hf) (fun hp => by
      obtain ⟨x,y,_⟩ := D.exhausted (i := i) hp
      rw [x,y,zero_mul,zero_mul,zero_add])
  · have a := le_antisymm ((D.L.priceHigh i).trans_eq (D.L.priceZero i p)) (D.L.nonneg i)
    rw [a,zero_mul,add_zero]
    have e : i = head n := ((nonproper i).mp p).resolve_right (fun u => by
      rw [u,tail,(initial_terminal n).all_zero] at hi
      omega)
    subst i
    have l := D.B.hidden h
    unfold See at l
    rw [Correction.proj_integral _ hf.1] at l
    rw [← D.bh,mul_assoc,← l,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [tag_good n] with z hz
    rw [D.right hz,mul_assoc]
    rfl

lemma right_law {i} (hi : 0 < ((initial n).size i).val)
    {f : Tuple Seed ((terminal n).size i) → ℝ} (hf : Observed f) :
    (∫ z, D.raw i z * See ((terminal n).port i) f z ∂iid bank n) =
      D.t i * (∫ x, f x ∂iid bank ((terminal n).size i)) +
      D.R.amount i * extra (D.R.window i) f := by
  have h := hf.test ((initial_terminal n).swap.apart i) hi
  by_cases p : Proper i
  · rw [← D.ordinary i p]
    exact D.regular p h (D.plan.mix_right p hf) (fun hp => by
      obtain ⟨x,_,y⟩ := D.exhausted (i := i) hp
      rw [x,y,zero_mul,zero_mul,zero_add])
  · have a := le_antisymm ((D.R.priceHigh i).trans_eq (D.R.priceZero i p)) (D.R.nonneg i)
    rw [a,zero_mul,add_zero]
    have e : i = tail n := ((nonproper i).mp p).resolve_left (fun u => by
      rw [u,head,(initial_terminal n).swap.all_zero] at hi
      omega)
    subst i
    have l := D.A.hidden h
    unfold See at l
    rw [Correction.proj_integral _ hf.1] at l
    rw [← D.ah,mul_assoc,← l,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [tag_good n] with z hz
    rw [D.left hz,mul_assoc]
    rfl

end Layer

end Roles
end FinitePoissonSplitting
