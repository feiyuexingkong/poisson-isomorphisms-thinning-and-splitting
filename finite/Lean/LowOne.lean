module

public import LowRegion
public import LowRates

@[expose] public section

/-! # Choosing the side of a singleton by its position -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial Arms

variable {S : Type*} [MeasurableSpace S] {a b t : ℝ}

lemma Band.mass (s : Band a b t) (T : Plan a b L) (n : ℕ) :
    ConstantMass (P a b n) (slice (total a b T.z) n) :=
  ⟨expTerm_pos s.pl _,fun _ => (s.margins_of T).nonneg _ _,
    ((initial_terminal n).fold _).trans (diagonal T n)⟩

lemma small_slice (T : Plan a b L) {n : ℕ} (h : n ≤ 5) (k : Slot n) :
    slice (total a b T.z) n k = corner a b T.z k (n-k.val) := by
  have l := k.isLt
  exact small (by omega) _ _ _

lemma b0 (T : Plan a b L) {n : ℕ} (h : 3 ≤ n) :
    slice (total a b T.z) n (initial n).all = 0 := by
  rw [slice,show (initial n).all.val = n from (initial n).all_size,Nat.sub_self,total,
    ← table_flip L a b,zero_axis,add_zero]
  unfold corner
  split <;> first | rfl | omega

lemma a0 (T : Plan a b L) {n : ℕ} (h : 2 ≤ n) :
    slice (total a b T.z) n (terminal n).all = 0 := by
  rw [slice,show (terminal n).all.val = 0 from (initial_terminal n).swap.all_zero,Nat.sub_zero,total,zero_axis,add_zero]
  unfold corner
  split <;> first | rfl | omega

def leftErr (ν : Measure S) {n : ℕ} (T : Plan a b L) (D : Outputs S n) (U : Set (Cloud S)) :=
  outcome ν (P a b n) D.f U - target ν (slice (total a b T.z) n) (initial n) U

def rightErr (ν : Measure S) {n : ℕ} (T : Plan a b L) (D : Outputs S n) (U : Set (Cloud S)) :=
  outcome ν (P a b n) D.g U - target ν (slice (total a b T.z) n) (terminal n) U

variable [StandardBorelSpace S] (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem layer_one (s : Band a b t) (T : Plan a b L) :
    ∃ (F : Outputs S 1) (M : Region ν (x a b)), ∀ U, MeasurableSet U →
      leftErr ν T F U = (a+b)*M.bias U ∧ rightErr ν T F U = -(a+b)*M.bias U := by
  have m := s.mass T 1
  obtain ⟨D,r⟩ := realize ν (m.batch S)
  have l : slice (total a b T.z) 1 (initial 1).all = (a+b)*x a b := by
    rw [small_slice T (by decide)]
    exact s.singleton_left
  have q : slice (total a b T.z) 1 (terminal 1).all = (a+b)*y a b := by
    rw [small_slice T (by decide)]
    exact s.singleton_right
  have u : ∫ z, hit (D.event (initial 1).all) z ∂iid ν 1 = x a b := by
    have h := r.full_weight (k := (initial 1).all) (u := (a+b)*x a b) (fun _ => l)
      (fun _ => 1) ⟨measurable_const,fun _ => by simp,0,fun _ _ _ => rfl⟩
    simp [P,expTerm_one] at h
    exact h.resolve_right s.pl.ne'
  let M : Region ν (x a b) := ⟨D.event (initial 1).all,D.event_meas _,u⟩
  have c : ∀ᵐ z ∂iid ν 1, hit (D.event (terminal 1).all) z =
      1 - hit (D.event (initial 1).all) z := by
    apply event_complement (by decide)
    intro i _ _ _
    fin_cases i <;> decide
  refine ⟨realized D,M,fun U hu => ?_⟩
  have y0 : y a b = 1 - x a b := rfl
  have p : P a b 1 = a+b := expTerm_one _
  have v := m.ordinary r (initial_terminal 1) sample hu
  have w := m.ordinary r (initial_terminal 1).swap (fun _ => ∅) hu
  simp only [leftErr,rightErr,realized]
  rw [v,w,event_const c hu,l,q,p,y0,D.cell_all _ _ hu]
  unfold Region.bias
  dsimp only [M]
  constructor <;> ring

end Minimum
end FinitePoissonSplitting
