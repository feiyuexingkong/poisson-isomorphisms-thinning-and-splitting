module

public import KeyCode

@[expose] public section

/-! # A test of a finite set and its conditional distribution -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


structure Window where
  lo : ℝ
  hi : ℝ
  left : 0 ≤ lo
  right : hi ≤ 1
  order : lo ≤ hi

namespace Window
variable {m n : ℕ} (w : Window)

def rate := w.hi - w.lo

lemma positive : 0 ≤ w.rate := sub_nonneg.mpr w.order
lemma bounded : w.rate ≤ 1 := by unfold rate; linarith [w.left,w.right]

def scan (x : Tuple Seed n) := gate w.lo w.hi (∑ i, tick (x i) (key (tags x)))

lemma scan_meas : Measurable (w.scan (n := n)) := by
  apply (gate_meas _ _).comp
  refine Finset.measurable_sum _ fun i _ => ?_
  exact by_index (f := fun k x => tick (x i) k)
    (fun k => (measurable_pi_apply (k.1+1,k.2)).comp (measurable_pi_apply i))
    (key_meas.comp tags_meas)

lemma scan_bounds (x : Tuple Seed n) : 0 ≤ w.scan x ∧ w.scan x ≤ 1 := hit_bounds _ _
lemma scan_norm (x : Tuple Seed n) : ‖w.scan x‖ ≤ 1 := hit_norm _ _

lemma scan_binary (x : Tuple Seed n) : w.scan x = 0 ∨ w.scan x = 1 := by
  unfold scan gate hit
  simp only [Set.indicator]
  split <;> simp

lemma scan_perm (x : Tuple Seed n) (π : Perm n) : w.scan (x ∘ π) = w.scan x := by
  have e : tags (x ∘ π) = tags x ∘ π := rfl
  unfold scan
  rw [e,key_perm]
  exact congrArg _ (Equiv.sum_comp π (fun i => tick (x i) (key (tags x))))

lemma scan_skip_perm (x : Tuple Seed (m+1)) (π : Perm (m+1)) (h : Fin (m+1)) :
    w.scan (skipAt (x ∘ π) h) = w.scan (skipAt x (π h)) := by
  have e (i : Fin m) := Fin.exists_succAbove_eq (π.injective.ne (h.succAbove_ne i))
  choose f hf using e
  have inj : Injective f := by
    intro i j hij
    exact h.succAbove_right_injective (π.injective (by rw [← hf i,← hf j,hij]))
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  rw [← w.scan_perm (skipAt x (π h)) σ]
  exact congrArg w.scan (funext fun i => congrArg x (hf i).symm)

lemma tags_proj_put (x : Tuple Seed n) (e : Port m n) (a : Address n) (u : ℝ) :
    tags (put x a u ∘ e) = tags x ∘ e := by
  change tags (put x a u) ∘ e = _
  rw [tags_put]

lemma scan_quiet (x : Tuple Seed n) (e : Port m n) (a : Address n) (u : ℝ)
    (h : key (tags x ∘ e) ≠ a.2) :
    w.scan (put x a u ∘ e) = w.scan (x ∘ e) := by
  have he : tags (x ∘ e) = tags x ∘ e := rfl
  simp only [scan,tags_proj_put,he,comp_apply,tick_put,h,and_false,ite_false]

lemma scan_mean (x : Tuple Seed n) (e : Port m n) (a : Address n)
    (h : key (tags x ∘ e) = a.2) (ha : ∃ i, e i = a.1) :
    (∫ u, w.scan (put x a u ∘ e) ∂unitLaw) = w.rate := by
  obtain ⟨i,hi⟩ := ha
  let t := ∑ j ∈ Finset.univ.erase i, tick (x (e j)) a.2
  have p (u : ℝ) : w.scan (put x a u ∘ e) = gate w.lo w.hi (t+u) := by
    unfold scan
    rw [tags_proj_put,h,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by
        have ne : e j ≠ a.1 := hi ▸ e.injective.ne (Finset.mem_erase.mp hj).1
        simp only [comp_apply,put_ne ne]
    · simp [tick_put,hi]
  simp_rw [p]
  exact gate_mean w.left w.right w.order t

lemma hidden {f : Tuple Seed n → ℝ} (hf : f ∈ Tests (Fin n) Seed) :
    (∫ x, w.scan x * f x ∂iid bank n) = w.rate * ∫ x, f x ∂iid bank n := by
  obtain ⟨mf,bf,j,hj⟩ := hf
  refine fresh_factor (s := fun t => (j,key t)) (measurable_const.prodMk key_meas)
    w.scan_meas w.scan_norm mf bf (fun x _ => ?_) (fun x _ u => ?_)
  · exact w.scan_mean x (Function.Embedding.refl _) _ rfl ⟨j,rfl⟩
  · exact hj _ _ fun _ h => put_ne h x u

lemma mean [NeZero n] : (∫ x, w.scan x ∂iid bank n) = w.rate := by
  have h := w.hidden (n := n) (f := fun _ => 1) ⟨measurable_const,by simp,0,by intro; intros; rfl⟩
  simpa using h

end Window

end Roles
end FinitePoissonSplitting
