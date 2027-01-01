module

public import TiltSegment

@[expose] public section

/-! # Continuity with the fixed cutoff at two -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Tilt
open Lower

lemma tail_cont (n : ℕ) : Continuous (fun c : ℝ => expTail c n) := by
  induction n with
  | zero =>
    have e (c : ℝ) : expTail c 0 = exp c := by
      simpa only [expTail,Nat.add_zero] using (expTerm_hasSum c).tsum_eq
    simp only [e]
    exact continuous_exp
  | succ n ih =>
    have e (c : ℝ) : expTail c (n+1) = expTail c n - expTerm c n := by
      rw [expTail_step c n]
      ring
    simp only [e]
    exact ih.sub (by unfold expTerm; fun_prop)

lemma due_cont (n : ℕ) : Continuous (fun c : ℝ => due c n) := by
  by_cases e : 3 ≤ n
  · simpa only [due,ite_eq_left e] using tail_cont n
  simp only [due,ite_eq_right e]
  exact continuous_const

lemma adjust_cont (i j : ℕ) : Continuous (fun c : ℝ => adjust c i j) := by
  match j with
  | 0 => exact (due_cont (i+1)).sub (due_cont i)
  | 1 => exact (due_cont i).sub (due_cont (i+2))
  | 2 => exact (due_cont (i+2)).sub (due_cont (i+1))
  | _ + 3 => exact continuous_const

lemma corner_cont (i j : ℕ) :
    Continuous (fun c : ℝ => Upper.corner c (v c-c) (u c c) (s c) i j) := by
  unfold Upper.corner s u v z w
  split <;> fun_prop

variable {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {pt : X}

lemma table_cont (hf : ContinuousAt f pt) (hg : ContinuousAt g pt) (i j : ℕ) :
    ContinuousAt (fun r => table (f r) (g r) i j) pt := by
  have w : ContinuousAt (fun r => expTerm (f r) i * expTerm (g r) j) pt := by
    unfold expTerm
    fun_prop
  exact ((w.add ((adjust_cont i j).continuousAt.comp hf)).add
    ((adjust_cont j i).continuousAt.comp hg)).add ((corner_cont i j).continuousAt.comp hg)

theorem OpenData.near_open (h : OpenData (f pt) (g pt)) (hf : ContinuousAt f pt)
    (hg : ContinuousAt g pt) : ∀ᶠ r in 𝓝 pt, OpenData (f r) (g r) := by
  have p (n : ℕ) : ContinuousAt (fun r => P (f r) (g r) n) pt := by
    unfold P expTerm
    fun_prop
  have q : ContinuousAt (fun r => Q (f r) (g r)) pt := by
    unfold Q z
    fun_prop
  have a : ContinuousAt (fun r => u (f r) (g r)) pt := by
    unfold u v
    fun_prop
  have b : ContinuousAt (fun r => v (g r)) pt := by
    unfold v
    fun_prop
  have c := table_cont hf hg
  have cells : ∀ᶠ r in 𝓝 pt, ∀ i j : Fin 3, 0 < table (f r) (g r) (i.val+1) (j.val+1) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      continuousAt_const.eventually_lt (c _ _) (h.cells i j)
  have e : ContinuousAt (fun r => 8/3 * (expTerm (f r) 3 * expTerm (g r) 3)) pt := by
    unfold expTerm
    fun_prop
  filter_upwards [continuousAt_const.eventually_lt hf h.al,continuousAt_const.eventually_lt hg h.bl,
    hf.eventually_lt continuousAt_const h.au,hg.eventually_lt continuousAt_const h.bu,
    continuousAt_const.eventually_lt a h.up,continuousAt_const.eventually_lt b h.vp,
    a.eventually_lt (p 2) h.um,b.eventually_lt (p 3) h.vm,cells,
    ((p 2).sub a).eventually_lt (c 2 2) h.pair,
    (p 3).eventually_lt (continuousAt_const.mul (q.sub b)) h.triple,
    ((p 2).add (continuousAt_const.mul (c 1 3))).eventually_lt (p 4) h.four,
    (continuousAt_const.mul (c 2 3)).eventually_lt (p 5) h.five,e.eventually_lt (p 6) h.six]
    with r al bl au bu up vp um vm ce pa tr fo fi si
  exact ⟨al,bl,au,bu,up,vp,um,vm,ce,pa,tr,fo,fi,si⟩

end Tilt
end FinitePoissonSplitting
