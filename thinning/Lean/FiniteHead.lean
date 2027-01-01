module

public import LabelLaw
public import RightCluster
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Positive finite weights with prescribed first two power sums

Interpolate between the uniform distribution and a point mass. The
smallest weight in this construction is the interpolation parameter.
-/
open Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Label

def headWeights (n : ℕ) (b x : ℝ) (i : Fin (n+1)) :=
  if i = 0 then b - n*x else x

def headSquare (n : ℕ) (b x : ℝ) := (b-n*x)^2 + n*x^2

lemma head_sum (n : ℕ) (b x : ℝ) : HasSum (headWeights n b x) b := by
  have e : ∑ i, headWeights n b x i = b := by
    rw [Fin.sum_univ_succ]
    simp [headWeights]
  have h := hasSum_fintype (headWeights n b x)
  rwa [e] at h

lemma head_energy (n : ℕ) (b x : ℝ) :
    energy (headWeights n b x) = headSquare n b x := by
  rw [energy,tsum_fintype,Fin.sum_univ_succ]
  simp [headWeights,headSquare]

lemma head_equal (n : ℕ) (b : ℝ) :
    headSquare n b (b/(n+1)) = b^2/(n+1) := by
  unfold headSquare
  field_simp
  ring

theorem finite_head {b τ : ℝ} (hb : 0 < b) (h : 0 < τ) (u : τ < b^2) :
    ∃ (n : ℕ) (w : Fin (n+1) → ℝ) (r : ℝ), 0 < r ∧ (∀ i, r ≤ w i) ∧
      HasSum w b ∧ energy w = τ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (b^2/τ)
  have l : b^2 / (n+1) ≤ τ := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ h).mp hn,h]
  have c : ContinuousOn (headSquare n b) (Icc 0 (b/(n+1))) := by
    unfold headSquare
    fun_prop
  have f : τ ∈ Icc (headSquare n b (b/(n+1))) (headSquare n b 0) :=
    ⟨by rw [head_equal]; exact l,by simpa [headSquare] using u.le⟩
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' (by positivity) c f
  have pos : 0 < x := hx.1.lt_of_ne fun z => u.ne (by rw [← e,← z]; simp [headSquare])
  refine ⟨n,headWeights n b x,x,pos,fun i => ?_,head_sum _ _ _,(head_energy _ _ _).trans e⟩
  unfold headWeights
  split
  · linarith only [(le_div_iff₀ (by positivity : 0 < (n:ℝ) + 1)).mp hx.2]
  · exact le_rfl

theorem finite_weights {τ : ℝ} (h : 0 < τ) (u : τ < 1) :
    ∃ (n : ℕ) (w : Fin (n+1) → ℝ) (r : ℝ), 0 < r ∧ (∀ i, r ≤ w i) ∧
      Weights w ∧ energy w = τ := by
  obtain ⟨n,w,r,p,q,s,t⟩ := finite_head (b := 1) zero_lt_one h (by simpa using u)
  exact ⟨n,w,r,p,q,⟨fun i => p.le.trans (q i),s⟩,t⟩

theorem no_small_subsums {I : Type*} {w : I → ℝ} (hw : Weights w)
    {r : ℝ} (h : ∀ i, r ≤ w i) {k : ℝ} (hk : k ∈ subsums w) (p : 0 < k) : r ≤ k := by
  obtain ⟨A,rfl⟩ := hk
  rcases A.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [part,e] at p
  · exact (h i).trans (hw.le_part hi)

end Label
end EquivariantThinning
