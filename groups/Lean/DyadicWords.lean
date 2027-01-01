module

public import DyadicBasis

@[expose] public section

/-!
# Word cost and its two-sided dyadic estimates
-/

open Set Function Filter TopologicalSpace
open scoped Pointwise Topology

noncomputable section
namespace Homogeneous
namespace Struble

variable {G : Type*} [Group G]

variable [TopologicalSpace G]
namespace Basis

variable (P : Basis G)


lemma mono : Monotone (fun i => (P.disks i).carrier) := by
  apply monotone_int_of_le_succ
  intro i
  exact (Set.subset_mul_left _ (P.disks i).one).trans
    ((Set.subset_mul_left _ (P.disks i).one).trans (P.triple i))

structure Letter (P : Basis G) where
  level : ℤ
  value : G
  good : value ∈ (P.disks level).carrier

variable {P}

def Letter.price (x : Letter P) : ℝ := 2 ^ x.level

def cost (w : List (Letter P)) := (w.map Letter.price).sum
def spell (w : List (Letter P)) := (w.map Letter.value).prod

@[simp] lemma price_pos (x : Letter P) : 0 < x.price := by
  unfold Letter.price
  positivity

@[simp] lemma nil_cost : cost ([] : List (Letter P)) = 0 := rfl
@[simp] lemma nil_spell : spell ([] : List (Letter P)) = 1 := rfl

@[simp] lemma cons_cost (x : Letter P) (w : List (Letter P)) :
    cost (x :: w) = x.price + cost w := by simp [cost]

@[simp] lemma cons_spell (x : Letter P) (w : List (Letter P)) :
    spell (x :: w) = x.value * spell w := by simp [spell]

@[simp] lemma append_cost (w v : List (Letter P)) :
    cost (w ++ v) = cost w + cost v := by simp [cost]

@[simp] lemma append_spell (w v : List (Letter P)) :
    spell (w ++ v) = spell w * spell v := by simp [spell]

lemma cost_nonneg (w : List (Letter P)) : 0 ≤ cost w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih => rw [cons_cost]; exact add_nonneg (price_pos _).le ih

lemma half_word (w : List (Letter P)) (hw : w ≠ []) (r : ℝ) (hr : 0 ≤ r) :
    ∃ (u : List (Letter P)) (x : Letter P) (v : List (Letter P)),
      w = u ++ x :: v ∧ cost u ≤ r ∧ cost v ≤ max 0 (cost w - r) := by
  induction w generalizing r with
  | nil => contradiction
  | cons a w ih =>
    by_cases h : w = []
    · subst w
      exact ⟨[],a,[],rfl,hr,le_max_left _ _⟩
    by_cases k : a.price ≤ r
    · obtain ⟨u,x,v,e,t,b⟩ := ih h (r-a.price) (sub_nonneg.mpr k)
      exact ⟨a :: u,x,v,by rw [e]; rfl,by rw [cons_cost]; linarith,
        by simpa only [cons_cost,sub_sub_eq_add_sub,add_comm] using b⟩
    refine ⟨[],a,w,rfl,hr,le_trans ?_ (le_max_right _ _)⟩
    rw [cons_cost]
    linarith

lemma estimate (w : List (Letter P)) (i : ℤ) (h : cost w ≤ 2 ^ i) :
    spell w ∈ (P.disks (i+1)).carrier := by
  by_cases n : w = []
  · rw [n,nil_spell]
    exact (P.disks _).one
  have t : (2:ℝ)^i = (2:ℝ)^(i-1) * 2 := by
    convert zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num) (i-1) 1 using 1 <;> simp
  obtain ⟨u,x,v,e,a,b⟩ := half_word w n (2^(i-1)) (by positivity)
  have b' : cost v ≤ 2^(i-1) := b.trans (max_le (by positivity) (by linarith))
  have c : x.level ≤ i := by
    apply (zpow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).le_iff_le.mp
    change x.price ≤ _
    rw [e,append_cost,cons_cost] at h
    linarith [cost_nonneg u,cost_nonneg v]
  have left : spell u ∈ (P.disks i).carrier := by
    simpa only [sub_add_cancel] using estimate u (i-1) a
  have right : spell v ∈ (P.disks i).carrier := by
    simpa only [sub_add_cancel] using estimate v (i-1) b'
  rw [e,append_spell,cons_spell,← mul_assoc]
  exact P.triple i (Set.mul_mem_mul (Set.mul_mem_mul left (P.mono c x.good)) right)
termination_by w.length
decreasing_by
  all_goals rw [e]; simp
  omega

lemma flip_word (w : List (Letter P)) :
    ∃ v : List (Letter P), spell v = (spell w)⁻¹ ∧ cost v = cost w := by
  induction w with
  | nil => exact ⟨[],by simp⟩
  | cons a w ih =>
    obtain ⟨v,h,k⟩ := ih
    let b : Letter P := ⟨a.level,a.value⁻¹,(P.disks _).symm _ a.good⟩
    exact ⟨v ++ [b],by simp [h,b],by simp [k,b,Letter.price,add_comm]⟩

end Basis
end Struble
end Homogeneous
