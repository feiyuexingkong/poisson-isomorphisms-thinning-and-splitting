module

public import ThreeCleared

@[expose] public section

/-!
# Moving all small inputs to the first color

A small triple contributes one correction. Its low row is collapsed
onto the first axis, while two fixed high levels absorb the changes
of the three marginal counts. This makes all corrections finite.
-/

open Real Set Function Filter FinitePoissonSplitting
noncomputable section
namespace PoissonGroups
namespace Three

variable {m : ℕ} {x p : Cell}

def small (m : ℕ) : Finset Cell :=
  ((Finset.range (m+1)) ×ˢ (Finset.range (m+1)) ×ˢ (Finset.range (m+1))).filter
    (fun x => total x ≤ m)

lemma mem_small : p ∈ small m ↔ total p ≤ m := by
  unfold small
  rw [Finset.mem_filter]
  simp only [Finset.mem_product,Finset.mem_range,total]
  omega

def atom (p x : Cell) : ℝ := if x = p then 1 else 0

def gain₁ (m : ℕ) (p : Cell) : Cell := (p.1,m+1,p.2.2)
def pay₁ (m : ℕ) (p : Cell) : Cell := (p.1+p.2.2,m+1,0)
def gain₂ (m : ℕ) (p : Cell) : Cell := (p.1+p.2.2,p.2.1,m+1)
def pay₂ (m : ℕ) (p : Cell) : Cell := (total p,0,m+1)

def high (m : ℕ) (p x : Cell) : ℝ :=
  (atom (gain₁ m p) x - atom (pay₁ m p) x) +
    (atom (gain₂ m p) x - atom (pay₂ m p) x)

def move (m : ℕ) (p x : Cell) : ℝ :=
  atom (total p,0,0) x + high m p x - atom p x

def change (m : ℕ) (W : Weight) (x : Cell) :=
  ∑ p ∈ small m, W p * move m p x

lemma atom_sum (f : Cell → ℝ) (p : Cell) :
    HasSum (fun x => atom p x * f x) (f p) := by
  refine (hasSum_ite_eq p (f p)).congr_fun ?_
  intro x
  by_cases h : x = p <;> simp [atom,h]

lemma move_neutral (m : ℕ) (x : Cell) : Neutral (move m x) := by
  intro p hp f _
  have h (y) := atom_sum (f ∘ p) y
  have eq : f (p (total x,0,0)) + ((f (p (gain₁ m x)) - f (p (pay₁ m x))) +
      (f (p (gain₂ m x)) - f (p (pay₂ m x)))) - f (p x) = 0 := by
    rcases hp with rfl|rfl|rfl|rfl
    · simp only [first,gain₁,pay₁,gain₂,pay₂]
      ring
    · simp only [second,gain₁,pay₁,gain₂,pay₂]
      ring
    · simp only [third,gain₁,pay₁,gain₂,pay₂]
      ring
    have one : total (gain₁ m x) = total (pay₁ m x) := by
      simp only [gain₁,pay₁,total]
      omega
    have two : total (gain₂ m x) = total (pay₂ m x) := by
      simp only [gain₂,pay₂,total]
      omega
    rw [one,two,show total (total x,0,0) = total x from rfl]
    ring
  have law := ((h (total x,0,0)).add (((h (gain₁ m x)).sub (h (pay₁ m x))).add
    ((h (gain₂ m x)).sub (h (pay₂ m x))))).sub (h x)
  simpa only [Function.comp_apply,eq,move,high,sub_mul,add_mul] using law

lemma change_neutral (m : ℕ) (W : Weight) : Neutral (change m W) := by
  intro p hp f hf
  have h (x) (_ : x ∈ small m) := (move_neutral m x p hp f hf).mul_left (W x)
  simpa only [change,Finset.sum_mul,mul_assoc,mul_zero,Finset.sum_const_zero] using
    hasSum_sum h

lemma high_low (p : Cell) (hx : total x ≤ m) : high m p x = 0 := by
  have g₁ : x ≠ gain₁ m p := by rintro rfl; simp only [total,gain₁] at hx; omega
  have g₂ : x ≠ gain₂ m p := by rintro rfl; simp only [total,gain₂] at hx; omega
  have d₁ : x ≠ pay₁ m p := by rintro rfl; simp only [total,pay₁] at hx; omega
  have d₂ : x ≠ pay₂ m p := by rintro rfl; simp only [total,pay₂] at hx; omega
  simp [high,atom,g₁,g₂,d₁,d₂]

lemma high_bound (m : ℕ) (p x : Cell) : -2 ≤ high m p x := by
  have lo (z) : 0 ≤ atom z x := by unfold atom; split <;> norm_num
  have hi (z) : atom z x ≤ 1 := by unfold atom; split <;> norm_num
  unfold high
  linarith [lo (gain₁ m p),lo (gain₂ m p),hi (pay₁ m p),hi (pay₂ m p)]

lemma change_small (W : Weight) (hx : total x ≤ m) :
    change m W x = (∑ p ∈ small m, W p * atom (total p,0,0) x) - W x := by
  unfold change move
  simp_rw [fun p => high_low p hx,add_zero,mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem x (mem_small.mpr hx)]
  · simp [atom]
  intro y _ ne
  simp [atom,Ne.symm ne]

lemma change_high (W : Weight) (hx : m < total x) :
    change m W x = ∑ p ∈ small m, W p * high m p x := by
  refine Finset.sum_congr rfl ?_
  intro y hy
  have lt := lt_of_le_of_lt (mem_small.mp hy) hx
  have ne : x ≠ y := by rintro rfl; omega
  have ne' : x ≠ (total y,0,0) := by rintro rfl; exact lt_irrefl _ lt
  simp [move,atom,ne,ne']

end Three
end PoissonGroups
