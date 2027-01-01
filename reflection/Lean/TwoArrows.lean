module

public import Reweighted

@[expose] public section

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry

/-! The two directions are encoded by false (left) and true (right).
The third letter is a gap with no arrow. -/
abbrev Letter := Option Bool

abbrev Word : ℕ → Type
  | 0 => Unit
  | n+1 => Letter × Word n

instance wordFin : (n : ℕ) → Fintype (Word n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd Letter (Word n) _ (wordFin n)

def wordWeight (m d : ℝ) : (n : ℕ) → Bool → Word n → ℝ
  | 0, prev, _ => if prev then 1 else 0
  | n+1, prev, w =>
    let t : Letter × Word n := w
    match t.1 with
    | none => d * wordWeight m d n false t.2
    | some true => m * wordWeight m d n true t.2
    | some false => if prev then 0 else m * wordWeight m d n false t.2

def walk (m d : ℝ) (n : ℕ) (prev : Bool) :=
  ∑ w : Word n, wordWeight m d n prev w

lemma init (m d : ℝ) (prev : Bool) : walk m d 0 prev = if prev then 1 else 0 := by
  change (∑ _ : Unit, if prev then (1:ℝ) else 0) = _
  simp

lemma step (m d : ℝ) (n : ℕ) (prev : Bool) :
    walk m d (n+1) prev =
      (d + if prev then 0 else m) * walk m d n false + m * walk m d n true := by
  change (∑ w : Letter × Word n, wordWeight m d (n+1) prev w) = _
  rw [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool]
  cases prev <;> simp [wordWeight,walk,← Finset.mul_sum]
  ring

variable {m d : ℝ}

/-- Absolute convergence is controlled by the unconditioned gap transform. -/
lemma bounds (hm : 0 ≤ m) (hd : 0 ≤ d) (n : ℕ) (prev : Bool) :
    0 ≤ walk m d n prev ∧ walk m d n prev ≤ (2*m+d)^n := by
  induction n generalizing prev with
  | zero => rw [init]; cases prev <;> simp
  | succ n ih =>
    obtain ⟨u,h⟩ := ih false
    obtain ⟨v,k⟩ := ih true
    rw [step]
    have pos : 0 ≤ d + if prev then 0 else m := by split <;> positivity
    refine ⟨by positivity,?_⟩
    apply (add_le_add (mul_le_mul_of_nonneg_left h pos) (mul_le_mul_of_nonneg_left k hm)).trans
    rw [pow_succ,← add_mul,mul_comm _ (2*m+d)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    split <;> linarith

lemma sums (hm : 0 ≤ m) (hd : 0 ≤ d) (ht : 2*m+d < 1) (i : Bool) :
    Summable fun n => walk m d n i :=
  Summable.of_nonneg_of_le (fun n => (bounds hm hd n i).1) (fun n => (bounds hm hd n i).2)
    (summable_geometric_of_lt_one (by positivity) ht)

def rest (m d : ℝ) (prev : Bool) := ∑' n, walk m d n prev

/-- A block starts with L, ends with R, and has no internal RL. -/
def block (m d : ℝ) := m * rest m d false

lemma rest_eq (hm : 0 ≤ m) (hd : 0 ≤ d) (ht : 2*m+d < 1) (i : Bool) :
    rest m d i = (if i then 1 else 0) +
      ((d + if i then 0 else m) * rest m d false + m * rest m d true) := by
  unfold rest
  rw [(sums hm hd ht i).tsum_eq_zero_add,init]
  simp_rw [step]
  rw [Summable.tsum_add ((sums hm hd ht false).mul_left _) ((sums hm hd ht true).mul_left _),
    tsum_mul_left,tsum_mul_left]

theorem block_renewal (hm : 0 ≤ m) (hd : 0 ≤ d) (ht : 2*m+d < 1) :
    block m d < 1 ∧ block m d / (1-block m d) = renewalRatio (2*m+d) m := by
  have p := rest_eq hm hd ht false
  have q := rest_eq hm hd ht true
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at p q
  have e : rest m d true = 1 + rest m d false - m * rest m d false := by
    linarith only [p,q]
  rw [e] at p
  have h : rest m d false * (1-(2*m+d)+m^2) = m := by linarith only [p]
  have r : block m d * (1-(2*m+d)+m^2) = m^2 := by rw [block,mul_assoc,h,pow_two]
  have g : 0 < 1-(2*m+d) := sub_pos.mpr ht
  have lt : block m d < 1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 1-(2*m+d)+m^2)
    rw [r,one_mul]
    linarith
  refine ⟨lt,?_⟩
  rw [renewalRatio,div_eq_div_iff (sub_pos.mpr lt).ne' g.ne']
  linarith only [r]

def skeleton (f c : ℝ) := block (c/2) (f-c)

lemma skeleton_ratio {f c : ℝ} (zero : 0 ≤ c) (low : c ≤ f) (hi : f < 1) :
    skeleton f c < 1 ∧ skeleton f c / (1-skeleton f c) = renewalRatio f (c/2) := by
  have e : 2 * (c/2) + (f-c) = f := by ring
  have h := block_renewal (by positivity : 0 ≤ c/2) (sub_nonneg.mpr low)
    (by rwa [e] : 2*(c/2)+(f-c) < 1)
  rw [e] at h
  exact h

/-- The two explicit series over all finite admissible arrow words agree.
There is no renewal-equation hypothesis. -/
theorem same_skeleton {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : a+b < 1) :
    skeleton (a+b) a = skeleton (firstHit a b) (halfSeries a b) := by
  obtain ⟨hp,hs,hu,_⟩ := transfer ha hb h
  obtain ⟨hx,x⟩ := skeleton_ratio ha.le (le_add_of_nonneg_right hb) h
  obtain ⟨hy,y⟩ := skeleton_ratio hp.le hs hu
  exact transforms_equal ha hb h hx hy x y

/-- Evaluation of the word series on the transformed gap laws. -/
def evaluated (z : ℝ) (F D : Measure ℝ) := skeleton (ltVal z F).toReal (ltVal z D).toReal

/-- Combine the convolution, the explicit word enumeration and the scalar
transfer. D is twice the measure assigned to either direction. -/
theorem measure_bridge {a b z : ℝ} {A B : Measure ℝ} [SFinite B]
    (ha : 0 < a) (hb : 0 ≤ b) (h : a+b < 1)
    (pa : ltVal z A = ENNReal.ofReal a) (pb : ltVal z B = ENNReal.ofReal b) :
    (A ≤ halfLaw A B ∧ halfLaw A B ≤ firstLaw A B) ∧
    evaluated z (A+B) A = evaluated z (firstLaw A B) (halfLaw A B) := by
  refine ⟨law_bounds A B,?_⟩
  have r : b < 1 := by linarith
  obtain ⟨u,c⟩ := law_values ha.le hb r pa pb
  have s : ltVal z (A+B) = ENNReal.ofReal (a+b) := by
    unfold ltVal at *
    rw [lintegral_add_measure,pa,pb,ENNReal.ofReal_add ha.le hb]
  have up : 0 < firstHit a b := div_pos ha (sub_pos.mpr r)
  have cp : 0 < halfSeries a b := (halfSeries_bounds ha hb r).1
  rw [evaluated,evaluated,s,pa,u,c,ENNReal.toReal_ofReal (add_nonneg ha.le hb),
    ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal up.le,ENNReal.toReal_ofReal cp.le]
  exact same_skeleton ha hb h

end RenewalSymmetry
