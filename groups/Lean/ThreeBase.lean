module

public import Regroup

@[expose] public section

/-!
# The four projections of the three-color count table

Weights are unnormalized. A projection is identified by testing it
against every function bounded by one, which will also allow direct
substitution of finite-cloud event probabilities.
-/

open Real Set Filter Function FinitePoissonSplitting
noncomputable section
namespace PoissonGroups
namespace Three

abbrev Cell := ℕ × ℕ × ℕ
abbrev Weight := Cell → ℝ

def first (x : Cell) := x.1
def second (x : Cell) := x.2.1
def third (x : Cell) := x.2.2
def total (x : Cell) := x.1 + (x.2.1 + x.2.2)

def Coordinate (p : Cell → ℕ) : Prop :=
  p = first ∨ p = second ∨ p = third ∨ p = total

def Projection (W : Weight) (p : Cell → ℕ) (a d : ℝ) : Prop :=
  ∀ f : ℕ → ℝ, (∀ i, ‖f i‖ ≤ 1) →
    HasSum (fun x => W x * f (p x)) (exp d * ∑' i, expTerm a i * f i)

def Neutral (W : Weight) : Prop :=
  ∀ p, Coordinate p → ∀ f : ℕ → ℝ, (∀ i, ‖f i‖ ≤ 1) →
    HasSum (fun x => W x * f (p x)) 0

structure Margins (W : Weight) (a b c : ℝ) : Prop where
  A : Projection W first a (b+c)
  B : Projection W second b (a+c)
  C : Projection W third c (a+b)
  N : Projection W total (a+(b+c)) 0

variable {W V : Weight} {p : Cell → ℕ} {a b c d : ℝ}

lemma Projection.add (h : Projection W p a d) (v : Neutral V)
    (hp : Coordinate p) : Projection (W+V) p a d := by
  intro f hf
  simpa only [Pi.add_apply,add_mul,add_zero] using (h f hf).add (v _ hp f hf)

lemma Margins.add (h : Margins W a b c) (v : Neutral V) :
    Margins (W+V) a b c :=
  ⟨h.A.add v (.inl rfl),h.B.add v (.inr (.inl rfl)),h.C.add v (.inr (.inr (.inl rfl))),
    h.N.add v (.inr (.inr (.inr rfl)))⟩

lemma Neutral.add (h : Neutral W) (v : Neutral V) : Neutral (W+V) := by
  intro p hp f hf
  simpa only [Pi.add_apply,add_mul,add_zero] using (h p hp f hf).add (v p hp f hf)

def base (a b c : ℝ) (x : Cell) :=
  expTerm a x.1 * (expTerm b x.2.1 * expTerm c x.2.2)

lemma base_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x : Cell) :
    0 < base a b c x :=
  mul_pos (expTerm_pos ha _) (mul_pos (expTerm_pos hb _) (expTerm_pos hc _))

lemma base_scale (a b c t : ℝ) (x : Cell) :
    base (t*a) (t*b) (t*c) x = t ^ total x * base a b c x := by
  simp only [total,base,expTerm,mul_pow,pow_add]
  ring

lemma summable_pair (ha : 0 < a) (hb : 0 < b) :
    Summable (fun x : ℕ × ℕ => expTerm a x.1 * expTerm b x.2) := by
  refine (summable_prod_of_nonneg
    (fun x => (mul_pos (expTerm_pos ha x.1) (expTerm_pos hb x.2)).le)).mpr ⟨?_,?_⟩
  · exact fun i => (expTerm_summable b).mul_left (expTerm a i)
  simp only [tsum_mul_left]
  exact (expTerm_summable _).mul_right _

lemma convolution (ha : 0 < a) (hb : 0 < b) {f : ℕ → ℝ} (hf : ∀ i, ‖f i‖ ≤ 1) :
    (∑' i, ∑' j, expTerm a i * expTerm b j * f (i+j)) =
      ∑' l, expTerm (a+b) l * f l := by
  let T i j := expTerm a i * expTerm b j * f (i+j)
  have hs : Summable (fun x : ℕ × ℕ => T x.1 x.2) := by
    refine Summable.of_norm_bounded (summable_pair ha hb) ?_
    intro x
    have pos := (mul_pos (expTerm_pos ha x.1) (expTerm_pos hb x.2)).le
    rw [show T x.1 x.2 = _ from rfl,norm_mul,Real.norm_eq_abs,abs_of_nonneg pos]
    exact mul_le_of_le_one_right pos (hf _)
  have eq (n) : diag T n = expTerm (a+b) n * f n := by
    unfold diag T
    rw [← expTerm_add,Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have p := (diag_sum (T := T) hs).tsum_eq
  rw [hs.tsum_prod] at p
  simp_rw [eq] at p
  exact p.symm

lemma base_summable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Summable (base a b c) := by
  refine (summable_prod_of_nonneg (fun x => (base_pos ha hb hc x).le)).mpr ⟨?_,?_⟩
  · exact fun i => (summable_pair hb hc).mul_left (expTerm a i)
  simp only [base,tsum_mul_left]
  exact (expTerm_summable _).mul_right _

lemma factorize (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : Cell → ℝ} (hf : ∀ i, ‖f i‖ ≤ 1) :
    HasSum (fun x => base a b c x * f x)
      (∑' i, expTerm a i * ∑' j, expTerm b j * ∑' k, expTerm c k * f (i,j,k)) := by
  have h : Summable (fun x => base a b c x * f x) := by
    refine Summable.of_norm_bounded (base_summable ha hb hc) ?_
    intro x
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (base_pos ha hb hc x)]
    exact mul_le_of_le_one_right (base_pos ha hb hc x).le (hf _)
  rw [h.hasSum_iff,h.tsum_prod]
  refine tsum_congr fun i => ?_
  rw [(h.prod_factor i).tsum_prod]
  simp only [base,mul_assoc,tsum_mul_left]

lemma base_margins (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Margins (base a b c) a b c := by
  constructor
  · intro f hf
    have h := factorize ha hb hc (f := fun x => f (first x)) (fun _ => hf _)
    simp only [first,tsum_mul_right,← mul_assoc,(expTerm_hasSum c).tsum_eq,
      (expTerm_hasSum b).tsum_eq] at h
    rw [← show _ = exp (b+c) from (exp_add b c).symm]
    rw [← tsum_mul_left]
    convert h using 1
    · rfl
    apply tsum_congr
    intro i
    ring
  · intro f hf
    have h := factorize ha hb hc (f := fun x => f (second x)) (fun _ => hf _)
    simp only [second,tsum_mul_right,(expTerm_hasSum c).tsum_eq,
      (expTerm_hasSum a).tsum_eq,mul_left_comm (expTerm b _) (exp c),tsum_mul_left] at h
    rw [exp_add,mul_assoc]
    exact h
  · intro f hf
    have h := factorize ha hb hc (f := fun x => f (third x)) (fun _ => hf _)
    simp only [third,tsum_mul_right,(expTerm_hasSum b).tsum_eq,(expTerm_hasSum a).tsum_eq] at h
    rw [exp_add,mul_assoc]
    exact h
  intro f hf
  have h := factorize ha hb hc (f := fun x => f (total x)) (fun _ => hf _)
  have e (i) : (∑' j, expTerm b j * ∑' k, expTerm c k * f (i + (j+k))) =
      ∑' n, expTerm (b+c) n * f (i+n) := by
    simpa only [mul_assoc,tsum_mul_left] using
      (convolution hb hc (f := fun n => f (i+n)) (fun _ => hf _))
  simp only [total,e] at h
  have h' := convolution ha (add_pos hb hc) hf
  simp only [mul_assoc,tsum_mul_left] at h'
  rwa [exp_zero,one_mul,← h']

end Three
end PoissonGroups
