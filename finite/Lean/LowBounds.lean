module

public import LowPrices

@[expose] public section

/-! # Lower bounds on the five low cells that meet the tail -/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Arms

variable {a b t : ℝ}

def A0 (t : ℝ) := (151434/100000)*t
def B0 (t : ℝ) := (106545/100000)*t
def E0 (t : ℝ) := (454645/100000)*(1+151/100*(t-1))
def F0 (t : ℝ) := (290216/100000)*(1+106/100*(t-1))
def L1 (t : ℝ) := (257983/100000)*t

def seriesCap (t : ℝ) (i : ℕ) :=
  expTerm (L1 t) (i+1) - F0 t * expTerm (A0 t) i - E0 t * expTerm (B0 t) i +
    major (L1 t) (2*i-2) + major (L1 t) (2*i)

set_option maxHeartbeats 2400000 in
lemma third_poly (lo : 1 ≤ t) (hi : t ≤ 43/40) :
    495/1000*t^3 ≤ E0 t * expTerm (B0 t) 3 -
      (seriesCap t 5 + seriesCap t 6 + seriesCap t 7) := by
  norm_num [seriesCap,major,A0,B0,E0,F0,L1,expTerm,Nat.factorial]
  rcases hi.eq_or_lt with rfl|h
  · norm_num
  obtain ⟨z,hz,rfl⟩ := parametrize lo h
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma fourth_poly (lo : 1 ≤ t) (hi : t ≤ 43/40) :
    23/100*t^3 ≤ E0 t * expTerm (B0 t) 4 - expTerm (L1 t) 9 := by
  norm_num [B0,E0,L1,expTerm,Nat.factorial]
  rcases hi.eq_or_lt with rfl|h
  · norm_num
  obtain ⟨z,hz,rfl⟩ := parametrize lo h
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma fifth_poly (lo : 1 ≤ t) (hi : t ≤ 43/40) :
    (454647/100000)*(1+1605/1000*(t-1)) * expTerm (106547/100000*t) 4 +
    (290217/100000)*(1+111/100*(t-1)) * expTerm (151436/100000*t) 4 ≤
    expTerm (257979/100000*t) 5 := by
  norm_num [expTerm,Nat.factorial]
  rcases hi.eq_or_lt with rfl|h
  · norm_num
  obtain ⟨z,hz,rfl⟩ := parametrize lo h
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma term_le {x y : ℝ} (h : 0 ≤ x) (v : x ≤ y) (i : ℕ) : expTerm x i ≤ expTerm y i := by
  unfold expTerm
  gcongr

namespace Strip

variable (s : Strip a b t)
include s

lemma kL (i : ℕ) : P a b i ≤ expTerm (L1 t) i := term_le s.pl.le s.hiL i

lemma kQ (i : ℕ) : F0 t * expTerm (A0 t) i ≤ Q a b i := by
  have h := s.pos
  have p : 0 ≤ A0 t := by unfold A0; positivity
  exact mul_le_mul s.fl (term_le p s.al _) (expTerm_nonneg p _) (exp_pos _).le

lemma kR (i : ℕ) : E0 t * expTerm (B0 t) i ≤ Q b a i := by
  have h := s.pos
  have p : 0 ≤ B0 t := by unfold B0; positivity
  exact mul_le_mul s.el (term_le p s.bl _) (expTerm_nonneg p _) (exp_pos _).le

lemma kUpper (i : ℕ) (hi : 5 ≤ i) (T : Plan a b L) : T.z (i+1) ≤ seriesCap t i := by
  refine (above T s.regular hi).trans ?_
  unfold seriesCap upper lower major
  have t1 := s.kL (2*i-2)
  have t2 := s.kL (2*i)
  unfold P at t1 t2
  linarith [s.kL (i+1),s.kQ i,s.kR i]

lemma r3_low (T : Plan a b L) : 495/1000*t^3 ≤ r3 a b T.z := by
  rw [r3]
  exact (third_poly s.one s.top).trans
    (sub_le_sub (s.kR 3) (add_le_add (add_le_add (s.kUpper 5 le_rfl T)
      (s.kUpper 6 (by decide) T)) (s.kUpper 7 (by decide) T)))

lemma r4_low (T : Plan a b L) : 23/100*t^3 ≤ r4 a b T.z :=
  (fourth_poly s.one s.top).trans (sub_le_sub (s.kR 4) ((T.bound 9).trans (s.kL 9)))

lemma q4_low (T : Plan a b L) : 1/5 ≤ q4 a b T.z := by
  have h := mul_le_mul s.loF (term_le (by norm_num) s.loA 4)
    (expTerm_nonneg (by norm_num) _) (exp_pos _).le
  have p := term_le s.pl.le s.l1 7
  refine le_trans ?_ (sub_le_sub h ((T.bound 7).trans p))
  norm_num [expTerm,Nat.factorial]

lemma t32_nonneg (T : Plan a b L) : 0 ≤ t32 a b T.z := by
  have h := s.pos
  have q : Q a b 4 ≤ _ := mul_le_mul s.fu (term_le s.pa.le s.au 4)
    (expTerm_nonneg s.pa.le _) ((exp_pos _).le.trans s.fu)
  have r : Q b a 4 ≤ _ := mul_le_mul s.eu (term_le s.pb.le s.bu 4)
    (expTerm_nonneg s.pb.le _) ((exp_pos _).le.trans s.eu)
  have z : Q b a 4 + Q a b 4 ≤ P a b 5 :=
    (add_le_add r q).trans ((fifth_poly s.one s.top).trans (term_le (by positivity) s.loL 5))
  rw [t32,q4,r4]
  linarith [T.nonneg 7,T.nonneg 9]

end Strip

lemma Band.q3_low (s : Band a b t) (T : Plan a b L) : 1/4 ≤ q3 a b T.z := by
  have h := mul_le_mul s.hiE (term_le s.pb.le s.hiB 3)
    (expTerm_nonneg s.pb.le _) (by norm_num)
  have p := term_le (by norm_num) s.l0 4
  have v : 1/4 ≤ expTerm (257/100) 4 - 1/5 - 511/100*expTerm (115/100) 3 := by
    norm_num [expTerm,Nat.factorial]
  rw [q3,r3]
  exact v.trans (sub_le_sub (sub_le_sub p s.cap)
    ((sub_le_self _ (add_nonneg (add_nonneg (T.nonneg _) (T.nonneg _)) (T.nonneg _))).trans h))

end Minimum
end FinitePoissonSplitting
