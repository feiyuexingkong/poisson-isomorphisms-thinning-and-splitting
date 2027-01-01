module

public import ReductionLength

@[expose] public section

/-!
# Common denominators for rational inputs
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
open TV Counts

namespace StarData

variable {K : Type*} [Fintype K] (D : StarData K)

structure Encoding where
  num : Idx K → ℕ
  den : Idx K → ℕ
  pos : ∀ i, 0 < den i
  spec : ∀ i, D.w i = (num i : ℝ) / den i

namespace Encoding

variable {D} (e : D.Encoding)

def denom := ∏ i, e.den i

lemma denom_pos : 0 < e.denom := Finset.prod_pos fun i _ => e.pos i

def scaled (i : Idx K) := e.num i * (e.denom / e.den i)

lemma scaled_real (i) : (e.scaled i : ℝ) = e.denom * D.w i := by
  have a : e.den i ∣ e.denom := Finset.dvd_prod_of_mem e.den (Finset.mem_univ _)
  have h : (0:ℝ) < e.den i := by exact_mod_cast e.pos i
  rw [scaled,Nat.cast_mul,e.spec,← mul_div_assoc,eq_div_iff h.ne',mul_assoc,← Nat.cast_mul,
    Nat.div_mul_cancel a,mul_comm]

lemma scaled_pos (i) : 0 < e.scaled i := by
  have a : (0:ℝ) < e.scaled i := by
    rw [e.scaled_real]
    exact mul_pos (by exact_mod_cast e.denom_pos) (D.pos _)
  exact_mod_cast a

def integer : IntegerStar K where
  a := e.scaled none
  b i := e.scaled (leaf i)
  c := e.scaled (some none)
  ha := e.scaled_pos _
  hb _ := e.scaled_pos _
  hc := e.scaled_pos _

lemma den_integer : e.integer.den = e.denom := by
  have p : (↑e.integer.den : ℝ) = e.denom := by
    simp only [IntegerStar.den,integer,Nat.cast_add,Nat.cast_sum,e.scaled_real,← Finset.mul_sum]
    change e.denom * D.a + e.denom * (∑ i, D.b i) + e.denom * D.c = (e.denom:ℝ)
    rw [← mul_add,← mul_add,D.sum,mul_one]
  exact_mod_cast p

lemma data_integer : e.integer.data = D := by
  have h : (0:ℝ) < e.denom := by exact_mod_cast e.denom_pos
  have q (i) : (e.scaled i : ℝ) / e.integer.den = D.w i := by
    rw [e.den_integer,e.scaled_real,mul_div_cancel_left₀ _ h.ne']
  have u : ∀ (A B : StarData K), A.a = B.a → A.b = B.b → A.c = B.c → A = B := by
    rintro ⟨a,b,c,h1,h2,h3,h4⟩ ⟨a',b',c',h1',h2',h3',h4'⟩
    simp
    exact fun x y z => ⟨x,y,z⟩
  exact u _ _ (q none) (funext fun i => q (leaf i)) (q (some none))

end Encoding

end StarData
end Tori
end EquivariantThinning
