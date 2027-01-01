module

public import LowerEndpoints

@[expose] public section

/-!
# The interval union, strict gaps and the parity of the final endpoint
-/
open Real Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Bands
open Counts TV

variable {a b x v : ℝ}

variable {m k : ℕ}

def intervals (m : ℕ) (a : ℝ) :=
  ⋃ k : Fin ((m+1)/2), Icc (lower m a k) (upper m a k)

lemma band_iff (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) (hb : 0 ≤ b) (v : b < a)
    (hk : 2*k < m) :
    inequalities m a b k ↔ b ∈ Icc (lower m a k) (upper m a k) := by
  have g : b ∈ Icc 0 (1:ℝ) := ⟨hb,by linarith only [small hm l,v]⟩
  obtain ⟨u,e⟩ := lower_spec hm ha l hk
  rw [mem_Icc,le_upper_iff hm ha hk,← monotone_p1.le_iff_le u g]
  change _ ↔ pois (lower m a k) 1 ≤ pois b 1 ∧ _
  rw [e]
  rfl

lemma intervals_iff (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) :
    b ∈ intervals m a ↔ b ∈ Ico 0 a ∧ test m a b := by
  unfold intervals
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨k,q⟩,h⟩
    have hk : 2*k < m := by omega
    have p := (lower_spec hm ha l hk).1.1.trans h.1
    have u := (h.2.trans (upper_le hm ha hk)).trans_lt (U_lt_self ha)
    exact ⟨⟨p,u⟩,k,hk,(band_iff hm ha l p u hk).mpr h⟩
  · rintro ⟨⟨p,u⟩,k,hk,h⟩
    exact ⟨⟨k,by omega⟩,(band_iff hm ha l p u hk).mp h⟩

theorem interval_properties (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) :
    (∀ k : Fin ((m+1)/2), lower m a k < upper m a k) ∧
    (∀ i j : Fin ((m+1)/2), i < j → upper m a i < lower m a j) ∧
    IsGreatest (intervals m a) (upper m a ((m-1)/2)) ∧
    (upper m a ((m-1)/2) = U a ↔ Odd m) := by
  have k : 2*((m-1)/2) < m := by omega
  refine ⟨fun i => strict_endpoints hm ha l (by omega),
    fun i j e => separated hm ha l e (by omega),⟨?_,?_⟩,?_⟩
  · exact mem_iUnion.mpr ⟨⟨(m-1)/2,by omega⟩,(strict_endpoints hm ha l k).le,le_rfl⟩
  · intro b p
    obtain ⟨i,h⟩ := mem_iUnion.mp p
    rcases lt_or_eq_of_le (show i.val ≤ (m-1)/2 by omega) with v|v
    · exact h.2.trans ((separated hm ha l v k).le.trans (strict_endpoints hm ha l k).le)
    · exact h.2.trans_eq (by rw [v])
  · rw [upper_top_iff hm ha k]
    constructor
    · intro p
      exact ⟨(m-1)/2,p.symm⟩
    · rintro ⟨i,hi⟩
      omega

end Tori.Bands
end EquivariantThinning
