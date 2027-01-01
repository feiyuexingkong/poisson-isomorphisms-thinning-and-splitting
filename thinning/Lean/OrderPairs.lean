module

public import OrderCloud

@[expose] public section

/-!
# Ordering two points when the pair obstruction vanishes
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Ordering
open Cube

variable {S : Type*} [MeasurableSpace S] {n : ℕ}
variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)}
variable {E : P n → Set (Fin n → S)} {v : (Fin n → S) → ℝ}

lemma perm_two (π : P 2) : π = 1 ∨ π = Equiv.swap 0 1 := by
  have d := π.injective.ne (by decide : (0:Fin 2) ≠ 1)
  have e : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by omega
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl (Equiv.ext (by simp [Fin.forall_fin_two,a,b]))
  · exact Or.inr (Equiv.ext (by simp [Fin.forall_fin_two,a,b]))

lemma pair_domain (hz : tau ν G = 0) : ∃ E : Set (Fin 2 → S), Domain ν G E := by
  obtain ⟨A,h⟩ := maximal_exists ν G
  let E := {x : Fin 2 → S | (x 0,x 1) ∈ A}
  have sw (x : Fin 2 → S) : perm (Equiv.swap 0 1) x ∈ E ↔ (x 1,x 0) ∈ A := by
    simp [E,perm]
  have r := h.1.2.2
  refine ⟨E,h.1.1.preimage ((measurable_pi_apply _).prodMk (measurable_pi_apply _)),
    fun g hg x => h.1.2.1 g hg _ _,?_,?_,?_⟩
  · intro x hx
    have q : x 0 ≠ x 1 := by
      intro e
      apply r _ _ hx
      change (x 0,x 1) ∈ A at hx
      rw [e] at hx
      rwa [e]
    change ∀ ⦃u v : Fin 2⦄, x u = x v → u = v
    simp [Fin.forall_fin_two,q,q.symm]
  · intro x π ρ a b
    rcases perm_two π with rfl|rfl <;> rcases perm_two ρ with rfl|rfl
    · rfl
    · exact (r _ _ a ((sw _).mp b)).elim
    · exact (r _ _ b ((sw _).mp a)).elim
    · rfl
  · rw [tau_maximal h,measureReal_eq_zero_iff] at hz
    have t : ∀ᵐ p ∂ν.prod ν, p ∈ covered A := ae_iff.mpr hz
    filter_upwards [(mp_pair ν (by decide : (0:Fin 2) ≠ 1)).quasiMeasurePreserving.ae t]
      with x hx
    rcases hx with e|e
    · exact ⟨1,e⟩
    · exact ⟨_,(sw _).mpr e⟩

variable [StandardBorelSpace S] [NullSingletonClass ν]

theorem order_if_unblocked (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G) (hz : tau ν G = 0) (hn : 2 ≤ n) :
    Nonempty (Ordered ν G n) := by
  rcases hn.eq_or_lt with rfl|h
  · obtain ⟨F,hf⟩ := pair_domain hz
    obtain ⟨r,mr,dr,_,ir⟩ := hd
    obtain ⟨_,_,o⟩ := order_of_domain hf (cuts_of_pair hG mr dr ir)
    exact o.unordered (by decide)
  exact order_on_cloud hG hd h

end Ordering
end EquivariantThinning
