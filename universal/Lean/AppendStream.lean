module

public import SeedHeight

@[expose] public section

/-! # Concatenating a finite prefix with a fresh infinite record -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config Forest

def append (n : ℕ) (p : Stream × Stream) : Stream :=
  fun i => if i < n then p.1 i else p.2 (i-n)

theorem append_meas (n : ℕ) : Measurable (append n) :=
  Measurable.of_eval fun i => Measurable.ite (MeasurableSet.const _)
    ((measurable_pi_apply i).comp measurable_fst)
    ((measurable_pi_apply _).comp measurable_snd)

theorem append_mp (n : ℕ) :
    MeasurePreserving (append n) (streamLaw.prod streamLaw) streamLaw := by
  refine ⟨append_meas n,Measure.eq_infinitePi _ ?_⟩
  intro s B m
  let a := s.filter fun i => i < n
  let b := s.filter fun i => ¬ i < n
  let c := b.image fun i => i-n
  let D := fun j => B (j+n)
  have e (i : ℕ) (hi : i ∈ b) : D (i-n) = B i :=
    congrArg B (Nat.sub_add_cancel (not_lt.mp (Finset.mem_filter.mp hi).2))
  have h : append n ⁻¹' Set.pi (s : Set ℕ) B =
      Set.pi (a : Set ℕ) B ×ˢ Set.pi (c : Set ℕ) D := by
    ext p
    constructor
    · intro u
      constructor
      · intro i hi
        obtain ⟨f,l⟩ := Finset.mem_filter.mp hi
        simpa only [append,ite_eq_left l] using u i f
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨f,l⟩ := Finset.mem_filter.mp hi
      rw [e i hi]
      simpa only [append,ite_eq_right l] using u i f
    rintro ⟨u,v⟩ i hi
    dsimp [append]
    split
    · next l => exact u i (Finset.mem_filter.mpr ⟨hi,l⟩)
    · next l =>
      have k : i ∈ b := Finset.mem_filter.mpr ⟨hi,l⟩
      rw [← e i k]
      exact v _ (Finset.mem_image_of_mem _ k)
  have v : ∀ i ∈ c, MeasurableSet (D i) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [e i hi]
    exact m i (Finset.mem_filter.mp hi).1
  have inj : InjOn (fun i => i-n) (b : Set ℕ) := by
    intro i hi j hj eq
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    dsimp only at eq
    omega
  rw [Measure.map_apply (append_meas n) (MeasurableSet.pi s.countable_toSet m),h,Measure.prod_prod,
    streamLaw,Measure.infinitePi_pi _ (fun i hi => m i (Finset.mem_filter.mp hi).1),
    Measure.infinitePi_pi _ v,Finset.prod_image inj]
  rw [Finset.prod_congr rfl (show ∀ i ∈ b, unitLaw (D (i-n)) = unitLaw (B i)
    from fun i hi => congrArg unitLaw (e i hi))]
  exact Finset.prod_filter_mul_prod_filter_not _ _ _

end UniversalPoisson.Tree
