module

public import PairConstruct

@[expose] public section

/-!
# Reading a label decision from a pair rule

A single orbit admits a single decision. Every cut event on the label
outputs pulls back to a measurable event of configurations.
-/
open Set Filter MeasureTheory IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open TV Pair

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

def destination (C : Cloud S) :=
  if h : ∃ x, C = single x then some (F.label h.choose) else none

lemma destination_single (x : S) : F.destination (single x) = some (F.label x) := by
  have h : ∃ y, single x = single y := ⟨x,rfl⟩
  rw [destination,dite_eq_left h,← single_inj h.choose_spec]

lemma destination_other {C : Cloud S} (h : C.card ≠ 1) : F.destination C = none := by
  have a : ¬∃ x, C = single x := by rintro ⟨x,rfl⟩; exact h (card_single _)
  rw [destination,dite_eq_right a]

lemma destination_stable {g : S ≃ᵐ S} (hg : g ∈ F.G) (C : Cloud S) :
    F.destination (C.move g) = F.destination C := by
  by_cases h : ∃ x, C = single x
  · obtain ⟨x,rfl⟩ := h
    rw [move_single,destination_single,destination_single,F.stable g hg]
  · have b : ¬∃ x, C.move g = single x := by
      rintro ⟨x,hx⟩
      exact h ⟨g.symm x,move_inj g (by rw [move_single,g.apply_symm_apply,hx])⟩
    rw [destination,destination,dite_eq_right b,dite_eq_right h]

def observed (B : Finset (Option I)) := {C | F.destination C ∈ B}

lemma label_set (U : Set I) : MeasurableSet (F.label ⁻¹' U) := by
  have e : F.label ⁻¹' U = ⋃ i ∈ U, {x | F.label x = i} := by ext; simp
  rw [e]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => F.fibre i

lemma observed_meas (B : Finset (Option I)) : MeasurableSet (F.observed B) := by
  let U := {i | some i ∈ B}
  have e : F.observed B =
      if none ∈ B then (onPoints (F.label ⁻¹' Uᶜ))ᶜ else onPoints (F.label ⁻¹' U) := by
    ext C
    by_cases h : C.card = 1
    · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show C.pts.card = 1 from h)
      have ex : C = single x := Cloud.ext hx
      rw [ex]
      split <;> simp [U,observed,destination_single]
    · split <;> rename_i p <;> simp [observed,destination_other F h,onPoints,h,p]
  rw [e]
  split
  · exact (points_meas (F.label_set _)).compl
  · exact points_meas (F.label_set _)

lemma preimage_observed (B : Finset (Option I)) :
    single ⁻¹' F.observed B = {x | some (F.label x) ∈ B} := by
  ext x
  simp [observed,destination_single]

lemma observed_one [MeasurableEq S] (B : Finset (Option I)) :
    pointProb F.law 1 (F.observed B) = ∑ i, if some i ∈ B then F.w i else 0 := by
  rw [pointProb_one F.law (F.observed_meas B),F.law_real
    ((F.observed_meas B).preimage measurable_single),F.preimage_observed]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : {x | some (F.label x) ∈ B} =ᵐ[F.comp i] {_x : S | some i ∈ B} := by
    filter_upwards [F.support i] with x hx
    simp [hx]
  rw [measureReal_congr e]
  by_cases h : some i ∈ B <;> simp [h,Measure.real]

variable [StandardBorelSpace S] {t : ℝ}

lemma observed_binary (B : Finset (Option I)) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (process F.law (binary t)).real (F.observed B) = ∑ z ∈ B, F.demand t z := by
  have m := F.observed_meas B
  rw [binary_prob F.law lo hi m,F.observed_one,pointProb_zero (n := 2)]
  have eq : ∑ z ∈ B, F.demand t z = ∑ z, if z ∈ B then F.demand t z else 0 := by
    rw [Finset.sum_ite_mem,Finset.univ_inter]
  rw [eq,Fintype.sum_option]
  have e : F.destination ∅ = none := F.destination_other (by simp)
  by_cases h : none ∈ B <;> simp [observed,e,h,demand,Measure.real,Finset.mul_sum,mul_ite]

variable {F} {f : LabelRule S 2}

def read (F : Family I S) (f : LabelRule S 2) (x y : S) :=
  F.destination (f (Cube.duo (x,y)))

omit [StandardBorelSpace S] in
lemma incident_read (h : PairOutput F.G f) (x y : S) :
    incident (F.label x) (F.label y) (F.read f x y) := by
  let u := Cube.duo (x,y)
  by_cases p : ∃ z, f u = single z
  · obtain ⟨z,hz⟩ := p
    have m : z ∈ (sample u).pts := h.1.sub u (by rw [hz]; exact mem_single.mpr rfl)
    have a : Function.Injective u := by
      by_contra k
      simp [sample,k] at m
    have e := (mem_sample a).mp m
    rw [Fin.exists_fin_two] at e
    change x = z ∨ y = z at e
    change incident _ _ (F.destination (f u))
    rw [hz,F.destination_single]
    rcases e with rfl|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · exact Or.inl (dite_eq_right p)

omit [StandardBorelSpace S] in
lemma read_symm (h : PairOutput F.G f) (x y : S) : F.read f x y = F.read f y x := by
  have e : perm (Equiv.swap (0 : Fin 2) 1) (Cube.duo (x,y)) = Cube.duo (y,x) := by
    apply MeasurableEquiv.finTwoArrow.injective
    change ((Cube.duo (x,y)) (Equiv.swap (0:Fin 2) 1 0),
      (Cube.duo (x,y)) (Equiv.swap (0:Fin 2) 1 1)) = _
    rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
    rfl
  rw [read,read,← e,h.1.labels]

omit [StandardBorelSpace S] in
lemma read_orbit (h : PairOutput F.G f) {x y x' y' : S}
    (p : F.edge (F.label x) (F.label y)) (a : F.label x' = F.label x)
    (b : F.label y' = F.label y) : F.read f x' y' = F.read f x y := by
  obtain ⟨g,hg,rfl,rfl⟩ := F.orbit x y x' y' p a b
  rw [read,read,Cube.duo_move]
  change F.destination (f (g ∘ Cube.duo (x,y))) = _
  rw [h.1.equiv g hg,F.destination_stable hg]

omit [StandardBorelSpace S] in
lemma read_decisions (h : PairOutput F.G f) :
    ∃ d, F.Good d ∧ ∀ x y,
      F.Allowed d (F.label x,F.label y) (F.read f x y) := by
  choose r hr using F.label_exists
  refine ⟨fun i j => F.read f (r i) (r j),?_,?_⟩
  · intro i j _
    exact ⟨by simpa only [hr] using incident_read h (r i) (r j),read_symm h _ _⟩
  · intro x y
    unfold Allowed
    split
    · rename_i p
      exact (read_orbit h p (hr _) (hr _)).symm
    · exact incident_read h x y

end Family
end Tori
end EquivariantThinning
