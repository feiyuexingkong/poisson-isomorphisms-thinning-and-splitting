module

public import ThreePorts
public import FlatDecision

@[expose] public section

/-!
# Law of one output of a three-color row

For every prescribed list of positions the law on the selected cell
is a scalar times an iid sample law. The scalar contains the common
number of label permutations, which cancels after descent.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal
noncomputable section
namespace PoissonGroups
namespace Three

variable {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    {ν : Measure S} {ρ : Measure Y} {G : Set (S ≃ᵐ S)}
    {a b c : ℝ} {m n : ℕ}

def RowLaw (T : Plan a b c m) (ν : Measure S) (ρ : Measure Y) (p : Cell → ℕ)
    (F : Tuple S n → Cloud Y) :=
  ∀ U : Set (Cloud Y), MeasurableSet U →
    expTerm (a+(b+c)) n * (iid ν n).real (F ⁻¹' U) =
      ∑ j : T.Menu n, T.W j.val * (iid ρ (p j.val)).real (sample ⁻¹' U)

def fee (T : Plan a b c m) (j : T.Menu n) :=
  T.W j.val / (num n * expTerm (a+(b+c)) n)

variable {T : Plan a b c m}

lemma fee_pos (ha : 0 < a+(b+c)) (j : T.Menu n) : 0 < fee T j :=
  div_pos j.property.2 (mul_pos (num_pos n) (expTerm_pos ha n))

lemma total_fee (T : Plan a b c m) (ha : 0 < a+(b+c)) (n : ℕ) :
    ∑ j : T.Menu n, ∑ _ : Perm n, fee T j = 1 := by
  have hp := expTerm_pos ha n
  have nc := num_pos n
  simp only [fee,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
    ← Finset.sum_div,T.sum]
  change num n * (_ / _) = 1
  field_simp

variable [MeasurableEq S] [MeasurableEq Y] [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma large_output (ha : 0 < a+(b+c)) {D : Decision ν G n (T.Menu n)}
    (V : T.Menu n → Tuple S n → Output S) (mv : ∀ j, Measurable (V j))
    (p : Cell → ℕ) (r : Output S → Cloud Y) (mr : Measurable r)
    (f : ∀ j : T.Menu n, Tuple S n → Tuple Y (p j.val))
    (mf : ∀ j, Measurable (f j))
    (law : ∀ j, ((iid ν n).restrict (D.D j 1)).map (f j) =
      ENNReal.ofReal (fee T j) • iid ρ (p j.val))
    (eq : ∀ j x, r (V j x) = sample (f j x)) :
    RowLaw T ν ρ p (r ∘ D.select V intact) := by
  intro U mu
  have ms (k : ℕ) := (measurable_sample (S := Y) (n := k)) mu
  have e (j : T.Menu n) : ((iid ν n).restrict (D.D j 1)).real (V j ⁻¹' (r ⁻¹' U)) =
      fee T j * (iid ρ (p j.val)).real (sample ⁻¹' U) := by
    have ev : V j ⁻¹' (r ⁻¹' U) = f j ⁻¹' (sample ⁻¹' U) :=
      Set.ext fun x => show r (V j x) ∈ U ↔ sample (f j x) ∈ U by rw [eq]
    rw [ev,measureReal_def,← Measure.map_apply (mf j) (ms _),law,
      smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (fee_pos ha j).le]
    rfl
  rw [preimage_comp,D.select_law V intact (fun j => (mv j) (mr mu)),Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [e,fee]
  change _ * (num n * (_ / _ * _)) = _
  have hp := expTerm_pos ha n
  have nc := num_pos n
  field_simp

end Three
end PoissonGroups
