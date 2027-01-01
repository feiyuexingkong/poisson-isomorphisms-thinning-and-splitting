module

public import MixedHole

@[expose] public section

/-! # Three specified heights and exclusion of all other high survivors -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

variable {s q : ℝ} {a b c : ℕ}

def tickets (s q : ℝ) (a b c : ℕ) (D : Finset ℕ) : Set (ℕ → ℝ) :=
  {u | u a < s ∧ u b ∈ Ico s q ∧ u c ∈ Ico s q ∧ ∀ i ∈ D, q ≤ u i}

theorem seed_half {s : ℝ} (h : s ≤ 1) :
    unitLaw (Iio s) = ENNReal.ofReal s := by
  rw [measure_congr (Iio_ae_eq_Iic (μ := unitLaw)),unit_cdf h]

theorem seed_band (l : 0 ≤ s) (h : s ≤ q) (b : q ≤ 1) :
    unitLaw (Ico s q) = ENNReal.ofReal (q-s) := by
  have e : Ico s q = Iio q \ Iio s := by ext; simp
  rw [e,measure_sdiff (Iio_subset_Iio h) measurableSet_Iio.nullMeasurableSet
    (measure_ne_top _ _),seed_half b,seed_half (h.trans b),ENNReal.ofReal_sub _ l]

theorem seed_rest (l : 0 ≤ q) (h : q ≤ 1) :
    unitLaw (Ici q) = ENNReal.ofReal (1-q) := by
  rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),
    measure_univ,seed_half h,ENNReal.ofReal_sub _ l,ENNReal.ofReal_one]

theorem ticket_cost (D : Finset ℕ) (na : a ∉ D) (nb : b ∉ D) (nc : c ∉ D)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (l : 0 < s) (h : 2*s ≤ q) (u : q ≤ 1) (low : D.card*q ≤ 1/2) :
    ENNReal.ofReal (s^3/2) ≤ seeds ℕ (tickets s q a b c D) := by
  let A := fun i => if i = a then Iio s else if i = b ∨ i = c then Ico s q else Ici q
  let I := insert a (insert b (insert c D))
  have m (i : ℕ) : MeasurableSet (A i) := by
    unfold A
    split_ifs
    · exact measurableSet_Iio
    · exact measurableSet_Ico
    · exact measurableSet_Ici
  have e (i : ℕ) (hi : i ∈ D) : A i = Ici q := by
    have x : i ≠ a := by rintro rfl; contradiction
    have y : i ≠ b := by rintro rfl; contradiction
    have z : i ≠ c := by rintro rfl; contradiction
    simp [A,x,y,z]
  have f : A a = Iio s := by simp [A]
  have g : A b = Ico s q := by simp [A,Ne.symm ab]
  have k : A c = Ico s q := by simp [A,Ne.symm ac]
  have sub : Set.pi (I : Set ℕ) A ⊆ tickets s q a b c D := by
    intro v hv
    refine ⟨show v a ∈ Iio s from f ▸ hv a (by simp [I]),g ▸ hv b (by simp [I]),k ▸ hv c (by simp [I]),?_⟩
    exact fun i hi => show v i ∈ Ici q from e i hi ▸ hv i (by simp [I,hi])
  refine le_trans ?_ (measure_mono sub)
  have v : s ≤ q := by linarith
  have q0 := l.le.trans v
  have y : ∏ i ∈ D, unitLaw (A i) = ENNReal.ofReal (1-q)^D.card := by
    simp [Finset.prod_congr rfl (fun i (hi : i ∈ D) => congrArg unitLaw (e i hi)),seed_rest q0 u]
  rw [seeds,Measure.infinitePi_pi _ (fun i _ => m i)]
  unfold I
  rw [Finset.prod_insert (by simp [ab,ac,na]),Finset.prod_insert (by simp [bc,nb]),
    Finset.prod_insert nc,y,f,g,k,seed_half (v.trans u),seed_band l.le v u,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr u),← ENNReal.ofReal_mul (sub_nonneg.mpr v),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr v),← ENNReal.ofReal_mul l.le]
  apply ENNReal.ofReal_le_ofReal
  have low' : 1/2 ≤ (1-q)^D.card := by
    rw [sub_eq_add_neg]
    exact le_trans (by linarith) (one_add_mul_le_pow (by linarith : -2 ≤ -q) D.card)
  calc
    _ = s*(s*(s*(1/2))) := by ring
    _ ≤ _ := by
      have : s ≤ q-s := by linarith
      gcongr

end UniversalPoisson.Levels
