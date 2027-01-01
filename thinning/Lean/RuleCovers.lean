module

public import StablePoissonLaw

@[expose] public section

/-!
# Countable approximations of rules via finitely many separating events
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical ENNReal Topology symmDiff
noncomputable section
namespace EquivariantThinning.Retention

open MeasurableSpace Counts

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  {G : Set (S ≃ᵐ S)} {𝒜 : Set (Set (Cloud S))}
  {μ : Measure (Cloud S)} {ν : Measure S} {a b : ℝ}
  {f g : Cloud S → Cloud S}

abbrev Stage (𝒜 : Set (Set (Cloud S))) (n : ℕ) := Fin n → 𝒜

def close (μ : Measure (Cloud S)) {n : ℕ} (v : Stage 𝒜 n)
    (f : Cloud S → Cloud S) :=
  ∀ j : Fin n, μ (query f j ∆ (v j).val) ≤ ENNReal.ofReal (radius n)

lemma approximate [IsFiniteMeasure μ] (d : μ.MeasureDense 𝒜) (n : ℕ)
    (h : Measurable f) : ∃ v : Stage 𝒜 n, close μ v f := by
  have e (j : Fin n) := d.approx (query f j)
    (h (measurableSet_natGeneratingSequence j)) (measure_ne_top _ _) _ (radius_pos n)
  choose s p q using e
  exact ⟨fun j => ⟨s j,p j⟩,fun j => (q j).le⟩

lemma compare {n : ℕ} {v : Stage 𝒜 n} (p : close μ v f) (q : close μ v g)
    (j : ℕ) (hj : j < n) :
    μ (query f j ∆ query g j) ≤ ENNReal.ofReal (2 * radius n) := by
  let i := (⟨j,hj⟩ : Fin n)
  rw [two_mul,ENNReal.ofReal_add (radius_pos n).le (radius_pos n).le]
  refine (measure_symmDiff_le _ (v i).val _).trans (add_le_add (p i) ?_)
  rw [symmDiff_comm]
  exact q i

def layer (ν : Measure S) (G : Set (S ≃ᵐ S)) (a : ℝ)
    (n : ℕ) (v : Stage 𝒜 n) (w : Stage 𝒜 (n+1)) :=
  {b ∈ Ico 0 a | ∃ f, Thinning G f ∧ (process ν (pois a)).map f = process ν (pois b) ∧
    close (process ν (pois a)) v f ∧ close (process ν (pois a)) w f}

lemma branch_limit [IsProbabilityMeasure ν] (ha : 0 ≤ a) (hb : 0 ≤ b)
    {d : ∀ n, Stage 𝒜 n} (h : ∀ n, b ∈ closure (layer ν G a n (d n) (d (n+1)))) :
    Feasible ν G (pois a) (pois b) := by
  have r (n : ℕ) := Metric.mem_closure_iff.mp (h n) _ (radius_pos n)
  choose u e l using r
  choose T t p x y using fun n => (e n).2
  refine ⟨settle T,settle_thinning t,settle_law ha hb t ?_ (fun n => (e n).1.1) p l⟩
  exact stable_ae t (fun n j hj => compare (y n) (x (n+1)) j (Nat.lt_succ_of_le hj))

end EquivariantThinning.Retention
