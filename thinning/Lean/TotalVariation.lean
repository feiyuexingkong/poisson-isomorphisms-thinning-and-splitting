module

public import PoissonUniversal

@[expose] public section

/-!
# Total variation and the optimization problems

Distances are defined as suprema over all measurable configuration
events, with the convention in the manuscript (no factor of two).
The optimization is over the original deterministic equivariant maps.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts

variable {X : Type*} [MeasurableSpace X]

def dist (μ ν : Measure X) : ℝ :=
  sSup {d : ℝ | ∃ A, MeasurableSet A ∧ |μ.real A - ν.real A| = d}

variable {μ ν ξ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma dist_nonneg : 0 ≤ dist μ ν := by
  exact Real.sSup_nonneg fun _ ⟨_,_,e⟩ => e ▸ abs_nonneg _

lemma abs_le_dist {A : Set X} (ma : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ dist μ ν := by
  refine le_csSup ⟨1,?_⟩ ⟨A,ma,rfl⟩
  rintro _ ⟨B,_,rfl⟩
  have p : 0 ≤ μ.real B := measureReal_nonneg
  have q : 0 ≤ ν.real B := measureReal_nonneg
  have u : μ.real B ≤ 1 := measureReal_le_one
  have v : ν.real B ≤ 1 := measureReal_le_one
  rw [abs_le]
  constructor <;> linarith

lemma test {A : Set X} (ma : MeasurableSet A) :
    μ.real A - ν.real A ≤ dist μ ν :=
  (le_abs_self _).trans (abs_le_dist ma)

lemma test_rev {A : Set X} (ma : MeasurableSet A) :
    ν.real A - μ.real A ≤ dist μ ν :=
  (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (abs_le_dist ma))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma dist_le {d : ℝ} (h : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ d) :
    dist μ ν ≤ d := by
  refine csSup_le ⟨_,∅,MeasurableSet.empty,rfl⟩ ?_
  rintro _ ⟨A,m,rfl⟩
  exact h A m

lemma dist_le_one_side {d : ℝ} (h : ∀ A, MeasurableSet A → μ.real A - ν.real A ≤ d) :
    dist μ ν ≤ d := by
  apply dist_le
  intro A m
  have hc := h _ m.compl
  rw [measureReal_compl m,measureReal_compl m,
    show μ.real univ = 1 by simp [Measure.real],
    show ν.real univ = 1 by simp [Measure.real]] at hc
  exact abs_le.mpr ⟨by linarith,h _ m⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
@[simp] lemma dist_self (μ : Measure X) : dist μ μ = 0 :=
  le_antisymm (dist_le fun _ _ => by simp) dist_nonneg

lemma triangle (μ ν ξ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    dist μ ξ ≤ dist μ ν + dist ν ξ := by
  refine dist_le fun A m => ?_
  exact (abs_sub_le _ (ν.real A) _).trans (add_le_add (abs_le_dist m) (abs_le_dist m))

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {η : Measure S} [IsProbabilityMeasure η] [NullSingletonClass η]
variable {p q : Counts.Seq} {G : Set (S ≃ᵐ S)} {T : Cloud S → Cloud S}

def loss (η : Measure S) (p q : Counts.Seq) (T : Cloud S → Cloud S) :=
  dist ((process η p).map T) (process η q)

def best (η : Measure S) (G : Set (S ≃ᵐ S)) (p q : Counts.Seq) :=
  sInf {d : ℝ | ∃ T, Thinning G T ∧ loss η p q T = d}

omit [StandardBorelSpace S] [IsProbabilityMeasure η] [NullSingletonClass η] in
lemma best_le (ht : Thinning G T) : best η G p q ≤ loss η p q T := by
  refine csInf_le ⟨0,?_⟩ ⟨T,ht,rfl⟩
  rintro _ ⟨_,_,rfl⟩
  exact dist_nonneg

omit [StandardBorelSpace S] [IsProbabilityMeasure η] [NullSingletonClass η] in
lemma le_best {d : ℝ} (h : ∀ T, Thinning G T → d ≤ loss η p q T) :
    d ≤ best η G p q := by
  refine le_csInf ⟨_,_,Thinning.erase,rfl⟩ ?_
  rintro _ ⟨T,ht,rfl⟩
  exact h T ht

omit [NullSingletonClass η] in
lemma out_prob (η : Measure S) [IsProbabilityMeasure η] (hp : Law p) (ht : Thinning G T) :
    IsProbabilityMeasure ((process η p).map T) :=
  (Measure.isProbabilityMeasure_map_iff ht.meas.aemeasurable).mpr (process_probability η hp)

omit [NullSingletonClass η] in
lemma test_loss (hp : Law p) (hq : Law q) (ht : Thinning G T)
    {A : Set (Cloud S)} (ma : MeasurableSet A) :
    (process η p).real (T ⁻¹' A) - (process η q).real A ≤ loss η p q T := by
  have h := out_prob η hp ht
  have h' := process_probability η hq
  have e := test (μ := (process η p).map T) (ν := process η q) ma
  rw [measureReal_def,Measure.map_apply ht.meas ma] at e
  exact e

omit [NullSingletonClass η] in
lemma loss_le (hp : Law p) (hq : Law q) (ht : Thinning G T) {d : ℝ}
    (h : ∀ A, MeasurableSet A →
      (process η p).real (T ⁻¹' A) - (process η q).real A ≤ d) :
    loss η p q T ≤ d := by
  have k := out_prob η hp ht
  have k' := process_probability η hq
  apply dist_le_one_side
  intro A ma
  rw [measureReal_def,Measure.map_apply ht.meas ma]
  exact h A ma

def kept (T : Cloud S → Cloud S) := {x : S | T (Pair.single x) = Pair.single x}

lemma kept_meas (ht : Thinning G T) : MeasurableSet (kept T) :=
  measurableSet_eq_fun (ht.meas.comp Pair.measurable_single) Pair.measurable_single

omit [StandardBorelSpace S] in
lemma kept_stable (ht : Thinning G T) (g : S ≃ᵐ S) (hg : g ∈ G) (x : S) :
    g x ∈ kept T ↔ x ∈ kept T := by
  simp only [kept,mem_ofPred_eq,← Pair.move_single,ht.equiv g hg,(Pair.move_inj g).eq_iff]

def Constant (η : Measure S) (T : Cloud S → Cloud S) :=
  η.real (kept T) = 0 ∨ η.real (kept T) = 1

def Ergodic (η : Measure S) (G : Set (S ≃ᵐ S)) :=
  ∀ A, MeasurableSet A → (∀ g ∈ G, ∀ x, g x ∈ A ↔ x ∈ A) →
    η.real A = 0 ∨ η.real A = 1

omit [IsProbabilityMeasure η] [NullSingletonClass η] in
lemma constant_of_ergodic (he : Ergodic η G) (ht : Thinning G T) : Constant η T :=
  he _ (kept_meas ht) (kept_stable ht)

omit [StandardBorelSpace S] [NullSingletonClass η] in
lemma ergodic_of_transitive (η : Measure S) [IsProbabilityMeasure η]
    (h : ∀ x y : S, x ≠ y → ∃ g ∈ G, g x = y) : Ergodic η G := by
  intro A _ stable
  rcases A.eq_empty_or_nonempty with e|⟨x,hx⟩
  · left
    rw [e]
    simp
  right
  have e : A = univ := by
    apply Set.eq_univ_of_forall
    intro y
    by_cases hy : x = y
    · rwa [← hy]
    obtain ⟨g,hg,rfl⟩ := h x y hy
    exact (stable _ hg _).mpr hx
  simp [e,Measure.real]

end TV
end EquivariantThinning
