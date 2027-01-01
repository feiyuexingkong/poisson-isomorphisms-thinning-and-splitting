module

public import Marked
public import Ports
public import PoissonCounts

@[expose] public section

/-!
# Lower bounds for prediction in a finite window

The random variables in this file are the restrictions to the window.
The parameters a and b are the rates multiplied by the window volume.
All choices of a measurable predictor are quantified, including joint
predictors. No equivariance or independence of the outputs is assumed.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Marked

variable {Ω S M : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace M]
  [StandardBorelSpace S] [StandardBorelSpace M]
  {ν : Measure S} {ρ : Measure M} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  [NullSingletonClass ν] [NullSingletonClass ρ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {a b : ℝ}
  {X : Ω → Cloud S} {A B : Ω → Cloud (S × M)}

structure WindowLaw (μ : Measure Ω) (ν : Measure S) (ρ : Measure M) (a b : ℝ)
    (X : Ω → Cloud S) (A B : Ω → Cloud (S × M)) : Prop where
  input : MeasurePreserving X μ (process ν (a+b))
  left : MeasurePreserving A μ (process (ν.prod ρ) a)
  right : MeasurePreserving B μ (process (ν.prod ρ) b)
  split : ∀ᵐ w ∂μ, Allocated (X w) (erase (A w)) (erase (B w))

def error {Y : Type*} (μ : Measure Ω) (X : Ω → Cloud S) (T : Ω → Y) (f : Cloud S → Y) :=
  μ.real {w | f (X w) ≠ T w}

def risk {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Ω) (X : Ω → Cloud S) (T : Ω → Y) :=
  sInf {r : ℝ | ∃ f : Cloud S → Y, Measurable f ∧ r = error μ X T f}

omit [StandardBorelSpace S] [IsProbabilityMeasure μ] in
lemma risk_ge {Y : Type*} [MeasurableSpace Y] [Nonempty Y] (T : Ω → Y)
    {r : ℝ} (h : ∀ f, Measurable f → r ≤ error μ X T f) : r ≤ risk μ X T := by
  apply le_csInf
  · obtain ⟨y⟩ : Nonempty Y := inferInstance
    exact ⟨_,fun _ => y,measurable_const,rfl⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact h f hf

def blank {Y : Type*} (f : Ω → Cloud Y) := f ⁻¹' {∅}

omit [IsProbabilityMeasure μ] in
lemma blank_prob {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    {κ : Measure Y} [IsProbabilityMeasure κ] [NullSingletonClass κ]
    {f : Ω → Cloud Y} (hf : MeasurePreserving f μ (process κ a)) :
    μ.real (blank f) = Real.exp (-a) := by
  have e : ({∅} : Set (Cloud Y)) = Cloud.card ⁻¹' {0} := by
    ext c
    simp [card_zero]
  rw [measureReal_def,blank,← Measure.map_apply hf.measurable (measurableSet_singleton _),
    hf.map_eq,e,process_card,expTerm_zero,mul_one,ENNReal.toReal_ofReal (Real.exp_pos _).le]

omit [MeasurableSpace S] [MeasurableSpace M] [StandardBorelSpace S] [StandardBorelSpace M] in
lemma alone {x : Cloud S} {a b : Cloud (S × M)}
    (h : Allocated x (erase a) (erase b)) (hb : b = ∅) : x = erase a := by
  subst b
  ext z
  simpa using (h z).1

omit [MeasurableSpace S] [MeasurableSpace M] [StandardBorelSpace S] [StandardBorelSpace M] in
lemma swap_part {x : Cloud S} {a b : Cloud (S × M)}
    (h : Allocated x (erase a) (erase b)) : Allocated x (erase b) (erase a) := by
  intro z
  have := h z
  tauto

lemma real_mono {U V : Set Ω} (h : U ≤ᵐ[μ] V) : μ.real U ≤ μ.real V :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

namespace WindowLaw
variable (h : WindowLaw μ ν ρ a b X A B)
include h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  [NullSingletonClass ν] [NullSingletonClass ρ]
  [StandardBorelSpace S] [StandardBorelSpace M] in
lemma swap : WindowLaw μ ν ρ b a X B A := by
  refine ⟨by rw [add_comm]; exact h.input,h.right,h.left,?_⟩
  filter_upwards [h.split] with _ hp using swap_part hp

omit [IsProbabilityMeasure μ] in
lemma fail {f : Cloud S → Cloud (S × M)} (hf : Measurable f) :
    ∀ᵐ w ∂μ, w ∈ blank B → w ∈ blank X ∨ f (X w) ≠ A w := by
  filter_upwards [h.split,h.left.quasiMeasurePreserving.ae (unpredictable ν ρ hf a)] with w hp hn
  intro hw
  have e := alone hp hw
  by_cases h0 : A w = ∅
  · exact Or.inl (e.trans (by rw [h0,erase_empty]))
  · exact Or.inr (by rw [e]; exact hn h0)

lemma lower_left : Real.exp (-b) - Real.exp (-(a+b)) ≤ risk μ X A := by
  have : Nonempty (Cloud (S × M)) := ⟨∅⟩
  apply risk_ge
  intro f hf
  have le : μ.real (blank B) ≤ μ.real (blank X ∪ {w | f (X w) ≠ A w}) :=
    real_mono (h.fail hf)
  have le' := le.trans (measureReal_union_le _ _)
  rw [blank_prob h.right,blank_prob h.input] at le'
  unfold error
  linarith

lemma lower_joint :
    Real.exp (-b) + Real.exp (-a) - 2 * Real.exp (-(a+b)) ≤
      risk μ X (fun w => (A w,B w)) := by
  have : Nonempty (Cloud (S × M)) := ⟨∅⟩
  apply risk_ge
  intro f hf
  let D := {w | f (X w) ≠ (A w,B w)}
  have le : μ.real (blank B ∪ blank A) ≤ μ.real (blank X ∪ D) := by
    apply real_mono
    filter_upwards [h.fail (measurable_fst.comp hf),h.swap.fail (measurable_snd.comp hf)]
      with w h1 h2
    rintro (hb|ha)
    · rcases h1 hb with hx|he
      · exact Or.inl hx
      exact Or.inr fun eq => he (congrArg Prod.fst eq)
    · rcases h2 ha with hx|he
      · exact Or.inl hx
      exact Or.inr fun eq => he (congrArg Prod.snd eq)
  have inter : μ.real (blank B ∩ blank A) ≤ μ.real (blank X) := by
    apply real_mono
    filter_upwards [h.split] with w hp
    rintro ⟨hb,ha⟩
    exact (alone hp hb).trans (erase_eq_empty.mpr ha)
  have e := measureReal_union_add_inter (μ := μ) (s := blank B) (t := blank A)
    (h.left.measurable (measurableSet_singleton _))
  have z := add_le_add (le.trans (measureReal_union_le _ _)) inter
  rw [e,blank_prob h.right,blank_prob h.left,blank_prob h.input] at z
  change _ ≤ μ.real D
  linarith

/-- All three bounds in the marked-window theorem. -/
theorem lower_bounds :
    Real.exp (-b) - Real.exp (-(a+b)) ≤ risk μ X A ∧
    Real.exp (-a) - Real.exp (-(a+b)) ≤ risk μ X B ∧
    Real.exp (-b) + Real.exp (-a) - 2 * Real.exp (-(a+b)) ≤
      risk μ X (fun w => (A w,B w)) := by
  exact ⟨h.lower_left,by rw [add_comm]; exact h.swap.lower_left,h.lower_joint⟩

end WindowLaw

/-- In a finite block no deterministic partition can give every color
diffuse independent marks in its own marginal, even for countably many
colors. Only coverage and the subset condition are used here. -/
theorem all_marked_impossible {I : Type*} [Countable I] (ν : Measure S) (ρ : Measure M)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    [NullSingletonClass ν] [NullSingletonClass ρ]
    (ha : 0 < a) (rates : I → ℝ) (F : I → Cloud S → Cloud (S × M))
    (laws : ∀ i, MeasurePreserving (F i) (process ν a) (process (ν.prod ρ) (rates i)))
    (part : ∀ᵐ c ∂process ν a, ∀ z, z ∈ c.pts ↔ ∃ i, z ∈ (erase (F i c)).pts) : False := by
  have no (i) : ∀ᵐ c ∂process ν a, F i c ≠ ∅ → F i (erase (F i c)) ≠ F i c :=
    (laws i).quasiMeasurePreserving.ae (unpredictable ν ρ (laws i).measurable _)
  have ne : ∀ᵐ c ∂process ν a, c.card ≠ 1 := by
    filter_upwards [part,ae_all_iff.mpr no] with c hp hn
    intro hc
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc
    obtain ⟨i,hi⟩ := (hp z).mp (by simp [hz])
    have eq : erase (F i c) = c := by
      apply Cloud.ext
      ext w
      constructor
      · exact fun hw => (hp w).mpr ⟨i,hw⟩
      · intro hw
        have : w = z := by simpa [hz] using hw
        exact this.symm ▸ hi
    have nonempty : F i c ≠ ∅ := by
      intro e
      simp [e] at hi
    exact hn i nonempty (congrArg (F i) eq)
  have hz : process ν a (Cloud.card ⁻¹' {1}) = 0 := by
    simpa only [ae_iff,not_not,preimage,ofPred_mem_eq,mem_singleton_iff] using ne
  rw [process_card,expTerm_one] at hz
  exact (ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) ha)).ne' hz

end Marked
end PoissonGroups
