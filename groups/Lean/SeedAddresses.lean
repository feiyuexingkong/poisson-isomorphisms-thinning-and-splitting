module

public import TapeLaw

@[expose] public section

/-!
# Reading independent entries at visibly chosen addresses

For each occupied position the visible field determines the address
of one mark. An injection is required only on positions actually
present. The distributional comparison is with fresh independent tapes.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I J S T : Type*} [MeasurableSpace S] [StandardBorelSpace S]

abbrev Pins (Y : I → Cloud S) := (i : I) × Fin (Y i).card

def point (Y : I → Cloud S) (p : Pins Y) :=
  enum (⟨Y p.1,rfl⟩ : Class S (Y p.1).card) p.2

lemma present (Y : I → Cloud S) (p : Pins Y) : point Y p ∈ (Y p.1).pts := by
  let X : Class S (Y p.1).card := ⟨Y p.1,rfl⟩
  have h := (mem_sample (enum_inj X)).mpr (show ∃ i, enum X i = point Y p from ⟨_,rfl⟩)
  rwa [enum_sample] at h

def assign (Y : I → Cloud S) (j : I → S → J) (u : J → ℝ) :=
  fun i => paint (Y i) (u ∘ j i)

def pinList (Y : I → Cloud S) (u : Pins Y → ℝ) :=
  fun i => give (Y i) (fun k => u ⟨i,k⟩)

lemma pins_meas (Y : I → Cloud S) : Measurable (pinList Y) :=
  Measurable.of_eval fun i => measurable_sample.comp
    (Measurable.of_eval fun k => measurable_const.prodMk (measurable_pi_apply (⟨i,k⟩ : Pins Y)))

def Distinct (Y : I → Cloud S) (j : I → S → J) : Prop :=
  ∀ i k x y, x ∈ (Y i).pts → y ∈ (Y k).pts → j i x = j k y → i = k ∧ x = y

theorem assigned_law (Y : I → Cloud S) {j : I → S → J} (inj : Distinct Y j) :
    (seeds J).map (assign Y j) =
      (Measure.infinitePi fun _ : I => seeds ℕ).map (fun u => decorate I (Y,u)) := by
  let e (p : Pins Y) : J := j p.1 (point Y p)
  let a (p : Pins Y) : I × ℕ := (p.1,p.2.val)
  have he : Injective e := by
    rintro ⟨i,x⟩ ⟨k,y⟩ h
    obtain ⟨rfl,h'⟩ := inj _ _ _ _ (present Y ⟨i,x⟩) (present Y ⟨k,y⟩) h
    exact congrArg (Sigma.mk i) (enum_inj (⟨Y i,rfl⟩ : Class S _) h')
  have ha : Injective a := by
    rintro ⟨i,x⟩ ⟨k,y⟩ h
    obtain ⟨rfl,h'⟩ := Prod.ext_iff.mp h
    exact congrArg (Sigma.mk i) (Fin.ext h')
  have m := seeds_projection he
  have n := (seeds_projection ha).comp (flatten I ℕ)
  change (seeds J).map (pinList Y ∘ (fun u => u ∘ e)) =
    (Measure.infinitePi fun _ : I => seeds ℕ).map
      (pinList Y ∘ ((fun u => u ∘ a) ∘ (fun t p => t p.1 p.2)))
  rw [← Measure.map_map (pins_meas Y) m.measurable,m.map_eq,
    ← Measure.map_map (pins_meas Y) n.measurable,n.map_eq]

variable [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
  [MeasurableSpace T]

theorem assign_meas {Y : T → I → Cloud S} {j : T → I → S → J}
    (my : Measurable Y) (mj : ∀ i, Measurable (fun p : T × S => j p.1 i p.2)) :
    Measurable (fun p : T × (J → ℝ) => assign (Y p.1) (j p.1) p.2) := by
  have ev : Measurable (fun p : (J → ℝ) × J => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  refine Measurable.of_eval fun i => paint_meas
    ((measurable_pi_apply i).comp (my.comp measurable_fst)) ?_
  exact ev.comp (measurable_fst.snd.prodMk
    ((mj i).comp (measurable_fst.fst.prodMk measurable_snd)))

theorem assign_mp {Y : T → I → Cloud S} {j : T → I → S → J}
    {μ : Measure T} [IsProbabilityMeasure μ] {ν : Measure S} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {r : ℝ} [IsProbabilityMeasure (process ν r)]
    [IsProbabilityMeasure (process (ν.prod unitLaw) r)]
    (hy : MeasurePreserving Y μ (Measure.infinitePi fun _ => process ν r))
    (mj : ∀ i, Measurable (fun p : T × S => j p.1 i p.2))
    (h : ∀ᵐ t ∂μ, Distinct (Y t) (j t)) :
    MeasurePreserving (fun p : T × (J → ℝ) => assign (Y p.1) (j p.1) p.2)
      (μ.prod (seeds J)) (Measure.infinitePi fun _ => process (ν.prod unitLaw) r) := by
  have ma := assign_meas hy.measurable mj
  let ρ := Measure.infinitePi fun _ : I => seeds ℕ
  have hm := (decorate_mp ν I (r := r)).comp (hy.prod (MeasurePreserving.id ρ))
  refine ⟨ma,(fibers ma hm.measurable ?_).trans hm.map_eq⟩
  filter_upwards [h] with t ht using assigned_law (Y t) ht

end Binary
end PoissonGroups
