module

public import SegmentBase

@[expose] public section

/-! # Disjoint coordinate families and a deterministic prefix split -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open ProbabilityTheory

abbrev iid (ι : Type*) (μ : Measure E) [IsProbabilityMeasure μ] :=
  Measure.infinitePi (fun _ : ι => μ)

abbrev finite (μ : Measure E) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

lemma two_maps {ι J K : Type*} (μ : Measure E) [IsProbabilityMeasure μ]
    {u : J → ι} {v : K → ι} (hu : Injective u) (hv : Injective v)
    (d : ∀ i j, u i ≠ v j) :
    MeasurePreserving (fun x : ι → E => ((fun i => x (u i)),fun j => x (v j))) (iid ι μ)
      ((iid J μ).prod (iid K μ)) := by
  have q : Disjoint (range u) (range v) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,e⟩
    exact d i j e.symm
  have ind : iIndepFun (fun i (x : ι → E) => x i) (iid ι μ) :=
    iIndepFun_infinitePi (X := fun _ x => x) (by fun_prop)
  have a := ind.indepFun_set (range u) (range v) q (fun _ => measurable_pi_apply _)
  have b : IndepFun (fun (x : ι → E) i => x (u i)) (fun x j => x (v j)) (iid ι μ) :=
    a.comp (φ := fun (y : range u → E) i => y ⟨u i,mem_range_self i⟩)
      (ψ := fun (y : range v → E) i => y ⟨v i,mem_range_self i⟩) (by fun_prop) (by fun_prop)
  refine ⟨by fun_prop,?_⟩
  rw [b.map_prod_eq_prod_map_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aemeasurable (by fun_prop))]
  unfold iid
  rw [Measure.map_infinitePi_infinitePi_of_inj hu,Measure.map_infinitePi_infinitePi_of_inj hv]

def front (n : ℕ) (x : ℕ → E) : Fin n → E := fun i => x i
def drop (n : ℕ) (x : ℕ → E) : ℕ → E := fun i => x (n+i)

@[fun_prop] lemma front_meas (n : ℕ) : Measurable (front (E := E) n) := by
  unfold front
  fun_prop

@[fun_prop] lemma drop_meas (n : ℕ) : Measurable (drop (E := E) n) := by
  unfold drop
  fun_prop

lemma split (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun x => (front n x, drop n x)) (iid ℕ μ)
      ((finite μ n).prod (iid ℕ μ)) := by
  have h := two_maps μ (u := fun i : Fin n => i.val) (v := fun j : ℕ => n+j)
    Fin.val_injective (fun _ _ => Nat.add_left_cancel) (by intro i j;omega)
  rwa [show iid (Fin n) μ = finite μ n from Measure.infinitePi_eq_pi _] at h

lemma product (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ)
    {A : Set (Fin n → E)} {B : Set (ℕ → E)} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    iid ℕ μ (front n ⁻¹' A ∩ drop n ⁻¹' B) = finite μ n A * iid ℕ μ B := by
  change iid ℕ μ ((fun x => (front n x,drop n x)) ⁻¹' (A ×ˢ B)) = _
  rw [← Measure.map_apply (split μ n).measurable (ha.prod hb),(split μ n).map_eq,
    Measure.prod_prod]

end RenewalSymmetry.Segment
