module

public import ReadChain
public import RecoverRain
public import ActiveHierarchy

@[expose] public section

/-! # Passing from active coordinates to an arbitrary inverse on the full record field -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config Forest

namespace CellsData


variable {T E I : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
    {η : Measure E} [SFinite η] [NullSingletonClass η] {A : T → Set E}
    (d : CellsData η A) {t : I → T} {l : I → ℕ}

open Rain

variable {d} {P : ℝ≥0 → Measure (Config E)} [Countable I] {S : Set I} {k : S → ℕ}

def restrictTo (S : Set I) (w : I → ℝ) : S → ℝ := fun i => w i

omit [Countable I] in
theorem restrictTo_mp (S : Set I) :
    MeasurePreserving (restrictTo S) (seeds I) (seeds S) :=
  seeds_projection Subtype.val_injective

theorem Reads.active_inverse {D : ℝ≥0 → (S → ℝ) → Config E}
    (u : d.Reads (t ∘ Subtype.val) P D)
    (hp : ∀ r, 0 < r → Poisson η r (P r)) (h : d.Hierarchy (t ∘ Subtype.val) k)
    {r : ℝ≥0} (hr : 0 < r) {g : (I → ℝ) → Config E} (m : Measurable g)
    (e : ∀ᵐ z ∂(P r).prod (seeds I), g (d.onActive S t z) = z.1) :
    g =ᵐ[seeds I] D r ∘ restrictTo S := by
  have := (hp _ hr).prob
  have p := (d.active_iso hp h hr).mp
  have a := d.realization (hp _ hr) h.nested
  have b := ((u r hr).pull a.field_mp).unique a hp h hr
  have f := ((MeasurePreserving.id (P r)).prod (restrictTo_mp S)).quasiMeasurePreserving.ae b
  have l := ((u r hr).first.comp (restrictTo_mp S)).measurable
  rw [← p.map_eq]
  apply (ae_map_iff p.measurable.aemeasurable (measurableSet_eq_fun m l)).mpr
  filter_upwards [e,f] with z he hf
  have eq : restrictTo S (d.onActive S t z) =
      d.write (t ∘ Subtype.val) (z.1,restrictTo S z.2) :=
    funext fun i => ite_eq_left i.property
  rw [he,comp_apply,eq]
  exact hf.symm

variable {ρ : Measure (Config (E × ℝ))}

theorem active_law {J : Type*} [Countable J] (b : J → Rate)
    (hp : ∀ r, 0 < r → Poisson η r (P r)) (h : d.Hierarchy (t ∘ Subtype.val) k)
    (q : Poisson (base η) 1 ρ)
    {g : J → (I → ℝ) → Config E} (m : ∀ i, Measurable (g i))
    (e : ∀ i, ∀ᵐ z ∂(P (b i).val).prod (seeds I), g i (d.onActive S t z) = z.1) :
    MeasurePreserving (fun z i => g i z) (seeds I) (ρ.map fun x i => projection (b i) x) := by
  have := q.prob
  obtain ⟨D,u⟩ := exists_reads hp h
  have f := u.chain hp h
  have a := projection_chain q hp
  have l : MeasurePreserving (path fun r => D r.val) (seeds S) (ρ.map (path projection)) :=
    ⟨path_meas fun r => (f.single r).measurable,f.unique a⟩
  let B : History E → J → Config E := fun x i => x (b i)
  have mb : Measurable B := Measurable.of_eval fun _ => measurable_pi_apply _
  have t' : MeasurePreserving B (ρ.map (path projection)) (ρ.map fun x i => projection (b i) x) :=
    ⟨mb,Measure.map_map mb (path_meas fun i => (a.single i).measurable)⟩
  refine ⟨Measurable.of_eval m,Eq.trans (Measure.map_congr ?_)
    (t'.comp (l.comp (restrictTo_mp S))).map_eq⟩
  filter_upwards [ae_all_iff.mpr fun i =>
    u.active_inverse hp h (b i).property (m i) (e i)] with z hz
  exact funext hz

end CellsData

end UniversalPoisson.Tree
