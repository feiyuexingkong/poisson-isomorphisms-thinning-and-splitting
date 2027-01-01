module

public import CosetMotion
public import Attainment

@[expose] public section

/-!
# Observing a marked configuration in a bounded window

The predictor receives precisely a cloud of positions. The closed
unit interval includes both endpoint values even on exceptional inputs.
The normalized position and mark law is a product on every window.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

namespace Marked

variable {S : Type*} [TopologicalSpace S] {K : Set S}

/-- Extend a proposed observation by the empty configuration outside it. -/
def finiteConfig (X : Cloud S) : Config S where
  pts := X.pts
  finite _ _ := X.pts.finite_toSet.subset inter_subset_left

lemma extend_cut (h : Config.bounded K) (X : Config S) :
    (finiteConfig (Config.cut h X)).pts ∩ K = X.pts ∩ K := by
  ext z
  change (z ∈ (Config.cut h X).pts ∧ z ∈ K) ↔ _
  simp only [Config.mem_cut,mem_inter_iff,and_assoc,and_self]

def band (K : Set S) := K ×ˢ Icc (0:ℝ) 1

lemma bound (h : IsCompact K) : Config.bounded K := ⟨K,h,Subset.rfl⟩

lemma bound_band (h : Config.bounded K) : Config.bounded (band K) := by
  obtain ⟨L,hl,s⟩ := h
  exact ⟨band L,hl.prod isCompact_Icc,Set.prod_mono s Subset.rfl⟩

def look (h : Config.bounded K) (A : Config S → Config (S × ℝ)) :=
  Config.cut (bound_band h) ∘ A

structure Covers (A : Config S → Config (S × ℝ)) (F : Config S → Config S) : Prop where
  position : ∀ X x, (∃ u, (x,u) ∈ (A X).pts) ↔ x ∈ (F X).pts
  unique : ∀ X x u v, (x,u) ∈ (A X).pts → (x,v) ∈ (A X).pts → u = v
  support : ∀ X z, z ∈ (A X).pts → z.2 ∈ Icc (0:ℝ) 1

variable {A B : Config S → Config (S × ℝ)} {F H : Config S → Config S}

lemma Covers.erase (s : Covers A F) (h : Config.bounded K) (X : Config S) :
    Marked.erase (look h A X) = Config.cut h (F X) := by
  ext x
  rw [mem_erase,Config.mem_cut,← s.position]
  constructor
  · rintro ⟨⟨y,u⟩,hy,rfl⟩
    have q := (Config.mem_cut (bound_band h) (A X) _).mp hy
    exact ⟨⟨u,q.1⟩,q.2.1⟩
  rintro ⟨⟨u,hu⟩,hx⟩
  exact ⟨(x,u),(Config.mem_cut (bound_band h) (A X) _).mpr ⟨hu,hx,s.support _ _ hu⟩,rfl⟩

lemma covers_part (s : Covers A F) (t : Covers B H)
    (p : ∀ X x, (x ∈ X.pts ↔ x ∈ (F X).pts ∨ x ∈ (H X).pts) ∧
      (x ∈ (F X).pts → x ∉ (H X).pts))
    (h : Config.bounded K) (X : Config S) :
    Allocated (Config.cut h X) (erase (look h A X)) (erase (look h B X)) := by
  intro x
  rw [s.erase,t.erase,Config.mem_cut,Config.mem_cut,Config.mem_cut]
  have := p X x
  tauto

variable [MeasurableSpace S]

lemma finiteConfig_meas : Measurable (finiteConfig (S := S)) := by
  apply measurable_generateFrom (s := Config.generators _)
  rintro _ ⟨V,mv,_,rfl⟩
  exact avoid_meas mv

lemma mark_range : ∀ᵐ t ∂unitLaw, t ∈ Icc (0:ℝ) 1 :=
  unit_seed.mono fun _ h => ⟨h.1.le,h.2.le⟩

omit [TopologicalSpace S] in
lemma volume_band (η : Measure S) (K : Set S) : (η.prod unitLaw) (band K) = η K := by
  have h : unitLaw (Icc (0:ℝ) 1) = 1 := by
    have e := congrArg (fun ν : Measure ℝ => ν univ)
      (Measure.restrict_eq_self_of_ae_mem mark_range)
    simpa [Measure.restrict_apply] using e
  rw [band,Measure.prod_prod,h,mul_one]

omit [TopologicalSpace S] in
lemma inside_band (η : Measure S) [SFinite η] (K : Set S) :
    Config.inside (η.prod unitLaw) (band K) = (Config.inside η K).prod unitLaw := by
  rw [Config.inside,Config.inside,volume_band,band,← Measure.prod_restrict,
    Measure.restrict_eq_self_of_ae_mem mark_range,Measure.prod_smul_left]

variable [SecondCountableTopology S] [T2Space S] [BorelSpace S] [StandardBorelSpace S]
  {η : Measure S} [SFinite η] [NullSingletonClass η] {a b : ℝ}
  {μ : Measure (Config S)}

lemma look_meas (mk : MeasurableSet K) (bk : Config.bounded K) (m : Measurable A) :
    Measurable (look bk A) :=
  (Config.measurable_cut (mk.prod measurableSet_Icc) _).comp m

omit [NullSingletonClass η] in
lemma look_mp (mk : MeasurableSet K) (bk : Config.bounded K)
    (hp : η K ≠ 0) (hf : η K ≠ ∞) (m : Measurable A)
    (hm : Config.Poisson (η.prod unitLaw) a (μ.map A)) (ha : 0 < a) :
    MeasurePreserving (look bk A) μ (process ((Config.inside η K).prod unitLaw) (a * η.real K)) := by
  refine ⟨look_meas mk bk m,?_⟩
  have ms : MeasurableSet (band K) := mk.prod measurableSet_Icc
  have eq := hm.restriction ha.le ms (bound_band bk)
    (by rwa [volume_band]) (by rwa [volume_band])
  rw [Measure.map_map (Config.measurable_cut ms (bound_band bk)) m,
    inside_band,measureReal_def,volume_band] at eq
  exact eq

theorem window_law (mk : MeasurableSet K) (bk : Config.bounded K)
    (hp : η K ≠ 0) (hf : η K ≠ ∞) (ha : 0 < a) (hb : 0 < b)
    (hm : Config.Poisson η (a+b) μ)
    (u : Covers A F) (v : Covers B H)
    (p : ∀ X x, (x ∈ X.pts ↔ x ∈ (F X).pts ∨ x ∈ (H X).pts) ∧
      (x ∈ (F X).pts → x ∉ (H X).pts))
    (ma : Measurable A) (mb : Measurable B)
    (la : Config.Poisson (η.prod unitLaw) a (μ.map A))
    (lb : Config.Poisson (η.prod unitLaw) b (μ.map B)) :
    WindowLaw μ (Config.inside η K) unitLaw (a * η.real K) (b * η.real K)
      (Config.cut bk) (look bk A) (look bk B) := by
  refine ⟨⟨Config.measurable_cut mk bk,?_⟩,look_mp mk bk hp hf ma la ha,
    look_mp mk bk hp hf mb lb hb,Eventually.of_forall (covers_part u v p bk)⟩
  rw [← add_mul]
  exact hm.restriction (add_pos ha hb).le mk bk hp hf

end Marked
end PoissonGroups
