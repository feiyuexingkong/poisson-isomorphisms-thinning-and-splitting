module

public import MarkedAnswers
public import WreathWindow

@[expose] public section

/-!
# Returning the whole marked factor to group coordinates

Reading and reassembling in fixed charts preserves the marginal
laws. Finite determination is simultaneous on all compact sets.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

open Marked Binary

namespace Marked
variable {S : Type*} [TopologicalSpace S]

def Commutes (T : S → S) (A : Config S → Config (S × ℝ)) :=
  ∀ X Y, Y.pts = T '' X.pts → (A Y).pts = Prod.map T (id : ℝ → ℝ) '' (A X).pts

def Finitary [MeasurableSpace S] (μ : Measure (Config S))
    (A B : Config S → Config (S × ℝ)) :=
  ∀ᵐ X ∂μ, ∀ K : Set S, IsCompact K → ∃ L : Set S, IsCompact L ∧
    ∀ Y : Config S, X.pts ∩ L = Y.pts ∩ L →
      (A X).pts ∩ band K = (A Y).pts ∩ band K ∧ (B X).pts ∩ band K = (B Y).pts ∩ band K

end Marked

namespace Binary

variable {I S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {m : ℕ}

lemma color_unique (N : Nest I) (K : Frames I S m)
    (ν : Measure S) (R : Cloud S → Report S m) (X : I → Cloud S) (i : I) :
    UniqueMarks (color N K ν R X i) := by
  intro x u v hu hv
  exact ((mem_paint _ _ _).mp hu).2.trans ((mem_paint _ _ _).mp hv).2.symm

end Binary

namespace Block
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (D : Block G)
  {A B : Coloring (G ⧸ D.H) D.H} {F : Cloud D.H → Cloud D.H}

lemma join_covers (p : ∀ X i, erase (A X i) = F (X i))
    (u : ∀ X i, UniqueMarks (A X i)) (h : Thinning (lefts D.H) F) :
    Covers (D.joinMarks A) (D.run F) := by
  refine ⟨?_,fun X => D.sew_unique _ (u _),fun X => D.sew_support _⟩
  intro X z
  obtain ⟨x,hx⟩ := D.placed z
  rw [← hx,joinMarks,comp_apply,comp_apply,sew_position,p]
  change x ∈ (F (D.read (D.rep (D.index z)) X)).pts ↔ _
  rw [← D.run_read h,D.mem_read]
 

omit [BorelSpace G] in
lemma join_finitary {μ : Measure (Config G)}
    (p : ∀ᵐ X ∂μ, ∀ C : Finset (G ⧸ D.H), ∃ E : Finset (G ⧸ D.H),
      ∀ Y, (∀ i ∈ E, D.unroll X i = Y i) → ∀ j ∈ C,
        A (D.unroll X) j = A Y j ∧ B (D.unroll X) j = B Y j) :
    Finitary μ (D.joinMarks A) (D.joinMarks B) := by
  filter_upwards [p] with X hx
  intro K hk
  obtain ⟨E,hE⟩ := hx (D.finite_image hk).toFinset
  let L := ⋃ i : E, range (D.place i.val)
  refine ⟨L,isCompact_iUnion fun i => D.compact_range (D.rep i.val),?_⟩
  intro Y h
  have a (i) (hi : i ∈ E) : D.unroll X i = D.unroll Y i :=
    D.same_read h i (fun x => mem_iUnion.mpr ⟨⟨i,hi⟩,x,rfl⟩)
  have b (z) (hz : z ∈ K) := hE (D.unroll Y) a (D.index z)
    (by rw [Set.Finite.mem_toFinset]; exact ⟨z,hz,rfl⟩)
  exact ⟨D.sewn_local fun z hz => (b z hz).1,D.sewn_local fun z hz => (b z hz).2⟩

variable [T2Space G] [SecondCountableTopology G] [WeaklyLocallyCompactSpace G]
  (η : Measure G) [η.IsHaarMeasure] {a b : ℝ} {μ : Measure (Config G)}

omit [WeaklyLocallyCompactSpace G] in
lemma join_meas (p : Measurable A) : Measurable (D.joinMarks A) :=
  D.sew_meas.comp (p.comp D.unroll_meas)

lemma join_poisson (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hb : 0 < b)
    (hm : Config.Poisson η a μ) [IsProbabilityMeasure (D.normalized η)] [StandardBorelSpace D.H]
    (p : MeasurePreserving A
      (clouds (G ⧸ D.H) (D.normalized η) (mul_pos ha (D.volume_pos η)))
      (clouds (G ⧸ D.H) ((D.normalized η).prod unitLaw) (mul_pos hb (D.volume_pos η)))) :
    Config.Poisson (η.prod unitLaw) b (μ.map (D.joinMarks A)) := by
  have e := p.comp (D.unroll_mp η hnd ha hm)
  rw [joinMarks,← Measure.map_map D.sew_meas e.measurable,e.map_eq]
  exact D.sew_poisson η hnd hb

end Block

namespace Tower
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {U : Tower G}
  {m : ℕ} {K : Frames U.Site U.base.H m} {J : Set (U.base.H ≃ᵐ U.base.H)}
  {T : G → G} {A : Coloring U.Site U.base.H}

lemma Motion.commutes (h : U.Motion T) (p : Preserves U.nest K J h.perm h.coord)
    (q : Equivariant U.nest K J A) : Commutes T (U.base.joinMarks A) := by
  intro X Y eq
  exact h.sewn _ _ (q _ _ p _ _ (h.read X Y eq))

end Tower
end PoissonGroups
