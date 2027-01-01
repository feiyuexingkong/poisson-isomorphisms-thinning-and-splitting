module

public import Portion
public import PushConfig

@[expose] public section

/-!
# Competing equivariant marked rules

Both laws are marginal. Equivariance may have a different exceptional
null set for each translation. The window observations are finite
clouds, with no locality requirement on either competing rule.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

namespace Marked

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {μ : Measure (Config G)} {η : Measure G} {a b : ℝ}
  {A B : Config G → Config (G × ℝ)} {C D : Set G}

def Stationary (μ : Measure (Config G)) (A : Config G → Config (G × ℝ)) :=
  ∀ g : G, ∀ᵐ X ∂μ,
    (A (Config.translate g X)).pts = Prod.map (g * ·) (id : ℝ → ℝ) '' (A X).pts

structure Competitor (η : Measure G) (a b : ℝ) (μ : Measure (Config G))
    (A B : Config G → Config (G × ℝ)) : Prop where
  ma : Measurable A
  mb : Measurable B
  first : Config.Poisson (η.prod unitLaw) a (μ.map A)
  second : Config.Poisson (η.prod unitLaw) b (μ.map B)
  part : ∀ᵐ X ∂μ, ∀ K : Set G, ∀ h : Config.bounded K,
    Allocated (Config.cut h X) (erase (look h A X)) (erase (look h B X))
  symA : Stationary μ A
  symB : Stationary μ B

lemma Competitor.swap (q : Competitor η a b μ A B) : Competitor η b a μ B A :=
  ⟨q.mb,q.ma,q.second,q.first,q.part.mono fun _ hx K h => swap_part (hx K h),q.symB,q.symA⟩

lemma stationary_of_commutes (p : ∀ g : G, Commutes (g * ·) A) : Stationary μ A := by
  intro g
  filter_upwards with X
  rw [Config.translate_eq]
  exact p g _ _ rfl

lemma competitor {U : Tower G} {F H : Config G → Config G}
    (s : U.Sharp η a b F H A B) (hm : Config.Poisson η (a+b) μ) :
    Competitor η a b μ A B :=
  ⟨s.measA,s.measB,(s.law μ hm).1,(s.law μ hm).2,
    ae_of_all _ fun X _ h => covers_part s.first s.second s.baseSplit.part h X,
    stationary_of_commutes s.leftA,stationary_of_commutes s.leftB⟩

def sectionOf (d : Config.bounded D) := Config.cut (bound_band d) ∘ finiteConfig

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] in
lemma in_section (d : Config.bounded D) (Y : Cloud (G × ℝ)) (z : G × ℝ) :
    z ∈ (sectionOf d Y).pts ↔ z ∈ Y.pts ∧ z ∈ band D :=
  Config.mem_cut (bound_band d) (finiteConfig Y) _

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] in
lemma narrow (c : Config.bounded C) (d : Config.bounded D) (sub : D ⊆ C)
    (X : Config G) : sectionOf d (look c A X) = look d A X := by
  ext z
  simp only [in_section,look,comp_apply,Config.mem_cut]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,sub h.2.1,h.2.2⟩,h.2⟩⟩

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] in
lemma cut_miss {S : Type*} [TopologicalSpace S] {K : Set S}
    (h : Config.bounded K) (X : Config S) :
    Config.cut h X = ∅ ↔ X ∈ Config.miss K := by
  rw [Config.miss_count h,Config.cut_count h]
  simp [card_zero]

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] in
lemma erased_contains (c : Config.bounded C) (d : Config.bounded D) (sub : D ⊆ C)
    {X : Config G} (eq : Config.cut c X = erase (look c A X))
    (h : X ∉ Config.miss D) : look d A X ≠ ∅ := by
  intro ne
  apply h
  intro z hz hd
  have hz' := (Config.mem_cut c X z).mpr ⟨hz,sub hd⟩
  rw [eq,mem_erase] at hz'
  obtain ⟨p,hp,rfl⟩ := hz'
  have h' := (Config.mem_cut (bound_band c) (A X) p).mp hp
  have contra : p ∈ (look d A X).pts :=
    (Config.mem_cut (bound_band d) (A X) p).mpr ⟨h'.1,hd,h'.2.2⟩
  simp [ne] at contra

variable [BorelSpace G] [T2Space G] [SecondCountableTopology G] [WeaklyLocallyCompactSpace G]

omit [Group G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] in
lemma section_meas [StandardBorelSpace G] (md : MeasurableSet D) (d : Config.bounded D) :
    Measurable (sectionOf d) :=
  (Config.measurable_cut (md.prod measurableSet_Icc) (bound_band d)).comp finiteConfig_meas

variable [η.IsHaarMeasure]

theorem Competitor.forced (q : Competitor η a b μ A B)
    (hnd : ¬ DiscreteTopology G) (ha : 0 < a)
    (c : IsCompact C) (d : IsCompact D) (sub : D ⊆ C) (hp : η C ≠ 0)
    {f : Cloud G → Cloud (G × ℝ)} (mf : Measurable f) :
    (blank (look (bound c) B) ∩ (Config.miss D)ᶜ) ≤ᵐ[μ]
      {X | f (Config.cut (bound c) X) ≠ look (bound d) A X} := by
  have := group_standard G
  have := haar_diffuse η hnd
  have hf := (c.measure_lt_top (μ := η)).ne
  have := Config.inside_probability hp hf
  have p := look_mp c.measurableSet (bound c) hp hf q.ma q.first ha
  have t := portion (Config.inside η C) unitLaw mf (section_meas d.measurableSet (bound d))
    (fun Y z hz => ((in_section (bound d) Y z).mp hz).1) (a * η.real C)
  filter_upwards [p.quasiMeasurePreserving.ae t,q.part] with X hx hs
  rintro ⟨hb,hd⟩
  have e := alone (hs C (bound c)) hb
  change f (Config.cut (bound c) X) ≠ look (bound d) A X
  rw [e]
  rw [narrow (bound c) (bound d) sub X] at hx
  exact hx (erased_contains (bound c) (bound d) sub e hd)

end Marked
end PoissonGroups
