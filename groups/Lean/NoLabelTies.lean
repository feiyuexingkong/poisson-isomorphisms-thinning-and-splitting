module

public import Reservoir
public import SelectPoint

@[expose] public section

/-!
# Nullity of ties between labels of distinct anchors
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

namespace Layout
variable (p : Layout F r) {X Y : Config E} {q y : E}

variable [BorelSpace E] [ProperSpace E]

def coincidences (X : Config E) :=
  (fun a : E × E => chart (F := F) X a.1
    ((chart (F := F) X a.2).symm (p.extra X a.2))) '' (X.pts ×ˢ X.pts)

lemma coincidences_countable (X : Config E) : (p.coincidences X).Countable := by
  have h : X.pts ⊆ ⋃ n : ℕ, X.pts ∩ shell S.o n :=
    fun z hz => mem_iUnion.mpr ⟨_,hz,rfl⟩
  have c := (countable_iUnion fun n => (X.locallyFinite _ (shell_bound S.o n)).countable).mono h
  exact (c.prod c).image _

lemma inserted {z : E} (a : p.selected (addPoint (X,z)) q)
    (b : p.selected (addPoint (X,z)) y) (ne : q ≠ y)
    (eq : p.label (addPoint (X,z)) q = p.label (addPoint (X,z)) y)
    (he : p.extra (addPoint (X,z)) q = z) : z ∈ p.coincidences X := by
  let Y := addPoint (X,z)
  have hz := (p.extra_spec a.1.1).1.2
  rw [he] at hz
  have f : F.u < dist z q := p.u_lt_L.trans hz.1
  have g : p.R < dist z y := by
    by_contra! m
    apply ne.symm
    apply a.1.2 _ (p.point b) b.1.1
    linarith [dist_triangle y z q,dist_comm y z,p.b_large,hz.2]
  have iden (x : E) (hx : x ∈ Y.pts) (h : 0 < dist z x) : x ∈ X.pts := by
    rcases hx with hx|hx
    · exact False.elim ((dist_pos.mp h) hx.symm)
    exact hx
  have ag : Agree y p.R Y X := by
    intro t ht
    exact or_iff_right (show t ≠ z by rintro rfl; exact g.not_ge ht)
  have e : near (F := F) Y q = near (F := F) X q := by
    ext u
    exact and_congr_left fun hu =>
      or_iff_right (show u ≠ z by rintro rfl; exact f.not_ge (mem_closedBall.mp hu))
  have h : chart (F := F) Y q = chart (F := F) X q := congrArg F.frame e
  have eq' : (chart (F := F) Y q).symm (p.extra Y q) =
      (chart (F := F) Y y).symm (p.extra Y y) :=
    (measurableEmbedding_embeddingReal E).injective eq
  change p.extra Y q = z at he
  rw [he,h,p.chart_agree ag,p.extra_agree b.1.1 ag] at eq'
  refine ⟨(q,y),⟨iden q (p.point a) (F.nonneg.trans_lt f),
    iden y (p.point b) (by linarith [p.positiveR])⟩,?_⟩
  change chart (F := F) X q ((chart (F := F) X y).symm (p.extra X y)) = z
  rw [← eq',IsometryEquiv.apply_symm_apply]

variable [NullSingletonClass η] {μ : Measure (Config E)} {a : ℝ≥0}

lemma indexed_distinct (P : Poisson η a μ) {i j : ℕ} (ne : i ≠ j) :
    ∀ᵐ X ∂μ, X ∈ p.plentiful → p.label X (p.anchor i X) ≠ p.label X (p.anchor j X) := by
  have : Nonempty E := ⟨S.o⟩
  have := finite_compacts P
  have := P.prob
  let U := {X | X ∈ p.plentiful ∧ p.label X (p.anchor i X) = p.label X (p.anchor j X)}
  let z (X) := p.extra X (p.anchor i X)
  have m : MeasurableSet U := p.plentiful_meas.inter (measurableSet_eq_fun
    (p.label_meas measurable_id (p.anchor_meas i)) (p.label_meas measurable_id (p.anchor_meas j)))
  have mz : Measurable z := p.extra_meas measurable_id (p.anchor_meas i)
  have h : μ U = 0 := by
    rw [P.selected m mz (fun X h => (p.extra_spec (p.is_selected h.1 i).1.1).1.1)]
    have w : MeasurableSet {u : Config E × E | addPoint u ∈ U ∧ z (addPoint u) = u.2} :=
      (m.preimage add_meas).inter (measurableSet_eq_fun (mz.comp add_meas) measurable_snd)
    rw [Measure.prod_apply w]
    suffices ∀ X : Config E, η (Prod.mk X ⁻¹' {u : Config E × E |
        addPoint u ∈ U ∧ z (addPoint u) = u.2}) = 0 by simp only [this,lintegral_zero,mul_zero]
    intro X
    refine measure_mono_null ?_ ((p.coincidences_countable X).measure_zero η)
    rintro y ⟨⟨ha,hb⟩,hc⟩
    exact p.inserted (p.is_selected ha i) (p.is_selected ha j) (p.anchors_distinct ha |>.ne ne) hb hc
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with X hx h1 h2
  exact hx ⟨h1,h2⟩

theorem labels_injective (P : Poisson η a μ) :
    ∀ᵐ X ∂μ, X ∈ p.plentiful → InjOn (p.label X) (p.sites X).pts := by
  have : Nonempty E := ⟨S.o⟩
  have a (i j : ℕ) : ∀ᵐ X ∂μ, X ∈ p.plentiful →
      p.label X (p.anchor i X) = p.label X (p.anchor j X) → i = j := by
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ _ => e
    filter_upwards [p.indexed_distinct P e] with X hx h he
    exact (hx h he).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (a i)] with X hx h y hy q hq e
  have eq : p.anchor (position S.o (p.sites X) y) X = y := numbered_of_mem _ hy
  have eq' : p.anchor (position S.o (p.sites X) q) X = q := numbered_of_mem _ hq
  exact position_inj _ _ hy hq (hx _ _ h (by rw [eq,eq',e]))

end Layout
end Homogeneous
