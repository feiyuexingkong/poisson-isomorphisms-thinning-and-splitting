module

public import SiteRadius

@[expose] public section

/-!
# The finitary marked splitting theorem for finite-frame spaces
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}

open UniversalPoisson.Codes (unitLaw)

variable {S : Scene η} {a b : ℝ≥0} {Y Z : MarkedMap E}

def Finitary (μ : Measure (Config E)) (Y Z : MarkedMap E) :=
  ∀ᵐ X ∂μ, ∀ x : E, ∀ s : ℝ, ∃ D : ℝ, ∀ X', Agree x D X X' →
    agrees Y x s X X' ∧ agrees Z x s X X'

def JointRadius (S : Scene η) (μ : Measure (Config E)) (Y Z : MarkedMap E) :=
  ∃ R : Config E → ℝ, VolumeTail S μ R ∧
    ∀ᵐ X ∂μ, ∀ X', Agree S.o (R X) X X' →
      agrees Y S.o 1 X X' ∧ agrees Z S.o 1 X X'

structure MarkedPair (S : Scene η) (a b : ℝ≥0) (Y Z : MarkedMap E) : Prop where
  first : Painted S Y
  second : Painted S Z
  parts : Parts Y Z
  law : ∀ {μ : Measure (Config E)}, Poisson η (a+b) μ →
    Poisson (η.prod unitLaw) a (μ.map Y) ∧ Poisson (η.prod unitLaw) b (μ.map Z) ∧
      Finitary μ Y Z ∧ JointRadius S μ Y Z

theorem MarkedPair.swap (h : MarkedPair S a b Y Z) : MarkedPair S b a Z Y := by
  refine ⟨h.second,h.first,?_,?_⟩
  · intro X z
    have := h.parts X z
    tauto
  intro μ P
  rw [add_comm] at P
  obtain ⟨ha,hb,hf,D,hd,hh⟩ := h.law P
  refine ⟨hb,ha,?_,D,hd,?_⟩
  · filter_upwards [hf] with X hx x s
    obtain ⟨r,hr⟩ := hx x s
    exact ⟨r,fun X' e => (hr X' e).symm⟩
  filter_upwards [hh] with X hx X' e using (hx X' e).symm

variable [BorelSpace E] [ProperSpace E] [NoncompactSpace E]
  [IsFiniteMeasureOnCompacts η] [η.IsOpenPosMeasure] [NullSingletonClass η]

theorem ordered_pair (F : FrameFamily S) (hb : 0 < b) (hle : b ≤ a) :
    ∃ Y Z, MarkedPair S a b Y Z := by
  have ha := hb.trans_le hle
  have hv := add_pos ha hb
  have hb' := NNReal.coe_pos.mpr hb
  have ha' := NNReal.coe_pos.mpr ha
  have hle' : (b : ℝ) ≤ a := hle
  obtain ⟨r,hr⟩ := S.vol_unbounded (9*(a:ℝ)/(b:ℝ)^2)
  let r₀ := max r 1
  obtain ⟨p,⟨t⟩⟩ := layout_exists F (show 0 < r₀ by unfold r₀; positivity)
  have size : 9*(a:ℝ)/(b:ℝ)^2 ≤ η.real (closedBall p.w r₀) := by
    rw [S.vol_at]
    exact hr.le.trans (S.vol_mono (le_max_left _ _))
  obtain ⟨sc,le⟩ := PoissonGroups.scale_from_volume hb' hle' size
  obtain ⟨u,f,g,hpos,k,hf,hg⟩ := shared_seed p.refLaw sc le
  have add : p.mass (a+b : ℝ≥0) = p.mass a + p.mass b := by
    rw [NNReal.coe_add,Layout.mass,Layout.mass,Layout.mass,add_mul]
  have f1 : SideLaw p.refLaw (p.mass (a+b : ℝ≥0)) (p.mass a) u f := by rw [add]; exact hf
  have g1 : SideLaw p.refLaw (p.mass (a+b : ℝ≥0)) (p.mass b) u g := by rw [add]; exact hg
  have av : process p.refLaw (p.mass (a+b : ℝ≥0)) u.V ≠ 0 := by rw [add]; exact hpos
  let w : Bool → ℝ := fun i => if i then a else b
  have hw : ∀ i, 0 < w i := by intro i; cases i <;> simp [w,ha',hb']
  have hs : HasSum w ((a+b : ℝ≥0) : ℝ) := by
    convert hasSum_fintype w using 1
    simp [w]
  obtain ⟨d⟩ := PoissonGroups.Labels.draw hw hs
  refine ⟨_,_,p.painted d true u f1.sub f1.meas,p.painted d false u g1.sub g1.meas,
    p.parts u f1.sub g1.sub k d,?_⟩
  intro μ P
  have := P.prob
  have good : ∀ᵐ X ∂μ, p.Regular u.V X := t.regular P hv u.test av
  obtain ⟨c,hc,d₀,hd,tail⟩ := t.live_tail P hv u.test av
  refine ⟨p.output_poisson d true u P good f1 hv ha rfl,
    p.output_poisson d false u P good g1 hv hb rfl,?_,p.radius u.V,
    p.bounded_radius u.test good hc hd tail,?_⟩
  · filter_upwards [good] with X hx x s
    obtain ⟨q,hq⟩ := hx.2.1.nonempty
    have h : ∃ y ∈ (p.live u.V X).pts, dist y x ≤ dist q x := ⟨q,hq,le_rfl⟩
    exact ⟨p.reach s (dist q x),fun _ e => ⟨p.determined d true u f1.sub hx h e,
      p.determined d false u g1.sub hx h e⟩⟩
  filter_upwards [good] with X hx X' e
  exact ⟨p.determined d true u f1.sub hx (p.found hx) e,
    p.determined d false u g1.sub hx (p.found hx) e⟩

/-- One deterministic rule for the two marked thinnings. The rules
are defined and equivariant on every input and their laws and coding
radii are valid for any Poisson input with the prescribed intensity. -/
theorem homogeneous (F : FrameFamily S) (ha : 0 < a) (hb : 0 < b) :
    ∃ Y Z, MarkedPair S a b Y Z := by
  rcases le_total b a with h|h
  · exact ordered_pair F hb h
  obtain ⟨Z,Y,t⟩ := ordered_pair F ha h
  exact ⟨Y,Z,t.swap⟩

end Homogeneous
