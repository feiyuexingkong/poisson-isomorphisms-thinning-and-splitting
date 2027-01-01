module

public import AllDecode

@[expose] public section

/-! # Almost sure identities in the absorption step -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

structure Recorded (t : CodeTable d) (a y z : Process d) : Prop extends AbsStep t a y z where
  geometry : chart z = chart y
  letters : noise z = record t (chart y,a,noise y)
  known : ∀ i, decodes (t (chart y) i) a (noise y i)

omit [NeZero d] in
theorem exposed_again (ρ : Measure (Data (Space d))) [IsProbabilityMeasure ρ] :
    ∀ᵐ p ∂(ρ.prod (seeds ℕ)).prod (seeds Idx), openMarks (closeMarks p) = p := by
  apply (openMarks_iso ρ ℕ).back_again (closeMarks_iso ρ ℕ).mp.measurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae close_expose] with w hw
  exact Prod.ext rfl hw

theorem assembled_record {P : ℝ≥0 → Measure (Process d)} (p : Laws P)
    (Q : Poisson volume b ν) (hb : 0 < b) :
    ∃ (t : CodeTable d) (A : Process d × Process d → Process d), Measurable t ∧
      (∀ᵐ w ∂law ν, ∃ l : nodes w → ℕ, (Levels.cells d).Hierarchy (t w ∘ Subtype.val) l) ∧
      Measurable A ∧
      ∀ r, 0 < r → IsoAt ((P r).prod ν) ν A ∧
        ∀ᵐ u ∂(P r).prod ν, Recorded t u.1 u.2 (A u) := by
  have := Q.prob
  have pr : IsProbabilityMeasure (ν.map data) := base_probability (realized d).describe_meas
  obtain ⟨t,m,h⟩ := random_real Q hb
  have H : ∀ᵐ w ∂law ν, ∃ l : nodes w → ℕ,
      (Levels.cells d).Hierarchy (t w ∘ Subtype.val) l := by
    filter_upwards [h] with w hw
    obtain ⟨g,e⟩ := hw
    refine ⟨fun i => i.val.2,?_⟩
    rw [e]
    exact hierarchy g
  let A := absorb read undo (record t)
  have step (r : ℝ≥0) (hr : 0 < r) : IsoAt ((P r).prod ν) ν A ∧
      ∀ᵐ u ∂(P r).prod ν, Recorded t u.1 u.2 (A u) := by
    have := (p r hr).prob
    have src := before (μ := P r) Q hb
    have mid : IsoAt ((law ν).prod ((P r).prod (seeds Idx)))
        ((law ν).prod (seeds Idx)) (keepFirst (record t)) :=
      (Levels.cells d).active_random (P := P) p (S := nodes) nodes_meas m H hr
    let s := euclideanSlots d
    have ret : IsoAt ((P r).prod ν) (law ν) (fun u => feed t u.1 u.2) :=
      (closeMarks_iso (ν.map data) ℕ).comp (mid.comp src)
    have iso : IsoAt ((P r).prod ν) ν A := (s.restore_iso Q (plentiful Q hb)).comp ret
    have hi : ∀ᵐ w ∂law ν, Injective w.2 := Measure.quasiMeasurePreserving_snd.ae almost_injective
    have ok := (measurePreserving_fst.comp src.mp).quasiMeasurePreserving.ae (h.and hi)
    refine ⟨iso,?_⟩
    filter_upwards [ok,src.mp.quasiMeasurePreserving.ae (all_decode (p r hr) m _),
      (mid.comp src).mp.quasiMeasurePreserving.ae (exposed_again _),ret.mp.quasiMeasurePreserving.ae (read_undo Q hb),
      iso.mp.quasiMeasurePreserving.ae (s.ae_valid Q (plentiful Q hb))] with u hx hd hu he hv
    obtain ⟨⟨g,e⟩,i⟩ := hx
    have a : read (A u) = feed t u.1 u.2 := he
    have eq : entry (A u) = (chart u.2,record t (chart u.2,u.1,noise u.2)) := by
      unfold entry
      rw [a]
      exact hu
    have e1 := congrArg Prod.fst eq
    have e2 := congrArg Prod.snd eq
    exact ⟨⟨⟨congrArg Prod.fst he,hv⟩,g,i,congrFun e,he⟩,e1,e2,hd⟩
  exact ⟨t,A,m,H,(step b hb).1.mp.measurable,step⟩

theorem with_record {P : ℝ≥0 → Measure (Process d)} (p : Laws P)
    (Q : Poisson volume b ν) (hb : 0 < b) :
    ∃ (t : CodeTable d) (A : Process d × Process d → Process d), Measurable A ∧
      ∀ r, 0 < r → IsoAt ((P r).prod ν) ν A ∧
        ∀ᵐ u ∂(P r).prod ν, Recorded t u.1 u.2 (A u) := by
  obtain ⟨t,A,_,_,m,h⟩ := assembled_record p Q hb
  exact ⟨t,A,m,h⟩

theorem with_abs {P : ℝ≥0 → Measure (Process d)} (p : Laws P)
    (Q : Poisson volume b ν) (hb : 0 < b) :
    ∃ (t : CodeTable d) (A : Process d × Process d → Process d), Measurable A ∧
      ∀ r, 0 < r → IsoAt ((P r).prod ν) ν A ∧
        ∀ᵐ u ∂(P r).prod ν, AbsStep t u.1 u.2 (A u) := by
  obtain ⟨t,A,m,h⟩ := with_record p Q hb
  exact ⟨t,A,m,fun r hr => ⟨(h r hr).1,(h r hr).2.mono fun _ l => l.toAbsStep⟩⟩

end UniversalPoisson.Local
