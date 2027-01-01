module

public import ConditionalCost

@[expose] public section

/-! # The prediction loss dominates the frequency of the geometric event -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable [IsProbabilityMeasure ν] {R : ℝ} {t : CodeTable d} {Ψ : ProductMap d} {A : AbsMap d}

theorem Detailed.reverse_data (p : Detailed μ ν t Ψ A) (P : Poisson volume r μ) (hr : 0 < r) :
    ∃ G : Process d × Process d → Process d, MeasurePreserving G (μ.prod ν) μ ∧
    ∀ᵐ u ∂μ.prod ν, ProductStep ν (G u) u.1 u.2 ∧ (G u ∈ (euclideanSlots d).valid) ∧ Ψ (G u) = u := by
  obtain ⟨G,h,_,e⟩ := p.first.symmetric
  refine ⟨G,h.mp,?_⟩
  filter_upwards [h.mp.quasiMeasurePreserving.ae p.shows,
    h.mp.quasiMeasurePreserving.ae ((euclideanSlots d).ae_valid P (plentiful P hr)),e]
    with u b v l
  change ProductStep ν (G u) (Ψ (G u)).1 (Ψ (G u)).2 at b
  rw [l] at b
  exact ⟨b,v,l⟩

def bad (d : ℕ) [NeZero d] (R : ℝ) : Set (Process d) := read ⁻¹' failedSource d (R/8)

theorem Detailed.risk (p : Detailed μ ν t Ψ A) (P : Poisson volume r μ) (hr : 0 < r)
    (Q : Poisson volume b ν) (hb : 0 < b) (l : 100 ≤ R)
    {F f : Process d → Process d} (mf : Measurable f) (mF : Measurable F) (he : F =ᵐ[μ] A ∘ Ψ) :
    cost d r * (law ν).real (threat d R) ≤ μ.real (bad d R) +
      μ.real {x | f (cut (ball 0 R) x) ≠ cut (ball 0 1) (F x)} := by
  have := P.prob
  obtain ⟨G,mp,h⟩ := p.reverse_data P hr
  let B := toMeasurable μ (bad d R)
  let E := {x | f (cut (ball 0 R) x) ≠ cut (ball 0 1) (F x)}
  let V := Prod.fst ⁻¹' B ∪ G ⁻¹' E
  have mb : MeasurableSet B := measurableSet_toMeasurable _ _
  have me : MeasurableSet E :=
    (measurableSet_eq_fun (mf.comp (measurable_cut measurableSet_ball))
      ((measurable_cut measurableSet_ball).comp mF)).compl
  have mv : MeasurableSet V := (mb.preimage measurable_fst).union (me.preimage mp.measurable)
  refine le_trans (b := (μ.prod ν).real V) ?_ ?_
  · rw [← (chart_law Q hb).measureReal_preimage (threat_meas d R).nullMeasurableSet]
    refine outer_cost (cost_pos d hr).le mv ((threat_meas d R).preimage
      (chart_law Q hb).measurable) ?_
    have a := (h.and (mp.quasiMeasurePreserving.ae he)).and p.records
    have u := Measure.ae_ae_of_ae_prod ((IsoAt.swap ν μ).mp.quasiMeasurePreserving.ae a)
    filter_upwards [u] with y hy e
    refine conditioned (t := t) (A := A) P hr (hy.mono fun x j => j.2) e
      (mv.preimage measurable_prodMk_right) (hy.mono fun x j => j.1) ?_
    rintro x z ⟨⟨px,vx,ex⟩,fx⟩ ⟨⟨pz,vz,ez⟩,fz⟩ nx nz m
    have s : x ∉ bad d R := fun a => nx (Or.inl (subset_toMeasurable μ _ a))
    have j : Match (IsometryEquiv.refl _) R (G (x,y)) (G (z,y)) :=
      ProductStep.reverse px pz vx vz l s m
    have b : cut (ball 0 R) (G (x,y)) = cut (ball 0 R) (G (z,y)) :=
      eq_cut fun u hu => j u (mem_ball.mp hu).le
    have k : G (x,y) ∉ E := fun a => nx (Or.inr a)
    have o : G (z,y) ∉ E := fun a => nz (Or.inr a)
    simp only [E,mem_ofPred_eq,not_not,ne_eq] at k o
    dsimp only [comp_apply,Prod.swap_prod_mk] at ex ez fx fz
    rw [b,fx,ex] at k
    rw [fz,ez] at o
    exact k.symm.trans o
  refine (measureReal_union_le _ _).trans_eq ?_
  rw [mp.measureReal_preimage me.nullMeasurableSet,
    measurePreserving_fst.measureReal_preimage mb.nullMeasurableSet]
  simp only [B,measureReal_def,measure_toMeasurable]
  rfl

end UniversalPoisson.Local
