module

public import AbsLocal

@[expose] public section

/-! # Common conull representation and isometry covariance -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable [IsProbabilityMeasure ν] {x x' z z' : Process d} {t : CodeTable d}

def Ready (ν : Measure (Process d)) [IsProbabilityMeasure ν] (t : CodeTable d)
    (x z : Process d) : Prop := ∃ a y, ProductStep ν x a y ∧ AbsStep t a y z

theorem Ready.respects (Q : Poisson volume b ν) (h : Ready ν t x z) (B : ℝ) :
    ∃ n : ℕ, ∀ (g : Space d ≃ᵢ Space d) {x' z' : Process d}, Ready ν t x' z' →
      Match g n x x' → Match g B z z' := by
  obtain ⟨a,y,h,p⟩ := h
  obtain ⟨R,c,l⟩ := ((p.reg.checks B).and (eventually_ge_atTop 0)).exists
  obtain ⟨T,f⟩ := ProductStep.locality Q h (R+50) (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_ge T
  refine ⟨n,?_⟩
  rintro g x' z' ⟨a',y',h',q⟩ m
  obtain ⟨u,v⟩ := f g h' (m.shrink hn)
  exact AbsStep.locality p q v u c

theorem Ready.carry_eq (Q : Poisson volume b ν) (h : Ready ν t x z) (g : Space d ≃ᵢ Space d)
    (j : Ready ν t (carry g x) z') : z' = carry g z := by
  apply Config.ext
  ext w
  obtain ⟨w,rfl⟩ := g.surjective w
  obtain ⟨_,f⟩ := h.respects Q (dist w 0)
  rw [carry_mem]
  exact (f g j (fun u _ => (carry_mem g _ u).symm) w le_rfl).symm

theorem Ready.sees (Q : Poisson volume b ν) {F : Process d → Process d}
    (h : Ready ν t x (F x)) (k : ℕ) :
    ∃ n, localOn {u | Ready ν t u (F u)} F x n k := by
  obtain ⟨n,f⟩ := h.respects Q k
  refine ⟨n,?_⟩
  intro y hy e
  have m : Match (IsometryEquiv.refl _) n x y :=
    fun v hv => eq_on e.symm (mem_closedBall.mpr hv)
  exact eq_cut fun v hv => (f (IsometryEquiv.refl _) (z' := F y) hy m v
    (mem_closedBall.mp hv)).symm

theorem assembled {P : ℝ≥0 → Measure (Process d)} (p : Laws P)
    (Q : Poisson volume b ν) (hb : 0 < b) :
    ∃ (t : CodeTable d) (F : Process d → Process d), Measurable F ∧
      ∀ r, 0 < r → IsoAt (P r) ν F ∧ ∀ᵐ x ∂P r, Ready ν t x (F x) := by
  obtain ⟨Ψ,m,u⟩ := with_packet p Q
  obtain ⟨t,A,l,v⟩ := with_abs p Q hb
  refine ⟨t,A ∘ Ψ,l.comp m,fun r hr => ?_⟩
  obtain ⟨a,j⟩ := u r hr
  obtain ⟨c,h⟩ := v r hr
  refine ⟨c.comp a,?_⟩
  filter_upwards [j,a.mp.quasiMeasurePreserving.ae h] with x hx hy
  exact ⟨_,_,hx,hy⟩

end UniversalPoisson.Local
