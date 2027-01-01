module

public import LabelLaw

@[expose] public section

/-!
# Countably many colors from one bounded window

Index the designated color separately. The two nonempty classes of
other colors may be finite or countably infinite. Their internal
independence is asserted for every finite subfamily of configuration
valued random variables, including all positions and marks.
-/

open MeasureTheory Set Function Filter TopologicalSpace
open UniversalPoisson.Codes
open scoped ENNReal Pointwise
noncomputable section
namespace PoissonGroups
namespace Labels

variable {I J G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {w : I → ℝ} {v : J → ℝ} {a : ℝ}

def Region (Y : I → Config G → Config (G × ℝ)) (X : Config G) :=
  {z | ∃ i, z ∈ positions (Y i X)}

def Exclusive (Y : I → Config G → Config (G × ℝ)) :=
  ∀ X z i j, z ∈ positions (Y i X) → z ∈ positions (Y j X) → i = j

structure Many (η : Measure G) (a : ℝ) (w : I → ℝ) (v : J → ℝ)
    (H : Subgroup G) (A : Config G → Config G)
    (B : I → Config G → Config (G × ℝ)) (C : J → Config G → Config (G × ℝ)) : Prop where
  plain : PlainWindow H A
  left : ∀ i, MarkWindow H (B i)
  right : ∀ j, MarkWindow H (C j)
  disjointB : Exclusive B
  disjointC : Exclusive C
  partition : ∀ X z, (z ∈ X.pts ↔ z ∈ (A X).pts ∨ z ∈ Region B X ∨ z ∈ Region C X) ∧
    (z ∈ (A X).pts → z ∉ Region B X ∧ z ∉ Region C X) ∧
    (z ∈ Region B X → z ∉ Region C X)
  laws : ∀ μ, Config.Poisson η (a + ((∑' i, w i) + ∑' j, v j)) μ →
    Config.Poisson η a (μ.map A) ∧ Independent η w μ B ∧ Independent η v μ C

variable [BorelSpace G] [SecondCountableTopology G] [T2Space G] [WeaklyLocallyCompactSpace G]
  [Countable I] [Countable J] [Nonempty I] [Nonempty J]

theorem many (η : Measure G) [η.IsHaarMeasure] (hnd : ¬ DiscreteTopology G)
    (large : LargeBlocks η) (ha : 0 < a)
    (pw : ∀ i, 0 < w i) (sw : Summable w) (pv : ∀ j, 0 < v j) (sv : Summable v) :
    ∃ D : Block G, ∃ A B C, Many η a w v D.H A B C := by
  have hb := total_pos pw sw.hasSum
  have hc := total_pos pv sv.hasSum
  obtain ⟨D,A,B,C,h⟩ := Three.group η hnd large ha hb hc
  obtain ⟨x⟩ := draw pw sw.hasSum
  obtain ⟨y⟩ := draw pv sv.hasSum
  refine ⟨D,A,x.act h.left,y.act h.right,h.plain,x.window h.left,y.window h.right,
    fun X z => (x.partition h.left X z).2,fun X z => (y.partition h.right X z).2,?_,?_⟩
  · intro X z
    have e : z ∈ Region (x.act h.left) X ↔ z ∈ positions (B X) := (x.partition h.left X z).1.symm
    have e' : z ∈ Region (y.act h.right) X ↔ z ∈ positions (C X) :=
      (y.partition h.right X z).1.symm
    rw [e,e']
    exact h.partition X z
  intro μ hm
  obtain ⟨la,lb,lc⟩ := h.laws μ hm
  exact ⟨la,x.independent h.left lb hb pw,y.independent h.right lc hc pv⟩

end Labels
end PoissonGroups
