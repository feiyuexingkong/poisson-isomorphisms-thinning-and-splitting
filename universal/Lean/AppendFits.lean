module

public import AppendDraw
public import DisjointJoin

@[expose] public section

/-! # Earlier configurations are unchanged, the terminal one is a disjoint union -/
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

variable {d}

omit [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]
  [Nonempty E] [SFinite η] [NullSingletonClass η] in
theorem datum_join {x x' y y' : Config E} {b : T}
    (hx : d.datum (b,x) = d.datum (b,x')) (hy : d.datum (b,y) = d.datum (b,y'))
    (a : Disjoint x.pts y.pts) (a' : Disjoint x'.pts y'.pts) :
    d.datum (b,Config.join (x,y)) = d.datum (b,Config.join (x',y')) := by
  by_cases h : b ∈ d.leaves
  · simp only [datum,ite_eq_left h,Prod.mk.injEq,and_true] at hx hy
    rw [hx,hy]
  · simp only [datum,ite_eq_right h,Prod.mk.injEq,true_and] at hx hy ⊢
    funext j
    have v := (d.bdd b).subset (d.sub b j)
    rw [count_sum a v,count_sum a' v,congrFun hx j,congrFun hy j]

variable {x y : Config E} {u v w : I → ℝ}

def Appended (A : T → Set E) (t : I → T) (x : Config E) (u v w : I → ℝ) : Prop :=
  ∀ i, word (w i) = append (count (A (t i)) x) (word (u i),word (v i))

def Clean (d : CellsData η A) (t : I → T) (u : I → ℝ) :=
  ∀ i, DistinctLetters d.sampler (t i) (u i)

omit [Nonempty E] [SecondCountableTopology E] [OpensMeasurableSpace E] in
theorem clean_ae [Countable I] : ∀ᵐ u ∂seeds I, d.Clean t u := by
  apply ae_all_iff.mpr
  intro i
  let : IsProbabilityMeasure (normalized η (A (t i))) :=
    normalized_probability (d.cells.pos _) (d.cells.finite _)
  let : NullSingletonClass (normalized η (A (t i))) :=
    inferInstanceAs (NullSingletonClass (d.cells.kernel (t i)))
  have mp : MeasurePreserving (fun u : I → ℝ => u i) (seeds I) unitLaw :=
    measurePreserving_eval_infinitePi _ _
  exact mp.quasiMeasurePreserving.ae (distinct_ae d.sampler (t i))

theorem Fits.early (hy : d.Fits t y u) (e : Appended A t x u v w)
    (le : ∀ i, count (A (t i)) y ≤ count (A (t i)) x) :
    d.Fits t y w := by
  intro i
  change d.datum (t i,readLeaf d.sampler ((count (A (t i)) y,t i),word (w i))) = _
  rw [append_early d.sampler _ (e i) (le i)]
  exact hy i

theorem Fits.total (hx : d.Fits t x u) (hy : d.Fits t y v)
    (a : Disjoint x.pts y.pts) (e : Appended A t x u v w)
    (hu : d.Clean t u) (hv : d.Clean t v) (hw : d.Clean t w) :
    d.Fits t (Config.join (x,y)) w := by
  intro i
  obtain ⟨he,hd⟩ := append_total d.sampler _ (e i) (hu i) (hv i) (hw i) (count (A (t i)) y)
  have c : cut (A (t i)) (Config.join (x,y)) =
      Config.join (cut (A (t i)) x,cut (A (t i)) y) :=
    Config.ext (union_inter_distrib_right ..)
  change d.datum (t i,readLeaf d.sampler ((count (A (t i)) (Config.join (x,y)),t i),word (w i))) = _
  rw [count_sum a (d.bdd _),he,c]
  exact datum_join (hx i) (hy i) hd (a.mono inter_subset_left inter_subset_left)

end CellsData

end UniversalPoisson.Tree
