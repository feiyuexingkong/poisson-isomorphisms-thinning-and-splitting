module

public import CoupledCounts

@[expose] public section

/-! # Spatial samples of a concatenated record -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config Forest

variable {T E : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
  {K : T → Measure E} (c : Code T E K) (t : T) {u v w : ℝ} {n m : ℕ}

theorem append_early (e : word w = append n (word u,word v)) (l : m ≤ n) :
    readLeaf c ((m,t),word w) = readLeaf c ((m,t),word u) := by
  apply congrArg (draw (n := m))
  funext i
  simp only [letters,e,append,ite_eq_left (lt_of_lt_of_le i.isLt l)]

def DistinctLetters (u : ℝ) := ∀ k, Injective (letters c t (word u) k)

omit [MetricSpace E] in
theorem distinct_ae [MeasurableEq E] [IsProbabilityMeasure (K t)] [NullSingletonClass (K t)] :
    ∀ᵐ u ∂unitLaw, DistinctLetters c t u := by
  have hw : MeasurePreserving word unitLaw streamLaw := ⟨word_meas,word_law⟩
  exact ae_all_iff.mpr fun k => ((letters_mp c t k).comp hw).quasiMeasurePreserving.ae
    (IIDCloud.ae_injective (K t) k)

theorem append_total (e : word w = append n (word u,word v))
    (hu : DistinctLetters c t u) (hv : DistinctLetters c t v) (hw : DistinctLetters c t w)
    (m : ℕ) :
    let x := readLeaf c ((n,t),word u)
    let y := readLeaf c ((m,t),word v)
    readLeaf c ((n+m,t),word w) = join (x,y) ∧ Disjoint x.pts y.pts := by
  let a := fun i : Fin n => (⟨i.val, by omega⟩ : Fin (n+m))
  let b := fun j : Fin m => (⟨n+j.val, by omega⟩ : Fin (n+m))
  let f := letters c t (word w) (n+m)
  have left (i : Fin n) : f (a i) = letters c t (word u) n i := by
    simp only [f,a,letters,e,append,ite_eq_left i.isLt]
  have right (j : Fin m) : f (b j) = letters c t (word v) m j := by
    simp only [f,b,letters,e,append,ite_eq_right (show ¬ n+j.val < n by omega),
      Nat.add_sub_cancel_left]
  constructor
  · refine Config.ext (Set.ext fun z => ?_)
    change z ∈ (draw f).pts ↔ z ∈ (draw (letters c t (word u) n)).pts ∪
      (draw (letters c t (word v) m)).pts
    rw [mem_union,mem_draw (hw _),mem_draw (hu _),mem_draw (hv _)]
    constructor
    · rintro ⟨k,rfl⟩
      by_cases h : k.val < n
      · exact Or.inl ⟨⟨k,h⟩,(left _).symm⟩
      · let j : Fin m := ⟨k.val-n,by omega⟩
        have q : b j = k := Fin.ext (Nat.add_sub_of_le (le_of_not_gt h))
        exact Or.inr ⟨j,(right j).symm.trans (congrArg f q)⟩
    · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
      · exact ⟨a i,left i⟩
      · exact ⟨b j,right j⟩
  · apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨i,rfl⟩ := (mem_draw (hu n)).mp hz
    obtain ⟨j,he⟩ := (mem_draw (hv m)).mp hy
    have eq := hw (n+m) ((left i).trans ((right j).trans he).symm)
    have : i.val = n + j.val := congrArg Fin.val eq
    omega

end UniversalPoisson.Tree
