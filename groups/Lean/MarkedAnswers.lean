module

public import MarkedObservation

@[expose] public section

/-!
# Deterministic answers on genuine group windows

The predictor fills the complement of the observed coset with the
empty configuration. This canonical extension already succeeds whenever
the opposite color occurs inside, and also on an empty observation.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

open Marked Binary

namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (D : Block G)

def joinMarks (A : Coloring (G ⧸ D.H) D.H) : Config G → Config (G × ℝ) :=
  D.sew ∘ A ∘ D.unroll

lemma sewn_local {A B : D.MarkField} {K : Set G}
    (q : ∀ z ∈ K, A (D.index z) = B (D.index z)) :
    (D.sew A).pts ∩ band K = (D.sew B).pts ∩ band K := by
  ext ⟨z,u⟩
  apply and_congr_left
  intro h
  have e := q z h.1
  obtain ⟨x,hx⟩ := D.placed z
  rw [← hx,D.mem_sew,D.mem_sew,e]

lemma same_read {X Y : Config G} {K : Set G} (s : X.pts ∩ K = Y.pts ∩ K)
    (i : G ⧸ D.H) (sub : ∀ z, D.place i z ∈ K) :
    D.unroll X i = D.unroll Y i := by
  ext z
  rw [unroll,unroll,D.mem_read,D.mem_read]
  have e := Set.ext_iff.mp s (D.place i z)
  simpa only [mem_inter_iff,sub z,and_true] using e

end Block

namespace Tower
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Tower G) {A B : Coloring U.Site U.base.H} (x : G) (k : ℕ)

abbrev sizeBox := bound (U.compact_box x k)

lemma blank_site {X : Config G}
    (e : Config.cut (U.sizeBox x k) X = ∅)
    (i : U.Site) (hi : i ∈ U.nest.cell (U.base.index x) k) :
    U.base.unroll X i = ∅ := by
  ext z
  rw [Block.unroll,Block.mem_read]
  have h := Config.mem_cut (U.sizeBox x k) X (U.base.place i z)
  rw [e,and_iff_left ((U.box_chart x i z k).mpr hi)] at h
  exact h.symm.trans (by simp)

lemma blank_mark {X : Config G}
    (e : ∀ i ∈ U.nest.cell (U.base.index x) k, B (U.base.unroll X) i = ∅) :
    look (U.sizeBox x k) (U.base.joinMarks B) X = ∅ := by
  ext ⟨y,t⟩
  simp only [look,comp_apply,Config.mem_cut,pts_empty,Finset.notMem_empty,iff_false]
  rintro ⟨hy,hk⟩
  have m := e _ ((U.box_site x y k).mp hk.1)
  obtain ⟨z,hz⟩ := U.base.placed y
  rw [← hz,Block.joinMarks,comp_apply,comp_apply,Block.mem_sew,m] at hy
  simp at hy

theorem answers [MeasurableSpace G] {μ : Measure (Config G)}
    (s : ∀ X i, Allocated (X i) (erase (A X i)) (erase (B X i)))
    (p : AnswersCell U.nest A B) :
    Answers μ (Config.cut (U.sizeBox x k))
      (look (U.sizeBox x k) (U.base.joinMarks A)) (look (U.sizeBox x k) (U.base.joinMarks B))
      (look (U.sizeBox x k) (U.base.joinMarks A) ∘ finiteConfig) := by
  apply Eventually.of_forall
  intro X hx
  let Y := finiteConfig (Config.cut (U.sizeBox x k) X)
  have same := (extend_cut (U.sizeBox x k) X).symm
  let a := U.base.unroll X
  let b := U.base.unroll Y
  have e (i) (hi : i ∈ U.nest.cell (U.base.index x) k) : a i = b i :=
    U.base.same_read same i (fun z => (U.box_chart x i z k).mpr hi)
  have q (y : G) (hy : y ∈ U.box x k) : A a (U.base.index y) = A b (U.base.index y) := by
    have h := (U.box_site x y k).mp hy
    apply p a b _ k
    · rw [U.nest.same h]
      exact e
    rw [U.nest.same h]
    rcases hx with hx|hx
    · left
      apply erase_eq_empty.mp
      ext z
      have hv := (s a (U.base.index y) z).1
      rw [show a (U.base.index y) = ∅ from U.blank_site x k hx _ h] at hv
      simp only [pts_empty,Finset.notMem_empty,false_iff,not_or] at hv
      simp [hv.1]
    · right
      by_contra! no
      exact hx (U.blank_mark x k no)
  have aux := U.base.sewn_local q
  ext z
  simp only [look,comp_apply,Block.joinMarks,Config.mem_cut]
  exact (Set.ext_iff.mp aux z).symm

end Tower
end PoissonGroups
