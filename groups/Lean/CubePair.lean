module

public import CubeCost
public import Diffuse
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

@[expose] public section

/-!
# From a pair statistic to cuts on arbitrary finite products

Encode the labelled array of pair statistics. One entry witnesses
diffuseness for each coordinate. The statistic need not be symmetric here.
-/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace Cube

variable {I S : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace S]
variable {G : Set (S ≃ᵐ S)} {ν : Measure S} [IsProbabilityMeasure ν]
variable {r : S × S → ℝ}

def entries (r : S × S → ℝ) (x : I → S) : I × I → ℝ := fun e => r (x e.1,x e.2)

def pairCode (I : Type*) [Fintype I] (r : S × S → ℝ) (x : I → S) : ℝ :=
  embeddingReal (I × I → ℝ) (entries r x)

omit [DecidableEq I] in
lemma pairCode_meas (mr : Measurable r) : Measurable (pairCode I r) := by
  apply (measurable_embeddingReal _).comp
  apply Measurable.of_eval
  intro e
  exact mr.comp ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2))

omit [DecidableEq I] in
lemma pairCode_invariant (sr : ∀ g ∈ G, ∀ x y, r (g x,g y) = r (x,y)) :
    Invariant G (pairCode I r) := by
  intro g hg x
  unfold pairCode
  apply congrArg
  funext e
  exact sr g hg _ _

lemma pairCode_diffuse [Nontrivial I] (hd : Boxes.Diffuse ν r) :
    DiffuseCode (fun _ : I => ν) (pairCode I r) := by
  let M := fun _ : I => ν
  intro i
  obtain ⟨j,hj⟩ := exists_ne i
  filter_upwards [(measurePreserving_eval M j).quasiMeasurePreserving.ae hd] with x hx
  intro t
  by_cases hit : ∃ v, pairCode I r v = t
  · obtain ⟨v,rfl⟩ := hit
    filter_upwards [(measurePreserving_eval M i).quasiMeasurePreserving.ae
      (hx (r (v j,v i)))] with y hy
    intro eq
    have hg : entries r (firstFresh i (x,y)) = entries r v :=
      (measurableEmbedding_embeddingReal _).injective eq
    have a := congrFun hg (j,i)
    simp only [entries,fresh_eq,fresh_neq hj] at a
    exact hy a
  · exact ae_of_all _ (fun y he => hit ⟨_,he⟩)

theorem cuts_of_pair [Nontrivial I] (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (mr : Measurable r) (hd : Boxes.Diffuse ν r)
    (sr : ∀ g ∈ G, ∀ x y, r (g x,g y) = r (x,y)) :
    Cuts (fun _ : I => ν) G :=
  cuts_of_code (fun g hg _ => hG g hg) (pairCode_meas mr)
    (pairCode_diffuse hd) (pairCode_invariant sr)

end Cube
end EquivariantThinning
