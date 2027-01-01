module

public import LabelDraw

@[expose] public section

/-!
# Reading the label and the retained mark of every point

Relabeling a marked process preserves the deterministic coding window.
The resulting classes partition the original positions pointwise.
-/

open MeasureTheory Set Function TopologicalSpace Filter
open UniversalPoisson.Codes
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups
namespace Labels
namespace Draw

variable {I : Type*} {w : I → ℝ} {r : ℝ} (d : Draw w r)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] {H : Subgroup G} {F : Config G → Config (G × ℝ)}
    (h : MarkWindow H F)

def act (i : I) (X : Config G) : Config (G × ℝ) where
  pts := {p | ∃ u, (p.1,u) ∈ (F X).pts ∧ d.label u = i ∧ d.mark u = p.2}
  finite K hk := by
    have f := h.finite X _ (hk.image continuous_fst)
    refine (f.image (Prod.map id d.mark)).subset ?_
    rintro ⟨z,v⟩ ⟨⟨u,hu,_,rfl⟩,hz⟩
    exact ⟨(z,u),⟨hu,(z,d.mark u),hz,rfl⟩,rfl⟩

def pull (i : I) (U : Set (G × ℝ)) :=
  {p : G × ℝ | d.label p.2 = i ∧ (p.1,d.mark p.2) ∈ U}

omit [IsTopologicalGroup G] [Group G] [TopologicalSpace G] in
lemma pull_meas (i : I) {U : Set (G × ℝ)} (mu : MeasurableSet U) :
    MeasurableSet (d.pull i U) :=
  ((d.measurable i).preimage measurable_snd).inter
    (mu.preimage (measurable_fst.prodMk (d.mm.comp measurable_snd)))

lemma act_void (i : I) (U : Set (G × ℝ)) :
    d.act h i ⁻¹' Config.miss U = F ⁻¹' Config.miss (d.pull i U) := by
  ext X
  constructor
  · intro hx y hy e
    exact hx (y.1,d.mark y.2) ⟨y.2,hy,e.1,rfl⟩ e.2
  rintro hx ⟨z,v⟩ ⟨u,hu,hi,hv⟩ hy
  change d.mark u = v at hv
  subst v
  exact hx (z,u) hu ⟨hi,hy⟩

lemma partition (X : Config G) (z : G) :
    (z ∈ positions (F X) ↔ ∃ i, z ∈ positions (d.act h i X)) ∧
      ∀ i j, z ∈ positions (d.act h i X) → z ∈ positions (d.act h j X) → i = j := by
  constructor
  · constructor
    · rintro ⟨u,hu⟩
      exact ⟨d.label u,d.mark u,u,hu,rfl,rfl⟩
    rintro ⟨i,v,u,hu,_,_⟩
    exact ⟨u,hu⟩
  rintro i j ⟨v,u,hu,hi,_⟩ ⟨v',u',hu',hj,_⟩
  exact hi.symm.trans ((congrArg d.label (h.single X _ _ _ hu hu')).trans hj)

variable [BorelSpace G] [T2Space G] [SigmaCompactSpace G]

theorem window (i : I) : MarkWindow H (d.act h i) := by
  constructor
  · apply measurable_generateFrom (s := Config.generators (G × ℝ))
    rintro _ ⟨U,mu,_,rfl⟩
    rw [d.act_void]
    exact h.meas (Config.miss_all (d.pull_meas i mu))
  · rintro X z v v' ⟨u,hu,_,huv⟩ ⟨u',hu',_,huv'⟩
    exact huv.symm.trans ((congrArg d.mark (h.single X _ _ _ hu hu')).trans huv')
  · intro X K hk
    refine ((h.finite X _ hk).image (Prod.map id d.mark)).subset ?_
    rintro ⟨z,v⟩ ⟨⟨u,hu,_,huv⟩,hz⟩
    exact ⟨(z,u),⟨hu,hz⟩,Prod.ext rfl huv⟩
  · intro t X
    ext ⟨z,v⟩
    constructor
    · rintro ⟨u,hu,hi,hv⟩
      rw [h.equiv] at hu
      obtain ⟨⟨y,b⟩,hy,e⟩ := hu
      change (t*y,b) = (z,u) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨(y,v),⟨b,hy,hi,hv⟩,rfl⟩
    rintro ⟨⟨y,b⟩,⟨u,hu,hi,hv⟩,e⟩
    change (t*y,b) = (z,v) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    refine ⟨u,?_,hi,hv⟩
    rw [h.equiv]
    exact ⟨(y,u),hu,rfl⟩
  intro K X Y he
  ext ⟨z,v⟩
  by_cases hz : z ∈ K
  · have e (u : ℝ) : (z,u) ∈ (F X).pts ↔ (z,u) ∈ (F Y).pts := by
      simpa only [mem_inter_iff,mem_preimage,hz,and_true] using
        Set.ext_iff.mp (h.window K X Y he) (z,u)
    simp only [mem_inter_iff,act,mem_ofPred_eq,e]
  simp [hz]

end Draw
end Labels
end PoissonGroups
