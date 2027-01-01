module

public import PushConfig

@[expose] public section

/-!
# The decision at a typical point

The exceptional set for each symmetry is allowed to depend on that
symmetry. A Fubini argument removes the spatial variable almost surely.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups
namespace Config

variable {S : Type*} [TopologicalSpace S] [Group S] [IsTopologicalGroup S]
  {F : Config S → Config S}

def root (p : S × Config S) := insertPoint (shift p)

def decideAt (F : Config S → Config S) (p : S × Config S) := p.1 ∈ (F (root p)).pts

lemma root_translate (t : S) (p : S × Config S) :
    (root (t*p.1,p.2)).pts = (t * ·) '' (root p).pts := by
  change insert (t*p.1) _ = (t * ·) '' insert p.1 _
  rw [image_insert_eq]
  apply congrArg (insert (t*p.1))
  simp only [shift,translate_eq,push,image_image]
  apply congrArg (fun f => f '' p.2.pts)
  funext y
  exact mul_assoc _ _ _

lemma root_action (e : S ≃ₜ* S) (p : S × Config S) :
    (root (e p.1,push e.toHomeomorph p.2)).pts = e '' (root p).pts := by
  change insert (e p.1) _ = e '' insert p.1 _
  rw [image_insert_eq]
  apply congrArg (insert (e p.1))
  simp only [shift,translate_eq,push,image_image]
  apply congrArg (fun f => f '' p.2.pts)
  funext y
  exact (map_mul e _ _).symm

variable [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [T2Space S]
  [StandardBorelSpace S] [SigmaCompactSpace S]
  {η : Measure S} [η.IsHaarMeasure] {μ : Measure (Config S)} {a : ℝ}

lemma measurable_decide (mf : Measurable F) :
    MeasurableSet {p | decideAt F p} :=
  member.preimage (measurable_fst.prodMk (mf.comp
    (measurable_insertPoint.comp (measurable_fst.prodMk measurable_translate))))

variable [WeaklyLocallyCompactSpace S] [NullSingletonClass η]

lemma Poisson.rooted_symmetry (hm : Poisson η a μ) (ha : 0 < a)
    {f : S → S} (inj : Injective f) (hf : Commutes f F μ)
    (T : S × Config S → S × Config S) (loc : ∀ p, (T p).1 = f p.1)
    (eq : ∀ p, (root (T p)).pts = f '' (root p).pts) :
    ∀ᵐ p ∂η.prod μ, decideAt F (T p) ↔ decideAt F p := by
  have h := hm.shift_mp.quasiMeasurePreserving.ae (hm.ae_insert ha hf)
  filter_upwards [h] with p hp
  unfold decideAt
  rw [loc,hp _ (eq p),inj.mem_set_image]
  rfl

lemma Poisson.at_origin [η.IsMulRightInvariant] (hm : Poisson η a μ)
    (ha : 0 < a) (mf : Measurable F) (tr : ∀ t, Commutes (t * ·) F μ) :
    ∃ H : Set (Config S), MeasurableSet H ∧
      ∀ᵐ p ∂η.prod μ, decideAt F p ↔ p.2 ∈ H := by
  have := hm.probability
  have m := measurable_decide mf
  have inv : ∀ᵐ p ∂η.prod μ, ∀ᵐ t ∂η, decideAt F (t*p.1,p.2) ↔ decideAt F p := by
    apply (Measure.ae_ae_comm (μ := η) (ν := η.prod μ)
      (p := fun t p => decideAt F (t*p.1,p.2) ↔ decideAt F p)
      ((m.preimage ((measurable_fst.mul measurable_snd.fst).prodMk measurable_snd.snd)).iff
        (m.preimage measurable_snd))).mp
    filter_upwards with t
    exact hm.rooted_symmetry ha (mul_right_injective t) (tr t)
      (fun p => (t*p.1,p.2)) (fun _ => rfl) (root_translate t)
  have independence : ∀ᵐ t ∂η, ∀ᵐ p ∂η.prod μ, decideAt F p ↔ decideAt F (t,p.2) := by
    apply (Measure.ae_ae_comm (μ := η) (ν := η.prod μ)
      (p := fun t p => decideAt F p ↔ decideAt F (t,p.2))
      ((m.preimage measurable_snd).iff
        (m.preimage (measurable_fst.prodMk measurable_snd.snd)))).mpr
    filter_upwards [inv] with p hp
    have mp := measurePreserving_mul_right η p.1
    suffices h : ∀ᵐ t ∂η.map (· * p.1), decideAt F p ↔ decideAt F (t,p.2) by
      rwa [mp.map_eq] at h
    apply (ae_map_iff mp.measurable.aemeasurable ((MeasurableSet.const (decideAt F p)).iff
      (m.preimage (measurable_id.prodMk measurable_const)))).mpr
    filter_upwards [hp] with _ h using h.symm
  obtain ⟨t,ht⟩ := independence.exists
  exact ⟨_,m.preimage (measurable_const (a := t) |>.prodMk measurable_id),ht⟩

lemma Poisson.invariant_decision (hm : Poisson η a μ) (ha : 0 < a)
    {H : Set (Config S)} (eq : ∀ᵐ p ∂η.prod μ, decideAt F p ↔ p.2 ∈ H)
    {e : S ≃ₜ* S} (mp : MeasurePreserving e η η) (he : Commutes e F μ) :
    ∀ᵐ X ∂μ, push e.toHomeomorph X ∈ H ↔ X ∈ H := by
  have := hm.probability
  have tr := mp.prod (hm.mp (e := e.toHomeomorph) mp)
  have eq' := tr.quasiMeasurePreserving.ae eq
  have inv := hm.rooted_symmetry ha e.injective he
    (Prod.map e (push e.toHomeomorph)) (fun _ => rfl) (root_action e)
  have h : ∀ᵐ p ∂η.prod μ, push e.toHomeomorph p.2 ∈ H ↔ p.2 ∈ H := by
    filter_upwards [eq,eq',inv] with p hp hp' hi using hp'.symm.trans (hi.trans hp)
  exact (Measure.ae_ae_of_ae_prod h).exists.choose_spec

lemma Poisson.transfer_decision (hm : Poisson η a μ) (ha : 0 < a)
    (mf : Measurable F) (sub : ∀ᵐ X ∂μ, (F X).pts ⊆ X.pts)
    {c : Prop} (eq : ∀ᵐ p ∂η.prod μ, decideAt F p ↔ c) :
    ∀ᵐ X ∂μ, ∀ z ∈ X.pts, z ∈ (F X).pts ↔ c := by
  apply hm.all_points ha mf sub
  rw [← hm.shift_mp.map_eq]
  apply (ae_map_iff hm.shift_mp.measurable.aemeasurable
    ((member.preimage (measurable_fst.prodMk (mf.comp measurable_insertPoint))).iff
      (MeasurableSet.const c))).mpr
  exact eq

end Config
end PoissonGroups
