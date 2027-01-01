module

public import FiniteMotion

@[expose] public section

/-!
# Joint measurability of local transformations

The local action is a finite-window operation. It is measurable jointly
in an arbitrary measurable parameter and the input configuration.
Fubini then gives simultaneous equivariance for almost every parameter
at almost every input, with no common null set assumed.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Config

variable {S K : Type*} [MeasurableSpace K] [MeasurableSpace S] [StandardBorelSpace S]

lemma cloud_avoid_map {f : K → S → S} (mf : Measurable (fun p : K × S => f p.1 p.2))
    {U : Set S} (hu : MeasurableSet U) :
    MeasurableSet {p : K × Cloud S | ∀ z ∈ p.2.pts, f p.1 z ∉ U} := by
  let E (n : ℕ) : Set (K × Class S n) :=
    ⋂ i, {p | f p.1 (enum p.2 i) ∉ U}
  have he (n : ℕ) : MeasurableSet (E n) := by
    apply MeasurableSet.iInter
    intro i
    exact (hu.preimage (mf.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp (measurable_enum.comp measurable_snd))))).compl
  have eq : {p : K × Cloud S | ∀ z ∈ p.2.pts, f p.1 z ∉ U} =
      ⋃ n, Prod.map id Subtype.val '' E n := by
    ext ⟨k,c⟩
    rw [mem_iUnion]
    constructor
    · intro h
      let d : Class S c.card := ⟨c,rfl⟩
      refine ⟨c.card,(k,d),mem_iInter.mpr ?_,rfl⟩
      intro i
      apply h (enum d i)
      have m := (mem_sample (enum_inj d)).mpr ⟨i,rfl⟩
      rw [enum_sample] at m
      exact m
    · rintro ⟨n,⟨k',c'⟩,hc,eq⟩
      change (k',c'.val) = (k,c) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      intro z hz
      rw [← enum_sample c'] at hz
      obtain ⟨i,rfl⟩ := (mem_sample (enum_inj c')).mp hz
      exact mem_iInter.mp hc i
  rw [eq]
  apply MeasurableSet.iUnion
  intro n
  have e : MeasurableEmbedding (Prod.map (id : K → K) (Subtype.val : Class S n → Cloud S)) :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal
      (measurableSet_eq_fun measurable_card measurable_const))
  exact e.measurableSet_image' (he n)

variable [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [BorelSpace S] [SigmaCompactSpace S]

instance : MeasurableEq (Config S) where
  measurableSet_diagonal := by
    let b (n : ℕ) : bounded (compactCovering S n) :=
      ⟨_,isCompact_compactCovering S n,Subset.rfl⟩
    have eq : diagonal (Config S) =
        ⋂ n, {p : Config S × Config S | cut (b n) p.1 = cut (b n) p.2} := by
      ext ⟨X,Y⟩
      simp only [mem_diagonal_iff,mem_iInter,mem_ofPred_eq]
      constructor
      · exact fun h _ => congrArg _ h
      · intro he
        apply Config.ext
        ext z
        obtain ⟨n,hz⟩ := exists_mem_compactCovering z
        have h : z ∈ (cut (b n) X).pts ↔ z ∈ (cut (b n) Y).pts := by rw [he n]
        simpa only [mem_cut,hz,and_true] using h
    rw [eq]
    apply MeasurableSet.iInter
    intro n
    have m := measurable_cut (isCompact_compactCovering S n).measurableSet (b n)
    exact measurableSet_eq_fun (m.comp measurable_fst) (m.comp measurable_snd)

variable {D : Set S}

def localMap (bd : bounded D) (f : S → S) (X : Config S) : Config S where
  pts := (X.pts \ D) ∪ f '' (X.pts ∩ D)
  finite W hw := ((X.finite W hw).union ((bd.finite X).image f)).subset (by
    rintro z ⟨hz,hw'⟩
    rcases hz with h|h
    · exact Or.inl ⟨h.1,hw'⟩
    · exact Or.inr h)

omit [MeasurableSpace S] [StandardBorelSpace S] [T2Space S] [SecondCountableTopology S]
  [BorelSpace S] [SigmaCompactSpace S] in
lemma local_pts (bd : bounded D) {f : S → S} (fix : ∀ z ∉ D, f z = z) (X : Config S) :
    (localMap bd f X).pts = f '' X.pts := by
  apply Set.Subset.antisymm
  · rintro z (⟨hx,hz⟩|⟨w,⟨hw,_⟩,rfl⟩)
    · exact ⟨z,hx,fix z hz⟩
    · exact ⟨w,hw,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    by_cases hd : z ∈ D
    · exact Or.inr ⟨z,⟨hz,hd⟩,rfl⟩
    · rw [fix z hd]
      exact Or.inl ⟨hz,hd⟩

omit [SigmaCompactSpace S] in
lemma local_measurable (bd : bounded D) (md : MeasurableSet D)
    {f : K → S → S} (mf : Measurable (fun p : K × S => f p.1 p.2)) :
    Measurable (fun p : K × Config S => localMap bd (f p.1) p.2) := by
  apply measurable_generateFrom (s := generators S)
  rintro _ ⟨U,hu,bu,rfl⟩
  have e : (fun p : K × Config S => localMap bd (f p.1) p.2) ⁻¹' miss U =
      Prod.snd ⁻¹' miss (U \ D) ∩
        (fun p : K × Config S => (p.1,cut bd p.2)) ⁻¹'
          {p : K × Cloud S | ∀ z ∈ p.2.pts, f p.1 z ∉ U} := by
    ext p
    simp only [mem_preimage,miss,mem_ofPred_eq,localMap,mem_inter_iff,mem_union,Set.mem_sdiff,
      mem_image,mem_cut]
    grind
  rw [e]
  exact (measurable_snd (miss_meas (hu.diff md) (bu.mono sdiff_subset))).inter
    ((measurable_fst.prodMk ((measurable_cut md bd).comp measurable_snd)) (cloud_avoid_map mf hu))

lemma simultaneous (bd : bounded D) (md : MeasurableSet D) (κ : Measure K)
    [IsProbabilityMeasure κ] {μ : Measure (Config S)} [IsProbabilityMeasure μ]
    {f : K → S → S} (mf : Measurable (fun p : K × S => f p.1 p.2))
    (fix : ∀ k z, z ∉ D → f k z = z)
    {F : Config S → Config S} (mF : Measurable F) (comm : ∀ k, Commutes (f k) F μ) :
    ∀ᵐ X ∂μ, ∀ᵐ k ∂κ, (F (localMap bd (f k) X)).pts = f k '' (F X).pts := by
  let act : K × Config S → Config S := fun p => localMap bd (f p.1) p.2
  have m : Measurable act := local_measurable bd md mf
  have me : MeasurableSet {p : K × Config S |
      F (act p) = act (p.1,F p.2)} := measurableSet_eq_fun (mF.comp m)
        (m.comp (measurable_fst.prodMk (mF.comp measurable_snd)))
  have ev : ∀ᵐ X ∂μ, ∀ᵐ k ∂κ, F (act (k,X)) = act (k,F X) := by
    apply (Measure.ae_ae_comm me).mp
    filter_upwards with k
    filter_upwards [comm k] with X h
    apply Config.ext
    exact (h _ (local_pts bd (fix k) X)).trans (local_pts bd (fix k) (F X)).symm
  filter_upwards [ev] with X hx
  filter_upwards [hx] with k hk
  exact (congrArg Config.pts hk).trans (local_pts bd (fix k) _)

/-- A pair can be interchanged by a supported transformation which
relates two families by a measure-preserving change of parameter. -/
def Interchanges (D : Set S) (κ : Measure K) (σ τ : K → S → S) :=
  ∀ x ∈ D, ∀ y ∈ D, ∃ h : S → S, h x = y ∧ h y = x ∧ (∀ z ∉ D, h z = z) ∧
    ∃ e : K → K, MeasurePreserving e κ κ ∧ ∀ k z, σ (e k) z = τ k (h z)

theorem same_color (bd : bounded D) (md : MeasurableSet D) (κ : Measure K)
    [IsProbabilityMeasure κ] {μ : Measure (Config S)} [IsProbabilityMeasure μ]
    {σ τ : K → S → S}
    (ms : Measurable (fun p : K × S => σ p.1 p.2))
    (mt : Measurable (fun p : K × S => τ p.1 p.2))
    (fs : ∀ k z, z ∉ D → σ k z = z) (ft : ∀ k z, z ∉ D → τ k z = z)
    (inj : ∀ k, Injective (τ k)) (s : Interchanges D κ σ τ)
    {F : Config S → Config S} (mF : Measurable F)
    (cs : ∀ k, Commutes (σ k) F μ) (ct : ∀ k, Commutes (τ k) F μ) :
    ∀ᵐ X ∂μ, ∀ x y, X.pts ∩ D = {x,y} → x ∈ (F X).pts → y ∈ (F X).pts := by
  filter_upwards [simultaneous bd md κ ms fs mF cs,simultaneous bd md κ mt ft mF ct]
    with X hs ht
  intro x y he hx
  have mx : x ∈ X.pts ∩ D := by rw [he]; simp
  have my : y ∈ X.pts ∩ D := by rw [he]; simp
  obtain ⟨h,ex,ey,fix,e,mp,rel⟩ := s x mx.2 y my.2
  have stable : h '' X.pts = X.pts := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      by_cases hd : z ∈ D
      · have hu : z ∈ X.pts ∩ D := ⟨hz,hd⟩
        rw [he,mem_insert_iff,mem_singleton_iff] at hu
        rcases hu with rfl|rfl
        · rw [ex]
          exact my.1
        · rw [ey]
          exact mx.1
      rw [fix z hd]
      exact hz
    · intro z hz
      by_cases hd : z ∈ D
      · have hu : z ∈ X.pts ∩ D := ⟨hz,hd⟩
        rw [he,mem_insert_iff,mem_singleton_iff] at hu
        rcases hu with rfl|rfl
        · exact ⟨y,my.1,ey⟩
        · exact ⟨x,mx.1,ex⟩
      exact ⟨z,hz,fix z hd⟩
  obtain ⟨k,hk,lk⟩ := ((mp.quasiMeasurePreserving.ae hs).and ht).exists
  have eq : localMap bd (σ (e k)) X = localMap bd (τ k) X := by
    apply Config.ext
    rw [local_pts bd (fs _),local_pts bd (ft _),
      show σ (e k) = τ k ∘ h from funext (rel k),Set.image_comp,stable]
  have heq : σ (e k) '' (F X).pts = τ k '' (F X).pts :=
    hk.symm.trans ((congrArg (fun Y => (F Y).pts) eq).trans lk)
  have mem : τ k y ∈ τ k '' (F X).pts := by
    rw [← heq]
    exact ⟨x,hx,by rw [rel,ex]⟩
  obtain ⟨z,hz,eq⟩ := mem
  exact (inj k eq) ▸ hz

end Config
end PoissonGroups
