module

public import SphereAmbient

@[expose] public section

/-!
# The full isometry group and the rotation group of a real unit sphere

We explicitly extend a sphere isometry to a linear isometry and transport
the radial cones. This proves invariance of normalized surface measure for
all sphere isometries. In dimensions at least three, a second reflection
fixing the two given points corrects the determinant of the swapping
reflection.
-/
open MeasureTheory Set Filter Metric Module
open scoped ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace EquivariantThinning
namespace Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma unit_decomp (x : E) (h : x ≠ 0) : ∃ y : Unit E, x = ‖x‖ • (y:E) := by
  have p : 0 < ‖x‖ := norm_pos_iff.mpr h
  refine ⟨⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr ?_⟩,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']
  · exact (smul_inv_smul₀ p.ne' x).symm

lemma ext_unit {x y : E} (h : ∀ z : Unit E, ⟪x,(z:E)⟫ = ⟪y,(z:E)⟫) : x = y := by
  apply ext_inner_right ℝ
  intro w
  by_cases z : w = 0
  · simp [z]
  obtain ⟨u,hu⟩ := unit_decomp w z
  rw [hu,real_inner_smul_right,real_inner_smul_right,h u]

lemma inner_iso {g : Unit E → Unit E} (hg : Isometry g) (x y : Unit E) :
    ⟪(g x:E),(g y:E)⟫ = ⟪(x:E),(y:E)⟫ := by
  have e : dist (g x : E) (g y : E) = dist (x:E) (y:E) := hg.dist_eq x y
  rw [dist_eq_norm,dist_eq_norm] at e
  have z := congrArg (fun r : ℝ => r^2) e
  simp only [norm_sub_sq_real,norm_unit] at z
  linarith

variable [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
lemma extend_iso (g : Unit E ≃ᵐ Unit E) (hg : Isometry g) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ x : Unit E, L x = (g x:E) := by
  have ex (x : E) : ∃ y : E, ‖y‖ = ‖x‖ ∧ ∀ z : Unit E, ⟪y,(g z:E)⟫ = ⟪x,(z:E)⟫ := by
    by_cases e : x = 0
    · subst x
      exact ⟨0,rfl,fun _ => by simp⟩
    obtain ⟨u,hu⟩ := unit_decomp x e
    refine ⟨‖x‖ • (g u:E),?_,fun z => ?_⟩
    · rw [norm_smul,norm_unit,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_one]
    · rw [real_inner_smul_left,inner_iso hg]
      conv_rhs => rw [hu,real_inner_smul_left]
  choose R normR hR using ex
  have ext (x y : E) (h : ∀ z : Unit E, ⟪x,(g z:E)⟫ = ⟪y,(g z:E)⟫) : x = y := by
    apply ext_unit
    intro z
    obtain ⟨u,rfl⟩ := g.surjective z
    exact h u
  let L : E →ₗᵢ[ℝ] E :=
    { toFun := R
      map_add' := fun x y => ext _ _ (fun z => by simp only [hR,inner_add_left])
      map_smul' := fun c y => ext _ _ (fun z => by
        simp only [RingHom.id_apply,hR,real_inner_smul_left])
      norm_map' := normR }
  have l (x : Unit E) : L x = (g x:E) :=
    ext _ _ (fun z => (hR _ z).trans (inner_iso hg x z).symm)
  have surj : Function.Surjective L := by
    intro x
    by_cases z : x = 0
    · exact ⟨0,by rw [map_zero,z]⟩
    obtain ⟨u,hu⟩ := unit_decomp x z
    exact ⟨‖x‖ • (g.symm u:E),by rw [map_smul,l,g.apply_symm_apply,← hu]⟩
  exact ⟨LinearIsometryEquiv.ofSurjective L surj,l⟩

def act (L : E ≃ₗᵢ[ℝ] E) (x : Unit E) : Unit E :=
  ⟨L x,mem_sphere_zero_iff_norm.mpr ((L.norm_map x).trans (norm_unit x))⟩

omit [MeasurableSpace E] [BorelSpace E] in
lemma act_iso (L : E ≃ₗᵢ[ℝ] E) : Isometry (act L) :=
  fun x y => L.isometry (x:E) (y:E)

def symmetry (L : E ≃ₗᵢ[ℝ] E) : Unit E ≃ᵐ Unit E where
  toFun := act L
  invFun := act L.symm
  left_inv := fun x => Subtype.ext (L.symm_apply_apply x)
  right_inv := fun x => Subtype.ext (L.apply_symm_apply x)
  measurable_toFun := (act_iso L).continuous.measurable
  measurable_invFun := (act_iso L.symm).continuous.measurable

def isometries (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] :=
  {g : Unit E ≃ᵐ Unit E | Isometry g}

def rotations (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] :=
  {g : Unit E ≃ᵐ Unit E | ∃ L : E ≃ₗᵢ[ℝ] E, LinearMap.det L.toLinearMap = 1 ∧ g = symmetry L}

lemma rotations_sub : rotations E ⊆ isometries E := by
  rintro _ ⟨L,_,rfl⟩
  exact act_iso L

lemma cone_preimage (L : E ≃ₗᵢ[ℝ] E) (A : Set (Unit E)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (symmetry L ⁻¹' A)) =
      L ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' A)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,_,⟨x,hx,rfl⟩,rfl⟩ := Set.mem_smul.mp hz
    rw [mem_preimage,map_smul]
    exact Set.mem_smul.mpr ⟨a,ha,_,⟨symmetry L x,hx,rfl⟩,rfl⟩
  · intro hz
    obtain ⟨a,ha,_,⟨x,hx,rfl⟩,e⟩ := Set.mem_smul.mp hz
    refine Set.mem_smul.mpr ⟨a,ha,_,⟨(symmetry L).symm x,?_,rfl⟩,?_⟩
    · rwa [mem_preimage,MeasurableEquiv.apply_symm_apply]
    · apply L.injective
      rw [map_smul]
      change a • L (L.symm (x:E)) = L z
      rwa [L.apply_symm_apply]

variable [FiniteDimensional ℝ E]

lemma surface_preserving (g : Unit E ≃ᵐ Unit E) (hg : Isometry g) :
    MeasurePreserving g (surface E) (surface E) := by
  obtain ⟨L,hL⟩ := extend_iso g hg
  have e : g = symmetry L := by
    ext x
    exact (hL x).symm
  subst g
  refine ⟨(symmetry L).measurable,?_⟩
  ext A m
  rw [MeasurableEquiv.map_apply]
  have pre (D : Set E) : volume (L ⁻¹' D) = volume D := by
    have t : Measure.map L.toMeasurableEquiv volume = volume := L.measurePreserving.map_eq
    exact ((L.toMeasurableEquiv.map_apply (μ := volume) D).symm.trans
      (congrArg (fun μ : Measure E => μ D) t))
  simp only [surface,smul_apply,smul_eq_mul,
    Measure.toSphere_apply' _ (m.preimage (symmetry L).measurable),
    Measure.toSphere_apply' _ m,cone_preimage,pre]

omit [MeasurableSpace E] [BorelSpace E] in
lemma reflection_swap (x y : Unit E) :
    ∃ L : E ≃ₗᵢ[ℝ] E, L x = (y:E) ∧ L y = (x:E) ∧
      ((x:E) ≠ (y:E) → LinearMap.det L.toLinearMap = -1) := by
  let K := (ℝ ∙ ((x:E) - (y:E)))ᗮ
  have e : K.reflection x = (y:E) :=
    Submodule.reflection_sub ((norm_unit x).trans (norm_unit y).symm)
  refine ⟨K.reflection,e,?_,?_⟩
  · exact (congrArg K.reflection e.symm).trans (K.reflection_reflection _)
  · intro h
    rw [Submodule.det_reflection]
    unfold K
    rw [Submodule.orthogonal_orthogonal,finrank_span_singleton (sub_ne_zero.mpr h),pow_one]

lemma isometries_swap (x y : Unit E) (_ : x ≠ y) :
    ∃ g ∈ isometries E, g x = y ∧ g y = x := by
  obtain ⟨L,a,b,_⟩ := reflection_swap x y
  exact ⟨symmetry L,act_iso L,Subtype.ext a,Subtype.ext b⟩

lemma rotations_swap (hd : 3 ≤ finrank ℝ E) (x y : Unit E) (h : x ≠ y) :
    ∃ g ∈ rotations E, g x = y ∧ g y = x := by
  classical
  obtain ⟨L,a,b,det⟩ := reflection_swap x y
  let K := Submodule.span ℝ ({(x:E),(y:E)} : Set E)
  have hK : finrank ℝ K < finrank ℝ E := by
    have bnd : finrank ℝ K ≤ 2 := by
      refine (finrank_span_le_card _).trans ?_
      have e := Finset.card_insert_le (x:E) ({(y:E)} : Finset E)
      simpa only [Set.toFinset_insert,Set.toFinset_singleton,Finset.card_singleton] using e
    omega
  obtain ⟨v,hv,z⟩ := orthogonal_point K hK
  let V := (ℝ ∙ v)ᗮ
  have fx : (x:E) ∈ V := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    (hv _ (Submodule.subset_span (by simp)))
  have fy : (y:E) ∈ V := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    (hv _ (Submodule.subset_span (by simp)))
  let R := L.trans V.reflection
  refine ⟨symmetry R,⟨R,?_,rfl⟩,Subtype.ext ?_,Subtype.ext ?_⟩
  · change LinearMap.det (V.reflection.toLinearMap ∘ₗ L.toLinearMap) = 1
    rw [LinearMap.det_comp,det (fun e => h (Subtype.ext e)),Submodule.det_reflection]
    unfold V
    rw [Submodule.orthogonal_orthogonal,finrank_span_singleton z,pow_one,neg_mul_neg,one_mul]
  · change V.reflection (L x) = (y:E)
    rw [a,Submodule.reflection_mem_subspace_eq_self fy]
  · change V.reflection (L y) = (x:E)
    rw [b,Submodule.reflection_mem_subspace_eq_self fx]

end Sphere
end EquivariantThinning
