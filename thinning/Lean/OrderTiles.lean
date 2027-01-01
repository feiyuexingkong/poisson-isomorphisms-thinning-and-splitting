module

public import Fundamental
public import RelativeCuts
public import CloudPatch

@[expose] public section

/-!
# Simultaneous permutation and continuous randomization

On the fundamental domain, the invariant uniform variable is divided
into as many equal intervals as there are permutations. The position
within an interval supplies a new uniform variable. An interval labelled
by σ after sorting by π produces the order ρ = π * σ.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace Ordering
open Cube

variable {S : Type*} [MeasurableSpace S] {n : ℕ}
variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)}
variable {F E H : Set (Fin n → S)} {u : (Fin n → S) → ℝ} {t : ℝ}

omit [MeasurableSpace S] in
lemma blind_perm {i : Fin n} (π : P n) (h : Blind i H) :
    Blind (π i) (perm π ⁻¹' H) := by
  intro x y eq
  exact h _ _ fun j hj => eq _ (π.injective.ne hj)

lemma frac_perm (π : P n) (me : MeasurableSet E) (mf : MeasurableSet F)
    (law : Fraction (fun _ => ν) E F t) :
    Fraction (fun _ => ν) (perm π ⁻¹' E) (perm π ⁻¹' F) t := by
  rintro H mh ⟨i,hi⟩
  let R := perm π⁻¹ ⁻¹' H
  have mr : MeasurableSet R := mh.preimage (meas_perm _)
  have pre : perm π ⁻¹' R = H := by
    ext x
    simp only [R,mem_preimage,perm_perm,mul_inv_cancel,perm_one]
  have e := law R mr ⟨_,blind_perm _ hi⟩
  have pull (A : Set (Fin n → S)) (ma : MeasurableSet A) :
      (iid ν n).real (perm π ⁻¹' A ∩ H) = (iid ν n).real (A ∩ R) := by
    rw [← (mp_perm ν π).measureReal_preimage (ma.inter mr).nullMeasurableSet,
      preimage_inter,pre]
  exact (pull E me).trans (e.trans (congrArg (t * ·) (pull F mf).symm))

def size (n : ℕ) : ℝ := Fintype.card (P n)
def rank (ρ : P n) : ℕ := (Fintype.equivFin (P n) ρ).val

lemma size_pos (n : ℕ) : 0 < size n := by
  unfold size
  exact_mod_cast Fintype.card_pos

lemma rank_bound (σ : P n) : (rank σ : ℝ) + 1 ≤ size n := by
  have h : rank σ + 1 ≤ Fintype.card (P n) := (Fintype.equivFin (P n) σ).isLt
  unfold size
  exact_mod_cast h

def height (u : (Fin n → S) → ℝ) (σ : P n) (x : Fin n → S) :=
  u x * size n - rank σ

def wedge (F : Set (Fin n → S)) (u : (Fin n → S) → ℝ) (σ : P n) (t : ℝ) :=
  {x | height u σ x ∈ Ioc 0 t} ∩ F

lemma meas_height (mu : Measurable u) (σ : P n) : Measurable (height u σ) :=
  (mu.mul measurable_const).sub measurable_const

lemma meas_wedge (mu : Measurable u) (mf : MeasurableSet F) (σ : P n) (t : ℝ) :
    MeasurableSet (wedge F u σ t) := (measurableSet_Ioc.preimage (meas_height mu σ)).inter mf

omit [MeasurableSpace S] in
lemma wedge_unique {x : Fin n → S} {α β : P n}
    (a : x ∈ wedge F u α 1) (b : x ∈ wedge F u β 1) : α = β := by
  have cmp {v w : P n} (v1 : height u v x ≤ 1) (w0 : 0 < height u w x) :
      rank w ≤ rank v := by
    by_contra! e
    have en : (rank v : ℝ) + 1 ≤ rank w := by exact_mod_cast e
    unfold height at v1 w0
    linarith
  have e := le_antisymm (cmp b.1.2 a.1.1) (cmp a.1.2 b.1.1)
  exact (Fintype.equivFin (P n)).injective (Fin.ext e)

lemma wedge_frac (uf : RelativeUniform (fun _ => ν) G F u) (mf : MeasurableSet F)
    (σ : P n) (a : 0 ≤ t) (b : t ≤ 1) :
    Fraction (fun _ => ν) (wedge F u σ t) F (t / size n) := by
  let lo := (rank σ : ℝ) / size n
  let hi := ((rank σ : ℝ) + t) / size n
  have sz := size_pos n
  have l0 : 0 ≤ lo := div_nonneg (Nat.cast_nonneg _) sz.le
  have lh : lo ≤ hi := div_le_div_of_nonneg_right (le_add_of_nonneg_right a) sz.le
  have h1 : hi ≤ 1 :=
    (div_le_one sz).mpr (le_trans (add_le_add le_rfl b) (rank_bound σ))
  have e : wedge F u σ t = ({x | u x ≤ hi} ∩ F) \ ({x | u x ≤ lo} ∩ F) := by
    ext x
    simp only [wedge,height,mem_inter_iff,mem_Ioc,mem_ofPred_eq,Set.mem_sdiff,lo,hi,le_div_iff₀ sz]
    constructor
    · rintro ⟨⟨p,q⟩,f⟩
      exact ⟨⟨by linarith,f⟩,fun h => (by linarith [h.1])⟩
    · rintro ⟨⟨q,f⟩,h⟩
      have p : ¬ u x * size n ≤ rank σ := fun z => h ⟨z,f⟩
      exact ⟨⟨by linarith,by linarith⟩,f⟩
  intro H mh bh
  have sub : ({x | u x ≤ lo} ∩ F) ∩ H ⊆ ({x | u x ≤ hi} ∩ F) ∩ H :=
    fun _ h => ⟨⟨le_trans h.1.1 lh,h.1.2⟩,h.2⟩
  rw [e,Set.inter_sdiff_distrib_right,
    measureReal_sdiff sub (((measurableSet_le uf.meas measurable_const).inter mf).inter mh),
    uf.law _ (le_trans l0 lh) h1 H mh bh,uf.law _ l0 (le_trans lh h1) H mh bh]
  unfold lo hi
  ring

/-- π is the canonical order of the labelled input. ρ is its final order. -/
def tile (F : Set (Fin n → S)) (u : (Fin n → S) → ℝ) (ρ : P n) (t : ℝ) (π : P n) :=
  perm π ⁻¹' wedge F u (π⁻¹ * ρ) t

def stripe (F : Set (Fin n → S)) (u : (Fin n → S) → ℝ) (ρ : P n) (t : ℝ) :=
  ⋃ π, tile F u ρ t π

lemma tile_meas (mf : MeasurableSet F) (mu : Measurable u) (ρ : P n) (t : ℝ) (π : P n) :
    MeasurableSet (tile F u ρ t π) :=
  (meas_wedge mu mf _ _).preimage (meas_perm _)

lemma stripe_meas (mf : MeasurableSet F) (mu : Measurable u) (ρ : P n) (t : ℝ) :
    MeasurableSet (stripe F u ρ t) :=
  MeasurableSet.iUnion (tile_meas mf mu ρ t)

omit [MeasurableSpace S] in
lemma tile_relabel (κ ρ π : P n) (x : Fin n → S) :
    perm κ x ∈ tile F u ρ t π ↔ x ∈ tile F u (κ * ρ) t (κ * π) := by
  simp only [tile,mem_preimage,perm_perm,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

omit [IsProbabilityMeasure ν] in
lemma tile_stable (hf : Domain ν G F) (uf : Invariant G u) (ρ π : P n) (t : ℝ) :
    Cube.Stable G (tile F u ρ t π) := by
  intro g hg x
  simp only [tile,wedge,mem_preimage,mem_inter_iff,mem_ofPred_eq,perm_move,
    height,uf g hg,hf.stable g hg]

omit [IsProbabilityMeasure ν] in
lemma tile_unique (hf : Domain ν G F) :
    UniqueCell (fun z : P n × P n => tile F u z.1 1 z.2) := by
  rintro x ⟨ρ,π⟩ ⟨ρ',π'⟩ a b
  have eq : π = π' := hf.unique _ _ _ a.2 b.2
  subst π'
  exact Prod.ext (mul_left_cancel (wedge_unique a b)) rfl

omit [MeasurableSpace S] in
lemma tile_sub {ρ π : P n} (b : t ≤ 1) : tile F u ρ t π ⊆ tile F u ρ 1 π :=
  fun _ h => ⟨⟨h.1.1,h.1.2.trans b⟩,h.2⟩

/-- Sum over the canonical order. The test event may depend on the
original labels and only has to omit one coordinate. -/
lemma stripe_fraction (hf : Domain ν G F) (uf : RelativeUniform (fun _ => ν) G F u)
    (ρ : P n) (a : 0 ≤ t) (b : t ≤ 1) (mh : MeasurableSet H) (bh : ∃ i, Blind i H) :
    (iid ν n).real (stripe F u ρ t ∩ H) = (t / size n) * (iid ν n).real H := by
  let L := fun π : P n => perm π ⁻¹' F
  have ml (π) : MeasurableSet (L π) := hf.meas.preimage (meas_perm π)
  have d : Pairwise (Function.onFun Disjoint (fun π => L π ∩ H)) := by
    intro π σ ne
    exact disjoint_left.mpr fun x h k => ne (hf.unique x π σ h.1 k.1)
  have eq : (⋃ π, L π ∩ H) =ᵐ[iid ν n] H := by
    filter_upwards [hf.full] with x hx
    exact ⟨fun h => (mem_iUnion.mp h).elim (fun _ hy => hy.2),fun h =>
      mem_iUnion.mpr (hx.elim (fun π hp => ⟨π,hp,h⟩))⟩
  have dt : Pairwise (Function.onFun Disjoint (fun π => tile F u ρ t π ∩ H)) := by
    intro π σ ne
    exact disjoint_left.mpr fun x h k => ne (hf.unique x π σ h.1.2 k.1.2)
  have law (π : P n) : (iid ν n).real (tile F u ρ t π ∩ H) =
      (t / size n) * (iid ν n).real (L π ∩ H) :=
    frac_perm π (meas_wedge uf.meas hf.meas _ _) hf.meas
      (wedge_frac uf hf.meas (π⁻¹ * ρ) a b) H mh bh
  rw [stripe,iUnion_inter,measureReal_iUnion_fintype dt (fun π =>
    (tile_meas hf.meas uf.meas ρ t π).inter mh),← measureReal_congr eq,
    measureReal_iUnion_fintype d (fun π => (ml π).inter mh),Finset.mul_sum]
  exact Finset.sum_congr rfl (fun π _ => law π)

omit [MeasurableSpace S] in
lemma stripe_relabel (κ ρ : P n) (x : Fin n → S) :
    perm κ x ∈ stripe F u ρ t ↔ x ∈ stripe F u (κ * ρ) t := by
  simp only [stripe,mem_iUnion,tile_relabel]
  constructor
  · exact fun h => h.elim fun π hp => ⟨_,hp⟩
  · rintro ⟨π,hp⟩
    exact ⟨κ⁻¹ * π,by rwa [mul_inv_cancel_left]⟩

omit [IsProbabilityMeasure ν] in
lemma stripe_stable (hf : Domain ν G F) (uf : Invariant G u) (ρ : P n) (t : ℝ) :
    Cube.Stable G (stripe F u ρ t) := by
  intro g hg x
  simp only [stripe,mem_iUnion,tile_stable hf uf _ _ _ g hg]

omit [IsProbabilityMeasure ν] in
lemma stripe_unique (hf : Domain ν G F) :
    UniqueCell (fun ρ => stripe F u ρ 1) := by
  intro x ρ σ h k
  obtain ⟨π,hπ⟩ := mem_iUnion.mp h
  obtain ⟨τ,hτ⟩ := mem_iUnion.mp k
  exact congrArg Prod.fst (tile_unique hf (u := u) x (ρ,π) (σ,τ) hπ hτ)

lemma stripe_full [Nonempty (Fin n)] (hf : Domain ν G F)
    (uf : RelativeUniform (fun _ => ν) G F u) :
    ∀ᵐ x ∂iid ν n, ∃ ρ, x ∈ stripe F u ρ 1 := by
  let A := fun ρ => stripe F u ρ 1
  have mass (ρ : P n) : (iid ν n).real (A ρ) = 1 / size n := by
    obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    have h := stripe_fraction hf uf ρ zero_le_one le_rfl MeasurableSet.univ
      ⟨i,fun _ _ _ => Iff.rfl⟩
    simpa [Measure.real,A] using h
  have ma (ρ) : MeasurableSet (A ρ) := stripe_meas hf.meas uf.meas _ _
  have one : (iid ν n).real (⋃ ρ, A ρ) = 1 := by
    rw [measureReal_iUnion_fintype (f := A) (stripe_unique hf).disjoint ma]
    simp only [mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change size n * (1 / size n) = 1
    rw [one_div,mul_inv_cancel₀ (size_pos n).ne']
  have z : (iid ν n).real (⋃ ρ, A ρ)ᶜ = 0 := by
    rw [measureReal_compl (MeasurableSet.iUnion ma),one]
    simp [Measure.real]
  rw [ae_iff]
  have e : {x | ¬∃ ρ, x ∈ stripe F u ρ 1} = (⋃ ρ, A ρ)ᶜ := by
    ext x
    simp [A]
  rw [e]
  exact (measureReal_eq_zero_iff).mp z

end Ordering
end EquivariantThinning
