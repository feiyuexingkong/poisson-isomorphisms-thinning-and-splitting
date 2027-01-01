module

public import AffineKeys

@[expose] public section

/-!
# Adequacy of the affine frames

The frame is visible in a single block. Its key is evaluated at a
candidate expressed relative to that block's representative. The
winning label and every key are defined on all tuples.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

open Multiplicative EquivariantThinning.Cube
noncomputable section
namespace PoissonGroups
namespace Affine
open Binary

variable {F E : Type*} [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]
    {M : Subgroup (Operators F E)} {B : Block (V E)}
variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    (h : StableBlock M B) {m : ℕ}

def restore (P : OptFrame B.H m) : Tuple B.H m :=
  Sum.elim (fun _ _ => 1) id P

omit [BorelSpace E] [ProperSpace E] in
lemma restore_meas : Measurable (restore (B := B) (m := m)) :=
  measurable_fun_sum measurable_const measurable_id

def optKey {S : Type*} (f : Tuple S m × S → ℝ) (P : OptFrame S m) (x : S) :=
  Sum.elim (fun _ => 0) (fun Q => f (Q,x)) P

lemma optKey_meas {S : Type*} [One S] [MeasurableSpace S]
    {f : Tuple S m × S → ℝ} (mf : Measurable f) :
    Measurable (fun p : OptFrame S m × S => optKey f p.1 p.2) := by
  classical
  let b : OptFrame S m → Tuple S m := Sum.elim (fun _ _ => 1) id
  have mb : Measurable b := measurable_fun_sum measurable_const measurable_id
  let g := fun p : OptFrame S m × S => f (b p.1,p.2)
  have mg : Measurable g := mf.comp ((mb.comp measurable_fst).prodMk measurable_snd)
  have a : Measurable (fun p : OptFrame S m × S =>
      if p.1 ∈ range Sum.inr then g p else 0) :=
    Measurable.ite (measurableSet_range_inr.preimage measurable_fst) mg measurable_const
  convert a using 1
  funext p
  rcases p with ⟨_ | _,x⟩ <;> simp [g,b,optKey]

def relativePlace {G : Type*} [Group G] [TopologicalSpace G] (D : Block G)
    (i j : G ⧸ D.H) (x : D.H) := (D.rep i)⁻¹ * D.place j x

lemma relativePlace_meas {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (D : Block G) (i j : G ⧸ D.H) :
    Measurable (relativePlace D i j) :=
  (measurable_const_mul (D.rep i)⁻¹).comp (D.embedding (D.rep j)).measurable

def atCandidate {S T : Type*} (f : Tuple S m × T → ℝ) (g : S → T) :=
  f ∘ Prod.map id g

lemma atCandidate_meas {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {f : Tuple S m × T → ℝ} {g : S → T} (mf : Measurable f) (mg : Measurable g) :
    Measurable (atCandidate f g) := mf.comp (measurable_id.prodMap mg)

def keyFn (h : StableBlock M B) (i j : V E ⧸ B.H) :=
  atCandidate (fun p : Tuple B.H (arity F E) × V E => position h p.1 p.2)
    (relativePlace B i j)

lemma keyFn_meas (i j : V E ⧸ B.H) : Measurable (keyFn h i j) :=
  atCandidate_meas (position_meas (m := arity F E) h) (relativePlace_meas B i j)

def frames (h : StableBlock M B) : Frames (V E ⧸ B.H) B.H (arity F E) where
  label := Sum.elim (fun _ => 0) (Frame.code (action h).Part)
  key i P j x := optKey (keyFn h i j) P x
  label_meas := measurable_fun_sum measurable_const (Frame.measurable_code _)
  key_meas i j := optKey_meas (keyFn_meas h i j)

variable [ProperSpace F] [FiniteDimensional F E] (η : Measure (V E)) [η.IsHaarMeasure]

lemma span_frame (B : Block (V E)) :
    ∀ᵐ P ∂iid (B.normalized η) (arity F E), affineSpan F (range (project B ∘ P)) = ⊤ := by
  have := B.probability η
  let m := Module.finrank F E
  have pr := mp_take (B.normalized η) (show m+1 ≤ arity F E from Nat.le_succ _)
  filter_upwards [pr.quasiMeasurePreserving.ae (span_ae (F := F) η B)] with P hp
  exact top_unique (hp ▸ (affineSpan_mono F
    (show range (project B ∘ take (show m+1 ≤ arity F E from Nat.le_succ _) P) ⊆
      range (project B ∘ P) from fun _ ⟨i,hi⟩ => ⟨Fin.castLE (Nat.le_succ _) i,hi⟩)))

variable [Nontrivial E] [CompactSpace M] [CompactSpace B.H]

lemma label_diffuse (t : ℝ) :
    ∀ᵐ P ∂iid (B.normalized η) (arity F E), Frame.code (action h).Part P ≠ t := by
  have := B.probability η
  have := B.diffuse η (nondiscrete F)
  let i : Fin (arity F E) := ⟨0,Nat.zero_lt_succ _⟩
  have mp := mp_firstFresh (fun _ : Fin (arity F E) => B.normalized η) i
  have m : MeasurableSet {P : Tuple B.H (arity F E) | Frame.code (action h).Part P ≠ t} :=
    ((Frame.measurable_code (action h).Part) (measurableSet_singleton t)).compl
  change ∀ᵐ P ∂Measure.pi (fun _ : Fin (arity F E) => B.normalized η), _
  rw [← mp.map_eq]
  apply (ae_map_iff mp.measurable.aemeasurable m).mpr
  apply (Measure.ae_prod_iff_ae_ae (m.preimage mp.measurable)).mpr
  filter_upwards [Frame.diffuse_code (action h).Part _ (frame η h) i] with P hp
  exact hp t

theorem ready_frames : AdequateFrames (B.normalized η) (frames h) := by
  refine ⟨?_,label_diffuse h η⟩
  intro i
  let μ := iid (B.normalized η) (arity F E)
  let D := {P : Tuple B.H (arity F E) | ¬ affineSpan F (range (project B ∘ P)) = ⊤}
  have h0 : μ D = 0 := ae_iff.mp (span_frame (F := F) η B)
  have e : μ (toMeasurable μ D) = 0 := (measure_toMeasurable D).trans h0
  refine ⟨range Sum.inr ∩ restore ⁻¹' (toMeasurable μ D)ᶜ,
    measurableSet_range_inr.inter (restore_meas (measurableSet_toMeasurable _ _).compl),?_,?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp e] with P hp
    exact ⟨⟨P,rfl⟩,hp⟩
  rintro _ ⟨⟨P,rfl⟩,hp⟩ ⟨j,x⟩ ⟨k,y⟩ eq
  have span : affineSpan F (range (project B ∘ P)) = ⊤ := by
    by_contra ne
    exact hp (subset_toMeasurable μ D ne)
  change position h P ((B.rep i)⁻¹ * B.place j x) =
    position h P ((B.rep i)⁻¹ * B.place k y) at eq
  exact B.place_injective (mul_left_cancel (position_inj h span eq))

end Affine
end PoissonGroups
