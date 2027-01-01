module

public import PalmConfig

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm

namespace Config

open Packet

/-- A deterministic enumeration used solely for measurability checks. -/
abbrev Index := ℕ × Σ n : ℕ, Fin n

def coord (n : ℕ) (i : Fin n) (a : Cloud ℝ) :=
  if h : a.card = n then enum ⟨a,h⟩ i else 0

lemma coord_meas (n : ℕ) (i : Fin n) : Measurable (coord n i) := by
  apply measurable_on_classes
  intro j
  by_cases h : j = n
  · subst j
    have e : coord n i ∘ (Subtype.val : Class ℝ n → Cloud ℝ) =
        fun a => enum a i := by
      funext a
      simp [coord,a.property]
    rw [e]
    exact (measurable_pi_apply i).comp measurable_enum
  · have e : coord n i ∘ (Subtype.val : Class ℝ j → Cloud ℝ) =
        fun _ => (0:ℝ) := by
      funext a
      simp [coord,a.property,h]
    rw [e]
    exact measurable_const

def atSlot (d : Index) (x : Config) := coord d.2.1 d.2.2 (shell d.1 x)

lemma atSlot_meas (d : Index) : Measurable (atSlot d) :=
  (coord_meas _ _).comp (shell_meas _)

lemma atSlot_spec (x : Config) (d : Index) (h : (shell d.1 x).card = d.2.1) :
    atSlot d x ∈ x.pts := by
  let a : Class ℝ d.2.1 := ⟨shell d.1 x,h⟩
  have m : enum a d.2.2 ∈ (sample (enum a)).pts := (mem_sample (enum_inj a)).mpr ⟨_,rfl⟩
  rw [enum_sample] at m
  rw [atSlot,coord,dite_eq_left h]
  exact ((mem_shell (x := x) (k := d.1)).mp m).1

lemma slots (x : Config) (t : ℝ) :
    t ∈ x.pts ↔ ∃ d : Index, (shell d.1 x).card = d.2.1 ∧ t = atSlot d x := by
  constructor
  · intro ht
    let a := shell (ringNo t) x
    let b : Class ℝ a.card := ⟨a,rfl⟩
    have h : t ∈ (sample (enum b)).pts := by
      rw [enum_sample]
      exact mem_shell.mpr ⟨ht,rfl⟩
    obtain ⟨i,hi⟩ := (mem_sample (enum_inj b)).mp h
    exact ⟨⟨ringNo t,⟨a.card,i⟩⟩,rfl,by simpa [atSlot,coord,a] using hi.symm⟩
  · rintro ⟨d,h,rfl⟩
    exact atSlot_spec x d h

variable {X I : Type*} [MeasurableSpace X] {x : X → Config} {t : X → ℝ}

lemma mem_meas (mx : Measurable x) (mt : Measurable t) :
    MeasurableSet {a | t a ∈ (x a).pts} := by
  simp_rw [slots,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun d => (measurableSet_eq_fun
    (measurable_card.comp ((shell_meas d.1).comp mx)) measurable_const).inter
      (measurableSet_eq_fun mt ((atSlot_meas d).comp mx))

lemma exists_meas (mx : Measurable x) {P : X → ℝ → Prop}
    (h : ∀ u : X → ℝ, Measurable u → MeasurableSet {a | P a (u a)}) :
    MeasurableSet {a | ∃ z ∈ (x a).pts, P a z} := by
  have eq : {a | ∃ z ∈ (x a).pts, P a z} =
      {a | ∃ d, atSlot d (x a) ∈ (x a).pts ∧ P a (atSlot d (x a))} := by
    ext a
    constructor
    · rintro ⟨z,hz,hp⟩
      obtain ⟨d,_,rfl⟩ := (slots _ _).mp hz
      exact ⟨d,hz,hp⟩
    · rintro ⟨d,hz,hp⟩
      exact ⟨_,hz,hp⟩
  rw [eq,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun d =>
    (mem_meas mx ((atSlot_meas d).comp mx)).inter (h _ ((atSlot_meas d).comp mx))

/-- A measurable membership test together with any countable measurable
cover of the points suffices for measurability in the counting sigma-field. -/
lemma cloud_meas_of_cover [Countable I] {x : X → Cloud ℝ} {u : I → X → ℝ}
    (mu : ∀ i, Measurable (u i)) (cover : ∀ a, ∀ z ∈ (x a).pts, ∃ i, u i a = z)
    (hit : ∀ i, MeasurableSet {a | u i a ∈ (x a).pts}) : Measurable x := by
  classical
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  rintro ⟨B,mB⟩
  change Measurable (fun a => count B (x a))
  let s (a : X) := (x a).pts.filter (· ∈ B)
  have m (i : I) : MeasurableSet {a | u i a ∈ s a} := by
    simp only [s,Finset.mem_filter]
    exact (hit i).inter ((mu i) mB)
  apply measurable_of_Ici
  intro n
  have eq : {a | n ≤ (s a).card} =
      {a | ∃ f : Fin n → I, Function.Injective (fun j => u (f j) a) ∧
        ∀ j, u (f j) a ∈ s a} := by
    ext a
    constructor
    · intro h
      let e := (s a).orderEmbOfFin (show (s a).card = (s a).card from rfl)
      have he (i : Fin n) : e (Fin.castLE h i) ∈ s a := Finset.orderEmbOfFin_mem _ _ _
      choose f hf using fun i : Fin n =>
        cover a _ (Finset.mem_filter.mp (he i)).1
      refine ⟨f,fun i j hij => ?_,fun i => (hf i).symm ▸ he i⟩
      exact Fin.ext (congrArg (@Fin.val (s a).card) (e.injective ((hf i).symm.trans (hij.trans (hf j)))))
    · rintro ⟨f,hi,hf⟩
      have h : (Finset.univ.image (fun j => u (f j) a)) ⊆ s a := by
        intro z hz
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
        exact hf j
      simpa [Finset.card_image_of_injective _ hi] using Finset.card_le_card h
  change MeasurableSet {a | n ≤ (s a).card}
  rw [eq,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro f
  have h1 : MeasurableSet {a | Function.Injective (fun j => u (f j) a)} :=
    (measurable_injective (S := ℝ) (n := n)).preimage
      (Measurable.of_eval fun j => mu (f j))
  have h2 : MeasurableSet {a | ∀ j, u (f j) a ∈ s a} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => m _
  exact h1.inter h2

lemma meas_of_cover [Countable I] {u : I → X → ℝ}
    (mu : ∀ i, Measurable (u i)) (cover : ∀ a, ∀ z ∈ (x a).pts, ∃ i, u i a = z)
    (hit : ∀ i, MeasurableSet {a | u i a ∈ (x a).pts}) : Measurable x := by
  apply meas_iff.mpr
  intro k
  apply cloud_meas_of_cover (u := u) mu
  · exact fun a z hz => cover a z (mem_shell.mp hz).1
  · intro i
    simp only [mem_shell]
    exact (hit i).inter (measurableSet_eq_fun (ringNo_meas.comp (mu i)) measurable_const)

end Config
end RenewalSymmetry.Palm
