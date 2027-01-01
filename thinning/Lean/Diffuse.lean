module

public import PairCuts
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Conditional diffuseness gives a nondegenerate invariant cost

All almost-everywhere statements below refer to the original probability
measure. The auxiliary parameter is obtained from an independent pair.
-/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace Boxes
variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
variable {G : Set (S ≃ᵐ S)} {z : S × S → ℝ}

/-- A quadratic that is nonzero somewhere has at most two real zeros. -/
lemma few_zeros (A B C : ℝ) (hn : ∃ w, A*w^2+B*w+C ≠ 0) :
    ∃ u v : ℝ, ∀ t : ℝ, A*t^2+B*t+C = 0 → t = u ∨ t = v := by
  by_cases e : ∃ t, A*t^2+B*t+C = 0
  · obtain ⟨u,hu⟩ := e
    by_cases e' : ∃ t, A*t^2+B*t+C = 0 ∧ t ≠ u
    · obtain ⟨v,hv,hvu⟩ := e'
      refine ⟨u,v,?_⟩
      intro t ht
      by_contra! neq
      have slope (s : ℝ) (hs : A*s^2+B*s+C = 0) (hsu : s ≠ u) :
          A*(s+u)+B = 0 := by
        have h : (s-u)*(A*(s+u)+B) = 0 := by linarith
        exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hsu)
      have h1 := slope v hv hvu
      have h2 := slope t ht neq.1
      have h3 : A*(t-v) = 0 := by linarith
      have hA := (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr neq.2)
      rw [hA,zero_mul,zero_add] at h1
      rw [hA,h1,zero_mul,zero_mul,zero_add,zero_add] at hu
      obtain ⟨w,hw⟩ := hn
      exact hw (by simp [hA,h1,hu])
    · exact ⟨u,u,fun t h => Or.inl (by_contra fun ne => e' ⟨t,h,ne⟩)⟩
  · exact ⟨0,0,fun t ht => (e ⟨t,ht⟩).elim⟩

def transform (t a : ℝ) := 1 / (t+a)

lemma exceptions {a b c d : ℝ} (hba : b ≠ a) (hca : c ≠ a) (hda : d ≠ a) :
    ∃ u v : ℝ, ∀ t : ℝ,
      t+a ≠ 0 → t+b ≠ 0 → t+c ≠ 0 → t+d ≠ 0 →
      transform t a + transform t d - transform t b - transform t c = 0 →
        t = u ∨ t = v := by
  let A := b+c-a-d
  let B := 2*(b*c-a*d)
  let C := (a+d)*b*c - (b+c)*a*d
  have hn : A*(-a)^2+B*(-a)+C ≠ 0 := by
    have h : A*(-a)^2+B*(-a)+C = (b-a)*(c-a)*(d-a) := by
      unfold A B C
      ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hba) (sub_ne_zero.mpr hca))
      (sub_ne_zero.mpr hda)
  obtain ⟨u,v,h⟩ := few_zeros A B C ⟨-a,hn⟩
  refine ⟨u,v,?_⟩
  intro t ha hb hc hd eq
  apply h
  unfold transform at eq
  field_simp at eq
  unfold A B C
  linarith

def Diffuse (μ : Measure S) (z : S × S → ℝ) :=
  ∀ᵐ x ∂μ, ∀ t : ℝ, ∀ᵐ y ∂μ, z (x,y) ≠ t

omit [IsProbabilityMeasure μ] in
lemma norm_diffuse (hd : Diffuse μ z) : Diffuse μ (fun p => ‖z p‖) := by
  unfold Diffuse at *
  filter_upwards [hd] with x hx
  intro t
  filter_upwards [hx t,hx (-t)] with y hp hn
  intro he
  rw [Real.norm_eq_abs] at he
  have nt : 0 ≤ t := he ▸ abs_nonneg _
  exact ((abs_eq nt).mp he).elim hp hn

lemma flat (mz : Measurable z) (hd : Diffuse μ z) (t : ℝ) :
    ∀ᵐ p ∂μ.prod μ, z p ≠ t := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun mz measurable_const).compl).mpr
  filter_upwards [hd] with x hx using hx t

lemma corners (mz : Measurable z) (hd : Diffuse μ z) (sym : ∀ x y, z (x,y) = z (y,x)) :
    ∀ᵐ p ∂four μ, z (cross p).1 ≠ z p.1 ∧ z (cross p).2 ≠ z p.1 ∧ z p.2 ≠ z p.1 := by
  have mf : Measurable (fun p : Quad S => z p.1) := mz.comp measurable_fst
  have me : MeasurableSet {p : Quad S |
      z (cross p).1 ≠ z p.1 ∧ z (cross p).2 ≠ z p.1 ∧ z p.2 ≠ z p.1} :=
    (measurableSet_eq_fun (mz.comp cross_meas.fst) mf).compl.inter
      ((measurableSet_eq_fun (mz.comp cross_meas.snd) mf).compl.inter
        (measurableSet_eq_fun (mz.comp measurable_snd) mf).compl)
  have fst : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have snd : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  apply (Measure.ae_prod_iff_ae_ae me).mpr
  filter_upwards [fst.quasiMeasurePreserving.ae hd,
    snd.quasiMeasurePreserving.ae hd] with p hx hy
  filter_upwards [snd.quasiMeasurePreserving.ae (hx (z p)),
    fst.quasiMeasurePreserving.ae (hy (z p)), flat mz hd (z p)] with q h1 h2 h3
  refine ⟨h1,?_,h3⟩
  change z (q.1,p.2) ≠ z p
  rw [sym q.1 p.2]
  exact h2

def param (z : S × S → ℝ) (q : S × S) := 1 + z q

def obj (z : S × S → ℝ) (q x : S × S) := transform (param z q) (z x)

omit [IsProbabilityMeasure μ] in
lemma obj_meas (mz : Measurable z) (q : S × S) : Measurable (obj z q) :=
  measurable_const.div (measurable_const.add mz)

omit [MeasurableSpace S] in
lemma obj_bound (hz : ∀ p, 0 ≤ z p) (q x : S × S) : ‖obj z q x‖ ≤ 1 := by
  have u := hz q
  have v := hz x
  unfold obj transform param
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (by linarith)

lemma exists_obj (mz : Measurable z) (hd : Diffuse μ z) (sym : ∀ x y, z (x,y) = z (y,x))
    (hz : ∀ p, 0 ≤ z p) : ∃ q, ∀ᵐ p ∂four μ, change (obj z q) p ≠ 0 := by
  have me (φ : Quad S → S × S) (mφ : Measurable φ) :
      Measurable (fun x : Quad S × (S × S) => obj z x.2 (φ x.1)) :=
    measurable_const.div ((measurable_const.add (mz.comp measurable_snd)).add
       (mz.comp (mφ.comp measurable_fst)))
  have mc : Measurable (fun x : Quad S × (S × S) => change (obj z x.2) x.1) :=
    (((me _ measurable_fst).add (me _ measurable_snd)).sub
      (me _ cross_meas.fst)).sub (me _ cross_meas.snd)
  have h : ∀ᵐ p ∂four μ, ∀ᵐ q ∂μ.prod μ, change (obj z q) p ≠ 0 := by
    filter_upwards [corners mz hd sym] with p hp
    obtain ⟨u,v,bad⟩ := exceptions hp.1 hp.2.1 hp.2.2
    filter_upwards [flat mz hd (u-1),flat mz hd (v-1)] with q h1 h2
    have pos (x : S × S) : param z q + z x ≠ 0 := by
      unfold param
      linarith [hz x,hz q]
    intro he
    rcases bad (param z q) (pos _) (pos _) (pos _) (pos _) he with hu|hv
    · exact h1 (by unfold param at hu; linarith)
    · exact h2 (by unfold param at hv; linarith)
  exact ((Measure.ae_ae_comm (p := fun p q => change (obj z q) p ≠ 0)
      (measurableSet_eq_fun mc measurable_const).compl).mp h).exists

theorem cuts_of_diffuse (hG : ∀ g ∈ G, MeasurePreserving g μ μ)
    (mz : Measurable z) (hd : Diffuse μ z) (sym : ∀ x y, z (x,y) = z (y,x))
    (sz : ∀ g ∈ G, ∀ x y, z (g x,g y) = z (x,y)) : PairCuts μ G := by
  obtain ⟨q,hq⟩ := exists_obj mz.norm (norm_diffuse hd)
    (fun x y => congrArg norm (sym x y)) (fun _ => norm_nonneg _)
  apply cuts_of_change hG (obj_meas mz.norm q) (obj_bound (fun x => norm_nonneg (z x)) q) _ hq
  intro g hg x y
  simp only [obj,sz g hg]

/-- Deterministic pair selection under the manuscript's hypothesis (D). -/
theorem selection_of_diffuse (hG : ∀ g ∈ G, MeasurePreserving g μ μ)
    (mz : Measurable z) (hd : Diffuse μ z) (sym : ∀ x y, z (x,y) = z (y,x))
    (sz : ∀ g ∈ G, ∀ x y, z (g x,g y) = z (x,y)) :
    ∃ D, Maximal μ G D ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 - (μ.prod μ).real (covered D)ᶜ →
        ∃ C, Admissible G C ∧ SingletonLaw μ C t :=
  pair_selection hG (cuts_of_diffuse hG mz hd sym sz)

end Boxes
end EquivariantThinning
