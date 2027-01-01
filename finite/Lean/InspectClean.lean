module

public import InspectGain

@[expose] public section

/-! # Proper assignment weights independent of the full-size test -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


variable {m n j : ℕ} {f g : Tuple Seed n → ℝ}

structure Clean (f : Tuple Seed n → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ z, 0 ≤ f z
  integrable : Integrable f (iid bank n)
  protects : ∀ i : Fin n, Protected n i f

namespace Clean

lemma const {c : ℝ} (h : 0 ≤ c) : Clean (n := n) (fun _ => c) :=
  ⟨measurable_const,fun _ => h,integrable_const _,fun _ _ _ _ _ => rfl⟩

lemma plus (hf : Clean f) (hg : Clean g) : Clean (fun z => f z + g z) :=
  ⟨hf.meas.add hg.meas,fun z => add_nonneg (hf.nonneg z) (hg.nonneg z),
    hf.integrable.add hg.integrable,
    fun i z q u h => congrArg₂ (· + ·) (hf.protects i z q u h) (hg.protects i z q u h)⟩

lemma scale (hf : Clean f) {c : ℝ} (h : 0 ≤ c) : Clean (fun z => c * f z) :=
  ⟨measurable_const.mul hf.meas,fun z => mul_nonneg h (hf.nonneg z),hf.integrable.const_mul c,
    fun i z q u eq => congrArg (c * ·) (hf.protects i z q u eq)⟩

lemma sum {I : Type*} (s : Finset I) {f : I → Tuple Seed n → ℝ}
    (h : ∀ i ∈ s, Clean (f i)) : Clean (fun z => ∑ i ∈ s, f i z) :=
  ⟨Finset.measurable_sum s fun i hi => (h i hi).meas,
    fun z => Finset.sum_nonneg fun i hi => (h i hi).nonneg z,
    integrable_finsetSum _ fun i hi => (h i hi).integrable,
    fun a z q u hq => Finset.sum_congr rfl fun i hi => (h i hi).protects a z q u hq⟩

theorem times_gate (hf : Clean f) (w : Window) (hg : g ∈ Tests (Fin n) Seed) :
    (∫ z, w.scan z * (f z * g z) ∂iid bank n) =
      w.rate * ∫ z, f z * g z ∂iid bank n := by
  obtain ⟨mg,bg,i,hi⟩ := hg
  have ig := hf.integrable.mul_bdd mg.aestronglyMeasurable (ae_of_all _ bg)
  have it := ig.bdd_mul w.scan_meas.aestronglyMeasurable (ae_of_all _ w.scan_norm)
  rw [← integral_const_mul]
  refine refresh (s := fun t => (i,key t)) (measurable_const.prodMk key_meas)
    (w.scan_meas.mul (hf.meas.mul mg)) it ?_
  intro z _
  let d := (i,key (tags z))
  have r (u) : f (put z d u) * g (put z d u) = f z * g z :=
    ((hf.protects i).mul (Protected.of_omits hi)) z _ _ rfl
  change (∫ u, w.scan (put z d u) * (f (put z d u) * g (put z d u)) ∂unitLaw) = _
  simp_rw [r]
  rw [integral_mul_const]
  exact congrArg (· * (f z * g z)) (w.scan_mean z (Embedding.refl _) d rfl ⟨i,rfl⟩)

end Clean

namespace Window
variable (w : Window)

lemma clean_scan (e : Port m n) (h : m < n) :
    Clean (fun z => w.scan (z ∘ e)) :=
  ⟨w.scan_meas.comp (proj_meas e),fun _ => (w.scan_bounds _).1,
    EquivariantThinning.Boxes.int_bdd (w.scan_meas.comp (proj_meas e)) (fun _ => w.scan_norm _),
    fun i z q u hq => w.scan_quiet z e (i,q) u (fun he => (h.ne.trans_eq hq.symm) (congrArg Prod.fst he))⟩

lemma clean_run (e : Port (m+1) n) (a : Fin (m+1)) (b k : ℕ) :
    Clean (fun z => w.run a b k (z ∘ e)) := by
  refine ⟨(w.run_meas _ _ _).comp (proj_meas _),fun _ => w.run_nonneg _ _ _ _,
    EquivariantThinning.Boxes.int_bdd ((w.run_meas _ _ _).comp (proj_meas _))
      (fun _ => w.run_norm _ _ _ _),?_⟩
  intro i z q u hq
  have hm : m+1 ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  refine Finset.prod_congr rfl fun j _ => ?_
  have r : tags (z ∘ e) = tags z ∘ e := rfl
  simp only [visit,tags_proj_put,r]
  let d := missing a b j (tags z ∘ e)
  exact (w.clean_scan (d.succAboveEmb.trans e) hm).protects i z q u hq

lemma clean_gain (e : Port (m+1) n) (a : Fin (m+1)) (k : ℕ) :
    Clean (fun z => w.gain a k (z ∘ e)) := by
  have hm : m+1 ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  let d := a.succAboveEmb.trans e
  refine Clean.sum (Finset.range k) (f := fun j z =>
    (1-w.scan (z ∘ d)) * w.run a 2 j (z ∘ e)) (fun j _ => ?_)
  have hc := w.clean_scan d hm
  have hr := w.clean_run e a 2 j
  exact ⟨(measurable_const.sub hc.meas).mul hr.meas,fun _ =>
    mul_nonneg (sub_nonneg.mpr (w.scan_bounds _).2) (hr.nonneg _),
    hr.integrable.bdd_mul (measurable_const.sub hc.meas).aestronglyMeasurable
      (ae_of_all _ fun _ => w.avoid_norm _),
    fun i => Protected.mul (fun z q u h => congrArg (1 - ·) (hc.protects i z q u h))
      (hr.protects i)⟩

end Window

end Roles
end FinitePoissonSplitting
