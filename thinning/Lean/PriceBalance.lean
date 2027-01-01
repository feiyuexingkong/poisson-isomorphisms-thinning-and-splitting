module

public import PairRule
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Pair balance for optimal approximation

An invariant slice of the blocked pairs is taken in the same proportion
in each first marginal. On the complementary orientable region we mix
the balancing kernel with fair odds before purifying. This lets the
singleton law compensate for a bias from the higher-count rows.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
variable {G : Set (S ≃ᵐ S)} {D C N J : Set (S × S)} {b γ : ℝ}

def firstMass (ν : Measure S) (N : Set (S × S)) (E : Set S) :=
  (ν.prod ν).real (N ∩ Prod.fst ⁻¹' E)

omit [IsProbabilityMeasure ν] in
lemma first_int (m : MeasurableSet N) {E : Set S} (e : MeasurableSet E) :
    (∫ p, mark N p * flag E p.1 ∂ν.prod ν) = firstMass ν N E := by
  rw [firstMass,← Boxes.flag_int _ (m.inter (e.preimage measurable_fst))]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ N <;> by_cases he : p.1 ∈ E <;> simp [mark,flag,hp,he]

lemma first_compl (m : MeasurableSet N) {E : Set S} (e : MeasurableSet E) :
    firstMass ν N E + firstMass ν Nᶜ E = ν.real E := by
  have mp : MeasurePreserving Prod.fst (ν.prod ν) ν := measurePreserving_fst
  rw [firstMass,firstMass,← measureReal_union
    (show Disjoint (N ∩ Prod.fst ⁻¹' E) (Nᶜ ∩ Prod.fst ⁻¹' E) from
      disjoint_left.mpr fun _ x y => y.1 x.1) (m.compl.inter (e.preimage measurable_fst)),
    ← union_inter_distrib_right,union_compl_self,univ_inter,mp.measureReal_preimage e.nullMeasurableSet]

lemma first_slice (mn : MeasurableSet N) (mc : MeasurableSet C)
    (hb : 0 ≤ b ∧ b ≤ 1) {E : Set S} (e : MeasurableSet E)
    (hz : (∫ p, Residual N C (fun _ => b) p * flag E p.1 ∂ν.prod ν) = 0) :
    firstMass ν C E = b * firstMass ν N E := by
  have hw : ValidWeight (∅ : Set (S ≃ᵐ S)) (fun _ => b) :=
    ⟨measurable_const,fun _ => hb,fun _ _ _ _ => rfl⟩
  have z : (∫ p, mark C p * flag E p.1 ∂ν.prod ν) =
      ∫ p, mark N p * b * flag E p.1 ∂ν.prod ν := by
    apply sub_eq_zero.mp
    rw [← integral_sub (int_flag e (mark_integrable mc) measurable_fst)
      (int_flag e (int_weighted mn hw) measurable_fst)]
    simpa only [Residual,sub_mul] using hz
  rw [← first_int mc e,z,← first_int mn e,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  ring

structure Slice (ν : Measure S) (G : Set (S ≃ᵐ S)) (N J : Set (S × S)) (b : ℝ) : Prop where
  meas : MeasurableSet J
  stable : Stable G J
  symm : ∀ x y, (x,y) ∈ J ↔ (y,x) ∈ J
  sub : J ⊆ N
  law : ∀ E, MeasurableSet E → firstMass ν J E = b * firstMass ν N E

omit [IsProbabilityMeasure ν] in
lemma Slice.total (h : Slice ν G N J b) :
    (ν.prod ν).real J = b * (ν.prod ν).real N := by
  simpa [firstMass] using h.law _ MeasurableSet.univ

theorem blocked_slice (hc : PairCuts ν G) (mn : MeasurableSet N) (sn : Stable G N)
    (block : Blocked ν G N) (hb : 0 ≤ b ∧ b ≤ 1) :
    ∃ J, Slice ν G N J b := by
  have hw : ValidWeight G (fun _ => b) :=
    ⟨measurable_const,fun _ => hb,fun _ _ _ _ => rfl⟩
  obtain ⟨A,sub,ma,sa,z⟩ := hc N mn sn _ hw
  let J := A ∩ Prod.swap ⁻¹' A
  have zero : (ν.prod ν) (A \ Prod.swap ⁻¹' A) = 0 := by
    refine block _ (fun _ h => sub h.1) (ma.diff (ma.preimage measurable_swap)) ?_ ?_
    · intro g hg x y
      simp only [Set.mem_sdiff,mem_preimage,Prod.swap_prod_mk,sa g hg]
    · exact fun x y h1 h2 => h1.2 h2.1
  have ae : ∀ᵐ p ∂ν.prod ν, p ∉ A \ Prod.swap ⁻¹' A := by
    rw [ae_iff]
    simp only [not_not,ofPred_mem_eq]
    exact zero
  refine ⟨J,ma.inter (ma.preimage measurable_swap),?_,?_,fun _ h => sub h.1,?_⟩
  · intro g hg x y
    simp only [J,mem_inter_iff,mem_preimage,Prod.swap_prod_mk,sa g hg]
  · intro x y
    exact and_comm
  · intro E e
    rw [← first_slice mn ma hb e (z E e).1]
    apply measureReal_congr
    filter_upwards [ae] with p hp
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,Classical.byContradiction fun hn => hp ⟨h.1,hn⟩⟩,h.2⟩⟩

omit [MeasurableSpace S] in
lemma covered_win (sub : C ⊆ D) : covered (win D C) = covered D := by
  ext ⟨x,y⟩
  simp only [covered,win,mem_union,mem_preimage,Set.mem_sdiff,Prod.swap_prod_mk]
  constructor
  · rintro ((h|h)|(h|h))
    · exact Or.inl (sub h)
    · exact Or.inr h.1
    · exact Or.inr (sub h)
    · exact Or.inl h.1
  · intro h
    by_cases a : (x,y) ∈ C <;> by_cases b : (y,x) ∈ C <;> simp [a,b]
    exact h.symm

def blend (ν : Measure S) (N : Set (S × S)) (γ : ℝ) (p : S × S) :=
  (1-γ) * kernel ν N p + γ / 2

omit [IsProbabilityMeasure ν] in
lemma blend_valid (hk : ValidWeight G (kernel ν N)) (hg : 0 ≤ γ ∧ γ ≤ 1) :
    ValidWeight G (blend ν N γ) := by
  refine ⟨(measurable_const.mul hk.1).add measurable_const,?_,?_⟩
  · intro p
    unfold blend
    have lo := mul_nonneg (sub_nonneg.mpr hg.2) (hk.2.1 p).1
    have hi := mul_le_of_le_one_right (sub_nonneg.mpr hg.2) (hk.2.1 p).2
    constructor <;> linarith [hg.1]
  · intro g h x y
    rw [blend,blend,hk.2.2 g h]

lemma blend_flip (ν : Measure S) (N : Set (S × S)) (γ : ℝ) (x y : S) :
    blend ν N γ (x,y) + blend ν N γ (y,x) = 1 := by
  have e : kernel ν N (x,y) + kernel ν N (y,x) = 1 := weight_flip ν N x y
  unfold blend
  rw [show kernel ν N (y,x) = 1 - kernel ν N (x,y) by linarith]
  ring

lemma blend_law (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : Maximal ν G D)
    (γ : ℝ) {E : Set S} (e : MeasurableSet E) :
    2 * (∫ p, mark (covered D) p * blend ν (covered D)ᶜ γ p * flag E p.1 ∂ν.prod ν) =
      (1 - tau ν G + γ * tau ν G) * ν.real E - γ * firstMass ν (covered D)ᶜ E := by
  have ma := covered_meas hd.1.1
  have hk := kernel_valid hG ma.compl (uncovered_stable hd.1.2.1)
  have i := int_flag (μ := ν) e (int_weighted ma hk) measurable_fst
  have j := int_flag (μ := ν) e (mark_integrable ma) measurable_fst
  have eq : (∫ p, mark (covered D) p * blend ν (covered D)ᶜ γ p * flag E p.1 ∂ν.prod ν) =
      (1-γ) * (∫ p, mark (covered D) p * kernel ν (covered D)ᶜ p * flag E p.1 ∂ν.prod ν) +
      γ / 2 * (∫ p, mark (covered D) p * flag E p.1 ∂ν.prod ν) := by
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add (i.const_mul (1-γ)) (j.const_mul (γ/2))]
    apply integral_congr_ae
    filter_upwards with p
    unfold blend
    ring
  have m := first_compl (ν := ν) ma e
  rw [eq,first_int ma e,tau_maximal hd]
  linear_combination (1-γ) * kernel_integral hG hd e + γ * m

theorem blend_winner (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hc : PairCuts ν G) (hd : Maximal ν G D) (hg : 0 ≤ γ ∧ γ ≤ 1) :
    ∃ W, Admissible G W ∧ covered W = covered D ∧ ∀ E, MeasurableSet E →
      2 * firstMass ν W E =
        (1 - tau ν G + γ * tau ν G) * ν.real E - γ * firstMass ν (covered D)ᶜ E := by
  have hh := blend_valid (kernel_valid hG (covered_meas hd.1.1).compl
    (uncovered_stable hd.1.2.1)) hg
  obtain ⟨C,sub,mc,sc,z⟩ := hc D hd.1.1 hd.1.2.1 _ hh
  have hw := win_admissible hd.1 sub mc sc
  refine ⟨win D C,hw,covered_win sub,?_⟩
  intro E e
  rw [← first_int hw.1 e,win_integral hd.1 sub mc sc hh (blend_flip _ _ _) e (z E e)]
  exact blend_law hG hd γ e

end TV
end EquivariantThinning
