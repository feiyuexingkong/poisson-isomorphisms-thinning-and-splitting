module

public import GreedyMass
public import OscillationEndpoint

@[expose] public section

/-!
# The exact lower limit of the attainable-mass fraction

For the upper bound, an eventual lower bound for the fraction also
bounds the ratio across every sufficiently small gap. This follows by
taking a test mass strictly between the two proposed bounds.
-/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace EquivariantThinning
namespace Label
namespace Tail
open TV

variable {ε η : ℝ} (t : Tail ε η) {S : Type*} [MeasurableSpace S]
variable {ν : Measure S} {G : Set (S ≃ᵐ S)} {r : ℝ}

include t in
lemma small (fit : subsums t.w ⊆ massSet ν G) : smallMass ν G := by
  intro δ hd
  obtain ⟨i,hi⟩ := (t.w_zero.eventually (gt_mem_nhds hd)).exists
  exact ⟨t.w i,fit (weight_mem t.w i),t.pos i,hi⟩

lemma lower_ratio (b : η ≤ 1) (fit : subsums t.w ⊆ massSet ν G) :
    η ≤ lowerRatio ν G := by
  apply le_of_forall_lt
  intro z hz
  obtain ⟨α,e,f⟩ := exists_between hz
  obtain ⟨i,gap⟩ := eventually_atTop.mp (t.ratio.eventually (lt_mem_nhds f))
  refine e.trans_le (le_liminf_of_le (fraction_bounded ν G).2.isCoboundedUnder_ge ?_)
  filter_upwards [right_small (t.rem i)] with x hx
  rcases le_or_gt α 0 with n|n
  · exact n.trans (fraction_unit ν G hx.1).1
  rw [fraction,le_div_iff₀ hx.1]
  exact t.lower n.le (f.le.trans b) (fun j hj => (gap j hj).le) hx.1.le hx.2.le
    (fun A p => le_rho ⟨fit ⟨A,rfl⟩,t.part_nonneg A,p⟩)

lemma upper_ratio (hr : 0 < r)
    (fit : ∀ k ∈ massSet ν G, k < r → k ∈ subsums t.w) :
    lowerRatio ν G ≤ η := by
  apply liminf_le_of_le (fraction_bounded ν G).1
  intro a ha
  obtain ⟨δ,p,all⟩ := (nhdsGT_basis _).eventually_iff.mp ha
  refine ge_of_tendsto t.ratio ?_
  filter_upwards [t.w_zero.eventually (gt_mem_nhds (lt_min hr p))] with i hi
  have left := (lt_min_iff.mp hi).1
  have right := (lt_min_iff.mp hi).2
  rw [le_div_iff₀ (t.pos i)]
  by_contra! e
  have pa : 0 < a := pos_of_mul_pos_left ((t.rem _).trans e) (t.pos _).le
  obtain ⟨x,hx,hx'⟩ := exists_between ((div_lt_iff₀' pa).mpr e)
  have pos := (div_pos (t.rem _) pa).trans hx
  have l := all (show x ∈ Ioo 0 δ from ⟨pos,hx'.trans right⟩)
  rw [fraction,le_div_iff₀ pos] at l
  have q : rho ν G x ≤ t.R (i+1) := by
    refine csSup_le (below_nonempty ν G pos.le) ?_
    rintro k ⟨m,_,u⟩
    have lt := u.trans_lt hx'
    obtain ⟨A,rfl⟩ := fit k m (lt.trans left)
    exact t.gap_bound lt
  exact ((div_lt_iff₀' pa).mp hx).not_ge (l.trans q)

theorem ratio_identity (b : η ≤ 1) (hr : 0 < r)
    (lo : subsums t.w ⊆ massSet ν G)
    (hi : ∀ k ∈ massSet ν G, k < r → k ∈ subsums t.w) :
    lowerRatio ν G = η ∧ upperRatio ν G = 1 :=
  ⟨le_antisymm (t.upper_ratio hr hi) (t.lower_ratio b lo),upper_one (t.small lo)⟩

end Tail
end Label
end EquivariantThinning
