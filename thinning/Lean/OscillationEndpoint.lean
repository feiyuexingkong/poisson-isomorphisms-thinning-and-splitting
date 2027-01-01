module

public import OscillationInterval

@[expose] public section

/-!
# The right endpoint depends only on the presence of small positive masses
-/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace EquivariantThinning
namespace TV

variable {S : Type*} [MeasurableSpace S]
variable {ν : Measure S} {G : Set (S ≃ᵐ S)} {x : ℝ}

def smallMass (ν : Measure S) (G : Set (S ≃ᵐ S)) : Prop :=
  ∀ ε > 0, ∃ x ∈ massSet ν G, 0 < x ∧ x < ε

lemma fraction_one (h : x ∈ massSet ν G) (hx : 0 < x) : fraction ν G x = 1 := by
  have e : rho ν G x = x :=
    le_antisymm (rho_bounds ν G hx.le).2 (le_rho ⟨h,hx.le,le_rfl⟩)
  rw [fraction,e,div_self hx.ne']

theorem upper_one (h : smallMass ν G) : upperRatio ν G = 1 := by
  have b := fraction_bounded ν G
  refine le_antisymm (limsup_le_of_le b.1.isCoboundedUnder_le ?_)
    (le_limsup_of_frequently_le ?_ b.2)
  · have l : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    exact l.mono fun _ hx => (fraction_unit ν G hx).2
  · rw [(nhdsGT_basis _).frequently_iff]
    intro ε he
    obtain ⟨x,hx,p,q⟩ := h ε he
    exact ⟨x,⟨p,q⟩,(fraction_one hx p).ge⟩

theorem ratio_zero (h : ¬ smallMass ν G) :
    lowerRatio ν G = 0 ∧ upperRatio ν G = 0 := by
  unfold smallMass at h
  push Not at h
  obtain ⟨ε,he,all⟩ := h
  have l : Tendsto (fraction ν G) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [right_small he] with x hx
    have e : rho ν G x = 0 := by
      refine le_antisymm (csSup_le (below_nonempty ν G hx.1.le) ?_)
        (rho_bounds ν G hx.1.le).1
      rintro k ⟨a,_,b⟩
      exact le_of_not_gt fun p => (all k a p).not_gt (b.trans_lt hx.2)
    simp [fraction,e]
  exact ⟨l.liminf_eq,l.limsup_eq⟩

theorem gain_limits_zero [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (stat : PairStatistic ν G)
    (ht : 0 < tau ν G) (h : ¬ smallMass ν G) : rightLimits (gain ν G) = {0} := by
  rw [gain_limits hG stat ht,(ratio_zero h).1,(ratio_zero h).2,mul_zero,Icc_self]

theorem gain_limits_small [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (stat : PairStatistic ν G)
    (ht : 0 < tau ν G) (h : smallMass ν G) :
    rightLimits (gain ν G) = Icc (tau ν G / 4 * lowerRatio ν G) (tau ν G / 4) := by
  rw [gain_limits hG stat ht,upper_one h,mul_one]

end TV
end EquivariantThinning
