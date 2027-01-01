module

public import PairCriterion

@[expose] public section

/-!
# The zero set is a finite union of closed intervals
-/
open Set Filter MeasureTheory IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open TV Flow

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

def region (d : Decisions I) := {t ∈ Icc (0:ℝ) 1 | F.Cuts t d}

lemma demand_continuous (z : Option I) : Continuous (fun t => F.demand t z) := by
  cases z <;> simp only [demand] <;> fun_prop

lemma region_compact (d : Decisions I) : IsCompact (F.region d) := by
  have e : F.region d = Icc (0:ℝ) 1 ∩ ⋂ B : Finset (Option I),
      {t | forced (Label.squareWeights F.w) (F.Allowed d) B ≤ ∑ z ∈ B, F.demand t z} := by
    ext t; simp [region,Cuts]
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_iInter fun B => isClosed_le continuous_const
    (continuous_finsetSum B fun z _ => F.demand_continuous z))

lemma region_convex (d : Decisions I) : Convex ℝ (F.region d) := by
  intro x hx y hy u v hu hv e
  refine ⟨convex_Icc _ _ hx.1 hy.1 hu hv e,fun B => ?_⟩
  have m (z : Option I) : F.demand (u • x + v • y) z =
      u * F.demand x z + v * F.demand y z := by
    cases z <;> simp only [smul_eq_mul,demand] <;> linarith only [e]
  simp only [m,Finset.sum_add_distrib,← Finset.mul_sum]
  have l := add_le_add (mul_le_mul_of_nonneg_left (hx.2 B) hu)
    (mul_le_mul_of_nonneg_left (hy.2 B) hv)
  rwa [← add_mul,e,one_mul] at l

lemma region_interval (d : Decisions I) : ∃ a b : ℝ, F.region d = Icc a b := by
  rcases (F.region d).eq_empty_or_nonempty with h|h
  · exact ⟨1,0,h.trans (Icc_eq_empty_of_lt zero_lt_one).symm⟩
  obtain ⟨a,l⟩ := (F.region_compact d).exists_isLeast h
  obtain ⟨b,u⟩ := (F.region_compact d).exists_isGreatest h
  exact ⟨a,b,Subset.antisymm (fun _ hx => ⟨l.2 hx,u.2 hx⟩)
    ((convex_iff_ordConnected.mp (F.region_convex d)).out l.1 u.1)⟩

theorem profile_intervals [StandardBorelSpace S] :
    ∃ C : Set (Set ℝ), C.Finite ∧ (∀ B ∈ C, ∃ a b, B = Icc a b) ∧
      {t ∈ Icc (0:ℝ) 1 | pairBest F.law F.G t = 0} = ⋃₀ C := by
  refine ⟨F.region '' {d | F.Good d},(Set.toFinite _).image _,?_,?_⟩
  · rintro _ ⟨d,_,rfl⟩
    exact F.region_interval d
  · ext t
    constructor
    · rintro ⟨h,p⟩
      obtain ⟨d,g,c⟩ := (F.profile_zero_iff h.1 h.2).mp p
      exact ⟨_,⟨d,g,rfl⟩,h,c⟩
    · rintro ⟨_,⟨d,g,rfl⟩,h,c⟩
      exact ⟨h,(F.profile_zero_iff h.1 h.2).mpr ⟨d,g,c⟩⟩

end Family
end Tori
end EquivariantThinning
