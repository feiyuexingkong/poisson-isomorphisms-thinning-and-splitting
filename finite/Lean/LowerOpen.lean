module

public import DiagonalIff

@[expose] public section

/-! # Stability of the explicit lower table under perturbations of both rates -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Lower

local macro "continuity_lower" : tactic =>
  `(tactic| first | fun_prop (disch := assumption) | (simp only [priceB,priceA,highA,highB,plainB,remB,portionB,probA,probB,
      m12,m21,m14,m23,m24,slack,delta,tail4,tail3,expTerm,p,N,q,x,z,w,u,v]; fun_prop (disch := assumption)))

set_option maxHeartbeats 4000000 in
theorem Range.near_open {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {pt : X}
    (h : Range (f pt) (g pt)) (hf : ContinuousAt f pt) (hg : ContinuousAt g pt) :
    ∀ᶠ r in 𝓝 pt, OpenData (f r) (g r) := by
  have d₁ := h.ppos.ne'
  have d₂ := h.beta_pos.ne'
  have d₃ := (sub_pos.mpr h.beta_lt).ne'
  have d₄ := (mul_pos (show (0:ℝ) < 3 by norm_num) h.pb).ne'
  simp only [probB,p,v,x] at d₁ d₂ d₃ d₄
  have hal : ∀ᶠ r in 𝓝 pt, 4/3 < (f r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.al
    all_goals continuity_lower
  have hbl : ∀ᶠ r in 𝓝 pt, 4/3 < (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.bl
    all_goals continuity_lower
  have hau : ∀ᶠ r in 𝓝 pt, (f r) < 2 := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.au
    all_goals continuity_lower
  have hbu : ∀ᶠ r in 𝓝 pt, (g r) < 2 := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.bu
    all_goals continuity_lower
  have hpa : ∀ᶠ r in 𝓝 pt, 0 < u (f r) (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.pa
    all_goals continuity_lower
  have hpb : ∀ᶠ r in 𝓝 pt, 0 < v (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.pb
    all_goals continuity_lower
  have hd : ∀ᶠ r in 𝓝 pt, 0 < delta (f r) (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.d
    all_goals continuity_lower
  have hzz : ∀ᶠ r in 𝓝 pt, delta (f r) (g r) < z (f r) * z (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.zz
    all_goals continuity_lower
  have hone : ∀ᶠ r in 𝓝 pt, 0 < m14 (f r) (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.one
    all_goals continuity_lower
  have hfour : ∀ᶠ r in 𝓝 pt, 0 < m14 (g r) (f r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.four
    all_goals continuity_lower
  have hab : ∀ᶠ r in 𝓝 pt, 0 < m12 (f r) (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.ab
    all_goals continuity_lower
  have hba : ∀ᶠ r in 𝓝 pt, 0 < m21 (f r) (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.ba
    all_goals continuity_lower
  have hla : ∀ᶠ r in 𝓝 pt, 0 < highA (f r) (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.la
    all_goals continuity_lower
  have hlb : ∀ᶠ r in 𝓝 pt, 0 < highB (f r) (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.lb
    all_goals continuity_lower
  have hpl : ∀ᶠ r in 𝓝 pt, 0 < portionB (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.pl
    all_goals continuity_lower
  have hpu : ∀ᶠ r in 𝓝 pt, portionB (g r) < 1 := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.pu
    all_goals continuity_lower
  have hpr : ∀ᶠ r in 𝓝 pt, 0 < priceB (f r) (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.pr
    all_goals continuity_lower
  have har : ∀ᶠ r in 𝓝 pt, priceA (f r) (g r) < q (f r) (g r) := by
    apply ContinuousAt.eventually_lt
    · continuity_lower
    · continuity_lower
    · exact h.ar
  have hbr : ∀ᶠ r in 𝓝 pt, 0 < remB (f r) (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.br
    all_goals continuity_lower
  have hqa : ∀ᶠ r in 𝓝 pt, probA (f r) (g r) * N (f r) (g r) < slack (f r) (g r) + remB (f r) (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.qa
    all_goals continuity_lower
  have hua : ∀ᶠ r in 𝓝 pt, slack (f r) (g r) + remB (f r) (g r) < (probA (f r) (g r) + 2*probB (f r) (g r))*N (f r) (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.ua
    all_goals continuity_lower
  have hqr : ∀ᶠ r in 𝓝 pt, (1+probA (f r) (g r)-probB (f r) (g r))*N (f r) (g r) < q (f r) (g r) + remB (f r) (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.qr
    all_goals continuity_lower
  have hur : ∀ᶠ r in 𝓝 pt, q (f r) (g r) + remB (f r) (g r) < (1+probA (f r) (g r)+probB (f r) (g r))*N (f r) (g r) := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.ur
    all_goals continuity_lower
  have hca0 : ∀ᶠ r in 𝓝 pt, priceA (f r) (g r) * m23 (f r) (g r) < highA (f r) (g r) * expTerm ((f r)+(g r)) 5 := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.ca.1
    all_goals continuity_lower
  have hca1 : ∀ᶠ r in 𝓝 pt, priceA (f r) (g r) * m24 (f r) (g r) < highA (f r) (g r) * expTerm ((f r)+(g r)) 6 := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.ca.2.1
    all_goals continuity_lower
  have hca2 : ∀ᶠ r in 𝓝 pt, priceA (f r) (g r) * (x (f r) * expTerm (g r) 5) < highA (f r) (g r) * expTerm ((f r)+(g r)) 7 := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.ca.2.2
    all_goals continuity_lower
  have hcb0 : ∀ᶠ r in 𝓝 pt, priceB (f r) (g r) * m23 (g r) (f r) < highB (f r) (g r) * expTerm ((g r)+(f r)) 5 := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.cb.1
    all_goals continuity_lower
  have hcb1 : ∀ᶠ r in 𝓝 pt, priceB (f r) (g r) * m24 (g r) (f r) < highB (f r) (g r) * expTerm ((g r)+(f r)) 6 := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.cb.2.1
    all_goals continuity_lower
  have hcb2 : ∀ᶠ r in 𝓝 pt, priceB (f r) (g r) * (x (g r) * expTerm (f r) 5) < highB (f r) (g r) * expTerm ((g r)+(f r)) 7 := by
    apply ContinuousAt.eventually_lt ?_ ?_ h.cb.2.2
    all_goals continuity_lower
  filter_upwards [hal,hbl,hau,hbu,hpa,hpb,hd,hzz,hone,hfour,hab,hba,hla,hlb,hpl,hpu,hpr,har,hbr,hqa,hua,hqr,hur,hca0,hca1,hca2,hcb0,hcb1,hcb2] with r hal hbl hau hbu hpa hpb hd hzz hone hfour hab hba hla hlb hpl hpu hpr har hbr hqa hua hqr hur hca0 hca1 hca2 hcb0 hcb1 hcb2
  exact ⟨hal,hbl,hau,hbu,hpa,hpb,hd,hzz,hone,hfour,hab,hba,hla,hlb,hpl,hpu,hpr,har,hbr,hqa,hua,hqr,hur,⟨hca0,hca1,hca2⟩,⟨hcb0,hcb1,hcb2⟩⟩

end Lower
end FinitePoissonSplitting
