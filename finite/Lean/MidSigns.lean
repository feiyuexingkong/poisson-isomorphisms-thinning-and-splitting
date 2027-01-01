module

public import MidBounds

@[expose] public section

/-! # Positivity of the finite corner and its trial reserves -/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Mid

open Lower
namespace Segment
variable {t : ℝ} (h : Segment t)
include h
set_option maxHeartbeats 1400000

lemma up : 0 < u t := by
  suffices v₀ : 0 < u t - (bhigh t - exp (b t)) by
    linarith only [v₀, h.exB.2]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma dp : 0 < d t := by
  suffices v₀ : 0 < d t - (exp (a t) - alow t) - (exp (b t) - blow t) by
    linarith only [v₀, h.exA.1, h.exB.1]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma twelve : 0 ≤ table t 1 2 - v t := by
  suffices v₀ : 0 ≤ table t 1 2 - v t - (ahigh t - exp (a t)) - (bhigh t - exp (b t)) by
    linarith only [v₀, h.exA.2, h.exB.2]
  simp only [table,change,patch]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma thirteen : 0 ≤ table t 1 3 := by
  simp only [table,change,patch]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma fourteen : 0 ≤ table t 1 4 := by
  suffices v₀ : 0 ≤ table t 1 4 - (exp (a t) - alow t) - (bhigh t - exp (b t)) by
    linarith only [v₀, h.exA.1, h.exB.2]
  simp only [table,change,patch]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma fifteen : 0 ≤ table t 1 5 := by
  simp only [table,change,patch]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma twentytwo : 0 ≤ table t 2 2 := by
  suffices v₀ : 0 ≤ table t 2 2 - (exp (a t) - alow t) - (exp (b t) - blow t) by
    linarith only [v₀, h.exA.1, h.exB.1]
  simp only [table,change,patch]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma twentyfour : 0 ≤ table t 2 4 := by
  suffices v₀ : 0 ≤ table t 2 4 - (ahigh t - exp (a t)) - (exp (b t) - blow t) by
    linarith only [v₀, h.exA.2, h.exB.1]
  simp only [table,change,patch]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma thirtyone : 0 ≤ table t 3 1 - 18/25*free t := by
  suffices v₀ : 0 ≤ table t 3 1 - 18/25*free t - 7/25*(ahigh t - exp (a t)) - 7/25*(bhigh t - exp (b t)) by
    linarith only [v₀, h.exA.2, h.exB.2]
  simp only [table,change,patch]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma thirtytwo : 0 ≤ table t 3 2 - 7/25*free t := by
  suffices v₀ : 0 ≤ table t 3 2 - 7/25*free t - 7/25*(exp (a t) - alow t) - 7/25*(exp (b t) - blow t) by
    linarith only [v₀, h.exA.1, h.exB.1]
  simp only [table,change,patch]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma fortyone : 0 ≤ table t 4 1 := by
  suffices v₀ : 0 ≤ table t 4 1 - (ahigh t - exp (a t)) - (exp (b t) - blow t) by
    linarith only [v₀, h.exA.2, h.exB.1]
  simp only [table,change,patch]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma fortytwo : 0 ≤ table t 4 2 := by
  suffices v₀ : 0 ≤ table t 4 2 - (exp (a t) - alow t) - (bhigh t - exp (b t)) by
    linarith only [v₀, h.exA.1, h.exB.2]
  simp only [table,change,patch]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma fiftyone : 0 ≤ table t 5 1 := by
  simp only [table,change,patch]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma fiftytwo : 0 ≤ table t 5 2 := by
  simp only [table,change,patch]
  norm_num [bare,adjust,due,t3,t4,t5,t6,t7,tail4,tail3,x,z,w,Lower.v,
    free,d,g,u,v,alow,ahigh,blow,bhigh,hi,lo,a,b,expTerm,Nat.factorial]
  ring_nf
  rcases h.2.eq_or_lt with ht|ht
  · rw [ht]
    norm_num
  obtain ⟨s,hs,rfl⟩ := h.param ht
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

end Segment

end Mid
end FinitePoissonSplitting
