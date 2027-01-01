module

public import ExchangeValue

@[expose] public section

/-!
# An exact product bound for all preimages of a row with one distinguished label
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Repair

variable {I L : Type*} [Fintype I] [Fintype L] {c : L}

def mass (w : L → ℝ) (x : I → L) := ∏ i, w (x i)

def parents (c : L) (y : I → L) := (Finset.univ : Finset (Plain I c)).filter
  (fun x => ∃ i, y = fresh x i)

variable {w : L → ℝ} {a : ℝ} {y : I → L} {i : I}

omit [Fintype L] in
lemma mass_nonneg (p : ∀ j, 0 ≤ w j) (x : I → L) : 0 ≤ mass w x :=
  Finset.prod_nonneg fun _ _ => p _

omit [Fintype L] in
lemma mass_fresh (w : L → ℝ) (x : Plain I c) (i : I) :
    mass w x.val * w c = mass w (fresh x i) * w (x.val i) := by
  unfold mass
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => w (fresh x i j)) (Finset.mem_univ i),fresh_at]
  have q : ∏ j ∈ Finset.univ.erase i, w (fresh x i j) =
      ∏ j ∈ Finset.univ.erase i, w (x.val j) :=
    Finset.prod_congr rfl (fun j hj => by rw [fresh_other x (Finset.ne_of_mem_erase hj)])
  rw [q,mul_right_comm]

lemma parent_at (h : y i = c) {x : Plain I c} (e : x ∈ parents c y) : y = fresh x i := by
  obtain ⟨j,rfl⟩ := (Finset.mem_filter.mp e).2
  rw [(fresh_iff x j i).mp h]

lemma parent_inj (h : y i = c) : Set.InjOn (fun x : Plain I c => x.val i) (parents c y) :=
  fun _ hx _ hz t => recover ((parent_at h hx).symm.trans (parent_at h hz)) t

lemma cost_bound (p : ∀ j, 0 ≤ w j) (t : ∑ j, w j = 1) (q : 0 < w c)
    (h : y i = c) :
    (∑ x ∈ parents c y, mass w x.val) ≤ mass w y * ((1-w c) / w c) := by
  apply le_of_mul_le_mul_right _ q
  rw [mul_assoc,div_mul_cancel₀ _ q.ne',Finset.sum_mul]
  have e (x) (hx : x ∈ parents c y) : mass w x.val * w c = mass w y * w (x.val i) := by
    rw [mass_fresh w x i,parent_at h hx]
  rw [Finset.sum_congr rfl e,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg p _)
  let f : Plain I c → L := fun x => x.val i
  rw [← Finset.sum_image (f := w) (g := f) (parent_inj h)]
  have u : (parents c y).image f ⊆ Finset.univ.erase c := by
    intro j hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_erase.mpr ⟨x.property i,Finset.mem_univ _⟩
  have v := Finset.sum_erase_add _ w (Finset.mem_univ c)
  rw [t] at v
  rw [← eq_sub_iff_add_eq.mpr v]
  exact Finset.sum_le_sum_of_subset_of_nonneg u (fun _ _ _ => p _)

end EquivariantThinning.Tori.Late.Repair
