module

public import TorusFamily

@[expose] public section

/-!
# Rigid ordered pairs force an atom for every invariant statistic
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

theorem rigid_atom {i j} (e : F.edge i j) {A : Type*} (z : S × S → A)
    (h : ∀ g ∈ F.G, ∀ x y, z (g x,g y) = z (x,y)) :
    ∃ t, F.w i * F.w j ≤ (F.law.prod F.law).real {p | z p = t} := by
  obtain ⟨x,hx⟩ := F.label_exists i
  obtain ⟨y,hy⟩ := F.label_exists j
  refine ⟨z (x,y),?_⟩
  rw [← F.fibre_mass i,← F.fibre_mass j,measureReal_def,measureReal_def,
    ← ENNReal.toReal_mul,← Measure.prod_prod,measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  rintro ⟨u,v⟩ ⟨a,b⟩
  obtain ⟨g,m,l,r⟩ := F.orbit x y u v (by rw [hx,hy]; exact e)
    ((show F.label u = i from a).trans hx.symm) ((show F.label v = j from b).trans hy.symm)
  exact (show z (u,v) = z (x,y) by rw [← l,← r,h g m])

end Family
end Tori
end EquivariantThinning
