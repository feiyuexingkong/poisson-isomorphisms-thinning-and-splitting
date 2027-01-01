module

public import LowRates

@[expose] public section

/-! # Algebra of the three-point rule -/
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum

variable {a b t : ℝ}

def weightRed (a b v : ℝ) := h10 a b*(1-v)+(1-h01 a b)*v
def weightBlue (a b v : ℝ) := 1 - weightRed a b v

def mono (u v w : ℝ) := u*v*w+(1-u)*(1-v)*(1-w)
def unlike (u v : ℝ) := (1-u)*v + (1-v)*u
def act (a b u v w : ℝ) :=
  u*(1-v)*weightRed a b w + (1-u)*v*weightBlue a b w

def raw (a b u v w h : ℝ) :=
  stake a b*mono u v w + (3*stake a b - 2*price a b*h)*act a b u v w

def clean (a b u v w : ℝ) :=
  stake a b*mono u v w + pool a b*act a b u v w

def hiddenFactor (a b u w : ℝ) :=
  -2*price a b * (u*weightRed a b w + (1-u)*weightBlue a b w)

lemma choice_weights (s : Band a b t) {z : ℝ} (v : z = 0 ∨ z = 1) :
    0 ≤ weightRed a b z ∧ 0 ≤ weightBlue a b z := by
  rw [weightBlue,weightRed]
  rcases v with rfl|rfl <;> constructor <;> linarith [s.range10,s.range01]

lemma raw_nonneg (s : Band a b t) {u v w h : ℝ}
    (r : u = 0 ∨ u = 1) (q : v = 0 ∨ v = 1) (l : w = 0 ∨ w = 1)
    (m : h ≤ 1) : 0 ≤ raw a b u v w h := by
  have e : 0 ≤ 3*stake a b - 2*price a b*h := by
    linarith [mul_le_mul_of_nonneg_left m s.price_lo,s.price_stake]
  have p : 0 ≤ stake a b := by linarith [s.stake_min]
  obtain ⟨r0,r1⟩ : 0 ≤ u ∧ 0 ≤ 1-u := by rcases r with h|h <;> rw [h] <;> norm_num
  obtain ⟨q0,q1⟩ : 0 ≤ v ∧ 0 ≤ 1-v := by rcases q with h|h <;> rw [h] <;> norm_num
  obtain ⟨l0,l1⟩ : 0 ≤ w ∧ 0 ≤ 1-w := by rcases l with h|h <;> rw [h] <;> norm_num
  obtain ⟨z,y⟩ := choice_weights s l
  unfold raw mono act
  positivity

lemma opposite (a b u v w h : ℝ) (m : h = 0 ∨ unlike u v = 1) :
    raw a b u v w h + raw a b v u w h + 2*price a b*h =
      2*stake a b*mono u v w + 3*stake a b*unlike u v := by
  have q : h * unlike u v = h := by rcases m with rfl|m <;> simp [*]
  unfold raw mono act weightBlue unlike at *
  linear_combination -2*price a b*q

lemma rotations (a b u v w : ℝ) :
    (2*stake a b*mono u v w + 3*stake a b*unlike u v) +
    (2*stake a b*mono v w u + 3*stake a b*unlike v w) +
    (2*stake a b*mono w u v + 3*stake a b*unlike w u) = 6*stake a b := by
  unfold mono unlike
  ring

lemma remove_right (a b u v w h : ℝ)
    (r : u = 0 ∨ u = 1) (q : v = 0 ∨ v = 1) (m : h = 0 ∨ unlike u v = 1) :
    raw a b u v w h = clean a b u v w +
      (h - rho a b * unlike u v) * hiddenFactor a b u w := by
  unfold raw clean pool act hiddenFactor unlike at *
  rcases r with rfl|rfl <;> rcases q with rfl|rfl <;> norm_num at m <;>
    first | ring1 | rw [m]; ring

lemma remove_left (a b u v w h : ℝ)
    (r : u = 0 ∨ u = 1) (q : v = 0 ∨ v = 1) (m : h = 0 ∨ unlike u v = 1) :
    raw a b u v w h = clean a b u v w +
      (h - rho a b * unlike u v) * hiddenFactor a b (1-v) w := by
  unfold raw clean pool act hiddenFactor unlike at *
  rcases r with rfl|rfl <;> rcases q with rfl|rfl <;> norm_num at m <;>
    first | ring1 | rw [m]; ring

lemma average_first (a b u v w : ℝ) :
    clean a b u v w = clean a b (x a b) v w +
      (u-x a b)*(clean a b 1 v w - clean a b 0 v w) := by
  unfold clean mono act
  ring

lemma average_second (a b u v w : ℝ) :
    clean a b u v w = clean a b u (x a b) w +
      (v-x a b)*(clean a b u 1 w - clean a b u 0 w) := by
  unfold clean mono act
  ring

lemma average_third (a b u v w : ℝ) :
    clean a b u v w = clean a b u v (x a b) +
      (w-x a b)*(clean a b u v 1 - clean a b u v 0) := by
  unfold clean mono act weightBlue weightRed
  ring

set_option maxHeartbeats 900000 in
lemma project_one (s : Band a b t) (u : ℝ) :
    clean a b u (x a b) (x a b) =
      stake a b - gain a b - gain a b*diff a b*(u-x a b) := by
  have px := s.px
  have py : 0 < 1 - x a b := s.py
  have pk := s.pool_pos
  unfold clean mono act weightBlue weightRed h10 h01 diff
  rw [← s.gain_eq,← s.frac_eq,y]
  field_simp
  unfold pool
  ring

set_option maxHeartbeats 900000 in
lemma project_two (s : Band a b t) (v w : ℝ) :
    clean a b (x a b) v w + clean a b (x a b) w v = 2*(stake a b-gain a b) := by
  have px := s.px
  have py : 0 < 1 - x a b := s.py
  have pk := s.pool_pos
  unfold clean mono act weightBlue weightRed h10 h01
  rw [← s.gain_eq,← s.frac_eq,y]
  field_simp
  unfold pool
  ring

end Minimum
end FinitePoissonSplitting
