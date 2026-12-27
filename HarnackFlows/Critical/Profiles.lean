import HarnackFlows.Critical.Representation

/-!
# Scalar functions for a family of ellipsoids of revolution

Write `y` for the squared axial coordinate of a unit normal. The support
function is `s = √(a (1 + β y))`. The two principal radii are `r` with
multiplicity two and `r * ratio` in the meridian direction.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Critical

namespace Profile

open Real

def β (t : ℝ) : ℝ := exp (-(8/3)*t) / 2

def a (t : ℝ) : ℝ := exp (2*t - log (1 + β t) / 4)

def q (t y : ℝ) : ℝ := 1 + β t * y

def s (t y : ℝ) : ℝ := √(a t * q t y)

def r (t y : ℝ) : ℝ := a t / s t y

def ratio (t y : ℝ) : ℝ := (1 + β t) / q t y

def c (t y : ℝ) : ℝ := 1 + β t * (1-y) / (3*(1+β t))

def f (t y : ℝ) : ℝ := -(r t y * c t y)

variable {t y : ℝ}

theorem β_pos (t : ℝ) : 0 < β t := by unfold β; positivity

theorem a_pos (t : ℝ) : 0 < a t := exp_pos _

theorem q_pos (t : ℝ) (hy : 0 ≤ y) : 0 < q t y :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (β_pos t).le hy)

theorem s_pos (t : ℝ) (hy : 0 ≤ y) : 0 < s t y :=
  sqrt_pos.mpr (mul_pos (a_pos t) (q_pos t hy))

theorem r_pos (t : ℝ) (hy : 0 ≤ y) : 0 < r t y := div_pos (a_pos t) (s_pos t hy)

theorem c_one (t : ℝ) (hy : y ≤ 1) : 1 ≤ c t y := by
  have := β_pos t
  unfold c
  exact le_add_of_nonneg_right (by have := sub_nonneg.mpr hy; positivity)

theorem f_neg (t : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : f t y < 0 :=
  neg_neg_of_pos (mul_pos (r_pos t hy.1) (zero_lt_one.trans_le (c_one t hy.2)))

theorem s_sq (t : ℝ) (hy : 0 ≤ y) : s t y ^ 2 = a t * q t y :=
  sq_sqrt (mul_pos (a_pos t) (q_pos t hy)).le

theorem r_mul (t : ℝ) (hy : 0 ≤ y) : r t y * q t y = s t y := by
  rw [r, div_mul_eq_mul_div, ← s_sq t hy, pow_two, mul_div_cancel_right₀ _ (s_pos t hy).ne']

theorem ratio_bounds (ht : 0 ≤ t) (hy : y ∈ Icc (0:ℝ) 1) : ratio t y ∈ Icc (1:ℝ) (3/2) := by
  have h := q_pos t hy.1
  have hb := β_pos t
  have hb' : β t ≤ 1/2 := by
    unfold β
    gcongr
    exact exp_le_one_iff.mpr (by linarith)
  refine ⟨(le_div_iff₀ h).mpr ?_, (div_le_iff₀ h).mpr ?_⟩ <;> unfold q <;>
    nlinarith [hy.1,hy.2]

theorem speed_eq (ht : 0 ≤ t) (hy : y ∈ Icc (0:ℝ) 1) :
    f t y = -speed.dualΦ (r t y • ![ratio t y,1,1]) := by
  obtain ⟨hl,hu⟩ := ratio_bounds ht hy
  rw [dual_special hl hu (r_pos t hy.1),f]
  have hq := q_pos t hy.1
  have hd : 0 < 1 + β t := by have := β_pos t; positivity
  congr 2
  rw [ratio, c]
  field_simp
  unfold q
  ring

theorem β_smooth : ContDiff ℝ ∞ β := by unfold β; fun_prop

theorem a_smooth : ContDiff ℝ ∞ a := by
  have hp : ∀ t, 1 + β t ≠ 0 := fun t => by have := β_pos t; positivity
  have h : ContDiff ℝ ∞ (fun t => log (1 + β t)) := (contDiff_const.add β_smooth).log hp
  unfold a
  fun_prop

theorem β_deriv (t : ℝ) : HasDerivAt β (-(8/3)*β t) t := by
  have h := ((((hasDerivAt_id' t).const_mul (-(8/3))).exp).div_const 2)
  convert h using 1 <;> try rfl
  unfold β
  ring

theorem a_deriv (t : ℝ) : HasDerivAt a (2*a t*c t 0) t := by
  have hd : 0 < 1 + β t := by have := β_pos t; positivity
  have h := (((hasDerivAt_id' t).const_mul 2).sub
    ((((β_deriv t).const_add 1).log hd.ne').div_const 4)).exp
  convert h using 1 <;> try rfl
  simp only [Pi.sub_apply]
  unfold a c
  field_simp
  ring

theorem q_deriv (t y : ℝ) : HasDerivAt (fun u => q u y) (-(8/3)*β t*y) t :=
  ((β_deriv t).mul_const y).const_add 1

theorem s_deriv (t : ℝ) (hy : 0 ≤ y) : HasDerivAt (fun u => s u y) (r t y*c t y) t := by
  have hd : 0 < 1 + β t := by have := β_pos t; positivity
  have h := ((a_deriv t).mul (q_deriv t y)).sqrt (mul_pos (a_pos t) (q_pos t hy)).ne'
  convert h using 1 <;> try rfl
  change r t y * c t y = _ / (2 * s t y)
  have := s_pos t hy
  rw [r]
  unfold c
  field_simp
  unfold q
  ring

def rate (t y : ℝ) : ℝ := c t 0 + 4*β t*y / (3*q t y)

def loss (t : ℝ) : ℝ := 8*β t / (9*(1+β t)^2)

def u (t y : ℝ) : ℝ := rate t y - loss t * (1-y) / c t y

theorem r_deriv (t : ℝ) (hy : 0 ≤ y) : HasDerivAt (fun v => r v y) (r t y*rate t y) t := by
  have hs := s_pos t hy
  have hq := q_pos t hy
  have hd : 0 < 1 + β t := by have := β_pos t; positivity
  have h := (a_deriv t).div (s_deriv t hy) hs.ne'
  convert h using 1 <;> try rfl
  change r t y * rate t y = (_ * s t y - _ * _) / s t y ^ 2
  rw [← r_mul t hy]
  have hr : r t y * q t y * r t y = a t := by
    rw [r_mul t hy, r, mul_div_cancel₀ _ hs.ne']
  have hn := r_pos t hy
  rw [← hr]
  unfold rate c
  field_simp
  unfold q
  ring

theorem c_deriv (t y : ℝ) : HasDerivAt (fun v => c v y) (-(loss t * (1-y))) t := by
  have hd : 0 < 1 + β t := by have := β_pos t; positivity
  have h := (((β_deriv t).mul_const (1-y)).div
    (((β_deriv t).const_add 1).const_mul 3) (by positivity)).const_add 1
  convert h using 1 <;> try rfl
  unfold loss
  field_simp
  ring

theorem f_deriv (t : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun v => f v y) (f t y*u t y) t := by
  have hc := zero_lt_one.trans_le (c_one t hy.2)
  have h := ((r_deriv t hy.1).mul (c_deriv t y)).neg
  convert h using 1 <;> try rfl
  unfold f u
  field_simp
  ring

theorem u_min (t : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : u t 0 ≤ u t y := by
  have hq := q_pos t hy.1
  have hb := β_pos t
  have hc := zero_lt_one.trans_le (c_one t hy.2)
  have hc' := zero_lt_one.trans_le (c_one t (show (0:ℝ) ≤ 1 by norm_num))
  have hl : 0 ≤ loss t := by unfold loss; positivity
  have h₀ : (1-y)*c t 0 ≤ c t y := by
    simp only [c, div_eq_mul_inv]
    linarith [hy.1]
  apply sub_le_sub
  · have := hy.1
    simp only [rate, mul_zero, zero_div, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  · rw [div_le_div_iff₀ hc hc', sub_zero, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left h₀ hl

def t₁ : ℝ := 3/8 * log (10/9)

def t₂ : ℝ := 3/8 * log (5/4)

theorem t₁_pos : 0 < t₁ := mul_pos (by norm_num) (log_pos (by norm_num))

theorem t₁_lt : t₁ < t₂ :=
  mul_lt_mul_of_pos_left (log_lt_log (by norm_num) (by norm_num)) (by norm_num)

theorem t₂_pos : 0 < t₂ := t₁_pos.trans t₁_lt

theorem u_t₁ : u t₁ 0 = 27/29 := by
  have he : β t₁ = 9/20 := by
    rw [β,t₁, ← mul_assoc, show -(8/3:ℝ)*(3/8) = -1 by norm_num, neg_one_mul,
      exp_neg, exp_log (by norm_num)]
    norm_num
  norm_num [u, rate, loss, c, he]

theorem u_t₂ : u t₂ 0 = 449/483 := by
  have he : β t₂ = 2/5 := by
    rw [β,t₂, ← mul_assoc, show -(8/3:ℝ)*(3/8) = -1 by norm_num, neg_one_mul,
      exp_neg, exp_log (by norm_num)]
    norm_num
  norm_num [u, rate, loss, c, he]

theorem u_drop : u t₂ 0 < u t₁ 0 := by rw [u_t₁,u_t₂]; norm_num

end Profile

end HarnackFlows.Critical
