import HarnackFlows.Geometry.Round

/-!
# An ancient solution in de Sitter space for Remark 5.8

The slices `X(t,y) = (exp(nt), √(1+exp(2nt)) y)` of the unit de Sitter
quadric are compact, spacelike and strictly convex. They move with velocity
`H ν` for all real times. Their principal curvatures lie in `(0,1)`.
At any fixed observation time the spherical bonus fails once the initial
time is sufficiently far in the past.
-/

open Set Real InnerProductSpace
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace HarnackFlows.DeSitter

open HarnackFlows.Round (E Label plane label_norm plane_dim labels)

/-- Minkowski pairing with the negative sign on the first coordinate. -/
def dot {n : ℕ} (u v : ℝ × E n) : ℝ := -(u.1 * v.1) + ⟪u.2, v.2⟫

variable (n : ℕ)

def a (t : ℝ) : ℝ := exp (n * t)
def b (t : ℝ) : ℝ := √(1 + a n t ^ 2)
def X (t : ℝ) (y : E n) : ℝ × E n := (a n t, b n t • y)
def ν (t : ℝ) (y : E n) : ℝ × E n := (b n t, a n t • y)
def κ (t : ℝ) : ℝ := a n t / b n t
def W (t : ℝ) (y : Label n) : plane y →ₗ[ℝ] plane y := κ n t • LinearMap.id
def H (t : ℝ) : ℝ := n * κ n t

theorem a_pos (t : ℝ) : 0 < a n t := exp_pos _

theorem b_pos (t : ℝ) : 0 < b n t := Real.sqrt_pos.mpr (by positivity)

theorem κ_bounds (t : ℝ) : 0 < κ n t ∧ κ n t < 1 := by
  refine ⟨div_pos (a_pos n t) (b_pos n t), (div_lt_one (b_pos n t)).2 ?_⟩
  rw [b, Real.lt_sqrt (a_pos n t).le]
  linarith

theorem H_pos (hn : 1 ≤ n) (t : ℝ) : 0 < H n t :=
  mul_pos (Nat.cast_pos.mpr hn) (κ_bounds n t).1

theorem ab_unit (t : ℝ) : b n t ^ 2 - a n t ^ 2 = 1 := by
  rw [b, Real.sq_sqrt (by positivity)]
  ring

/-- Position has squared length one. The unit normal is timelike and
orthogonal to the position vector. -/
theorem orthonormal (t : ℝ) (y : Label n) :
    dot (X n t y) (X n t y) = 1 ∧ dot (ν n t y) (ν n t y) = -1 ∧
      dot (X n t y) (ν n t y) = 0 := by
  simp only [dot, X, ν, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, label_norm]
  exact ⟨by linarith [ab_unit n t], by linarith [ab_unit n t], by ring⟩

theorem smooth (t : ℝ) (y : E n) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E n => X n z.1 z.2) (t, y) ∧
    ContDiffAt ℝ ∞ (fun z : ℝ × E n => ν n z.1 z.2) (t, y) := by
  have ha : ContDiffAt ℝ ∞ (fun z : ℝ × E n => a n z.1) (t,y) := by
    unfold a
    fun_prop
  have hb : ContDiffAt ℝ ∞ (fun z : ℝ × E n => b n z.1) (t,y) :=
    (contDiffAt_const.add (ha.pow 2)).sqrt (show 0 < 1 + a n t ^ 2 by positivity).ne'
  exact ⟨ha.prodMk (hb.smul contDiffAt_snd), hb.prodMk (ha.smul contDiffAt_snd)⟩

theorem embedding (t : ℝ) :
    Topology.IsClosedEmbedding (fun y : Label n => X n t y) := by
  have h : Continuous (fun y : Label n => X n t y) := by
    unfold X
    fun_prop
  apply h.isClosedEmbedding
  intro y z he
  apply Subtype.ext
  exact smul_right_injective (E n) (b_pos n t).ne' (congrArg Prod.snd he)

theorem dX (t : ℝ) (y v : E n) :
    fderiv ℝ (X n t) y v = (0, b n t • v) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) (a n t) y).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (b n t))
  unfold X
  simp only [Pi.smul_apply, id_eq] at h
  rw [h.fderiv]
  rfl

theorem dν (t : ℝ) (y v : E n) :
    fderiv ℝ (ν n t) y v = (0, a n t • v) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) (b n t) y).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (a n t))
  unfold ν
  simp only [Pi.smul_apply, id_eq] at h
  rw [h.fderiv]
  rfl

/-- The spatial differential lies in the tangent space of the ambient
quadric and is perpendicular to the normal. -/
theorem tangent (t : ℝ) (y : Label n) (v : plane y) :
    dot (X n t y) (fderiv ℝ (X n t) y v) = 0 ∧
      dot (ν n t y) (fderiv ℝ (X n t) y v) = 0 := by
  have hv : ⟪(y : E n), (v : E n)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  rw [dX n]
  simp [dot, X, ν, real_inner_smul_left, real_inner_smul_right, hv]

theorem immersion (t : ℝ) (y : E n) :
    Function.Injective (fderiv ℝ (X n t) y) := by
  intro v w h
  rw [dX n, dX n] at h
  exact smul_right_injective (E n) (b_pos n t).ne' (congrArg Prod.snd h)

/-- The spatial derivative of `ν` is already tangent. Thus the shape
operator of the slice is multiplication by `a / b`. -/
theorem weingarten (t : ℝ) (y : Label n) (v : plane y) :
    fderiv ℝ (ν n t) y v = fderiv ℝ (X n t) y (W n t y v) := by
  rw [dν n, dX n]
  change ((0 : ℝ), a n t • (v : E n)) = (0, b n t • ((a n t / b n t) • (v : E n)))
  rw [smul_smul, mul_div_cancel₀ _ (b_pos n t).ne']

theorem strict_convexity (t : ℝ) (y : Label n) (v : plane y)
    (hv : v ≠ 0) : 0 < dot (fderiv ℝ (ν n t) y v) (fderiv ℝ (X n t) y v) := by
  have hv' : (v : E n) ≠ 0 := fun h => hv (Subtype.ext h)
  rw [dν n, dX n]
  simp only [dot, zero_mul, neg_zero, zero_add, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact mul_pos (b_pos n t) (mul_pos (a_pos n t) (sq_pos_of_pos (norm_pos_iff.mpr hv')))

theorem trace_W (t : ℝ) (y : Label n) : LinearMap.trace ℝ (plane y) (W n t y) = H n t := by
  rw [W, map_smul, LinearMap.trace_id, plane_dim, smul_eq_mul, H, mul_comm]

theorem spacelike (t : ℝ) (y : Label n) (v : plane y) (hv : v ≠ 0) :
    0 < dot (fderiv ℝ (X n t) y v) (fderiv ℝ (X n t) y v) := by
  have hv' : (v : E n) ≠ 0 := fun h => hv (Subtype.ext h)
  rw [dX]
  simp only [dot, zero_mul, neg_zero, zero_add, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero (b_pos n t).ne' hv'))

theorem da (t : ℝ) : HasDerivAt (a n) (n * a n t) t := by
  unfold a
  simpa only [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul (n : ℝ)).exp

theorem db (t : ℝ) : HasDerivAt (b n) (n * a n t ^ 2 / b n t) t := by
  have h := (((da n t).pow 2).const_add 1).sqrt (show 1 + a n t ^ 2 ≠ 0 by positivity)
  unfold b
  convert h using 1
  simp only [Pi.pow_apply]
  ring

/-- The velocity of the slice equals its mean curvature times the normal. -/
theorem velocity (t : ℝ) (y : E n) :
    HasDerivAt (fun s => X n s y) (H n t • ν n t y) t := by
  have h := (da n t).prodMk ((db n t).smul_const y)
  convert h using 1
  · rfl
  apply Prod.ext
  · change H n t * b n t = n * a n t
    unfold H κ
    field_simp [(b_pos n t).ne']
  · change H n t • (a n t • y) = (n * a n t ^ 2 / b n t) • y
    rw [smul_smul]
    congr 1
    unfold H κ
    ring

/-- The extrinsic derivative of the normal is radial. -/
theorem normal_velocity (t : ℝ) (y : E n) :
    HasDerivAt (fun s => ν n s y) (H n t • X n t y) t := by
  have h := (db n t).prodMk ((da n t).smul_const y)
  convert h using 1
  · rfl
  apply Prod.ext
  · change H n t * a n t = n * a n t ^ 2 / b n t
    unfold H κ
    ring
  · change H n t • (b n t • y) = (n * a n t) • y
    rw [smul_smul]
    congr 1
    unfold H κ
    field_simp [(b_pos n t).ne']

theorem dκ (t : ℝ) : HasDerivAt (κ n) (n * κ n t * (1 - κ n t ^ 2)) t := by
  have h := (da n t).div (db n t) (b_pos n t).ne'
  unfold κ
  convert h using 1
  field_simp [(b_pos n t).ne']

/-- Equation (5.8) for the slices. The spatial Laplacian vanishes and
the squared norm of the second fundamental form is `n κ²`. -/
theorem evolution (t : ℝ) :
    deriv (H n) t = n * H n t - n * κ n t ^ 2 * H n t := by
  have h := ((dκ n t).const_mul (n : ℝ)).deriv
  unfold H
  rw [h]
  ring

theorem trace_W_sq (t : ℝ) (y : Label n) :
    LinearMap.trace ℝ (plane y) ((W n t y).comp (W n t y)) = n * κ n t ^ 2 := by
  have he : (W n t y).comp (W n t y) = (κ n t ^ 2) • LinearMap.id := by
    ext v
    simp [W, pow_two, smul_smul]
  rw [he, map_smul, LinearMap.trace_id, plane_dim, smul_eq_mul, mul_comm]

/-- Extrinsic equations for a smooth, strictly convex spacelike solution of
mean curvature flow in the unit de Sitter quadric. -/
structure IsSolutionAt (t : ℝ) : Prop where
  bounds : 0 < κ n t ∧ κ n t < 1
  speed_pos : 0 < H n t
  smooth : ∀ y : E n,
    ContDiffAt ℝ ∞ (fun z : ℝ × E n => X n z.1 z.2) (t, y) ∧
    ContDiffAt ℝ ∞ (fun z : ℝ × E n => ν n z.1 z.2) (t, y)
  embedding : Topology.IsClosedEmbedding (fun y : Label n => X n t y)
  immersion : ∀ y : Label n, Function.Injective (fderiv ℝ (X n t) (y : E n))
  unit : ∀ y : Label n, dot (X n t y) (X n t y) = 1 ∧ dot (ν n t y) (ν n t y) = -1 ∧
    dot (X n t y) (ν n t y) = 0
  tangent : ∀ (y : Label n) (v : plane y), dot (X n t y) (fderiv ℝ (X n t) y v) = 0 ∧
    dot (ν n t y) (fderiv ℝ (X n t) y v) = 0
  spacelike : ∀ (y : Label n) (v : plane y), v ≠ 0 →
    0 < dot (fderiv ℝ (X n t) y v) (fderiv ℝ (X n t) y v)
  weingarten : ∀ (y : Label n) (v : plane y),
    fderiv ℝ (ν n t) y v = fderiv ℝ (X n t) y (W n t y v)
  convex : ∀ (y : Label n) (v : plane y), v ≠ 0 →
    0 < dot (fderiv ℝ (ν n t) y v) (fderiv ℝ (X n t) y v)
  speed : ∀ y : Label n, LinearMap.trace ℝ (plane y) (W n t y) = H n t
  velocity : ∀ y : Label n, HasDerivAt (fun s => X n s y) (H n t • ν n t y) t
  normal_velocity : ∀ y : Label n, HasDerivAt (fun s => ν n s y) (H n t • X n t y) t

theorem solution (hn : 1 ≤ n) (t : ℝ) : IsSolutionAt n t where
  bounds := κ_bounds n t
  speed_pos := H_pos n hn t
  smooth := smooth n t
  embedding := embedding n t
  immersion := fun y => immersion n t y
  unit := orthonormal n t
  tangent := tangent n t
  spacelike := spacelike n t
  weingarten := weingarten n t
  convex := strict_convexity n t
  speed := trace_W n t
  velocity := fun y => velocity n t y
  normal_velocity := fun y => normal_velocity n t y

/-- At time `t` the proposed spherical bonus fails whenever the elapsed time
exceeds `1 / (2 n κ(t)²)`. -/
theorem bonus_failure (hn : 1 ≤ n) (t s : ℝ)
    (hs : s < t - 1 / (2 * (n * κ n t ^ 2))) :
    deriv (H n) t - n * H n t + H n t / (2 * (t - s)) < 0 := by
  have hp : 0 < (n : ℝ) * κ n t ^ 2 :=
    mul_pos (Nat.cast_pos.mpr hn) (sq_pos_of_pos (κ_bounds n t).1)
  have he : 1 / (2 * (n * κ n t ^ 2)) < t - s := by linarith
  have ht : 0 < t - s := lt_trans (by positivity) he
  have hlt : 1 < (t - s) * (2 * (n * κ n t ^ 2)) :=
    (div_lt_iff₀ (by positivity)).mp he
  have hdiv : H n t / (2 * (t - s)) < n * κ n t ^ 2 * H n t := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right hlt (H_pos n hn t)]
  rw [evolution]
  linarith only [hdiv]

/-- Remark 5.8 on an explicit solution defined for all real times. The
speed is spatially constant on each compact slice. -/
theorem remark_5_8_ancient_example (hn : 1 ≤ n) :
    IsCompact (Label n) ∧ IsConnected (Label n) ∧
      (∀ t : ℝ, IsSolutionAt n t) ∧
      ∀ t : ℝ, ∃ S < t, ∀ s < S,
        deriv (H n) t - n * H n t + H n t / (2 * (t - s)) < 0 := by
  refine ⟨(labels hn).1, (labels hn).2, solution n hn, fun t => ?_⟩
  have hp : 0 < (n : ℝ) * κ n t ^ 2 :=
    mul_pos (Nat.cast_pos.mpr hn) (sq_pos_of_pos (κ_bounds n t).1)
  exact ⟨t - 1 / (2 * (n * κ n t ^ 2)), sub_lt_self _ (by positivity),
    bonus_failure n hn t⟩

end HarnackFlows.DeSitter
