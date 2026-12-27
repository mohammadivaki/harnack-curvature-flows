import HarnackFlows.Harnack.MainTheorems

/-!
# Round solutions for Remark 1.8 and Theorem 5.4

We use the unit sphere in the Euclidean product `ℝ × ℝⁿ⁺¹`. For a latitude
`X(t,y) = (a(t), b(t)y)` the outward normal is `ν(t,y) = (-b(t), a(t)y)`.
The spatial derivative of the normal determines the shape operator on the
label sphere. Its trace gives the speed `c H`.

For each constant weight `0 < c < 1` we choose the latitude so that at a
positive time before extinction the left side of (5.7) is strictly negative.
This computation uses extrinsic derivatives throughout.
-/

open Set Real InnerProductSpace
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace HarnackFlows.Round

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Label (n : ℕ) := Metric.sphere (0 : E n) 1

variable {n : ℕ} {c : ℝ}

/-- Euclidean pairing on the product containing the ambient sphere. -/
def dot (u v : ℝ × E n) : ℝ := u.1 * v.1 + ⟪u.2, v.2⟫

/-- The tangent space to the unit label sphere at `y`. -/
abbrev plane (y : Label n) : Submodule ℝ (E n) := (ℝ ∙ (y : E n))ᗮ

theorem labels (hn : 1 ≤ n) : IsCompact (Label n) ∧ IsConnected (Label n) := by
  have hd : 1 < Module.finrank ℝ (E n) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    omega
  exact ⟨isCompact_sphere _ _,
    isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank hd) _ zero_le_one⟩

theorem label_norm (y : Label n) : ‖(y : E n)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using y.property

theorem plane_dim (y : Label n) : Module.finrank ℝ (plane y) = n := by
  have hy : (y : E n) ≠ 0 := by
    intro he
    simpa [he] using label_norm y
  have hd := (ℝ ∙ (y : E n)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hy, finrank_euclideanSpace, Fintype.card_fin] at hd
  unfold plane
  omega

/-- The time `τ` and the height `a₀ = cos r(τ)` prescribe the whole family. -/
structure Flow (n : ℕ) (c : ℝ) where
  τ : ℝ
  a₀ : ℝ

namespace Flow

variable (R : Flow n c)

def a (t : ℝ) : ℝ := R.a₀ * exp (c * n * (t - R.τ))
def b (t : ℝ) : ℝ := √(1 - R.a t ^ 2)
def Regular (t : ℝ) : Prop := 0 < R.a t ∧ R.a t < 1

def X (t : ℝ) (y : E n) : ℝ × E n := (R.a t, R.b t • y)
def ν (t : ℝ) (y : E n) : ℝ × E n := (-R.b t, R.a t • y)

def κ (t : ℝ) : ℝ := R.a t / R.b t
def W (t : ℝ) (y : Label n) : plane y →ₗ[ℝ] plane y := R.κ t • LinearMap.id
def H (t : ℝ) : ℝ := n * R.κ t
def f (t : ℝ) : ℝ := c * R.H t

theorem a_ref : R.a R.τ = R.a₀ := by simp [a]

theorem radicand_pos {t : ℝ} (ht : R.Regular t) : 0 < 1 - R.a t ^ 2 := by
  nlinarith [ht.1, ht.2]

theorem b_pos {t : ℝ} (ht : R.Regular t) : 0 < R.b t :=
  Real.sqrt_pos.mpr (R.radicand_pos ht)

theorem κ_pos {t : ℝ} (ht : R.Regular t) : 0 < R.κ t := div_pos ht.1 (R.b_pos ht)

theorem f_pos (hn : 1 ≤ n) (hc : 0 < c) {t : ℝ} (ht : R.Regular t) : 0 < R.f t :=
  mul_pos hc (mul_pos (Nat.cast_pos.mpr hn) (R.κ_pos ht))

theorem ab_unit {t : ℝ} (ht : R.Regular t) : R.a t ^ 2 + R.b t ^ 2 = 1 := by
  unfold b
  rw [Real.sq_sqrt (R.radicand_pos ht).le]
  ring

/-- Position and normal are orthonormal in the Euclidean product. -/
theorem orthonormal {t : ℝ} (ht : R.Regular t) (y : Label n) :
    dot (R.X t y) (R.X t y) = 1 ∧ dot (R.ν t y) (R.ν t y) = 1 ∧
      dot (R.X t y) (R.ν t y) = 0 := by
  simp only [dot, X, ν, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, label_norm]
  exact ⟨by linarith [R.ab_unit ht], by linarith [R.ab_unit ht], by ring⟩

theorem smooth {t : ℝ} (ht : R.Regular t) (y : E n) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E n => R.X z.1 z.2) (t, y) ∧
    ContDiffAt ℝ ∞ (fun z : ℝ × E n => R.ν z.1 z.2) (t, y) := by
  have ha : ContDiffAt ℝ ∞ (fun z : ℝ × E n => R.a z.1) (t,y) := by
    unfold a
    fun_prop
  have hb : ContDiffAt ℝ ∞ (fun z : ℝ × E n => R.b z.1) (t,y) :=
    (contDiffAt_const.sub (ha.pow 2)).sqrt (R.radicand_pos ht).ne'
  exact ⟨ha.prodMk (hb.smul contDiffAt_snd), hb.neg.prodMk (ha.smul contDiffAt_snd)⟩

theorem embedding {t : ℝ} (ht : R.Regular t) :
    Topology.IsClosedEmbedding (fun y : Label n => R.X t y) := by
  have h : Continuous (fun y : Label n => R.X t y) := by
    unfold X
    fun_prop
  apply h.isClosedEmbedding
  intro y z he
  apply Subtype.ext
  exact smul_right_injective (E n) (R.b_pos ht).ne' (congrArg Prod.snd he)

theorem dX (t : ℝ) (y v : E n) :
    fderiv ℝ (R.X t) y v = (0, R.b t • v) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) (R.a t) y).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (R.b t))
  unfold X
  simp only [Pi.smul_apply, id_eq] at h
  rw [h.fderiv]
  rfl

theorem dν (t : ℝ) (y v : E n) :
    fderiv ℝ (R.ν t) y v = (0, R.a t • v) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) (-R.b t) y).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (R.a t))
  unfold ν
  simp only [Pi.smul_apply, id_eq] at h
  rw [h.fderiv]
  rfl

/-- The spatial differential lies in the tangent space of the ambient
sphere and is perpendicular to the normal. -/
theorem tangent (t : ℝ) (y : Label n) (v : plane y) :
    dot (R.X t y) (fderiv ℝ (R.X t) y v) = 0 ∧
      dot (R.ν t y) (fderiv ℝ (R.X t) y v) = 0 := by
  have hv : ⟪(y : E n), (v : E n)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  rw [R.dX]
  simp [dot, X, ν, real_inner_smul_left, real_inner_smul_right, hv]

theorem immersion {t : ℝ} (ht : R.Regular t) (y : E n) :
    Function.Injective (fderiv ℝ (R.X t) y) := by
  intro v w h
  rw [R.dX, R.dX] at h
  exact smul_right_injective (E n) (R.b_pos ht).ne' (congrArg Prod.snd h)

/-- The spatial derivative of `ν` is already tangent. Thus the shape
operator of the latitude is multiplication by `a / b`. -/
theorem weingarten {t : ℝ} (ht : R.Regular t) (y : Label n) (v : plane y) :
    fderiv ℝ (R.ν t) y v = fderiv ℝ (R.X t) y (R.W t y v) := by
  rw [R.dν, R.dX]
  change ((0 : ℝ), R.a t • (v : E n)) = (0, R.b t • ((R.a t / R.b t) • (v : E n)))
  rw [smul_smul, mul_div_cancel₀ _ (R.b_pos ht).ne']

theorem strict_convexity {t : ℝ} (ht : R.Regular t) (y : Label n) (v : plane y)
    (hv : v ≠ 0) : 0 < dot (fderiv ℝ (R.ν t) y v) (fderiv ℝ (R.X t) y v) := by
  have hv' : (v : E n) ≠ 0 := fun h => hv (Subtype.ext h)
  rw [R.dν, R.dX]
  simp only [dot, zero_mul, zero_add, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact mul_pos (R.b_pos ht) (mul_pos ht.1 (sq_pos_of_pos (norm_pos_iff.mpr hv')))

theorem trace_W (t : ℝ) (y : Label n) : LinearMap.trace ℝ (plane y) (R.W t y) = R.H t := by
  rw [W, map_smul, LinearMap.trace_id, plane_dim, smul_eq_mul, H, mul_comm]

theorem da (t : ℝ) : HasDerivAt R.a (c * n * R.a t) t := by
  have h := ((((hasDerivAt_id' t).sub_const R.τ).const_mul (c * n)).exp).const_mul R.a₀
  unfold a
  convert h using 1
  ring

theorem db {t : ℝ} (ht : R.Regular t) :
    HasDerivAt R.b (-c * n * R.a t ^ 2 / R.b t) t := by
  have h := (((R.da t).pow 2).const_sub 1).sqrt (R.radicand_pos ht).ne'
  unfold b
  convert h using 1
  simp only [Pi.pow_apply]
  ring

/-- The velocity is purely normal, with speed `c H`. -/
theorem velocity {t : ℝ} (ht : R.Regular t) (y : E n) :
    HasDerivAt (fun s => R.X s y) ((-R.f t) • R.ν t y) t := by
  have h := (R.da t).prodMk ((R.db ht).smul_const y)
  convert h using 1
  · rfl
  apply Prod.ext
  · change -R.f t * -R.b t = c * n * R.a t
    unfold f H κ
    field_simp [(R.b_pos ht).ne']
  · change -R.f t • (R.a t • y) = (-c * n * R.a t ^ 2 / R.b t) • y
    rw [smul_smul]
    congr 1
    unfold f H κ
    ring

/-- The ambient Euclidean derivative of the normal is radial, so the
normal is parallel for the connection of the unit sphere. -/
theorem normal_velocity {t : ℝ} (ht : R.Regular t) (y : E n) :
    HasDerivAt (fun s => R.ν s y) (R.f t • R.X t y) t := by
  have h := (R.db ht).neg.prodMk ((R.da t).smul_const y)
  convert h using 1
  · rfl
  apply Prod.ext
  · change R.f t * R.a t = -(-c * n * R.a t ^ 2 / R.b t)
    unfold f H κ
    ring
  · change R.f t • (R.b t • y) = (c * n * R.a t) • y
    rw [smul_smul]
    congr 1
    unfold f H κ
    field_simp [(R.b_pos ht).ne']

/-- The extrinsic equations of a smooth strictly convex latitude moving by
`c H` at time `t`, with the normal parallel in the unit sphere. -/
structure IsSolutionAt (t : ℝ) : Prop where
  regular : R.Regular t
  speed_pos : 0 < R.f t
  smooth : ∀ y : E n,
    ContDiffAt ℝ ∞ (fun z : ℝ × E n => R.X z.1 z.2) (t, y) ∧
    ContDiffAt ℝ ∞ (fun z : ℝ × E n => R.ν z.1 z.2) (t, y)
  embedding : Topology.IsClosedEmbedding (fun y : Label n => R.X t y)
  immersion : ∀ y : Label n, Function.Injective (fderiv ℝ (R.X t) (y : E n))
  unit : ∀ y : Label n, dot (R.X t y) (R.X t y) = 1 ∧ dot (R.ν t y) (R.ν t y) = 1 ∧
    dot (R.X t y) (R.ν t y) = 0
  tangent : ∀ (y : Label n) (v : plane y), dot (R.X t y) (fderiv ℝ (R.X t) y v) = 0 ∧
    dot (R.ν t y) (fderiv ℝ (R.X t) y v) = 0
  weingarten : ∀ (y : Label n) (v : plane y),
    fderiv ℝ (R.ν t) y v = fderiv ℝ (R.X t) y (R.W t y v)
  convex : ∀ (y : Label n) (v : plane y), v ≠ 0 →
    0 < dot (fderiv ℝ (R.ν t) y v) (fderiv ℝ (R.X t) y v)
  speed : ∀ y : Label n, R.f t = c * LinearMap.trace ℝ (plane y) (R.W t y)
  velocity : ∀ y : Label n, HasDerivAt (fun s => R.X s y) ((-R.f t) • R.ν t y) t
  normal_velocity : ∀ y : Label n, HasDerivAt (fun s => R.ν s y) (R.f t • R.X t y) t

theorem solution (hn : 1 ≤ n) (hc : 0 < c) {t : ℝ} (ht : R.Regular t) :
    R.IsSolutionAt t where
  regular := ht
  speed_pos := R.f_pos hn hc ht
  smooth := R.smooth ht
  embedding := R.embedding ht
  immersion := fun y => R.immersion ht y
  unit := R.orthonormal ht
  tangent := R.tangent t
  weingarten := R.weingarten ht
  convex := R.strict_convexity ht
  speed := fun y => by rw [R.trace_W]; rfl
  velocity := fun y => R.velocity ht y
  normal_velocity := fun y => R.normal_velocity ht y

theorem dκ {t : ℝ} (ht : R.Regular t) :
    HasDerivAt R.κ (c * n * R.κ t * (1 + R.κ t ^ 2)) t := by
  have h := (R.da t).div (R.db ht) (R.b_pos ht).ne'
  unfold κ
  convert h using 1
  field_simp [(R.b_pos ht).ne']
  ring

/-- Logarithmic speed derivative in (5.7). -/
theorem log_deriv (hn : 1 ≤ n) (hc : 0 < c) {t : ℝ} (ht : R.Regular t) :
    deriv R.f t / R.f t = c * ((n : ℝ) + R.H t ^ 2 / n) := by
  have h : HasDerivAt R.f (c * (n * (c * n * R.κ t * (1 + R.κ t ^ 2)))) t :=
    ((R.dκ ht).const_mul (n : ℝ)).const_mul c
  rw [h.deriv, div_eq_iff (R.f_pos hn hc ht).ne']
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold f H
  field_simp

/-- The corrected bonus gives a strictly positive left side for the
entire round solution. -/
theorem scaled_bonus (hn : 1 ≤ n) (hc : 0 < c) {t : ℝ} (ht : R.Regular t) (ht₀ : 0 < t) :
    0 < t * (deriv R.f t / R.f t - c * n) + 1 / 2 := by
  rw [R.log_deriv hn hc ht, mul_add, add_sub_cancel_left]
  positivity

end Flow

/-- The height that realizes a prescribed mean curvature `h` at time `τ`. -/
def prescribed (n : ℕ) (c h τ : ℝ) : Flow n c :=
  ⟨τ, h / √((n : ℝ) ^ 2 + h ^ 2)⟩

theorem prescribed_regular (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) (τ : ℝ) :
    (prescribed n c h τ).Regular τ := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : h < √((n : ℝ) ^ 2 + h ^ 2) := by
    rw [Real.lt_sqrt hh.le]
    nlinarith
  have ha := (prescribed n c h τ).a_ref
  change (prescribed n c h τ).a τ = h / √((n : ℝ) ^ 2 + h ^ 2) at ha
  unfold Flow.Regular
  rw [ha]
  exact ⟨div_pos hh (hh.trans hlt), (div_lt_one (hh.trans hlt)).2 hlt⟩

theorem prescribed_H (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) (τ : ℝ) :
    (prescribed n c h τ).H τ = h := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let D := √((n : ℝ) ^ 2 + h ^ 2)
  have hD : 0 < D := by unfold D; positivity
  have hDsq : D ^ 2 = (n : ℝ) ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have ha := (prescribed n c h τ).a_ref
  change (prescribed n c h τ).a τ = h / D at ha
  have hb : (prescribed n c h τ).b τ = n / D := by
    have he : 1 - (h / D) ^ 2 = ((n : ℝ) / D) ^ 2 := by
      field_simp
      linarith
    rw [Flow.b, ha, he, Real.sqrt_sq (by positivity)]
  rw [Flow.H, Flow.κ, ha, hb]
  field_simp

namespace Flow

variable (R : Flow n c)

/-- The regular latitudes extend back through `t = 0` and collapse at `T`. -/
theorem lifetime (hn : 1 ≤ n) (hc : 0 < c) (hτ : R.Regular R.τ) :
    ∃ T : ℝ, R.τ < T ∧ R.a T = 1 ∧ ∀ s < T, R.Regular s := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrate : 0 < c * (n : ℝ) := mul_pos hc hn'
  have ha₀ : 0 < R.a₀ := R.a_ref ▸ hτ.1
  have ha₁ : R.a₀ < 1 := R.a_ref ▸ hτ.2
  let T := R.τ + (-Real.log R.a₀) / (c * n)
  have hτT : R.τ < T := lt_add_of_pos_right _ (div_pos (neg_pos.mpr (Real.log_neg ha₀ ha₁)) hrate)
  have hT : R.a T = 1 := by
    unfold a T
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hrate.ne', Real.exp_neg, Real.exp_log ha₀,
      mul_inv_cancel₀ ha₀.ne']
  refine ⟨T, hτT, hT, fun s hs => ⟨mul_pos ha₀ (Real.exp_pos _), ?_⟩⟩
  apply lt_of_lt_of_eq _ hT
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hs R.τ) hrate)) ha₀

end Flow

/-- A smooth, strictly convex round solution of `∂ₜX = -c H ν` on a time
interval containing `0` violates (5.7) at the interior time `τ > 0` when the
unscaled bonus `n` is used. Here `n = R̄ / (n+1)` on the unit sphere. -/
theorem remark_1_8_round_counterexample (hn : 1 ≤ n) (hc : 0 < c) (hc' : c < 1) :
    ∃ (R : Flow n c) (T : ℝ), R.τ ∈ Ioo 0 T ∧ R.a T = 1 ∧
      (∀ s < T, R.IsSolutionAt s) ∧
      R.τ * (deriv R.f R.τ / R.f R.τ - n) + 1 / 2 < 0 ∧
      0 < R.τ * (deriv R.f R.τ / R.f R.τ - c * n) + 1 / 2 := by
  obtain ⟨h, τ, hh, hτ, hfail⟩ := remark_1_8_constant_weight_counterexample hn hc hc'
  let R := prescribed n c h τ
  have hr : R.Regular R.τ := prescribed_regular hn hh τ
  have hm : R.H R.τ = h := prescribed_H hn hh τ
  obtain ⟨T, hT, he, hreg⟩ := R.lifetime hn hc hr
  refine ⟨R, T, ⟨hτ, hT⟩, he, ?_, ?_, R.scaled_bonus hn hc hr hτ⟩
  · exact fun s hs => R.solution hn hc (hreg s hs)
  · rw [R.log_deriv hn hc hr, hm]
    exact hfail

/-- Equivalently, the speed inequality fails. There is no spatial gradient
correction because the speed is constant on each latitude. -/
theorem remark_1_8_round_speed_counterexample (hn : 1 ≤ n) (hc : 0 < c) (hc' : c < 1) :
    ∃ (R : Flow n c) (T : ℝ), R.τ ∈ Ioo 0 T ∧ (∀ s < T, R.IsSolutionAt s) ∧
      deriv R.f R.τ - n * R.f R.τ + R.f R.τ / (2 * R.τ) < 0 := by
  obtain ⟨R, T, hτ, _, hs, hfail, _⟩ := remark_1_8_round_counterexample hn hc hc'
  have hf := (hs R.τ hτ.2).speed_pos
  refine ⟨R, T, hτ, hs, ?_⟩
  have h := mul_neg_of_neg_of_pos hfail (div_pos hf hτ.1)
  apply lt_of_eq_of_lt _ h
  field_simp [hf.ne', hτ.1.ne']

end HarnackFlows.Round
