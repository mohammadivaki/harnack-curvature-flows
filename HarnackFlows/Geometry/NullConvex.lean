import HarnackFlows.Geometry.Quadric

/-!
# Convexity of the inverse square root of the conformal factor

We lift a straight line in a projective chart of the null cone.
The inner product of the derivatives of the two null fields controls
the second derivative of the inverse square root of the scale.
-/

open Filter Function Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Null

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A lift of a line with a complementary null field $K$. -/
structure RayAt (b : FlatForm A) (A₀ B v : A) (L K : ℝ → A) (r : ℝ → ℝ) (t : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ r t
  regular : DifferentiableAt ℝ K t
  pos : 0 < r t
  formula : ∀ᶠ s in 𝓝 t, L s = r s • (A₀ + s • v + ((s^2/4) * b.B v v) • B)
  base_null : b.B A₀ A₀ = 0
  pole_null : b.B B B = 0
  base_pole : b.B A₀ B = -2
  base_dir : b.B A₀ v = 0
  pole_dir : b.B B v = 0
  pair : b.B (L t) (K t) = -2
  normal_null : b.B (K t) (K t) = 0
  normal : ∀ᶠ s in 𝓝 t, b.B (deriv L s) (K s) = 0
  definite : ∀ w, b.B w (L t) = 0 → b.B w (K t) = 0 → 0 ≤ b.B w w

namespace RayAt

variable {b : FlatForm A} {A₀ B v : A} {L K : ℝ → A} {r : ℝ → ℝ} {t : ℝ}
  (h : RayAt b A₀ B v L K r t)

private def Q (b : FlatForm A) (A₀ B v : A) (s : ℝ) :=
  A₀ + s • v + ((s^2/4) * b.B v v) • B

private def D (b : FlatForm A) (B v : A) (s : ℝ) :=
  v + ((s/2) * b.B v v) • B

private theorem dQ (b : FlatForm A) (A₀ B v : A) (s : ℝ) :
    HasDerivAt (Q b A₀ B v) (D b B v s) s := by
  have ha := ((hasDerivAt_id' s).smul_const v).const_add A₀
  have hb := ((((hasDerivAt_id' s).pow 2).div_const 4).mul_const (b.B v v)).smul_const B
  simpa [Q,D,show (2:ℝ) * s / 4 = s / 2 by ring] using! ha.add hb

private theorem dD (b : FlatForm A) (B v : A) (s : ℝ) :
    HasDerivAt (D b B v) ((b.B v v / 2) • B) s := by
  have hh := ((((hasDerivAt_id' s).div_const 2).mul_const (b.B v v)).smul_const B).const_add v
  simpa only [show (1:ℝ) / 2 * b.B v v = b.B v v / 2 by ring] using! hh

include h

private theorem velocity :
    deriv L =ᶠ[𝓝 t] fun s =>
      r s • D b B v s + deriv r s • Q b A₀ B v s := by
  have he : L =ᶠ[𝓝 t] r • Q b A₀ B v := h.formula
  have hc : ContDiffAt ℝ 1 r t := h.smooth.of_le (by simp)
  filter_upwards [he.deriv,hc.eventually (by simp)] with s hL hr
  rw [hL]
  exact ((hr.differentiableAt one_ne_zero).hasDerivAt.smul (dQ _ _ _ _ _)).deriv

private theorem acceleration :
    HasDerivAt (deriv L)
      (r t • ((b.B v v / 2) • B) + deriv r t • D b B v t +
        (deriv r t • D b B v t + deriv (deriv r) t • Q b A₀ B v t)) t := by
  have h₁ := (h.smooth.differentiableAt (by simp)).hasDerivAt
  have h₂ := ((h.smooth.derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
  exact ((h₁.smul (dD b B v t)).add (h₂.smul (dQ b A₀ B v t))).congr_of_eventuallyEq
    h.velocity

private theorem frame :
    b.B (Q b A₀ B v t) (Q b A₀ B v t) = 0 ∧
    b.B (D b B v t) (Q b A₀ B v t) = 0 ∧
    b.B (D b B v t) (D b B v t) = b.B v v ∧
    b.B (Q b A₀ B v t) B = -2 ∧ b.B (D b B v t) B = 0 := by
  simp only [Q,D,map_add,map_smul,FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,
    Pi.smul_apply,smul_eq_mul,h.base_null,h.pole_null,h.base_pole,h.base_dir,h.pole_dir,
    b.symm B A₀,b.symm v A₀,b.symm v B]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- The projective metric has conformal factor $r^2$. -/
theorem speed : b.B (deriv L t) (deriv L t) = r t ^ 2 * b.B v v := by
  obtain ⟨hq,hdq,hd,_⟩ := h.frame
  rw [h.velocity.self_of_nhds]
  simp only [map_add,map_smul,FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,
    Pi.smul_apply,smul_eq_mul,hq,hd,hdq,b.symm (Q b A₀ B v t) (D b B v t)]
  ring

private theorem pole :
    b.B (L t) (L t) = 0 ∧ b.B (L t) B = -2 * r t ∧
    b.B (deriv L t) (L t) = 0 ∧ b.B (deriv L t) B = -2 * deriv r t := by
  obtain ⟨hq,hdq,_,hqb,hdb⟩ := h.frame
  have he : L t = r t • Q b A₀ B v t := h.formula.self_of_nhds
  rw [he,h.velocity.self_of_nhds]
  simp only [map_add,map_smul,FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,
    Pi.smul_apply,smul_eq_mul,hq,hdq,hqb,hdb]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

private theorem tangent_cauchy {u w : A}
    (hu : b.B u (L t) = 0) (hu' : b.B u (K t) = 0)
    (hw : b.B w (L t) = 0) (hw' : b.B w (K t) = 0) :
    b.B u w ^ 2 ≤ b.B u u * b.B w w := by
  have hc (a : ℝ) : 0 ≤ b.B w w + 2 * a * b.B u w + a^2 * b.B u u := by
    have hh := h.definite (w + a • u) (by
      simp only [map_add,map_smul,FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,
        Pi.smul_apply,smul_eq_mul,hu,hw,mul_zero,add_zero]) (by
      simp only [map_add,map_smul,FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,
        Pi.smul_apply,smul_eq_mul,hu',hw',mul_zero,add_zero])
    simp only [map_add,map_smul,FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,
      Pi.smul_apply,smul_eq_mul,b.symm w u] at hh
    linarith
  by_cases hz : b.B u u = 0
  · have he : b.B u w = 0 := by
      by_contra hn
      have hh := hc (-(b.B w w + 1) / (2 * b.B u w))
      have heq : 2 * (-(b.B w w + 1) / (2 * b.B u w)) * b.B u w = -(b.B w w + 1) := by
        field_simp
      rw [heq,hz,mul_zero] at hh
      linarith
    simp [he,hz]
  have hh := mul_nonneg (hc (-b.B u w / b.B u u)) (h.definite u hu hu')
  have he : (b.B w w + 2 * (-b.B u w / b.B u u) * b.B u w +
      (-b.B u w / b.B u u)^2 * b.B u u) * b.B u u =
      b.B u u * b.B w w - b.B u w ^ 2 := by
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ hh)

private theorem projected_bound :
    4 * (deriv r t)^2 ≤ -2 * r t ^ 3 * b.B B (K t) * b.B v v := by
  let w := B - r t • K t + (b.B B (K t)/2) • L t
  obtain ⟨hl,hlb,hdl,hdb⟩ := h.pole
  have hw : b.B w (L t) = 0 ∧ b.B w (K t) = 0 ∧ b.B w B = -2 * r t * b.B B (K t) := by
    simp only [w,map_add,map_sub,map_smul,FunLike.coe_add,Pi.add_apply,FunLike.coe_sub,
      Pi.sub_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,hl,hlb,h.pair,h.normal_null,
      h.pole_null,b.symm B (L t),b.symm (K t) (L t),b.symm (K t) B]
    constructor
    · ring
    constructor <;> ring
  have hu := h.normal.self_of_nhds
  have he : b.B w w = b.B w B := by
    exact show b.B w (B - r t • K t + (b.B B (K t)/2) • L t) = b.B w B by
      simp only [map_add,map_sub,map_smul,smul_eq_mul,hw.1,hw.2.1,mul_zero,sub_zero,add_zero]
  have hd : b.B (deriv L t) w = -2 * deriv r t := by
    simp only [w,map_add,map_sub,map_smul,smul_eq_mul,hu,hdl,hdb,mul_zero,sub_zero,add_zero]
  have hh := h.tangent_cauchy hdl hu hw.1 hw.2.1
  rw [h.speed,hd,he,hw.2.2] at hh
  linarith

/-- Differentiate the orthogonality relation and eliminate the two
products involving the position and velocity in the projective chart. -/
private theorem derivative_product :
    -(r t)^2 * b.B (deriv L t) (deriv K t) =
      -2 * r t * deriv (deriv r) t + 4 * (deriv r t)^2 +
        (r t)^3 * (b.B v v / 2) * b.B B (K t) := by
  have he : L t = r t • Q b A₀ B v t := h.formula.self_of_nhds
  have hq := h.pair
  rw [he,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul] at hq
  have hd := h.normal.self_of_nhds
  rw [h.velocity.self_of_nhds] at hd
  simp only [map_add,map_smul,FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,
    Pi.smul_apply,smul_eq_mul] at hd
  have ha := (b.B.hasFDerivAt.comp_hasDerivAt t h.acceleration).clm_apply h.regular.hasDerivAt
  have hc : HasDerivAt (fun s => b.B (deriv L s) (K s)) 0 t :=
    (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h.normal
  have hh := ha.unique hc
  simp only [comp_apply,map_add,map_smul,FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,
    Pi.smul_apply,smul_eq_mul] at hh
  linear_combination -(r t)^2 * hh + (r t * deriv (deriv r) t - 2 * (deriv r t)^2) * hq +
    2 * r t * deriv r t * hd

omit h in
private theorem scalar_second (hs : ContDiffAt ℝ ∞ r t) (hp : 0 < r t) :
    deriv (deriv (fun s => (Real.sqrt (r s))⁻¹)) t =
      (3 * deriv r t ^ 2 - 2 * r t * deriv (deriv r) t) /
        (4 * r t ^ 2 * Real.sqrt (r t)) := by
  have hc : ContDiffAt ℝ 1 r t := hs.of_le (by simp)
  have he : deriv (fun s => (Real.sqrt (r s))⁻¹) =ᶠ[𝓝 t]
      fun s => -deriv r s / (2 * r s * Real.sqrt (r s)) := by
    filter_upwards [hc.eventually (by simp),hs.continuousAt.eventually (lt_mem_nhds hp)]
      with s hs' hp'
    have hpos : 0 < r s := hp'
    have hh := ((hs'.differentiableAt one_ne_zero).hasDerivAt.sqrt hpos.ne').inv
      (Real.sqrt_pos.mpr hpos).ne'
    refine hh.deriv.trans ?_
    have hq := Real.sqrt_pos.mpr hpos
    rw [Real.sq_sqrt hpos.le]
    field_simp
  have h₁ := (hs.differentiableAt (by simp)).hasDerivAt
  have h₂ := ((hs.derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
  have hq := Real.sqrt_pos.mpr hp
  have hD := ((h₁.const_mul 2).mul (h₁.sqrt hp.ne'))
  have hpos : 0 < 2 * r t * Real.sqrt (r t) := by positivity
  have hh := h₂.neg.div hD hpos.ne'
  refine he.deriv_eq.trans (hh.deriv.trans ?_)
  simp only [Pi.mul_apply,Pi.neg_apply]
  field_simp
  nlinarith [congrArg (fun z => z * deriv r t ^ 2) (Real.sq_sqrt hp.le)]

/-- The derivative product controls the second derivative of the
inverse square root of the conformal scale. -/
theorem estimate :
    -b.B (deriv L t) (deriv K t) / (4 * Real.sqrt (r t)) ≤
      deriv (deriv (fun s => (Real.sqrt (r s))⁻¹)) t := by
  have hr := h.pos
  have hs := Real.sqrt_pos.mpr hr
  rw [scalar_second h.smooth hr]
  have he : -(r t)^2 * b.B (deriv L t) (deriv K t) ≤
      3 * deriv r t ^ 2 - 2 * r t * deriv (deriv r) t := by
    rw [h.derivative_product]
    linarith [h.projected_bound]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination 4 * Real.sqrt (r t) * he

theorem convex (hd : b.B (deriv L t) (deriv K t) ≤ 0) :
    0 ≤ deriv (deriv (fun s => (Real.sqrt (r s))⁻¹)) t :=
  le_trans (div_nonneg (neg_nonneg.mpr hd) (by positivity)) h.estimate

theorem strict (hd : b.B (deriv L t) (deriv K t) < 0) :
    0 < deriv (deriv (fun s => (Real.sqrt (r s))⁻¹)) t :=
  lt_of_lt_of_le (div_pos (neg_pos.mpr hd)
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr h.pos))) h.estimate

/-- If the pole agrees with the complementary null field at the
chosen point, the scale is stationary there. -/
theorem initial (hB : K t = B) :
    r t = 1 ∧ deriv r t = 0 ∧ deriv (fun s => (Real.sqrt (r s))⁻¹) t = 0 := by
  obtain ⟨_,hlb,_,hdb⟩ := h.pole
  have he := h.pair
  have hd := h.normal.self_of_nhds
  rw [hB,hlb] at he
  rw [hB,hdb] at hd
  have hz : deriv r t = 0 := by linarith
  refine ⟨by linarith,hz,?_⟩
  have hh := ((h.smooth.differentiableAt (by simp)).hasDerivAt.sqrt h.pos.ne').inv
    (Real.sqrt_pos.mpr h.pos).ne'
  exact hh.deriv.trans (by simp [hz])

omit h in
theorem initial_velocity (h₀ : RayAt b A₀ B v L K r 0) (hB : K 0 = B) :
    deriv L 0 = v := by
  obtain ⟨hr,hd,_⟩ := h₀.initial hB
  rw [h₀.velocity.self_of_nhds]
  simp [D,hr,hd]

end RayAt

end HarnackFlows.Null
