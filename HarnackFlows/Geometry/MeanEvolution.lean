import HarnackFlows.Geometry.WeingartenTrace

/-!
# Evolution of mean curvature in a space form

Take the trace of the Weingarten equation in a fixed basis. In the
parametrization (1.1) the tangential velocity is `-V`. Its contribution to
the trace is `-dH(V)`. The sign in front of `|A|² f` is the causal sign
of the unit normal.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows.NormalStaticFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (x : NormalStaticFlow I M gN) {y : M} {t : ℝ} {n : ℕ}

/-- Squared norm of the second fundamental form. -/
def shapeNormSq (y : M) (t : ℝ) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I y)
    ((x.shapeCLM t y).toLinearMap.comp (x.shapeCLM t y).toLinearMap)

/-- Tangential part of the spatial derivative of minus the velocity. -/
def velocityEnd (y : M) (t : ℝ) : Module.End ℝ (TangentSpace I y) where
  toFun := x.A (y,t)
  map_add' := x.A_add (y,t)
  map_smul' := x.A_smul (y,t)

/-- Orthonormal trace of the connection Hessian. -/
def lapSpeed (ht : t ∈ Ioo 0 x.T) (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) :=
  ∑ i, connHessian I (x.cov t ht) (fun z => x.f z t) y (e i) (e i)

omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N] [BoundarylessManifold I M] in
lemma slice_trace (ht : t ∈ Ioo 0 x.T)
    {e : Module.Basis (Fin n) ℝ (TangentSpace I y)}
    (ho : ∀ i j, x.gMetric t ht y (e i) (e j) = if i = j then 1 else 0)
    (B : Module.End ℝ (TangentSpace I y)) :
    LinearMap.trace ℝ (TangentSpace I y) B = ∑ i, x.gMetric t ht y (B (e i)) (e i) := by
  have he (v : TangentSpace I y) (i) : x.gMetric t ht y v (e i) = e.repr v i := by
    conv_lhs => rw [← e.sum_repr v]
    rw [map_sum]
    simp [map_smul, ho]
  rw [LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, he]

omit [BoundarylessManifold I M] in
lemma trace_velocity {K : ℝ} (hc : HasConstSectCurv gN K) (ht : t ∈ Ioo 0 x.T)
    {e : Module.Basis (Fin n) ℝ (TangentSpace I y)}
    (ho : ∀ i j, x.gMetric t ht y (e i) (e j) = if i = j then 1 else 0) :
    LinearMap.trace ℝ (TangentSpace I y)
      ((x.shapeCLM t y).toLinearMap.comp (x.velocityEnd y t)) =
      x.lapSpeed ht e - mvfderiv I (fun z => x.meanCurvature z t) y (x.V_field y t) +
        x.σ * x.f y t * x.shapeNormSq y t := by
  rw [x.derivative_mean ht, shapeNormSq, x.slice_trace ht ho, x.slice_trace ht ho,
    x.slice_trace ht ho, lapSpeed, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change x.gMetric t ht y (x.W (y,t) (x.A (y,t) (e i))) (e i) =
    _ - _ + x.σ * x.f y t * x.gMetric t ht y (x.W (y,t) (x.W (y,t) (e i))) (e i)
  rw [x.hessian_spaceform hc ht, x.A_eq (p := (y,t)) ht, x.W_add, x.W_smul,
    map_add, FunLike.coe_add, Pi.add_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp only [ContinuousLinearMap.coe_coe]
  ring

omit [BoundarylessManifold I M] in
lemma mean_time (flow : CurvatureSpeedFlow I M gN n)
    {K : ℝ} (hc : HasConstSectCurv gN K) (ht : t ∈ Ioo 0 flow.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    let a := flow.toNormalStaticFlow
    deriv (a.meanCurvature y) t = LinearMap.trace ℝ (TangentSpace I y)
      ((a.shapeCLM t y).toLinearMap.comp (a.velocityEnd y t)) + (n : ℝ) * K * a.f y t := by
  let a := flow.toNormalStaticFlow
  have he : a.meanCurvature y = fun s => (flow.WMat y s e).trace := by
    funext s
    rw [meanCurvature, LinearMap.trace_eq_matrix_trace ℝ e]
    rfl
  have h := (traceCLM n).hasFDerivAt.comp_hasDerivAt t
    (flow.hasDerivAt_WMat_time (p := (y,t)) ht e)
  rw [flow.HasConstSectCurv_LambdaMat_eq hc ht e] at h
  change deriv (a.meanCurvature y) t = _
  have hh := h.deriv
  simp only [Function.comp_def, traceCLM_apply] at hh
  rw [he, hh, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, Matrix.trace_mul_comm, LinearMap.trace_eq_matrix_trace ℝ e,
    LinearMap.toMatrix_comp e e e]
  rw [Fintype.card_fin]
  change (flow.WMat y t e * flow.AMat y t e).trace + K * a.f y t * (n : ℝ) =
    (flow.WMat y t e * flow.AMat y t e).trace + (n : ℝ) * K * a.f y t
  congr 1
  ring

omit [BoundarylessManifold I M] in
/-- In a space form of curvature `K`, the trace of the Weingarten
equation is `∂ₜ H = Δf - dH(V) + σ f |A|² + n K f`. -/
theorem mean_evolution (flow : CurvatureSpeedFlow I M gN n)
    {K : ℝ} (hc : HasConstSectCurv gN K) (ht : t ∈ Ioo 0 flow.T)
    {e : Module.Basis (Fin n) ℝ (TangentSpace I y)}
    (ho : ∀ i j, flow.gMetric t ht y (e i) (e j) = if i = j then 1 else 0) :
    let a := flow.toNormalStaticFlow
    deriv (a.meanCurvature y) t =
      a.lapSpeed ht e - mvfderiv I (fun z => a.meanCurvature z t) y (a.V_field y t) +
      a.σ * a.f y t * a.shapeNormSq y t + (n : ℝ) * K * a.f y t := by
  dsimp only
  rw [mean_time flow hc ht e, flow.toNormalStaticFlow.trace_velocity hc ht ho]

omit [BoundarylessManifold I M] in
/-- Equation (5.8) in the parametrization (1.1), with drift `-V`. -/
theorem equation_5_8 (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (hc : HasConstSectCurv gN 1) (hσ : x.σ = -1)
    (hf : ∀ z, ∀ r ∈ Ioo 0 x.T, x.f z r = x.meanCurvature z r)
    (ht : t ∈ Ioo 0 x.T) {e : Module.Basis (Fin n) ℝ (TangentSpace I y)}
    (ho : ∀ i j, x.gMetric t ht y (e i) (e j) = if i = j then 1 else 0) :
    deriv (x.f y) t = x.lapSpeed ht e -
      mvfderiv I (fun z => x.f z t) y (x.V_field y t) -
      x.shapeNormSq y t * x.f y t + (n : ℝ) * x.f y t := by
  let a := x.ofMeanCurvature hn hd one_pos
    (fun z r hr => (hf z r hr).trans (one_mul _).symm)
  have he := mean_evolution a hc ht (y := y) (e := e) ho
  have hh : x.f y =ᶠ[𝓝 t] x.meanCurvature y :=
    (isOpen_Ioo.eventually_mem ht).mono (hf y)
  rw [hh.deriv_eq]
  have hx : (fun z => x.f z t) = fun z => x.meanCurvature z t := funext fun z => hf z t ht
  change deriv (x.meanCurvature y) t = x.lapSpeed ht e -
    mvfderiv I (fun z => x.meanCurvature z t) y (x.V_field y t) +
    x.σ * x.f y t * x.shapeNormSq y t + (n : ℝ) * 1 * x.f y t at he
  rw [he, hσ, hx]
  ring

end HarnackFlows.NormalStaticFlow
