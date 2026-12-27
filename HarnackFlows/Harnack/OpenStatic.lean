import HarnackFlows.Harnack.OpenTime

/-!
# Equation (1.1) on an open interval

Restrict the immersion and its normal to a compact time interval in (0,T).
The extension in time is used only to apply the evolution equations there.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.InteriorFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (x : InteriorFamily I M gN)

variable {n : ℕ}

/-- Equation (1.1) at interior times. -/
def NormalStatic : Prop := ∀ q : M × ℝ, q.2 ∈ Ioo 0 x.T →
  x.xdot q = (-x.σ * x.f q.1 q.2) • x.ν q - x.dx q (x.V_field q.1 q.2)

/-- The quotient in the parametrization (1.1). -/
def u (y : M) (t : ℝ) : ℝ := deriv (x.f y) t / x.f y t

variable (hx : x.NormalStatic) {a b : ℝ} (τ : TimeClamp 0 a b x.T) (hab : a < b)

/-- A solution of (1.1) for times between zero and b − a. -/
def staticSlab (hx : x.NormalStatic) (τ : TimeClamp 0 a b x.T) (hab : a < b) :
    NormalStaticFlow I M gN where
  toSpacelikeFamily := x.onSlab τ hab
  hflow := by
    intro q hq
    change (x.onSlab τ hab).xdot q = _ - (x.onSlab τ hab).dx q _
    rw [x.onSlab_xdot τ hab ⟨hq.1.le,hq.2.le⟩, x.onSlab_dx]
    exact hx (x.slabMap τ q) (τ.mem _)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem staticSlab_u (y : M) {r : ℝ} (hr : r ∈ Ioo 0 (b-a)) :
    (x.staticSlab hx τ hab).u y r = x.u y (a+r) := by
  change deriv ((x.onSlab τ hab).f y) r / (x.onSlab τ hab).f y r = _
  rw [x.onSlab_deriv τ hab y (Ioo_subset_Icc_self hr), x.onSlab_f τ hab y (Ioo_subset_Icc_self hr)]
  rfl

variable {x} {F : OperatorCurvatureFn n (posCone n)} {φ : ℝ → ℝ} {p : ℝ}
  {A : ParallelWeight gN} {s : M × ℝ → ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem SpeedLaw.staticSlab (h : x.SpeedLaw F p φ s A) (hx : x.NormalStatic)
    (τ : TimeClamp 0 a b x.T) (hab : a < b) :
    (x.staticSlab hx τ hab).SpeedLaw F p φ (s ∘ x.slabMap τ) A := by
  have H := h.onSlab τ hab
  exact ⟨H.dimension,H.pos,H.mono,H.hom,H.ne,H.smooth,H.support_pos,H.weight_pos,H.equation⟩

end HarnackFlows.InteriorFamily
