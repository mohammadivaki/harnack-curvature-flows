import HarnackFlows.Geometry.Interior
import HarnackFlows.Harnack.Mean

/-!
# Mean curvature flow on an open time interval

On each interior slab [a,b], the translated immersion has the same shape
operator at t − a as the given immersion at t. We apply the estimate for
speed cH on this slab and let a decrease to zero, keeping t and b fixed.
-/

open Bundle CovariantDerivative Filter Set Topology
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

/-- The shape operator as a linear endomorphism of the tangent space. -/
def shapeEnd (q : M × ℝ) : Module.End ℝ (TangentSpace I q.1) :=
  (x.tanProj q).toLinearMap.comp
    ((gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x.x x.ν q).toLinearMap.comp
      (LinearMap.inl ℝ (TangentSpace I q.1) ℝ))

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
@[simp]
theorem shapeEnd_apply (q : M × ℝ) (v : TangentSpace I q.1) :
    x.shapeEnd q v = x.shape q v :=
  rfl

/-- The mean curvature H is the sum of the principal curvatures. -/
def meanCurvature (y : M) (t : ℝ) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I y) (x.shapeEnd (y,t))

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- The trace of the Weingarten operator is unchanged by the time shift. -/
theorem onSlab_meanCurvature {a b : ℝ} (τ : TimeClamp 0 a b x.T) (hab : a < b)
    (y : M) (s : ℝ) :
    (x.onSlab τ hab).meanCurvature y s = x.meanCurvature y (τ.time (a + s)) := by
  apply congrArg (LinearMap.trace ℝ (TangentSpace I y))
  exact LinearMap.ext (x.onSlab_shape τ hab (y,s))

variable [CompactSpace M] {n : ℕ} {R : ℝ}

/-- For speed cH with constant c > 0, the Einstein term acquires the factor c
as in (5.7). -/
theorem theorem_5_4_constant (hx : x.Standard) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : x.σ = 1)
    {c : ℝ} (hc : 0 < c)
    (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = c * x.meanCurvature y t) :
    ∀ y, ∀ t ∈ Ioo 0 x.T,
      0 ≤ deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) -
        c * R / (n + 1 : ℝ) * x.f y t + 1 / (2 * t) * x.f y t := by
  intro y t ht
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  rw [← one_add_one_eq_two]
  refine speed_estimate_limit (p := 1) ht.1 (isClosed_Ici (a := 0)) ?_
  intro a ha
  have hab := ha.2.trans htb
  obtain ⟨τ⟩ := TimeClamp.nonempty ha.1 hab.le hb
  have hf' : ∀ z, ∀ s ∈ Ioo 0 (b - a),
      (x.onSlab τ hab).f z s = c * (x.onSlab τ hab).meanCurvature z s := by
    intro z s _
    rw [x.onSlab_meanCurvature]
    exact hf z _ (τ.mem (a + s))
  have hs : t - a ∈ Ioo 0 (b - a) := ⟨sub_pos.mpr ha.2, sub_lt_sub_right htb a⟩
  have he' := (x.onSlab τ hab).theorem_5_4_constant (x.standard_onSlab τ hab hx)
    hn hd he hσ hc hf' y (t - a) hs
  have hsc : t - a ∈ Icc 0 (b - a) := ⟨hs.1.le, hs.2.le⟩
  rw [x.onSlab_deriv τ hab y hsc, x.onSlab_f τ hab y hsc, x.onSlab_h τ hab] at he'
  have heq : τ.time (a + (t - a)) = t := by
    rw [add_sub_cancel, τ.eq ⟨ha.2.le, htb.le⟩]
  have hgrad := congrArg (fun r => x.h (y,r) (x.V_field y r) (x.V_field y r)) heq
  erw [hgrad] at he'
  simpa only [add_sub_cancel, mem_Ici, one_add_one_eq_two] using he'

/-- Theorem 1.6 in the original labels of the standard motion (1.2).
Here V is the gradient of H for the second fundamental form. -/
theorem theorem_1_6 (hx : x.Standard) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : x.σ = 1)
    (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = x.meanCurvature y t) :
    ∀ y, ∀ t ∈ Ioo 0 x.T,
      0 ≤ deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) -
        R / (n + 1 : ℝ) * x.f y t + 1 / (2 * t) * x.f y t := by
  have hf' : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = 1 * x.meanCurvature y t := by
    simpa only [one_mul] using hf
  simpa only [one_mul] using x.theorem_5_4_constant hx hn hd he hσ one_pos hf'

/-- The same inequality with H written as the trace of the shape operator
in every term, including the time derivative. -/
theorem theorem_1_6_trace (hx : x.Standard) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : x.σ = 1)
    (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = x.meanCurvature y t) :
    ∀ y, ∀ t ∈ Ioo 0 x.T,
      0 ≤ deriv (x.meanCurvature y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) -
        R / (n + 1 : ℝ) * x.meanCurvature y t + 1 / (2 * t) * x.meanCurvature y t := by
  intro y t ht
  have heq : x.f y =ᶠ[𝓝 t] x.meanCurvature y :=
    (isOpen_Ioo.eventually_mem ht).mono (hf y)
  rw [← heq.deriv_eq, ← hf y t ht]
  exact x.theorem_1_6 hx hn hd he hσ hf y t ht

end HarnackFlows.InteriorFamily
