import HarnackFlows.Harnack.SpacelikeQuotient

/-!
# Theorem 1.1 in Minkowski space

We use the global coordinates on the hyperboloid given by spatial
projection. The weight only needs to be smooth and positive in these
coordinates. The group is assumed to act on the images of the slices.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]



namespace Hyperboloid

open scoped InnerProductSpace

/-- Global parametrization of the future sheet. -/
def graph (v : V) : ℝ × V := (Real.sqrt (1 + ⟪v,v⟫_ℝ), v)

omit [FiniteDimensional ℝ V] in
theorem graph_smooth : ContDiff ℝ ∞ (graph : V → ℝ × V) := by
  have hp := fun v : V => add_pos_of_pos_of_nonneg zero_lt_one (real_inner_self_nonneg (x := v))
  exact ((contDiff_const.add (contDiff_id.inner ℝ contDiff_id)).sqrt
    (fun v => (hp v).ne')).prodMk contDiff_id

omit [FiniteDimensional ℝ V] in
theorem graph_mem (v : V) : FlatForm.lorentzForm V (graph v) (graph v) = -1 ∧ 0 < (graph v).1 := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (real_inner_self_nonneg (x := v))
  constructor
  · rw [FlatForm.lorentzForm_apply]
    change -(Real.sqrt (1 + ⟪v,v⟫_ℝ) * Real.sqrt (1 + ⟪v,v⟫_ℝ)) + ⟪v,v⟫_ℝ = -1
    rw [Real.mul_self_sqrt hp.le]
    ring
  · exact Real.sqrt_pos.mpr hp

omit [FiniteDimensional ℝ V] in
theorem graph_proj {u : ℝ × V} (hu : FlatForm.lorentzForm V u u = -1) (ht : 0 < u.1) :
    graph u.2 = u := by
  rw [FlatForm.lorentzForm_apply] at hu
  refine Prod.ext ?_ rfl
  change Real.sqrt (1 + ⟪u.2,u.2⟫_ℝ) = u.1
  rw [show 1 + ⟪u.2,u.2⟫_ℝ = u.1 ^ 2 by linarith, Real.sqrt_sq ht.le]

/-- A positive smooth weight on the future hyperboloid, in global coordinates. -/
structure Weight (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  ψ : V → ℝ
  pos : ∀ v, 0 < ψ v
  smooth : ContDiff ℝ ∞ ψ

namespace Weight

variable (A : Weight V)

def one (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Weight V where
  ψ := fun _ => 1
  pos _ := one_pos
  smooth := contDiff_const

omit [FiniteDimensional ℝ V] in
theorem regular (u : ℝ × V) (_ : |(FlatForm.minkowski V).B u u| = 1) :
    ∃ χ : ℝ × V → ℝ, ContDiffAt ℝ ∞ χ u ∧
      ∀ᶠ v in 𝓝 u, |(FlatForm.minkowski V).B v v| = 1 → A.ψ v.2 = χ v :=
  ⟨A.ψ ∘ Prod.snd, (A.smooth.comp contDiff_snd).contDiffAt, Eventually.of_forall fun _ _ => rfl⟩

def unit : UnitWeight (FlatForm.minkowski V).metric :=
  (FlatForm.minkowski V).directionWeight (fun u => A.ψ u.2) (fun u _ => A.pos u.2) A.regular

theorem unit_apply (u z : ℝ × V) : A.unit.value ⟨z,u⟩ = A.ψ u.2 := rfl

end Weight
end Hyperboloid

namespace Hypersurface

variable {x : Hypersurface I M (FlatForm.minkowski V).metric}
  {n : ℕ} {F : OperatorCurvatureFn n (posCone n)} {φ : ℝ → ℝ} {p : ℝ}
  [PreconnectedSpace M] {G : Type*} [Group G] [MulAction G (ℝ × V)]
  (hc : x.Complete) (hG : ∀ g : G, x.ImageSymmetry (fun u => g • u))
  {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 x.T) [CompactSpace (Quotient (x.sliceOrbit G t₀))]

include hc hG ht₀

/-- The noncritical Minkowski estimate. Constant support weight includes
ambient groups with translations. -/
theorem theorem_1_1_minkowski (A : Hyperboloid.Weight V)
    (h : x.CurvatureFlow F p φ x.support A.unit)
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, 0 ≤ deriv φ (x.support (y,t)))
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := x.support (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Z := deriv (x.f y) t - x.gradientTerm y t + p / ((p + 1) * t) * x.f y t
    if -1 < p then 0 ≤ Z else Z ≤ 0 := by
  have hf : x.FlowsBy x.f := h.standard
  have hQ := quotient_of_images hc hf hG ht₀
  refine theorem_1_1 hQ (fun u => A.ψ u.2) (fun u _ => A.pos u.2) A.regular h ?_ hφ₂ hF y t ht
  intro z s hs
  rw [x.minkowski_sign (q := (z,s)) hs, neg_one_mul]
  exact neg_nonpos.mpr (hφ z s hs)

/-- Monotonicity at the critical exponent with constant support weight. -/
theorem theorem_1_1_minkowski_critical [Nonempty M] (A : Hyperboloid.Weight V)
    (h : x.CurvatureFlow F (-1) (fun _ => 1) (fun _ => 0) A.unit)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < x.T) :
    (ConcaveOn ℝ (posCone n) F.dualΦ →
      (⨆ y : M, x.ratio y t₂) ≤ ⨆ y : M, x.ratio y t₁) ∧
    (ConvexOn ℝ (posCone n) F.dualΦ →
      (⨅ y : M, x.ratio y t₁) ≤ ⨅ y : M, x.ratio y t₂) := by
  have hf : x.FlowsBy x.f := h.standard
  exact theorem_1_1_critical h (quotient_of_images hc hf hG ht₀)
    (FlatForm.minkowski V).flat ht₁ ht₁₂ ht₂

end Hypersurface
end HarnackFlows
