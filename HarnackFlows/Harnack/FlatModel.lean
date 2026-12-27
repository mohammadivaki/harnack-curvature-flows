import HarnackFlows.Geometry.AffineMetric
import HarnackFlows.Harnack.Geometric

/-!
# Theorem 1.1 in the flat models

The constant metric may be `FlatForm.euclidean` or `FlatForm.minkowski`.
The position vector in the hypothesis on the scalar weight is the immersion itself.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {D : Hypersurface I M gN} {q : M × ℝ} {n : ℕ}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space N] in
/-- A compact parameter manifold is its own compact quotient. -/
theorem identityQuotient [CompactSpace M] : D.CompactQuotient (id : M → M) := by
  refine ⟨(fun U hu => by simpa using hu), surjective_id, ?_⟩
  intro y z h
  change y = z at h
  subst z
  exact ⟨Diffeomorph.refl I M ∞, id, rfl, ContMDiffNondegenerateMetric.IsLocalIsometry.id gN,
    fun _ _ _ => rfl⟩

section Flat

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} {x : Hypersurface I M b.metric}
  {F : OperatorCurvatureFn n (posCone n)} {φ : ℝ → ℝ} {p : ℝ}

def support (x : Hypersurface I M b.metric) (q : M × ℝ) : ℝ := x.σ * b.B (x.x q) (x.ν q)

def position (x : Hypersurface I M b.metric) (hne : x.RegularSpeed) :
    (x.toInterior hne).Position where
  X q := x.x q
  smooth q hq :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (show ContDiffAt ℝ ∞ (fun v : A => v) (x.x q) from contDiffAt_id)).comp q (x.hx_sm q hq)
  differential q hq w := by
    have hs : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,A).tangent ∞
        (fun z => TotalSpace.mk' A (E := TangentSpace 𝓘(ℝ,A)) (x.x z) (x.x z)) q :=
      (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
        (show ContDiffAt ℝ ∞ (fun v : A => v) (x.x q) from contDiffAt_id)).comp q (x.hx_sm q hq)
    exact b.along (hs.mdifferentiableAt (by simp)) w

variable {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] {ρ : M → Q}

/-- Theorem 1.1 with the two scalar weights specified on the support values
and the unit directions respectively. -/
theorem theorem_1_1 (hQ : x.CompactQuotient ρ)
    (ψ : A → ℝ) (hp : ∀ u, |b.B u u| = 1 → 0 < ψ u)
    (hs : ∀ u, |b.B u u| = 1 → ∃ χ : A → ℝ, ContDiffAt ℝ ∞ χ u ∧
      ∀ᶠ v in 𝓝 u, |b.B v v| = 1 → ψ v = χ v)
    (h : x.CurvatureFlow F p φ x.support (b.directionWeight ψ hp hs))
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, x.σ * deriv φ (x.support (y,t)) ≤ 0)
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := x.support (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Z := deriv (x.f y) t - x.gradientTerm y t + p / ((p + 1) * t) * x.f y t
    if -1 < p then 0 ≤ Z else Z ≤ 0 :=
  InteriorFamily.theorem_1_1_quotient h.standard (h.quotient hQ)
    (x.position h.regular) h.speedLaw b.flat hφ hφ₂ hF y t ht

end Flat

section Sign

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] in
theorem euclidean_sign (x : Hypersurface I M (FlatForm.euclidean V).metric)
    (hq : q.2 ∈ Ioo 0 x.T) : x.σ = 1 := by
  have he : ⟪(x.ν q : V), (x.ν q : V)⟫_ℝ = x.σ := x.hν_unit q hq
  have hp := real_inner_self_nonneg (x := (x.ν q : V))
  nlinarith [x.hσ]

omit [T2Space M] [BoundarylessManifold I M] in
theorem minkowski_sign (x : Hypersurface I M (FlatForm.minkowski V).metric)
    (hq : q.2 ∈ Ioo 0 x.T) : x.σ = -1 := by
  let g := (FlatForm.minkowski V).metric
  let a : TangentSpace 𝓘(ℝ,ℝ × V) (x.x q) := ((1,0) : ℝ × V)
  let v := x.projection q a
  let c := x.σ * g (x.x q) a (x.ν q)
  have he : a = x.dx q v + c • x.ν q := x.decompose hq a
  have hg : g (x.x q) a a = -1 := by
    change FlatForm.lorentzForm V (1,0) (1,0) = -1
    simp [FlatForm.lorentzForm_apply]
  have hv : 0 ≤ g (x.x q) (x.dx q v) (x.dx q v) := by
    by_cases hz : v = 0
    · simp [hz]
    · exact (x.spacelike q hq v hz).le
  have ho : g (x.x q) (x.ν q) (x.dx q v) = 0 := x.hν_orth q hq v
  have ho' : g (x.x q) (x.dx q v) (x.ν q) = 0 := (g.apply_comm _ _ _).trans ho
  have hu : g (x.x q) (x.ν q) (x.ν q) = x.σ := x.hν_unit q hq
  rw [he] at hg
  simp only [map_add, map_smul, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, ho, ho', hu, mul_zero, add_zero, zero_add] at hg
  rcases sq_eq_one_iff.mp x.hσ with h | h
  · rw [h] at hg
    nlinarith [sq_nonneg c]
  · exact h

end Sign

end HarnackFlows.Hypersurface
