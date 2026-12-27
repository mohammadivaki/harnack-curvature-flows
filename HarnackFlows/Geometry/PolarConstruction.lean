import HarnackFlows.Geometry.PolarForms
import HarnackFlows.Harnack.InteriorPolar

/-!
# Construction of the polar family from the original motion

The normal of the original motion maps to the unit quadric. Its lift is
the polar position. The original position, lifted to the tangent bundle
of the quadric, is the new normal. This construction uses no velocity law.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

namespace QuadricMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : QuadricMotion I M b)
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  [IN.Boundaryless] {g : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (Q : Quadric b D.τ g) {q : M × ℝ}

section
omit [T2Space M] [BoundarylessManifold I M] [T2Space N]

/-- At times outside the interval we use a fixed interior slice. -/
def point (q : M × ℝ) : N :=
  open Classical in
  if h : q.2 ∈ Ioo 0 D.T then (Q.onto (D.Z q) (D.unit q h)).choose
  else (Q.onto (D.Z (q.1,D.T/2)) (D.unit (q.1,D.T/2)
    ⟨half_pos D.hT, half_lt_self D.hT⟩)).choose

section
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [FiniteDimensional ℝ EN] [IN.Boundaryless] [IsManifold I ∞ M]

theorem point_eq (hq : q.2 ∈ Ioo 0 D.T) : Q.ι (D.point Q q) = D.Z q := by
  rw [point, dite_eq_left hq]
  exact (Q.onto _ (D.unit q hq)).choose_spec

theorem point_sm (hq : q.2 ∈ Ioo 0 D.T) : ContMDiffAt (I.prod 𝓘(ℝ)) IN ∞ (D.point Q) q := by
  apply Q.embedding.contMDiffAt_iff_comp.mpr
  exact (D.hZ q hq).congr_of_eventuallyEq ((D.near hq).mono fun _ hr => D.point_eq Q hr)

def polarNormal (q : M × ℝ) : TangentSpace IN (D.point Q q) :=
  Q.lift (D.point Q q) (D.X q)

theorem normal_eq (hq : q.2 ∈ Ioo 0 D.T) :
    mvfderiv IN Q.ι (D.point Q q) (D.polarNormal Q q) = D.X q :=
  Q.lift_eq _ (by rw [D.point_eq Q hq, b.symm, D.orthogonal q hq])

theorem normal_unit (hq : q.2 ∈ Ioo 0 D.T) :
    g (D.point Q q) (D.polarNormal Q q) (D.polarNormal Q q) = D.σ := by
  rw [← Q.isometry, D.normal_eq Q hq, D.position q hq]

def polarDx (q : M × ℝ) :
    TangentSpace I q.1 →L[ℝ] TangentSpace IN (D.point Q q) :=
  (mfderiv (I.prod 𝓘(ℝ)) IN (D.point Q) q).comp
    ((ContinuousLinearMap.id ℝ (TangentSpace I q.1)).prod
      (0 : TangentSpace I q.1 →L[ℝ] TangentSpace 𝓘(ℝ) q.2))

theorem polarDx_eq (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    mvfderiv IN Q.ι (D.point Q q) (D.polarDx Q q v) = D.dZ q v := by
  have he : Q.ι ∘ D.point Q =ᶠ[𝓝 q] D.Z := (D.near hq).mono fun _ hr => D.point_eq Q hr
  have hd := mvfderiv_comp_apply q (Q.smooth.mdifferentiable (by simp) (D.point Q q))
    ((D.point_sm Q hq).mdifferentiableAt (by simp)) (v, (0 : ℝ))
  rw [he.mvfderiv_eq] at hd
  exact hd.symm

theorem polar_orthogonal (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    g (D.point Q q) (D.polarNormal Q q) (D.polarDx Q q v) = 0 := by
  rw [← Q.isometry, D.normal_eq Q hq, D.polarDx_eq Q hq, b.symm, D.dZ_normal hq]

theorem metric_eq (hq : q.2 ∈ Ioo 0 D.T) (v w : TangentSpace I q.1) :
    g (D.point Q q) (D.polarDx Q q v) (D.polarDx Q q w) = b.B (D.dZ q v) (D.dZ q w) := by
  rw [← Q.isometry, D.polarDx_eq Q hq, D.polarDx_eq Q hq]

theorem polar_injective (hq : q.2 ∈ Ioo 0 D.T) : Injective (D.polarDx Q q) := by
  intro u v h
  exact D.dZ_injective hq (by rw [← D.polarDx_eq Q hq, ← D.polarDx_eq Q hq, h])

end

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [FiniteDimensional ℝ EN] [IsManifold I ∞ M] in
theorem normal_sm (hq : q.2 ∈ Ioo 0 D.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun r => TotalSpace.mk' EN (D.point Q r) (D.polarNormal Q r)) q := by
  refine Q.lift_smooth (D.point_sm Q hq) ?_
  exact (D.hX q hq).congr_of_eventuallyEq ((D.near hq).mono fun _ hr => D.normal_eq Q hr)

end

section
omit [T2Space M] [BoundarylessManifold I M]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] in
/-- The polar second fundamental form is the common form of §4. -/
theorem polar_second (hq : q.2 ∈ Ioo 0 D.T) (v w : TangentSpace I q.1) :
    g (D.point Q q) (g.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ))
      (D.point Q) (D.polarNormal Q) q (v,(0 : ℝ))) (D.polarDx Q q w) = D.second q v w := by
  have hd := Q.gauss (D.point_sm Q hq) (D.normal_sm Q hq) (v,(0 : ℝ))
  have he : (fun r => mvfderiv IN Q.ι (D.point Q r) (D.polarNormal Q r)) =ᶠ[𝓝 q] D.X :=
    (D.near hq).mono fun _ hr => D.normal_eq Q hr
  have ho : g (D.point Q q) (D.polarNormal Q q)
      (mfderiv (I.prod 𝓘(ℝ)) IN (D.point Q) q (v,(0 : ℝ))) = 0 :=
    D.polar_orthogonal Q hq v
  rw [he.mvfderiv_eq, ho, mul_zero, zero_smul, sub_zero] at hd
  rw [← Q.isometry, D.polarDx_eq Q hq, ← hd]
  rfl

omit [FiniteDimensional ℝ A] [IN.Boundaryless] [T2Space N] [IsManifold I ∞ M] in
theorem projection_exists (hd : Module.finrank ℝ EN = Module.finrank ℝ E + 1)
    (hq : q.2 ∈ Ioo 0 D.T) :
    ∃ P : TangentSpace IN (D.point Q q) →L[ℝ] TangentSpace I q.1,
      (∀ ξ, ξ = D.polarDx Q q (P ξ) +
        (D.σ * g (D.point Q q) ξ (D.polarNormal Q q)) • D.polarNormal Q q) ∧
      ∀ v, P (D.polarDx Q q v) = v := by
  let α := D.σ • (g (D.point Q q) (D.polarNormal Q q)).toLinearMap
  have ha (u : TangentSpace IN (D.point Q q)) :
      α u = D.σ * g (D.point Q q) u (D.polarNormal Q q) := by
    rw [g.apply_comm]
    rfl
  have hn : α (D.polarNormal Q q) = 1 := by rw [ha, D.normal_unit Q hq, ← sq, D.hσ]
  have ho (v : TangentSpace I q.1) : α (D.polarDx Q q v) = 0 := by
    rw [ha, g.apply_comm, D.polar_orthogonal Q hq, mul_zero]
  obtain ⟨P, hp, hi⟩ := exists_tanProj hd (D.polarDx Q q).toLinearMap
    (D.polar_injective Q hq) _ α ho hn
  exact ⟨P.toContinuousLinearMap, fun ξ => by rw [← ha]; exact hp ξ, hi⟩

end

variable (hd : Module.finrank ℝ EN = Module.finrank ℝ E + 1)

def projection (q : M × ℝ) :
    TangentSpace IN (D.point Q q) →L[ℝ] TangentSpace I q.1 :=
  open Classical in
  if h : q.2 ∈ Ioo 0 D.T then (D.projection_exists Q hd h).choose else 0

/-- The polar as an intrinsically parametrized hypersurface. -/
def polar : InteriorFamily I M g where
  T := D.T
  hT := D.hT
  σ := D.σ
  hσ := D.hσ
  x := D.point Q
  hx_sm := fun _ h => D.point_sm Q h
  ν := D.polarNormal Q
  hν_sm := fun _ h => D.normal_sm Q h
  hν_unit := fun _ h => D.normal_unit Q h
  hν_orth := fun _ h => D.polar_orthogonal Q h
  tanProj := D.projection Q hd
  htanProj_decomp := by
    intro q h ξ
    rw [projection, dite_eq_left h]
    exact (D.projection_exists Q hd h).choose_spec.1 ξ
  htanProj_dx := by
    intro q h v
    rw [projection, dite_eq_left h]
    exact (D.projection_exists Q hd h).choose_spec.2 v
  gMetric := D.inducedMetric
  hgMetric_eq := fun t h y v w => (D.metric_eq Q (q := (y,t)) h v w).symm
  hg_pos := fun t h y v hv => D.dZ_pos (q := (y,t)) h v hv
  f := D.f
  hf_sm := D.hf
  hf_ne := D.nonzero
  hh_pos := by
    intro q h v hv
    exact (D.second_pos h v hv).trans_eq (D.polar_second Q h v v).symm
  gTildeMetric := D.affineMetric
  hgTilde_eq := fun t h y v w => congrArg ((D.f y t)⁻¹ * ·)
    (D.polar_second Q (q := (y,t)) h v w).symm
  V_field := D.V
  hV_sm := fun _ h => D.V_smooth h
  hV_grad := fun q h v => (D.polar_second Q h (D.V q.1 q.2) v).trans (D.V_gradient h v)

/-- All geometric inputs of the duality argument follow from the
original strictly convex spacelike family. -/
def pair : InteriorPolarPair (D.polar Q hd) A where
  τ := D.τ
  hτ := D.hτ
  B := b.bilinear
  ι := Q.ι
  hι := Q.smooth
  unit := Q.unit
  orthogonal := Q.orthogonal
  isometry := Q.isometry
  gauss := fun _ hz _ hY q w => Q.gauss (hz q) (hY q) w
  X := D.X
  hX := D.hX
  normal := fun _ h => D.normal_eq Q h

end QuadricMotion
end HarnackFlows

