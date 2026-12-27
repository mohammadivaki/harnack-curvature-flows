import HarnackFlows.Geometry.PolarConstruction
import HarnackFlows.Geometry.Slices

/-!
# The original hypersurface in a quadric

The same construction used to lift the polar gives the first and second
fundamental forms of the original motion in intrinsic coordinates.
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
  (Q : Quadric b D.σ g) {q : M × ℝ}


/-- Interchange position and unit normal. No velocity law is imposed here. -/
def swap : QuadricMotion I M b where
  T := D.T
  hT := D.hT
  dim := D.dim
  σ := D.τ
  τ := D.σ
  hσ := D.hτ
  hτ := D.hσ
  X := D.Z
  Z := D.X
  f := D.f
  hX := D.hZ
  hZ := D.hX
  hf := D.hf
  nonzero := D.nonzero
  position := D.unit
  unit := D.position
  orthogonal := fun q h => (b.symm _ _).trans (D.orthogonal q h)
  normal := fun _ h => D.dZ_normal h
  spacelike := fun _ h => D.dZ_pos h
  convex := fun _ h => D.second_pos h

variable (hd : Module.finrank ℝ EN = Module.finrank ℝ E + 1)

/-- Lift the position and the unit normal into the quadric. -/
def surface : Hypersurface I M g where
  codim := hd
  T := D.T
  hT := D.hT
  σ := D.τ
  hσ := D.hτ
  x := D.swap.point Q
  hx_sm := fun _ h => D.swap.point_sm Q h
  ν := D.swap.polarNormal Q
  hν_sm := fun _ h => D.swap.normal_sm Q h
  hν_unit := fun _ h => D.swap.normal_unit Q h
  hν_orth := fun _ h => D.swap.polar_orthogonal Q h
  spacelike := fun q h v hv => (D.spacelike q h v hv).trans_eq (D.swap.metric_eq Q h v v).symm
  hh_pos := fun q h v hv => (D.convex q h v hv).trans_eq (D.swap.polar_second Q h v v).symm

omit [BoundarylessManifold I M] [T2Space M] in
theorem surface_first (hq : q.2 ∈ Ioo 0 D.T) (v w : TangentSpace I q.1) :
    (D.surface Q hd).first q v w = b.B (D.dX q v) (D.dX q w) :=
  D.swap.metric_eq Q hq v w

omit [BoundarylessManifold I M] [T2Space M] in
theorem surface_second (hq : q.2 ∈ Ioo 0 D.T) (v w : TangentSpace I q.1) :
    (D.surface Q hd).second q v w = b.B (D.dZ q v) (D.dX q w) :=
  D.swap.polar_second Q hq v w

omit [BoundarylessManifold I M] [T2Space M] in
theorem surface_velocity (hq : q.2 ∈ Ioo 0 D.T) :
    mvfderiv IN Q.ι ((D.surface Q hd).x q) ((D.surface Q hd).velocity q) =
      mvfderiv (I.prod 𝓘(ℝ)) D.X q (dtField I q) := by
  have he : Q.ι ∘ D.swap.point Q =ᶠ[𝓝 q] D.X :=
    (D.near hq).mono fun _ hr => D.swap.point_eq Q hr
  have H := mvfderiv_comp_apply q (Q.smooth.mdifferentiable (by simp) (D.swap.point Q q))
    ((D.swap.point_sm Q hq).mdifferentiableAt (by simp)) (dtField I q)
  rw [he.mvfderiv_eq] at H
  exact H.symm

omit [BoundarylessManifold I M] [T2Space M] in
theorem surface_flows {a : M → ℝ → ℝ}
    (h : ∀ q : M × ℝ, q.2 ∈ Ioo 0 D.T →
      mvfderiv (I.prod 𝓘(ℝ)) D.X q (dtField I q) = (-D.τ * a q.1 q.2) • D.Z q) :
    (D.surface Q hd).FlowsBy a := by
  intro q hq
  apply Q.injective
  rw [D.surface_velocity Q hd hq, map_smul, h q hq]
  exact congrArg ((-D.τ * a q.1 q.2) • ·) (D.swap.normal_eq Q hq).symm

omit [BoundarylessManifold I M] [T2Space M] in
theorem surface_principal (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) {k : ℝ}
    (h : D.dZ q v = k • D.dX q v) : (D.surface Q hd).W q v = k • v := by
  let S := D.surface Q hd
  apply ((S.inducedMetric q.2 hq).isStrong.flatEquiv q.1).injective
  apply ContinuousLinearMap.ext
  intro w
  change (D.surface Q hd).first q ((D.surface Q hd).W q v) w =
    (D.surface Q hd).first q (k • v) w
  rw [(D.surface Q hd).first_W hq, D.surface_second Q hd hq, D.surface_first Q hd hq,
    map_smul, h]

omit [BoundarylessManifold I M] in
theorem surface_mean {n : ℕ} (hn : Module.finrank ℝ E = n)
    (hq : q.2 ∈ Ioo 0 D.T) {k : ℝ}
    (h : ∀ v : TangentSpace I q.1, D.dZ q v = k • D.dX q v) :
    (D.surface Q hd).mean q.1 q.2 = n * k := by
  obtain ⟨e, _⟩ := (D.surface Q hd).frame (q := q) hn hq
  rw [(D.surface Q hd).mean_eq (q := q) e (fun _ => k)
    (fun i => D.surface_principal Q hd hq (e i) (h (e i)))]
  simp

omit [T2Space M] [BoundarylessManifold I M] in
/-- A slice whose position is an embedding in the vector space is a
smooth embedding into the quadric. -/
theorem surface_embedding [I.Boundaryless] {t : ℝ} (ht : t ∈ Ioo 0 D.T)
    (h : IsEmbedding (fun y => D.X (y,t))) :
    Manifold.IsSmoothEmbedding I IN ∞ (fun y => (D.surface Q hd).x (y,t)) := by
  apply (D.surface Q hd).smoothEmbedding ht
  have he : Q.ι ∘ (fun y => (D.surface Q hd).x (y,t)) = fun y => D.X (y,t) :=
    funext fun y => D.swap.point_eq Q (q := (y,t)) ht
  exact Q.embedding.isEmbedding.of_comp_iff.mp (he.symm ▸ h)

end QuadricMotion

end HarnackFlows
