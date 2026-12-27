import HarnackFlows.Harnack.CompactQuotient
import HarnackFlows.Geometry.AffineMetric

/-!
# Comparing determinant speeds in common normal coordinates

If two strictly convex immersions have the same Gauss map, then the
relative endomorphism $P=W_X W_Y^{-1}$ satisfies $h_X(u,Pv)=h_Y(u,v)$.
When $h_Y\leq h_X$, the eigenvalues of $P$ lie in $(0,1]$.
Thus $\det W_X\leq \det W_Y$.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature.Uniqueness

theorem det_le_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (g : V →L[ℝ] V →L[ℝ] ℝ) (P : V →ₗ[ℝ] V)
    (hs : ∀ u v, g u v = g v u) (hp : ∀ u, u ≠ 0 → 0 < g u u)
    (hw : ∀ u v, g (P u) v = g u (P v))
    (hpos : ∀ u, u ≠ 0 → 0 < g (P u) u) (hle : ∀ v, g (P v) v ≤ g v v) :
    LinearMap.det P ≤ 1 := by
  obtain ⟨e,κ,hκ,ho,he⟩ := principal_frame (n := Module.finrank ℝ V) rfl g P hs hp hw hpos
  have ha : LinearMap.toMatrix e e P = Matrix.diagonal κ := by
    ext i j
    simp only [LinearMap.toMatrix_apply, he j, map_smul, smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  have hu (i : Fin (Module.finrank ℝ V)) : κ i ≤ 1 := by
    have hh := hle (e i)
    rw [he i, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ho, ite_eq_left rfl, mul_one] at hh
    exact hh
  rw [← LinearMap.det_toMatrix e P, ha, Matrix.det_diagonal]
  exact Finset.prod_le_one₀ (fun i _ => (hκ i).le) (fun i _ => hu i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} {x y : NormalStaticFlow I M b.metric}

local notation "J" => I.prod 𝓘(ℝ)

omit [BoundarylessManifold I M]
section
omit [T2Space M]

def shape (x : NormalStaticFlow I M b.metric) (p : M × ℝ) :
    TangentSpace I p.1 →ₗ[ℝ] TangentSpace I p.1 :=
  { toFun := x.W p, map_add' := x.W_add p, map_smul' := x.W_smul p }

variable {p : M × ℝ}

theorem shape_bijective (x : NormalStaticFlow I M b.metric) (hx : p.2 ∈ Ioo 0 x.T) :
    Bijective (shape x p) :=
  ⟨(show LeftInverse (x.WInv (p := p) hx) (shape x p) from x.WInv_W hx).injective,
   (show RightInverse (x.WInv (p := p) hx) (shape x p) from x.W_WInv hx).surjective⟩

def second (x : NormalStaticFlow I M b.metric) (hx : p.2 ∈ Ioo 0 x.T) :
    TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ :=
  (x.gMetric p.2 hx p.1).comp (shape x p).toContinuousLinearMap

theorem second_eq (x : NormalStaticFlow I M b.metric) (hx : p.2 ∈ Ioo 0 x.T)
    (v w : TangentSpace I p.1) : second x hx v w = x.h p v w := x.g_W_eq_h hx v w

def relOp (x y : NormalStaticFlow I M b.metric) (hy : p.2 ∈ Ioo 0 y.T) :=
  (shape x p).comp (LinearEquiv.ofBijective (shape y p) (shape_bijective y hy)).symm.toLinearMap

theorem relOp_comp (x y : NormalStaticFlow I M b.metric) (hy : p.2 ∈ Ioo 0 y.T) :
    (relOp x y hy).comp (shape y p) = shape x p := by
  let e := LinearEquiv.ofBijective (shape y p) (shape_bijective y hy)
  ext w
  exact congrArg (shape x p) (e.symm_apply_apply w)

theorem relative_pair (hx : p.2 ∈ Ioo 0 x.T) (hy : p.2 ∈ Ioo 0 y.T)
    (hn : ∀ v, (x.Dx x.ν p v : A) = (y.Dx y.ν p v : A)) (u v : TangentSpace I p.1) :
    second x hx u (relOp x y hy v) = y.h p u v := by
  obtain ⟨w,rfl⟩ := (shape_bijective y hy).surjective v
  have he : relOp x y hy (shape y p w) = shape x p w :=
    LinearMap.congr_fun (relOp_comp x y hy) w
  rw [he,second_eq]
  change b.B (x.Dx x.ν p u) (x.dx p (x.W p w)) = b.B (y.Dx y.ν p u) (y.dx p (y.W p w))
  rw [← x.weingarten_formula hx, ← y.weingarten_formula hy, hn, hn]

end

variable {p : M × ℝ}

theorem det_comparison (hx : p.2 ∈ Ioo 0 x.T) (hy : p.2 ∈ Ioo 0 y.T)
    (hn : ∀ v, (x.Dx x.ν p v : A) = (y.Dx y.ν p v : A))
    (hle : ∀ v, y.h p v v ≤ x.h p v v) (hp : 0 < gaussCurvature y p.1 p.2) :
    gaussCurvature x p.1 p.2 ≤ gaussCurvature y p.1 p.2 := by
  have hs (u v : TangentSpace I p.1) : second x hx u v = second x hx v u := by
    rw [second_eq,second_eq,x.h_symm hx]
  have ha (u v : TangentSpace I p.1) : second x hx (relOp x y hy u) v = y.h p v u :=
    (hs _ _).trans (relative_pair hx hy hn _ _)
  have he : LinearMap.det (relOp x y hy) ≤ 1 := by
    refine @det_le_one (TangentSpace I p.1) (inferInstanceAs (NormedAddCommGroup E))
      (inferInstanceAs (NormedSpace ℝ E)) (inferInstanceAs (FiniteDimensional ℝ E)) (second x hx) (relOp x y hy) hs ?_ ?_ ?_ ?_
    · exact fun u hu => (x.hh_pos p hx u hu).trans_eq (second_eq x hx u u).symm
    · exact fun u v => (ha u v).trans ((y.h_symm hy v u).trans (relative_pair hx hy hn u v).symm)
    · exact fun u hu => (y.hh_pos p hy u hu).trans_eq (ha u u).symm
    · exact fun u => (ha u u).trans_le ((hle u).trans_eq (second_eq x hx u u).symm)
  change LinearMap.det (shape x p) ≤ LinearMap.det (shape y p)
  rw [← relOp_comp x y hy, LinearMap.det_comp]
  exact mul_le_of_le_one_left hp.le he

end HarnackFlows.CrossCurvature.Uniqueness
