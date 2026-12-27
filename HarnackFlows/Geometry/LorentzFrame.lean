import HarnackFlows.Geometry.NullLorentz
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Topology

/-!
# Parallel frames for the augmented tangent bundle

The fibre metric is the ambient metric plus the ordinary scalar product
on the extra real coordinate. Parallel sections have constant pairings.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Lorentz

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {g : ContMDiffNondegenerateMetric (I := IN) (M := N)}

def fibre (g : ContMDiffNondegenerateMetric (I := IN) (M := N)) (x : N) : FlatForm (EN × ℝ) where
  B := let p := ContinuousLinearMap.fst ℝ EN ℝ
       let q := ContinuousLinearMap.snd ℝ EN ℝ
       (show EN →L[ℝ] EN →L[ℝ] ℝ from g x).bilinearComp p p + (ContinuousLinearMap.mul ℝ ℝ).bilinearComp q q
  symm u v := by
    change g x u.1 v.1 + u.2*v.2 = g x v.1 u.1 + v.2*u.2
    exact congrArg₂ (· + ·) (g.apply_comm x u.1 v.1) (mul_comm _ _)
  nondeg u h := by
    have hu := h (0,1)
    change g x u.1 0 + u.2*1 = 0 at hu
    simp at hu
    refine Prod.ext ?_ hu
    change (show TangentSpace IN x from u.1) = 0
    apply (g.isStrong.flatEquiv x).injective
    rw [map_zero]
    apply ContinuousLinearMap.ext
    intro w
    have he := h (w,0)
    change g x u.1 w + u.2*0 = 0 at he
    simp only [mul_zero,add_zero] at he
    exact he

variable (g)

def vec (s : N → EN × ℝ) (x : N) : TangentSpace IN x := (s x).1
def num (s : N → EN × ℝ) (x : N) : ℝ := (s x).2

structure Parallel (U : Set N) (s : N → EN × ℝ) : Prop where
  smooth : CMDiff ∞ (T% (vec (IN := IN) s))
  scalar : ContMDiff IN 𝓘(ℝ) ∞ (num s)
  cov : ∀ x ∈ U, ∀ w : TangentSpace IN x,
    g.leviCivitaConnection (vec s) x w = -(num s x) • w
  dif : ∀ x ∈ U, ∀ w : TangentSpace IN x, mvfderiv IN (num s) x w = g x w (vec s x)

namespace Parallel

variable {g} {s t : N → EN × ℝ} {U W : Set N} {x y : N}
omit [T2Space N]

theorem pair (h : Parallel g U s) (k : Parallel g W t)
    {V : Set N} (ho : IsOpen V) (hc : IsPreconnected V) (hs : V ⊆ U) (ht : V ⊆ W)
    (hy : y ∈ V) (hx : x ∈ V) :
    (fibre g y).B (s y) (t y) = (fibre g x).B (s x) (t x) := by
  let f := fun z => g z (vec s z) (vec t z) + num s z * num t z
  have hf : ContMDiff IN 𝓘(ℝ) ∞ f :=
    (nondeg_contMDiff_apply g h.smooth k.smooth).add (h.scalar.mul k.scalar)
  refine (hf.mdifferentiable (by simp)).mdifferentiableOn.apply_eq_of_mfderiv_eq_zero ho hc ?_ hy hx
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  have hu := (nondeg_contMDiff_apply g h.smooth k.smooth).mdifferentiable (by simp) z
  have ha := h.scalar.mdifferentiable (by simp) z
  have hb := k.scalar.mdifferentiable (by simp) z
  change mvfderiv IN f z v = (0:ℝ)
  unfold f
  erw [mvfderiv_add hu (ha.mul hb),mvfderiv_mul ha hb]
  simp only [FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  rw [g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    (h.smooth.mdifferentiable (by simp) z) (k.smooth.mdifferentiable (by simp) z) v,
    h.cov z (hs hz),k.cov z (ht hz),h.dif z (hs hz),k.dif z (ht hz)]
  simp only [map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  rw [g.apply_comm z (vec s z) v]
  ring

theorem add (h : Parallel g U s) (k : Parallel g U t) : Parallel g U (s+t) where
  smooth := h.smooth.add_section k.smooth
  scalar := h.scalar.add k.scalar
  cov z hz w := by
    change g.leviCivitaConnection (vec s + vec t) z w = -(num s z + num t z) • w
    rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
      (h.smooth.mdifferentiable (by simp) z) (k.smooth.mdifferentiable (by simp) z)]
    simp [h.cov z hz,k.cov z hz,add_smul,add_comm]
  dif z hz w := by
    exact (DFunLike.congr_fun (mvfderiv_add (h.scalar.mdifferentiable (by simp) z)
      (k.scalar.mdifferentiable (by simp) z)) w).trans
        ((congrArg₂ (· + ·) (h.dif z hz w) (k.dif z hz w)).trans (map_add (g z w) _ _).symm)

theorem smul (h : Parallel g U s) (a : ℝ) : Parallel g U (a • s) where
  smooth := (contMDiff_const (c := a)).smul_section h.smooth
  scalar := (contMDiff_const (c := a)).mul h.scalar
  cov z hz w := by
    change g.leviCivitaConnection (a • vec s) z w = -(a * num s z) • w
    rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.smul_const a
      (h.smooth.mdifferentiable (by simp) z)]
    simp [h.cov z hz,smul_smul]
  dif z hz w := by
    change mvfderiv IN ((fun _ => a) * num s) z w = g z w (a • vec s z)
    rw [mvfderiv_mul mdifferentiableAt_const (h.scalar.mdifferentiable (by simp) z)]
    simp [mvfderiv_const,h.dif z hz]

end Parallel

/-- A frame defined by parallel transport on a connected neighborhood of p. -/
structure Local (g : ContMDiffNondegenerateMetric (I := IN) (M := N)) (p : N) where
  U : Set N
  open_U : IsOpen U
  center : p ∈ U
  P : N → (EN × ℝ) ≃ₗ[ℝ] (EN × ℝ)
  section_eq : ∀ u, ∃ s : N → EN × ℝ, Parallel g U s ∧ ∀ z ∈ U, P z u = s z


/-- A parallel frame of the augmented bundle along the map f. -/
structure Global {M : Type*} [TopologicalSpace M] (f : M → N) (b : FlatForm (EN × ℝ)) where
  P : M → (EN × ℝ) ≃ₗ[ℝ] (EN × ℝ)
  metric : ∀ x u v, (fibre g (f x)).B (P x u) (P x v) = b.B u v
  local_section : ∀ x u, ∃ U : Set N, U ∈ 𝓝 (f x) ∧ ∃ s : N → EN × ℝ,
    Parallel g U s ∧ ∀ᶠ y in 𝓝 x, P y u = s (f y)

end HarnackFlows.Lorentz
