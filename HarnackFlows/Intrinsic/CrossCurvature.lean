import HarnackFlows.Intrinsic.Einstein

/-!
# Cross curvature flow, equation (6.1)

A compact boundaryless three-manifold with negative sectional curvature
carries a smooth solution of cross curvature flow. Assume that at each
positive time its metric admits local isometric immersions into Minkowski
space. We need no choice of compatible parametrizations.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open Evaluation
open scoped Matrix


open scoped RealInnerProductSpace

/-- Time is the first coordinate in Minkowski space. -/
abbrev Lorentz4 := ℝ × EuclideanSpace ℝ (Fin 3)

def lorentzForm : Lorentz4 →L[ℝ] Lorentz4 →L[ℝ] ℝ :=
  let p := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let q := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ
  (-(ContinuousLinearMap.mul ℝ ℝ).bilinearComp p p) + a.bilinearComp q q

lemma lorentzForm_apply (v w : Lorentz4) :
    lorentzForm v w = -(v.1 * w.1) + ⟪v.2,w.2⟫ := rfl

/-- The standard model of signature `(3,1)`. -/
def minkowski : Minkowski Lorentz4 where
  B := lorentzForm
  symm v w := by rw [lorentzForm_apply, lorentzForm_apply, mul_comm, real_inner_comm]
  nondeg v hv := by
    have ha := hv (1,0)
    have hb := hv (0,v.2)
    simp only [lorentzForm_apply, mul_one, inner_zero_right, add_zero, neg_eq_zero] at ha
    simp only [lorentzForm_apply, mul_zero, neg_zero, zero_add, inner_self_eq_zero] at hb
    exact Prod.ext ha hb
  dimension := by simp [Lorentz4, Module.finrank_prod]
  timelike := ⟨(1,0),by simp [lorentzForm_apply]⟩

variable [T2Space M] {T : ℝ} {g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M)}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {η : Minkowski L} {b : Metric I M}

/-- At each positive time the scalar defining (6.1) is positive and is
computed in any orthonormal frame. -/
theorem rootDet_spec_open (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T)
    (hi : LocallyEmbeddable b η) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 b.T) :
    0 < rootDet (b.g t) x ∧
    (∃ e : Module.Basis (Fin 3) ℝ (TangentSpace I x), IsOrthonormal (b.g t) e) ∧
    (∀ e : Module.Basis (Fin 3) ℝ (TangentSpace I x), IsOrthonormal (b.g t) e →
      rootDet (b.g t) x = Real.sqrt (einstein (b.g t) e).det) := by
  let s := Metric.shape hd hf hi
  have he : rootDet (b.g t) x = s.speed x t := s.rootDet_eq hd ht x
  rw [he]
  exact ⟨s.det_pos t ht x, s.exists_basis hd ht x, fun _ ho => s.sqrt_det ht ho⟩

/-- Specialization to metrics smooth through the initial time. -/
theorem rootDet_spec (hd : Module.finrank ℝ E = 3)
    (hg : RegularMetric g T) (hf : IsCrossCurvatureFlow g T)
    (hi : LocallyEmbeddable hg.interior minkowski) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 < rootDet (g t) x ∧
    (∃ e : Module.Basis (Fin 3) ℝ (TangentSpace I x), IsOrthonormal (g t) e) ∧
    (∀ e : Module.Basis (Fin 3) ℝ (TangentSpace I x), IsOrthonormal (g t) e →
      rootDet (g t) x = Real.sqrt (einstein (g t) e).det) :=
  rootDet_spec_open (b := hg.interior) hd hf hi x ht

set_option maxHeartbeats 600000 in
/-- Equation (6.1) in the paper. The inputs are smoothness, the intrinsic
flow equation with negative sectional curvature, and local isometric
embeddability of the individual time slices. -/
theorem eq_6_1_intrinsic_open [CompactSpace M] [BoundarylessManifold I M]
    (hd : Module.finrank ℝ E = 3) (hf : IsCrossCurvatureFlow b.g b.T)
    (hi : LocallyEmbeddable b η) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 b.T)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (ho : IsOrthonormal (b.g t) e) :
    0 ≤ deriv (fun r => rootDet (b.g r) x) t -
      1 / rootDet (b.g t) x * contract (einstein (b.g t) e)
        (fun i => mvfderiv I (rootDet (b.g t)) x (e i)) +
      3 / (4 * t) * rootDet (b.g t) x :=
  Shape.harnack_einstein (b := b) (x := x) (t := t) (e := e) hd ht ho
    (Metric.shape hd hf hi)

/-- Specialization to metrics smooth through the initial time. -/
theorem eq_6_1_intrinsic [CompactSpace M] [BoundarylessManifold I M]
    (hd : Module.finrank ℝ E = 3) (hg : RegularMetric g T) (hf : IsCrossCurvatureFlow g T)
    (hi : LocallyEmbeddable hg.interior minkowski) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (ho : IsOrthonormal (g t) e) :
    0 ≤ deriv (fun r => rootDet (g r) x) t -
      1 / rootDet (g t) x * contract (einstein (g t) e)
        (fun i => mvfderiv I (rootDet (g t)) x (e i)) +
      3 / (4 * t) * rootDet (g t) x :=
  eq_6_1_intrinsic_open (b := hg.interior) hd hf hi x ht e ho

end HarnackFlows.CrossCurvature
