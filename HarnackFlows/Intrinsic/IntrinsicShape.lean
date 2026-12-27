import HarnackFlows.Intrinsic.IntegrableGauss

/-!
# Rigidity and the Codazzi equation on a single slice

For a fixed isometric immersion, (3.7) follows by inverting the
contracted Gauss equation. This direction of the integrability
criterion does not involve any evolution or time regularity.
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


variable [T2Space M] {b : Metric I M} {x : M} {t : ℝ} {y : M}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {e : Module.Basis (Fin 3) ℝ (TangentSpace I x)}

/-- Equation (3.7) of Bryan, Ivaki and Scheuer, *Negatively Curved
Three-Manifolds*. -/
theorem eq_O_of_adjugate (ho : IsOrthonormal g e)
    (A : Module.End ℝ (TangentSpace I x))
    (ha : 0 < LinearMap.det A)
    (he : einstein g e = (LinearMap.toMatrix e e A).adjugate) : A = O g x := by
  apply (LinearMap.toMatrix e e).injective
  rw [matrix_O ho, he, Matrix.det_adjugate, Fintype.card_fin,
    show 3 - 1 = (2 : ℕ) from rfl, LinearMap.det_toMatrix, Real.sqrt_sq ha.le]
  let B := LinearMap.toMatrix e e A
  have hh : IsUnit B.adjugate.det := by
    rw [Matrix.det_adjugate, LinearMap.det_toMatrix]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha.ne')
  calc
    B = B * (B.adjugate * B.adjugate⁻¹) := by rw [Matrix.mul_nonsing_inv _ hh, Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
      unfold B
      rw [LinearMap.det_toMatrix]

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {η : Minkowski L}

theorem Immersion.Normal.eq_O {d : Immersion b t η} (n : d.Normal)
    (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T)
    (hy : y ∈ d.U) (hp : n.Positive y) : n.A y = O (b.g t) y := by
  obtain ⟨e,_,ho,_⟩ := n.principal hd ht hy
  exact eq_O_of_adjugate ho _ (n.det_pos hd ht hy hp)
    (einstein_adjugate ho _ (n.adjoint hy) (n.gauss hd hy))

/-- The Codazzi equation for `O = √(det ℰ) ℰ⁻¹`, with one index raised.
Torsion freeness accounts for the bracket on the right. -/
def IsIntegrable (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ x : M, ∀ X Y : ∀ y : M, TangentSpace I y,
    MDiffAt (T% X) x → MDiffAt (T% Y) x →
    g.leviCivitaConnection (fun y => O g y (Y y)) x (X x) -
      g.leviCivitaConnection (fun y => O g y (X y)) x (Y x) = O g x (mlieBracket I X Y x)

theorem integrable_slice (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T)
    (hn : Negative (b.g t)) (hi : ∀ z, ∃ d : Immersion b t η, z ∈ d.U) :
    IsIntegrable (b.g t) := by
  intro z X Y hX hY
  obtain ⟨d,hz⟩ := hi z
  obtain ⟨n,h⟩ := d.convex_normal hd ht hz hn
  exact Metric.local_codazzi n hd hz (B := O (b.g t))
    (h.mono fun _ hw => n.eq_O hd ht hw.1 hw.2) hX hY

/-- Local isometric immersions into the flat model, for a single metric. -/
def HasLocalIsometries (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (η : Minkowski L) : Prop :=
  ∀ y : M, ∃ (U : Set M) (f : M → L), IsOpen U ∧ y ∈ U ∧
    (∀ z ∈ U, ContMDiffAt I 𝓘(ℝ,L) ∞ f z) ∧
    ∀ z ∈ U, ∀ v w, η.B (mvfderiv I f z v) (mvfderiv I f z w) = g z v w

/-- The forward implication of Theorem 3.3.4 on a fixed metric. Local
isometries suffice for this direction, with no compactness assumption. -/
theorem integrable_of_local_isometries (hd : Module.finrank ℝ E = 3)
    (hp : ∀ z : M, ∀ v : TangentSpace I z, v ≠ 0 → 0 < g z v v)
    (hn : Negative g) (hi : HasLocalIsometries g η) : IsIntegrable g := by
  let c : Metric I M :=
    { T := 2
      g := fun _ => g
      pos := fun _ _ => hp
      smooth := fun _ _ hX hY y t _ =>
        ((nondeg_contMDiff_apply g hX hY).comp contMDiff_fst) (y,t) }
  apply integrable_slice (b := c) (η := η) (t := 1) hd
    (show (1:ℝ) ∈ Ioo 0 2 from ⟨one_pos,by norm_num⟩) hn
  intro z
  obtain ⟨U,f,hu,hz,hs,hg⟩ := hi z
  exact ⟨⟨U,hu,f,hs,hg⟩,hz⟩

end HarnackFlows.CrossCurvature
