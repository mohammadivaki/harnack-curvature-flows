import HarnackFlows.Geometry.Quadric
import HarnackFlows.Geometry.UnitWeight
import HarnackFlows.Harnack.MainTheorems
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Constant metrics of either signature

The Koszul formula on constant fields determines the connection. In
particular, the position vector has covariant derivative equal to the
differential of the immersion, and the curvature tensor vanishes.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.FlatForm

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (b : FlatForm A)

/-- A constant nondegenerate symmetric form on the model vector space. -/
def metric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ,A)) (M := A) where
  toContMDiffSection := ⟨fun _ => b.B, by
    intro x
    refine contMDiffAt_bilinearField_of_apply₂ (V := (TangentSpace 𝓘(ℝ,A) : A → Type _)) ?_
    intro V W hV hW
    have hv : ContDiffAt ℝ ∞ (fun z => (V z : A)) x :=
      contMDiffAt_vectorSpace_iff_contDiffAt.mp hV
    have hw : ContDiffAt ℝ ∞ (fun z => (W z : A)) x :=
      contMDiffAt_vectorSpace_iff_contDiffAt.mp hW
    exact ((b.B.contDiff.contDiffAt.comp x hv).clm_apply hw).contMDiffAt⟩
  symm _ := ⟨b.symm⟩
  nondegenerate _ := by
    constructor
    · exact b.nondeg
    · exact fun v h => b.nondeg v fun w => (b.symm v w).trans (h w)

theorem metric_apply (z v w : A) : b.metric z v w = b.B v w := rfl

def field (u : A) : ∀ z : A, TangentSpace 𝓘(ℝ,A) z := fun _ => u

omit [FiniteDimensional ℝ A] in
theorem field_smooth (u : A) : CMDiff ∞ (T% (field u)) :=
  fun _ => contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const

theorem const_cov (v z : A) : b.metric.leviCivitaConnection (field v) z = 0 := by
  apply ContinuousLinearMap.ext
  intro (u : A)
  apply b.nondeg
  intro w
  have hc := fun a : A => (field_smooth a).mdifferentiable (by simp) z
  have h := b.metric.isLeviCivitaConnection_leviCivitaConnection.two_apply_eq_koszul
    (hc u) (hc v) (hc w)
  have h₀ (a c : A) :
      mvfderiv 𝓘(ℝ,A) (fun y => b.metric y (field a y) (field c y)) z = 0 :=
    mvfderiv_const (I := 𝓘(ℝ,A)) (c := b.B a c)
  have hbr (a c : A) : mlieBracket 𝓘(ℝ,A) (field a) (field c) z = 0 :=
    mlieBracket_const_model_space a c z
  simp only [b.metric.koszul_apply, h₀, hbr] at h
  simp only [map_zero, FunLike.coe_zero, Pi.zero_apply, sub_zero, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

theorem flat : IsFlatMetric b.metric := by
  intro z (u : A) (v : A) (w : A) (a : A)
  have := nondegLCContMDiff b.metric
  have : IsManifold 𝓘(ℝ,A) (minSmoothness ℝ 2) A := IsManifold.of_le (n := ∞) (by simp)
  unfold nondegRm
  change b.metric z (b.metric.leviCivitaConnection.curvatureTensor z
    (field u z) (field v z) (field w z)) a = 0
  rw [b.metric.leviCivitaConnection.curvatureTensor_apply z (field_smooth u) (field_smooth v)
    (field_smooth w), curvatureOperator_apply]
  have hz : b.metric.leviCivitaConnection (fun _ => 0) z = 0 := b.const_cov 0 z
  simp only [b.const_cov, hz, FunLike.coe_zero, Pi.zero_apply, sub_self, map_zero]
  rfl

theorem christoffel_zero (z : A) :
    christoffelMap (Module.finBasis ℝ A)
      (b.metric.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt A (TangentSpace 𝓘(ℝ,A)) z).baseSet)) z = 0 := by
  ext v u
  rw [christoffelMap_model_space]
  exact DFunLike.congr_fun (b.const_cov v z) u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Covariant differentiation in the affine model, including Minkowski space. -/
theorem along {x : M → A} {S : ∀ q : M, TangentSpace 𝓘(ℝ,A) (x q)}
    {p : M} (h : MDifferentiableAt I 𝓘(ℝ,A).tangent
      (fun q => TotalSpace.mk' A (x q) (S q)) p) (v : TangentSpace I p) :
    b.metric.leviCivitaConnection.alongMap I x S p v =
      mfderiv I 𝓘(ℝ,A) (fun q => (S q : A)) p v := by
  rw [alongMap_apply_of_mem_baseSet _ h (FiberBundle.mem_baseSet_trivializationAt' (x p))]
  simp only [b.christoffel_zero, TangentBundle.symmL_model_space, sectionCoord_model_space]
  refine Eq.trans ?_ ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := I)
    (fun q => (S q : A)) p v).trans (NormedSpace.fromTangentSpace_apply _ _))
  erw [zero_apply, add_zero]
  exact one_apply_eq_self (F := A →L[ℝ] A) _

/-- A parallel field in the constant metric is constant in the model space. -/
theorem parallel_const {γ : ℝ → A} {S : ∀ r, TangentSpace 𝓘(ℝ,A) (γ r)} {U : Set ℝ}
    (ho : IsOpen U) (hc : IsPreconnected U)
    (hp : ∀ r ∈ U, Transport.ParallelAt b.metric γ S r)
    {r t : ℝ} (hr : r ∈ U) (ht : t ∈ U) : (S r : A) = S t := by
  apply ho.is_const_of_deriv_eq_zero hc (f := fun s => (S s : A)) _ _ hr ht
  · intro s hs
    have h := (hp s hs).1
    rw [mdifferentiableAt_totalSpace_iff] at h
    apply DifferentiableAt.differentiableWithinAt
    apply mdifferentiableAt_iff_differentiableAt.mp
    simpa [trivializationAt_model_space_apply] using h.2
  · intro s hs
    have h := hp s hs
    have hd := b.along h.1 1
    have he : mvfderiv 𝓘(ℝ) (fun u => (S u : A)) s 1 = 0 :=
      hd.symm.trans h.2
    erw [mvfderiv_apply_one_eq_deriv (fun u => (S u : A)) s] at he
    exact he

/-- A smooth positive function on the directions, given locally by
smooth extensions in the ambient space, defines an admissible weight. -/
def directionWeight (ψ : A → ℝ)
    (hp : ∀ u, |b.B u u| = 1 → 0 < ψ u)
    (hs : ∀ u, |b.B u u| = 1 → ∃ χ : A → ℝ, ContDiffAt ℝ ∞ χ u ∧
      ∀ᶠ v in 𝓝 u, |b.B v v| = 1 → ψ v = χ v) :
    UnitWeight b.metric where
  value w := ψ w.2
  pos w hw := hp _ hw
  smooth w hw := by
    obtain ⟨χ, hh, he⟩ := hs _ hw
    have hπ : ContMDiffAt 𝓘(ℝ,A).tangent 𝓘(ℝ,A) ∞
        (fun v : TangentBundle 𝓘(ℝ,A) A => (v.2 : A)) w := by
      have h := (contMDiffAt_totalSpace_iff.mp
        (contMDiffAt_id (I := 𝓘(ℝ,A).tangent) (n := ∞) (x := w))).2
      simpa only [id_eq, trivializationAt_model_space_apply] using h
    refine ⟨fun v => χ v.2, hh.contMDiffAt.comp w hπ, ?_⟩
    exact hπ.continuousAt.eventually he
  invariant γ S U ho hc hS _ _ hr _ ht := congrArg ψ (b.parallel_const ho hc hS hr ht)

section Models

open scoped InnerProductSpace

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Euclidean ambient scalar product. -/
def euclidean : FlatForm V where
  B := innerSL ℝ
  symm v w := real_inner_comm w v
  nondeg v h := (inner_self_eq_zero (𝕜 := ℝ)).mp (h v)

def lorentzForm : (ℝ × V) →L[ℝ] (ℝ × V) →L[ℝ] ℝ :=
  let p := ContinuousLinearMap.fst ℝ ℝ V
  let q := ContinuousLinearMap.snd ℝ ℝ V
  let a : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  (-(ContinuousLinearMap.mul ℝ ℝ).bilinearComp p p) + a.bilinearComp q q

theorem lorentzForm_apply (v w : ℝ × V) :
    lorentzForm V v w = -(v.1 * w.1) + ⟪v.2,w.2⟫_ℝ := rfl

/-- The Minkowski ambient scalar product with time coordinate first. -/
def minkowski : FlatForm (ℝ × V) where
  B := lorentzForm V
  symm v w := by rw [lorentzForm_apply, lorentzForm_apply, mul_comm, real_inner_comm]
  nondeg v hv := by
    have ha := hv (1,0)
    have hb := hv (0,v.2)
    simp only [lorentzForm_apply, mul_one, inner_zero_right, add_zero, neg_eq_zero] at ha
    simp only [lorentzForm_apply, mul_zero, neg_zero, zero_add, inner_self_eq_zero] at hb
    exact Prod.ext ha hb

end Models

end HarnackFlows.FlatForm
