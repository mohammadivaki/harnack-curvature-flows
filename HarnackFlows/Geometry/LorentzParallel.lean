import HarnackFlows.Harnack.PrincipalEvolution
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Flat

/-!
# Parallel sections for the constant curvature one model

The connection on the direct sum of the tangent bundle and a trivial
line is the ambient derivative written in the tangent and radial directions.
The torsion and the curvature identity of the metric cancel its curvature.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N]
  (g : ContMDiffNondegenerateMetric (I := I) (M := N))

namespace Lorentz

local notation "RadialBundle" => (TangentSpace I : N → Type _) ×ᵇ (Bundle.Trivial N ℝ)

private def twist (x : N) : RadialBundle x →L[ℝ] TangentSpace I x →L[ℝ] RadialBundle x :=
  LinearMap.toContinuousLinearMap {
    toFun := fun s => (s.2 • ContinuousLinearMap.id ℝ (TangentSpace I x)).prod (-(g x s.1))
    map_add' := by
      intro s u
      ext w <;> simp [add_smul,add_comm]
    map_smul' := by
      intro a s
      ext w <;> simp [smul_smul]
  }

/-- Differentiate the two components and add the contributions of the moving normal. -/
def connection : CovariantDerivative I (E × ℝ) RadialBundle :=
  (g.leviCivitaConnection.prod (CovariantDerivative.trivial ℝ)).addOneForm (twist g)

omit [T2Space N] in
theorem connection_apply (s : ∀ x, RadialBundle x) (x : N) (w : TangentSpace I x) :
    connection g s x w =
      (g.leviCivitaConnection (fun y => (s y).1) x w + (s x).2 • w,
       mvfderiv I (fun y => (s y).2) x w - g x (s x).1 w) := rfl

omit [FiniteDimensional ℝ E] [T2Space N] in
private theorem components {s : ∀ x, RadialBundle x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ,E × ℝ)) ∞ (fun x => TotalSpace.mk' (E × ℝ) (E := RadialBundle) x (s x))) :
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (s x).1) ∧
      ContMDiff I 𝓘(ℝ) ∞ (fun x => (s x).2) := by
  constructor
  · intro x
    exact (Bundle.contMDiffAt_section_prod_iff.mp (hs x)).1
  · intro x
    exact (Trivial.contMDiffAt_mk_iff.mp
      (Bundle.contMDiffAt_section_prod_iff.mp (hs x)).2).2

omit [FiniteDimensional ℝ E] [T2Space N] in
private theorem field_deriv_smooth {X : ∀ x : N, TangentSpace I x} {f : N → ℝ}
    (hX : CMDiff ∞ (T% X)) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => mvfderiv I f x (X x)) :=
  (hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hX

instance smooth : ContMDiffCovariantDerivative (connection g) ∞ where
  contMDiff.contMDiff {s} hs := by
    have := nondegLCContMDiff g
    rw [contMDiffOn_univ] at hs ⊢
    obtain ⟨hY,hf⟩ := components (s := s) (by simpa using hs)
    refine (TauCeti.Manifold.contMDiff_hom_iff _).mpr fun X hX x => ?_
    apply Bundle.contMDiffAt_section_prod_iff.mpr
    constructor
    · exact ((g.leviCivitaConnection.contMDiff_apply hX (by simpa using hY)).add_section
        (hf.smul_section hX)) x
    · apply Trivial.contMDiffAt_mk_iff.mpr
      exact ⟨contMDiffAt_id,((field_deriv_smooth hX hf).sub (nondeg_contMDiff_apply g hY hX)) x⟩

variable {X Y Z : ∀ x : N, TangentSpace I x} {f : N → ℝ}

omit [T2Space N] in
private theorem tangent_next (x : N) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y => g.leviCivitaConnection Z y (Y y) + f y • Y y) x u =
    g.leviCivitaConnection (fun y => g.leviCivitaConnection Z y (Y y)) x u +
      (f x • g.leviCivitaConnection Y x u + mvfderiv I f x u • Y x) := by
  have := nondegLCContMDiff g
  have hs : CMDiff ∞ (T% (fun y => g.leviCivitaConnection Z y (Y y))) :=
    g.leviCivitaConnection.contMDiff_apply hY (by simpa using hZ)
  have h := DFunLike.congr_fun (g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
    (hs.mdifferentiable (by simp) x) ((hf.smul_section hY).mdifferentiable (by simp) x)
    (mem_univ _)) u
  rw [FunLike.coe_add, Pi.add_apply] at h
  rw [← g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz_apply
      (hY.mdifferentiable (by simp) x) (hf.mdifferentiable (by simp) x) u (mem_univ _)]
  exact h

omit [T2Space N] in
private theorem scalar_next (x : N) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (u : TangentSpace I x) :
    mvfderiv I (fun y => mvfderiv I f y (Y y) - g y (Z y) (Y y)) x u =
    mvfderiv I (fun y => mvfderiv I f y (Y y)) x u -
      (g x (g.leviCivitaConnection Z x u) (Y x) + g x (Z x) (g.leviCivitaConnection Y x u)) := by
  rw [mvfderiv_fun_sub ((field_deriv_smooth hY hf).mdifferentiable (by simp) x)
    ((nondeg_contMDiff_apply g hZ hY).mdifferentiable (by simp) x), FunLike.coe_sub, Pi.sub_apply,
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      (hZ.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x) u]

private theorem curvature_op (hc : HasConstSectCurv g 1) (x : N)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    (connection g).curvatureOperator X Y (fun q => (Z q, f q)) x = 0 := by
  have := nondegLCContMDiff g
  have : IsManifold I (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  have ht := g.leviCivitaConnection.torsion_eq_zero_iff.mp
    g.isLeviCivitaConnection_leviCivitaConnection.torsion
    (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  have he := mvfderiv_mlieBracket (hf x) (by simp)
    (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  rw [curvatureOperator_apply]
  simp only [connection_apply, Prod.mk_sub_mk]
  apply Prod.ext
  · simp only [Prod.fst_zero, tangent_next g x hY hZ hf, tangent_next g x hX hZ hf]
    apply (g.nondegenerate x).1
    intro w
    change g x _ w = 0
    have h := hc x (X x) (Y x) (Z x) w
    unfold nondegRm at h
    rw [g.leviCivitaConnection.curvatureTensor_apply x hX hY hZ, curvatureOperator_apply] at h
    have tors := congrArg (fun z => g x z w) ht
    simp only [map_add, map_sub, map_smul, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add,
      Pi.add_apply, FunLike.coe_sub, Pi.sub_apply, smul_eq_mul, g.apply_comm x (Z x) (Y x),
      g.apply_comm x (Z x) (X x)] at h tors ⊢
    linear_combination h + f x * tors
  · simp only [Prod.snd_zero, scalar_next g x hY hZ hf, scalar_next g x hX hZ hf]
    rw [he, ← ht]
    simp only [map_add, map_sub, map_smul, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add,
      Pi.add_apply, smul_eq_mul, g.apply_comm x (Y x) (X x)]
    ring

/-- The tangent and radial parts of the curvature both vanish. -/
theorem flat (hc : HasConstSectCurv g 1) (x : N) : (connection g).curvatureTensor x = 0 := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  obtain ⟨X,hX,rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y,hY,rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨s,hs,rfl⟩ := exists_contMDiff_section_eq I (E × ℝ)
    (V := RadialBundle) (x := x) ∞ w
  rw [(connection g).curvatureTensor_apply x hX hY hs]
  obtain ⟨hZ,hf⟩ := components hs
  exact curvature_op g hc x hX hY hZ hf

end Lorentz

variable {g} [I.Boundaryless]

/-- Every tangent vector and radial coefficient extend to a local parallel section. -/
theorem HasConstSectCurv.parallel (hc : HasConstSectCurv g 1) (p : N)
    (v : TangentSpace I p) (a : ℝ) :
    ∃ (Y : ∀ q : N, TangentSpace I q) (f : N → ℝ),
      CMDiff ∞ (T% Y) ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧ Y p = v ∧ f p = a ∧
      ∀ᶠ q in 𝓝 p, ∀ w : TangentSpace I q,
        g.leviCivitaConnection Y q w = -(f q) • w ∧ mvfderiv I f q w = g q w (Y q) := by
  obtain ⟨s,hs,he,hp⟩ :=
    (Lorentz.connection g).exists_contMDiff_apply_eq_and_eventually_cov_eq_zero
      (x₀ := p) (Eventually.of_forall (Lorentz.flat g hc)) (v,a)
  obtain ⟨hY,hf⟩ := Lorentz.components hs
  refine ⟨fun q => (s q).1, fun q => (s q).2, hY, hf, congrArg Prod.fst he, congrArg Prod.snd he, ?_⟩
  filter_upwards [hp] with q hq
  intro w
  have h := DFunLike.congr_fun hq w
  rw [Lorentz.connection_apply, FunLike.coe_zero, Pi.zero_apply] at h
  exact ⟨(eq_neg_of_add_eq_zero_left (congrArg Prod.fst h)).trans (neg_smul _ _).symm,
    (sub_eq_zero.mp (congrArg Prod.snd h)).trans (g.apply_comm q _ _)⟩

end HarnackFlows
