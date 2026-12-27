import HarnackFlows.Geometry.QuadricLift

/-!
# The Gauss map of the original motion in §4

X is the original immersion, Z its unit normal, and f the positive
expansion rate. In a common vector space the fundamental form pairs
dZ with dX. Its positivity implies that Z is a spacelike immersion, even
before passing to intrinsic coordinates on the target.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

namespace FlatForm

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem tangent_range (b : FlatForm A) {U : Type*}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (hd : Module.finrank ℝ A = Module.finrank ℝ U + 2)
    (L : U →ₗ[ℝ] A) (hi : Injective L) {X Z : A}
    (hx : b.B X X ^ 2 = 1) (hz : b.B Z Z ^ 2 = 1) (ho : b.B Z X = 0)
    (ht : ∀ u, b.B (L u) X = 0) (hn : ∀ u, b.B (L u) Z = 0)
    (w : A) (hw : b.B w X = 0) (hw' : b.B w Z = 0) :
    ∃ u, L u = w := by
  let F : U × ℝ →ₗ[ℝ] A := L.coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight Z)
  have he (u : U) (t : ℝ) : F (u,t) = L u + t • Z := rfl
  have ha (u : U) (t : ℝ) : b.B (F (u,t)) Z * b.B Z Z = t := by
    simp only [he, map_add, map_smul, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, hn, zero_add]
    linear_combination t * hz
  have hf : Injective F := by
    rintro ⟨u,t⟩ ⟨v,s⟩ hv
    have h := (ha u t).symm.trans ((congrArg (fun r => b.B r Z * b.B Z Z) hv).trans (ha v s))
    subst s
    rw [he, he] at hv
    exact Prod.ext (hi (add_right_cancel hv)) rfl
  let α := b.B X X • (b.B X).toLinearMap
  have hα (u : U × ℝ) : α (F u) = 0 := by
    obtain ⟨v,s⟩ := u
    change b.B X X * b.B X (F (v,s)) = _
    rw [he, map_add, map_smul, b.symm X (L v), ht, b.symm X Z, ho, smul_zero, add_zero, mul_zero]
  have hα' : α X = 1 := (sq _).symm.trans hx
  obtain ⟨P, hp, _⟩ := exists_tanProj (by simp [hd, Module.finrank_prod, Nat.add_assoc])
    F hf X α hα hα'
  have h := hp w
  have haw : α w = 0 := by change b.B X X * b.B X w = _; rw [b.symm X w, hw, mul_zero]
  rw [haw, zero_smul, add_zero] at h
  have hc := ha (P w).1 (P w).2
  rw [Prod.mk.eta, ← h, hw', zero_mul] at hc
  refine ⟨(P w).1, ?_⟩
  have k := he (P w).1 (P w).2
  rw [Prod.mk.eta, ← h, ← hc, zero_smul, add_zero] at k
  exact k.symm

end FlatForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- A smooth family of strictly convex spacelike hypersurfaces in a unit
quadric. No dual metric, velocity or curvature data are prescribed. -/
structure QuadricMotion (b : FlatForm A) where
  T : ℝ
  hT : 0 < T
  dim : Module.finrank ℝ A = Module.finrank ℝ E + 2
  σ : ℝ
  τ : ℝ
  hσ : σ ^ 2 = 1
  hτ : τ ^ 2 = 1
  X : M × ℝ → A
  Z : M × ℝ → A
  f : M → ℝ → ℝ
  hX : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T → ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,A) ∞ X q
  hZ : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T → ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,A) ∞ Z q
  hf : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T →
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun r => f r.1 r.2) q
  nonzero : ∀ y t, t ∈ Ioo 0 T → f y t ≠ 0
  position : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T → b.B (X q) (X q) = σ
  unit : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T → b.B (Z q) (Z q) = τ
  orthogonal : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T → b.B (Z q) (X q) = 0
  normal : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T → ∀ v : TangentSpace I q.1,
    b.B (mvfderiv (I.prod 𝓘(ℝ)) X q (v,(0 : ℝ))) (Z q) = 0
  spacelike : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T → ∀ v : TangentSpace I q.1, v ≠ 0 →
    0 < b.B (mvfderiv (I.prod 𝓘(ℝ)) X q (v,(0 : ℝ))) (mvfderiv (I.prod 𝓘(ℝ)) X q (v,(0 : ℝ)))
  convex : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T → ∀ v : TangentSpace I q.1, v ≠ 0 →
    0 < b.B (mvfderiv (I.prod 𝓘(ℝ)) Z q (v,(0 : ℝ))) (mvfderiv (I.prod 𝓘(ℝ)) X q (v,(0 : ℝ)))

namespace QuadricMotion

variable {I M} {b : FlatForm A} (D : QuadricMotion I M b)

/-- Differential in the original spatial variables. -/
def spatial (I : ModelWithCorners ℝ E H) (X : M × ℝ → A) (q : M × ℝ) :
    TangentSpace I q.1 →L[ℝ] A :=
  (mvfderiv (I.prod 𝓘(ℝ)) X q).comp
    ((ContinuousLinearMap.id ℝ (TangentSpace I q.1)).prod
      (0 : TangentSpace I q.1 →L[ℝ] TangentSpace 𝓘(ℝ) q.2))

abbrev dX := spatial I D.X
abbrev dZ := spatial I D.Z

/-- Equation (4.3) with signed speed −f. -/
def Evolves : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 D.T →
    mvfderiv (I.prod 𝓘(ℝ)) D.X q (dtField I q) = (D.τ * D.f q.1 q.2) • D.Z q

variable {q : M × ℝ}

section
omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ A]

theorem near (hq : q.2 ∈ Ioo 0 D.T) : ∀ᶠ r : M × ℝ in 𝓝 q, r.2 ∈ Ioo 0 D.T :=
  continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hq)

private theorem deriv_unit {X : M × ℝ → A} {a : ℝ}
    (hX : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,A) ∞ X q)
    (h : ∀ᶠ r in 𝓝 q, b.B (X r) (X r) = a) (v : TangentSpace I q.1) :
    b.B (spatial I X q v) (X q) = 0 := by
  have hh := hX.mdifferentiableAt (by simp)
  have he : (fun r => b.B (X r) (X r)) =ᶠ[𝓝 q] fun _ => a := h
  have hd := b.deriv_pair hh hh (v, (0 : ℝ))
  rw [he.mvfderiv_eq, mvfderiv_const, b.symm (X q)] at hd
  change 0 = b.B (spatial I X q v) (X q) + b.B (spatial I X q v) (X q) at hd
  linarith

theorem dX_orthogonal (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    b.B (D.dX q v) (D.X q) = 0 :=
  deriv_unit (D.hX q hq) ((D.near hq).mono D.position) v

theorem dZ_orthogonal (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    b.B (D.dZ q v) (D.Z q) = 0 :=
  deriv_unit (D.hZ q hq) ((D.near hq).mono D.unit) v

theorem dZ_normal (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    b.B (D.dZ q v) (D.X q) = 0 := by
  have he : (fun r => b.B (D.Z r) (D.X r)) =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
    (D.near hq).mono D.orthogonal
  have hd := b.deriv_pair ((D.hZ q hq).mdifferentiableAt (by simp))
    ((D.hX q hq).mdifferentiableAt (by simp)) (v, (0 : ℝ))
  rw [he.mvfderiv_eq, mvfderiv_const, b.symm (D.Z q), D.normal q hq v, add_zero] at hd
  exact hd.symm

theorem dX_injective (hq : q.2 ∈ Ioo 0 D.T) : Injective (D.dX q) := by
  refine injective_iff_map_eq_zero _ |>.mpr ?_
  intro v hv
  by_contra hn
  have hh : 0 < b.B (D.dX q v) (D.dX q v) := D.spacelike q hq v hn
  rw [hv, map_zero (b.B 0)] at hh
  exact lt_irrefl _ hh

theorem dZ_injective (hq : q.2 ∈ Ioo 0 D.T) : Injective (D.dZ q) := by
  refine injective_iff_map_eq_zero _ |>.mpr ?_
  intro v hv
  by_contra hn
  have hh : 0 < b.B (D.dZ q v) (D.dX q v) := D.convex q hq v hn
  rw [hv, map_zero] at hh
  exact lt_irrefl _ hh

end

omit [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
theorem dZ_pos (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) (hv : v ≠ 0) :
    0 < b.B (D.dZ q v) (D.dZ q v) := by
  have hd : Module.finrank ℝ A = Module.finrank ℝ (TangentSpace I q.1) + 2 := D.dim
  obtain ⟨w, hw⟩ := b.tangent_range hd (D.dX q).toLinearMap (D.dX_injective hq)
    (X := D.X q) (Z := D.Z q) (by rw [D.position q hq, D.hσ]) (by rw [D.unit q hq, D.hτ])
    (D.orthogonal q hq) (D.dX_orthogonal hq) (D.normal q hq)
    (D.dZ q v) (D.dZ_normal hq v) (D.dZ_orthogonal hq v)
  change D.dX q w = D.dZ q v at hw
  rw [← hw]
  refine D.spacelike q hq w ?_
  intro he
  rw [he, map_zero] at hw
  exact hv (D.dZ_injective hq (hw.symm.trans (map_zero _).symm))

end QuadricMotion
end HarnackFlows

