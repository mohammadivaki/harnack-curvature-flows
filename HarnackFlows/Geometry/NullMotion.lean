import HarnackFlows.Geometry.NullSlice
import HarnackFlows.Harnack.ExpandingComplete

/-!
# The two null fields of a horoconvex hyperbolic motion

At fixed time we take $L=X+Z$ and $K=X-Z$. In a principal frame the
mixed derivative product is diagonal with entries $1-κ_i^2$.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.QuadricMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : QuadricMotion I M b) {q : M × ℝ} {t : ℝ}

/-- A principal frame in the common ambient vector space. -/
theorem ambient_frame {n : ℕ} (hn : Module.finrank ℝ E = n) (hq : q.2 ∈ Ioo 0 D.T) :
    ∃ (e : Module.Basis (Fin n) ℝ (TangentSpace I q.1)) (κ : Fin n → ℝ),
      (∀ i, 0 < κ i) ∧
      (∀ i j, b.B (D.dX q (e i)) (D.dX q (e j)) = if i = j then 1 else 0) ∧
      (∀ i, D.dZ q (e i) = κ i • D.dX q (e i)) := by
  let G := (D.originalMetric q.2 hq).inner q.1
  obtain ⟨P,hP⟩ := (D.dX q).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (D.dX_injective hq))
  let W := P.comp (D.dZ q).toLinearMap
  have hw (v : TangentSpace I q.1) : D.dX q (W v) = D.dZ q v := by
    have hd : Module.finrank ℝ A = Module.finrank ℝ (TangentSpace I q.1) + 2 := D.dim
    obtain ⟨u,hu⟩ := b.tangent_range hd (D.dX q).toLinearMap (D.dX_injective hq)
      (X := D.X q) (Z := D.Z q) (by rw [D.position q hq,D.hσ]) (by rw [D.unit q hq,D.hτ])
      (D.orthogonal q hq) (D.dX_orthogonal hq) (D.normal q hq) (D.dZ q v)
      (D.dZ_normal hq v) (D.dZ_orthogonal hq v)
    change D.dX q u = D.dZ q v at hu
    have hi : P (D.dX q u) = u := DFunLike.congr_fun hP u
    change D.dX q (P (D.dZ q v)) = _
    rw [← hu,hi]
  have hs (u v : TangentSpace I q.1) : G u v = G v u := b.symm _ _
  have hsym (u v : TangentSpace I q.1) : G (W u) v = G u (W v) := by
    rw [hs]
    change b.B (D.dX q v) (D.dX q (W u)) = b.B (D.dX q u) (D.dX q (W v))
    rw [hw,hw]
    exact D.second_symm hq v u
  have hp (u : TangentSpace I q.1) (hu : u ≠ 0) : 0 < G (W u) u := by
    change 0 < b.B (D.dX q (W u)) (D.dX q u)
    rw [hw]
    exact D.convex q hq u hu
  obtain ⟨e,κ,hκ,ho,he⟩ := HarnackFlows.principal_frame (V := E) hn G W hs
    (D.spacelike q hq) hsym hp
  refine ⟨e,κ,hκ,ho,fun i => ?_⟩
  exact (hw (e i)).symm.trans ((congrArg (D.dX q) (he i)).trans (map_smul _ _ _))

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ A] in
private theorem frame_norm {x : M} {n : ℕ}
    (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (U V : TangentSpace I x →L[ℝ] A) (κ : Fin n → ℝ)
    (ho : ∀ i j, b.B (U (e i)) (U (e j)) = if i = j then 1 else 0)
    (he : ∀ i, V (e i) = κ i • U (e i)) (v : TangentSpace I x) :
    b.B (V v) (V v) = ∑ i, (e.repr v i * κ i)^2 := by
  have hv : V v = ∑ i, (e.repr v i * κ i) • U (e i) := by
    conv_lhs => rw [← e.sum_repr v]
    simp only [map_sum,map_smul,he,smul_smul]
  rw [hv,map_sum b.B,FunLike.coe_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_sum,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,ho,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

theorem horo_norm (hh : D.Horoconvex) (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    b.B (D.dX q v) (D.dX q v) ≤ b.B (D.dZ q v) (D.dZ q v) := by
  obtain ⟨e,κ,_,ho,he⟩ := D.ambient_frame rfl hq
  rw [frame_norm e (D.dX q) (D.dX q) (fun _ => 1) ho (fun i => (one_smul ℝ _).symm),
    frame_norm e (D.dX q) (D.dZ q) κ ho he]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hh q hq (e i) (e.ne_zero i) (κ i) (he i)
  rw [mul_one,mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h)

section

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ A]

private theorem at_slice {x : M} {F : M × ℝ → A}
    (hF : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,A) ∞ F (x,t)) (v : TangentSpace I x) :
    mvfderiv I (fun y => F (y,t)) x v = spatial I F (x,t) v := by
  let c := fun z : M => (z,t)
  have hc : MDifferentiableAt I (I.prod 𝓘(ℝ)) c x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hd : mfderiv I (I.prod 𝓘(ℝ)) c x v = (v,(0:ℝ)) := by
    have h₁ : MDifferentiableAt I I id x := mdifferentiableAt_id
    have h₂ : MDifferentiableAt I 𝓘(ℝ) (fun _ => t) x := mdifferentiableAt_const
    erw [mfderiv_prodMk h₁ h₂, mfderiv_id, mfderiv_const]
    rfl
  change mvfderiv I (F ∘ c) x v = _
  rw [mvfderiv_comp_apply x (hF.mdifferentiableAt (by simp)) hc,hd]
  rfl

private theorem dsum (ht : t ∈ Ioo 0 D.T) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => D.X (y,t) + D.Z (y,t)) x v =
      D.dX (x,t) v + D.dZ (x,t) v := by
  have hx : ContMDiffAt I 𝓘(ℝ,A) ∞ (fun y => D.X (y,t)) x :=
    (D.hX (x,t) ht).comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  have hz : ContMDiffAt I 𝓘(ℝ,A) ∞ (fun y => D.Z (y,t)) x :=
    (D.hZ (x,t) ht).comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  rw [mvfderiv_fun_add (hx.mdifferentiableAt (by simp)) (hz.mdifferentiableAt (by simp)),
    FunLike.coe_add,Pi.add_apply,at_slice (D.hX (x,t) ht),at_slice (D.hZ (x,t) ht)]

private theorem ddiff (ht : t ∈ Ioo 0 D.T) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => D.X (y,t) - D.Z (y,t)) x v =
      D.dX (x,t) v - D.dZ (x,t) v := by
  have hx : ContMDiffAt I 𝓘(ℝ,A) ∞ (fun y => D.X (y,t)) x :=
    (D.hX (x,t) ht).comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  have hz : ContMDiffAt I 𝓘(ℝ,A) ∞ (fun y => D.Z (y,t)) x :=
    (D.hZ (x,t) ht).comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  rw [mvfderiv_fun_sub (hx.mdifferentiableAt (by simp)) (hz.mdifferentiableAt (by simp)),
    FunLike.coe_sub,Pi.sub_apply,at_slice (D.hX (x,t) ht),at_slice (D.hZ (x,t) ht)]

private theorem null_product (ht : t ∈ Ioo 0 D.T) (x : M) (v : TangentSpace I x) :
    b.B (mvfderiv I (fun y => D.X (y,t) + D.Z (y,t)) x v)
        (mvfderiv I (fun y => D.X (y,t) - D.Z (y,t)) x v) =
      b.B (D.dX (x,t) v) (D.dX (x,t) v) - b.B (D.dZ (x,t) v) (D.dZ (x,t) v) := by
  rw [D.dsum ht,D.ddiff ht]
  simp only [map_add,map_sub,FunLike.coe_add,Pi.add_apply,
    b.symm (D.dZ (x,t) v) (D.dX (x,t) v)]
  ring

end

/-- The projective null cone data at any interior time of a horoconvex motion. -/
def nullSlice (hσ : D.σ = -1) (hτ : D.τ = 1) (hh : D.Horoconvex)
    (ht : t ∈ Ioo 0 D.T) : Null.Slice I M b (D.originalMetric t ht) where
  L x := D.X (x,t) + D.Z (x,t)
  K x := D.X (x,t) - D.Z (x,t)
  dim := D.dim
  smL x := ((D.hX (x,t) ht).add (D.hZ (x,t) ht)).comp x
    (contMDiffAt_id.prodMk contMDiffAt_const)
  smK x := ((D.hX (x,t) ht).sub (D.hZ (x,t) ht)).comp x
    (contMDiffAt_id.prodMk contMDiffAt_const)
  LL x := by
    simp only [map_add,FunLike.coe_add,Pi.add_apply,D.position (x,t) ht,D.unit (x,t) ht,
      b.symm (D.X (x,t)) (D.Z (x,t)),D.orthogonal (x,t) ht,hσ,hτ]
    ring
  KK x := by
    simp only [map_sub,FunLike.coe_sub,Pi.sub_apply,D.position (x,t) ht,D.unit (x,t) ht,
      b.symm (D.X (x,t)) (D.Z (x,t)),D.orthogonal (x,t) ht,hσ,hτ]
    ring
  LK x := by
    simp only [map_add,map_sub,FunLike.coe_add,Pi.add_apply,D.position (x,t) ht,
      D.unit (x,t) ht,b.symm (D.X (x,t)) (D.Z (x,t)),D.orthogonal (x,t) ht,hσ,hτ]
    ring
  perp x v := by
    have hn : b.B (D.dX (x,t) v) (D.Z (x,t)) = 0 := D.normal (x,t) ht v
    rw [D.dsum ht]
    simp only [map_add,map_sub,FunLike.coe_add,Pi.add_apply,hn,D.dX_orthogonal (q := (x,t)) ht,
      D.dZ_orthogonal (q := (x,t)) ht,D.dZ_normal (q := (x,t)) ht,sub_zero,add_zero]
  lower x v := by
    rw [D.originalMetric_apply,D.dsum ht]
    by_cases hz : v = 0
    · simp [hz]
    have hp : 0 < b.B (D.dZ (x,t) v) (D.dX (x,t) v) := D.convex (x,t) ht v hz
    have hq := D.dZ_pos (q := (x,t)) ht v hz
    simp only [map_add,FunLike.coe_add,Pi.add_apply,b.symm (D.dX (x,t) v) (D.dZ (x,t) v)]
    linarith
  sign x v := by
    rw [D.null_product ht]
    exact sub_nonpos.mpr (D.horo_norm hh (q := (x,t)) ht v)

/-- Vanishing of the mixed derivative product forces each principal
curvature to equal one. -/
theorem dZ_eq_dX_of_null (hσ : D.σ = -1) (hτ : D.τ = 1) (hh : D.Horoconvex)
    (ht : t ∈ Ioo 0 D.T)
    (hz : ∀ x (v : TangentSpace I x),
      b.B (mvfderiv I (D.nullSlice hσ hτ hh ht).L x v)
        (mvfderiv I (D.nullSlice hσ hτ hh ht).K x v) = 0)
    (x : M) (v : TangentSpace I x) : D.dZ (x,t) v = D.dX (x,t) v := by
  obtain ⟨e,κ,hκ,ho,he⟩ := D.ambient_frame (q := (x,t)) rfl ht
  have heq : (D.dZ (x,t)).toLinearMap = (D.dX (x,t)).toLinearMap := by
    refine e.ext fun i => ?_
    have h := (D.null_product ht x (e i)).symm.trans (hz x (e i))
    simp only [he,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,ho,ite_true] at h
    have hi : κ i = 1 := by nlinarith [hκ i]
    change D.dZ (x,t) (e i) = D.dX (x,t) (e i)
    rw [he,hi,one_smul]
  exact DFunLike.congr_fun heq v

end HarnackFlows.QuadricMotion
