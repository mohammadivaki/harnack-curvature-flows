import HarnackFlows.Geometry.QuadricMotion

/-!
# Fundamental forms of the polar immersion

Both second fundamental forms on the common parameter manifold coincide.
The proof of symmetry uses the flat ambient derivative and the commutator
of two lifted vector fields. We also construct the affine metric h/f and
the gradient with respect to h.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem smooth_spatial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : M × ℝ} {x : M × ℝ → F} (hx : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,F) ∞ x p)
    {V : ∀ q : M, TangentSpace I q} (hV : CMDiffAt ∞ (T% V) p.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,F) ∞
      (fun r => mvfderiv (I.prod 𝓘(ℝ)) x r (liftField I V r)) p :=
  (hx.contMDiffAt_mvfderiv_apply (p := TotalSpace.mk' (E × ℝ) p (liftField I V p))
    (m := ∞) (by simp)).comp p (contMDiffAt_prodVectorField hV (contMDiff_zeroField_real p.2))

/-- The nondegenerate metric on a slice defined by a smooth definite form.
The sign may vary between different components. -/
def sliceMetric
    (B : ∀ q : M × ℝ, TangentSpace I q.1 →L[ℝ] TangentSpace I q.1 →L[ℝ] ℝ)
    (t : ℝ) (hs : ∀ y v w, B (y,t) v w = B (y,t) w v)
    (hp : ∀ y v, v ≠ 0 → B (y,t) v v ≠ 0)
    (hd : ∀ (y : M) (V W : ∀ z : M, TangentSpace I z),
      CMDiffAt ∞ (T% V) y → CMDiffAt ∞ (T% W) y →
        ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q => B q (V q.1) (W q.1)) (y,t)) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection := ⟨fun y => B (y,t), by
    intro y
    refine contMDiffAt_bilinearField_of_apply₂ (V := (TangentSpace I : M → Type _)) ?_
    intro V W hV hW
    exact (hd y V W hV hW).comp y (contMDiffAt_id.prodMk contMDiffAt_const)⟩
  symm y := ⟨hs y⟩
  nondegenerate y := by
    constructor <;> intro v h <;> by_contra hv <;> exact hp y v hv (h v)

namespace QuadricMotion

variable
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : QuadricMotion I M b) {q : M × ℝ}

section
omit [FiniteDimensional ℝ A] [BoundarylessManifold I M]

/-- Second fundamental form with the order of the arguments used for the polar. -/
def second (q : M × ℝ) : TangentSpace I q.1 →L[ℝ] TangentSpace I q.1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (D.dZ q)).comp (b.B.comp (D.dX q))

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
theorem second_pos (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) (hv : v ≠ 0) :
    0 < D.second q v v := by
  change 0 < b.B (D.dX q v) (D.dZ q v)
  rw [b.symm]
  exact D.convex q hq v hv

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem d2_normal (hq : q.2 ∈ Ioo 0 D.T)
    {V : ∀ y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) (v : TangentSpace I q.1) :
    b.B (mvfderiv (I.prod 𝓘(ℝ))
      (fun r => mvfderiv (I.prod 𝓘(ℝ)) D.X r (liftField I V r)) q (v,(0 : ℝ))) (D.Z q) =
      -D.second q (V q.1) v := by
  have he : (fun r => b.B (mvfderiv (I.prod 𝓘(ℝ)) D.X r (liftField I V r)) (D.Z r))
      =ᶠ[𝓝 q] fun _ => (0 : ℝ) := (D.near hq).mono fun r hr => D.normal r hr (V r.1)
  have hd := b.deriv_pair ((smooth_spatial (D.hX q hq) (hV q.1)).mdifferentiableAt (by simp))
    ((D.hZ q hq).mdifferentiableAt (by simp)) (v,(0 : ℝ))
  rw [he.mvfderiv_eq, mvfderiv_const] at hd
  exact eq_neg_of_add_eq_zero_left hd.symm

theorem second_symm (hq : q.2 ∈ Ioo 0 D.T) (v w : TangentSpace I q.1) :
    D.second q v w = D.second q w v := by
  have : IsManifold (I.prod 𝓘(ℝ)) (minSmoothness ℝ 2) (M × ℝ) :=
    IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hc := mvfderiv_mlieBracket (D.hX q hq) (by simp)
    ((contMDiff_liftField I hU).mdifferentiable (by simp) q)
    ((contMDiff_liftField I hV).mdifferentiable (by simp) q)
  rw [mlieBracket_liftField_liftField I hU hV] at hc
  have he := D.normal q hq (mlieBracket I U V q.1)
  change b.B (mvfderiv (I.prod 𝓘(ℝ)) D.X q (liftField I (mlieBracket I U V) q)) (D.Z q) = 0 at he
  rw [hc, map_sub, FunLike.coe_sub, Pi.sub_apply] at he
  have h₁ := D.d2_normal hq hV (U q.1)
  have h₂ := D.d2_normal hq hU (V q.1)
  change b.B (mvfderiv (I.prod 𝓘(ℝ))
    (fun r => mvfderiv (I.prod 𝓘(ℝ)) D.X r (liftField I V r)) q (U q.1,(0 : ℝ))) (D.Z q) -
    b.B (mvfderiv (I.prod 𝓘(ℝ))
    (fun r => mvfderiv (I.prod 𝓘(ℝ)) D.X r (liftField I U r)) q (V q.1,(0 : ℝ))) (D.Z q) = 0 at he
  rw [h₁, h₂] at he
  linarith

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem second_sm (hq : q.2 ∈ Ioo 0 D.T) {U V : ∀ y : M, TangentSpace I y}
    (hU : CMDiffAt ∞ (T% U) q.1) (hV : CMDiffAt ∞ (T% V) q.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun r => D.second r (U r.1) (V r.1)) q :=
  (b.B.contDiff.contMDiff.contMDiffAt.comp q (smooth_spatial (D.hX q hq) hU)).clm_apply
    (smooth_spatial (D.hZ q hq) hV)

def secondMetric (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    ContMDiffNondegenerateMetric (I := I) (M := M) :=
  sliceMetric (I := I) D.second t (fun y => D.second_symm (q := (y,t)) ht)
    (fun y v hv => (D.second_pos (q := (y,t)) ht v hv).ne')
    (fun y _ _ hU hV => D.second_sm (q := (y,t)) ht hU hV)

def affineMetric (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    ContMDiffNondegenerateMetric (I := I) (M := M) :=
  sliceMetric (I := I) (fun q => (D.f q.1 q.2)⁻¹ • D.second q) t
    (fun y v w => congrArg ((D.f y t)⁻¹ * ·) (D.second_symm (q := (y,t)) ht v w))
    (fun y v hv => mul_ne_zero (inv_ne_zero (D.nonzero y t ht)) (D.second_pos (q := (y,t)) ht v hv).ne')
    (fun y _ _ hU hV => ((D.hf (y,t) ht).inv₀ (D.nonzero y t ht)).mul
      (D.second_sm (q := (y,t)) ht hU hV))

def V (y : M) (t : ℝ) : TangentSpace I y :=
  open Classical in
  if ht : t ∈ Ioo 0 D.T then
    ((D.secondMetric t ht).isStrong.flatEquiv y).symm (mvfderiv I (fun z => D.f z t) y)
  else 0

theorem V_gradient (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    D.second q (D.V q.1 q.2) v = mvfderiv I (fun z => D.f z q.2) q.1 v := by
  rw [V, dite_eq_left hq]
  exact DFunLike.congr_fun (((D.secondMetric q.2 hq).isStrong.flatEquiv q.1).apply_symm_apply
    (mvfderiv I (fun z => D.f z q.2) q.1)) v

theorem V_smooth (hq : q.2 ∈ Ioo 0 D.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞ (fun r => TotalSpace.mk' E r.1 (D.V r.1 r.2)) q := by
  refine contMDiffAt_of_nondeg_pairing I (b := fun r u v => D.second r u v)
    (Z := fun r => D.V r.1 r.2) ((D.near hq).mono fun _ hr => D.second_symm hr)
    (Eventually.of_forall fun r v => ⟨fun u w => by rw [map_add, FunLike.coe_add, Pi.add_apply],
      fun c u => by rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]⟩)
    ((D.near hq).mono fun r hr u hu => by
      by_contra hn
      exact (D.second_pos hr u hn).ne' (hu u))
    (fun _ _ hU hV => D.second_sm hq hU hV) ?_
  intro W hW
  refine (smooth_spatial (D.hf q hq) hW).congr_of_eventuallyEq ?_
  filter_upwards [D.near hq] with r hr
  rw [D.V_gradient hr]
  exact (mvfderiv_prod_liftField I ((D.hf r hr).mdifferentiableAt (by simp)) (W r.1)).symm

end

def inducedMetric (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    ContMDiffNondegenerateMetric (I := I) (M := M) :=
  sliceMetric (I := I) (fun r => (ContinuousLinearMap.precomp ℝ (D.dZ r)).comp (b.B.comp (D.dZ r))) t
    (fun _ _ _ => b.symm _ _) (fun y v hv => (D.dZ_pos (q := (y,t)) ht v hv).ne')
    (fun y _ _ hU hV =>
      (b.B.contDiff.contMDiff.contMDiffAt.comp (y,t) (smooth_spatial (D.hZ (y,t) ht) hU)).clm_apply
        (smooth_spatial (D.hZ (y,t) ht) hV))

end QuadricMotion
end HarnackFlows

