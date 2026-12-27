import HarnackFlows.Intrinsic.IntrinsicShape
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Topology

/-!
# Local rigidity of spacelike immersions

On a common slice, (3.7) gives the same positive shape operator for
both immersions. The Gauss and Weingarten formulas then show that the
linear map carrying their tangent vectors and normals to one another
is locally constant. The same holds for the translation.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {b : Metric I M} {s : ℝ} {η : Minkowski L} {d e : Immersion b s η}
  (n : d.Normal) (m : e.Normal) {y : M}

private def transfer (y : M) : L →L[ℝ] L := LinearMap.toContinuousLinearMap
  { toFun := fun v => mvfderiv I e.x y (d.pull y v) - η.B v (n.ν y) • m.ν y
    map_add' := by
      intro v w
      rw [map_add, map_add, map_add, FunLike.coe_add, Pi.add_apply, add_smul]
      abel
    map_smul' := by
      intro r v
      rw [map_smul, map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, mul_smul, RingHom.id_apply, smul_sub] }

private lemma transfer_push (h : y ∈ d.U) (v : TangentSpace I y) :
    transfer n m y (mvfderiv I d.x y v) = mvfderiv I e.x y v := by
  change mvfderiv I e.x y (d.pull y _) - η.B _ (n.ν y) • m.ν y = _
  rw [d.pull_push h, η.symm, n.ortho _ h, zero_smul, sub_zero]

private lemma transfer_normal (h : y ∈ d.U) : transfer n m y (n.ν y) = m.ν y := by
  change mvfderiv I e.x y (d.pull y _) - η.B _ (n.ν y) • m.ν y = _
  rw [n.pull_normal h, n.unit _ h, map_zero, neg_one_smul, zero_sub, neg_neg]

private lemma transfer_self (hd : Module.finrank ℝ E = 3) (h : y ∈ d.U) (a : L) :
    transfer n n y a = a := by
  obtain ⟨v,r,rfl⟩ := n.decompose hd h a
  rw [map_add, map_smul, transfer_push _ _ h, transfer_normal _ _ h]

private lemma transfer_md (h : y ∈ d.U) (k : y ∈ e.U) (a : L) :
    MDifferentiableAt I 𝓘(ℝ,L) (fun z => transfer n m z a) y := by
  let c : M → ℝ := fun z => η.B a (n.ν z)
  have hc : MDifferentiableAt I 𝓘(ℝ) c y :=
    (η.B a).mdifferentiable.mdifferentiableAt.comp y
      ((n.smooth _ h).mdifferentiableAt (by simp))
  exact (e.push_md (X := fun z => d.pull z a) k
    ((d.pull_smooth h a).mdifferentiableAt (by simp))).sub
      (hc.smul ((m.smooth _ k).mdifferentiableAt (by simp)))

variable [T2Space M]

private lemma transfer_deriv (hd : Module.finrank ℝ E = 3)
    (h : y ∈ d.U) (k : y ∈ e.U) (hA : n.A y = m.A y)
    (a : L) (v : TangentSpace I y) :
    mvfderiv I (fun z => transfer n m z a) y v = 0 := by
  let X := fun z => d.pull z a
  let c : M → ℝ := fun z => η.B a (n.ν z)
  have hX : MDiffAt (T% X) y := (d.pull_smooth h a).mdifferentiableAt (by simp)
  have hn := (n.smooth _ h).mdifferentiableAt (by simp)
  have hm := (m.smooth _ k).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt I 𝓘(ℝ) c y :=
    (η.B a).mdifferentiable.mdifferentiableAt.comp y hn
  have he : (fun z => d.push X z - c z • n.ν z) =ᶠ[𝓝 y] fun _ => a :=
    (d.open_U.eventually_mem h).mono fun _ hz => transfer_self n hd hz a
  have hz : transfer n m y (mvfderiv I (fun z => d.push X z - c z • n.ν z) y v) = 0 := by
    rw [he.mvfderiv_eq, mvfderiv_const]
    exact map_zero _
  change mvfderiv I (fun z => e.push X z - c z • m.ν z) y v = 0
  have hcn : MDifferentiableAt I 𝓘(ℝ,L) (fun z => c z • n.ν z) y := hc.smul hn
  have hcm : MDifferentiableAt I 𝓘(ℝ,L) (fun z => c z • m.ν z) y := hc.smul hm
  rw [← hz, mvfderiv_fun_sub (d.push_md h hX) hcn,
    mvfderiv_fun_sub (e.push_md k hX) hcm,
    mvfderiv_fun_smul hc hn, mvfderiv_fun_smul hc hm]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    n.gauss_formula hd h hX, m.gauss_formula hd k hX, n.weingarten hd h,
    m.weingarten hd k, map_sub, map_smul, map_add, hA, transfer_push _ _ h, transfer_normal _ _ h]

omit [T2Space M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ L] in
private lemma constant_on {V : Set M} (hV : IsOpen V) (hc : IsConnected V)
    (f : M → L) (hf : ∀ z ∈ V, MDifferentiableAt I 𝓘(ℝ,L) f z)
    (hd : ∀ z ∈ V, ∀ v, mvfderiv I f z v = 0)
    {x z : M} (hz : z ∈ V) (hx : x ∈ V) : f z = f x := by
  have hh : MDifferentiableOn I 𝓘(ℝ,L) f V :=
    fun z hz => (hf z hz).mdifferentiableWithinAt
  refine hh.apply_eq_of_mfderiv_eq_zero hV hc.isPreconnected ?_ hz hx
  intro u hu
  exact ContinuousLinearMap.ext (fun v => hd u hu v)

/-- Two spacelike immersions with positive shape operators differ locally
by a constant linear transformation and a constant translation. -/
theorem rigid_near (hd : Module.finrank ℝ E = 3) (hs : s ∈ Ioo 0 b.T)
    {x : M} (hx : x ∈ d.U) (hy : x ∈ e.U)
    (hn : ∀ᶠ z in 𝓝 x, n.Positive z) (hm : ∀ᶠ z in 𝓝 x, m.Positive z) :
    let A := fun (y : M) (v : L) =>
      mvfderiv I e.x y (d.pull y v) - (η.B v (n.ν y)) • m.ν y
    ∀ᶠ z in 𝓝 x, A z = A x ∧ e.x z - A z (d.x z) = e.x x - A x (d.x x) := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have he : ∀ᶠ z in 𝓝 x, z ∈ d.U ∧ z ∈ e.U ∧ n.A z = m.A z := by
    filter_upwards [d.open_U.mem_nhds hx, e.open_U.mem_nhds hy, hn, hm] with z h k hp hq
    exact ⟨h, k, (n.eq_O hd hs h hp).trans (m.eq_O hd hs k hq).symm⟩
  obtain ⟨V,hsub,ho,hxV,hc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace M) x _ he
  have ha (z : M) (hz : z ∈ V) : transfer n m z = transfer n m x := by
    ext a
    refine constant_on (I := I) ho hc (fun q => transfer n m q a) ?_ ?_ hz hxV
    · exact fun q hq => transfer_md n m (hsub hq).1 (hsub hq).2.1 a
    · exact fun q hq => transfer_deriv n m hd (hsub hq).1 (hsub hq).2.1 (hsub hq).2.2 a
  filter_upwards [ho.mem_nhds hxV] with z hz
  change (⇑(transfer n m z) = ⇑(transfer n m x)) ∧
    e.x z - transfer n m z (d.x z) = e.x x - transfer n m x (d.x x)
  rw [ha z hz]
  refine ⟨rfl, constant_on (I := I) ho hc (fun q => e.x q - transfer n m x (d.x q)) ?_ ?_ hz hxV⟩
  · intro q hq
    exact ((e.smooth _ (hsub hq).2.1).mdifferentiableAt (by simp)).sub
      ((transfer n m x).mdifferentiable.mdifferentiableAt.comp q
        ((d.smooth _ (hsub hq).1).mdifferentiableAt (by simp)))
  · intro q hq v
    have hu := (d.smooth _ (hsub hq).1).mdifferentiableAt (by simp)
    have hv := (e.smooth _ (hsub hq).2.1).mdifferentiableAt (by simp)
    have hw : MDifferentiableAt I 𝓘(ℝ,L) (fun u => transfer n m x (d.x u)) q :=
      (transfer n m x).mdifferentiable.mdifferentiableAt.comp q hu
    rw [mvfderiv_fun_sub hv hw, FunLike.coe_sub, Pi.sub_apply, sub_eq_zero]
    exact (transfer_push n m (hsub hq).1 v).symm.trans (by
      rw [ha q hq]
      exact ((transfer n m x).mvfderiv_comp_apply hu v).symm)

end HarnackFlows.CrossCurvature
