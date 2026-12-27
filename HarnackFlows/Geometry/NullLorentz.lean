import HarnackFlows.Geometry.NullSlice
import HarnackFlows.Geometry.FixedNormal

/-!
# The two null fields of a spacelike de Sitter hypersurface

At an interior time put $L=X+Z$ and $K=Z-X$, where $X$ denotes the
position and $Z$ the timelike unit normal. The Weingarten equation gives
$B(dL(v),dK(v))=g(Wv,Wv)-g(v,v)$. The curvature restriction in Theorem
5.7 makes this expression nonpositive. If it vanishes in every direction,
all principal curvatures equal one.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : Hypersurface I M gN) {t : ℝ}

/-- The flat realization of a single slice. The position and normal need
only be given along this slice. -/
structure DeSitterLift (b : FlatForm A) (t : ℝ) where
  dim : Module.finrank ℝ A = Module.finrank ℝ E + 2
  X : M → A
  Z : M → A
  smX : ContMDiff I 𝓘(ℝ,A) ∞ X
  smZ : ContMDiff I 𝓘(ℝ,A) ∞ Z
  unit : ∀ x, b.B (X x) (X x) = 1
  timelike : ∀ x, b.B (Z x) (Z x) = -1
  orthogonal : ∀ x, b.B (Z x) (X x) = 0
  tangent : ∀ x (v : TangentSpace I x), b.B (mvfderiv I X x v) (X x) = 0
  normal : ∀ x (v : TangentSpace I x), b.B (mvfderiv I X x v) (Z x) = 0
  metric : ∀ x (v w : TangentSpace I x),
    b.B (mvfderiv I X x v) (mvfderiv I X x w) = D.first (x,t) v w
  weingarten : ∀ x (v : TangentSpace I x),
    mvfderiv I Z x v = mvfderiv I X x (D.W (x,t) v)

section

variable (Q : Quadric b 1 gN)

omit [T2Space N] [FiniteDimensional ℝ A] in
include Q in
private theorem quadric_dimension (z : N) :
    Module.finrank ℝ A = Module.finrank ℝ EN + 1 := by
  let L : TangentSpace IN z × ℝ →ₗ[ℝ] A :=
    (mvfderiv IN Q.ι z).toLinearMap.coprod (LinearMap.id.smulRight (Q.ι z))
  have hl (v : TangentSpace IN z) (s : ℝ) :
      L (v,s) = mvfderiv IN Q.ι z v + s • Q.ι z := rfl
  have hp (v : TangentSpace IN z) (s : ℝ) : b.B (L (v,s)) (Q.ι z) = s := by
    rw [hl,map_add,FunLike.coe_add,Pi.add_apply,Q.orthogonal,map_smul,FunLike.coe_smul,
      Pi.smul_apply,smul_eq_mul,Q.unit,mul_one,zero_add]
  have hi : Injective L := by
    rintro ⟨v,s⟩ ⟨w,r⟩ he
    have h : s = r := by rw [← hp v s,← hp w r,he]
    subst r
    rw [hl,hl] at he
    exact Prod.ext (Q.injective z (add_right_cancel he)) rfl
  have hs : Surjective L := by
    intro x
    have he : b.B (x - b.B x (Q.ι z) • Q.ι z) (Q.ι z) = 0 := by
      simp only [map_sub,map_smul,FunLike.coe_sub,Pi.sub_apply,FunLike.coe_smul,
        Pi.smul_apply,smul_eq_mul,Q.unit,mul_one,sub_self]
    obtain ⟨v,hv⟩ := (Q.tangent z _).mpr he
    exact ⟨(v,b.B x (Q.ι z)),by rw [hl,hv,sub_add_cancel]⟩
  have h := (LinearEquiv.ofBijective L ⟨hi,hs⟩).finrank_eq.symm
  rw [Module.finrank_prod,Module.finrank_self] at h
  exact h

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] [T2Space N] [T2Space M]
  [IsManifold I ∞ M] in
private theorem position_deriv (ht : t ∈ Ioo 0 D.T) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => Q.ι (D.x (y,t))) x v =
      mvfderiv IN Q.ι (D.x (x,t)) (D.dx (x,t) v) := by
  have h := mvfderiv_comp_apply x (Q.smooth.mdifferentiable (by simp) (D.x (x,t)))
    ((D.slice_smooth ht).mdifferentiable (by simp) x) v
  rw [D.slice_derivative ht] at h
  exact h

omit [FiniteDimensional ℝ A] [T2Space M] in
private theorem normal_deriv (ht : t ∈ Ioo 0 D.T) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => mvfderiv IN Q.ι (D.x (y,t)) (D.ν (y,t))) x v =
      mvfderiv IN Q.ι (D.x (x,t)) (D.dx (x,t) (D.W (x,t) v)) := by
  let c := fun z : M => (z,t)
  have hc : MDifferentiableAt I (I.prod 𝓘(ℝ)) c x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hd : mfderiv I (I.prod 𝓘(ℝ)) c x v = (v,(0:ℝ)) := by
    have h₁ : MDifferentiableAt I I id x := mdifferentiableAt_id
    have h₂ : MDifferentiableAt I 𝓘(ℝ) (fun _ => t) x := mdifferentiableAt_const
    erw [mfderiv_prodMk h₁ h₂, mfderiv_id, mfderiv_const]
    rfl
  let Z := fun q : M × ℝ => mvfderiv IN Q.ι (D.x q) (D.ν q)
  have hZ : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,A) ∞ Z (x,t) :=
    ((Q.smooth (D.x (x,t))).contMDiffAt_mvfderiv_apply
      (p := TotalSpace.mk' EN (D.x (x,t)) (D.ν (x,t))) (m := ∞) (by simp)).comp
      (x,t) (D.hν_sm (x,t) ht)
  have he := Q.gauss (D.hx_sm (x,t) ht) (D.hν_sm (x,t) ht) (v,(0:ℝ))
  rw [D.hν_orth (x,t) ht v,mul_zero,zero_smul,sub_zero] at he
  change mvfderiv I (Z ∘ c) x v = _
  rw [mvfderiv_comp_apply x (hZ.mdifferentiableAt (by simp)) hc,hd,
    ← D.derivative_eq_W (q := (x,t)) ht v]
  exact he

/-- The quadric immersion sends the unit normal to a timelike unit
vector in the flat ambient space. -/
def deSitterLift [Nonempty M] (hσ : D.σ = -1) (ht : t ∈ Ioo 0 D.T) :
    D.DeSitterLift b t where
  dim := by
    rw [quadric_dimension Q (D.x (Classical.arbitrary M,t)),D.codim]
  X x := Q.ι (D.x (x,t))
  Z x := mvfderiv IN Q.ι (D.x (x,t)) (D.ν (x,t))
  smX := Q.smooth.comp (D.slice_smooth ht)
  smZ x := (((Q.smooth (D.x (x,t))).contMDiffAt_mvfderiv_apply
    (p := TotalSpace.mk' EN (D.x (x,t)) (D.ν (x,t))) (m := ∞) (by simp)).comp
    (x,t) (D.hν_sm (x,t) ht)).comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  unit x := Q.unit _
  timelike x := by rw [Q.isometry,D.hν_unit (x,t) ht,hσ]
  orthogonal x := Q.orthogonal _ _
  tangent x v := by rw [D.position_deriv Q ht,Q.orthogonal]
  normal x v := by
    rw [D.position_deriv Q ht,b.symm,Q.isometry]
    exact D.hν_orth (x,t) ht v
  metric x v w := by
    rw [D.position_deriv Q ht,D.position_deriv Q ht,Q.isometry]
    rfl
  weingarten x v := by rw [D.normal_deriv Q ht,D.position_deriv Q ht]

end

omit [T2Space N] in
private theorem W_contracts (ht : t ∈ Ioo 0 D.T)
    (hh : ∀ x (v : TangentSpace I x), v ≠ 0 → ∀ k : ℝ, D.W (x,t) v = k • v → k ≤ 1)
    (x : M) (v : TangentSpace I x) :
    D.first (x,t) (D.W (x,t) v) (D.W (x,t) v) ≤ D.first (x,t) v v := by
  obtain ⟨e,κ,hκ,ho,he⟩ := D.frame (q := (x,t)) rfl ht
  have hn (u : TangentSpace I x) : D.first (x,t) u u = ∑ i, (e.repr u i)^2 := by
    conv_lhs => rw [← e.sum_repr u]
    rw [map_sum (D.first (x,t)),FunLike.coe_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_sum,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,ho,mul_ite,
      mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring
  have hw (i) : e.repr (D.W (x,t) v) i = e.repr v i * κ i := by
    conv_lhs => rw [← e.sum_repr v]
    simp only [map_sum,map_smul,he,sum_apply,smul_apply,Module.Basis.repr_self,
      Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
  rw [hn,hn]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hw,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hκ i).le
    (hh x (e i) (e.ne_zero i) _ (he i)))

namespace DeSitterLift

variable {D} (R : D.DeSitterLift b t)

section

omit [FiniteDimensional ℝ A] [T2Space M] [T2Space N]

private theorem dsum (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => R.X y + R.Z y) x v =
      mvfderiv I R.X x v + mvfderiv I R.X x (D.W (x,t) v) := by
  rw [mvfderiv_fun_add (R.smX.mdifferentiable (by simp) x)
    (R.smZ.mdifferentiable (by simp) x), FunLike.coe_add,Pi.add_apply,R.weingarten]

private theorem ddiff (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => R.Z y - R.X y) x v =
      mvfderiv I R.X x (D.W (x,t) v) - mvfderiv I R.X x v := by
  rw [mvfderiv_fun_sub (R.smZ.mdifferentiable (by simp) x)
    (R.smX.mdifferentiable (by simp) x), FunLike.coe_sub,Pi.sub_apply,R.weingarten]

theorem null_product (x : M) (v : TangentSpace I x) :
    b.B (mvfderiv I (fun y => R.X y + R.Z y) x v)
      (mvfderiv I (fun y => R.Z y - R.X y) x v) =
    D.first (x,t) (D.W (x,t) v) (D.W (x,t) v) - D.first (x,t) v v := by
  rw [R.dsum,R.ddiff]
  simp only [map_add,map_sub,FunLike.coe_add,Pi.add_apply,b.symm (mvfderiv I R.X x v)
    (mvfderiv I R.X x (D.W (x,t) v)),R.metric]
  have hs : D.first (x,t) v (D.W (x,t) v) = D.first (x,t) (D.W (x,t) v) v :=
    nondeg_symm gN _ _ _
  linarith

end

/-- Under the curvature restriction in Theorem 5.7 the two null fields
satisfy the required length and sign estimates. -/
def nullSlice (ht : t ∈ Ioo 0 D.T)
    (hh : ∀ x (v : TangentSpace I x), v ≠ 0 → ∀ k : ℝ, D.W (x,t) v = k • v → k ≤ 1) :
    Null.Slice I M b (D.riemannian t ht) where
  L x := R.X x + R.Z x
  K x := R.Z x - R.X x
  dim := R.dim
  smL := R.smX.add R.smZ
  smK := R.smZ.sub R.smX
  LL x := by
    simp only [map_add,FunLike.coe_add,Pi.add_apply,R.unit,R.timelike,
      b.symm (R.X x) (R.Z x),R.orthogonal]
    ring
  KK x := by
    simp only [map_sub,FunLike.coe_sub,Pi.sub_apply,R.unit,R.timelike,
      b.symm (R.X x) (R.Z x),R.orthogonal]
    ring
  LK x := by
    simp only [map_add,map_sub,FunLike.coe_add,Pi.add_apply,R.unit,R.timelike,
      b.symm (R.X x) (R.Z x),R.orthogonal]
    ring
  perp x v := by
    rw [R.dsum]
    simp only [map_add,map_sub,FunLike.coe_add,Pi.add_apply,R.normal,R.tangent,sub_zero,add_zero]
  lower x v := by
    rw [R.dsum]
    by_cases hz : v = 0
    · simp [hz]
    have hp := D.second_pos (q := (x,t)) ht v hz
    have hu := (D.riemannian t ht).pos x (D.W (x,t) v)
    have hnonneg : 0 ≤ D.first (x,t) (D.W (x,t) v) (D.W (x,t) v) := by
      by_cases hw : D.W (x,t) v = 0
      · simp [hw]
      · exact (hu hw).le
    change D.first (x,t) v v ≤ _
    simp only [map_add,FunLike.coe_add,Pi.add_apply,R.metric]
    have hsym : D.first (x,t) v (D.W (x,t) v) = D.first (x,t) (D.W (x,t) v) v :=
      (D.inducedMetric t ht).apply_comm x _ _
    linarith [D.first_W (q := (x,t)) ht v v]
  sign x v := by
    rw [R.null_product]
    exact sub_nonpos.mpr (D.W_contracts ht hh x v)

omit [FiniteDimensional ℝ A] [T2Space N] in
theorem W_eq_id_of_null (ht : t ∈ Ioo 0 D.T)
    (hh : ∀ x (v : TangentSpace I x), v ≠ 0 → ∀ k : ℝ, D.W (x,t) v = k • v → k ≤ 1)
    (hz : ∀ x (v : TangentSpace I x),
      b.B (mvfderiv I (R.nullSlice ht hh).L x v) (mvfderiv I (R.nullSlice ht hh).K x v) = 0)
    (x : M) : D.W (x,t) = LinearMap.id := by
  obtain ⟨e,κ,hκ,ho,he⟩ := D.frame (q := (x,t)) rfl ht
  refine e.ext fun i => ?_
  have h := (R.null_product x (e i)).symm.trans (hz x (e i))
  simp only [he,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,ho,ite_true] at h
  have hi : κ i = 1 := by nlinarith [hκ i]
  rw [he,hi,one_smul,LinearMap.id_apply]

end DeSitterLift

end HarnackFlows.Hypersurface
