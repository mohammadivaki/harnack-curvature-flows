import HarnackFlows.Intrinsic.IntrinsicShape

/-!
# Changes of Minkowski coordinates

Two isometric parametrizations of the same metric determine a unique
affine isometry at a point once we prescribe the images of their
positions, differentials and unit normals. In particular these changes
of coordinates satisfy the cocycle identity on triple intersections.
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
  {b : Metric I M} {s : ℝ} {η : Minkowski L}

/-- The group of affine isometries of the ambient Lorentz form. -/
def rigidGroup (η : Minkowski L) : Subgroup (L ≃ᵃ[ℝ] L) where
  carrier := {g | ∀ v w, η.B (g.linear v) (g.linear w) = η.B v w}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh v w
    exact (hg (h.linear v) (h.linear w)).trans (hh v w)
  inv_mem' := by
    intro g hg v w
    have hu := hg (g.linear.symm v) (g.linear.symm w)
    rw [g.linear.apply_symm_apply, g.linear.apply_symm_apply] at hu
    exact hu.symm

abbrev Rigid (η : Minkowski L) := ↥(rigidGroup η)

namespace Rigid

def lin (g : Rigid η) : L →L[ℝ] L := g.val.linear.toLinearMap.toContinuousLinearMap

def act (g : Rigid η) (v : L) := g.val v

theorem form (g : Rigid η) (v w : L) : η.B (lin g v) (lin g w) = η.B v w :=
  g.property v w

omit [FiniteDimensional ℝ L] in
theorem act_mul (g h : Rigid η) (v : L) : act (g * h) v = act g (act h v) := rfl
theorem lin_mul (g h : Rigid η) (v : L) : lin (g * h) v = lin g (lin h v) := rfl

theorem act_add (g : Rigid η) (v w : L) : act g (v+w) = lin g v + act g w :=
  g.val.map_vadd w v

theorem act_eq (g : Rigid η) (v : L) : act g v = lin g v + act g 0 := by
  simpa only [add_zero] using act_add g v 0

omit [FiniteDimensional ℝ L] in
theorem ext {g h : Rigid η} (he : ∀ v, act g v = act h v) : g = h :=
  Subtype.ext (AffineEquiv.ext he)

theorem of_linear (A : L →ₗ[ℝ] L) (c : L) (h : ∀ v w, η.B (A v) (A w) = η.B v w) :
    ∃ g : Rigid η, (∀ v, lin g v = A v) ∧ (∀ v, act g v = A v + c) := by
  have hi : Injective A := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v hv
    apply η.nondeg
    intro w
    rw [← h, hv, map_zero]
    rfl
  let e := LinearEquiv.ofBijective A ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let f : L ≃ᵃ[ℝ] L := AffineEquiv.mk' (fun v => A v + c) e 0 (by
    intro v
    change A v + c = A (v - 0) + (A 0 + c)
    simp)
  exact ⟨⟨f,h⟩,fun _ => rfl,fun _ => rfl⟩

variable {d e f : Immersion b s η} (n : d.Normal) (m : e.Normal) {x : M}

def transport (x : M) : L →ₗ[ℝ] L where
  toFun := fun v => mvfderiv I e.x x (d.pull x v) - (η.B v (n.ν x)) • m.ν x
  map_add' v w := by simp only [map_add, FunLike.coe_add, Pi.add_apply, add_smul]; abel
  map_smul' r v := by simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply, mul_smul, smul_sub]

omit [FiniteDimensional ℝ L] in
theorem transport_tan (hx : x ∈ d.U) (v : TangentSpace I x) :
    transport n m x (mvfderiv I d.x x v) = mvfderiv I e.x x v := by
  change mvfderiv I e.x x (d.pull _ _) - _ = _
  rw [d.pull_push hx, η.symm, n.ortho _ hx, zero_smul, sub_zero]

omit [FiniteDimensional ℝ L] in
theorem transport_normal (hx : x ∈ d.U) :
    transport n m x (n.ν x) = m.ν x := by
  change mvfderiv I e.x x (d.pull _ _) - _ = _
  rw [n.pull_normal hx, n.unit _ hx, map_zero, neg_one_smul, zero_sub, neg_neg]

theorem transport_form (hd : Module.finrank ℝ E = 3) (hx : x ∈ d.U) (hy : x ∈ e.U)
    (v w : L) : η.B (transport n m x v) (transport n m x w) = η.B v w := by
  obtain ⟨p,r,rfl⟩ := n.decompose hd hx v
  obtain ⟨q,t,rfl⟩ := n.decompose hd hx w
  simp only [map_add, map_smul, transport_tan n m hx, transport_normal n m hx,
    FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, n.ortho _ hx, m.ortho _ hy,
    n.unit _ hx, m.unit _ hy, η.symm _ (n.ν x), η.symm _ (m.ν x),
    d.isometry x hx, e.isometry x hy]

theorem exists_change (hd : Module.finrank ℝ E = 3) (hx : x ∈ d.U) (hy : x ∈ e.U) :
    ∃ g : Rigid η, (∀ v, lin g v = transport n m x v) ∧
      (∀ v, act g v = transport n m x v + (e.x x - transport n m x (d.x x))) :=
  of_linear _ _ (transport_form n m hd hx hy)

open Classical in
def transition (hd : Module.finrank ℝ E = 3) (x : M) : Rigid η :=
  if h : x ∈ d.U ∩ e.U then (exists_change n m hd h.1 h.2).choose else 1

variable (hd : Module.finrank ℝ E = 3) (hx : x ∈ d.U) (hy : x ∈ e.U)

include hx hy in
theorem transition_lin (v : L) : lin (transition n m hd x) v = transport n m x v := by
  rw [transition, dite_eq_left (show x ∈ d.U ∩ e.U from ⟨hx,hy⟩)]
  exact (exists_change n m hd hx hy).choose_spec.1 v

include hx hy in
theorem transition_act (v : L) :
    act (transition n m hd x) v =
      transport n m x v + (e.x x - transport n m x (d.x x)) := by
  rw [transition, dite_eq_left (show x ∈ d.U ∩ e.U from ⟨hx,hy⟩)]
  exact (exists_change n m hd hx hy).choose_spec.2 v

include hx hy in
theorem position : act (transition n m hd x) (d.x x) = e.x x := by
  rw [transition_act n m hd hx hy, add_sub_cancel]

include hx hy in
theorem normal : lin (transition n m hd x) (n.ν x) = m.ν x := by
  rw [transition_lin n m hd hx hy, transport_normal n m hx]

include hx hy in
theorem tangent (v : TangentSpace I x) :
    lin (transition n m hd x) (mvfderiv I d.x x v) = mvfderiv I e.x x v := by
  rw [transition_lin n m hd hx hy, transport_tan n m hx]

include hx hd in
theorem unique {g h : Rigid η} (hp : act g (d.x x) = act h (d.x x))
    (ht : ∀ v, lin g (mvfderiv I d.x x v) = lin h (mvfderiv I d.x x v))
    (hn : lin g (n.ν x) = lin h (n.ν x)) : g = h := by
  apply ext
  intro v
  obtain ⟨w,r,he⟩ := n.decompose hd hx (v - d.x x)
  rw [← sub_add_cancel v (d.x x), ← he, act_add, act_add h,
    map_add, map_add, map_smul, map_smul, ht, hn, hp]

include hx hy in
theorem cocycle (l : f.Normal) (hz : x ∈ f.U) :
    transition m l hd x * transition n m hd x = transition n l hd x := by
  apply unique n hd hx
  · rw [act_mul, position n m hd hx hy, position m l hd hy hz, position n l hd hx hz]
  · intro v
    rw [lin_mul, tangent n m hd hx hy, tangent m l hd hy hz, tangent n l hd hx hz]
  · rw [lin_mul, normal n m hd hx hy, normal m l hd hy hz, normal n l hd hx hz]

include hx in
theorem diagonal : transition n n hd x = 1 :=
  mul_right_cancel (b := transition n n hd x)
    ((cocycle n n hd hx hx n hx).trans (one_mul _).symm)

end Rigid
end HarnackFlows.CrossCurvature
