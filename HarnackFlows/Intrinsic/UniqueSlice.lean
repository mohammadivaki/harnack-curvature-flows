import HarnackFlows.Intrinsic.UniqueCover
import HarnackFlows.Intrinsic.GaussCodazzi
import HarnackFlows.Harnack.Symmetry

/-!
# Gauss and the first variation in the original labels

At each time we regard the slice as an isometric immersion.
The Gauss equation determines the Einstein tensor independently
of the velocity. If the induced metric solves the cross curvature
flow, the first variation determines the normal speed.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature.Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} {x y : NormalStaticFlow I M b.metric}

local notation "J" => I.prod 𝓘(ℝ)

namespace Slice

variable (w : SpacelikeFamily I M b.metric) {z : M} {t : ℝ} (ht : t ∈ Ioo 0 w.T)
  (hσ : w.σ = -1)

def restriction : InteriorFamily I M b.metric where
  T := w.T
  hT := w.hT
  σ := w.σ
  hσ := w.hσ
  x := w.x
  hx_sm := fun p _ => w.hx_sm p
  ν := w.ν
  hν_sm := fun p _ => w.hν_sm p
  hν_unit := w.hν_unit
  hν_orth := w.hν_orth
  tanProj := w.tanProj
  htanProj_decomp := w.htanProj_decomp
  htanProj_dx := w.htanProj_dx
  gMetric := w.gMetric
  hgMetric_eq := w.hgMetric_eq
  hg_pos := w.hg_pos
  f := w.f
  hf_sm := fun p _ => w.hf_sm p
  hf_ne := w.hf_ne
  hh_pos := w.hh_pos
  gTildeMetric := w.gTildeMetric
  hgTilde_eq := w.hgTilde_eq
  V_field := w.V_field
  hV_sm := fun p _ => w.hV_sm p
  hV_grad := w.hV_grad

include hσ ht in
omit [BoundarylessManifold I M] in
theorem first_variation (hs : w.Standard) (u v : TangentSpace I z) :
    deriv (fun s => b.metric (w.x (z,s)) (w.dx (z,s) u) (w.dx (z,s) v)) t =
      2 * w.f z t * w.h (z,t) u v := by
  have he := InteriorFamily.metric_deriv (x := restriction w) hs (p := (z,t)) ht u v
  change _ = 2 * (-w.σ * w.f z t) * w.h (z,t) u v at he
  rwa [hσ,neg_neg,one_mul] at he

/-- The constant metric family associated with one slice. -/
def frozen : Metric I M where
  T := w.T
  g := fun _ => w.gMetric t ht
  pos := fun _ _ => w.hg_pos t ht
  smooth := fun _ _ hX hY y s _ =>
    (nondeg_contMDiff_apply (w.gMetric t ht) hX hY).comp contMDiff_fst (y,s)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem dx (v : TangentSpace I z) :
    mvfderiv I (fun q => w.x (q,t)) z v = (w.dx (z,t) v : A) :=
  ((w.hx_sm (z,t)).mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_snd_eq_zero
    (v := (v,(0:ℝ))) rfl |>.symm

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem ν_sm : ContMDiff J 𝓘(ℝ,A) ∞ (fun p => (w.ν p : A)) := by
  intro p
  have h := (contMDiffAt_totalSpace_iff.mp (w.hν_sm p)).2
  simpa only [trivializationAt_model_space_apply] using h

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem dν (v : TangentSpace I z) :
    mvfderiv I (fun q => (w.ν (q,t) : A)) z v = (w.Dx w.ν (z,t) v : A) := by
  have h := b.along ((w.hν_sm (z,t)).mdifferentiableAt (by simp)) (v,(0:ℝ))
  have hs := ((ν_sm w (z,t)).mdifferentiableAt
    (by simp)).mvfderiv_prod_eq_apply_of_snd_eq_zero (v := (v,(0:ℝ))) rfl
  exact hs.symm.trans h.symm

variable (hd : Module.finrank ℝ E = 3)

include ht hσ hd in
omit [T2Space M] [BoundarylessManifold I M] in
theorem dim (y : M) : Module.finrank ℝ A = 4 := by
  let F : TangentSpace I y × ℝ →ₗ[ℝ] A :=
    (mvfderiv I (fun q => w.x (q,t)) y).toLinearMap.coprod
      (LinearMap.id.smulRight (show A from w.ν (y,t)))
  have hi : Injective F := by
    rintro ⟨v,r⟩ ⟨u,s⟩ he
    change mvfderiv I (fun q => w.x (q,t)) y v + r • (show A from w.ν (y,t)) =
      mvfderiv I (fun q => w.x (q,t)) y u + s • (show A from w.ν (y,t)) at he
    let D : TangentSpace I y → A := fun a => w.dx (y,t) a
    let N : A := w.ν (y,t)
    rw [dx,dx] at he
    change D v + r • N = D u + s • N at he
    have hh := congrArg (b.B N) he
    have hn : b.B N N = -1 := (w.hν_unit (y,t) ht).trans hσ
    have ho (a : TangentSpace I y) : b.B N (D a) = 0 :=
      w.hν_orth (y,t) ht a
    simp only [map_add,map_smul,ho,hn,smul_eq_mul] at hh
    have hr : r = s := by linarith
    subst s
    have hc : D v = D u := add_right_cancel he
    have hu := congrArg (w.tanProj (y,t)) hc
    exact Prod.ext (((w.htanProj_dx (y,t) ht v).symm.trans hu).trans
      (w.htanProj_dx (y,t) ht u)) rfl
  have hs : Surjective F := by
    intro a
    refine ⟨(w.tanProj (y,t) a, w.σ * b.B a (w.ν (y,t))),?_⟩
    change mvfderiv I (fun q => w.x (q,t)) y (w.tanProj (y,t) a) +
      (w.σ * b.B a (w.ν (y,t))) • (show A from w.ν (y,t)) = a
    rw [dx]
    exact (w.htanProj_decomp (y,t) ht a).symm
  rw [← (LinearEquiv.ofBijective F ⟨hi,hs⟩).finrank_eq,Module.finrank_prod,
    Module.finrank_self,show Module.finrank ℝ (TangentSpace I y) = 3 from hd]

def ambient (y : M) : Minkowski A where
  toFlatForm := b
  dimension := dim w ht hσ hd y
  timelike := ⟨w.ν (y,t),((w.hν_unit (y,t) ht).trans hσ).trans_lt (by norm_num)⟩

def immersion (y : M) : Immersion (frozen w ht) t (ambient w ht hσ hd y) where
  U := univ
  open_U := isOpen_univ
  x := fun q => w.x (q,t)
  smooth := fun q _ => w.hx_sm.comp (contMDiff_id.prodMk contMDiff_const) q
  isometry := by
    intro q _ v u
    rw [dx,dx]
    exact (w.hgMetric_eq t ht q v u).symm

def unit (y : M) : (immersion w ht hσ hd y).Normal where
  ν := fun q => w.ν (q,t)
  smooth := fun q _ => (ν_sm w).comp (contMDiff_id.prodMk contMDiff_const) q
  unit := fun q _ => (w.hν_unit (q,t) ht).trans hσ
  ortho := by
    intro q _ v
    change b.B (w.ν (q,t)) (mvfderiv I (fun u => w.x (u,t)) q v) = 0
    rw [dx]
    exact w.hν_orth (q,t) ht v

omit [T2Space M] [BoundarylessManifold I M] in
theorem second (u v : TangentSpace I z) :
    w.gMetric t ht z ((unit w ht hσ hd z).A z u) v = w.h (z,t) u v := by
  refine ((unit w ht hσ hd z).second u v).trans ?_
  change b.B (mvfderiv I (fun q => (w.ν (q,t) : A)) z u)
    (mvfderiv I (fun q => w.x (q,t)) z v) = _
  rw [dν,dx]
  rfl

omit [T2Space M] [BoundarylessManifold I M] in
theorem shape_eq (z : M) : (unit w ht hσ hd z).A z = w.shapeEnd (z,t) := by
  let n := unit w ht hσ hd z
  ext u
  have he := n.weingarten hd (y := z) (mem_univ _) u
  change mvfderiv I (fun q => (w.ν (q,t) : A)) z u =
    mvfderiv I (fun q => w.x (q,t)) z (n.A z u) at he
  rw [dν,dx] at he
  exact ((congrArg (w.tanProj (z,t)) he).trans (w.htanProj_dx (z,t) ht _)).symm

include hσ hd in
omit [BoundarylessManifold I M] in
theorem gauss (u v r s : TangentSpace I z) :
    nondegRm (w.gMetric t ht) z u v r s =
    -(w.h (z,t) u s * w.h (z,t) v r - w.h (z,t) v s * w.h (z,t) u r) := by
  let n := unit w ht hσ hd z
  have hg := n.gauss hd (y := z) (mem_univ _) u v r
  let := nondegLCContMDiff (w.gMetric t ht)
  change (w.gMetric t ht).leviCivitaConnection.curvatureTensor z u v r =
    w.gMetric t ht z (n.A z u) r • n.A z v - w.gMetric t ht z (n.A z v) r • n.A z u at hg
  have hs (a c : TangentSpace I z) : w.gMetric t ht z (n.A z a) c = w.h (z,t) a c :=
    second w ht hσ hd a c
  rw [nondegRm,hg, map_sub, FunLike.coe_sub, Pi.sub_apply]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hs]
  ring

include hσ hd in
omit [T2Space M] [BoundarylessManifold I M] in
theorem pair (u v : TangentSpace I z) :
    w.gMetric t ht z (w.shapeEnd (z,t) u) v = w.h (z,t) u v := by
  rw [← shape_eq w ht hσ hd z]
  exact second w ht hσ hd u v

include ht in
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem symm (u v : TangentSpace I z) : w.h (z,t) u v = w.h (z,t) v u := by
  have he := (w.gTildeMetric t ht).apply_comm z u v
  rw [w.hgTilde_eq, w.hgTilde_eq] at he
  exact mul_left_cancel₀ (inv_ne_zero (w.hf_ne _ _ ht)) he

include hσ hd in
omit [T2Space M] [BoundarylessManifold I M] in
theorem basis (z : M) :
    ∃ (e : Module.Basis (Fin 3) ℝ (TangentSpace I z)) (κ : Fin 3 → ℝ),
      (∀ i, 0 < κ i) ∧ IsOrthonormal (w.gMetric t ht) e ∧
        ∀ i, w.shapeEnd (z,t) (e i) = κ i • e i := by
  refine principal_frame hd (w.gMetric t ht z) (w.shapeEnd (z,t))
    ((w.gMetric t ht).apply_comm z) (w.hg_pos t ht z) ?_ ?_
  · intro u v
    exact (pair w ht hσ hd u v).trans ((symm w ht u v).trans
      ((pair w ht hσ hd v u).symm.trans ((w.gMetric t ht).apply_comm z _ _)))
  · intro u hu
    exact (pair w ht hσ hd u u).symm ▸ (show 0 < w.h (z,t) u u from w.hh_pos (z,t) ht u hu)

end Slice

end HarnackFlows.CrossCurvature.Uniqueness
