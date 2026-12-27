import HarnackFlows.Harnack.Relabel
import HarnackFlows.PDE.Localization

/-!
# Restriction of an open-time solution to an interior slab

To work on [a,b] inside (0,T), we replace the time t by τ(a + t), where
τ takes all real numbers into (0,T) and agrees with the identity near [a,b].
The spatial differential is unchanged. The time derivative of the new clock
is one on [0,b − a], including its endpoints.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]

/-- A strictly convex spacelike family on the open time interval (0,T).
Only values and derivatives at interior times enter the hypotheses. -/
structure InteriorFamily (gN : ContMDiffNondegenerateMetric (I := IN) (M := N)) where
  /-- Time horizon `T > 0`. -/
  T : ℝ
  hT : 0 < T
  /-- Causal sign `σ = gN(ν, ν) ∈ {-1, 1}` (`+1` Riemannian, `-1` Lorentzian). -/
  σ : ℝ
  hσ : σ ^ 2 = 1
  /-- Smooth 1-parameter family of hypersurface immersions `x : M × ℝ → N`. -/
  x : M × ℝ → N
  hx_sm : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T → ContMDiffAt (I.prod 𝓘(ℝ)) IN ∞ x q
  /-- Smooth unit normal field `ν` along `x`. -/
  ν : ∀ p : M × ℝ, TangentSpace IN (x p)
  hν_sm : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T →
    ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞ (fun p => TotalSpace.mk' EN (x p) (ν p)) q
  hν_unit : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → gN (x p) (ν p) (ν p) = σ
  hν_orth : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → ∀ v : TangentSpace I p.1,
    gN (x p) (ν p) (mfderiv (I.prod 𝓘(ℝ)) IN x p (v, (0 : ℝ))) = 0
  /-- Codimension-1 orthogonal tangential projection `tanProj p : T_{x p} N →L[ℝ] T_{p.1} M`. -/
  tanProj : ∀ p : M × ℝ, TangentSpace IN (x p) →L[ℝ] TangentSpace I p.1
  htanProj_decomp : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → ∀ ξ : TangentSpace IN (x p),
    ξ = mfderiv (I.prod 𝓘(ℝ)) IN x p (tanProj p ξ, (0 : ℝ)) + (σ * gN (x p) ξ (ν p)) • ν p
  htanProj_dx : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → ∀ v : TangentSpace I p.1,
    tanProj p (mfderiv (I.prod 𝓘(ℝ)) IN x p (v, (0 : ℝ))) = v
  /-- Induced spacelike Riemannian metric `g_t = x_t^* gN` for each `t ∈ (0, T)`. -/
  gMetric : ∀ t ∈ Set.Ioo 0 T, ContMDiffNondegenerateMetric (I := I) (M := M)
  hgMetric_eq : ∀ t (ht : t ∈ Set.Ioo 0 T) (y : M) (v w : TangentSpace I y),
    gMetric t ht y v w =
      gN (x (y, t)) (mfderiv (I.prod 𝓘(ℝ)) IN x (y, t) (v, (0 : ℝ)))
        (mfderiv (I.prod 𝓘(ℝ)) IN x (y, t) (w, (0 : ℝ)))
  hg_pos : ∀ t (ht : t ∈ Set.Ioo 0 T) (y : M) (v : TangentSpace I y),
    v ≠ 0 → 0 < gMetric t ht y v v
  /-- Smooth nowhere-vanishing speed function `f : M → ℝ → ℝ` on `M × (0, T)`. -/
  f : M → ℝ → ℝ
  hf_sm : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T →
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ => f p.1 p.2) q
  hf_ne : ∀ y : M, ∀ t ∈ Set.Ioo 0 T, f y t ≠ 0
  /-- Strict convexity: `h(v, v) > 0` for all nonzero `v ∈ T_y M`, `t ∈ (0, T)`. -/
  hh_pos : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → ∀ v : TangentSpace I p.1, v ≠ 0 →
    0 < gN (x p) (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x ν p (v, (0 : ℝ)))
          (mfderiv (I.prod 𝓘(ℝ)) IN x p (v, (0 : ℝ)))
  /-- Smooth nondegenerate affine fundamental form `g̃_t = h_t / f_t` for each `t ∈ (0, T)`
  (positive definite when `f > 0`, negative definite when `f < 0`). -/
  gTildeMetric : ∀ t ∈ Set.Ioo 0 T, ContMDiffNondegenerateMetric (I := I) (M := M)
  hgTilde_eq : ∀ t (ht : t ∈ Set.Ioo 0 T) (y : M) (v w : TangentSpace I y),
    gTildeMetric t ht y v w =
      (f y t)⁻¹ * gN (x (y, t))
        (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x ν (y, t) (v, (0 : ℝ)))
        (mfderiv (I.prod 𝓘(ℝ)) IN x (y, t) (w, (0 : ℝ)))
  /-- Smooth spatial `h`-gradient `V = grad_h f` satisfying `h(V, X) = X(f)`. -/
  V_field : ∀ y : M, ℝ → TangentSpace I y
  hV_sm : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T →
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞ (fun p : M × ℝ => TotalSpace.mk' E p.1 (V_field p.1 p.2)) q
  hV_grad : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → ∀ v : TangentSpace I p.1,
    gN (x p) (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x ν p (V_field p.1 p.2, (0 : ℝ)))
      (mfderiv (I.prod 𝓘(ℝ)) IN x p (v, (0 : ℝ))) =
      mvfderiv I (fun y => f y p.2) p.1 v

namespace InteriorFamily

variable {I M} {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (x : InteriorFamily I M gN)

/-- Spatial differential of the original immersion. -/
def dx (q : M × ℝ) (v : TangentSpace I q.1) : TangentSpace IN (x.x q) :=
  mfderiv (I.prod 𝓘(ℝ)) IN x.x q (v, (0 : ℝ))

/-- Velocity in the original labels. -/
def xdot (q : M × ℝ) : TangentSpace IN (x.x q) :=
  mfderiv (I.prod 𝓘(ℝ)) IN x.x q (dtField I q)

/-- Covariant spatial derivative along the immersion. -/
def Dx (S : ∀ q : M × ℝ, TangentSpace IN (x.x q)) (q : M × ℝ) (v : TangentSpace I q.1) :
    TangentSpace IN (x.x q) :=
  gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x.x S q (v, (0 : ℝ))

/-- Second fundamental form. -/
def h (q : M × ℝ) (v w : TangentSpace I q.1) : ℝ :=
  gN (x.x q) (x.Dx x.ν q v) (x.dx q w)

/-- Weingarten operator. -/
def shape (q : M × ℝ) (v : TangentSpace I q.1) : TangentSpace I q.1 :=
  x.tanProj q (x.Dx x.ν q v)

/-- Standard velocity in (1.2), prescribed for 0 < t < T. -/
def Standard : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 x.T → x.xdot q = (-x.σ * x.f q.1 q.2) • x.ν q

variable {a b : ℝ} (τ : TimeClamp 0 a b x.T)

/-- Time change with origin a. -/
def slabMap : M × ℝ → M × ℝ :=
  Prod.map id (fun t => τ.time (a + t))

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N]

theorem slabMap_smooth : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (x.slabMap τ) := by
  have hs : ContDiff ℝ ∞ (fun t => τ.time (a + t)) :=
    τ.smooth.comp (contDiff_const.add contDiff_id)
  exact contMDiff_fst.prodMk (hs.contMDiff.comp contMDiff_snd)

theorem slabMap_space (q : M × ℝ) (v : TangentSpace I q.1) :
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (x.slabMap τ) q (v, (0 : ℝ)) = (v, (0 : ℝ)) := by
  have hs : ContDiff ℝ ∞ (fun t => τ.time (a + t)) :=
    τ.smooth.comp (contDiff_const.add contDiff_id)
  rw [slabMap, mfderiv_prodMap mdifferentiableAt_id (hs.contMDiff.mdifferentiable (by simp) _),
    mfderiv_id]
  exact Prod.ext rfl (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t => τ.time (a + t)) q.2).map_zero

theorem slabMap_time {q : M × ℝ} (hq : q.2 ∈ Icc 0 (b - a)) :
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (x.slabMap τ) q (dtField I q) =
      dtField I (x.slabMap τ q) := by
  have ht : a + q.2 ∈ Icc a b := ⟨le_add_of_nonneg_right hq.1, by linarith [hq.2]⟩
  have hd : HasDerivAt (fun t => τ.time (a + t)) 1 q.2 := by
    have h := (τ.hasDerivAt ht).comp q.2 ((hasDerivAt_id q.2).const_add a)
    rw [one_mul] at h
    exact h
  have hm := hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt
  rw [slabMap, mfderiv_prodMap mdifferentiableAt_id hm.mdifferentiableAt,
    mfderiv_id, hm.mfderiv]
  exact Prod.ext rfl (one_smul ℝ (1 : ℝ))

theorem slab_dx (q : M × ℝ) (v : TangentSpace I q.1) :
    mfderiv (I.prod 𝓘(ℝ)) IN (x.x ∘ x.slabMap τ) q (v, (0 : ℝ)) =
      x.dx (x.slabMap τ q) v := by
  have h := (x.slabMap_smooth τ q).mdifferentiableAt (by simp)
  have hx := (x.hx_sm (x.slabMap τ q) (τ.mem _)).mdifferentiableAt (by simp)
  erw [mfderiv_comp_apply q hx h, x.slabMap_space τ q v]
  rfl

theorem slab_Dx (q : M × ℝ) (v : TangentSpace I q.1) :
    gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) (x.x ∘ x.slabMap τ)
      (fun z => x.ν (x.slabMap τ z)) q (v, (0 : ℝ)) =
      x.Dx x.ν (x.slabMap τ q) v := by
  have h := (x.slabMap_smooth τ q).mdifferentiableAt (by simp)
  have hx := (x.hx_sm (x.slabMap τ q) (τ.mem _)).mdifferentiableAt (by simp)
  have hν := mdifferentiableAt_sectionCoord x.x x.ν
    ((x.hν_sm (x.slabMap τ q) (τ.mem _)).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (x.x (x.slabMap τ q)))
  erw [gN.leviCivitaConnection.alongMap_comp (f := x.x) (V := x.ν) (g := x.slabMap τ) h hx hν,
    ContinuousLinearMap.comp_apply, x.slabMap_space τ q v]
  rfl

/-- Smooth extension of the geometric data on [a,b], with time origin a. -/
def onSlab (hab : a < b) : SpacelikeFamily I M gN where
  T := b - a
  hT := sub_pos.mpr hab
  σ := x.σ
  hσ := x.hσ
  x := x.x ∘ x.slabMap τ
  hx_sm := fun q => (x.hx_sm (x.slabMap τ q) (τ.mem _)).comp q (x.slabMap_smooth τ q)
  ν := fun q => x.ν (x.slabMap τ q)
  hν_sm := fun q => (x.hν_sm (x.slabMap τ q) (τ.mem _)).comp q (x.slabMap_smooth τ q)
  hν_unit := fun q _ => x.hν_unit (x.slabMap τ q) (τ.mem _)
  hν_orth := by
    intro q _ v
    rw [x.slab_dx]
    exact x.hν_orth (x.slabMap τ q) (τ.mem _) v
  tanProj := fun q => x.tanProj (x.slabMap τ q)
  htanProj_decomp := by
    intro q _ ξ
    rw [x.slab_dx]
    exact x.htanProj_decomp (x.slabMap τ q) (τ.mem _) ξ
  htanProj_dx := by
    intro q _ v
    rw [x.slab_dx]
    exact x.htanProj_dx (x.slabMap τ q) (τ.mem _) v
  gMetric := fun t _ => x.gMetric (τ.time (a + t)) (τ.mem _)
  hgMetric_eq := by
    intro t _ y v w
    rw [x.slab_dx, x.slab_dx]
    exact x.hgMetric_eq _ (τ.mem (a + t)) y v w
  hg_pos := fun t _ => x.hg_pos _ (τ.mem (a + t))
  f := fun y t => x.f y (τ.time (a + t))
  hf_sm := fun q => (x.hf_sm (x.slabMap τ q) (τ.mem _)).comp q (x.slabMap_smooth τ q)
  hf_ne := fun y t _ => x.hf_ne y _ (τ.mem (a + t))
  hh_pos := by
    intro q _ v hv
    rw [x.slab_dx, x.slab_Dx]
    exact x.hh_pos (x.slabMap τ q) (τ.mem _) v hv
  gTildeMetric := fun t _ => x.gTildeMetric (τ.time (a + t)) (τ.mem _)
  hgTilde_eq := by
    intro t _ y v w
    rw [x.slab_dx, x.slab_Dx]
    exact x.hgTilde_eq _ (τ.mem (a + t)) y v w
  V_field := fun y t => x.V_field y (τ.time (a + t))
  hV_sm := fun q => (x.hV_sm (x.slabMap τ q) (τ.mem _)).comp q (x.slabMap_smooth τ q)
  hV_grad := by
    intro q _ v
    rw [x.slab_dx, x.slab_Dx]
    exact x.hV_grad (x.slabMap τ q) (τ.mem _) v

variable (hab : a < b)

theorem onSlab_dx (q : M × ℝ) (v : TangentSpace I q.1) :
    (x.onSlab τ hab).dx q v = x.dx (q.1, τ.time (a + q.2)) v :=
  x.slab_dx τ q v

theorem onSlab_Dx (q : M × ℝ) (v : TangentSpace I q.1) :
    (x.onSlab τ hab).Dx (x.onSlab τ hab).ν q v = x.Dx x.ν (q.1, τ.time (a + q.2)) v :=
  x.slab_Dx τ q v

theorem onSlab_shape (q : M × ℝ) (v : TangentSpace I q.1) :
    (x.onSlab τ hab).shape q v = x.shape (q.1, τ.time (a + q.2)) v :=
  congrArg (x.tanProj (x.slabMap τ q)) (x.slab_Dx τ q v)

theorem onSlab_h (q : M × ℝ) (v w : TangentSpace I q.1) :
    (x.onSlab τ hab).h q v w = x.h (q.1, τ.time (a + q.2)) v w :=
  congrArg₂ (fun V W => gN (x.x (x.slabMap τ q)) V W) (x.slab_Dx τ q v) (x.slab_dx τ q w)

theorem onSlab_xdot {q : M × ℝ} (hq : q.2 ∈ Icc 0 (b - a)) :
    (x.onSlab τ hab).xdot q = x.xdot (q.1, τ.time (a + q.2)) := by
  have h := (x.slabMap_smooth τ q).mdifferentiableAt (by simp)
  have hx := (x.hx_sm (x.slabMap τ q) (τ.mem _)).mdifferentiableAt (by simp)
  change mfderiv (I.prod 𝓘(ℝ)) IN (x.x ∘ x.slabMap τ) q (dtField I q) = _
  erw [mfderiv_comp_apply q hx h, x.slabMap_time τ hq]
  rfl

/-- The extension follows (1.2) throughout the translated open slab. -/
theorem standard_onSlab (hx : x.Standard) : (x.onSlab τ hab).Standard := by
  intro q hq
  rw [x.onSlab_xdot τ hab ⟨hq.1.le, hq.2.le⟩]
  exact hx (x.slabMap τ q) (τ.mem _)

theorem onSlab_f (y : M) {t : ℝ} (ht : t ∈ Icc 0 (b - a)) :
    (x.onSlab τ hab).f y t = x.f y (a + t) :=
  congrArg (x.f y) (τ.eq ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩)

theorem onSlab_deriv (y : M) {t : ℝ} (ht : t ∈ Icc 0 (b - a)) :
    deriv ((x.onSlab τ hab).f y) t = deriv (x.f y) (a + t) := by
  have hm : a + t ∈ Icc a b := ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  have he : (x.onSlab τ hab).f y =ᶠ[𝓝 t] fun s => x.f y (a + s) := by
    have hc : Continuous (fun s : ℝ => a + s) := continuous_const.add continuous_id
    filter_upwards [(τ.eventuallyEq hm).comp_tendsto (hc.tendsto t)] with s hs
    exact congrArg (x.f y) hs
  rw [he.deriv_eq, deriv_comp_const_add]

end InteriorFamily
end HarnackFlows
