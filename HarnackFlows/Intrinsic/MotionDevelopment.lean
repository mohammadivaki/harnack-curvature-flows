import HarnackFlows.Intrinsic.MotionRealization

/-!
# Development from one interior slice

The ordered frame consists of the position, the unit normal and the
three images of the coordinate fields. Its components solve a linear
system in the original parametrization. The equations hold on the
whole open time interval of the metric flow.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {b : Metric I M} {s t : ℝ} {x : M}
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {η : Minkowski L}

open Motion

namespace Shape

variable (a : Shape b) (c : Patch I M) {d : Immersion b s η} (n : d.Normal)


structure Development (U : Set M) where
  open_U : IsOpen U
  pos : M × ℝ → L
  normal : M × ℝ → L
  smooth : ∀ x ∈ U, ∀ t ∈ Ioo 0 b.T,
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,L) ∞ pos (x,t)
  regular : ∀ x ∈ U, ∀ t ∈ Ioo 0 b.T,
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,L) ∞ normal (x,t)
  pos_start : ∀ x ∈ U, pos (x,s) = d.x x
  normal_start : ∀ x ∈ U, normal (x,s) = n.ν x
  metric : ∀ x ∈ U, ∀ t ∈ Ioo 0 b.T, ∀ v w,
    η.B (mvfderiv I (fun y => pos (y,t)) x v) (mvfderiv I (fun y => pos (y,t)) x w) =
      b.g t x v w
  unit : ∀ x ∈ U, ∀ t ∈ Ioo 0 b.T, η.B (normal (x,t)) (normal (x,t)) = -1
  ortho : ∀ x ∈ U, ∀ t ∈ Ioo 0 b.T, ∀ v,
    η.B (normal (x,t)) (mvfderiv I (fun y => pos (y,t)) x v) = 0
  weingarten : ∀ x ∈ U, ∀ t ∈ Ioo 0 b.T, ∀ v,
    mvfderiv I (fun y => normal (y,t)) x v =
      mvfderiv I (fun y => pos (y,t)) x (a.A t x v)
  velocity : ∀ x ∈ U, ∀ t ∈ Ioo 0 b.T, HasDerivAt (fun u => pos (x,u))
    (a.speed x t • normal (x,t)) t
  normal_dt : ∀ x ∈ U, ∀ t ∈ Ioo 0 b.T, HasDerivAt (fun u => normal (x,u))
    (mvfderiv I (fun y => pos (y,t)) x (a.A t x (a.tangential x t))) t
  tangent_dt : ∀ x ∈ U, ∀ t ∈ Ioo 0 b.T, ∀ v,
    HasDerivAt (fun u => mvfderiv I (fun y => pos (y,u)) x v)
      (a.speed x t • mvfderiv I (fun y => pos (y,t)) x (a.A t x v) +
        b.g t x (a.A t x (a.tangential x t)) v • normal (x,t)) t

def developPatch [BoundarylessManifold I M] (hd : Module.finrank ℝ E = 3)
    (hs : s ∈ Ioo 0 b.T) (hu : c.U ⊆ d.U)
    (ha : ∀ x ∈ c.U, n.A x = a.A s x) : a.Development n c.U := by
  let w := c.transport (a.motion c).full (data c n) (data_smooth c n hu) hs
  have h := compatible hd hs hu ha w
  refine ⟨c.open_U,w.pos,w.col none,fun x hx t ht => w.smooth none (x,t) ⟨hx,ht⟩,
    fun x hx t ht => w.smooth (some none) (x,t) ⟨hx,ht⟩,fun x hx => w.start none x hx,
    fun x hx => w.start (some none) x hx,fun _ hx _ ht => h.isometry hx ht,
    fun _ hx _ ht => h.normal_unit hx ht,fun _ hx _ ht => h.normal_ortho hx ht,
    fun _ hx _ ht => h.normal_dx hx ht,?_,fun _ hx _ ht => h.normal_dt hx ht,
    fun _ hx _ ht => h.tangent_dt hx ht⟩
  intro x hx t ht
  rw [← a.motion_speed c hx ht]
  exact w.pos_time hx ht

namespace Development

variable {a n} {U W : Set M} (D : a.Development n U)

def dx (x : M) (t : ℝ) := mvfderiv I (fun y => D.pos (y,t)) x

def frame (x : M) (t : ℝ) : Option Idx → L
  | none => D.pos (x,t)
  | some none => D.normal (x,t)
  | some (some i) => D.dx x t (c.e i x)

omit [FiniteDimensional ℝ L] in
lemma frame_start (hx : x ∈ U) :
    D.frame c x s = fun i => data c n i x := by
  have he : (fun y => D.pos (y,s)) =ᶠ[𝓝 x] d.x := by
    filter_upwards [D.open_U.mem_nhds hx] with y hy using D.pos_start y hy
  funext i
  match i with
  | none => exact D.pos_start _ hx
  | some none => exact D.normal_start _ hx
  | some (some j) =>
    change mvfderiv I (fun y => D.pos (y,s)) x _ = mvfderiv I d.x x _
    rw [he.mvfderiv_eq]

omit [FiniteDimensional ℝ L] in
lemma representation (p : Pair (c.Ring b.T)) (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    (∑ j, c.atPoint b.T ⟨(x,t),hx,ht⟩ (coord p j) • D.frame c x t (some j)) =
      D.dx x t (c.field b.T p.1 t x) + c.atPoint b.T ⟨(x,t),hx,ht⟩ p.2 • D.normal (x,t) := by
  rw [Fintype.sum_option,c.field_eval _ _ hx ht,c.frame_apply,map_sum,add_comm]
  simp only [coord,map_smul,frame]
  rfl

omit [FiniteDimensional ℝ L] in
lemma frame_deriv (hx : x ∈ c.U) (hu : x ∈ U) (ht : t ∈ Ioo 0 b.T) :
    HasDerivAt (D.frame c x) (c.system (a.motion c).full x t (D.frame c x t)) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  simp only [Patch.system,c.raw_eq b.T _ (p := (x,t)) ⟨hx,ht⟩]
  rw [Fintype.sum_option]
  cases i with
  | none =>
    rw [Fintype.sum_option]
    simp only [ChartFlow.full,map_zero,zero_smul,zero_add,ite_true,reduceCtorEq,ite_false,
      Finset.sum_const_zero,add_zero,a.motion_speed _ hx ht]
    exact D.velocity _ hu _ ht
  | some i =>
    simp only [ChartFlow.full,map_zero,zero_smul,zero_add,ChartFlow.components]
    rw [D.representation c _ hx ht]
    cases i with
    | none =>
      have hz : DiffOp.vec (a.motion c).d.time 0 = 0 := by ext; simp [DiffOp.vec]
      simp only [ChartFlow.temporal,basis,hz,Matrix.mulVec_zero,smul_zero,zero_add,one_smul,
        Derivation.map_one_eq_zero,map_zero,zero_smul,add_zero]
      have he : c.field b.T ((a.motion c).A *ᵥ (a.motion c).V) t x =
          a.A t x (a.tangential x t) := by
        rw [a.tangential_eq c hx ht]
        exact a.shape_apply c _ hx ht
      rw [he]
      exact D.normal_dt _ hu _ ht
    | some i =>
      have hz : DiffOp.vec (a.motion c).d.time (unitVec i) = 0 := by
        ext k
        simp [DiffOp.vec,unitVec,Pi.single_apply,apply_ite]
      simp only [ChartFlow.temporal,basis,hz,zero_add,zero_smul,add_zero,map_zero]
      rw [c.field_smul _ _ _ hx ht,a.motion_speed _ hx ht,map_smul]
      have ha : c.field b.T ((a.motion c).A *ᵥ unitVec i) t x = a.A t x (c.e i x) := by
        rw [← c.unit_field i hx ht]
        exact a.shape_apply c _ hx ht
      have hh : c.atPoint b.T ⟨(x,t),hx,ht⟩ ((a.motion c).h (a.motion c).V (unitVec i)) =
          b.g t x (a.A t x (a.tangential x t)) (c.e i x) := by
        rw [a.tangential_eq c hx ht,← c.unit_field i hx ht]
        exact a.second_eval c _ _ hx ht
      rw [ha,hh]
      exact D.tangent_dt _ hu _ ht (c.e i x)

omit [FiniteDimensional ℝ L] in
theorem agree (hd : Module.finrank ℝ E = 3) (D' : a.Development n W)
    (hs : s ∈ Ioo 0 b.T) (hx : x ∈ U) (hx' : x ∈ W) (ht : t ∈ Ioo 0 b.T) :
    D.pos (x,t) = D'.pos (x,t) ∧ D.normal (x,t) = D'.normal (x,t) := by
  obtain ⟨c,hc⟩ := Patch.exists_at I hd x
  have he := Motion.unique (c.system_smooth (F := L) (a.motion c).full) c.open_U hc hs ht
    (y := D.frame c x) (z := D'.frame c x)
    (fun _ hr => D.frame_deriv c hc hx hr) (fun _ hr => D'.frame_deriv c hc hx' hr)
    ((D.frame_start c hx).trans (D'.frame_start c hx').symm)
  exact ⟨congrFun he none,congrFun he (some none)⟩

end Development

end Shape

end HarnackFlows.CrossCurvature
