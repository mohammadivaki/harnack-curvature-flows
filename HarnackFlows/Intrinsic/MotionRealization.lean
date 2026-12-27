import HarnackFlows.Intrinsic.Scalar
import HarnackFlows.Intrinsic.MotionSlice

/-!
# Realization of the frame on a coordinate patch

The first column of the enlarged system gives the position and the
second column gives its normal. We identify the remaining columns with
the spatial derivatives of the first column and recover the metric.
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


structure Compatible (w : a.System c n) : Prop where
  spatial : ∀ l i j, w.spatial l i j = 0
  dx : ∀ l i, w.displacement l i = 0
  gram : ∀ i j, w.gram η.B i j = (a.motion c).gamma (basis i) (basis j)

variable {a c n} {w : a.System c n}

theorem compatible (hd : Module.finrank ℝ E = 3)
    (hs : s ∈ Ioo 0 b.T) (hu : c.U ⊆ d.U)
    (ha : ∀ x ∈ c.U, n.A x = a.A s x) (w : a.System c n) : Compatible a c n w := by
  have he (l : L →L[ℝ] ℝ) (i : Fin 3) : ∀ j, w.spatial l i j = 0 :=
    w.spatial_zero rfl hs l i
      (fun x hx => a.initial_spatial c n w hd hx hs hu (ha x hx) l i)
  exact ⟨he,fun l i => w.displacement_zero rfl hs l i (he l i none)
    (fun x hx => a.initial_dx c n w hx hs hu l i),
    w.gram_eq η.B rfl hs (fun x hx => a.initial_gram c n hx hs hu)⟩

namespace Compatible

variable (h : Compatible a c n w)

omit [FiniteDimensional ℝ L] in
lemma row_dir (l : L →L[ℝ] ℝ) (i : Fin 3) (j : Option Idx) (hx : x ∈ c.U)
    (ht : t ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ ((a.motion c).d.along (unitVec i) (w.row l j)) =
      l (mvfderiv I (fun y => w.val j (y,t)) x (c.e i x)) := by
  have he := c.spatial_eq b.T (a := w.row l j) ht (f := l ∘ fun y => w.val j (y,t))
    (fun _ _ => rfl) hx
  change c.atPoint b.T ⟨(x,t),hx,ht⟩ ((c.directions b.T).along (unitVec i) (w.row l j)) = _
  rw [c.along_eval _ _ _ hx ht,he.mvfderiv_eq,c.unit_field _ hx ht]
  have hv := (w.smooth j (x,t) ⟨hx,ht⟩).comp x
    (f := fun y => (y,t)) (contMDiffAt_id.prodMk contMDiffAt_const)
  exact l.mvfderiv_comp_apply (hv.mdifferentiableAt (by simp)) _

include h

omit [FiniteDimensional ℝ L] in
lemma position_dx (i : Fin 3) (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    mvfderiv I (fun y => w.pos (y,t)) x (c.e i x) = w.col (some i) (x,t) := by
  apply sub_eq_zero.mp
  apply η.nondeg
  intro v
  have he := congrArg (c.atPoint b.T ⟨(x,t),hx,ht⟩) (h.dx (η.B v) i)
  rw [Patch.Solution.displacement,map_sub,row_dir _ _ _ hx ht,map_zero] at he
  rw [η.symm,map_sub]
  exact he

omit [FiniteDimensional ℝ L] in
lemma read_eval (l : L →L[ℝ] ℝ) (p : Pair (c.Ring b.T)) (hx : x ∈ c.U)
    (ht : t ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ (ChartFlow.read (w.component l) p) =
      l (mvfderiv I (fun y => w.pos (y,t)) x (c.field b.T p.1 t x) +
        c.atPoint b.T ⟨(x,t),hx,ht⟩ p.2 • w.col none (x,t)) := by
  change c.atPoint b.T ⟨(x,t),hx,ht⟩ (∑ i, coord p i * w.component l i) = _
  rw [Fintype.sum_option, map_add, map_sum,c.field_eval _ _ hx ht,c.frame_apply]
  simp only [map_mul,Patch.Solution.component,Patch.Solution.row_eval,
    coord,map_add,map_smul,map_sum,smul_eq_mul,Evaluation.vec,h.position_dx _ hx ht]
  rw [add_comm]
  rfl

omit [FiniteDimensional ℝ L] in
lemma normal_dx (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) (v : TangentSpace I x) :
    mvfderiv I (fun y => w.col none (y,t)) x v =
      mvfderiv I (fun y => w.pos (y,t)) x (a.A t x v) := by
  obtain ⟨V,rfl⟩ := (c.frame x hx).surjective v
  rw [c.frame_apply,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_smul]
  congr 1
  apply sub_eq_zero.mp
  apply η.nondeg
  intro y
  let l := η.B y
  have he := h.spatial l i none
  change (a.motion c).d.along (unitVec i) (ChartFlow.read (w.component l) (basis none)) -
      ChartFlow.read (w.component l) ((a.motion c).space (unitVec i) (basis none)) = 0 at he
  have hz : (a.motion c).cov (unitVec i) 0 = 0 := by
    simpa using (a.motion c).cov_sub_right (unitVec i) 0 0
  have hh := congrArg (c.atPoint b.T ⟨(x,t),hx,ht⟩) he
  rw [map_sub,ChartFlow.read_basis,Patch.Solution.component,row_dir _ _ _ hx ht,
    h.read_eval l _ hx ht,map_zero] at hh
  simp only [ChartFlow.space,basis,hz,one_smul,zero_add,Derivation.map_one_eq_zero,map_zero,
    zero_smul,add_zero] at hh
  have ha : c.field b.T ((a.motion c).A *ᵥ unitVec i) t x = a.A t x (c.e i x) := by
    rw [← c.unit_field i hx ht]
    exact a.shape_apply c _ hx ht
  rw [ha] at hh
  rw [η.symm,map_sub]
  exact hh

omit [FiniteDimensional ℝ L] in
lemma gram_value (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) (i j : Idx) :
    η.B (w.col i (x,t)) (w.col j (x,t)) =
      b.g t x (c.field b.T (basis i).1 t x) (c.field b.T (basis j).1 t x) -
        c.atPoint b.T ⟨(x,t),hx,ht⟩ (basis i).2 *
          c.atPoint b.T ⟨(x,t),hx,ht⟩ (basis j).2 := by
  rw [← a.field_inner c _ _ hx ht, ← h.gram]
  rfl

omit [FiniteDimensional ℝ L] in
lemma normal_unit (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    η.B (w.col none (x,t)) (w.col none (x,t)) = -1 := by
  rw [h.gram_value hx ht]
  simp [basis,c.field_eval _ _ hx ht,Evaluation.vec]

omit [FiniteDimensional ℝ L] in
lemma normal_ortho (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) (v : TangentSpace I x) :
    η.B (w.col none (x,t)) (mvfderiv I (fun y => w.pos (y,t)) x v) = 0 := by
  obtain ⟨V,rfl⟩ := (c.frame x hx).surjective v
  rw [c.frame_apply,map_sum,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul,h.position_dx _ hx ht,map_smul,h.gram_value hx ht]
  simp [basis,c.field_eval _ _ hx ht,Evaluation.vec]

omit [FiniteDimensional ℝ L] in
lemma isometry (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) (v u : TangentSpace I x) :
    η.B (mvfderiv I (fun y => w.pos (y,t)) x v)
      (mvfderiv I (fun y => w.pos (y,t)) x u) = b.g t x v u := by
  obtain ⟨V,rfl⟩ := (c.frame x hx).surjective v
  obtain ⟨U,rfl⟩ := (c.frame x hx).surjective u
  rw [c.frame_apply,c.frame_apply]
  simp only [map_sum,sum_apply,map_smul,smul_apply,h.position_dx _ hx ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.gram_value hx ht]
  simp [basis,c.unit_field _ hx ht]

omit [FiniteDimensional ℝ L] in
lemma eval_vector (p : Pair (c.Ring b.T)) (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    (∑ j, c.atPoint b.T ⟨(x,t),hx,ht⟩ (coord p j) • w.col j (x,t)) =
      mvfderiv I (fun y => w.pos (y,t)) x (c.field b.T p.1 t x) +
        c.atPoint b.T ⟨(x,t),hx,ht⟩ p.2 • w.col none (x,t) := by
  rw [Fintype.sum_option,c.field_eval _ _ hx ht,c.frame_apply,map_sum,add_comm]
  simp only [coord,map_smul,h.position_dx _ hx ht]
  rfl

omit [FiniteDimensional ℝ L] in
lemma normal_dt (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    HasDerivAt (fun u => w.col none (x,u))
      (mvfderiv I (fun y => w.pos (y,t)) x (a.A t x (a.tangential x t))) t := by
  have hh := w.col_time none hx ht
  simp only [ChartFlow.components] at hh
  rw [h.eval_vector _ hx ht] at hh
  have hz : DiffOp.vec (a.motion c).d.time 0 = 0 := by ext; simp [DiffOp.vec]
  simp only [ChartFlow.temporal,basis,hz,Matrix.mulVec_zero,smul_zero,zero_add,one_smul,
    Derivation.map_one_eq_zero,map_zero,zero_smul,add_zero] at hh
  rw [a.tangential_eq c hx ht, ← a.shape_apply c _ hx ht]
  exact hh

omit [FiniteDimensional ℝ L] in
lemma column_dt (i : Fin 3) (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    HasDerivAt (fun u => w.col (some i) (x,u))
      (a.speed x t • mvfderiv I (fun y => w.pos (y,t)) x (a.A t x (c.e i x)) +
        b.g t x (a.A t x (a.tangential x t)) (c.e i x) • w.col none (x,t)) t := by
  have hh := w.col_time (some i) hx ht
  simp only [ChartFlow.components] at hh
  rw [h.eval_vector _ hx ht] at hh
  have hz : DiffOp.vec (a.motion c).d.time (unitVec i) = 0 := by
    ext k
    simp [DiffOp.vec,unitVec,Pi.single_apply,apply_ite]
  simp only [ChartFlow.temporal,basis,hz,zero_add,zero_smul,add_zero,map_zero] at hh
  rw [c.field_smul _ _ _ hx ht,a.motion_speed _ hx ht,map_smul] at hh
  change HasDerivAt _ (a.speed x t • mvfderiv I (fun y => w.pos (y,t)) x
    (c.field b.T (a.shapeMatrix c *ᵥ unitVec i) t x) +
    c.atPoint b.T ⟨(x,t),hx,ht⟩ (a.second c (a.V c) (unitVec i)) • w.col none (x,t)) t at hh
  rw [a.shape_apply _ _ hx ht,c.unit_field _ hx ht,a.second_eval _ _ _ hx ht,
    c.unit_field _ hx ht,← a.tangential_eq c hx ht] at hh
  exact hh

omit [FiniteDimensional ℝ L] in
lemma tangent_dt (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) (v : TangentSpace I x) :
    HasDerivAt (fun u => mvfderiv I (fun y => w.pos (y,u)) x v)
      (a.speed x t • mvfderiv I (fun y => w.pos (y,t)) x (a.A t x v) +
        b.g t x (a.A t x (a.tangential x t)) v • w.col none (x,t)) t := by
  obtain ⟨V,rfl⟩ := (c.frame x hx).surjective v
  have he : (fun u => mvfderiv I (fun y => w.pos (y,u)) x (c.frame x hx V)) =ᶠ[𝓝 t]
      fun u => ∑ i, V i • w.col (some i) (x,u) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    simp only [c.frame_apply,map_sum,map_smul,h.position_dx _ hx hu]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (h.column_dt i hx ht).const_smul (V i)) using 1
  simp only [c.frame_apply,map_sum,map_smul,Finset.smul_sum,Finset.sum_smul,
    smul_eq_mul,← Finset.sum_add_distrib,smul_add,mul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm (a.speed x t) (V i)]

end Compatible

end Shape

end HarnackFlows.CrossCurvature
