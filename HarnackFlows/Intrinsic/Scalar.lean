import HarnackFlows.Intrinsic.LocalMotion

/-!
# The scalar Harnack quantity in the original parametrization

The derivative along the change of labels is `∂t f - df(V)`. Its ratio
to the Gauss curvature `f` agrees with `u` on every coordinate patch. This
identification supplies the regularity needed for the maximum principle.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open Evaluation
open scoped Matrix

namespace Shape

variable [T2Space M] {b : Metric I M} (s : Shape b) (c : Patch I M) {x : M} {t : ℝ}

/-- Tangential velocity in the change of parametrization. The defining
identity has a unique solution at interior times. -/
def tangential (x : M) (t : ℝ) : TangentSpace I x :=
  Classical.epsilon (fun v => ∀ w, b.g t x (s.A t x w) v =
    mvfderiv I (fun y => s.speed y t) x w)

/-- The correction for the standard labels of (1.2). -/
def correction (x : M) (t : ℝ) :=
  mvfderiv I (fun y => s.speed y t) x (s.tangential x t)

def ratio (x : M) (t : ℝ) := (deriv (s.speed x) t - s.correction x t) / s.speed x t

lemma patch_gradient (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) (w : TangentSpace I x) :
    b.g t x (s.A t x w) (c.field b.T (s.V c) t x) =
      mvfderiv I (fun y => s.speed y t) x w := by
  obtain ⟨v,rfl⟩ := (c.frame x hx).surjective w
  let X := constant (c.Ring b.T) v
  have he : c.field b.T X t x = c.frame x hx v := c.field_constant _ _ hx ht
  have h := congrArg (c.atPoint b.T ⟨(x,t),hx,ht⟩) (s.grad c X)
  rw [s.shape_det, s.second_eval _ _ _ hx ht,
    c.along_eq _ X hx ht (f := fun y => s.speed y t) (fun _ hy => s.K_eval c hy ht), he] at h
  exact h

lemma tangential_eq (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    s.tangential x t = c.field b.T (s.V c) t x := by
  have h : ∀ w, b.g t x (s.A t x w) (s.tangential x t) =
      mvfderiv I (fun y => s.speed y t) x w :=
    Classical.epsilon_spec (p := fun v => ∀ w, b.g t x (s.A t x w) v =
      mvfderiv I (fun y => s.speed y t) x w) ⟨_,s.patch_gradient c hx ht⟩
  apply sub_eq_zero.mp
  by_contra hn
  have hpos := s.positive t ht x _ hn
  rw [map_sub (b.g t x _), h, s.patch_gradient c hx ht, sub_self] at hpos
  exact lt_irrefl _ hpos

lemma tangential_grad (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T) (w : TangentSpace I x) :
    b.g t x (s.A t x w) (s.tangential x t) =
      mvfderiv I (fun y => s.speed y t) x w := by
  obtain ⟨c,hx⟩ := Patch.exists_at I hd x
  rw [s.tangential_eq c hx ht]
  exact s.patch_gradient c hx ht w

lemma correction_eval (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ ((c.directions b.T).along (s.V c) (s.motion c).f) =
      s.correction x t := by
  rw [correction, s.tangential_eq c hx ht]
  exact c.along_eq _ _ hx ht (fun y hy => s.motion_speed c hy ht)

lemma ratio_eval (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ (s.motion c).u = s.ratio x t := by
  let q := c.atPoint b.T ⟨(x,t),hx,ht⟩
  have h := congrArg q (s.motion c).T_speed
  change q ((c.directions b.T).time (s.motion c).f -
    (c.directions b.T).along (s.V c) (s.motion c).f) =
    q ((s.motion c).u * (s.motion c).f) at h
  have hd : q ((c.directions b.T).time (s.motion c).f) = deriv (s.speed x) t := by
    rw [c.time_eval]
    exact (c.temporal_eq _ hx (fun r hr => s.motion_speed c hx hr) ht).deriv_eq
  rw [map_sub, map_mul, hd, s.correction_eval c hx ht, s.motion_speed c hx ht] at h
  exact (eq_div_iff (s.det_pos t ht x).ne').mpr h.symm

lemma ratio_locally (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    c.raw b.T (s.motion c).u =ᶠ[𝓝 (x,t)] (fun p => s.ratio p.1 p.2) := by
  apply c.raw_congr _ _ (show (x,t) ∈ c.domain b.T from ⟨hx,ht⟩)
  rintro ⟨⟨y,r⟩,hy,hr⟩
  exact s.ratio_eval c hy hr

lemma ratio_smooth (hd : Module.finrank ℝ E = 3) (x : M) (ht : t ∈ Ioo 0 b.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ => s.ratio p.1 p.2) (x,t) := by
  obtain ⟨c,hx⟩ := Patch.exists_at I hd x
  exact (c.raw_smooth b.T _ (p := (x,t)) ⟨hx,ht⟩).congr_of_eventuallyEq
    (s.ratio_locally c hx ht).symm

lemma speed_smooth (hd : Module.finrank ℝ E = 3) (x : M) (ht : t ∈ Ioo 0 b.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ => s.speed p.1 p.2) (x,t) := by
  obtain ⟨c,hx⟩ := Patch.exists_at I hd x
  refine (c.raw_smooth b.T (s.K c) (p := (x,t)) ⟨hx,ht⟩).congr_of_eventuallyEq
    (c.raw_congr b.T ?_ (p := (x,t)) ⟨hx,ht⟩).symm
  rintro ⟨⟨y,r⟩,hy,hr⟩
  exact s.K_eval c hy hr

variable [BoundarylessManifold I M]

set_option maxHeartbeats 600000 in
/-- At each spatial minimum the logarithmic speed derivative satisfies
the Riccati inequality of Theorem 1.1 at `p = 3`. -/
theorem ratio_min (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T)
    (hmin : IsLocalMin (fun y => s.ratio y t) x) :
    4 / 3 * s.ratio x t ^ 2 ≤ deriv (s.ratio x) t := by
  obtain ⟨c,hx⟩ := Patch.exists_at I hd x
  have he := c.spatial_eq b.T ht (f := fun y => s.ratio y t)
    (fun _ hy => s.ratio_eval c hy ht) hx
  have hu := c.temporal_eq b.T hx (f := s.ratio x) (fun _ hr => s.ratio_eval c hx hr) ht
  have hex : c.raw b.T (s.motion c).u (x,t) = s.ratio x t := he.self_of_nhds
  have hf : 0 < c.atPoint b.T ⟨(x,t),hx,ht⟩ (s.motion c).f := by
    rw [s.motion_speed _ hx ht]
    exact s.det_pos t ht x
  have hm : IsLocalMin (fun y => c.raw b.T (s.motion c).u (y,t)) x := by
    filter_upwards [hmin, he] with y hy hey
    change c.raw b.T (s.motion c).u (y,t) = s.ratio y t at hey
    rw [hex, hey]
    exact hy
  have h := c.patch_estimate b.T (s.motion c) rfl hx ht (s.second_positive c hx ht) hf hm
  rw [hu.deriv_eq, hex] at h
  exact h

theorem harnack_on (hd : Module.finrank ℝ E = 3) {D : Set M} (hD : IsCompact D)
    (hfund : ∀ x, ∀ t ∈ Ioo 0 b.T, ∃ y ∈ D, s.ratio x t = s.ratio y t)
    (x : M) (t : ℝ) (ht : t ∈ Ioo 0 b.T) :
    0 ≤ deriv (s.speed x) t - s.correction x t + 3 / (4 * t) * s.speed x t := by
  have h := gauss_minimum hD hfund
    (fun y _ h => (s.ratio_smooth hd y h).continuousAt)
    (fun y r hr => mdifferentiableAt_iff_differentiableAt.mp
      (((s.ratio_smooth hd y hr).comp r (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
        (by simp))) (fun _ _ h => s.ratio_min hd h) x t ht
  have hp : 0 < s.speed x t := s.det_pos t ht x
  have hh := mul_nonneg h hp.le
  rwa [ratio, add_mul, div_mul_cancel₀ _ hp.ne'] at hh

/-- The differential Harnack inequality for the speed of a metric flow
satisfying the slice identities. -/
theorem harnack [CompactSpace M] (hd : Module.finrank ℝ E = 3)
    (x : M) (t : ℝ) (ht : t ∈ Ioo 0 b.T) :
    0 ≤ deriv (s.speed x) t - s.correction x t + 3 / (4 * t) * s.speed x t :=
  s.harnack_on hd isCompact_univ (fun y _ _ => ⟨y,mem_univ _,rfl⟩) x t ht

end Shape

end HarnackFlows.CrossCurvature
