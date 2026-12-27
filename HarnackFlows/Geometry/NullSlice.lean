import TauCeti.Geometry.Manifold.ContMDiff.Defs
import HarnackFlows.Geometry.NullFrame
import HarnackFlows.Geometry.NullLength
import HarnackFlows.Geometry.NullConvex
import HarnackFlows.Geometry.SpacelikeGraph

/-!
# Projection of a spacelike immersion into the projective null cone

The position L and the second null vector K have scalar product −2.
We use two complementary projections centered at a given point and
estimate the conformal factor along lifted straight lines.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Null

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {b : FlatForm A}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

structure Slice (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (b : FlatForm A) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) where
  L : M → A
  K : M → A
  dim : Module.finrank ℝ A = Module.finrank ℝ E + 2
  smL : ContMDiff I 𝓘(ℝ,A) ∞ L
  smK : ContMDiff I 𝓘(ℝ,A) ∞ K
  LL : ∀ x, b.B (L x) (L x) = 0
  KK : ∀ x, b.B (K x) (K x) = 0
  LK : ∀ x, b.B (L x) (K x) = -2
  perp : ∀ x (v : TangentSpace I x), b.B (mvfderiv I L x v) (K x) = 0
  lower : ∀ x (v : TangentSpace I x),
    g.inner x v v ≤ b.B (mvfderiv I L x v) (mvfderiv I L x v)
  sign : ∀ x (v : TangentSpace I x), b.B (mvfderiv I L x v) (mvfderiv I K x v) ≤ 0

namespace Slice

variable {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  (D : Slice I M b g)

omit [T2Space M] [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
theorem perp_self (x : M) (v : TangentSpace I x) : b.B (D.L x) (mvfderiv I D.L x v) = 0 := by
  have he : (fun y => b.B (D.L y) (D.L y)) = fun _ => 0 := funext D.LL
  have hd := (D.smL x).mdifferentiableAt (by simp)
  have h := b.deriv_pair hd hd v
  rw [he,mvfderiv_const,b.symm (D.L x)] at h
  change (0 : ℝ) = _ at h
  rw [b.symm]
  linarith

omit [T2Space M] [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
theorem positive (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < b.B (mvfderiv I D.L x v) (mvfderiv I D.L x v) :=
  (g.pos x v hv).trans_le (D.lower x v)

omit [T2Space M] [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
theorem ne (x : M) : D.L x ≠ 0 := by
  intro h
  have hu := D.LK x
  norm_num [h] at hu

omit [T2Space M] in
theorem frame (x : M) :
    ∃ F : Frame b E, F.a = D.L x ∧ F.d = D.K x ∧ F.i = mvfderiv I D.L x :=
  Frame.exists_frame (V := E) (mvfderiv I D.L x) D.dim (D.LL x) (D.KK x) (D.LK x)
    (D.perp_self x) (fun v => (b.symm _ _).trans (D.perp x v)) (D.positive x)

omit [T2Space M] in
theorem definite (x : M) (w : A) (hl : b.B w (D.L x) = 0) (hk : b.B w (D.K x) = 0) :
    0 ≤ b.B w w := by
  obtain ⟨F,ha,hd,_⟩ := D.frame x
  exact F.definite (ha.symm ▸ hl) (hd.symm ▸ hk)

variable (F : Frame b E)

def chart (x : M) := F.z (D.L x)
def scale (x : M) := F.r (D.L x)
def domain := {x : M | D.scale F x ≠ 0}

omit [T2Space M] [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
theorem smooth_scale : ContMDiff I 𝓘(ℝ) ∞ (D.scale F) :=
  F.smooth_r.contMDiff.comp D.smL

omit [T2Space M] [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
theorem isOpen_domain : IsOpen (D.domain F) :=
  isOpen_ne_fun (D.smooth_scale F).continuous continuous_const

omit [T2Space M] [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
theorem smooth_chart {x : M} (h : x ∈ D.domain F) :
    ContMDiffAt I 𝓘(ℝ,E) ∞ (D.chart F) x :=
  (F.smooth_z (x := D.L x) h).contMDiffAt.comp x (D.smL x)

omit [T2Space M] [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
theorem chart_injective {x : M} (h : x ∈ D.domain F) :
    Injective (mvfderiv I (D.chart F) x) := by
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  have he : D.L =ᶠ[𝓝 x] fun y => D.scale F y • F.lift (D.chart F y) :=
    ((D.isOpen_domain F).eventually_mem h).mono fun y hy => F.formula (D.LL y) hy
  have hu := (D.smooth_scale F x).mdifferentiableAt (by simp)
  have hz := (D.smooth_chart F h).mdifferentiableAt (by simp)
  have hl := F.smooth_lift.contMDiff.mdifferentiable (by simp) (D.chart F x)
  have hk := mvfderiv_comp_apply x hl hz v
  change mvfderiv I _ x v = mvfderiv 𝓘(ℝ,E) F.lift (D.chart F x) (mvfderiv I (D.chart F) x v) at hk
  erw [hv,map_zero] at hk
  have heq : mvfderiv I D.L x v = (mvfderiv I (D.scale F) x v) • F.lift (D.chart F x) := by
    erw [he.mvfderiv_eq,mvfderiv_smul hu (hl.comp x hz)]
    simp [hk]
  have hr : D.scale F x ≠ 0 := h
  have hnull := D.LL x
  rw [he.self_of_nhds,map_smul,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hnull
  have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp hnull).resolve_left hr)).resolve_left hr
  by_contra hn
  have hp := D.positive x v hn
  rw [heq,map_smul,map_smul,FunLike.coe_smul,Pi.smul_apply,h0,smul_zero,smul_zero] at hp
  exact lt_irrefl _ hp

omit [T2Space M] [FiniteDimensional ℝ A] in
theorem local_chart [I.Boundaryless] (x : M) (h : x ∈ D.domain F) :
    IsLocalDiffeomorphAt I 𝓘(ℝ,E) ∞ (D.chart F) x := by
  have hc : ContMDiffOn I 𝓘(ℝ,E) ∞ (D.chart F) (D.domain F) :=
    fun _ hu => (D.smooth_chart F hu).contMDiffWithinAt
  exact isLocalDiffeomorphAt_of_injective_mfderiv hc (D.isOpen_domain F)
    h BoundarylessManifold.isInteriorPoint (by simp) (D.chart_injective F h) rfl

omit [T2Space M] [FiniteDimensional ℝ A] in
theorem local_homeo [I.Boundaryless] : IsLocalHomeomorphOn (D.chart F) (D.domain F) :=
  IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := I) (J := 𝓘(ℝ,E)) (n := ∞) (fun x => D.local_chart F x x.property)

variable {γ : ℝ → M} {t : ℝ} {v : E}

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
theorem curve_deriv {f : M → A} (hf : ContMDiff I 𝓘(ℝ,A) ∞ f)
    (hc : MDifferentiableAt 𝓘(ℝ) I γ t) :
    deriv (f ∘ γ) t = mvfderiv I f (γ t) (mfderiv 𝓘(ℝ) I γ t 1) := by
  have h := mvfderiv_comp_apply t (hf.mdifferentiable (by simp) (γ t))
    hc (1:ℝ)
  exact (mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (f ∘ γ) t (1:ℝ)).symm.trans h

omit [T2Space M] in
theorem ray (hc : ContMDiffAt 𝓘(ℝ) I ∞ γ t) (hr : 0 < D.scale F (γ t))
    (he : ∀ᶠ s in 𝓝 t, D.chart F (γ s) = s • v) :
    RayAt b F.a F.d (F.i v) (D.L ∘ γ) (D.K ∘ γ) (D.scale F ∘ γ) t := by
  have ht := ((D.smooth_scale F).contMDiffAt.comp t hc)
  have hk := (D.smK.contMDiffAt.comp t hc)
  refine ⟨contMDiffAt_iff_contDiffAt.mp ht, (contMDiffAt_iff_contDiffAt.mp hk).differentiableAt
    (by simp),hr,?_,F.aa,F.dd,F.ad,F.ai v,F.di v,D.LK _,D.KK _,?_,D.definite _⟩
  · filter_upwards [he, hc.continuousAt.eventually ((D.isOpen_domain F).eventually_mem
      (show γ t ∈ D.domain F from hr.ne'))] with s hs hdom
    change D.L (γ s) = D.scale F (γ s) • _
    calc
      _ = D.scale F (γ s) • F.lift (D.chart F (γ s)) := F.formula (D.LL _) hdom
      _ = _ := by
        rw [hs,Frame.lift,F.q_smul,map_smul,Frame.q]
        ring_nf
  · have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    filter_upwards [hc.eventually_mdifferentiableAt (by simp)] with s hs
    rw [curve_deriv D.smL hs]
    exact D.perp _ _

omit [T2Space M] in
theorem ray_convex (hc : ContMDiffAt 𝓘(ℝ) I ∞ γ t) (hr : 0 < D.scale F (γ t))
    (he : ∀ᶠ s in 𝓝 t, D.chart F (γ s) = s • v) :
    0 ≤ deriv (deriv (fun s => (Real.sqrt (D.scale F (γ s)))⁻¹)) t := by
  apply (D.ray F hc hr he).convex
  rw [curve_deriv D.smL (hc.mdifferentiableAt (by simp)),
    curve_deriv D.smK (hc.mdifferentiableAt (by simp))]
  exact D.sign _ _

omit [T2Space M] in
theorem speed_bound (hc : ContMDiffAt 𝓘(ℝ) I ∞ γ t) (hr : 0 < D.scale F (γ t))
    (he : ∀ᶠ s in 𝓝 t, D.chart F (γ s) = s • v) {C : ℝ}
    (hu : Real.sqrt (b.B (F.i v) (F.i v)) / (Real.sqrt (D.scale F (γ t)))⁻¹ ^ 2 ≤ C) :
    g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1) ≤ C ^ 2 := by
  have hs := (D.ray F hc hr he).speed
  rw [curve_deriv D.smL (hc.mdifferentiableAt (by simp))] at hs
  apply (D.lower _ _).trans
  rw [hs,comp_apply]
  rw [inv_pow,Real.sq_sqrt hr.le,div_inv_eq_mul] at hu
  have hn : 0 ≤ b.B (F.i v) (F.i v) := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (F.pos _ hv).le
  have hb := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hr.le) hu 2
  rw [mul_pow,Real.sq_sqrt hn,mul_comm] at hb
  exact hb

omit [T2Space M] in
theorem ray_strict {p : M} (hB : F.d = D.K p) (hi : F.i = mvfderiv I D.L p)
    (hv : b.B (mvfderiv I D.L p v) (mvfderiv I D.K p v) < 0)
    (hp : γ 0 = p) (hc : ContMDiffAt 𝓘(ℝ) I ∞ γ 0) (hr : 0 < D.scale F (γ 0))
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), D.chart F (γ s) = s • v) :
    0 < deriv (deriv (fun s => (Real.sqrt (D.scale F (γ s)))⁻¹)) 0 := by
  subst p
  have H := D.ray F hc hr he
  have h₀ := H.initial_velocity hB.symm
  have hmd := hc.mdifferentiableAt (by simp)
  rw [curve_deriv D.smL hmd,hi] at h₀
  have hinj : Injective (mvfderiv I D.L (γ 0)) := by
    apply (injective_iff_map_eq_zero _).2
    intro w hw
    by_contra hn
    have hu := D.positive _ _ hn
    simp [hw] at hu
  apply H.strict
  rw [curve_deriv D.smL hmd,curve_deriv D.smK hmd,hinj h₀]
  exact hv

end Slice

end HarnackFlows.Null
