import HarnackFlows.Intrinsic.UniqueSupport

/-!
# Uniqueness of the co-compact motion in Gauss map coordinates

For two motions with the same initial immersion and unit normal,
the difference of the support functions vanishes at time zero and
its time derivative is the difference of the speeds. Hence the
difference of the support functions descends to the compact quotient,
even when the deck transformations act by translations.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature.Uniqueness

theorem const_to_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {t : ℝ} (ht : 0 < t) (hc : Continuous f)
    (hd : ∀ s ∈ Ioc 0 t, HasDerivAt f 0 s) : f t = f 0 := by
  have he : EqOn f (fun _ => f t) (Ioo 0 t) := by
    intro s hs
    have h : EqOn f (fun _ => f s) (Ioo 0 t) := fun _ h => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (f := f) (s := Ioo 0 t)
      (fun r hr => (hd r (Ioo_subset_Ioc_self hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd r (Ioo_subset_Ioc_self hr)).deriv) h hs
    exact (h.closure hc continuous_const (by rw [closure_Ioo ht.ne]; exact right_mem_Icc.mpr ht.le)).symm
  exact (he.closure hc continuous_const (by rw [closure_Ioo ht.ne]; exact left_mem_Icc.mpr ht.le)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} {x y : NormalStaticFlow I M b.metric}

local notation "J" => I.prod 𝓘(ℝ)

variable {z : M} {t : ℝ} {Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)} {D : Set M}

section
omit [BoundarylessManifold I M]

theorem normal_static (hx : t ∈ Ioo 0 x.T) : normal x t = normal x 0 := by
  funext z
  have h : ContDiff ℝ ∞ (fun s => normal x s z) :=
    contMDiff_iff_contDiff.mp ((normal_joint x).comp (contMDiff_const.prodMk contMDiff_id))
  refine const_to_zero hx.1 h.continuous ?_
  intro s hs
  have ha := b.along ((x.hν_sm (z,s)).mdifferentiableAt (by simp)) (dtField I (z,s))
  have hd := ((normal_joint x (z,s)).mdifferentiableAt
    (by simp)).mvfderiv_prod_eq_apply_of_fst_eq_zero (v := dtField I (z,s)) rfl
  have he : mvfderiv 𝓘(ℝ) (fun u => normal x u z) s 1 = (0 : A) :=
    hd.symm.trans (ha.symm.trans (x.lemma_3_2_eq_3_5 (p := (z,s)) ⟨hs.1,hs.2.trans_lt hx.2⟩))
  erw [mvfderiv_apply_one_eq_deriv (fun u => normal x u z) s] at he
  exact he ▸ (h.differentiable (by simp) s).hasDerivAt

theorem normal_agree (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T)
    (hν : normal x 0 = normal y 0) : normal x t = normal y t :=
  (normal_static hx).trans (hν.trans (normal_static hy).symm)

theorem time_pairing (hx : t ∈ Ioo 0 x.T) (z : M) :
    HasDerivAt (fun s => b.B (x.x (z,s)) (normal x s z)) (-x.f z t) t := by
  have hp : ContMDiff J 𝓘(ℝ,A).tangent ∞
      (fun p => TotalSpace.mk' A (x.x p) (show TangentSpace 𝓘(ℝ,A) (x.x p) from x.x p)) := by
    intro p
    refine (contMDiffAt_totalSpace_iff (IB := 𝓘(ℝ,A)) (E := TangentSpace 𝓘(ℝ,A))).mpr
      ⟨x.hx_sm p, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact x.hx_sm p
  let P : x.Position := {
    X := fun p => x.x p
    smooth := hp
    velocity := fun p _ => b.along ((hp p).mdifferentiableAt (by simp)) (dtField I p) }
  have ha : ContDiff ℝ ∞ (fun s => b.B (x.x (z,s)) (normal x s z)) :=
    contMDiff_iff_contDiff.mp (((b.B.contDiff.contMDiff.comp x.hx_sm).clm_apply
      (normal_joint x)).comp (contMDiff_const.prodMk contMDiff_id))
  have he : deriv (fun s => b.B (x.x (z,s)) (normal x s z)) t = -x.f z t :=
    P.pairing_deriv (p := (z,t)) hx
  rw [← he]
  exact (ha.differentiable (by simp) t).hasDerivAt

theorem q_dt (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T)
    (hν : normal x 0 = normal y 0) (z : M) :
    HasDerivAt (fun s => q x y s z) (x.f z t - y.f z t) t := by
  have hh := (time_pairing hy z).sub (time_pairing hx z)
  rw [neg_sub_neg] at hh
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx, isOpen_Ioo.mem_nhds hy] with s hs hr
  change b.B (y.x (z,s) - x.x (z,s)) (normal x s z) =
    b.B (y.x (z,s)) (normal y s z) - b.B (x.x (z,s)) (normal x s z)
  rw [normal_agree hs hr hν, map_sub]
  rfl

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem q_zero (h₀ : position x 0 = position y 0) (z : M) : q x y 0 z = 0 := by
  simp [q,delta,h₀]

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem q_cont (x y : NormalStaticFlow I M b.metric) (z : M) :
    Continuous (fun t => q x y t z) :=
  (q_joint x y).continuous.comp (continuous_const.prodMk continuous_id)

theorem q_invariant (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T)
    (h₀ : position x 0 = position y 0)
    (hν : normal x 0 = normal y 0) {P : M ≃ₘ^∞⟮I, I⟯ M}
    (hP : x.PreservesFlowData P) (hQ : y.PreservesFlowData P) (z : M) :
    q x y t (P z) = q x y t z := by
  suffices hh : q x y t (P z) - q x y t z = q x y 0 (P z) - q x y 0 z by
    rw [q_zero h₀, q_zero h₀, sub_self] at hh
    exact sub_eq_zero.mp hh
  refine const_to_zero hx.1 ((q_cont x y (P z)).sub (q_cont x y z)) ?_
  intro s hs
  have h₁ : s ∈ Ioo 0 x.T := ⟨hs.1, hs.2.trans_lt hx.2⟩
  have h₂ : s ∈ Ioo 0 y.T := ⟨hs.1, hs.2.trans_lt hy.2⟩
  have hh := (q_dt h₁ h₂ hν (P z)).sub (q_dt h₁ h₂ hν z)
  rwa [hP.speed _ h₁, hQ.speed _ h₂, sub_self] at hh

end

structure Gauss (x : NormalStaticFlow I M b.metric) : Prop where
  dim : Module.finrank ℝ E = 3
  sign : x.σ = -1
  speed : ∀ z, ∀ t ∈ Ioo 0 x.T, x.f z t = gaussCurvature x z t

variable {K : Set M}

theorem q_nonpos (gx : Gauss x) (gy : Gauss y) (dx : CoverData x Γ D)
    (dy : CoverData y Γ K) (h₀ : position x 0 = position y 0)
    (hν : normal x 0 = normal y 0) (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T) (z : M) :
    q x y t z ≤ 0 := by
  have ha {r : ℝ} (hr : r ∈ Ioc 0 t) : r ∈ Ioo 0 x.T := ⟨hr.1,hr.2.trans_lt hx.2⟩
  have hb {r : ℝ} (hr : r ∈ Ioc 0 t) : r ∈ Ioo 0 y.T := ⟨hr.1,hr.2.trans_lt hy.2⟩
  refine parabolic_mp_nonpos_of_fundamental dx.compact hx.1.le
    (q := fun w r => q x y r w) (q_joint x y).continuous.continuousOn ?_
    (fun w _ hr => (q_dt (ha hr) (hb hr) hν w).differentiableAt)
    (fun w => (q_zero h₀ w).le) 0 le_rfl ?_ z t ⟨hx.1.le,le_rfl⟩
  · intro w r hr
    obtain ⟨v,hv,P,hP,rfl⟩ := dx.cover w
    refine ⟨v,hv,?_⟩
    rcases hr.1.eq_or_lt with he|he
    · rw [← he,q_zero h₀,q_zero h₀]
    · have h : r ∈ Ioc 0 t := ⟨he,hr.2⟩
      exact q_invariant (ha h) (hb h) h₀ hν (dx.preserves P hP) (dy.preserves P hP) v
  · intro w r hr hm hp
    have hn := normal_agree (ha hr) (hb hr) hν
    have hc := comparison_at_max (ha hr) (hb hr) hn gx.sign
      (hm.isLocalMax univ_mem) hp.le
    rw [(q_dt (ha hr) (hb hr) hν w).deriv, gx.speed w r (ha hr), gy.speed w r (hb hr),
      zero_mul, sub_nonpos]
    exact det_comparison (p := (w,r)) (ha hr) (hb hr) (same_Dx hn) hc
      (gaussCurvature_pos y gy.dim w (hb hr))

theorem q_eq_zero (gx : Gauss x) (gy : Gauss y) (dx : CoverData x Γ D)
    (dy : CoverData y Γ K) (h₀ : position x 0 = position y 0)
    (hν : normal x 0 = normal y 0) (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T) :
    q x y t = 0 := by
  funext z
  have hu := q_nonpos gx gy dx dy h₀ hν hx hy z
  have hv := q_nonpos gy gx dy dx h₀.symm hν.symm hy hx z
  have he : q y x t z = -q x y t z := by
    simp only [q, normal_agree hx hy hν, delta, Pi.sub_apply, map_sub,
      FunLike.coe_sub, neg_sub]
  rw [he,neg_nonpos] at hv
  exact le_antisymm hu hv

/-- Two co-compact Gauss curvature solutions with the same initial
immersion and unit normal agree in the fixed normal parametrization. -/
theorem motion_unique (gx : Gauss x) (gy : Gauss y) (dx : CoverData x Γ D)
    (dy : CoverData y Γ K) (h₀ : position x 0 = position y 0)
    (hν : normal x 0 = normal y 0) (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T) :
    position x t = position y t := by
  funext z
  have hq := q_eq_zero gx gy dx dy h₀ hν hx hy
  have hc : mvfderiv I (q x y t) z = 0 := by
    rw [hq]
    change mvfderiv I (fun _ : M => (0:ℝ)) z = 0
    rw [mvfderiv_const]
  have hd := critical hx hy (normal_agree hx hy hν) gx.sign hc
  rw [hq,Pi.zero_apply,neg_zero,zero_smul] at hd
  exact (sub_eq_zero.mp hd).symm

end HarnackFlows.CrossCurvature.Uniqueness
