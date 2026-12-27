import HarnackFlows.Geometry.PolarDuality
import HarnackFlows.Geometry.AffineMetric

/-!
# The Beltrami point after Theorem 4.2

In the Klein ball, the tangent half-spaces of the hypersurface cut out
a compact strictly convex body. Its interior points satisfy all the
support inequalities strictly. An ambient Lorentz isometry taking any
one of them to the Beltrami point therefore sends the polar into the
future of the time-zero slice.
-/

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace HarnackFlows

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Beltrami

local notation "B" => FlatForm.lorentzForm V


/-- The sheet containing the Beltrami point. -/
def sheet (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  {u : ℝ × V | 0 < u.1 ∧ FlatForm.lorentzForm V u u = -1}

def klein (u : ℝ × V) : V := u.1⁻¹ • u.2

variable {p q : ℝ × V}

lemma spatial_lt (hp : p ∈ sheet V) : ‖p.2‖ < p.1 := by
  have he := hp.2
  rw [FlatForm.lorentzForm_apply,real_inner_self_eq_norm_sq] at he
  nlinarith [hp.1,norm_nonneg p.2]

lemma klein_lt (hp : p ∈ sheet V) : ‖klein p‖ < 1 := by
  rw [klein,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.1.le),inv_mul_lt_iff₀ hp.1,mul_one]
  exact spatial_lt hp

lemma lift_klein (hp : 0 < p.1) : p.1 • ((1 : ℝ), klein p) = p := by
  ext <;> simp [klein,smul_smul,hp.ne']

lemma negative (hp : p ∈ sheet V) (hq : q ∈ sheet V) : B p q < 0 := by
  rw [FlatForm.lorentzForm_apply]
  have h := (le_abs_self ⟪p.2,q.2⟫_ℝ).trans (norm_inner_le_norm (𝕜 := ℝ) p.2 q.2)
  have h' := (mul_le_mul_of_nonneg_right (spatial_lt hp).le (norm_nonneg q.2)).trans_lt
    (mul_lt_mul_of_pos_left (spatial_lt hq) hp.1)
  linarith

lemma symm (u v : ℝ × V) : B u v = B v u := (FlatForm.minkowski V).symm _ _

/-- Lorentz reflection fixing `p + e₀` and negating its orthogonal complement. -/
theorem coordinates [FiniteDimensional ℝ V] (hp : p ∈ sheet V) :
    ∃ T : (ℝ × V) ≃L[ℝ] (ℝ × V),
      (∀ u v, B (T u) (T v) = B u v) ∧ MapsTo T (sheet V) (sheet V) ∧
      T p = (1,0) ∧ ∀ u, (T u).1 = -B p u := by
  let e : ℝ × V := (1,0)
  let w := p + e
  have he (u : ℝ × V) : B e u = -u.1 := by simp [e,FlatForm.lorentzForm_apply]
  have hw (u : ℝ × V) : B w u = B p u - u.1 := by
    simp [w,he,sub_eq_add_neg]
  have hpw : B w p = -1 - p.1 := by rw [hw,hp.2]
  have hn : B w p ≠ 0 := by rw [hpw]; linarith [hp.1]
  have hww : B w w = 2 * B w p := by
    rw [hw,symm p w,hpw,show w.1 = p.1+1 from rfl]
    ring
  let F : (ℝ × V) →ₗ[ℝ] (ℝ × V) :=
    ((B w p)⁻¹ • (B w).toLinearMap).smulRight w - LinearMap.id
  have hf (u : ℝ × V) : F u = (B w u / B w p) • w - u := by
    rw [div_eq_inv_mul]
    rfl
  have hF (u : ℝ × V) : B w (F u) = B w u := by
    rw [hf, map_sub, map_smul, smul_eq_mul,hww]
    field_simp
    ring
  have hi : Involutive F := by
    intro u
    rw [hf,hF,hf,sub_sub_cancel]
  let T := (LinearEquiv.ofInvolutive F hi).toContinuousLinearEquiv
  have ht (u : ℝ × V) : (T u).1 = -B p u := by
    change (F u).1 = _
    rw [hf,Prod.fst_sub,Prod.smul_fst,smul_eq_mul,
      show w.1 = -B w p by rw [hpw,show w.1 = p.1+1 from rfl]; ring,
      mul_neg, div_mul_cancel₀ _ hn,hw]
    ring
  have hiso (u v : ℝ × V) : B (T u) (T v) = B u v := by
    change B (F u) (F v) = _
    rw [hf,map_sub,map_smul,FunLike.coe_sub,Pi.sub_apply,FunLike.coe_smul,Pi.smul_apply,
      smul_eq_mul,hF,hf,map_sub,map_smul,smul_eq_mul,symm u w]
    field_simp
    ring
  refine ⟨T,hiso,fun u hu => ⟨by rw [ht]; exact neg_pos.mpr (negative hp hu),
    (hiso u u).trans hu.2⟩,?_,ht⟩
  change F p = e
  rw [hf, div_self hn,one_smul,show w = p + e from rfl,add_sub_cancel_left]

/-- Each ray through a point of the Klein ball has at most one unit
representative in the future sheet. -/
theorem klein_inj : InjOn (klein (V := V)) (sheet V) := by
  intro u hu v hv he
  let w := ((1:ℝ),klein v)
  have he' : u.1 • w = u := by
    unfold w
    rw [← he,lift_klein hu.1]
  have hv' : v.1 • w = v := lift_klein hv.1
  have ha (r : ℝ) : B (r • w) (r • w) = r^2 * B w w := by
    rw [map_smul,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  have h₁ : u.1^2 * B w w = -1 := by rw [← ha,he',hu.2]
  have h₂ : v.1^2 * B w w = -1 := by rw [← ha,hv',hv.2]
  have hn : B w w ≠ 0 := by intro h; rw [h,mul_zero] at h₁; norm_num at h₁
  have hs := mul_right_cancel₀ hn (h₁.trans h₂.symm)
  have hr : u.1 = v.1 := by nlinarith [hu.1,hv.1]
  exact he'.symm.trans ((congrArg (fun r : ℝ => r • w) hr).trans hv')

end Beltrami

namespace ConvexSlice

open Beltrami

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M] [T2Space M]
  [FiniteDimensional ℝ V]
  (D : ConvexSlice E M (FlatForm.minkowski V))

local notation "I" => 𝓘(ℝ,E)
local notation "B" => FlatForm.lorentzForm V

/-- The body in the Klein model, cut out by the supporting half-spaces. -/
def body : Set V := {v | ∀ x, B (D.Z x) (1,v) ≤ 0}

section
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [T2Space M] [IsManifold I 2 M]

lemma body_closed : IsClosed D.body := by
  simp only [body,ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le
    ((B (D.Z x)).continuous.comp (continuous_const.prodMk continuous_id)) continuous_const

lemma support_strict {v : V} (hv : v ∈ interior D.body) (hτ : D.τ = 1) (x : M) :
    B (D.Z x) (1,v) < 0 := by
  refine lt_of_le_of_ne (interior_subset hv x) ?_
  intro he
  let l := innerSL ℝ (D.Z x).2
  have hm : IsLocalMax (fun y => -((D.Z x).1 * 1) + l y) v := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hv] with y hy
    exact (hy x).trans he.ge
  have hl := hm.fderiv_eq_zero
  rw [(l.hasFDerivAt.const_add _).fderiv] at hl
  have hu : B (D.Z x) (D.Z x) = 1 := (D.unit x).trans hτ
  rw [FlatForm.lorentzForm_apply,show ⟪(D.Z x).2,(D.Z x).2⟫_ℝ = 0 from
    DFunLike.congr_fun hl (D.Z x).2] at hu
  nlinarith [sq_nonneg (D.Z x).1]

lemma interior_of_support [CompactSpace M] {v : V} (hv : ∀ x, B (D.Z x) (1,v) < 0) :
    v ∈ interior D.body := by
  let U := {p : V × M | B (D.Z p.2) (1,p.1) < 0}
  have hc : Continuous (fun p : V × M => B (D.Z p.2)) :=
    (FlatForm.lorentzForm V).continuous.comp (D.hZ.continuous.comp continuous_snd)
  have he : Continuous (fun p : V × M => ((1:ℝ),p.1)) := continuous_const.prodMk continuous_fst
  have ho : IsOpen U := isOpen_lt (hc.clm_apply he) continuous_const
  have hs : ({v} : Set V) ×ˢ (univ : Set M) ⊆ U := by
    intro p hp
    change B (D.Z p.2) (1,p.1) < 0
    rw [show p.1 = v from hp.1]
    exact hv _
  obtain ⟨W,S,hw,_,hwv,hsu,hh⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  refine mem_interior.mpr ⟨W,?_,hw,hwv (mem_singleton v)⟩
  intro y hy x
  have hr : (y,x) ∈ U := hh ⟨hy,hsu (mem_univ x)⟩
  exact le_of_lt hr

end

omit [T2Space M] in
lemma max_parallel {u : ℝ × V} (hu : u ≠ 0) {x : M}
    (hx : B u (D.X x) = 0) (hm : ∀ y, B u (D.X y) ≤ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ u = c • D.Z x := by
  have hh : IsLocalMax (B u ∘ D.X) x :=
    Eventually.of_forall fun y => (hm y).trans hx.ge
  have hc := mvfderiv_eq_zero_of_isLocalMax I
    ((D.height_smooth (B u)).mdifferentiable (by simp) x) hh
  have hne : B u ≠ 0 := by
    intro he
    exact hu ((FlatForm.minkowski V).nondeg u (fun v => DFunLike.congr_fun he v))
  obtain ⟨c,hc',he⟩ := D.critical_normal _ hne hx hc
  refine ⟨c,hc',sub_eq_zero.mp ((FlatForm.minkowski V).nondeg _ (fun v => ?_))⟩
  change B (u - c • D.Z x) v = 0
  change B u = c • B (D.Z x) at he
  rw [map_sub,map_smul,he,sub_self]
  rfl

section
variable (hf : ∀ x, 0 < (D.X x).1) {k : ℕ∞ω} (hz : D.Duality k (-1) 1)

include hf hz

omit [T2Space M] in
lemma contact {v : V} (hv : v ∈ D.body) {x : M} (h : B (D.Z x) (1,v) = 0) :
    v = klein (D.X x) := by
  have he : B (1,v) (D.Z x) = 0 := (Beltrami.symm _ _).trans h
  have hm (y : M) : B (1,v) (D.Z y) ≤ 0 := (Beltrami.symm _ _).le.trans (hv y)
  obtain ⟨c,_,hc⟩ := (D.dual hz.regular).max_parallel (u := (1,v))
    (fun h => one_ne_zero (congrArg Prod.fst h)) (x := x) he hm
  have ht : c = (D.X x).1⁻¹ := by
    have hg : 1 = c * (D.X x).1 := congrArg Prod.fst hc
    apply mul_right_cancel₀ (hf x).ne'
    rw [inv_mul_cancel₀ (hf x).ne',hg.symm]
  unfold klein
  rw [← ht]
  exact congrArg Prod.snd hc

omit [T2Space M] in
theorem body_strict [CompactSpace M] : StrictConvex ℝ D.body := by
  intro u hu v hv huv a b ha hb hab
  apply D.interior_of_support
  intro x
  have h : ((1 : ℝ),a • u + b • v) = a • ((1 : ℝ),u) + b • ((1 : ℝ),v) :=
    Prod.ext (by simp [hab]) rfl
  rw [h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rcases (hu x).eq_or_lt with he|hl
  · have hlt : B (D.Z x) (1,v) < 0 := lt_of_le_of_ne (hv x)
      (fun he' => huv ((D.contact hf hz hu he).trans (D.contact hf hz hv he').symm))
    rw [he,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg hb hlt
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hl)
      (mul_nonpos_of_nonneg_of_nonpos hb.le (hv x))

end

variable [CompactSpace M] [ConnectedSpace M]
  (hd : 2 ≤ Module.finrank ℝ E) (hf : ∀ x, 0 < (D.X x).1)

include hd hf

lemma klein_support (x y : M) :
    B (D.Z x) (1,klein (D.X y)) ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (hf y)
  rw [← smul_eq_mul,← map_smul,lift_klein (hf y),Beltrami.symm]
  exact D.support_le hd y x

omit hd [FiniteDimensional ℝ E] [IsManifold I 2 M] [T2Space M] [FiniteDimensional ℝ V]
  [CompactSpace M] [ConnectedSpace M] in
lemma klein_contact (x : M) : B (D.Z x) (1,klein (D.X x)) = 0 := by
  apply mul_left_cancel₀ (hf x).ne'
  rw [← smul_eq_mul,← map_smul,lift_klein (hf x),mul_zero]
  exact D.orthogonal x

theorem body_frontier {k : ℕ∞ω} (hz : D.Duality k (-1) 1) (hτ : D.τ = 1) :
    frontier D.body = range (klein ∘ D.X) := by
  rw [frontier,D.body_closed.closure_eq]
  ext v
  constructor
  · intro hv
    have hh : ¬ ∀ x, B (D.Z x) (1,v) < 0 := fun h => hv.2 (D.interior_of_support h)
    obtain ⟨x,hx⟩ := not_forall.mp hh
    exact ⟨x,(D.contact hf hz hv.1 (le_antisymm (hv.1 x) (not_lt.mp hx))).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨fun z => D.klein_support hd hf z x,
      fun h => (D.support_strict h hτ x).ne (D.klein_contact hf x)⟩

theorem body_interior_nonempty {k : ℕ∞ω} (hz : D.Duality k (-1) 1) :
    (interior D.body).Nonempty := by
  obtain ⟨x⟩ := ‹ConnectedSpace M›.toNonempty
  obtain ⟨y,hy⟩ := other_point hd x
  have hn : klein (D.X x) ≠ klein (D.X y) := by
    intro he
    have hh := D.klein_contact hf x
    rw [he] at hh
    have hu := D.strict_support hd hy
    change B (D.X y) (D.Z x) < 0 at hu
    rw [Beltrami.symm,← lift_klein (hf y),map_smul,hh,smul_zero] at hu
    exact lt_irrefl _ hu
  exact ⟨_, D.body_strict hf hz (fun z => D.klein_support hd hf z x)
    (fun z => D.klein_support hd hf z y) hn (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)⟩


theorem body_subset (hσ : D.σ = -1) : D.body ⊆ Metric.ball (0:V) 1 := by
  intro v hv
  rw [Metric.mem_ball,dist_zero_right]
  by_contra! h
  have hp : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one h
  let f (x : M) := ⟪v,klein (D.X x)⟫_ℝ
  have hc : Continuous f := continuous_const.inner
    ((D.hX.continuous.fst.inv₀ (fun x => (hf x).ne')).smul D.hX.continuous.snd)
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  let u := (f x,v)
  have he (y : M) : B u (D.X y) = (D.X y).1 * (f y - f x) := by
    conv_lhs => rhs; rw [← lift_klein (hf y)]
    rw [map_smul,smul_eq_mul,FlatForm.lorentzForm_apply]
    change _ * (-(f x * 1) + f y) = _
    ring
  have hn : u ≠ 0 := fun h₀ => (norm_pos_iff.mp hp) (congrArg Prod.snd h₀)
  have hx : B u (D.X x) = 0 := by rw [he,sub_self,mul_zero]
  have hs (y : M) : B u (D.X y) ≤ 0 := by
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (hf y).le (sub_nonpos.mpr (hm (mem_univ y)))
  obtain ⟨c,_,hu⟩ := D.max_parallel hn hx hs
  obtain ⟨y,hy⟩ := other_point hd x
  have hc' : 0 ≤ c := by
    have hh := hs y
    rw [hu,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,Beltrami.symm] at hh
    exact nonneg_of_mul_nonpos_left hh (D.strict_support hd hy)
  have hu' : B u (1,v) ≤ 0 := by
    rw [hu,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc' (hv x)
  rw [FlatForm.lorentzForm_apply,real_inner_self_eq_norm_sq] at hu'
  change -(f x * 1) + ‖v‖ ^ 2 ≤ 0 at hu'
  have hnorm := klein_lt (p := D.X x) ⟨hf x,(D.position x).trans hσ⟩
  have hle : f x ≤ ‖v‖ * ‖klein (D.X x)‖ :=
    (le_abs_self _).trans (norm_inner_le_norm (𝕜 := ℝ) v _)
  nlinarith [mul_lt_mul_of_pos_left hnorm hp]

theorem body_compact (hσ : D.σ = -1) : IsCompact D.body :=
  (isCompact_closedBall (0:V) 1).of_isClosed_subset D.body_closed
    ((D.body_subset hd hf hσ).trans Metric.ball_subset_closedBall)

/-- Any interior point of the Klein body has a representative in the
future unit hyperboloid. -/
theorem center (hσ : D.σ = -1) {v : V} (hv : v ∈ interior D.body) :
    ∃ p ∈ sheet V, klein p = v := by
  have hn := D.body_subset hd hf hσ (interior_subset hv)
  rw [Metric.mem_ball,dist_zero_right] at hn
  let r : ℝ := √(1 - ‖v‖^2)
  have he : 0 < 1 - ‖v‖^2 := by nlinarith [norm_nonneg v]
  have hr : 0 < r := Real.sqrt_pos.mpr he
  have hr' : r^2 = 1 - ‖v‖^2 := Real.sq_sqrt he.le
  refine ⟨r⁻¹ • ((1 : ℝ),v), ⟨?_,?_⟩,?_⟩
  · simpa using inv_pos.mpr hr
  · change B _ _ = -1
    rw [map_smul,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      FlatForm.lorentzForm_apply,real_inner_self_eq_norm_sq]
    field_simp
    linarith
  · simp [klein,smul_smul,hr.ne']

omit hd hf [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [CompactSpace M] [ConnectedSpace M] in
/-- Moving the center sends the polar into the future of `z⁰ = 0`. -/
theorem beltrami_point (hτ : D.τ = 1) {p : ℝ × V}
    (hp : p ∈ sheet V) (hv : klein p ∈ interior D.body) :
    ∃ T : (ℝ × V) ≃L[ℝ] (ℝ × V),
      (∀ u v, B (T u) (T v) = B u v) ∧ MapsTo T (sheet V) (sheet V) ∧
      T p = (1,0) ∧ T '' range D.Z ⊆ {u | B u u = 1 ∧ 0 < u.1} := by
  obtain ⟨T,hi,hs,he,ht⟩ := coordinates hp
  refine ⟨T,hi,hs,he,?_⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  refine ⟨(hi _ _).trans ((D.unit x).trans hτ),?_⟩
  rw [ht,neg_pos,Beltrami.symm]
  have h := mul_neg_of_pos_of_neg hp.1 (D.support_strict hv hτ x)
  rw [← smul_eq_mul,← map_smul,lift_klein hp.1] at h
  exact h

/-- The paragraph following Theorem 4.2. The hyperbolic body and its
frontier are given in Klein coordinates, where geodesics are chords.
The choice of future sheet fixes the sign of the time coordinate. -/
theorem beltrami {k : ℕ∞ω} (h : D.Duality k (-1) 1) :
    IsCompact D.body ∧ StrictConvex ℝ D.body ∧ D.body ⊆ Metric.ball (0:V) 1 ∧
    frontier D.body = range (klein ∘ D.X) ∧
    (∃ p ∈ sheet V, klein p ∈ interior D.body) ∧
    ∀ p ∈ sheet V, klein p ∈ interior D.body →
      ∃ T : (ℝ × V) ≃L[ℝ] (ℝ × V),
        (∀ u v, B (T u) (T v) = B u v) ∧ MapsTo T (sheet V) (sheet V) ∧
        T p = (1,0) ∧ T '' range D.Z ⊆ {u | B u u = 1 ∧ 0 < u.1} := by
  obtain ⟨x⟩ := ‹ConnectedSpace M›.toNonempty
  have hσ := (D.position x).symm.trans (h.position x)
  have hτ := (D.unit x).symm.trans (h.unit x)
  refine ⟨D.body_compact hd hf hσ,D.body_strict hf h,D.body_subset hd hf hσ,
    D.body_frontier hd hf h hτ,?_,fun _ hp hv => D.beltrami_point hτ hp hv⟩
  obtain ⟨v,hv⟩ := D.body_interior_nonempty hd hf h
  obtain ⟨p,hp,he⟩ := D.center hd hf hσ hv
  exact ⟨p,hp,he.symm ▸ hv⟩

/-- The preimage of the Klein frontier in the hyperboloid is precisely
the original hypersurface. -/
theorem hyperbolic_frontier {k : ℕ∞ω} (h : D.Duality k (-1) 1) :
    {p ∈ sheet V | klein p ∈ frontier D.body} = range D.X := by
  have hx (x : M) : D.X x ∈ sheet V := ⟨hf x,h.position x⟩
  have he := (D.beltrami hd hf h).2.2.2.1
  rw [he]
  ext p
  constructor
  · rintro ⟨hp,x,he'⟩
    exact ⟨x,klein_inj (hx x) hp he'⟩
  · rintro ⟨x,rfl⟩
    exact ⟨hx x,x,rfl⟩

omit hd hf [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [FiniteDimensional ℝ V] [ConnectedSpace M] in
/-- Strict positivity holds exactly for an interior center. At a point
of the original hypersurface its own normal has zero time coordinate. -/
theorem polar_future_iff (hτ : D.τ = 1) {p : ℝ × V}
    (hp : p ∈ sheet V) (T : (ℝ × V) ≃L[ℝ] (ℝ × V))
    (hi : ∀ u v, B (T u) (T v) = B u v) (he : T p = (1,0)) :
    T '' range D.Z ⊆ {u | 0 < u.1} ↔ klein p ∈ interior D.body := by
  have hh (x : M) : 0 < (T (D.Z x)).1 ↔ B (D.Z x) (1,klein p) < 0 := by
    have hu := hi p (D.Z x)
    rw [he,FlatForm.lorentzForm_apply] at hu
    simp only [one_mul,inner_zero_left,add_zero] at hu
    conv_rhs => rw [← mul_lt_mul_iff_right₀ hp.1,mul_zero]
    rw [← smul_eq_mul,← map_smul,lift_klein hp.1,Beltrami.symm,← hu,neg_lt_zero]
  constructor
  · intro hs
    exact D.interior_of_support fun x => (hh x).mp (hs ⟨_,⟨x,rfl⟩,rfl⟩)
  · rintro hv _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact (hh x).mpr (D.support_strict hv hτ x)

end ConvexSlice

end HarnackFlows
