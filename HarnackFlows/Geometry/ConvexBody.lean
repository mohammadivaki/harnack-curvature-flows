import HarnackFlows.Geometry.PolarDuality
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Global convexity in dimension one

For a curve local convexity alone allows multiple coverings. We start
with an injective parametrization whose rays lie on the boundary of
a convex cone. Separating at a boundary point supplies a weak supporting
height. A second contact would force two position vectors to be equal
or antipodal, by differentiation in the dual parameter.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.ConvexSlice

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M] [T2Space M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : ConvexSlice E M b)

local notation "I" => 𝓘(ℝ,E)

/-- The hypersurface lies on the boundary of a solid convex cone.
On an affine section this is the usual convex-body condition. -/
def OnConvexCone : Prop :=
  ∃ C : Set A, Convex ℝ C ∧ (interior C).Nonempty ∧
    (∀ u ∈ C, ∀ t : ℝ, 0 < t → t • u ∈ C) ∧
    ∀ x, D.X x ∈ C ∧ D.X x ∉ interior C

/-- Weak support does not require the contact point to be unique. -/
def WeakSupport : Prop := ∀ y x, b.B (D.X y) (D.Z x) ≤ 0

omit [FiniteDimensional ℝ A] in
lemma somewhere_negative (hd : 0 < Module.finrank ℝ E) (x : M) :
    ∃ y, b.B (D.X y) (D.Z x) < 0 := by
  by_contra! h
  have he : D.X =ᶠ[𝓝 x] fun _ => D.X x := by
    filter_upwards [eventually_nhdsWithin_iff.mp (D.strict_local_support x)] with y hy
    by_cases hxy : y = x
    · rw [hxy]
    exact False.elim (not_lt.mpr (h y) (by rw [b.symm]; exact hy hxy))
  have hz : mvfderiv I D.X x = 0 := he.mvfderiv_eq.trans (mvfderiv_const _)
  let : Nontrivial (TangentSpace I x) := Module.nontrivial_of_finrank_pos (M := E) hd
  obtain ⟨v,hv⟩ := exists_ne (0 : TangentSpace I x)
  exact hv (D.dX_injective x (by rw [hz]; rfl))

theorem weakSupport_of_cone (hd : 0 < Module.finrank ℝ E) (hc : D.OnConvexCone) :
    D.WeakSupport := by
  obtain ⟨C,hC,hi,hr,hb⟩ := hc
  intro y x
  obtain ⟨u,hu,hm⟩ := geometric_hahn_banach_of_nonempty_interior_point hC (hb x).2 hi
  have hzero : u (D.X x) = 0 := by
    have h₀ := hm _ (hr _ (hb x).1 (1/2) (by norm_num))
    have h₂ := hm _ (hr _ (hb x).1 2 (by norm_num))
    rw [map_smul,smul_eq_mul] at h₀
    rw [map_smul,smul_eq_mul] at h₂
    linarith
  have hle (z : M) : u (D.X z) ≤ u (D.X x) := hm _ (hb z).1
  have he : IsLocalMax (u ∘ D.X) x := Eventually.of_forall hle
  have hcrit := mvfderiv_eq_zero_of_isLocalMax I
    ((D.height_smooth u).mdifferentiable (by simp) x) he
  obtain ⟨c,hc,heq⟩ := D.critical_normal _ hu hzero hcrit
  have hmul (z : M) : c * b.B (D.X z) (D.Z x) ≤ 0 := by
    have hh := (hle z).trans hzero.le
    rw [heq,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,b.symm] at hh
    exact hh
  obtain ⟨z,hz⟩ := D.somewhere_negative hd x
  have hpos := (nonneg_of_mul_nonpos_left (hmul z) hz).lt_of_ne hc.symm
  exact nonpos_of_mul_nonpos_right (hmul y) hpos

theorem strict_of_weak (hd : 0 < Module.finrank ℝ E)
    (hz : ContMDiff I 𝓘(ℝ,A) 2 D.Z) (hi : Injective D.X) (hw : D.WeakSupport)
    {x y : M} (h : y ≠ x) : b.B (D.X y) (D.Z x) < 0 := by
  refine lt_of_le_of_ne (hw y x) ?_
  intro he
  have hm : IsLocalMax (b.B (D.X y) ∘ D.Z) x :=
    Eventually.of_forall fun z => (hw y z).trans he.ge
  rcases (D.dual hz).normal_sign (z := x) (u := D.X y) (D.position y) he hm with ha|ha
  · exact h (hi ha)
  · obtain ⟨z,hz'⟩ := (D.dual hz).somewhere_negative hd x
    change b.B (D.Z z) (D.X x) < 0 at hz'
    change D.X y = -D.X x at ha
    have hh := hw y z
    rw [ha,b.symm,map_neg] at hh
    exact (neg_pos.mpr hz').not_ge hh

variable [ConnectedSpace M] [CompactSpace M]

theorem polar_set_of_weak (hd : 0 < Module.finrank ℝ E) (hw : D.WeakSupport) :
    range D.Z = {u : A | b.B u u = D.τ ∧ (⨆ y : M, b.B (D.X y) u) = 0} := by
  ext u
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨D.unit z, IsGreatest.csSup_eq ⟨⟨z, (b.symm _ _).trans (D.orthogonal z)⟩, ?_⟩⟩
    rintro a ⟨y,rfl⟩
    exact hw y z
  · rintro ⟨hu,he⟩
    let f := b.B u ∘ D.X
    have hc : Continuous f := (D.height_smooth _).continuous
    have hsymm : (fun y => b.B (D.X y) u) = f := funext fun _ => b.symm _ _
    change iSup (fun y => b.B (D.X y) u) = 0 at he
    rw [hsymm] at he
    obtain ⟨z,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
    have hg : IsGreatest (range f) (f z) := by
      refine ⟨mem_range_self _, ?_⟩
      rintro a ⟨y, rfl⟩
      exact hm (mem_univ y)
    have hzero : f z = 0 := hg.csSup_eq.symm.trans he
    rcases D.normal_sign hu hzero (hm.isLocalMax univ_mem) with h | h
    · exact ⟨z,h.symm⟩
    obtain ⟨y, hy⟩ := D.somewhere_negative hd z
    have hh : b.B u (D.X y) ≤ 0 := (hm (mem_univ y)).trans hzero.le
    rw [b.symm, h, map_neg] at hh
    exact False.elim (not_le_of_gt (neg_pos.mpr hy) hh)

omit [CompactSpace M] [IsManifold I 2 M] [T2Space M] in
theorem achronal_of_weak (hs : D.Spacelike) (ht : D.τ = 1) (hsup : D.WeakSupport) :
    b.Achronal (range D.Z) := by
  intro γ a c hac ha hc hγ hneg
  let w := deriv γ
  have hcausal (t) (h : t ∈ Ioo a c) : w t ≠ 0 ∧ b.B (w t) (w t) ≤ 0 := by
    refine ⟨?_,(hneg t h).le⟩
    intro he
    have H : b.B (w t) (w t) < 0 := hneg t h
    rw [he, map_zero] at H
    exact lt_irrefl _ H
  have hw (t) (h : t ∈ Ioo a c) : HasDerivAt γ (w t) t :=
    (differentiableAt_of_deriv_ne_zero (hcausal t h).1).hasDerivAt
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hc
  have hn (t) (ht' : t ∈ Ioo a c) (z : M) : b.B (D.X z) (w t) ≠ 0 :=
    fun he => not_lt_of_ge (hcausal _ ht').2
      (D.orthogonal_positive hs ht z _ (hcausal _ ht').1 he)
  obtain ⟨r, hr, h1⟩ := b.height_slope hac hγ hw (D.X x)
  obtain ⟨s, hs', h2⟩ := b.height_slope hac hγ hw (D.X y)
  have h3 : b.B (D.X x) (w r) ≤ 0 := by
    rw [h1, ← hx, ← hy, b.symm (D.X x) (D.Z x), D.orthogonal, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hsup x y) (sub_nonneg.mpr hac.le)
  have h4 : 0 ≤ b.B (D.X y) (w s) := by
    rw [h2, ← hx, ← hy, b.symm (D.X y) (D.Z y), D.orthogonal, zero_sub]
    exact div_nonneg (neg_nonneg.mpr (hsup y x)) (sub_nonneg.mpr hac.le)
  have h5 : b.B (D.X y) (w r) ≤ 0 := by
    by_contra! h
    have hcont : Continuous (fun z => b.B (D.X z) (w r)) :=
      (b.B.continuous.comp D.hX.continuous).clm_apply continuous_const
    obtain ⟨z,hz⟩ := intermediate_value_univ x y hcont (show (0 : ℝ) ∈ Icc _ _ from ⟨h3,h.le⟩)
    exact hn _ hr z hz
  have hcon : OrdConnected ((fun t => b.B (D.X y) (w t)) '' Ioo a c) := by
    refine ordConnected_Ioo.image_hasDerivWithinAt (f := fun t => b.B (D.X y) (γ t)) ?_
    intro t ht'
    apply HasDerivAt.hasDerivWithinAt
    simpa only [FunLike.coe_zero, Pi.zero_apply, zero_add] using
      (hasDerivAt_const t (b.B (D.X y))).clm_apply (hw t ht')
  obtain ⟨t, ht', h⟩ := hcon.out (mem_image_of_mem _ hr) (mem_image_of_mem _ hs')
    (show (0 : ℝ) ∈ Icc _ _ from ⟨h5,h4⟩)
  exact hn _ ht' y h

variable {k : ℕ∞ω} [ENat.LEInfty k] [IsManifold 𝓘(ℝ,E) (k+1) M]

theorem duality_of_weak (hd : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hx : ContMDiff I 𝓘(ℝ,A) (k+1) D.X) (hs : D.Spacelike)
    (hi : Injective D.X) (hw : D.WeakSupport) :
    D.Duality k D.σ D.τ := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk
  have hz := D.normal_regularity hk1 hx
  have hz2 := hz.of_le hk
  have hstrict : ∀ x y, y ≠ x → b.B (D.X y) (D.Z x) < 0 :=
    fun _ _ h => D.strict_of_weak hd hz2 hi hw h
  have hinj : Injective D.Z := by
    intro x y he
    by_contra hn
    have h := hstrict y x hn
    rw [← he,b.symm,D.orthogonal] at h
    exact lt_irrefl _ h
  have hc := hz.continuous.isClosedEmbedding hinj
  have : IsManifold I k M := .of_le (n := k+1) le_self_add
  have he : Manifold.IsSmoothEmbedding I 𝓘(ℝ,A) k D.Z :=
    ⟨hz.isImmersion_of_injective_mfderiv hk1 D.dZ_injective,hc.isEmbedding⟩
  refine ⟨D.position,D.unit,hz2,he,hc,isConnected_range hz.continuous,
    D.dual_spacelike hz2 hs,hstrict,D.polar_set_of_weak hd hw,
    D.dual_h hz2,(D.dual hz2).convex,?_,D.principal_frame hz2 hs⟩
  exact fun _ _ hU v => D.dual_gauss hz2 hU v

/-- Theorem 4.1. In the sphere both squared normal lengths are one. -/
theorem theorem_4_1_of_cone (hd : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hx : ContMDiff I 𝓘(ℝ,A) (k+1) D.X)
    (hi : Injective D.X) (hc : D.OnConvexCone)
    (hp : ∀ v : A, v ≠ 0 → 0 < b.B v v)
    (hσ : D.σ = 1) (hτ : D.τ = 1) : D.Duality k 1 1 := by
  have hs : D.Spacelike := fun x v hv =>
    hp _ (fun he => hv (D.dX_injective x (he.trans (map_zero _).symm)))
  simpa only [hσ,hτ] using D.duality_of_weak hd hk hx hs hi (D.weakSupport_of_cone hd hc)

/-- Theorem 4.2. The polar of a hyperbolic hypersurface is spacelike
and achronal in de Sitter space. Its normal is the original position,
with the time orientation of the chosen hyperboloid sheet. -/
theorem theorem_4_2_of_cone (hd : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hx : ContMDiff I 𝓘(ℝ,A) (k+1) D.X)
    (hi : Injective D.X) (hc : D.OnConvexCone) (hs : D.Spacelike)
    (hσ : D.σ = -1) (hτ : D.τ = 1) :
    D.Duality k (-1) 1 ∧ b.Achronal (range D.Z) := by
  have hw := D.weakSupport_of_cone hd hc
  exact ⟨by simpa only [hσ,hτ] using D.duality_of_weak hd hk hx hs hi hw,
    D.achronal_of_weak hs hτ hw⟩

/-- Theorem 4.3. The future normal of a spacelike de Sitter hypersurface
is an embedding into the future sheet of the hyperboloid. -/
theorem theorem_4_3_of_cone (hd : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hx : ContMDiff I 𝓘(ℝ,A) (k+1) D.X)
    (hi : Injective D.X) (hc : D.OnConvexCone) (hs : D.Spacelike)
    (hσ : D.σ = 1) (hτ : D.τ = -1) (time : A →L[ℝ] ℝ)
    (hf : ∀ x, 0 < time (D.Z x)) :
    D.Duality k 1 (-1) ∧ range D.Z ⊆ {u | b.B u u = -1 ∧ 0 < time u} := by
  refine ⟨by simpa only [hσ,hτ] using D.duality_of_weak hd hk hx hs hi (D.weakSupport_of_cone hd hc), ?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨(D.unit x).trans hτ,hf x⟩


section Projective

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An affine chart of projective space, written in homogeneous coordinates. -/
def project (u : ℝ × V) := u.1⁻¹ • u.2

private def rays (K : Set V) : Set (ℝ × V) := {u | 0 < u.1 ∧ project u ∈ K}

private lemma convex_rays {K : Set V} (hK : Convex ℝ K) : Convex ℝ (rays K) := by
  intro u hu v hv a c ha hc h
  have ht : 0 < a*u.1 + c*v.1 := by
    rcases ha.eq_or_lt with he|hl
    · have h' : c = 1 := by linarith
      rw [← he,h',zero_mul,zero_add,one_mul]
      exact hv.1
    exact add_pos_of_pos_of_nonneg (mul_pos hl hu.1) (mul_nonneg hc hv.1.le)
  let t := (a*u.1 + c*v.1)⁻¹
  have ht' : 0 < t := inv_pos.mpr ht
  have he : t*(a*u.1) + t*(c*v.1) = 1 := by rw [← mul_add]; exact inv_mul_cancel₀ ht.ne'
  refine ⟨ht,?_⟩
  have hm := hK hu.2 hv.2
    (mul_nonneg ht'.le (mul_nonneg ha hu.1.le)) (mul_nonneg ht'.le (mul_nonneg hc hv.1.le)) he
  have h₁ : t * (a*u.1) * u.1⁻¹ = t*a := by rw [mul_assoc, mul_assoc a, mul_inv_cancel₀ hu.1.ne',mul_one]
  have h₂ : t * (c*v.1) * v.1⁻¹ = t*c := by rw [mul_assoc, mul_assoc c, mul_inv_cancel₀ hv.1.ne',mul_one]
  simp only [project,smul_smul,h₁,h₂] at hm
  change t • (a • u.2 + c • v.2) ∈ K
  rw [smul_add,smul_smul,smul_smul]
  exact hm

private lemma project_smul {u : ℝ × V} {t : ℝ} (ht : 0 < t) :
    project (t • u) = project u := by
  simp [project,smul_smul,mul_inv_rev,ht.ne']

private lemma project_section {t : ℝ} (ht : 0 < t) (v : V) :
    project (t • ((1 : ℝ),v)) = v := by
  rw [project_smul ht]
  simp [project]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [T2Space M] [IsManifold I 2 M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold I (k+1) M] in
/-- In a hemisphere or the Klein model it suffices to give a convex
body having the projected hypersurface as its boundary. -/
theorem cone_of_body (T : A ≃L[ℝ] (ℝ × V)) (hf : ∀ x, 0 < (T (D.X x)).1)
    (K : Set V) (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hK : IsClosed K)
    (hb : range (project ∘ T ∘ D.X) = frontier K) : D.OnConvexCone := by
  let C := T ⁻¹' rays K
  refine ⟨C, (convex_rays hc).is_linear_preimage T.toLinearEquiv.toLinearMap.isLinear,?_,?_,?_⟩
  · obtain ⟨v,hv⟩ := hi
    let u := T.symm ((1:ℝ),v)
    have hu : T u = (1,v) := T.apply_symm_apply _
    have ht : 0 < (T u).1 := by rw [hu]; exact zero_lt_one
    have hp : project (T u) ∈ interior K := by simpa [hu,project] using hv
    have hcont : ContinuousAt (fun z => project (T z)) u :=
      (T.continuous.fst.continuousAt.inv₀ ht.ne').smul T.continuous.snd.continuousAt
    refine ⟨u,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [T.continuous.fst.continuousAt.eventually (lt_mem_nhds ht),
      hcont.eventually (mem_interior_iff_mem_nhds.mp hp)] with y hy hK'
    exact ⟨hy,hK'⟩
  · intro u hu t ht
    change T (t • u) ∈ rays K
    rw [map_smul]
    exact ⟨mul_pos ht hu.1,by rw [project_smul ht]; exact hu.2⟩
  · intro x
    have hh : project (T (D.X x)) ∈ frontier K := by
      rw [← hb]
      exact ⟨x,rfl⟩
    rw [frontier,hK.closure_eq] at hh
    refine ⟨⟨hf x,hh.1⟩,fun h => hh.2 ?_⟩
    let z := T (D.X x)
    let f := fun y : V => T.symm (z.1 • ((1:ℝ),y))
    have hz : 0 < z.1 := hf x
    have hcont : Continuous f := by unfold f; fun_prop
    have he : f (project z) = D.X x := by
      have hh' : z.1 • ((1:ℝ),project z) = z := by ext <;> simp [project,smul_smul,hz.ne']
      exact (congrArg T.symm hh').trans (T.symm_apply_apply _)
    have hmem : C ∈ 𝓝 (f (project z)) := he.symm ▸ (mem_interior_iff_mem_nhds.mp h)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hcont.continuousAt.eventually hmem] with y hy
    have hy' : project (T (f y)) ∈ K := hy.2
    simpa only [f,T.apply_symm_apply,project_section hz] using hy'

end Projective

end HarnackFlows.ConvexSlice
