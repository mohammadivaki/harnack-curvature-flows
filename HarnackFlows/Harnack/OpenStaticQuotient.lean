import HarnackFlows.Harnack.SpacelikeQuotient
import HarnackFlows.Harnack.OpenStatic
import HarnackFlows.Geometry.FixedNormal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LocalIsometry

/-!
# Compact representatives in the parametrization (1.1)

An isometry of all the slices preserves the oriented normal because the
normal speed never vanishes. The normal is parallel along each time line.
Hence the derivative in time of a lifted label lies in the kernel of the
Weingarten operator and vanishes by strict convexity.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {x : Hypersurface I M (FlatForm.minkowski V).metric} {t : ℝ} {q : M × ℝ}

local notation "g" => FlatForm.metric (FlatForm.minkowski V)
local notation "J" => I.prod 𝓘(ℝ)
local notation "R" => 𝓘(ℝ,ℝ × V)

namespace ImageSymmetry

variable [PreconnectedSpace M] {B : ℝ × V → ℝ × V} (h : x.ImageSymmetry B)
  (hc : x.Complete) (hne : x.RegularSpeed)

include h hc

private theorem diff (hq : q.2 ∈ Ioo 0 x.T) (v : TangentSpace J q) :
    mfderiv J R x.x (x.relabel B q) (mfderiv J I (x.label B) q v,v.2) =
      mfderiv R R B (x.x q) (mfderiv J R x.x q v) := by
  have hd := h.differential hc hq v
  have h₂ : MDifferentiableAt J 𝓘(ℝ) Prod.snd q := mdifferentiableAt_snd
  erw [mfderiv_prodMk ((h.smooth hc hq).mdifferentiableAt (by simp)) h₂, mfderiv_snd] at hd
  exact hd

private theorem normal_line (hq : q.2 ∈ Ioo 0 x.T) :
    ∃ c : ℝ, mfderiv R R B (x.x q) (x.ν q) = c • x.ν (x.relabel B q) := by
  let r := x.relabel B q
  let u := mfderiv R R B (x.x q) (x.ν q)
  let w := x.projection r u
  have ho : g (x.x r) u (x.dx r w) = 0 := by
    obtain ⟨v,hv⟩ := h.spatial_surjective hc hq w
    have hv' : x.dx r w = mfderiv R R B (x.x q) (x.dx q v) := by
      rw [← hv]
      exact h.diff hc hq (v,(0:ℝ))
    have hr : x.x r = B (x.x q) := h.point hq
    unfold u
    rw [hv', hr, h.isometry.apply_mfderiv]
    exact x.hν_orth q hq v
  have he : u = x.dx r w + (x.σ * g (x.x r) u (x.ν r)) • x.ν r :=
    x.decompose (q := r) hq u
  have hw : w = 0 := by
    by_contra hn
    have hν : g (x.x r) (x.ν r) (x.dx r w) = 0 := x.hν_orth r hq w
    rw [he, map_add, map_smul, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, hν, smul_zero, add_zero] at ho
    exact (x.spacelike r hq w hn).ne' ho
  rw [hw, map_zero, zero_add] at he
  exact ⟨_,he⟩

include hne

theorem speed_normal (hq : q.2 ∈ Ioo 0 x.T) :
    x.f q.1 q.2 = x.f (x.label B q) q.2 ∧
      mfderiv R R B (x.x q) (x.ν q) = x.ν (x.relabel B q) := by
  let r := x.relabel B q
  let w := mfderiv J I (x.label B) q (dtField I q)
  obtain ⟨c,hc'⟩ := h.normal_line hc hq
  have hr : x.x r = B (x.x q) := h.point hq
  have hunit := h.isometry.apply_mfderiv (x.x q) (x.ν q) (x.ν q)
  erw [← hr, hc', map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, x.hν_unit r hq, x.hν_unit q hq] at hunit
  have hσ : x.σ ≠ 0 := by
    intro he
    have hh := x.hσ
    rw [he] at hh
    norm_num at hh
  have hsq : c ^ 2 = 1 := mul_right_cancel₀ hσ (by rw [pow_two, mul_assoc, hunit, one_mul])
  have hd : x.dx r w + x.velocity r = mfderiv R R B (x.x q) (x.velocity q) := by
    have ha : (w,(0:ℝ)) + ((0,(1:ℝ)) : TangentSpace I (x.label B q) × ℝ) = (w,(1:ℝ)) :=
      Prod.ext (add_zero w) (zero_add (1:ℝ))
    exact (map_add (mfderiv J R x.x r) (w,(0:ℝ)) (dtField I r)).symm.trans
      ((congrArg (mfderiv J R x.x r) ha).trans (h.diff hc hq (dtField I q)))
  have hs : x.f q.1 q.2 = c * x.f (x.label B q) q.2 := by
    have he := h.isometry.apply_mfderiv (x.x q) (x.velocity q) (x.ν q)
    have hν : g (x.x r) (x.ν r) (x.dx r w) = 0 := x.hν_orth r hq w
    erw [← hr, ← hd, hc', map_smul, smul_eq_mul, map_add, FunLike.coe_add, Pi.add_apply,
      nondeg_symm g _ (x.dx r w), hν, zero_add] at he
    change -g (x.x q) (x.velocity q) (x.ν q) = c * -g (x.x r) (x.velocity r) (x.ν r)
    rw [← he, mul_neg]
  have h1 : c = 1 := by
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact h1
    rw [h1, neg_one_mul] at hs
    have hcont : Continuous (fun y => x.f y q.2) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      exact ((x.hf_sm (y,q.2) hq).comp y (contMDiffAt_id.prodMk contMDiffAt_const)).continuousAt
    have hm (y z : M) (hy : x.f y q.2 ≤ 0) (hz : 0 ≤ x.f z q.2) : False := by
      obtain ⟨a,ha⟩ := intermediate_value_univ y z hcont (show (0:ℝ) ∈ Icc _ _ from ⟨hy,hz⟩)
      exact hne _ _ hq ha
    rcases le_total (x.f q.1 q.2) 0 with hy | hy
    · exact (hm _ (x.label B q) hy (by linarith)).elim
    · exact (hm (x.label B q) _ (by linarith) hy).elim
  rw [h1, one_mul] at hs
  rw [h1, one_smul] at hc'
  exact ⟨hs,hc'⟩

private theorem normal_derivative (hq : q.2 ∈ Ioo 0 x.T) (v : TangentSpace J q) :
    mfderiv R R B (x.x q) ((g).leviCivitaConnection.alongMap J x.x x.ν q v) =
      (g).leviCivitaConnection.alongMap J x.x x.ν (x.relabel B q)
        (mfderiv J J (x.relabel B) q v) := by
  obtain ⟨γ,h0,hγ,hv⟩ := TauCeti.Manifold.exists_contMDiff_curveVelocity_eq
    (I := J) (n := ∞) q BoundarylessManifold.isInteriorPoint v 0
  have hq' : (γ 0).2 ∈ Ioo 0 x.T := h0.symm ▸ hq
  have hγ' := hγ.mdifferentiable (by simp) 0
  have hν := (x.hν_sm (γ 0) hq').mdifferentiableAt (by simp)
  have hc' := mdifferentiableAt_sectionCoord (x.x ∘ γ) (fun u => x.ν (γ u))
    (hν.comp 0 hγ') (FiberBundle.mem_baseSet_trivializationAt (ℝ × V)
      (TangentSpace R) (x.x (γ 0)))
  have ht := h.isometry.mfderiv_alongCurve (g).isLeviCivitaConnection_leviCivitaConnection
    (g).isLeviCivitaConnection_leviCivitaConnection
    (((x.hx_sm (γ 0) hq').mdifferentiableAt (by simp)).comp 0 hγ')
    (mdifferentiableAt_iff_differentiableAt.mp hc')
  let δ := x.relabel B ∘ γ
  have hm : ∀ᶠ u in 𝓝 (0:ℝ), (γ u).2 ∈ Ioo 0 x.T :=
    (hγ.continuous.tendsto 0).eventually (x.near hq')
  have hb : (B ∘ x.x ∘ γ) =ᶠ[𝓝 (0:ℝ)] x.x ∘ δ := hm.mono fun _ hr => (h.point hr).symm
  have hw : ∀ᶠ u in 𝓝 (0:ℝ), HEq (mfderiv R R B (x.x (γ u)) (x.ν (γ u))) (x.ν (δ u)) :=
    hm.mono fun _ hr => heq_of_eq (h.speed_normal hc hne hr).2
  have he := (g).leviCivitaConnection.alongCurve_congr_heq
    (V := fun u => mfderiv R R B (x.x (γ u)) (x.ν (γ u))) (W := fun u => x.ν (δ u)) hb hw
  have hδ := ((h.relabel_sm hc hq').mdifferentiableAt (by simp)).comp 0 hγ'
  have heq := ht.trans (eq_of_heq he)
  erw [← (g).leviCivitaConnection.alongMap_curveVelocity x.x x.ν hγ' hν,
    ← (g).leviCivitaConnection.alongMap_curveVelocity x.x x.ν hδ
      ((x.hν_sm (δ 0) hq').mdifferentiableAt (by simp))] at heq
  have ha : curveVelocity J δ 0 = mfderiv J J (x.relabel B) (γ 0) (curveVelocity J γ 0) := by
    erw [curveVelocity_apply,curveVelocity_apply,mfderiv_comp_apply _
      ((h.relabel_sm hc hq').mdifferentiableAt (by simp)) hγ']
  change mfderiv R R B (x.x (γ 0))
    ((g).leviCivitaConnection.alongMap J x.x x.ν (γ 0) (curveVelocity J γ 0)) =
    (g).leviCivitaConnection.alongMap J x.x x.ν (x.relabel B (γ 0)) (curveVelocity J δ 0) at heq
  rw [ha,hv,h0] at heq
  exact heq

variable (hfix : x.FixedNormal)
include hfix

omit h hc hne [PreconnectedSpace M] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [I.Boundaryless] in
private theorem delta_zero (hq : q.2 ∈ Ioo 0 x.T) (w : TangentSpace I q.1)
    (hw : (g).leviCivitaConnection.alongMap J x.x x.ν q (w,(1:ℝ)) = 0) : w = 0 := by
  let L := (g).leviCivitaConnection.alongMap J x.x x.ν q
  have ha : (w,(0:ℝ)) + ((0,(1:ℝ)) : TangentSpace I q.1 × ℝ) = (w,(1:ℝ)) :=
    Prod.ext (add_zero w) (zero_add (1:ℝ))
  have hd : x.Dx x.ν q w + L (dtField I q) = 0 :=
    (map_add L (w,(0:ℝ)) (dtField I q)).symm.trans ((congrArg L ha).trans hw)
  have hz : L (dtField I q) = 0 := hfix q hq
  rw [hz, add_zero] at hd
  by_contra hn
  have hp : 0 < g (x.x q) (x.Dx x.ν q w) (x.dx q w) := x.hh_pos q hq w hn
  rw [hd, map_zero] at hp
  exact lt_irrefl (0:ℝ) hp

omit hfix hne in
private theorem relabel_time (hq : q.2 ∈ Ioo 0 x.T) :
    mfderiv J J (x.relabel B) q (dtField I q) =
      (mfderiv J I (x.label B) q (dtField I q), (1:ℝ)) := by
  have h₂ : MDifferentiableAt J 𝓘(ℝ) Prod.snd q := mdifferentiableAt_snd
  erw [mfderiv_prodMk ((h.smooth hc hq).mdifferentiableAt (by simp)) h₂, mfderiv_snd]
  rfl

theorem static_zero (hq : q.2 ∈ Ioo 0 x.T) :
    mfderiv J I (x.label B) q (dtField I q) = 0 := by
  have he := h.normal_derivative hc hne hq (dtField I q)
  rw [hfix q hq, map_zero, h.relabel_time hc hq] at he
  exact delta_zero hfix (q := x.relabel B q) hq _ he.symm

theorem static_fixed (y : M) {s t : ℝ} (hs : s ∈ Ioo 0 x.T) (ht : t ∈ Ioo 0 x.T) :
    x.label B (y,s) = x.label B (y,t) := by
  let c := fun r : ℝ => (y,r)
  have hc' : MDifferentiable 𝓘(ℝ) (I.prod 𝓘(ℝ)) c :=
    mdifferentiable_const.prodMk mdifferentiable_id
  have hd : MDifferentiableOn 𝓘(ℝ) I (x.label B ∘ c) (Ioo 0 x.T) :=
    fun r hr => (((h.smooth hc (q := (y,r)) hr).mdifferentiableAt (by simp)).comp
      r (hc' r)).mdifferentiableWithinAt
  refine hd.apply_eq_of_mfderiv_eq_zero isOpen_Ioo isPreconnected_Ioo ?_ hs ht
  intro r hr
  have h₁ : MDifferentiableAt 𝓘(ℝ) I (fun _ => y) r := mdifferentiableAt_const
  have h₂ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) id r := mdifferentiableAt_id
  have hd₁ : mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) c r 1 = dtField I (y,r) := by
    erw [mfderiv_prodMk h₁ h₂, mfderiv_const, mfderiv_id]
    rfl
  have hz : mfderiv 𝓘(ℝ) I (x.label B ∘ c) r 1 = 0 := by
    rw [mfderiv_comp_apply r ((h.smooth hc (q := c r) hr).mdifferentiableAt (by simp)) (hc' r), hd₁]
    exact h.static_zero hc hne hfix hr
  apply ContinuousLinearMap.ext
  intro (u : ℝ)
  have hh := congrArg (fun z => u • z) hz
  erw [← map_smul, smul_eq_mul, mul_one, smul_zero] at hh
  exact hh


end ImageSymmetry

omit [I.Boundaryless] in
/-- Lemma 3.2 at each interior time, obtained on a slab about that time. -/
theorem fixedNormal_of_static (hne : x.RegularSpeed) (hs : (x.toInterior hne).NormalStatic) :
    x.FixedNormal := by
  intro q hq
  obtain ⟨a, ha, hat⟩ := exists_between hq.1
  obtain ⟨b, htb, hb⟩ := exists_between hq.2
  have hab := hat.trans htb
  obtain ⟨τ⟩ := TimeClamp.nonempty ha hab.le hb
  let X := x.toInterior hne
  let p := (q.1,q.2 - a)
  have hp : p.2 ∈ Ioo 0 (b-a) := ⟨sub_pos.mpr hat, sub_lt_sub_right htb _⟩
  have hz := (X.staticSlab hs τ hab).lemma_3_2_eq_3_5 (p := p) hp
  have he : X.slabMap τ p = q := by
    change (q.1,τ.time (a + (q.2 - a))) = q
    rw [add_sub_cancel, τ.eq ⟨hat.le,htb.le⟩]
  have h := (X.slabMap_smooth τ p).mdifferentiableAt (by simp)
  have hx := (x.hx_sm (X.slabMap τ p) (τ.mem _)).mdifferentiableAt (by simp)
  have hν := mdifferentiableAt_sectionCoord x.x x.ν
    ((x.hν_sm (X.slabMap τ p) (τ.mem _)).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt (ℝ × V) (TangentSpace R) (x.x (X.slabMap τ p)))
  change (g).leviCivitaConnection.alongMap J (x.x ∘ X.slabMap τ)
    (fun z => x.ν (X.slabMap τ z)) p (dtField I p) = 0 at hz
  erw [(g).leviCivitaConnection.alongMap_comp x.x x.ν h hx hν,
    ContinuousLinearMap.comp_apply, X.slabMap_time τ (q := p) (Ioo_subset_Icc_self hp), he] at hz
  exact hz

variable [PreconnectedSpace M] {G : Type*} [Group G] [MulAction G (ℝ × V)]

/-- A compact quotient at a single time supplies representatives at all interior times. -/
theorem static_representatives (hc : x.Complete) (hne : x.RegularSpeed) (hfix : x.FixedNormal)
    (hG : ∀ a : G, x.ImageSymmetry (fun u => a • u))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 x.T) [CompactSpace (Quotient (x.sliceOrbit G t₀))] :
    ∃ K : Set M, IsCompact K ∧ ∀ y, ∀ s ∈ Ioo 0 x.T, ∃ z ∈ K,
      (x.toInterior hne).u y s = (x.toInterior hne).u z s := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K,hK,hr⟩ := compact_representatives (quotient_open hc hG ht₀) Quotient.mk_surjective
  refine ⟨K,hK,fun y s hs => ?_⟩
  obtain ⟨z,hz,he⟩ := hr y
  obtain ⟨a,ha⟩ := orbit_lift hc hG ht₀ he.symm
  have hf : x.f y =ᶠ[𝓝 s] x.f z := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with v hv
    have hu := ((hG a).speed_normal hc hne (q := (y,v)) hv).1
    change x.label (fun u => a • u) (y,t₀) = z at ha
    rw [(hG a).static_fixed hc hne hfix y ht₀ hv] at ha
    exact hu.trans (congrArg (fun w => x.f w v) ha)
  refine ⟨z,hz,?_⟩
  change deriv (x.f y) s / x.f y s = deriv (x.f z) s / x.f z s
  rw [hf.deriv_eq, hf.eq_of_nhds]

end HarnackFlows.Hypersurface
