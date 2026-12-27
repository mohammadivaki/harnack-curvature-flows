import HarnackFlows.Harnack.WeightedGeometric

/-!
# The gradient at the initial time

For a smooth family with positive second fundamental form at time zero,
the gradient with respect to the second fundamental form extends continuously.
We evaluate the smooth data at time $r^2$ to use the local inversion argument
on an open neighborhood of $r=0$. The flow equation is used only for $t>0$.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {n : ℕ} {R a b t : ℝ}

namespace Hypersurface

/-- Smooth extension of the immersion and its normal, with strictly convex
initial hypersurface. No equation is prescribed at negative times. -/
structure SmoothInitial (D : Hypersurface I M gN) : Prop where
  position : ∀ y, ContMDiffAt (I.prod 𝓘(ℝ)) IN ∞ D.x (y,0)
  normal : ∀ y, ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
    (fun p => TotalSpace.mk' EN (D.x p) (D.ν p)) (y,0)
  positive : ∀ y, ∀ v : TangentSpace I y, v ≠ 0 → 0 < D.second (y,0) v v

variable {D : Hypersurface I M gN} {q : M × ℝ}

/-- The gradient defined by the second fundamental form, including at the
initial time. -/
def closedV (D : Hypersurface I M gN) (q : M × ℝ) : TangentSpace I q.1 :=
  (D.second q).inverse (mvfderiv I (fun z => D.f z q.2) q.1)

namespace SmoothInitial

variable (hi : D.SmoothInitial)

section
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N]

include hi

omit [IsManifold I ∞ M] in
lemma position_sm (hq : q.2 ∈ Ico 0 D.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) IN ∞ D.x q := by
  rcases hq.1.eq_or_lt with he|hl
  · simpa only [he,Prod.mk.eta] using hi.position q.1
  · exact D.hx_sm q ⟨hl,hq.2⟩

omit [IsManifold I ∞ M] in
lemma normal_sm (hq : q.2 ∈ Ico 0 D.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun p => TotalSpace.mk' EN (D.x p) (D.ν p)) q := by
  rcases hq.1.eq_or_lt with he|hl
  · simpa only [he,Prod.mk.eta] using hi.normal q.1
  · exact D.hν_sm q ⟨hl,hq.2⟩

omit [IsManifold I ∞ M] in
lemma second_pos (hq : q.2 ∈ Ico 0 D.T) (v : TangentSpace I q.1) (hv : v ≠ 0) :
    0 < D.second q v v := by
  rcases hq.1.eq_or_lt with he|hl
  · rcases q with ⟨y,s⟩
    change 0 = s at he
    subst s
    exact hi.positive y v hv
  · exact D.second_pos ⟨hl,hq.2⟩ v hv

omit [IsManifold I ∞ M] in
lemma unit (hq : q.2 ∈ Ico 0 D.T) :
    gN (D.x q) (D.ν q) (D.ν q) = D.σ := by
  have hc : ContinuousAt (fun s : ℝ => gN (D.x (q.1,s)) (D.ν (q.1,s)) (D.ν (q.1,s))) q.2 :=
    (nondeg_contMDiffAt_alongMap gN (hi.position_sm hq) (hi.normal_sm hq)
      (hi.normal_sm hq)).continuousAt.comp (f := fun s => (q.1,s))
        (continuousAt_const.prodMk continuousAt_id)
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hq.2] with s hs using
        (D.hν_unit (q.1,s) ⟨hq.1.trans_lt hs.1, hs.2⟩).symm))

lemma speed_sm (hq : q.2 ∈ Ico 0 D.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ => D.f p.1 p.2) q := by
  have hv : ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun p => TotalSpace.mk' EN (D.x p) (D.velocity p)) q :=
    ((hi.position_sm hq).contMDiffAt_tangentMap (X := TotalSpace.mk' (E × ℝ) q (dtField I q))
      (m := ∞) (by simp)).comp q (contMDiff_dtField I q)
  exact (nondeg_contMDiffAt_alongMap gN (hi.position_sm hq) hv (hi.normal_sm hq)).neg

end

section
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

include hi in
lemma second_sm (hq : q.2 ∈ Ico 0 D.T) {U V : ∀ y : M, TangentSpace I y}
    (hU : CMDiffAt ∞ (T% U) q.1) (hV : CMDiffAt ∞ (T% V) q.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun r => D.second r (U r.1) (V r.1)) q := by
  have hd : ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun r => TotalSpace.mk' EN (D.x r) (D.dx r (V r.1))) q :=
    ((hi.position_sm hq).contMDiffAt_tangentMap (X := TotalSpace.mk' (E × ℝ) q (liftField I V q))
      (m := ∞) (by simp)).comp q
      (contMDiffAt_prodVectorField hV (contMDiff_zeroField_real q.2))
  exact nondeg_contMDiffAt_alongMap gN (hi.position_sm hq)
    (D.contMDiffAt_Dx_lift (hi.normal_sm hq) hU) hd

end

section
omit [BoundarylessManifold I M]
include hi

lemma second_symm (hq : q.2 ∈ Ico 0 D.T) (v w : TangentSpace I q.1) :
    D.second q v w = D.second q w v := by
  obtain ⟨X,hX,hv⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y,hY,hw⟩ := exists_contMDiff_section_eq I E ∞ w
  rw [← hv, ← hw]
  have hc (U V : ∀ z : M, TangentSpace I z) (hu : CMDiff ∞ (T% U)) (hv : CMDiff ∞ (T% V)) :
      ContinuousAt (fun s : ℝ => D.second (q.1,s) (U q.1) (V q.1)) q.2 :=
    (hi.second_sm hq (hu q.1) (hv q.1)).continuousAt.comp
      (f := fun s => (q.1,s)) (continuousAt_const.prodMk continuousAt_id)
  exact tendsto_nhds_unique ((hc X Y hX hY).tendsto.mono_left nhdsWithin_le_nhds)
    (((hc Y X hY hX).tendsto.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [Ioo_mem_nhdsGT hq.2] with s hs using
        D.second_symm (p := (q.1,s)) ⟨hq.1.trans_lt hs.1,hs.2⟩ _ _))

lemma gradient (hq : q.2 ∈ Ico 0 D.T) (v : TangentSpace I q.1) :
    D.second q (D.closedV q) v = mvfderiv I (fun z => D.f z q.2) q.1 v := by
  let G := sliceMetric (I := I) D.second q.2 (fun y => hi.second_symm (q := (y,q.2)) hq)
    (fun y u hu => (hi.second_pos (q := (y,q.2)) hq u hu).ne')
    (fun y _ _ hU hV => hi.second_sm (q := (y,q.2)) hq hU hV)
  exact G.isStrong.apply_inverse_apply q.1 (mvfderiv I (fun z => D.f z q.2) q.1) v

lemma closedV_eq (hq : q.2 ∈ Ioo 0 D.T) : D.closedV q = D.V q.1 q.2 := by
  have he := hi.gradient (q := q) ⟨hq.1.le, hq.2⟩
  apply sub_eq_zero.mp
  by_contra hn
  apply (D.second_pos hq _ hn).ne'
  rw [map_sub (D.second q), FunLike.coe_sub, Pi.sub_apply, he, D.V_gradient hq, sub_self]

end

/-- Squaring time puts the initial slice in the interior of the parameter domain. -/
abbrev sqTime (q : M × ℝ) : M × ℝ := (q.1,q.2 ^ 2)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M] in
lemma sqTime_sm : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (sqTime (M := M)) := by
  have hc : ContDiff ℝ ∞ (fun r : ℝ => r ^ 2) := contDiff_id.pow 2
  exact contMDiff_fst.prodMk (hc.contMDiff.comp contMDiff_snd)

omit [BoundarylessManifold I M] in
include hi in
lemma closedV_sqTime_sm (hq : q.2 ^ 2 < D.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun r => TotalSpace.mk' E r.1 (D.closedV (sqTime r))) q := by
  have hs : (sqTime q).2 ∈ Ico 0 D.T := ⟨sq_nonneg _,hq⟩
  have ht : ∀ᶠ r : M × ℝ in 𝓝 q, (sqTime r).2 ∈ Ico 0 D.T := by
    filter_upwards [((continuous_snd.pow 2).continuousAt (x := q)).eventually
      (gt_mem_nhds hq)] with r hr using ⟨sq_nonneg _,hr⟩
  refine contMDiffAt_of_nondeg_pairing I (b := fun r u v => D.second (sqTime r) u v)
    (Z := fun r => D.closedV (sqTime r))
    (ht.mono fun r hr => hi.second_symm (q := sqTime r) hr)
    (Eventually.of_forall fun r v => ⟨fun u w => by rw [map_add, FunLike.coe_add, Pi.add_apply],
      fun c u => by rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]⟩)
    (ht.mono fun r hr u hu => by
      by_contra hn
      exact (hi.second_pos (q := sqTime r) hr u hn).ne' (hu u))
    (fun U V hU hV => (hi.second_sm (q := sqTime q) hs hU hV).comp q (sqTime_sm (I := I) q)) ?_
  intro W hW
  refine ((smooth_spatial (hi.speed_sm (q := sqTime q) hs) hW).comp q
    (sqTime_sm (I := I) q)).congr_of_eventuallyEq ?_
  filter_upwards [ht] with r hr
  rw [hi.gradient (q := sqTime r) hr]
  exact (mvfderiv_prod_liftField I
    ((hi.speed_sm (q := sqTime r) hr).mdifferentiableAt (by simp)) (W r.1)).symm

omit [BoundarylessManifold I M] in
include hi in
lemma pushed_sqTime_sm (hq : q.2 ^ 2 < D.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun r => TotalSpace.mk' EN (D.x (sqTime r)) (D.dx (sqTime r) (D.closedV (sqTime r)))) q := by
  have hs : (sqTime q).2 ∈ Ico 0 D.T := ⟨sq_nonneg _,hq⟩
  have hz : ContMDiffAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞
      (fun r => TotalSpace.mk' (E × ℝ) (E := TangentSpace (I.prod 𝓘(ℝ)))
        (sqTime r) (D.closedV (sqTime r), (0 : ℝ))) q :=
    (contMDiff_equivTangentBundleProd_symm (I := I) (M := M) (I' := 𝓘(ℝ)) (M' := ℝ) _).comp q
      ((hi.closedV_sqTime_sm hq).prodMk ((contMDiff_zeroField_real _).comp q
        (contMDiffAt_snd.comp q (sqTime_sm (I := I) q))))
  exact ((hi.position_sm (q := sqTime q) hs).contMDiffAt_tangentMap
    (X := TotalSpace.mk' (E × ℝ) (E := TangentSpace (I.prod 𝓘(ℝ)))
      (sqTime q) (D.closedV (sqTime q), (0 : ℝ))) (m := ∞) (by simp)).comp q hz

end SmoothInitial
end Hypersurface
end HarnackFlows
