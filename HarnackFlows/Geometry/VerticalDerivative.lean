import HarnackFlows.Geometry.ParallelAlong

/-!
# Differentiation in the fibers of the tangent bundle

The vertical derivative of a smooth scalar function is a covector at the
base point. We define it in a tangent chart and identify its value on each
vector with the derivative along the corresponding affine line in the fiber.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

namespace Transport

variable {ψ : TangentBundle I M → ℝ} {a : M} {v : TangentSpace I a}

/-- The coordinate expression of a scalar function on the tangent bundle. -/
def scalarChart (ψ : TangentBundle I M → ℝ) (a : M) (x : M) (z : E) : ℝ :=
  ψ ⟨x, (trivializationAt E (TangentSpace I) a).symmL ℝ x z⟩

omit [FiniteDimensional ℝ E] in
lemma scalarChart_at (ψ : TangentBundle I M → ℝ) (a : M)
    {x : M} (h : x ∈ (trivializationAt E (TangentSpace I) a).baseSet)
    (w : TangentSpace I x) :
    scalarChart ψ a x ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x w) =
      ψ ⟨x, w⟩ := by
  unfold scalarChart
  rw [Trivialization.symmL_continuousLinearMapAt _ h]

omit [FiniteDimensional ℝ E] in
lemma scalarChart_mdiff (hψ : MDifferentiableAt I.tangent 𝓘(ℝ) ψ ⟨a,v⟩) :
    MDifferentiableAt (I.prod 𝓘(ℝ,E)) 𝓘(ℝ)
      (fun p : M × E => scalarChart ψ a p.1 p.2)
      (a,(trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ a v) := by
  let e := trivializationAt E (TangentSpace I) a
  let z := e.continuousLinearMapAt ℝ a v
  have ha : a ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) a
  have he := (e.contMDiffAt_symm (n := 1) (IB := I) (x := (a,z))
    (e.mem_target.mpr ha)).mdifferentiableAt one_ne_zero
  have heq : ∀ x ∈ e.baseSet, ∀ w : E,
      TotalSpace.mk' E x (e.symmL ℝ x w) = e.toOpenPartialHomeomorph.symm (x,w) := by
    intro x hx w
    rw [Trivialization.symmL_apply _ hx]
    exact e.mk_symm hx w
  have hid : e.toOpenPartialHomeomorph.symm (a,z) = ⟨a,v⟩ := by
    rw [← heq a ha, show e.symmL ℝ a z = v from e.symmL_continuousLinearMapAt ha v]
  have hr : MDifferentiableAt I.tangent 𝓘(ℝ) ψ (e.toOpenPartialHomeomorph.symm (a,z)) :=
    hid.symm ▸ hψ
  refine (hr.comp (a,z) he).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds (e.open_baseSet.mem_nhds ha)] with p hp
  exact congrArg ψ (heq p.1 hp p.2)

/-- A covector in the fiber over the foot point. -/
def verticalD (ψ : TangentBundle I M → ℝ) (u : TangentBundle I M) :
    TangentSpace I u.1 →L[ℝ] ℝ :=
  let L := (trivializationAt E (TangentSpace I) u.1).continuousLinearMapAt ℝ u.1
  (fderiv ℝ (scalarChart ψ u.1 u.1) (L u.2)).comp L

/-- Raising the index with the ambient metric. -/
def verticalG (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ψ : TangentBundle I M → ℝ) (u : TangentBundle I M) : TangentSpace I u.1 :=
  (g u.1).inverse (verticalD ψ u)

lemma pair_verticalG (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ψ : TangentBundle I M → ℝ) (u : TangentBundle I M) (w : TangentSpace I u.1) :
    g u.1 w (verticalG g ψ u) = verticalD ψ u w := by
  rw [g.apply_comm]
  exact g.isStrong.apply_inverse_apply _ _ _

omit [FiniteDimensional ℝ E] in
/-- The directional derivative at `v` in the fiber over `a`. -/
theorem vertical_line (hψ : MDifferentiableAt I.tangent 𝓘(ℝ) ψ ⟨a,v⟩)
    (w : TangentSpace I a) :
    HasDerivAt (fun s : ℝ => ψ ⟨a,v + s • w⟩) (verticalD ψ ⟨a,v⟩ w) 0 := by
  let L := (trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ a
  have h : DifferentiableAt ℝ (scalarChart ψ a a) (L v) :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((scalarChart_mdiff hψ).comp (L v) (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
  let l : ℝ → E := fun s => L v + s • L w
  have hl : HasDerivAt l (L w) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (L w)).const_add (L v)
  have heq : scalarChart ψ a a ∘ l = (fun s : ℝ => ψ ⟨a,v + s • w⟩) := by
    funext s
    simp only [comp_apply, l, ← map_smul, ← map_add]
    exact scalarChart_at ψ a (mem_baseSet_trivializationAt E (TangentSpace I) a) _
  have hx : l 0 = L v := by simp [l]
  have hf : HasFDerivAt (scalarChart ψ a a) (fderiv ℝ (scalarChart ψ a a) (L v)) (l 0) := by
    rw [hx]
    exact h.hasFDerivAt
  have hd := hf.comp_hasDerivAt 0 hl
  rw [heq] at hd
  exact hd

omit [FiniteDimensional ℝ E] in
/-- Smooth dependence of the vertical derivative on both the point and the
vector. First test it on a smooth local field `W`. -/
lemma verticalD_smooth_apply {u : TangentBundle I M}
    (hψ : ContMDiffAt I.tangent 𝓘(ℝ) ∞ ψ u) {W : ∀ x, TangentSpace I x}
    (hw : ContMDiffAt I I.tangent ∞ (fun x => TotalSpace.mk' E x (W x)) u.1) :
    ContMDiffAt I.tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle I M => verticalD ψ z (W z.1)) u := by
  let J := I.tangent.prod 𝓘(ℝ)
  let A : TangentBundle I M × ℝ → TangentBundle I M :=
    fun p => ⟨p.1.1,p.1.2 + p.2 • W p.1.1⟩
  let F := ψ ∘ A
  have h₁ : ContMDiffAt J I.tangent ∞
      (fun p : TangentBundle I M × ℝ => TotalSpace.mk' E p.1.1 p.1.2) (u,0) :=
    contMDiffAt_fst
  have h₂ : ContMDiffAt J I.tangent ∞
      (fun p : TangentBundle I M × ℝ => TotalSpace.mk' E p.1.1 (W p.1.1)) (u,0) :=
    hw.comp (u,0) ((contMDiffAt_proj (TangentSpace I) (p := u)).comp (u,0) contMDiffAt_fst)
  have h₃ : ContMDiffAt J I.tangent ∞
      (fun p : TangentBundle I M × ℝ => TotalSpace.mk' E p.1.1 (p.2 • W p.1.1)) (u,0) :=
    contMDiffAt_snd.smul_totalSpace h₂
  have hA : ContMDiffAt J I.tangent ∞ A (u,0) := h₁.add_sectionAlong h₃
  have hF : ContMDiffAt J 𝓘(ℝ) ∞ F (u,0) := by
    refine ContMDiffAt.comp _ ?_ hA
    simpa [A] using hψ
  let p := (u,(0:ℝ))
  have hd := hF.contMDiffAt_mvfderiv_apply (m := ∞)
    (p := TotalSpace.mk' ((E × E) × ℝ) p (dtField I.tangent p)) (by simp)
  have hc := (hd.comp p (contMDiff_dtField I.tangent p)).comp u
    (contMDiffAt_id.prodMk (contMDiffAt_const (c := (0:ℝ))))
  have hψ' := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hψ.of_le (by simp))
  have hF' := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hF.of_le (by simp))
  have hi : ContinuousAt (fun z : TangentBundle I M => (z,(0:ℝ))) u :=
    continuousAt_id.prodMk_nhds continuousAt_const
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hψ', hi.eventually hF'] with z hz hz'
  exact (vertical_line (hz.mdifferentiableAt one_ne_zero) (W z.1)).deriv.symm.trans
    (mvfderiv_prod_dtField I.tangent (hz'.mdifferentiableAt one_ne_zero)).symm

/-- Smoothness in the pullback of the cotangent bundle. -/
theorem verticalD_smooth {u : TangentBundle I M}
    (hψ : ContMDiffAt I.tangent 𝓘(ℝ) ∞ ψ u) :
    ContMDiffAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : M => TangentSpace I x →L[ℝ] ℝ)
        z.1 (verticalD ψ z)) u := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_proj (TangentSpace I), contMDiffAt_clm_apply.2 fun w => ?_⟩
  let e := trivializationAt E (TangentSpace I) u.1
  have he : u.1 ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) u.1
  have hs : ContMDiffAt I I.tangent ∞ (fun x => TotalSpace.mk' E x (e.symm x w)) u.1 := by
    rw [contMDiffAt_section_iff]
    refine (contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds he] with y hy
    exact congrArg Prod.snd (e.apply_mk_symm hy w)
  refine (verticalD_smooth_apply hψ hs).congr_of_eventuallyEq ?_
  filter_upwards [(contMDiffAt_proj (IB := I) (n := ∞) (TangentSpace I)
    (p := u)).continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with z hz
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [e.symmL_apply hz]
  erw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

theorem verticalG_smooth (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {u : TangentBundle I M} (hψ : ContMDiffAt I.tangent 𝓘(ℝ) ∞ ψ u) :
    ContMDiffAt I.tangent I.tangent ∞
      (fun z => TotalSpace.mk' E z.1 (verticalG g ψ z)) u := by
  have h := (g.isStrong.contMDiff_inverse u.1).comp u
    (contMDiffAt_proj (TangentSpace I))
  exact h.clm_bundle_apply (verticalD_smooth hψ)

end Transport
end HarnackFlows
