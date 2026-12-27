import HarnackFlows.Geometry.Polar
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Changing from ordinary to normal-static labels

Starting from the normal velocity in (1.2), the change of labels integrating
`-V` adds the tangential velocity in (1.1). On a compact label manifold the
suspended vector field is complete. Interchanging the two times gives a
jointly smooth inverse and hence a smooth pullback of `V`.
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

namespace SpacelikeFamily

variable (x : SpacelikeFamily I M gN)

def negativeV (t : ℝ) (y : M) : TangentSpace I y := -x.V_field y t

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem negativeV_smooth : ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
    (fun p : ℝ × M => (⟨p.2, x.negativeV p.1 p.2⟩ : TangentBundle I M)) := by
  have hz : ContMDiff (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun p : M × ℝ => TotalSpace.mk' E p.1 (0 : TangentSpace I p.1)) :=
    (contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_fst
  have h := hz.sub_sectionAlong x.hV_sm
  simp only [zero_sub] at h
  exact h.comp (contMDiff_snd.prodMk contMDiff_fst)

/-- Global existence for the time-dependent label field. This holds on a
compact label manifold and also for equivariant fields admitting compact
sets of representatives. -/
class CompleteLabels : Prop where
  complete : IsCompleteVectorField (timeDependentSuspensionField x.negativeV)

instance completeLabels_of_compact [CompactSpace M] : x.CompleteLabels where
  complete := by
    let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    exact isCompleteVectorField_timeDependentSuspensionField_of_compactSpace
      (x.negativeV_smooth.of_le (by simp))

variable [x.CompleteLabels]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem negativeV_complete :
    IsCompleteVectorField (timeDependentSuspensionField x.negativeV) :=
  CompleteLabels.complete (x := x)

/-- The diffeomorphism carrying the label at time `s₀` to the ordinary
label at time `t` along the integral curve of `-V`. -/
def backLabels (s₀ t : ℝ) : M ≃ₘ^∞⟮I, I⟯ M := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact timeDependentFlowDiffeomorph x.negativeV_complete (n := ⊤) le_top x.negativeV_smooth s₀ t

omit [T2Space N] in
theorem backLabels_initial (s₀ : ℝ) (y : M) : x.backLabels s₀ s₀ y = y :=
  timeDependentFlowOf_self x.negativeV s₀ y

omit [T2Space N] in
theorem backLabels_ode (s₀ : ℝ) (y : M) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ) I (fun s => x.backLabels s₀ s y) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-x.V_field (x.backLabels s₀ t y) t)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact hasMFDerivAt_timeDependentFlowOf (X := x.negativeV) (s := s₀) (t := t) (x := y)
    (x.negativeV_smooth.of_le (by simp))
    (mem_timeDependentFlowDomain.2 (x.negativeV_complete.mem_flowDomain _ _))

omit [T2Space N] in
theorem backLabels_smooth (s₀ : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ)) I ∞ (fun p : M × ℝ => x.backLabels s₀ p.2 p.1) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact (contMDiff_timeDependentFlowOf x.negativeV_complete (n := ⊤) le_top
    x.negativeV_smooth).comp (((contMDiff_const (c := s₀)).prodMk contMDiff_snd).prodMk contMDiff_fst)

omit [T2Space N] in
theorem backGraph_smooth (s₀ : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      (fun p : M × ℝ => (x.backLabels s₀ p.2 p.1, p.2)) :=
  (x.backLabels_smooth s₀).prodMk contMDiff_snd

omit [T2Space N] in
theorem backLabels_symm_smooth (s₀ : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ)) I ∞ (fun p : M × ℝ => (x.backLabels s₀ p.2).symm p.1) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact (contMDiff_timeDependentFlowOf x.negativeV_complete (n := ⊤) le_top
    x.negativeV_smooth).comp ((contMDiff_snd.prodMk (contMDiff_const (c := s₀))).prodMk contMDiff_fst)

/-- Spatial tangent map of the change of labels. -/
def dBackLabels (s₀ : ℝ) (y : M) (t : ℝ) :
    TangentSpace I y ≃L[ℝ] TangentSpace I (x.backLabels s₀ t y) :=
  (x.backLabels s₀ t).mfderivToContinuousLinearEquiv (by simp) y

omit [T2Space N] in
theorem dBackLabels_apply (s₀ : ℝ) (y : M) (t : ℝ) (v : TangentSpace I y) :
    x.dBackLabels s₀ y t v = mfderiv I I (x.backLabels s₀ t) y v :=
  rfl

/-- Pullback of the gradient by the diffeomorphism of labels. -/
def backV (s₀ : ℝ) (y : M) (t : ℝ) : TangentSpace I y :=
  (x.dBackLabels s₀ y t).symm (x.V_field (x.backLabels s₀ t y) t)

omit [T2Space N] in
theorem dBackLabels_backV (s₀ : ℝ) (y : M) (t : ℝ) :
    x.dBackLabels s₀ y t (x.backV s₀ y t) = x.V_field (x.backLabels s₀ t y) t :=
  (x.dBackLabels s₀ y t).apply_symm_apply _

omit [T2Space N] in
theorem backV_smooth (s₀ : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun p : M × ℝ => TotalSpace.mk' E p.1 (x.backV s₀ p.1 p.2)) := by
  let g := fun p : M × ℝ => (x.backLabels s₀ p.2).symm p.1
  let L : M × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (M × ℝ) :=
    fun p => ⟨p, (x.V_field p.1 p.2, (0 : ℝ))⟩
  have hL : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞ L :=
    (contMDiff_equivTangentBundleProd_symm (I := I) (M := M) (I' := 𝓘(ℝ)) (M' := ℝ)).comp
      (x.hV_sm.prodMk (contMDiff_zeroField_real.comp contMDiff_snd))
  have hg : ContMDiff (I.prod 𝓘(ℝ)) I ∞ g := x.backLabels_symm_smooth s₀
  have h := (hg.contMDiff_tangentMap (m := ∞) (by simp)).comp (hL.comp (x.backGraph_smooth s₀))
  apply h.congr
  rintro ⟨y,t⟩
  let φ := x.backLabels s₀ t
  let i := fun z : M => (z,t)
  let v : TangentBundle I M := ⟨y, x.backV s₀ y t⟩
  have hi : MDifferentiable I (I.prod 𝓘(ℝ)) i :=
    mdifferentiable_id.prodMk mdifferentiable_const
  have hφ := φ.mdifferentiable (by simp)
  have hv : tangentMap I (I.prod 𝓘(ℝ)) (i ∘ φ) v = L (φ y, t) := by
    rw [tangentMap_comp_at _ (hi _) (hφ _)]
    unfold i
    rw [tangentMap_prod_left]
    change TotalSpace.mk' (E × ℝ) (E := TangentSpace (I.prod 𝓘(ℝ))) (φ y, t)
      (x.dBackLabels s₀ y t (x.backV s₀ y t), (0 : ℝ)) = _
    rw [x.dBackLabels_backV]
  have he : g ∘ (i ∘ φ) = id := funext fun z => φ.symm_apply_apply z
  change v = tangentMap (I.prod 𝓘(ℝ)) I g (L (φ y, t))
  rw [← hv, ← tangentMap_comp_at _ (hg.mdifferentiable (by simp) _) ((hi.comp hφ) _),
    he, tangentMap_id]
  rfl

end SpacelikeFamily
end HarnackFlows
