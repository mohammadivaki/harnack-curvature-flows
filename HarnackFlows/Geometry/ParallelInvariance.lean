import HarnackFlows.Geometry.VerticalDerivative

/-!
# Consequences of invariance under parallel translation

For a field along a curve, compare its derivative with that of the parallel
field with the same value at the given time. The connection terms cancel.
For a parallel field, vary its initial value along a straight line and
differentiate the endpoint equality. This proves that the vertical gradient
is parallel.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

namespace Transport

variable {γ : ℝ → M} {t : ℝ} {S P : ∀ r, TangentSpace I (γ r)}
  {ψ : TangentBundle I M → ℝ}

/-- Parallelism at a point of the parameter interval. -/
def ParallelAt (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (S : ∀ r, TangentSpace I (γ r)) (t : ℝ) : Prop :=
  MDifferentiableAt 𝓘(ℝ) I.tangent (fun r => TotalSpace.mk' E (γ r) (S r)) t ∧
  g.leviCivitaConnection.alongMap 𝓘(ℝ) γ S t 1 = 0

/-- Only the values at the endpoints occur in this condition. -/
def Invariant (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ψ : TangentBundle I M → ℝ) : Prop :=
  ∀ (γ : ℝ → M) (S : ∀ r, TangentSpace I (γ r)) (U : Set ℝ), IsOpen U →
    IsPreconnected U → (∀ r ∈ U, ParallelAt g γ S r) →
    ∀ r ∈ U, ∀ s ∈ U, ψ ⟨γ r,S r⟩ = ψ ⟨γ s,S s⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma base_smooth (hS : ContMDiffAt 𝓘(ℝ) I.tangent ∞
    (fun r => TotalSpace.mk' E (γ r) (S r)) t) :
    ContMDiffAt 𝓘(ℝ) I ∞ γ t :=
  (contMDiffAt_proj (TangentSpace I)).comp t hS

omit [T2Space M] in
lemma ParallelAt.base (hS : ParallelAt g γ S t) : MDifferentiableAt 𝓘(ℝ) I γ t :=
  ((contMDiffAt_proj (TangentSpace I) (n := 1) (IB := I)
    (p := TotalSpace.mk' E (γ t) (S t))).mdifferentiableAt one_ne_zero).comp t (f := fun r => TotalSpace.mk' E (γ r) (S r)) hS.1

omit [T2Space M] in
lemma ParallelAt.add_smul (hS : ParallelAt g γ S t) (hP : ParallelAt g γ P t) (c : ℝ) :
    ParallelAt g γ (S + c • P) t := by
  let e := trivializationAt E (TangentSpace I) (γ t)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hc : MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun r => TotalSpace.mk' E (γ r) ((c • P) r)) t :=
    (mdifferentiableAt_const (c := c)).smul_totalSpace hP.1
  have h₁ := mdifferentiableAt_sectionCoord γ S hS.1 he
  have h₂ := mdifferentiableAt_sectionCoord γ (c • P) hc he
  constructor
  · apply (mdifferentiableAt_sectionCoord_iff γ (S + c • P) hS.base he).mp
    rw [map_add, Pi.add_apply]
    exact h₁.add h₂
  · rw [alongMap_add _ _ _ _ h₁ h₂, alongMap_const_smul, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, hS.2, hP.2, smul_zero, zero_add]

omit [FiniteDimensional ℝ E] in
/-- If two lifts agree at `t`, their derivatives have the same base component.
Subtracting the parallel lift leaves the derivative on the fiber. -/
private lemma derivative_compare {F : ℝ × E → ℝ} {s p : ℝ → E}
    (hF : DifferentiableAt ℝ F (t,s t)) (hs : DifferentiableAt ℝ s t)
    (hp : DifferentiableAt ℝ p t) (he : p t = s t)
    (hz : HasDerivAt (fun r => F (r,p r)) 0 t) :
    HasDerivAt (fun r => F (r,s r))
      (fderiv ℝ (fun z => F (t,z)) (s t) (deriv s t - deriv p t)) t := by
  let L := fderiv ℝ F (t,s t)
  have hL : HasFDerivAt F L (t,s t) := hF.hasFDerivAt
  have hP : HasFDerivAt F L (t,p t) := by rwa [he]
  have h₁ : HasDerivAt (fun r => F (r,s r)) (L (1,deriv s t)) t :=
    hL.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hs.hasDerivAt)
  have h₂ : L (1,deriv p t) = 0 :=
    (hP.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hp.hasDerivAt)).unique hz
  have h₃ : HasFDerivAt (fun z => F (t,z))
      (L.comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) (s t) :=
    hL.comp (s t) ((hasFDerivAt_const t (s t)).prodMk (hasFDerivAt_id _))
  have hd : (0,deriv s t - deriv p t) = ((1 : ℝ),deriv s t) - (1,deriv p t) := by
    ext <;> simp
  rw [h₃.fderiv]
  change HasDerivAt _ (L (0,deriv s t - deriv p t)) _
  rw [hd, map_sub, h₂, sub_zero]
  exact h₁

omit [T2Space M] in
lemma coord_difference (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hP : ParallelAt g γ P t) (he : P t = S t) :
    (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt ℝ (γ t)
      (g.leviCivitaConnection.alongMap 𝓘(ℝ) γ S t 1) =
      deriv (sectionCoord ℝ (F := E) γ S (γ t)) t -
        deriv (sectionCoord ℝ (F := E) γ P (γ t)) t := by
  let e := trivializationAt E (TangentSpace I) (γ t)
  have he' : γ t ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  rw [← sub_zero (g.leviCivitaConnection.alongMap 𝓘(ℝ) γ S t 1), ← hP.2,
    alongMap_apply, alongMap_apply, he, add_sub_add_right_eq_sub]
  erw [mvfderiv_apply_one_eq_deriv _ t, mvfderiv_apply_one_eq_deriv _ t]
  rw [← map_sub, Trivialization.continuousLinearMapAt_symmL _ he']

/-- The differential of a parallel invariant function is vertical. -/
theorem Invariant.differential (hi : Invariant g ψ)
    (hS : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun r => TotalSpace.mk' E (γ r) (S r)) t)
    (hψ : ContMDiffAt I.tangent 𝓘(ℝ) ∞ ψ ⟨γ t,S t⟩) :
    HasDerivAt (fun r => ψ ⟨γ r,S r⟩)
      (g (γ t) (g.leviCivitaConnection.alongMap 𝓘(ℝ) γ S t 1) (verticalG g ψ ⟨γ t,S t⟩)) t := by
  have hγ := base_smooth hS
  obtain ⟨P,he,hP⟩ := exists_parallel g hγ (S t)
  change ∀ᶠ r in 𝓝 t, ParallelAt g γ P r at hP
  obtain ⟨a,b,ht,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hP
  have hPt : ParallelAt g γ P t := hab ht
  let e := trivializationAt E (TangentSpace I) (γ t)
  have ht' : γ t ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  let s := sectionCoord ℝ (F := E) γ S (γ t)
  let p := sectionCoord ℝ (F := E) γ P (γ t)
  have hs : DifferentiableAt ℝ s t := mdifferentiableAt_iff_differentiableAt.mp
    (mdifferentiableAt_sectionCoord γ S (hS.mdifferentiableAt (by simp)) ht')
  have hp : DifferentiableAt ℝ p t := mdifferentiableAt_iff_differentiableAt.mp
    (mdifferentiableAt_sectionCoord γ P hPt.1 ht')
  have hep : p t = s t := by simp only [p, s, sectionCoord_apply, he]
  let F : ℝ × E → ℝ := fun q => scalarChart ψ (γ t) (γ q.1) q.2
  have hF : DifferentiableAt ℝ F (t,s t) := by
    have h₁ : MDifferentiableAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ) Prod.fst (t,s t) :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
    have h₂ : MDifferentiableAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) Prod.snd (t,s t) :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
    have hc := ((hγ.mdifferentiableAt (by simp)).comp (t,s t) h₁).prodMk h₂
    have hl := scalarChart_mdiff (hψ.mdifferentiableAt (by simp))
    have hx := hl.comp (t,s t) hc
    exact mdifferentiableAt_iff_differentiableAt.mp hx
  have hu : ∀ᶠ r in 𝓝 t, γ r ∈ e.baseSet :=
    hγ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds ht')
  have hz : HasDerivAt (fun r => F (r,p r)) 0 t := by
    refine (hasDerivAt_const t (ψ ⟨γ t,P t⟩)).congr_of_eventuallyEq ?_
    filter_upwards [hu, isOpen_Ioo.mem_nhds ht] with r hr hrr
    exact (scalarChart_at ψ (γ t) hr (P r)).trans
      (hi γ P _ isOpen_Ioo isPreconnected_Ioo (fun _ hx => hab hx) r hrr t ht)
  have hd := derivative_compare hF hs hp hep hz
  have hval : g (γ t) (g.leviCivitaConnection.alongMap 𝓘(ℝ) γ S t 1)
      (verticalG g ψ ⟨γ t,S t⟩) =
      fderiv ℝ (fun z => F (t,z)) (s t) (deriv s t - deriv p t) := by
    refine (pair_verticalG g ψ ⟨γ t,S t⟩ _).trans ?_
    exact congrArg (fderiv ℝ (fun z => F (t,z)) (s t)) (coord_difference g hPt he)
  rw [hval]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hu] with r hr
  exact (scalarChart_at ψ (γ t) hr (S r)).symm

omit [T2Space M] in
/-- Vary the initial vector of a parallel field by another parallel field.
The same parameter interval works for every value of the variation. -/
lemma Invariant.vertical_eq (hi : Invariant g ψ) {U : Set ℝ}
    (ho : IsOpen U) (hc : IsPreconnected U)
    (hS : ∀ r ∈ U, ParallelAt g γ S r) (hP : ∀ r ∈ U, ParallelAt g γ P r)
    {r : ℝ} (hr : r ∈ U) (ht : t ∈ U)
    (hψr : MDifferentiableAt I.tangent 𝓘(ℝ) ψ ⟨γ r,S r⟩)
    (hψt : MDifferentiableAt I.tangent 𝓘(ℝ) ψ ⟨γ t,S t⟩) :
    g (γ r) (P r) (verticalG g ψ ⟨γ r,S r⟩) = g (γ t) (P t) (verticalG g ψ ⟨γ t,S t⟩) := by
  have he : (fun c : ℝ => ψ ⟨γ r,S r + c • P r⟩) = (fun c : ℝ => ψ ⟨γ t,S t + c • P t⟩) := by
    funext c
    exact hi γ (S + c • P) U ho hc
      (fun z hz => (hS z hz).add_smul (hP z hz) c) r hr t ht
  have hd := vertical_line hψr (P r)
  rw [he] at hd
  exact (pair_verticalG g ψ ⟨γ r,S r⟩ (P r)).trans
    ((hd.unique (vertical_line hψt (P t))).trans (pair_verticalG g ψ ⟨γ t,S t⟩ (P t)).symm)

/-- Invariance under parallel transport of vectors implies the same
invariance for the vertical gradient, also for an indefinite metric. -/
theorem Invariant.grad_parallel (hi : Invariant g ψ)
    (hS : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun r => TotalSpace.mk' E (γ r) (S r)) t)
    (hψ : ContMDiffAt I.tangent 𝓘(ℝ) ∞ ψ ⟨γ t,S t⟩)
    (hp : ∀ᶠ r in 𝓝 t, g.leviCivitaConnection.alongMap 𝓘(ℝ) γ S r 1 = 0) :
    g.leviCivitaConnection.alongMap 𝓘(ℝ) γ (fun r => verticalG g ψ ⟨γ r,S r⟩) t 1 = 0 := by
  let Z := fun r => verticalG g ψ ⟨γ r,S r⟩
  have hγ := base_smooth hS
  have hZ : MDifferentiableAt 𝓘(ℝ) I.tangent (fun r => TotalSpace.mk' E (γ r) (Z r)) t :=
    ((verticalG_smooth g hψ).comp t hS).mdifferentiableAt (by simp)
  apply (g.nondegenerate (γ t)).2
  intro v
  obtain ⟨P,hv,hP⟩ := exists_parallel g hγ v
  change ∀ᶠ r in 𝓝 t, ParallelAt g γ P r at hP
  have hs : ∀ᶠ r in 𝓝 t, ParallelAt g γ S r := by
    filter_upwards [hp, (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hS.of_le (by simp))] with r hr hrr
    exact ⟨hrr.mdifferentiableAt one_ne_zero, hr⟩
  obtain ⟨a,b,ht,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.and hP)
  have he : (fun r => g (γ r) (P r) (Z r)) =ᶠ[𝓝 t] (fun _ => g (γ t) (P t) (Z t)) := by
    have hu := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hψ.of_le (by simp))
    filter_upwards [isOpen_Ioo.mem_nhds ht, hS.continuousAt.eventually hu] with r hr hur
    exact hi.vertical_eq isOpen_Ioo isPreconnected_Ioo
      (fun _ hz => (hab hz).1) (fun _ hz => (hab hz).2) hr ht
      (hur.mdifferentiableAt one_ne_zero) (hψ.mdifferentiableAt (by simp))
  have hd := nondeg_mvfderiv_alongMap g (hγ.mdifferentiableAt (by simp))
    (V := P) (W := Z) hP.self_of_nhds.1 hZ 1
  erw [mvfderiv_apply_one_eq_deriv _ t] at hd
  rw [he.deriv_eq, deriv_const', hP.self_of_nhds.2, map_zero, FunLike.coe_zero,
    Pi.zero_apply, zero_add, hv] at hd
  exact hd.symm

end Transport
end HarnackFlows
