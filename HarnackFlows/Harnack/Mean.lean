import HarnackFlows.Harnack.Relabel

/-!
# Theorem 1.6 for a given mean curvature flow

The spatial differential of the change of labels conjugates the Weingarten
operators. Their traces agree, so the reparametrized motion again has speed H.
Equation (1.3) then gives the gradient term in the original parametrization.
-/

open Bundle CovariantDerivative Filter Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.SpacelikeFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (x : SpacelikeFamily I M gN)

/-- The shape operator as a linear endomorphism of the tangent space. -/
def shapeEnd (q : M × ℝ) : Module.End ℝ (TangentSpace I q.1) :=
  (x.tanProj q).toLinearMap.comp
    ((gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x.x x.ν q).toLinearMap.comp
      (LinearMap.inl ℝ (TangentSpace I q.1) ℝ))

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
@[simp]
theorem shapeEnd_apply (q : M × ℝ) (v : TangentSpace I q.1) :
    x.shapeEnd q v = x.shape q v :=
  rfl

/-- The mean curvature H is the sum of the principal curvatures. -/
def meanCurvature (y : M) (t : ℝ) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I y) (x.shapeEnd (y,t))

variable [CompactSpace M] {n : ℕ} {R : ℝ}

omit [T2Space N] in
/-- Mean curvature is unchanged by the time-dependent spatial relabelling. -/
theorem meanCurvature_back (s : ℝ) (hx : x.Standard) (y : M) (t : ℝ) :
    (x.asNormal s hx).meanCurvature y t = x.meanCurvature (x.backLabels s t y) t := by
  let L := x.asNormal s hx
  let W : Module.End ℝ (TangentSpace I y) :=
    { toFun := L.W (y,t), map_add' := L.W_add (y,t), map_smul' := L.W_smul (y,t) }
  let e := x.dBackLabels s y t
  have hw : e.toLinearEquiv.conj W = x.shapeEnd (x.backLabels s t y,t) := by
    ext v
    change e (L.W (y,t) (e.symm v)) = x.shape (x.backGraph s (y,t)) v
    exact (x.shape_back s hx (y,t) (e.symm v)).trans
      (congrArg (x.shape (x.backGraph s (y,t))) (e.apply_symm_apply v))
  exact (LinearMap.trace_conj' W e.toLinearEquiv).symm.trans
    (congrArg (LinearMap.trace ℝ _) hw)

/-- Theorem 1.6 in the original labels of the standard motion (1.2).
Here V is the gradient of H for the second fundamental form. -/
theorem theorem_1_6 (hx : x.Standard) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : x.σ = 1)
    (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = x.meanCurvature y t) :
    ∀ y, ∀ t ∈ Ioo 0 x.T,
      0 ≤ deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) -
        R / (n + 1 : ℝ) * x.f y t + 1 / (2 * t) * x.f y t := by
  let L := x.asNormal 0 hx
  have hL : ∀ z, ∀ t ∈ Ioo 0 L.T, L.f z t = 1 * L.meanCurvature z t := by
    intro z t ht
    rw [one_mul, x.meanCurvature_back]
    exact hf _ _ ht
  intro y t ht
  obtain ⟨z, rfl⟩ := (x.backLabels 0 t).surjective y
  have h := (L.ofMeanCurvature hn hd one_pos hL).theorem_1_6_mcf_einstein
    he hσ rfl rfl rfl rfl z t ht
  change 0 ≤ deriv (L.f z) t - R / (n + 1 : ℝ) * L.f z t + 1 / (2 * t) * L.f z t at h
  rw [x.speed_back 0 hx z ht] at h
  exact h

/-- The same inequality with H written as the trace of the shape operator
in every term, including the time derivative. -/
theorem theorem_1_6_trace (hx : x.Standard) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : x.σ = 1)
    (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = x.meanCurvature y t) :
    ∀ y, ∀ t ∈ Ioo 0 x.T,
      0 ≤ deriv (x.meanCurvature y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) -
        R / (n + 1 : ℝ) * x.meanCurvature y t + 1 / (2 * t) * x.meanCurvature y t := by
  intro y t ht
  have heq : x.f y =ᶠ[𝓝 t] x.meanCurvature y :=
    (isOpen_Ioo.eventually_mem ht).mono (hf y)
  rw [← heq.deriv_eq, ← hf y t ht]
  exact x.theorem_1_6 hx hn hd he hσ hf y t ht

/-- For speed cH with constant c > 0, the Einstein term acquires the factor c
as in (5.7). -/
theorem theorem_5_4_constant (hx : x.Standard) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : x.σ = 1)
    {c : ℝ} (hc : 0 < c)
    (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = c * x.meanCurvature y t) :
    ∀ y, ∀ t ∈ Ioo 0 x.T,
      0 ≤ deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) -
        c * R / (n + 1 : ℝ) * x.f y t + 1 / (2 * t) * x.f y t := by
  let L := x.asNormal 0 hx
  have hL : ∀ z, ∀ t ∈ Ioo 0 L.T, L.f z t = c * L.meanCurvature z t := by
    intro z t ht
    rw [x.meanCurvature_back]
    exact hf _ _ ht
  let F := L.ofMeanCurvature hn hd hc hL
  intro y t ht
  obtain ⟨z, rfl⟩ := (x.backLabels 0 t).surjective y
  have h := F.theorem_5_4_mcf_einstein (c₀ := c) he isCompact_univ
    (fun q _ _ => ⟨q, mem_univ q, rfl⟩) hσ rfl rfl rfl rfl z t ht
  have hfpos : 0 < L.f z t := F.f_pos_of_p_pos (y := z) ht one_pos
  have heq : deriv (L.f z) t = L.u z t * L.f z t := by
    unfold NormalStaticFlow.u
    rw [div_mul_cancel₀ _ hfpos.ne']
  have hb : 0 ≤ deriv (L.f z) t - c * R / (n + 1 : ℝ) * L.f z t +
      1 / (2 * t) * L.f z t := by
    refine le_trans (div_nonneg (mul_nonneg h hfpos.le) ht.1.le) (le_of_eq ?_)
    change (t * (L.u z t - c * R / (n + 1 : ℝ)) + 1 / 2) * L.f z t / t = _
    rw [heq]
    field_simp [ht.1.ne']
  rw [x.speed_back 0 hx z ht] at hb
  exact hb

end HarnackFlows.SpacelikeFamily
