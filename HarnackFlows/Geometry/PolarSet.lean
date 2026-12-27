import HarnackFlows.Geometry.GaussMap

/-!
# The polar set in §4

On each time slice the strict supporting inequality characterizes the
contact point. A maximum of the height function determines the normal by
the first derivative test. This proves the description by a supremum on
pages 27–28 for both ambient bilinear forms.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.PolarPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {P : SpacelikeFamily I M gN} (D : PolarPair P A) {t : ℝ}

/-- The tangent hyperplane at X(z) meets the hypersurface only at X(z). -/
def StrictSupport (t : ℝ) : Prop :=
  ∀ y z : M, y ≠ z → D.B (D.X (y,t)) (D.Z (z,t)) < 0

/-- The tangent space to the ambient quadric is the orthogonal complement of Z. -/
def FullTangent (t : ℝ) : Prop :=
  ∀ z : M, ∀ u : A, D.B u (D.Z (z,t)) = 0 →
    ∃ ξ : TangentSpace IN (P.x (z,t)), D.J (z,t) ξ = u

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem closed_embedding [CompactSpace M] (ht : t ∈ Ioo 0 P.T)
    (hs : D.StrictSupport t) : IsClosedEmbedding (fun z : M => D.Z (z,t)) := by
  refine (D.hZ.continuous.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding ?_
  intro y z he
  change D.Z (y,t) = D.Z (z,t) at he
  by_contra hn
  have hh := hs y z hn
  rw [← he, (D.position_eq (q := (y,t)) ht).2] at hh
  exact lt_irrefl _ hh

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Every vector orthogonal to X and Z is tangent to the polar. -/
theorem tangent_range (ht : t ∈ Ioo 0 P.T) (hJ : D.FullTangent t)
    (z : M) (u : A) (hx : D.B (D.X (z,t)) u = 0) (hz : D.B u (D.Z (z,t)) = 0) :
    ∃ v : TangentSpace I z, D.dZ (z,t) v = u := by
  obtain ⟨ξ, rfl⟩ := hJ z u hz
  rw [← D.normal (z,t) ht, D.isometry (z,t) ht, gN.apply_comm] at hx
  have he := P.htanProj_decomp (z,t) ht ξ
  rw [hx, mul_zero, zero_smul, add_zero] at he
  refine ⟨P.tanProj (z,t) ξ, ?_⟩
  rw [D.dZ_eq ht]
  exact congrArg (D.J (z,t)) he.symm

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem normal_line (ht : t ∈ Ioo 0 P.T) (hJ : D.FullTangent t) (z : M)
    (u : A) (hx : D.B (D.X (z,t)) u = 0)
    (hd : ∀ v : TangentSpace I z, D.B (D.dX (z,t) v) u = 0) :
    ∃ c : ℝ, u = c • D.Z (z,t) := by
  let c := D.τ * D.B u (D.Z (z,t))
  have hz : D.B (u - c • D.Z (z,t)) (D.Z (z,t)) = 0 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, D.unit (z,t) ht]
    dsimp [c]
    linear_combination -D.B u (D.Z (z,t)) * D.hτ
  have hxu : D.B (D.X (z,t)) (u - c • D.Z (z,t)) = 0 := by
    rw [map_sub, map_smul, hx, (D.position_eq (q := (z,t)) ht).2, smul_zero, sub_zero]
  obtain ⟨v, hv⟩ := D.tangent_range ht hJ z _ hxu hz
  have h0 : v = 0 := by
    by_contra hne
    have hh : 0 < P.h (z,t) v v := P.hh_pos (z,t) ht v hne
    rw [← D.fundamental_form ht, hv, map_sub, map_smul, hd, (D.tangent_orthogonal ht v).2.1,
      smul_zero, sub_zero] at hh
    exact lt_irrefl _ hh
  refine ⟨c, sub_eq_zero.mp ?_⟩
  rw [← hv, h0, dZ]
  exact map_zero (mvfderiv (I.prod 𝓘(ℝ)) D.Z (z,t))

variable [FiniteDimensional ℝ A]

omit [T2Space M] [T2Space N] [FiniteDimensional ℝ E] in
private theorem contact (u : A) (z : M)
    (hm : IsMaxOn (fun y : M => D.B (D.X (y,t)) u) univ z) (v : TangentSpace I z) :
    D.B (D.dX (z,t) v) u = 0 := by
  let L : A →L[ℝ] ℝ := (D.B.flip u).toContinuousLinearMap
  let i : M → M × ℝ := fun y => (y,t)
  have hi : HasMFDerivAt I (I.prod 𝓘(ℝ)) i z
      ((ContinuousLinearMap.id ℝ (TangentSpace I z)).prod
       (0 : TangentSpace I z →L[ℝ] TangentSpace 𝓘(ℝ) t)) :=
    (hasMFDerivAt_id (I := I) z).prodMk (hasMFDerivAt_const t z)
  have hx := D.hX.mdifferentiable (by simp) (i z)
  have hf : MDifferentiableAt I 𝓘(ℝ,A) (D.X ∘ i) z := hx.comp z hi.mdifferentiableAt
  have h := L.mvfderiv_comp_apply hf v
  have hu : MDifferentiableAt I 𝓘(ℝ) (L ∘ D.X ∘ i) z :=
    (mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt).comp z hf
  rw [mvfderiv_eq_zero_of_isLocalMax I hu (hm.isLocalMax univ_mem),
    mvfderiv_comp z hx hi.mdifferentiableAt, hi.mfderiv] at h
  exact h.symm

omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N] in
/-- The polar in the sphere (Theorem 4.1) or in de Sitter space (Theorem 4.2). -/
theorem polar_set [CompactSpace M] [Nontrivial M] (ht : t ∈ Ioo 0 P.T)
    (hs : D.StrictSupport t) (hJ : D.FullTangent t) :
    range (fun y : M => D.Z (y,t)) =
      {u : A | D.B u u = D.τ ∧ (⨆ y : M, D.B (D.X (y,t)) u) = 0} := by
  ext u
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨D.unit (z,t) ht, IsGreatest.csSup_eq ⟨⟨z, (D.position_eq (q := (z,t)) ht).2⟩, ?_⟩⟩
    rintro a ⟨y, rfl⟩
    by_cases h : y = z
    · subst y
      exact (D.position_eq (q := (z,t)) ht).2.le
    · exact (hs y z h).le
  · rintro ⟨hu, he⟩
    let L : A →L[ℝ] ℝ := (D.B.flip u).toContinuousLinearMap
    let f := fun y : M => D.B (D.X (y,t)) u
    have hc : Continuous f := L.continuous.comp (D.hX.continuous.comp
      (continuous_id.prodMk continuous_const))
    obtain ⟨z, _, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
    have hg : IsGreatest (range f) (f z) := by
      refine ⟨mem_range_self _, ?_⟩
      rintro a ⟨y, rfl⟩
      exact hm (mem_univ y)
    have hzero : f z = 0 := hg.csSup_eq.symm.trans he
    have hle (y : M) : D.B (D.X (y,t)) u ≤ 0 := (hm (mem_univ y)).trans hzero.le
    obtain ⟨c, hcu⟩ := D.normal_line ht hJ z u hzero (D.contact u z hm)
    have hc2 : c^2 = 1 := by
      rw [hcu, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, D.unit (z,t) ht] at hu
      apply mul_right_cancel₀ (show D.τ ≠ 0 from fun e => by
        have h := D.hτ
        rw [e] at h
        norm_num at h)
      rw [one_mul, sq, mul_assoc]
      exact hu
    rcases sq_eq_one_iff.mp hc2 with rfl | rfl
    · exact ⟨z, (hcu.trans (one_smul ℝ _)).symm⟩
    · obtain ⟨y, hn⟩ := exists_ne z
      have hh := hle y
      rw [hcu, neg_one_smul, map_neg] at hh
      exact False.elim (not_le_of_gt (neg_pos.mpr (hs y z hn)) hh)

end HarnackFlows.PolarPair
