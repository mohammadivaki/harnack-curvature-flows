import HarnackFlows.Geometry.NullLorentz
import TauCeti.Geometry.Manifold.Riemannian.Covering.Universal

/-!
# Reduction to a simply connected parameter manifold

The covering projection preserves the first fundamental form and
intertwines the shape operators. The induced Riemannian covering lifts
completeness. Surjectivity preserves noncompactness in the upward direction
and gives the identity of the shape operator on the original manifold.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

universe u

namespace HarnackFlows.Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (D : Hypersurface I M gN) {t : ℝ}

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [IsManifold I ∞ Y]
  {p : Y → M} (hp : IsLocalDiffeomorph I I ∞ p) {q : Y × ℝ}

local notation "P" => Prod.map p (id : ℝ → ℝ)
local notation "J" => I.prod 𝓘(ℝ)

section
omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [T2Space Y] [IsManifold I ∞ Y]
include hp

private theorem cover_spatial (q : Y × ℝ) (v : TangentSpace I q.1) :
    mfderiv J J P q (v,(0:ℝ)) = (mfderiv I I p q.1 v,(0:ℝ)) := by
  rw [mfderiv_prodMap (hp.contMDiff.mdifferentiable (by simp) q.1) mdifferentiableAt_id,
    mfderiv_id]
  rfl

private theorem cover_dx (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    mfderiv J IN (D.x ∘ P) q (v,(0:ℝ)) = D.dx (P q) (mfderiv I I p q.1 v) := by
  have hm : ContMDiff J J ∞ P := hp.contMDiff.prodMap contMDiff_id
  have hx := (D.hx_sm (P q) hq).mdifferentiableAt (by simp)
  erw [mfderiv_comp_apply q hx (hm.mdifferentiable (by simp) q),cover_spatial hp]
  rfl

private theorem cover_normal (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    gN.leviCivitaConnection.alongMap J (D.x ∘ P)
      (fun z => D.ν (P z)) q (v,(0:ℝ)) = D.Dx D.ν (P q) (mfderiv I I p q.1 v) := by
  have hm : ContMDiff J J ∞ P := hp.contMDiff.prodMap contMDiff_id
  have hx := (D.hx_sm (P q) hq).mdifferentiableAt (by simp)
  have hν := mdifferentiableAt_sectionCoord D.x D.ν
    ((D.hν_sm (P q) hq).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (D.x (P q)))
  erw [gN.leviCivitaConnection.alongMap_comp (f := D.x) (V := D.ν) (g := P)
    (hm.mdifferentiable (by simp) q) hx hν, ContinuousLinearMap.comp_apply, cover_spatial hp]
  rfl

end

/-- Pull a family back by a smooth local diffeomorphism of its parameter
manifold. No choice of a global inverse is involved. -/
def pullAlong : Hypersurface I Y gN where
  codim := D.codim
  T := D.T
  hT := D.hT
  σ := D.σ
  hσ := D.hσ
  x := D.x ∘ P
  hx_sm q hq := (D.hx_sm (P q) hq).comp q ((hp.contMDiff.prodMap contMDiff_id) q)
  ν q := D.ν (P q)
  hν_sm q hq := (D.hν_sm (P q) hq).comp q ((hp.contMDiff.prodMap contMDiff_id) q)
  hν_unit q hq := D.hν_unit (P q) hq
  hν_orth q hq v := by
    rw [D.cover_dx hp hq]
    exact D.hν_orth (P q) hq _
  spacelike q hq v hv := by
    rw [D.cover_dx hp hq]
    exact D.spacelike (P q) hq _ (((hp.isInvertible_mfderiv (by simp) q.1).injective.ne hv).trans_eq
      (map_zero _))
  hh_pos q hq v hv := by
    rw [D.cover_dx hp hq,D.cover_normal hp hq]
    exact D.hh_pos (P q) hq _ (((hp.isInvertible_mfderiv (by simp) q.1).injective.ne hv).trans_eq
      (map_zero _))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ Y] [T2Space M] [T2Space Y] in
theorem pullAlong_first (ht : t ∈ Ioo 0 D.T) (y : Y) (v w : TangentSpace I y) :
    (D.pullAlong hp).first (y,t) v w = D.first (p y,t) (mfderiv I I p y v) (mfderiv I I p y w) := by
  change gN (D.x (P (y,t))) (mfderiv J IN (D.x ∘ P) (y,t) (v,(0 : ℝ)))
    (mfderiv J IN (D.x ∘ P) (y,t) (w,(0 : ℝ))) = _
  rw [D.cover_dx hp (q := (y,t)) ht,D.cover_dx hp (q := (y,t)) ht]
  rfl

omit [T2Space M] [T2Space Y] in
theorem pullAlong_W (ht : t ∈ Ioo 0 D.T) (y : Y) (v : TangentSpace I y) :
    mfderiv I I p y ((D.pullAlong hp).W (y,t) v) =
      D.W (p y,t) (mfderiv I I p y v) := by
  apply (injective_iff_map_eq_zero _ |>.mpr
    (fun z hz => (D.projection_dx (q := (p y,t)) ht z).symm.trans <| by rw [hz,map_zero]) :
      Injective (D.dx (p y,t)))
  have he := (D.pullAlong hp).derivative_eq_W (q := (y,t)) ht v
  change gN.leviCivitaConnection.alongMap J (D.x ∘ P) (fun z => D.ν (P z)) (y,t) (v,(0:ℝ)) =
    mfderiv J IN (D.x ∘ P) (y,t) ((D.pullAlong hp).W (y,t) v,(0:ℝ)) at he
  rw [D.cover_normal hp (q := (y,t)) ht, D.cover_dx hp (q := (y,t)) ht,
    D.derivative_eq_W (q := P (y,t)) ht] at he
  exact he.symm

omit [T2Space M] [T2Space Y] in
theorem pullAlong_curvature_bound (ht : t ∈ Ioo 0 D.T)
    (hκ : ∀ x (v : TangentSpace I x), v ≠ 0 → ∀ k : ℝ, D.W (x,t) v = k • v → k ≤ 1) :
    ∀ x (v : TangentSpace I x), v ≠ 0 →
      ∀ k : ℝ, (D.pullAlong hp).W (x,t) v = k • v → k ≤ 1 := by
  intro y v hv k he
  refine hκ (p y) (mfderiv I I p y v)
    (((hp.isInvertible_mfderiv (by simp) y).injective.ne hv).trans_eq (map_zero _)) k ?_
  rw [← D.pullAlong_W hp ht, he, map_smul]

/-- The distance on the lifted hypersurface is complete because its
induced metric makes the projection a Riemannian covering. -/
theorem pullAlong_completeAt [I.Boundaryless] [PreconnectedSpace Y]
    (hp' : IsCoveringMap p) (ht : t ∈ Ioo 0 D.T) (hc : D.CompleteAt t ht) :
    (D.pullAlong hp).CompleteAt t ht := by
  let g := D.riemannian t ht
  let h := (D.pullAlong hp).riemannian t ht
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace H Y
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : EMetricSpace M := Null.emetric g
  let _ : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let _ : CompleteSpace M := Null.complete g hc
  let _ : RiemannianBundle (TangentSpace I : Y → Type _) := ⟨h.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : Y → Type _) :=
    Bundle.instIsContMDiffRiemannianBundle h
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : Y → Type _) :=
    Bundle.instIsContinuousRiemannianBundle h.toContinuousRiemannianMetric
  let _ : MetricSpace Y := TauCeti.MetricSpace.ofRiemannianMetric I Y
  have hi : IsLocalRiemannianIsometry I I p := by
    refine ⟨hp.contMDiff,hp.isInvertible_mfderiv (by simp),?_⟩
    intro y v w
    rw [g.inner_riemannianBundle,h.inner_riemannianBundle]
    exact (D.pullAlong_first hp ht y v w).symm
  let _ : EMetricSpace (WithMetric h) := .ofRiemannianMetric I _
  let _ : IsRiemannianManifold I (WithMetric h) := ⟨fun _ _ => rfl⟩
  let e : WithMetric h ≃ᵢ Y := WithMetric.riemannianIsometry h
  exact e.completeSpace_iff.mpr (hi.completeSpace_of_isCoveringMap hp')

omit [T2Space M] [T2Space Y] in
theorem W_eq_id_of_pullAlong (hs : Surjective p) (ht : t ∈ Ioo 0 D.T)
    (he : ∀ y, (D.pullAlong hp).W (y,t) = LinearMap.id)
    (x : M) : D.W (x,t) = LinearMap.id := by
  obtain ⟨y,rfl⟩ := hs x
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := (hp.isInvertible_mfderiv (by simp) y).surjective v
  rw [← D.pullAlong_W hp ht,he]
  rfl

end

/-- It suffices to prove the rigidity assertion of Theorem 5.7 for
simply connected parameter manifolds. The ambient space stays fixed. -/
theorem W_eq_id_of_simplyConnected [I.Boundaryless] [PreconnectedSpace M]
    (ht : t ∈ Ioo 0 D.T) (hs : D.σ = -1) (hc : D.CompleteAt t ht)
    (hn : ¬ CompactSpace M)
    (hκ : ∀ x (v : TangentSpace I x), v ≠ 0 → ∀ k : ℝ, D.W (x,t) v = k • v → k ≤ 1)
    (reduce : ∀ {Y : Type u} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y]
      [IsManifold I ∞ Y] [SimplyConnectedSpace Y] (P : Hypersurface I Y gN)
      (ht' : t ∈ Ioo 0 P.T), P.σ = -1 → P.CompleteAt t ht' → ¬ CompactSpace Y →
      (∀ x (v : TangentSpace I x), v ≠ 0 → ∀ k : ℝ, P.W (x,t) v = k • v → k ≤ 1) →
      ∀ y, P.W (y,t) = LinearMap.id)
    (x : M) : D.W (x,t) = LinearMap.id := by
  let _ := I.locallyPathConnectedSpace_of_chartedSpace M
  let _ := I.semilocallySimplyConnectedSpace M
  have hp := UniversalCover.isLocalDiffeomorph_proj (I := I) (n := ∞) x
  have hcov := UniversalCover.isCoveringMap x
  have hon := UniversalCover.proj_surjective_of_preconnectedSpace x
  have hn' : ¬ CompactSpace (UniversalCover x) := fun _ =>
    hn (hon.compactSpace hp.contMDiff.continuous)
  exact D.W_eq_id_of_pullAlong hp hon ht
    (reduce (D.pullAlong hp) ht hs (D.pullAlong_completeAt hp hcov ht hc)
      hn' (D.pullAlong_curvature_bound hp ht hκ)) x

end HarnackFlows.Hypersurface
