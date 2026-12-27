import HarnackFlows.Geometry.Myers
import HarnackFlows.Geometry.QuadricSurface
import HarnackFlows.Harnack.PrincipalSpeed

/-!
# Theorem 5.6 on a complete spherical hypersurface

Apply Bonnet–Myers to the metric of the original motion. The polar
immersion then has a compact parameter manifold, as required for the
maximum principle in the dual flow argument.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.QuadricMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : QuadricMotion I M b)

/-- The first fundamental form of the position map, before duality. -/
def originalMetric (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) where
  inner := D.swap.inducedMetric t ht
  symm := (D.swap.inducedMetric t ht).apply_comm
  pos y := D.spacelike (y,t) ht
  isVonNBounded y :=
    ContinuousLinearMap.isVonNBounded_setOf_lt_one_of_pos (E := E)
      ((D.swap.inducedMetric t ht) y) (D.spacelike (y,t) ht)
  contMDiff := (D.swap.inducedMetric t ht).contMDiff

omit [T2Space M] in
theorem originalMetric_apply (t : ℝ) (ht : t ∈ Ioo 0 D.T) (y : M)
    (u v : TangentSpace I y) :
    (D.originalMetric t ht).inner y u v = b.B (D.dX (y,t) u) (D.dX (y,t) v) := rfl

/-- Completeness refers to the intrinsic distance of the original motion. -/
def CompleteAt (t : ℝ) (ht : t ∈ Ioo 0 D.T) : Prop :=
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : EMetricSpace (WithMetric (D.originalMetric t ht)) := .ofRiemannianMetric I _
  CompleteSpace (WithMetric (D.originalMetric t ht))

def Complete : Prop := ∀ t, ∀ ht : t ∈ Ioo 0 D.T, D.CompleteAt t ht

section

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  [IN.Boundaryless] {g : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (Q : Quadric b D.σ g) (hd : Module.finrank ℝ EN = Module.finrank ℝ E + 1)

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma metric_ext {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (h : ∀ y (v w : TangentSpace I y), g₁.inner y v w = g₂.inner y v w) : g₁ = g₂ := by
  have he : g₁.inner = g₂.inner := funext fun y => ContinuousLinearMap.ext fun v =>
    ContinuousLinearMap.ext (h y v)
  cases g₁
  cases g₂
  congr

omit [T2Space M] in
theorem surface_riemannian (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    (D.surface Q hd).riemannian t ht = D.originalMetric t ht := by
  apply metric_ext
  exact fun y v w => D.surface_first Q hd (q := (y,t)) ht v w

theorem surface_completeAt {t : ℝ} {ht : t ∈ Ioo 0 D.T} :
    (D.surface Q hd).CompleteAt t ht ↔ D.CompleteAt t ht := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let P (m : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) : Prop :=
    let _ : EMetricSpace (WithMetric m) := .ofRiemannianMetric I _
    CompleteSpace (WithMetric m)
  exact iff_of_eq (congrArg P (D.surface_riemannian Q hd t ht))

end

variable [I.Boundaryless] [PreconnectedSpace M]

theorem compactSpace_of_completeAt (hd : 2 ≤ Module.finrank ℝ E)
    (hτ : D.τ = 1) (hs : D.σ = 1)
    {t : ℝ} (ht : t ∈ Ioo 0 D.T) (hc : D.CompleteAt t ht) : CompactSpace M := by
  obtain ⟨cs, hm, g, ⟨Q⟩⟩ := b.exists_quadric D.hσ (n := Module.finrank ℝ E + 1) D.dim
  have hn : Module.finrank ℝ (Fin (Module.finrank ℝ E + 1) → ℝ) = Module.finrank ℝ E + 1 := by simp
  have hcurv : HasConstSectCurv g 1 := hs ▸ Q.curvature
  exact (D.surface Q hn).compactSpace_of_completeAt hd hcurv hτ ht
    ((D.surface_completeAt Q hn).mpr hc)

theorem compactSpace_of_complete (hd : 2 ≤ Module.finrank ℝ E)
    (hτ : D.τ = 1) (hs : D.σ = 1) (hc : D.Complete) : CompactSpace M := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr D.hT
  exact D.compactSpace_of_completeAt hd hτ hs ht (hc t ht)

variable {n : ℕ} {F : PrincipalSpeed n} {p : ℝ}

/-- The spherical case of Theorem 1.9 for a complete connected solution. -/
theorem theorem_1_9_sphere_complete (he : D.Evolves) (hsp : D.HasPrincipalSpeed F p)
    (hF : ConvexOn ℝ (posCone n) F.dual) (hn : Module.finrank ℝ E = n) (hd : 2 ≤ n)
    (hp₁ : -1 ≤ p) (hp : p < 0) (hτ : D.τ = 1) (hs : D.σ = 1) (hc : D.Complete)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ deriv (D.f y) t + (p / ((p - 1) * t)) * D.f y t := by
  let _ := D.compactSpace_of_complete (hn.symm ▸ hd) hτ hs hc
  exact D.theorem_1_9_principal he hsp hF hn hp₁ hp hτ (Or.inl hs) y t ht

/-- Theorem 5.6 for a complete connected solution of (4.3) on the sphere. -/
theorem theorem_5_6_complete (he : D.Evolves) (hsp : D.HasPrincipalSpeed F p)
    (hF : ConvexOn ℝ (posCone n) F.dual) (hn : Module.finrank ℝ E = n) (hd : 2 ≤ n)
    (hp₁ : -1 ≤ p) (hp : p < 0) (hτ : D.τ = 1) (hs : D.σ = 1) (hc : D.Complete)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    deriv (fun s => -D.f y s * s ^ (p / (p - 1))) t ≤ 0 := by
  let _ := D.compactSpace_of_complete (hn.symm ▸ hd) hτ hs hc
  exact D.theorem_5_6_principal he hsp hF hn hp₁ hp hτ hs y t ht

end HarnackFlows.QuadricMotion
