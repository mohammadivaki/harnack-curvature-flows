import HarnackFlows.Geometry.PolarConstruction

/-!
# Theorems 1.9, 5.6 and 5.9 from the original hypersurface

For a compact parameter manifold, it suffices to construct the polar as
a spacelike immersion. The maximum principle is applied on the parameter
manifold. No global embedding or achronality theorem is required here.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

namespace QuadricMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : QuadricMotion I M b)

  {n : ℕ} {F : OperatorCurvatureFn n (posCone n)} {p : ℝ}

/-- The signed speed in the paper is the negative of this expansion rate. -/
def HasSpeed (F : OperatorCurvatureFn n (posCone n)) (p : ℝ) : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 D.T →
    ∀ (e : Module.Basis (Fin n) ℝ (TangentSpace I q.1)) (κ : Fin n → ℝ), κ ∈ posCone n →
      (∀ i, D.dZ q (e i) = κ i • D.dX q (e i)) → D.f q.1 q.2 = F.Φ κ ^ p

def Horoconvex : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 D.T → ∀ v : TangentSpace I q.1, v ≠ 0 →
    ∀ k : ℝ, D.dZ q v = k • D.dX q v → 1 ≤ k

section
variable
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  [IN.Boundaryless] {g : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (Q : Quadric b D.τ g) (hd : Module.finrank ℝ EN = Module.finrank ℝ E + 1)

omit [BoundarylessManifold I M]

theorem pair_evolves (he : D.Evolves) : (D.pair Q hd).Evolves := by
  intro q hq
  change mvfderiv (I.prod 𝓘(ℝ)) D.X q (dtField I q) =
    (D.τ * D.f q.1 q.2) • Q.ι (D.point Q q)
  rw [D.point_eq Q hq]
  exact he q hq

theorem pair_dZ {q : M × ℝ} (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    (D.pair Q hd).dZ q v = D.dZ q v := by
  have he : Q.ι ∘ D.point Q =ᶠ[𝓝 q] D.Z := (D.near hq).mono fun _ hr => D.point_eq Q hr
  exact DFunLike.congr_fun (he.mvfderiv_eq (I := I.prod 𝓘(ℝ))) (v,(0 : ℝ))

theorem pair_speed (h : D.HasSpeed F p) : (D.pair Q hd).HasSpeed F p := by
  intro q hq e κ hk he
  refine h q hq e κ hk (fun i => ?_)
  rw [← D.pair_dZ Q hd hq]
  exact he i

theorem pair_horo (h : D.Horoconvex) : (D.pair Q hd).Horoconvex := by
  intro q hq v hv k hk
  rw [D.pair_dZ Q hd hq] at hk
  exact h q hq v hv k hk

end

/-- Both forms of the estimate are stated in the original labels.
The polar target, including its metric and curvature, is constructed here. -/
theorem expanding_estimates [CompactSpace M] (he : D.Evolves) (hsp : D.HasSpeed F p)
    (hF : InverseConvexSpeed F) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hτ : D.τ = 1) (hs : D.σ = 1 ∨ (D.σ = -1 ∧ D.Horoconvex))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    (0 ≤ deriv (D.f y) t + (p / ((p - 1) * t)) * D.f y t) ∧
      deriv (fun s => -D.f y s * s ^ (p / (p - 1))) t ≤ 0 := by
  obtain ⟨cs, hm, g, ⟨Q⟩⟩ := b.exists_quadric D.hτ (n := n+1) (by rw [D.dim, hn])
  have hd : Module.finrank ℝ (Fin (n+1) → ℝ) = Module.finrank ℝ E + 1 := by simp [hn]
  have hc : HasConstSectCurv g 1 := hτ ▸ Q.curvature
  have hev := D.pair_evolves Q hd he
  have hspeed := D.pair_speed Q hd hsp
  refine ⟨(D.pair Q hd).theorem_1_9 hev hspeed hF hn hp₁ hp hc
    (hs.imp id (fun h => ⟨h.1, D.pair_horo Q hd h.2⟩)) y t ht, ?_⟩
  rcases hs with hs | ⟨hs, hh⟩
  · exact (D.pair Q hd).theorem_5_6 hev hspeed hF hn hp₁ hp hc hs y t ht
  · exact (D.pair Q hd).theorem_5_9 hev hspeed hF hn hp₁ hp hc hs (D.pair_horo Q hd hh) y t ht

/-- Theorem 1.9 on a unit sphere or in hyperbolic space. -/
theorem theorem_1_9 [CompactSpace M] (he : D.Evolves) (hsp : D.HasSpeed F p)
    (hF : InverseConvexSpeed F) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hτ : D.τ = 1) (hs : D.σ = 1 ∨ (D.σ = -1 ∧ D.Horoconvex))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ deriv (D.f y) t + (p / ((p - 1) * t)) * D.f y t :=
  (D.expanding_estimates he hsp hF hn hp₁ hp hτ hs y t ht).1

/-- Theorem 5.6. -/
theorem theorem_5_6 [CompactSpace M] (he : D.Evolves) (hsp : D.HasSpeed F p)
    (hF : InverseConvexSpeed F) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hτ : D.τ = 1) (hs : D.σ = 1)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    deriv (fun s => -D.f y s * s ^ (p / (p - 1))) t ≤ 0 :=
  (D.expanding_estimates he hsp hF hn hp₁ hp hτ (Or.inl hs) y t ht).2

/-- Theorem 5.9. -/
theorem theorem_5_9 [CompactSpace M] (he : D.Evolves) (hsp : D.HasSpeed F p)
    (hF : InverseConvexSpeed F) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hτ : D.τ = 1) (hs : D.σ = -1) (hh : D.Horoconvex)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    deriv (fun s => -D.f y s * s ^ (p / (p - 1))) t ≤ 0 :=
  (D.expanding_estimates he hsp hF hn hp₁ hp hτ (Or.inr ⟨hs, hh⟩) y t ht).2

end QuadricMotion
end HarnackFlows

