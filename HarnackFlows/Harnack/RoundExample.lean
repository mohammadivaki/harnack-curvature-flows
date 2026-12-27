import HarnackFlows.Geometry.RoundMotion
import HarnackFlows.Geometry.QuadricSurface
import HarnackFlows.Geometry.UnitEinstein
import HarnackFlows.Harnack.OpenStaticMean
import TauCeti.Geometry.Manifold.Orientation.Sphere

/-!
# Round solutions in the geometric formulation of (5.7)

The label sphere and the ambient sphere carry their smooth manifold
structures. We use the same second fundamental form, weighted mean curvature
and spatial gradient as in the proof of the estimate.
-/

open Bundle CovariantDerivative Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace HarnackFlows.Round

variable {n : ℕ} {c T : ℝ}
local instance surfaceRank : Fact (Module.finrank ℝ (E n) = n + 1) := ⟨by simp [E]⟩
local notation "IR" => 𝓡 n

def orientation (n : ℕ) : TauCeti.Manifold.Orientation (𝓡 n) (Label n) (Fin n) :=
  (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation.sphereOrientation

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  [IN.Boundaryless] {g : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (Q : Quadric (ambient n) 1 g) (hd : Module.finrank ℝ EN = n+1)

def weight (g : ContMDiffNondegenerateMetric (I := IN) (M := N)) (hc : 0 < c) : UnitWeight g where
  value := fun _ => c
  pos _ _ := hc
  smooth _ _ := ⟨fun _ => c,contMDiffAt_const,Eventually.of_forall fun _ _ => rfl⟩
  invariant _ _ _ _ _ _ _ _ _ _ _ := rfl

include Q hd in
omit [IN.Boundaryless] in
theorem einstein : IsRiemannianLocallySymmetricEinsteinNonneg g ((n : ℝ) * (n + 1)) n := by
  apply Q.curvature.einstein_one _ hd
  intro y v hv
  rw [← Q.isometry]
  exact ambient_pos _ _ (fun h => hv (Q.injective y (h.trans (map_zero _).symm)))

namespace Flow

variable (R : Flow n c) (hn : 1 ≤ n) (hc : 0 < c) (hT : 0 < T) (hr : ∀ t < T, R.Regular t)

def surface : Hypersurface IR (Label n) g :=
  (R.motion hn hc hT hr).surface Q (by simpa using hd)

theorem mean {q : Label n × ℝ} (hq : q.2 ∈ Ioo 0 T) :
    (R.surface Q hd hn hc hT hr).mean q.1 q.2 = R.H q.2 :=
  (R.motion hn hc hT hr).surface_mean Q (by simpa using hd) (n := n) (by simp)
    (q := q) hq (R.motion_shape hn hc hT hr hq)

theorem law :
    (R.surface Q hd hn hc hT hr).FlowsBy ((R.surface Q hd hn hc hT hr).weightedMean (weight g hc)) := by
  apply (R.motion hn hc hT hr).surface_flows
  intro q hq
  change _ = (- (1:ℝ) * (c * (R.surface Q hd hn hc hT hr).mean q.1 q.2)) • _
  rw [R.mean Q hd hn hc hT hr (q := q) hq,neg_mul,one_mul]
  exact R.motion_velocity hn hc hT hr (q := q) hq

theorem scalar (y : Label n) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (R.surface Q hd hn hc hT hr).f y t = R.f t := by
  rw [(R.law Q hd hn hc hT hr).scalar y t ht,Hypersurface.weightedMean,
    R.mean Q hd hn hc hT hr (q := (y,t)) ht]
  rfl

theorem gradient_zero (y : Label n) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (R.surface Q hd hn hc hT hr).gradientTerm y t = 0 := by
  let D := R.surface Q hd hn hc hT hr
  have he : (fun z => D.f z t) = fun _ => R.f t :=
    funext fun z => R.scalar Q hd hn hc hT hr z ht
  change D.second (y,t) (D.V y t) (D.V y t) = 0
  rw [D.V_gradient (q := (y,t)) ht]
  simp only [he,mvfderiv_const,FunLike.coe_zero,Pi.zero_apply]

/-- On a round solution the two parametrizations coincide. -/
theorem static_law :
    (R.surface Q hd hn hc hT hr).StaticBy
      ((R.surface Q hd hn hc hT hr).weightedMean (weight g hc)) := by
  let D := R.surface Q hd hn hc hT hr
  intro q hq
  have hv : D.V q.1 q.2 = 0 := by
    by_contra hv
    have hg := D.second_pos (q := q) hq _ hv
    exact hg.ne' (R.gradient_zero Q hd hn hc hT hr q.1 hq)
  change D.velocity q = _ - D.dx q (D.V q.1 q.2)
  rw [hv, map_zero, sub_zero]
  exact R.law Q hd hn hc hT hr q hq

theorem ratio_eq (y : Label n) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (R.surface Q hd hn hc hT hr).ratio y t = deriv R.f t / R.f t := by
  have he : (R.surface Q hd hn hc hT hr).f y =ᶠ[𝓝 t] R.f :=
    (isOpen_Ioo.eventually_mem ht).mono fun _ hs => R.scalar Q hd hn hc hT hr y hs
  rw [Hypersurface.ratio, R.gradient_zero Q hd hn hc hT hr y ht,sub_zero,
    he.deriv_eq, he.eq_of_nhds]

theorem embedded {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Manifold.IsSmoothEmbedding IR IN ∞ (fun y => (R.surface Q hd hn hc hT hr).x (y,t)) :=
  (R.motion hn hc hT hr).surface_embedding Q (by simpa using hd) ht
    (R.embedding (hr t ht.2)).isEmbedding

end Flow

/-- All conclusions refer to the normal speed extracted from the immersion. -/
def Violates (D : Hypersurface IR (Label n) g) (hc : 0 < c) : Prop :=
  D.σ = 1 ∧ D.Complete ∧ D.RegularSpeed ∧ D.FlowsBy (D.weightedMean (weight g hc)) ∧
  D.StaticBy (D.weightedMean (weight g hc)) ∧
  (∀ t ∈ Ioo 0 D.T, Manifold.IsSmoothEmbedding IR IN ∞ (fun y => D.x (y,t))) ∧
  (∀ t ∈ Ioo 0 D.T, ∀ y, D.gradientTerm y t = 0) ∧
  ∃ t ∈ Ioo 0 D.T, ∀ y,
    t * (deriv (D.f y) t / D.f y t - n) + 1 / 2 < 0 ∧
    t * (D.ratio y t - n) + 1 / 2 < 0 ∧
      0 < t * (D.ratio y t - c * n) + 1 / 2

include Q hd in
theorem failure (hn : 1 ≤ n) (hc : 0 < c) (hc' : c < 1) :
    ∃ D : Hypersurface IR (Label n) g, Violates D hc := by
  obtain ⟨R,T,hτ,_,hs,hfail,hcorrect⟩ := remark_1_8_round_counterexample hn hc hc'
  have hr : ∀ t < T, R.Regular t := fun t h => (hs t h).regular
  have hT := hτ.1.trans hτ.2
  let D := R.surface Q hd hn hc hT hr
  refine ⟨D,rfl,D.complete_of_compact,?_,R.law Q hd hn hc hT hr,
    R.static_law Q hd hn hc hT hr,
    fun _ ht => R.embedded Q hd hn hc hT hr ht,
    fun _ ht y => R.gradient_zero Q hd hn hc hT hr y ht, R.τ, hτ, ?_⟩
  · intro y t ht
    rw [show D.f y t = R.f t from R.scalar Q hd hn hc hT hr y ht]
    exact (hs t ht.2).speed_pos.ne'
  · intro y
    have hu : deriv (D.f y) R.τ / D.f y R.τ = D.ratio y R.τ := by
      rw [Hypersurface.ratio, show D.gradientTerm y R.τ = 0 from
        R.gradient_zero Q hd hn hc hT hr y hτ,sub_zero]
    rw [hu,R.ratio_eq Q hd hn hc hT hr y hτ]
    exact ⟨hfail,hfail,hcorrect⟩

abbrev UnitSphere (n : ℕ) := {z : ℝ × E n // (ambient n).B z z = 1}

/-- For each constant weight strictly between zero and one, the printed
estimate (5.7) fails on a smooth strictly convex solution in the unit sphere. -/
theorem theorem_5_4_counterexample (hn : 2 ≤ n) (hc : 0 < c) (hc' : c < 1) :
    ∃ (_ : ChartedSpace (Fin (n+1) → ℝ) (UnitSphere n))
      (_ : IsManifold 𝓘(ℝ, Fin (n+1) → ℝ) ∞ (UnitSphere n))
      (G : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin (n+1) → ℝ)) (M := UnitSphere n)),
      HasConstSectCurv G 1 ∧
      IsRiemannianLocallySymmetricEinsteinNonneg G ((n : ℝ) * (n + 1)) n ∧
      ∃ D : Hypersurface IR (Label n) G, Violates D hc := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨cs, hm, G, ⟨P⟩⟩ := (ambient n).exists_quadric (τ := 1) (one_pow _)
    (n := n+1) (by simp [E, Module.finrank_prod, Nat.add_comm])
  have hd' : Module.finrank ℝ (Fin (n+1) → ℝ) = n+1 := by simp
  exact ⟨cs,hm,G,P.curvature,einstein P hd',failure P hd' hn' hc hc'⟩

end HarnackFlows.Round
