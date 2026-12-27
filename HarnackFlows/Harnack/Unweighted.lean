import HarnackFlows.Harnack.OpenTime

/-!
# Unweighted curvature powers

For the speed Fᵖ in Theorem 1.7 we construct the constant parallel weight.
The Lorentzian assumption is stated on the principal curvatures of the
original solution. Pulling it back to an orthonormal principal frame yields
the inequality h ≤ g used in the estimate.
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

/-- Constant functions on the tangent bundle are parallel weights. -/
def ParallelWeight.constant (gN : ContMDiffNondegenerateMetric (I := IN) (M := N))
    (c : ℝ) : ParallelWeight gN where
  value := fun _ => c
  smooth := fun _ _ => contMDiffAt_const
  invariant := fun _ _ _ _ _ _ _ _ _ _ => rfl

variable {n : ℕ} {p : ℝ} {F : OperatorCurvatureFn n (posCone n)}

namespace SpacelikeFamily

omit [T2Space N] in
/-- An upper bound for the principal curvatures implies the corresponding
quadratic form inequality, in the coordinates of the given motion. -/
theorem h_le_g_of_principal [CompactSpace M] {x : SpacelikeFamily I M gN}
    (hx : x.Standard) (hn : Module.finrank ℝ E = n)
    (hk : ∀ y, ∀ t ∈ Ioo 0 x.T, ∀ v : TangentSpace I y, v ≠ 0 →
      ∀ k : ℝ, x.shape (y,t) v = k • v → k ≤ 1)
    (z : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) (w : TangentSpace I z) :
    x.h (z,t) w w ≤ x.gMetric t ht z w w := by
  let L := x.asNormal 0 hx
  obtain ⟨y, rfl⟩ := (x.backLabels 0 t).surjective z
  obtain ⟨v, rfl⟩ := (x.dBackLabels 0 y t).surjective w
  erw [← x.h_back 0 hx (y,t) v v]
  obtain ⟨e, μ, hμ, ho, hw⟩ := L.exists_orthonormal_eigenbasis_W hn (p := (y,t)) ht
  have hle : ∀ i, μ i ≤ 1 := fun i => by
    apply hk (x.backLabels 0 t y) t ht (x.dBackLabels 0 y t (e i))
      (fun he => e.ne_zero i ((x.dBackLabels 0 y t).injective (he.trans (map_zero _).symm)))
    exact (x.shape_back 0 hx (y,t) (e i)).symm.trans <|
      (congrArg (x.dBackLabels 0 y t) (hw i)).trans (map_smul (x.dBackLabels 0 y t) _ _)
  change L.h (y,t) v v ≤ L.gMetric t ht y v v
  rw [← L.g_W_eq_h (p := (y,t)) ht, L.g_W_symm (p := (y,t)) ht, L.g_norm_sq_ge_coord_sq (p := (y,t)) ht e ho v]
  have hv := (e.sum_repr v).symm
  have hrepr : ∀ i, e.repr v i = L.gMetric t ht y (e i) v := by
    intro i
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, ho, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  nth_rw 1 [hv]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hrepr i,
    ← L.g_W_symm (p := (y,t)) ht, hw i, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr (hle i)) (sq_nonneg (L.gMetric t ht y (e i) v))]

end SpacelikeFamily

namespace InteriorFamily
variable {x : InteriorFamily I M gN}

omit [T2Space N] in
/-- At any interior time, use an interval containing it. -/
theorem h_le_g_of_principal [CompactSpace M] (hx : x.Standard) (hn : Module.finrank ℝ E = n)
    (hk : ∀ y, ∀ t ∈ Ioo 0 x.T, ∀ v : TangentSpace I y, v ≠ 0 →
      ∀ k : ℝ, x.shape (y,t) v = k • v → k ≤ 1)
    (z : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) (w : TangentSpace I z) :
    x.h (z,t) w w ≤ x.gMetric t ht z w w := by
  obtain ⟨a, ha, hat⟩ := exists_between ht.1
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  have hab := hat.trans htb
  obtain ⟨τ⟩ := TimeClamp.nonempty ha hab.le hb
  have hh : ∀ r ∈ Ioo 0 (b - a), ∀ hr : τ.time (a + r) ∈ Ioo 0 x.T,
      x.h (z, τ.time (a + r)) w w ≤ x.gMetric _ hr z w w := by
    intro r hr _
    rw [← x.onSlab_h τ hab (z,r) w w]
    refine SpacelikeFamily.h_le_g_of_principal (x.standard_onSlab τ hab hx) hn ?_ z r hr w
    intro y s _ v hv k he
    rw [x.onSlab_shape τ hab] at he
    exact hk y _ (τ.mem _) v hv k he
  have hg := hh (t-a) ⟨sub_pos.mpr hat, sub_lt_sub_right htb a⟩ (τ.mem _)
  have he : τ.time (a + (t - a)) = t := by rw [add_sub_cancel, τ.eq ⟨hat.le, htb.le⟩]
  let H (s : ℝ) (hs : s ∈ Ioo 0 x.T) := x.h (z,s) w w ≤ x.gMetric s hs z w w
  exact (show ∀ hr, H (τ.time (a + (t - a))) hr → H t ht from by
    rw [he]; exact fun _ hh => hh) (τ.mem _) hg

/-- The unweighted speed written directly in a principal frame. -/
structure Power (x : InteriorFamily I M gN) (F : OperatorCurvatureFn n (posCone n)) (p : ℝ) : Prop where
  dimension : Module.finrank ℝ E = n
  pos : ∀ κ ∈ posCone n, 0 < F.Φ κ
  mono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ F.Φ κ (Pi.single i 1)
  hom : ∀ κ ∈ posCone n, ∀ r : ℝ, 0 < r → F.Φ (r • κ) = r * F.Φ κ
  equation : ∀ y, ∀ t, ∀ ht : t ∈ Ioo 0 x.T,
    ∀ (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) (κ : Fin n → ℝ),
      (∀ i j, x.gMetric t ht y (e i) (e j) = if i = j then 1 else 0) →
      (∀ i, x.shape (y,t) (e i) = κ i • e i) →
      x.f y t = realSgn p * F.Φ κ ^ p

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem Power.speedLaw (h : x.Power F p) (hp : p ≠ 0) :
    x.SpeedLaw F p (fun _ => 1) (fun _ => 0) (ParallelWeight.constant gN 1) := by
  refine ⟨h.dimension, h.pos, h.mono, h.hom, hp, fun _ _ => contDiffAt_const,
    fun _ _ => one_pos, fun _ _ _ => one_pos, ?_⟩
  intro y t ht e κ ho he
  simpa only [normalWeight, ParallelWeight.constant, one_mul, mul_one] using h.equation y t ht e κ ho he

/-- Theorem 1.7 with the speed and curvature bound in principal curvatures. -/
theorem theorem_1_7_power [CompactSpace M] (hx : x.Standard) (h : x.Power F p)
    (hc : HasConstSectCurv gN 1) (hp : 0 < p) (hp₁ : p ≤ 1)
    (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hσ : x.σ = 1 ∨ (x.σ = -1 ∧ ∀ y, ∀ t ∈ Ioo 0 x.T, ∀ v : TangentSpace I y, v ≠ 0 →
      ∀ k : ℝ, x.shape (y,t) v = k • v → k ≤ 1))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    0 ≤ deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) +
      p / ((p + 1) * t) * x.f y t := by
  refine theorem_1_7 hx (h.speedLaw hp.ne') hc hp hp₁ hF ?_ y t ht
  exact hσ.imp_right fun hL => ⟨hL.1, h_le_g_of_principal hx h.dimension hL.2⟩

end InteriorFamily
end HarnackFlows
