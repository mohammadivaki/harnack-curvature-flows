import HarnackFlows.Geometry.Hypersurface
import HarnackFlows.Harnack.InteriorMoser
import HarnackFlows.Harnack.FlatQuotient
import HarnackFlows.Harnack.Unweighted

/-!
# Estimates from the equation of the immersion

The hypotheses refer directly to (1.2) and the principal curvatures.
The speed is obtained by taking the scalar product with the unit normal.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {D : Hypersurface I M gN} {q : M × ℝ} {n : ℕ}

/-- The quadratic term in (1.3). The field `V` is constructed from the
normal component of the velocity and the second fundamental form. -/
def gradientTerm (D : Hypersurface I M gN) (y : M) (t : ℝ) : ℝ :=
  D.second (y,t) (D.V y t) (D.V y t)

def secondForm (D : Hypersurface I M gN) (y : M) (t : ℝ) :
    TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ :=
  (D.second (y,t)).toLinearMap₁₂

/-- Theorem 1.10 for the second fundamental form of the given immersion. -/
theorem theorem_1_10 [PreconnectedSpace M] (hne : D.RegularSpeed) {q : ℝ → ℝ} (hq : ContinuousOn q (Ioo 0 D.T)) :
    (∀ y, ∀ t ∈ Ioo 0 D.T,
      if 0 < D.f y t then
        -q t ≤ (deriv (D.f y) t - D.gradientTerm y t) / D.f y t
      else (deriv (D.f y) t - D.gradientTerm y t) / D.f y t ≤ -q t) ↔
      ∀ y z : M, ∀ a b : ℝ, 0 < a → a < b → b < D.T →
        D.f y a ≤ Real.exp (∫ t in a..b, q t) *
          Real.exp ((if 0 < D.f y a then sInf (actionValues I D.f D.secondForm y z a b)
            else sSup (actionValues I D.f D.secondForm y z a b)) / 4) * D.f z b :=
  (D.toInterior hne).theorem_1_10 hq

section Mean

variable [CompactSpace M] {R : ℝ}

/-- Theorem 1.6 with mean curvature defined by the trace. -/
theorem theorem_1_6 (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : D.σ = 1)
    (h : D.FlowsBy D.mean) :
    ∀ y, ∀ t ∈ Ioo 0 D.T,
      0 ≤ deriv (D.mean y) t - D.gradientTerm y t -
        R / (n + 1 : ℝ) * D.mean y t + 1 / (2 * t) * D.mean y t := by
  have hnz := h.regular (fun y t ht => (D.mean_pos (q := (y,t)) hn hd ht).ne')
  exact (D.toInterior hnz).theorem_1_6_trace (h.standard hnz) hn hd he hσ h.scalar

/-- The comparison estimate from Theorems 1.6 and 1.10. -/
theorem theorem_1_6_moser [PreconnectedSpace M] (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : D.σ = 1)
    (h : D.FlowsBy D.mean)
    (y z : M) (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < D.T) :
    D.mean y a ≤ (b / a) ^ (1 / 2 : ℝ) * Real.exp ((a - b) * (R / (n + 1 : ℝ))) *
      Real.exp (sInf (actionValues I D.f D.secondForm y z a b) / 4) * D.mean z b := by
  have hnz := h.regular (fun y t ht => (D.mean_pos (q := (y,t)) hn hd ht).ne')
  exact (D.toInterior hnz).theorem_1_6_moser (h.standard hnz) hn hd he hσ h.scalar y z a b ha hab hb

/-- Theorem 5.4 with constant weight, including the factor in front of the Einstein term. -/
theorem theorem_5_4_constant (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : D.σ = 1)
    {c : ℝ} (hc : 0 < c) (h : D.FlowsBy (fun y t => c * D.mean y t)) :
    ∀ y, ∀ t ∈ Ioo 0 D.T, 0 ≤ deriv (D.f y) t - D.gradientTerm y t -
      c * R / (n + 1 : ℝ) * D.f y t + 1 / (2 * t) * D.f y t := by
  have hnz := h.regular (fun y t ht => (mul_pos hc (D.mean_pos (q := (y,t)) hn hd ht)).ne')
  exact (D.toInterior hnz).theorem_5_4_constant (h.standard hnz) hn hd he hσ hc h.scalar

end Mean

/-- Assumption 2.13 and the geometric equation (1.2) in a principal frame.
The position enters only through the argument `s` of the scalar weight. -/
structure CurvatureFlow (D : Hypersurface I M gN) (F : OperatorCurvatureFn n (posCone n))
    (p : ℝ) (φ : ℝ → ℝ) (s : M × ℝ → ℝ) (A : UnitWeight gN) : Prop where
  dimension : Module.finrank ℝ E = n
  pos : ∀ κ ∈ posCone n, 0 < F.Φ κ
  mono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ F.Φ κ (Pi.single i 1)
  hom : ∀ κ ∈ posCone n, ∀ r : ℝ, 0 < r → F.Φ (r • κ) = r * F.Φ κ
  ne : p ≠ 0
  smooth : ∀ z : M × ℝ, z.2 ∈ Ioo 0 D.T → ContDiffAt ℝ ∞ φ (s z)
  support_pos : ∀ z : M × ℝ, z.2 ∈ Ioo 0 D.T → 0 < φ (s z)
  equation : ∀ z : M × ℝ, z.2 ∈ Ioo 0 D.T →
    ∀ (e : Module.Basis (Fin n) ℝ (TangentSpace I z.1)) (κ : Fin n → ℝ),
      (∀ i j, D.first z (e i) (e j) = if i = j then 1 else 0) →
      (∀ i, D.W z (e i) = κ i • e i) →
      D.velocity z =
        (-D.σ * (realSgn p * (φ (s z) * A.value ⟨D.x z,D.ν z⟩) * F.Φ κ ^ p)) • D.ν z

variable {F : OperatorCurvatureFn n (posCone n)} {φ : ℝ → ℝ} {s : M × ℝ → ℝ}
  {p : ℝ} {A : UnitWeight gN}

namespace CurvatureFlow

omit [BoundarylessManifold I M] [T2Space N] in
/-- All solutions of the curvature equation have a common speed sign. -/
theorem sign (h : D.CurvatureFlow F p φ s A) (hq : q.2 ∈ Ioo 0 D.T) :
    0 < realSgn p * D.f q.1 q.2 := by
  obtain ⟨e, κ, hk, ho, hw⟩ := D.frame h.dimension hq
  have hu : Transport.UnitVector gN ⟨D.x q,D.ν q⟩ := by
    change |gN (D.x q) (D.ν q) (D.ν q)| = 1
    rw [D.hν_unit q hq, ← Real.sqrt_sq_eq_abs, D.hσ, Real.sqrt_one]
  rw [D.speed_eq hq (h.equation q hq e κ ho hw), ← mul_assoc, ← mul_assoc]
  exact mul_pos (mul_pos (mul_self_pos.mpr (realSgn_ne_zero p))
    (mul_pos (h.support_pos _ hq) (A.pos _ hu))) (Real.rpow_pos_of_pos (h.pos κ hk) p)

omit [BoundarylessManifold I M] [T2Space N] in
theorem regular (h : D.CurvatureFlow F p φ s A) : D.RegularSpeed := by
  intro y t ht
  exact right_ne_zero_of_mul (h.sign (q := (y,t)) ht).ne'

omit [BoundarylessManifold I M] in
theorem standard (h : D.CurvatureFlow F p φ s A) : (D.toInterior h.regular).Standard := by
  intro q hq
  obtain ⟨e, κ, _, ho, hw⟩ := D.frame (q := q) h.dimension hq
  have hv := h.equation q hq e κ ho hw
  change D.velocity q = (-D.σ * D.f q.1 q.2) • D.ν q
  rw [D.speed_eq (q := q) hq hv]
  exact hv

omit [BoundarylessManifold I M] in
theorem speedLaw (h : D.CurvatureFlow F p φ s A) :
    (D.toInterior h.regular).SpeedLaw F p φ s A.toParallelWeight := by
  refine InteriorFamily.SpeedLaw.ofUnit (D.toInterior h.regular) A
    h.dimension h.pos h.mono h.hom h.ne h.smooth h.support_pos ?_
  intro y t ht e κ ho hw
  exact D.speed_eq (q := (y,t)) ht (h.equation (y,t) ht e κ ho hw)

end CurvatureFlow

/-- Theorem 1.7 and the space form case of Remark 1.8. -/
theorem theorem_1_7 [CompactSpace M] (h : D.CurvatureFlow F p (fun _ => 1) (fun _ => 0) A)
    (hc : HasConstSectCurv gN 1) (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hσ : D.σ = 1 ∨ (D.σ = -1 ∧ ∀ y, ∀ t ∈ Ioo 0 D.T, ∀ v : TangentSpace I y, v ≠ 0 →
      ∀ k : ℝ, D.W (y,t) v = k • v → k ≤ 1))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ deriv (D.f y) t - D.gradientTerm y t + p / ((p + 1) * t) * D.f y t := by
  refine InteriorFamily.theorem_1_7 h.standard h.speedLaw hc hp hp₁ hF ?_ y t ht
  exact hσ.imp_right fun hL => ⟨hL.1, InteriorFamily.h_le_g_of_principal h.standard h.dimension hL.2⟩

variable {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] {ρ : M → Q}

/-- A compact quotient of the parameter space acting by isometries on the
given family. No separate transformation rule for the normal is required. -/
structure CompactQuotient (D : Hypersurface I M gN) (ρ : M → Q) : Prop where
  openMap : IsOpenMap ρ
  onto : Surjective ρ
  lifts : ∀ y z : M, ρ y = ρ z →
    ∃ (L : M ≃ₘ^∞⟮I, I⟯ M) (B : N → N), L y = z ∧ gN.IsLocalIsometry gN B ∧
      ∀ t ∈ Ioo 0 D.T, ∀ v, D.x (L v,t) = B (D.x (v,t))

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space N] in
theorem equivariant_velocity {y z : M} {B : N → N}
    (hi : gN.IsLocalIsometry gN B)
    (he : ∀ t ∈ Ioo 0 D.T, D.x (z,t) = B (D.x (y,t)))
    {t : ℝ} (ht : t ∈ Ioo 0 D.T) :
    D.velocity (z,t) = mfderiv IN IN B (D.x (y,t)) (D.velocity (y,t)) := by
  let c := fun v : M => fun r : ℝ => (v,r)
  have hc : ∀ v : M, MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (c v) t :=
    fun _ => mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hd : ∀ v : M, mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) (c v) t 1 = dtField I (v,t) := by
    intro v
    have h : MDifferentiableAt 𝓘(ℝ) I (fun _ => v) t := mdifferentiableAt_const
    have hi : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) id t := mdifferentiableAt_id
    erw [mfderiv_prodMk h hi, mfderiv_const, mfderiv_id]
    rfl
  have hev : D.x ∘ c z =ᶠ[𝓝 t] B ∘ (D.x ∘ c y) := (isOpen_Ioo.eventually_mem ht).mono he
  have hv := congrArg (fun L => L (1 : ℝ)) (hev.mfderiv_eq (I := 𝓘(ℝ)) (I' := IN))
  have hx := fun v : M => (D.hx_sm (c v t) ht).mdifferentiableAt (by simp)
  erw [mfderiv_comp_apply _ (hx z) (hc z), hd,
    mfderiv_comp_apply _ (hi.contMDiff.mdifferentiable (by simp) _) ((hx y).comp t (hc y)),
    mfderiv_comp_apply _ (hx y) (hc y), hd] at hv
  exact hv

omit [BoundarylessManifold I M] in
/-- The nonzero speed of fixed sign fixes the choice of unit normal. -/
theorem CurvatureFlow.oriented (h : D.CurvatureFlow F p φ s A) {L : M ≃ₘ^∞⟮I, I⟯ M}
    {B : N → N} (hi : gN.IsLocalIsometry gN B)
    (he : ∀ t ∈ Ioo 0 D.T, ∀ v, D.x (L v,t) = B (D.x (v,t))) :
    (D.toInterior h.regular).OrientedSymmetry L B := by
  refine ⟨hi,he,?_⟩
  intro t ht y
  have hv := equivariant_velocity (D := D) (y := y) (z := L y) hi (fun s hs => he s hs y) ht
  have hv₂ (z : M) : gN (D.x (z,t)) (D.velocity (z,t)) (D.velocity (z,t)) =
      D.f z t ^ 2 * D.σ := by
    have hz : D.velocity (z,t) = (-D.σ * D.f z t) • D.ν (z,t) := h.standard (z,t) ht
    simp only [hz, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, D.hν_unit (z,t) ht]
    linear_combination D.f z t ^ 2 * D.σ * D.hσ
  have hσ : D.σ ≠ 0 := by
    intro h0
    simpa [h0] using D.hσ
  have hsq : D.f (L y) t ^ 2 = D.f y t ^ 2 := by
    apply mul_right_cancel₀ hσ
    rw [← hv₂, ← hv₂, hv, he t ht, hi.apply_mfderiv]
  have hspeed : D.f (L y) t = D.f y t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hEq | hEq
    · exact hEq
    · have hpos := h.sign (q := (L y,t)) ht
      change 0 < realSgn p * D.f (L y) t at hpos
      rw [hEq, mul_neg] at hpos
      exact False.elim (not_lt_of_ge (neg_nonpos.mpr (h.sign (q := (y,t)) ht).le) hpos)
  have hz (z : M) : D.velocity (z,t) = (-D.σ * D.f z t) • D.ν (z,t) := h.standard (z,t) ht
  rw [hz, hz, map_smul, hspeed] at hv
  exact smul_right_injective EN (mul_ne_zero (neg_ne_zero.mpr hσ) (h.regular y t ht)) hv

omit [BoundarylessManifold I M] [CompactSpace Q] in
theorem CurvatureFlow.quotient (h : D.CurvatureFlow F p φ s A) (hQ : D.CompactQuotient ρ) :
    (D.toInterior h.regular).CompactQuotient ρ := by
  refine ⟨hQ.openMap, hQ.onto, ?_⟩
  intro y z hyz
  obtain ⟨L, B, hL, hi, he⟩ := hQ.lifts y z hyz
  exact ⟨L, B, hL, h.oriented hi he⟩

/-- Theorem 1.1 with constant support weight on a compact quotient. -/
theorem theorem_1_1_flat (h : D.CurvatureFlow F p (fun _ => 1) (fun _ => 0) A)
    (hQ : D.CompactQuotient ρ) (hflat : IsFlatMetric gN)
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    let Z := deriv (D.f y) t - D.gradientTerm y t + p / ((p + 1) * t) * D.f y t
    if -1 < p then 0 ≤ Z else Z ≤ 0 :=
  InteriorFamily.theorem_1_1_flat_quotient h.standard (h.quotient hQ) h.speedLaw hflat hF y t ht

def ratio (D : Hypersurface I M gN) (y : M) (t : ℝ) : ℝ :=
  (deriv (D.f y) t - D.gradientTerm y t) / D.f y t

/-- The two inequalities from the critical evolution equation. -/
theorem theorem_1_1_critical [Nonempty M] (h : D.CurvatureFlow F (-1) (fun _ => 1) (fun _ => 0) A)
    (hQ : D.CompactQuotient ρ) (hflat : IsFlatMetric gN)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < D.T) :
    (ConcaveOn ℝ (posCone n) F.dualΦ →
      (⨆ y : M, D.ratio y t₂) ≤ ⨆ y : M, D.ratio y t₁) ∧
    (ConvexOn ℝ (posCone n) F.dualΦ →
      (⨅ y : M, D.ratio y t₁) ≤ ⨅ y : M, D.ratio y t₂) :=
  InteriorFamily.theorem_1_1_critical_quotient h.standard (h.quotient hQ) h.speedLaw hflat ht₁ ht₁₂ ht₂

end HarnackFlows.Hypersurface
