import HarnackFlows.Harnack.Deck

/-!
# The flat estimate for a given solution in the standard parametrization

We differentiate the position vector along the relabelled immersion.
After applying the normal-static estimate, (1.3) recovers the Harnack
quantity at the point of the given standard solution.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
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

/-- The ambient position vector in affine space. Its covariant derivative
in each direction of space-time is the differential of the immersion. -/
structure Position where
  X : ∀ q : M × ℝ, TangentSpace IN (x.x q)
  smooth : ContMDiff (I.prod 𝓘(ℝ)) IN.tangent ∞
    (fun q => TotalSpace.mk' EN (x.x q) (X q))
  differential : ∀ q : M × ℝ, q.2 ∈ Ioo 0 x.T → ∀ w : TangentSpace (I.prod 𝓘(ℝ)) q,
    gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x.x X q w =
      mfderiv (I.prod 𝓘(ℝ)) IN x.x q w

/-- The critical Harnack ratio in the standard parametrization. -/
def ratio (y : M) (t : ℝ) : ℝ :=
  (deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t)) / x.f y t

variable {x}

def Position.support (X : x.Position) (q : M × ℝ) :=
  x.σ * gN (x.x q) (X.X q) (x.ν q)

def Position.back [x.CompleteLabels] (X : x.Position) (s : ℝ) (hx : x.Standard) :
    (x.asNormal s hx).Position where
  X := fun q => X.X (x.backGraph s q)
  smooth := X.smooth.comp (x.backGraph_smooth s)
  velocity := by
    intro q hq
    have hg : MDifferentiableAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (x.backGraph s) q :=
      (x.backGraph_smooth s q).mdifferentiableAt (by simp)
    have hX := mdifferentiableAt_sectionCoord x.x X.X
      (X.smooth.mdifferentiable (by simp) (x.backGraph s q))
      (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (x.x (x.backGraph s q)))
    have hd := x.hx_sm.mdifferentiable (by simp) (x.backGraph s q)
    change gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) (x.x ∘ x.backGraph s)
      (fun z => X.X (x.backGraph s z)) q (dtField I q) =
      mfderiv (I.prod 𝓘(ℝ)) IN (x.x ∘ x.backGraph s) q (dtField I q)
    rw [gN.leviCivitaConnection.alongMap_comp (f := x.x) (V := X.X) (g := x.backGraph s)
      hg hd hX, mfderiv_comp q hd hg]
    exact X.differential (x.backGraph s q) hq _

omit [T2Space N] in
theorem ratio_back [x.CompleteLabels] (hx : x.Standard) (s : ℝ) (y : M) {t : ℝ} (ht : t ∈ Ioo 0 x.T) :
    (x.asNormal s hx).u y t = x.ratio (x.backLabels s t y) t := by
  unfold NormalStaticFlow.u ratio
  rw [x.speed_back s hx y ht]
  rfl

variable {n : ℕ} {F : OperatorCurvatureFn n (posCone n)} {φ : ℝ → ℝ} {p : ℝ}
  {A : ParallelWeight gN}

/-- Theorem 1.1 for a compact or co-compact solution of (1.2) with the signed support variable.
Here h(V,V) is b(df,df) by the defining relation for V. -/
theorem theorem_1_1_cocompact (hx : x.Standard) {D : Set M} (hK : x.CompactRepresentatives D) (X : x.Position)
    (h : x.SpeedLaw F p φ X.support A) (hflat : IsFlatMetric gN)
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, x.σ * deriv φ (X.support (y,t)) ≤ 0)
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := X.support (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Q := deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) +
      p / ((p + 1) * t) * x.f y t
    if -1 < p then 0 ≤ Q else Q ≤ 0 := by
  let : x.CompleteLabels := hK.completeLabels
  let L := x.asNormal 0 hx
  let K := hK.asNormal 0 hx
  have ht' : t ∈ Ioo 0 L.T := ht
  obtain ⟨z, rfl⟩ := (x.backLabels 0 t).surjective y
  have H := NormalStaticFlow.theorem_1_1 (X.back 0 hx) (h.asNormal 0 hx) hflat K ht'
    (fun b r hr => hφ (x.backLabels 0 r b) r hr)
    (fun b r hr => hφ₂ (x.backLabels 0 r b) r hr) hF z t ht'
  let P := K.standardParam ht'
  change (if -1 < p then
      0 ≤ deriv (P.f z) t - P.b z ht' (P.df z t) (P.df z t) + p / ((p + 1) * t) * P.f z t
    else deriv (P.f z) t - P.b z ht' (P.df z t) (P.df z t) + p / ((p + 1) * t) * P.f z t ≤ 0) at H
  have hz : P.φ t z = z := K.standardParam_initial ht' z
  rw [P.deriv_sub_b z ht', NormalStaticFlow.StandardParam.f, hz] at H
  have hd : deriv (L.f z) t = _ := x.speed_back 0 hx z ht
  rw [hd] at H
  exact H

/-- Monotonicity of the critical ratio at the original points of the moving hypersurface. -/
theorem theorem_1_1_critical_cocompact [Nonempty M] (hx : x.Standard)
    {D : Set M} (hK : x.CompactRepresentatives D)
    (h : x.SpeedLaw F (-1) (fun _ => 1) (fun _ => 0) A) (hflat : IsFlatMetric gN)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < x.T) :
    (ConcaveOn ℝ (posCone n) F.dualΦ →
      (⨆ y : M, x.ratio y t₂) ≤ ⨆ y : M, x.ratio y t₁) ∧
    (ConvexOn ℝ (posCone n) F.dualΦ →
      (⨅ y : M, x.ratio y t₁) ≤ ⨅ y : M, x.ratio y t₂) := by
  let : x.CompleteLabels := hK.completeLabels
  let L := x.asNormal 0 hx
  let K := hK.asNormal 0 hx
  have ha : t₁ ∈ Ioo 0 L.T := ⟨ht₁, ht₁₂.trans_lt ht₂⟩
  have hb : t₂ ∈ Ioo 0 L.T := ⟨ht₁.trans_le ht₁₂, ht₂⟩
  have H := NormalStaticFlow.theorem_1_1_critical (h.asNormal 0 hx) hflat K ha ht₁ ht₁₂ ht₂
  let P := K.standardParam ha
  have he {t : ℝ} (ht : t ∈ Ioo 0 L.T) (y : M) :
      P.ratio y ht = x.ratio (x.backLabels 0 t (P.φ t y)) t :=
    (P.eq_1_3 y ht).trans (ratio_back hx 0 _ ht)
  have sup {t : ℝ} (ht : t ∈ Ioo 0 L.T) :
      (⨆ y : M, P.ratio y ht) = ⨆ z : M, x.ratio z t := by
    simp_rw [he ht]
    exact ((x.backLabels 0 t).surjective.comp (P.φ t).surjective).iSup_comp (fun z => x.ratio z t)
  have inf {t : ℝ} (ht : t ∈ Ioo 0 L.T) :
      (⨅ y : M, P.ratio y ht) = ⨅ z : M, x.ratio z t := by
    simp_rw [he ht]
    exact ((x.backLabels 0 t).surjective.comp (P.φ t).surjective).iInf_comp (fun z => x.ratio z t)
  rw [← sup hb, ← sup ha, ← inf ha, ← inf hb]
  exact H

/-- Theorem 1.1 for a compact solution of (1.2) with the signed support variable.
Here h(V,V) is b(df,df) by the defining relation for V. -/
theorem theorem_1_1 [CompactSpace M] (hx : x.Standard) (X : x.Position)
    (h : x.SpeedLaw F p φ X.support A) (hflat : IsFlatMetric gN)
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, x.σ * deriv φ (X.support (y,t)) ≤ 0)
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := X.support (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Q := deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) +
      p / ((p + 1) * t) * x.f y t
    if -1 < p then 0 ≤ Q else Q ≤ 0 :=
  theorem_1_1_cocompact hx x.compactRepresentatives_univ X h hflat hφ hφ₂ hF y t ht

/-- Monotonicity of the critical ratio at the original points of the moving hypersurface. -/
theorem theorem_1_1_critical [CompactSpace M] [Nonempty M] (hx : x.Standard)
    (h : x.SpeedLaw F (-1) (fun _ => 1) (fun _ => 0) A) (hflat : IsFlatMetric gN)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < x.T) :
    (ConcaveOn ℝ (posCone n) F.dualΦ →
      (⨆ y : M, x.ratio y t₂) ≤ ⨆ y : M, x.ratio y t₁) ∧
    (ConvexOn ℝ (posCone n) F.dualΦ →
      (⨅ y : M, x.ratio y t₁) ≤ ⨅ y : M, x.ratio y t₂) :=
  theorem_1_1_critical_cocompact hx x.compactRepresentatives_univ h hflat ht₁ ht₁₂ ht₂

/-- A position vector is unnecessary when the support weight is constant.
This includes the flat quotients in Remark 1.2. -/
theorem theorem_1_1_flat (hx : x.Standard) {D : Set M} (hK : x.CompactRepresentatives D)
    (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) A) (hflat : IsFlatMetric gN)
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Q := deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) +
      p / ((p + 1) * t) * x.f y t
    if -1 < p then 0 ≤ Q else Q ≤ 0 := by
  let : x.CompleteLabels := hK.completeLabels
  let L := x.asNormal 0 hx
  let K := hK.asNormal 0 hx
  have ht' : t ∈ Ioo 0 L.T := ht
  obtain ⟨z, rfl⟩ := (x.backLabels 0 t).surjective y
  have H := NormalStaticFlow.theorem_1_1_flat (h.asNormal 0 hx) hflat K ht' hF z t ht'
  let P := K.standardParam ht'
  change (if -1 < p then
      0 ≤ deriv (P.f z) t - P.b z ht' (P.df z t) (P.df z t) + p / ((p + 1) * t) * P.f z t
    else deriv (P.f z) t - P.b z ht' (P.df z t) (P.df z t) + p / ((p + 1) * t) * P.f z t ≤ 0) at H
  have hz : P.φ t z = z := K.standardParam_initial ht' z
  rw [P.deriv_sub_b z ht', NormalStaticFlow.StandardParam.f, hz] at H
  have hd : deriv (L.f z) t = _ := x.speed_back 0 hx z ht
  rw [hd] at H
  exact H

end HarnackFlows.SpacelikeFamily
