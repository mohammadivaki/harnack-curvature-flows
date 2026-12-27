import HarnackFlows.Geometry.Interior
import HarnackFlows.Harnack.Original

/-!
# Theorems 1.1 and 1.7 on the open interval of existence

We restrict (1.2) to [a,b] inside (0,T) and apply the estimate at t − a.
The whole change of parametrization takes place on this interval. Invariance
of the speed and second fundamental form implies equivariance of the gradient
at every time used by the extension. Finally we let a decrease to zero.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.InteriorFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (x : InteriorFamily I M gN)

variable {n : ℕ}

/-- The anisotropic factor evaluated on the moving normal of (1.2). -/
def normalWeight (A : ParallelWeight gN) (t : ℝ) (y : M) : ℝ :=
  A.value ⟨x.x (y,t), x.ν (y,t)⟩

/-- Assumption 2.13 written in principal frames of the original motion. -/
structure SpeedLaw (F : OperatorCurvatureFn n (posCone n)) (p : ℝ)
    (φ : ℝ → ℝ) (a : M × ℝ → ℝ) (A : ParallelWeight gN) : Prop where
  dimension : Module.finrank ℝ E = n
  pos : ∀ κ ∈ posCone n, 0 < F.Φ κ
  mono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ F.Φ κ (Pi.single i 1)
  hom : ∀ κ ∈ posCone n, ∀ r : ℝ, 0 < r → F.Φ (r • κ) = r * F.Φ κ
  ne : p ≠ 0
  smooth : ∀ z : M × ℝ, z.2 ∈ Ioo 0 x.T → ContDiffAt ℝ ∞ φ (a z)
  support_pos : ∀ z : M × ℝ, z.2 ∈ Ioo 0 x.T → 0 < φ (a z)
  weight_pos : ∀ y, ∀ t ∈ Ioo 0 x.T, 0 < x.normalWeight A t y
  equation : ∀ y, ∀ t, ∀ ht : t ∈ Ioo 0 x.T,
    ∀ (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) (κ : Fin n → ℝ),
      (∀ i j, x.gMetric t ht y (e i) (e j) = if i = j then 1 else 0) →
      (∀ i, x.shape (y,t) (e i) = κ i • e i) →
      x.f y t = realSgn p * (φ (a (y,t)) * x.normalWeight A t y) * F.Φ κ ^ p

omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N] [BoundarylessManifold I M] in
lemma unit_normal (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    Transport.UnitVector gN ⟨x.x (y,t),x.ν (y,t)⟩ := by
  change |gN (x.x (y,t)) (x.ν (y,t)) (x.ν (y,t))| = 1
  rw [x.hν_unit (y,t) ht, ← Real.sqrt_sq_eq_abs, x.hσ, Real.sqrt_one]

omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N] [BoundarylessManifold I M] in
/-- Assumption 2.13 from the data on the unit bundle. In particular no
derivative of the anisotropic weight is part of the hypothesis. -/
theorem SpeedLaw.ofUnit (A : UnitWeight gN) {F : OperatorCurvatureFn n (posCone n)}
    {p : ℝ} {φ : ℝ → ℝ} {a : M × ℝ → ℝ}
    (hd : Module.finrank ℝ E = n)
    (hF : ∀ κ ∈ posCone n, 0 < F.Φ κ)
    (hm : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ F.Φ κ (Pi.single i 1))
    (hh : ∀ κ ∈ posCone n, ∀ r : ℝ, 0 < r → F.Φ (r • κ) = r * F.Φ κ)
    (hp : p ≠ 0)
    (hs : ∀ z : M × ℝ, z.2 ∈ Ioo 0 x.T → ContDiffAt ℝ ∞ φ (a z))
    (hφ : ∀ z : M × ℝ, z.2 ∈ Ioo 0 x.T → 0 < φ (a z))
    (hf : ∀ y, ∀ t, ∀ ht : t ∈ Ioo 0 x.T,
      ∀ (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) (κ : Fin n → ℝ),
        (∀ i j, x.gMetric t ht y (e i) (e j) = if i = j then 1 else 0) →
        (∀ i, x.shape (y,t) (e i) = κ i • e i) →
        x.f y t = realSgn p * (φ (a (y,t)) * A.value ⟨x.x (y,t),x.ν (y,t)⟩) * F.Φ κ ^ p) :
    x.SpeedLaw F p φ a A.toParallelWeight := by
  refine ⟨hd,hF,hm,hh,hp,hs,hφ,fun y t ht => A.positive (x.unit_normal y t ht),?_⟩
  intro y t ht e κ ho he
  rw [normalWeight, A.value_eq (x.unit_normal y t ht)]
  exact hf y t ht e κ ho he

/-- A symmetry of the speed and second fundamental form on (0,T). -/
structure PreservesFlowData (A : M ≃ₘ^∞⟮I, I⟯ M) : Prop where
  speed : ∀ t ∈ Ioo 0 x.T, ∀ y, x.f (A y) t = x.f y t
  second : ∀ t ∈ Ioo 0 x.T, ∀ y (v w : TangentSpace I y),
    x.h (A y, t) (mfderiv I I A y v) (mfderiv I I A y w) = x.h (y, t) v w

/-- A compact set of representatives for symmetries of a motion in (1.2). -/
structure CompactRepresentatives (K : Set M) : Prop where
  compact : IsCompact K
  cover : ∀ z : M, ∃ y ∈ K, ∃ A : M ≃ₘ^∞⟮I, I⟯ M, A y = z ∧ x.PreservesFlowData A

/-- The ambient position vector in affine space. Its covariant derivative
in each direction of space-time is the differential of the immersion. -/
structure Position where
  X : ∀ q : M × ℝ, TangentSpace IN (x.x q)
  smooth : ∀ q : M × ℝ, q.2 ∈ Ioo 0 x.T → ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
    (fun q => TotalSpace.mk' EN (x.x q) (X q)) q
  differential : ∀ q : M × ℝ, q.2 ∈ Ioo 0 x.T → ∀ w : TangentSpace (I.prod 𝓘(ℝ)) q,
    gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x.x X q w =
      mfderiv (I.prod 𝓘(ℝ)) IN x.x q w

/-- The critical Harnack ratio in the standard parametrization. -/
def ratio (y : M) (t : ℝ) : ℝ :=
  (deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t)) / x.f y t

variable {x}

def Position.support (X : x.Position) (q : M × ℝ) :=
  x.σ * gN (x.x q) (X.X q) (x.ν q)

variable {a b : ℝ} (τ : TimeClamp 0 a b x.T) (hab : a < b)
  {F : OperatorCurvatureFn n (posCone n)} {φ : ℝ → ℝ} {p : ℝ} {A : ParallelWeight gN}

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem SpeedLaw.onSlab {r : M × ℝ → ℝ} (h : x.SpeedLaw F p φ r A) :
    (x.onSlab τ hab).SpeedLaw F p φ (r ∘ x.slabMap τ) A := by
  refine ⟨h.dimension, h.pos, h.mono, h.hom, h.ne, fun z _ => h.smooth _ (τ.mem _),
    fun z _ => h.support_pos _ (τ.mem _), fun y t _ => h.weight_pos y _ (τ.mem _), ?_⟩
  intro y t ht e κ he hk
  apply h.equation y (τ.time (a + t)) (τ.mem _) e κ he
  intro i
  exact (x.onSlab_shape τ hab (y,t) (e i)).symm.trans (hk i)

def Position.onSlab (X : x.Position) : (x.onSlab τ hab).Position where
  X := fun q => X.X (x.slabMap τ q)
  smooth := fun q => (X.smooth (x.slabMap τ q) (τ.mem _)).comp q (x.slabMap_smooth τ q)
  differential := by
    intro q _ w
    have hg := (x.slabMap_smooth τ q).mdifferentiableAt (by simp)
    have hX := mdifferentiableAt_sectionCoord x.x X.X
      ((X.smooth (x.slabMap τ q) (τ.mem _)).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (x.x (x.slabMap τ q)))
    have hd := (x.hx_sm (x.slabMap τ q) (τ.mem _)).mdifferentiableAt (by simp)
    change gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) (x.x ∘ x.slabMap τ)
      (fun z => X.X (x.slabMap τ z)) q w =
      mfderiv (I.prod 𝓘(ℝ)) IN (x.x ∘ x.slabMap τ) q w
    rw [gN.leviCivitaConnection.alongMap_comp (f := x.x) (V := X.X) (g := x.slabMap τ)
      hg hd hX, mfderiv_comp q hd hg]
    exact X.differential _ (τ.mem _) _

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem PreservesFlowData.gradient {B : M ≃ₘ^∞⟮I, I⟯ M} (h : x.PreservesFlowData B)
    {t : ℝ} (ht : t ∈ Ioo 0 x.T) (y : M) :
    mfderiv I I B y (x.V_field y t) = x.V_field (B y) t := by
  have hd : MDifferentiableAt I 𝓘(ℝ) (fun z => x.f z t) (B y) :=
    ((x.hf_sm (B y,t) ht).comp (B y)
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := t)))).mdifferentiableAt (by simp)
  have hdf := mvfderiv_comp y hd (B.mdifferentiable (by simp) y)
  rw [show (fun z => x.f z t) ∘ B = (fun z => x.f z t) from funext (h.speed t ht)] at hdf
  have hu : Surjective (mfderiv I I B y) := by
    rw [← B.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (B.mfderivToContinuousLinearEquiv (by simp) y).surjective
  refine ((x.gTildeMetric t ht).isStrong.flatEquiv (B y)).injective
    (ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨v, rfl⟩ := hu w
  change x.gTildeMetric t ht (B y) _ _ = x.gTildeMetric t ht (B y) _ _
  rw [x.hgTilde_eq t ht, x.hgTilde_eq t ht]
  apply congrArg (fun r : ℝ => (x.f (B y) t)⁻¹ * r)
  exact (h.second t ht y (x.V_field y t) v).trans ((x.hV_grad (y,t) ht v).trans
    ((congrArg (fun L => L v) hdf).trans (x.hV_grad (B y,t) ht (mfderiv I I B y v)).symm))

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem CompactRepresentatives.onSlab {K : Set M} (h : x.CompactRepresentatives K) :
    (x.onSlab τ hab).CompactRepresentatives K := by
  refine ⟨h.compact, fun z => ?_⟩
  obtain ⟨y, hy, B, hz, hB⟩ := h.cover z
  refine ⟨y, hy, B, hz, fun t _ => hB.speed _ (τ.mem _), ?_,
    fun t w => hB.gradient (τ.mem _) w⟩
  intro t _ w v u
  rw [x.onSlab_h τ hab, x.onSlab_h τ hab]
  exact hB.second _ (τ.mem _) w v u

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem compactRepresentatives_univ [CompactSpace M] (x : InteriorFamily I M gN) :
    x.CompactRepresentatives univ := by
  refine ⟨isCompact_univ, fun z => ⟨z, mem_univ _, Diffeomorph.refl _ _ _, rfl,
    fun _ _ _ => rfl, ?_⟩⟩
  intro t _ y v w
  change x.h (y,t) (mfderiv I I id y v) (mfderiv I I id y w) = _
  rw [mfderiv_id]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem ratio_onSlab (y : M) {t : ℝ} (ht : t ∈ Ioo a b) :
    (x.onSlab τ hab).ratio y (t - a) = x.ratio y t := by
  have ht' : t - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr ht.1.le, by linarith [ht.2]⟩
  unfold SpacelikeFamily.ratio ratio
  rw [x.onSlab_deriv τ hab y ht', x.onSlab_f τ hab y ht', x.onSlab_h τ hab]
  change (deriv (x.f y) (a + (t - a)) -
    x.h (y, τ.time (a + (t - a))) (x.V_field y (τ.time (a + (t - a))))
      (x.V_field y (τ.time (a + (t - a))))) / x.f y (a + (t - a)) = _
  rw [add_sub_cancel, τ.eq (Ioo_subset_Icc_self ht)]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
private theorem estimate {t : ℝ} {S : Set ℝ} (y : M) (ht : t ∈ Ioo 0 x.T)
    (hS : IsClosed S)
    (h : ∀ a b : ℝ, ∀ τ : TimeClamp 0 a b x.T, ∀ hab : a < b,
      let L := x.onSlab τ hab
      ∀ r ∈ Ioo 0 L.T, deriv (L.f y) r - L.h (y,r) (L.V_field y r) (L.V_field y r) +
        p / ((p + 1) * r) * L.f y r ∈ S) :
    deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) +
      p / ((p + 1) * t) * x.f y t ∈ S := by
  apply speed_estimate_limit ht.1 hS
  intro a ha
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  have hab := ha.2.trans htb
  obtain ⟨τ⟩ := TimeClamp.nonempty ha.1 hab.le hb
  have ht' : t - a ∈ Ioo 0 (b - a) := ⟨sub_pos.mpr ha.2, sub_lt_sub_right htb a⟩
  have hh := h a b τ hab (t - a) ht'
  have ht'' := Ioo_subset_Icc_self ht'
  rw [x.onSlab_deriv τ hab y ht'', x.onSlab_f τ hab y ht'', x.onSlab_h τ hab] at hh
  change deriv (x.f y) (a + (t - a)) -
    x.h (y, τ.time (a + (t - a))) (x.V_field y (τ.time (a + (t - a))))
      (x.V_field y (τ.time (a + (t - a)))) +
      p / ((p + 1) * (t - a)) * x.f y (a + (t - a)) ∈ S at hh
  rw [add_sub_cancel, τ.eq (show t ∈ Icc a b from ⟨ha.2.le, htb.le⟩)] at hh
  exact hh


private theorem closed_sign (p : ℝ) :
    IsClosed {q : ℝ | if -1 < p then 0 ≤ q else q ≤ 0} := by
  by_cases hp : -1 < p
  · simp only [ite_eq_left hp]
    exact isClosed_Ici
  · simp only [ite_eq_right hp]
    exact isClosed_Iic

/-- Theorem 1.1 for a solution of (1.2) on the open time interval. -/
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
  apply estimate (p := p) y ht (closed_sign p)
  intro a b τ hab
  exact SpacelikeFamily.theorem_1_1_cocompact (x.standard_onSlab τ hab hx) (hK.onSlab τ hab)
    (X.onSlab τ hab) (h.onSlab τ hab) hflat
    (fun z r _ => hφ z _ (τ.mem _)) (fun z r _ => hφ₂ z _ (τ.mem _)) hF y

/-- The flat case with constant support weight, including flat quotients. -/
theorem theorem_1_1_flat (hx : x.Standard) {D : Set M} (hK : x.CompactRepresentatives D)
    (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) A) (hflat : IsFlatMetric gN)
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Q := deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) +
      p / ((p + 1) * t) * x.f y t
    if -1 < p then 0 ≤ Q else Q ≤ 0 := by
  apply estimate (p := p) y ht (closed_sign p)
  intro a b τ hab
  exact SpacelikeFamily.theorem_1_1_flat (x.standard_onSlab τ hab hx)
    (hK.onSlab τ hab) (h.onSlab τ hab) hflat hF y

/-- Compare the two extrema on a single slab containing both times. -/
theorem theorem_1_1_critical_cocompact [Nonempty M] (hx : x.Standard)
    {D : Set M} (hK : x.CompactRepresentatives D)
    (h : x.SpeedLaw F (-1) (fun _ => 1) (fun _ => 0) A) (hflat : IsFlatMetric gN)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < x.T) :
    (ConcaveOn ℝ (posCone n) F.dualΦ →
      (⨆ y : M, x.ratio y t₂) ≤ ⨆ y : M, x.ratio y t₁) ∧
    (ConvexOn ℝ (posCone n) F.dualΦ →
      (⨅ y : M, x.ratio y t₁) ≤ ⨅ y : M, x.ratio y t₂) := by
  obtain ⟨a, ha, ha₁⟩ := exists_between ht₁
  obtain ⟨b, h₂b, hb⟩ := exists_between ht₂
  have ha₂ := ha₁.trans_le ht₁₂
  have hab := ha₂.trans h₂b
  obtain ⟨τ⟩ := TimeClamp.nonempty ha hab.le hb
  have ht₁' : t₁ ∈ Ioo a b := ⟨ha₁, ht₁₂.trans_lt h₂b⟩
  have ht₂' : t₂ ∈ Ioo a b := ⟨ha₂, h₂b⟩
  have hh := SpacelikeFamily.theorem_1_1_critical_cocompact (x.standard_onSlab τ hab hx)
    (hK.onSlab τ hab) (h.onSlab τ hab) hflat (sub_pos.mpr ha₁)
    (show t₁ - a ≤ t₂ - a by linarith) (sub_lt_sub_right h₂b a)
  simpa only [ratio_onSlab τ hab _ ht₁', ratio_onSlab τ hab _ ht₂'] using hh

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

/-- Theorem 1.7 in the Riemannian and Lorentzian cases. -/
theorem theorem_1_7_cocompact {K : Set M} {F : OperatorCurvatureFn n (posCone n)}
    {p : ℝ} {B : ParallelWeight gN} (hx : x.Standard) (hK : x.CompactRepresentatives K)
    (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) B) (hc : HasConstSectCurv gN 1)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hσ : x.σ = 1 ∨ (x.σ = -1 ∧ ∀ y, ∀ t, ∀ ht : t ∈ Ioo 0 x.T, ∀ v : TangentSpace I y,
      x.h (y,t) v v ≤ x.gMetric t ht y v v))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    0 ≤ deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) +
      p / ((p + 1) * t) * x.f y t := by
  apply estimate (p := p) y ht (S := Ici 0) isClosed_Ici
  intro a b τ hab
  refine SpacelikeFamily.theorem_1_7_cocompact (x.standard_onSlab τ hab hx)
    (hK.onSlab τ hab) (h.onSlab τ hab) hc hp hp₁ hF ?_ y
  rcases hσ with hr | ⟨hl, hk⟩
  · exact .inl hr
  · refine .inr ⟨hl, fun z r hr v => ?_⟩
    rw [x.onSlab_h τ hab]
    exact hk z _ (τ.mem _) v

/-- The compact case of Theorem 1.7. -/
theorem theorem_1_7 [CompactSpace M] {F : OperatorCurvatureFn n (posCone n)}
    {p : ℝ} {B : ParallelWeight gN} (hx : x.Standard)
    (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) B) (hc : HasConstSectCurv gN 1)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hσ : x.σ = 1 ∨ (x.σ = -1 ∧ ∀ y, ∀ t, ∀ ht : t ∈ Ioo 0 x.T, ∀ v : TangentSpace I y,
      x.h (y,t) v v ≤ x.gMetric t ht y v v))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    0 ≤ deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) +
      p / ((p + 1) * t) * x.f y t := by
  exact theorem_1_7_cocompact hx x.compactRepresentatives_univ h hc hp hp₁ hF hσ y t ht

end HarnackFlows.InteriorFamily
