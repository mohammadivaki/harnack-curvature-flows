import HarnackFlows.Harnack.OpenStatic

/-!
# Theorem 5.3 in the parametrization (1.1)

We keep the signed support variable in both signatures. The maximum
principle applies on each translated interior interval, with the same
compact set of representatives. At p = −1 the signs in (3.12) yield
monotonicity of the opposite extrema from those printed in Theorem 5.3.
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
  {x : InteriorFamily I M gN}
  {n : ℕ} {F : OperatorCurvatureFn n (posCone n)} {φ : ℝ → ℝ} {p : ℝ}
  {A : ParallelWeight gN} {s : M × ℝ → ℝ} {a b : ℝ}

/-- The ambient position vector on the translated interval. -/
def Position.staticSlab (X : x.Position) (hx : x.NormalStatic)
    (τ : TimeClamp 0 a b x.T) (hab : a < b) : (x.staticSlab hx τ hab).Position where
  X := (X.onSlab τ hab).X
  smooth := (X.onSlab τ hab).smooth
  velocity := fun q hq => (X.onSlab τ hab).differential q hq (dtField I q)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
private theorem fundamental_staticSlab {K : Set M}
    (hu : ∀ y, ∀ t ∈ Ioo 0 x.T, ∃ z ∈ K, x.u y t = x.u z t)
    (hx : x.NormalStatic) (τ : TimeClamp 0 a b x.T) (hab : a < b) :
    ∀ z, ∀ t ∈ Ioo 0 (b-a), ∃ y ∈ K,
      (x.staticSlab hx τ hab).u z t = (x.staticSlab hx τ hab).u y t := by
  intro z t ht
  have hw : a+t ∈ Icc a b := ⟨le_add_of_nonneg_right ht.1.le, by linarith [ht.2]⟩
  have ht' : a+t ∈ Ioo 0 x.T := (τ.eq hw) ▸ τ.mem (a+t)
  simpa only [x.staticSlab_u hx τ hab _ ht] using hu z (a+t) ht'

/-- At p = −1, inverse concavity controls the supremum of u from above
and inverse convexity controls the infimum from below. -/
theorem theorem_5_3_critical [Nonempty M] (hx : x.NormalStatic)
    (h : x.SpeedLaw F (-1) (fun _ => 1) (fun _ => 0) A)
    (hflat : IsFlatMetric gN) {K : Set M} (hK : IsCompact K)
    (hu : ∀ y, ∀ t ∈ Ioo 0 x.T, ∃ z ∈ K, x.u y t = x.u z t)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < x.T) :
    (ConcaveOn ℝ (posCone n) F.dualΦ →
      (⨆ y : M, x.u y t₂) ≤ ⨆ y : M, x.u y t₁) ∧
    (ConvexOn ℝ (posCone n) F.dualΦ →
      (⨅ y : M, x.u y t₁) ≤ ⨅ y : M, x.u y t₂) := by
  obtain ⟨a,ha,ha₁⟩ := exists_between ht₁
  obtain ⟨b,h₂b,hb⟩ := exists_between ht₂
  have ha₂ := ha₁.trans_le ht₁₂
  have hab := ha₂.trans h₂b
  obtain ⟨τ⟩ := TimeClamp.nonempty ha hab.le hb
  have hs₁ : t₁-a ∈ Ioo 0 (b-a) :=
    ⟨sub_pos.mpr ha₁,sub_lt_sub_right (ht₁₂.trans_lt h₂b) a⟩
  have hs₂ : t₂-a ∈ Ioo 0 (b-a) := ⟨sub_pos.mpr ha₂,sub_lt_sub_right h₂b a⟩
  have hs₁₂ := sub_le_sub_right ht₁₂ a
  let L := (h.staticSlab hx τ hab).flow hs₁ contMDiff_const (.inl hflat)
  have he₁ (y : M) : L.u y (t₁-a) = x.u y t₁ := by
    exact (x.staticSlab_u hx τ hab y hs₁).trans (congrArg (x.u y) (add_sub_cancel a t₁))
  have he₂ (y : M) : L.u y (t₂-a) = x.u y t₂ := by
    exact (x.staticSlab_u hx τ hab y hs₂).trans (congrArg (x.u y) (add_sub_cancel a t₂))
  have hrep := fundamental_staticSlab hu hx τ hab
  constructor
  · intro hF
    have hh := ciSup_le (L.theorem_5_3_flat_crit_invConcave_sup_anti hflat hK hrep
      rfl rfl hF hs₁.1 hs₁₂ hs₂.2)
    simpa only [he₁,he₂] using hh
  · intro hF
    have hh := le_ciInf (L.theorem_5_3_flat_crit_invConvex_inf_mono hflat hK hrep
      rfl rfl hF hs₁.1 hs₁₂ hs₂.2)
    simpa only [he₁,he₂] using hh

private theorem flat_bound (L : CurvatureSpeedFlow I M gN n)
    (hflat : IsFlatMetric gN) {K : Set M} (hK : IsCompact K)
    (hu : ∀ y, ∀ t ∈ Ioo 0 L.T, ∃ z ∈ K, L.u y t = L.u z t)
    (hs : (∃ X : L.toNormalStaticFlow.Position, L.s_fn = X.support) ∨ L.φ = fun _ => 1)
    (hφ : ∀ y, ∀ t ∈ Ioo 0 L.T, L.σ * deriv L.φ (L.s_fn (y,t)) ≤ 0)
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 L.T, let r := L.s_fn (y,t)
      0 ≤ realSgn (L.p_exp * (L.p_exp + 1)) * (((1 - L.p_exp) / L.p_exp) *
        (deriv L.φ r) ^ 2 + deriv (deriv L.φ) r * L.φ r))
    (hF : (-1 < L.p_exp ∧ ConcaveOn ℝ (posCone n) L.F.dualΦ) ∨
      (L.p_exp < -1 ∧ ConvexOn ℝ (posCone n) L.F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 L.T) :
    let Q := t * L.u y t + L.p_exp / (L.p_exp + 1)
    if -1 < L.p_exp ∧ L.p_exp < 0 then Q ≤ 0 else 0 ≤ Q := by
  have hs' : (∀ y : M, ∀ t ∈ Ioo 0 L.T,
      deriv (fun r => L.unsigned.s_fn (y,r)) t = -L.f y t) ∨ L.unsigned.φ = fun _ => 1 := by
    rcases hs with ⟨X,hX⟩ | he
    · exact .inl (L.unsigned_s_deriv X (fun q _ => congrFun hX q))
    · exact .inr (funext fun r => congrFun he (L.σ * r))
  have hφ' : ∀ y, ∀ t ∈ Ioo 0 L.T,
      deriv L.unsigned.φ (L.unsigned.s_fn (y,t)) ≤ 0 := by
    intro z r hr
    rw [L.unsigned_weight_deriv]
    exact hφ z r hr
  have hφ₂' : ∀ y, ∀ t ∈ Ioo 0 L.T, let r := L.unsigned.s_fn (y,t)
      0 ≤ realSgn (L.p_exp * (L.p_exp + 1)) * (deriv (deriv L.unsigned.φ) r * L.unsigned.φ r +
        ((1 - L.p_exp) / L.p_exp) * (deriv L.unsigned.φ r) ^ 2) := by
    intro z r hr
    dsimp only
    rw [L.unsigned_weight_deriv2, L.unsigned_weight, L.unsigned_weight_deriv,
      mul_pow, L.hσ, one_mul, add_comm (_ * L.φ _)]
    exact hφ₂ z r hr
  split
  · next hp =>
      have hneg : L.p_exp * (L.p_exp + 1) < 0 :=
        mul_neg_of_neg_of_pos hp.2 (by linarith [hp.1])
      refine L.unsigned.theorem_5_3_flat_between_neg1_zero hflat hK hu hs' hφ' ?_
        hp.1 hp.2 (hF.resolve_right (fun h => h.1.not_ge hp.1.le)).2 y t ht
      intro z r hr
      have hh := hφ₂' z r hr
      dsimp only at hh
      rw [realSgn_neg_of_neg hneg,neg_one_mul,neg_nonneg] at hh
      exact hh
  · next hp =>
      have hc : (0 < L.p_exp ∧ ConcaveOn ℝ (posCone n) L.F.dualΦ) ∨
          (L.p_exp < -1 ∧ ConvexOn ℝ (posCone n) L.F.dualΦ) := by
        rcases hF with ⟨he,hc⟩ | hc
        · exact .inl ⟨lt_of_le_of_ne (le_of_not_gt (fun hl => hp ⟨he,hl⟩)) L.hp_ne.symm,hc⟩
        · exact .inr hc
      have hpos : 0 < L.p_exp * (L.p_exp + 1) := by
        rcases hc with ⟨he,_⟩ | ⟨he,_⟩
        · exact mul_pos he (by linarith)
        · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      refine L.unsigned.theorem_5_3_flat_pos_or_lt_neg1 hflat hK hu hs' hφ' ?_ hc y t ht
      intro z r hr
      have hh := hφ₂' z r hr
      dsimp only at hh
      rw [realSgn_pos_of_pos hpos,one_mul] at hh
      exact hh

private theorem flat_interior (hx : x.NormalStatic)
    (h : x.SpeedLaw F p φ s A) (hflat : IsFlatMetric gN)
    {K : Set M} (hK : IsCompact K)
    (hu : ∀ y, ∀ t ∈ Ioo 0 x.T, ∃ z ∈ K, x.u y t = x.u z t)
    (hs : (∃ X : x.Position, s = X.support) ∨ (φ = fun _ => 1) ∧ s = fun _ => 0)
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, x.σ * deriv φ (s (y,t)) ≤ 0)
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := s (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Q := t * x.u y t + p / (p + 1)
    if -1 < p ∧ p < 0 then Q ≤ 0 else 0 ≤ Q := by
  have shift : ∀ a : ℝ, 0 < a → a < t →
      let Q := (t-a) * x.u y t + p / (p + 1)
      if -1 < p ∧ p < 0 then Q ≤ 0 else 0 ≤ Q := by
    intro a ha hat
    obtain ⟨b,htb,hb⟩ := exists_between ht.2
    have hab := hat.trans htb
    obtain ⟨τ⟩ := TimeClamp.nonempty ha hab.le hb
    have hr : t-a ∈ Ioo 0 (b-a) := ⟨sub_pos.mpr hat,sub_lt_sub_right htb a⟩
    have hsm : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (s ∘ x.slabMap τ) := by
      rcases hs with ⟨X,rfl⟩ | ⟨_,rfl⟩
      · exact (X.staticSlab hx τ hab).support_smooth
      · exact contMDiff_const
    let L := (h.staticSlab hx τ hab).flow hr hsm (.inl hflat)
    have hsup : (∃ X : L.toNormalStaticFlow.Position, L.s_fn = X.support) ∨
        L.φ = fun _ => 1 := by
      rcases hs with ⟨X,hX⟩ | ⟨h1,_⟩
      · exact .inl ⟨X.staticSlab hx τ hab,congrArg (fun f => f ∘ x.slabMap τ) hX⟩
      · exact .inr h1
    have he := flat_bound L hflat hK (fundamental_staticSlab hu hx τ hab) hsup
      (fun z r _ => hφ z _ (τ.mem _)) (fun z r _ => hφ₂ z _ (τ.mem _)) hF y (t-a) hr
    have hval : L.u y (t-a) = x.u y t :=
      (x.staticSlab_u hx τ hab y hr).trans (congrArg (x.u y) (add_sub_cancel a t))
    rw [hval] at he
    exact he
  split
  · next hp =>
      apply nonpos_of_shifted_nonpos ht.1
      intro a ha hat
      exact (ite_eq_left hp).mp (shift a ha hat)
  · next hp =>
      apply nonneg_of_shifted_nonneg ht.1
      intro a ha hat
      exact (ite_eq_right hp).mp (shift a ha hat)

/-- Theorem 5.3 with the signed support function. The inequality reverses
precisely when −1 < p < 0. -/
theorem theorem_5_3 (hx : x.NormalStatic) (X : x.Position)
    (h : x.SpeedLaw F p φ X.support A) (hflat : IsFlatMetric gN)
    {K : Set M} (hK : IsCompact K)
    (hu : ∀ y, ∀ t ∈ Ioo 0 x.T, ∃ z ∈ K, x.u y t = x.u z t)
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, x.σ * deriv φ (X.support (y,t)) ≤ 0)
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := X.support (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Q := t * x.u y t + p / (p + 1)
    if -1 < p ∧ p < 0 then Q ≤ 0 else 0 ≤ Q :=
  flat_interior hx h hflat hK hu (.inl ⟨X,rfl⟩) hφ hφ₂ hF y t ht

/-- Theorem 5.3 with φ = 1 also holds on flat quotients with no global
position vector. -/
theorem theorem_5_3_flat (hx : x.NormalStatic)
    (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) A) (hflat : IsFlatMetric gN)
    {K : Set M} (hK : IsCompact K)
    (hu : ∀ y, ∀ t ∈ Ioo 0 x.T, ∃ z ∈ K, x.u y t = x.u z t)
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Q := t * x.u y t + p / (p + 1)
    if -1 < p ∧ p < 0 then Q ≤ 0 else 0 ≤ Q := by
  refine flat_interior hx h hflat hK hu (.inr ⟨rfl,rfl⟩) ?_ ?_ hF y t ht
  · intro z r _
    simp
  · intro z r _
    simp

end HarnackFlows.InteriorFamily
