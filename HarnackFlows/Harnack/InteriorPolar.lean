import HarnackFlows.Geometry.Interior
import HarnackFlows.Harnack.Pseudo

/-!
# Pseudo-Harnack inequalities on an open time interval

Write Z = ι ∘ P.x for the polar immersion in a unit quadric and X for
its normal, viewed in the ambient vector space. Both immersions are
smooth only on the open time interval. On an interior slab, compose
both with the same change of time, so that the original principal
curvatures and the expansion rate are evaluated at the same time.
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
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The polar family of §4 in a unit quadric. The Gauss formula belongs
to the ambient immersion ι and applies to vector fields along any smooth
map into the quadric. -/
structure InteriorPolarPair (P : InteriorFamily I M gN) (A : Type*) [NormedAddCommGroup A]
    [NormedSpace ℝ A] where
  τ : ℝ
  hτ : τ ^ 2 = 1
  B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ
  ι : N → A
  hι : ContMDiff IN 𝓘(ℝ,A) ∞ ι
  unit : ∀ z, B (ι z) (ι z) = τ
  orthogonal : ∀ z u, B (mvfderiv IN ι z u) (ι z) = 0
  isometry : ∀ z u v, B (mvfderiv IN ι z u) (mvfderiv IN ι z v) = gN z u v
  gauss : ∀ (z : M × ℝ → N), ContMDiff (I.prod 𝓘(ℝ)) IN ∞ z →
    ∀ (Y : ∀ q : M × ℝ, TangentSpace IN (z q)),
      ContMDiff (I.prod 𝓘(ℝ)) IN.tangent ∞ (fun q => TotalSpace.mk' EN (z q) (Y q)) →
      ∀ (q : M × ℝ) (w : TangentSpace (I.prod 𝓘(ℝ)) q),
        mvfderiv (I.prod 𝓘(ℝ)) (fun r => mvfderiv IN ι (z r) (Y r)) q w =
          mvfderiv IN ι (z q) (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) z Y q w) -
            (τ * gN (z q) (Y q) (mfderiv (I.prod 𝓘(ℝ)) IN z q w)) • ι (z q)
  X : M × ℝ → A
  hX : ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T → ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,A) ∞ X q
  normal : ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T → mvfderiv IN ι (P.x q) (P.ν q) = X q

namespace InteriorPolarPair

variable {P : InteriorFamily I M gN} (D : InteriorPolarPair P A)
  {n : ℕ} {F : OperatorCurvatureFn n (posCone n)} {p : ℝ}

/-- The polar position in the ambient vector space. -/
def Z : M × ℝ → A := D.ι ∘ P.x

/-- The standard motion (4.3) with signed speed −P.f and original normal Z of squared length τ. -/
def Evolves : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T →
    mvfderiv (I.prod 𝓘(ℝ)) D.X q (dtField I q) = (D.τ * P.f q.1 q.2) • D.Z q

def dX (q : M × ℝ) (v : TangentSpace I q.1) : A :=
  mvfderiv (I.prod 𝓘(ℝ)) D.X q (v, (0 : ℝ))

def dZ (q : M × ℝ) (v : TangentSpace I q.1) : A :=
  mvfderiv (I.prod 𝓘(ℝ)) D.Z q (v, (0 : ℝ))

/-- Evaluate the speed in a principal frame of the original immersion.
Here P.f is the positive expansion rate. -/
def HasSpeed (F : OperatorCurvatureFn n (posCone n)) (p : ℝ) : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T →
    ∀ (e : Module.Basis (Fin n) ℝ (TangentSpace I q.1)) (κ : Fin n → ℝ), κ ∈ posCone n →
      (∀ i, D.dZ q (e i) = κ i • D.dX q (e i)) → P.f q.1 q.2 = F.Φ κ ^ p

/-- The weaker, non-strict bound suffices in the hyperbolic case. -/
def Horoconvex : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T → ∀ v : TangentSpace I q.1, v ≠ 0 →
    ∀ k : ℝ, D.dZ q v = k • D.dX q v → 1 ≤ k

section Slab

variable {a b : ℝ} (θ : TimeClamp 0 a b P.T) (hab : a < b)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N]

/-- Restrict both members of the polar pair using the same clock. -/
def onSlab : PolarPair (P.onSlab θ hab) A where
  τ := D.τ
  hτ := D.hτ
  B := D.B
  X := D.X ∘ P.slabMap θ
  Z := D.ι ∘ (P.onSlab θ hab).x
  J := fun q => (mvfderiv IN D.ι ((P.onSlab θ hab).x q)).toLinearMap
  hX := fun q => (D.hX (P.slabMap θ q) (θ.mem _)).comp q (P.slabMap_smooth θ q)
  hZ := D.hι.comp (P.onSlab θ hab).hx_sm
  unit := fun _ _ => D.unit _
  normal := fun q _ => D.normal (P.slabMap θ q) (θ.mem _)
  orthogonal := fun _ _ => D.orthogonal _
  isometry := fun _ _ => D.isometry _
  tangent := fun q _ w => mvfderiv_comp_apply q (D.hι.mdifferentiable (by simp) _)
    ((P.onSlab θ hab).hx_sm.mdifferentiable (by simp) q) w
  gauss := fun Y hY q _ => D.gauss _ (P.onSlab θ hab).hx_sm Y hY q

theorem onSlab_dX (q : M × ℝ) (v : TangentSpace I q.1) :
    (D.onSlab θ hab).dX q v = D.dX (P.slabMap θ q) v := by
  have hd := (D.hX (P.slabMap θ q) (θ.mem _)).mdifferentiableAt (by simp)
  have hc := (P.slabMap_smooth θ q).mdifferentiableAt (by simp)
  change mvfderiv (I.prod 𝓘(ℝ)) (D.X ∘ P.slabMap θ) q (v, (0 : ℝ)) = _
  erw [mvfderiv_comp_apply q hd hc, P.slabMap_space θ q v]
  rfl

theorem onSlab_dZ (q : M × ℝ) (v : TangentSpace I q.1) :
    (D.onSlab θ hab).dZ q v = D.dZ (P.slabMap θ q) v := by
  have hd : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,A) D.Z (P.slabMap θ q) :=
    (D.hι.mdifferentiable (by simp) _).comp _ ((P.hx_sm _ (θ.mem _)).mdifferentiableAt (by simp))
  have hc := (P.slabMap_smooth θ q).mdifferentiableAt (by simp)
  change mvfderiv (I.prod 𝓘(ℝ)) (D.Z ∘ P.slabMap θ) q (v, (0 : ℝ)) = _
  erw [mvfderiv_comp_apply q hd hc, P.slabMap_space θ q v]
  rfl

theorem evolves_onSlab (he : D.Evolves) : (D.onSlab θ hab).Evolves := by
  intro q hq
  have hd := (D.hX (P.slabMap θ q) (θ.mem _)).mdifferentiableAt (by simp)
  have hc := (P.slabMap_smooth θ q).mdifferentiableAt (by simp)
  change mvfderiv (I.prod 𝓘(ℝ)) (D.X ∘ P.slabMap θ) q (dtField I q) = _
  erw [mvfderiv_comp_apply q hd hc, P.slabMap_time θ (q := q) ⟨hq.1.le, hq.2.le⟩]
  exact he (P.slabMap θ q) (θ.mem _)

theorem speed_onSlab (hsp : D.HasSpeed F p) : (D.onSlab θ hab).HasSpeed F p := by
  intro q _ e κ hk h
  apply hsp (P.slabMap θ q) (θ.mem _) e κ hk
  intro i
  have hi := h i
  rw [D.onSlab_dX, D.onSlab_dZ] at hi
  exact hi

theorem horoconvex_onSlab (hh : D.Horoconvex) : (D.onSlab θ hab).Horoconvex := by
  intro q _ v hv k hk
  rw [D.onSlab_dX, D.onSlab_dZ] at hk
  exact hh (P.slabMap θ q) (θ.mem _) v hv k hk

end Slab

/-- Theorem 1.9 in the two ambient signatures, with P.f = F^p.
The negative of P.f is the signed speed of (4.3). -/
theorem theorem_1_9 [CompactSpace M] (he : D.Evolves) (hsp : D.HasSpeed F p)
    (hF : InverseConvexSpeed F) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hc : HasConstSectCurv gN 1) (hs : P.σ = 1 ∨ (P.σ = -1 ∧ D.Horoconvex))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 P.T) :
    0 ≤ deriv (P.f y) t + (p / ((p - 1) * t)) * P.f y t := by
  have hr (s : ℝ) : -p / ((-p + 1) * s) = p / ((p - 1) * s) := by
    rw [show -p + 1 = -(p - 1) by ring, neg_mul, neg_div_neg_eq]
  rw [← hr]
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  refine speed_estimate_limit (p := -p) ht.1 (isClosed_Ici (a := 0)) ?_
  intro a ha
  have hab := ha.2.trans htb
  obtain ⟨θ⟩ := TimeClamp.nonempty ha.1 hab.le hb
  have hs' : (P.onSlab θ hab).σ = 1 ∨
      ((P.onSlab θ hab).σ = -1 ∧ (D.onSlab θ hab).Horoconvex) :=
    hs.imp id fun h => ⟨h.1, D.horoconvex_onSlab θ hab h.2⟩
  have hm : t - a ∈ Ioo 0 (b - a) := ⟨sub_pos.mpr ha.2, sub_lt_sub_right htb a⟩
  have h := (D.onSlab θ hab).theorem_1_9 (D.evolves_onSlab θ hab he)
    (D.speed_onSlab θ hab hsp) hF hn hp₁ hp hc hs' y (t - a) hm
  have hmc : t - a ∈ Icc 0 (b - a) := ⟨hm.1.le, hm.2.le⟩
  rw [P.onSlab_deriv θ hab y hmc, P.onSlab_f θ hab y hmc, add_sub_cancel, ← hr] at h
  exact h

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
private theorem weighted_speed {a : ℝ} (y : M) {t : ℝ} (ht : t ∈ Ioo 0 P.T)
    (h : 0 ≤ deriv (P.f y) t + (a / t) * P.f y t) :
    deriv (fun s => -P.f y s * s ^ a) t ≤ 0 := by
  have hf : DifferentiableAt ℝ (P.f y) t := by
    have hh := ((P.hf_sm (y,t) ht).mdifferentiableAt (by simp)).comp t
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    exact mdifferentiableAt_iff_differentiableAt.mp hh
  have hpow := Real.hasDerivAt_rpow_const (x := t) (p := a) (Or.inl ht.1.ne')
  refine le_trans (le_of_eq (hf.hasDerivAt.neg.mul hpow).deriv) ?_
  rw [Real.rpow_sub_one ht.1.ne', Pi.neg_apply]
  have hh := mul_nonneg h (Real.rpow_pos_of_pos ht.1 a).le
  apply le_of_eq_of_le _ (neg_nonpos.mpr hh)
  ring

theorem theorem_5_6 [CompactSpace M] (he : D.Evolves) (hsp : D.HasSpeed F p)
    (hF : InverseConvexSpeed F) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hc : HasConstSectCurv gN 1) (hs : P.σ = 1)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 P.T) :
    deriv (fun s => -P.f y s * s ^ (p / (p - 1))) t ≤ 0 := by
  apply weighted_speed y ht
  rw [div_div]
  exact D.theorem_1_9 he hsp hF hn hp₁ hp hc (Or.inl hs) y t ht

theorem theorem_5_9 [CompactSpace M] (he : D.Evolves) (hsp : D.HasSpeed F p)
    (hF : InverseConvexSpeed F) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hc : HasConstSectCurv gN 1) (hs : P.σ = -1) (hh : D.Horoconvex)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 P.T) :
    deriv (fun s => -P.f y s * s ^ (p / (p - 1))) t ≤ 0 := by
  apply weighted_speed y ht
  rw [div_div]
  exact D.theorem_1_9 he hsp hF hn hp₁ hp hc (Or.inr ⟨hs, hh⟩) y t ht

end InteriorPolarPair
end HarnackFlows
