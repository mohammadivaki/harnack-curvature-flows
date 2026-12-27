import HarnackFlows.Harnack.Relabel

/-!
# Curvature powers in the original parametrization

We transfer Assumption 2.13 from the prescribed solution of (1.2) to (1.1).
The differential of the label map carries orthonormal principal frames to
orthonormal principal frames. The chain rule in (1.3) then gives the
Harnack inequality for the original speed at fixed labels.
-/

open Bundle Filter Set Topology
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
  {n : ℕ} (x : SpacelikeFamily I M gN)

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

variable {x} {F : OperatorCurvatureFn n (posCone n)} {p : ℝ}
  {φ : ℝ → ℝ} {a : M × ℝ → ℝ} {A : ParallelWeight gN}

section
variable [x.CompleteLabels]

omit [T2Space N] in
/-- Pullback of the second fundamental form. -/
theorem h_back (s : ℝ) (hx : x.Standard) (q : M × ℝ) (v w : TangentSpace I q.1) :
    (x.asNormal s hx).h q v w =
      x.h (x.backGraph s q) (x.dBackLabels s q.1 q.2 v) (x.dBackLabels s q.1 q.2 w) := by
  change gN ((x.x ∘ x.backGraph s) q)
    (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) (x.x ∘ x.backGraph s)
      (fun z => x.ν (x.backGraph s z)) q (v, (0 : ℝ)))
    (mfderiv (I.prod 𝓘(ℝ)) IN (x.x ∘ x.backGraph s) q (w, (0 : ℝ))) = _
  erw [x.back_Dx s q v, x.back_dx s q w]
  rfl

omit [T2Space N] in
/-- The scalar factors are evaluated at the same point and normal. The
differential of the diffeomorphism conjugates the two Weingarten operators. -/
theorem SpeedLaw.asNormal (h : x.SpeedLaw F p φ a A) (s : ℝ) (hx : x.Standard) :
    (x.asNormal s hx).SpeedLaw F p φ (a ∘ x.backGraph s) A where
  dimension := h.dimension
  pos := h.pos
  mono := h.mono
  hom := h.hom
  ne := h.ne
  smooth := fun q hq => h.smooth (x.backGraph s q) hq
  support_pos := fun q hq => h.support_pos (x.backGraph s q) hq
  weight_pos := fun y t ht => h.weight_pos (x.backLabels s t y) t ht
  equation := by
    intro y t ht e κ ho hw
    let B := e.map (x.dBackLabels s y t).toLinearEquiv
    have hB (i : Fin n) : B i = x.dBackLabels s y t (e i) := by
      rw [show B = e.map (x.dBackLabels s y t).toLinearEquiv from rfl, Module.Basis.map_apply]
      rfl
    apply h.equation (x.backLabels s t y) t ht B κ
    · intro i j
      rw [hB, hB]
      exact ho i j
    · intro i
      rw [hB]
      exact (x.shape_back s hx (y,t) (e i)).symm.trans <|
        (congrArg (x.dBackLabels s y t) (hw i)).trans (map_smul (x.dBackLabels s y t) _ _)

end

/-- Theorem 1.7 for the given motion in (1.2), with the correction
`b(df,df) = h(V,V)` from (1.3). -/
theorem theorem_1_7 [CompactSpace M] (hx : x.Standard)
    (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) A) (hc : HasConstSectCurv gN 1)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hσ : x.σ = 1 ∨ (x.σ = -1 ∧ ∀ y, ∀ t, ∀ ht : t ∈ Ioo 0 x.T, ∀ v : TangentSpace I y,
      x.h (y,t) v v ≤ x.gMetric t ht y v v))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    0 ≤ deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) +
      p / ((p + 1) * t) * x.f y t := by
  let L := (h.asNormal t hx).flow ht contMDiff_const (.inr ⟨rfl, hc⟩)
  obtain ⟨z, rfl⟩ := (x.backLabels t t).surjective y
  have H : 0 ≤ deriv ((x.asNormal t hx).f z) t +
      p / ((p + 1) * t) * x.f (x.backLabels t t z) t := by
    rcases hσ with hr | ⟨hl, hk⟩
    · exact L.theorem_1_7_i_speed_form hc hr hp hp₁ rfl hF z t ht
    · have hκ (v : M) (r : ℝ) (hr : r ∈ Ioo 0 x.T) (w : TangentSpace I v) :
          (x.asNormal t hx).h (v,r) w w ≤ (x.asNormal t hx).gMetric r hr v w w := by
        rw [h_back t hx]
        exact hk (x.backLabels t r v) r hr (x.dBackLabels t v r w)
      exact L.theorem_1_7_ii_speed_form hc hl hp hp₁ rfl hF hκ z t ht
  rw [x.speed_back t hx z ht] at H
  exact H

end HarnackFlows.SpacelikeFamily
