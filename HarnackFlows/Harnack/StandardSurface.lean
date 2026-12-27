import HarnackFlows.Harnack.Geometric
import HarnackFlows.Harnack.Standard

/-!
# The hypersurface in the standard parametrization

A smooth change of labels as in §1 determines a family in the sense of
`Hypersurface`. Its two fundamental forms are the pullbacks of the
original forms. We identify the speed and the inverse-form term in (1.3).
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

namespace NormalStaticFlow.StandardParam

variable {fl : NormalStaticFlow I M gN} (P : fl.StandardParam)

def graph (q : M × ℝ) : M × ℝ := (P.φ q.2 q.1, q.2)

variable (hs : ContMDiff (I.prod 𝓘(ℝ)) I ∞ (fun p : M × ℝ => P.φ p.2 p.1))

section
include hs

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N]
theorem graph_smooth : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ P.graph :=
  hs.prodMk contMDiff_snd

theorem graph_space (q : M × ℝ) (v : TangentSpace I q.1) :
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (P.graph) q (v, (0 : ℝ)) =
      (P.dφ q.1 q.2 v, (0 : ℝ)) := by
  rw [P.dφ_apply]
  have hι : HasMFDerivAt I (I.prod 𝓘(ℝ)) (fun y : M => (y, q.2)) q.1
      ((ContinuousLinearMap.id ℝ (TangentSpace I q.1)).prod
        (0 : TangentSpace I q.1 →L[ℝ] TangentSpace 𝓘(ℝ) q.2)) :=
    (hasMFDerivAt_id (I := I) q.1).prodMk (hasMFDerivAt_const q.2 q.1)
  have hsp : HasMFDerivAt I (I.prod 𝓘(ℝ)) (fun y : M => (P.φ q.2 y,q.2)) q.1
      ((mfderiv I I (P.φ q.2) q.1).prod
        (0 : TangentSpace I q.1 →L[ℝ] TangentSpace 𝓘(ℝ) q.2)) :=
    ((P.φ q.2).mdifferentiable (by simp) q.1).hasMFDerivAt.prodMk
    (hasMFDerivAt_const q.2 q.1)
  have hc := HasMFDerivAt.comp (f := fun z : M => (z,q.2)) (g := P.graph) q.1
    ((P.graph_smooth hs q).mdifferentiableAt (by simp)).hasMFDerivAt hι
  exact congrArg (fun A => A v) (hc.mfderiv.symm.trans hsp.mfderiv)

theorem graph_dx (q : M × ℝ) (v : TangentSpace I q.1) :
    mfderiv (I.prod 𝓘(ℝ)) IN (fl.x ∘ P.graph) q (v, (0 : ℝ)) =
      fl.dx (P.graph q) (P.dφ q.1 q.2 v) := by
  have h : MDifferentiableAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (P.graph) q :=
    (P.graph_smooth hs q).mdifferentiableAt (by simp)
  erw [mfderiv_comp_apply q (fl.hx_sm.mdifferentiable (by simp) _) h, P.graph_space hs q v]
  rfl

theorem graph_Dx (q : M × ℝ) (v : TangentSpace I q.1) :
    gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) (fl.x ∘ P.graph)
      (fun z => fl.ν (P.graph z)) q (v, (0 : ℝ)) =
      fl.Dx fl.ν (P.graph q) (P.dφ q.1 q.2 v) := by
  have h : MDifferentiableAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (P.graph) q :=
    (P.graph_smooth hs q).mdifferentiableAt (by simp)
  have hν := mdifferentiableAt_sectionCoord fl.x fl.ν
    (fl.hν_sm.mdifferentiable (by simp) (P.graph q))
    (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (fl.x (P.graph q)))
  erw [gN.leviCivitaConnection.alongMap_comp (f := fl.x) (V := fl.ν) (g := P.graph) h
      (fl.hx_sm.mdifferentiable (by simp) _) hν,
    ContinuousLinearMap.comp_apply, P.graph_space hs q v]
  rfl
end

variable (hc : Module.finrank ℝ EN = Module.finrank ℝ E + 1)

/-- The standard motion, including its induced data. -/
def surface : Hypersurface I M gN where
  codim := hc
  T := fl.T
  hT := fl.hT
  σ := fl.σ
  hσ := fl.hσ
  x := fl.x ∘ P.graph
  hx_sm q _ := (fl.hx_sm.comp (P.graph_smooth hs)) q
  ν q := fl.ν (P.graph q)
  hν_sm q _ := (fl.hν_sm.comp (P.graph_smooth hs)) q
  hν_unit q ht := fl.hν_unit (P.graph q) ht
  hν_orth q ht v := by
    erw [P.graph_dx hs]
    exact fl.hν_orth (P.graph q) ht _
  spacelike q ht v hv := by
    erw [P.graph_dx hs]
    exact lt_of_lt_of_eq (fl.hg_pos q.2 ht (P.φ q.2 q.1) (P.dφ q.1 q.2 v)
      ((map_ne_zero_iff _ (P.dφ q.1 q.2).injective).mpr hv))
      (fl.hgMetric_eq q.2 ht _ _ _)
  hh_pos q ht v hv := by
    erw [P.graph_dx hs,P.graph_Dx hs]
    exact fl.hh_pos (P.graph q) ht (P.dφ q.1 q.2 v)
      ((map_ne_zero_iff _ (P.dφ q.1 q.2).injective).mpr hv)

section
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N]

theorem surface_first (q : M × ℝ) (ht : q.2 ∈ Ioo 0 fl.T)
    (v w : TangentSpace I q.1) :
    (P.surface hs hc).first q v w =
      fl.gMetric q.2 ht (P.φ q.2 q.1) (P.dφ q.1 q.2 v) (P.dφ q.1 q.2 w) := by
  rw [fl.hgMetric_eq]
  exact congrArg₂ (fun u z => gN (fl.x (P.graph q)) u z) (P.graph_dx hs q v) (P.graph_dx hs q w)

theorem surface_second (q : M × ℝ) (v w : TangentSpace I q.1) :
    (P.surface hs hc).second q v w = P.h q.1 q.2 v w :=
  congrArg₂ (fun u z => gN (fl.x (P.graph q)) u z) (P.graph_Dx hs q v) (P.graph_dx hs q w)

end

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem surface_W (q : M × ℝ) (ht : q.2 ∈ Ioo 0 fl.T) (v : TangentSpace I q.1) :
    P.dφ q.1 q.2 ((P.surface hs hc).W q v) =
      fl.W (P.graph q) (P.dφ q.1 q.2 v) := by
  apply fl.g_eq_of_eq_all (p := P.graph q) ht
  intro w
  obtain ⟨w,rfl⟩ := (P.dφ q.1 q.2).surjective w
  exact (P.surface_first hs hc q ht _ _).symm.trans <|
    ((P.surface hs hc).first_W (q := q) ht v w).trans <|
      (P.surface_second hs hc q v w).trans <| (fl.g_W_eq_h (p := P.graph q) ht _ _).symm

section
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N]

theorem surface_velocity (q : M × ℝ) (ht : q.2 ∈ Ioo 0 fl.T) :
    (P.surface hs hc).velocity q = (-fl.σ * P.f q.1 q.2) • P.ν q.1 q.2 := by
  refine Eq.trans ?_ (P.velocity q.1 ht)
  let F := fl.x ∘ P.graph
  have hd := ((fl.hx_sm.comp (P.graph_smooth hs)) q).mdifferentiableAt (by simp)
  have hι := (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := I) q.1 q.2).prodMk
    (hasMFDerivAt_id (I := 𝓘(ℝ)) q.2)
  have he := (HasMFDerivAt.comp (f := fun t => (q.1,t)) (g := F) q.2 hd.hasMFDerivAt hι).mfderiv
  unfold curveVelocity curveVelocityWithin
  rw [mfderivWithin_univ]
  exact (congrArg (fun B => B (1 : ℝ)) he).symm

theorem surface_f (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T) :
    (P.surface hs hc).f y t = P.f y t :=
  (P.surface hs hc).speed_eq (q := (y,t)) ht (P.surface_velocity hs hc (y,t) ht)

end

omit [BoundarylessManifold I M] in
theorem surface_gradient (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T) :
    (P.surface hs hc).gradientTerm y t = P.b y ht (P.df y t) (P.df y t) := by
  let D := P.surface hs hc
  have he : (fun z => D.f z t) = fun z => P.f z t := funext fun z => P.surface_f hs hc z ht
  have hg (w : TangentSpace I y) : D.second (y,t) (D.V y t) w = P.df y t w := by
    have hu := D.V_gradient (q := (y,t)) ht w
    rw [he] at hu
    exact hu
  let w := P.sharp y ht (P.df y t)
  exact (hg (D.V y t)).trans <| (P.h_sharp y ht (P.df y t) (D.V y t)).symm.trans <|
    (P.surface_second hs hc (y,t) w (D.V y t)).symm.trans <|
      (D.second_symm (p := (y,t)) ht w (D.V y t)).trans (hg w)

omit [BoundarylessManifold I M] in
theorem surface_ratio (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T) :
    (P.surface hs hc).ratio y t = P.ratio y ht := by
  have he : (P.surface hs hc).f y =ᶠ[𝓝 t] P.f y :=
    by filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz using P.surface_f hs hc y hz
  rw [Hypersurface.ratio, he.deriv_eq, he.eq_of_nhds, P.surface_gradient hs hc y ht]
  rfl

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem surface_law {n : ℕ} {F : OperatorCurvatureFn n (posCone n)} {p : ℝ}
    {φ : ℝ → ℝ} {a : M × ℝ → ℝ} {B : ParallelWeight gN}
    (h : fl.SpeedLaw F p φ a B) (A : UnitWeight gN)
    (hA : ∀ y, ∀ t ∈ Ioo 0 fl.T,
      fl.normalWeight B t y = A.value ⟨fl.x (y,t),fl.ν (y,t)⟩) :
    (P.surface hs hc).CurvatureFlow F p φ (a ∘ P.graph) A where
  dimension := h.dimension
  pos := h.pos
  mono := h.mono
  hom := h.hom
  ne := h.ne
  smooth q ht := h.smooth (P.graph q) ht
  support_pos q ht := h.support_pos (P.graph q) ht
  equation := by
    intro q ht e κ ho hw
    let B' := e.map (P.dφ q.1 q.2).toLinearEquiv
    have hB (i : Fin n) : B' i = P.dφ q.1 q.2 (e i) := by
      unfold B'
      rw [Module.Basis.map_apply]
      rfl
    have hg (i j : Fin n) :
        fl.gMetric q.2 ht (P.φ q.2 q.1) (B' i) (B' j) = if i = j then 1 else 0 := by
      rw [hB,hB,← P.surface_first hs hc q ht]
      exact ho i j
    have hW (i : Fin n) : fl.W (P.φ q.2 q.1,q.2) (B' i) = κ i • B' i := by
      rw [hB]
      exact (P.surface_W hs hc q ht (e i)).symm.trans <|
        (congrArg (P.dφ q.1 q.2) (hw i)).trans (map_smul (P.dφ q.1 q.2) _ _)
    have he := h.equation (P.φ q.2 q.1) q.2 ht B' κ hg hW
    rw [hA _ _ ht] at he
    rw [P.surface_velocity hs hc q ht,f,he]
    rfl

end NormalStaticFlow.StandardParam

end HarnackFlows
