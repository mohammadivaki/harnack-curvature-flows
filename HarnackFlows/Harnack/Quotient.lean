import HarnackFlows.Harnack.Cover

/-!
# The intrinsic inequality on the quotient

We push the standard frame forward by the projection. The determinant
computed in that frame is independent of the lift, by equivariance of
the labels and the Gauss curvature speed. Local sections then give the
spatial chain rule for this scalar on the base.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)} {D : Set M}
  {x : NormalStaticFlow I M gN} {fl : CurvatureSpeedFlow I M gN 3}

  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {pr : M → B} {t : ℝ}

/-- The cover estimate with the uniqueness hypothesis on the base alone. -/
theorem eq_6_1_detSpeed_of_initial_quotient (x : NormalStaticFlow I M gN)
    (hn : Module.finrank ℝ E = 3) (hflat : IsFlatMetric gN) (hσ : x.σ = -1)
    (hspeed : ∀ y : M, ∀ t ∈ Ioo 0 x.T, x.f y t = gaussCurvature x y t)
    (d : CoverData x Γ D)
    (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))
    (hg : RegularMetric g x.T) (hx : IsCrossCurvatureFlow g x.T)
    (hi : ∀ t ∈ Ico 0 x.T, InvariantMetric Γ (g t))
    (p : DeckProjection Γ IB pr)
    {b₀ : ContMDiffNondegenerateMetric (I := IB) (M := B)}
    (hiso : (g 0).IsLocalIsometry b₀ pr) (hu : XCFUniqueness b₀ x.T)
    (h₀ : ∀ (z : M) (v w : TangentSpace I z), g 0 z v w =
      gN (x.x (z,0)) (x.dx (z,0) v) (x.dx (z,0) w))
    {t : ℝ} (z : M) (ht : t ∈ Ioo 0 x.T) :
    let L := coverLabels (ofDetSpeed x hn hflat hspeed) d
    0 ≤ deriv (L.intrinsicSpeed g z) t -
        1 / L.intrinsicSpeed g z t * contract (einstein (g t) (L.basis z ht))
          (fun i => mvfderiv I (fun q => L.intrinsicSpeed g q t) z (L.basis z ht i)) +
      3 / (4 * t) * L.intrinsicSpeed g z t :=
  eq_6_1_detSpeed_of_initial_cover x hn hflat hσ hspeed d g hg hx hi
    (p.invariant_uniqueness hiso hu) h₀ z ht

namespace DeckProjection

variable (p : DeckProjection Γ IB pr)

/-- The initial metric lifted from the base. -/
def liftMetric (b : ContMDiffNondegenerateMetric (I := IB) (M := B))
    (hb : ∀ y v, v ≠ 0 → 0 < b y v v) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection := ⟨fun z =>
    (ContinuousLinearMap.precomp ℝ (mfderiv I IB pr z)).comp
      ((b (pr z)).comp (mfderiv I IB pr z)), fun z =>
    contMDiffAt_bilinearForm_pullback (n := ∞) (b := b) (f := pr)
      (b.contMDiff _) ((p.smooth.contMDiff z).of_le (by simp))⟩
  symm _ := ⟨fun _ _ => b.apply_comm _ _ _⟩
  nondegenerate z := by
    have hpos (v : TangentSpace I z) (hv : v ≠ 0) :
        0 < b (pr z) (mfderiv I IB pr z v) (mfderiv I IB pr z v) :=
      hb _ _ (fun h => hv ((p.smooth.isInvertible_mfderiv (by simp) z).injective
        (h.trans (map_zero _).symm)))
    constructor <;> intro v h <;> by_contra hv <;> exact (hpos v hv).ne' (h v)

include p in
omit [BoundarylessManifold I M] in
/-- An invariant solution projects to the given solution on the base, by
uniqueness there and agreement at time zero. -/
theorem projection_of_initial {T : ℝ}
    (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))
    (hg : RegularMetric g T) (hx : IsCrossCurvatureFlow g T)
    (hi : ∀ t ∈ Ico 0 T, InvariantMetric Γ (g t))
    (b : ℝ → ContMDiffNondegenerateMetric (I := IB) (M := B))
    (hb : RegularMetric b T) (hc : IsCrossCurvatureFlow b T)
    (hiso : (g 0).IsLocalIsometry (b 0) pr) (hu : XCFUniqueness (b 0) T)
    (s : ℝ) (hs : s ∈ Ioo 0 T) : (g s).IsLocalIsometry (b s) pr := by
  let c := fun t => if ht : t ∈ Ioo 0 T then
    p.descend (hi t ⟨ht.1.le,ht.2⟩) (hg.positive t ⟨ht.1.le,ht.2⟩) else b 0
  have e : c 0 = b 0 := by simp [c]
  have iso (t : ℝ) (ht : t ∈ Ico 0 T) : (g t).IsLocalIsometry (c t) pr := by
    rcases ht.1.eq_or_lt with he | he
    · rw [← he, e]
      exact hiso
    · simp only [c, dite_eq_left (show t ∈ Ioo 0 T from ⟨he, ht.2⟩)]
      exact p.descend_isometry _ _
  rw [hu b c hb (p.regular hg iso) hc (p.xcf hx iso) rfl e hs]
  exact iso s ⟨hs.1.le, hs.2⟩

end DeckProjection

namespace StandardLabels

variable (L : StandardLabels fl) (p : DeckProjection Γ IB pr)
    (b : ℝ → ContMDiffNondegenerateMetric (I := IB) (M := B))

/-- The standard basis projected from one chosen lift. -/
def quotientBasis (y : B) (ht : t ∈ Ioo 0 fl.T) :
    Module.Basis (Fin 3) ℝ (TangentSpace IB y) :=
  let z := surjInv p.onto y
  (L.basis z ht).map ((p.smooth z).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv

omit [BoundarylessManifold I M] [FiniteDimensional ℝ EB] [T2Space B] [IsManifold IB ∞ B] in
theorem quotientBasis_apply (y : B) (ht : t ∈ Ioo 0 fl.T) (i : Fin 3) :
    L.quotientBasis p y ht i =
      mfderiv I IB pr (surjInv p.onto y) (L.basis (surjInv p.onto y) ht i) := by
  rfl

/-- The intrinsic scalar on the base in the projected frame. -/
def quotientSpeed (y : B) (s : ℝ) : ℝ :=
  if hs : s ∈ Ioo 0 fl.T then Real.sqrt (einstein (b s) (L.quotientBasis p y hs)).det else 0

omit [BoundarylessManifold I M] in
private theorem projected_einstein {z : M} {y : B} (hy : pr z = y)
    {G : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {C : ContMDiffNondegenerateMetric (I := IB) (M := B)}
    (hi : G.IsLocalIsometry C pr)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I z))
    (e' : Module.Basis (Fin 3) ℝ (TangentSpace IB y))
    (he : ∀ i, e' i = mfderiv I IB pr z (e i)) :
    einstein C e' = einstein G e := by
  subst y
  have hr : ricci G e = ricci C e' := by
    ext k l
    simp only [ricci, nondegRm_localIsometry hi, he]
  ext k l
  simp only [einstein, hr, ← hi.apply_mfderiv, he]

end StandardLabels

namespace CoverData

variable (d : CoverData fl.toNormalStaticFlow Γ D)
  (p : DeckProjection Γ IB pr)
  (b : ℝ → ContMDiffNondegenerateMetric (I := IB) (M := B))
  (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The descended scalar pulls back to the Gauss curvature speed at
every lift. In particular the choice of lift need not vary smoothly. -/
theorem quotientSpeed_eq (h : IsGaussFlow fl)
    (hi : ∀ s ∈ Ioo 0 fl.T, ((coverLabels fl d).induced g₀ s).IsLocalIsometry (b s) pr)
    {y : B} {z : M} (hy : pr z = y) :
    (coverLabels fl d).quotientSpeed p b y = (coverLabels fl d).speed z := by
  let L := coverLabels fl d
  let u := surjInv p.onto y
  have hu : pr u = y := surjInv_eq p.onto y
  obtain ⟨A,hA,hz,_⟩ := p.orbit z u (hy.trans hu.symm)
  funext s
  by_cases hs : s ∈ Ioo 0 fl.T
  · have he := StandardLabels.projected_einstein hu (hi s hs) (L.basis u hs)
      (L.quotientBasis p y hs) (L.quotientBasis_apply p y hs)
    change L.quotientSpeed p b y s = L.speed z s
    rw [StandardLabels.quotientSpeed, dite_eq_left hs, he, L.einstein_induced_basis]
    have hval := einsteinSpeed_eq h (L.Φ s u) hs
    rw [einsteinSpeed, dite_eq_left hs] at hval
    rw [hval, StandardLabels.speed, einsteinSpeed_eq h _ hs, ← hz]
    exact (congrArg (fun w => fl.f w s) (d.commutes hA s z)).trans
      ((d.preserves A hA).speed s hs _)
  · simp [StandardLabels.quotientSpeed, StandardLabels.speed, einsteinSpeed, hs]

include p in
omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ EB] [T2Space B] [IsManifold IB ∞ B] in
private theorem projected_grad {z : M} {y : B} (hy : pr z = y)
    (U : B → ℝ) (V : M → ℝ) (he : U ∘ pr = V)
    (hd : MDifferentiable I 𝓘(ℝ) V) (v : TangentSpace I z) :
    mvfderiv IB U y (mfderiv I IB pr z v) = mvfderiv I V z v := by
  subst y
  subst V
  have h : MDifferentiableAt IB 𝓘(ℝ) U (pr z) := by
    refine ((hd _).comp (pr z)
      ((p.smooth z).contMDiffAt_localInverse.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [(p.smooth z).localInverse_eventuallyEq_right] with u hu
    exact congrArg U hu.symm
  rw [mvfderiv_comp_apply z h ((p.smooth z).mdifferentiableAt (by simp))]

/-- Equation (6.1) after projecting the orthonormal frame, including the
spatial derivative of the scalar on the base itself. -/
theorem eq_6_1_base (h : IsGaussFlow fl)
    (hi : ∀ s ∈ Ioo 0 fl.T, ((coverLabels fl d).induced g₀ s).IsLocalIsometry (b s) pr)
    (y : B) (ht : t ∈ Ioo 0 fl.T) :
    let L := coverLabels fl d
    IsOrthonormal (b t) (L.quotientBasis p y ht) ∧
    0 ≤ deriv (L.quotientSpeed p b y) t -
        1 / L.quotientSpeed p b y t * contract (einstein (b t) (L.quotientBasis p y ht))
          (fun i => mvfderiv IB (fun q => L.quotientSpeed p b q t) y (L.quotientBasis p y ht i)) +
      3 / (4 * t) * L.quotientSpeed p b y t := by
  intro L
  let z := surjInv p.onto y
  have hy : pr z = y := surjInv_eq p.onto y
  have he := L.quotientBasis_apply p y ht
  constructor
  · have hs := L.smoothInterior d.smooth
    have ho := L.basis_orthonormal _ hs (L.induced_realizes g₀ hs) z ht
    intro i j
    have hpair := (hi t ht).apply_mfderiv z (L.basis z ht i) (L.basis z ht j)
    rw [hy] at hpair
    rw [he i, he j]
    exact hpair.trans (ho i j)
  have heins := StandardLabels.projected_einstein hy (hi t ht) (L.basis z ht)
    (L.quotientBasis p y ht) he
  have hc : (fun q => L.quotientSpeed p b q t) ∘ pr = fun q => L.speed q t :=
    funext fun q => congrFun (d.quotientSpeed_eq p b g₀ h hi (z := q) rfl) t
  have hd : MDifferentiable I 𝓘(ℝ) (fun q => L.speed q t) := by
    have heq : (fun q => L.speed q t) = (fun q => fl.f q t) ∘ L.Φ t :=
      funext fun _ => einsteinSpeed_eq h _ ht
    rw [heq]
    exact ((fl.hf_sm.comp (contMDiff_id.prodMk contMDiff_const)).comp
      (L.Φ t).contMDiff).mdifferentiable (by simp)
  have hgrad (i : Fin 3) : mvfderiv IB (fun q => L.quotientSpeed p b q t) y
      (L.quotientBasis p y ht i) = mvfderiv I (fun q => L.speed q t) z (L.frame z ht i) := by
    rw [he i]
    exact (projected_grad p hy _ _ hc hd (L.basis z ht i)).trans
      (congrArg _ (L.basis_apply z ht i))
  rw [funext hgrad, heins, L.einstein_induced_basis, d.quotientSpeed_eq p b g₀ h hi hy]
  exact eq_6_1 h L d.compact d.representatives.fundamental z ht

end CoverData

/-- Equation (6.1) at every point of the base. The initial immersion
induces the lift of the initial metric. The extrinsic Gauss curvature
flow and uniqueness of intrinsic XCF on the base are inputs. No solution
of XCF on the cover is prescribed. -/
theorem eq_6_1_detSpeed_on_base (x : NormalStaticFlow I M gN)
    (hn : Module.finrank ℝ E = 3) (hflat : IsFlatMetric gN) (hσ : x.σ = -1)
    (hspeed : ∀ y : M, ∀ t ∈ Ioo 0 x.T, x.f y t = gaussCurvature x y t)
    (d : CoverData x Γ D) (p : DeckProjection Γ IB pr)
    (hdeck : ∀ A ∈ Γ, pr ∘ A = pr)
    (b : ℝ → ContMDiffNondegenerateMetric (I := IB) (M := B))
    (hb : RegularMetric b x.T) (hc : IsCrossCurvatureFlow b x.T)
    (hu : XCFUniqueness (b 0) x.T)
    (h₀ : ∀ (z : M) (v w : TangentSpace I z),
      b 0 (pr z) (mfderiv I IB pr z v) (mfderiv I IB pr z w) =
        gN (x.x (z,0)) (x.dx (z,0) v) (x.dx (z,0) w))
    (y : B) (ht : t ∈ Ioo 0 x.T) :
    let L := coverLabels (ofDetSpeed x hn hflat hspeed) d
    IsOrthonormal (b t) (L.quotientBasis p y ht) ∧
    0 ≤ deriv (L.quotientSpeed p b y) t -
        1 / L.quotientSpeed p b y t * contract (einstein (b t) (L.quotientBasis p y ht))
          (fun i => mvfderiv IB (fun q => L.quotientSpeed p b q t) y (L.quotientBasis p y ht i)) +
      3 / (4 * t) * L.quotientSpeed p b y t := by
  let fl := ofDetSpeed x hn hflat hspeed
  let L := coverLabels fl d
  have h := ofDetSpeed_isGaussFlow x hn hflat hσ hspeed
  have hs : L.SmoothFromZero := CoverData.smooth (fl := fl) d
  have hp := hb.positive 0 ⟨le_rfl, x.hT⟩
  let g₀ := p.liftMetric (b 0) hp
  have hi : g₀.IsLocalIsometry (b 0) pr :=
    ⟨p.smooth.contMDiff, p.smooth.isInvertible_mfderiv (by simp), fun _ _ _ => rfl⟩
  have hpos (z : M) (v : TangentSpace I z) (hv : v ≠ 0) : 0 < g₀ z v v :=
    hp _ _ (fun hzero => hv ((hi.isInvertible_mfderiv z).injective
      (hzero.trans (map_zero _).symm)))
  have hinv : InvariantMetric Γ g₀ := by
    intro A hA z v w
    let H := fun F : M → B => b 0 (F z) (mfderiv I IB F z v) (mfderiv I IB F z w)
    have he := congrArg H (hdeck A hA)
    unfold H at he
    simp only [mfderiv_comp_apply _ ((p.smooth (A z)).mdifferentiableAt (by simp))
      (A.mdifferentiable (by simp) z), Function.comp_apply] at he
    exact he
  have hg := L.induced_regular g₀ hs hpos
    (fun z v w => (h₀ z v w).trans (CoverData.initial_metric (fl := fl) d z v w).symm)
  have hx := L.induced_xcf g₀ h (L.smoothInterior hs)
  have hd := CoverData.induced_invariant (fl := fl) d h g₀ h₀ hinv
  have hi₀ : (L.induced g₀ 0).IsLocalIsometry (b 0) pr := by
    rw [L.induced_zero]
    exact hi
  exact CoverData.eq_6_1_base (fl := fl) d p b g₀ h
    (p.projection_of_initial _ hg hx hd b hb hc hi₀ hu) y ht

end HarnackFlows.CrossCurvature
