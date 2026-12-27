import HarnackFlows.Harnack.PrincipalEvolution

/-!
# The maximum principle with a variable weight

With $B=ψ\bar R/(n+1)$ and the additional term $E$ in (3.12),
the inequality at a spatial minimum is $u_t≥2(u-B)^2+E$.
The test function from Lemma 5.2 works for any constant $β$
below $B-\sqrt{\max\{0,-E/2\}}$.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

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

namespace SpeedData

variable {n : ℕ} (fl : SpeedData I M gN n)

/-- The square-root correction is zero when the curvature term is nonnegative. -/
theorem square_estimate {u b β e : ℝ} (hu : u ≤ β)
    (hb : β ≤ b - Real.sqrt (-e/2)) :
    2 * (u - β)^2 ≤ 2 * (u - b)^2 + e := by
  have h := Real.sqrt_nonneg (-e/2)
  have h₁ : 0 ≤ b - β := by linarith
  have h₂ : -e/2 ≤ (b - β)^2 := by
    by_cases hn : 0 ≤ -e/2
    · exact (Real.sq_sqrt hn).symm.le.trans (pow_le_pow_left₀ h (by linarith) _)
    · exact (le_of_not_ge hn).trans (sq_nonneg _)
  nlinarith [mul_nonneg h₁ (sub_nonneg.mpr hu)]

def correctedRate (R : ℝ) {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T) : ℝ :=
  fl.ψ p.1 * R / (n+1 : ℝ) - Real.sqrt (-(fl.weightCurvature hp / fl.ψ p.1)/2)

/-- The translated test function is evaluated on a closed subinterval of
positive times. The estimate requires no initial bound on the quotient. -/
theorem weighted_interval {R_scal β : ℝ}
    (heinst : IsRiemannianLocallySymmetricEinsteinNonneg gN R_scal n)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hσ : fl.σ = 1) (hF : fl.F = meanCurvatureOp n) (hp1 : fl.p_exp = 1)
    (hφ_one : fl.φ = fun _ => 1)
    {ε t_arg : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < t_arg)
    (ht_arg : t_arg ∈ Ioo 0 fl.T)
    (hβ : ∀ (x : M), x ∈ K → ∀ t ∈ Icc ε t_arg, ∀ ht : t ∈ Ioo 0 fl.T,
      β ≤ fl.correctedRate R_scal (p := (x,t)) ht) (y_arg : M) :
    0 ≤ (t_arg-ε) * (fl.u y_arg t_arg - β) + 1 / 2 := by
  let T₀ : ℝ := t_arg - ε
  have hT₀ : 0 ≤ T₀ := by linarith
  let q : M → ℝ → ℝ := fun y s => s * (fl.u y (ε + s) - β) + 1 / 2
  have hmem : ∀ s ∈ Set.Icc 0 T₀, ε + s ∈ Set.Ioo 0 fl.T := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, ht_arg.2]⟩
  have hu_cont : ContinuousOn (fun p : M × ℝ => fl.u p.1 (ε + p.2)) (K ×ˢ Set.Icc 0 T₀) := by
    intro ⟨y, s⟩ ⟨_, hs⟩
    exact ((fl.contMDiffAt_u (p := (y, ε + s)) (hmem s hs)).continuousAt.comp (f := fun z : M × ℝ => (z.1, ε + z.2)) (x := (y, s))
      (g := fun q : M × ℝ => fl.u q.1 q.2)
      (continuousAt_fst.prodMk ((continuousAt_const (y := ε)).add continuousAt_snd))).continuousWithinAt
  have hq_cont : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (K ×ˢ Set.Icc 0 T₀) :=
    (continuous_snd.continuousOn.mul (hu_cont.sub continuousOn_const)).add continuousOn_const
  let coeff : M × ℝ → ℝ := fun p => 2 * (fl.u p.1 (ε + p.2) - β)
  have hcoeff_cont : ContinuousOn coeff (K ×ˢ Set.Icc 0 T₀) :=
    continuousOn_const.mul (hu_cont.sub continuousOn_const)
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := exists_abs_bound_on_compact (hK.prod isCompact_Icc) hcoeff_cont
  have hmp := parabolic_mp_nonneg_of_fundamental_onK hK hT₀ (q := q) hq_cont
    (fun x s hs => by
      obtain ⟨y, hyK, hy⟩ := hfund_u x (ε + s) (hmem s hs)
      exact ⟨y, hyK, by simp [q, hy]⟩)
    (fun x _ s hs => by
      have ht : ε + s ∈ Set.Ioo 0 fl.T := hmem s ⟨le_of_lt hs.1, hs.2⟩
      have hu_d : DifferentiableAt ℝ (fl.u x) (ε + s) :=
        (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (g := fun r : M × ℝ => fl.u r.1 r.2) (ε + s) (fl.contMDiffAt_u (p := (x, ε + s)) ht)
            ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp)
      have hcomp : DifferentiableAt ℝ (fun r => fl.u x (ε + r) - β) s :=
        (hu_d.comp s ((differentiableAt_const ε).add differentiableAt_id)).sub (differentiableAt_const β)
      exact (differentiableAt_id.mul hcomp).add (differentiableAt_const _))
    (fun x _ => by norm_num [q])
    C₀ hC₀
    (fun x hxK s hs hmin hq_neg => by
      have ht : ε + s ∈ Set.Ioo 0 fl.T := hmem s ⟨le_of_lt hs.1, hs.2⟩
      have hmin_u : IsLocalMin (fun y => fl.u y (ε + s)) x := by
        refine Filter.Eventually.of_forall fun y => ?_
        have hle := hmin (Set.mem_univ y)
        change s * (fl.u x (ε + s) - β) + 1 / 2 ≤ s * (fl.u y (ε + s) - β) + 1 / 2 at hle
        have hsub : fl.u x (ε + s) - β ≤ fl.u y (ε + s) - β :=
          le_of_mul_le_mul_left (by linarith : s * (fl.u x (ε + s) - β) ≤ s * (fl.u y (ε + s) - β)) hs.1
        linarith
      have h52_at := fl.weighted_min heinst hσ hF hp1 hφ_one
        (p := (x, ε + s)) ht hmin_u
      have h52 : 2 * (fl.u x (ε + s) - β) ^ 2 ≤ deriv (fl.u x) (ε + s) := by
        have hle : fl.u x (ε + s) ≤ β := by
          by_contra! h
          have hpos := mul_pos hs.1 (sub_pos.mpr h)
          dsimp only [q] at hq_neg
          linarith only [hq_neg, hpos]
        have hm : ε+s ∈ Icc ε t_arg := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact (square_estimate hle (hβ x hxK _ hm ht)).trans h52_at
      have hu_d : DifferentiableAt ℝ (fl.u x) (ε + s) :=
        (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (g := fun r : M × ℝ => fl.u r.1 r.2) (ε + s) (fl.contMDiffAt_u (p := (x, ε + s)) ht)
            ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp)
      have h1 : HasDerivAt (fun r : ℝ => ε + r) 1 s := by simpa using (hasDerivAt_id s).const_add ε
      have hshift_d := (hu_d.hasDerivAt.comp s h1).sub_const β
      have hq_d := ((hasDerivAt_id s).fun_mul hshift_d).add_const (1 / 2 : ℝ)
      have hqd_eq : deriv (q x) s = (fl.u x (ε + s) - β) + s * deriv (fl.u x) (ε + s) := by
        have hd := hq_d.deriv
        change deriv (q x) s = _ at hd
        simpa only [one_mul, mul_one, Function.comp_apply, id_eq] using hd
      rw [hqd_eq]
      have hsm := mul_le_mul_of_nonneg_left h52 (le_of_lt hs.1)
      have halg : (fl.u x (ε + s) - β) + s * (2 * (fl.u x (ε + s) - β) ^ 2) =
          coeff (x, s) * q x s := by
        dsimp only [coeff, q]; ring
      have hbd : coeff (x, s) ≤ C₀ := (abs_le.mp (hC₀_bd (x, s) ⟨hxK, ⟨le_of_lt hs.1, hs.2⟩⟩)).2
      have hcq : -C₀ * |q x s| ≤ coeff (x, s) * q x s := by
        rw [abs_of_neg hq_neg]; nlinarith
      linarith)
  have hres := hmp y_arg T₀ ⟨hT₀, le_rfl⟩
  simpa only [q, T₀, add_sub_cancel] using hres

end SpeedData

end HarnackFlows
