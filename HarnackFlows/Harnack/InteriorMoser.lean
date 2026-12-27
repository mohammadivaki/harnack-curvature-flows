import HarnackFlows.Harnack.InteriorMean
import HarnackFlows.PDE.Applications

/-!
# The Moser inequality for an interior family

Along a smooth curve we extend its velocity locally to a space-time vector
field. We pair the covariant derivative of the normal in this direction
with the differential of the immersion to prove continuity of the
integrand in (1.6).
-/

open FiberBundle Bundle CovariantDerivative Filter Set Topology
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

/-- The second fundamental form as a bilinear map, for the action in (1.6). -/
def secondForm (y : M) (t : ℝ) : TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ :=
  let L := LinearMap.inl ℝ (TangentSpace I y) ℝ
  (ContinuousLinearMap.toLinearMap₁₂ (gN (x.x (y,t)))).compl₁₂
    ((gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x.x x.ν (y,t)).toLinearMap.comp L)
    ((mfderiv (I.prod 𝓘(ℝ)) IN x.x (y,t)).toLinearMap.comp L)

section Regularity

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N]

theorem secondForm_apply (y : M) (t : ℝ) (u v : TangentSpace I y) :
    x.secondForm y t u v = x.h (y,t) u v := rfl

theorem secondForm_symm (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) (u v : TangentSpace I y) :
    x.secondForm y t u v = x.secondForm y t v u := by
  apply mul_left_cancel₀ (inv_ne_zero (x.hf_ne y t ht))
  exact (x.hgTilde_eq t ht y u v).symm.trans
    (((x.gTildeMetric t ht).apply_comm y u v).trans (x.hgTilde_eq t ht y v u))

theorem secondForm_nonneg (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) (u : TangentSpace I y) :
    0 ≤ x.secondForm y t u u := by
  by_cases hu : u = 0
  · simp [hu]
  exact (x.hh_pos (y,t) ht u hu).le

private theorem extend_velocity {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (t : ℝ) :
    ∃ V : ∀ q : M × ℝ, TangentSpace I q.1,
      ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞ (fun q => TotalSpace.mk' E q.1 (V q)) (γ t,t) ∧
      ∀ᶠ s in 𝓝 t, V (γ s,s) = curveVelocity I γ s := by
  let e := trivializationAt E (TangentSpace I) (γ t)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  let c := sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)
  have hc : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,E) ∞ c t :=
    contMDiffAt_sectionCoord γ (curveVelocity I γ)
      (hγ.contMDiff_curveVelocityLift (m := ∞) (by simp) t) he
  let V := fun q : M × ℝ => e.symmL ℝ q.1 (c q.2)
  refine ⟨V, ?_, ?_⟩
  · rw [Bundle.contMDiffAt_totalSpace_iff (IB := I) (F := E) (E := TangentSpace I)]
    refine ⟨contMDiffAt_fst, (hc.comp (γ t,t) contMDiffAt_snd).congr_of_eventuallyEq ?_⟩
    filter_upwards [continuousAt_fst.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with q hq
    change (e ⟨q.1, V q⟩).2 = c q.2
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hq]
    exact e.continuousLinearMapAt_symmL hq _
  · filter_upwards [(hγ t).continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with s hs
    exact e.symmL_continuousLinearMapAt (R := ℝ) hs _

end Regularity

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem secondForm_curve {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) :
    ContinuousOn (fun t => x.secondForm (γ t) t (curveVelocity I γ t) (curveVelocity I γ t))
      (Ioo 0 x.T) := by
  intro t ht
  obtain ⟨V, hV, hv⟩ := extend_velocity hγ t
  let q := (γ t,t)
  have hW : ContMDiffAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞
      (fun z => TotalSpace.mk' (E × ℝ) (E := TangentSpace (I.prod 𝓘(ℝ))) z (V z, (0 : ℝ))) q :=
    (contMDiff_equivTangentBundleProd_symm (I := I) (M := M) (I' := 𝓘(ℝ)) (M' := ℝ) _).comp q
      (hV.prodMk ((contMDiff_zeroField_real q.2).comp q contMDiffAt_snd))
  have hd : ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun z => TotalSpace.mk' EN (x.x z) (x.dx z (V z))) q :=
    ((x.hx_sm q ht).contMDiffAt_tangentMap (m := ∞)
      (X := TotalSpace.mk' (E × ℝ) q (V q, (0 : ℝ))) (by simp)).comp q hW
  have := nondegLCContMDiff gN
  have hD : ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun z => TotalSpace.mk' EN (x.x z) (x.Dx x.ν z (V z))) q :=
    gN.leviCivitaConnection.contMDiffAt_alongMap_apply (n := ∞)
      (by simpa using x.hν_sm q ht) hW
  have hh := nondeg_contMDiffAt_alongMap gN (x.hx_sm q ht) hD hd
  have h := hh.comp (f := fun s => (γ s,s)) t ((hγ t).prodMk contMDiffAt_id)
  apply ContinuousAt.continuousWithinAt
  refine h.continuousAt.congr ?_
  filter_upwards [hv] with s hs
  rw [← hs]
  rfl

variable [PreconnectedSpace M]

omit [T2Space M] in
/-- Theorem 1.10 for the second fundamental form and gradient of the given motion. -/
theorem theorem_1_10 {q : ℝ → ℝ} (hq : ContinuousOn q (Ioo 0 x.T)) :
    (∀ y, ∀ t ∈ Ioo 0 x.T,
      if 0 < x.f y t then
        -q t ≤ (deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t)) / x.f y t
      else (deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t)) / x.f y t ≤ -q t) ↔
      ∀ y z : M, ∀ a b : ℝ, 0 < a → a < b → b < x.T →
        x.f y a ≤ Real.exp (∫ t in a..b, q t) *
          Real.exp ((if 0 < x.f y a then sInf (actionValues I x.f x.secondForm y z a b)
            else sSup (actionValues I x.f x.secondForm y z a b)) / 4) * x.f z b :=
  HarnackFlows.theorem_1_10 I x.secondForm x.V_field
    (fun y t ht => (x.hf_sm (y,t) ht).mdifferentiableAt (by simp)) x.hf_ne
    x.secondForm_symm x.secondForm_nonneg (fun hγ => x.secondForm_curve hγ)
    (fun y t ht => x.hV_grad (y,t) ht) hq

variable [CompactSpace M] {n : ℕ} {R : ℝ}

omit [PreconnectedSpace M] in
private theorem mean_speed_positive (hx : x.Standard) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = x.meanCurvature y t)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) : 0 < x.f y t := by
  obtain ⟨a, ha, hat⟩ := exists_between ht.1
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  have hab := hat.trans htb
  obtain ⟨θ⟩ := TimeClamp.nonempty ha hab.le hb
  let S := x.onSlab θ hab
  have hS := x.standard_onSlab θ hab hx
  let L := S.asNormal 0 hS
  have hf' : ∀ z, ∀ s ∈ Ioo 0 L.T, L.f z s = 1 * L.meanCurvature z s := by
    intro z s _
    rw [one_mul, S.meanCurvature_back]
    unfold S
    rw [x.onSlab_meanCurvature]
    exact hf _ _ (θ.mem (a + s))
  have hs : t - a ∈ Ioo 0 (b - a) := ⟨sub_pos.mpr hat, sub_lt_sub_right htb a⟩
  obtain ⟨z, rfl⟩ := (S.backLabels 0 (t - a)).surjective y
  have hpos := (L.ofMeanCurvature hn hd one_pos hf').f_pos_of_p_pos (y := z) hs one_pos
  change 0 < (x.onSlab θ hab).f (S.backLabels 0 (t - a) z) (t - a) at hpos
  rwa [x.onSlab_f θ hab _ ⟨hs.1.le, hs.2.le⟩, add_sub_cancel] at hpos

/-- Apply Theorem 1.10 to Theorem 1.6. The Einstein correction contributes
the factor exp((a − b) R / (n + 1)). -/
theorem theorem_1_6_moser (hx : x.Standard) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : x.σ = 1)
    (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = x.meanCurvature y t)
    (y z : M) (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < x.T) :
    x.meanCurvature y a ≤ (b / a) ^ (1 / 2 : ℝ) * Real.exp ((a - b) * (R / (n + 1 : ℝ))) *
      Real.exp (sInf (actionValues I x.f x.secondForm y z a b) / 4) * x.meanCurvature z b := by
  let K := R / (n + 1 : ℝ)
  let q := fun t : ℝ => 1 / (2 * t) - K
  have hc : ContinuousOn (fun t : ℝ => 1 / (2 * t)) (Ioo 0 x.T) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun t ht => mul_ne_zero two_ne_zero ht.1.ne')
  have hq : ContinuousOn q (Ioo 0 x.T) := hc.sub continuousOn_const
  have hp := x.mean_speed_positive hx hn hd hf
  have h := (x.theorem_1_10 hq).mp (by
    intro w t ht
    rw [ite_eq_left (hp w t ht), le_div_iff₀ (hp w t ht)]
    unfold q K
    linarith only [x.theorem_1_6 hx hn hd he hσ hf w t ht]) y z a b ha hab hb
  have h₁ : a ∈ Ioo 0 x.T := ⟨ha, hab.trans hb⟩
  have h₂ : b ∈ Ioo 0 x.T := ⟨ha.trans hab, hb⟩
  have hc' : IntervalIntegrable (fun t : ℝ => 1 / (2 * t)) MeasureTheory.volume a b :=
    (hc.mono (ordConnected_Ioo.uIcc_subset h₁ h₂)).intervalIntegrable
  have hw := exp_integral_power_law (p := 1) ha hab
  rw [one_add_one_eq_two] at hw
  unfold q at h
  rw [ite_eq_left (hp y a h₁), intervalIntegral.integral_sub hc' intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_eq_add_neg, Real.exp_add, hw,
    ← neg_mul, neg_sub, hf y a h₁, hf z b h₂] at h
  exact h

end HarnackFlows.InteriorFamily
