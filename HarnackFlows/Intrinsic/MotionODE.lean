import HarnackFlows.Intrinsic.LocalMotion
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Parametric
import TauCeti.Geometry.Manifold.VectorField.Regularity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Linear systems depending on a spatial parameter

The time-dependent flow is defined along the zero solution. Openness of
its domain and rescaling give existence through every initial value on
every compact time interval. Local cutoffs allow the coefficients to be
defined on an open cylinder.
-/

open Bundle Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature.Motion


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def Homogeneous (g : F → F) : Prop := ∀ (r : ℝ) v, g (r • v) = r • g v

def field (g : ℝ → F → F) (t : ℝ) (v : F) : TangentSpace 𝓘(ℝ,F) v := g t v

omit [FiniteDimensional ℝ F] in
theorem is_solution {g : ℝ → F → F} {f : ℝ → F} {t : ℝ} :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ,F) f t ((1 : ℝ →L[ℝ] ℝ).smulRight (field g t (f t))) ↔
      HasDerivAt f (g t (f t)) t := by
  exact (hasMFDerivAt_iff_hasFDerivAt (f := f) (x := t)).trans
    (hasDerivAt_iff_hasFDerivAt (f := f) (x := t) (f' := g t (f t))).symm

omit [FiniteDimensional ℝ F] in
theorem smooth_field {g : ℝ → F → F}
    (hg : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ,F)) 𝓘(ℝ,F) ∞ (fun z : ℝ × F => g z.1 z.2)) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ,F)) 𝓘(ℝ,F).tangent 1
      (fun p : ℝ × F => TotalSpace.mk' F p.2 (field g p.1 p.2)) :=
  contMDiff_tangentBundle_mk_modelSpace contMDiff_snd (hg.of_le (by simp))

theorem global_domain {g : ℝ → F → F}
    (hg : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ,F)) 𝓘(ℝ,F) ∞ (fun z : ℝ × F => g z.1 z.2))
    (hlin : ∀ t, Homogeneous (g t)) (s t : ℝ) (v : F) :
    ((s,t),v) ∈ timeDependentFlowDomain (field g) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have h₀ (u : ℝ) : field g u 0 = 0 := by
    change g u 0 = 0
    simpa using hlin u 0 0
  have h := mem_timeDependentFlowDomain_of_forall_eq_zero h₀ s t
  have hc : Continuous (fun r : ℝ => ((s,t),r • v)) := by fun_prop
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ((s,t),r • v) ∈ timeDependentFlowDomain (field g) :=
    (hc.continuousAt.eventually_mem
      ((isOpen_timeDependentFlowDomain (smooth_field hg)).mem_nhds (by simpa using h))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨r, hr, hm⟩ := (eventually_mem_nhdsWithin.and he).exists
  obtain ⟨a,b,hs,ht,hf⟩ := exists_Ioo_of_mem_timeDependentFlowDomain hm
  let y := fun u => r⁻¹ • timeDependentFlowOf (field g) s u (r • v)
  have hy : y s = v := by
    rw [show y s = r⁻¹ • timeDependentFlowOf (field g) s s (r • v) from rfl,
      timeDependentFlowOf_self, inv_smul_smul₀ (ne_of_gt hr)]
  rw [← hy]
  refine mem_timeDependentFlowDomain_of_hasMFDerivAt (γ := y) (fun u hu => ?_) hs ht
  apply is_solution.mpr
  have hd := is_solution.mp (hasMFDerivAt_timeDependentFlowOf (smooth_field hg) (hf u hu))
  unfold y
  rw [hlin u]
  exact hd.const_smul _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]


def SmoothOn (I : ModelWithCorners ℝ E H) (g : M → ℝ → F → F) (U : Set M) (T : ℝ) :=
  ∀ x ∈ U, ∀ t ∈ Ioo 0 T, ∀ v, ContMDiffAt (I.prod (𝓘(ℝ).prod 𝓘(ℝ,F))) 𝓘(ℝ,F) ∞
    (fun p : M × ℝ × F => g p.1 p.2.1 p.2.2) (x,t,v)

def Joint (I : ModelWithCorners ℝ E H) (g : M → ℝ → F → F) :=
  ContMDiff (I.prod (𝓘(ℝ).prod 𝓘(ℝ,F))) 𝓘(ℝ,F) ∞
    (fun p : M × ℝ × F => g p.1 p.2.1 p.2.2)

variable {g : M → ℝ → F → F} {U : Set M} {x : M} {T s t : ℝ}

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [T2Space M]
  [BoundarylessManifold I M] [IsManifold I ∞ M] in
theorem Joint.slice (h : Joint I g) (x : M) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ,F)) 𝓘(ℝ,F) ∞ (fun z : ℝ × F => g x z.1 z.2) :=
  ContMDiff.comp h (contMDiff_const.prodMk contMDiff_id)

def ev (g : M → ℝ → F → F) (z : M → F) (s : ℝ) (p : M × ℝ) : F :=
  timeDependentFlowOf (field (g p.1)) s p.2 (z p.1)

theorem Joint.smooth (h : Joint I g) (hl : ∀ x t, Homogeneous (g x t))
    {z : M → F} (hz : ContMDiffAt I 𝓘(ℝ,F) ∞ z x) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,F) ∞ (ev g z s) (x,t) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hf := contMDiffAt_timeDependentFlowOf_param (n := ⊤)
    (X := fun x => field (g x)) (J := I) le_top
    (contMDiff_tangentBundle_mk_modelSpace (contMDiff_snd.comp contMDiff_snd) h)
    (global_domain (h.slice x) (hl x) s t (z x))
  exact hf.comp (x,t) (f := fun p : M × ℝ => (p.1,(s,p.2),z p.1))
    (contMDiffAt_fst.prodMk ((contMDiffAt_const.prodMk contMDiffAt_snd).prodMk
      (hz.comp (x,t) contMDiffAt_fst)))

omit [FiniteDimensional ℝ F] [BoundarylessManifold I M] in
theorem cutoff (hg : SmoothOn I g U T) (hu : IsOpen U) (hx : x ∈ U)
    (hs : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T) :
    ∃ (f : M → ℝ → F → F) (a b : ℝ), s ∈ Ioo a b ∧ t ∈ Ioo a b ∧
      Ioo a b ⊆ Ioo 0 T ∧ Joint I f ∧
      (∀ y u, Homogeneous (g y u) → Homogeneous (f y u)) ∧
      ∀ᶠ y in 𝓝 x, ∀ u ∈ Ioo a b, f y u = g y u := by
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hs.1 ht.1)
  obtain ⟨b,hb',hb⟩ := exists_between (max_lt hs.2 ht.2)
  have hc : Icc a b ⊆ Ioo 0 T := fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  obtain ⟨τ,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ) (n := ⊤)
    (isClosed_compl_iff.mpr (isOpen_Ioo : IsOpen (Ioo 0 T))) isClosed_Icc (disjoint_compl_left.mono_right hc)
  obtain ⟨σ,_,hσ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
    (hu.mem_nhds hx)
  let f := fun y u v => σ y • τ u • g y u v
  refine ⟨f,a,b,⟨ha'.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb'⟩,
    ⟨ha'.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hb'⟩,
    Ioo_subset_Icc_self.trans hc,?_,?_,?_⟩
  · rintro ⟨y,u,v⟩
    by_cases hy : y ∈ tsupport σ
    · by_cases hv : u ∈ Ioo 0 T
      · exact (σ.contMDiffAt.comp _ contMDiffAt_fst).smul
          ((τ.contMDiff.contMDiffAt.comp _ (contMDiffAt_fst.comp _ contMDiffAt_snd)).smul
            (hg y (hσ hy) u hv v))
      · apply (contMDiffAt_const (c := (0:F))).congr_of_eventuallyEq
        have hτ : ∀ᶠ u' in 𝓝 u, τ u' = 0 := h₀.filter_mono (nhds_le_nhdsSet hv)
        filter_upwards [((continuous_fst.comp continuous_snd).tendsto (y,u,v)).eventually hτ]
          with p hp
        change τ p.2.1 = 0 at hp
        simp [f,hp]
    · apply (contMDiffAt_const (c := (0:F))).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.tendsto (y,u,v)).eventually
        (notMem_tsupport_iff_eventuallyEq.mp hy)] with p hp
      change σ p.1 = 0 at hp
      simp [f,hp]
  · intro y u hl r v
    unfold f
    rw [hl, smul_comm (τ u) r, smul_comm (σ y) r]
  · filter_upwards [σ.eventuallyEq_one] with y hy u hu
    change σ y = 1 at hy
    funext v
    simp [f,hy,h₁.self_of_nhdsSet u (Ioo_subset_Icc_self hu)]

def Reaches (G : ℝ → F → F) (s t : ℝ) (v w : F) : Prop :=
  ∃ (y : ℝ → F) (a b : ℝ), s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ y s = v ∧ y t = w ∧
    ∀ u ∈ Ioo a b, HasDerivAt y (G u (y u)) u

def solve (g : M → ℝ → F → F) (z : M → F) (s : ℝ) (p : M × ℝ) :=
  Classical.epsilon (Reaches (g p.1) s p.2 (z p.1))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [IsManifold I ∞ M] in
theorem Joint.evaluate (h : Joint I g) {a b : ℝ} (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) {y : ℝ → F}
    (hy : ∀ u ∈ Ioo a b, HasDerivAt y (g x u (y u)) u) :
    timeDependentFlowOf (field (g x)) s t (y s) = y t :=
  timeDependentFlowOf_eq_of_hasMFDerivAt (smooth_field (h.slice x)) (γ := y)
    (fun u hu => is_solution.mpr (hy u hu)) hs ht

set_option maxHeartbeats 900000 in
omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [IsManifold I ∞ M] in
theorem Joint.solution (h : Joint I g) (hl : ∀ x t, Homogeneous (g x t))
    (z : M → F) (x : M) (s t : ℝ) :
    HasDerivAt (fun u => ev g z s (x,u)) (g x t (ev g z s (x,t))) t :=
  by
    have d := hasMFDerivAt_timeDependentFlowOf (smooth_field (h.slice x))
      (global_domain (h.slice x) (hl x) s t (z x))
    apply (is_solution (g := g x) (f := fun u => ev g z s (x,u)) (t := t)).mp
    exact d

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [IsManifold I ∞ M] in
theorem solve_eq {f : M → ℝ → F → F} (h : Joint I f) (hl : ∀ x t, Homogeneous (f x t))
    {a b : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (he : ∀ u ∈ Ioo a b, f x u = g x u) (z : M → F) :
    solve g z s (x,t) = ev f z s (x,t) := by
  have h₀ : ev f z s (x,s) = z x := timeDependentFlowOf_self _ _ _
  have hx : Reaches (g x) s t (z x) (ev f z s (x,t)) := by
    refine ⟨fun u => ev f z s (x,u),a,b,hs,ht,h₀,rfl,fun u hu => ?_⟩
    rw [← he u hu]
    exact h.solution hl z x s u
  have hw : Reaches (g x) s t (z x) (solve g z s (x,t)) :=
    Classical.epsilon_spec ⟨_,hx⟩
  obtain ⟨y,c,d,hs',ht',hys,hyt,hy⟩ := hw
  have hh : ∀ u ∈ Ioo (max a c) (min b d), HasDerivAt y (f x u (y u)) u := by
    intro u hu
    rw [← Ioo_inter_Ioo] at hu
    rw [he u hu.1]
    exact hy _ hu.2
  have hy' := h.evaluate (s := s) (t := t) (by rw [← Ioo_inter_Ioo]; exact ⟨hs,hs'⟩)
    (by rw [← Ioo_inter_Ioo]; exact ⟨ht,ht'⟩) hh
  rw [hys,hyt] at hy'
  exact hy'.symm

theorem solve_spec (hg : SmoothOn I g U T) (hu : IsOpen U)
    (hl : ∀ x t, Homogeneous (g x t)) (hx : x ∈ U)
    {z : M → F} (hz : ContMDiffAt I 𝓘(ℝ,F) ∞ z x)
    (hs : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,F) ∞ (solve g z s) (x,t) ∧
    HasDerivAt (fun u => solve g z s (x,u)) (g x t (solve g z s (x,t))) t ∧
    solve g z s (x,s) = z x := by
  obtain ⟨f,a,b,ha,hb,_,h,hf,he⟩ := cutoff hg hu hx hs ht
  have hf' : ∀ x t, Homogeneous (f x t) := fun y u => hf y u (hl y u)
  have he' : solve g z s =ᶠ[𝓝 (x,t)] ev f z s := by
    filter_upwards [(continuous_fst.tendsto (x,t)).eventually he,
      (continuous_snd.tendsto (x,t)).eventually (isOpen_Ioo.eventually_mem hb)] with p hp ht'
    exact solve_eq h hf' ha ht' hp z
  refine ⟨(h.smooth hf' hz).congr_of_eventuallyEq he', ?_, ?_⟩
  · rw [he'.self_of_nhds, ← he.self_of_nhds t hb]
    apply (h.solution hf' z x s t).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hb] with u hu' using solve_eq h hf' ha hu' he.self_of_nhds z
  · rw [solve_eq h hf' ha ha he.self_of_nhds z]
    exact timeDependentFlowOf_self _ _ _

omit [FiniteDimensional ℝ F] [BoundarylessManifold I M] in
theorem unique (hg : SmoothOn I g U T) (hu : IsOpen U) (hx : x ∈ U)
    (hs : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T) {y z : ℝ → F}
    (hy : ∀ u ∈ Ioo 0 T, HasDerivAt y (g x u (y u)) u)
    (hz : ∀ u ∈ Ioo 0 T, HasDerivAt z (g x u (z u)) u)
    (he : y s = z s) : y t = z t := by
  obtain ⟨f,a,b,ha,hb,hc,h,_,hf⟩ := cutoff hg hu hx hs ht
  have h₁ := h.evaluate (x := x) (y := y) ha hb
    (fun u h' => by rw [hf.self_of_nhds u h']; exact hy _ (hc h'))
  have h₂ := h.evaluate (x := x) (y := z) ha hb
    (fun u h' => by rw [hf.self_of_nhds u h']; exact hz _ (hc h'))
  rw [← h₁, ← h₂, he]

end HarnackFlows.CrossCurvature.Motion
