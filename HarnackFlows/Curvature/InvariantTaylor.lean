import HarnackFlows.Curvature.InvariantCommutation

/-!
# Taylor polynomials in the power sums

The center is a spectrum x. The variable is a point in the full ambient
power sum space. Varying the center cancels all terms below the top degree.
-/

open Filter Set Function Topology Finset
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant.Sym

variable {n : ℕ} (f : Sym n)

def term : ℕ → Sym n → Tuple n → Tuple n → ℝ
  | 0, g, x, _ => g.val x
  | m+1, g, x, q => (∑ i, term m (g.D i) x q * q i) / (m+1 : ℝ)

def pair (k : ℕ) (x q v : Tuple n) := ∑ i, term k (f.D i) x q * v i

def prev : ℕ → Sym n → Tuple n → Tuple n → Tuple n → ℝ
  | 0, _, _, _, _ => 0
  | k+1, g, x, q, v => g.pair k x q v

theorem pair_succ (m : ℕ) (x q v : Tuple n) :
    ∑ i, (f.D i).pair m x q v * q i = (m+1 : ℝ) * f.pair (m+1) x q v := by
  unfold pair
  simp only [sum_mul]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [term,← mul_assoc,mul_div_cancel₀ _ (by positivity),sum_mul]
  exact sum_congr rfl fun i _ => by rw [f.commute i j]; ring

theorem prev_succ (m : ℕ) (x q v : Tuple n) :
    ∑ i, prev m (f.D i) x q v * q i = (m : ℝ) * f.pair m x q v := by
  cases m with
  | zero => simp [prev]
  | succ k => simpa [prev] using f.pair_succ k x q v

theorem term_deriv (m : ℕ) {X Q : ℝ → Tuple n} {u v : Tuple n} {t : ℝ}
    (hx : HasDerivAt X u t) (hq : HasDerivAt Q v t) :
    HasDerivAt (fun r => term m f (X r) (Q r))
      (f.pair m (X t) (Q t) (fderiv ℝ (P n) (X t) u) + prev m f (X t) (Q t) v) t := by
  induction m generalizing f with
  | zero =>
    rw [prev,add_zero]
    have h := (f.smooth.differentiable (by simp) (X t)).hasFDerivAt.comp_hasDerivAt t hx
    rw [f.derivative] at h
    simpa [term,pair,mul_comm,comp_def] using h
  | succ m ih =>
    have d := (HasDerivAt.fun_sum (u := univ) (fun i _ =>
      (ih (f.D i)).mul (hasDerivAt_pi.mp hq i))).div_const (m+1 : ℝ)
    rw [prev]
    convert! d using 1
    simp only [add_mul,sum_add_distrib]
    rw [f.pair_succ,f.prev_succ]
    change f.pair _ _ _ _ + f.pair _ _ _ _ = (_ + f.pair m (X t) (Q t) v) / _
    field_simp
    ring

def poly (m : ℕ) (x y : Tuple n) :=
  ∑ j ∈ range (m+1), term j f x (y - P n x)

theorem poly_succ (m : ℕ) (x y : Tuple n) :
    f.poly (m+1) x y = f.poly m x y + term (m+1) f x (y-P n x) := sum_range_succ _ _

theorem center (m : ℕ) (x : Tuple n) : f.poly m x (P n x) = f.val x := by
  induction m with
  | zero => simp [poly,term]
  | succ m ih => rw [poly_succ,ih,term]; simp

theorem term_perm (k : ℕ) (x q : Tuple n) (σ : Equiv.Perm (Fin n)) :
    term k f (x ∘ σ) q = term k f x q := by
  induction k generalizing f with
  | zero => exact f.symm x (mem_univ _) _
  | succ k ih => simp only [term,ih]

theorem poly_perm (m : ℕ) (x y : Tuple n) (σ : Equiv.Perm (Fin n)) :
    f.poly m (x ∘ σ) y = f.poly m x y := by
  have he : P n (x ∘ σ) = P n x := (powerSum_eq_iff _ _).mpr ⟨σ,rfl⟩
  simp only [poly,he,term_perm]

theorem term_smooth (m : ℕ) : ContDiff ℝ ∞ (fun z : Tuple n × Tuple n => term m f z.1 z.2) := by
  induction m generalizing f with
  | zero => exact f.smooth.comp contDiff_fst
  | succ m ih =>
    simp only [term]
    exact (ContDiff.sum fun i _ => (ih (f.D i)).mul (by fun_prop)).div_const _

theorem poly_smooth (m : ℕ) : ContDiff ℝ ∞ (fun z : Tuple n × Tuple n => f.poly m z.1 z.2) := by
  have h : ContDiff ℝ ∞ (P n) := contDiff_powerSumMap n
  exact ContDiff.sum fun j _ => (f.term_smooth j).comp
    (contDiff_fst.prodMk (contDiff_snd.sub (h.comp contDiff_fst)))

theorem poly_var (m : ℕ) (x : Tuple n) : ContDiff ℝ ∞ (f.poly m x) :=
  (f.poly_smooth m).comp (contDiff_const.prodMk contDiff_id)

theorem poly_base (m : ℕ) (y : Tuple n) : ContDiff ℝ ∞ (fun x => f.poly m x y) :=
  (f.poly_smooth m).comp (contDiff_id.prodMk contDiff_const)

theorem poly_deriv_center (m : ℕ) {X : ℝ → Tuple n} {u : Tuple n}
    {t : ℝ} (h : HasDerivAt X u t) (y : Tuple n) :
    HasDerivAt (fun r => f.poly m (X r) y)
      (f.pair m (X t) (y - P n (X t)) (fderiv ℝ (P n) (X t) u)) t := by
  have hp := ((contDiff_powerSumMap (n := n) n).differentiable (by simp)
    (X t)).hasFDerivAt.comp_hasDerivAt t h
  have hq : HasDerivAt (fun r => y - P n (X r)) (-(fderiv ℝ (P n) (X t) u)) t :=
    hp.const_sub y
  induction m with
  | zero =>
    simpa [poly,prev] using f.term_deriv 0 h hq
  | succ m ih =>
    simp_rw [poly_succ]
    have hd := ih.add (f.term_deriv (m+1) h hq)
    have hneg (x q v : Tuple n) : f.pair m x q (-v) = -f.pair m x q v := by
      simp [pair]
    rw [prev,hneg,add_comm (f.pair (m+1) _ _ _),← add_assoc,add_neg_cancel,zero_add] at hd
    exact hd

theorem poly_deriv_var (m : ℕ) (x : Tuple n) {Y : ℝ → Tuple n} {v : Tuple n}
    {t : ℝ} (h : HasDerivAt Y v t) :
    HasDerivAt (fun r => f.poly (m+1) x (Y r)) (∑ i, (f.D i).poly m x (Y t) * v i) t := by
  have hv (k : ℕ) : HasDerivAt (fun r => term (k+1) f x (Y r - P n x))
      (f.pair k x (Y t - P n x) v) t := by
    have hh := f.term_deriv (k+1) (hasDerivAt_const t x) (h.sub_const (P n x))
    simpa [prev,show ∀ m q, f.pair m x q 0 = 0 by simp [pair]] using hh
  induction m with
  | zero =>
    simpa [poly,Finset.sum_range_succ,term,pair] using
      (hv 0).const_add (f.val x)
  | succ m ih =>
    have hd := ih.add (hv (m+1))
    rw [← show (fun r => f.poly (m+1) x (Y r) + term (m+1+1) f x (Y r-P n x)) =
      (fun r => f.poly (m+1+1) x (Y r)) from funext (fun _ => (poly_succ _ _ _ _).symm)]
    convert! hd using 1
    simp only [poly_succ _ m, add_mul, sum_add_distrib, pair]

theorem center_derivative (m : ℕ) (x y v : Tuple n) :
    fderiv ℝ (fun z => f.poly m z y) x v =
      f.pair m x (y-P n x) (fderiv ℝ (P n) x v) := by
  let γ := fun t : ℝ => x + t • v
  have hd : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have he := ((f.poly_base m y).differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  simpa [γ] using he.unique (f.poly_deriv_center m hd y)

theorem var_derivative (m : ℕ) (x y v : Tuple n) :
    fderiv ℝ (f.poly (m+1) x) y v = ∑ i, (f.D i).poly m x y * v i := by
  let γ := fun t : ℝ => y + t • v
  have hd : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y)
  have he := ((f.poly_var (m+1) x).differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  simpa [γ] using he.unique (f.poly_deriv_var m x hd)

end HarnackFlows.Invariant.Sym
