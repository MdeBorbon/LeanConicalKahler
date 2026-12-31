module

public import ConicalKahler.Sobolev.LogCutoffEnergy
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Small `L¹` Laplacian and gradient bounds for logarithmic cone cutoffs

This module proves Euclidean coordinate estimates for the existing `planeCut` and
`SwarmM10.cutProd` logarithmic cutoffs on every fixed closed ball, with Lebesgue measure.
The coordinate Laplacian is defined by second derivatives on coordinate lines and is proved
equal to the trace of the ordinary Fréchet Hessian for every `C²` function. The principal
Laplacian bound is explicit and `O(1/n)`; the `L¹` gradient limit follows from the existing
Dirichlet-energy theorem by Cauchy--Schwarz.

## Scope

The results concern the **Euclidean coordinate** Laplacian, not the cone or Riemannian
Laplacian. They do not prove Proposition 2.5, an intrinsic-Hessian estimate, or cutoff bounds
for a weighted cone volume.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

/-- The second derivative of the one-dimensional logarithmic cutoff, at a positive point. -/
theorem hasDerivAt_deriv_logCut {n : ℕ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (logCut n))
      (deriv (deriv Real.smoothTransition) (Real.log t / n + 2) * (t⁻¹ / n) ^ 2 -
        deriv Real.smoothTransition (Real.log t / n + 2) * (t ^ 2)⁻¹ / n) t := by
  have hS : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) (Real.log t / n + 2))
      (Real.log t / n + 2) :=
    ((Real.smoothTransition.contDiff (n := 2)).differentiable_deriv_two _).hasDerivAt
  have hu : HasDerivAt (fun s : ℝ => Real.log s / n + 2) (t⁻¹ / n) t :=
    ((Real.hasDerivAt_log ht.ne').div_const _).add_const 2
  have hA : HasDerivAt (fun s : ℝ => deriv Real.smoothTransition (Real.log s / n + 2))
      (deriv (deriv Real.smoothTransition) (Real.log t / n + 2) * (t⁻¹ / n)) t := by
    simpa only [Function.comp_def] using hS.comp t hu
  have hB : HasDerivAt (fun s : ℝ => s⁻¹ / n) (-(t ^ 2)⁻¹ / n) t :=
    (hasDerivAt_inv ht.ne').div_const _
  have hprod := hA.mul hB
  have heq : deriv (logCut n) =ᶠ[𝓝 t]
      fun s : ℝ => deriv Real.smoothTransition (Real.log s / n + 2) * (s⁻¹ / n) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_logCut hs).deriv
  convert hprod.congr_of_eventuallyEq heq using 1 <;> ring

/-- The second derivative of `logCut` in positive coordinates. -/
theorem deriv_deriv_logCut {n : ℕ} {t : ℝ} (ht : 0 < t) :
    deriv (deriv (logCut n)) t =
      deriv (deriv Real.smoothTransition) (Real.log t / n + 2) * (t⁻¹ / n) ^ 2 -
        deriv Real.smoothTransition (Real.log t / n + 2) * (t ^ 2)⁻¹ / n :=
  (hasDerivAt_deriv_logCut ht).deriv

/-- The cancellation in the two-dimensional radial Laplacian of `logCut`. -/
theorem logCut_radial_laplacian {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    4 * deriv (logCut n) t + 4 * t * deriv (deriv (logCut n)) t =
      4 * deriv (deriv Real.smoothTransition) (Real.log t / n + 2) / ((n : ℝ) ^ 2 * t) := by
  rw [(hasDerivAt_logCut ht).deriv, deriv_deriv_logCut ht]
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp
  ring

/-- Absolute value of the radial two-dimensional Laplacian density. -/
def lapCutEnergy (n : ℕ) (s : ℝ) : ℝ :=
  |4 * deriv (logCut n) s + 4 * s * deriv (deriv (logCut n)) s|

theorem continuous_deriv_deriv_logCut {n : ℕ} (hn : 0 < n) :
    Continuous (deriv (deriv (logCut n))) := by
  have h := (contDiff_infty_iff_deriv.mp (contDiff_logCut hn)).2
  exact h.continuous_deriv (by simp)

theorem continuous_lapCutEnergy {n : ℕ} (hn : 0 < n) : Continuous (lapCutEnergy n) := by
  unfold lapCutEnergy
  exact ((continuous_const.mul (continuous_deriv_logCut hn)).add
    ((continuous_const.mul continuous_id).mul (continuous_deriv_deriv_logCut hn))).abs

theorem deriv_deriv_logCut_eq_zero_of_lt {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t < Real.exp (-2 * n)) : deriv (deriv (logCut n)) t = 0 := by
  have h : logCut n =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact logCut_eq_zero hn hs
  simpa using h.deriv.deriv.eq_of_nhds

theorem deriv_deriv_logCut_eq_zero_of_gt {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : Real.exp (-n) < t) : deriv (deriv (logCut n)) t = 0 := by
  have h : logCut n =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact logCut_eq_one hn hs.le
  simpa using h.deriv.deriv.eq_of_nhds

theorem lapCutEnergy_nonneg (n : ℕ) (s : ℝ) : 0 ≤ lapCutEnergy n s :=
  abs_nonneg _

theorem lapCutEnergy_eq_zero_of_lt {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs : s < Real.exp (-2 * n)) : lapCutEnergy n s = 0 := by
  simp [lapCutEnergy, deriv_logCut_eq_zero_of_lt hn hs,
    deriv_deriv_logCut_eq_zero_of_lt hn hs]

theorem lapCutEnergy_eq_zero_of_gt {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs : Real.exp (-n) < s) : lapCutEnergy n s = 0 := by
  simp [lapCutEnergy, deriv_logCut_eq_zero_of_gt hn hs,
    deriv_deriv_logCut_eq_zero_of_gt hn hs]

/-- The first derivative of the smooth transition has compact support. -/
theorem hasCompactSupport_deriv_smoothTransition :
    HasCompactSupport (deriv Real.smoothTransition) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_
  rcases not_and_or.mp hx with h | h
  · have h' : x < 0 := lt_of_not_ge h
    have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h'] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const]
  · have h' : 1 < x := lt_of_not_ge h
    have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h'] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    rw [hev.deriv_eq, deriv_const]

/-- A global bound for the second derivative of the smooth transition. -/
theorem exists_bound_second_deriv_smoothTransition :
    ∃ C, 0 ≤ C ∧ ∀ x, |deriv (deriv Real.smoothTransition) x| ≤ C := by
  have hcontDiff : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp (Real.smoothTransition.contDiff (n := ⊤))).2
  have hcont : Continuous (deriv (deriv Real.smoothTransition)) :=
    hcontDiff.continuous_deriv (by simp)
  have hsupp : HasCompactSupport (deriv (deriv Real.smoothTransition)) :=
    hasCompactSupport_deriv_smoothTransition.deriv
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hsupp
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun x => by
    simpa [Real.norm_eq_abs] using hC x⟩

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

theorem lapCutEnergy_eq_of_pos {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    lapCutEnergy n s =
      |4 * deriv (deriv Real.smoothTransition) (Real.log s / n + 2) / ((n : ℝ) ^ 2 * s)| := by
  unfold lapCutEnergy
  rw [logCut_radial_laplacian hn hs]

/-- One-dimensional radial bound for the absolute Laplacian density. -/
theorem integral_Ioi_lapCutEnergy_le {n : ℕ} (hn : 0 < n) {C : ℝ}
    (hC : ∀ x, |deriv (deriv Real.smoothTransition) x| ≤ C) :
    ∫ y in Ioi (0 : ℝ), y * lapCutEnergy n (y ^ 2) ≤ 2 * C / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set a := Real.exp (-(n : ℝ))
  set b := Real.exp (-(n : ℝ) / 2)
  have ha : 0 < a := Real.exp_pos _
  have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  set g : ℝ → ℝ := (Icc a b).indicator fun y => 4 * C / (n : ℝ) ^ 2 * y⁻¹
  have hpt : ∀ y ∈ Ioi (0 : ℝ), y * lapCutEnergy n (y ^ 2) ≤ g y := by
    intro y hy
    have hy : 0 < y := hy
    have hg0 : 0 ≤ g y := by
      simp only [g, indicator]
      split_ifs
      · positivity
      · exact le_rfl
    by_cases h1 : y ^ 2 < Real.exp (-2 * n)
    · simp [lapCutEnergy_eq_zero_of_lt hn h1, hg0]
    by_cases h2 : Real.exp (-n) < y ^ 2
    · simp [lapCutEnergy_eq_zero_of_gt hn h2, hg0]
    push Not at h1 h2
    have hsq : ∀ x : ℝ, Real.exp x ^ 2 = Real.exp (2 * x) := fun x => by
      rw [sq, ← Real.exp_add]
      ring_nf
    have hya : a ≤ y := by
      have : a ^ 2 ≤ y ^ 2 := by rw [hsq]; convert h1 using 2; ring
      exact (pow_le_pow_iff_left₀ ha.le hy.le two_ne_zero).mp this
    have hyb : y ≤ b := by
      have : y ^ 2 ≤ b ^ 2 := by rw [hsq]; convert h2 using 2; ring
      exact (pow_le_pow_iff_left₀ hy.le (Real.exp_pos _).le two_ne_zero).mp this
    have hgy : g y = 4 * C / (n : ℝ) ^ 2 * y⁻¹ := by
      simp only [g, indicator, mem_Icc, hya, hyb, and_self, ite_true]
    rw [hgy]
    have hy2 : 0 < y ^ 2 := by positivity
    rw [lapCutEnergy_eq_of_pos hn hy2]
    have hden : 0 < (n : ℝ) ^ 2 * y ^ 2 := by positivity
    calc
      y * |4 * deriv (deriv Real.smoothTransition) (Real.log (y ^ 2) / n + 2) /
          ((n : ℝ) ^ 2 * y ^ 2)|
          = 4 * |deriv (deriv Real.smoothTransition) (Real.log (y ^ 2) / n + 2)| /
            ((n : ℝ) ^ 2 * y) := by
              rw [abs_div, abs_mul, abs_of_pos hden, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              field_simp
      _ ≤ 4 * C / ((n : ℝ) ^ 2 * y) := by
        gcongr
        exact hC _
      _ = 4 * C / (n : ℝ) ^ 2 * y⁻¹ := by ring
  have hLc : Continuous fun y : ℝ => y * lapCutEnergy n (y ^ 2) :=
    continuous_id.mul ((continuous_lapCutEnergy hn).comp (continuous_pow 2))
  have hLs : HasCompactSupport fun y : ℝ => y * lapCutEnergy n (y ^ 2) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -b) (b := b)) fun y hy => ?_
    have hy' : b < |y| := by
      rcases not_and_or.mp hy with h | h
      · rw [abs_of_neg (by have := Real.exp_pos (-(n : ℝ) / 2); linarith)]
        linarith
      · rw [abs_of_pos (by have := Real.exp_pos (-(n : ℝ) / 2); linarith)]
        linarith
    have : Real.exp (-n) < y ^ 2 := by
      have hb2 : b ^ 2 = Real.exp (-n) := by
        rw [sq, ← Real.exp_add]
        ring_nf
      rw [← hb2, ← sq_abs y]
      exact pow_lt_pow_left₀ hy' (Real.exp_pos _).le two_ne_zero
    simp [lapCutEnergy_eq_zero_of_gt hn this]
  have hgi : Integrable g := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    exact ContinuousOn.integrableOn_Icc (continuousOn_const.mul
      (continuousOn_inv₀.mono fun y hy => (ha.trans_le hy.1).ne'))
  calc ∫ y in Ioi (0 : ℝ), y * lapCutEnergy n (y ^ 2)
      ≤ ∫ y in Ioi (0 : ℝ), g y :=
        setIntegral_mono_on (hLc.integrable_of_hasCompactSupport hLs).integrableOn
          hgi.integrableOn measurableSet_Ioi hpt
    _ = ∫ y in Icc a b, 4 * C / (n : ℝ) ^ 2 * y⁻¹ := by
        rw [setIntegral_indicator measurableSet_Icc,
          show Ioi (0 : ℝ) ∩ Icc a b = Icc a b from inter_eq_right.mpr fun y hy => ha.trans_le hy.1]
    _ = 4 * C / (n : ℝ) ^ 2 * Real.log (b / a) := by
        rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
          integral_inv_of_pos ha (Real.exp_pos _)]
    _ = 2 * C / n := by
        rw [Real.log_div (Real.exp_pos _).ne' ha.ne', Real.log_exp, Real.log_exp]
        field_simp
        ring

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

/-- The absolute Laplacian density of one logarithmic plane cutoff has `O(1/n)` integral. -/
theorem integral_lapCutEnergy_plane_le {P : Type} [Fintype P] (hP : Fintype.card P = 2)
    {n : ℕ} (hn : 0 < n) {C : ℝ}
    (hC : ∀ x, |deriv (deriv Real.smoothTransition) x| ≤ C) :
    ∫ y : EuclideanSpace ℝ P, lapCutEnergy n (‖y‖ ^ 2) ≤ 4 * π * C / n := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hrad := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ P))
    (fun r : ℝ => lapCutEnergy n (r ^ 2))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ P) = 2 := by simp [hP]
  have hball : (volume : Measure (EuclideanSpace ℝ P)).real (Metric.ball 0 1) = π := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 1) (by rw [hdim]) 0 1]
    simp [Real.pi_pos.le]
  rw [hrad, hdim, hball]
  have h1 := integral_Ioi_lapCutEnergy_le hn hC
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  calc 2 * (π * ∫ y in Ioi (0 : ℝ), y * lapCutEnergy n (y ^ 2))
      = (2 * π) * ∫ y in Ioi (0 : ℝ), y * lapCutEnergy n (y ^ 2) := by ring
    _ ≤ (2 * π) * (2 * C / n) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4 * π * C / n := by ring

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The coordinate line through `x`, with `k`-th coordinate equal to `t`. -/
def coordLine (k : Fin d) (x : 𝔼) (t : ℝ) : 𝔼 :=
  x + (t - x k) • EuclideanSpace.single k 1

@[simp] theorem coordLine_apply (k j : Fin d) (x : 𝔼) (t : ℝ) :
    coordLine k x t j = if j = k then t else x j := by
  classical
  simp only [coordLine, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single_apply]
  by_cases h : j = k
  · subst j
    simp
  · simp [h]

@[simp] theorem coordLine_self (k : Fin d) (x : 𝔼) : coordLine k x (x k) = x := by
  ext j
  rw [coordLine_apply]
  by_cases h : j = k
  · subst j
    simp
  · simp [h]

/-- Second derivative of a `C²` scalar composition, in a form convenient for coordinate lines. -/
theorem deriv_deriv_comp_of_contDiff_two {h q q' : ℝ → ℝ} {q'' : ℝ} {t₀ : ℝ}
    (hh : ContDiff ℝ 2 h) (hq : ∀ t, HasDerivAt q (q' t) t)
    (hq' : HasDerivAt q' q'' t₀) :
    deriv (deriv (h ∘ q)) t₀ =
      deriv (deriv h) (q t₀) * (q' t₀) ^ 2 + deriv h (q t₀) * q'' := by
  have hfirst : deriv (h ∘ q) = fun t => deriv h (q t) * q' t := by
    funext t
    exact ((hh.differentiable (by norm_num) (q t)).hasDerivAt.comp t (hq t)).deriv
  rw [hfirst]
  have hsecond : HasDerivAt (fun t => deriv h (q t) * q' t)
      ((deriv (deriv h) (q t₀) * q' t₀) * q' t₀ + deriv h (q t₀) * q'') t₀ :=
    ((hh.differentiable_deriv_two (q t₀)).hasDerivAt.comp t₀ (hq t₀)).mul hq'
  rw [hsecond.deriv]
  ring

/-- The Euclidean coordinate Laplacian, as the sum of second derivatives on coordinate lines. -/
def euclideanCoordLaplacian (f : 𝔼 → ℝ) (x : 𝔼) : ℝ :=
  ∑ k : Fin d, deriv (deriv (fun t : ℝ => f (coordLine k x t))) (x k)

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem planeSq_coordLine {i₀ i₁ : Fin d} (hi : i₀ ≠ i₁) (k : Fin d) (x : 𝔼) (t : ℝ) :
    planeSq i₀ i₁ (coordLine k x t) =
      if k = i₀ then t ^ 2 + x i₁ ^ 2 else
        if k = i₁ then x i₀ ^ 2 + t ^ 2 else planeSq i₀ i₁ x := by
  classical
  by_cases h₀ : k = i₀
  · subst k
    simp [planeSq, hi, Ne.symm hi]
  by_cases h₁ : k = i₁
  · subst k
    simp [planeSq, hi, Ne.symm hi, h₀]
  · simp [planeSq, h₀, h₁, Ne.symm h₀, Ne.symm h₁]

theorem deriv_deriv_planeCut_coordLine {n : ℕ} (hn : 0 < n) {i₀ i₁ : Fin d}
    (hi : i₀ ≠ i₁) (k : Fin d) (x : 𝔼) :
    deriv (deriv (fun t : ℝ => planeCut n i₀ i₁ (coordLine k x t))) (x k) =
      if k = i₀ then
        deriv (deriv (logCut n)) (planeSq i₀ i₁ x) * (2 * x i₀) ^ 2 +
          deriv (logCut n) (planeSq i₀ i₁ x) * 2
      else if k = i₁ then
        deriv (deriv (logCut n)) (planeSq i₀ i₁ x) * (2 * x i₁) ^ 2 +
          deriv (logCut n) (planeSq i₀ i₁ x) * 2
      else 0 := by
  classical
  by_cases h₀ : k = i₀
  · subst k
    simp only [if_pos rfl]
    have hfun : (fun t : ℝ => planeCut n i₀ i₁ (coordLine i₀ x t)) =
        logCut n ∘ (fun t : ℝ => t ^ 2 + x i₁ ^ 2) := by
      funext t
      simp [planeCut, Function.comp_def, planeSq_coordLine hi]
    rw [hfun]
    have hq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 + x i₁ ^ 2) (2 * t) t := by
      intro t
      simpa using (hasDerivAt_pow 2 t).add_const (x i₁ ^ 2)
    have hq' : HasDerivAt (fun t : ℝ => 2 * t) 2 (x i₀) := by
      simpa using HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id (x i₀))
    simpa [Function.comp_def, planeSq] using
      (deriv_deriv_comp_of_contDiff_two (h := logCut n)
        (q := fun t : ℝ => t ^ 2 + x i₁ ^ 2) (q' := fun t : ℝ => 2 * t)
        (q'' := 2) (t₀ := x i₀) ((contDiff_logCut hn).of_le (by norm_num)) hq hq')
  by_cases h₁ : k = i₁
  · subst k
    simp only [if_neg (Ne.symm hi), if_pos rfl]
    have hfun : (fun t : ℝ => planeCut n i₀ i₁ (coordLine i₁ x t)) =
        logCut n ∘ (fun t : ℝ => x i₀ ^ 2 + t ^ 2) := by
      funext t
      simp [planeCut, Function.comp_def, planeSq_coordLine hi, Ne.symm hi]
    rw [hfun]
    have hq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x i₀ ^ 2 + t ^ 2) (2 * t) t := by
      intro t
      convert (hasDerivAt_pow 2 t).const_add (x i₀ ^ 2) using 1 <;> ring
    have hq' : HasDerivAt (fun t : ℝ => 2 * t) 2 (x i₁) := by
      simpa using HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id (x i₁))
    simpa [Function.comp_def, planeSq, add_comm] using
      (deriv_deriv_comp_of_contDiff_two (h := logCut n)
        (q := fun t : ℝ => x i₀ ^ 2 + t ^ 2) (q' := fun t : ℝ => 2 * t)
        (q'' := 2) (t₀ := x i₁) ((contDiff_logCut hn).of_le (by norm_num)) hq hq')
  · simp only [if_neg h₀, if_neg h₁]
    have hfun : (fun t : ℝ => planeCut n i₀ i₁ (coordLine k x t)) =
        fun _ : ℝ => logCut n (planeSq i₀ i₁ x) := by
      funext t
      simp [planeCut, planeSq_coordLine hi, h₀, h₁]
    rw [hfun]
    simp

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The exact Euclidean coordinate Laplacian of one plane cutoff. -/
theorem euclideanCoordLaplacian_planeCut {n : ℕ} (hn : 0 < n) {i₀ i₁ : Fin d}
    (hi : i₀ ≠ i₁) (x : 𝔼) :
    euclideanCoordLaplacian (planeCut n i₀ i₁) x =
      4 * deriv (logCut n) (planeSq i₀ i₁ x) +
        4 * planeSq i₀ i₁ x * deriv (deriv (logCut n)) (planeSq i₀ i₁ x) := by
  classical
  unfold euclideanCoordLaplacian
  calc
    (∑ k : Fin d, deriv (deriv (fun t : ℝ => planeCut n i₀ i₁ (coordLine k x t))) (x k)) =
        ∑ k ∈ ({i₀, i₁} : Finset (Fin d)),
          deriv (deriv (fun t : ℝ => planeCut n i₀ i₁ (coordLine k x t))) (x k) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hk₀ : k ≠ i₀ := by
        intro h
        subst k
        exact hk (by simp)
      have hk₁ : k ≠ i₁ := by
        intro h
        subst k
        exact hk (by simp)
      rw [deriv_deriv_planeCut_coordLine hn hi k x]
      simp [hk₀, hk₁]
    _ = _ := by
      rw [Finset.sum_pair hi, deriv_deriv_planeCut_coordLine hn hi i₀ x,
        deriv_deriv_planeCut_coordLine hn hi i₁ x]
      simp only [if_pos, if_neg (Ne.symm hi), ↓reduceIte]
      unfold planeSq
      ring

theorem abs_euclideanCoordLaplacian_planeCut_le {n : ℕ} (hn : 0 < n) {i₀ i₁ : Fin d}
    (hi : i₀ ≠ i₁) (x : 𝔼) :
    |euclideanCoordLaplacian (planeCut n i₀ i₁) x| ≤
      lapCutEnergy n (planeSq i₀ i₁ x) := by
  rw [euclideanCoordLaplacian_planeCut hn hi]
  exact le_rfl

/-- Explicit `O(1/n)` bound for the absolute Euclidean Laplacian of one plane cutoff. -/
theorem integral_closedBall_abs_euclideanCoordLaplacian_planeCut_le {n : ℕ} (hn : 0 < n)
    {i₀ i₁ : Fin d} (hi : i₀ ≠ i₁) {C : ℝ}
    (hC : ∀ x, |deriv (deriv Real.smoothTransition) x| ≤ C) (R : ℝ) :
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      |euclideanCoordLaplacian (planeCut n i₀ i₁) x|) ≤
      4 * π * C / n *
        (volume (Set.univ.pi fun _ : {i : Fin d // ¬(i = i₀ ∨ i = i₁)} =>
          Icc (-R) R)).toReal := by
  have hcont : Continuous (fun x : 𝔼 => |euclideanCoordLaplacian (planeCut n i₀ i₁) x|) := by
    have heq : (fun x : 𝔼 => |euclideanCoordLaplacian (planeCut n i₀ i₁) x|) =
        fun x => lapCutEnergy n (planeSq i₀ i₁ x) := by
      funext x
      exact le_antisymm (abs_euclideanCoordLaplacian_planeCut_le hn hi x)
        (by rw [euclideanCoordLaplacian_planeCut hn hi]; exact le_rfl)
    rw [heq]
    exact (continuous_lapCutEnergy hn).comp (continuous_planeSq i₀ i₁)
  have hV : 0 ≤ (volume (Set.univ.pi fun _ : {i : Fin d // ¬(i = i₀ ∨ i = i₁)} =>
      Icc (-R) R)).toReal := ENNReal.toReal_nonneg
  calc
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      |euclideanCoordLaplacian (planeCut n i₀ i₁) x|)
        ≤ ∫ x in Metric.closedBall (0 : 𝔼) R, lapCutEnergy n (planeSq i₀ i₁ x) := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_closedBall fun x _ =>
        abs_euclideanCoordLaplacian_planeCut_le hn hi x
      · exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      · exact ((continuous_lapCutEnergy hn).comp (continuous_planeSq i₀ i₁)).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)
    _ ≤ (∫ y : EuclideanSpace ℝ {i : Fin d // i = i₀ ∨ i = i₁},
          lapCutEnergy n (‖y‖ ^ 2)) *
        (volume (Set.univ.pi fun _ : {i : Fin d // ¬(i = i₀ ∨ i = i₁)} =>
          Icc (-R) R)).toReal :=
      integral_closedBall_le_plane hi (fun s _ => lapCutEnergy_nonneg n s)
        (continuous_lapCutEnergy hn) (M := Real.exp (-n))
        (fun s hs => lapCutEnergy_eq_zero_of_gt hn hs) R
    _ ≤ 4 * π * C / n *
        (volume (Set.univ.pi fun _ : {i : Fin d // ¬(i = i₀ ∨ i = i₁)} =>
          Icc (-R) R)).toReal :=
      mul_le_mul_of_nonneg_right (integral_lapCutEnergy_plane_le (card_plane hi) hn hC) hV

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- For `C²` functions, the coordinate-line definition is the usual Fréchet Hessian trace. -/
theorem euclideanCoordLaplacian_eq_fderiv {f : 𝔼 → ℝ} (hf : ContDiff ℝ 2 f) (x : 𝔼) :
    euclideanCoordLaplacian f x =
      ∑ k : Fin d, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1) := by
  classical
  unfold euclideanCoordLaplacian
  apply Finset.sum_congr rfl
  intro k _
  have hline : ∀ t : ℝ, HasDerivAt (coordLine k x) (EuclideanSpace.single k 1) t := by
    intro t
    have h := ((hasDerivAt_id t).sub_const (x k)).smul_const
      (EuclideanSpace.single k (1 : ℝ))
    convert h.const_add x using 1
    · ext y
      rfl
    · simp
  have hsecond := ConicalKahler.deriv_deriv_comp_curve
    (f := f) (γ := coordLine k x) (γ' := fun _ : ℝ => EuclideanSpace.single k (1 : ℝ))
    (γ'' := 0) (s := x k) (by simpa using hf.contDiffAt)
    (Eventually.of_forall hline) (hasDerivAt_const (x k) (EuclideanSpace.single k (1 : ℝ)))
  rw [hsecond]
  simp

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Product formula when the two factors vary in disjoint sets of coordinates. -/
theorem euclideanCoordLaplacian_mul_of_coordinate_constant (s : Finset (Fin d))
    (f g : 𝔼 → ℝ)
    (hg : ∀ k ∈ s, ∀ (y : 𝔼) (t : ℝ), g (coordLine k y t) = g y)
    (hf : ∀ k ∈ sᶜ, ∀ (y : 𝔼) (t : ℝ), f (coordLine k y t) = f y) (x : 𝔼) :
    euclideanCoordLaplacian (f * g) x =
      euclideanCoordLaplacian f x * g x + f x * euclideanCoordLaplacian g x := by
  classical
  let A (h : 𝔼 → ℝ) (k : Fin d) : ℝ :=
    deriv (deriv (fun t : ℝ => h (coordLine k x t))) (x k)
  have hprod_pair : ∀ k ∈ s, A (f * g) k = A f k * g x := by
    intro k hk
    have hfun : (fun t : ℝ => f (coordLine k x t) * g (coordLine k x t)) =
        fun t : ℝ => f (coordLine k x t) * g x := by
      funext t
      rw [hg k hk x t]
    dsimp [A]
    rw [hfun]
    simp only [deriv_mul_const_field']
  have hprod_compl : ∀ k ∈ sᶜ, A (f * g) k = f x * A g k := by
    intro k hk
    have hfun : (fun t : ℝ => f (coordLine k x t) * g (coordLine k x t)) =
        fun t : ℝ => f x * g (coordLine k x t) := by
      funext t
      rw [hf k hk x t]
    dsimp [A]
    rw [hfun]
    simp only [deriv_const_mul_field']
  have hf_zero : ∀ k ∈ sᶜ, A f k = 0 := by
    intro k hk
    have hfun : (fun t : ℝ => f (coordLine k x t)) = fun _ : ℝ => f x := by
      funext t
      exact hf k hk x t
    dsimp [A]
    rw [hfun]
    simp
  have hg_zero : ∀ k ∈ s, A g k = 0 := by
    intro k hk
    have hfun : (fun t : ℝ => g (coordLine k x t)) = fun _ : ℝ => g x := by
      funext t
      exact hg k hk x t
    dsimp [A]
    rw [hfun]
    simp
  have hf_sum : (∑ k ∈ s, A f k) = ∑ k, A f k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    exact hf_zero k (by simpa using hk)
  have hg_sum : (∑ k ∈ sᶜ, A g k) = ∑ k, A g k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    exact hg_zero k (by simpa using hk)
  change (∑ k, A (f * g) k) = (∑ k, A f k) * g x + f x * ∑ k, A g k
  calc
    (∑ k, A (f * g) k) = (∑ k ∈ s, A (f * g) k) + ∑ k ∈ sᶜ, A (f * g) k :=
      (Finset.sum_add_sum_compl s (A (f * g))).symm
    _ = (∑ k ∈ s, A f k * g x) + ∑ k ∈ sᶜ, f x * A g k := by
      congr 1
      · exact Finset.sum_congr rfl hprod_pair
      · exact Finset.sum_congr rfl hprod_compl
    _ = (∑ k ∈ s, A f k) * g x + f x * ∑ k ∈ sᶜ, A g k := by
      rw [Finset.sum_mul, Finset.mul_sum]
    _ = _ := by rw [hf_sum, hg_sum]

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem continuous_euclideanCoordLaplacian {f : 𝔼 → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (euclideanCoordLaplacian f) := by
  classical
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have heq : euclideanCoordLaplacian f = fun x : 𝔼 =>
      ∑ k : Fin d, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1) := by
    funext x
    exact euclideanCoordLaplacian_eq_fderiv hf2 x
  rw [heq]
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hD.continuous_fderiv (by simp)
  apply continuous_finsetSum
  intro k _
  exact (hD2.clm_apply continuous_const).clm_apply continuous_const

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)
variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

theorem coneCoords_component_ne_of_ne (e : RealConeIndex κ ι ≃ Fin d)
    {a b : κ} (hab : a ≠ b) (u v : Fin 2) :
    e (Sum.inl (u, a)) ≠ e (Sum.inl (v, b)) := by
  intro h
  have he := e.injective h
  have hp : (u, a) = (v, b) := Sum.inl.inj he
  exact hab (congrArg Prod.snd hp)

/-- A plane cutoff for `b` is constant on either coordinate line of a different factor `a`. -/
theorem planeCut_coordLine_eq_of_ne (e : RealConeIndex κ ι ≃ Fin d)
    {a b : κ} (hab : a ≠ b) {k : Fin d}
    (hk : k = (coneCoords e a).1 ∨ k = (coneCoords e a).2)
    (n : ℕ) (x : 𝔼) (t : ℝ) :
    planeCut n (coneCoords e b).1 (coneCoords e b).2 (coordLine k x t) =
      planeCut n (coneCoords e b).1 (coneCoords e b).2 x := by
  have hk₀ : k ≠ (coneCoords e b).1 := by
    rcases hk with hk | hk
    · rw [hk]
      simpa [coneCoords] using coneCoords_component_ne_of_ne e hab (0 : Fin 2) (0 : Fin 2)
    · rw [hk]
      simpa [coneCoords] using coneCoords_component_ne_of_ne e hab (1 : Fin 2) (0 : Fin 2)
  have hk₁ : k ≠ (coneCoords e b).2 := by
    rcases hk with hk | hk
    · rw [hk]
      simpa [coneCoords] using coneCoords_component_ne_of_ne e hab (0 : Fin 2) (1 : Fin 2)
    · rw [hk]
      simpa [coneCoords] using coneCoords_component_ne_of_ne e hab (1 : Fin 2) (1 : Fin 2)
  unfold planeCut
  rw [planeSq_coordLine (LogCutoffEnergy.coneCoords_ne_of_equiv e b)]
  simp [hk₀, hk₁]

/-- A plane cutoff is constant on every coordinate line outside its own plane. -/
theorem planeCut_coordLine_eq_of_notMem {n : ℕ} {i₀ i₁ k : Fin d} (hi : i₀ ≠ i₁)
    (hk : k ∉ ({i₀, i₁} : Finset (Fin d))) (x : 𝔼) (t : ℝ) :
    planeCut n i₀ i₁ (coordLine k x t) = planeCut n i₀ i₁ x := by
  classical
  have hk₀ : k ≠ i₀ := by
    intro h
    subst k
    exact hk (by simp)
  have hk₁ : k ≠ i₁ := by
    intro h
    subst k
    exact hk (by simp)
  unfold planeCut
  rw [planeSq_coordLine hi]
  simp [hk₀, hk₁]

/-- The product over factors other than `a` is constant on the two coordinate lines of `a`. -/
theorem cutProd_coordLine_eq_of_notMem (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ)
    (s : Finset κ) {a : κ} (ha : a ∉ s) {k : Fin d}
    (hk : k ∈ ({(coneCoords e a).1, (coneCoords e a).2} : Finset (Fin d)))
    (x : 𝔼) (t : ℝ) :
    _root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n s (coordLine k x t) =
      _root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n s x := by
  classical
  unfold _root_.ConicalKahler.Sobolev.SwarmM10.cutProd
  apply Finset.prod_congr rfl
  intro b hb
  have hba : b ≠ a := by
    intro h
    subst b
    exact ha hb
  have hk' : k = (coneCoords e a).1 ∨ k = (coneCoords e a).2 := by
    simpa using hk
  exact planeCut_coordLine_eq_of_ne e (Ne.symm hba) hk' (n + 1) x t

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)
variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Pointwise Laplacian bound for a product of logarithmic cutoffs on disjoint planes. -/
theorem abs_euclideanCoordLaplacian_cutProd_le (e : RealConeIndex κ ι ≃ Fin d)
    (n : ℕ) (s : Finset κ) (x : 𝔼) :
    |euclideanCoordLaplacian (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x| ≤
      ∑ a ∈ s, |euclideanCoordLaplacian
        (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x| := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [_root_.ConicalKahler.Sobolev.SwarmM10.cutProd, euclideanCoordLaplacian]
  | @insert a s ha ih =>
      have hprod : _root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n (insert a s) =
          (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) *
            _root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n s := by
        funext y
        simp only [_root_.ConicalKahler.Sobolev.SwarmM10.cutProd,
          Finset.prod_insert ha, Pi.mul_apply]
      rw [hprod]
      rw [euclideanCoordLaplacian_mul_of_coordinate_constant
        ({(coneCoords e a).1, (coneCoords e a).2} : Finset (Fin d))
        (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2)
        (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n s)
        (by
          intro k hk y t
          exact cutProd_coordLine_eq_of_notMem e n s ha hk y t)
        (by
          intro k hk y t
          apply planeCut_coordLine_eq_of_notMem (LogCutoffEnergy.coneCoords_ne_of_equiv e a)
          simpa using hk) x]
      calc
        |euclideanCoordLaplacian (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x *
              _root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n s x +
            planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2 x *
              euclideanCoordLaplacian (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x|
            ≤ |euclideanCoordLaplacian
                  (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x| *
                |_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n s x| +
              |planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2 x| *
                |euclideanCoordLaplacian
                  (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x| := by
                rw [← abs_mul, ← abs_mul]
                exact abs_add_le _ _
        _ ≤ |euclideanCoordLaplacian
                (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x| +
              |euclideanCoordLaplacian
                (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x| := by
          have hf0 := planeCut_nonneg (n + 1) (coneCoords e a).1 (coneCoords e a).2 x
          have hf1 := planeCut_le_one (n + 1) (coneCoords e a).1 (coneCoords e a).2 x
          have hg0 := _root_.ConicalKahler.Sobolev.SwarmM10.cutProd_nonneg e n s x
          have hg1 := _root_.ConicalKahler.Sobolev.SwarmM10.cutProd_le_one e n s x
          have h₁ : |euclideanCoordLaplacian
                (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x| *
              |_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n s x| ≤
              |euclideanCoordLaplacian
                (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x| := by
            rw [abs_of_nonneg hg0]
            exact mul_le_of_le_one_right (abs_nonneg _) hg1
          have h₂ : |planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2 x| *
              |euclideanCoordLaplacian
                (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x| ≤
              |euclideanCoordLaplacian
                (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x| := by
            rw [abs_of_nonneg hf0]
            exact mul_le_of_le_one_left (abs_nonneg _) hf1
          exact add_le_add h₁ h₂
        _ ≤ |euclideanCoordLaplacian
                (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x| +
              ∑ b ∈ s, |euclideanCoordLaplacian
                (planeCut (n + 1) (coneCoords e b).1 (coneCoords e b).2) x| :=
          add_le_add_right ih _
        _ = _ := by rw [Finset.sum_insert ha]

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)
variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Explicit `O(1/n)` bound for the all-strata product logarithmic cutoff. -/
theorem integral_closedBall_abs_euclideanCoordLaplacian_cutProd_le {C : ℝ}
    (hC : ∀ x, |deriv (deriv Real.smoothTransition) x| ≤ C)
    (e : RealConeIndex κ ι ≃ Fin d) (R : ℝ) (n : ℕ) :
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      |euclideanCoordLaplacian (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n Finset.univ) x|) ≤
      ∑ a : κ, (4 * π * C / ((n + 1 : ℕ) : ℝ) *
        LogCutoffEnergy.transverseVolume e a R) := by
  classical
  let K : Set 𝔼 := Metric.closedBall 0 R
  let f : κ → 𝔼 → ℝ := fun a =>
    planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2
  have hcont : Continuous (fun x : 𝔼 =>
      |euclideanCoordLaplacian (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n Finset.univ) x|) :=
    (continuous_euclideanCoordLaplacian
      (_root_.ConicalKahler.Sobolev.SwarmM10.contDiff_cutProd e n Finset.univ)).abs
  have hint : IntegrableOn (fun x : 𝔼 =>
      |euclideanCoordLaplacian (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n Finset.univ) x|)
      K volume := by
    exact hcont.continuousOn.integrableOn_compact (by simpa [K] using isCompact_closedBall (0 : 𝔼) R)
  have hfac (a : κ) : IntegrableOn (fun x : 𝔼 => |euclideanCoordLaplacian (f a) x|) K volume := by
    exact (continuous_euclideanCoordLaplacian
      (contDiff_planeCut n.succ_pos (coneCoords e a).1 (coneCoords e a).2)).abs.continuousOn.integrableOn_compact
        (by simpa [K] using isCompact_closedBall (0 : 𝔼) R)
  have hsumint : IntegrableOn (fun x : 𝔼 => ∑ a : κ, |euclideanCoordLaplacian (f a) x|)
      K volume := integrable_finsetSum Finset.univ (fun a _ => hfac a)
  calc
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      |euclideanCoordLaplacian (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n Finset.univ) x|)
        ≤ ∫ x in K, ∑ a : κ, |euclideanCoordLaplacian (f a) x| := by
      apply setIntegral_mono_on hint hsumint (by simpa [K] using measurableSet_closedBall)
      intro x _
      simpa only [K, f] using abs_euclideanCoordLaplacian_cutProd_le e n Finset.univ x
    _ = ∑ a : κ, ∫ x in K, |euclideanCoordLaplacian (f a) x| := by
      rw [integral_finsetSum Finset.univ (fun a _ => hfac a)]
    _ ≤ ∑ a : κ, (4 * π * C / ((n + 1 : ℕ) : ℝ) *
        LogCutoffEnergy.transverseVolume e a R) := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [K, f, LogCutoffEnergy.transverseVolume] using
        (integral_closedBall_abs_euclideanCoordLaplacian_planeCut_le n.succ_pos
          (LogCutoffEnergy.coneCoords_ne_of_equiv e a) hC R)

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)
variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

theorem tendsto_sum_laplacianBound (C : ℝ) (e : RealConeIndex κ ι ≃ Fin d) (R : ℝ) :
    Tendsto (fun n : ℕ => ∑ a : κ, (4 * π * C / ((n + 1 : ℕ) : ℝ) *
      LogCutoffEnergy.transverseVolume e a R)) atTop (𝓝 0) := by
  classical
  have hinv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hfac (a : κ) : Tendsto (fun n : ℕ =>
      4 * π * C / ((n + 1 : ℕ) : ℝ) * LogCutoffEnergy.transverseVolume e a R)
      atTop (𝓝 0) := by
    have h := (hinv.const_mul (4 * π * C)).mul_const (LogCutoffEnergy.transverseVolume e a R)
    simp only [mul_zero, zero_mul] at h
    refine h.congr fun n => ?_
    simp only [div_eq_mul_inv]
  have hsum := tendsto_finsetSum Finset.univ (fun a _ => hfac a)
  simpa using hsum

/-- The all-strata product logarithmic cutoffs have `L¹` Euclidean Laplacian tending to zero
on every fixed closed ball. -/
theorem tendsto_integral_abs_euclideanCoordLaplacian_cutProd
    (e : RealConeIndex κ ι ≃ Fin d) (R : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in Metric.closedBall (0 : 𝔼) R,
      |euclideanCoordLaplacian (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n Finset.univ) x|)
      atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_bound_second_deriv_smoothTransition
  exact squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _)
    (integral_closedBall_abs_euclideanCoordLaplacian_cutProd_le hC e R)
    (tendsto_sum_laplacianBound C e R)

theorem exists_integral_abs_euclideanCoordLaplacian_cutProd_lt
    (e : RealConeIndex κ ι ≃ Fin d) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (∫ x in Metric.closedBall (0 : 𝔼) R,
      |euclideanCoordLaplacian (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n Finset.univ) x|) < ε :=
  ((tendsto_order.1 (tendsto_integral_abs_euclideanCoordLaplacian_cutProd e R)).2 ε hε).exists

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)
variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Cauchy--Schwarz on a closed ball for the gradient of a product cutoff. -/
theorem integral_norm_gradient_cutProd_le_sqrt (e : RealConeIndex κ ι ≃ Fin d)
    (R : ℝ) (n : ℕ) :
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      ‖gradient (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n Finset.univ) x‖) ≤
      √(∫ x in Metric.closedBall (0 : 𝔼) R,
        ‖gradient (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n Finset.univ) x‖ ^ 2) *
        √(volume (Metric.closedBall (0 : 𝔼) R)).toReal := by
  classical
  let K : Set 𝔼 := Metric.closedBall 0 R
  let μ : Measure 𝔼 := volume.restrict K
  let f : 𝔼 → ℝ := fun x =>
    ‖gradient (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n Finset.univ) x‖
  let g : 𝔼 → ℝ := fun _ => 1
  have hgrad : Continuous (fun x : 𝔼 =>
      gradient (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n Finset.univ) x) :=
    (toDual ℝ 𝔼).symm.continuous.comp
      ((_root_.ConicalKahler.Sobolev.SwarmM10.contDiff_cutProd e n Finset.univ).continuous_fderiv
        (by simp))
  have hfmeas : AEStronglyMeasurable f μ := hgrad.norm.aestronglyMeasurable
  have hgmeas : AEStronglyMeasurable g μ := aestronglyMeasurable_const
  have hfsq : Integrable (fun x => f x ^ 2) μ := by
    exact (hgrad.norm.pow 2).continuousOn.integrableOn_compact
      (by simpa [K] using isCompact_closedBall (0 : 𝔼) R)
  have hgsq : Integrable (fun x => g x ^ 2) μ := by
    change IntegrableOn (fun _ : 𝔼 => (1 : ℝ) ^ 2) K volume
    simpa only [one_pow] using
      (integrableOn_const (μ := volume) (s := K) (C := (1 : ℝ))
        (by simpa [K] using (isCompact_closedBall (0 : 𝔼) R).measure_lt_top.ne))
  have hfmem : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfmeas).mpr hfsq
  have hgmem : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgmeas).mpr hgsq
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (by simpa using hfmem) (by simpa using hgmem)
  simpa only [f, g, μ, K, Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), abs_one, one_pow, integral_const, measureReal_def,
    Measure.restrict_apply_univ, smul_eq_mul, mul_one] using h

end ConicalKahler.Sobolev.LogCutoffLaplacian

namespace ConicalKahler.Sobolev.LogCutoffLaplacian

open ConicalKahler.Sobolev

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)
variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The all-strata product logarithmic cutoffs also have `L¹` gradient tending to zero. -/
theorem tendsto_integral_norm_gradient_cutProd (e : RealConeIndex κ ι ≃ Fin d) (R : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in Metric.closedBall (0 : 𝔼) R,
      ‖gradient (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n Finset.univ) x‖)
      atTop (𝓝 0) := by
  have hE : Tendsto (fun n : ℕ => √(∫ x in Metric.closedBall (0 : 𝔼) R,
      ‖gradient (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n Finset.univ) x‖ ^ 2))
      atTop (𝓝 0) := by
    have h := (LogCutoffEnergy.tendsto_euclideanEnergy e R).sqrt
    simp only [Real.sqrt_zero] at h
    simpa only [LogCutoffEnergy.euclideanEnergy] using h
  have hprod := hE.mul_const √(volume (Metric.closedBall (0 : 𝔼) R)).toReal
  simp only [zero_mul] at hprod
  exact squeeze_zero (fun n => integral_nonneg fun x => norm_nonneg _)
    (integral_norm_gradient_cutProd_le_sqrt e R) hprod

theorem exists_integral_norm_gradient_cutProd_lt (e : RealConeIndex κ ι ≃ Fin d)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (∫ x in Metric.closedBall (0 : 𝔼) R,
      ‖gradient (_root_.ConicalKahler.Sobolev.SwarmM10.cutProd e n Finset.univ) x‖) < ε :=
  ((tendsto_order.1 (tendsto_integral_norm_gradient_cutProd e R)).2 ε hε).exists

end ConicalKahler.Sobolev.LogCutoffLaplacian
