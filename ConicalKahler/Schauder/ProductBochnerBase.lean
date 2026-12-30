module

public import ConicalKahler.Schauder.Statement
public import ConicalKahler.Schauder.DivergenceAux
public import ConicalKahler.Schauder.EvalContinuous

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The singular set does not contribute to the divergence theorem for bounded fields. -/
theorem integral_divergence_eq_zero [NeZero d] (e : RealConeIndex κ ι ≃ Fin d)
    {W : RealConeModel κ ι → RealConeModel κ ι} (hW : ContDiffOn ℝ 1 W (regularModel κ ι))
    (hb : ∃ M : ℝ, ∀ y ∈ regularModel κ ι, ‖W y‖ ≤ M) (hs : ∃ R : ℝ, ∀ y, R < ‖y‖ → W y = 0)
    (hi : Integrable (fun y => divergence W y)) : ∫ y, divergence W y = 0 :=
  SwarmM10.swarm_integral_divergence_eq_zero e hW hb hs hi

private lemma circle_exp_ne_one (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) :
    Complex.exp ((b : ℂ) * (2 * Real.pi : ℂ) * Complex.I) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, mul_zero, zero_mul,
    sub_zero, add_zero, zero_add, mul_one] at him
  have hb : b = (n : ℝ) := by
    have h2 : b * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by simpa using him
    field_simp at h2
    linarith
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
  have hn1 : n < 1 := by exact_mod_cast (show (n : ℝ) < (1 : ℝ) by linarith)
  omega

theorem circle_inequality {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ C : ℝ, ∀ z : ℝ → ℂ, ContDiff ℝ 1 z → (∀ t, z (t + 2 * Real.pi) = z t) →
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖z t‖ ^ 2 ≤
        C * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv z t + (b : ℂ) * Complex.I * z t‖ ^ 2 := by
  set T : ℝ := 2 * Real.pi with hTdef
  have hT : 0 < T := by rw [hTdef]; positivity
  have hexp_ne_one : Complex.exp ((b : ℂ) * (T : ℂ) * Complex.I) ≠ 1 := by
    have h := circle_exp_ne_one b hb0 hb1
    simpa [hTdef] using h
  set d : ℝ := ‖Complex.exp ((b : ℂ) * (T : ℂ) * Complex.I) - 1‖ with hddef
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hexp_ne_one)
  refine ⟨T ^ 2 * (1 + d⁻¹) ^ 2, ?_⟩
  intro z hz hper
  set w : ℝ → ℂ := fun t => deriv z t + (b : ℂ) * Complex.I * z t with hwdef
  have hzdiff : Differentiable ℝ z := hz.differentiable (by norm_num)
  have hwcont : Continuous w := by
    have hd' : Continuous (deriv z) := hz.continuous_deriv_one
    exact hd'.add (continuous_const.mul hz.continuous)
  set e : ℝ → ℂ := fun t => Complex.exp ((b : ℂ) * (t : ℂ) * Complex.I) with hedef
  set F : ℝ → ℂ := fun t => e t * z t with hFdef
  have he_norm : ∀ t, ‖e t‖ = 1 := fun t => by
    rw [hedef]
    simp only [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hFderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt F (e t * w t) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => (b : ℂ) * (s : ℂ) * Complex.I)
        ((b : ℂ) * (1 : ℂ) * Complex.I) t := by
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      exact (h0.const_mul (b : ℂ)).mul_const Complex.I
    have hexp : HasDerivAt e (e t * ((b : ℂ) * (1 : ℂ) * Complex.I)) t := by
      simpa [hedef] using hlin.cexp
    have hz' : HasDerivAt z (deriv z t) t := (hzdiff t).hasDerivAt
    have hprod : HasDerivAt (fun s => e s * z s)
        (e t * ((b : ℂ) * (1 : ℂ) * Complex.I) * z t + e t * deriv z t) t :=
      hexp.mul hz'
    have hv : e t * ((b : ℂ) * (1 : ℂ) * Complex.I) * z t + e t * deriv z t = e t * w t := by
      simp only [w]
      ring
    rw [← hv]
    exact hprod
  have hint : IntervalIntegrable (fun t => e t * w t) volume 0 T := by
    have hec : Continuous e := by fun_prop
    exact (hec.mul hwcont).intervalIntegrable _ _
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) hFderiv hint
  have hzper : z T = z 0 := by
    have h := hper 0
    have hT' : (0:ℝ) + 2 * Real.pi = T := by rw [hTdef]; ring
    rwa [hT'] at h
  have hrel : (Complex.exp ((b : ℂ) * (T : ℂ) * Complex.I) - 1) * z 0 =
      ∫ t in (0 : ℝ)..T, e t * w t := by
    have h0 : F T - F 0 = (Complex.exp ((b : ℂ) * (T : ℂ) * Complex.I) - 1) * z 0 := by
      simp only [F, e, hzper]
      simp [sub_mul, one_mul]
    rw [← h0, ← hfund]
  have hz0_bound : ‖z 0‖ ≤ d⁻¹ * ∫ t in (0 : ℝ)..T, ‖w t‖ := by
    have h1 : d * ‖z 0‖ ≤ ∫ t in (0 : ℝ)..T, ‖w t‖ := by
      calc d * ‖z 0‖
          = ‖(Complex.exp ((b : ℂ) * (T : ℂ) * Complex.I) - 1) * z 0‖ := by
              rw [norm_mul]
        _ = ‖∫ t in (0 : ℝ)..T, e t * w t‖ := by rw [hrel]
        _ ≤ ∫ t in (0 : ℝ)..T, ‖e t * w t‖ :=
              intervalIntegral.norm_integral_le_integral_norm hT.le
        _ = ∫ t in (0 : ℝ)..T, ‖w t‖ := by
              refine intervalIntegral.integral_congr (fun t _ => ?_)
              rw [norm_mul, he_norm, one_mul]
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hd).mpr (by simpa [mul_comm] using h1)
  -- pointwise bound for t ∈ [[0,T]]
  have hzt_bound : ∀ t ∈ uIcc (0 : ℝ) T, ‖z t‖ ≤
      (1 + d⁻¹) * ∫ s in (0 : ℝ)..T, ‖w s‖ := by
    intro t ht
    have htIcc : t ∈ Icc (0:ℝ) T := (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩) ht
    have ht0 : 0 ≤ t := htIcc.1
    have htT : t ≤ T := htIcc.2
    have hzt : ‖z t‖ = ‖F t‖ := by
      rw [hFdef, norm_mul, he_norm, one_mul]
    rw [hzt]
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T :=
      uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc htIcc)
    have hFderiv' : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt F (e s * w s) s :=
      fun s hs => hFderiv s (hsub hs)
    have hintt : IntervalIntegrable (fun s => e s * w s) volume 0 t := by
      have hec : Continuous e := by fun_prop
      exact (hec.mul hwcont).intervalIntegrable _ _
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      hFderiv' hintt
    have hsplit : F t = F 0 + ∫ s in (0 : ℝ)..t, e s * w s := by
      rw [hft]; ring
    have hF0 : ‖F 0‖ = ‖z 0‖ := by
      rw [hFdef]; simp [hedef]
    calc ‖F t‖ = ‖F 0 + ∫ s in (0 : ℝ)..t, e s * w s‖ := by rw [hsplit]
      _ ≤ ‖F 0‖ + ‖∫ s in (0 : ℝ)..t, e s * w s‖ := norm_add_le _ _
      _ ≤ ‖z 0‖ + ∫ s in (0 : ℝ)..t, ‖e s * w s‖ := by
            gcongr
            · exact hF0.le
            · exact intervalIntegral.norm_integral_le_integral_norm ht0
      _ = ‖z 0‖ + ∫ s in (0 : ℝ)..t, ‖w s‖ := by
            congr 1
            refine intervalIntegral.integral_congr (fun s _ => ?_)
            rw [norm_mul, he_norm, one_mul]
      _ ≤ (d⁻¹ * ∫ s in (0 : ℝ)..T, ‖w s‖) + ∫ s in (0 : ℝ)..T, ‖w s‖ := by
            exact add_le_add hz0_bound
              (intervalIntegral.integral_mono_interval (μ := volume) (c := 0) (d := T) le_rfl ht0 htT
                (Filter.Eventually.of_forall (fun s => norm_nonneg _))
                (hwcont.norm.intervalIntegrable (μ := volume) 0 T))
      _ = (1 + d⁻¹) * ∫ s in (0 : ℝ)..T, ‖w s‖ := by ring
  -- integrate the square
  have hI : 0 ≤ ∫ s in (0 : ℝ)..T, ‖w s‖ :=
    intervalIntegral.integral_nonneg hT.le (fun s _ => norm_nonneg _)
  calc ∫ t in (0 : ℝ)..T, ‖z t‖ ^ 2
      ≤ ∫ t in (0 : ℝ)..T, ((1 + d⁻¹) * ∫ s in (0 : ℝ)..T, ‖w s‖) ^ 2 := by
        refine intervalIntegral.integral_mono_on hT.le ?_ ?_ ?_
        · exact (hz.continuous.norm.pow 2).intervalIntegrable _ _
        · exact intervalIntegrable_const
        · intro t ht
          have := hzt_bound t (Icc_subset_uIcc ht)
          nlinarith [norm_nonneg (z t), hI]
    _ = T * ((1 + d⁻¹) * ∫ s in (0 : ℝ)..T, ‖w s‖) ^ 2 := by
        simp [intervalIntegral.integral_const]
    _ = T * (1 + d⁻¹) ^ 2 * (∫ s in (0 : ℝ)..T, ‖w s‖) ^ 2 := by ring
    _ ≤ T * (1 + d⁻¹) ^ 2 * (T * ∫ s in (0 : ℝ)..T, ‖w s‖ ^ 2) := by
        gcongr
        have hcs : (∫ s in (0 : ℝ)..T, ‖w s‖) ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, ‖w s‖ ^ 2 := by
          have : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) T)) := by
            constructor; simp
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) T)
            (hwcont.norm.continuousOn)
          have hwmem : MemLp (fun t : ℝ => ‖w t‖) 2 (volume.restrict (Ioc (0:ℝ) T)) := by
            refine MemLp.of_bound hwcont.norm.aestronglyMeasurable C ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact hC t (Ioc_subset_Icc_self ht)
          have h1mem : MemLp (fun _ : ℝ => (1:ℝ)) 2 (volume.restrict (Ioc (0:ℝ) T)) :=
            memLp_const 1
          have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioc (0:ℝ) T))
            (p := 2) (q := 2)
            (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
            (f := fun t : ℝ => ‖w t‖) (g := fun _ : ℝ => (1:ℝ))
            (Filter.Eventually.of_forall (fun t => norm_nonneg _))
            (Filter.Eventually.of_forall (fun _ => zero_le_one))
            (by simpa using hwmem) (by simpa using h1mem)
          have hh' : ∫ t in (0:ℝ)..T, ‖w t‖ ≤
              Real.sqrt (∫ t in (0:ℝ)..T, ‖w t‖ ^ 2) * Real.sqrt T := by
            have e1 : ∫ t in (0:ℝ)..T, ‖w t‖ = ∫ t, ‖w t‖ * 1 ∂(volume.restrict (Ioc (0:ℝ) T)) := by
              rw [intervalIntegral.integral_of_le hT.le]
              simp
            have e2 : (∫ t : ℝ, ‖w t‖ ^ (2:ℝ) ∂(volume.restrict (Ioc (0:ℝ) T)))^(1/2 : ℝ) =
                Real.sqrt (∫ t in (0:ℝ)..T, ‖w t‖ ^ 2) := by
              rw [intervalIntegral.integral_of_le hT.le, Real.sqrt_eq_rpow]
              congr 1
              refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
              simp
            have e3 : (∫ t : ℝ, (1:ℝ) ^ (2:ℝ) ∂(volume.restrict (Ioc (0:ℝ) T)))^(1/2 : ℝ) =
                Real.sqrt T := by
              simp [Real.sqrt_eq_rpow, hT.le]
            rw [← e2, ← e3]
            simpa [e1] using hh
          have hsq := pow_le_pow_left₀ (intervalIntegral.integral_nonneg hT.le (fun t _ => norm_nonneg _)) hh' 2
          rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le (fun t _ => sq_nonneg _)),
            Real.sq_sqrt hT.le, mul_comm] at hsq
          exact hsq
        nlinarith [hcs, hI]
    _ = T ^ 2 * (1 + d⁻¹) ^ 2 * ∫ s in (0 : ℝ)..T, ‖w s‖ ^ 2 := by ring


/-! ### `product_bochner` -/

/-- The unit frame of `g`: `X_a = ∂_{r_a}`, `Y_a = (β_a r_a)⁻¹ ∂_{θ_a}`, `S_i = ∂_{s_i}`. -/
def frameD (β : κ → ConeAngle) (k : ConeVar κ ι) (v : RealConeModel κ ι → ℝ)
    (y : RealConeModel κ ι) : ℝ :=
  match k with
  | .r a => pd (.r a) (fun c => v c.toModel) (polarOf y)
  | .θ a => ((β a).beta * ‖y.cone a‖)⁻¹ * pd (.θ a) (fun c => v c.toModel) (polarOf y)
  | .s i => pd (.s i) (fun c => v c.toModel) (polarOf y)

/-- The divergence of the vector field `∑_k g_k E_k`, `E_k` the frame above. -/
def frameDiv (β : κ → ConeAngle) (g : ConeVar κ ι → RealConeModel κ ι → ℝ)
    (y : RealConeModel κ ι) : ℝ :=
  ∑ a, (frameD β (.r a) (g (.r a)) y + ‖y.cone a‖⁻¹ * g (.r a) y + frameD β (.θ a) (g (.θ a)) y) +
    ∑ i, frameD β (.s i) (g (.s i)) y

/-- The hypotheses of `product_bochner`. -/
structure BochnerFn (β : κ → ConeAngle) (v : RealConeModel κ ι → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 3 v (regularModel κ ι)
  hasCompactSupport : HasCompactSupport v
  bounded : ∃ M : ℝ, ∀ y ∈ regularModel κ ι, |v y| ≤ M ∧ ‖fderiv ℝ v y‖ ≤ M ∧
    ∀ D : D2Op β ι, |D.eval v y| ≤ M
