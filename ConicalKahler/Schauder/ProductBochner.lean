module

public import ConicalKahler.Schauder.Statement
public import ConicalKahler.Schauder.DivergenceAux
public import ConicalKahler.Schauder.EvalContinuous
public import ConicalKahler.Schauder.FlattenMap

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

lemma contDiffAt_pd_m9 {V : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι} {n : ℕ}
    (hV : ContDiffAt ℝ (n + 1) V c) (k : ConeVar κ ι) :
    ContDiffAt ℝ n (pd k V) c := by
  have hD : ContDiffAt ℝ n (fderiv ℝ V) c :=
    hV.fderiv_right (m := n) (by simp)
  have h := hD.clm_apply (contDiffAt_const (c := Pi.single k 1))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hV.eventually (by simp)] with c' hc'
  exact pd_eq_fderiv (hc'.differentiableAt (by norm_num)) k

lemma contDiffAt_polarLift_m9 {y₀ : RealConeModel κ ι}
    (hy₀ : y₀ ∈ regularModel κ ι) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (polarLift (polarOf y₀)) y₀ := by
  rw [contDiffAt_pi]
  intro k
  cases k with
  | r a =>
      exact (swarm_contDiffAt_cone (a := a) (y := y₀) (n := n)).norm ℝ (hy₀ a)
  | s i =>
      exact (EuclideanSpace.proj (𝕜 := ℝ)
        (Sum.inr i : RealConeIndex κ ι)).contDiff.contDiffAt
  | θ a =>
      have h1 : y₀.cone a * Complex.exp (-(Complex.arg (y₀.cone a) : ℂ) * Complex.I) =
          ((‖y₀.cone a‖ : ℝ) : ℂ) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (y₀.cone a)]
        rw [mul_assoc, Complex.norm_mul_exp_arg_mul_I, ← Complex.exp_add]
        simp
      have hmem : y₀.cone a * Complex.exp (-(Complex.arg (y₀.cone a) : ℂ) * Complex.I) ∈
          Complex.slitPlane := by
        rw [h1]
        exact Complex.ofReal_mem_slitPlane.mpr (norm_pos_iff.mpr (hy₀ a))
      have harg : ContDiffAt ℝ n Complex.arg
          (y₀.cone a * Complex.exp (-(Complex.arg (y₀.cone a) : ℂ) * Complex.I)) :=
        swarm_contDiffAt_arg hmem
      have hprod : ContDiffAt ℝ n
          (fun y : RealConeModel κ ι =>
            y.cone a * Complex.exp (-(Complex.arg (y₀.cone a) : ℂ) * Complex.I)) y₀ :=
        swarm_contDiffAt_cone.mul contDiffAt_const
      exact (harg.comp y₀ hprod).add contDiffAt_const

lemma pd_toModel_eq_of_toModel_eq_m9 (v : RealConeModel κ ι → ℝ)
    {c c' : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι) (hc' : c' ∈ regularPolar κ ι)
    (h : c.toModel = c'.toModel) (k : ConeVar κ ι) :
    pd k (fun c => v c.toModel) c = pd k (fun c => v c.toModel) c' := by
  have hr : ∀ a, c' (.r a) = c (.r a) := fun a => by
    have h1 := congrArg (fun y => ‖cone y a‖) h
    simpa [polarMap, abs_of_pos (hc a), abs_of_pos (hc' a)] using h1.symm
  have hθ : ∀ a, ∃ n : ℤ, c' (.θ a) = c (.θ a) + n * (2 * Real.pi) := fun a => by
    have h1 := congrArg (fun y => cone y a) h
    simp only [PolarPoint.cone_toModel, polarMap] at h1
    rw [hr a] at h1
    have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hc a).ne') h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2.symm
    refine ⟨n, ?_⟩
    have h3 := congrArg Complex.im hn
    simpa using h3
  set s : PolarPoint κ ι := c' - c with hs
  have hc's : c' = c + s := by rw [hs, add_sub_cancel]
  have hsr : ∀ a, s (.r a) = 0 := fun a => by rw [hs, Pi.sub_apply, hr a, sub_self]
  have hss : ∀ i, s (.s i) = 0 := fun i => by
    have h1 := congrArg (fun y => eucl y i) h
    simp only [PolarPoint.eucl_toModel] at h1
    rw [hs, Pi.sub_apply, h1, sub_self]
  have hper : ∀ x : PolarPoint κ ι, v (x + s).toModel = v x.toModel := fun x => by
    congr 1
    refine ext_cone_eucl (fun a => ?_) (fun i => ?_)
    · obtain ⟨n, hn⟩ := hθ a
      have hsθ : s (.θ a) = n * (2 * Real.pi) := by rw [hs, Pi.sub_apply, hn]; ring
      simp only [PolarPoint.cone_toModel, Pi.add_apply, hsr a, add_zero, polarMap, hsθ]
      congr 1
      push_cast
      rw [add_mul, Complex.exp_add, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · simp [hss i]
  rw [hc's]
  exact (pd_add_of_periodic (V := fun c => v c.toModel) hper k c).symm

theorem contDiffOn_frameD_m9 (β : κ → ConeAngle) (k : ConeVar κ ι) {n : ℕ}
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ (n + 1) v (regularModel κ ι)) :
    ContDiffOn ℝ n (frameD β k v) (regularModel κ ι) := by
  rw [isOpen_regularModel.contDiffOn_iff] at hv ⊢
  intro y hy
  have hV : ContDiffAt ℝ (n + 1) (fun c : PolarPoint κ ι => v c.toModel) (polarOf y) := by
    have hv' : ContDiffAt ℝ (n + 1) v (polarOf y).toModel := by
      rw [polarOf_toModel]
      exact hv hy
    exact hv'.comp _ PolarPoint.contDiff_toModel.contDiffAt
  have hL : ContDiffAt ℝ n (polarLift (polarOf y)) y :=
    contDiffAt_polarLift_m9 hy
  have hpd : ContDiffAt ℝ n (pd k (fun c : PolarPoint κ ι => v c.toModel))
      (polarLift (polarOf y) y) := by
    rw [polarLift_polarOf]
    exact contDiffAt_pd_m9 hV k
  have hcomp : ContDiffAt ℝ n
      (fun z => pd k (fun c : PolarPoint κ ι => v c.toModel) (polarLift (polarOf y) z)) y :=
    hpd.comp y hL
  have hpd_eq : ∀ z ∈ regularModel κ ι,
      pd k (fun c : PolarPoint κ ι => v c.toModel) (polarOf z) =
        pd k (fun c : PolarPoint κ ι => v c.toModel) (polarLift (polarOf y) z) := by
    intro z hz
    apply pd_toModel_eq_of_toModel_eq_m9 v
      (fun a => polarOf_r_pos hz a) (fun a => by
        change 0 < ‖z.cone a‖
        exact norm_pos_iff.mpr (hz a)) ?_ k
    rw [polarOf_toModel, polarLift_toModel]
  cases k with
  | r a =>
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
      exact hpd_eq z hz
  | s i =>
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
      exact hpd_eq z hz
  | θ a =>
      have hnorm : ContDiffAt ℝ n (fun z : RealConeModel κ ι => ‖z.cone a‖) y :=
        (swarm_contDiffAt_cone (a := a) (y := y) (n := n)).norm ℝ (hy a)
      have hmul : ContDiffAt ℝ n (fun z : RealConeModel κ ι => (β a).beta * ‖z.cone a‖) y :=
        contDiffAt_const.mul hnorm
      have hcoeff : ContDiffAt ℝ n
          (fun z : RealConeModel κ ι => ((β a).beta * ‖z.cone a‖)⁻¹) y := by
        exact (contDiffAt_inv ℝ
          (x := (β a).beta * ‖y.cone a‖)
          (mul_ne_zero (β a).pos.ne' (norm_ne_zero_iff.mpr (hy a)))).comp y hmul
      refine (hcoeff.mul hcomp).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
      change ((β a).beta * ‖z.cone a‖)⁻¹ *
        pd (.θ a) (fun c : PolarPoint κ ι => v c.toModel) (polarOf z) = _
      rw [hpd_eq z hz]

/-- `frameD β k v y` is `Dv(y)` applied to a vector field that is smooth off the singular
set (`pd_r_eq`, `radialVec`, `angularVec`). -/
theorem contDiffOn_frameD (β : κ → ConeAngle) (k : ConeVar κ ι) {n : ℕ}
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ (n + 1) v (regularModel κ ι)) :
    ContDiffOn ℝ n (frameD β k v) (regularModel κ ι) :=
  contDiffOn_frameD_m9 β k hv

/-- **Open.** The operators of `𝒟₂` in the frame. For `c` near `polarOf y` the value of
`frameD β k v` at `c.toModel` is given by the same formula at `c`: `pd k` of `c ↦ v c.toModel` is
`2π`-periodic in the angles (`pd_add_of_periodic`). -/
theorem eval_eq_frameD (β : κ → ConeAngle) {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 2 v (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    (∀ i j, (D2Op.ss i j : D2Op β ι).eval v y = frameD β (.s i) (frameD β (.s j) v) y) ∧
    (∀ a i, (D2Op.rs a i : D2Op β ι).eval v y = frameD β (.r a) (frameD β (.s i) v) y) ∧
    (∀ a i, (D2Op.θs a i : D2Op β ι).eval v y =
      (β a).beta * frameD β (.θ a) (frameD β (.s i) v) y) ∧
    (∀ a b h, (D2Op.rr a b h : D2Op β ι).eval v y = frameD β (.r a) (frameD β (.r b) v) y) ∧
    (∀ a b h, (D2Op.θθ a b h : D2Op β ι).eval v y =
      (β a).beta * (β b).beta * frameD β (.θ a) (frameD β (.θ b) v) y) ∧
    (∀ a b h, (D2Op.rθ a b h : D2Op β ι).eval v y =
      (β b).beta * frameD β (.r a) (frameD β (.θ b) v) y) ∧
    (∀ a, (D2Op.lap a : D2Op β ι).eval v y = frameD β (.r a) (frameD β (.r a) v) y +
      ‖y.cone a‖⁻¹ * frameD β (.r a) v y + frameD β (.θ a) (frameD β (.θ a) v) y) ∧
    (∀ a h, (D2Op.rrPure a h : D2Op β ι).eval v y = frameD β (.r a) (frameD β (.r a) v) y) ∧
    (∀ a h, (D2Op.θθPure a h : D2Op β ι).eval v y =
      (β a).beta ^ 2 * frameD β (.θ a) (frameD β (.θ a) v) y) ∧
    (∀ a h, (D2Op.rθPure a h : D2Op β ι).eval v y =
      (β a).beta * (frameD β (.r a) (frameD β (.θ a) v) y + ‖y.cone a‖⁻¹ * frameD β (.θ a) v y)) := by
  sorry

/-- **Open.** On the regular part `frameDiv β g` is the divergence of the vector field
`∑_k g_k E_k`, where `E_k` are the frame fields (the angular one is `β_a⁻¹` times the Euclidean unit
vector). Then use `integral_divergence_eq_zero`. -/
theorem integral_frameDiv_eq_zero (β : κ → ConeAngle) {g : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hg : ∀ k, ContDiffOn ℝ 1 (g k) (regularModel κ ι))
    (hb : ∃ M : ℝ, ∀ k, ∀ y ∈ regularModel κ ι, |g k y| ≤ M)
    (hs : ∃ R : ℝ, ∀ k y, R < ‖y‖ → g k y = 0) (hi : Integrable (frameDiv β g)) :
    ∫ y, frameDiv β g y = 0 := by
  sorry

/-- **Open.** Two cone factors `j = a`, `k = b`. Identity (i) of the plan: the difference of the
integrands is `frameDiv β g` with `g_Z = (L_k v) (Z v)` for the fields `Z` of `j` and
`g_{Z'} = -∑_Z (Z v) (Z' Z v)` for the fields `Z'` of `k`. Then `integral_frameDiv_eq_zero`. -/
theorem integral_lap_mul_lap (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    {v : RealConeModel κ ι → ℝ} (hv : BochnerFn β v) {a b : κ} (hab : a ≠ b) :
    ∫ y, (D2Op.lap a : D2Op β ι).eval v y * (D2Op.lap b : D2Op β ι).eval v y =
      ∫ y, ((D2Op.rr a b hab : D2Op β ι).eval v y ^ 2 +
        ((β a).beta⁻¹ * (D2Op.rθ b a hab.symm : D2Op β ι).eval v y) ^ 2 +
        ((β b).beta⁻¹ * (D2Op.rθ a b hab : D2Op β ι).eval v y) ^ 2 +
        (((β a).beta * (β b).beta)⁻¹ * (D2Op.θθ a b hab : D2Op β ι).eval v y) ^ 2) := by
  sorry

/-- **Open.** A cone factor and a Euclidean direction, as `integral_lap_mul_lap`. -/
theorem integral_lap_mul_ss (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    {v : RealConeModel κ ι → ℝ} (hv : BochnerFn β v) (a : κ) (i : ι) :
    ∫ y, (D2Op.lap a : D2Op β ι).eval v y * (D2Op.ss i i : D2Op β ι).eval v y =
      ∫ y, ((D2Op.rs a i : D2Op β ι).eval v y ^ 2 +
        ((β a).beta⁻¹ * (D2Op.θs a i : D2Op β ι).eval v y) ^ 2) := by
  sorry

/-- **Open.** Two Euclidean directions, as `integral_lap_mul_lap`. -/
theorem integral_ss_mul_ss (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    {v : RealConeModel κ ι → ℝ} (hv : BochnerFn β v) {i j : ι} (hij : i ≠ j) :
    ∫ y, (D2Op.ss i i : D2Op β ι).eval v y * (D2Op.ss j j : D2Op β ι).eval v y =
      ∫ y, (D2Op.ss i j : D2Op β ι).eval v y ^ 2 := by
  sorry

/-- **Open.** One cone factor with `β_a < 1/2`. Identity (ii) of the plan: with `p = X_a v`,
`q = Y_a v` the determinant `H_rr H_θθ - H_rθ²` is `frameDiv β g` with
`g_{X_a} = p (Y_a q) + (p² + q²) / (2 r)` and `g_{Y_a} = -p (X_a q)`. The field is bounded by the first
part of `exists_first_order_bound`. -/
theorem integral_lap_sq (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    {v : RealConeModel κ ι → ℝ} (hv : BochnerFn β v) {a : κ} (ha : (β a).beta < 1 / 2) :
    ∫ y, (D2Op.lap a : D2Op β ι).eval v y ^ 2 =
      ∫ y, (frameD β (.r a) (frameD β (.r a) v) y ^ 2 +
        2 * frameD β (.r a) (frameD β (.θ a) v) y ^ 2 +
        (frameD β (.θ a) (frameD β (.θ a) v) y + ‖y.cone a‖⁻¹ * frameD β (.r a) v y) ^ 2) := by
  sorry

/-- **Open.** The first-order terms of a cone factor with `β_a < 1/2`.

Boundedness: `∂_θ v` has mean zero on circles, so `|∂_θ v| ≤ 2π sup |∂_θ² v|`, and
`r⁻¹ ∂_r v = Δ_{β_a} v - ∂_r² v - (β_a r)⁻² ∂_θ² v`. Integral: on the circle `t ↦ coneRot a t y`
the function `z = X_a v + i Y_a v` satisfies `z' + i β_a z = β_a r (H_rθ + i H_θθ)`. Apply
`circle_inequality` and integrate over `y`; `coneRot a t` preserves the volume and `r`. -/
theorem exists_first_order_bound (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1) {a : κ}
    (ha : (β a).beta < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : RealConeModel κ ι → ℝ, BochnerFn β v →
      (∃ M : ℝ, ∀ y ∈ regularModel κ ι, |‖y.cone a‖⁻¹ * frameD β (.r a) v y| ≤ M ∧
        |‖y.cone a‖⁻¹ * frameD β (.θ a) v y| ≤ M) ∧
      ∫ y, ((‖y.cone a‖⁻¹ * frameD β (.r a) v y) ^ 2 + (‖y.cone a‖⁻¹ * frameD β (.θ a) v y) ^ 2) ≤
        C * ∫ y, (frameD β (.r a) (frameD β (.θ a) v) y ^ 2 +
          (frameD β (.θ a) (frameD β (.θ a) v) y + ‖y.cone a‖⁻¹ * frameD β (.r a) v y) ^ 2) := by
  sorry

/-! The estimate follows from these identities. -/

theorem ae_mem_regularModel : ∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι := by
  rw [show (∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι) ↔
    ∀ᵐ y : RealConeModel κ ι, ∀ a, y.cone a ≠ 0 from Iff.rfl, ae_all_iff]
  exact fun a => ae_cone_ne_zero a

/-- Bounded functions, continuous off the singular set and zero far away, are integrable. -/
theorem integrable_of_regular {g : RealConeModel κ ι → ℝ} (hg : ContinuousOn g (regularModel κ ι))
    (hM : ∃ M : ℝ, ∀ y ∈ regularModel κ ι, |g y| ≤ M)
    (hR : ∃ R : ℝ, ∀ y ∈ regularModel κ ι, R < ‖y‖ → g y = 0) : Integrable g := by
  obtain ⟨M, hM⟩ := hM
  obtain ⟨R, hR⟩ := hR
  have hm : AEStronglyMeasurable g volume := by
    have h := hg.aestronglyMeasurable (μ := volume) isOpen_regularModel.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_regularModel] at h
  have h1 : IntegrableOn g (closedBall (0 : RealConeModel κ ι) R) := by
    refine Measure.integrableOn_of_bounded (M := M) measure_closedBall_lt_top.ne hm ?_
    filter_upwards [ae_restrict_of_ae ae_mem_regularModel] with y hy
    exact hM y hy
  refine h1.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [ae_mem_regularModel] with y hy hyR
  exact hR y hy (by simpa using hyR)

namespace BochnerFn

variable {β : κ → ConeAngle} {v : RealConeModel κ ι → ℝ}

theorem continuousOn_eval (hv : BochnerFn β v) (D : D2Op β ι) :
    ContinuousOn (D.eval v) (regularModel κ ι) := by
  have h := Sobolev.continuousOn_eval D isOpen_univ (U := v)
    (by rw [univ_inter]; exact hv.contDiffOn.of_le (by norm_num))
  rwa [univ_inter] at h

theorem exists_eval_eq_zero (hv : BochnerFn β v) :
    ∃ R : ℝ, ∀ y, R < ‖y‖ → v =ᶠ[𝓝 y] 0 := by
  obtain ⟨R, hR⟩ := hv.hasCompactSupport.isBounded.subset_closedBall (0 : RealConeModel κ ι)
  refine ⟨R, fun y hy => ?_⟩
  have hy' : y ∉ tsupport v := fun h => by
    have := hR h
    rw [mem_closedBall_zero_iff] at this
    linarith
  exact notMem_tsupport_iff_eventuallyEq.mp hy'

theorem eval_eq_zero_of_eventuallyEq {y : RealConeModel κ ι} (h : v =ᶠ[𝓝 y] 0) (D : D2Op β ι) :
    D.eval v y = 0 := by
  have h1 : (fun c : PolarPoint κ ι => v c.toModel) =ᶠ[𝓝 (polarOf y)] 0 := by
    have h2 : Tendsto (fun c : PolarPoint κ ι => c.toModel) (𝓝 (polarOf y)) (𝓝 y) := by
      have h3 := (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 0)).continuous.tendsto (polarOf y)
      rwa [polarOf_toModel] at h3
    exact h2.eventually h
  rw [D2Op.eval, D2Op.apply_congr h1 D]
  exact D2Op.apply_zero D _

/-- Products of second derivatives are integrable. -/
theorem integrable_mul (hv : BochnerFn β v) (D D' : D2Op β ι) :
    Integrable fun y => D.eval v y * D'.eval v y := by
  obtain ⟨M, hM⟩ := hv.bounded
  obtain ⟨R, hR⟩ := hv.exists_eval_eq_zero
  refine integrable_of_regular ((hv.continuousOn_eval D).mul (hv.continuousOn_eval D'))
    ⟨M * M, fun y hy => ?_⟩ ⟨R, fun y _ hy => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul ((hM y hy).2.2 D) ((hM y hy).2.2 D') (abs_nonneg _)
      ((abs_nonneg _).trans ((hM y hy).2.2 D))
  · rw [eval_eq_zero_of_eventuallyEq (hR y hy), zero_mul]

theorem integrable_sq (hv : BochnerFn β v) (D : D2Op β ι) :
    Integrable fun y => D.eval v y ^ 2 := by
  simpa [sq] using hv.integrable_mul D D

theorem frameD_eq_zero_of_eventuallyEq {y : RealConeModel κ ι} (h : v =ᶠ[𝓝 y] 0)
    (k : ConeVar κ ι) : frameD β k v y = 0 := by
  have h1 : (fun c : PolarPoint κ ι => v c.toModel) =ᶠ[𝓝 (polarOf y)] 0 := by
    have h2 : Tendsto (fun c : PolarPoint κ ι => c.toModel) (𝓝 (polarOf y)) (𝓝 y) := by
      have h3 := (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 0)).continuous.tendsto (polarOf y)
      rwa [polarOf_toModel] at h3
    exact h2.eventually h
  cases k <;> simp [frameD, pd_congr h1]

end BochnerFn

/-- The three pure second derivatives of a cone factor with `β_a < 1/2`. -/
theorem integral_pure_le (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1) {a : κ}
    (ha : (β a).beta < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : RealConeModel κ ι → ℝ, BochnerFn β v →
      ∫ y, (D2Op.rrPure a ha : D2Op β ι).eval v y ^ 2 ≤
        C * ∫ y, (D2Op.lap a : D2Op β ι).eval v y ^ 2 ∧
      ∫ y, (D2Op.θθPure a ha : D2Op β ι).eval v y ^ 2 ≤
        C * ∫ y, (D2Op.lap a : D2Op β ι).eval v y ^ 2 ∧
      ∫ y, (D2Op.rθPure a ha : D2Op β ι).eval v y ^ 2 ≤
        C * ∫ y, (D2Op.lap a : D2Op β ι).eval v y ^ 2 := by
  obtain ⟨C, hC, hfirst⟩ := exists_first_order_bound (ι := ι) β hβ ha
  refine ⟨2 * (1 + C), by positivity, fun v hv => ?_⟩
  obtain ⟨⟨M, hM⟩, hle⟩ := hfirst v hv
  obtain ⟨R, hR⟩ := hv.exists_eval_eq_zero
  have hβ0 := (β a).pos
  -- names
  set L : RealConeModel κ ι → ℝ := (D2Op.lap a : D2Op β ι).eval v with hL
  set A : RealConeModel κ ι → ℝ := (D2Op.rrPure a ha : D2Op β ι).eval v with hA
  set T : RealConeModel κ ι → ℝ := (D2Op.θθPure a ha : D2Op β ι).eval v with hT
  set W : RealConeModel κ ι → ℝ := (D2Op.rθPure a ha : D2Op β ι).eval v with hW
  set P : RealConeModel κ ι → ℝ := fun y => ‖y.cone a‖⁻¹ * frameD β (.r a) v y with hP
  set Q : RealConeModel κ ι → ℝ := fun y => ‖y.cone a‖⁻¹ * frameD β (.θ a) v y with hQ
  set E : RealConeModel κ ι → ℝ := fun y => frameD β (.r a) (frameD β (.θ a) v) y with hE
  set G : RealConeModel κ ι → ℝ := fun y =>
    frameD β (.θ a) (frameD β (.θ a) v) y + ‖y.cone a‖⁻¹ * frameD β (.r a) v y with hG
  -- the relations on the regular part
  have hrel : ∀ y ∈ regularModel κ ι, A y = frameD β (.r a) (frameD β (.r a) v) y ∧
      G y = L y - A y ∧ T y = (β a).beta ^ 2 * (G y - P y) ∧ W y = (β a).beta * (E y + Q y) := by
    intro y hy
    obtain ⟨-, -, -, -, -, -, h7, h8, h9, h10⟩ :=
      eval_eq_frameD β (hv.contDiffOn.of_le (by norm_num)) hy
    have h7' := h7 a
    have h8' := h8 a ha
    have h9' := h9 a ha
    have h10' := h10 a ha
    refine ⟨h8', ?_, ?_, h10'⟩
    · simp only [hG, hL, hA]
      rw [h7', h8']
      ring
    · simp only [hT, hG, hP]
      rw [h9']
      ring
  -- continuity
  have hcA : ContinuousOn A (regularModel κ ι) := hv.continuousOn_eval _
  have hcL : ContinuousOn L (regularModel κ ι) := hv.continuousOn_eval _
  have hcT : ContinuousOn T (regularModel κ ι) := hv.continuousOn_eval _
  have hcW : ContinuousOn W (regularModel κ ι) := hv.continuousOn_eval _
  have hcQ : ContinuousOn Q (regularModel κ ι) :=
    ((continuous_cone a).norm.continuousOn.inv₀ fun y (hy : ∀ a, y.cone a ≠ 0) =>
      (norm_pos_iff.mpr (hy a)).ne').mul
      (contDiffOn_frameD β (.θ a) (n := 2) (by exact_mod_cast hv.contDiffOn)).continuousOn
  have hcE : ContinuousOn E (regularModel κ ι) := by
    refine (((continuousOn_const (c := (β a).beta⁻¹)).mul hcW).sub hcQ).congr fun y hy => ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [(hrel y hy).2.2.2]
    field_simp
    ring
  have hcG : ContinuousOn G (regularModel κ ι) :=
    (hcL.sub hcA).congr fun y hy => (hrel y hy).2.1
  have hcP : ContinuousOn P (regularModel κ ι) := by
    refine (hcG.sub ((continuousOn_const (c := ((β a).beta ^ 2)⁻¹)).mul hcT)).congr fun y hy => ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [(hrel y hy).2.2.1]
    field_simp
    ring
  -- bounds
  obtain ⟨M', hM'⟩ := hv.bounded
  have hbL : ∀ y ∈ regularModel κ ι, |L y| ≤ M' := fun y hy => (hM' y hy).2.2 _
  have hbA : ∀ y ∈ regularModel κ ι, |A y| ≤ M' := fun y hy => (hM' y hy).2.2 _
  have hbW : ∀ y ∈ regularModel κ ι, |W y| ≤ M' := fun y hy => (hM' y hy).2.2 _
  have hbG : ∀ y ∈ regularModel κ ι, |G y| ≤ 2 * M' := fun y hy => by
    rw [(hrel y hy).2.1]
    calc |L y - A y| ≤ |L y| + |A y| := abs_sub _ _
      _ ≤ 2 * M' := by linarith [hbL y hy, hbA y hy]
  have hbE : ∀ y ∈ regularModel κ ι, |E y| ≤ (β a).beta⁻¹ * M' + M := fun y hy => by
    have h1 : E y = (β a).beta⁻¹ * W y - Q y := by
      rw [(hrel y hy).2.2.2]
      field_simp
      ring
    rw [h1]
    calc |(β a).beta⁻¹ * W y - Q y| ≤ |(β a).beta⁻¹ * W y| + |Q y| := abs_sub _ _
      _ ≤ (β a).beta⁻¹ * M' + M := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hβ0)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hbW y hy) (inv_pos.mpr hβ0).le) (hM y hy).2
  -- vanishing far away
  have hzP : ∀ y, R < ‖y‖ → P y = 0 := fun y hy => by
    simp only [hP]
    rw [BochnerFn.frameD_eq_zero_of_eventuallyEq (hR y hy), mul_zero]
  have hzQ : ∀ y, R < ‖y‖ → Q y = 0 := fun y hy => by
    simp only [hQ]
    rw [BochnerFn.frameD_eq_zero_of_eventuallyEq (hR y hy), mul_zero]
  have hzD : ∀ D : D2Op β ι, ∀ y, R < ‖y‖ → D.eval v y = 0 := fun D y hy =>
    BochnerFn.eval_eq_zero_of_eventuallyEq (hR y hy) D
  have hzE : ∀ y ∈ regularModel κ ι, R < ‖y‖ → E y = 0 := fun y hy hyR => by
    have h1 := (hrel y hy).2.2.2
    rw [hzQ y hyR, add_zero, hW, hzD _ y hyR] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hβ0.ne'
  have hzG : ∀ y ∈ regularModel κ ι, R < ‖y‖ → G y = 0 := fun y hy hyR => by
    rw [(hrel y hy).2.1, hL, hA, hzD _ y hyR, hzD _ y hyR, sub_zero]
  -- integrability
  have hsq : ∀ {g : RealConeModel κ ι → ℝ} {K : ℝ}, ContinuousOn g (regularModel κ ι) →
      (∀ y ∈ regularModel κ ι, |g y| ≤ K) → (∀ y ∈ regularModel κ ι, R < ‖y‖ → g y = 0) →
      Integrable fun y => g y ^ 2 := by
    intro g K hg hK hz
    refine integrable_of_regular (hg.pow 2) ⟨K ^ 2, fun y hy => ?_⟩ ⟨R, fun y hy hyR => ?_⟩
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK y hy) 2
    · rw [hz y hy hyR]
      norm_num
  have iA : Integrable fun y => A y ^ 2 := hv.integrable_sq _
  have iE : Integrable fun y => E y ^ 2 := hsq hcE hbE hzE
  have iG : Integrable fun y => G y ^ 2 := hsq hcG hbG hzG
  have iP : Integrable fun y => P y ^ 2 := hsq hcP (fun y hy => (hM y hy).1) fun y _ => hzP y
  have iQ : Integrable fun y => Q y ^ 2 := hsq hcQ (fun y hy => (hM y hy).2) fun y _ => hzQ y
  -- the identity
  have hid : ∫ y, L y ^ 2 = (∫ y, A y ^ 2) + 2 * (∫ y, E y ^ 2) + ∫ y, G y ^ 2 := by
    calc ∫ y, L y ^ 2 = ∫ y, ((A y ^ 2 + 2 * E y ^ 2) + G y ^ 2) := by
          rw [hL, integral_lap_sq β hβ hv ha]
          refine integral_congr_ae ?_
          filter_upwards [ae_mem_regularModel] with y hy
          rw [(hrel y hy).1]
      _ = (∫ y, (A y ^ 2 + 2 * E y ^ 2)) + ∫ y, G y ^ 2 :=
          integral_add (iA.add (iE.const_mul 2)) iG
      _ = _ := by rw [integral_add iA (iE.const_mul 2), integral_const_mul]
  have nA : 0 ≤ ∫ y, A y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have nE : 0 ≤ ∫ y, E y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have nG : 0 ≤ ∫ y, G y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have nP : 0 ≤ ∫ y, P y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have nQ : 0 ≤ ∫ y, Q y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have nL : 0 ≤ ∫ y, L y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hPQ : (∫ y, P y ^ 2) + ∫ y, Q y ^ 2 ≤ C * ∫ y, L y ^ 2 := by
    rw [← integral_add iP iQ]
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ hC)
    calc ∫ y, (E y ^ 2 + G y ^ 2) = (∫ y, E y ^ 2) + ∫ y, G y ^ 2 := integral_add iE iG
      _ ≤ ∫ y, L y ^ 2 := by linarith
  have hβ1 : (β a).beta ≤ 1 := (hβ a).le
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hC nL]
  · calc ∫ y, T y ^ 2 ≤ ∫ y, (2 * G y ^ 2 + 2 * P y ^ 2) := by
          refine integral_mono_ae (hv.integrable_sq _) ((iG.const_mul 2).add (iP.const_mul 2)) ?_
          filter_upwards [ae_mem_regularModel] with y hy
          rw [(hrel y hy).2.2.1, mul_pow]
          have h1 : ((β a).beta ^ 2) ^ 2 ≤ 1 :=
            pow_le_one₀ (by positivity) (pow_le_one₀ hβ0.le hβ1)
          nlinarith [sq_nonneg (G y - P y), sq_nonneg (G y + P y)]
      _ = 2 * (∫ y, G y ^ 2) + 2 * ∫ y, P y ^ 2 := by
          rw [integral_add (iG.const_mul 2) (iP.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 * (1 + C) * ∫ y, L y ^ 2 := by nlinarith
  · calc ∫ y, W y ^ 2 ≤ ∫ y, (2 * E y ^ 2 + 2 * Q y ^ 2) := by
          refine integral_mono_ae (hv.integrable_sq _) ((iE.const_mul 2).add (iQ.const_mul 2)) ?_
          filter_upwards [ae_mem_regularModel] with y hy
          rw [(hrel y hy).2.2.2, mul_pow]
          have h1 : (β a).beta ^ 2 ≤ 1 := pow_le_one₀ hβ0.le hβ1
          nlinarith [sq_nonneg (E y - Q y), sq_nonneg (E y + Q y)]
      _ = 2 * (∫ y, E y ^ 2) + 2 * ∫ y, Q y ^ 2 := by
          rw [integral_add (iE.const_mul 2) (iQ.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 * (1 + C) * ∫ y, L y ^ 2 := by nlinarith

/-- The summands of the Laplacian: `Δ_{β_a}` and `∂_{s_i}²`. -/
def diagOp {β : κ → ConeAngle} : κ ⊕ ι → D2Op β ι
  | .inl a => .lap a
  | .inr i => .ss i i

theorem product_bochner (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1) :
    ∃ C : ℝ, ∀ v : RealConeModel κ ι → ℝ, ContDiffOn ℝ 3 v (regularModel κ ι) →
      HasCompactSupport v →
      (∃ M : ℝ, ∀ y ∈ regularModel κ ι, |v y| ≤ M ∧ ‖fderiv ℝ v y‖ ≤ M ∧
        ∀ D : D2Op β ι, |D.eval v y| ≤ M) →
      ∀ D : D2Op β ι, ∫ y, D.eval v y ^ 2 ≤
        C * ∫ y, paperLaplacian β (fun c => v c.toModel) (polarOf y) ^ 2 := by
  have hpure : ∀ a : κ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ha : (β a).beta < 1 / 2,
      ∀ v : RealConeModel κ ι → ℝ, BochnerFn β v →
      ∫ y, (D2Op.rrPure a ha : D2Op β ι).eval v y ^ 2 ≤
        C * ∫ y, (D2Op.lap a : D2Op β ι).eval v y ^ 2 ∧
      ∫ y, (D2Op.θθPure a ha : D2Op β ι).eval v y ^ 2 ≤
        C * ∫ y, (D2Op.lap a : D2Op β ι).eval v y ^ 2 ∧
      ∫ y, (D2Op.rθPure a ha : D2Op β ι).eval v y ^ 2 ≤
        C * ∫ y, (D2Op.lap a : D2Op β ι).eval v y ^ 2 := fun a => by
    by_cases ha : (β a).beta < 1 / 2
    · obtain ⟨C, hC, h⟩ := integral_pure_le (ι := ι) β hβ ha
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h ha⟩
  choose C hC hCv using hpure
  refine ⟨1 + ∑ a, C a, fun v h3 hs hb D => ?_⟩
  have hv : BochnerFn β v := ⟨h3, hs, hb⟩
  set T : ℝ := ∫ y, paperLaplacian β (fun c => v c.toModel) (polarOf y) ^ 2 with hT
  -- the square of the Laplacian
  have hsum : T = ∑ j : κ ⊕ ι, ∑ k : κ ⊕ ι,
      ∫ y, (diagOp j : D2Op β ι).eval v y * (diagOp k : D2Op β ι).eval v y := by
    rw [hT]
    calc ∫ y, paperLaplacian β (fun c => v c.toModel) (polarOf y) ^ 2
        = ∫ y, ∑ j : κ ⊕ ι, ∑ k : κ ⊕ ι,
          (diagOp j : D2Op β ι).eval v y * (diagOp k : D2Op β ι).eval v y := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          have h1 : paperLaplacian β (fun c => v c.toModel) (polarOf y) =
              ∑ j : κ ⊕ ι, (diagOp j : D2Op β ι).eval v y := by
            rw [Fintype.sum_sum_type]
            rfl
          simp only [h1, sq, Finset.sum_mul_sum]
      _ = _ := by
          rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
            hv.integrable_mul _ _]
          exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ =>
            hv.integrable_mul _ _
  have hcross : ∀ j k : κ ⊕ ι,
      0 ≤ ∫ y, (diagOp j : D2Op β ι).eval v y * (diagOp k : D2Op β ι).eval v y := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      exact integral_nonneg fun y => mul_self_nonneg _
    rcases j with a | i <;> rcases k with b | l
    · rw [show (∫ y, (diagOp (.inl a) : D2Op β ι).eval v y * (diagOp (.inl b) : D2Op β ι).eval v y) =
        _ from integral_lap_mul_lap β hβ hv fun h => hjk (by rw [h])]
      exact integral_nonneg fun y => by positivity
    · rw [show (∫ y, (diagOp (.inl a) : D2Op β ι).eval v y * (diagOp (.inr l) : D2Op β ι).eval v y) =
        _ from integral_lap_mul_ss β hβ hv a l]
      exact integral_nonneg fun y => by positivity
    · simp_rw [mul_comm ((diagOp (.inr i) : D2Op β ι).eval v _)]
      rw [show (∫ y, (diagOp (.inl b) : D2Op β ι).eval v y * (diagOp (.inr i) : D2Op β ι).eval v y) =
        _ from integral_lap_mul_ss β hβ hv b i]
      exact integral_nonneg fun y => by positivity
    · rw [show (∫ y, (diagOp (.inr i) : D2Op β ι).eval v y * (diagOp (.inr l) : D2Op β ι).eval v y) =
        _ from integral_ss_mul_ss β hβ hv fun h => hjk (by rw [h])]
      exact integral_nonneg fun y => by positivity
  have hle : ∀ j k : κ ⊕ ι,
      ∫ y, (diagOp j : D2Op β ι).eval v y * (diagOp k : D2Op β ι).eval v y ≤ T := by
    intro j k
    rw [hsum]
    exact (Finset.single_le_sum (f := fun k => ∫ y, (diagOp j : D2Op β ι).eval v y *
      (diagOp k : D2Op β ι).eval v y) (fun k _ => hcross j k) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, ∫ y, (diagOp j : D2Op β ι).eval v y *
        (diagOp k : D2Op β ι).eval v y) (fun j _ => Finset.sum_nonneg fun k _ => hcross j k)
        (Finset.mem_univ j))
  have hT0 : 0 ≤ T := integral_nonneg fun y => sq_nonneg _
  have hS0 : 0 ≤ ∑ a, C a := Finset.sum_nonneg fun a _ => hC a
  have hone : ∀ {I : ℝ}, I ≤ T → I ≤ (1 + ∑ a, C a) * T := fun {I} hI => by nlinarith
  have hlap : ∀ a : κ, ∫ y, (D2Op.lap a : D2Op β ι).eval v y ^ 2 ≤ T := fun a => by
    simpa only [sq, diagOp] using hle (.inl a) (.inl a)
  have hpureT : ∀ (a : κ) {I : ℝ}, I ≤ C a * ∫ y, (D2Op.lap a : D2Op β ι).eval v y ^ 2 →
      I ≤ (1 + ∑ a, C a) * T := fun a I hI => by
    have h1 : C a ≤ ∑ a, C a := Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ a)
    calc I ≤ C a * ∫ y, (D2Op.lap a : D2Op β ι).eval v y ^ 2 := hI
      _ ≤ C a * T := mul_le_mul_of_nonneg_left (hlap a) (hC a)
      _ ≤ (1 + ∑ a, C a) * T := mul_le_mul_of_nonneg_right (by linarith) hT0
  -- squares with a factor `β ≤ 1`
  have hβsq : ∀ (a : κ) (t : ℝ), t ^ 2 ≤ ((β a).beta⁻¹ * t) ^ 2 := fun a t => by
    have h1 : 1 ≤ (β a).beta⁻¹ := (one_le_inv₀ (β a).pos).mpr (hβ a).le
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h1)
  have hββsq : ∀ (a b : κ) (t : ℝ), t ^ 2 ≤ (((β a).beta * (β b).beta)⁻¹ * t) ^ 2 := fun a b t => by
    have h1 : 1 ≤ ((β a).beta * (β b).beta)⁻¹ :=
      (one_le_inv₀ (mul_pos (β a).pos (β b).pos)).mpr
        (by nlinarith [(β a).pos, (β b).pos, hβ a, hβ b])
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h1)
  have iβ : ∀ (r : ℝ) (D' : D2Op β ι), Integrable fun y => (r * D'.eval v y) ^ 2 := fun r D' => by
    simp only [mul_pow]
    exact (hv.integrable_sq D').const_mul _
  cases D with
  | ss i l =>
    refine hone ?_
    by_cases hil : i = l
    · subst hil
      simpa only [sq, diagOp] using hle (.inr i) (.inr i)
    · rw [← integral_ss_mul_ss β hβ hv hil]
      exact hle (.inr i) (.inr l)
  | rs a i =>
    refine hone (le_trans ?_ (hle (.inl a) (.inr i)))
    refine le_trans ?_ (integral_lap_mul_ss β hβ hv a i).ge
    exact integral_mono (hv.integrable_sq _) ((hv.integrable_sq _).add (iβ _ _)) fun y =>
      le_add_of_nonneg_right (sq_nonneg _)
  | θs a i =>
    refine hone (le_trans ?_ (hle (.inl a) (.inr i)))
    refine le_trans ?_ (integral_lap_mul_ss β hβ hv a i).ge
    exact integral_mono (hv.integrable_sq _) ((hv.integrable_sq _).add (iβ _ _)) fun y =>
      (hβsq a _).trans (le_add_of_nonneg_left (sq_nonneg _))
  | rr a b hab =>
    refine hone (le_trans ?_ (hle (.inl a) (.inl b)))
    refine le_trans ?_ (integral_lap_mul_lap β hβ hv hab).ge
    refine integral_mono (hv.integrable_sq _)
      ((((hv.integrable_sq _).add (iβ _ _)).add (iβ _ _)).add (iβ _ _)) fun y => ?_
    simp only
    nlinarith [sq_nonneg ((β a).beta⁻¹ * (D2Op.rθ b a hab.symm : D2Op β ι).eval v y),
      sq_nonneg ((β b).beta⁻¹ * (D2Op.rθ a b hab : D2Op β ι).eval v y),
      sq_nonneg (((β a).beta * (β b).beta)⁻¹ * (D2Op.θθ a b hab : D2Op β ι).eval v y)]
  | θθ a b hab =>
    refine hone (le_trans ?_ (hle (.inl a) (.inl b)))
    refine le_trans ?_ (integral_lap_mul_lap β hβ hv hab).ge
    refine integral_mono (hv.integrable_sq _)
      ((((hv.integrable_sq _).add (iβ _ _)).add (iβ _ _)).add (iβ _ _)) fun y => ?_
    simp only
    nlinarith [sq_nonneg ((β a).beta⁻¹ * (D2Op.rθ b a hab.symm : D2Op β ι).eval v y),
      sq_nonneg ((β b).beta⁻¹ * (D2Op.rθ a b hab : D2Op β ι).eval v y),
      sq_nonneg ((D2Op.rr a b hab : D2Op β ι).eval v y),
      hββsq a b ((D2Op.θθ a b hab : D2Op β ι).eval v y)]
  | rθ a b hab =>
    refine hone (le_trans ?_ (hle (.inl a) (.inl b)))
    refine le_trans ?_ (integral_lap_mul_lap β hβ hv hab).ge
    refine integral_mono (hv.integrable_sq _)
      ((((hv.integrable_sq _).add (iβ _ _)).add (iβ _ _)).add (iβ _ _)) fun y => ?_
    simp only
    nlinarith [sq_nonneg ((β a).beta⁻¹ * (D2Op.rθ b a hab.symm : D2Op β ι).eval v y),
      sq_nonneg (((β a).beta * (β b).beta)⁻¹ * (D2Op.θθ a b hab : D2Op β ι).eval v y),
      sq_nonneg ((D2Op.rr a b hab : D2Op β ι).eval v y),
      hβsq b ((D2Op.rθ a b hab : D2Op β ι).eval v y)]
  | lap a => exact hone (hlap a)
  | rrPure a h => exact hpureT a (hCv a h v hv).1
  | θθPure a h => exact hpureT a (hCv a h v hv).2.1
  | rθPure a h => exact hpureT a (hCv a h v hv).2.2

end ConicalKahler.Sobolev
