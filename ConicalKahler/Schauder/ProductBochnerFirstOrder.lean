module

public import ConicalKahler.Schauder.ProductBochnerAux

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev

open RealConeModel
open SwarmM2 SwarmM6

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### Local copies of basic `BochnerFn` lemmas (not yet in `ProductBochnerBase`) -/

theorem fo_ae_mem_regularModel : ∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι := by
  rw [show (∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι) ↔
    ∀ᵐ y : RealConeModel κ ι, ∀ a, y.cone a ≠ 0 from Iff.rfl, ae_all_iff]
  exact fun a => ae_cone_ne_zero a

theorem fo_integrable_of_regular {g : RealConeModel κ ι → ℝ}
    (hg : ContinuousOn g (regularModel κ ι))
    (hM : ∃ M : ℝ, ∀ y ∈ regularModel κ ι, |g y| ≤ M)
    (hR : ∃ R : ℝ, ∀ y ∈ regularModel κ ι, R < ‖y‖ → g y = 0) : Integrable g := by
  obtain ⟨M, hM⟩ := hM
  obtain ⟨R, hR⟩ := hR
  have hm : AEStronglyMeasurable g volume := by
    have h := hg.aestronglyMeasurable (μ := volume) isOpen_regularModel.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem fo_ae_mem_regularModel] at h
  have h1 : IntegrableOn g (closedBall (0 : RealConeModel κ ι) R) := by
    refine Measure.integrableOn_of_bounded (M := M) measure_closedBall_lt_top.ne hm ?_
    filter_upwards [ae_restrict_of_ae fo_ae_mem_regularModel] with y hy
    exact hM y hy
  refine h1.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [fo_ae_mem_regularModel] with y hy hyR
  exact hR y hy (by simpa using hyR)

namespace BochnerFn

variable {β : κ → ConeAngle} {v : RealConeModel κ ι → ℝ}

theorem fo_exists_eval_eq_zero (hv : BochnerFn β v) :
    ∃ R : ℝ, ∀ y, R < ‖y‖ → v =ᶠ[𝓝 y] 0 := by
  obtain ⟨R, hR⟩ := hv.hasCompactSupport.isBounded.subset_closedBall (0 : RealConeModel κ ι)
  refine ⟨R, fun y hy => ?_⟩
  have hy' : y ∉ tsupport v := fun h => by
    have := hR h
    rw [mem_closedBall_zero_iff] at this
    linarith
  exact notMem_tsupport_iff_eventuallyEq.mp hy'

theorem fo_frameD_eq_zero_of_eventuallyEq {β : κ → ConeAngle}
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (h : v =ᶠ[𝓝 y] 0) (k : ConeVar κ ι) : frameD β k v y = 0 := by
  have h1 : (fun c : PolarPoint κ ι => v c.toModel) =ᶠ[𝓝 (polarOf y)] 0 := by
    have h2 : Tendsto (fun c : PolarPoint κ ι => c.toModel) (𝓝 (polarOf y)) (𝓝 y) := by
      have h3 := (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 0)).continuous.tendsto
        (polarOf y)
      rwa [polarOf_toModel] at h3
    exact h2.eventually h
  cases k <;> simp [frameD, pd_congr h1]

end BochnerFn


/-! ### Derivative of first-order frame terms along angular circles -/

lemma hasDerivAt_angularCurve_comp_m5 (β : κ → ConeAngle) {c : PolarPoint κ ι}
    (hc : c ∈ regularPolar κ ι) (a : κ) {g : RealConeModel κ ι → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (angularCurve c a t)) :
    HasDerivAt (fun s => g (angularCurve c a s))
      (dir (vfR a) g (angularCurve c a t)) t := by
  have hcurve : HasDerivAt (angularCurve c a) (vfR a (angularCurve c a t)) t := by
    change HasDerivAt (angularCurve c a) (rotJ a (angularCurve c a t)) t
    rw [rotJ_angularCurve]
    exact hasDerivAt_angularCurve c a t
  have h := hg.hasFDerivAt.comp_hasDerivAt t hcurve
  simpa [Function.comp_def, dir] using h

lemma deriv_angularCurve_comp_m5 (β : κ → ConeAngle) {c : PolarPoint κ ι}
    (hc : c ∈ regularPolar κ ι) (a : κ) {g : RealConeModel κ ι → ℝ}
    (hg : ContDiffOn ℝ 2 g (regularModel κ ι)) (t : ℝ) :
    deriv (fun s => g (angularCurve c a s)) t =
      dir (vfR a) g (angularCurve c a t) := by
  have hmem : angularCurve c a t ∈ regularModel κ ι :=
    SwarmM6.angularCurve_mem_regularModel hc a t
  have hg_at : DifferentiableAt ℝ g (angularCurve c a t) :=
    (hg.contDiffAt (isOpen_regularModel.mem_nhds hmem)).differentiableAt (by norm_num)
  exact (hasDerivAt_angularCurve_comp_m5 β hc a hg_at).deriv

lemma hasDerivAt_dir_X_curve_m5 (β : κ → ConeAngle) {c : PolarPoint κ ι}
    (hc : c ∈ regularPolar κ ι) (a : κ) {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) (t : ℝ) :
    HasDerivAt (fun s => dir (vfX a) v (angularCurve c a s))
      ((β a).beta * ‖(angularCurve c a t).cone a‖ *
        (dir (vfX a) (dir (vfY β a) v) (angularCurve c a t) +
          ‖(angularCurve c a t).cone a‖⁻¹ *
            dir (vfY β a) v (angularCurve c a t))) t := by
  have hmem : angularCurve c a t ∈ regularModel κ ι :=
    SwarmM6.angularCurve_mem_regularModel hc a t
  have hp : ContDiffOn ℝ 2 (dir (vfX a) v) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_two_reg hv ((contDiffOn_vfX (ι := ι) a).of_le (by norm_num))
  have hp_at : DifferentiableAt ℝ (dir (vfX a) v) (angularCurve c a t) :=
    (hp.contDiffAt (isOpen_regularModel.mem_nhds hmem)).differentiableAt (by norm_num)
  have h := hasDerivAt_angularCurve_comp_m5 β hc a hp_at
  have hv2 : ContDiffAt ℝ 2 v (angularCurve c a t) :=
    (hv.contDiffAt (isOpen_regularModel.mem_nhds hmem)).of_le (by norm_num)
  rw [dir_R_eq_mul_dir_Y β a (g := dir (vfX a) v) hmem, dir_Y_dir_X_eq β a hv2 hmem] at h
  convert h using 1

lemma hasDerivAt_dir_Y_curve_m5 (β : κ → ConeAngle) {c : PolarPoint κ ι}
    (hc : c ∈ regularPolar κ ι) (a : κ) {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) (t : ℝ) :
    HasDerivAt (fun s => dir (vfY β a) v (angularCurve c a s))
      ((β a).beta * ‖(angularCurve c a t).cone a‖ *
        dir (vfY β a) (dir (vfY β a) v) (angularCurve c a t)) t := by
  have hmem : angularCurve c a t ∈ regularModel κ ι :=
    SwarmM6.angularCurve_mem_regularModel hc a t
  have hq : ContDiffOn ℝ 2 (dir (vfY β a) v) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_two_reg hv ((contDiffOn_vfY β a).of_le (by norm_num))
  have hq_at : DifferentiableAt ℝ (dir (vfY β a) v) (angularCurve c a t) :=
    (hq.contDiffAt (isOpen_regularModel.mem_nhds hmem)).differentiableAt (by norm_num)
  have h := hasDerivAt_angularCurve_comp_m5 β hc a hq_at
  rw [dir_R_eq_mul_dir_Y β a (g := dir (vfY β a) v) hmem] at h
  exact h

noncomputable def zCurve_m5 (β : κ → ConeAngle) (v : RealConeModel κ ι → ℝ)
    (c : PolarPoint κ ι) (a : κ) (t : ℝ) : ℂ :=
  ((dir (vfX a) v (angularCurve c a t) : ℝ) : ℂ) +
    Complex.I * ((dir (vfY β a) v (angularCurve c a t) : ℝ) : ℂ)

lemma hasDerivAt_zCurve_m5 (β : κ → ConeAngle) {c : PolarPoint κ ι}
    (hc : c ∈ regularPolar κ ι) (a : κ) {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) (t : ℝ) :
    HasDerivAt (zCurve_m5 β v c a)
      ((((β a).beta * ‖(angularCurve c a t).cone a‖ *
          (dir (vfX a) (dir (vfY β a) v) (angularCurve c a t) +
            ‖(angularCurve c a t).cone a‖⁻¹ *
              dir (vfY β a) v (angularCurve c a t)) : ℝ) : ℂ) +
        Complex.I *
          ((((β a).beta * ‖(angularCurve c a t).cone a‖ *
            dir (vfY β a) (dir (vfY β a) v) (angularCurve c a t)) : ℝ) : ℂ)) t := by
  have hp := hasDerivAt_dir_X_curve_m5 β hc a hv t
  have hq := hasDerivAt_dir_Y_curve_m5 β hc a hv t
  have hzp : HasDerivAt (fun s => ((dir (vfX a) v (angularCurve c a s) : ℝ) : ℂ))
      ((((β a).beta * ‖(angularCurve c a t).cone a‖ *
        (dir (vfX a) (dir (vfY β a) v) (angularCurve c a t) +
          ‖(angularCurve c a t).cone a‖⁻¹ *
            dir (vfY β a) v (angularCurve c a t)) : ℝ) : ℂ)) t :=
    hp.ofReal_comp
  have hzq : HasDerivAt
      (fun s => Complex.I * ((dir (vfY β a) v (angularCurve c a s) : ℝ) : ℂ))
      (Complex.I * ((((β a).beta * ‖(angularCurve c a t).cone a‖ *
        dir (vfY β a) (dir (vfY β a) v) (angularCurve c a t)) : ℝ) : ℂ)) t :=
    hq.ofReal_comp.const_mul Complex.I
  exact hzp.add hzq

lemma norm_sq_ofReal_add_I_mul_m5 (x y : ℝ) :
    ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

lemma deriv_zCurve_add_mul_m5 (β : κ → ConeAngle) {c : PolarPoint κ ι}
    (hc : c ∈ regularPolar κ ι) (a : κ) {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) (t : ℝ) :
    deriv (zCurve_m5 β v c a) t +
        ((β a).beta : ℂ) * Complex.I * zCurve_m5 β v c a t =
      (((β a).beta * ‖(angularCurve c a t).cone a‖ : ℝ) : ℂ) *
        (((dir (vfX a) (dir (vfY β a) v) (angularCurve c a t) : ℝ) : ℂ) +
          Complex.I *
            (((dir (vfY β a) (dir (vfY β a) v) (angularCurve c a t) +
              ‖(angularCurve c a t).cone a‖⁻¹ *
                dir (vfX a) v (angularCurve c a t) : ℝ) : ℂ))) := by
  rw [(hasDerivAt_zCurve_m5 β hc a hv t).deriv]
  have hpos : 0 < ‖(angularCurve c a t).cone a‖ :=
    norm_pos_iff.mpr ((SwarmM6.angularCurve_mem_regularModel hc a t) a)
  have hrn : (‖(angularCurve c a t).cone a‖ : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  unfold zCurve_m5
  push_cast
  field_simp [hrn]
  ring_nf
  simp [Complex.I_sq]

lemma contDiff_zCurve_m5 (β : κ → ConeAngle) {c : PolarPoint κ ι}
    (hc : c ∈ regularPolar κ ι) (a : κ) {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContDiff ℝ 1 (zCurve_m5 β v c a) := by
  have hp2 : ContDiffOn ℝ 2 (dir (vfX a) v) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_two_reg hv ((contDiffOn_vfX (ι := ι) a).of_le (by norm_num))
  have hq2 : ContDiffOn ℝ 2 (dir (vfY β a) v) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_two_reg hv ((contDiffOn_vfY β a).of_le (by norm_num))
  have hcomp_p : ContDiff ℝ 2 (fun t => dir (vfX a) v (angularCurve c a t)) :=
    hp2.comp_contDiff (SwarmM6.contDiff_angularCurve c a)
      (fun t => SwarmM6.angularCurve_mem_regularModel hc a t)
  have hcomp_q : ContDiff ℝ 2 (fun t => dir (vfY β a) v (angularCurve c a t)) :=
    hq2.comp_contDiff (SwarmM6.contDiff_angularCurve c a)
      (fun t => SwarmM6.angularCurve_mem_regularModel hc a t)
  have hp1 : ContDiff ℝ 1 (fun t => ((dir (vfX a) v (angularCurve c a t) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hcomp_p.of_le (by norm_num))
  have hq1 : ContDiff ℝ 1 (fun t => ((dir (vfY β a) v (angularCurve c a t) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hcomp_q.of_le (by norm_num))
  exact hp1.add (contDiff_const.mul hq1)

lemma zCurve_periodic_m5 (β : κ → ConeAngle) (v : RealConeModel κ ι → ℝ)
    (c : PolarPoint κ ι) (a : κ) :
    Function.Periodic (zCurve_m5 β v c a) (2 * Real.pi) := by
  intro t
  simp only [zCurve_m5, SwarmM6.angularCurve_periodic]


/-! ### Rotations and angular curves -/

lemma coneRot_add_two_pi_m5 (a : κ) (t : ℝ) (y : RealConeModel κ ι) :
    (coneRot a (t + 2 * Real.pi)) y = (coneRot a t) y := by
  rw [coneRot_apply, coneRot_apply]
  refine ext_cone_eucl (fun b => ?_) (fun i => ?_)
  · simp only [cone_coneRotₗ]
    by_cases hb : b = a
    · subst hb
      simp only [↓reduceIte]
      rw [show (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          (t : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · simp [hb]
  · simp [eucl_coneRotₗ]

lemma angularCurve_polarOf_add_m5 (a : κ) (y : RealConeModel κ ι) (t : ℝ) :
    angularCurve (polarOf y) a (t + polarOf y (.θ a)) = (coneRot a t) y := by
  refine ext_cone_eucl (fun b => ?_) (fun i => ?_)
  · by_cases hb : b = a
    · rw [hb]
      simp only [cone_angularCurve, coneRot_apply, cone_coneRotₗ]
      rw [polarMap, polarOf, polarOf]
      push_cast
      rw [add_mul, Complex.exp_add]
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (y.cone a)]
      ring
    · simp [angularCurve, cone_coneIncl, hb, coneRot_apply, cone_coneRotₗ, polarOf_toModel]
  · simp [angularCurve, coneRot_apply, polarOf_toModel]

/-! ### The circle identity for `z = X_a v + i Y_a v` -/

noncomputable def Ecurve_m5 (β : κ → ConeAngle) (v : RealConeModel κ ι → ℝ)
    (c : PolarPoint κ ι) (a : κ) (t : ℝ) : ℝ :=
  dir (vfX a) (dir (vfY β a) v) (angularCurve c a t)

noncomputable def Scurve_m5 (β : κ → ConeAngle) (v : RealConeModel κ ι → ℝ)
    (c : PolarPoint κ ι) (a : κ) (t : ℝ) : ℝ :=
  dir (vfY β a) (dir (vfY β a) v) (angularCurve c a t) +
    ‖(angularCurve c a t).cone a‖⁻¹ * dir (vfX a) v (angularCurve c a t)

lemma norm_sq_deriv_zCurve_m5 (β : κ → ConeAngle) {c : PolarPoint κ ι}
    (hc : c ∈ regularPolar κ ι) (a : κ) {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) (t : ℝ) :
    ‖deriv (zCurve_m5 β v c a) t +
        ((β a).beta : ℂ) * Complex.I * zCurve_m5 β v c a t‖ ^ 2 =
      ((β a).beta) ^ 2 * ‖(angularCurve c a t).cone a‖ ^ 2 *
        (Ecurve_m5 β v c a t ^ 2 + Scurve_m5 β v c a t ^ 2) := by
  rw [deriv_zCurve_add_mul_m5 β hc a hv t]
  rw [norm_mul, mul_pow, norm_sq_ofReal_add_I_mul_m5]
  have hr : 0 ≤ (β a).beta * ‖(angularCurve c a t).cone a‖ :=
    mul_nonneg (β a).pos.le (norm_nonneg _)
  have hnorm : ‖(((β a).beta * ‖(angularCurve c a t).cone a‖ : ℝ) : ℂ)‖ =
      (β a).beta * ‖(angularCurve c a t).cone a‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  rw [hnorm]
  unfold Ecurve_m5 Scurve_m5
  ring

lemma circle_bound_zCurve_m5 (β : κ → ConeAngle) {c : PolarPoint κ ι}
    (hc : c ∈ regularPolar κ ι) (a : κ) {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) {C0 : ℝ}
    (hC0 : ∀ z : ℝ → ℂ, ContDiff ℝ 1 z → (∀ t, z (t + 2 * Real.pi) = z t) →
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖z t‖ ^ 2 ≤
        C0 * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖deriv z t + ((β a).beta : ℂ) * Complex.I * z t‖ ^ 2) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ‖zCurve_m5 β v c a t‖ ^ 2 ≤
      C0 * ((β a).beta) ^ 2 * (c (.r a)) ^ 2 *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (Ecurve_m5 β v c a t ^ 2 + Scurve_m5 β v c a t ^ 2) := by
  have hzC := contDiff_zCurve_m5 β hc a hv
  have hzP := zCurve_periodic_m5 β v c a
  have h := hC0 _ hzC hzP
  have hint_eq : ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (zCurve_m5 β v c a) t +
          ((β a).beta : ℂ) * Complex.I * zCurve_m5 β v c a t‖ ^ 2 =
      ((β a).beta) ^ 2 * (c (.r a)) ^ 2 *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (Ecurve_m5 β v c a t ^ 2 + Scurve_m5 β v c a t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul (r := ((β a).beta) ^ 2 * (c (.r a)) ^ 2)]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [norm_sq_deriv_zCurve_m5 β hc a hv t]
    have hv2 : ContDiffAt ℝ 2 v (angularCurve c a t) :=
      (hv.contDiffAt (isOpen_regularModel.mem_nhds
        (SwarmM6.angularCurve_mem_regularModel hc a t))).of_le (by norm_num)
    have hrt : ‖(angularCurve c a t).cone a‖ = c (.r a) := by
      rw [cone_angularCurve, norm_polarMap, abs_of_pos (hc a)]
    rw [hrt]
  calc ∫ t in (0 : ℝ)..(2 * Real.pi), ‖zCurve_m5 β v c a t‖ ^ 2
      ≤ C0 * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖deriv (zCurve_m5 β v c a) t +
            ((β a).beta : ℂ) * Complex.I * zCurve_m5 β v c a t‖ ^ 2 := h
    _ = C0 * (((β a).beta) ^ 2 * (c (.r a)) ^ 2 *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (Ecurve_m5 β v c a t ^ 2 + Scurve_m5 β v c a t ^ 2)) := by rw [hint_eq]
    _ = C0 * ((β a).beta) ^ 2 * (c (.r a)) ^ 2 *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (Ecurve_m5 β v c a t ^ 2 + Scurve_m5 β v c a t ^ 2) := by ring



/-! ### The first-order and second-order target functions -/

noncomputable def Pfun_m5 (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  ‖y.cone a‖⁻¹ * frameD β (.r a) v y

noncomputable def Qfun_m5 (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  ‖y.cone a‖⁻¹ * frameD β (.θ a) v y

noncomputable def Efun_m5 (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  frameD β (.r a) (frameD β (.θ a) v) y

noncomputable def Sfun_m5 (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  frameD β (.θ a) (frameD β (.θ a) v) y + ‖y.cone a‖⁻¹ * frameD β (.r a) v y

noncomputable def Afun_m5 (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  Pfun_m5 β a v y ^ 2 + Qfun_m5 β a v y ^ 2

noncomputable def Bfun_m5 (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  Efun_m5 β a v y ^ 2 + Sfun_m5 β a v y ^ 2

lemma frame_rewrites_m5 (β : κ → ConeAngle) (a : κ) {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    Pfun_m5 β a v y = ‖y.cone a‖⁻¹ * dir (vfX a) v y ∧
    Qfun_m5 β a v y = ‖y.cone a‖⁻¹ * dir (vfY β a) v y ∧
    Efun_m5 β a v y = dir (vfX a) (dir (vfY β a) v) y ∧
    Sfun_m5 β a v y =
      dir (vfY β a) (dir (vfY β a) v) y + ‖y.cone a‖⁻¹ * dir (vfX a) v y := by
  have hd : DifferentiableAt ℝ v y :=
    (hv.contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
  have hv2 : ContDiffOn ℝ 2 v (regularModel κ ι) := hv.of_le (by norm_num)
  have hr : frameD β (.r a) v y = dir (vfX a) v y := by
    simpa only [M8.frameField_m8] using M8.frameD_eq_dir_m8 β (.r a) hd hy
  have hθ : frameD β (.θ a) v y = dir (vfY β a) v y := by
    simpa only [M8.frameField_m8] using M8.frameD_eq_dir_m8 β (.θ a) hd hy
  have hE : frameD β (.r a) (frameD β (.θ a) v) y =
      dir (vfX a) (dir (vfY β a) v) y := by
    simpa only [M8.frameField_m8] using
      M8.frameD_frameD_eq_dir_dir_m8 β (.r a) (.θ a) hv2 hy
  have hS : frameD β (.θ a) (frameD β (.θ a) v) y =
      dir (vfY β a) (dir (vfY β a) v) y := by
    simpa only [M8.frameField_m8] using
      M8.frameD_frameD_eq_dir_dir_m8 β (.θ a) (.θ a) hv2 hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Pfun_m5, hr]
  · simp only [Qfun_m5, hθ]
  · simp only [Efun_m5, hE]
  · simp only [Sfun_m5, hθ, hr, hS]

/-! ### Shifting angular circle integrals to rotations -/

lemma intervalIntegral_angularCurve_eq_m5 (a : κ) (y : RealConeModel κ ι)
    (f : RealConeModel κ ι → ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), f (angularCurve (polarOf y) a s) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), f ((coneRot a t) y) := by
  let g : ℝ → ℝ := fun t => f ((coneRot a t) y)
  have hfun : (fun s => f (angularCurve (polarOf y) a s)) =
      fun s => g (s - polarOf y (.θ a)) := by
    funext s
    have h := angularCurve_polarOf_add_m5 a y (s - polarOf y (.θ a))
    have hs : (s - polarOf y (.θ a)) + polarOf y (.θ a) = s := by ring
    rw [hs] at h
    simp [g, h]
  rw [hfun, intervalIntegral.integral_comp_sub_right g (polarOf y (.θ a))]
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro t
    simp only [g, coneRot_add_two_pi_m5]
  have h := hper.intervalIntegral_add_eq (0 - polarOf y (.θ a)) 0
  convert h using 2 <;> ring



lemma coneRot_mem_regularModel_iff_m5 (a : κ) (t : ℝ) (y : RealConeModel κ ι) :
    (coneRot a t) y ∈ regularModel κ ι ↔ y ∈ regularModel κ ι := by
  constructor
  · intro h b
    have hb := h b
    rw [coneRot_apply, cone_coneRotₗ] at hb
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte] at hb
      exact (mul_ne_zero_iff.mp hb).2
    · simpa [hba] using hb
  · intro h b
    rw [coneRot_apply, cone_coneRotₗ]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      exact mul_ne_zero (Complex.exp_ne_zero _) (h b)
    · simpa [hba] using h b

lemma circle_rotation_bound_regular_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv : BochnerFn β v) {C0 : ℝ}
    (hC0 : ∀ z : ℝ → ℂ, ContDiff ℝ 1 z → (∀ t, z (t + 2 * Real.pi) = z t) →
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖z t‖ ^ 2 ≤
        C0 * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖deriv z t + ((β a).beta : ℂ) * Complex.I * z t‖ ^ 2)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Afun_m5 β a v ((coneRot a t) y) ≤
      (C0 * ((β a).beta) ^ 2) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), Bfun_m5 β a v ((coneRot a t) y) := by
  set c : PolarPoint κ ι := polarOf y with hcdef
  have hc : c ∈ regularPolar κ ι := fun b => polarOf_r_pos hy b
  have hcr : c (.r a) = ‖y.cone a‖ := rfl
  have hcpos : 0 < c (.r a) := hc a
  have hv3 := hv.contDiffOn
  have hbound := circle_bound_zCurve_m5 β hc a hv3 hC0
  have hrt : ∀ s : ℝ, ‖(angularCurve c a s).cone a‖ = c (.r a) := by
    intro s
    rw [cone_angularCurve, norm_polarMap, abs_of_pos hcpos]
  -- LHS rewrite: ‖zCurve‖² = r² * Afun(γ)
  have hL : ∫ s in (0 : ℝ)..(2 * Real.pi), ‖zCurve_m5 β v c a s‖ ^ 2 =
      (c (.r a)) ^ 2 *
        ∫ s in (0 : ℝ)..(2 * Real.pi), Afun_m5 β a v (angularCurve c a s) := by
    rw [← intervalIntegral.integral_const_mul (r := (c (.r a)) ^ 2)]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    have hmem : angularCurve c a s ∈ regularModel κ ι :=
      SwarmM6.angularCurve_mem_regularModel hc a s
    obtain ⟨hP, hQ, -, -⟩ := frame_rewrites_m5 β a hv3 hmem
    unfold zCurve_m5
    rw [norm_sq_ofReal_add_I_mul_m5 (dir (vfX a) v (angularCurve c a s))
      (dir (vfY β a) v (angularCurve c a s))]
    rw [hrt s] at hP hQ
    unfold Afun_m5
    rw [hP, hQ]
    have hrne : c (.r a) ≠ 0 := hcpos.ne'
    field_simp [hrne]
  -- RHS rewrite: Ecurve² + Scurve² = Bfun(γ)
  have hR : ∫ s in (0 : ℝ)..(2 * Real.pi),
        (Ecurve_m5 β v c a s ^ 2 + Scurve_m5 β v c a s ^ 2) =
      ∫ s in (0 : ℝ)..(2 * Real.pi), Bfun_m5 β a v (angularCurve c a s) := by
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    have hmem : angularCurve c a s ∈ regularModel κ ι :=
      SwarmM6.angularCurve_mem_regularModel hc a s
    obtain ⟨-, -, hE, hS⟩ := frame_rewrites_m5 β a hv3 hmem
    unfold Ecurve_m5 Scurve_m5 Bfun_m5
    rw [hrt s] at hS ⊢
    rw [hE, hS]
  rw [hL, hR] at hbound
  have hpos2 : 0 < (c (.r a)) ^ 2 := by positivity
  have hcancel : ∫ s in (0 : ℝ)..(2 * Real.pi), Afun_m5 β a v (angularCurve c a s) ≤
      (C0 * ((β a).beta) ^ 2) *
        ∫ s in (0 : ℝ)..(2 * Real.pi), Bfun_m5 β a v (angularCurve c a s) := by
    have h' : (c (.r a)) ^ 2 *
        ∫ s in (0 : ℝ)..(2 * Real.pi), Afun_m5 β a v (angularCurve c a s) ≤
        (c (.r a)) ^ 2 * ((C0 * ((β a).beta) ^ 2) *
          ∫ s in (0 : ℝ)..(2 * Real.pi), Bfun_m5 β a v (angularCurve c a s)) := by
      calc (c (.r a)) ^ 2 *
            ∫ s in (0 : ℝ)..(2 * Real.pi), Afun_m5 β a v (angularCurve c a s)
          ≤ C0 * ((β a).beta) ^ 2 * (c (.r a)) ^ 2 *
              ∫ s in (0 : ℝ)..(2 * Real.pi), Bfun_m5 β a v (angularCurve c a s) := hbound
        _ = (c (.r a)) ^ 2 * ((C0 * ((β a).beta) ^ 2) *
              ∫ s in (0 : ℝ)..(2 * Real.pi), Bfun_m5 β a v (angularCurve c a s)) := by ring
    exact (mul_le_mul_iff_of_pos_left hpos2).mp h'
  have hshiftA := intervalIntegral_angularCurve_eq_m5 a y (Afun_m5 β a v)
  have hshiftB := intervalIntegral_angularCurve_eq_m5 a y (Bfun_m5 β a v)
  rw [← hshiftA, ← hshiftB]
  exact hcancel



lemma continuous_coneRot_uncurry_m5 (a : κ) :
    Continuous (fun p : RealConeModel κ ι × ℝ => (coneRot a p.2) p.1) := by
  have hcomp : Continuous (fun p : RealConeModel κ ι × ℝ =>
      (EuclideanSpace.equiv (RealConeIndex κ ι) ℝ) ((coneRot a p.2) p.1)) := by
    change Continuous (fun p : RealConeModel κ ι × ℝ => fun k : RealConeIndex κ ι =>
      ((coneRot a p.2) p.1) k)
    rw [continuous_pi_iff]
    intro k
    rcases k with hi | j
    · rcases hi with ⟨i, b⟩
      have hcone : Continuous (fun p : RealConeModel κ ι × ℝ =>
          ((coneRot a p.2) p.1).cone b) := by
        have hbase : (fun p : RealConeModel κ ι × ℝ =>
            ((coneRot a p.2) p.1).cone b) =
            fun p => if b = a then
              Complex.exp ((p.2 : ℝ) * Complex.I) * p.1.cone b else p.1.cone b := by
          funext p
          simp only [coneRot_apply, cone_coneRotₗ]
        rw [hbase]
        have hcont2 : Continuous (fun p : RealConeModel κ ι × ℝ => p.1.cone b) := by
          simpa [Function.comp_def] using
            (coneProj (κ := κ) (ι := ι) b).continuous.comp
              (continuous_fst : Continuous fun p : RealConeModel κ ι × ℝ => p.1)
        have hcont1 : Continuous (fun p : RealConeModel κ ι × ℝ =>
            Complex.exp ((p.2 : ℝ) * Complex.I) * p.1.cone b) := by
          refine Continuous.mul ?_ ?_
          · exact Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp
                (continuous_snd : Continuous fun p : RealConeModel κ ι × ℝ => p.2)).mul
                continuous_const)
          · exact hcont2
        by_cases hb : b = a
        · rw [show (fun p : RealConeModel κ ι × ℝ =>
              (if b = a then Complex.exp ((p.2 : ℝ) * Complex.I) * p.1.cone b
                else p.1.cone b)) =
              fun p => Complex.exp ((p.2 : ℝ) * Complex.I) * p.1.cone b from by
            funext p; simp [hb]]
          exact hcont1
        · rw [show (fun p : RealConeModel κ ι × ℝ =>
              (if b = a then Complex.exp ((p.2 : ℝ) * Complex.I) * p.1.cone b
                else p.1.cone b)) = fun p => p.1.cone b from by
            funext p; simp [hb]]
          exact hcont2
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · have hre := Complex.continuous_re.comp hcone
        simpa [RealConeModel.cone, Function.comp_def] using hre
      · have him := Complex.continuous_im.comp hcone
        simpa [RealConeModel.cone, Function.comp_def] using him
    · have h : Continuous (fun p : RealConeModel κ ι × ℝ => p.1 (Sum.inr j)) := by
        simpa [Function.comp_def] using
          ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).continuous).comp
            (continuous_fst : Continuous fun p : RealConeModel κ ι × ℝ => p.1)
      have hcoord : (fun p : RealConeModel κ ι × ℝ =>
          ((coneRot a p.2) p.1) (Sum.inr j)) = fun p => p.1 (Sum.inr j) := by
        funext p
        change ((coneRot a p.2) p.1).eucl j = p.1.eucl j
        rw [coneRot_apply, eucl_coneRotₗ]
      rw [hcoord]
      exact h
  have hsymm := (EuclideanSpace.equiv (RealConeIndex κ ι) ℝ).symm.continuous.comp hcomp
  convert hsymm using 1
  funext p
  exact (EuclideanSpace.equiv (RealConeIndex κ ι) ℝ).symm_apply_apply ((coneRot a p.2) p.1)

lemma measurable_coneRot_uncurry_m5 (a : κ) :
    Measurable (fun p : RealConeModel κ ι × ℝ => (coneRot a p.2) p.1) :=
  (continuous_coneRot_uncurry_m5 a).measurable



/-! ### Averaging the circle inequality over rotations -/

lemma integral_le_of_circle_bound_m5 (a : κ)
    {A B : RealConeModel κ ι → ℝ} {C : ℝ}
    (hC0 : 0 ≤ C)
    (hAmeas : Measurable A) (hBmeas : Measurable B)
    (hAnn : ∀ y, 0 ≤ A y) (hBnn : ∀ y, 0 ≤ B y)
    (hAint : Integrable A volume) (hBint : Integrable B volume)
    (hAt_int : ∀ y : RealConeModel κ ι,
      IntegrableOn (fun t : ℝ => A ((coneRot a t) y)) (Set.Ioc 0 (2 * Real.pi)) volume)
    (hBt_int : ∀ y : RealConeModel κ ι,
      IntegrableOn (fun t : ℝ => B ((coneRot a t) y)) (Set.Ioc 0 (2 * Real.pi)) volume)
    (hpoint : ∀ y : RealConeModel κ ι,
      ∫ t in (0 : ℝ)..(2 * Real.pi), A ((coneRot a t) y) ≤
        C * ∫ t in (0 : ℝ)..(2 * Real.pi), B ((coneRot a t) y)) :
    ∫ y, A y ≤ C * ∫ y, B y := by
  set T : ℝ := 2 * Real.pi with hTdef
  have hTpos : 0 < T := Real.two_pi_pos
  have hTle : 0 ≤ T := hTpos.le
  let fA : RealConeModel κ ι → ℝ → ℝ≥0∞ :=
    fun y t => ENNReal.ofReal (A ((coneRot a t) y))
  let fB : RealConeModel κ ι → ℝ → ℝ≥0∞ :=
    fun y t => ENNReal.ofReal (B ((coneRot a t) y))
  have hfA_meas : Measurable (Function.uncurry fA) := by
    change Measurable (fun p : RealConeModel κ ι × ℝ =>
      ENNReal.ofReal (A ((coneRot a p.2) p.1)))
    simpa [Function.comp_def] using
      (ENNReal.measurable_ofReal.comp
        (hAmeas.comp (measurable_coneRot_uncurry_m5 (κ := κ) (ι := ι) a)))
  have hfB_meas : Measurable (Function.uncurry fB) := by
    change Measurable (fun p : RealConeModel κ ι × ℝ =>
      ENNReal.ofReal (B ((coneRot a p.2) p.1)))
    simpa [Function.comp_def] using
      (ENNReal.measurable_ofReal.comp
        (hBmeas.comp (measurable_coneRot_uncurry_m5 (κ := κ) (ι := ι) a)))
  have hswapA : ∫⁻ y, ∫⁻ t in Set.Ioc 0 T, fA y t =
      ∫⁻ t in Set.Ioc 0 T, ∫⁻ y, fA y t := by
    simpa using (MeasureTheory.lintegral_lintegral_swap (μ := volume)
      (ν := volume.restrict (Set.Ioc 0 T)) (f := fA) hfA_meas.aemeasurable)
  have hswapB : ∫⁻ y, ∫⁻ t in Set.Ioc 0 T, fB y t =
      ∫⁻ t in Set.Ioc 0 T, ∫⁻ y, fB y t := by
    simpa using (MeasureTheory.lintegral_lintegral_swap (μ := volume)
      (ν := volume.restrict (Set.Ioc 0 T)) (f := fB) hfB_meas.aemeasurable)
  have hrotA : ∀ t : ℝ, ∫⁻ y, fA y t = ∫⁻ y, ENNReal.ofReal (A y) := by
    intro t
    have h := ((coneRot a t).measurePreserving).lintegral_comp
      (f := fun y => ENNReal.ofReal (A y))
      (ENNReal.measurable_ofReal.comp hAmeas)
    simpa [fA] using h
  have hrotB : ∀ t : ℝ, ∫⁻ y, fB y t = ∫⁻ y, ENNReal.ofReal (B y) := by
    intro t
    have h := ((coneRot a t).measurePreserving).lintegral_comp
      (f := fun y => ENNReal.ofReal (B y))
      (ENNReal.measurable_ofReal.comp hBmeas)
    simpa [fB] using h
  have hLA : ∫⁻ y, ∫⁻ t in Set.Ioc 0 T, fA y t =
      (∫⁻ y, ENNReal.ofReal (A y)) * ENNReal.ofReal T := by
    rw [hswapA]
    simp only [hrotA]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hLB : ∫⁻ y, ∫⁻ t in Set.Ioc 0 T, fB y t =
      (∫⁻ y, ENNReal.ofReal (B y)) * ENNReal.ofReal T := by
    rw [hswapB]
    simp only [hrotB]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hinner : ∀ y : RealConeModel κ ι,
      ∫⁻ t in Set.Ioc 0 T, fA y t ≤
        ENNReal.ofReal C * ∫⁻ t in Set.Ioc 0 T, fB y t := by
    intro y
    have hAy := hAt_int y
    have hBy := hBt_int y
    have hAlin : ∫⁻ t in Set.Ioc 0 T, fA y t =
        ENNReal.ofReal (∫ t in (0 : ℝ)..T, A ((coneRot a t) y)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hAy (Eventually.of_forall fun t => hAnn _)]
      rw [intervalIntegral.integral_of_le hTle]
    have hBlin : ∫⁻ t in Set.Ioc 0 T, fB y t =
        ENNReal.ofReal (∫ t in (0 : ℝ)..T, B ((coneRot a t) y)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hBy (Eventually.of_forall fun t => hBnn _)]
      rw [intervalIntegral.integral_of_le hTle]
    have h1 : ENNReal.ofReal (∫ t in (0 : ℝ)..T, A ((coneRot a t) y)) ≤
        ENNReal.ofReal (C * ∫ t in (0 : ℝ)..T, B ((coneRot a t) y)) :=
      ENNReal.ofReal_le_ofReal (hpoint y)
    rw [ENNReal.ofReal_mul hC0] at h1
    rw [← hAlin, ← hBlin] at h1
    exact h1
  have hmono : ∫⁻ y, ∫⁻ t in Set.Ioc 0 T, fA y t ≤
      ∫⁻ y, ENNReal.ofReal C * ∫⁻ t in Set.Ioc 0 T, fB y t :=
    lintegral_mono hinner
  rw [lintegral_const_mul' (ENNReal.ofReal C)
    (fun y => ∫⁻ t in Set.Ioc 0 T, fB y t) ENNReal.ofReal_ne_top] at hmono
  rw [hLA] at hmono
  rw [hLB] at hmono
  have hmono' : (∫⁻ y, ENNReal.ofReal (A y)) * ENNReal.ofReal T ≤
      (ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (B y)) * ENNReal.ofReal T := by
    calc (∫⁻ y, ENNReal.ofReal (A y)) * ENNReal.ofReal T
        ≤ ENNReal.ofReal C * ((∫⁻ y, ENNReal.ofReal (B y)) * ENNReal.ofReal T) := hmono
      _ = (ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (B y)) * ENNReal.ofReal T := by
          ring
  have hTne0 : ENNReal.ofReal T ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hTpos
  have hTne_top : ENNReal.ofReal T ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hlin : ∫⁻ y, ENNReal.ofReal (A y) ≤
      ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (B y) :=
    (ENNReal.mul_le_mul_iff_left hTne0 hTne_top).mp hmono'
  have hofA := ofReal_integral_eq_lintegral_ofReal hAint (Eventually.of_forall hAnn)
  have hofB := ofReal_integral_eq_lintegral_ofReal hBint (Eventually.of_forall hBnn)
  have hB_nonneg : 0 ≤ ∫ y, B y := integral_nonneg hBnn
  have h2 : ENNReal.ofReal (∫ y, A y) ≤ ENNReal.ofReal (C * ∫ y, B y) := by
    rw [hofA, ENNReal.ofReal_mul hC0, hofB]
    exact hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 hB_nonneg)).mp h2



lemma measurable_coneRot_right_m5 (a : κ) (y : RealConeModel κ ι) :
    Measurable (fun t : ℝ => (coneRot a t) y) := by
  have h := (measurable_coneRot_uncurry_m5 (κ := κ) (ι := ι) a).comp
    (Measurable.prodMk (measurable_const : Measurable fun _ : ℝ => y) measurable_id)
  simpa [Function.comp_def] using h

lemma integrableOn_rot_of_bounded_m5 (a : κ) {f : RealConeModel κ ι → ℝ}
    (hmeas : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) (y : RealConeModel κ ι) :
    IntegrableOn (fun t : ℝ => f ((coneRot a t) y)) (Set.Ioc 0 (2 * Real.pi)) volume := by
  have hm : AEStronglyMeasurable (fun t : ℝ => f ((coneRot a t) y)) volume :=
    (hmeas.comp (measurable_coneRot_right_m5 (κ := κ) (ι := ι) a y)).aestronglyMeasurable
  refine Measure.integrableOn_of_bounded (M := max B 0)
    measure_Ioc_lt_top.ne hm ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact (hB ((coneRot a t) y)).trans (le_max_left _ _)

lemma exists_eventuallyEq_zero_of_hasCompactSupport_m5 {f : RealConeModel κ ι → ℝ}
    (hf : HasCompactSupport f) :
    ∃ R : ℝ, ∀ y, R < ‖y‖ → f =ᶠ[𝓝 y] 0 := by
  obtain ⟨R, hR⟩ := hf.isBounded.subset_closedBall (0 : RealConeModel κ ι)
  refine ⟨R, fun y hy => ?_⟩
  rw [← notMem_tsupport_iff_eventuallyEq]
  intro hmem
  have hyR := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hyR
  linarith

lemma frameD_eventuallyEq_zero_m5 (β : κ → ConeAngle) (k : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hv : v =ᶠ[𝓝 y] 0) :
    frameD β k v =ᶠ[𝓝 y] 0 := by
  have hv' : ∀ᶠ z in 𝓝 y, v z = 0 := hv
  rw [_root_.eventually_nhds_iff] at hv'
  obtain ⟨U, hUzero, hUopen, hyU⟩ := hv'
  filter_upwards [hUopen.mem_nhds hyU] with z hz
  have hvz : v =ᶠ[𝓝 z] 0 := by
    filter_upwards [hUopen.mem_nhds hz] with w hw
    exact hUzero w hw
  exact BochnerFn.fo_frameD_eq_zero_of_eventuallyEq hvz k



noncomputable def A0_m5 (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  (regularModel κ ι).indicator (Afun_m5 β a v) y

noncomputable def B0_m5 (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  (regularModel κ ι).indicator (Bfun_m5 β a v) y

noncomputable def pureCtx_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv : BochnerFn β v) (ha : (β a).beta < 1 / 2) :
    M8.PureCtx β a v :=
  { hv3 := hv.contDiffOn
    hvs := hv.hasCompactSupport
    M := max (Classical.choose hv.bounded) 0
    hM0 := le_max_right _ _
    hb := fun y hy =>
      ⟨(Classical.choose_spec hv.bounded y hy).1.trans (le_max_left _ _),
        (Classical.choose_spec hv.bounded y hy).2.1.trans (le_max_left _ _),
        fun D => ((Classical.choose_spec hv.bounded y hy).2.2 D).trans (le_max_left _ _)⟩
    ha := ha }

lemma abs_Pfun_le_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (ctx : M8.PureCtx β a v)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |Pfun_m5 β a v y| ≤ M8.m8R β ctx.M := by
  rw [(frame_rewrites_m5 β a ctx.hv3 hy).1]
  exact M8.abs_rinv_dir_X_le_m8R ctx hy

lemma abs_Qfun_le_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (ctx : M8.PureCtx β a v)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |Qfun_m5 β a v y| ≤ M8.m8K β ctx.M := by
  rw [(frame_rewrites_m5 β a ctx.hv3 hy).2.1]
  exact M8.abs_rinv_dir_Y_le_m8K ctx hy

lemma abs_Efun_le_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (ctx : M8.PureCtx β a v)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |Efun_m5 β a v y| ≤ M8.m8X β ctx.M := by
  rw [(frame_rewrites_m5 β a ctx.hv3 hy).2.2.1]
  exact M8.abs_dir_XY_le_m8X ctx hy

lemma abs_Sfun_le_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (ctx : M8.PureCtx β a v)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |Sfun_m5 β a v y| ≤ M8.m8S β ctx.M := by
  rw [(frame_rewrites_m5 β a ctx.hv3 hy).2.2.2]
  exact M8.abs_Hθ_le_m8S ctx hy

lemma abs_Afun_le_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (ctx : M8.PureCtx β a v)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |Afun_m5 β a v y| ≤ (M8.m8R β ctx.M) ^ 2 + (M8.m8K β ctx.M) ^ 2 := by
  have hP := abs_Pfun_le_m5 β a ctx hy
  have hQ := abs_Qfun_le_m5 β a ctx hy
  have hnn : 0 ≤ Afun_m5 β a v y := by
    unfold Afun_m5
    positivity
  rw [abs_of_nonneg hnn]
  unfold Afun_m5
  have hP2 : Pfun_m5 β a v y ^ 2 ≤ (M8.m8R β ctx.M) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hP 2
    simpa [sq_abs] using h
  have hQ2 : Qfun_m5 β a v y ^ 2 ≤ (M8.m8K β ctx.M) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hQ 2
    simpa [sq_abs] using h
  linarith

lemma abs_Bfun_le_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (ctx : M8.PureCtx β a v)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |Bfun_m5 β a v y| ≤ (M8.m8X β ctx.M) ^ 2 + (M8.m8S β ctx.M) ^ 2 := by
  have hE := abs_Efun_le_m5 β a ctx hy
  have hS := abs_Sfun_le_m5 β a ctx hy
  have hnn : 0 ≤ Bfun_m5 β a v y := by
    unfold Bfun_m5
    positivity
  rw [abs_of_nonneg hnn]
  unfold Bfun_m5
  have hE2 : Efun_m5 β a v y ^ 2 ≤ (M8.m8X β ctx.M) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hE 2
    simpa [sq_abs] using h
  have hS2 : Sfun_m5 β a v y ^ 2 ≤ (M8.m8S β ctx.M) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hS 2
    simpa [sq_abs] using h
  linarith

lemma continuousOn_Pfun_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv3 : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContinuousOn (Pfun_m5 β a v) (regularModel κ ι) := by
  have h1 : ContDiffOn ℝ 2 (fun y : RealConeModel κ ι => ‖y.cone a‖⁻¹)
      (regularModel κ ι) := SwarmM2.contDiffOn_r_inv_two (ι := ι) a
  have h2 : ContDiffOn ℝ 2 (dir (vfX a) v) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_two_reg hv3 ((contDiffOn_vfX (ι := ι) a).of_le (by norm_num))
  refine (h1.mul h2).continuousOn.congr fun y hy => ?_
  exact (frame_rewrites_m5 β a hv3 hy).1

lemma continuousOn_Qfun_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv3 : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContinuousOn (Qfun_m5 β a v) (regularModel κ ι) := by
  have h1 : ContDiffOn ℝ 2 (fun y : RealConeModel κ ι => ‖y.cone a‖⁻¹)
      (regularModel κ ι) := SwarmM2.contDiffOn_r_inv_two (ι := ι) a
  have h2 : ContDiffOn ℝ 2 (dir (vfY β a) v) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_two_reg hv3 ((contDiffOn_vfY β a).of_le (by norm_num))
  refine (h1.mul h2).continuousOn.congr fun y hy => ?_
  exact (frame_rewrites_m5 β a hv3 hy).2.1

lemma continuousOn_Efun_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv3 : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContinuousOn (Efun_m5 β a v) (regularModel κ ι) := by
  have hq2 : ContDiffOn ℝ 2 (dir (vfY β a) v) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_two_reg hv3 ((contDiffOn_vfY β a).of_le (by norm_num))
  have hE : ContDiffOn ℝ 1 (dir (vfX a) (dir (vfY β a) v)) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_one_reg hq2 ((contDiffOn_vfX (ι := ι) a).of_le (by norm_num))
  refine hE.continuousOn.congr fun y hy => ?_
  exact (frame_rewrites_m5 β a hv3 hy).2.2.1

lemma continuousOn_Sfun_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv3 : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContinuousOn (Sfun_m5 β a v) (regularModel κ ι) := by
  have hq2 : ContDiffOn ℝ 2 (dir (vfY β a) v) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_two_reg hv3 ((contDiffOn_vfY β a).of_le (by norm_num))
  have hYq : ContDiffOn ℝ 1 (dir (vfY β a) (dir (vfY β a) v)) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_one_reg hq2 ((contDiffOn_vfY β a).of_le (by norm_num))
  have h1 : ContDiffOn ℝ 2 (fun y : RealConeModel κ ι => ‖y.cone a‖⁻¹)
      (regularModel κ ι) := SwarmM2.contDiffOn_r_inv_two (ι := ι) a
  have h2 : ContDiffOn ℝ 2 (dir (vfX a) v) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_two_reg hv3 ((contDiffOn_vfX (ι := ι) a).of_le (by norm_num))
  have hP : ContinuousOn (fun y : RealConeModel κ ι => ‖y.cone a‖⁻¹ * dir (vfX a) v y)
      (regularModel κ ι) := (h1.mul h2).continuousOn
  refine (hYq.continuousOn.add hP).congr fun y hy => ?_
  exact (frame_rewrites_m5 β a hv3 hy).2.2.2

lemma continuousOn_Afun_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv3 : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContinuousOn (Afun_m5 β a v) (regularModel κ ι) :=
  ((continuousOn_Pfun_m5 β a hv3).pow 2).add ((continuousOn_Qfun_m5 β a hv3).pow 2)

lemma continuousOn_Bfun_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv3 : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContinuousOn (Bfun_m5 β a v) (regularModel κ ι) :=
  ((continuousOn_Efun_m5 β a hv3).pow 2).add ((continuousOn_Sfun_m5 β a hv3).pow 2)

lemma Afun_eq_zero_far_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hvev : v =ᶠ[𝓝 y] 0) : Afun_m5 β a v y = 0 := by
  have hr := BochnerFn.fo_frameD_eq_zero_of_eventuallyEq (β := β) hvev (.r a)
  have hθ := BochnerFn.fo_frameD_eq_zero_of_eventuallyEq (β := β) hvev (.θ a)
  unfold Afun_m5 Pfun_m5 Qfun_m5
  rw [hr, hθ]
  simp

lemma Bfun_eq_zero_far_m5 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hvev : v =ᶠ[𝓝 y] 0) : Bfun_m5 β a v y = 0 := by
  have hr := BochnerFn.fo_frameD_eq_zero_of_eventuallyEq (β := β) hvev (.r a)
  have hθev := frameD_eventuallyEq_zero_m5 β (.θ a) hvev
  have hEr := BochnerFn.fo_frameD_eq_zero_of_eventuallyEq (β := β) hθev (.r a)
  have hθθr := BochnerFn.fo_frameD_eq_zero_of_eventuallyEq (β := β) hθev (.θ a)
  unfold Bfun_m5 Efun_m5 Sfun_m5
  rw [hEr, hθθr, hr]
  simp



theorem exists_first_order_bound_m5 (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1) {a : κ}
    (ha : (β a).beta < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : RealConeModel κ ι → ℝ, BochnerFn β v →
      (∃ M : ℝ, ∀ y ∈ regularModel κ ι, |‖y.cone a‖⁻¹ * frameD β (.r a) v y| ≤ M ∧
        |‖y.cone a‖⁻¹ * frameD β (.θ a) v y| ≤ M) ∧
      ∫ y, ((‖y.cone a‖⁻¹ * frameD β (.r a) v y) ^ 2 + (‖y.cone a‖⁻¹ * frameD β (.θ a) v y) ^ 2) ≤
        C * ∫ y, (frameD β (.r a) (frameD β (.θ a) v) y ^ 2 +
          (frameD β (.θ a) (frameD β (.θ a) v) y + ‖y.cone a‖⁻¹ * frameD β (.r a) v y) ^ 2) := by
  have hb0 : 0 < (β a).beta := (β a).pos
  have hb1 : (β a).beta < 1 := by linarith
  obtain ⟨C0, hC0⟩ := circle_inequality hb0 hb1
  set Cmax : ℝ := max C0 0 with hCmax
  have hCmax0 : 0 ≤ Cmax := le_max_right _ _
  have hC0max : ∀ z : ℝ → ℂ, ContDiff ℝ 1 z → (∀ t, z (t + 2 * Real.pi) = z t) →
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖z t‖ ^ 2 ≤
        Cmax * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖deriv z t + ((β a).beta : ℂ) * Complex.I * z t‖ ^ 2 := by
    intro z hz hper
    have h := hC0 z hz hper
    have hJ : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖deriv z t + ((β a).beta : ℂ) * Complex.I * z t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) (fun t _ => sq_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C0 0) hJ)
  refine ⟨Cmax * ((β a).beta) ^ 2, ?_, ?_⟩
  · exact mul_nonneg hCmax0 (sq_nonneg _)
  · intro v hv
    let ctx : M8.PureCtx β a v := pureCtx_m5 β a hv ha
    refine ⟨⟨max (M8.m8R β ctx.M) (M8.m8K β ctx.M), fun y hy => ?_⟩, ?_⟩
    · constructor
      · exact (abs_Pfun_le_m5 β a ctx hy).trans (le_max_left _ _)
      · exact (abs_Qfun_le_m5 β a ctx hy).trans (le_max_right _ _)
    · set MA : ℝ := (M8.m8R β ctx.M) ^ 2 + (M8.m8K β ctx.M) ^ 2 with hMA
      set MB : ℝ := (M8.m8X β ctx.M) ^ 2 + (M8.m8S β ctx.M) ^ 2 with hMB
      have hMA0 : 0 ≤ MA := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hMB0 : 0 ≤ MB := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hA0_bound : ∀ y, |A0_m5 β a v y| ≤ MA := by
        intro y
        by_cases hy : y ∈ regularModel κ ι
        · simp only [A0_m5, Set.indicator_of_mem hy]
          exact abs_Afun_le_m5 β a ctx hy
        · simp only [A0_m5, Set.indicator_of_notMem hy, abs_zero]
          exact hMA0
      have hB0_bound : ∀ y, |B0_m5 β a v y| ≤ MB := by
        intro y
        by_cases hy : y ∈ regularModel κ ι
        · simp only [B0_m5, Set.indicator_of_mem hy]
          exact abs_Bfun_le_m5 β a ctx hy
        · simp only [B0_m5, Set.indicator_of_notMem hy, abs_zero]
          exact hMB0
      have hAcont : ContinuousOn (Afun_m5 β a v) (regularModel κ ι) :=
        continuousOn_Afun_m5 β a hv.contDiffOn
      have hBcont : ContinuousOn (Bfun_m5 β a v) (regularModel κ ι) :=
        continuousOn_Bfun_m5 β a hv.contDiffOn
      have hA0cont : ContinuousOn (A0_m5 β a v) (regularModel κ ι) := by
        refine hAcont.congr fun y hy => ?_
        exact Set.indicator_of_mem hy _
      have hB0cont : ContinuousOn (B0_m5 β a v) (regularModel κ ι) := by
        refine hBcont.congr fun y hy => ?_
        exact Set.indicator_of_mem hy _
      obtain ⟨Rv, hRv⟩ := hv.fo_exists_eval_eq_zero
      have hAint : Integrable (A0_m5 β a v) volume := by
        refine fo_integrable_of_regular hA0cont ⟨MA, fun y hy => ?_⟩ ⟨Rv, fun y hy hyR => ?_⟩
        · simp only [A0_m5, Set.indicator_of_mem hy]
          exact abs_Afun_le_m5 β a ctx hy
        · simp only [A0_m5, Set.indicator_of_mem hy, Afun_eq_zero_far_m5 β a (hRv y hyR)]
      have hBint : Integrable (B0_m5 β a v) volume := by
        refine fo_integrable_of_regular hB0cont ⟨MB, fun y hy => ?_⟩ ⟨Rv, fun y hy hyR => ?_⟩
        · simp only [B0_m5, Set.indicator_of_mem hy]
          exact abs_Bfun_le_m5 β a ctx hy
        · simp only [B0_m5, Set.indicator_of_mem hy, Bfun_eq_zero_far_m5 β a (hRv y hyR)]
      have hAmeas : Measurable (A0_m5 β a v) := by
        show Measurable ((regularModel κ ι).indicator (Afun_m5 β a v))
        exact M8.measurable_indicator_of_continuousOn_m8 isOpen_regularModel hAcont
      have hBmeas : Measurable (B0_m5 β a v) := by
        show Measurable ((regularModel κ ι).indicator (Bfun_m5 β a v))
        exact M8.measurable_indicator_of_continuousOn_m8 isOpen_regularModel hBcont
      have hAnn : ∀ y, 0 ≤ A0_m5 β a v y := by
        intro y
        by_cases hy : y ∈ regularModel κ ι
        · simp only [A0_m5, Set.indicator_of_mem hy, Afun_m5]
          positivity
        · simp only [A0_m5, Set.indicator_of_notMem hy, le_refl]
      have hBnn : ∀ y, 0 ≤ B0_m5 β a v y := by
        intro y
        by_cases hy : y ∈ regularModel κ ι
        · simp only [B0_m5, Set.indicator_of_mem hy, Bfun_m5]
          positivity
        · simp only [B0_m5, Set.indicator_of_notMem hy, le_refl]
      have hAt_int : ∀ y : RealConeModel κ ι,
          IntegrableOn (fun t : ℝ => A0_m5 β a v ((coneRot a t) y))
            (Set.Ioc 0 (2 * Real.pi)) volume :=
        fun y => integrableOn_rot_of_bounded_m5 a hAmeas hA0_bound y
      have hBt_int : ∀ y : RealConeModel κ ι,
          IntegrableOn (fun t : ℝ => B0_m5 β a v ((coneRot a t) y))
            (Set.Ioc 0 (2 * Real.pi)) volume :=
        fun y => integrableOn_rot_of_bounded_m5 a hBmeas hB0_bound y
      have hpoint : ∀ y : RealConeModel κ ι,
          ∫ t in (0 : ℝ)..(2 * Real.pi), A0_m5 β a v ((coneRot a t) y) ≤
            (Cmax * ((β a).beta) ^ 2) *
              ∫ t in (0 : ℝ)..(2 * Real.pi), B0_m5 β a v ((coneRot a t) y) := by
        intro y
        by_cases hy : y ∈ regularModel κ ι
        · have hreg := circle_rotation_bound_regular_m5 β a hv hC0max hy
          have hL : ∫ t in (0 : ℝ)..(2 * Real.pi),
              A0_m5 β a v ((coneRot a t) y) =
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                Afun_m5 β a v ((coneRot a t) y) := by
            refine intervalIntegral.integral_congr (fun t _ => ?_)
            exact Set.indicator_of_mem ((coneRot_mem_regularModel_iff_m5 a t y).mpr hy) _
          have hR : ∫ t in (0 : ℝ)..(2 * Real.pi),
              B0_m5 β a v ((coneRot a t) y) =
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                Bfun_m5 β a v ((coneRot a t) y) := by
            refine intervalIntegral.integral_congr (fun t _ => ?_)
            exact Set.indicator_of_mem ((coneRot_mem_regularModel_iff_m5 a t y).mpr hy) _
          rw [hL, hR]
          exact hreg
        · have hzeroA : ∀ t : ℝ, A0_m5 β a v ((coneRot a t) y) = 0 := by
            intro t
            refine Set.indicator_of_notMem ?_ _
            intro hmem
            exact hy ((coneRot_mem_regularModel_iff_m5 a t y).mp hmem)
          have hzeroB : ∀ t : ℝ, B0_m5 β a v ((coneRot a t) y) = 0 := by
            intro t
            refine Set.indicator_of_notMem ?_ _
            intro hmem
            exact hy ((coneRot_mem_regularModel_iff_m5 a t y).mp hmem)
          simp only [hzeroA, hzeroB, intervalIntegral.integral_zero, mul_zero, le_refl]
      have hmain := integral_le_of_circle_bound_m5 a
        (A := A0_m5 β a v) (B := B0_m5 β a v) (C := Cmax * ((β a).beta) ^ 2)
        (mul_nonneg hCmax0 (sq_nonneg _)) hAmeas hBmeas hAnn hBnn hAint hBint
        hAt_int hBt_int hpoint
      have haeA : A0_m5 β a v =ᵐ[volume] Afun_m5 β a v := by
        filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
        exact Set.indicator_of_mem hy _
      have haeB : B0_m5 β a v =ᵐ[volume] Bfun_m5 β a v := by
        filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
        exact Set.indicator_of_mem hy _
      have hAf : ∫ y, Afun_m5 β a v y = ∫ y, A0_m5 β a v y := (integral_congr_ae haeA).symm
      have hBf : ∫ y, Bfun_m5 β a v y = ∫ y, B0_m5 β a v y := (integral_congr_ae haeB).symm
      have hmain' : ∫ y, Afun_m5 β a v y ≤
          (Cmax * ((β a).beta) ^ 2) * ∫ y, Bfun_m5 β a v y := by
        rw [hAf, hBf]
        exact hmain
      simpa [Afun_m5, Bfun_m5, Pfun_m5, Qfun_m5, Efun_m5, Sfun_m5] using hmain' 


end ConicalKahler.Sobolev
