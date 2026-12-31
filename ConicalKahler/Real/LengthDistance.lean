module

public import ConicalKahler.Real.ConeDistance
public import ConicalKahler.Real.Product
public import ConicalKahler.Real.D2Linear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Norm

set_option autoImplicit false

/-!
# `coneDist` is the length distance of the cone metric

Fresh-named development (member m5): the lower bound and upper bound for the identification of
`ConicalKahler.coneDist β` with the infimum of lengths of curves for `paperConeMetric β`.
-/

@[expose] public section

open scoped Real ComplexConjugate
open Set Filter MeasureTheory
open InnerProductGeometry
open ConicalKahler

namespace ConicalKahler.LengthDistance

noncomputable def speed (β : ℝ) (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.sqrt (paperConeMetric β (γ t) (deriv γ t))

noncomputable def curveLength (β : ℝ) (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, speed β γ t

/-- Admissible `C¹` curve on `[0,1]`: continuous on `[0,1]`, `C¹` on the open
interval `(0,1)`, avoiding the vertex in the interior. -/
def Admissible (β : ℝ) (p q : ℂ) (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧
  ContDiffOn ℝ 1 γ (Ioo 0 1) ∧
  (∀ t ∈ Ioo 0 1, γ t ≠ 0) ∧
  γ 0 = p ∧ γ 1 = q ∧
  IntervalIntegrable (fun t => speed β γ t) volume 0 1

/-- Admissible curves set. -/
def AdmissibleLengths (β : ℝ) (p q : ℂ) : Set ℝ :=
  { L : ℝ | ∃ γ : ℝ → ℂ, Admissible β p q γ ∧ L = curveLength β γ 0 1 }

/-! ### Elementary lemmas -/

theorem speed_nonneg (β : ℝ) (γ : ℝ → ℂ) (t : ℝ) : 0 ≤ speed β γ t :=
  Real.sqrt_nonneg _

theorem paperConeMetric_nonneg_m5 (β : ℝ) (w v : ℂ) : 0 ≤ paperConeMetric β w v :=
  paperConeMetric_nonneg β w v

theorem paperConeMetric_zero_zero (β : ℝ) : paperConeMetric β 0 0 = 0 := by
  simp [paperConeMetric]

/-! Radial derivative bound: the derivative of the radius is bounded by the speed. -/

theorem radial_deriv_sq_le (β : ℝ) {w v : ℂ} (hw : w ≠ 0) :
    ((conj w * v).re / ‖w‖) ^ 2 ≤ paperConeMetric β w v := by
  rw [paperConeMetric]
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have hns : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [div_pow, div_le_div_iff₀ (by positivity) hn]
  have h1 : (conj w * v).re ^ 2 ≤ (conj w * v).re ^ 2 + β ^ 2 * (conj w * v).im ^ 2 := by
    have : 0 ≤ β ^ 2 * (conj w * v).im ^ 2 := by positivity
    linarith
  rw [hns] at hn ⊢
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖w‖)


theorem hasDerivAt_norm_comp {γ : ℝ → ℂ} {t : ℝ} {v : ℂ} (hγ : HasDerivAt γ v t)
    (hne : γ t ≠ 0) :
    HasDerivAt (fun s => ‖γ s‖) ((conj (γ t) * v).re / ‖γ t‖) t := by
  have hinner : inner ℝ (γ t) v = (conj (γ t) * v).re := by
    rw [Complex.inner]
    have : v * conj (γ t) = conj (γ t) * v := mul_comm _ _
    rw [this]
  have hnsq : HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * (conj (γ t) * v).re) t := by
    simpa [hinner] using hγ.norm_sq
  have hpos : ‖γ t‖ ^ 2 ≠ 0 := by
    have : 0 < ‖γ t‖ := norm_pos_iff.mpr hne
    positivity
  have hsqrt := hnsq.sqrt hpos
  have hfun : (fun s => ‖γ s‖) = fun s => Real.sqrt (‖γ s‖ ^ 2) := by
    funext s
    exact (Real.sqrt_sq (norm_nonneg (γ s))).symm
  rw [hfun]
  convert hsqrt using 1
  have hnorm : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hsq : Real.sqrt (‖γ t‖ ^ 2) = ‖γ t‖ := Real.sqrt_sq (norm_nonneg _)
  rw [hsq]
  field_simp


theorem paperConeMetric_mul_unit {β : ℝ} {a : ℂ} (ha : ‖a‖ = 1) (w v : ℂ) :
    paperConeMetric β (a * w) (a * v) = paperConeMetric β w v := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [paperConeMetric]
  have haa : conj a * a = 1 := by
    have h := Complex.conj_mul' a
    rw [ha] at h
    simpa using h
  have hn_a : Complex.normSq a = 1 := by
    rw [Complex.normSq_eq_norm_sq, ha]; norm_num
  have hconj : conj (a * w) * (a * v) = conj w * v := by
    rw [map_mul]
    calc conj a * conj w * (a * v) = (conj a * a) * (conj w * v) := by ring
      _ = conj w * v := by rw [haa, one_mul]
  have hnsq : Complex.normSq (a * w) = Complex.normSq w := by
    rw [Complex.normSq_mul, hn_a, one_mul]
  rw [paperConeMetric, paperConeMetric, hconj, hnsq]

theorem speed_mul_unit (β : ℝ) {a : ℂ} (ha : ‖a‖ = 1) (γ : ℝ → ℂ) (t : ℝ) :
    speed β (fun s => a * γ s) t = speed β γ t := by
  unfold speed
  rw [deriv_const_mul_field]
  rw [paperConeMetric_mul_unit ha]

theorem abs_deriv_norm_le_speed (β : ℝ) {γ : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (hγ : HasDerivAt γ v t) (hne : γ t ≠ 0) :
    |deriv (fun s => ‖γ s‖) t| ≤ speed β γ t := by
  rw [(hasDerivAt_norm_comp hγ hne).deriv]
  unfold speed
  rw [hγ.deriv]
  exact Real.abs_le_sqrt (radial_deriv_sq_le β hne)

theorem norm_sub_le_integral_speed {β : ℝ} {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b))
    (hdiff : DifferentiableOn ℝ γ (Ioo a b))
    (hne : ∀ t ∈ Ioo a b, γ t ≠ 0)
    (hint : IntervalIntegrable (speed β γ) volume a b) :
    |‖γ b‖ - ‖γ a‖| ≤ ∫ t in a..b, speed β γ t := by
  have hfc : ContinuousOn (fun s => ‖γ s‖) (Icc a b) :=
    continuous_norm.comp_continuousOn hcont
  have hfd : DifferentiableOn ℝ (fun s => ‖γ s‖) (Ioo a b) := by
    intro t ht
    have hdγ : DifferentiableAt ℝ γ t := hdiff.differentiableAt (Ioo_mem_nhds ht.1 ht.2)
    have hder : HasDerivAt γ (deriv γ t) t := hdγ.hasDerivAt
    exact (hasDerivAt_norm_comp hder (hne t ht)).differentiableAt.differentiableWithinAt
  have hfB : ∀ᵐ t, t ∈ Ioo a b → ‖deriv (fun s => ‖γ s‖) t‖ ≤ speed β γ t := by
    refine Eventually.of_forall fun t ht => ?_
    have hdγ : DifferentiableAt ℝ γ t := hdiff.differentiableAt (Ioo_mem_nhds ht.1 ht.2)
    have hder : HasDerivAt γ (deriv γ t) t := hdγ.hasDerivAt
    have h := abs_deriv_norm_le_speed β hder (hne t ht)
    simpa [Real.norm_eq_abs] using h
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le hab hfc hfd hfB hint
  simpa [Real.norm_eq_abs] using h


theorem zero_not_mem_slitPlane : (0 : ℂ) ∉ Complex.slitPlane := by
  intro h
  rw [Complex.mem_slitPlane_iff] at h
  simp at h

noncomputable def rotAngle (θ0 : ℝ) : ℂ := Complex.exp (-(θ0 * Complex.I))

theorem norm_rotAngle (θ0 : ℝ) : ‖rotAngle θ0‖ = 1 := by
  unfold rotAngle
  have h : -(θ0 * Complex.I) = ((-θ0 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem rotAngle_ne_zero (θ0 : ℝ) : rotAngle θ0 ≠ 0 := by
  intro h
  have := norm_rotAngle θ0
  rw [h, norm_zero] at this
  norm_num at this

theorem rotAngle_mul_inv (θ0 : ℝ) : Complex.exp (θ0 * Complex.I) * rotAngle θ0 = 1 := by
  unfold rotAngle
  rw [← Complex.exp_add]
  have h : θ0 * Complex.I + -(θ0 * Complex.I) = 0 := by ring
  rw [h, Complex.exp_zero]

theorem rotAngle_mul_eq_norm (θ0 : ℝ) {q0 : ℂ} (hq0 : q0 ≠ 0) (hθ : θ0 = Complex.arg q0) :
    rotAngle θ0 * q0 = (‖q0‖ : ℂ) := by
  subst hθ
  unfold rotAngle
  have h := Complex.norm_mul_exp_arg_mul_I q0
  have h1 : Complex.exp (-(Complex.arg q0 * Complex.I)) *
      (Complex.exp (Complex.arg q0 * Complex.I)) = 1 := by
    rw [← Complex.exp_add]
    have : -(Complex.arg q0 * Complex.I) + Complex.arg q0 * Complex.I = 0 := by ring
    rw [this, Complex.exp_zero]
  calc Complex.exp (-(Complex.arg q0 * Complex.I)) * q0
      = Complex.exp (-(Complex.arg q0 * Complex.I)) *
          ((‖q0‖ : ℂ) * Complex.exp (Complex.arg q0 * Complex.I)) := by rw [h]
    _ = (Complex.exp (-(Complex.arg q0 * Complex.I)) *
          Complex.exp (Complex.arg q0 * Complex.I)) * (‖q0‖ : ℂ) := by ring
    _ = (‖q0‖ : ℂ) := by rw [h1, one_mul]

/-- The angle branch around `θ0` given by the principal logarithm. -/
noncomputable def localArg (θ0 : ℝ) (z : ℂ) : ℝ :=
  θ0 + (Complex.log (rotAngle θ0 * z)).im

theorem localArg_sub (θ0 : ℝ) (z : ℂ) :
    localArg θ0 z = θ0 + Complex.arg (rotAngle θ0 * z) := by
  simp [localArg, Complex.log_im]

theorem polarMap_localArg (θ0 : ℝ) {z : ℂ} (hz : z ≠ 0) :
    polarMap (‖z‖, localArg θ0 z) = z := by
  rw [show polarMap (‖z‖, localArg θ0 z) =
      (‖z‖ : ℂ) * Complex.exp ((θ0 + Complex.arg (rotAngle θ0 * z)) * Complex.I) by
    simp [polarMap, localArg_sub]]
  have hrot := rotAngle_mul_inv θ0
  have hnormw : ‖rotAngle θ0 * z‖ = ‖z‖ := by
    rw [Complex.norm_mul, norm_rotAngle, one_mul]
  have hdecomp := Complex.norm_mul_exp_arg_mul_I (rotAngle θ0 * z)
  have h1 : Complex.exp ((θ0 + Complex.arg (rotAngle θ0 * z)) * Complex.I) =
      Complex.exp (θ0 * Complex.I) * Complex.exp (Complex.arg (rotAngle θ0 * z) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h2 : Complex.exp (θ0 * Complex.I) * (rotAngle θ0 * z) = z := by
    calc Complex.exp (θ0 * Complex.I) * (rotAngle θ0 * z)
        = (Complex.exp (θ0 * Complex.I) * rotAngle θ0) * z := by ring
      _ = z := by rw [hrot, one_mul]
  calc (‖z‖ : ℂ) * Complex.exp ((θ0 + Complex.arg (rotAngle θ0 * z)) * Complex.I)
      = (‖rotAngle θ0 * z‖ : ℂ) * (Complex.exp (θ0 * Complex.I) *
          Complex.exp (Complex.arg (rotAngle θ0 * z) * Complex.I)) := by
        rw [hnormw, h1]
    _ = Complex.exp (θ0 * Complex.I) * ((‖rotAngle θ0 * z‖ : ℂ) *
          Complex.exp (Complex.arg (rotAngle θ0 * z) * Complex.I)) := by ring
    _ = Complex.exp (θ0 * Complex.I) * (rotAngle θ0 * z) := by rw [hdecomp]
    _ = z := h2

/-- `localArg` is differentiable along a differentiable curve while it stays in the
principal slit plane. -/
theorem hasDerivAt_localArg {θ0 : ℝ} {γ : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (hγ : HasDerivAt γ v t) (hslit : rotAngle θ0 * γ t ∈ Complex.slitPlane) :
    HasDerivAt (fun s => localArg θ0 (γ s)) (v / γ t).im t := by
  have hγne : γ t ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hslit
    exact zero_not_mem_slitPlane hslit
  have hrotne : rotAngle θ0 ≠ 0 := rotAngle_ne_zero θ0
  have hf : HasDerivAt (fun s => rotAngle θ0 * γ s) (rotAngle θ0 * v) t :=
    hγ.const_mul (rotAngle θ0)
  have hlog := hf.clog_real hslit
  have him : HasDerivAt (fun s => (Complex.log (rotAngle θ0 * γ s)).im)
      (((rotAngle θ0 * v) / (rotAngle θ0 * γ t)).im) t := by
    have h := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt t hlog
    convert h using 1
    · ext s; rfl
    · simp
  have hadd := him.const_add θ0
  have hderiv : ((rotAngle θ0 * v) / (rotAngle θ0 * γ t)).im = (v / γ t).im := by
    congr 1
    field_simp [hrotne, hγne]
  rw [hderiv] at hadd
  exact hadd


/-! ### Developing map and the local sector estimate -/

noncomputable def devFun (β θ0 : ℝ) (γ : ℝ → ℂ) : ℝ → ℂ :=
  fun s => polarMap (‖γ s‖, β * localArg θ0 (γ s))

theorem hasDerivAt_devFun {β θ0 : ℝ} {γ : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (hγ : HasDerivAt γ v t) (hslit : rotAngle θ0 * γ t ∈ Complex.slitPlane) :
    HasDerivAt (devFun β θ0 γ)
      (fderiv ℝ polarMap (‖γ t‖, β * localArg θ0 (γ t))
        ((conj (γ t) * v).re / ‖γ t‖, β * (v / γ t).im)) t := by
  have hγne : γ t ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hslit
    exact zero_not_mem_slitPlane hslit
  have hr := hasDerivAt_norm_comp hγ hγne
  have hθ := hasDerivAt_localArg hγ hslit
  have hβθ : HasDerivAt (fun s => β * localArg θ0 (γ s)) (β * (v / γ t).im) t :=
    hθ.const_mul β
  have hpair := hr.prodMk hβθ
  have hcomp := (hasFDerivAt_polarMap (‖γ t‖, β * localArg θ0 (γ t))).comp_hasDerivAt t hpair
  convert hcomp using 1
  · ext s
    rfl
  · rw [fderiv_polarMap]
    simp
    ring

theorem normSq_dev_alg (β : ℝ) {w v : ℂ} (hw : w ≠ 0) :
    ((conj w * v).re / ‖w‖) ^ 2 + ‖w‖ ^ 2 * (β * (v / w).im) ^ 2 =
      paperConeMetric β w v := by
  rw [paperConeMetric]
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hns : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  have him : (v / w).im = (conj w * v).im / Complex.normSq w := by
    rw [Complex.div_im]
    have hmul : (conj w * v).im = w.re * v.im - w.im * v.re := by
      simp [Complex.mul_im]
      ring
    rw [hmul]
    field_simp
  rw [him, hns]
  field_simp [hwpos.ne', hn.ne']

theorem norm_deriv_devFun {β θ0 : ℝ} {γ : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (hγ : HasDerivAt γ v t) (hslit : rotAngle θ0 * γ t ∈ Complex.slitPlane) :
    ‖deriv (devFun β θ0 γ) t‖ = Real.sqrt (paperConeMetric β (γ t) v) := by
  have hγne : γ t ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hslit
    exact zero_not_mem_slitPlane hslit
  have hdev := hasDerivAt_devFun (β := β) (θ0 := θ0) hγ hslit
  rw [hdev.deriv]
  rw [Complex.norm_def]
  congr 1
  rw [normSq_fderiv_polarMap]
  have h := normSq_dev_alg β hγne (v := v)
  convert h using 2

theorem local_sector_bound {β : ℝ} (hβ : 0 < β) {q0 : ℂ} (hq0 : q0 ≠ 0) :
    ∃ ρ > 0, ∀ {γ : ℝ → ℂ} {a b : ℝ}, a ≤ b →
      ContinuousOn γ (Icc a b) →
      DifferentiableOn ℝ γ (Ioo a b) →
      (∀ t ∈ Icc a b, γ t ∈ Metric.ball q0 ρ) →
      IntervalIntegrable (speed β γ) volume a b →
      coneDist β (γ a) (γ b) ≤ ∫ t in a..b, speed β γ t := by
  set θ0 : ℝ := Complex.arg q0 with hθ0
  set rot : ℂ := rotAngle θ0 with hrotdef
  set α : ℝ := min (π / 4) (π / (4 * β)) with hαdef
  have hαpos : 0 < α := by
    rw [hαdef]
    exact lt_min (by positivity) (by positivity)
  have hα1 : α ≤ π / 4 := by rw [hαdef]; exact min_le_left _ _
  have hα2 : α ≤ π / (4 * β) := by rw [hαdef]; exact min_le_right _ _
  have h2α : 2 * α ≤ π := by
    have := Real.pi_pos
    linarith
  have h2βα : 2 * β * α ≤ π := by
    have hπ := Real.pi_pos
    have hm := mul_le_mul_of_nonneg_left hα2 (by positivity : (0:ℝ) ≤ 2 * β)
    field_simp at hm
    linarith
  -- the rotated base point is a positive real number
  have hrotq0 : rot * q0 = (‖q0‖ : ℂ) := by
    rw [hrotdef, hθ0]
    exact rotAngle_mul_eq_norm θ0 hq0 rfl
  have hq0norm_pos : 0 < ‖q0‖ := norm_pos_iff.mpr hq0
  have hrotq0_slit : rot * q0 ∈ Complex.slitPlane := by
    rw [hrotq0, Complex.mem_slitPlane_iff]
    left
    simpa using hq0norm_pos
  -- continuity of the argument at q0
  have hcont_arg : ContinuousAt (fun z : ℂ => Complex.arg (rot * z)) q0 := by
    have hmul : ContinuousAt (fun z : ℂ => rot * z) q0 :=
      continuousAt_const.mul continuousAt_id
    exact (Complex.continuousAt_arg hrotq0_slit).comp hmul
  have hval_arg : Complex.arg (rot * q0) = 0 := by
    rw [hrotq0]
    exact Complex.arg_ofReal_of_nonneg (norm_nonneg q0)
  have hcont_iff := Metric.continuousAt_iff.mp hcont_arg
  obtain ⟨δ1, hδ1pos, hδ1⟩ := hcont_iff α hαpos
  -- an open neighbourhood where the rotated point is in the slit plane
  have hopen : IsOpen ((fun z : ℂ => rot * z) ⁻¹' Complex.slitPlane) :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  obtain ⟨δ2, hδ2pos, hδ2⟩ := Metric.isOpen_iff.mp hopen q0 hrotq0_slit
  set δ3 : ℝ := ‖q0‖ / 2 with hδ3def
  have hδ3pos : 0 < δ3 := by rw [hδ3def]; positivity
  set ρ : ℝ := min δ1 (min δ2 δ3) with hρdef
  have hρpos : 0 < ρ := by
    rw [hρdef]
    exact lt_min hδ1pos (lt_min hδ2pos hδ3pos)
  refine ⟨ρ, hρpos, ?_⟩
  intro γ a b hab hcont hdiff hball hint
  have hmem_ball : ∀ t ∈ Icc a b, γ t ∈ Metric.ball q0 ρ := hball
  have hρ1 : ρ ≤ δ1 := by rw [hρdef]; exact min_le_left _ _
  have hρ2 : ρ ≤ δ2 := by rw [hρdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ δ3 := by rw [hρdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hdist_lt : ∀ t ∈ Icc a b, dist (γ t) q0 < ρ := fun t ht =>
    (Metric.mem_ball.mp (hmem_ball t ht))
  have hγne : ∀ t ∈ Icc a b, γ t ≠ 0 := by
    intro t ht h0
    have hd := hdist_lt t ht
    rw [h0, dist_eq_norm, zero_sub, norm_neg] at hd
    have hle : ρ ≤ ‖q0‖ / 2 := hρ3
    linarith
  have hrot_slit : ∀ t ∈ Icc a b, rot * γ t ∈ Complex.slitPlane := by
    intro t ht
    have hd := hdist_lt t ht
    have hmem : γ t ∈ Metric.ball q0 δ2 := by
      rw [Metric.mem_ball]
      linarith [hρ2]
    exact hδ2 (Metric.mem_ball.mp hmem)
  have harg_small : ∀ t ∈ Icc a b, |Complex.arg (rot * γ t)| < α := by
    intro t ht
    have hd := hdist_lt t ht
    have hlt : dist (Complex.arg (rot * γ t)) (Complex.arg (rot * q0)) < α :=
      hδ1 (by linarith [hρ1])
    rw [hval_arg, dist_zero_right] at hlt
    exact hlt
  have hθ_abs : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |localArg θ0 (γ s) - localArg θ0 (γ t)| < 2 * α := by
    intro s hs t ht
    rw [localArg_sub, localArg_sub]
    have h1 := harg_small s hs
    have h2 := harg_small t ht
    have hsub : |θ0 + Complex.arg (rot * γ s) - (θ0 + Complex.arg (rot * γ t))| =
        |Complex.arg (rot * γ s) - Complex.arg (rot * γ t)| := by ring_nf
    rw [hsub]
    have := abs_sub (Complex.arg (rot * γ s)) (Complex.arg (rot * γ t))
    linarith [abs_sub_le_iff.mp this]
  -- endpoints
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have ha_pos : 0 < ‖γ a‖ := norm_pos_iff.mpr (hγne a ha_mem)
  have hb_pos : 0 < ‖γ b‖ := norm_pos_iff.mpr (hγne b hb_mem)
  have hrep_a : polarMap (‖γ a‖, localArg θ0 (γ a)) = γ a := polarMap_localArg θ0 (hγne a ha_mem)
  have hrep_b : polarMap (‖γ b‖, localArg θ0 (γ b)) = γ b := polarMap_localArg θ0 (hγne b hb_mem)
  have hdist_eq : coneDist β (γ a) (γ b) = ‖devFun β θ0 γ a - devFun β θ0 γ b‖ := by
    rw [← hrep_a, ← hrep_b]
    have hθa := hθ_abs a ha_mem b hb_mem
    have h1 : |localArg θ0 (γ a) - localArg θ0 (γ b)| ≤ π := by linarith
    have h2 : β * |localArg θ0 (γ a) - localArg θ0 (γ b)| ≤ π := by
      have hle : |localArg θ0 (γ a) - localArg θ0 (γ b)| ≤ 2 * α := le_of_lt hθa
      have hm := mul_le_mul_of_nonneg_left hle hβ.le
      nlinarith
    exact coneDist_polarMap_eq_developing ha_pos hb_pos h1 h2
  -- continuity of the developing map
  have hcont_rot : ContinuousOn (fun s => rot * γ s) (Icc a b) :=
    hcont.const_mul rot
  have hcont_log : ContinuousOn (fun s => Complex.log (rot * γ s)) (Icc a b) :=
    hcont_rot.clog hrot_slit
  have hcont_im : ContinuousOn (fun s => (Complex.log (rot * γ s)).im) (Icc a b) :=
    (Complex.imCLM.continuous.comp_continuousOn hcont_log)
  have hcont_arg_fun : ContinuousOn (fun s => localArg θ0 (γ s)) (Icc a b) := by
    have := hcont_im.const_add θ0
    simpa [localArg] using this
  have hcont_dev : ContinuousOn (devFun β θ0 γ) (Icc a b) := by
    have h1 : ContinuousOn (fun s => ‖γ s‖) (Icc a b) := hcont.norm
    have h2 : ContinuousOn (fun s => β * localArg θ0 (γ s)) (Icc a b) :=
      hcont_arg_fun.const_mul β
    have hpair : ContinuousOn (fun s => (‖γ s‖, β * localArg θ0 (γ s))) (Icc a b) :=
      h1.prodMk h2
    have hpol : Continuous polarMap := by
      have := (hasFDerivAt_polarMap (0,0)).continuousAt
      exact continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_polarMap x).continuousAt
    unfold devFun
    exact hpol.comp_continuousOn hpair
  -- differentiability and derivative norm
  have hdiff_dev : DifferentiableOn ℝ (devFun β θ0 γ) (Ioo a b) := by
    intro t ht
    have habt : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hdγ : DifferentiableAt ℝ γ t := hdiff.differentiableAt (Ioo_mem_nhds ht.1 ht.2)
    have hder : HasDerivAt γ (deriv γ t) t := hdγ.hasDerivAt
    exact (hasDerivAt_devFun (β := β) (θ0 := θ0) hder (hrot_slit t habt)).differentiableAt.differentiableWithinAt
  have hderiv_norm : ∀ᵐ t, t ∈ Ioo a b →
      ‖deriv (devFun β θ0 γ) t‖ ≤ speed β γ t := by
    refine Eventually.of_forall fun t ht => ?_
    have habt : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hdγ : DifferentiableAt ℝ γ t := hdiff.differentiableAt (Ioo_mem_nhds ht.1 ht.2)
    have hder : HasDerivAt γ (deriv γ t) t := hdγ.hasDerivAt
    rw [norm_deriv_devFun hder (hrot_slit t habt)]
    rfl
  have hmain := norm_sub_le_integral_of_norm_deriv_le_of_le hab hcont_dev hdiff_dev hderiv_norm hint
  have hsym : ‖devFun β θ0 γ b - devFun β θ0 γ a‖ =
      ‖devFun β θ0 γ a - devFun β θ0 γ b‖ := norm_sub_rev _ _
  rw [hsym] at hmain
  linarith [hdist_eq, hmain]


theorem chain_coneDist_le {β : ℝ} (hβ : 0 ≤ β) {γ : ℝ → ℂ} {t : ℕ → ℝ} (n : ℕ) :
    coneDist β (γ (t 0)) (γ (t n)) ≤
      ∑ k ∈ Finset.range n, coneDist β (γ (t k)) (γ (t (k + 1))) := by
  induction n with
  | zero => simp [coneDist_self]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc coneDist β (γ (t 0)) (γ (t (n + 1)))
        ≤ coneDist β (γ (t 0)) (γ (t n)) + coneDist β (γ (t n)) (γ (t (n + 1))) :=
          coneDist_triangle hβ _ _ _
      _ ≤ ∑ k ∈ Finset.range n, coneDist β (γ (t k)) (γ (t (k + 1))) +
            coneDist β (γ (t n)) (γ (t (n + 1))) := by linarith

theorem regular_bound {β : ℝ} (hβ : 0 < β) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b))
    (hdiff : DifferentiableOn ℝ γ (Ioo a b))
    (hne : ∀ t ∈ Ioo a b, γ t ≠ 0)
    (hna : γ a ≠ 0) (hnb : γ b ≠ 0)
    (hint : IntervalIntegrable (speed β γ) volume a b) :
    coneDist β (γ a) (γ b) ≤ ∫ t in a..b, speed β γ t := by
  rcases eq_or_lt_of_le hab with rfl | hablt
  · rw [coneDist_self]; simp
  -- global nonvanishing on the closed interval
  have hne_all : ∀ t ∈ Icc a b, γ t ≠ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht1
    · exact hna
    rcases eq_or_lt_of_le ht.2 with rfl | ht2
    · exact hnb
    · exact hne t ⟨ht1, ht2⟩
  -- choice of the local sector radii
  let rho : {q : ℂ // q ≠ 0} → ℝ := fun q =>
    Classical.choose (local_sector_bound hβ q.2)
  have hrho_pos : ∀ q : {q : ℂ // q ≠ 0}, 0 < rho q := fun q =>
    (Classical.choose_spec (local_sector_bound hβ q.2)).1
  have hrho_sector : ∀ q : {q : ℂ // q ≠ 0}, ∀ {γ' : ℝ → ℂ} {a' b' : ℝ}, a' ≤ b' →
      ContinuousOn γ' (Icc a' b') →
      DifferentiableOn ℝ γ' (Ioo a' b') →
      (∀ t ∈ Icc a' b', γ' t ∈ Metric.ball q.1 (rho q)) →
      IntervalIntegrable (speed β γ') volume a' b' →
      coneDist β (γ' a') (γ' b') ≤ ∫ t in a'..b', speed β γ' t := fun q =>
    (Classical.choose_spec (local_sector_bound hβ q.2)).2
  -- the restricted curve on the compact interval
  let X := Set.Icc a b
  let γs : X → ℂ := fun x => γ x.1
  have hγs_cont : Continuous γs := by
    change Continuous ((Set.Icc a b).domRestrict γ)
    exact hcont.restrict
  haveI : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  -- open cover of the subtype by the threshold balls
  let c : {q : ℂ // q ≠ 0} → Set X :=
    fun q => {x : X | γs x ∈ Metric.ball q.1 (rho q)}
  have hc_open : ∀ q, IsOpen (c q) := by
    intro q
    exact Metric.isOpen_ball.preimage hγs_cont
  have hc_cover : (univ : Set X) ⊆ ⋃ q, c q := by
    intro x hx
    have hqne : γ x.1 ≠ 0 := hne_all x.1 x.2
    refine Set.mem_iUnion.mpr ⟨⟨γ x.1, hqne⟩, ?_⟩
    show γ x.1 ∈ Metric.ball (γ x.1) (rho ⟨γ x.1, hqne⟩)
    rw [Metric.mem_ball, dist_self]
    exact hrho_pos ⟨γ x.1, hqne⟩
  obtain ⟨δ, hδpos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc_open hc_cover
  -- uniform mesh size
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hbma : 0 < b - a := sub_pos.mpr hablt
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hN
      have : 0 < (b - a) / δ := div_pos hbma hδpos
      linarith
    · exact hpos
  have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hmesh : (b - a) / N < δ := by
    rw [div_lt_iff₀ hNposR]
    have h1 : b - a < N * δ := by
      have := (div_lt_iff₀ hδpos).mp hN
      linarith
    linarith
  -- the uniform partition
  let t : ℕ → ℝ := fun k => a + (k : ℝ) * ((b - a) / N)
  have ht0 : t 0 = a := by simp [t]
  have htN : t N = b := by
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNposR
    simp [t]
    field_simp
    ring
  have ht_mem : ∀ k ≤ N, t k ∈ Icc a b := by
    intro k hk
    constructor
    · simp only [t]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hd : 0 ≤ (b - a) / N := div_nonneg hbma.le hNposR.le
      nlinarith
    · simp only [t]
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
      have hd : 0 ≤ (b - a) / N := div_nonneg hbma.le hNposR.le
      have hkδ : (k : ℝ) * ((b - a) / N) ≤ (N : ℝ) * ((b - a) / N) :=
        mul_le_mul_of_nonneg_right hkN hd
      have hN' : (N : ℝ) * ((b - a) / N) = b - a := by
        field_simp [ne_of_gt hNposR]
      linarith
  have ht_step : ∀ k, t k ≤ t (k + 1) := by
    intro k
    simp only [t]
    have hd : 0 ≤ (b - a) / N := div_nonneg hbma.le hNposR.le
    have : ((k : ℝ) ≤ (k + 1 : ℕ)) := by exact_mod_cast Nat.le_succ k
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith
  have ht_diff : ∀ k < N, t (k + 1) - t k = (b - a) / N := by
    intro k hk
    simp only [t]
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]; ring
  -- each piece satisfies the local sector bound
  have hpiece : ∀ k < N,
      coneDist β (γ (t k)) (γ (t (k + 1))) ≤ ∫ u in t k..t (k + 1), speed β γ u := by
    intro k hk
    have htk : t k ∈ Icc a b := ht_mem k (le_of_lt hk)
    have htk1 : t (k + 1) ∈ Icc a b := ht_mem (k + 1) (Nat.succ_le_of_lt hk)
    -- Lebesgue number at the left endpoint
    let xk : X := ⟨t k, htk⟩
    obtain ⟨q, hq⟩ := hδ xk (Set.mem_univ xk)
    -- image of the subinterval in the ball
    have hball_sub : ∀ u ∈ Icc (t k) (t (k + 1)), γ u ∈ Metric.ball q.1 (rho q) := by
      intro u hu
      have huIcc : u ∈ Icc a b := by
        constructor
        · exact le_trans htk.1 hu.1
        · exact le_trans hu.2 htk1.2
      let xu : X := ⟨u, huIcc⟩
      have hdist : dist xu xk < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have huk : u - t k ≤ t (k + 1) - t k := by linarith [hu.2]
        have hnonneg : 0 ≤ u - t k := by linarith [hu.1]
        rw [abs_of_nonneg hnonneg]
        have hstep := ht_diff k hk
        calc u - t k ≤ t (k + 1) - t k := huk
          _ = (b - a) / N := hstep
          _ < δ := hmesh
      have hmem := hq (Metric.mem_ball.mpr hdist)
      exact hmem
    have hsub : t k ≤ t (k + 1) := ht_step k
    have hcont_sub : ContinuousOn γ (Icc (t k) (t (k + 1))) :=
      hcont.mono (Set.Icc_subset_Icc htk.1 htk1.2)
    have hdiff_sub : DifferentiableOn ℝ γ (Ioo (t k) (t (k + 1))) :=
      hdiff.mono (Set.Ioo_subset_Ioo htk.1 htk1.2)
    have hne_sub : ∀ u ∈ Ioo (t k) (t (k + 1)), γ u ≠ 0 := by
      intro u hu
      exact hne u ⟨lt_of_le_of_lt htk.1 hu.1, lt_of_lt_of_le hu.2 htk1.2⟩
    have hint_sub : IntervalIntegrable (speed β γ) volume (t k) (t (k + 1)) := by
      refine hint.mono_set ?_
      rw [Set.uIcc_of_le hsub, Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc htk.1 htk1.2
    exact hrho_sector q hsub hcont_sub hdiff_sub hball_sub hint_sub
  -- sum the pieces
  have hsum_ineq : coneDist β (γ a) (γ b) ≤
      ∑ k ∈ Finset.range N, ∫ u in t k..t (k + 1), speed β γ u := by
    have h1 := chain_coneDist_le (β := β) hβ.le (γ := γ) (t := t) N
    rw [ht0, htN] at h1
    have h2 : ∑ k ∈ Finset.range N, coneDist β (γ (t k)) (γ (t (k + 1))) ≤
        ∑ k ∈ Finset.range N, ∫ u in t k..t (k + 1), speed β γ u := by
      apply Finset.sum_le_sum
      intro k hk
      exact hpiece k (Finset.mem_range.mp hk)
    linarith
  -- identify the sum of integrals with the full integral
  have hint_pieces : ∀ k < N, IntervalIntegrable (speed β γ) volume (t k) (t (k + 1)) := by
    intro k hk
    refine hint.mono_set ?_
    have hsub : t k ≤ t (k + 1) := ht_step k
    have htk := ht_mem k (Nat.le_of_lt (lt_of_lt_of_le hk (Nat.le_refl N)))
    have htk1 := ht_mem (k + 1) (Nat.succ_le_of_lt hk)
    rw [Set.uIcc_of_le hsub, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc htk.1 htk1.2
  have hsum_int : ∑ k ∈ Finset.range N, ∫ u in t k..t (k + 1), speed β γ u =
      ∫ u in a..b, speed β γ u := by
    rw [← ht0, ← htN]
    exact intervalIntegral.sum_integral_adjacent_intervals hint_pieces
  linarith

theorem coneDist_le_integral_speed {β : ℝ} (hβ : 0 < β) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b))
    (hdiff : DifferentiableOn ℝ γ (Ioo a b))
    (hne : ∀ t ∈ Ioo a b, γ t ≠ 0)
    (hint : IntervalIntegrable (speed β γ) volume a b) :
    coneDist β (γ a) (γ b) ≤ ∫ t in a..b, speed β γ t := by
  rcases eq_or_lt_of_le hab with rfl | hablt
  · rw [coneDist_self]; simp
  have hnonneg_int : 0 ≤ ∫ t in a..b, speed β γ t := by
    apply intervalIntegral.integral_nonneg hab
    intro u hu
    exact speed_nonneg β γ u
  rcases eq_or_ne (γ a) 0 with h0a | hna
  · rcases eq_or_ne (γ b) 0 with h0b | hnb
    · rw [h0a, h0b, coneDist_self]
      exact hnonneg_int
    · -- left endpoint is the vertex, right is nonzero
      let m : ℝ := (a + b) / 2
      have ham : a ≤ m := by simp [m]; linarith
      have hmb : m ≤ b := by simp [m]; linarith
      have hm_lt : a < m ∧ m < b := by
        simp [m]; constructor <;> linarith
      have hγm_ne : γ m ≠ 0 := hne m hm_lt
      -- radial bound on `[a, m]`
      have hcont_am : ContinuousOn γ (Icc a m) := hcont.mono (Set.Icc_subset_Icc le_rfl hmb)
      have hdiff_am : DifferentiableOn ℝ γ (Ioo a m) := hdiff.mono (Set.Ioo_subset_Ioo le_rfl hmb)
      have hne_am : ∀ t ∈ Ioo a m, γ t ≠ 0 := fun t ht =>
        hne t ⟨lt_of_le_of_lt (by linarith) ht.1, lt_of_lt_of_le ht.2 hmb⟩
      have hint_am : IntervalIntegrable (speed β γ) volume a m := by
        refine hint.mono_set ?_
        rw [Set.uIcc_of_le ham, Set.uIcc_of_le hab]
        exact Set.Icc_subset_Icc (le_refl a) hmb
      have hrad := norm_sub_le_integral_speed (β := β) ham hcont_am hdiff_am hne_am hint_am
      rw [h0a, norm_zero, sub_zero] at hrad
      have hrad' : ‖γ m‖ ≤ ∫ t in a..m, speed β γ t := by
        simpa [abs_of_nonneg (norm_nonneg _)] using hrad
      -- sector bound on `[m, b]`
      have hcont_mb : ContinuousOn γ (Icc m b) := hcont.mono (Set.Icc_subset_Icc ham le_rfl)
      have hdiff_mb : DifferentiableOn ℝ γ (Ioo m b) := hdiff.mono (Set.Ioo_subset_Ioo ham le_rfl)
      have hne_mb : ∀ t ∈ Ioo m b, γ t ≠ 0 := fun t ht =>
        hne t ⟨lt_of_le_of_lt ham ht.1, ht.2.trans_le (le_refl b)⟩
      have hint_mb : IntervalIntegrable (speed β γ) volume m b := by
        refine hint.mono_set ?_
        rw [Set.uIcc_of_le hmb, Set.uIcc_of_le hab]
        exact Set.Icc_subset_Icc ham (le_refl b)
      have hreg := regular_bound hβ hmb hcont_mb hdiff_mb hne_mb hγm_ne hnb hint_mb
      -- combine
      have htri := coneDist_triangle (β := β) hβ.le 0 (γ m) (γ b)
      rw [coneDist_vertex_left, coneDist_vertex_left] at htri
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_am hint_mb
      rw [h0a, coneDist_vertex_left]
      linarith
  · rcases eq_or_ne (γ b) 0 with h0b | hnb
    · -- right endpoint is the vertex, left is nonzero
      let m : ℝ := (a + b) / 2
      have ham : a ≤ m := by simp [m]; linarith
      have hmb : m ≤ b := by simp [m]; linarith
      have hm_lt : a < m ∧ m < b := by
        simp [m]; constructor <;> linarith
      have hγm_ne : γ m ≠ 0 := hne m hm_lt
      -- sector bound on `[a, m]`
      have hcont_am : ContinuousOn γ (Icc a m) := hcont.mono (Set.Icc_subset_Icc le_rfl hmb)
      have hdiff_am : DifferentiableOn ℝ γ (Ioo a m) := hdiff.mono (Set.Ioo_subset_Ioo le_rfl hmb)
      have hne_am : ∀ t ∈ Ioo a m, γ t ≠ 0 := fun t ht =>
        hne t ⟨lt_of_le_of_lt (by linarith) ht.1, lt_of_lt_of_le ht.2 hmb⟩
      have hint_am : IntervalIntegrable (speed β γ) volume a m := by
        refine hint.mono_set ?_
        rw [Set.uIcc_of_le ham, Set.uIcc_of_le hab]
        exact Set.Icc_subset_Icc (le_refl a) hmb
      have hreg := regular_bound hβ ham hcont_am hdiff_am hne_am hna hγm_ne hint_am
      -- radial bound on `[m, b]`
      have hcont_mb : ContinuousOn γ (Icc m b) := hcont.mono (Set.Icc_subset_Icc ham le_rfl)
      have hdiff_mb : DifferentiableOn ℝ γ (Ioo m b) := hdiff.mono (Set.Ioo_subset_Ioo ham le_rfl)
      have hne_mb : ∀ t ∈ Ioo m b, γ t ≠ 0 := fun t ht =>
        hne t ⟨lt_of_le_of_lt ham ht.1, ht.2.trans_le (le_refl b)⟩
      have hint_mb : IntervalIntegrable (speed β γ) volume m b := by
        refine hint.mono_set ?_
        rw [Set.uIcc_of_le hmb, Set.uIcc_of_le hab]
        exact Set.Icc_subset_Icc ham (le_refl b)
      have hrad := norm_sub_le_integral_speed (β := β) hmb hcont_mb hdiff_mb hne_mb hint_mb
      rw [h0b, norm_zero, zero_sub, abs_neg] at hrad
      have hrad' : ‖γ m‖ ≤ ∫ t in m..b, speed β γ t := by
        simpa [abs_of_nonneg (norm_nonneg _)] using hrad
      -- combine
      have htri := coneDist_triangle (β := β) hβ.le (γ a) (γ m) 0
      rw [coneDist_vertex, coneDist_vertex] at htri
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_am hint_mb
      rw [h0b, coneDist_vertex]
      linarith
    · exact regular_bound hβ hab hcont hdiff hne hna hnb hint


theorem admissible_lower_bound {β : ℝ} (hβ : 0 < β) {p q : ℂ} {γ : ℝ → ℂ}
    (h : Admissible β p q γ) :
    coneDist β p q ≤ curveLength β γ 0 1 := by
  rcases h with ⟨hcont, hdiff, hne, h0, h1, hint⟩
  unfold curveLength
  rw [← h0, ← h1]
  have hdiff' : DifferentiableOn ℝ γ (Ioo 0 1) :=
    hdiff.differentiableOn (by norm_num)
  exact coneDist_le_integral_speed hβ (by norm_num) hcont hdiff' hne hint

/-! ### Polar curves -/

theorem hasDerivAt_polarCurve {r θ : ℝ → ℝ} {t r' θ' : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s => polarMap (r s, θ s))
      (fderiv ℝ polarMap (r t, θ t) (r', θ')) t := by
  have hpair := hr.prodMk hθ
  have hcomp := (hasFDerivAt_polarMap (r t, θ t)).comp_hasDerivAt t hpair
  convert hcomp using 1
  · ext s
    rfl
  · rw [fderiv_polarMap]
    simp
    ring

theorem speed_polarCurve {β : ℝ} {r θ : ℝ → ℝ} {t r' θ' : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) (hpos : r t ≠ 0) :
    speed β (fun s => polarMap (r s, θ s)) t =
      Real.sqrt (r' ^ 2 + β ^ 2 * r t ^ 2 * θ' ^ 2) := by
  unfold speed
  rw [(hasDerivAt_polarCurve hr hθ).deriv]
  rw [paperConeMetric_polar β hpos]


theorem polarMap_norm_arg (p : ℂ) : polarMap (‖p‖, Complex.arg p) = p := by
  unfold polarMap
  exact Complex.norm_mul_exp_arg_mul_I p

theorem paperConeMetric_ofReal {β : ℝ} {w v : ℝ} (hw : w ≠ 0) :
    paperConeMetric β (w : ℂ) (v : ℂ) = v ^ 2 := by
  rw [paperConeMetric]
  have hn : Complex.normSq (w : ℂ) = w ^ 2 := by
    rw [Complex.normSq_ofReal]; ring
  have hconj : conj (w : ℂ) * (v : ℂ) = ((w * v : ℝ) : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [hconj, Complex.ofReal_re, Complex.ofReal_im, hn]
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  field_simp [hw2]
  ring

theorem deriv_ofReal_curve (ε : ℝ) :
    deriv (fun t : ℝ => ((ε * t * (1 - t) : ℝ) : ℂ)) =
      fun t : ℝ => ((ε * (1 - 2 * t) : ℝ) : ℂ) := by
  funext t
  have hreal : HasDerivAt (fun s : ℝ => ε * s * (1 - s)) (ε * (1 - 2 * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have := (h1.const_mul ε).mul h2
    convert this using 1
    ring
  have hc := hreal.ofReal_comp
  rw [hc.deriv]

theorem admissible_const {β : ℝ} {p : ℂ} (hp : p ≠ 0) :
    Admissible β p p (fun _ : ℝ => p) := by
  have hspeed : ∀ t, speed β (fun _ : ℝ => p) t = 0 := by
    intro t
    unfold speed
    rw [deriv_const]
    simp [paperConeMetric]
  refine ⟨continuousOn_const, ?_, ?_, rfl, rfl, ?_⟩
  · exact contDiffOn_const
  · intro t ht
    exact hp
  · have hzero : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 1 :=
      intervalIntegrable_const
    refine hzero.congr_uIoo ?_
    intro t ht
    exact (hspeed t).symm

theorem length_const {β : ℝ} {p : ℂ} :
    curveLength β (fun _ : ℝ => p) 0 1 = 0 := by
  have hspeed : ∀ t, speed β (fun _ : ℝ => p) t = 0 := by
    intro t
    unfold speed
    rw [deriv_const]
    simp [paperConeMetric]
  unfold curveLength
  have : (fun t => speed β (fun _ : ℝ => p) t) = fun _ => 0 := funext hspeed
  rw [this]
  simp

theorem admissible_vertex_loop {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    Admissible β 0 0 (fun t : ℝ => ((ε * t * (1 - t) : ℝ) : ℂ)) := by
  set γ : ℝ → ℂ := fun t : ℝ => ((ε * t * (1 - t) : ℝ) : ℂ) with hγdef
  have hcont : ContinuousOn γ (Icc 0 1) := by
    apply Continuous.continuousOn
    exact Complex.continuous_ofReal.comp (by fun_prop)
  have hdiff : ContDiffOn ℝ 1 γ (Ioo 0 1) := by
    have hreal : ContDiff ℝ 1 (fun s : ℝ => ε * s * (1 - s)) :=
      (contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)
    have hc : ContDiff ℝ 1 γ := Complex.ofRealCLM.contDiff.comp hreal
    exact hc.contDiffOn
  have hne : ∀ t ∈ Ioo 0 1, γ t ≠ 0 := by
    intro t ht
    have hpos : 0 < ε * t * (1 - t) := by
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have h1 : 0 < 1 - t := by linarith
      positivity
    have hrealne : ε * t * (1 - t) ≠ 0 := ne_of_gt hpos
    have : γ t = ((ε * t * (1 - t) : ℝ) : ℂ) := rfl
    rw [this]
    exact_mod_cast hrealne
  have h0 : γ 0 = 0 := by simp [γ]
  have h1 : γ 1 = 0 := by simp [γ]
  have hspeed_eq : ∀ t ∈ Ioo 0 1,
      speed β γ t = |ε * (1 - 2 * t)| := by
    intro t ht
    have hne_t : γ t ≠ 0 := hne t ht
    unfold speed
    rw [deriv_ofReal_curve ε]
    have hw : ε * t * (1 - t) ≠ 0 := by
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have hpos : 0 < ε * t * (1 - t) := by positivity
      exact ne_of_gt hpos
    rw [paperConeMetric_ofReal (β := β) hw]
    rw [Real.sqrt_sq_eq_abs]
  have hint : IntervalIntegrable (fun t => speed β γ t) volume 0 1 := by
    have hcont_g : Continuous (fun t : ℝ => |ε * (1 - 2 * t)|) := by fun_prop
    have hg : IntervalIntegrable (fun t : ℝ => |ε * (1 - 2 * t)|) volume 0 1 :=
      hcont_g.continuousOn.intervalIntegrable
    refine hg.congr_uIoo ?_
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      simpa [Set.uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    exact (hspeed_eq t ht').symm
  refine ⟨hcont, hdiff, hne, h0, h1, hint⟩

theorem length_vertex_loop_le {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    curveLength β (fun t : ℝ => ((ε * t * (1 - t) : ℝ) : ℂ)) 0 1 ≤ ε := by
  set γ : ℝ → ℂ := fun t : ℝ => ((ε * t * (1 - t) : ℝ) : ℂ) with hγdef
  unfold curveLength
  have hspeed_eq : ∀ t ∈ Ioo 0 1, speed β γ t = |ε * (1 - 2 * t)| := by
    intro t ht
    have hpos : 0 < ε * t * (1 - t) := by
      have : 0 < t := ht.1
      have : t < 1 := ht.2
      positivity
    have hw : ε * t * (1 - t) ≠ 0 := ne_of_gt hpos
    unfold speed
    rw [deriv_ofReal_curve ε]
    rw [paperConeMetric_ofReal (β := β) hw, Real.sqrt_sq_eq_abs]
  have hle : ∀ t ∈ Ioo 0 1, speed β γ t ≤ ε := by
    intro t ht
    rw [hspeed_eq t ht, abs_mul, abs_of_pos hε]
    have : |1 - 2 * t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    nlinarith
  have hconst_int : IntervalIntegrable (fun _ : ℝ => ε) volume 0 1 := intervalIntegrable_const
  have hint : IntervalIntegrable (fun t => speed β γ t) volume 0 1 := by
    have hcont_g : Continuous (fun t : ℝ => |ε * (1 - 2 * t)|) := by fun_prop
    have hg : IntervalIntegrable (fun t : ℝ => |ε * (1 - 2 * t)|) volume 0 1 :=
      hcont_g.continuousOn.intervalIntegrable
    refine hg.congr_uIoo ?_
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      simpa [Set.uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    exact (hspeed_eq t ht').symm
  have hle_Icc : ∀ t ∈ Icc (0 : ℝ) 1, speed β γ t ≤ ε := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · unfold speed
      rw [deriv_ofReal_curve ε]
      simp [γ, paperConeMetric]
      exact hε.le
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · unfold speed
      rw [deriv_ofReal_curve ε]
      simp [γ, paperConeMetric]
      exact hε.le
    exact hle t ⟨ht0, ht1⟩
  calc ∫ t in (0:ℝ)..1, speed β γ t
      ≤ ∫ t in (0:ℝ)..1, ε :=
        intervalIntegral.integral_mono_on (by norm_num) hint hconst_int hle_Icc
    _ = ε := by simp


theorem continuous_polarMap : Continuous polarMap :=
  continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_polarMap x).continuousAt

theorem admissible_radial_from_zero {β : ℝ} {q : ℂ} (hq : q ≠ 0) :
    Admissible β 0 q (fun t : ℝ => polarMap (‖q‖ * t, Complex.arg q)) := by
  set γ : ℝ → ℂ := fun t : ℝ => polarMap (‖q‖ * t, Complex.arg q) with hγdef
  have hcont : ContinuousOn γ (Icc 0 1) := by
    apply Continuous.continuousOn
    exact continuous_polarMap.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
  have hdiff : ContDiffOn ℝ 1 γ (Ioo 0 1) := by
    have hr : ContDiff ℝ 1 (fun s : ℝ => ‖q‖ * s) :=
      contDiff_const.mul contDiff_id
    have hθ : ContDiff ℝ 1 (fun _ : ℝ => Complex.arg q) := contDiff_const
    have hpair : ContDiff ℝ 1 (fun s : ℝ => (‖q‖ * s, Complex.arg q)) :=
      hr.prodMk hθ
    have hc : ContDiff ℝ 1 γ := contDiff_polarMap.comp hpair
    exact hc.contDiffOn
  have hne : ∀ t ∈ Ioo 0 1, γ t ≠ 0 := by
    intro t ht
    have hpos : 0 < ‖q‖ * t := by
      have := norm_pos_iff.mpr hq
      have := ht.1
      positivity
    exact polarMap_ne_zero hpos
  have h0 : γ 0 = 0 := by simp [γ, polarMap]
  have h1 : γ 1 = q := by
    simp only [γ, mul_one]
    exact polarMap_norm_arg q
  have hspeed_eq : ∀ t ∈ Ioo 0 1, speed β γ t = ‖q‖ := by
    intro t ht
    have hr : HasDerivAt (fun s : ℝ => ‖q‖ * s) ‖q‖ t := by
      simpa using (hasDerivAt_id t).const_mul ‖q‖
    have hθ : HasDerivAt (fun _ : ℝ => Complex.arg q) 0 t := hasDerivAt_const t _
    have hpos : 0 < ‖q‖ * t := by
      have := norm_pos_iff.mpr hq; have := ht.1; positivity
    rw [show γ = fun s => polarMap ((fun s => ‖q‖ * s) s, (fun _ => Complex.arg q) s) from rfl]
    rw [speed_polarCurve hr hθ (ne_of_gt hpos)]
    have : (‖q‖ : ℝ) ^ 2 + β ^ 2 * (‖q‖ * t) ^ 2 * (0 : ℝ) ^ 2 = ‖q‖ ^ 2 := by ring
    rw [this, Real.sqrt_sq (norm_nonneg q)]
  have hint : IntervalIntegrable (fun t => speed β γ t) volume 0 1 := by
    have hconst : IntervalIntegrable (fun _ : ℝ => ‖q‖) volume 0 1 := intervalIntegrable_const
    refine hconst.congr_uIoo ?_
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      simpa [Set.uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    exact (hspeed_eq t ht').symm
  exact ⟨hcont, hdiff, hne, h0, h1, hint⟩

theorem length_radial_from_zero {β : ℝ} {q : ℂ} (hq : q ≠ 0) :
    curveLength β (fun t : ℝ => polarMap (‖q‖ * t, Complex.arg q)) 0 1 = ‖q‖ := by
  set γ : ℝ → ℂ := fun t : ℝ => polarMap (‖q‖ * t, Complex.arg q) with hγdef
  have hspeed_eq : ∀ t ∈ Ioo 0 1, speed β γ t = ‖q‖ := by
    intro t ht
    have hr : HasDerivAt (fun s : ℝ => ‖q‖ * s) ‖q‖ t := by
      simpa using (hasDerivAt_id t).const_mul ‖q‖
    have hθ : HasDerivAt (fun _ : ℝ => Complex.arg q) 0 t := hasDerivAt_const t _
    have hpos : 0 < ‖q‖ * t := by
      have := norm_pos_iff.mpr hq; have := ht.1; positivity
    rw [show γ = fun s => polarMap ((fun s => ‖q‖ * s) s, (fun _ => Complex.arg q) s) from rfl]
    rw [speed_polarCurve hr hθ (ne_of_gt hpos)]
    have : (‖q‖ : ℝ) ^ 2 + β ^ 2 * (‖q‖ * t) ^ 2 * (0 : ℝ) ^ 2 = ‖q‖ ^ 2 := by ring
    rw [this, Real.sqrt_sq (norm_nonneg q)]
  unfold curveLength
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (fun t ht => hspeed_eq t ht)]
  simp

theorem admissible_radial_to_zero {β : ℝ} {p : ℂ} (hp : p ≠ 0) :
    Admissible β p 0 (fun t : ℝ => polarMap (‖p‖ * (1 - t), Complex.arg p)) := by
  set γ : ℝ → ℂ := fun t : ℝ => polarMap (‖p‖ * (1 - t), Complex.arg p) with hγdef
  have hcont : ContinuousOn γ (Icc 0 1) := by
    apply Continuous.continuousOn
    apply continuous_polarMap.comp
    exact ((continuous_const.mul (continuous_const.sub continuous_id)).prodMk continuous_const)
  have hdiff : ContDiffOn ℝ 1 γ (Ioo 0 1) := by
    have hr : ContDiff ℝ 1 (fun s : ℝ => ‖p‖ * (1 - s)) :=
      contDiff_const.mul (contDiff_const.sub contDiff_id)
    have hθ : ContDiff ℝ 1 (fun _ : ℝ => Complex.arg p) := contDiff_const
    have hpair : ContDiff ℝ 1 (fun s : ℝ => (‖p‖ * (1 - s), Complex.arg p)) :=
      hr.prodMk hθ
    have hc : ContDiff ℝ 1 γ := contDiff_polarMap.comp hpair
    exact hc.contDiffOn
  have hne : ∀ t ∈ Ioo 0 1, γ t ≠ 0 := by
    intro t ht
    have hpos : 0 < ‖p‖ * (1 - t) := by
      have := norm_pos_iff.mpr hp
      have h1 := ht.2
      have h0 : 0 < 1 - t := by linarith
      positivity
    exact polarMap_ne_zero hpos
  have h0 : γ 0 = p := by
    simp only [γ, sub_zero, mul_one]
    exact polarMap_norm_arg p
  have h1 : γ 1 = 0 := by simp [γ, polarMap]
  have hspeed_eq : ∀ t ∈ Ioo 0 1, speed β γ t = ‖p‖ := by
    intro t ht
    have hr : HasDerivAt (fun s : ℝ => ‖p‖ * (1 - s)) (-‖p‖) t := by
      have h : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have := h.const_mul ‖p‖
      convert this using 1
      ring
    have hθ : HasDerivAt (fun _ : ℝ => Complex.arg p) 0 t := hasDerivAt_const t _
    have hpos : 0 < ‖p‖ * (1 - t) := by
      have := norm_pos_iff.mpr hp
      have h1 := ht.2
      have h0 : 0 < 1 - t := by linarith
      positivity
    rw [show γ = fun s => polarMap ((fun s => ‖p‖ * (1 - s)) s, (fun _ => Complex.arg p) s) from rfl]
    rw [speed_polarCurve hr hθ (ne_of_gt hpos)]
    have : (-‖p‖ : ℝ) ^ 2 + β ^ 2 * (‖p‖ * (1 - t)) ^ 2 * (0 : ℝ) ^ 2 = ‖p‖ ^ 2 := by ring
    rw [this, Real.sqrt_sq (norm_nonneg p)]
  have hint : IntervalIntegrable (fun t => speed β γ t) volume 0 1 := by
    have hconst : IntervalIntegrable (fun _ : ℝ => ‖p‖) volume 0 1 := intervalIntegrable_const
    refine hconst.congr_uIoo ?_
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      simpa [Set.uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    exact (hspeed_eq t ht').symm
  exact ⟨hcont, hdiff, hne, h0, h1, hint⟩

theorem length_radial_to_zero {β : ℝ} {p : ℂ} (hp : p ≠ 0) :
    curveLength β (fun t : ℝ => polarMap (‖p‖ * (1 - t), Complex.arg p)) 0 1 = ‖p‖ := by
  set γ : ℝ → ℂ := fun t : ℝ => polarMap (‖p‖ * (1 - t), Complex.arg p) with hγdef
  have hspeed_eq : ∀ t ∈ Ioo 0 1, speed β γ t = ‖p‖ := by
    intro t ht
    have hr : HasDerivAt (fun s : ℝ => ‖p‖ * (1 - s)) (-‖p‖) t := by
      have h : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have := h.const_mul ‖p‖
      convert this using 1
      ring
    have hθ : HasDerivAt (fun _ : ℝ => Complex.arg p) 0 t := hasDerivAt_const t _
    have hpos : 0 < ‖p‖ * (1 - t) := by
      have := norm_pos_iff.mpr hp
      have h1 := ht.2
      have h0 : 0 < 1 - t := by linarith
      positivity
    rw [show γ = fun s => polarMap ((fun s => ‖p‖ * (1 - s)) s, (fun _ => Complex.arg p) s) from rfl]
    rw [speed_polarCurve hr hθ (ne_of_gt hpos)]
    have : (-‖p‖ : ℝ) ^ 2 + β ^ 2 * (‖p‖ * (1 - t)) ^ 2 * (0 : ℝ) ^ 2 = ‖p‖ ^ 2 := by ring
    rw [this, Real.sqrt_sq (norm_nonneg p)]
  unfold curveLength
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (fun t ht => hspeed_eq t ht)]
  simp


/-! ### Case A: the straight chord in the developed plane -/

theorem localArg_self_real_mul {r ψ : ℝ} (hr : 0 < r) (hψ : ψ ∈ Ioo (-π) π) :
    localArg ψ (r : ℂ) = 0 := by
  rw [localArg_sub]
  have harg : Complex.arg (rotAngle ψ * (r : ℂ)) = -ψ := by
    rw [mul_comm, Complex.arg_real_mul _ hr]
    unfold rotAngle
    have hcast : -(ψ * Complex.I) = ((-ψ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hcast, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr]
    constructor <;> linarith [hψ.1, hψ.2]
  rw [harg]; ring

theorem localArg_self_polarMap {r ψ : ℝ} (hr : 0 < r) (hψ : ψ ∈ Ioo (-π) π) :
    localArg ψ (polarMap (r, 2 * ψ)) = 2 * ψ := by
  rw [localArg_sub]
  have harg : Complex.arg (rotAngle ψ * polarMap (r, 2 * ψ)) = ψ := by
    have hexp : Complex.exp (-(↑ψ * Complex.I)) * Complex.exp (↑(2 * ψ) * Complex.I) =
        Complex.exp ((ψ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hprod : rotAngle ψ * polarMap (r, 2 * ψ) =
        (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
      unfold rotAngle polarMap
      simp only
      calc Complex.exp (-(↑ψ * Complex.I)) * (↑r * Complex.exp (↑(2 * ψ) * Complex.I))
          = (↑r : ℂ) * (Complex.exp (-(↑ψ * Complex.I)) * Complex.exp (↑(2 * ψ) * Complex.I)) := by
            ring
        _ = (↑r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by rw [hexp]
    rw [hprod, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).mpr]
    constructor <;> linarith [hψ.1, hψ.2]
  rw [harg]; ring

noncomputable def chordPoint (rp rq φ t : ℝ) : ℂ :=
  (rp : ℂ) + (t : ℂ) * (polarMap (rq, φ) - (rp : ℂ))

noncomputable def chordCurve (β rp rq δ t : ℝ) : ℂ :=
  polarMap (‖chordPoint rp rq (β * δ) t‖,
    localArg (β * δ / 2) (chordPoint rp rq (β * δ) t) / β)

theorem hasDerivAt_chordPoint (rp rq φ t : ℝ) :
    HasDerivAt (chordPoint rp rq φ) (polarMap (rq, φ) - (rp : ℂ)) t := by
  unfold chordPoint
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h2 := (h1.mul_const (polarMap (rq, φ) - (rp : ℂ))).const_add (rp : ℂ)
  simpa [one_mul] using h2

theorem chordPoint_re_rot_pos {rp rq φ t : ℝ} (hrp : 0 < rp) (hrq : 0 < rq)
    (hφ : |φ| < π) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (rotAngle (φ / 2) * chordPoint rp rq φ t).re := by
  set ψ := φ / 2 with hψdef
  have hψ_abs : |ψ| < π / 2 := by
    rw [hψdef, abs_div]
    norm_num
    linarith
  have hψmem : ψ ∈ Ioo (-π) π := by
    have := abs_lt.mp hψ_abs
    constructor <;> linarith [Real.pi_pos]
  have hψcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hψ_abs)
  -- copy of the segment computation
  have hφψ : φ - ψ = ψ := by rw [hψdef]; ring
  have hz1 : rotAngle ψ * polarMap (rq, φ) =
      (rq : ℂ) * Complex.exp (((φ - ψ : ℝ) : ℂ) * Complex.I) := by
    have hexp : Complex.exp (-(↑ψ * Complex.I)) * Complex.exp (↑φ * Complex.I) =
        Complex.exp (((φ - ψ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    unfold rotAngle polarMap
    simp only
    calc Complex.exp (-(↑ψ * Complex.I)) * ((↑rq : ℂ) * Complex.exp (↑φ * Complex.I))
        = (↑rq : ℂ) * (Complex.exp (-(↑ψ * Complex.I)) * Complex.exp (↑φ * Complex.I)) := by ring
      _ = (↑rq : ℂ) * Complex.exp (((φ - ψ : ℝ) : ℂ) * Complex.I) := by rw [hexp]
  have hz0 : rotAngle ψ * (rp : ℂ) = (rp : ℂ) * Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) := by
    unfold rotAngle
    rw [show -((ψ : ℂ) * Complex.I) = (((-ψ : ℝ) : ℂ)) * Complex.I by push_cast; ring]
    exact mul_comm _ _
  have hre : (rotAngle ψ * chordPoint rp rq φ t).re =
      (1 - t) * (rp * Real.cos ψ) + t * (rq * Real.cos ψ) := by
    have hrewrite : rotAngle ψ * chordPoint rp rq φ t =
        ((1 - t : ℝ) : ℂ) * (rotAngle ψ * (rp : ℂ)) +
          ((t : ℝ) : ℂ) * (rotAngle ψ * polarMap (rq, φ)) := by
      unfold chordPoint
      have hcast : ((1 - t : ℝ) : ℂ) = 1 - (t : ℂ) := by push_cast; ring
      rw [hcast]
      ring
    rw [hrewrite, hz0, hz1]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re]
    rw [show (-ψ : ℝ) = -ψ by ring, Real.cos_neg, hφψ]
    ring
  rw [hre]
  have h1 : 0 ≤ 1 - t := by linarith
  have h2 : 0 < (1 - t) * rp + t * rq := by
    rcases eq_or_lt_of_le h1 with h | h
    · have ht : t = 1 := by linarith
      rw [← h, ht]; simpa using hrq
    · have : 0 < (1 - t) * rp := by positivity
      have : 0 ≤ t * rq := by positivity
      linarith
  have h3 : (1 - t) * (rp * Real.cos ψ) + t * (rq * Real.cos ψ) =
      ((1 - t) * rp + t * rq) * Real.cos ψ := by ring
  rw [h3]
  exact mul_pos h2 hψcos


theorem chordPoint_rot_slit {rp rq φ t : ℝ} (hrp : 0 < rp) (hrq : 0 < rq)
    (hφ : |φ| < π) (ht : t ∈ Icc 0 1) :
    rotAngle (φ / 2) * chordPoint rp rq φ t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  exact chordPoint_re_rot_pos hrp hrq hφ ht.1 ht.2

theorem chordPoint_ne_zero {rp rq φ t : ℝ} (hrp : 0 < rp) (hrq : 0 < rq)
    (hφ : |φ| < π) (ht : t ∈ Icc 0 1) : chordPoint rp rq φ t ≠ 0 := by
  intro h0
  have hpos := chordPoint_re_rot_pos hrp hrq hφ ht.1 ht.2
  rw [h0, mul_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

theorem chordCurve_speed {β rp rq δ t : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hδlt : |β * δ| < π) (ht : t ∈ Ioo 0 1) :
    speed β (chordCurve β rp rq δ) t = ‖polarMap (rq, β * δ) - (rp : ℂ)‖ := by
  set φ : ℝ := β * δ with hφdef
  set ψ : ℝ := φ / 2 with hψdef
  set z : ℝ → ℂ := chordPoint rp rq φ with hzdef
  set z' : ℂ := polarMap (rq, φ) - (rp : ℂ) with hz'def
  have hψ_eq : β * δ / 2 = ψ := by rw [← hφdef, hψdef]
  have htIcc : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht
  have hzder : HasDerivAt z z' t := hasDerivAt_chordPoint rp rq φ t
  have hzne : z t ≠ 0 := chordPoint_ne_zero hrp hrq hδlt htIcc
  have hslit : rotAngle ψ * z t ∈ Complex.slitPlane :=
    chordPoint_rot_slit hrp hrq hδlt htIcc
  have hpos : ‖z t‖ ≠ 0 := norm_ne_zero_iff.mpr hzne
  have hr := hasDerivAt_norm_comp hzder hzne
  have hα := hasDerivAt_localArg (θ0 := ψ) hzder hslit
  have hθ : HasDerivAt (fun s => localArg ψ (z s) / β)
      (((z' / z t).im) / β) t := hα.div_const β
  have hcurve_main : speed β (chordCurve β rp rq δ) t =
      Real.sqrt (((conj (z t) * z').re / ‖z t‖) ^ 2 +
        β ^ 2 * ‖z t‖ ^ 2 * (((z' / z t).im) / β) ^ 2) := by
    have hfun : chordCurve β rp rq δ =
        fun s => polarMap ((fun s => ‖z s‖) s, (fun s => localArg ψ (z s) / β) s) := by
      funext s
      unfold chordCurve
      simp only [← hφdef, ← hzdef, ← hψdef]
    rw [hfun]
    exact speed_polarCurve hr hθ hpos
  -- identify the derivative of the developed point
  have hcomp := hasDerivAt_polarCurve hr hα
  have hevent : ∀ᶠ s in nhds t, s ∈ Ioo 0 1 := Ioo_mem_nhds ht.1 ht.2
  have hEq : (fun s => polarMap (‖z s‖, localArg ψ (z s))) =ᶠ[nhds t] z := by
    filter_upwards [hevent] with s hs
    exact polarMap_localArg ψ (chordPoint_ne_zero hrp hrq hδlt (Ioo_subset_Icc_self hs))
  have hcomp' : HasDerivAt z
      (fderiv ℝ polarMap (‖z t‖, localArg ψ (z t))
        ((conj (z t) * z').re / ‖z t‖, (z' / z t).im)) t :=
    hcomp.congr_of_eventuallyEq hEq.symm
  have huniq : fderiv ℝ polarMap (‖z t‖, localArg ψ (z t))
        ((conj (z t) * z').re / ‖z t‖, (z' / z t).im) = z' :=
    hcomp'.unique hzder
  have hnormSq : Complex.normSq z' =
      ((conj (z t) * z').re / ‖z t‖) ^ 2 + ‖z t‖ ^ 2 * ((z' / z t).im) ^ 2 := by
    have h := normSq_fderiv_polarMap (‖z t‖, localArg ψ (z t))
      ((conj (z t) * z').re / ‖z t‖, (z' / z t).im)
    rw [huniq] at h
    simpa using h
  have hsqrt_arg : ((conj (z t) * z').re / ‖z t‖) ^ 2 +
        β ^ 2 * ‖z t‖ ^ 2 * (((z' / z t).im) / β) ^ 2 = Complex.normSq z' := by
    rw [hnormSq]
    have hβne : β ≠ 0 := ne_of_gt hβ
    field_simp [hβne]
  rw [hcurve_main, hsqrt_arg, Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg z')]


theorem continuous_chordPoint (rp rq φ : ℝ) : Continuous (chordPoint rp rq φ) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_chordPoint rp rq φ t).continuousAt

theorem chordCurve_zero {β rp rq δ : ℝ} (hrp : 0 < rp) (hδlt : |β * δ| < π) :
    chordCurve β rp rq δ 0 = (rp : ℂ) := by
  set φ : ℝ := β * δ with hφdef
  set ψ : ℝ := φ / 2 with hψdef
  have hψmem : ψ ∈ Ioo (-π) π := by
    have hψabs : |ψ| < π / 2 := by
      have h : |φ| / 2 < π / 2 := by linarith [hδlt]
      simpa [hψdef, hφdef, abs_div] using h
    have := abs_lt.mp hψabs
    constructor <;> linarith [Real.pi_pos]
  have hz0 : chordPoint rp rq φ 0 = (rp : ℂ) := by simp [chordPoint]
  unfold chordCurve
  rw [show β * δ = φ from hφdef.symm, show β * δ / 2 = ψ from by rw [hψdef, hφdef]]
  simp only [hz0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrp]
  rw [localArg_self_real_mul hrp hψmem, zero_div]
  unfold polarMap
  simp

theorem chordCurve_one {β rp rq δ : ℝ} (hβ : 0 < β) (hrq : 0 < rq) (hδlt : |β * δ| < π) :
    chordCurve β rp rq δ 1 = polarMap (rq, δ) := by
  set φ : ℝ := β * δ with hφdef
  set ψ : ℝ := φ / 2 with hψdef
  have hψmem : ψ ∈ Ioo (-π) π := by
    have hψabs : |ψ| < π / 2 := by
      have h : |φ| / 2 < π / 2 := by linarith [hδlt]
      simpa [hψdef, hφdef, abs_div] using h
    have := abs_lt.mp hψabs
    constructor <;> linarith [Real.pi_pos]
  have hz1 : chordPoint rp rq φ 1 = polarMap (rq, φ) := by simp [chordPoint]
  have hφψ : φ = 2 * ψ := by rw [hψdef]; ring
  unfold chordCurve
  rw [show β * δ = φ from hφdef.symm, show β * δ / 2 = ψ from by rw [hψdef, hφdef]]
  rw [hz1]
  rw [show ‖polarMap (rq, φ)‖ = rq from norm_polarMap_of_nonneg hrq.le]
  rw [show φ = 2 * ψ from hφψ]
  rw [localArg_self_polarMap hrq hψmem]
  have h2ψ : 2 * ψ = β * δ := hφψ.symm.trans hφdef
  have hdiv : (β * δ) / β = δ := by field_simp [ne_of_gt hβ]
  rw [h2ψ, hdiv]

theorem chordCurve_admissible {β rp rq δ : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hδlt : |β * δ| < π) :
    Admissible β (rp : ℂ) (polarMap (rq, δ)) (chordCurve β rp rq δ) := by
  set φ : ℝ := β * δ with hφdef
  set ψ : ℝ := φ / 2 with hψdef
  have hcont_z : Continuous (chordPoint rp rq φ) := continuous_chordPoint rp rq φ
  have hψ_eq : β * δ / 2 = ψ := by rw [hψdef, hφdef]
  have hcont : ContinuousOn (chordCurve β rp rq δ) (Icc 0 1) := by
    have hcont_norm : ContinuousOn (fun s => ‖chordPoint rp rq φ s‖) (Icc 0 1) :=
      hcont_z.norm.continuousOn
    have hcont_arg : ContinuousOn
        (fun s => localArg ψ (chordPoint rp rq φ s)) (Icc 0 1) := by
      have hrotcont : ContinuousOn (fun s => rotAngle ψ * chordPoint rp rq φ s) (Icc 0 1) :=
        continuous_const.mul hcont_z |>.continuousOn
      have hslit_on : ∀ s ∈ Icc 0 1, rotAngle ψ * chordPoint rp rq φ s ∈ Complex.slitPlane :=
        fun s hs => chordPoint_rot_slit hrp hrq hδlt hs
      have hlogcont := hrotcont.clog hslit_on
      have himcont : ContinuousOn (fun s => (Complex.log (rotAngle ψ * chordPoint rp rq φ s)).im)
          (Icc 0 1) := Complex.imCLM.continuous.comp_continuousOn hlogcont
      have := himcont.const_add ψ
      simpa [localArg] using this
    have hcont_theta : ContinuousOn
        (fun s => localArg ψ (chordPoint rp rq φ s) / β) (Icc 0 1) :=
      hcont_arg.div_const β
    have hcont_pair : ContinuousOn
        (fun s => (‖chordPoint rp rq φ s‖, localArg ψ (chordPoint rp rq φ s) / β)) (Icc 0 1) :=
      hcont_norm.prodMk hcont_theta
    have hcurve_eq : chordCurve β rp rq δ =
        fun s => polarMap (‖chordPoint rp rq φ s‖, localArg ψ (chordPoint rp rq φ s) / β) := by
      funext s
      unfold chordCurve
      simp only [← hφdef, ← hψdef]
    rw [hcurve_eq]
    exact continuous_polarMap.comp_continuousOn hcont_pair
  have hdiff : ContDiffOn ℝ 1 (chordCurve β rp rq δ) (Ioo 0 1) := by
    intro t ht
    have htIcc : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht
    let z : ℝ → ℂ := chordPoint rp rq φ
    have hzne : z t ≠ 0 := chordPoint_ne_zero hrp hrq hδlt htIcc
    have hslit : rotAngle ψ * z t ∈ Complex.slitPlane :=
      chordPoint_rot_slit hrp hrq hδlt htIcc
    have hz : ContDiff ℝ 1 z := by
      unfold z chordPoint
      have hid : ContDiff ℝ 1 (fun s : ℝ => (s : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp contDiff_id
      exact contDiff_const.add (hid.mul contDiff_const)
    have hz_at : ContDiffAt ℝ 1 z t := hz.contDiffAt
    have hw : ContDiffAt ℝ 1 (fun s => rotAngle ψ * z s) t :=
      contDiffAt_const.mul hz_at
    have hlog : ContDiffAt ℝ 1 (fun s => Complex.log (rotAngle ψ * z s)) t := by
      have hlog0 : ContDiffAt ℝ 1 Complex.log (rotAngle ψ * z t) :=
        (Complex.contDiffAt_log hslit).restrict_scalars ℝ
      exact hlog0.comp t hw
    have him : ContDiffAt ℝ 1 (fun s => (Complex.log (rotAngle ψ * z s)).im) t :=
      Complex.imCLM.contDiff.contDiffAt.comp t hlog
    have hlocal : ContDiffAt ℝ 1 (fun s => localArg ψ (z s)) t := by
      simpa [localArg] using contDiffAt_const.add him
    have hnorm : ContDiffAt ℝ 1 (fun s => ‖z s‖) t :=
      hz_at.norm ℝ hzne
    have htheta : ContDiffAt ℝ 1 (fun s => localArg ψ (z s) / β) t :=
      hlocal.div_const β
    have hpair : ContDiffAt ℝ 1 (fun s => (‖z s‖, localArg ψ (z s) / β)) t :=
      hnorm.prodMk htheta
    have hpolar : ContDiffAt ℝ 1
        (fun s => polarMap (‖z s‖, localArg ψ (z s) / β)) t :=
      (contDiff_polarMap (n := 1)).contDiffAt.comp t hpair
    have hcurve_eq : chordCurve β rp rq δ =
        fun s => polarMap (‖z s‖, localArg ψ (z s) / β) := by
      funext s
      unfold chordCurve z
      simp only [← hφdef, ← hψdef]
    rw [hcurve_eq]
    exact hpolar.contDiffWithinAt
  have hne : ∀ t ∈ Ioo 0 1, chordCurve β rp rq δ t ≠ 0 := by
    intro t ht
    have htIcc : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht
    have hzne : chordPoint rp rq φ t ≠ 0 := chordPoint_ne_zero hrp hrq hδlt htIcc
    have hpos : 0 < ‖chordPoint rp rq φ t‖ := norm_pos_iff.mpr hzne
    have hfun : chordCurve β rp rq δ t =
        polarMap (‖chordPoint rp rq φ t‖, localArg ψ (chordPoint rp rq φ t) / β) := by
      unfold chordCurve; simp only [← hφdef, ← hψdef]
    rw [hfun]
    exact polarMap_ne_zero hpos
  have h0 := chordCurve_zero (β := β) (rq := rq) (δ := δ) hrp hδlt
  have h1 := chordCurve_one (β := β) (rp := rp) (δ := δ) hβ hrq hδlt
  have hint : IntervalIntegrable (fun t => speed β (chordCurve β rp rq δ) t) volume 0 1 := by
    have hconst : IntervalIntegrable (fun _ : ℝ => ‖polarMap (rq, φ) - (rp : ℂ)‖) volume 0 1 :=
      intervalIntegrable_const
    refine hconst.congr_uIoo ?_
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      simpa [Set.uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    exact (chordCurve_speed (β := β) (δ := δ) hβ hrp hrq hδlt ht').symm
  exact ⟨hcont, hdiff, hne, h0, h1, hint⟩

theorem length_chordCurve_eq {β rp rq δ : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hδpi : |δ| ≤ π) (hδlt : |β * δ| < π) :
    curveLength β (chordCurve β rp rq δ) 0 1 =
      coneDist β (rp : ℂ) (polarMap (rq, δ)) := by
  set φ : ℝ := β * δ with hφdef
  have hspeed_eq : ∀ t ∈ Ioo 0 1,
      speed β (chordCurve β rp rq δ) t = ‖polarMap (rq, φ) - (rp : ℂ)‖ :=
    fun t ht => chordCurve_speed hβ hrp hrq hδlt ht
  unfold curveLength
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    (fun t ht => hspeed_eq t ht)]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  have hβdelta : β * |δ| < π := by
    have := hδlt
    rwa [abs_mul, abs_of_pos hβ] at this
  have hβpi : β * |0 - δ| ≤ π := by
    rw [zero_sub, abs_neg]
    exact hβdelta.le
  have hdev := coneDist_polarMap_eq_developing (β := β) (r := rp) (s := rq) (θ := 0) (φ := δ)
    hrp hrq (by simpa using hδpi) hβpi
  have hp0 : polarMap (rp, (0 : ℝ)) = (rp : ℂ) := by simp [polarMap]
  have htarget : coneDist β (rp : ℂ) (polarMap (rq, δ)) =
      ‖polarMap (rq, β * δ) - (rp : ℂ)‖ := by
    rw [← hp0, hdev, show β * (0 : ℝ) = 0 by ring, hp0]
    exact norm_sub_rev _ _
  rw [← htarget]

/-! ### Case B: a smooth curve passing close to the vertex -/

noncomputable def vRadius (rp rq m t : ℝ) : ℝ :=
  m + (rp - m) * (1 - Real.smoothTransition (4 * t)) +
    (rq - m) * Real.smoothTransition (4 * t - 3)

noncomputable def vAngle (δ t : ℝ) : ℝ :=
  δ * Real.smoothTransition (2 * t - 1 / 2)

noncomputable def vCurve (β rp rq δ m t : ℝ) : ℂ :=
  polarMap (vRadius rp rq m t, vAngle δ t)


/-! ### Case B: a smooth curve passing close to the vertex -/

theorem differentiable_smoothTransition : Differentiable ℝ Real.smoothTransition :=
  (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)

theorem hasDerivAt_smoothTransition (x : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
  (differentiable_smoothTransition x).hasDerivAt

theorem deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem deriv_smoothTransition_eq_zero_of_neg {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have hev : Real.smoothTransition =ᶠ[nhds x] fun _ : ℝ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  have h : HasDerivAt Real.smoothTransition 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  exact h.deriv

theorem deriv_smoothTransition_eq_zero_of_one_lt {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have hev : Real.smoothTransition =ᶠ[nhds x] fun _ : ℝ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  have h : HasDerivAt Real.smoothTransition 0 x :=
    (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev
  exact h.deriv

theorem hasDerivAt_smoothTransition_comp (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.smoothTransition (a * s + b))
      (deriv Real.smoothTransition (a * t + b) * a) t := by
  have hlin : HasDerivAt (fun s : ℝ => a * s + b) a t := by
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h2 := (h1.const_mul a).add_const b
    convert h2 using 1
    ring
  have hcomp := (hasDerivAt_smoothTransition (a * t + b)).comp t hlin
  exact hcomp


theorem contDiff_vRadius (rp rq m : ℝ) : ContDiff ℝ 1 (vRadius rp rq m) := by
  unfold vRadius
  fun_prop

theorem contDiff_vAngle (δ : ℝ) : ContDiff ℝ 1 (vAngle δ) := by
  unfold vAngle
  fun_prop

theorem hasDerivAt_vRadius (rp rq m t : ℝ) :
    HasDerivAt (vRadius rp rq m)
      (-(rp - m) * (deriv Real.smoothTransition (4 * t) * 4) +
        (rq - m) * (deriv Real.smoothTransition (4 * t - 3) * 4)) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.smoothTransition (4 * s))
      (deriv Real.smoothTransition (4 * t) * 4) t := by
    simpa using hasDerivAt_smoothTransition_comp 4 0 t
  have h2 : HasDerivAt (fun s : ℝ => Real.smoothTransition (4 * s - 3))
      (deriv Real.smoothTransition (4 * t - 3) * 4) t := by
    have h := hasDerivAt_smoothTransition_comp 4 (-3) t
    convert h using 1 <;> ring
  have hsub : HasDerivAt (fun s : ℝ => 1 - Real.smoothTransition (4 * s))
      (-(deriv Real.smoothTransition (4 * t) * 4)) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub h1
    convert h using 1
    ring
  have hA : HasDerivAt (fun s : ℝ => (rp - m) * (1 - Real.smoothTransition (4 * s)))
      (-(rp - m) * (deriv Real.smoothTransition (4 * t) * 4)) t := by
    have h := hsub.const_mul (rp - m)
    convert h using 1
    ring
  have hMA := hA.const_add m
  have hB : HasDerivAt (fun s : ℝ => (rq - m) * Real.smoothTransition (4 * s - 3))
      ((rq - m) * (deriv Real.smoothTransition (4 * t - 3) * 4)) t :=
    h2.const_mul (rq - m)
  have h3 := hMA.add hB
  have hfun : vRadius rp rq m =
      fun s : ℝ => (m + (rp - m) * (1 - Real.smoothTransition (4 * s))) +
        (rq - m) * Real.smoothTransition (4 * s - 3) := by
    funext s; rfl
  rw [hfun]
  exact h3

theorem hasDerivAt_vAngle (δ t : ℝ) :
    HasDerivAt (vAngle δ) (δ * (deriv Real.smoothTransition (2 * t - 1 / 2) * 2)) t := by
  have h : HasDerivAt (fun s : ℝ => Real.smoothTransition (2 * s - 1 / 2))
      (deriv Real.smoothTransition (2 * t - 1 / 2) * 2) t := by
    have h0 := hasDerivAt_smoothTransition_comp 2 (-1 / 2) t
    convert h0 using 1 <;> ring
  have h2 := h.const_mul δ
  unfold vAngle
  exact h2


theorem vRadius_zero (rp rq m : ℝ) : vRadius rp rq m 0 = rp := by
  have h1 : (4 : ℝ) * 0 = 0 := by norm_num
  have h2 : (4 : ℝ) * 0 - 3 = -3 := by norm_num
  rw [vRadius, h2, h1, Real.smoothTransition.zero,
    Real.smoothTransition.zero_of_nonpos (by norm_num : (-3 : ℝ) ≤ 0)]
  ring

theorem vRadius_quarter (rp rq m : ℝ) : vRadius rp rq m (1 / 4) = m := by
  have h1 : (4 : ℝ) * (1 / 4) = 1 := by norm_num
  have h2 : (4 : ℝ) * (1 / 4) - 3 = -2 := by norm_num
  rw [vRadius, h2, h1, Real.smoothTransition.one,
    Real.smoothTransition.zero_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0)]
  ring

theorem vRadius_threequarter (rp rq m : ℝ) : vRadius rp rq m (3 / 4) = m := by
  have h1 : (4 : ℝ) * (3 / 4) = 3 := by norm_num
  have h2 : (4 : ℝ) * (3 / 4) - 3 = 0 := by norm_num
  rw [vRadius, h2, h1, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 3),
    Real.smoothTransition.zero]
  ring

theorem vRadius_one (rp rq m : ℝ) : vRadius rp rq m 1 = rq := by
  have h1 : (4 : ℝ) * 1 = 4 := by norm_num
  have h2 : (4 : ℝ) * 1 - 3 = 1 := by norm_num
  rw [vRadius, h2, h1, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 4),
    Real.smoothTransition.one]
  ring

theorem vAngle_zero (δ : ℝ) : vAngle δ 0 = 0 := by
  have h : (2 : ℝ) * 0 - 1 / 2 = -1 / 2 := by norm_num
  rw [vAngle, h, Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 / 2 : ℝ) ≤ 0), mul_zero]

theorem vAngle_quarter (δ : ℝ) : vAngle δ (1 / 4) = 0 := by
  have h : (2 : ℝ) * (1 / 4) - 1 / 2 = 0 := by norm_num
  rw [vAngle, h, Real.smoothTransition.zero, mul_zero]

theorem vAngle_threequarter (δ : ℝ) : vAngle δ (3 / 4) = δ := by
  have h : (2 : ℝ) * (3 / 4) - 1 / 2 = 1 := by norm_num
  rw [vAngle, h, Real.smoothTransition.one, mul_one]

theorem vAngle_one (δ : ℝ) : vAngle δ 1 = δ := by
  have h : (2 : ℝ) * 1 - 1 / 2 = 3 / 2 := by norm_num
  have h1 : (1 : ℝ) ≤ 3 / 2 := by norm_num
  rw [vAngle, h, Real.smoothTransition.one_of_one_le h1, mul_one]

theorem vRadius_pos {rp rq m t : ℝ} (hm : 0 < m) (hmrp : m < rp) (hmrq : m < rq)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < vRadius rp rq m t := by
  rcases le_or_gt t (1 / 4) with hq | hq
  · have h4t0 : 0 ≤ 4 * t := by linarith
    have h4t1 : 4 * t ≤ 1 := by linarith
    have hsig : Real.smoothTransition (4 * t) = 0 ∨ 0 ≤ Real.smoothTransition (4 * t) :=
      Or.inr (Real.smoothTransition.nonneg _)
    have hzero : Real.smoothTransition (4 * t - 3) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      linarith
    have hle1 : Real.smoothTransition (4 * t) ≤ 1 := Real.smoothTransition.le_one _
    have hnonneg : 0 ≤ 1 - Real.smoothTransition (4 * t) := by linarith
    simp only [vRadius, hzero, mul_zero, add_zero]
    have : 0 ≤ (rp - m) * (1 - Real.smoothTransition (4 * t)) :=
      mul_nonneg (by linarith) hnonneg
    linarith
  · rcases le_or_gt t (3 / 4) with hq2 | hq2
    · have h1 : 1 ≤ 4 * t := by linarith
      have h2 : 4 * t - 3 ≤ 0 := by linarith
      simp only [vRadius, Real.smoothTransition.one_of_one_le h1,
        Real.smoothTransition.zero_of_nonpos h2]
      simpa using hm
    · have h1 : 1 ≤ 4 * t := by linarith
      have h2 : 0 ≤ 4 * t - 3 := by linarith
      have hsig_nonneg : 0 ≤ Real.smoothTransition (4 * t - 3) :=
        Real.smoothTransition.nonneg _
      simp only [vRadius, Real.smoothTransition.one_of_one_le h1]
      have : 0 ≤ (rq - m) * Real.smoothTransition (4 * t - 3) :=
        mul_nonneg (by linarith) hsig_nonneg
      linarith

theorem deriv_vRadius_lt_quarter (rp rq m t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 4) :
    deriv (vRadius rp rq m) t = -(rp - m) * (deriv Real.smoothTransition (4 * t) * 4) := by
  rw [(hasDerivAt_vRadius rp rq m t).deriv]
  have hzero : deriv Real.smoothTransition (4 * t - 3) = 0 :=
    deriv_smoothTransition_eq_zero_of_neg (by linarith)
  rw [hzero]
  ring

theorem deriv_vRadius_quarter_threequarter (rp rq m t : ℝ)
    (ht1 : 1 / 4 < t) (ht2 : t < 3 / 4) :
    deriv (vRadius rp rq m) t = 0 := by
  rw [(hasDerivAt_vRadius rp rq m t).deriv]
  have h1 : 1 < 4 * t := by linarith
  have h2 : 4 * t - 3 < 0 := by linarith
  rw [deriv_smoothTransition_eq_zero_of_one_lt h1, deriv_smoothTransition_eq_zero_of_neg h2]
  ring

theorem deriv_vRadius_threequarter (rp rq m t : ℝ) (ht1 : 3 / 4 < t) (ht2 : t < 1) :
    deriv (vRadius rp rq m) t = (rq - m) * (deriv Real.smoothTransition (4 * t - 3) * 4) := by
  rw [(hasDerivAt_vRadius rp rq m t).deriv]
  have h1 : 1 < 4 * t := by linarith
  rw [deriv_smoothTransition_eq_zero_of_one_lt h1]
  ring

theorem deriv_vAngle_lt_quarter (δ t : ℝ) (ht : t < 1 / 4) :
    deriv (vAngle δ) t = 0 := by
  rw [(hasDerivAt_vAngle δ t).deriv]
  have h : 2 * t - 1 / 2 < 0 := by linarith
  rw [deriv_smoothTransition_eq_zero_of_neg h]
  ring

theorem deriv_vAngle_threequarter (δ t : ℝ) (ht : 3 / 4 < t) :
    deriv (vAngle δ) t = 0 := by
  rw [(hasDerivAt_vAngle δ t).deriv]
  have h : 1 < 2 * t - 1 / 2 := by linarith
  rw [deriv_smoothTransition_eq_zero_of_one_lt h]
  ring


theorem vCurve_zero (β rp rq δ m : ℝ) : vCurve β rp rq δ m 0 = (rp : ℂ) := by
  unfold vCurve
  rw [vRadius_zero, vAngle_zero]
  unfold polarMap
  simp

theorem vCurve_one (β rp rq δ m : ℝ) : vCurve β rp rq δ m 1 = polarMap (rq, δ) := by
  unfold vCurve
  rw [vRadius_one, vAngle_one]

theorem vCurve_speed_eq {β rp rq δ m t : ℝ} (hm : 0 < m) (hmrp : m < rp) (hmrq : m < rq)
    (ht : t ∈ Ioo 0 1) :
    speed β (vCurve β rp rq δ m) t =
      Real.sqrt ((deriv (vRadius rp rq m) t) ^ 2 +
        β ^ 2 * (vRadius rp rq m t) ^ 2 * (deriv (vAngle δ) t) ^ 2) := by
  have htIcc : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht
  have hpos : vRadius rp rq m t ≠ 0 :=
    ne_of_gt (vRadius_pos hm hmrp hmrq ht.1.le ht.2.le)
  have hr := hasDerivAt_vRadius rp rq m t
  have hθ := hasDerivAt_vAngle δ t
  have hcur : vCurve β rp rq δ m =
      fun s => polarMap ((fun s => vRadius rp rq m s) s, (fun s => vAngle δ s) s) := by
    funext s; rfl
  rw [hcur]
  rw [speed_polarCurve hr hθ hpos, hr.deriv, hθ.deriv]

theorem continuous_deriv_vRadius (rp rq m : ℝ) :
    Continuous (deriv (vRadius rp rq m)) :=
  (contDiff_vRadius rp rq m).continuous_deriv le_rfl

theorem continuous_deriv_vAngle (δ : ℝ) : Continuous (deriv (vAngle δ)) :=
  (contDiff_vAngle δ).continuous_deriv le_rfl

theorem continuous_vRadius (rp rq m : ℝ) : Continuous (vRadius rp rq m) :=
  (contDiff_vRadius rp rq m).continuous

theorem continuous_vAngle (δ : ℝ) : Continuous (vAngle δ) :=
  (contDiff_vAngle δ).continuous

theorem vCurve_admissible {β rp rq δ m : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hm : 0 < m) (hmrp : m < rp) (hmrq : m < rq) :
    Admissible β (rp : ℂ) (polarMap (rq, δ)) (vCurve β rp rq δ m) := by
  have hcont_r := continuous_vRadius rp rq m
  have hcont_θ := continuous_vAngle δ
  have hcont_curve : Continuous (vCurve β rp rq δ m) := by
    unfold vCurve
    exact continuous_polarMap.comp (hcont_r.prodMk hcont_θ)
  have hcont : ContinuousOn (vCurve β rp rq δ m) (Icc 0 1) := hcont_curve.continuousOn
  have hdiff : ContDiffOn ℝ 1 (vCurve β rp rq δ m) (Ioo 0 1) := by
    have hc : ContDiff ℝ 1 (vCurve β rp rq δ m) := by
      unfold vCurve
      exact contDiff_polarMap.comp
        ((contDiff_vRadius rp rq m).prodMk (contDiff_vAngle δ))
    exact hc.contDiffOn
  have hne : ∀ t ∈ Ioo 0 1, vCurve β rp rq δ m t ≠ 0 := by
    intro t ht
    have hpos : 0 < vRadius rp rq m t :=
      vRadius_pos hm hmrp hmrq (Ioo_subset_Icc_self ht).1 (Ioo_subset_Icc_self ht).2
    exact polarMap_ne_zero hpos
  have hsp_eq : ∀ t ∈ Ioo 0 1, speed β (vCurve β rp rq δ m) t =
      Real.sqrt ((deriv (vRadius rp rq m) t) ^ 2 +
        β ^ 2 * (vRadius rp rq m t) ^ 2 * (deriv (vAngle δ) t) ^ 2) :=
    fun t ht => vCurve_speed_eq hm hmrp hmrq ht
  have hint : IntervalIntegrable (fun t => speed β (vCurve β rp rq δ m) t) volume 0 1 := by
    have hcr := continuous_deriv_vRadius rp rq m
    have hcθ := continuous_deriv_vAngle δ
    have hgcont : Continuous (fun t : ℝ =>
        Real.sqrt ((deriv (vRadius rp rq m) t) ^ 2 +
          β ^ 2 * (vRadius rp rq m t) ^ 2 * (deriv (vAngle δ) t) ^ 2)) := by
      apply Continuous.sqrt
      fun_prop
    have hg : IntervalIntegrable (fun t : ℝ =>
        Real.sqrt ((deriv (vRadius rp rq m) t) ^ 2 +
          β ^ 2 * (vRadius rp rq m t) ^ 2 * (deriv (vAngle δ) t) ^ 2)) volume 0 1 :=
      hgcont.continuousOn.intervalIntegrable
    refine hg.congr_uIoo ?_
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      simpa [Set.uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    exact (hsp_eq t ht').symm
  exact ⟨hcont, hdiff, hne, vCurve_zero β rp rq δ m, vCurve_one β rp rq δ m, hint⟩


theorem vRadius_eq_m_of_mem {rp rq m t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 3 / 4) :
    vRadius rp rq m t = m := by
  have hv1 : (1 : ℝ) ≤ 4 * t := by linarith
  have hv2 : 4 * t - 3 ≤ 0 := by linarith
  rw [vRadius, Real.smoothTransition.one_of_one_le hv1,
    Real.smoothTransition.zero_of_nonpos hv2]
  ring

theorem vRadius_eq_rp_of_quarter_le {rp rq m t : ℝ} (h : t ≤ 1 / 4) :
    vRadius rp rq m t = m + (rp - m) * (1 - Real.smoothTransition (4 * t)) := by
  have hv2 : 4 * t - 3 ≤ 0 := by linarith
  rw [vRadius, Real.smoothTransition.zero_of_nonpos hv2]
  ring

theorem vRadius_eq_rq_of_threequarter_le {rp rq m t : ℝ} (h : 3 / 4 ≤ t) :
    vRadius rp rq m t = m + (rq - m) * Real.smoothTransition (4 * t - 3) := by
  have hv1 : (1 : ℝ) ≤ 4 * t := by linarith
  rw [vRadius, Real.smoothTransition.one_of_one_le hv1]
  ring

theorem integral_abs_deriv_vRadius {rp rq m : ℝ} (hm : 0 < m) (hmrp : m < rp) (hmrq : m < rq) :
    ∫ t in (0 : ℝ)..1, |deriv (vRadius rp rq m) t| = rp + rq - 2 * m := by
  have hcr : Continuous (deriv (vRadius rp rq m)) := continuous_deriv_vRadius rp rq m
  have hint_abs : ∀ a b : ℝ, IntervalIntegrable (fun t => |deriv (vRadius rp rq m) t|)
      volume a b := fun a b => hcr.abs.continuousOn.intervalIntegrable
  have hint_deriv : ∀ a b : ℝ, IntervalIntegrable (deriv (vRadius rp rq m)) volume a b :=
    fun a b => hcr.continuousOn.intervalIntegrable
  have hdiff_all : ∀ x ∈ uIcc (0 : ℝ) 1, DifferentiableAt ℝ (vRadius rp rq m) x :=
    fun x _ => (hasDerivAt_vRadius rp rq m x).differentiableAt
  have hidx : ∀ a b : ℝ, IntervalIntegrable (deriv (vRadius rp rq m)) volume a b :=
    hint_deriv
  -- first piece
  have hpiece1 : ∫ t in (0 : ℝ)..(1 / 4), |deriv (vRadius rp rq m) t| = rp - m := by
    have hcong : ∫ t in (0 : ℝ)..(1 / 4), |deriv (vRadius rp rq m) t| =
        ∫ t in (0 : ℝ)..(1 / 4), (-deriv (vRadius rp rq m) t) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      dsimp only
      rw [deriv_vRadius_lt_quarter rp rq m t ht.1 ht.2]
      have hd : 0 ≤ deriv Real.smoothTransition (4 * t) * 4 := by
        have := deriv_smoothTransition_nonneg (4 * t)
        nlinarith
      have hprod : 0 ≤ (rp - m) * (deriv Real.smoothTransition (4 * t) * 4) :=
        mul_nonneg (by linarith) hd
      have hnonpos : -(rp - m) * (deriv Real.smoothTransition (4 * t) * 4) ≤ 0 := by
        nlinarith [hprod]
      rw [abs_of_nonpos hnonpos]
    rw [hcong, intervalIntegral.integral_neg]
    have hFTC : ∫ t in (0 : ℝ)..(1 / 4), deriv (vRadius rp rq m) t =
        vRadius rp rq m (1 / 4) - vRadius rp rq m 0 :=
      intervalIntegral.integral_deriv_eq_sub
        (f := vRadius rp rq m)
        (fun x _ => (hasDerivAt_vRadius rp rq m x).differentiableAt)
        (hint_deriv 0 (1 / 4))
    rw [hFTC, vRadius_quarter, vRadius_zero]
    ring
  -- middle piece
  have hpiece2 : ∫ t in (1 / 4 : ℝ)..(3 / 4), |deriv (vRadius rp rq m) t| = 0 := by
    have hcong : ∫ t in (1 / 4 : ℝ)..(3 / 4), |deriv (vRadius rp rq m) t| =
        ∫ t in (1 / 4 : ℝ)..(3 / 4), (0 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      dsimp only
      rw [deriv_vRadius_quarter_threequarter rp rq m t ht.1 ht.2, abs_zero]
    rw [hcong]
    simp
  -- last piece
  have hpiece3 : ∫ t in (3 / 4 : ℝ)..1, |deriv (vRadius rp rq m) t| = rq - m := by
    have hcong : ∫ t in (3 / 4 : ℝ)..1, |deriv (vRadius rp rq m) t| =
        ∫ t in (3 / 4 : ℝ)..1, deriv (vRadius rp rq m) t := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      dsimp only
      rw [deriv_vRadius_threequarter rp rq m t ht.1 ht.2]
      have hd : 0 ≤ deriv Real.smoothTransition (4 * t - 3) * 4 := by
        have := deriv_smoothTransition_nonneg (4 * t - 3)
        nlinarith
      have hprod : 0 ≤ (rq - m) * (deriv Real.smoothTransition (4 * t - 3) * 4) :=
        mul_nonneg (by linarith) hd
      exact abs_of_nonneg hprod
    rw [hcong]
    have hFTC : ∫ t in (3 / 4 : ℝ)..1, deriv (vRadius rp rq m) t =
        vRadius rp rq m 1 - vRadius rp rq m (3 / 4) :=
      intervalIntegral.integral_deriv_eq_sub
        (f := vRadius rp rq m)
        (fun x _ => (hasDerivAt_vRadius rp rq m x).differentiableAt) (hint_deriv (3/4) 1)
    rw [hFTC, vRadius_one, vRadius_threequarter]
  -- combine
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint_abs 0 (1 / 4))
    (hint_abs (1 / 4) 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint_abs (1 / 4) (3 / 4))
    (hint_abs (3 / 4) 1)
  linarith

theorem integral_abs_deriv_vAngle (δ : ℝ) :
    ∫ t in (1 / 4 : ℝ)..(3 / 4), |deriv (vAngle δ) t| = |δ| := by
  have hcθ : Continuous (deriv (vAngle δ)) := continuous_deriv_vAngle δ
  set s : ℝ := if 0 ≤ δ then 1 else -1 with hsdef
  have hsabs : |s| = 1 := by
    rw [hsdef]; split_ifs <;> norm_num
  have hsδ : s * δ = |δ| := by
    rw [hsdef]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · have hlt : δ < 0 := lt_of_not_ge h
      rw [neg_one_mul, abs_of_neg hlt]
  have hderiv_formula : ∀ t : ℝ, deriv (vAngle δ) t =
      δ * (deriv Real.smoothTransition (2 * t - 1 / 2) * 2) :=
    fun t => (hasDerivAt_vAngle δ t).deriv
  have hsign : ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4),
      0 ≤ s * deriv (vAngle δ) t := by
    intro t ht
    rw [hderiv_formula t]
    have hd : 0 ≤ deriv Real.smoothTransition (2 * t - 1 / 2) * 2 := by
      have := deriv_smoothTransition_nonneg (2 * t - 1 / 2)
      nlinarith
    have hrewrite : s * (δ * (deriv Real.smoothTransition (2 * t - 1 / 2) * 2)) =
        (s * δ) * (deriv Real.smoothTransition (2 * t - 1 / 2) * 2) := by ring
    rw [hrewrite, hsδ]
    exact mul_nonneg (abs_nonneg δ) hd
  have hcong : ∫ t in (1 / 4 : ℝ)..(3 / 4), |deriv (vAngle δ) t| =
      ∫ t in (1 / 4 : ℝ)..(3 / 4), s * deriv (vAngle δ) t := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    dsimp only
    have h := hsign t ht
    have habs : |deriv (vAngle δ) t| = |s * deriv (vAngle δ) t| := by
      rw [abs_mul, hsabs, one_mul]
    rw [habs, abs_of_nonneg h]
  rw [hcong]
  rw [intervalIntegral.integral_const_mul]
  have hFTC : ∫ t in (1 / 4 : ℝ)..(3 / 4), deriv (vAngle δ) t =
      vAngle δ (3 / 4) - vAngle δ (1 / 4) :=
    intervalIntegral.integral_deriv_eq_sub (f := vAngle δ)
      (fun x _ => (hasDerivAt_vAngle δ x).differentiableAt)
      (hcθ.continuousOn.intervalIntegrable)
  rw [hFTC, vAngle_threequarter, vAngle_quarter, sub_zero, hsδ]


theorem sqrt_sq_add_sq_le_abs_add (a b : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have ha : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  have hb : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
  rw [ha, hb]
  nlinarith [abs_nonneg a, abs_nonneg b]

theorem integral_abs_deriv_vAngle_zero_one (δ : ℝ) :
    ∫ t in (0 : ℝ)..1, |deriv (vAngle δ) t| = |δ| := by
  have hcθ : Continuous (deriv (vAngle δ)) := continuous_deriv_vAngle δ
  have hint_abs : ∀ a b : ℝ, IntervalIntegrable (fun t => |deriv (vAngle δ) t|)
      volume a b := fun a b => hcθ.abs.continuousOn.intervalIntegrable
  have hpiece1 : ∫ t in (0 : ℝ)..(1 / 4), |deriv (vAngle δ) t| = 0 := by
    have hcong : ∫ t in (0 : ℝ)..(1 / 4), |deriv (vAngle δ) t| =
        ∫ t in (0 : ℝ)..(1 / 4), (0 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      dsimp only
      rw [deriv_vAngle_lt_quarter δ t ht.2, abs_zero]
    rw [hcong]; simp
  have hpiece3 : ∫ t in (3 / 4 : ℝ)..1, |deriv (vAngle δ) t| = 0 := by
    have hcong : ∫ t in (3 / 4 : ℝ)..1, |deriv (vAngle δ) t| =
        ∫ t in (3 / 4 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      dsimp only
      rw [deriv_vAngle_threequarter δ t ht.1, abs_zero]
    rw [hcong]; simp
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint_abs 0 (1 / 4))
    (hint_abs (1 / 4) 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint_abs (1 / 4) (3 / 4))
    (hint_abs (3 / 4) 1)
  have hmid := integral_abs_deriv_vAngle δ
  linarith

theorem integral_vAngle_radial_term {rp rq m δ : ℝ} (hm : 0 < m) (hmrp : m < rp) (hmrq : m < rq) :
    ∫ t in (0 : ℝ)..1, vRadius rp rq m t * |deriv (vAngle δ) t| = m * |δ| := by
  have hcong : ∫ t in (0 : ℝ)..1, vRadius rp rq m t * |deriv (vAngle δ) t| =
      ∫ t in (0 : ℝ)..1, m * |deriv (vAngle δ) t| := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    dsimp only
    rcases lt_or_ge t (1 / 4) with h1 | h1
    · rw [deriv_vAngle_lt_quarter δ t h1, abs_zero, mul_zero, mul_zero]
    · rcases le_or_gt t (3 / 4) with h2 | h2
      · rw [vRadius_eq_m_of_mem h1 h2]
      · rw [deriv_vAngle_threequarter δ t h2, abs_zero, mul_zero, mul_zero]
  rw [hcong, intervalIntegral.integral_const_mul]
  rw [integral_abs_deriv_vAngle_zero_one]

theorem length_vCurve_le {β rp rq δ m : ℝ} (hβ : 0 < β) (hm : 0 < m) (hmrp : m < rp)
    (hmrq : m < rq) :
    curveLength β (vCurve β rp rq δ m) 0 1 ≤ rp + rq + m * (β * |δ|) := by
  have hcr : Continuous (deriv (vRadius rp rq m)) := continuous_deriv_vRadius rp rq m
  have hcθ : Continuous (deriv (vAngle δ)) := continuous_deriv_vAngle δ
  have hcx : Continuous (vRadius rp rq m) := continuous_vRadius rp rq m
  have hgcont : Continuous (fun t : ℝ =>
      Real.sqrt ((deriv (vRadius rp rq m) t) ^ 2 +
        β ^ 2 * (vRadius rp rq m t) ^ 2 * (deriv (vAngle δ) t) ^ 2)) := by
    apply Continuous.sqrt
    fun_prop
  have hspeed_Icc : ∀ t ∈ Icc (0 : ℝ) 1, speed β (vCurve β rp rq δ m) t =
      Real.sqrt ((deriv (vRadius rp rq m) t) ^ 2 +
        β ^ 2 * (vRadius rp rq m t) ^ 2 * (deriv (vAngle δ) t) ^ 2) := by
    intro t ht
    have hpos : vRadius rp rq m t ≠ 0 :=
      ne_of_gt (vRadius_pos hm hmrp hmrq ht.1 ht.2)
    have hr := hasDerivAt_vRadius rp rq m t
    have hθ := hasDerivAt_vAngle δ t
    have hcur : vCurve β rp rq δ m =
        fun s => polarMap ((fun s => vRadius rp rq m s) s, (fun s => vAngle δ s) s) := by
      funext s; rfl
    rw [hcur, speed_polarCurve hr hθ hpos, hr.deriv, hθ.deriv]
  have hpoint : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.sqrt ((deriv (vRadius rp rq m) t) ^ 2 +
        β ^ 2 * (vRadius rp rq m t) ^ 2 * (deriv (vAngle δ) t) ^ 2) ≤
      |deriv (vRadius rp rq m) t| + β * vRadius rp rq m t * |deriv (vAngle δ) t| := by
    intro t ht
    have hpos : 0 < vRadius rp rq m t := vRadius_pos hm hmrp hmrq ht.1 ht.2
    have hsq : β ^ 2 * (vRadius rp rq m t) ^ 2 * (deriv (vAngle δ) t) ^ 2 =
        (β * vRadius rp rq m t * deriv (vAngle δ) t) ^ 2 := by ring
    rw [hsq]
    have hle := sqrt_sq_add_sq_le_abs_add (deriv (vRadius rp rq m) t)
      (β * vRadius rp rq m t * deriv (vAngle δ) t)
    have habs : |β * vRadius rp rq m t * deriv (vAngle δ) t| =
        β * vRadius rp rq m t * |deriv (vAngle δ) t| := by
      rw [abs_mul, abs_of_pos (mul_pos hβ hpos)]
    rwa [habs] at hle
  -- integrability of both sides
  have hg_int : IntervalIntegrable (fun t : ℝ =>
      Real.sqrt ((deriv (vRadius rp rq m) t) ^ 2 +
        β ^ 2 * (vRadius rp rq m t) ^ 2 * (deriv (vAngle δ) t) ^ 2)) volume 0 1 :=
    hgcont.continuousOn.intervalIntegrable
  have hrhs_cont : Continuous (fun t : ℝ =>
      |deriv (vRadius rp rq m) t| + β * vRadius rp rq m t * |deriv (vAngle δ) t|) := by
    fun_prop
  have hrhs_int : IntervalIntegrable (fun t : ℝ =>
      |deriv (vRadius rp rq m) t| + β * vRadius rp rq m t * |deriv (vAngle δ) t|) volume 0 1 :=
    hrhs_cont.continuousOn.intervalIntegrable
  have hcong_lhs : curveLength β (vCurve β rp rq δ m) 0 1 =
      ∫ t in (0 : ℝ)..1, Real.sqrt ((deriv (vRadius rp rq m) t) ^ 2 +
        β ^ 2 * (vRadius rp rq m t) ^ 2 * (deriv (vAngle δ) t) ^ 2) := by
    unfold curveLength
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    exact hspeed_Icc t (Ioo_subset_Icc_self ht)
  have hlin_cont : Continuous (fun t : ℝ =>
      |deriv (vRadius rp rq m) t|) := by fun_prop
  have hrad_cont : Continuous (fun t : ℝ =>
      vRadius rp rq m t * |deriv (vAngle δ) t|) := by fun_prop
  have hlin_int : IntervalIntegrable (fun t : ℝ => |deriv (vRadius rp rq m) t|) volume 0 1 :=
    hlin_cont.continuousOn.intervalIntegrable
  have hrad_int : IntervalIntegrable (fun t : ℝ =>
      vRadius rp rq m t * |deriv (vAngle δ) t|) volume 0 1 :=
    hrad_cont.continuousOn.intervalIntegrable
  have hbeta_int : IntervalIntegrable (fun t : ℝ =>
      β * (vRadius rp rq m t * |deriv (vAngle δ) t|)) volume 0 1 :=
    (continuous_const.mul hrad_cont).continuousOn.intervalIntegrable
  calc curveLength β (vCurve β rp rq δ m) 0 1
      = ∫ t in (0 : ℝ)..1, Real.sqrt ((deriv (vRadius rp rq m) t) ^ 2 +
          β ^ 2 * (vRadius rp rq m t) ^ 2 * (deriv (vAngle δ) t) ^ 2) := hcong_lhs
    _ ≤ ∫ t in (0 : ℝ)..1, (|deriv (vRadius rp rq m) t| +
          β * vRadius rp rq m t * |deriv (vAngle δ) t|) :=
        intervalIntegral.integral_mono_on (by norm_num) hg_int hrhs_int hpoint
    _ = (∫ t in (0 : ℝ)..1, |deriv (vRadius rp rq m) t|) +
          ∫ t in (0 : ℝ)..1, β * vRadius rp rq m t * |deriv (vAngle δ) t| := by
        rw [intervalIntegral.integral_add hlin_int (by
          have : (fun t : ℝ => β * vRadius rp rq m t * |deriv (vAngle δ) t|) =
              fun t => β * (vRadius rp rq m t * |deriv (vAngle δ) t|) := by
            funext t; ring
          rw [this]; exact hbeta_int)]
    _ = (∫ t in (0 : ℝ)..1, |deriv (vRadius rp rq m) t|) +
          β * ∫ t in (0 : ℝ)..1, vRadius rp rq m t * |deriv (vAngle δ) t| := by
        congr 1
        have : (fun t : ℝ => β * vRadius rp rq m t * |deriv (vAngle δ) t|) =
            fun t => β * (vRadius rp rq m t * |deriv (vAngle δ) t|) := by
          funext t; ring
        rw [this, intervalIntegral.integral_const_mul]
    _ = rp + rq - 2 * m + β * (m * |δ|) := by
        rw [integral_abs_deriv_vRadius hm hmrp hmrq, integral_vAngle_radial_term hm hmrp hmrq]
    _ ≤ rp + rq + m * (β * |δ|) := by nlinarith


theorem curveLength_mul_left_unit {β : ℝ} {a : ℂ} (ha : ‖a‖ = 1) (γ : ℝ → ℂ) (x y : ℝ) :
    curveLength β (fun t => a * γ t) x y = curveLength β γ x y := by
  unfold curveLength
  apply intervalIntegral.integral_congr
  intro t ht
  exact speed_mul_unit β ha γ t

theorem admissible_mul_left_unit {β : ℝ} {a : ℂ} (ha : ‖a‖ = 1) {p q : ℂ} {γ : ℝ → ℂ}
    (h : Admissible β p q γ) :
    Admissible β (a * p) (a * q) (fun t => a * γ t) := by
  rcases h with ⟨hcont, hdiff, hne, h0, h1, hint⟩
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ha; norm_num at ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcont.const_mul a
  · exact contDiffOn_const.mul hdiff
  · intro t ht
    exact mul_ne_zero ha0 (hne t ht)
  · simp [h0]
  · simp [h1]
  · have hfun : (fun t => speed β (fun s => a * γ s) t) = fun t => speed β γ t := by
      funext t
      exact speed_mul_unit β ha γ t
    rw [hfun]
    exact hint

theorem coneDist_eq_add_of_pi_le {β : ℝ} {rp rq δ : ℝ} (hrp : 0 < rp) (hrq : 0 < rq)
    (hδpi : |δ| ≤ π) (hge : π ≤ β * |δ|) :
    coneDist β (rp : ℂ) (polarMap (rq, δ)) = rp + rq := by
  have hang : angle (rp : ℂ) (polarMap (rq, δ)) = |δ| := by
    have hp0 : (rp : ℂ) = polarMap (rp, 0) := by simp [polarMap]
    rw [hp0]
    have := angle_polarMap hrp hrq (θ := 0) (φ := δ) (by simpa using hδpi)
    simpa using this
  have hpi : min (β * |δ|) π = π := min_eq_right hge
  rw [coneDist, coneVertexAngle, hang, hpi]
  have hn1 : ‖(rp : ℂ)‖ = rp := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrp]
  have hn2 : ‖polarMap (rq, δ)‖ = rq := norm_polarMap_of_nonneg hrq.le
  rw [hn1, hn2, hingeDist_pi hrp.le hrq.le]


theorem exists_admissible_length_le_add_rotated {β rp rq δ : ℝ} (hβ : 0 < β) (hrp : 0 < rp)
    (hrq : 0 < rq) (hδpi : |δ| ≤ π) {η : ℝ} (hη : 0 < η) :
    ∃ L ∈ AdmissibleLengths β (rp : ℂ) (polarMap (rq, δ)),
      L ≤ coneDist β (rp : ℂ) (polarMap (rq, δ)) + η := by
  rcases lt_or_ge (β * |δ|) π with hlt | hge
  · have hlt_abs : |β * δ| < π := by
      rw [abs_mul, abs_of_pos hβ]
      exact hlt
    have hadm := chordCurve_admissible (β := β) (rp := rp) (rq := rq) (δ := δ) hβ hrp hrq hlt_abs
    have hlen := length_chordCurve_eq (β := β) (rp := rp) (rq := rq) (δ := δ)
      hβ hrp hrq hδpi hlt_abs
    refine ⟨curveLength β (chordCurve β rp rq δ) 0 1, ⟨chordCurve β rp rq δ, hadm, rfl⟩, ?_⟩
    rw [hlen]
    linarith
  · have hDpos : 0 < β * |δ| := lt_of_lt_of_le Real.pi_pos hge
    have hden_pos : 0 < β * |δ| + 1 := by linarith
    let m : ℝ := min (rp / 2) (min (rq / 2) (η / (β * |δ| + 1)))
    have hmpos : 0 < m := by
      apply lt_min (by positivity)
      apply lt_min (by positivity)
      positivity
    have hmrp : m < rp := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hmrq : m < rq := by
      have h1 : m ≤ min (rq / 2) (η / (β * |δ| + 1)) := min_le_right _ _
      have h2 : m ≤ rq / 2 := h1.trans (min_le_left _ _)
      linarith
    have hmD : m * (β * |δ|) ≤ η := by
      have hmle : m ≤ η / (β * |δ| + 1) := by
        have h1 : m ≤ min (rq / 2) (η / (β * |δ| + 1)) := min_le_right _ _
        exact h1.trans (min_le_right _ _)
      have h1 : m * (β * |δ|) ≤ (η / (β * |δ| + 1)) * (β * |δ|) :=
        mul_le_mul_of_nonneg_right hmle hDpos.le
      have h2 : (η / (β * |δ| + 1)) * (β * |δ|) ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        nlinarith [mul_pos hη hDpos]
      linarith
    have hadm := vCurve_admissible (β := β) (rp := rp) (rq := rq) (δ := δ) (m := m)
      hβ hrp hrq hmpos hmrp hmrq
    have hlen := length_vCurve_le (β := β) (rp := rp) (rq := rq) (δ := δ) (m := m)
      hβ hmpos hmrp hmrq
    have hcd := coneDist_eq_add_of_pi_le (β := β) (rp := rp) (rq := rq) (δ := δ)
      hrp hrq hδpi hge
    refine ⟨curveLength β (vCurve β rp rq δ m) 0 1,
      ⟨vCurve β rp rq δ m, hadm, rfl⟩, ?_⟩
    linarith [hlen, hcd, hmD]

theorem exists_admissible_length_le_add {β : ℝ} (hβ : 0 < β) (p q : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ L ∈ AdmissibleLengths β p q, L ≤ coneDist β p q + η := by
  rcases eq_or_ne p 0 with rfl | hp
  · rcases eq_or_ne q 0 with rfl | hq
    · -- vertex to vertex
      have hadm := admissible_vertex_loop (β := β) hβ hη
      have hlen := length_vertex_loop_le (β := β) hβ hη
      refine ⟨curveLength β (fun t : ℝ => ((η * t * (1 - t) : ℝ) : ℂ)) 0 1,
        ⟨_, hadm, rfl⟩, ?_⟩
      rw [coneDist_self]
      linarith
    · -- vertex to nonzero
      have hadm := admissible_radial_from_zero (β := β) (q := q) hq
      have hlen := length_radial_from_zero (β := β) (q := q) hq
      refine ⟨curveLength β (fun t : ℝ => polarMap (‖q‖ * t, Complex.arg q)) 0 1,
        ⟨_, hadm, rfl⟩, ?_⟩
      rw [hlen, coneDist_vertex_left]
      linarith
  · rcases eq_or_ne q 0 with rfl | hq
    · -- nonzero to vertex
      have hadm := admissible_radial_to_zero (β := β) (p := p) hp
      have hlen := length_radial_to_zero (β := β) (p := p) hp
      refine ⟨curveLength β (fun t : ℝ => polarMap (‖p‖ * (1 - t), Complex.arg p)) 0 1,
        ⟨_, hadm, rfl⟩, ?_⟩
      rw [hlen, coneDist_vertex]
      linarith
    · rcases eq_or_ne p q with hpq | hpq
      · subst hpq
        have hadm := admissible_const (β := β) (p := p) hp
        have hlen := length_const (β := β) (p := p)
        refine ⟨curveLength β (fun _ : ℝ => p) 0 1, ⟨_, hadm, rfl⟩, ?_⟩
        rw [hlen, coneDist_self]
        linarith
      · -- both nonzero and distinct
        set θp : ℝ := Complex.arg p with hθp
        set rot : ℂ := rotAngle θp with hrot
        set a : ℂ := Complex.exp ((θp : ℂ) * Complex.I) with ha_def
        set q1 : ℂ := rot * q with hq1
        set rp : ℝ := ‖p‖ with hrpdef
        set rq : ℝ := ‖q1‖ with hrqdef
        set δ : ℝ := Complex.arg q1 with hδdef
        have hrp : 0 < rp := by rw [hrpdef]; exact norm_pos_iff.mpr hp
        have hrot_ne : rot ≠ 0 := rotAngle_ne_zero θp
        have hq1_ne : q1 ≠ 0 := mul_ne_zero hrot_ne hq
        have hrq : 0 < rq := by rw [hrqdef]; exact norm_pos_iff.mpr hq1_ne
        have hδpi : |δ| ≤ π := by rw [hδdef]; exact Complex.abs_arg_le_pi q1
        have hq1_pol : polarMap (rq, δ) = q1 := by
          rw [hrqdef, hδdef]
          exact polarMap_norm_arg q1
        have hp1 : rot * p = (rp : ℂ) := by
          rw [hrpdef, hrot, hθp]
          exact rotAngle_mul_eq_norm θp hp rfl
        have ha_norm : ‖a‖ = 1 := by
          rw [ha_def]
          exact Complex.norm_exp_ofReal_mul_I θp
        have harot : a * rot = 1 := by
          rw [ha_def, hrot, hθp]
          exact rotAngle_mul_inv θp
        have ha_rp : a * (rp : ℂ) = p := by
          rw [← hp1]
          calc a * (rot * p) = (a * rot) * p := by ring
            _ = p := by rw [harot, one_mul]
        have ha_q1 : a * polarMap (rq, δ) = q := by
          rw [hq1_pol, hq1]
          calc a * (rot * q) = (a * rot) * q := by ring
            _ = q := by rw [harot, one_mul]
        have hq1' : polarMap (rq, δ) = rot * q := hq1_pol.trans hq1
        have hcd_rot : coneDist β (rp : ℂ) (polarMap (rq, δ)) = coneDist β p q := by
          have hcd := coneDist_mul_left β hrot_ne p q
          rw [norm_rotAngle, one_mul, hp1] at hcd
          rwa [← hq1'] at hcd
        obtain ⟨L, hLmem, hLle⟩ := exists_admissible_length_le_add_rotated
          (β := β) (rp := rp) (rq := rq) (δ := δ) hβ hrp hrq hδpi hη
        rcases hLmem with ⟨γ, hγadm, rfl⟩
        let γ' : ℝ → ℂ := fun t => a * γ t
        have hγ'adm0 : Admissible β (a * (rp : ℂ)) (a * polarMap (rq, δ)) γ' :=
          admissible_mul_left_unit ha_norm hγadm
        have hγ'adm : Admissible β p q γ' := by
          simpa [ha_rp, ha_q1] using hγ'adm0
        have hlen_eq : curveLength β γ' 0 1 = curveLength β γ 0 1 :=
          curveLength_mul_left_unit ha_norm γ 0 1
        refine ⟨curveLength β γ' 0 1, ⟨γ', hγ'adm, rfl⟩, ?_⟩
        rw [hlen_eq, ← hcd_rot]
        exact hLle


theorem coneDist_eq_sInf_curveLength {β : ℝ} (hβ : 0 < β) (p q : ℂ) :
    coneDist β p q = sInf (AdmissibleLengths β p q) := by
  have hlower : ∀ L ∈ AdmissibleLengths β p q, coneDist β p q ≤ L := by
    rintro L ⟨γ, hγ, rfl⟩
    exact admissible_lower_bound hβ hγ
  have hne : (AdmissibleLengths β p q).Nonempty := by
    obtain ⟨L, hL, -⟩ := exists_admissible_length_le_add hβ p q (by norm_num : (0 : ℝ) < 1)
    exact ⟨L, hL⟩
  have hbdd : BddBelow (AdmissibleLengths β p q) := ⟨coneDist β p q, hlower⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf hne hlower
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨L, hL, hLe⟩ := exists_admissible_length_le_add hβ p q hε
    have h1 : sInf (AdmissibleLengths β p q) ≤ L := csInf_le hbdd hL
    linarith


/-! ## Products of cones -/

section ProductSection

variable {κ ι : Type} [Fintype κ] [Fintype ι]

noncomputable def coneComp (P : ℝ → RealConeModel κ ι) (a : κ) : ℝ → ℂ :=
  fun t => (P t).cone a

noncomputable def euclComp (P : ℝ → RealConeModel κ ι) (i : ι) : ℝ → ℝ :=
  fun t => (P t).eucl i

theorem hasDerivAt_coneComp {P : ℝ → RealConeModel κ ι} {t : ℝ}
    {v : RealConeModel κ ι} (hP : HasDerivAt P v t) (a : κ) :
    HasDerivAt (coneComp P a) (v.cone a) t := by
  have h0 : HasDerivAt (fun s => P s (Sum.inl (0, a))) (v (Sum.inl (0, a))) t := by
    have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : RealConeIndex κ ι => ℝ)
      (Sum.inl (0, a))).hasFDerivAt.comp_hasDerivAt t hP
    simpa [Function.comp_def, PiLp.proj_apply] using h
  have h1 : HasDerivAt (fun s => P s (Sum.inl (1, a))) (v (Sum.inl (1, a))) t := by
    have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : RealConeIndex κ ι => ℝ)
      (Sum.inl (1, a))).hasFDerivAt.comp_hasDerivAt t hP
    simpa [Function.comp_def, PiLp.proj_apply] using h
  have h0c : HasDerivAt (fun s => ((P s (Sum.inl (0, a)) : ℝ) : ℂ))
      ((v (Sum.inl (0, a)) : ℝ) : ℂ) t := h0.ofReal_comp
  have h1c : HasDerivAt (fun s => ((P s (Sum.inl (1, a)) : ℝ) : ℂ) * Complex.I)
      (((v (Sum.inl (1, a)) : ℝ) : ℂ) * Complex.I) t :=
    (h1.ofReal_comp).mul_const Complex.I
  have hsum := h0c.add h1c
  have hfun : coneComp P a = fun s =>
      ((P s (Sum.inl (0, a)) : ℝ) : ℂ) + ((P s (Sum.inl (1, a)) : ℝ) : ℂ) * Complex.I := by
    funext s
    apply Complex.ext
    · simp [coneComp, RealConeModel.cone, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    · simp [coneComp, RealConeModel.cone, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  have hval : ((v (Sum.inl (0, a)) : ℝ) : ℂ) + ((v (Sum.inl (1, a)) : ℝ) : ℂ) * Complex.I =
      v.cone a := by
    apply Complex.ext
    · simp [RealConeModel.cone, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    · simp [RealConeModel.cone, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [hfun, ← hval]
  exact hsum

theorem hasDerivAt_euclComp {P : ℝ → RealConeModel κ ι} {t : ℝ}
    {v : RealConeModel κ ι} (hP : HasDerivAt P v t) (i : ι) :
    HasDerivAt (euclComp P i) (v.eucl i) t := by
  have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : RealConeIndex κ ι => ℝ)
    (Sum.inr i)).hasFDerivAt.comp_hasDerivAt t hP
  convert h using 1
  · ext s
    rfl
  · rfl

noncomputable def prodSpeed (β : κ → ConeAngle) (P : ℝ → RealConeModel κ ι) (t : ℝ) : ℝ :=
  Real.sqrt (productConeMetric β (P t) (deriv P t))

noncomputable def prodLength (β : κ → ConeAngle) (P : ℝ → RealConeModel κ ι) (a b : ℝ) : ℝ :=
  ∫ t in a..b, prodSpeed β P t

def AdmissibleProd (β : κ → ConeAngle) (p q : RealConeModel κ ι)
    (P : ℝ → RealConeModel κ ι) : Prop :=
  ContinuousOn P (Icc 0 1) ∧
  DifferentiableOn ℝ P (Ioo 0 1) ∧
  (∀ a, ∀ t ∈ Ioo 0 1, (P t).cone a ≠ 0) ∧
  P 0 = p ∧ P 1 = q ∧
  (∀ a, IntervalIntegrable (fun t => speed (β a).beta (coneComp P a) t) volume 0 1) ∧
  (∀ i, IntervalIntegrable (fun t => deriv (euclComp P i) t) volume 0 1) ∧
  IntervalIntegrable (fun t => prodSpeed β P t) volume 0 1

def AdmissibleProdLengths (β : κ → ConeAngle) (p q : RealConeModel κ ι) : Set ℝ :=
  { L : ℝ | ∃ P : ℝ → RealConeModel κ ι, AdmissibleProd β p q P ∧ L = prodLength β P 0 1 }

theorem productConeMetric_nonneg_m5 (β : κ → ConeAngle) (p v : RealConeModel κ ι) :
    0 ≤ productConeMetric β p v := by
  unfold productConeMetric
  apply add_nonneg
  · exact Finset.sum_nonneg fun a _ => paperConeMetric_nonneg _ _ _
  · exact Finset.sum_nonneg fun i _ => sq_nonneg _

end ProductSection


section ProductSection2

variable {κ ι : Type} [Fintype κ] [Fintype ι]

theorem prodSpeed_sq {β : κ → ConeAngle} {P : ℝ → RealConeModel κ ι} {t : ℝ}
    (hP : DifferentiableAt ℝ P t) :
    (prodSpeed β P t) ^ 2 =
      (∑ a, (speed (β a).beta (coneComp P a) t) ^ 2) +
        ∑ i, (deriv (euclComp P i) t) ^ 2 := by
  have hder : HasDerivAt P (deriv P t) t := hP.hasDerivAt
  unfold prodSpeed
  rw [Real.sq_sqrt (productConeMetric_nonneg_m5 β (P t) (deriv P t))]
  unfold productConeMetric
  have hterm : ∀ a, paperConeMetric (β a).beta ((P t).cone a) ((deriv P t).cone a) =
      (speed (β a).beta (coneComp P a) t) ^ 2 := by
    intro a
    unfold speed
    rw [(hasDerivAt_coneComp hder a).deriv, Real.sq_sqrt (paperConeMetric_nonneg _ _ _)]
    rfl
  have heterm : ∀ i, ((deriv P t).eucl i) ^ 2 = (deriv (euclComp P i) t) ^ 2 := by
    intro i
    rw [(hasDerivAt_euclComp hder i).deriv]
  rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_congr rfl (fun i _ => heterm i)]

theorem sqrt_sum_sq_integral_le_integral_sqrt_sum_sq
    {α : Type} [Fintype α] {f : α → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hint : ∀ j, IntervalIntegrable (f j) volume a b)
    (hnonneg : ∀ j, ∀ t ∈ Icc a b, 0 ≤ f j t)
    (hintG : IntervalIntegrable (fun t => Real.sqrt (∑ j, (f j t) ^ 2)) volume a b) :
    Real.sqrt (∑ j, (∫ t in a..b, f j t) ^ 2) ≤
      ∫ t in a..b, Real.sqrt (∑ j, (f j t) ^ 2) := by
  set A : α → ℝ := fun j => ∫ t in a..b, f j t with hAdef
  set G : ℝ → ℝ := fun t => Real.sqrt (∑ j, (f j t) ^ 2) with hGdef
  have hN2_nonneg : 0 ≤ ∑ j, (A j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases eq_or_lt_of_le hN2_nonneg with hN2_zero | hN2_pos
  · rw [← hN2_zero, Real.sqrt_zero]
    exact intervalIntegral.integral_nonneg hab (fun t _ => Real.sqrt_nonneg _)
  · set N : ℝ := Real.sqrt (∑ j, (A j) ^ 2) with hNdef
    have hNpos : 0 < N := Real.sqrt_pos.mpr hN2_pos
    set c : α → ℝ := fun j => A j / N with hcdef
    have hNsq : N ^ 2 = ∑ j, (A j) ^ 2 := Real.sq_sqrt hN2_nonneg
    have hc_sq : ∑ j, (c j) ^ 2 = 1 := by
      have h1 : ∀ j, (c j) ^ 2 = (A j) ^ 2 / N ^ 2 := by
        intro j; rw [hcdef]; simp [div_pow]
      rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.sum_div, ← hNsq]
      field_simp [ne_of_gt hNpos]
    have hN_eq : N = ∑ j, c j * A j := by
      have h1 : N = (∑ j, (A j) ^ 2) / N := by
        rw [← hNsq]
        field_simp [ne_of_gt hNpos]
      rw [h1, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcdef]
      ring
    -- rewrite the sum of coefficients times integrals as an integral of a finite sum
    have hc_int : ∀ j, IntervalIntegrable (fun t => c j * f j t) volume a b := by
      intro j
      have h := (hint j).const_mul (c j)
      exact h
    have hsum_int : ∑ j, c j * A j =
        ∫ t in a..b, ∑ j, c j * f j t := by
      rw [intervalIntegral.integral_finsetSum (fun j _ => hc_int j)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hAdef]
      rw [intervalIntegral.integral_const_mul]
    have hpoint : ∀ t ∈ Icc a b, ∑ j, c j * f j t ≤ G t := by
      intro t ht
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset α) c (fun j => f j t)
      have hsqrtc : Real.sqrt (∑ j, (c j) ^ 2) = 1 := by rw [hc_sq, Real.sqrt_one]
      rw [hsqrtc, one_mul] at hcs
      exact hcs
    have hint_sum : IntervalIntegrable (fun t => ∑ j, c j * f j t) volume a b := by
      have h := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) (s := Finset.univ)
        (f := fun j t => c j * f j t) (fun j _ => hc_int j)
      convert h using 1
      · ext t
        simp [Finset.sum_apply]
    have hmono := intervalIntegral.integral_mono_on hab hint_sum hintG hpoint
    rw [← hsum_int, ← hN_eq] at hmono
    exact hmono



theorem prod_dist_le_integral_prodSpeed {β : κ → ConeAngle} {P : ℝ → RealConeModel κ ι}
    {x y : ℝ} (hab : x ≤ y)
    (hcontP : ContinuousOn P (Icc x y))
    (hdiffP : ∀ t ∈ Ioo x y, DifferentiableAt ℝ P t)
    (hne : ∀ a0, ∀ t ∈ Ioo x y, (P t).cone a0 ≠ 0)
    (hcone_int : ∀ a0, IntervalIntegrable (fun t => speed (β a0).beta (coneComp P a0) t) volume x y)
    (heucl_int : ∀ i, IntervalIntegrable (fun t => deriv (euclComp P i) t) volume x y)
    (hprod_int : IntervalIntegrable (fun t => prodSpeed β P t) volume x y) :
    dist (ConeProduct.mk (β := β) (P x)) (ConeProduct.mk (β := β) (P y)) ≤
      ∫ t in x..y, prodSpeed β P t := by
  have hcone_dist_le : ∀ a, coneDist (β a).beta ((P x).cone a) ((P y).cone a) ≤
      ∫ t in x..y, speed (β a).beta (coneComp P a) t := by
    intro a
    have hcont_a : ContinuousOn (coneComp P a) (Icc x y) := by
      have hcomp := (RealConeModel.continuous_cone a).comp_continuousOn hcontP
      unfold coneComp
      exact hcomp
    have hdiff_a : DifferentiableOn ℝ (coneComp P a) (Ioo x y) := by
      intro t ht
      have hdt : DifferentiableAt ℝ P t := hdiffP t ht
      exact (hasDerivAt_coneComp hdt.hasDerivAt a).differentiableAt.differentiableWithinAt
    have hne_a : ∀ t ∈ Ioo x y, coneComp P a t ≠ 0 := fun t ht => hne a t ht
    have hcd := coneDist_le_integral_speed (β := (β a).beta) (β a).pos
      hab hcont_a hdiff_a hne_a (hcone_int a)
    simpa [coneComp] using hcd
  have heucl_le : ∀ i, |(P y).eucl i - (P x).eucl i| ≤
      ∫ t in x..y, |deriv (euclComp P i) t| := by
    intro i
    have hcont_eucl : Continuous (fun p : RealConeModel κ ι => p.eucl i) := by
      have hproj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : RealConeIndex κ ι => ℝ)
        (Sum.inr i)).continuous
      simpa [RealConeModel.eucl, PiLp.proj_apply] using hproj
    have hcont_i : ContinuousOn (euclComp P i) (Icc x y) := by
      have hcomp := hcont_eucl.comp_continuousOn hcontP
      unfold euclComp
      exact hcomp
    have hdiff_i : DifferentiableOn ℝ (euclComp P i) (Ioo x y) := by
      intro t ht
      have hdt : DifferentiableAt ℝ P t := hdiffP t ht
      exact (hasDerivAt_euclComp hdt.hasDerivAt i).differentiableAt.differentiableWithinAt
    have hint_abs : IntervalIntegrable (fun t => |deriv (euclComp P i) t|) volume x y :=
      (heucl_int i).abs
    have hb : ∀ᵐ t, t ∈ Ioo x y →
        ‖deriv (euclComp P i) t‖ ≤ |deriv (euclComp P i) t| := by
      refine Eventually.of_forall fun t ht => ?_
      rw [Real.norm_eq_abs]
    have hbound := norm_sub_le_integral_of_norm_deriv_le_of_le
      hab hcont_i hdiff_i hb hint_abs
    simpa [euclComp, Real.norm_eq_abs] using hbound
  set A : κ → ℝ := fun a0 => ∫ t in x..y, speed (β a0).beta (coneComp P a0) t
  set B : ι → ℝ := fun i => ∫ t in x..y, |deriv (euclComp P i) t|
  have hA_nonneg : ∀ a, 0 ≤ A a := by
    intro a
    exact intervalIntegral.integral_nonneg hab (fun t _ => speed_nonneg _ _ _)
  have hB_nonneg : ∀ i, 0 ≤ B i := by
    intro i
    exact intervalIntegral.integral_nonneg hab (fun t _ => abs_nonneg _)
  have hdist_eq := ConeProduct.dist_mk (β := β) (P x) (P y)
  have hsq_le : (∑ a, coneDist (β a).beta ((P x).cone a) ((P y).cone a) ^ 2) +
        ∑ i, ((P x).eucl i - (P y).eucl i) ^ 2 ≤
      (∑ a, (A a) ^ 2) + ∑ i, (B i) ^ 2 := by
    apply add_le_add
    · apply Finset.sum_le_sum
      intro a ha
      exact pow_le_pow_left₀ (coneDist_nonneg _ _ _) (hcone_dist_le a) 2
    · apply Finset.sum_le_sum
      intro i hi
      have h := heucl_le i
      have hsq : ((P x).eucl i - (P y).eucl i) ^ 2 = |(P y).eucl i - (P x).eucl i| ^ 2 := by
        rw [sq_abs]; ring
      rw [hsq]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsqrt_le : Real.sqrt ((∑ a, coneDist (β a).beta ((P x).cone a) ((P y).cone a) ^ 2) +
        ∑ i, ((P x).eucl i - (P y).eucl i) ^ 2) ≤
      Real.sqrt ((∑ a, (A a) ^ 2) + ∑ i, (B i) ^ 2) :=
    Real.sqrt_le_sqrt hsq_le
  let f : κ ⊕ ι → ℝ → ℝ := fun j =>
    match j with
    | Sum.inl a => fun t => speed (β a).beta (coneComp P a) t
    | Sum.inr i => fun t => |deriv (euclComp P i) t|
  have hf_int : ∀ j : κ ⊕ ι, IntervalIntegrable (f j) volume x y := by
    intro j
    cases j with
    | inl a => exact hcone_int a
    | inr i => exact (heucl_int i).abs
  have hf_nonneg : ∀ j : κ ⊕ ι, ∀ t ∈ Icc x y, 0 ≤ f j t := by
    intro j
    cases j with
    | inl a => intro t ht; exact speed_nonneg _ _ _
    | inr i => intro t ht; exact abs_nonneg _
  have hG_on_Ioo : ∀ t ∈ Ioo x y,
      Real.sqrt (∑ j : κ ⊕ ι, (f j t) ^ 2) = prodSpeed β P t := by
    intro t ht
    have hdP : DifferentiableAt ℝ P t := hdiffP t ht
    have hsq := prodSpeed_sq (β := β) (P := P) (t := t) hdP
    have hsum_eq : ∑ j : κ ⊕ ι, (f j t) ^ 2 =
        (∑ a, (speed (β a).beta (coneComp P a) t) ^ 2) +
          ∑ i, (deriv (euclComp P i) t) ^ 2 := by
      rw [Fintype.sum_sum_type]
      simp [f, sq_abs]
    rw [hsum_eq, ← hsq]
    exact Real.sqrt_sq (by unfold prodSpeed; exact Real.sqrt_nonneg _)
  have hG_int : IntervalIntegrable (fun t => Real.sqrt (∑ j : κ ⊕ ι, (f j t) ^ 2))
      volume x y := by
    refine hprod_int.congr_uIoo ?_
    intro t ht
    have ht' : t ∈ Ioo x y := by
      simpa [Set.uIoo_of_le hab] using ht
    exact (hG_on_Ioo t ht').symm
  have hmink := sqrt_sum_sq_integral_le_integral_sqrt_sum_sq
    (α := κ ⊕ ι) (f := f) (a := x) (b := y) hab
    hf_int hf_nonneg hG_int
  have hInt_sum : ∑ j : κ ⊕ ι, (∫ t in x..y, f j t) ^ 2 =
      (∑ a, (A a) ^ 2) + ∑ i, (B i) ^ 2 := by
    rw [Fintype.sum_sum_type]
  have hInt_G : ∫ t in x..y, Real.sqrt (∑ j : κ ⊕ ι, (f j t) ^ 2) =
      ∫ t in x..y, prodSpeed β P t := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro t ht
    exact hG_on_Ioo t ht
  rw [hdist_eq]
  calc Real.sqrt ((∑ a, coneDist (β a).beta ((P x).cone a) ((P y).cone a) ^ 2) +
        ∑ i, ((P x).eucl i - (P y).eucl i) ^ 2)
      ≤ Real.sqrt ((∑ a, (A a) ^ 2) + ∑ i, (B i) ^ 2) := hsqrt_le
    _ = Real.sqrt (∑ j : κ ⊕ ι, (∫ t in x..y, f j t) ^ 2) := by rw [hInt_sum]
    _ ≤ ∫ t in x..y, Real.sqrt (∑ j : κ ⊕ ι, (f j t) ^ 2) := hmink
    _ = ∫ t in x..y, prodSpeed β P t := hInt_G
    _ = ∫ t in x..y, prodSpeed β P t := rfl


theorem admissibleProd_lower_bound {β : κ → ConeAngle} {p q : RealConeModel κ ι}
    {P : ℝ → RealConeModel κ ι} (h : AdmissibleProd β p q P) :
    dist (ConeProduct.mk (β := β) p) (ConeProduct.mk (β := β) q) ≤ prodLength β P 0 1 := by
  rcases h with ⟨hcontP, hdiffP, hne, hP0, hP1, hcone_int, heucl_int, hprod_int⟩
  have hdiff_at : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ P t :=
    fun t ht => hdiffP.differentiableAt (Ioo_mem_nhds ht.1 ht.2)
  have h := prod_dist_le_integral_prodSpeed (β := β) (P := P)
    (x := (0 : ℝ)) (y := 1) (by norm_num) hcontP hdiff_at hne hcone_int heucl_int hprod_int
  rw [hP0, hP1] at h
  simpa [prodLength] using h


def AdmissibleProdPw (β : κ → ConeAngle) (p q : RealConeModel κ ι)
    (P : ℝ → RealConeModel κ ι) : Prop :=
  ContinuousOn P (Icc 0 1) ∧
  ∃ S : Finset ℝ,
    (∀ t ∈ Ioo 0 1, t ∉ S → ContDiffAt ℝ 1 P t) ∧
    (∀ a, ∀ t ∈ Ioo 0 1, (P t).cone a ≠ 0) ∧
    P 0 = p ∧ P 1 = q ∧
    (∀ a, IntervalIntegrable (fun t => speed (β a).beta (coneComp P a) t) volume 0 1) ∧
    (∀ i, IntervalIntegrable (fun t => deriv (euclComp P i) t) volume 0 1) ∧
    IntervalIntegrable (fun t => prodSpeed β P t) volume 0 1

def AdmissibleProdLengthsPw (β : κ → ConeAngle) (p q : RealConeModel κ ι) : Set ℝ :=
  { L : ℝ | ∃ P : ℝ → RealConeModel κ ι, AdmissibleProdPw β p q P ∧ L = prodLength β P 0 1 }

theorem prod_dist_le_integral_prodSpeed_finset {β : κ → ConeAngle}
    {P : ℝ → RealConeModel κ ι} :
    ∀ (S : Finset ℝ) {x y : ℝ}, x ≤ y →
      ContinuousOn P (Icc x y) →
      (∀ t ∈ Ioo x y, t ∉ S → DifferentiableAt ℝ P t) →
      (∀ a0, ∀ t ∈ Ioo x y, (P t).cone a0 ≠ 0) →
      (∀ a0, IntervalIntegrable (fun t => speed (β a0).beta (coneComp P a0) t) volume x y) →
      (∀ i, IntervalIntegrable (fun t => deriv (euclComp P i) t) volume x y) →
      IntervalIntegrable (fun t => prodSpeed β P t) volume x y →
      dist (ConeProduct.mk (β := β) (P x)) (ConeProduct.mk (β := β) (P y)) ≤
        ∫ t in x..y, prodSpeed β P t := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro x y hxy hcont hdiff hne hcone heucl hprod
      exact prod_dist_le_integral_prodSpeed hxy hcont
        (fun t ht => hdiff t ht (by simp)) hne hcone heucl hprod
  | insert s S hs ih =>
      intro x y hxy hcont hdiff hne hcone heucl hprod
      by_cases hmem : s ∈ Ioo x y
      · rcases hmem with ⟨hxs, hsy⟩
        have hcone1 : ∀ a0, IntervalIntegrable (fun t => speed (β a0).beta (coneComp P a0) t)
            volume x s := by
          intro a0
          refine (hcone a0).mono_set ?_
          rw [Set.uIcc_of_le hxs.le, Set.uIcc_of_le hxy]
          exact Set.Icc_subset_Icc le_rfl hsy.le
        have hcone2 : ∀ a0, IntervalIntegrable (fun t => speed (β a0).beta (coneComp P a0) t)
            volume s y := by
          intro a0
          refine (hcone a0).mono_set ?_
          rw [Set.uIcc_of_le hsy.le, Set.uIcc_of_le hxy]
          exact Set.Icc_subset_Icc hxs.le le_rfl
        have heucl1 : ∀ i, IntervalIntegrable (fun t => deriv (euclComp P i) t) volume x s := by
          intro i
          refine (heucl i).mono_set ?_
          rw [Set.uIcc_of_le hxs.le, Set.uIcc_of_le hxy]
          exact Set.Icc_subset_Icc le_rfl hsy.le
        have heucl2 : ∀ i, IntervalIntegrable (fun t => deriv (euclComp P i) t) volume s y := by
          intro i
          refine (heucl i).mono_set ?_
          rw [Set.uIcc_of_le hsy.le, Set.uIcc_of_le hxy]
          exact Set.Icc_subset_Icc hxs.le le_rfl
        have hprod1 : IntervalIntegrable (fun t => prodSpeed β P t) volume x s := by
          refine hprod.mono_set ?_
          rw [Set.uIcc_of_le hxs.le, Set.uIcc_of_le hxy]
          exact Set.Icc_subset_Icc le_rfl hsy.le
        have hprod2 : IntervalIntegrable (fun t => prodSpeed β P t) volume s y := by
          refine hprod.mono_set ?_
          rw [Set.uIcc_of_le hsy.le, Set.uIcc_of_le hxy]
          exact Set.Icc_subset_Icc hxs.le le_rfl
        have h1 := ih (x := x) (y := s) hxs.le
          (hcont.mono (Set.Icc_subset_Icc le_rfl hsy.le))
          (fun t ht htS => hdiff t ⟨ht.1, lt_trans ht.2 hsy⟩ (by
            intro hti
            rcases Finset.mem_insert.mp hti with hts | hS
            · exact absurd hts (ne_of_lt ht.2)
            · exact htS hS))
          (fun a0 t ht => hne a0 t ⟨ht.1, lt_trans ht.2 hsy⟩)
          hcone1 heucl1 hprod1
        have h2 := ih (x := s) (y := y) hsy.le
          (hcont.mono (Set.Icc_subset_Icc hxs.le le_rfl))
          (fun t ht htS => hdiff t ⟨lt_trans hxs ht.1, ht.2⟩ (by
            intro hti
            rcases Finset.mem_insert.mp hti with hts | hS
            · exact absurd hts (ne_of_gt ht.1)
            · exact htS hS))
          (fun a0 t ht => hne a0 t ⟨lt_trans hxs ht.1, ht.2⟩)
          hcone2 heucl2 hprod2
        have htri := dist_triangle (ConeProduct.mk (β := β) (P x))
          (ConeProduct.mk (β := β) (P s)) (ConeProduct.mk (β := β) (P y))
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hprod1 hprod2
        linarith
      · have hS := ih (x := x) (y := y) hxy hcont
          (fun t ht htS => hdiff t ht (by
            intro hti
            rcases Finset.mem_insert.mp hti with hts | hS'
            · exact hmem (hts ▸ ht)
            · exact htS hS')) hne hcone heucl hprod
        exact hS

theorem admissibleProdPw_lower_bound {β : κ → ConeAngle} {p q : RealConeModel κ ι}
    {P : ℝ → RealConeModel κ ι} (h : AdmissibleProdPw β p q P) :
    dist (ConeProduct.mk (β := β) p) (ConeProduct.mk (β := β) q) ≤ prodLength β P 0 1 := by
  rcases h with ⟨hcont, S, hdiff, hne, hP0, hP1, hcone, heucl, hprod⟩
  have hdiff' : ∀ t ∈ Ioo 0 1, t ∉ S → DifferentiableAt ℝ P t :=
    fun t ht htS => (hdiff t ht htS).differentiableAt (by norm_num)
  have h := prod_dist_le_integral_prodSpeed_finset (β := β) (P := P) S
    (x := (0 : ℝ)) (y := 1) (by norm_num) hcont hdiff' hne hcone heucl hprod
  rw [hP0, hP1] at h
  simpa [prodLength] using h


/-! ### Constant-speed piecewise near-vertex curve -/

noncomputable def vPwL (β rp rq δ m : ℝ) : ℝ :=
  rp + rq + m * (β * |δ| - 2)

noncomputable def vPwT1 (β rp rq δ m : ℝ) : ℝ :=
  (rp - m) / vPwL β rp rq δ m

noncomputable def vPwT2 (β rp rq δ m : ℝ) : ℝ :=
  vPwT1 β rp rq δ m + β * m * |δ| / vPwL β rp rq δ m

noncomputable def vPwRad (rp m L t2 t : ℝ) : ℝ :=
  max m (rp - L * t) + max 0 (L * (t - t2))

noncomputable def vPwAng (t1 t2 δ t : ℝ) : ℝ :=
  (δ / (t2 - t1)) * (min t2 (max t1 t) - t1)

noncomputable def vPwCurve (β rp rq δ m t : ℝ) : ℂ :=
  polarMap (vPwRad rp m (vPwL β rp rq δ m) (vPwT2 β rp rq δ m) t,
    vPwAng (vPwT1 β rp rq δ m) (vPwT2 β rp rq δ m) δ t)

theorem vPwL_pos {β rp rq δ m : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hm : 0 < m) (hge : π ≤ β * |δ|) : 0 < vPwL β rp rq δ m := by
  unfold vPwL
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have hD : 0 ≤ β * |δ| - 2 := by linarith
  have hmD : 0 ≤ m * (β * |δ| - 2) := mul_nonneg hm.le hD
  linarith

theorem vPwT1_pos {β rp rq δ m : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hm : 0 < m) (hmrp : m < rp) (hge : π ≤ β * |δ|) :
    0 < vPwT1 β rp rq δ m := by
  unfold vPwT1
  have hL := vPwL_pos hβ hrp hrq hm hge
  exact div_pos (by linarith) hL

theorem vPwT2_sub_T1 {β rp rq δ m : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hm : 0 < m) (hge : π ≤ β * |δ|) :
    vPwT2 β rp rq δ m - vPwT1 β rp rq δ m = β * m * |δ| / vPwL β rp rq δ m := by
  unfold vPwT2
  ring

theorem vPwT2_lt_one {β rp rq δ m : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hm : 0 < m) (hmrq : m < rq) (hge : π ≤ β * |δ|) :
    vPwT2 β rp rq δ m < 1 := by
  unfold vPwT2 vPwT1
  set L := vPwL β rp rq δ m with hLdef
  have hL := vPwL_pos hβ hrp hrq hm hge
  have hLne : L ≠ 0 := ne_of_gt hL
  have hsum : (rp - m) / L + β * m * |δ| / L = (rp - m + β * m * |δ|) / L := by
    field_simp [hLne]
  rw [show vPwL β rp rq δ m = L from hLdef.symm] at *
  rw [hsum, div_lt_one hL]
  have hLval : L = rp + rq + m * (β * |δ| - 2) := by rw [hLdef]; rfl
  rw [hLval]
  nlinarith [hmrq]

theorem vPwT1_lt_T2 {β rp rq δ m : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hm : 0 < m) (hge : π ≤ β * |δ|) :
    vPwT1 β rp rq δ m < vPwT2 β rp rq δ m := by
  have h := vPwT2_sub_T1 (β := β) (rp := rp) (rq := rq) (δ := δ) (m := m)
    hβ hrp hrq hm hge
  have hL := vPwL_pos hβ hrp hrq hm hge
  have hδpos : 0 < |δ| := by
    have hpi := Real.pi_pos
    have : 0 < β * |δ| := lt_of_lt_of_le hpi hge
    nlinarith
  have hpos : 0 < β * m * |δ| / vPwL β rp rq δ m := div_pos (by positivity) hL
  linarith

theorem vPwRad_pos (rp m L t2 t : ℝ) (hm : 0 < m) :
    0 < vPwRad rp m L t2 t := by
  unfold vPwRad
  have h1 : m ≤ max m (rp - L * t) := le_max_left _ _
  have h2 : 0 ≤ max 0 (L * (t - t2)) := le_max_left _ _
  linarith

theorem continuous_vPwRad (rp m L t2 : ℝ) : Continuous (vPwRad rp m L t2) := by
  unfold vPwRad
  have h1 : Continuous fun t : ℝ => max m (rp - L * t) :=
    continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))
  have h2 : Continuous fun t : ℝ => max 0 (L * (t - t2)) :=
    continuous_const.max (continuous_const.mul (continuous_id.sub continuous_const))
  exact h1.add h2

theorem continuous_vPwAng (t1 t2 δ : ℝ) : Continuous (vPwAng t1 t2 δ) := by
  unfold vPwAng
  have h : Continuous fun t : ℝ => min t2 (max t1 t) - t1 :=
    (continuous_const.min (continuous_const.max continuous_id)).sub continuous_const
  exact continuous_const.mul h

theorem continuous_vPwCurve (β rp rq δ m : ℝ) : Continuous (vPwCurve β rp rq δ m) := by
  unfold vPwCurve
  apply continuous_polarMap.comp
  exact (continuous_vPwRad _ _ _ _).prodMk (continuous_vPwAng _ _ _)

theorem vPwCurve_zero {β rp rq δ m : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hm : 0 < m) (hmrp : m < rp) (hge : π ≤ β * |δ|) :
    vPwCurve β rp rq δ m 0 = (rp : ℂ) := by
  set L := vPwL β rp rq δ m with hL
  set t1 := vPwT1 β rp rq δ m with ht1
  set t2 := vPwT2 β rp rq δ m with ht2
  have hLpos := vPwL_pos hβ hrp hrq hm hge
  have ht1pos := vPwT1_pos hβ hrp hrq hm hmrp hge
  have ht2gt := vPwT1_lt_T2 (β:=β) (rp:=rp) (rq:=rq) (δ:=δ) (m:=m) hβ hrp hrq hm hge
  have hrad : vPwRad rp m L t2 0 = rp := by
    unfold vPwRad
    have h1 : max m (rp - L * 0) = rp := by
      rw [mul_zero, sub_zero]
      exact max_eq_right hmrp.le
    have h2 : max 0 (L * (0 - t2)) = 0 := by
      have : L * (0 - t2) < 0 := by nlinarith
      exact max_eq_left this.le
    rw [h1, h2, add_zero]
  have hang : vPwAng t1 t2 δ 0 = 0 := by
    unfold vPwAng
    rw [ht1, ht2]
    have hmax : max (vPwT1 β rp rq δ m) (0:ℝ) = vPwT1 β rp rq δ m :=
      max_eq_left ht1pos.le
    have hmin : min (vPwT2 β rp rq δ m) (vPwT1 β rp rq δ m) = vPwT1 β rp rq δ m :=
      min_eq_right ht2gt.le
    rw [hmax, hmin, sub_self, mul_zero]
  unfold vPwCurve
  rw [← hL, ← ht1, ← ht2, hrad, hang]
  unfold polarMap
  simp

theorem vPwCurve_one {β rp rq δ m : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hm : 0 < m) (hmrq : m < rq) (hge : π ≤ β * |δ|) :
    vPwCurve β rp rq δ m 1 = polarMap (rq, δ) := by
  set L := vPwL β rp rq δ m with hL
  set t1 := vPwT1 β rp rq δ m with ht1
  set t2 := vPwT2 β rp rq δ m with ht2
  have hLpos := vPwL_pos hβ hrp hrq hm hge
  have ht2lt := vPwT2_lt_one (β:=β) (rp:=rp) (rq:=rq) (δ:=δ) (m:=m) hβ hrp hrq hm hmrq hge
  have ht1t2 := vPwT1_lt_T2 (β:=β) (rp:=rp) (rq:=rq) (δ:=δ) (m:=m) hβ hrp hrq hm hge
  have ht1lt1 : t1 < 1 := lt_trans ht1t2 ht2lt
  have hrad : vPwRad rp m L t2 1 = rq := by
    unfold vPwRad
    have h1 : rp - L * 1 < m := by
      rw [mul_one, hL]
      unfold vPwL
      have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
      have hD : 0 ≤ m * (β * |δ| - 2) := mul_nonneg hm.le (by linarith)
      nlinarith
    have hmax1 : max m (rp - L * 1) = m := max_eq_left h1.le
    have hLne : vPwL β rp rq δ m ≠ 0 := ne_of_gt (vPwL_pos hβ hrp hrq hm hge)
    have ht1val : L * t1 = rp - m := by
      rw [hL, ht1]
      simp only [vPwT1]
      field_simp [hLne]
    have ht2val : L * t2 = rp - m + β * m * |δ| := by
      rw [hL, ht2]
      simp only [vPwT2, vPwT1]
      field_simp [hLne]
    have h2 : L * (1 - t2) = rq - m := by
      have hrew : L * (1 - t2) = L - L * t2 := by ring
      rw [hrew, ht2val, hL]
      unfold vPwL
      ring
    have hmax2 : max 0 (L * (1 - t2)) = rq - m := by
      rw [h2]
      exact max_eq_right (by linarith)
    rw [hmax1, hmax2]
    ring
  have hang : vPwAng t1 t2 δ 1 = δ := by
    unfold vPwAng
    rw [ht1, ht2]
    have hmax : max (vPwT1 β rp rq δ m) (1:ℝ) = 1 := max_eq_right ht1lt1.le
    have hmin : min (vPwT2 β rp rq δ m) (1:ℝ) = vPwT2 β rp rq δ m := min_eq_left ht2lt.le
    rw [hmax, hmin]
    have hne : vPwT2 β rp rq δ m - vPwT1 β rp rq δ m ≠ 0 := ne_of_gt (sub_pos.mpr ht1t2)
    field_simp [hne]
  unfold vPwCurve
  rw [← hL, ← ht1, ← ht2, hrad, hang]


theorem vPwL_mul_T1_eq {β rp rq δ m : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hm : 0 < m) (hge : π ≤ β * |δ|) :
    vPwL β rp rq δ m * vPwT1 β rp rq δ m = rp - m := by
  unfold vPwT1
  field_simp [ne_of_gt (vPwL_pos hβ hrp hrq hm hge)]

theorem vPwL_mul_T2_eq {β rp rq δ m : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hm : 0 < m) (hge : π ≤ β * |δ|) :
    vPwL β rp rq δ m * vPwT2 β rp rq δ m = rp - m + β * m * |δ| := by
  unfold vPwT2 vPwT1
  field_simp [ne_of_gt (vPwL_pos hβ hrp hrq hm hge)]

theorem vPwCurve_speed_outside {β rp rq δ m t : ℝ} (hβ : 0 < β) (hrp : 0 < rp)
    (hrq : 0 < rq) (hm : 0 < m) (hmrp : m < rp) (hmrq : m < rq)
    (hge : π ≤ β * |δ|) (ht : t ∈ Ioo 0 1)
    (ht1 : t ≠ vPwT1 β rp rq δ m) (ht2 : t ≠ vPwT2 β rp rq δ m) :
    ContDiffAt ℝ 1 (vPwCurve β rp rq δ m) t ∧
      speed β (vPwCurve β rp rq δ m) t = vPwL β rp rq δ m := by
  set L := vPwL β rp rq δ m with hLdef
  set t1 := vPwT1 β rp rq δ m with ht1def
  set t2 := vPwT2 β rp rq δ m with ht2def
  have hLpos : 0 < L := by rw [hLdef]; exact vPwL_pos hβ hrp hrq hm hge
  have ht1t2 : t1 < t2 := by
    rw [ht1def, ht2def]
    exact vPwT1_lt_T2 hβ hrp hrq hm hge
  have ht2lt : t2 < 1 := by
    rw [ht2def]
    exact vPwT2_lt_one hβ hrp hrq hm hmrq hge
  have hLt1 : L * t1 = rp - m := by
    rw [hLdef, ht1def]
    exact vPwL_mul_T1_eq hβ hrp hrq hm hge
  have hLt2 : L * t2 = rp - m + β * m * |δ| := by
    rw [hLdef, ht2def]
    exact vPwL_mul_T2_eq hβ hrp hrq hm hge
  have hδabs : 0 < |δ| := by
    have hpi := Real.pi_pos
    have hD : 0 < β * |δ| := lt_of_lt_of_le hpi hge
    nlinarith
  have hdiff_t : t2 - t1 = β * m * |δ| / L := by
    rw [ht1def, ht2def, hLdef]
    exact vPwT2_sub_T1 hβ hrp hrq hm hge
  have hne_t1t2 : t2 - t1 ≠ 0 := ne_of_gt (sub_pos.mpr ht1t2)
  rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
  · -- first branch t < t1
    have hform : ∀ s : ℝ, s < t1 → vPwCurve β rp rq δ m s = polarMap (rp - L * s, 0) := by
      intro s hs
      have hs2 : s < t2 := lt_trans hs ht1t2
      have hLs : L * s < L * t1 := mul_lt_mul_of_pos_left hs hLpos
      have hrad_eq : vPwRad rp m L t2 s = rp - L * s := by
        unfold vPwRad
        have hmax1 : max m (rp - L * s) = rp - L * s :=
          max_eq_right (by linarith)
        have hmax2 : max 0 (L * (s - t2)) = 0 := by
          have : L * (s - t2) < 0 := by nlinarith [mul_pos hLpos (sub_pos.mpr hs2)]
          exact max_eq_left this.le
        rw [hmax1, hmax2, add_zero]
      have hang_eq : vPwAng t1 t2 δ s = 0 := by
        unfold vPwAng
        have hmax : max t1 s = t1 := max_eq_left hs.le
        have hmin : min t2 t1 = t1 := min_eq_right ht1t2.le
        rw [hmax, hmin, sub_self, mul_zero]
      unfold vPwCurve
      rw [← hLdef, ← ht1def, ← ht2def, hrad_eq, hang_eq]
    let f : ℝ → ℂ := fun s => polarMap (rp - L * s, 0)
    have hrder : HasDerivAt (fun s : ℝ => rp - L * s) (-L) t := by
      have h := ((hasDerivAt_id t).const_mul L).const_sub rp
      convert h using 1
      · ext s; simp [mul_comm]
      · ring
    have hfder : HasDerivAt f (fderiv ℝ polarMap (rp - L * t, 0) (-L, 0)) t :=
      hasDerivAt_polarCurve hrder (hasDerivAt_const t (0 : ℝ))
    have hEq_ev : vPwCurve β rp rq δ m =ᶠ[nhds t] f := by
      filter_upwards [Iio_mem_nhds hlt1] with s hs
      exact hform s hs
    have hder := hfder.congr_of_eventuallyEq hEq_ev
    have hspeed : speed β (vPwCurve β rp rq δ m) t = L := by
      have hval : vPwCurve β rp rq δ m t = f t := hform t hlt1
      unfold speed
      rw [hder.deriv, hval]
      have hpos : rp - L * t ≠ 0 := by
        have : 0 < rp - L * t := by
          have := mul_lt_mul_of_pos_left hlt1 hLpos
          linarith
        exact ne_of_gt this
      rw [paperConeMetric_polar β hpos]
      have hsq : (-L) ^ 2 + β ^ 2 * (rp - L * t) ^ 2 * (0:ℝ) ^ 2 = L ^ 2 := by ring
      rw [hsq, Real.sqrt_sq hLpos.le]
    have hfc : ContDiff ℝ 1 f := by
      have hr : ContDiff ℝ 1 (fun s : ℝ => rp - L * s) :=
        contDiff_const.sub (contDiff_const.mul contDiff_id)
      have hθ : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)) := contDiff_const
      exact contDiff_polarMap.comp (hr.prodMk hθ)
    exact ⟨hfc.contDiffAt.congr_of_eventuallyEq hEq_ev, hspeed⟩
  · rcases lt_or_gt_of_ne ht2 with hlt2 | hgt2
    · -- middle branch
      let slope : ℝ := δ / (t2 - t1)
      have hform : ∀ s : ℝ, t1 < s → s < t2 →
          vPwCurve β rp rq δ m s = polarMap (m, slope * (s - t1)) := by
        intro s hs1 hs2
        have hrad_eq : vPwRad rp m L t2 s = m := by
          unfold vPwRad
          have hmax1 : max m (rp - L * s) = m := by
            apply max_eq_left
            have hLs : L * t1 < L * s := mul_lt_mul_of_pos_left hs1 hLpos
            linarith
          have hmax2 : max 0 (L * (s - t2)) = 0 := by
            apply max_eq_left
            have : L * (s - t2) < 0 := by nlinarith [mul_pos hLpos (sub_pos.mpr hs2)]
            linarith
          rw [hmax1, hmax2, add_zero]
        have hang_eq : vPwAng t1 t2 δ s = slope * (s - t1) := by
          unfold vPwAng slope
          have hmax : max t1 s = s := max_eq_right hs1.le
          have hmin : min t2 s = s := min_eq_right hs2.le
          rw [hmax, hmin]
        unfold vPwCurve
        rw [← hLdef, ← ht1def, ← ht2def, hrad_eq, hang_eq]
      let f : ℝ → ℂ := fun s => polarMap (m, slope * (s - t1))
      have hθder : HasDerivAt (fun s : ℝ => slope * (s - t1)) slope t := by
        have h := ((hasDerivAt_id t).sub_const t1).const_mul slope
        convert h using 1
        · ext s
          simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
        · ring
      have hfder : HasDerivAt f (fderiv ℝ polarMap (m, slope * (t - t1)) (0, slope)) t :=
        hasDerivAt_polarCurve (hasDerivAt_const t m) hθder
      have hEq_ev : vPwCurve β rp rq δ m =ᶠ[nhds t] f := by
        filter_upwards [Ioi_mem_nhds hgt1, Iio_mem_nhds hlt2] with s hs1 hs2
        exact hform s hs1 hs2
      have hder := hfder.congr_of_eventuallyEq hEq_ev
      have hspeed : speed β (vPwCurve β rp rq δ m) t = L := by
        have hval : vPwCurve β rp rq δ m t = f t := hform t hgt1 hlt2
        unfold speed
        rw [hder.deriv, hval]
        rw [paperConeMetric_polar β (ne_of_gt hm)]
        simp only [zero_pow two_ne_zero, mul_zero, add_zero]
        have hsq : β ^ 2 * m ^ 2 * slope ^ 2 = L ^ 2 := by
          unfold slope
          rw [hdiff_t]
          have hβmδ : β * m * |δ| ≠ 0 := by
            have : 0 < β * m * |δ| := mul_pos (mul_pos hβ hm) hδabs
            exact ne_of_gt this
          field_simp [ne_of_gt hLpos, hβmδ]
          rw [sq_abs]
        rw [hsq, zero_add, Real.sqrt_sq hLpos.le]
      have hfc : ContDiff ℝ 1 f := by
        have hr : ContDiff ℝ 1 (fun _ : ℝ => m) := contDiff_const
        have hθ : ContDiff ℝ 1 (fun s : ℝ => slope * (s - t1)) :=
          contDiff_const.mul (contDiff_id.sub contDiff_const)
        exact contDiff_polarMap.comp (hr.prodMk hθ)
      exact ⟨hfc.contDiffAt.congr_of_eventuallyEq hEq_ev, hspeed⟩
    · -- last branch
      have hform : ∀ s : ℝ, t2 < s →
          vPwCurve β rp rq δ m s = polarMap (m + L * (s - t2), δ) := by
        intro s hs
        have hs1 : t1 < s := lt_trans ht1t2 hs
        have hrad_eq : vPwRad rp m L t2 s = m + L * (s - t2) := by
          unfold vPwRad
          have hmax1 : max m (rp - L * s) = m := by
            apply max_eq_left
            have hLs : L * t1 < L * s := mul_lt_mul_of_pos_left hs1 hLpos
            linarith
          have hmax2 : max 0 (L * (s - t2)) = L * (s - t2) := by
            apply max_eq_right
            have : 0 < s - t2 := by linarith
            exact mul_nonneg hLpos.le this.le
          rw [hmax1, hmax2]
        have hang_eq : vPwAng t1 t2 δ s = δ := by
          unfold vPwAng
          have hmax : max t1 s = s := max_eq_right hs1.le
          have hmin : min t2 s = t2 := min_eq_left hs.le
          rw [hmax, hmin]
          field_simp [hne_t1t2]
        unfold vPwCurve
        rw [← hLdef, ← ht1def, ← ht2def, hrad_eq, hang_eq]
      let f : ℝ → ℂ := fun s => polarMap (m + L * (s - t2), δ)
      have hrder : HasDerivAt (fun s : ℝ => m + L * (s - t2)) L t := by
        have h := ((hasDerivAt_id t).sub_const t2).const_mul L |>.const_add m
        convert h using 1
        · ext s
          simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, id_eq]
        · ring
      have hfder : HasDerivAt f (fderiv ℝ polarMap (m + L * (t - t2), δ) (L, 0)) t :=
        hasDerivAt_polarCurve hrder (hasDerivAt_const t δ)
      have hEq_ev : vPwCurve β rp rq δ m =ᶠ[nhds t] f := by
        filter_upwards [Ioi_mem_nhds hgt2] with s hs
        exact hform s hs
      have hder := hfder.congr_of_eventuallyEq hEq_ev
      have hspeed : speed β (vPwCurve β rp rq δ m) t = L := by
        have hval : vPwCurve β rp rq δ m t = f t := hform t hgt2
        unfold speed
        rw [hder.deriv, hval]
        have hpos : m + L * (t - t2) ≠ 0 := by
          have : 0 < m + L * (t - t2) := by
            nlinarith [mul_pos hLpos (sub_pos.mpr hgt2)]
          exact ne_of_gt this
        rw [paperConeMetric_polar β hpos]
        have hsq : L ^ 2 + β ^ 2 * (m + L * (t - t2)) ^ 2 * (0:ℝ) ^ 2 = L ^ 2 := by ring
        rw [hsq, Real.sqrt_sq hLpos.le]
      have hfc : ContDiff ℝ 1 f := by
        have hr : ContDiff ℝ 1 (fun s : ℝ => m + L * (s - t2)) :=
          contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
        have hθ : ContDiff ℝ 1 (fun _ : ℝ => δ) := contDiff_const
        exact contDiff_polarMap.comp (hr.prodMk hθ)
      exact ⟨hfc.contDiffAt.congr_of_eventuallyEq hEq_ev, hspeed⟩


theorem intervalIntegrable_of_eq_const_finset {f : ℝ → ℝ} {S : Finset ℝ} {c : ℝ}
    (h : ∀ t ∈ Ioo 0 1, t ∉ S → f t = c) : IntervalIntegrable f volume 0 1 := by
  have hconst : IntervalIntegrable (fun _ : ℝ => c) volume 0 1 := intervalIntegrable_const
  refine hconst.congr_ae ?_
  have hzero : volume (({x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ c ≠ f x}) : Set ℝ) = 0 := by
    have hsub : {x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ c ≠ f x} ⊆ ((S : Set ℝ) ∪ {1}) := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · by_cases hx1 : x = 1
        · exact Or.inr hx1
        · exfalso
          have hxlt : x < 1 := lt_of_le_of_ne hx.1.2 hx1
          exact hx.2 (h x ⟨hx.1.1, hxlt⟩ hxS).symm
    refine measure_mono_null hsub ?_
    exact (S.finite_toSet.union (Set.finite_singleton 1)).measure_zero volume
  rw [show Set.uIoc (0 : ℝ) 1 = Set.Ioc 0 1 from Set.uIoc_of_le (by norm_num)]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  have hmem : ∀ᵐ x ∂volume, x ∉ ({x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ c ≠ f x} : Set ℝ) := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬ a ∉ ({x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ c ≠ f x} : Set ℝ)} =
        {x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ c ≠ f x} := by
      ext x; simp [and_assoc]
    rw [hset]
    exact hzero
  filter_upwards [hmem] with x hx hxI
  by_contra hne
  exact hx ⟨hxI, hne⟩


def ConeFactorPw (β : ℝ) (p q : ℂ) (γ : ℝ → ℂ) (S : Finset ℝ) (L : ℝ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧
  (∀ t ∈ Ioo 0 1, t ∉ S → ContDiffAt ℝ 1 γ t) ∧
  (∀ t ∈ Ioo 0 1, γ t ≠ 0) ∧
  γ 0 = p ∧ γ 1 = q ∧
  0 ≤ L ∧
  (∀ t ∈ Ioo 0 1, t ∉ S → speed β γ t = L)

theorem coneFactorPw_const {β : ℝ} {p : ℂ} (hp : p ≠ 0) :
    ConeFactorPw β p p (fun _ : ℝ => p) ∅ 0 := by
  refine ⟨continuousOn_const, ?_, ?_, rfl, rfl, le_rfl, ?_⟩
  · intro t ht htS
    exact contDiffAt_const
  · intro t ht
    exact hp
  · intro t ht htS
    unfold speed
    rw [deriv_const]
    simp [paperConeMetric]

theorem coneFactorPw_vPw {β rp rq δ m : ℝ} (hβ : 0 < β) (hrp : 0 < rp)
    (hrq : 0 < rq) (hm : 0 < m) (hmrp : m < rp) (hmrq : m < rq)
    (hge : π ≤ β * |δ|) :
    ConeFactorPw β (rp : ℂ) (polarMap (rq, δ)) (vPwCurve β rp rq δ m)
      ({vPwT1 β rp rq δ m, vPwT2 β rp rq δ m} : Finset ℝ) (vPwL β rp rq δ m) := by
  refine ⟨(continuous_vPwCurve β rp rq δ m).continuousOn, ?_, ?_,
    vPwCurve_zero hβ hrp hrq hm hmrp hge, vPwCurve_one hβ hrp hrq hm hmrq hge,
    (vPwL_pos hβ hrp hrq hm hge).le, ?_⟩
  · intro t ht htS
    have ht1 : t ≠ vPwT1 β rp rq δ m := by
      intro h; apply htS; simp [h]
    have ht2 : t ≠ vPwT2 β rp rq δ m := by
      intro h; apply htS; simp [h]
    exact (vPwCurve_speed_outside hβ hrp hrq hm hmrp hmrq hge ht ht1 ht2).1
  · intro t ht
    have hpos : 0 < vPwRad rp m (vPwL β rp rq δ m) (vPwT2 β rp rq δ m) t :=
      vPwRad_pos rp m (vPwL β rp rq δ m) (vPwT2 β rp rq δ m) t hm
    unfold vPwCurve
    exact polarMap_ne_zero hpos
  · intro t ht htS
    have ht1 : t ≠ vPwT1 β rp rq δ m := by
      intro h; apply htS; simp [h]
    have ht2 : t ≠ vPwT2 β rp rq δ m := by
      intro h; apply htS; simp [h]
    exact (vPwCurve_speed_outside hβ hrp hrq hm hmrp hmrq hge ht ht1 ht2).2

theorem coneFactorPw_chord {β rp rq δ : ℝ} (hβ : 0 < β) (hrp : 0 < rp) (hrq : 0 < rq)
    (hδpi : |δ| ≤ π) (hδlt : |β * δ| < π) :
    ConeFactorPw β (rp : ℂ) (polarMap (rq, δ)) (chordCurve β rp rq δ) ∅
      ‖polarMap (rq, β * δ) - (rp : ℂ)‖ := by
  have hadm := chordCurve_admissible (β := β) (rp := rp) (rq := rq) (δ := δ) hβ hrp hrq hδlt
  rcases hadm with ⟨hcont, hdiff, hne, h0, h1, hint⟩
  refine ⟨hcont, ?_, hne, h0, h1, norm_nonneg _, ?_⟩
  · intro t ht htS
    exact hdiff.contDiffAt (Ioo_mem_nhds ht.1 ht.2)
  · intro t ht htS
    exact chordCurve_speed (β := β) (δ := δ) hβ hrp hrq hδlt ht

theorem coneFactorPw_mul_left_unit {β : ℝ} {a : ℂ} (ha : ‖a‖ = 1)
    {p q : ℂ} {γ : ℝ → ℂ} {S : Finset ℝ} {L : ℝ}
    (h : ConeFactorPw β p q γ S L) :
    ConeFactorPw β (a * p) (a * q) (fun t => a * γ t) S L := by
  rcases h with ⟨hcont, hdiff, hne, h0, h1, hL, hspeed⟩
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ha; norm_num at ha
  refine ⟨?_, ?_, ?_, ?_, ?_, hL, ?_⟩
  · exact hcont.const_mul a
  · intro t ht htS
    exact contDiffAt_const.mul (hdiff t ht htS)
  · intro t ht
    exact mul_ne_zero ha0 (hne t ht)
  · simp [h0]
  · simp [h1]
  · intro t ht htS
    rw [speed_mul_unit β ha γ t]
    exact hspeed t ht htS


theorem speed_radial_from_zero {β : ℝ} {q : ℂ} (hq : q ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo 0 1) :
    speed β (fun s : ℝ => polarMap (‖q‖ * s, Complex.arg q)) t = ‖q‖ := by
  have hr : HasDerivAt (fun s : ℝ => ‖q‖ * s) ‖q‖ t := by
    simpa using (hasDerivAt_id t).const_mul ‖q‖
  have hθ : HasDerivAt (fun _ : ℝ => Complex.arg q) 0 t := hasDerivAt_const t _
  have hpos : 0 < ‖q‖ * t := by
    have := norm_pos_iff.mpr hq; have := ht.1; positivity
  rw [show (fun s : ℝ => polarMap (‖q‖ * s, Complex.arg q)) =
      fun s => polarMap ((fun s => ‖q‖ * s) s, (fun _ => Complex.arg q) s) from rfl]
  rw [speed_polarCurve hr hθ (ne_of_gt hpos)]
  have hsq : (‖q‖ : ℝ) ^ 2 + β ^ 2 * (‖q‖ * t) ^ 2 * (0 : ℝ) ^ 2 = ‖q‖ ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (norm_nonneg q)]

theorem speed_radial_to_zero {β : ℝ} {p : ℂ} (hp : p ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo 0 1) :
    speed β (fun s : ℝ => polarMap (‖p‖ * (1 - s), Complex.arg p)) t = ‖p‖ := by
  have hr : HasDerivAt (fun s : ℝ => ‖p‖ * (1 - s)) (-‖p‖) t := by
    have h : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have := h.const_mul ‖p‖
    convert this using 1
    ring
  have hθ : HasDerivAt (fun _ : ℝ => Complex.arg p) 0 t := hasDerivAt_const t _
  have hpos : 0 < ‖p‖ * (1 - t) := by
    have := norm_pos_iff.mpr hp; have := ht.2; positivity
  rw [show (fun s : ℝ => polarMap (‖p‖ * (1 - s), Complex.arg p)) =
      fun s => polarMap ((fun s => ‖p‖ * (1 - s)) s, (fun _ => Complex.arg p) s) from rfl]
  rw [speed_polarCurve hr hθ (ne_of_gt hpos)]
  have hsq : (-‖p‖ : ℝ) ^ 2 + β ^ 2 * (‖p‖ * (1 - t)) ^ 2 * (0 : ℝ) ^ 2 = ‖p‖ ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (norm_nonneg p)]

theorem coneFactorPw_radial_from_zero {β : ℝ} {q : ℂ} (hq : q ≠ 0) :
    ConeFactorPw β 0 q (fun s : ℝ => polarMap (‖q‖ * s, Complex.arg q)) ∅ ‖q‖ := by
  have hadm := admissible_radial_from_zero (β := β) (q := q) hq
  rcases hadm with ⟨hcont, hdiff, hne, h0, h1, hint⟩
  refine ⟨hcont, ?_, hne, h0, h1, norm_nonneg _, ?_⟩
  · intro t ht htS
    exact hdiff.contDiffAt (Ioo_mem_nhds ht.1 ht.2)
  · intro t ht htS
    exact speed_radial_from_zero hq ht

theorem coneFactorPw_radial_to_zero {β : ℝ} {p : ℂ} (hp : p ≠ 0) :
    ConeFactorPw β p 0 (fun s : ℝ => polarMap (‖p‖ * (1 - s), Complex.arg p)) ∅ ‖p‖ := by
  have hadm := admissible_radial_to_zero (β := β) (p := p) hp
  rcases hadm with ⟨hcont, hdiff, hne, h0, h1, hint⟩
  refine ⟨hcont, ?_, hne, h0, h1, norm_nonneg _, ?_⟩
  · intro t ht htS
    exact hdiff.contDiffAt (Ioo_mem_nhds ht.1 ht.2)
  · intro t ht htS
    exact speed_radial_to_zero hp ht


theorem coneFactorPw_vertex_loop {β : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ConeFactorPw β 0 0 (fun t : ℝ => ((ε * (1 - |2 * t - 1|) : ℝ) : ℂ))
      ({1 / 2} : Finset ℝ) (2 * ε) := by
  set γ : ℝ → ℂ := fun t : ℝ => ((ε * (1 - |2 * t - 1|) : ℝ) : ℂ) with hγdef
  have hreal_cont : Continuous (fun t : ℝ => ε * (1 - |2 * t - 1|)) := by
    apply Continuous.const_mul
    apply Continuous.sub continuous_const
    apply Continuous.abs
    fun_prop
  have hcont : ContinuousOn γ (Icc 0 1) :=
    (Complex.continuous_ofReal.comp hreal_cont).continuousOn
  have hpos_real : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε * (1 - |2 * t - 1|) := by
    intro t ht
    have habs : |2 * t - 1| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have : 0 < 1 - |2 * t - 1| := by linarith
    positivity
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ≠ 0 := by
    intro t ht
    have h := hpos_real t ht
    have hγt : γ t = ((ε * (1 - |2 * t - 1|) : ℝ) : ℂ) := rfl
    rw [hγt, Complex.ofReal_ne_zero]
    exact ne_of_gt h
  have h0 : γ 0 = 0 := by simp [γ]
  have h1 : γ 1 = 0 := by norm_num [γ]
  have hbranch_lt : ∀ t : ℝ, t < 1 / 2 →
      γ =ᶠ[nhds t] fun s : ℝ => ((2 * ε * s : ℝ) : ℂ) := by
    intro t ht
    filter_upwards [Iio_mem_nhds ht] with s hs
    have hs' : s < 1 / 2 := hs
    have h2s : 2 * s - 1 < 0 := by linarith
    have habs : |2 * s - 1| = -(2 * s - 1) := abs_of_neg h2s
    simp only [γ, habs]
    congr 1
    ring
  have hbranch_gt : ∀ t : ℝ, 1 / 2 < t →
      γ =ᶠ[nhds t] fun s : ℝ => ((2 * ε * (1 - s) : ℝ) : ℂ) := by
    intro t ht
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : 1 / 2 < s := hs
    have h2s : 0 < 2 * s - 1 := by linarith
    have habs : |2 * s - 1| = 2 * s - 1 := abs_of_pos h2s
    simp only [γ, habs]
    congr 1
    ring
  have hdiff_speed : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ ({1 / 2} : Finset ℝ) →
      ContDiffAt ℝ 1 γ t ∧ speed β γ t = 2 * ε := by
    intro t ht htS
    have htne : t ≠ 1 / 2 := by
      intro h; apply htS; simp [h]
    rcases lt_or_gt_of_ne htne with hlt | hgt
    · have hev := hbranch_lt t hlt
      have hlin : HasDerivAt (fun s : ℝ => ((2 * ε * s : ℝ) : ℂ)) ((2 * ε : ℝ) : ℂ) t := by
        have h : HasDerivAt (fun s : ℝ => 2 * ε * s) (2 * ε) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * ε)
        exact h.ofReal_comp
      have hder : HasDerivAt γ ((2 * ε : ℝ) : ℂ) t := hlin.congr_of_eventuallyEq hev
      have hlcd : ContDiff ℝ 1 (fun s : ℝ => ((2 * ε * s : ℝ) : ℂ)) := by
        have hreal : ContDiff ℝ 1 (fun s : ℝ => 2 * ε * s) :=
          contDiff_const.mul contDiff_id
        exact Complex.ofRealCLM.contDiff.comp hreal
      have hcd : ContDiffAt ℝ 1 γ t := hlcd.contDiffAt.congr_of_eventuallyEq hev
      refine ⟨hcd, ?_⟩
      unfold speed
      rw [hder.deriv]
      have hp := hpos_real t ht
      have hpne : ε * (1 - |2 * t - 1|) ≠ 0 := ne_of_gt hp
      have hγt : γ t = ((ε * (1 - |2 * t - 1|) : ℝ) : ℂ) := rfl
      rw [hγt, paperConeMetric_ofReal (β := β) hpne, Real.sqrt_sq (by positivity)]
    · have hev := hbranch_gt t hgt
      have hlin : HasDerivAt (fun s : ℝ => ((2 * ε * (1 - s) : ℝ) : ℂ)) (((-(2 * ε) : ℝ)) : ℂ) t := by
        have h : HasDerivAt (fun s : ℝ => 2 * ε * (1 - s)) (-(2 * ε)) t := by
          have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
          have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
            have hh := hid.const_sub (1 : ℝ)
            convert hh using 1
          have hh := hsub.const_mul (2 * ε)
          convert hh using 1
          ring
        exact h.ofReal_comp
      have hder : HasDerivAt γ (((-(2 * ε) : ℝ)) : ℂ) t := hlin.congr_of_eventuallyEq hev
      have hlcd : ContDiff ℝ 1 (fun s : ℝ => ((2 * ε * (1 - s) : ℝ) : ℂ)) := by
        have hreal : ContDiff ℝ 1 (fun s : ℝ => 2 * ε * (1 - s)) :=
          contDiff_const.mul (contDiff_const.sub contDiff_id)
        exact Complex.ofRealCLM.contDiff.comp hreal
      have hcd : ContDiffAt ℝ 1 γ t := hlcd.contDiffAt.congr_of_eventuallyEq hev
      refine ⟨hcd, ?_⟩
      unfold speed
      rw [hder.deriv]
      have hp := hpos_real t ht
      have hpne : ε * (1 - |2 * t - 1|) ≠ 0 := ne_of_gt hp
      have hγt : γ t = ((ε * (1 - |2 * t - 1|) : ℝ) : ℂ) := rfl
      rw [hγt, paperConeMetric_ofReal (β := β) hpne, neg_sq, Real.sqrt_sq (by positivity)]
  refine ⟨hcont, ?_, hne, h0, h1, by positivity, ?_⟩
  · intro t ht htS
    exact (hdiff_speed t ht htS).1
  · intro t ht htS
    exact (hdiff_speed t ht htS).2


theorem exists_coneFactorPw {β : ℝ} (hβ : 0 < β) (p q : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ : ℝ → ℂ) (S : Finset ℝ) (L : ℝ),
      ConeFactorPw β p q γ S L ∧ L ≤ coneDist β p q + ε := by
  rcases eq_or_ne p 0 with rfl | hp
  · rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨fun t : ℝ => ((ε / 2 * (1 - |2 * t - 1|) : ℝ) : ℂ), ({1 / 2} : Finset ℝ),
        2 * (ε / 2), ?_, ?_⟩
      · have h := coneFactorPw_vertex_loop (β := β) (ε := ε / 2) (by positivity)
        convert h using 1 <;> ring
      · rw [coneDist_self]
        linarith
    · refine ⟨fun s : ℝ => polarMap (‖q‖ * s, Complex.arg q), ∅, ‖q‖,
        coneFactorPw_radial_from_zero (β := β) hq, ?_⟩
      rw [coneDist_vertex_left]
      linarith
  · rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨fun s : ℝ => polarMap (‖p‖ * (1 - s), Complex.arg p), ∅, ‖p‖,
        coneFactorPw_radial_to_zero (β := β) hp, ?_⟩
      rw [coneDist_vertex]
      linarith
    · rcases eq_or_ne p q with hpq | hpq
      · subst hpq
        refine ⟨fun _ : ℝ => p, ∅, 0, coneFactorPw_const (β := β) hp, ?_⟩
        rw [coneDist_self]
        linarith
      · -- both nonzero
        set θp : ℝ := Complex.arg p with hθp
        set rot : ℂ := rotAngle θp with hrot
        set a : ℂ := Complex.exp ((θp : ℂ) * Complex.I) with ha_def
        set q1 : ℂ := rot * q with hq1
        set rp : ℝ := ‖p‖ with hrpdef
        set rq : ℝ := ‖q1‖ with hrqdef
        set δ : ℝ := Complex.arg q1 with hδdef
        have hrp : 0 < rp := by rw [hrpdef]; exact norm_pos_iff.mpr hp
        have hrot_ne : rot ≠ 0 := rotAngle_ne_zero θp
        have hq1_ne : q1 ≠ 0 := mul_ne_zero hrot_ne hq
        have hrq : 0 < rq := by rw [hrqdef]; exact norm_pos_iff.mpr hq1_ne
        have hδpi : |δ| ≤ π := by rw [hδdef]; exact Complex.abs_arg_le_pi q1
        have hq1_pol : polarMap (rq, δ) = q1 := by
          rw [hrqdef, hδdef]
          exact polarMap_norm_arg q1
        have hp1 : rot * p = (rp : ℂ) := by
          rw [hrpdef, hrot, hθp]
          exact rotAngle_mul_eq_norm θp hp rfl
        have ha_norm : ‖a‖ = 1 := by
          rw [ha_def]
          exact Complex.norm_exp_ofReal_mul_I θp
        have harot : a * rot = 1 := by
          rw [ha_def, hrot, hθp]
          exact rotAngle_mul_inv θp
        have ha_rp : a * (rp : ℂ) = p := by
          rw [← hp1]
          calc a * (rot * p) = (a * rot) * p := by ring
            _ = p := by rw [harot, one_mul]
        have ha_q1 : a * polarMap (rq, δ) = q := by
          rw [hq1_pol, hq1]
          calc a * (rot * q) = (a * rot) * q := by ring
            _ = q := by rw [harot, one_mul]
        have hq1' : polarMap (rq, δ) = rot * q := hq1_pol.trans hq1
        have hcd_rot : coneDist β (rp : ℂ) (polarMap (rq, δ)) = coneDist β p q := by
          have hcd := coneDist_mul_left β hrot_ne p q
          rw [norm_rotAngle, one_mul, hp1] at hcd
          rwa [← hq1'] at hcd
        rcases lt_or_ge (β * |δ|) π with hlt | hge
        · have hlt_abs : |β * δ| < π := by
            rw [abs_mul, abs_of_pos hβ]
            exact hlt
          have hf := coneFactorPw_chord (β := β) (rp := rp) (rq := rq) (δ := δ)
            hβ hrp hrq hδpi hlt_abs
          have hlen := length_chordCurve_eq (β := β) (rp := rp) (rq := rq) (δ := δ)
            hβ hrp hrq hδpi hlt_abs
          refine ⟨fun t => a * chordCurve β rp rq δ t, ∅,
            ‖polarMap (rq, β * δ) - (rp : ℂ)‖,
            ?_, ?_⟩
          · simpa [ha_rp, ha_q1] using coneFactorPw_mul_left_unit ha_norm hf
          rw [← hcd_rot]
          -- need show norm ≤ coneDist rotated + ε
          have hcdval : coneDist β (rp : ℂ) (polarMap (rq, δ)) =
              ‖polarMap (rq, β * δ) - (rp : ℂ)‖ := by
            have hdev := coneDist_polarMap_eq_developing (β := β) (r := rp) (s := rq)
              (θ := 0) (φ := δ) hrp hrq (by simpa using hδpi)
              (by
                have : β * |δ| < π := hlt
                rw [zero_sub, abs_neg]
                exact this.le)
            have hp0 : polarMap (rp, (0 : ℝ)) = (rp : ℂ) := by simp [polarMap]
            rw [← hp0, hdev, show β * (0 : ℝ) = 0 by ring, hp0]
            exact norm_sub_rev _ _
          rw [hcdval]
          linarith
        · have hδabs : 0 < |δ| := by
            have hpi := Real.pi_pos
            have hD : 0 < β * |δ| := lt_of_lt_of_le hpi hge
            nlinarith
          have hden_pos : 0 < β * |δ| + 1 := by linarith
          let m : ℝ := min (rp / 2) (min (rq / 2) (ε / (β * |δ| + 1)))
          have hmpos : 0 < m := by
            apply lt_min (by positivity)
            apply lt_min (by positivity)
            positivity
          have hmrp : m < rp := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hmrq : m < rq := by
            have h1 : m ≤ min (rq / 2) (ε / (β * |δ| + 1)) := min_le_right _ _
            have h2 : m ≤ rq / 2 := h1.trans (min_le_left _ _)
            linarith
          have hmε : m * (β * |δ| - 2) ≤ ε := by
            have hmle : m ≤ ε / (β * |δ| + 1) := by
              have h1 : m ≤ min (rq / 2) (ε / (β * |δ| + 1)) := min_le_right _ _
              exact h1.trans (min_le_right _ _)
            have h1 : m * (β * |δ| + 1) ≤ ε := by
              have := mul_le_mul_of_nonneg_right hmle hden_pos.le
              rwa [div_mul_cancel₀ ε (ne_of_gt hden_pos)] at this
            have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
            have hle : β * |δ| - 2 ≤ β * |δ| + 1 := by linarith
            have := mul_le_mul_of_nonneg_left hle hmpos.le
            linarith
          have hf := coneFactorPw_vPw (β := β) (rp := rp) (rq := rq) (δ := δ) (m := m)
            hβ hrp hrq hmpos hmrp hmrq hge
          have hcd_add := coneDist_eq_add_of_pi_le (β := β) (rp := rp) (rq := rq) (δ := δ)
            hrp hrq hδpi hge
          refine ⟨fun t => a * vPwCurve β rp rq δ m t,
            ({vPwT1 β rp rq δ m, vPwT2 β rp rq δ m} : Finset ℝ), vPwL β rp rq δ m,
            ?_, ?_⟩
          · simpa [ha_rp, ha_q1] using coneFactorPw_mul_left_unit ha_norm hf
          rw [← hcd_rot]
          rw [hcd_add]
          unfold vPwL
          linarith


theorem hasDerivAt_of_coord {P : ℝ → RealConeModel κ ι} {t : ℝ} {v : RealConeModel κ ι}
    (hcoord : ∀ k : RealConeIndex κ ι, HasDerivAt (fun s => P s k) (v k) t) :
    HasDerivAt P v t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : RealConeIndex κ ι => ℝ)
  have h1 : HasDerivAt (fun s => WithLp.ofLp (P s)) (fun k => v k) t :=
    hasDerivAt_pi.mpr hcoord
  have h2 := (e.symm.hasFDerivAt).comp_hasDerivAt t h1
  convert h2 using 1
  · funext s
    apply PiLp.ext
    intro k
    simp [e, PiLp.continuousLinearEquiv_symm_apply, PiLp.continuousLinearEquiv_apply]
  · apply PiLp.ext
    intro k
    simp [e, PiLp.continuousLinearEquiv_symm_apply, PiLp.continuousLinearEquiv_apply]

theorem hasDerivAt_ofCones {γ : κ → ℝ → ℂ} {σ : ι → ℝ → ℝ}
    {v : κ → ℂ} {u : ι → ℝ} {t : ℝ}
    (hγ : ∀ a, HasDerivAt (γ a) (v a) t) (hσ : ∀ i, HasDerivAt (σ i) (u i) t) :
    HasDerivAt (fun s => RealConeModel.ofCones (fun a => γ a s) (fun i => σ i s))
      (RealConeModel.ofCones v u) t := by
  apply hasDerivAt_of_coord
  intro k
  rcases k with ⟨r, a⟩ | i
  · fin_cases r
    · change HasDerivAt (fun s => RealConeModel.ofCones (fun a => γ a s) (fun i => σ i s) (Sum.inl ((0 : Fin 2), a)))
        (RealConeModel.ofCones v u (Sum.inl ((0 : Fin 2), a))) t
      have hre : HasDerivAt (fun s => (γ a s).re) (v a).re t := by
        have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hγ a)
        convert h using 1
        · ext s; simp [Function.comp_def]
        · simp
      have hcoord_fun : (fun s => RealConeModel.ofCones (fun a => γ a s) (fun i => σ i s) (Sum.inl (0, a))) =
          fun s => (γ a s).re := by
        funext s; simp [RealConeModel.ofCones]
      have hcoord_val : RealConeModel.ofCones v u (Sum.inl (0, a)) = (v a).re := by
        simp [RealConeModel.ofCones]
      rw [hcoord_fun, hcoord_val]
      exact hre
    · change HasDerivAt (fun s => RealConeModel.ofCones (fun a => γ a s) (fun i => σ i s) (Sum.inl ((1 : Fin 2), a)))
        (RealConeModel.ofCones v u (Sum.inl ((1 : Fin 2), a))) t
      have him : HasDerivAt (fun s => (γ a s).im) (v a).im t := by
        have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγ a)
        convert h using 1
        · ext s; simp [Function.comp_def]
        · simp
      have hcoord_fun : (fun s => RealConeModel.ofCones (fun a => γ a s) (fun i => σ i s) (Sum.inl (1, a))) =
          fun s => (γ a s).im := by
        funext s; simp [RealConeModel.ofCones]
      have hcoord_val : RealConeModel.ofCones v u (Sum.inl (1, a)) = (v a).im := by
        simp [RealConeModel.ofCones]
      rw [hcoord_fun, hcoord_val]
      exact him
  · have hcoord_fun : (fun s => RealConeModel.ofCones (fun a => γ a s) (fun i => σ i s) (Sum.inr i)) =
        fun s => σ i s := by
      funext s; simp [RealConeModel.ofCones]
    have hcoord_val : RealConeModel.ofCones v u (Sum.inr i) = u i := by
      simp [RealConeModel.ofCones]
    rw [hcoord_fun, hcoord_val]
    exact hσ i

theorem contDiffAt_ofCones {γ : κ → ℝ → ℂ} {σ : ι → ℝ → ℝ} {t : ℝ}
    (hγ : ∀ a, ContDiffAt ℝ 1 (γ a) t) (hσ : ∀ i, ContDiffAt ℝ 1 (σ i) t) :
    ContDiffAt ℝ 1 (fun s => RealConeModel.ofCones (fun a => γ a s) (fun i => σ i s)) t := by
  apply contDiffAt_piLp'
  intro k
  rcases k with ⟨r, a⟩ | i
  · fin_cases r
    · have hre : ContDiffAt ℝ 1 (fun s => (γ a s).re) t :=
        Complex.reCLM.contDiff.contDiffAt.comp t (hγ a)
      convert hre using 1
      funext s
      simp [RealConeModel.ofCones]
    · have him : ContDiffAt ℝ 1 (fun s => (γ a s).im) t :=
        Complex.imCLM.contDiff.contDiffAt.comp t (hγ a)
      convert him using 1
      funext s
      simp [RealConeModel.ofCones]
  · convert hσ i using 1
    funext s
    simp [RealConeModel.ofCones]


theorem prodSpeed_ofCones_eq {β : κ → ConeAngle} {γ : κ → ℝ → ℂ} {σ : ι → ℝ → ℝ}
    {v : κ → ℂ} {u : ι → ℝ} {t : ℝ}
    (hγ : ∀ a, HasDerivAt (γ a) (v a) t) (hσ : ∀ i, HasDerivAt (σ i) (u i) t) :
    prodSpeed β (fun s => RealConeModel.ofCones (fun a => γ a s) (fun i => σ i s)) t =
      Real.sqrt ((∑ a, paperConeMetric (β a).beta (γ a t) (v a)) + ∑ i, (u i) ^ 2) := by
  have hP := hasDerivAt_ofCones (γ := γ) (σ := σ) (v := v) (u := u) hγ hσ
  unfold prodSpeed
  rw [hP.deriv]
  simp [productConeMetric, RealConeModel.cone_ofCones, RealConeModel.eucl_ofCones]

theorem sqrt_sum_sq_add_le {α : Type} [Fintype α] {a b : α → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    Real.sqrt (∑ j, (a j + b j) ^ 2) ≤
      Real.sqrt (∑ j, (a j) ^ 2) + Real.sqrt (∑ j, (b j) ^ 2) := by
  set A := Real.sqrt (∑ j, (a j) ^ 2) with hA
  set B := Real.sqrt (∑ j, (b j) ^ 2) with hB
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∑ j, (a j) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hB2 : B ^ 2 = ∑ j, (b j) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset α) a b
  have hCS2 : ∑ j, a j * b j ≤ A * B := by
    rw [hA, hB]
    exact hCS
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have hsum : ∑ j, (a j + b j) ^ 2 =
        (∑ j, (a j) ^ 2) + 2 * ∑ j, a j * b j + ∑ j, (b j) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsum, ← hA2, ← hB2]
    nlinarith


theorem continuousOn_ofCones {s : Set ℝ} {γ : κ → ℝ → ℂ} {σ : ι → ℝ → ℝ}
    (hγ : ∀ a, ContinuousOn (γ a) s) (hσ : ∀ i, ContinuousOn (σ i) s) :
    ContinuousOn (fun t => RealConeModel.ofCones (fun a => γ a t) (fun i => σ i t)) s := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : RealConeIndex κ ι => ℝ)
  have hcoord : ContinuousOn (fun t => e (RealConeModel.ofCones (fun a => γ a t) (fun i => σ i t))) s := by
    apply continuousOn_pi.mpr
    intro k
    rcases k with ⟨r, a⟩ | i
    · fin_cases r
      · change ContinuousOn (fun t => e (RealConeModel.ofCones (fun a => γ a t) (fun i => σ i t)) (Sum.inl ((0 : Fin 2), a))) s
        have h : ContinuousOn (fun t => (γ a t).re) s :=
          Complex.reCLM.continuous.comp_continuousOn (hγ a)
        have heq : (fun t => e (RealConeModel.ofCones (fun a => γ a t) (fun i => σ i t)) (Sum.inl ((0 : Fin 2), a))) =
            fun t => (γ a t).re := by
          funext t
          simp [e, RealConeModel.ofCones, PiLp.continuousLinearEquiv_apply]
        rw [heq]; exact h
      · change ContinuousOn (fun t => e (RealConeModel.ofCones (fun a => γ a t) (fun i => σ i t)) (Sum.inl ((1 : Fin 2), a))) s
        have h : ContinuousOn (fun t => (γ a t).im) s :=
          Complex.imCLM.continuous.comp_continuousOn (hγ a)
        have heq : (fun t => e (RealConeModel.ofCones (fun a => γ a t) (fun i => σ i t)) (Sum.inl ((1 : Fin 2), a))) =
            fun t => (γ a t).im := by
          funext t
          simp [e, RealConeModel.ofCones, PiLp.continuousLinearEquiv_apply]
        rw [heq]; exact h
    · have heq : (fun t => e (RealConeModel.ofCones (fun a => γ a t) (fun i => σ i t)) (Sum.inr i)) =
          fun t => σ i t := by
        funext t
        simp [e, RealConeModel.ofCones, PiLp.continuousLinearEquiv_apply]
      rw [heq]; exact hσ i
  have hcomp := e.symm.continuous.comp_continuousOn hcoord
  have hfun : (fun t => RealConeModel.ofCones (fun a => γ a t) (fun i => σ i t)) =
      fun t => e.symm (e (RealConeModel.ofCones (fun a => γ a t) (fun i => σ i t))) := by
    funext t
    apply PiLp.ext
    intro k
    simp [e, PiLp.continuousLinearEquiv_symm_apply, PiLp.continuousLinearEquiv_apply]
  rw [hfun]
  exact hcomp

theorem hasDerivAt_euclLine (a b t : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b t := by
  have h := ((hasDerivAt_id t).mul_const b).const_add a
  convert h using 1
  · ext s; simp [mul_comm]
  · ring

theorem intervalIntegral_eq_const_of_finset {f : ℝ → ℝ} {S : Finset ℝ} {c : ℝ}
    (h : ∀ t ∈ Ioo 0 1, t ∉ S → f t = c) : ∫ t in (0 : ℝ)..1, f t = c := by
  have hzero : volume (({x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ f x ≠ c}) : Set ℝ) = 0 := by
    have hsub : {x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ f x ≠ c} ⊆ ((S : Set ℝ) ∪ {1}) := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · by_cases hx1 : x = 1
        · exact Or.inr hx1
        · exfalso
          have hxlt : x < 1 := lt_of_le_of_ne hx.1.2 hx1
          exact hx.2 (h x ⟨hx.1.1, hxlt⟩ hxS)
    refine measure_mono_null hsub ?_
    exact (S.finite_toSet.union (Set.finite_singleton 1)).measure_zero volume
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → f x = c := by
    rw [show Set.uIoc (0 : ℝ) 1 = Set.Ioc 0 1 from Set.uIoc_of_le (by norm_num)]
    have hmem : ∀ᵐ x ∂volume, x ∉ ({x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ f x ≠ c} : Set ℝ) := by
      rw [ae_iff]
      have hset : {a : ℝ | ¬ a ∉ ({x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ f x ≠ c} : Set ℝ)} =
          {x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ f x ≠ c} := by
        ext x; simp [and_assoc]
      rw [hset]
      exact hzero
    filter_upwards [hmem] with x hx hxI
    by_contra hne
    exact hx ⟨hxI, hne⟩
  rw [intervalIntegral.integral_congr_ae (g := fun _ : ℝ => c) hae]
  simp


theorem exists_admissibleProdPw_length_le_add {β : κ → ConeAngle}
    (p q : RealConeModel κ ι) {η : ℝ} (hη : 0 < η) :
    ∃ P : ℝ → RealConeModel κ ι, AdmissibleProdPw β p q P ∧
      prodLength β P 0 1 ≤
        dist (ConeProduct.mk (β := β) p) (ConeProduct.mk (β := β) q) + η := by
  classical
  let K : ℝ := Real.sqrt (Fintype.card κ : ℝ) + 1
  have hKpos : 0 < K := by positivity
  let δ : ℝ := η / K
  have hδpos : 0 < δ := div_pos hη hKpos
  have hChoose : ∀ a : κ, ∃ (γ : ℝ → ℂ) (S : Finset ℝ) (L : ℝ),
      ConeFactorPw (β a).beta (p.cone a) (q.cone a) γ S L ∧
        L ≤ coneDist (β a).beta (p.cone a) (q.cone a) + δ :=
    fun a => exists_coneFactorPw (β := (β a).beta) (β a).pos (p.cone a) (q.cone a) hδpos
  choose γ S L hPL using hChoose
  have hFac : ∀ a, ConeFactorPw (β a).beta (p.cone a) (q.cone a) (γ a) (S a) (L a) :=
    fun a => (hPL a).1
  have hLbound : ∀ a, L a ≤ coneDist (β a).beta (p.cone a) (q.cone a) + δ :=
    fun a => (hPL a).2
  have hL_nonneg : ∀ a, 0 ≤ L a := fun a => (hFac a).2.2.2.2.2.1
  let σ : ι → ℝ → ℝ := fun i t => p.eucl i + t * (q.eucl i - p.eucl i)
  let Δ : ι → ℝ := fun i => q.eucl i - p.eucl i
  have hσderiv : ∀ i t, HasDerivAt (σ i) (Δ i) t := by
    intro i t
    simpa [σ, Δ] using hasDerivAt_euclLine (p.eucl i) (Δ i) t
  let P : ℝ → RealConeModel κ ι := fun t =>
    RealConeModel.ofCones (fun a => γ a t) (fun i => σ i t)
  let Sall : Finset ℝ := Finset.univ.biUnion (fun a : κ => S a)
  have hnotS : ∀ a t, t ∉ Sall → t ∉ S a := by
    intro a t htSall htSa
    exact htSall (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, htSa⟩)
  have hcontP : ContinuousOn P (Icc 0 1) := by
    apply continuousOn_ofCones
    · intro a
      exact (hFac a).1
    · intro i
      have hcont_aff : Continuous (σ i) := by
        unfold σ
        fun_prop
      exact hcont_aff.continuousOn
  have hγderiv_at : ∀ a t, t ∈ Ioo 0 1 → t ∉ Sall →
      HasDerivAt (γ a) (deriv (γ a) t) t := by
    intro a t ht htS
    have hSa := hnotS a t htS
    have hcd := (hFac a).2.1 t ht hSa
    exact (hcd.differentiableAt (by norm_num)).hasDerivAt
  have hcontDiffP : ∀ t ∈ Ioo 0 1, t ∉ Sall → ContDiffAt ℝ 1 P t := by
    intro t ht htS
    apply contDiffAt_ofCones
    · intro a
      exact (hFac a).2.1 t ht (hnotS a t htS)
    · intro i
      have hσcd : ContDiff ℝ 1 (σ i) := by
        unfold σ
        exact contDiff_const.add (contDiff_id.mul contDiff_const)
      exact hσcd.contDiffAt
  have hneP : ∀ a, ∀ t ∈ Ioo 0 1, (P t).cone a ≠ 0 := by
    intro a t ht
    have h := (hFac a).2.2.1 t ht
    simpa [P, RealConeModel.cone_ofCones] using h
  have hP0 : P 0 = p := by
    apply RealConeModel.ext_cone_eucl
    · intro a
      have h := (hFac a).2.2.2.1
      simpa [P, RealConeModel.cone_ofCones] using h
    · intro i
      simp [P, σ, RealConeModel.eucl_ofCones]
  have hP1 : P 1 = q := by
    apply RealConeModel.ext_cone_eucl
    · intro a
      have h := (hFac a).2.2.2.2.1
      simpa [P, RealConeModel.cone_ofCones] using h
    · intro i
      simp [P, σ, RealConeModel.eucl_ofCones]
  have hcone_int : ∀ a, IntervalIntegrable (fun t => speed (β a).beta (coneComp P a) t)
      volume 0 1 := by
    intro a
    have hcone_fun : coneComp P a = γ a := by
      funext t
      simp [coneComp, P, RealConeModel.cone_ofCones]
    have hspeed_eqfun : (fun t => speed (β a).beta (coneComp P a) t) =
        fun t => speed (β a).beta (γ a) t := by
      funext t
      rw [hcone_fun]
    rw [hspeed_eqfun]
    exact intervalIntegrable_of_eq_const_finset (f := fun t => speed (β a).beta (γ a) t)
      (S := S a) (c := L a) (fun t ht htS => (hFac a).2.2.2.2.2.2 t ht htS)
  have heucl_int : ∀ i, IntervalIntegrable (fun t => deriv (euclComp P i) t) volume 0 1 := by
    intro i
    have hfun2 : euclComp P i = σ i := by
      funext s
      simp [euclComp, P, RealConeModel.eucl_ofCones]
    have hpoint : ∀ t, deriv (euclComp P i) t = Δ i := by
      intro t
      rw [hfun2]
      exact (hσderiv i t).deriv
    have hconst : IntervalIntegrable (fun _ : ℝ => Δ i) volume 0 1 := intervalIntegrable_const
    refine hconst.congr_uIoo ?_
    intro t ht
    exact (hpoint t).symm
  let V : ℝ := Real.sqrt ((∑ a, (L a) ^ 2) + ∑ i, (Δ i) ^ 2)
  have hprod_eq : ∀ t ∈ Ioo 0 1, t ∉ Sall → prodSpeed β P t = V := by
    intro t ht htS
    have hγder : ∀ a, HasDerivAt (γ a) (deriv (γ a) t) t := fun a => hγderiv_at a t ht htS
    have hσder : ∀ i, HasDerivAt (σ i) (Δ i) t := fun i => hσderiv i t
    have hspeed_formula := prodSpeed_ofCones_eq (β := β) (γ := γ) (σ := σ)
      (v := fun a => deriv (γ a) t) (u := Δ) (t := t) hγder hσder
    have hpaper : ∀ a, paperConeMetric (β a).beta (γ a t) (deriv (γ a) t) = (L a) ^ 2 := by
      intro a
      have hSa := hnotS a t htS
      have hs := (hFac a).2.2.2.2.2.2 t ht hSa
      unfold speed at hs
      rw [← Real.sq_sqrt (paperConeMetric_nonneg (β a).beta (γ a t) (deriv (γ a) t)), hs]
    have hfun : P = fun s => RealConeModel.ofCones (fun a => γ a s) (fun i => σ i s) := rfl
    rw [hfun, hspeed_formula]
    unfold V
    congr 1
    rw [Finset.sum_congr rfl (fun a ha => hpaper a)]
  have hprod_int : IntervalIntegrable (fun t => prodSpeed β P t) volume 0 1 :=
    intervalIntegrable_of_eq_const_finset (f := fun t => prodSpeed β P t)
      (S := Sall) (c := V) (fun t ht htS => hprod_eq t ht htS)
  have hAdm : AdmissibleProdPw β p q P :=
    ⟨hcontP, Sall, hcontDiffP, hneP, hP0, hP1, hcone_int, heucl_int, hprod_int⟩
  have hprodLength : prodLength β P 0 1 = V := by
    unfold prodLength
    exact intervalIntegral_eq_const_of_finset (f := fun t => prodSpeed β P t)
      (S := Sall) (c := V) (fun t ht htS => hprod_eq t ht htS)
  refine ⟨P, hAdm, ?_⟩
  rw [hprodLength]
  -- final bound V ≤ dist + η
  let Avec : κ ⊕ ι → ℝ := fun j =>
    match j with
    | Sum.inl a => coneDist (β a).beta (p.cone a) (q.cone a)
    | Sum.inr i => |Δ i|
  let Bvec : κ ⊕ ι → ℝ := fun j =>
    match j with
    | Sum.inl _ => δ
    | Sum.inr _ => 0
  have hA_nonneg : ∀ j, 0 ≤ Avec j := by
    intro j
    cases j with
    | inl a => exact coneDist_nonneg _ _ _
    | inr i => exact abs_nonneg _
  have hB_nonneg : ∀ j, 0 ≤ Bvec j := by
    intro j
    cases j with
    | inl a => exact hδpos.le
    | inr i => exact le_rfl
  have hV_sq_le : (∑ a, (L a) ^ 2) + ∑ i, (Δ i) ^ 2 ≤
      ∑ j : κ ⊕ ι, (Avec j + Bvec j) ^ 2 := by
    have hleft : (∑ a, (L a) ^ 2) + ∑ i, (Δ i) ^ 2 =
        (∑ a, (L a) ^ 2) + ∑ i, |Δ i| ^ 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [sq_abs]
    have hright : (∑ j : κ ⊕ ι, (Avec j + Bvec j) ^ 2) =
        (∑ a, (coneDist (β a).beta (p.cone a) (q.cone a) + δ) ^ 2) +
          ∑ i, (|Δ i| ^ 2) := by
      rw [Fintype.sum_sum_type]
      simp [Avec, Bvec]
    rw [hleft, hright]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro a ha
      have hdnonneg : 0 ≤ coneDist (β a).beta (p.cone a) (q.cone a) :=
        coneDist_nonneg _ _ _
      have hL0 := hL_nonneg a
      have hb := hLbound a
      nlinarith [sq_nonneg (L a), sq_nonneg (coneDist (β a).beta (p.cone a) (q.cone a) + δ)]
    · exact le_rfl
  have hV_le_sqrt : V ≤ Real.sqrt (∑ j : κ ⊕ ι, (Avec j + Bvec j) ^ 2) := by
    unfold V
    exact Real.sqrt_le_sqrt hV_sq_le
  have htri := sqrt_sum_sq_add_le (α := κ ⊕ ι) (a := Avec) (b := Bvec) hA_nonneg hB_nonneg
  have hsumA : (∑ j : κ ⊕ ι, Avec j ^ 2) =
      (∑ a, coneDist (β a).beta (p.cone a) (q.cone a) ^ 2) +
        ∑ i, (p.eucl i - q.eucl i) ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp [Avec, Δ, sq_abs]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hsumB : (∑ j : κ ⊕ ι, Bvec j ^ 2) = (Fintype.card κ : ℝ) * δ ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp [Bvec, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsqrtB : Real.sqrt (∑ j : κ ⊕ ι, Bvec j ^ 2) =
      Real.sqrt (Fintype.card κ : ℝ) * δ := by
    rw [hsumB, Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card κ : ℝ)),
      Real.sqrt_sq hδpos.le]
  have hdist_eq := ConeProduct.dist_mk (β := β) p q
  have hBD : Real.sqrt (Fintype.card κ : ℝ) * δ ≤ η := by
    have hSnonneg : 0 ≤ Real.sqrt (Fintype.card κ : ℝ) := Real.sqrt_nonneg _
    rw [show δ = η / K from rfl, ← mul_div_assoc]
    rw [div_le_iff₀ hKpos]
    have hKval : K = Real.sqrt (Fintype.card κ : ℝ) + 1 := rfl
    rw [hKval]
    nlinarith [mul_nonneg hη.le hSnonneg]
  calc V ≤ Real.sqrt (∑ j : κ ⊕ ι, (Avec j + Bvec j) ^ 2) := hV_le_sqrt
    _ ≤ Real.sqrt (∑ j : κ ⊕ ι, Avec j ^ 2) +
          Real.sqrt (∑ j : κ ⊕ ι, Bvec j ^ 2) := htri
    _ = Real.sqrt ((∑ a, coneDist (β a).beta (p.cone a) (q.cone a) ^ 2) +
          ∑ i, (p.eucl i - q.eucl i) ^ 2) +
          Real.sqrt (Fintype.card κ : ℝ) * δ := by
        rw [hsumA, hsqrtB]
    _ = dist (ConeProduct.mk (β := β) p) (ConeProduct.mk (β := β) q) +
          Real.sqrt (Fintype.card κ : ℝ) * δ := by rw [hdist_eq]
    _ ≤ dist (ConeProduct.mk (β := β) p) (ConeProduct.mk (β := β) q) + η := by linarith


theorem coneProduct_dist_eq_sInf_prodLength {β : κ → ConeAngle}
    (p q : RealConeModel κ ι) :
    dist (ConeProduct.mk (β := β) p) (ConeProduct.mk (β := β) q) =
      sInf (AdmissibleProdLengthsPw β p q) := by
  have hlower : ∀ L ∈ AdmissibleProdLengthsPw β p q,
      dist (ConeProduct.mk (β := β) p) (ConeProduct.mk (β := β) q) ≤ L := by
    rintro L ⟨P, hP, rfl⟩
    exact admissibleProdPw_lower_bound hP
  have hne : (AdmissibleProdLengthsPw β p q).Nonempty := by
    obtain ⟨P, hP, -⟩ := exists_admissibleProdPw_length_le_add (β := β) p q
      (by norm_num : (0 : ℝ) < 1)
    exact ⟨prodLength β P 0 1, ⟨P, hP, rfl⟩⟩
  have hbdd : BddBelow (AdmissibleProdLengthsPw β p q) :=
    ⟨dist (ConeProduct.mk (β := β) p) (ConeProduct.mk (β := β) q), hlower⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf hne hlower
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨P, hP, hLe⟩ := exists_admissibleProdPw_length_le_add (β := β) p q hε
    have h1 : sInf (AdmissibleProdLengthsPw β p q) ≤ prodLength β P 0 1 :=
      csInf_le hbdd ⟨P, hP, rfl⟩
    linarith

/-- Explicitly named single-cone C¹ length-distance theorem: `Admissible` demands
`ContDiffOn ℝ 1 γ (Ioo 0 1)`. -/
theorem coneDist_eq_sInf_curveLength_c1 {β : ℝ} (hβ : 0 < β) (p q : ℂ) :
    coneDist β p q = sInf (AdmissibleLengths β p q) :=
  coneDist_eq_sInf_curveLength hβ p q

/-- Explicitly named product piecewise-C¹ length-distance theorem:
`AdmissibleProdPw` demands `ContDiffAt ℝ 1 P t` off a finite set of parameters. -/
theorem coneProduct_dist_eq_sInf_prodLength_pwC1 {β : κ → ConeAngle}
    (p q : RealConeModel κ ι) :
    dist (ConeProduct.mk (β := β) p) (ConeProduct.mk (β := β) q) =
      sInf (AdmissibleProdLengthsPw β p q) :=
  coneProduct_dist_eq_sInf_prodLength p q

end ProductSection2

end ConicalKahler.LengthDistance
