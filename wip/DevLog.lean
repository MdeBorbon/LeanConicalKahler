module

public import ConicalKahler.Schauder.Flatten
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev

open ConicalKahler
open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

/-- Real-analytic version of `develop` on the slit plane, using the complex logarithm. -/
def developLog (t : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (t * Complex.log w + ((1 - t) * (Complex.log w).re : ℂ))

/-- The real-linear auxiliary map `z ↦ t z + (1 - t) Re z` on `ℂ`. -/
def devLin (t : ℝ) : ℂ →L[ℝ] ℂ :=
  t • (1 : ℂ →L[ℝ] ℂ) +
    Complex.ofRealCLM.comp ((1 - t) • Complex.reCLM)

/-- The derivative of `develop t` at `w ∈ slitPlane`. -/
def devDeriv (t : ℝ) (w : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ (developLog t w)).comp
    ((devLin t).comp (ContinuousLinearMap.mul ℝ ℂ w⁻¹))

lemma develop_eq_developLog (t : ℝ) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    develop t w = developLog t w := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hw)
  have hlog : Complex.log w = (Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im]
  rw [developLog, hlog, develop]
  have hre : (↑(Real.log ‖w‖) + (Complex.arg w : ℂ) * Complex.I : ℂ).re = Real.log ‖w‖ := by
    simp
  rw [hre]
  have hexp : t * ((Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I) +
      ((1 - t) * (Real.log ‖w‖ : ℂ)) =
      (Real.log ‖w‖ : ℂ) + ((t * Complex.arg w : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_add]
  have hreal : Complex.exp (Real.log ‖w‖ : ℂ) = (‖w‖ : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hwpos]
  rw [hreal]

lemma smul_one_eq_mul (a : ℂ) :
    a • (1 : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.mul ℝ ℂ a := by
  ext z
  simp [ContinuousLinearMap.mul_apply']

lemma hasFDerivAt_developLog (t : ℝ) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasFDerivAt (developLog t) (devDeriv t w) w := by
  -- derivative of the logarithm (as a real map)
  have hL : HasFDerivAt Complex.log (ContinuousLinearMap.mul ℝ ℂ w⁻¹) w := by
    have h0 := (Complex.hasStrictFDerivAt_log_real hw).hasFDerivAt
    simpa [smul_one_eq_mul] using h0
  -- derivative of the linear combination inside the exponential
  let A : ℂ →L[ℝ] ℂ := devLin t
  have hE : HasFDerivAt (fun z => t * Complex.log z + ((1 - t) * (Complex.log z).re : ℂ))
      (A.comp (ContinuousLinearMap.mul ℝ ℂ w⁻¹)) w := by
    have h1 : HasFDerivAt (fun z : ℂ => t * Complex.log z)
        (t • ContinuousLinearMap.mul ℝ ℂ w⁻¹) w :=
      hL.const_smul t
    have h2 : HasFDerivAt (fun z : ℂ => ((1 - t) * (Complex.log z).re : ℂ))
        (Complex.ofRealCLM.comp ((1 - t) • (Complex.reCLM.comp
          (ContinuousLinearMap.mul ℝ ℂ w⁻¹)))) w := by
      have hre : HasFDerivAt (fun z : ℂ => (Complex.log z).re)
          (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ w⁻¹)) w :=
        Complex.reCLM.hasFDerivAt.comp w hL
      have hmul : HasFDerivAt (fun z : ℂ => (1 - t) * (Complex.log z).re)
          ((1 - t) • (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ w⁻¹))) w :=
        hre.const_smul (1 - t)
      have hof : HasFDerivAt (fun r : ℝ => (r : ℂ)) Complex.ofRealCLM
          ((1 - t) * (Complex.log w).re) := Complex.ofRealCLM.hasFDerivAt
      have hcomp := hof.comp w hmul
      simpa [Function.comp_def] using hcomp
    have hsum := h1.add h2
    convert hsum using 1
    · ext z
      simp [A, devLin]
  -- compose with the exponential
  have hexp : HasFDerivAt Complex.exp
      (Complex.exp (t * Complex.log w + ((1 - t) * (Complex.log w).re : ℂ)) •
        (1 : ℂ →L[ℝ] ℂ))
      (t * Complex.log w + ((1 - t) * (Complex.log w).re : ℂ)) :=
    (Complex.hasStrictFDerivAt_exp_real _).hasFDerivAt
  have hcomp := hexp.comp w hE
  have hfun : (fun z : ℂ =>
      Complex.exp (t * Complex.log z + ((1 - t) * (Complex.log z).re : ℂ))) = developLog t := by
    funext z
    simp only [developLog]
  have hcomp1 : HasFDerivAt (developLog t)
      ((Complex.exp (t * Complex.log w + ((1 - t) * (Complex.log w).re : ℂ)) •
        (1 : ℂ →L[ℝ] ℂ)).comp (A.comp (ContinuousLinearMap.mul ℝ ℂ w⁻¹))) w := by
    convert hcomp using 1
    simpa [Function.comp_def] using hfun.symm
  convert hcomp1 using 1
  ext z
  unfold devDeriv
  rw [← congrFun hfun w]
  simp [smul_one_eq_mul, A, devLin]

lemma contDiffAt_developLog (t : ℝ) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (developLog t) w := by
  have hlog : ContDiffAt ℝ ∞ Complex.log w :=
    (Complex.contDiffAt_log (n := ∞) hw).restrict_scalars ℝ
  have hlogre : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log z).re) w :=
    Complex.reCLM.contDiff.contDiffAt.comp w hlog
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => t * Complex.log z) w :=
    contDiffAt_const.mul hlog
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => ((1 - t) * (Complex.log z).re : ℂ)) w := by
    have h2' : ContDiffAt ℝ ∞
        (Complex.ofRealCLM ∘ fun z : ℂ => (1 - t) * (Complex.log z).re) w :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_const.mul hlogre)
    convert h2' using 1
    ext z
    simp [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul]
  have h3 : ContDiffAt ℝ ∞ (fun z : ℂ =>
      t * Complex.log z + ((1 - t) * (Complex.log z).re : ℂ)) w := h1.add h2
  exact Complex.contDiff_exp.contDiffAt.comp w h3

lemma contDiffAt_develop (t : ℝ) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (develop t) w := by
  have hopen : IsOpen Complex.slitPlane := Complex.isOpen_slitPlane
  have heq : (fun z => develop t z) =ᶠ[𝓝 w] fun z => developLog t z := by
    filter_upwards [hopen.mem_nhds hw] with z hz
    exact develop_eq_developLog t hz
  exact (contDiffAt_developLog t hw).congr_of_eventuallyEq heq

lemma hasFDerivAt_develop (t : ℝ) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasFDerivAt (develop t) (devDeriv t w) w := by
  have hopen : IsOpen Complex.slitPlane := Complex.isOpen_slitPlane
  have heq : (fun z => develop t z) =ᶠ[𝓝 w] fun z => developLog t z := by
    filter_upwards [hopen.mem_nhds hw] with z hz
    exact develop_eq_developLog t hz
  exact (hasFDerivAt_developLog t hw).congr_of_eventuallyEq heq

lemma develop_eq_of_develop_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {w v : ℂ}
    (hw : w ∈ Complex.slitPlane) (hv : v ∈ Complex.slitPlane)
    (h : develop t w = develop t v) : w = v := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hv0 : v ≠ 0 := Complex.slitPlane_ne_zero hv
  have hargw := arg_mem_Ioo_of_slitPlane hw
  have hargv := arg_mem_Ioo_of_slitPlane hv
  have htw : |t * Complex.arg w| < Real.pi := by
    rw [abs_mul, abs_of_pos ht0]
    have h1 : |Complex.arg w| < Real.pi := abs_lt.mpr ⟨hargw.1, hargw.2⟩
    nlinarith [Real.pi_pos]
  have htv : |t * Complex.arg v| < Real.pi := by
    rw [abs_mul, abs_of_pos ht0]
    have h1 : |Complex.arg v| < Real.pi := abs_lt.mpr ⟨hargv.1, hargv.2⟩
    nlinarith [Real.pi_pos]
  have hargeq : t * Complex.arg w = t * Complex.arg v := by
    calc t * Complex.arg w = Complex.arg (develop t w) :=
          (develop_arg_eq ht0 hw0 htw).symm
      _ = Complex.arg (develop t v) := by rw [h]
      _ = t * Complex.arg v := develop_arg_eq ht0 hv0 htv
  have harg : Complex.arg w = Complex.arg v := (mul_left_cancel₀ ht0.ne' hargeq)
  have hnorm : ‖w‖ = ‖v‖ := by
    have h1 := develop_norm t w
    have h2 := develop_norm t v
    rw [h] at h1
    exact h1.symm.trans h2
  calc w = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℝ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
    _ = (‖v‖ : ℂ) * Complex.exp ((Complex.arg v : ℝ) * Complex.I) := by rw [hnorm, harg]
    _ = v := Complex.norm_mul_exp_arg_mul_I v

lemma injective_develop {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Set.InjOn (develop t) Complex.slitPlane :=
  fun _ hw _ hv h => develop_eq_of_develop_eq ht0 ht1 hw hv h

/-- Explicit inverse of `devLin t` for `t ≠ 0`: `x + i y ↦ x + i (y / t)`. -/
def devLinInv (t : ℝ) : ℂ →L[ℝ] ℂ :=
  (1 : ℂ →L[ℝ] ℂ) + (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
    (Complex.ofRealCLM.comp ((t⁻¹ - 1) • Complex.imCLM))

/-- Explicit inverse of `devDeriv t w`: `v ↦ w * devLinInv t (v / develop t w)`. -/
def devDerivInv (t : ℝ) (w : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ w).comp
    ((devLinInv t).comp (ContinuousLinearMap.mul ℝ ℂ (developLog t w)⁻¹))

lemma devLin_apply (t : ℝ) (u : ℂ) :
    devLin t u = (u.re : ℂ) + ((t * u.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [devLin, ContinuousLinearMap.mul_apply'] <;> ring

lemma devLinInv_apply (t : ℝ) (u : ℂ) :
    devLinInv t u = (u.re : ℂ) + ((u.im / t : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [devLinInv, ContinuousLinearMap.mul_apply']
  · simp only [devLinInv, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', ContinuousLinearMap.smul_apply,
      smul_eq_mul, Complex.ofRealCLM_apply, Complex.imCLM_apply, Complex.add_im,
      Complex.one_im, zero_add, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring

lemma devLin_comp_devLinInv {t : ℝ} (ht : t ≠ 0) :
    (devLin t).comp (devLinInv t) = (1 : ℂ →L[ℝ] ℂ) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Complex.ext <;> simp [devLin_apply, devLinInv_apply] <;> field_simp [ht]

lemma devLinInv_comp_devLin {t : ℝ} (ht : t ≠ 0) :
    (devLinInv t).comp (devLin t) = (1 : ℂ →L[ℝ] ℂ) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Complex.ext <;> simp [devLin_apply, devLinInv_apply] <;> field_simp [ht]

lemma mul_clm_comp (a b : ℂ) :
    (ContinuousLinearMap.mul ℝ ℂ a).comp (ContinuousLinearMap.mul ℝ ℂ b) =
      ContinuousLinearMap.mul ℝ ℂ (a * b) := by
  apply ContinuousLinearMap.ext
  intro z
  simp [ContinuousLinearMap.mul_apply', mul_assoc]

lemma mul_clm_one : ContinuousLinearMap.mul ℝ ℂ (1 : ℂ) = (1 : ℂ →L[ℝ] ℂ) := by
  apply ContinuousLinearMap.ext
  intro z
  simp [ContinuousLinearMap.mul_apply']

lemma devLinInv_apply_comp {t : ℝ} (ht : t ≠ 0) (u : ℂ) :
    devLinInv t (devLin t u) = u := by
  have h := congrArg (fun f : ℂ →L[ℝ] ℂ => f u) (devLinInv_comp_devLin ht)
  simpa using h

lemma devDerivInv_comp_devDeriv {t : ℝ} (ht : t ≠ 0) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    (devDerivInv t w).comp (devDeriv t w) = (1 : ℂ →L[ℝ] ℂ) := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hc : developLog t w ≠ 0 := by
    rw [← develop_eq_developLog t hw]
    simp only [develop]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))
      (Complex.exp_ne_zero _)
  have hc_inv : (developLog t w)⁻¹ * developLog t w = 1 := by field_simp [hc]
  have hw_inv : w * w⁻¹ = 1 := by field_simp [hw0]
  apply ContinuousLinearMap.ext
  intro z
  calc
    devDerivInv t w (devDeriv t w z)
        = w * devLinInv t ((developLog t w)⁻¹ *
            (developLog t w * devLin t (w⁻¹ * z))) := by
          simp [devDerivInv, devDeriv, ContinuousLinearMap.comp_apply]
    _ = w * devLinInv t (devLin t (w⁻¹ * z)) := by
          rw [← mul_assoc, hc_inv, one_mul]
    _ = w * (w⁻¹ * z) := by rw [devLinInv_apply_comp ht]
    _ = z := by rw [← mul_assoc, hw_inv, one_mul]

lemma det_clm_comp (f g : ℂ →L[ℝ] ℂ) :
    (f.comp g).det = f.det * g.det := by
  change LinearMap.det (((f.comp g : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) =
    LinearMap.det ((f : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) *
      LinearMap.det ((g : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
  have h : (((f.comp g : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) =
      ((f : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).comp ((g : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := rfl
  rw [h, LinearMap.det_comp]

lemma det_mulCLM (a : ℂ) :
    (ContinuousLinearMap.mul ℝ ℂ a).det = Complex.normSq a := by
  change LinearMap.det (((ContinuousLinearMap.mul ℝ ℂ a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) = _
  have hlm : (((ContinuousLinearMap.mul ℝ ℂ a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) =
      Algebra.lmul ℝ ℂ a := by
    ext z
    rfl
  rw [hlm, ← LinearMap.det_toMatrix Complex.basisOneI]
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (Algebra.lmul ℝ ℂ a) =
      Algebra.leftMulMatrix Complex.basisOneI a := rfl
  rw [hmat, Algebra.leftMulMatrix_complex, Matrix.det_fin_two]
  simp [Complex.normSq_apply]

lemma det_devLin (t : ℝ) : (devLin t).det = t := by
  change LinearMap.det (((devLin t : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) = t
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((devLin t : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) = !![(1 : ℝ), 0; 0, t] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, devLin_apply,
        Complex.coe_basisOneI_repr]
  rw [hmat, Matrix.det_fin_two]
  simp

lemma det_devDeriv (t : ℝ) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    (devDeriv t w).det = t := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hc : developLog t w ≠ 0 := by
    rw [← develop_eq_developLog t hw]
    simp only [develop]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))
      (Complex.exp_ne_zero _)
  rw [devDeriv, det_clm_comp, det_clm_comp, det_mulCLM, det_devLin, det_mulCLM]
  have hnorm : Complex.normSq (developLog t w) = Complex.normSq w := by
    rw [← develop_eq_developLog t hw, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    rw [develop_norm]
  rw [hnorm, Complex.normSq_inv]
  have hwSq : Complex.normSq w ≠ 0 := Complex.normSq_eq_zero.not.mpr hw0
  field_simp [hwSq]

section FlattenSmooth

variable {β : κ → ConeAngle} {b : κ}

lemma contDiffAt_flatten_cone (a : {a : κ // a ≠ b}) {y : RealConeModel κ ι}
    (hy : y.cone b ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun z : RealConeModel κ ι => (flatten β b z).cone a) y := by
  have hfun : (fun z : RealConeModel κ ι => (flatten β b z).cone a) =
      fun z => z.cone a.1 := by
    funext z
    exact flatten_cone (β := β) (b := b) z a
  rw [hfun]
  exact (coneProj (ι := ι) a.1).contDiff.contDiffAt

lemma contDiffAt_flatten_eucl_inl (i : ι) {y : RealConeModel κ ι}
    (hy : y.cone b ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun z : RealConeModel κ ι => (flatten β b z).eucl (Sum.inl i)) y := by
  have hfun : (fun z : RealConeModel κ ι => (flatten β b z).eucl (Sum.inl i)) =
      fun z => z.eucl i := by
    funext z
    exact flatten_eucl_inl (β := β) (b := b) z i
  rw [hfun]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i : RealConeIndex κ ι)).contDiff.contDiffAt

lemma contDiffAt_flatten_eucl_inr_zero {y : RealConeModel κ ι}
    (hy : y.cone b ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun z : RealConeModel κ ι =>
      (flatten β b z).eucl (Sum.inr (0 : Fin 2))) y := by
  have hfun : (fun z : RealConeModel κ ι => (flatten β b z).eucl (Sum.inr (0 : Fin 2))) =
      fun z => (develop (β b).beta (z.cone b)).re := by
    funext z
    exact flatten_eucl_inr_zero (β := β) (b := b) z
  rw [hfun]
  exact Complex.reCLM.contDiff.contDiffAt.comp y
    ((contDiffAt_develop (β b).beta hy).comp y (coneProj (ι := ι) b).contDiff.contDiffAt)

lemma contDiffAt_flatten_eucl_inr_one {y : RealConeModel κ ι}
    (hy : y.cone b ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun z : RealConeModel κ ι =>
      (flatten β b z).eucl (Sum.inr (1 : Fin 2))) y := by
  have hfun : (fun z : RealConeModel κ ι => (flatten β b z).eucl (Sum.inr (1 : Fin 2))) =
      fun z => (develop (β b).beta (z.cone b)).im := by
    funext z
    exact flatten_eucl_inr_one (β := β) (b := b) z
  rw [hfun]
  exact Complex.imCLM.contDiff.contDiffAt.comp y
    ((contDiffAt_develop (β b).beta hy).comp y (coneProj (ι := ι) b).contDiff.contDiffAt)

lemma contDiffAt_flatten {y : RealConeModel κ ι} (hy : y.cone b ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (flatten β b) y := by
  rw [contDiffAt_piLp (p := 2)]
  intro q
  rcases q with ⟨i, a⟩ | j
  · fin_cases i
    · change ContDiffAt ℝ ∞ (fun z : RealConeModel κ ι =>
        ((flatten β b z).cone a).re) y
      exact Complex.reCLM.contDiff.contDiffAt.comp y
        (contDiffAt_flatten_cone (β := β) (b := b) a hy)
    · change ContDiffAt ℝ ∞ (fun z : RealConeModel κ ι =>
        ((flatten β b z).cone a).im) y
      exact Complex.imCLM.contDiff.contDiffAt.comp y
        (contDiffAt_flatten_cone (β := β) (b := b) a hy)
  · rcases j with i | k
    · exact contDiffAt_flatten_eucl_inl (β := β) (b := b) i hy
    · fin_cases k
      · exact contDiffAt_flatten_eucl_inr_zero (β := β) (b := b) hy
      · exact contDiffAt_flatten_eucl_inr_one (β := β) (b := b) hy

end FlattenSmooth

lemma develop_inv_develop {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) : develop t⁻¹ (develop t w) = w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hargw := arg_mem_Ioo_of_slitPlane hw
  have harg_lt : |Complex.arg w| < Real.pi := abs_lt.mpr ⟨hargw.1, hargw.2⟩
  have htw : |t * Complex.arg w| < Real.pi := by
    rw [abs_mul, abs_of_pos ht0]; nlinarith [Real.pi_pos]
  have hargd : Complex.arg (develop t w) = t * Complex.arg w :=
    develop_arg_eq ht0 hw0 htw
  have hd0 : develop t w ≠ 0 := by
    intro h
    have hn := develop_norm t w
    rw [h, norm_zero] at hn
    exact hw0 (norm_eq_zero.mp hn.symm)
  have hinv : |t⁻¹ * Complex.arg (develop t w)| < Real.pi := by
    rw [hargd, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]; exact harg_lt
  have harg2 : Complex.arg (develop t⁻¹ (develop t w)) =
      t⁻¹ * Complex.arg (develop t w) :=
    develop_arg_eq (inv_pos.mpr ht0) hd0 hinv
  have hnorm2 : ‖develop t⁻¹ (develop t w)‖ = ‖w‖ := by
    rw [develop_norm, develop_norm]
  apply Complex.ext_norm_arg hnorm2
  rw [harg2, hargd, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]

lemma flatten_injOn_slit (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1) :
    Set.InjOn (flatten β b) {y : RealConeModel κ ι | y.cone b ∈ Complex.slitPlane} := by
  intro y hy p hp h
  have hbpos : 0 < (β b).beta := (β b).pos
  refine RealConeModel.ext_cone_eucl (fun a => ?_) (fun i => ?_)
  · by_cases hab : a = b
    · rw [hab]
      have h0 := congrArg (fun z : RealConeModel {c : κ // c ≠ b} (ι ⊕ Fin 2) =>
        z.eucl (Sum.inr (0 : Fin 2))) h
      have h1 := congrArg (fun z : RealConeModel {c : κ // c ≠ b} (ι ⊕ Fin 2) =>
        z.eucl (Sum.inr (1 : Fin 2))) h
      rw [flatten_eucl_inr_zero, flatten_eucl_inr_zero] at h0
      rw [flatten_eucl_inr_one, flatten_eucl_inr_one] at h1
      have hdev : develop (β b).beta (y.cone b) = develop (β b).beta (p.cone b) := by
        apply Complex.ext <;> assumption
      exact develop_eq_of_develop_eq hbpos hb hy hp hdev
    · have hcone := congrArg (fun z : RealConeModel {c : κ // c ≠ b} (ι ⊕ Fin 2) =>
        z.cone ⟨a, hab⟩) h
      simpa [flatten_cone] using hcone
  · have he := congrArg (fun z : RealConeModel {c : κ // c ≠ b} (ι ⊕ Fin 2) =>
      z.eucl (Sum.inl i)) h
    simpa [flatten_eucl_inl] using he

/-- The inverse of `flatten` on the image, written explicitly on the target model. -/
def unflatten (β : κ → ConeAngle) (b : κ)
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) : RealConeModel κ ι :=
  ofCones (fun a => if h : a = b then
      develop ((β b).beta)⁻¹ ⟨z.eucl (Sum.inr (0 : Fin 2)),
        z.eucl (Sum.inr (1 : Fin 2))⟩
    else z.cone ⟨a, h⟩)
    (fun i => z.eucl (Sum.inl i))

lemma ofCones_plane_eq (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    (⟨z.eucl (Sum.inr (0 : Fin 2)), z.eucl (Sum.inr (1 : Fin 2))⟩ : ℂ) =
      ⟨z.eucl (Sum.inr (0 : Fin 2)), z.eucl (Sum.inr (1 : Fin 2))⟩ := rfl

lemma unflatten_flatten (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    {y : RealConeModel κ ι} (hy : y.cone b ∈ Complex.slitPlane) :
    unflatten β b (flatten β b y) = y := by
  have hbpos : 0 < (β b).beta := (β b).pos
  have hplane : (⟨(flatten β b y).eucl (Sum.inr (0 : Fin 2)),
      (flatten β b y).eucl (Sum.inr (1 : Fin 2))⟩ : ℂ) = develop (β b).beta (y.cone b) := by
    apply Complex.ext <;> simp [flatten_eucl_inr_zero, flatten_eucl_inr_one]
  refine RealConeModel.ext_cone_eucl (fun a => ?_) (fun i => ?_)
  · dsimp [unflatten]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceDIte, RealConeModel.cone_ofCones]
      rw [hplane]
      exact develop_inv_develop hbpos hb hy
    · simp [hab, flatten_cone]
  · simp [unflatten, flatten_eucl_inl]

section FlattenDerivative

variable {β : κ → ConeAngle} {b : κ}

/-- Explicit derivative of `flatten β b` at `y`. -/
noncomputable def flattenDeriv (β : κ → ConeAngle) (b : κ) (y : RealConeModel κ ι) :
    RealConeModel κ ι →L[ℝ] RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) :=
  LinearMap.toContinuousLinearMap
  { toFun := fun z =>
      ofCones (fun a : {a : κ // a ≠ b} => z.cone a.1)
        (Sum.elim (fun i : ι => z.eucl i)
          ![ (devDeriv (β b).beta (y.cone b) (z.cone b)).re,
             (devDeriv (β b).beta (y.cone b) (z.cone b)).im ])
    map_add' := by
      intro z w
      refine RealConeModel.ext_cone_eucl (fun a => ?_) (fun j => ?_)
      · simp [RealConeModel.cone_add]
      · rcases j with i | k
        · simp [RealConeModel.eucl_add]
        · fin_cases k <;> simp [RealConeModel.eucl_add]
    map_smul' := by
      intro r z
      refine RealConeModel.ext_cone_eucl (fun a => ?_) (fun j => ?_)
      · simp [RealConeModel.cone_smul]
      · rcases j with i | k
        · simp [RealConeModel.eucl_smul]
        · fin_cases k
          · change (ofCones (fun a : {a : κ // a ≠ b} => (r • z).cone a.1)
                (Sum.elim (fun i : ι => (r • z).eucl i)
                  ![((devDeriv (β b).beta (y.cone b)) ((r • z).cone b)).re,
                    ((devDeriv (β b).beta (y.cone b)) ((r • z).cone b)).im])).eucl
                (Sum.inr (0 : Fin 2)) =
              r * (ofCones (fun a : {a : κ // a ≠ b} => z.cone a.1)
                (Sum.elim (fun i : ι => z.eucl i)
                  ![((devDeriv (β b).beta (y.cone b)) (z.cone b)).re,
                    ((devDeriv (β b).beta (y.cone b)) (z.cone b)).im])).eucl
                (Sum.inr (0 : Fin 2))
            simp only [RealConeModel.eucl_ofCones, Matrix.cons_val_zero, RealConeModel.cone_smul]
            rw [← Complex.real_smul, map_smul]
            simp [Complex.real_smul]
          · change (ofCones (fun a : {a : κ // a ≠ b} => (r • z).cone a.1)
                (Sum.elim (fun i : ι => (r • z).eucl i)
                  ![((devDeriv (β b).beta (y.cone b)) ((r • z).cone b)).re,
                    ((devDeriv (β b).beta (y.cone b)) ((r • z).cone b)).im])).eucl
                (Sum.inr (1 : Fin 2)) =
              r * (ofCones (fun a : {a : κ // a ≠ b} => z.cone a.1)
                (Sum.elim (fun i : ι => z.eucl i)
                  ![((devDeriv (β b).beta (y.cone b)) (z.cone b)).re,
                    ((devDeriv (β b).beta (y.cone b)) (z.cone b)).im])).eucl
                (Sum.inr (1 : Fin 2))
            simp only [RealConeModel.eucl_ofCones, Matrix.cons_val_one, Matrix.cons_val_zero,
              RealConeModel.cone_smul]
            rw [← Complex.real_smul, map_smul]
            simp [Complex.real_smul] }

lemma flattenDeriv_cone (β : κ → ConeAngle) (b : κ) (y : RealConeModel κ ι)
    (z : RealConeModel κ ι) (a : {a : κ // a ≠ b}) :
    (flattenDeriv β b y z).cone a = z.cone a.1 := rfl

lemma flattenDeriv_eucl_inl (z : RealConeModel κ ι) (i : ι) :
    (flattenDeriv β b y z).eucl (Sum.inl i) = z.eucl i := rfl

lemma flattenDeriv_eucl_inr_zero (z : RealConeModel κ ι) :
    (flattenDeriv β b y z).eucl (Sum.inr (0 : Fin 2)) =
      (devDeriv (β b).beta (y.cone b) (z.cone b)).re := rfl

lemma flattenDeriv_eucl_inr_one (z : RealConeModel κ ι) :
    (flattenDeriv β b y z).eucl (Sum.inr (1 : Fin 2)) =
      (devDeriv (β b).beta (y.cone b) (z.cone b)).im := rfl

lemma hasFDerivAt_cone_component_linear (a : κ) :
    HasFDerivAt (fun z : RealConeModel κ ι => z.cone a) (coneProj (ι := ι) a) y :=
  (coneProj (ι := ι) a).hasFDerivAt

lemma hasFDerivAt_flatten_eucl_inr_zero {y : RealConeModel κ ι}
    (hy : y.cone b ∈ Complex.slitPlane) :
    HasFDerivAt (fun z : RealConeModel κ ι => (flatten β b z).eucl (Sum.inr (0 : Fin 2)))
      (Complex.reCLM.comp ((devDeriv (β b).beta (y.cone b)).comp (coneProj (ι := ι) b))) y := by
  have hfun : (fun z : RealConeModel κ ι => (flatten β b z).eucl (Sum.inr (0 : Fin 2))) =
      fun z => (develop (β b).beta (z.cone b)).re := by
    funext z
    exact flatten_eucl_inr_zero (β := β) (b := b) z
  rw [hfun]
  have hdev : HasFDerivAt (fun z : RealConeModel κ ι => develop (β b).beta (z.cone b))
      ((devDeriv (β b).beta (y.cone b)).comp (coneProj (ι := ι) b)) y := by
    have h := (hasFDerivAt_develop (β b).beta hy).comp y (coneProj (ι := ι) b).hasFDerivAt
    simpa [Function.comp_def] using h
  exact Complex.reCLM.hasFDerivAt.comp y hdev

lemma hasFDerivAt_flatten_eucl_inr_one {y : RealConeModel κ ι}
    (hy : y.cone b ∈ Complex.slitPlane) :
    HasFDerivAt (fun z : RealConeModel κ ι => (flatten β b z).eucl (Sum.inr (1 : Fin 2)))
      (Complex.imCLM.comp ((devDeriv (β b).beta (y.cone b)).comp (coneProj (ι := ι) b))) y := by
  have hfun : (fun z : RealConeModel κ ι => (flatten β b z).eucl (Sum.inr (1 : Fin 2))) =
      fun z => (develop (β b).beta (z.cone b)).im := by
    funext z
    exact flatten_eucl_inr_one (β := β) (b := b) z
  rw [hfun]
  have hdev : HasFDerivAt (fun z : RealConeModel κ ι => develop (β b).beta (z.cone b))
      ((devDeriv (β b).beta (y.cone b)).comp (coneProj (ι := ι) b)) y := by
    have h := (hasFDerivAt_develop (β b).beta hy).comp y (coneProj (ι := ι) b).hasFDerivAt
    simpa [Function.comp_def] using h
  exact Complex.imCLM.hasFDerivAt.comp y hdev

lemma hasFDerivAt_flatten {y : RealConeModel κ ι} (hy : y.cone b ∈ Complex.slitPlane) :
    HasFDerivAt (flatten β b) (flattenDeriv β b y) y := by
  apply hasFDerivWithinAt_univ.mp
  refine (hasFDerivWithinAt_piLp (p := 2) (E := fun _ : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) => ℝ)
    (f := flatten β b) (f' := flattenDeriv β b y) (t := Set.univ) (y := y)).2 ?_
  intro q
  rcases q with ⟨i, a⟩ | j
  · fin_cases i
    · change HasFDerivWithinAt (fun z : RealConeModel κ ι =>
          (flatten β b z).ofLp (Sum.inl ((0 : Fin 2), a)))
        (PiLp.proj 2 (fun _ : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) => ℝ)
          (Sum.inl ((0 : Fin 2), a)) ∘L flattenDeriv β b y) Set.univ y
      have hfun : (fun z : RealConeModel κ ι => (flatten β b z).ofLp (Sum.inl ((0 : Fin 2), a))) =
          fun z => (z.cone a.1).re := by
        funext z
        rfl
      have hlin : HasFDerivAt (fun z : RealConeModel κ ι => (z.cone a.1).re)
          (Complex.reCLM.comp (coneProj (ι := ι) a.1)) y :=
        Complex.reCLM.hasFDerivAt.comp y (coneProj (ι := ι) a.1).hasFDerivAt
      have hproj : PiLp.proj 2 (fun _ : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) => ℝ)
          (Sum.inl ((0 : Fin 2), a)) ∘L flattenDeriv β b y =
          Complex.reCLM.comp (coneProj (ι := ι) a.1) := by
        apply ContinuousLinearMap.ext
        intro z
        rfl
      rw [hfun, hproj]
      exact hlin.hasFDerivWithinAt
    · change HasFDerivWithinAt (fun z : RealConeModel κ ι =>
          (flatten β b z).ofLp (Sum.inl ((1 : Fin 2), a)))
        (PiLp.proj 2 (fun _ : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) => ℝ)
          (Sum.inl ((1 : Fin 2), a)) ∘L flattenDeriv β b y) Set.univ y
      have hfun : (fun z : RealConeModel κ ι => (flatten β b z).ofLp (Sum.inl ((1 : Fin 2), a))) =
          fun z => (z.cone a.1).im := by
        funext z
        rfl
      have hlin : HasFDerivAt (fun z : RealConeModel κ ι => (z.cone a.1).im)
          (Complex.imCLM.comp (coneProj (ι := ι) a.1)) y :=
        Complex.imCLM.hasFDerivAt.comp y (coneProj (ι := ι) a.1).hasFDerivAt
      have hproj : PiLp.proj 2 (fun _ : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) => ℝ)
          (Sum.inl ((1 : Fin 2), a)) ∘L flattenDeriv β b y =
          Complex.imCLM.comp (coneProj (ι := ι) a.1) := by
        apply ContinuousLinearMap.ext
        intro z
        rfl
      rw [hfun, hproj]
      exact hlin.hasFDerivWithinAt
  · rcases j with i | k
    · have hfun : (fun z : RealConeModel κ ι => (flatten β b z).ofLp (Sum.inr (Sum.inl i))) =
          fun z => z.eucl i := by
        funext z
        rfl
      have hlin : HasFDerivAt (fun z : RealConeModel κ ι => z.eucl i)
          (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i : RealConeIndex κ ι)) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i : RealConeIndex κ ι)).hasFDerivAt
      have hproj : PiLp.proj 2 (fun _ : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) => ℝ)
          (Sum.inr (Sum.inl i)) ∘L flattenDeriv β b y =
          (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i : RealConeIndex κ ι)) := by
        apply ContinuousLinearMap.ext
        intro z
        rfl
      rw [hfun, hproj]
      exact hlin.hasFDerivWithinAt
    · fin_cases k
      · change HasFDerivWithinAt (fun z : RealConeModel κ ι =>
            (flatten β b z).ofLp (Sum.inr (Sum.inr (0 : Fin 2))))
          (PiLp.proj 2 (fun _ : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) => ℝ)
            (Sum.inr (Sum.inr (0 : Fin 2))) ∘L flattenDeriv β b y) Set.univ y
        have hfun : (fun z : RealConeModel κ ι => (flatten β b z).ofLp (Sum.inr (Sum.inr (0 : Fin 2)))) =
            fun z => (flatten β b z).eucl (Sum.inr (0 : Fin 2)) := by
          funext z; rfl
        have h : HasFDerivWithinAt (fun z : RealConeModel κ ι =>
              (flatten β b z).eucl (Sum.inr (0 : Fin 2)))
            (Complex.reCLM.comp ((devDeriv (β b).beta (y.cone b)).comp (coneProj (ι := ι) b)))
            Set.univ y :=
          (hasFDerivAt_flatten_eucl_inr_zero (β := β) (b := b) hy).hasFDerivWithinAt
        have hproj : PiLp.proj 2 (fun _ : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) => ℝ)
            (Sum.inr (Sum.inr (0 : Fin 2))) ∘L flattenDeriv β b y =
            Complex.reCLM.comp ((devDeriv (β b).beta (y.cone b)).comp (coneProj (ι := ι) b)) := by
          apply ContinuousLinearMap.ext
          intro z
          rfl
        rw [hfun, hproj]
        exact h
      · change HasFDerivWithinAt (fun z : RealConeModel κ ι =>
            (flatten β b z).ofLp (Sum.inr (Sum.inr (1 : Fin 2))))
          (PiLp.proj 2 (fun _ : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) => ℝ)
            (Sum.inr (Sum.inr (1 : Fin 2))) ∘L flattenDeriv β b y) Set.univ y
        have hfun : (fun z : RealConeModel κ ι => (flatten β b z).ofLp (Sum.inr (Sum.inr (1 : Fin 2)))) =
            fun z => (flatten β b z).eucl (Sum.inr (1 : Fin 2)) := by
          funext z; rfl
        have h : HasFDerivWithinAt (fun z : RealConeModel κ ι =>
              (flatten β b z).eucl (Sum.inr (1 : Fin 2)))
            (Complex.imCLM.comp ((devDeriv (β b).beta (y.cone b)).comp (coneProj (ι := ι) b)))
            Set.univ y :=
          (hasFDerivAt_flatten_eucl_inr_one (β := β) (b := b) hy).hasFDerivWithinAt
        have hproj : PiLp.proj 2 (fun _ : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) => ℝ)
            (Sum.inr (Sum.inr (1 : Fin 2))) ∘L flattenDeriv β b y =
            Complex.imCLM.comp ((devDeriv (β b).beta (y.cone b)).comp (coneProj (ι := ι) b)) := by
          apply ContinuousLinearMap.ext
          intro z
          rfl
        rw [hfun, hproj]
        exact h

end FlattenDerivative

section SplitSource

variable (b : κ)

/-- The two real coordinates of the flattened cone factor `b`. -/
def bPairSet : Set (RealConeIndex κ ι) :=
  {q | q = Sum.inl ((0 : Fin 2), b) ∨ q = Sum.inl ((1 : Fin 2), b)}

abbrev RestIdx := {q : RealConeIndex κ ι // q ∉ bPairSet (κ := κ) (ι := ι) b}

noncomputable def bPairEquiv : {q : RealConeIndex κ ι // q ∈ bPairSet (κ := κ) (ι := ι) b} ≃ Fin 2 where
  toFun x := if x.1 = Sum.inl ((0 : Fin 2), b) then 0 else 1
  invFun i := ⟨Sum.inl (i, b), by
    fin_cases i <;> simp [bPairSet]⟩
  left_inv := by
    rintro ⟨q, rfl | rfl⟩ <;> simp [bPairSet]
  right_inv := by
    intro i
    fin_cases i <;> simp

noncomputable def splitIdx :
    RealConeIndex κ ι ≃ Fin 2 ⊕ RestIdx (κ := κ) (ι := ι) b := by
  classical
  exact (Equiv.sumCompl (fun q : RealConeIndex κ ι => q ∈ bPairSet (κ := κ) (ι := ι) b)).symm |>.trans
    (Equiv.sumCongr (bPairEquiv b) (Equiv.refl _))

noncomputable def splitEquiv :
    RealConeModel κ ι ≃ₗ[ℝ] ℂ × (RestIdx (κ := κ) (ι := ι) b → ℝ) :=
  let e0 : RealConeModel κ ι ≃ₗ[ℝ] (RealConeIndex κ ι → ℝ) :=
    (EuclideanSpace.equiv (RealConeIndex κ ι) ℝ).toLinearEquiv
  let e1 : (RealConeIndex κ ι → ℝ) ≃ₗ[ℝ]
      ((Fin 2 ⊕ RestIdx (κ := κ) (ι := ι) b) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (splitIdx b).symm
  let e2 : ((Fin 2 ⊕ RestIdx (κ := κ) (ι := ι) b) → ℝ) ≃ₗ[ℝ]
      ((Fin 2 → ℝ) × (RestIdx (κ := κ) (ι := ι) b → ℝ)) :=
    LinearEquiv.sumArrowLequivProdArrow (Fin 2) (RestIdx (κ := κ) (ι := ι) b) ℝ ℝ
  let e3 : (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ :=
    (LinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdLm.symm
  e0.trans (e1.trans (e2.trans (LinearEquiv.prodCongr e3 (LinearEquiv.refl ℝ _))))

lemma splitEquiv_fst_def (y : RealConeModel κ ι) :
    (splitEquiv b y).1 = y.cone b := by
  classical
  simp [splitEquiv, bPairEquiv, splitIdx, Complex.equivRealProdLm, LinearEquiv.finTwoArrow,
    RealConeModel.cone, EuclideanSpace.equiv]
  apply Complex.ext <;> simp

lemma splitEquiv_snd_def (y : RealConeModel κ ι) (q : RestIdx (κ := κ) (ι := ι) b) :
    (splitEquiv b y).2 q = y.ofLp q.1 := by
  classical
  simp [splitEquiv, splitIdx, EuclideanSpace.equiv]

lemma splitEquiv_symm_apply_cone_b (z : ℂ) (r : RestIdx (κ := κ) (ι := ι) b → ℝ) :
    ((splitEquiv b).symm (z, r)).cone b = z := by
  have h := congrArg Prod.fst ((splitEquiv b).apply_symm_apply (z, r))
  rw [splitEquiv_fst_def] at h
  exact h

lemma splitEquiv_symm_apply_coord_of_notMem {z : ℂ}
    {r : RestIdx (κ := κ) (ι := ι) b → ℝ} {q : RealConeIndex κ ι}
    (hq : q ∉ bPairSet (κ := κ) (ι := ι) b) :
    ((splitEquiv b).symm (z, r)).ofLp q = r ⟨q, hq⟩ := by
  have h := congrArg Prod.snd ((splitEquiv b).apply_symm_apply (z, r))
  have h2 := congrFun h ⟨q, hq⟩
  rw [splitEquiv_snd_def] at h2
  exact h2

noncomputable def targetSourceIdxEquiv :
    RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ RealConeIndex κ ι where
  toFun q := match q with
    | Sum.inl (i, a) => Sum.inl (i, a.1)
    | Sum.inr (Sum.inl i) => Sum.inr i
    | Sum.inr (Sum.inr k) => Sum.inl (k, b)
  invFun q := match q with
    | Sum.inl (i, a) => if h : a = b then Sum.inr (Sum.inr i) else Sum.inl (i, ⟨a, h⟩)
    | Sum.inr i => Sum.inr (Sum.inl i)
  left_inv := by
    rintro (⟨i, a⟩ | (i | k))
    · have h : a.1 ≠ b := a.2
      simp [h]
    · simp
    · simp
  right_inv := by
    rintro (⟨i, a⟩ | i)
    · by_cases h : a = b
      · subst h
        simp
      · simp [h]
    · simp

noncomputable def modelR :
    RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ₗᵢ[ℝ] RealConeModel κ ι :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (targetSourceIdxEquiv (κ := κ) (ι := ι) b)

lemma modelR_cone_b (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    (modelR (κ := κ) (ι := ι) b z).cone b =
      ⟨z.eucl (Sum.inr (0 : Fin 2)), z.eucl (Sum.inr (1 : Fin 2))⟩ := by
  apply Complex.ext <;>
    simp [modelR, targetSourceIdxEquiv, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft', RealConeModel.cone, RealConeModel.eucl]

lemma modelR_flattenDeriv_cone_b (β : κ → ConeAngle) (y : RealConeModel κ ι)
    (v : RealConeModel κ ι) :
    (modelR (κ := κ) (ι := ι) b (flattenDeriv β b y v)).cone b =
      devDeriv (β b).beta (y.cone b) (v.cone b) := by
  apply Complex.ext
  · simp [modelR, targetSourceIdxEquiv, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft', RealConeModel.cone, RealConeModel.eucl, flattenDeriv,
      RealConeModel.ofCones, PiLp.toLp_apply]
  · simp [modelR, targetSourceIdxEquiv, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft', RealConeModel.cone, RealConeModel.eucl, flattenDeriv,
      RealConeModel.ofCones, PiLp.toLp_apply]

lemma modelR_flattenDeriv_apply_of_notMem (β : κ → ConeAngle) (y : RealConeModel κ ι)
    (v : RealConeModel κ ι) {q : RealConeIndex κ ι}
    (hq : q ∉ bPairSet (κ := κ) (ι := ι) b) :
    (modelR (κ := κ) (ι := ι) b (flattenDeriv β b y v)).ofLp q = v.ofLp q := by
  rcases q with ⟨i, a⟩ | i
  · have hab : a ≠ b := by
      rintro rfl
      fin_cases i <;> apply hq <;> simp [bPairSet]
    fin_cases i <;>
      simp [modelR, targetSourceIdxEquiv, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft', RealConeModel.cone, RealConeModel.eucl, flattenDeriv, hab,
        RealConeModel.ofCones, PiLp.toLp_apply]
  · simp [modelR, targetSourceIdxEquiv, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft', RealConeModel.cone, RealConeModel.eucl, flattenDeriv,
      RealConeModel.ofCones, PiLp.toLp_apply]

noncomputable def flatEnd (β : κ → ConeAngle) (b : κ) (y : RealConeModel κ ι) :
    RealConeModel κ ι →ₗ[ℝ] RealConeModel κ ι :=
  ((modelR (κ := κ) (ι := ι) b).toLinearEquiv : _ →ₗ[ℝ] _).comp
    ((flattenDeriv β b y : RealConeModel κ ι →L[ℝ] _).toLinearMap)

lemma det_flatEnd (β : κ → ConeAngle) (b : κ) (y : RealConeModel κ ι)
    (hy : y.cone b ∈ Complex.slitPlane) :
    (flatEnd β b y).det = (β b).beta := by
  classical
  let e : RealConeModel κ ι ≃ₗ[ℝ] ℂ × (RestIdx (κ := κ) (ι := ι) b → ℝ) := splitEquiv b
  have hconj := LinearMap.det_conj (flatEnd β b y) e
  rw [← hconj]
  have heq : ((e : RealConeModel κ ι →ₗ[ℝ] ℂ × (RestIdx (κ := κ) (ι := ι) b → ℝ)).comp
      ((flatEnd β b y).comp
        (e.symm : (ℂ × (RestIdx (κ := κ) (ι := ι) b → ℝ)) →ₗ[ℝ] RealConeModel κ ι))) =
      LinearMap.prodMap ((devDeriv (β b).beta (y.cone b)).toLinearMap) LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨z, r⟩
    apply Prod.ext
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Prod.fst, LinearMap.prodMap_apply]
      rw [show e (flatEnd β b y (e.symm (z, r))) =
          splitEquiv b (modelR (κ := κ) (ι := ι) b
            (flattenDeriv β b y (e.symm (z, r)))) from rfl]
      rw [splitEquiv_fst_def]
      rw [modelR_flattenDeriv_cone_b]
      rw [splitEquiv_symm_apply_cone_b]
      rfl
    · funext q
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.id_apply, LinearMap.prodMap_apply]
      rw [show e (flatEnd β b y (e.symm (z, r))) =
          splitEquiv b (modelR (κ := κ) (ι := ι) b
            (flattenDeriv β b y (e.symm (z, r)))) from rfl]
      rw [splitEquiv_snd_def]
      have hq : q.1 ∉ bPairSet (κ := κ) (ι := ι) b := q.2
      rw [modelR_flattenDeriv_apply_of_notMem (b := b) β y (e.symm (z, r)) hq]
      change ((splitEquiv (κ := κ) (ι := ι) b).symm (z, r)).ofLp q.1 = r q
      rw [splitEquiv_symm_apply_coord_of_notMem (b := b) (z := z) (r := r) (q := q.1) hq]
  rw [heq, LinearMap.det_prodMap]
  change (devDeriv (β b).beta (y.cone b)).det * (LinearMap.id : (RestIdx (κ := κ) (ι := ι) b → ℝ) →ₗ[ℝ] _).det = _
  rw [det_devDeriv (β b).beta hy]
  simp

/-- The complex coordinate of the flattened plane in the target model. -/
def targetPlane (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) : ℂ :=
  ⟨z.eucl (Sum.inr (0 : Fin 2)), z.eucl (Sum.inr (1 : Fin 2))⟩

lemma targetPlane_flatten (β : κ → ConeAngle) (b : κ) (y : RealConeModel κ ι) :
    targetPlane (κ := κ) (ι := ι) b (flatten β b y) = develop (β b).beta (y.cone b) := by
  apply Complex.ext <;> simp [targetPlane, flatten_eucl_inr_zero, flatten_eucl_inr_one]

lemma unflatten_cone_b (β : κ → ConeAngle) (b : κ)
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    (unflatten β b z).cone b = develop ((β b).beta)⁻¹ (targetPlane (κ := κ) (ι := ι) b z) := by
  simp [unflatten, targetPlane]

lemma develop_develop_inv {t : ℝ} (ht0 : 0 < t) {w : ℂ} (hw : w ∈ Complex.slitPlane)
    (harg : |t⁻¹ * Complex.arg w| < Real.pi) :
    develop t (develop t⁻¹ w) = w := by
  have htinv : 0 < t⁻¹ := inv_pos.mpr ht0
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hargw := arg_mem_Ioo_of_slitPlane hw
  have hargw_lt : |Complex.arg w| < Real.pi := abs_lt.mpr ⟨hargw.1, hargw.2⟩
  have hd0 : develop t⁻¹ w ≠ 0 := by
    intro h
    have hn := develop_norm t⁻¹ w
    rw [h, norm_zero] at hn
    exact hw0 (norm_eq_zero.mp hn.symm)
  have hargd : Complex.arg (develop t⁻¹ w) = t⁻¹ * Complex.arg w :=
    develop_arg_eq htinv hw0 harg
  have harg' : |t * Complex.arg (develop t⁻¹ w)| < Real.pi := by
    rw [hargd, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
    exact hargw_lt
  have harg2 : Complex.arg (develop t (develop t⁻¹ w)) =
      t * Complex.arg (develop t⁻¹ w) :=
    develop_arg_eq ht0 hd0 harg'
  have hnorm : ‖develop t (develop t⁻¹ w)‖ = ‖w‖ := by
    rw [develop_norm, develop_norm]
  apply Complex.ext_norm_arg hnorm
  rw [harg2, hargd, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]

lemma flatten_unflatten_of_cond (β : κ → ConeAngle) (b : κ)
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2))
    (hz : targetPlane (κ := κ) (ι := ι) b z ∈ Complex.slitPlane)
    (harg : |((β b).beta)⁻¹ * Complex.arg (targetPlane (κ := κ) (ι := ι) b z)| < Real.pi) :
    flatten β b (unflatten β b z) = z := by
  have hbpos : 0 < (β b).beta := (β b).pos
  have hplane : develop (β b).beta ((unflatten β b z).cone b) =
      targetPlane (κ := κ) (ι := ι) b z := by
    rw [unflatten_cone_b]
    exact develop_develop_inv hbpos hz harg
  refine RealConeModel.ext_cone_eucl (fun a => ?_) (fun j => ?_)
  · have hfun : (flatten β b (unflatten β b z)).cone a = (unflatten β b z).cone a.1 :=
      flatten_cone (β := β) (b := b) (unflatten β b z) a
    rw [hfun]
    have hab : a.1 ≠ b := a.2
    simp [unflatten, hab]
  · rcases j with i | k
    · have hfun : (flatten β b (unflatten β b z)).eucl (Sum.inl i) =
          (unflatten β b z).eucl i := flatten_eucl_inl (β := β) (b := b) (unflatten β b z) i
      rw [hfun]
      simp [unflatten]
    · fin_cases k
      · change (flatten β b (unflatten β b z)).eucl (Sum.inr (0 : Fin 2)) =
          z.eucl (Sum.inr (0 : Fin 2))
        rw [flatten_eucl_inr_zero, hplane]
        simp [targetPlane]
      · change (flatten β b (unflatten β b z)).eucl (Sum.inr (1 : Fin 2)) =
          z.eucl (Sum.inr (1 : Fin 2))
        rw [flatten_eucl_inr_one, hplane]
        simp [targetPlane]

noncomputable def targetPlaneCLM (b : κ) :
    RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr (0 : Fin 2)) :
        RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2))).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr (1 : Fin 2)) :
        RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2))))

lemma targetPlaneCLM_apply (b : κ) (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    targetPlaneCLM (κ := κ) (ι := ι) b z = targetPlane (κ := κ) (ι := ι) b z := by
  apply Complex.ext <;> simp [targetPlaneCLM, targetPlane, RealConeModel.eucl]

lemma contDiffAt_unflatten (β : κ → ConeAngle) (b : κ)
    {z0 : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)}
    (hz : targetPlane (κ := κ) (ι := ι) b z0 ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (unflatten β b) z0 := by
  rw [contDiffAt_piLp (p := 2)
    (E := fun _ : RealConeIndex κ ι => ℝ)
    (f := unflatten β b) (n := ∞) (y := z0)]
  intro q
  rcases q with ⟨i, a⟩ | i
  · by_cases hab : a = b
    · fin_cases i
      · change ContDiffAt ℝ ∞ (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
            ((unflatten β b z).cone a).re) z0
        have hfun : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
              ((unflatten β b z).cone a).re) =
            fun z => (develop ((β b).beta)⁻¹
              (targetPlane (κ := κ) (ι := ι) b z)).re := by
          funext z
          simp [unflatten, hab, targetPlane]
        rw [hfun]
        have hdev : ContDiffAt ℝ ∞
            (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
              develop ((β b).beta)⁻¹ (targetPlane (κ := κ) (ι := ι) b z)) z0 := by
          have h := (contDiffAt_develop ((β b).beta)⁻¹ hz).comp z0
            (targetPlaneCLM (κ := κ) (ι := ι) b).contDiff.contDiffAt
          simpa [Function.comp_def, targetPlaneCLM_apply] using h
        exact Complex.reCLM.contDiff.contDiffAt.comp z0 hdev
      · change ContDiffAt ℝ ∞ (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
            ((unflatten β b z).cone a).im) z0
        have hfun : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
              ((unflatten β b z).cone a).im) =
            fun z => (develop ((β b).beta)⁻¹
              (targetPlane (κ := κ) (ι := ι) b z)).im := by
          funext z
          simp [unflatten, hab, targetPlane]
        rw [hfun]
        have hdev : ContDiffAt ℝ ∞
            (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
              develop ((β b).beta)⁻¹ (targetPlane (κ := κ) (ι := ι) b z)) z0 := by
          have h := (contDiffAt_develop ((β b).beta)⁻¹ hz).comp z0
            (targetPlaneCLM (κ := κ) (ι := ι) b).contDiff.contDiffAt
          simpa [Function.comp_def, targetPlaneCLM_apply] using h
        exact Complex.imCLM.contDiff.contDiffAt.comp z0 hdev
    · fin_cases i
      · change ContDiffAt ℝ ∞ (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
            ((unflatten β b z).cone a).re) z0
        have hfun : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
              ((unflatten β b z).cone a).re) =
            fun z => (z.cone (⟨a, hab⟩ : {c : κ // c ≠ b})).re := by
          funext z
          simp [unflatten, hab]
        rw [hfun]
        exact (Complex.reCLM.comp (coneProj (ι := ι ⊕ Fin 2)
          (⟨a, hab⟩ : {c : κ // c ≠ b}))).contDiff.contDiffAt
      · change ContDiffAt ℝ ∞ (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
            ((unflatten β b z).cone a).im) z0
        have hfun : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
              ((unflatten β b z).cone a).im) =
            fun z => (z.cone (⟨a, hab⟩ : {c : κ // c ≠ b})).im := by
          funext z
          simp [unflatten, hab]
        rw [hfun]
        exact (Complex.imCLM.comp (coneProj (ι := ι ⊕ Fin 2)
          (⟨a, hab⟩ : {c : κ // c ≠ b}))).contDiff.contDiffAt
  · change ContDiffAt ℝ ∞ (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
        z.eucl (Sum.inl i)) z0
    exact (EuclideanSpace.proj (𝕜 := ℝ)
      (Sum.inr (Sum.inl i) : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2))).contDiff.contDiffAt

lemma continuousAt_unflatten (β : κ → ConeAngle) (b : κ)
    {z0 : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)}
    (hz : targetPlane (κ := κ) (ι := ι) b z0 ∈ Complex.slitPlane) :
    ContinuousAt (unflatten β b) z0 :=
  (contDiffAt_unflatten β b hz).continuousAt

lemma targetPlane_flatten_mem_slitPlane (β : κ → ConeAngle) (b : κ)
    (hb : (β b).beta ≤ 1) {y : RealConeModel κ ι} (hy : y.cone b ∈ Complex.slitPlane) :
    targetPlane (κ := κ) (ι := ι) b (flatten β b y) ∈ Complex.slitPlane := by
  have hbpos : 0 < (β b).beta := (β b).pos
  have hw0 : y.cone b ≠ 0 := Complex.slitPlane_ne_zero hy
  have hargw := arg_mem_Ioo_of_slitPlane hy
  have hargw_lt : |Complex.arg (y.cone b)| < Real.pi := abs_lt.mpr ⟨hargw.1, hargw.2⟩
  have htw : |(β b).beta * Complex.arg (y.cone b)| < Real.pi := by
    rw [abs_mul, abs_of_pos hbpos]; nlinarith [Real.pi_pos]
  have hargd := develop_arg_eq hbpos hw0 htw
  rw [targetPlane_flatten]
  rw [Complex.mem_slitPlane_iff_arg]
  constructor
  · intro h
    rw [hargd] at h
    rw [h] at htw
    simpa using htw
  · intro hzero
    have hn := develop_norm (β b).beta (y.cone b)
    rw [hzero, norm_zero] at hn
    exact hw0 (norm_eq_zero.mp hn.symm)

lemma targetPlane_flatten_inv_arg_lt (β : κ → ConeAngle) (b : κ)
    (hb : (β b).beta ≤ 1) {y : RealConeModel κ ι} (hy : y.cone b ∈ Complex.slitPlane) :
    |((β b).beta)⁻¹ * Complex.arg (targetPlane (κ := κ) (ι := ι) b (flatten β b y))| <
      Real.pi := by
  have hbpos : 0 < (β b).beta := (β b).pos
  have hw0 : y.cone b ≠ 0 := Complex.slitPlane_ne_zero hy
  have hargw := arg_mem_Ioo_of_slitPlane hy
  have hargw_lt : |Complex.arg (y.cone b)| < Real.pi := abs_lt.mpr ⟨hargw.1, hargw.2⟩
  have htw : |(β b).beta * Complex.arg (y.cone b)| < Real.pi := by
    rw [abs_mul, abs_of_pos hbpos]; nlinarith [Real.pi_pos]
  rw [targetPlane_flatten, develop_arg_eq hbpos hw0 htw]
  rw [← mul_assoc, inv_mul_cancel₀ hbpos.ne', one_mul]
  exact hargw_lt

lemma isOpen_flatten_image (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    {U : Set (RealConeModel κ ι)} (hU : IsOpen U)
    (hUs : ∀ y ∈ U, y.cone b ∈ Complex.slitPlane) :
    IsOpen (flatten β b '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hyU, rfl⟩
  have hy : y.cone b ∈ Complex.slitPlane := hUs y hyU
  have hz_slit := targetPlane_flatten_mem_slitPlane β b hb hy
  have hz_arg := targetPlane_flatten_inv_arg_lt β b hb hy
  have hcont_unflat : ContinuousAt (unflatten β b) (flatten β b y) :=
    continuousAt_unflatten β b hz_slit
  have hcont_plane : ContinuousAt
      (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
        targetPlane (κ := κ) (ι := ι) b z) (flatten β b y) := by
    have h := (targetPlaneCLM (κ := κ) (ι := ι) b).continuous.continuousAt
      (x := flatten β b y)
    convert h using 1
    funext z
    exact targetPlaneCLM_apply (κ := κ) (ι := ι) b z
  have harg_cont : ContinuousAt
      (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
        |((β b).beta)⁻¹ * Complex.arg (targetPlane (κ := κ) (ι := ι) b z)|)
      (flatten β b y) := by
    have harg_raw : ContinuousAt
        (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
          Complex.arg (targetPlane (κ := κ) (ι := ι) b z)) (flatten β b y) := by
      have h := ContinuousAt.comp (Complex.continuousAt_arg hz_slit) hcont_plane
      simpa [Function.comp_def] using h
    exact (harg_raw.const_mul ((β b).beta)⁻¹).abs
  have hunf : unflatten β b (flatten β b y) = y := unflatten_flatten β b hb hy
  have h1 : ∀ᶠ z in 𝓝 (flatten β b y), unflatten β b z ∈ U :=
    hcont_unflat.eventually_mem (by rw [hunf]; exact hU.mem_nhds hyU)
  have h2 : ∀ᶠ z in 𝓝 (flatten β b y),
      targetPlane (κ := κ) (ι := ι) b z ∈ Complex.slitPlane :=
    hcont_plane.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hz_slit)
  have h3 : ∀ᶠ z in 𝓝 (flatten β b y),
      |((β b).beta)⁻¹ * Complex.arg (targetPlane (κ := κ) (ι := ι) b z)| < Real.pi :=
    harg_cont.eventually_mem (Iio_mem_nhds hz_arg)
  have hev : ∀ᶠ z in 𝓝 (flatten β b y),
      unflatten β b z ∈ U ∧
        targetPlane (κ := κ) (ι := ι) b z ∈ Complex.slitPlane ∧
        |((β b).beta)⁻¹ * Complex.arg (targetPlane (κ := κ) (ι := ι) b z)| < Real.pi :=
    (h1.and h2).and h3 |>.mono fun z h => ⟨h.1.1, h.1.2, h.2⟩
  rcases _root_.mem_nhds_iff.mp hev with ⟨V, hVsub, hVopen, hzV⟩
  refine Filter.mem_of_superset (hVopen.mem_nhds hzV) ?_
  intro z hz
  have h := hVsub hz
  exact ⟨unflatten β b z, h.1, flatten_unflatten_of_cond β b z h.2.1 h.2.2⟩

section EuclidDeterminant

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma abs_det_linearIsometryEquiv (K : 𝔼 ≃ₗᵢ[ℝ] 𝔼) :
    |LinearMap.det (K.toLinearEquiv : 𝔼 →ₗ[ℝ] 𝔼)| = 1 := by
  classical
  let B : Set 𝔼 := Metric.ball (0 : 𝔼) 1
  have hBpos : volume B ≠ 0 := (Metric.measure_ball_pos volume (0 : 𝔼) zero_lt_one).ne'
  have hBtop : volume B ≠ (∞ : ℝ≥0∞) := ne_of_lt measure_ball_lt_top
  let f : 𝔼 →ₗ[ℝ] 𝔼 := (K.toLinearEquiv : 𝔼 →ₗ[ℝ] 𝔼)
  have himg : f '' B = B := by
    have h := LinearIsometryEquiv.image_ball K (0 : 𝔼) 1
    simpa [f, B, map_zero] using h
  have hvol : volume B = ENNReal.ofReal |LinearMap.det f| * volume B := by
    calc volume B = volume (f '' B) := by rw [himg]
      _ = ENNReal.ofReal |LinearMap.det f| * volume B :=
        MeasureTheory.Measure.addHaar_image_linearMap volume f B
  have hreal := congrArg ENNReal.toReal hvol
  have htr : (volume B).toReal = |LinearMap.det f| * (volume B).toReal := by
    simpa [ENNReal.toReal_mul] using hreal
  have hpos : 0 < (volume B).toReal := ENNReal.toReal_pos hBpos hBtop
  have hcancel : (1 : ℝ) = |LinearMap.det f| := by
    have h := congrArg (fun t => t / (volume B).toReal) htr
    field_simp [hpos.ne'] at h ⊢
    linarith
  exact hcancel.symm

end EuclidDeterminant

end SplitSource

section EuclidMap

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The flattening map transported to `ℝ^d` by the coordinate identifications. -/
noncomputable def flatMapE (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) : 𝔼 → 𝔼 :=
  fun x => coordIso e' (flatten β b ((coordIso e).symm x))

/-- The slit-plane domain of `flatMapE`. -/
def flatDomainE (e : RealConeIndex κ ι ≃ Fin d) (b : κ) : Set 𝔼 :=
  {x : 𝔼 | ((coordIso e).symm x).cone b ∈ Complex.slitPlane}

lemma isOpen_flatDomainE (e : RealConeIndex κ ι ≃ Fin d) (b : κ) :
    IsOpen (flatDomainE (κ := κ) (ι := ι) e b) := by
  have hcont : Continuous fun x : 𝔼 => ((coordIso e).symm x).cone b :=
    (coneProj (ι := ι) b).continuous.comp (coordIso e).symm.continuous
  exact Complex.isOpen_slitPlane.preimage hcont

lemma flatMapE_injOn (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) :
    Set.InjOn (flatMapE β b e e') (flatDomainE (κ := κ) (ι := ι) e b) := by
  intro x hx y hy hxy
  have hinj := flatten_injOn_slit (β := β) (b := b) (κ := κ) (ι := ι) hb
  have hxy' : flatten β b ((coordIso e).symm x) =
      flatten β b ((coordIso e).symm y) :=
    (coordIso e').injective hxy
  have hpre := hinj hx hy hxy'
  exact (coordIso e).symm.injective hpre

lemma image_flatMapE (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} :
    flatMapE β b e e' '' Ω =
      (coordIso e') '' (flatten β b '' ((coordIso e).symm '' Ω)) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨flatten β b ((coordIso e).symm x),
      ⟨(coordIso e).symm x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨y, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

lemma isOpen_image_flatMapE (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hs : ∀ x ∈ Ω, x ∈ flatDomainE (κ := κ) (ι := ι) e b) :
    IsOpen (flatMapE β b e e' '' Ω) := by
  rw [image_flatMapE]
  have hUopen : IsOpen ((coordIso e).symm '' Ω) :=
    (LinearIsometryEquiv.toHomeomorph (coordIso e).symm).isOpenMap Ω hΩ
  have hUs : ∀ y ∈ (coordIso e).symm '' Ω, y.cone b ∈ Complex.slitPlane := by
    rintro y ⟨x, hx, rfl⟩
    exact hs x hx
  have hmodel := isOpen_flatten_image β b hb hUopen hUs
  exact (LinearIsometryEquiv.toHomeomorph (coordIso e')).isOpenMap _ hmodel

/-- Explicit derivative of `flatMapE`. -/
noncomputable def flatMapEDeriv (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) (x : 𝔼) : 𝔼 →L[ℝ] 𝔼 :=
  ((coordIso e').toContinuousLinearEquiv : _ →L[ℝ] _).comp
    ((flattenDeriv β b ((coordIso e).symm x)).comp
      ((coordIso e).symm.toContinuousLinearEquiv : 𝔼 →L[ℝ] _))

lemma hasFDerivAt_flatMapE (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : x ∈ flatDomainE (κ := κ) (ι := ι) e b) :
    HasFDerivAt (flatMapE β b e e') (flatMapEDeriv β b e e' x) x := by
  have hx' : ((coordIso e).symm x).cone b ∈ Complex.slitPlane := hx
  have h1 : HasFDerivAt (fun y : RealConeModel κ ι => flatten β b y)
      (flattenDeriv β b ((coordIso e).symm x)) ((coordIso e).symm x) :=
    hasFDerivAt_flatten hx'
  have h2 : HasFDerivAt (fun x : 𝔼 => (coordIso e).symm x)
      ((coordIso e).symm.toContinuousLinearEquiv : 𝔼 →L[ℝ] RealConeModel κ ι) x :=
    ((coordIso e).symm.toContinuousLinearEquiv).hasFDerivAt
  have h3 : HasFDerivAt (fun y : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
        coordIso e' y) ((coordIso e').toContinuousLinearEquiv : _ →L[ℝ] 𝔼)
      (flatten β b ((coordIso e).symm x)) :=
    (coordIso e').toContinuousLinearEquiv.hasFDerivAt
  have h23 := h3.comp ((coordIso e).symm x) h1
  have hall := h23.comp x h2
  have hfun : (fun x : 𝔼 => coordIso e' (flatten β b ((coordIso e).symm x))) =
      flatMapE β b e e' := rfl
  have hder : ((coordIso e').toContinuousLinearEquiv :
        RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) →L[ℝ] 𝔼).comp
      ((flattenDeriv β b ((coordIso e).symm x)).comp
        ((coordIso e).symm.toContinuousLinearEquiv :
          𝔼 →L[ℝ] RealConeModel κ ι)) = flatMapEDeriv β b e e' x := rfl
  rw [← hfun, ← hder]
  exact hall 

lemma contDiffAt_flatMapE (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : x ∈ flatDomainE (κ := κ) (ι := ι) e b) :
    ContDiffAt ℝ ∞ (flatMapE β b e e') x := by
  have hx' : ((coordIso e).symm x).cone b ∈ Complex.slitPlane := hx
  have hflat : ContDiffAt ℝ ∞ (flatten β b) ((coordIso e).symm x) :=
    contDiffAt_flatten (β := β) (b := b) hx'
  have hT : ContDiffAt ℝ ∞ (fun x : 𝔼 => (coordIso e).symm x) x :=
    (coordIso e).symm.contDiff.contDiffAt
  have hcomp : ContDiffAt ℝ ∞ (fun x : 𝔼 => flatten β b ((coordIso e).symm x)) x :=
    hflat.comp x hT
  have hT' : ContDiffAt ℝ ∞ (fun y : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      coordIso e' y) (flatten β b ((coordIso e).symm x)) :=
    (coordIso e').contDiff.contDiffAt
  exact hT'.comp x hcomp

lemma abs_det_flatMapEDeriv (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : x ∈ flatDomainE (κ := κ) (ι := ι) e b) :
    |(flatMapEDeriv β b e e' x).det| = (β b).beta := by
  classical
  set T := coordIso e
  set T' := coordIso e'
  set R := modelR (κ := κ) (ι := ι) b
  set y : RealConeModel κ ι := T.symm x
  have hy : y.cone b ∈ Complex.slitPlane := hx
  let K : 𝔼 ≃ₗᵢ[ℝ] 𝔼 := T.symm.trans (R.symm.trans T')
  let E : RealConeModel κ ι →ₗ[ℝ] RealConeModel κ ι := flatEnd β b y
  let conjE : 𝔼 →ₗ[ℝ] 𝔼 :=
    (T.toLinearEquiv : RealConeModel κ ι →ₗ[ℝ] 𝔼).comp
      (E.comp (T.toLinearEquiv.symm : 𝔼 →ₗ[ℝ] RealConeModel κ ι))
  have hD : ((flatMapEDeriv β b e e' x : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) =
      (K.toLinearEquiv : 𝔼 →ₗ[ℝ] 𝔼).comp conjE := by
    apply LinearMap.ext
    intro v
    change T' (flattenDeriv β b y (T.symm v)) =
      K (T (R (flattenDeriv β b y (T.symm v))))
    simp [K, R, T, T', LinearIsometryEquiv.trans_apply]
  have hdetD : LinearMap.det ((flatMapEDeriv β b e e' x : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) =
      LinearMap.det (K.toLinearEquiv : 𝔼 →ₗ[ℝ] 𝔼) *
        LinearMap.det (E : RealConeModel κ ι →ₗ[ℝ] RealConeModel κ ι) := by
    rw [hD, LinearMap.det_comp]
    congr 1
    exact LinearMap.det_conj E (T.toLinearEquiv)
  have hdetE : LinearMap.det (E : RealConeModel κ ι →ₗ[ℝ] RealConeModel κ ι) =
      (β b).beta := det_flatEnd β b y hy
  change |LinearMap.det ((flatMapEDeriv β b e e' x : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼)| = _
  rw [hdetD, hdetE, abs_mul, abs_det_linearIsometryEquiv K, abs_of_pos (β b).pos, one_mul]

lemma abs_det_fderiv_flatMapE (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : x ∈ flatDomainE (κ := κ) (ι := ι) e b) :
    |(fderiv ℝ (flatMapE β b e e') x).det| = (β b).beta := by
  rw [(hasFDerivAt_flatMapE β b e e' hx).fderiv]
  exact abs_det_flatMapEDeriv β b hb e e' hx

/-- Explicit inverse of `flatMapE` on the image of the flattening domain. -/
noncomputable def flatMapEInv (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) : 𝔼 → 𝔼 :=
  fun y => coordIso e (unflatten β b ((coordIso e').symm y))

lemma flatMapEInv_apply_flatMapE (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : x ∈ flatDomainE (κ := κ) (ι := ι) e b) :
    flatMapEInv β b e e' (flatMapE β b e e' x) = x := by
  have hx' : ((coordIso e).symm x).cone b ∈ Complex.slitPlane := hx
  simp only [flatMapEInv, flatMapE]
  rw [LinearIsometryEquiv.symm_apply_apply]
  rw [unflatten_flatten β b hb hx']
  rw [LinearIsometryEquiv.apply_symm_apply]

lemma contDiffAt_flatMapEInv (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {y : 𝔼}
    (hy : targetPlane (κ := κ) (ι := ι) b ((coordIso e').symm y) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (flatMapEInv β b e e') y := by
  have h1 : ContDiffAt ℝ ∞ (fun y : 𝔼 => (coordIso e').symm y) y :=
    (coordIso e').symm.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      unflatten β b z) ((coordIso e').symm y) :=
    contDiffAt_unflatten β b hy
  have h3 : ContDiffAt ℝ ∞ (fun z : RealConeModel κ ι => coordIso e z)
      (unflatten β b ((coordIso e').symm y)) :=
    (coordIso e).contDiff.contDiffAt
  exact h3.comp y (h2.comp y h1)

lemma lintegral_image_flatMapE (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, x ∈ flatDomainE (κ := κ) (ι := ι) e b) (g : 𝔼 → ℝ≥0∞) :
    ∫⁻ y in flatMapE β b e e' '' Ω, g y =
      ∫⁻ x in Ω, ENNReal.ofReal (β b).beta * g (flatMapE β b e e' x) := by
  have hmeas : MeasurableSet Ω := hΩ.measurableSet
  have hf' : ∀ x ∈ Ω, HasFDerivWithinAt (flatMapE β b e e')
      (fderiv ℝ (flatMapE β b e e') x) Ω x := by
    intro x hx
    have hd := hasFDerivAt_flatMapE β b e e' (hs x hx)
    rw [hd.fderiv]
    exact hd.hasFDerivWithinAt
  have hinj : Set.InjOn (flatMapE β b e e') Ω :=
    (flatMapE_injOn β b hb e e').mono (fun x hx => hs x hx)
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmeas hf' hinj g]
  refine setLIntegral_congr_fun hmeas (fun x hx => ?_)
  rw [abs_det_fderiv_flatMapE β b hb e e' (hs x hx)]

end EuclidMap

end ConicalKahler.Sobolev
