module

public import ConicalKahler.Schauder.FlattenMap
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

lemma ofCones_plane_eq {b : κ} (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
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

lemma flattenDeriv_eucl_inl {y : RealConeModel κ ι} (z : RealConeModel κ ι) (i : ι) :
    (flattenDeriv β b y z).eucl (Sum.inl i) = z.eucl i := rfl

lemma flattenDeriv_eucl_inr_zero {y : RealConeModel κ ι} (z : RealConeModel κ ι) :
    (flattenDeriv β b y z).eucl (Sum.inr (0 : Fin 2)) =
      (devDeriv (β b).beta (y.cone b) (z.cone b)).re := rfl

lemma flattenDeriv_eucl_inr_one {y : RealConeModel κ ι} (z : RealConeModel κ ι) :
    (flattenDeriv β b y z).eucl (Sum.inr (1 : Fin 2)) =
      (devDeriv (β b).beta (y.cone b) (z.cone b)).im := rfl

lemma hasFDerivAt_cone_component_linear {y : RealConeModel κ ι} (a : κ) :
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

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### Measurability of the explicit chart and its inverse -/

lemma m9meas_cone (a : κ) :
    Measurable (fun z : RealConeModel κ ι => z.cone a) :=
  RealConeModel.continuous_cone a |>.measurable

lemma m9meas_eucl (i : ι) :
    Measurable (fun z : RealConeModel κ ι => z.eucl i) := by
  have h : (fun z : RealConeModel κ ι => z.eucl i) =
      fun z => z (Sum.inr i) := rfl
  rw [h]
  exact (PiLp.continuous_apply 2 (fun _ : RealConeIndex κ ι => ℝ) (Sum.inr i)).measurable

lemma m9meas_develop (t : ℝ) : Measurable (develop t) := by
  unfold develop
  have hnorm : Measurable (fun w : ℂ => ((‖w‖ : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_norm
  have harg : Measurable (fun w : ℂ => Complex.arg w) := Complex.measurable_arg
  have hexp : Measurable (fun w : ℂ => Complex.exp (((t * Complex.arg w : ℝ) : ℂ) * Complex.I)) :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (measurable_const.mul harg)).mul
      measurable_const)
  exact hnorm.mul hexp

lemma m9meas_flatten (β : κ → ConeAngle) (b : κ) :
    Measurable (flatten (ι := ι) β b) := by
  let e := MeasurableEquiv.toLp 2 (RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
  have hcomp : Measurable (fun z : RealConeModel κ ι =>
      (WithLp.ofLp (flatten β b z) : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)) := by
    refine measurable_pi_iff.mpr fun q => ?_
    rcases q with ⟨k, a⟩ | q
    · fin_cases k
      · change Measurable (fun z : RealConeModel κ ι => ((flatten β b z).cone a).re)
        have h : (fun z : RealConeModel κ ι => ((flatten β b z).cone a).re) =
            fun z => (z.cone a.1).re := by
          funext z; simp [flatten, RealConeModel.cone, RealConeModel.ofCones]
        rw [h]
        exact Complex.measurable_re.comp (m9meas_cone a.1)
      · change Measurable (fun z : RealConeModel κ ι => ((flatten β b z).cone a).im)
        have h : (fun z : RealConeModel κ ι => ((flatten β b z).cone a).im) =
            fun z => (z.cone a.1).im := by
          funext z; simp [flatten, RealConeModel.cone, RealConeModel.ofCones]
        rw [h]
        exact Complex.measurable_im.comp (m9meas_cone a.1)
    · rcases q with i | k
      · change Measurable (fun z : RealConeModel κ ι =>
            (flatten β b z).eucl (Sum.inl i))
        have h : (fun z : RealConeModel κ ι => (flatten β b z).eucl (Sum.inl i)) =
            fun z => z.eucl i := by
          funext z; simp [flatten, RealConeModel.eucl, RealConeModel.ofCones]
        rw [h]
        exact m9meas_eucl i
      · fin_cases k
        · change Measurable (fun z : RealConeModel κ ι =>
              (develop (β b).beta (z.cone b)).re)
          exact Complex.measurable_re.comp
            ((m9meas_develop (β b).beta).comp (m9meas_cone b))
        · change Measurable (fun z : RealConeModel κ ι =>
              (develop (β b).beta (z.cone b)).im)
          exact Complex.measurable_im.comp
            ((m9meas_develop (β b).beta).comp (m9meas_cone b))
  have hEq : (fun z : RealConeModel κ ι => e (WithLp.ofLp (flatten β b z))) =
      flatten β b := by
    funext z; rfl
  rw [← hEq]
  exact e.measurable.comp hcomp

lemma m9meas_targetPlane (b : κ) :
    Measurable (targetPlane (κ := κ) (ι := ι) b) := by
  have h0 : Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      z.eucl (Sum.inr (0 : Fin 2))) := m9meas_eucl (Sum.inr (0 : Fin 2))
  have h1 : Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      z.eucl (Sum.inr (1 : Fin 2))) := m9meas_eucl (Sum.inr (1 : Fin 2))
  have hpair : Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      (z.eucl (Sum.inr (0 : Fin 2)), z.eucl (Sum.inr (1 : Fin 2)))) := h0.prodMk h1
  have hlin : Measurable (fun p : ℝ × ℝ => Complex.equivRealProdCLM.symm p) :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap).continuous.measurable
  have hcomp := hlin.comp hpair
  convert hcomp using 1
  funext z
  apply Complex.ext <;> simp [targetPlane, Complex.equivRealProdCLM_symm_apply]

lemma m9meas_unflatten (β : κ → ConeAngle) (b : κ) :
    Measurable (unflatten (ι := ι) β b) := by
  let e := MeasurableEquiv.toLp 2 (RealConeIndex κ ι → ℝ)
  have hcomp : Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      (WithLp.ofLp (unflatten β b z) : RealConeIndex κ ι → ℝ)) := by
    refine measurable_pi_iff.mpr fun q => ?_
    rcases q with ⟨k, a⟩ | j
    · fin_cases k
      · change Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
            ((unflatten β b z).cone a).re)
        by_cases ha : a = b
        · subst a
          have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((unflatten β b z).cone b).re) =
              fun z => (develop ((β b).beta)⁻¹
                (targetPlane (κ := κ) (ι := ι) b z)).re := by
            funext z; simp [unflatten_cone_b]
          rw [hcongr]
          exact Complex.measurable_re.comp
            ((m9meas_develop ((β b).beta)⁻¹).comp (m9meas_targetPlane b))
        · have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
              ((unflatten β b z).cone a).re) =
            fun z => (z.cone ⟨a, ha⟩).re := by
            funext z; simp [unflatten, ha]
          rw [hcongr]
          exact Complex.measurable_re.comp (m9meas_cone (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2) ⟨a, ha⟩)
      · change Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
            ((unflatten β b z).cone a).im)
        by_cases ha : a = b
        · subst a
          have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((unflatten β b z).cone b).im) =
              fun z => (develop ((β b).beta)⁻¹
                (targetPlane (κ := κ) (ι := ι) b z)).im := by
            funext z; simp [unflatten_cone_b]
          rw [hcongr]
          exact Complex.measurable_im.comp
            ((m9meas_develop ((β b).beta)⁻¹).comp (m9meas_targetPlane b))
        · have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
              ((unflatten β b z).cone a).im) =
            fun z => (z.cone ⟨a, ha⟩).im := by
            funext z; simp [unflatten, ha]
          rw [hcongr]
          exact Complex.measurable_im.comp (m9meas_cone (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2) ⟨a, ha⟩)
    · change Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
          (unflatten β b z).eucl j)
      have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
          (unflatten β b z).eucl j) = fun z => z.eucl (Sum.inl j) := by
        funext z; simp [unflatten]
      rw [hcongr]
      exact m9meas_eucl (Sum.inl j)
  have hEq : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      e (WithLp.ofLp (unflatten β b z))) = unflatten β b := by
    funext z; rfl
  rw [← hEq]
  exact e.measurable.comp hcomp

lemma m9meas_flatMapE (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) :
    Measurable (flatMapE β b e e') := by
  exact (coordIso e').continuous.measurable.comp
    ((m9meas_flatten β b).comp (coordIso e).symm.continuous.measurable)

lemma m9meas_flatMapEInv (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) :
    Measurable (flatMapEInv β b e e') := by
  exact (coordIso e).continuous.measurable.comp
    ((m9meas_unflatten β b).comp (coordIso e').symm.continuous.measurable)

lemma m9measurePreserving_flatMapE (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    MeasurePreserving (flatMapE β b e e')
      (ENNReal.ofReal (β b).beta • volume.restrict Ω)
      (volume.restrict (flatMapE β b e e' '' Ω)) := by
  let Φ := flatMapE β b e e'
  have hΦmeas : Measurable Φ := m9meas_flatMapE β b e e'
  refine MeasurePreserving.mk hΦmeas ?_
  ext t ht
  have hpre : MeasurableSet (Φ ⁻¹' t) := ht.preimage hΦmeas
  have h := lintegral_image_flatMapE β b hb e e' hΩ hs
    (t.indicator (fun _ => (1 : ℝ≥0∞)))
  change ∫⁻ y in Φ '' Ω, t.indicator (fun _ => (1 : ℝ≥0∞)) y =
    ∫⁻ x in Ω, ENNReal.ofReal (β b).beta * t.indicator (fun _ => (1 : ℝ≥0∞)) (Φ x) at h
  rw [setLIntegral_indicator ht] at h
  have hind : (fun x => ENNReal.ofReal (β b).beta *
      t.indicator (fun _ => (1 : ℝ≥0∞)) (Φ x)) =
      (Φ ⁻¹' t).indicator (fun _ => ENNReal.ofReal (β b).beta) := by
    funext x
    by_cases hx : Φ x ∈ t
    · have hx' : x ∈ Φ ⁻¹' t := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, mul_one]
    · have hx' : x ∉ Φ ⁻¹' t := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx, mul_zero]
  rw [hind, setLIntegral_indicator hpre] at h
  rw [setLIntegral_const, setLIntegral_const] at h
  rw [Measure.map_apply hΦmeas ht, Measure.smul_apply,
    Measure.restrict_apply hpre, Measure.restrict_apply ht]
  simpa [Φ, smul_eq_mul] using h.symm

lemma m9measurePreserving_flatMapEInv (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    MeasurePreserving (flatMapEInv β b e e')
      (volume.restrict (flatMapE β b e e' '' Ω))
      (ENNReal.ofReal (β b).beta • volume.restrict Ω) := by
  let Φ := flatMapE β b e e'
  let Ψ := flatMapEInv β b e e'
  have hΦ := m9measurePreserving_flatMapE β b hb e e' hΩ hs
  refine MeasurePreserving.mk (m9meas_flatMapEInv β b e e') ?_
  rw [← hΦ.map_eq, Measure.map_map (m9meas_flatMapEInv β b e e')
    (m9meas_flatMapE β b e e')]
  have hleft : (Ψ ∘ Φ) =ᵐ[ENNReal.ofReal (β b).beta • volume.restrict Ω] id := by
    filter_upwards [Measure.ae_smul_measure
      (ae_restrict_mem hΩ.measurableSet) (ENNReal.ofReal (β b).beta)] with x hx
    exact flatMapEInv_apply_flatMapE β b hb e e' (hs x hx)
  rw [Measure.map_congr hleft, Measure.map_id]

lemma m9lp_transport {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    (F : Lp E 2 (volume.restrict Ω)) :
    ∃ F' : Lp E 2 (volume.restrict (flatMapE β b e e' '' Ω)),
      (∀ᵐ x ∂volume.restrict Ω, F' (flatMapE β b e e' x) = F x) ∧
      ‖F'‖ ^ 2 = (β b).beta * ‖F‖ ^ 2 := by
  let Φ := flatMapE β b e e'
  let Ψ := flatMapEInv β b e e'
  let J : ℝ≥0∞ := ENNReal.ofReal (β b).beta
  have hJ0 : J ≠ 0 := by
    dsimp [J]
    exact ENNReal.ofReal_ne_zero_iff.mpr (β b).pos
  have hΦ := m9measurePreserving_flatMapE β b hb e e' hΩ hs
  have hΨ := m9measurePreserving_flatMapEInv β b hb e e' hΩ hs
  have hscaled : MemLp (F : 𝔼 → E) 2 (J • volume.restrict Ω) :=
    (Lp.memLp F).smul_measure (by dsimp [J]; exact ENNReal.ofReal_ne_top)
  let Fs : Lp E 2 (J • volume.restrict Ω) := hscaled.toLp F
  let F' : Lp E 2 (volume.restrict (Φ '' Ω)) := Lp.compMeasurePreserving Ψ hΨ Fs
  have hFs_ae : (Fs : 𝔼 → E) =ᵐ[J • volume.restrict Ω] (F : 𝔼 → E) :=
    hscaled.coeFn_toLp
  have hleft : (Ψ ∘ Φ) =ᵐ[J • volume.restrict Ω] id := by
    filter_upwards [Measure.ae_smul_measure
      (ae_restrict_mem hΩ.measurableSet) J] with x hx
    exact flatMapEInv_apply_flatMapE β b hb e e' (hs x hx)
  have hcomp := hΦ.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving Fs hΨ)
  have hae_scaled : (fun x => F' (Φ x)) =ᵐ[J • volume.restrict Ω] (F : 𝔼 → E) := by
    filter_upwards [hcomp, hleft, hFs_ae] with x h1 h2 h3
    change F' (Φ x) = Fs (Ψ (Φ x)) at h1
    change Ψ (Φ x) = x at h2
    rw [h2] at h1
    exact h1.trans h3
  have hae : (fun x => F' (Φ x)) =ᵐ[volume.restrict Ω] (F : 𝔼 → E) :=
    (Measure.ae_ennreal_smul_measure_iff hJ0).mp hae_scaled
  have hFs_norm : ‖Fs‖ ^ 2 = (β b).beta * ‖F‖ ^ 2 := by
    change ‖hscaled.toLp F‖ ^ 2 = _
    rw [norm_toLp_sq hscaled, integral_smul_measure]
    have hJreal : J.toReal = (β b).beta := by
      dsimp [J]
      exact ENNReal.toReal_ofReal (β b).pos.le
    rw [hJreal, smul_eq_mul, ← norm_sq_eq_integral_L2 F]
  refine ⟨F', ?_, ?_⟩
  · exact hae
  · change ‖Lp.compMeasurePreserving Ψ hΨ Fs‖ ^ 2 = _
    rw [Lp.norm_compMeasurePreserving Fs hΨ]
    exact hFs_norm

lemma devLin_apply_comp {t : ℝ} (ht : t ≠ 0) (u : ℂ) :
    devLin t (devLinInv t u) = u := by
  have h := congrArg (fun f : ℂ →L[ℝ] ℂ => f u) (devLin_comp_devLinInv ht)
  simpa using h

lemma devDeriv_comp_devDerivInv {t : ℝ} (ht : t ≠ 0) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    (devDeriv t w).comp (devDerivInv t w) = (1 : ℂ →L[ℝ] ℂ) := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hc : developLog t w ≠ 0 := by
    rw [← develop_eq_developLog t hw]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))
      (Complex.exp_ne_zero _)
  apply ContinuousLinearMap.ext
  intro z
  calc
    devDeriv t w (devDerivInv t w z) =
        developLog t w * devLin t (w⁻¹ *
          (w * devLinInv t ((developLog t w)⁻¹ * z))) := by
      simp [devDeriv, devDerivInv, ContinuousLinearMap.comp_apply]
    _ = developLog t w * devLin t (devLinInv t ((developLog t w)⁻¹ * z)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
    _ = developLog t w * ((developLog t w)⁻¹ * z) := by rw [devLin_apply_comp ht]
    _ = z := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma norm_devLinInv_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (u : ℂ) :
    ‖devLinInv t u‖ ≤ 2 * t⁻¹ * ‖u‖ := by
  rw [devLinInv_apply]
  have hre : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
  have him : |u.im / t| ≤ t⁻¹ * ‖u‖ := by
    rw [abs_div, abs_of_pos ht0]
    calc
      |u.im| / t ≤ ‖u‖ / t := by gcongr; exact Complex.abs_im_le_norm u
      _ = t⁻¹ * ‖u‖ := by field_simp
  have htinv : 1 ≤ t⁻¹ := by
    have h := inv_anti₀ ht0 ht1
    simpa using h
  calc
    ‖(u.re : ℂ) + ((u.im / t : ℝ) : ℂ) * Complex.I‖ ≤ |u.re| + |u.im / t| := by
      simpa using Complex.norm_le_abs_re_add_abs_im
        ((u.re : ℂ) + ((u.im / t : ℝ) : ℂ) * Complex.I)
    _ ≤ ‖u‖ + t⁻¹ * ‖u‖ := add_le_add hre him
    _ ≤ 2 * t⁻¹ * ‖u‖ := by nlinarith [norm_nonneg u, inv_pos.mpr ht0]

lemma norm_devDerivInv_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) (z : ℂ) :
    ‖devDerivInv t w z‖ ≤ 2 * t⁻¹ * ‖z‖ := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hlognorm : ‖developLog t w‖ = ‖w‖ := by
    rw [← develop_eq_developLog t hw, develop_norm]
  have hsmall : ‖(developLog t w)⁻¹ * z‖ = ‖z‖ / ‖w‖ := by
    rw [mul_comm ((developLog t w)⁻¹) z, ← div_eq_mul_inv, norm_div, hlognorm]
  calc
    ‖devDerivInv t w z‖ = ‖w‖ * ‖devLinInv t ((developLog t w)⁻¹ * z)‖ := by
      simp [devDerivInv, norm_mul]
    _ ≤ ‖w‖ * (2 * t⁻¹ * ‖(developLog t w)⁻¹ * z‖) :=
      mul_le_mul_of_nonneg_left (norm_devLinInv_le ht0 ht1 _) (norm_nonneg _)
    _ = 2 * t⁻¹ * ‖z‖ := by
      rw [hsmall]
      have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      field_simp [hnw, ht0.ne'] <;> ring

lemma targetPlane_add (b : κ) (z w : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    targetPlane (κ := κ) (ι := ι) b (z + w) =
      targetPlane (κ := κ) (ι := ι) b z + targetPlane (κ := κ) (ι := ι) b w := by
  apply Complex.ext <;> simp [targetPlane, RealConeModel.eucl_add]

lemma targetPlane_smul (b : κ) (r : ℝ)
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    targetPlane (κ := κ) (ι := ι) b (r • z) =
      (r : ℂ) * targetPlane (κ := κ) (ι := ι) b z := by
  apply Complex.ext <;> simp [targetPlane, RealConeModel.eucl_smul, Complex.real_smul]

lemma targetPlane_norm_sq (b : κ) (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    ‖targetPlane (κ := κ) (ι := ι) b z‖ ^ 2 =
      z.eucl (Sum.inr (0 : Fin 2)) ^ 2 + z.eucl (Sum.inr (1 : Fin 2)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [targetPlane, sq]
lemma devDerivInv_apply_comp {t : ℝ} (ht : t ≠ 0) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) (z : ℂ) :
    devDerivInv t w (devDeriv t w z) = z := by
  have h := congrArg (fun f : ℂ →L[ℝ] ℂ => f z) (devDerivInv_comp_devDeriv ht hw)
  simpa using h

lemma devDeriv_apply_comp {t : ℝ} (ht : t ≠ 0) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) (z : ℂ) :
    devDeriv t w (devDerivInv t w z) = z := by
  have h := congrArg (fun f : ℂ →L[ℝ] ℂ => f z) (devDeriv_comp_devDerivInv ht hw)
  simpa using h

/-- The explicit inverse of `flattenDeriv`, using `devDerivInv` in the developed plane. -/
noncomputable def flattenInvDeriv (β : κ → ConeAngle) (b : κ) (y : RealConeModel κ ι) :
    RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) →L[ℝ] RealConeModel κ ι :=
  LinearMap.toContinuousLinearMap
  { toFun := fun z =>
      ofCones (fun a => if h : a = b then
        devDerivInv (β b).beta (y.cone b) (targetPlane (κ := κ) (ι := ι) b z)
      else z.cone ⟨a, h⟩)
      (fun i => z.eucl (Sum.inl i))
    map_add' := by
      intro z w
      apply RealConeModel.ext_cone_eucl
      · intro a
        by_cases ha : a = b
        · subst a
          simp only [RealConeModel.cone_ofCones, RealConeModel.cone_add, ↓reduceDIte]
          rw [targetPlane_add, map_add]
        · simp [ha]
      · intro i
        simp
    map_smul' := by
      intro r z
      apply RealConeModel.ext_cone_eucl
      · intro a
        by_cases ha : a = b
        · subst a
          simp only [RealConeModel.cone_ofCones, RealConeModel.cone_smul, ↓reduceDIte]
          rw [targetPlane_smul]
          simpa only [Complex.real_smul, RingHom.id_apply] using
            (devDerivInv (β b).beta (y.cone b)).map_smul r
              (targetPlane (κ := κ) (ι := ι) b z)
        · simp [ha, Complex.real_smul]
      · intro i
        simp [RealConeModel.eucl_smul] }

@[simp] lemma flattenInvDeriv_cone_b (β : κ → ConeAngle) (b : κ)
    (y : RealConeModel κ ι) (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    (flattenInvDeriv β b y z).cone b =
      devDerivInv (β b).beta (y.cone b) (targetPlane (κ := κ) (ι := ι) b z) := by
  simp [flattenInvDeriv]

lemma flattenInvDeriv_cone_ne (β : κ → ConeAngle) (b : κ) (y : RealConeModel κ ι)
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) {a : κ} (ha : a ≠ b) :
    (flattenInvDeriv β b y z).cone a = z.cone ⟨a, ha⟩ := by
  simp [flattenInvDeriv, ha]

@[simp] lemma flattenInvDeriv_eucl (β : κ → ConeAngle) (b : κ)
    (y : RealConeModel κ ι) (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) (i : ι) :
    (flattenInvDeriv β b y z).eucl i = z.eucl (Sum.inl i) := by
  simp [flattenInvDeriv]

lemma flattenDeriv_comp_flattenInvDeriv (β : κ → ConeAngle) (b : κ)
    {y : RealConeModel κ ι} (hy : y.cone b ∈ Complex.slitPlane) :
    (flattenDeriv β b y).comp (flattenInvDeriv β b y) =
      (1 : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) →L[ℝ]
        RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply]
  apply RealConeModel.ext_cone_eucl
  · intro a
    change (flattenDeriv β b y (flattenInvDeriv β b y z)).cone a = z.cone a
    rw [flattenDeriv_cone, flattenInvDeriv_cone_ne β b y z a.2]
  · intro j
    rcases j with i | k
    · change (flattenDeriv β b y (flattenInvDeriv β b y z)).eucl (Sum.inl i) =
        z.eucl (Sum.inl i)
      rw [flattenDeriv_eucl_inl, flattenInvDeriv_eucl]
    · fin_cases k
      · change (devDeriv (β b).beta (y.cone b)
          ((flattenInvDeriv β b y z).cone b)).re = z.eucl (Sum.inr (0 : Fin 2))
        rw [flattenInvDeriv_cone_b]
        have h := devDeriv_apply_comp (β b).pos.ne' hy
          (targetPlane (κ := κ) (ι := ι) b z)
        have hre := congrArg Complex.re h
        simpa [targetPlane] using hre
      · change (devDeriv (β b).beta (y.cone b)
          ((flattenInvDeriv β b y z).cone b)).im = z.eucl (Sum.inr (1 : Fin 2))
        rw [flattenInvDeriv_cone_b]
        have h := devDeriv_apply_comp (β b).pos.ne' hy
          (targetPlane (κ := κ) (ι := ι) b z)
        have him := congrArg Complex.im h
        simpa [targetPlane] using him

lemma flattenInvDeriv_comp_flattenDeriv (β : κ → ConeAngle) (b : κ)
    {y : RealConeModel κ ι} (hy : y.cone b ∈ Complex.slitPlane) :
    (flattenInvDeriv β b y).comp (flattenDeriv β b y) =
      (1 : RealConeModel κ ι →L[ℝ] RealConeModel κ ι) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply]
  apply RealConeModel.ext_cone_eucl
  · intro a
    by_cases ha : a = b
    · subst a
      rw [flattenInvDeriv_cone_b]
      have hplane : targetPlane (κ := κ) (ι := ι) b (flattenDeriv β b y z) =
          devDeriv (β b).beta (y.cone b) (z.cone b) := by
        apply Complex.ext <;>
          simp [targetPlane, flattenDeriv_eucl_inr_zero, flattenDeriv_eucl_inr_one]
      rw [hplane]
      exact devDerivInv_apply_comp (β b).pos.ne' hy (z.cone b)
    · change (flattenInvDeriv β b y (flattenDeriv β b y z)).cone a = z.cone a
      rw [flattenInvDeriv_cone_ne β b y (flattenDeriv β b y z) ha, flattenDeriv_cone]
  · intro i
    change (flattenInvDeriv β b y (flattenDeriv β b y z)).eucl i = z.eucl i
    rw [flattenInvDeriv_eucl, flattenDeriv_eucl_inl]
lemma norm_flattenInvDeriv_le (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    {y : RealConeModel κ ι} (hy : y.cone b ∈ Complex.slitPlane)
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    ‖flattenInvDeriv β b y z‖ ≤ 2 * (β b).beta⁻¹ * ‖z‖ := by
  let t : ℝ := (β b).beta
  let C : ℝ := (2 * t⁻¹) ^ 2
  let A : ℝ := (∑ a : {a : κ // a ≠ b}, ‖z.cone a‖ ^ 2) +
    ∑ i : ι, z.eucl (Sum.inl i) ^ 2
  let B : ℝ := z.eucl (Sum.inr (0 : Fin 2)) ^ 2 + z.eucl (Sum.inr (1 : Fin 2)) ^ 2
  have ht0 : 0 < t := (β b).pos
  have ht1 : t ≤ 1 := hb
  have htinv : 1 ≤ t⁻¹ := by
    have h := inv_anti₀ ht0 ht1
    simpa using h
  have hC : 1 ≤ C := by
    dsimp [C]
    nlinarith [inv_pos.mpr ht0]
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hcones : (∑ a : κ, ‖(flattenInvDeriv β b y z).cone a‖ ^ 2) =
      ‖devDerivInv t (y.cone b) (targetPlane (κ := κ) (ι := ι) b z)‖ ^ 2 +
        ∑ a : {a : κ // a ≠ b}, ‖z.cone a‖ ^ 2 := by
    rw [sum_split_ne b (fun a => ‖(flattenInvDeriv β b y z).cone a‖ ^ 2)]
    rw [flattenInvDeriv_cone_b]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [flattenInvDeriv_cone_ne β b y z a.2]
  have heucl : (∑ i : ι, (flattenInvDeriv β b y z).eucl i ^ 2) =
      ∑ i : ι, z.eucl (Sum.inl i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [flattenInvDeriv_eucl]
  have htarget : ‖z‖ ^ 2 = A + B := by
    rw [RealConeModel.norm_sq_eq]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
    dsimp [A, B]
    ring
  have hb_bound := norm_devDerivInv_le ht0 ht1 hy
    (targetPlane (κ := κ) (ι := ι) b z)
  have hb_sq := pow_le_pow_left₀ (norm_nonneg _)
    hb_bound 2
  rw [mul_pow, targetPlane_norm_sq] at hb_sq
  have hb_sq' : ‖devDerivInv t (y.cone b) (targetPlane (κ := κ) (ι := ι) b z)‖ ^ 2 ≤ C * B := by
    simpa [C, B, t] using hb_sq
  have hA_le : A ≤ C * A := by
    have h := mul_nonneg (sub_nonneg.mpr hC) hA
    nlinarith
  have hsquare : ‖flattenInvDeriv β b y z‖ ^ 2 ≤ (2 * t⁻¹ * ‖z‖) ^ 2 := by
    rw [RealConeModel.norm_sq_eq, hcones, heucl]
    calc
      ‖devDerivInv t (y.cone b) (targetPlane (κ := κ) (ι := ι) b z)‖ ^ 2 +
          (∑ a : {a : κ // a ≠ b}, ‖z.cone a‖ ^ 2) + ∑ i : ι, z.eucl (Sum.inl i) ^ 2 =
          ‖devDerivInv t (y.cone b) (targetPlane (κ := κ) (ι := ι) b z)‖ ^ 2 + A := by
            dsimp [A]; ring
      _ ≤ C * B + C * A := add_le_add hb_sq' hA_le
      _ = C * (A + B) := by ring
      _ = (2 * t⁻¹ * ‖z‖) ^ 2 := by rw [mul_pow, htarget]
  have hroot := Real.sqrt_le_sqrt hsquare
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * t⁻¹ * ‖z‖)] at hroot
/-- The inverse Jacobian in the Euclidean coordinates, based at a source point `x`. -/
noncomputable def flatMapEInvDeriv (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) (x : 𝔼) : 𝔼 →L[ℝ] 𝔼 :=
  ((coordIso e).toContinuousLinearEquiv : RealConeModel κ ι →L[ℝ] 𝔼).comp
    ((flattenInvDeriv β b ((coordIso e).symm x)).comp
      ((coordIso e').symm.toContinuousLinearEquiv : 𝔼 →L[ℝ]
        RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)))

lemma flatMapEDeriv_comp_flatMapEInvDeriv (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    (flatMapEDeriv β b e e' x).comp (flatMapEInvDeriv β b e e' x) =
      (1 : 𝔼 →L[ℝ] 𝔼) := by
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg
    (fun L : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) →L[ℝ]
      RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) => L ((coordIso e').symm v))
    (flattenDeriv_comp_flattenInvDeriv β b hx)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at h
  simp only [flatMapEDeriv, flatMapEInvDeriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.one_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_apply_apply]
  rw [h]
  exact (coordIso e').apply_symm_apply v

lemma flatMapEInvDeriv_comp_flatMapEDeriv (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    (flatMapEInvDeriv β b e e' x).comp (flatMapEDeriv β b e e' x) =
      (1 : 𝔼 →L[ℝ] 𝔼) := by
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg
    (fun L : RealConeModel κ ι →L[ℝ] RealConeModel κ ι => L ((coordIso e).symm v))
    (flattenInvDeriv_comp_flattenDeriv β b hx)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at h
  simp only [flatMapEDeriv, flatMapEInvDeriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.one_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_apply_apply]
  rw [h]
  exact (coordIso e).apply_symm_apply v

lemma norm_flatMapEInvDeriv_apply_le (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) (v : 𝔼) :
    ‖flatMapEInvDeriv β b e e' x v‖ ≤ 2 * (β b).beta⁻¹ * ‖v‖ := by
  change ‖(coordIso e) (flattenInvDeriv β b ((coordIso e).symm x)
    ((coordIso e').symm v))‖ ≤ _
  rw [(coordIso e).norm_map]
  calc
    ‖flattenInvDeriv β b ((coordIso e).symm x) ((coordIso e').symm v)‖ ≤
        2 * (β b).beta⁻¹ * ‖(coordIso e').symm v‖ :=
      norm_flattenInvDeriv_le β b hb hx _
    _ = 2 * (β b).beta⁻¹ * ‖v‖ := by rw [(coordIso e').symm.norm_map]

lemma norm_flatMapEInvDeriv_le (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    ‖flatMapEInvDeriv β b e e' x‖ ≤ 2 * (β b).beta⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (β b).pos.le))
  intro v
  simpa using norm_flatMapEInvDeriv_apply_le β b hb e e' hx v
lemma flatMapE_apply_flatMapEInv_of_mem_image (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {y : 𝔼} (hy : y ∈ flatMapE β b e e' '' Ω) :
    flatMapE β b e e' (flatMapEInv β b e e' y) = y := by
  rcases hy with ⟨x, hx, rfl⟩
  rw [flatMapEInv_apply_flatMapE β b hb e e' (hs x hx)]

lemma fderiv_flatMapEInv_flatMapE (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {x : 𝔼} (hx : x ∈ Ω) :
    fderiv ℝ (flatMapEInv β b e e') (flatMapE β b e e' x) =
      flatMapEInvDeriv β b e e' x := by
  let Φ := flatMapE β b e e'
  let Ψ := flatMapEInv β b e e'
  have hxslit : ((coordIso e).symm x).cone b ∈ Complex.slitPlane := hs x hx
  have hleft : Ψ (Φ x) = x := flatMapEInv_apply_flatMapE β b hb e e' hxslit
  have htarget : targetPlane (κ := κ) (ι := ι) b ((coordIso e').symm (Φ x)) ∈
      Complex.slitPlane := by
    simpa [Φ, flatMapE] using targetPlane_flatten_mem_slitPlane β b hb hxslit
  have hcont : ContinuousAt Ψ (Φ x) := by
    simpa [Ψ] using (contDiffAt_flatMapEInv β b e e' htarget).continuousAt
  have hf : HasFDerivAt Φ (flatMapEDeriv β b e e' x) (Ψ (Φ x)) := by
    rw [hleft]
    exact hasFDerivAt_flatMapE β b e e' hxslit
  have himage : IsOpen (Φ '' Ω) := isOpen_image_flatMapE β b hb e e' hΩ hs
  have hmem : Φ x ∈ Φ '' Ω := ⟨x, hx, rfl⟩
  have hcomp : Φ ∘ Ψ =ᶠ[𝓝 (Φ x)] id := by
    filter_upwards [himage.mem_nhds hmem] with y hy
    simpa [Function.comp_apply] using
      flatMapE_apply_flatMapEInv_of_mem_image β b hb e e' hs hy
  have hderivleft : Function.LeftInverse (flatMapEInvDeriv β b e e' x)
      (flatMapEDeriv β b e e' x) := by
    intro v
    have h := congrArg (fun L : 𝔼 →L[ℝ] 𝔼 => L v)
      (flatMapEInvDeriv_comp_flatMapEDeriv β b e e' hxslit)
    simpa using h
  have H := HasFDerivAt.of_comp_of_leftInverse hcont hf
    (hasFDerivAt_id (𝕜 := ℝ) (Φ x)) hcomp hderivleft
  rw [ContinuousLinearMap.comp_id] at H
  exact H.fderiv

lemma aestronglyMeasurable_flatMapEInvDeriv (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    AEStronglyMeasurable (flatMapEInvDeriv β b e e') (volume.restrict Ω) := by
  let Φ := flatMapE β b e e'
  let Ψ := flatMapEInv β b e e'
  have hm : Measurable (fun x => fderiv ℝ Ψ (Φ x)) :=
    (measurable_fderiv ℝ Ψ).comp (m9meas_flatMapE β b e e')
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  exact fderiv_flatMapEInv_flatMapE β b hb e e' hΩ hs hx

lemma aestronglyMeasurable_flatMapEInvDeriv_adjoint (β : κ → ConeAngle) (b : κ)
    (hb : (β b).beta ≤ 1) (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    AEStronglyMeasurable (fun x => (flatMapEInvDeriv β b e e' x).adjoint)
      (volume.restrict Ω) := by
  have hadjcont : Continuous (fun A : 𝔼 →L[ℝ] 𝔼 => A.adjoint) :=
    LinearIsometryEquiv.continuous ContinuousLinearMap.adjoint
  exact hadjcont.comp_aestronglyMeasurable
    (aestronglyMeasurable_flatMapEInvDeriv β b hb e e' hΩ hs)

lemma norm_flatMapEInvDeriv_adjoint_le (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    ‖(flatMapEInvDeriv β b e e' x).adjoint‖ ≤ 2 * (β b).beta⁻¹ := by
  rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
  exact norm_flatMapEInvDeriv_le β b hb e e' hx
lemma memLp_flatMapEInvDeriv_adjoint_apply (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    (v : L2Pair volume Ω) :
    MemLp (fun x => (flatMapEInvDeriv β b e e' x).adjoint (v.snd x)) 2
      (volume.restrict Ω) := by
  have hmeas : AEStronglyMeasurable
      (fun x => (flatMapEInvDeriv β b e e' x).adjoint (v.snd x)) (volume.restrict Ω) := by
    exact ContinuousLinearMap.aestronglyMeasurable_comp₂ (ContinuousLinearMap.apply ℝ 𝔼)
      (Lp.aestronglyMeasurable v.snd)
      (aestronglyMeasurable_flatMapEInvDeriv_adjoint β b hb e e' hΩ hs)
  apply MemLp.of_le_mul (Lp.memLp v.snd) hmeas
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  calc
    ‖(flatMapEInvDeriv β b e e' x).adjoint (v.snd x)‖ ≤
        ‖(flatMapEInvDeriv β b e e' x).adjoint‖ * ‖v.snd x‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (2 * (β b).beta⁻¹) * ‖v.snd x‖ :=
      mul_le_mul_of_nonneg_right (norm_flatMapEInvDeriv_adjoint_le β b hb e e' (hs x hx))
        (norm_nonneg _)

lemma m9gradient_transport (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    (v : L2Pair volume Ω) :
    ∃ G' : Lp 𝔼 2 (volume.restrict (flatMapE β b e e' '' Ω)),
      ∀ᵐ x ∂volume.restrict Ω,
        G' (flatMapE β b e e' x) = (flatMapEInvDeriv β b e e' x).adjoint (v.snd x) := by
  let G₀ : Lp 𝔼 2 (volume.restrict Ω) :=
    (memLp_flatMapEInvDeriv_adjoint_apply β b hb e e' hΩ hs v).toLp _
  obtain ⟨G', hae, hnorm⟩ := m9lp_transport (E := 𝔼) β b hb e e' hΩ hs G₀
  refine ⟨G', ?_⟩
  filter_upwards [hae, (memLp_flatMapEInvDeriv_adjoint_apply β b hb e e' hΩ hs v).coeFn_toLp]
    with x h1 h2
  exact h1.trans h2

def m9pi_argDeriv (p : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ p⁻¹).restrictScalars ℝ)

lemma m9pi_hasFDerivAt_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasFDerivAt Complex.arg
      (Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ)) z := by
  have hlog : HasFDerivAt Complex.log
      ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ) z :=
    ((Complex.hasDerivAt_log hz).hasFDerivAt).restrictScalars ℝ
  have h := Complex.imCLM.hasFDerivAt.comp z hlog
  convert h using 1
  funext y
  exact (Complex.log_im y).symm

lemma m9pi_hasFDerivAt_arg_eq {p : ℂ} (hp : p ∈ Complex.slitPlane) :
    HasFDerivAt Complex.arg (m9pi_argDeriv p) p :=
  m9pi_hasFDerivAt_arg hp

noncomputable def m9pi_devInvDeriv (β : ℝ) (z w : ℂ) : ℂ :=
  let θ := Complex.arg z
  ((β + 1) / (2 * β) : ℝ) • (Complex.exp (((1 - β) * θ : ℂ) * Complex.I) * w) +
    ((β - 1) / (2 * β) : ℝ) • (Complex.exp (((1 + β) * θ : ℂ) * Complex.I) * starRingEnd ℂ w)

/-- Radially symmetric expression for the inverse derivative:
`e^{iθ} (Re(e^{-iβθ} w) + i Im(e^{-iβθ} w)/β)`. -/
lemma m9pi_devInvDeriv_eq_polar {β : ℝ} (hβ : β ≠ 0) (z w : ℂ) :
    m9pi_devInvDeriv β z w =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) *
        (((Complex.exp (-((β * Complex.arg z : ℝ) : ℂ) * Complex.I) * w).re : ℂ) +
          ((β⁻¹ * (Complex.exp (-((β * Complex.arg z : ℝ) : ℂ) * Complex.I) * w).im : ℝ) : ℂ) *
            Complex.I) := by
  set θ := Complex.arg z
  set E : ℂ := Complex.exp (((β * θ : ℝ) : ℂ) * Complex.I)
  set Z : ℂ := Complex.exp (-((β * θ : ℝ) : ℂ) * Complex.I) * w
  have hconjZ : starRingEnd ℂ Z = E * starRingEnd ℂ w := by
    simp only [Z, E, map_mul]
    rw [← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal]
  have hEeq : Complex.exp ((θ : ℂ) * Complex.I) * E =
      Complex.exp (((1 + β) * θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hEeq' : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((β * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((1 - β) * θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hterm1 : Complex.exp (((1 - β) * θ : ℂ) * Complex.I) * w =
      Complex.exp ((θ : ℂ) * Complex.I) * Z := by
    rw [← hEeq']
    simp only [Z]
    ring
  have hterm2 : Complex.exp (((1 + β) * θ : ℂ) * Complex.I) * starRingEnd ℂ w =
      Complex.exp ((θ : ℂ) * Complex.I) * starRingEnd ℂ Z := by
    rw [hconjZ, ← mul_assoc, hEeq]
  unfold m9pi_devInvDeriv
  change ((β + 1) / (2 * β) : ℝ) • (Complex.exp (((1 - β) * θ : ℂ) * Complex.I) * w) +
      ((β - 1) / (2 * β) : ℝ) •
        (Complex.exp (((1 + β) * θ : ℂ) * Complex.I) * starRingEnd ℂ w) = _
  rw [hterm1, hterm2]
  have hZeq : ((Z.re : ℂ) + ((β⁻¹ * Z.im : ℝ) : ℂ) * Complex.I) =
      ((β + 1) / (2 * β) : ℝ) • Z + ((β - 1) / (2 * β) : ℝ) • starRingEnd ℂ Z := by
    have hconjZ' : starRingEnd ℂ Z = (Z.re : ℂ) - (Z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hconjZ']
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.sub_re, Complex.real_smul, Complex.smul_re]
      field_simp [hβ]
      ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.sub_im, Complex.real_smul, Complex.smul_im]
      field_simp [hβ]
      ring
  calc ((β + 1) / (2 * β) : ℝ) • (Complex.exp ((θ : ℂ) * Complex.I) * Z) +
        ((β - 1) / (2 * β) : ℝ) • (Complex.exp ((θ : ℂ) * Complex.I) * starRingEnd ℂ Z)
      = Complex.exp ((θ : ℂ) * Complex.I) *
          (((β + 1) / (2 * β) : ℝ) • Z + ((β - 1) / (2 * β) : ℝ) • starRingEnd ℂ Z) := by
        simp only [Complex.real_smul]; ring
    _ = _ := by rw [← hZeq]
noncomputable def m9pi_devInvDerivAngle (β : ℝ) (θ : ℝ) (w : ℂ) : ℂ :=
  ((β + 1) / (2 * β) : ℝ) • (Complex.exp (((1 - β) * θ : ℂ) * Complex.I) * w) +
    ((β - 1) / (2 * β) : ℝ) • (Complex.exp (((1 + β) * θ : ℂ) * Complex.I) * starRingEnd ℂ w)

lemma m9pi_devInvDeriv_eq_angle (β : ℝ) (z w : ℂ) :
    m9pi_devInvDeriv β z w = m9pi_devInvDerivAngle β (Complex.arg z) w := rfl

lemma m9pi_hasDerivAt_cexp_real_mul_I (a θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (((a * t : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((a * θ : ℝ) : ℂ) * Complex.I) * ((a : ℂ) * Complex.I)) θ := by
  have h0 : HasDerivAt (fun t : ℝ => (a * t : ℝ)) a θ := by
    simpa using (hasDerivAt_id θ).const_mul a
  have h1 : HasDerivAt (fun t : ℝ => ((a * t : ℝ) : ℂ)) (a : ℂ) θ :=
    (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt θ h0
  have h2 : HasDerivAt (fun t : ℝ => (((a * t : ℝ) : ℂ) * Complex.I))
      ((a : ℂ) * Complex.I) θ := h1.mul_const Complex.I
  exact h2.cexp

lemma m9pi_hasDerivAt_devInvDerivAngle (β θ : ℝ) (w : ℂ) :
    HasDerivAt (fun t : ℝ => m9pi_devInvDerivAngle β t w)
      (((β + 1) / (2 * β) : ℝ) •
          (Complex.exp (((1 - β) * θ : ℂ) * Complex.I) * (((1 - β : ℝ) : ℂ) * Complex.I) * w) +
        ((β - 1) / (2 * β) : ℝ) •
          (Complex.exp (((1 + β) * θ : ℂ) * Complex.I) *
            (((1 + β : ℝ) : ℂ) * Complex.I) * starRingEnd ℂ w)) θ := by
  have h1 := (m9pi_hasDerivAt_cexp_real_mul_I (1 - β) θ).mul_const w
  have h2 := (m9pi_hasDerivAt_cexp_real_mul_I (1 + β) θ).mul_const (starRingEnd ℂ w)
  have h1' : HasDerivAt (fun t : ℝ =>
      ((β + 1) / (2 * β) : ℝ) • (Complex.exp (((1 - β) * t : ℂ) * Complex.I) * w))
      (((β + 1) / (2 * β) : ℝ) •
        (Complex.exp (((1 - β) * θ : ℂ) * Complex.I) * (((1 - β : ℝ) : ℂ) * Complex.I) * w)) θ := by
    simpa [Pi.smul_def] using h1.const_smul ((β + 1) / (2 * β) : ℝ)
  have h2' : HasDerivAt (fun t : ℝ =>
      ((β - 1) / (2 * β) : ℝ) • (Complex.exp (((1 + β) * t : ℂ) * Complex.I) *
        starRingEnd ℂ w))
      (((β - 1) / (2 * β) : ℝ) •
        (Complex.exp (((1 + β) * θ : ℂ) * Complex.I) *
          (((1 + β : ℝ) : ℂ) * Complex.I) * starRingEnd ℂ w)) θ := by
    simpa [Pi.smul_def] using h2.const_smul ((β - 1) / (2 * β) : ℝ)
  have hsum := h1'.add h2'
  convert hsum using 1
  · funext t
    simp [m9pi_devInvDerivAngle, Pi.add_apply, Complex.real_smul]

lemma m9pi_devInvDerivAngle_deriv_eq {β : ℝ} (hβ : β ≠ 0) (θ : ℝ) (w : ℂ) :
    (((β + 1) / (2 * β) : ℝ) •
        (Complex.exp (((1 - β) * θ : ℂ) * Complex.I) * (((1 - β : ℝ) : ℂ) * Complex.I) * w) +
      ((β - 1) / (2 * β) : ℝ) •
        (Complex.exp (((1 + β) * θ : ℂ) * Complex.I) *
          (((1 + β : ℝ) : ℂ) * Complex.I) * starRingEnd ℂ w)) =
      ((β - β⁻¹) *
          (Complex.exp (-((β * θ : ℝ) : ℂ) * Complex.I) * w).im : ℝ) •
        Complex.exp ((θ : ℂ) * Complex.I) := by
  set E : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set F : ℂ := Complex.exp (((β * θ : ℝ) : ℂ) * Complex.I)
  set G : ℂ := Complex.exp (-((β * θ : ℝ) : ℂ) * Complex.I)
  set Z : ℂ := G * w
  have hFG : F * G = 1 := by
    simp only [F, G]
    rw [← Complex.exp_add]
    have hsum : ((β * θ : ℝ) : ℂ) * Complex.I + -((β * θ : ℝ) : ℂ) * Complex.I = 0 := by ring
    rw [hsum, Complex.exp_zero]
  have hGF : G * F = 1 := by rw [mul_comm, hFG]
  have hF0 : F ≠ 0 := Complex.exp_ne_zero _
  have hG0 : G ≠ 0 := Complex.exp_ne_zero _
  have hw : w = F * Z := by
    simp only [Z]
    rw [← mul_assoc, hFG, one_mul]
  have hconjZ : starRingEnd ℂ Z = F * starRingEnd ℂ w := by
    simp only [Z, F, map_mul]
    rw [← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal]
  have hcw : starRingEnd ℂ w = G * starRingEnd ℂ Z := by
    calc starRingEnd ℂ w = (G * F) * starRingEnd ℂ w := by rw [hGF, one_mul]
      _ = G * (F * starRingEnd ℂ w) := by rw [mul_assoc]
      _ = G * starRingEnd ℂ Z := by rw [← hconjZ]
  have hE1 : Complex.exp (((1 - β) * θ : ℂ) * Complex.I) = E * G := by
    simp only [E, G]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hE2 : Complex.exp (((1 + β) * θ : ℂ) * Complex.I) = E * F := by
    simp only [E, F]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hE1, hE2, hcw, hw]
  have hGinv : G = F⁻¹ := by
    calc G = 1 * G := by rw [one_mul]
      _ = (F⁻¹ * F) * G := by rw [inv_mul_cancel₀ hF0]
      _ = F⁻¹ * (F * G) := by ring
      _ = F⁻¹ := by rw [hFG, mul_one]
  have hsimp : (((β + 1) / (2 * β) : ℝ) •
        (E * G * (((1 - β : ℝ) : ℂ) * Complex.I) * (F * Z)) +
      ((β - 1) / (2 * β) : ℝ) •
        (E * F * (((1 + β : ℝ) : ℂ) * Complex.I) * (G * starRingEnd ℂ Z))) =
      E * ((((β + 1) / (2 * β) : ℝ) •
          ((((1 - β : ℝ) : ℂ) * Complex.I) * Z)) +
        ((β - 1) / (2 * β) : ℝ) •
          ((((1 + β : ℝ) : ℂ) * Complex.I) * starRingEnd ℂ Z)) := by
    simp only [Complex.real_smul]
    rw [hGinv]
    field_simp [hF0]
  rw [hsimp]
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hreal : ((β - β⁻¹) * Z.im : ℝ) • E = E * (((β - β⁻¹) * Z.im : ℝ) : ℂ) := by
    rw [Complex.real_smul, mul_comm]
  rw [hreal]
  apply mul_left_cancel₀ hE0
  simp only [Complex.real_smul]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, Complex.smul_re, Complex.smul_im] <;>
    field_simp [hβ] <;> ring

lemma m9pi_hasFDerivAt_devInvDeriv {β : ℝ} (hβ : β ≠ 0) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (w : ℂ) :
    HasFDerivAt (fun y : ℂ => m9pi_devInvDeriv β y w)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (((β - β⁻¹) *
          (Complex.exp (-((β * Complex.arg z : ℝ) : ℂ) * Complex.I) * w).im : ℝ) •
          Complex.exp ((Complex.arg z : ℂ) * Complex.I))).comp (m9pi_argDeriv z)) z := by
  set θ : ℝ := Complex.arg z
  set E : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set F' : ℂ := ((β - β⁻¹) *
      (Complex.exp (-((β * θ : ℝ) : ℂ) * Complex.I) * w).im : ℝ) • E
  have hθ : HasDerivAt (fun t : ℝ => m9pi_devInvDerivAngle β t w) F' θ := by
    have h := m9pi_hasDerivAt_devInvDerivAngle β θ w
    have heq := m9pi_devInvDerivAngle_deriv_eq hβ θ w
    rwa [heq] at h
  have harg : HasFDerivAt Complex.arg (m9pi_argDeriv z) z := m9pi_hasFDerivAt_arg_eq hz
  have hcomp := hθ.hasFDerivAt.comp z harg
  have hfun : (fun y : ℂ => m9pi_devInvDeriv β y w) =
      (fun t : ℝ => m9pi_devInvDerivAngle β t w) ∘ Complex.arg := by
    funext y
    rfl
  rw [hfun]
  convert hcomp using 1

lemma m9pi_divergence_devInvDeriv_eq_zero {β : ℝ} (hβ : β ≠ 0) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (w : ℂ) :
    fderiv ℝ (fun y : ℂ => (m9pi_devInvDeriv β y w).re) z (1 : ℂ) +
      fderiv ℝ (fun y : ℂ => (m9pi_devInvDeriv β y w).im) z Complex.I = 0 := by
  set θ : ℝ := Complex.arg z
  set E : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set c : ℝ := (β - β⁻¹) *
      (Complex.exp (-((β * θ : ℝ) : ℂ) * Complex.I) * w).im
  set F' : ℂ := c • E
  have hF := m9pi_hasFDerivAt_devInvDeriv hβ hz w
  set L : ℂ →L[ℝ] ℂ :=
    ((ContinuousLinearMap.toSpanSingleton ℝ F').comp (m9pi_argDeriv z))
  have hL : HasFDerivAt (fun y : ℂ => m9pi_devInvDeriv β y w) L z := by
    convert hF using 1
  have hre := (Complex.reCLM.hasFDerivAt.comp z hL).fderiv
  have him := (Complex.imCLM.hasFDerivAt.comp z hL).fderiv
  have hre_apply : fderiv ℝ (fun y : ℂ => (m9pi_devInvDeriv β y w).re) z (1 : ℂ) =
      (L (1 : ℂ)).re := by
    change fderiv ℝ (Complex.reCLM ∘ fun y : ℂ => m9pi_devInvDeriv β y w) z (1 : ℂ) = (L 1).re
    rw [hre]
    rfl
  have him_apply : fderiv ℝ (fun y : ℂ => (m9pi_devInvDeriv β y w).im) z Complex.I =
      (L Complex.I).im := by
    change fderiv ℝ (Complex.imCLM ∘ fun y : ℂ => m9pi_devInvDeriv β y w) z Complex.I = (L Complex.I).im
    rw [him]
    rfl
  rw [hre_apply, him_apply]
  have hL_apply : ∀ v, L v = (m9pi_argDeriv z v) • F' := by
    intro v
    simp [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      Complex.real_smul]
  rw [hL_apply, hL_apply]
  have harg1 : m9pi_argDeriv z (1 : ℂ) = -z.im / Complex.normSq z := by
    simp [m9pi_argDeriv, Complex.inv_im]
  have hargI : m9pi_argDeriv z Complex.I = z.re / Complex.normSq z := by
    simp [m9pi_argDeriv, Complex.inv_re, Complex.inv_im]
  have hF're : F'.re = c * E.re := by simp [F', Complex.real_smul]
  have hF'im : F'.im = c * E.im := by simp [F', Complex.real_smul]
  rw [harg1, hargI]
  simp [hF're, hF'im, Complex.real_smul]
  -- relate z components to E components via z = ‖z‖ * E
  have hzrep : z = (‖z‖ : ℂ) * E := by
    simpa [E, θ] using (Complex.norm_mul_exp_arg_mul_I z).symm
  have hzre : z.re = ‖z‖ * E.re := by
    conv_lhs => rw [hzrep]
    simp [Complex.mul_re]
  have hzim : z.im = ‖z‖ * E.im := by
    conv_lhs => rw [hzrep]
    simp [Complex.mul_im]
  have hnormSq_eq : Complex.normSq z = ‖z‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
  have hzne : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hrn : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  rw [hzre, hzim, hnormSq_eq]
  field_simp [hrn.ne']
  ring

lemma devDerivInv_eq_m9pi_devInvDeriv {t : ℝ} (ht : t ≠ 0) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) (z : ℂ) :
    devDerivInv t w z = m9pi_devInvDeriv t w z := by
  rw [m9pi_devInvDeriv_eq_polar ht]
  let θ : ℝ := Complex.arg w
  let E : ℂ := Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I)
  let Z : ℂ := E⁻¹ * z
  have hZexp : Z = Complex.exp (-((t * θ : ℝ) : ℂ) * Complex.I) * z := by
    dsimp [Z, E]
    simp only [neg_mul]
    rw [Complex.exp_neg]
  rw [← hZexp]
  have hdevelop : developLog t w = (‖w‖ : ℂ) * E := by
    rw [← develop_eq_developLog t hw]
    dsimp [E, θ]
    rfl
  have hZ : (developLog t w)⁻¹ * z = ((‖w‖⁻¹ : ℝ) : ℂ) * Z := by
    rw [hdevelop, mul_inv_rev]
    dsimp [Z]
    rw [Complex.ofReal_inv]
    ring
  simp only [devDerivInv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  rw [devLinInv_apply, hZ]
  have hwrep : w = (‖w‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [θ]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm
  conv_lhs =>
    lhs
    rw [hwrep]
  have hre : (((‖w‖⁻¹ : ℝ) : ℂ) * Z).re = ‖w‖⁻¹ * Z.re := by simp
  have him : (((‖w‖⁻¹ : ℝ) : ℂ) * Z).im = ‖w‖⁻¹ * Z.im := by simp
  rw [hre, him]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero hw)
  dsimp [θ] at *
  push_cast
  field_simp [hn, ht]

end ConicalKahler.Sobolev


namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

lemma norm_devLin_le_m7 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : ℂ) :
    ‖devLin t u‖ ≤ ‖u‖ := by
  have hsq : ‖devLin t u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [devLin_apply, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring_nf
    nlinarith [sq_nonneg u.re, sq_nonneg u.im, mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hroot

lemma norm_devLinInv_le_sharp_m7 {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (u : ℂ) :
    ‖devLinInv t u‖ ≤ t⁻¹ * ‖u‖ := by
  have htinv : 1 ≤ t⁻¹ := by
    have h := inv_anti₀ ht0 ht1
    simpa using h
  have htinv0 : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
  have htinv_sq : 1 ≤ (t⁻¹) ^ 2 := by nlinarith
  have hre : u.re * u.re ≤ (t⁻¹) ^ 2 * (u.re * u.re) := by
    simpa only [pow_two, inv_pow, one_mul] using
      (mul_le_mul_of_nonneg_right htinv_sq (sq_nonneg u.re))
  have him : u.im * u.im ≤ (t⁻¹) ^ 2 * (u.im * u.im) := by
    simpa only [pow_two, inv_pow, one_mul] using
      (mul_le_mul_of_nonneg_right htinv_sq (sq_nonneg u.im))
  have hsq : ‖devLinInv t u‖ ^ 2 ≤ (t⁻¹ * ‖u‖) ^ 2 := by
    rw [devLinInv_apply, Complex.sq_norm, mul_pow, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      div_eq_mul_inv]
    ring_nf at hre him ⊢
    nlinarith
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg htinv0 (norm_nonneg _))] at hroot

end ConicalKahler.Sobolev


namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

lemma norm_devDeriv_le_sharp_m7 {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) (z : ℂ) :
    ‖devDeriv t w z‖ ≤ ‖z‖ := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hlognorm : ‖developLog t w‖ = ‖w‖ := by
    rw [← develop_eq_developLog t hw, develop_norm]
  calc
    ‖devDeriv t w z‖ = ‖w‖ * ‖devLin t (w⁻¹ * z)‖ := by
      simp only [devDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
      rw [norm_mul, hlognorm]
    _ ≤ ‖w‖ * ‖w⁻¹ * z‖ :=
      mul_le_mul_of_nonneg_left (norm_devLin_le_m7 ht0.le ht1 _) (norm_nonneg _)
    _ = ‖z‖ := by
      rw [norm_mul, norm_inv]
      have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      field_simp [hn]

lemma norm_devDerivInv_le_sharp_m7 {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) (z : ℂ) :
    ‖devDerivInv t w z‖ ≤ t⁻¹ * ‖z‖ := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hlognorm : ‖developLog t w‖ = ‖w‖ := by
    rw [← develop_eq_developLog t hw, develop_norm]
  calc
    ‖devDerivInv t w z‖ = ‖w‖ * ‖devLinInv t ((developLog t w)⁻¹ * z)‖ := by
      simp only [devDerivInv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
        norm_mul]
    _ ≤ ‖w‖ * (t⁻¹ * ‖(developLog t w)⁻¹ * z‖) :=
      mul_le_mul_of_nonneg_left (norm_devLinInv_le_sharp_m7 ht0 ht1 _) (norm_nonneg _)
    _ = t⁻¹ * ‖z‖ := by
      rw [norm_mul, norm_inv, hlognorm]
      have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      field_simp [hn]
      <;> ring

lemma devDeriv_apply_self_m7 {t : ℝ} {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    devDeriv t w w = develop t w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  simp only [devDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  change developLog t w * devLin t (w⁻¹ * w) = develop t w
  rw [inv_mul_cancel₀ hw0]
  have hone : devLin t 1 = 1 := by
    apply Complex.ext <;> simp [devLin_apply]
  rw [hone, mul_one]
  exact (develop_eq_developLog t hw).symm

lemma devDeriv_apply_I_mul_self_m7 {t : ℝ} {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    devDeriv t w (Complex.I * w) = (t : ℂ) * (Complex.I * develop t w) := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  simp only [devDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  change developLog t w * devLin t (w⁻¹ * (Complex.I * w)) =
    (t : ℂ) * (Complex.I * develop t w)
  have hq : w⁻¹ * (Complex.I * w) = Complex.I := by
    field_simp [hw0]
  have hlin : devLin t Complex.I = (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [devLin_apply]
  rw [hq, hlin, ← develop_eq_developLog t hw]
  ring

end ConicalKahler.Sobolev


namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

lemma norm_flattenDeriv_sq_m7 {β : κ → ConeAngle} {b : κ}
    (y z : RealConeModel κ ι) :
    ‖flattenDeriv β b y z‖ ^ 2 =
      (∑ a : {a : κ // a ≠ b}, ‖z.cone a.1‖ ^ 2) +
        ((∑ i : ι, z.eucl i ^ 2) +
          ‖devDeriv (β b).beta (y.cone b) (z.cone b)‖ ^ 2) := by
  have hcomplex :
      (devDeriv (β b).beta (y.cone b) (z.cone b)).re ^ 2 +
          (devDeriv (β b).beta (y.cone b) (z.cone b)).im ^ 2 =
        ‖devDeriv (β b).beta (y.cone b) (z.cone b)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [RealConeModel.norm_sq_eq]
  simp only [flattenDeriv_cone]
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [flattenDeriv_eucl_inl, flattenDeriv_eucl_inr_zero, flattenDeriv_eucl_inr_one]
  rw [hcomplex]

lemma norm_sq_split_b_m7 {b : κ} (z : RealConeModel κ ι) :
    ‖z‖ ^ 2 = ‖z.cone b‖ ^ 2 +
      ((∑ a : {a : κ // a ≠ b}, ‖z.cone a.1‖ ^ 2) + ∑ i : ι, z.eucl i ^ 2) := by
  rw [RealConeModel.norm_sq_eq, sum_split_ne b (fun a => ‖z.cone a‖ ^ 2)]
  ring

lemma norm_flattenDeriv_le_sharp_m7 {β : κ → ConeAngle} {b : κ}
    (hb : (β b).beta ≤ 1) {y : RealConeModel κ ι}
    (hy : y.cone b ∈ Complex.slitPlane) (z : RealConeModel κ ι) :
    ‖flattenDeriv β b y z‖ ≤ ‖z‖ := by
  have hdev := norm_devDeriv_le_sharp_m7 (β b).pos hb hy (z.cone b)
  have hdevsq := pow_le_pow_left₀ (norm_nonneg _) hdev 2
  have hsq : ‖flattenDeriv β b y z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_flattenDeriv_sq_m7, norm_sq_split_b_m7]
    nlinarith
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hroot

end ConicalKahler.Sobolev


namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

lemma norm_flattenInvDeriv_sq_m7 {β : κ → ConeAngle} {b : κ}
    (y : RealConeModel κ ι) (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    ‖flattenInvDeriv β b y z‖ ^ 2 =
      ‖devDerivInv (β b).beta (y.cone b) (targetPlane (κ := κ) (ι := ι) b z)‖ ^ 2 +
        ((∑ a : {a : κ // a ≠ b}, ‖z.cone a‖ ^ 2) +
          ∑ i : ι, z.eucl (Sum.inl i) ^ 2) := by
  have hcones : (∑ a : κ, ‖(flattenInvDeriv β b y z).cone a‖ ^ 2) =
      ‖devDerivInv (β b).beta (y.cone b) (targetPlane (κ := κ) (ι := ι) b z)‖ ^ 2 +
        ∑ a : {a : κ // a ≠ b}, ‖z.cone a‖ ^ 2 := by
    rw [sum_split_ne b (fun a => ‖(flattenInvDeriv β b y z).cone a‖ ^ 2)]
    rw [flattenInvDeriv_cone_b]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [flattenInvDeriv_cone_ne β b y z a.2]
  have heucl : (∑ i : ι, (flattenInvDeriv β b y z).eucl i ^ 2) =
      ∑ i : ι, z.eucl (Sum.inl i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [flattenInvDeriv_eucl]
  rw [RealConeModel.norm_sq_eq, hcones, heucl]
  ring

lemma norm_sq_targetPlane_split_m7 {b : κ}
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    ‖z‖ ^ 2 = ‖targetPlane (κ := κ) (ι := ι) b z‖ ^ 2 +
      ((∑ a : {a : κ // a ≠ b}, ‖z.cone a‖ ^ 2) +
        ∑ i : ι, z.eucl (Sum.inl i) ^ 2) := by
  rw [RealConeModel.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
    targetPlane_norm_sq]
  ring

lemma norm_flattenInvDeriv_le_sharp_m7 {β : κ → ConeAngle} {b : κ}
    (hb : (β b).beta ≤ 1) {y : RealConeModel κ ι}
    (hy : y.cone b ∈ Complex.slitPlane)
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    ‖flattenInvDeriv β b y z‖ ≤ (β b).beta⁻¹ * ‖z‖ := by
  let R : ℝ := (∑ a : {a : κ // a ≠ b}, ‖z.cone a‖ ^ 2) +
    ∑ i : ι, z.eucl (Sum.inl i) ^ 2
  let T : ℝ := ‖targetPlane (κ := κ) (ι := ι) b z‖ ^ 2
  let D : ℝ := ‖devDerivInv (β b).beta (y.cone b)
    (targetPlane (κ := κ) (ι := ι) b z)‖ ^ 2
  have hR : 0 ≤ R := by
    dsimp [R]
    positivity
  have htinv : 1 ≤ (β b).beta⁻¹ := by
    have h := inv_anti₀ (β b).pos hb
    simpa using h
  have htinv_sq : 1 ≤ ((β b).beta⁻¹) ^ 2 := by
    have hi : 0 ≤ (β b).beta⁻¹ := inv_nonneg.mpr (β b).pos.le
    nlinarith
  have hRle : R ≤ ((β b).beta⁻¹) ^ 2 * R := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right htinv_sq hR
  have htarget : ‖z‖ ^ 2 = T + R := norm_sq_targetPlane_split_m7 z
  have houtput : ‖flattenInvDeriv β b y z‖ ^ 2 = D + R :=
    norm_flattenInvDeriv_sq_m7 y z
  have hdev := norm_devDerivInv_le_sharp_m7 (β b).pos hb hy
    (targetPlane (κ := κ) (ι := ι) b z)
  have hdevsq : D ≤ ((β b).beta⁻¹ * ‖targetPlane (κ := κ) (ι := ι) b z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdev 2
  have hdevsq' : D ≤ ((β b).beta⁻¹) ^ 2 * T := by
    calc
      D ≤ ((β b).beta⁻¹ * ‖targetPlane (κ := κ) (ι := ι) b z‖) ^ 2 := hdevsq
      _ = ((β b).beta⁻¹) ^ 2 * T := by dsimp [T]; ring
  have hsq : ‖flattenInvDeriv β b y z‖ ^ 2 ≤ ((β b).beta⁻¹ * ‖z‖) ^ 2 := by
    rw [houtput, mul_pow, htarget]
    calc
      D + R ≤ ((β b).beta⁻¹) ^ 2 * T + R := add_le_add hdevsq' le_rfl
      _ ≤ ((β b).beta⁻¹) ^ 2 * T + ((β b).beta⁻¹) ^ 2 * R :=
        add_le_add le_rfl hRle
      _ = ((β b).beta⁻¹) ^ 2 * (T + R) := by ring
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (β b).pos.le) (norm_nonneg _))] at hroot

end ConicalKahler.Sobolev


namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma flatMapE_eq_swarmPhi_m7 (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) :
    flatMapE β b e e' = swarmPhi e β b e' := rfl

lemma flatMapEInv_eq_swarmPsi_m7 (β : κ → ConeAngle) (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) :
    flatMapEInv β b e e' = swarmPsi e β b e' := by
  funext z
  rfl

lemma fderiv_swarmPhi_eq_flatMapEDeriv_m7 {β : κ → ConeAngle} {b : κ}
    {e : RealConeIndex κ ι ≃ Fin d}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d} {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    fderiv ℝ (swarmPhi e β b e') x = flatMapEDeriv β b e e' x := by
  change fderiv ℝ (flatMapE β b e e') x = _
  exact (hasFDerivAt_flatMapE β b e e' hx).fderiv

lemma norm_flatMapEDeriv_apply_le_sharp_m7 {β : κ → ConeAngle} {b : κ}
    (hb : (β b).beta ≤ 1) (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) (v : 𝔼) :
    ‖flatMapEDeriv β b e e' x v‖ ≤ ‖v‖ := by
  change ‖(coordIso e') (flattenDeriv β b ((coordIso e).symm x) ((coordIso e).symm v))‖ ≤ ‖v‖
  rw [(coordIso e').norm_map]
  calc
    ‖flattenDeriv β b ((coordIso e).symm x) ((coordIso e).symm v)‖ ≤
        ‖(coordIso e).symm v‖ := norm_flattenDeriv_le_sharp_m7 hb hx _
    _ = ‖v‖ := (coordIso e).symm.norm_map v

lemma norm_flatMapEDeriv_le_sharp_m7 {β : κ → ConeAngle} {b : κ}
    (hb : (β b).beta ≤ 1) (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    ‖flatMapEDeriv β b e e' x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa using norm_flatMapEDeriv_apply_le_sharp_m7 hb e e' hx v

lemma norm_fderiv_swarmPhi_le_one_m7 {β : κ → ConeAngle} {b : κ}
    (hb : (β b).beta ≤ 1) {e : RealConeIndex κ ι ≃ Fin d}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d} {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    ‖fderiv ℝ (swarmPhi e β b e') x‖ ≤ 1 := by
  rw [fderiv_swarmPhi_eq_flatMapEDeriv_m7 hx]
  exact norm_flatMapEDeriv_le_sharp_m7 hb e e' hx

lemma abs_det_fderiv_swarmPhi_m7 {β : κ → ConeAngle} {b : κ}
    (hb : (β b).beta ≤ 1) {e : RealConeIndex κ ι ≃ Fin d}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d} {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    |(fderiv ℝ (swarmPhi e β b e') x).det| = (β b).beta := by
  rw [fderiv_swarmPhi_eq_flatMapEDeriv_m7 hx]
  exact abs_det_flatMapEDeriv β b hb e e' hx

lemma norm_flatMapEInvDeriv_apply_le_sharp_m7 {β : κ → ConeAngle} {b : κ}
    (hb : (β b).beta ≤ 1) (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) (v : 𝔼) :
    ‖flatMapEInvDeriv β b e e' x v‖ ≤ (β b).beta⁻¹ * ‖v‖ := by
  change ‖(coordIso e) (flattenInvDeriv β b ((coordIso e).symm x) ((coordIso e').symm v))‖ ≤ _
  rw [(coordIso e).norm_map]
  calc
    ‖flattenInvDeriv β b ((coordIso e).symm x) ((coordIso e').symm v)‖ ≤
        (β b).beta⁻¹ * ‖(coordIso e').symm v‖ := norm_flattenInvDeriv_le_sharp_m7 hb hx _
    _ = (β b).beta⁻¹ * ‖v‖ := by rw [(coordIso e').symm.norm_map]

lemma norm_flatMapEInvDeriv_le_sharp_m7 {β : κ → ConeAngle} {b : κ}
    (hb : (β b).beta ≤ 1) (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    ‖flatMapEInvDeriv β b e e' x‖ ≤ (β b).beta⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (β b).pos.le)
  intro v
  simpa using norm_flatMapEInvDeriv_apply_le_sharp_m7 hb e e' hx v

lemma fderiv_swarmPsi_swarmPhi_eq_m7 {β : κ → ConeAngle} {b : κ}
    (hb : (β b).beta ≤ 1) {e : RealConeIndex κ ι ≃ Fin d}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d} {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    fderiv ℝ (swarmPsi e β b e') (swarmPhi e β b e' x) =
      flatMapEInvDeriv β b e e' x := by
  rw [← flatMapEInv_eq_swarmPsi_m7 β b e e', ← flatMapE_eq_swarmPhi_m7 β b e e']
  exact fderiv_flatMapEInv_flatMapE β b hb e e'
    (Ω := flatDomainE (κ := κ) (ι := ι) e b) (isOpen_flatDomainE e b)
    (fun _ h => h) hx

lemma norm_fderiv_swarmPsi_swarmPhi_le_m7 {β : κ → ConeAngle} {b : κ}
    (hb : (β b).beta ≤ 1) {e : RealConeIndex κ ι ≃ Fin d}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d} {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    ‖fderiv ℝ (swarmPsi e β b e') (swarmPhi e β b e' x)‖ ≤ (β b).beta⁻¹ := by
  rw [fderiv_swarmPsi_swarmPhi_eq_m7 hb hx]
  exact norm_flatMapEInvDeriv_le_sharp_m7 hb e e' hx

end ConicalKahler.Sobolev


namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

lemma adjoint_mulCLM_m7 (a : ℂ) :
    (ContinuousLinearMap.mul ℝ ℂ a).adjoint = ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ a) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff
    (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ a)) (ContinuousLinearMap.mul ℝ ℂ a)).mpr ?_
  intro x y
  simp only [ContinuousLinearMap.mul_apply', Complex.inner, map_mul, Complex.conj_conj]
  congr 1
  ring

lemma adjoint_devLin_m7 (t : ℝ) : (devLin t).adjoint = devLin t := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (devLin t) (devLin t)).mpr ?_
  intro x y
  simp only [devLin_apply, Complex.inner, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.neg_re, Complex.neg_im]
  ring

lemma adjoint_devDeriv_apply_m7 (t : ℝ) (w z : ℂ) :
    (devDeriv t w).adjoint z =
      (starRingEnd ℂ (w⁻¹)) * devLin t ((starRingEnd ℂ (developLog t w)) * z) := by
  rw [devDeriv, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_mulCLM_m7, adjoint_devLin_m7, adjoint_mulCLM_m7]
  rfl

lemma inner_conj_mul_conj_mul_m7 (E z y : ℂ) :
    ⟪(starRingEnd ℂ E) * z, (starRingEnd ℂ E) * y⟫_ℝ =
      Complex.normSq E * ⟪z, y⟫_ℝ := by
  simp only [Complex.inner, map_mul, Complex.conj_conj, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

end ConicalKahler.Sobolev


namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

lemma paperConeBilin_devLin_conj_m7 {t : ℝ} (ht : t ≠ 0) {w E : ℂ}
    (hw : w ≠ 0) (hE : Complex.normSq E = Complex.normSq w) (z y : ℂ) :
    paperConeBilin t⁻¹ w
        ((starRingEnd ℂ (w⁻¹)) * devLin t ((starRingEnd ℂ E) * z))
        ((starRingEnd ℂ (w⁻¹)) * devLin t ((starRingEnd ℂ E) * y)) = ⟪z, y⟫_ℝ := by
  have hwconj : (starRingEnd ℂ w) * (starRingEnd ℂ (w⁻¹)) = 1 := by
    simp [hw]
  have hleft : (starRingEnd ℂ w) *
      ((starRingEnd ℂ (w⁻¹)) * devLin t ((starRingEnd ℂ E) * z)) =
      devLin t ((starRingEnd ℂ E) * z) := by
    rw [← mul_assoc, hwconj, one_mul]
  have hright : (starRingEnd ℂ w) *
      ((starRingEnd ℂ (w⁻¹)) * devLin t ((starRingEnd ℂ E) * y)) =
      devLin t ((starRingEnd ℂ E) * y) := by
    rw [← mul_assoc, hwconj, one_mul]
  rw [paperConeBilin, hleft, hright]
  have hre (q : ℂ) : (devLin t q).re = q.re := by
    simp [devLin_apply]
  have him (q : ℂ) : (devLin t q).im = t * q.im := by
    simp [devLin_apply]
  simp only [hre, him]
  have htcancel : (t⁻¹) ^ 2 *
      ((t * ((starRingEnd ℂ E) * z).im) * (t * ((starRingEnd ℂ E) * y).im)) =
      ((starRingEnd ℂ E) * z).im * ((starRingEnd ℂ E) * y).im := by
    field_simp [ht]
    <;> ring
  rw [htcancel]
  have hnumerator :
      ((starRingEnd ℂ E) * z).re * ((starRingEnd ℂ E) * y).re +
          ((starRingEnd ℂ E) * z).im * ((starRingEnd ℂ E) * y).im =
        Complex.normSq E * ⟪z, y⟫_ℝ := by
    rw [← inner_conj_mul_conj_mul_m7 E z y]
    simp only [Complex.inner, map_mul, Complex.conj_conj, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hnumerator, hE]
  have hwn : Complex.normSq w ≠ 0 := Complex.normSq_eq_zero.not.mpr hw
  field_simp [hwn]

lemma paperConeBilin_adjoint_devDeriv_m7 {t : ℝ} (ht : t ≠ 0) {w : ℂ}
    (hw : w ≠ 0) (hE : Complex.normSq (developLog t w) = Complex.normSq w) (z y : ℂ) :
    paperConeBilin t⁻¹ w ((devDeriv t w).adjoint z) ((devDeriv t w).adjoint y) =
      ⟪z, y⟫_ℝ := by
  rw [adjoint_devDeriv_apply_m7, adjoint_devDeriv_apply_m7]
  exact paperConeBilin_devLin_conj_m7 ht hw hE z y

lemma inner_coneInvFactor_adjoint_devDeriv_m7 {t : ℝ} (ht : t ≠ 0) {w : ℂ}
    (hw : w ≠ 0) (hE : Complex.normSq (developLog t w) = Complex.normSq w) (z y : ℂ) :
    ⟪coneInvFactor t w ((devDeriv t w).adjoint z), (devDeriv t w).adjoint y⟫_ℝ =
      ⟪z, y⟫_ℝ := by
  rw [inner_coneInvFactor]
  exact paperConeBilin_adjoint_devDeriv_m7 ht hw hE z y

end ConicalKahler.Sobolev


namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

/-- The explicit Hilbert adjoint of `flattenDeriv`. -/
noncomputable def flattenAdjDeriv (β : κ → ConeAngle) (b : κ) (y : RealConeModel κ ι) :
    RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) →L[ℝ] RealConeModel κ ι :=
  LinearMap.toContinuousLinearMap
  { toFun := fun z =>
      ofCones (fun a => if h : a = b then
        (devDeriv (β b).beta (y.cone b)).adjoint (targetPlane (κ := κ) (ι := ι) b z)
      else z.cone ⟨a, h⟩)
      (fun i => z.eucl (Sum.inl i))
    map_add' := by
      intro z w
      apply RealConeModel.ext_cone_eucl
      · intro a
        by_cases ha : a = b
        · subst a
          simp only [RealConeModel.cone_ofCones, RealConeModel.cone_add, ↓reduceDIte]
          rw [targetPlane_add, map_add]
        · simp [ha]
      · intro i
        simp
    map_smul' := by
      intro r z
      apply RealConeModel.ext_cone_eucl
      · intro a
        by_cases ha : a = b
        · subst a
          simp only [RealConeModel.cone_ofCones, RealConeModel.cone_smul, ↓reduceDIte]
          rw [targetPlane_smul]
          simpa only [Complex.real_smul, RingHom.id_apply] using
            (devDeriv (β b).beta (y.cone b)).adjoint.map_smul r
              (targetPlane (κ := κ) (ι := ι) b z)
        · simp [ha, Complex.real_smul]
      · intro i
        simp [RealConeModel.eucl_smul] }

@[simp] lemma flattenAdjDeriv_cone_b_m7 {β : κ → ConeAngle} {b : κ}
    (y : RealConeModel κ ι) (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    (flattenAdjDeriv β b y z).cone b =
      (devDeriv (β b).beta (y.cone b)).adjoint (targetPlane (κ := κ) (ι := ι) b z) := by
  simp [flattenAdjDeriv]

lemma flattenAdjDeriv_cone_ne_m7 {β : κ → ConeAngle} {b : κ}
    (y : RealConeModel κ ι) (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2))
    {a : κ} (ha : a ≠ b) :
    (flattenAdjDeriv β b y z).cone a = z.cone ⟨a, ha⟩ := by
  simp [flattenAdjDeriv, ha]

@[simp] lemma flattenAdjDeriv_eucl_m7 {β : κ → ConeAngle} {b : κ}
    (y : RealConeModel κ ι) (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) (i : ι) :
    (flattenAdjDeriv β b y z).eucl i = z.eucl (Sum.inl i) := by
  simp [flattenAdjDeriv]

end ConicalKahler.Sobolev


namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

lemma adjoint_flattenDeriv_m7 {β : κ → ConeAngle} {b : κ} (y : RealConeModel κ ι) :
    (flattenDeriv β b y).adjoint = flattenAdjDeriv β b y := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (flattenAdjDeriv β b y)
    (flattenDeriv β b y)).mpr ?_
  intro z v
  have hsum :
      (∑ a : {a : κ // a ≠ b},
        ⟪(flattenAdjDeriv β b y z).cone a.1, v.cone a.1⟫_ℝ) =
      ∑ a : {a : κ // a ≠ b}, ⟪z.cone a, v.cone a.1⟫_ℝ := by
    apply Finset.sum_congr rfl
    intro a _
    rw [flattenAdjDeriv_cone_ne_m7 y z a.2]
  have hpair :
      z.eucl (Sum.inr (0 : Fin 2)) *
          (devDeriv (β b).beta (y.cone b) (v.cone b)).re +
        z.eucl (Sum.inr (1 : Fin 2)) *
          (devDeriv (β b).beta (y.cone b) (v.cone b)).im =
      ⟪targetPlane (κ := κ) (ι := ι) b z,
        devDeriv (β b).beta (y.cone b) (v.cone b)⟫_ℝ := by
    simp only [targetPlane, Complex.inner, map_mul, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.mul_im]
    ring
  rw [inner_eq_cone_eucl, inner_eq_cone_eucl]
  rw [sum_split_ne b (fun a => ⟪(flattenAdjDeriv β b y z).cone a, v.cone a⟫_ℝ)]
  rw [flattenAdjDeriv_cone_b_m7, hsum]
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [flattenDeriv_cone, flattenDeriv_eucl_inl, flattenDeriv_eucl_inr_zero,
    flattenDeriv_eucl_inr_one, flattenAdjDeriv_eucl_m7]
  rw [ContinuousLinearMap.adjoint_inner_left, ← hpair]
  ring

end ConicalKahler.Sobolev


namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

lemma normSq_developLog_m7 {t : ℝ} {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    Complex.normSq (developLog t w) = Complex.normSq w := by
  rw [← develop_eq_developLog t hw, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  rw [develop_norm]

lemma inner_coneInvOp_flatten_adj_m7 {β : κ → ConeAngle} {b : κ}
    {y : RealConeModel κ ι} (hy : y.cone b ∈ Complex.slitPlane)
    (z w : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    ⟪coneInvOp (fun a : {a : κ // a ≠ b} => β a.1) (flatten β b y) z, w⟫_ℝ =
      ⟪coneInvOp β y (flattenAdjDeriv β b y z), flattenAdjDeriv β b y w⟫_ℝ := by
  have hsum :
      (∑ a : {a : κ // a ≠ b}, paperConeBilin (β a.1).beta⁻¹ (y.cone a.1)
        ((flattenAdjDeriv β b y z).cone a.1) ((flattenAdjDeriv β b y w).cone a.1)) =
      ∑ a : {a : κ // a ≠ b}, paperConeBilin (β a.1).beta⁻¹ (y.cone a.1)
        (z.cone a) (w.cone a) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [flattenAdjDeriv_cone_ne_m7 y z a.2, flattenAdjDeriv_cone_ne_m7 y w a.2]
  have hbterm :
      paperConeBilin (β b).beta⁻¹ (y.cone b)
        ((flattenAdjDeriv β b y z).cone b) ((flattenAdjDeriv β b y w).cone b) =
      ⟪targetPlane (κ := κ) (ι := ι) b z, targetPlane (κ := κ) (ι := ι) b w⟫_ℝ := by
    rw [flattenAdjDeriv_cone_b_m7, flattenAdjDeriv_cone_b_m7]
    exact paperConeBilin_adjoint_devDeriv_m7 (β b).pos.ne'
      (Complex.slitPlane_ne_zero hy) (normSq_developLog_m7 hy) _ _
  have hpair :
      z.eucl (Sum.inr (0 : Fin 2)) * w.eucl (Sum.inr (0 : Fin 2)) +
          z.eucl (Sum.inr (1 : Fin 2)) * w.eucl (Sum.inr (1 : Fin 2)) =
        ⟪targetPlane (κ := κ) (ι := ι) b z, targetPlane (κ := κ) (ι := ι) b w⟫_ℝ := by
    simp only [targetPlane, Complex.inner, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.mul_im]
    ring
  rw [inner_coneInvOp, inner_coneInvOp]
  simp only [productConeBilin, invAngles, flatten_cone, flattenAdjDeriv_eucl_m7]
  rw [sum_split_ne b (fun a => paperConeBilin (β a).beta⁻¹ (y.cone a)
    ((flattenAdjDeriv β b y z).cone a) ((flattenAdjDeriv β b y w).cone a))]
  rw [hbterm, hsum]
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, ← hpair]
  ring

end ConicalKahler.Sobolev


namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma adjoint_flatMapEDeriv_apply_m7 {β : κ → ConeAngle} {b : κ}
    (e : RealConeIndex κ ι ≃ Fin d)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) (x ξ : 𝔼) :
    (flatMapEDeriv β b e e' x).adjoint ξ =
      coordIso e (flattenAdjDeriv β b ((coordIso e).symm x) ((coordIso e').symm ξ)) := by
  change (((coordIso e') : _ →L[ℝ] 𝔼).comp
    ((flattenDeriv β b ((coordIso e).symm x)).comp
      ((coordIso e).symm : 𝔼 →L[ℝ] _))).adjoint ξ = _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_flattenDeriv_m7]
  simp only [LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm]
  rfl

lemma inner_coneCoeffA_swarmPhi_m7 {β : κ → ConeAngle} {b : κ}
    {e : RealConeIndex κ ι ≃ Fin d}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d} {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) (ξ η : 𝔼) :
    ⟪coneCoeffA (fun a : {a : κ // a ≠ b} => β a.1) e' (swarmPhi e β b e' x) ξ, η⟫_ℝ =
      ⟪coneCoeffA β e x ((fderiv ℝ (swarmPhi e β b e') x).adjoint ξ),
        (fderiv ℝ (swarmPhi e β b e') x).adjoint η⟫_ℝ := by
  rw [fderiv_swarmPhi_eq_flatMapEDeriv_m7 hx]
  rw [← flatMapE_eq_swarmPhi_m7 β b e e']
  simp only [adjoint_flatMapEDeriv_apply_m7]
  rw [inner_coneCoeffA, inner_coneCoeffA]
  simp only [flatMapE, LinearIsometryEquiv.symm_apply_apply]
  rw [← inner_coneInvOp, ← inner_coneInvOp]
  exact inner_coneInvOp_flatten_adj_m7 hx _ _

end ConicalKahler.Sobolev


namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem fderiv_swarmPhi_facts_m7 [NeZero d] {e : RealConeIndex κ ι ≃ Fin d} {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d} (hb : (β b).beta ≤ 1) {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    |(fderiv ℝ (swarmPhi e β b e') x).det| = (β b).beta ∧
    ‖fderiv ℝ (swarmPhi e β b e') x‖ ≤ 1 ∧
    ‖fderiv ℝ (swarmPsi e β b e') (swarmPhi e β b e' x)‖ ≤ (β b).beta⁻¹ ∧
    ∀ ξ η : 𝔼, ⟪(coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').A (swarmPhi e β b e' x) ξ, η⟫_ℝ =
      ⟪(coneCoeff β e).A x (ContinuousLinearMap.adjoint (fderiv ℝ (swarmPhi e β b e') x) ξ),
        ContinuousLinearMap.adjoint (fderiv ℝ (swarmPhi e β b e') x) η⟫_ℝ := by
  refine ⟨abs_det_fderiv_swarmPhi_m7 hb hx,
    norm_fderiv_swarmPhi_le_one_m7 hb hx,
    norm_fderiv_swarmPsi_swarmPhi_le_m7 hb hx, ?_⟩
  intro ξ η
  exact inner_coneCoeffA_swarmPhi_m7 hx ξ η

end ConicalKahler.Sobolev
