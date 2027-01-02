module

public import ConicalKahler.Schauder.ProductBochnerAux

/-!
# The factorwise Bochner divergence identity and integrated cutoff inequality

For a single cone factor `a` of a product of cones and Euclidean factors we define the
orthonormal-frame quantities

* `p = X_a v`, `q = Y_a v`,
* `A = X_a p`, `B = X_a q`, `C = Y_a q + r_a⁻¹ p`,

where `X_a = ∂_{r_a}` and `Y_a = (β_a r_a)⁻¹ ∂_{θ_a}` are the frame vectors `vfX a` and
`vfY β a`.  The factorwise Hessian block is `H_a = ((A,B),(B,C))`, the factor Laplacian is
`Δ_a v = A + C`, and the flux field is

  `W = (p C - q B) X_a + (q A - p B) Y_a`.

This file proves:

* `factorW_eq_Hfield`: `W = 2 Hfield - Y_a(pq) X_a + X_a(pq) Y_a`;
* `divergence_factorW_eq_quadratic`: `div W = 2 (A C - B²)`;
* `divergence_factorW_eq`: `div W = (Δ_a v)² - |H_a|²`;
* `factorW_coeff_sq_le` and `factorW_g_norm_le`: the pointwise bound
  `|W|_g² ≤ |H_a|² |∇_a v|²`;
* `integrated_cutoff_inequality`: for a smooth cutoff `ψ` supported in the regular part,
  `∫ ψ² |H_a|² ≤ 2 ∫ ψ² (Δ_a v)² + 4 ∫ |∇_a ψ|² |∇_a v|²`.

All identities are on the regular part of an arbitrary product of cones.  The divergence is
the Euclidean model divergence; since the Riemannian volume density is the constant `∏ β_a`,
it agrees with the Riemannian divergence on the regular part.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real ComplexConjugate
open ConicalKahler
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.SwarmM2
open ConicalKahler.Sobolev.SwarmM6
open RealConeModel

namespace ConicalKahler.Sobolev.SwarmM6Factor

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- `p = X_a v = ∂_{r_a} v`. -/
noncomputable def factorP (_β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  dir (vfX a) v y

/-- `q = Y_a v = (β_a r_a)⁻¹ ∂_{θ_a} v`. -/
noncomputable def factorQ (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  dir (vfY β a) v y

/-- `A = X_a p = Hess_a v (X_a, X_a)`. -/
noncomputable def factorA (_β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  dir (vfX a) (dir (vfX a) v) y

/-- `B = X_a q = Hess_a v (X_a, Y_a)`. -/
noncomputable def factorB (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  dir (vfX a) (dir (vfY β a) v) y

/-- `C = Y_a q + r_a⁻¹ p = Hess_a v (Y_a, Y_a)`. -/
noncomputable def factorC (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  dir (vfY β a) (dir (vfY β a) v) y + (‖y.cone a‖)⁻¹ * dir (vfX a) v y

/-- The factor Laplacian `Δ_a v = A + C`. -/
noncomputable def factorLap (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  dir (vfX a) (dir (vfX a) v) y + (‖y.cone a‖)⁻¹ * dir (vfX a) v y +
    dir (vfY β a) (dir (vfY β a) v) y

/-- The squared `g`-norm of the factor gradient `(p, q)`. -/
noncomputable def factorGradSq (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  dir (vfX a) v y ^ 2 + dir (vfY β a) v y ^ 2

/-- The squared `g`-norm of the factor Hessian block `((A,B),(B,C))`. -/
noncomputable def factorHessNormSq (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  factorA β a v y ^ 2 + 2 * factorB β a v y ^ 2 + factorC β a v y ^ 2

/-- The `X_a`-coefficient of the factor flux `W`. -/
noncomputable def factorWX (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  factorP β a v y * factorC β a v y - factorQ β a v y * factorB β a v y

/-- The `Y_a`-coefficient of the factor flux `W`. -/
noncomputable def factorWY (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  factorQ β a v y * factorA β a v y - factorP β a v y * factorB β a v y

/-- The factorwise Bochner flux `W = (pC - qB) X_a + (qA - pB) Y_a`. -/
noncomputable def factorW (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : RealConeModel κ ι :=
  factorWX β a v y • vfX a y + factorWY β a v y • vfY β a y

/-! ### Algebraic relations -/

lemma factorLap_eq_factorA_add_factorC (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    factorLap β a v y = factorA β a v y + factorC β a v y := by
  unfold factorLap factorA factorC
  ring

lemma factorA_add_factorC_eq_lap_fun (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    factorA β a v y + factorC β a v y =
      dir (vfX a) (dir (vfX a) v) y + (‖y.cone a‖)⁻¹ * dir (vfX a) v y +
        dir (vfY β a) (dir (vfY β a) v) y := by
  unfold factorA factorC
  ring

lemma factorLap_eq_D2Op_lap (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    factorLap β a v y = (D2Op.lap a : D2Op β ι).eval v y := by
  unfold factorLap
  exact (SwarmM2.lap_eval_eq β a hv hy).symm

/-- `(Δ_a v)² - |H_a|² = 2 (A C - B²)`. -/
lemma factorLap_sq_sub_hessNormSq (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    factorLap β a v y ^ 2 - factorHessNormSq β a v y =
      2 * (factorA β a v y * factorC β a v y - factorB β a v y ^ 2) := by
  unfold factorLap factorHessNormSq factorA factorC
  ring

lemma factorW_coeff_sq_add (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    factorWX β a v y ^ 2 + factorWY β a v y ^ 2 +
        (factorP β a v y * factorA β a v y + factorQ β a v y * factorB β a v y) ^ 2 +
        (factorP β a v y * factorB β a v y + factorQ β a v y * factorC β a v y) ^ 2 =
      factorHessNormSq β a v y * factorGradSq β a v y := by
  unfold factorWX factorWY factorHessNormSq factorGradSq factorA factorB factorC
    factorP factorQ
  ring

/-- **Pointwise coefficient bound**:
`|W|_coeff² ≤ |H_a|² |∇_a v|²` in the orthonormal frame `(X_a, Y_a)`. -/
lemma factorW_coeff_sq_le (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    factorWX β a v y ^ 2 + factorWY β a v y ^ 2 ≤
      factorHessNormSq β a v y * factorGradSq β a v y := by
  have h := factorW_coeff_sq_add β a v y
  have h1 : 0 ≤ (factorP β a v y * factorA β a v y +
      factorQ β a v y * factorB β a v y) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (factorP β a v y * factorB β a v y +
      factorQ β a v y * factorC β a v y) ^ 2 := sq_nonneg _
  nlinarith

/-- Bilinear evaluation of the cone metric on the frame combination `x X_a + z Y_a`. -/
lemma paperConeBilin_frame_combo (b : ℝ) {w : ℂ} (hw : w ≠ 0) (x z : ℝ) (hb : b ≠ 0) :
    paperConeBilin b w
      (x • (((‖w‖)⁻¹) • w) + z • (((b * ‖w‖)⁻¹) • (Complex.I * w)))
      (x • (((‖w‖)⁻¹) • w) + z • (((b * ‖w‖)⁻¹) • (Complex.I * w))) =
      x ^ 2 + z ^ 2 := by
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hn : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  unfold paperConeBilin
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_mul, Complex.ofReal_inv]
  norm_num
  rw [Complex.normSq_apply] at hn ⊢
  have hden : w.re * w.re + w.im * w.im ≠ 0 := by rw [hn]; positivity
  field_simp [hr.ne', hb, hden]
  ring_nf
  have hw2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by nlinarith [hn]
  rw [hw2]
  field_simp [hr.ne']
  have hsq : (w.re ^ 2 + w.im ^ 2) ^ 2 = ‖w‖ ^ 4 := by rw [hw2]; ring
  nlinarith [hsq]

/-- `productConeMetric` of the factor flux equals the sum of squared frame coefficients. -/
lemma productConeMetric_factorW (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    productConeMetric β y (factorW β a v y) =
      factorWX β a v y ^ 2 + factorWY β a v y ^ 2 := by
  have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr (hy a)
  -- only the `a`-th cone block contributes
  have hsum : productConeMetric β y (factorW β a v y) =
      paperConeMetric (β a).beta (y.cone a) ((factorW β a v y).cone a) := by
    unfold productConeMetric
    rw [Finset.sum_eq_single a]
    · have heucl : (∑ i : ι, (factorW β a v y).eucl i ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have : (factorW β a v y).eucl i = 0 := by
          unfold factorW
          simp [eucl_vfX, eucl_vfY]
        simp [this]
      rw [heucl, add_zero]
    · intro b _ hb
      have hzero : (factorW β a v y).cone b = 0 := by
        unfold factorW
        simp [cone_vfX_of_ne (a := a) (b := b) hb, cone_vfY_of_ne β (a := a) (b := b) hb]
      simp [hzero, paperConeMetric]
    · simp
  rw [hsum]
  have hcone : (factorW β a v y).cone a =
      factorWX β a v y • ((‖y.cone a‖)⁻¹ • y.cone a) +
        factorWY β a v y • ((((β a).beta * ‖y.cone a‖)⁻¹) • (Complex.I * y.cone a)) := by
    unfold factorW
    simp [cone_vfX_self, cone_vfY_self]
  rw [hcone]
  rw [← paperConeBilin_self]
  exact paperConeBilin_frame_combo (β a).beta (hy a) _ _ (β a).pos.ne'

/-- **Pointwise intrinsic bound**: `|W|_g² ≤ |H_a|² |∇_a v|²`. -/
lemma factorW_g_norm_le (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    productConeMetric β y (factorW β a v y) ≤
      factorHessNormSq β a v y * factorGradSq β a v y := by
  rw [productConeMetric_factorW β a hy]
  exact factorW_coeff_sq_le β a v y

/-- The square-root form `|W|_g ≤ |H_a| |∇_a v|`. -/
lemma factorW_g_norm_sqrt_le (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    Real.sqrt (productConeMetric β y (factorW β a v y)) ≤
      Real.sqrt (factorHessNormSq β a v y) * Real.sqrt (factorGradSq β a v y) := by
  have h := factorW_g_norm_le (β := β) (a := a) (v := v) hy
  have h1 : 0 ≤ productConeMetric β y (factorW β a v y) := by
    rw [productConeMetric_factorW (β := β) (a := a) (v := v) hy]; positivity
  calc Real.sqrt (productConeMetric β y (factorW β a v y))
      ≤ Real.sqrt (factorHessNormSq β a v y * factorGradSq β a v y) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (factorHessNormSq β a v y) * Real.sqrt (factorGradSq β a v y) :=
        Real.sqrt_mul (by unfold factorHessNormSq; positivity) _

/-! ### Smoothness of the factor quantities -/

lemma contDiffOn_factorP (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContDiffOn ℝ 2 (factorP β a v) (regularModel κ ι) := by
  unfold factorP
  exact contDiffOn_dir_two_reg hv ((contDiffOn_vfX (ι := ι) a).of_le (by norm_num))

lemma contDiffOn_factorQ (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContDiffOn ℝ 2 (factorQ β a v) (regularModel κ ι) := by
  unfold factorQ
  exact contDiffOn_dir_two_reg hv ((contDiffOn_vfY β a).of_le (by norm_num))

lemma contDiffOn_factorA (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContDiffOn ℝ 1 (factorA β a v) (regularModel κ ι) := by
  unfold factorA
  exact contDiffOn_dir_one_reg (contDiffOn_factorP β a hv)
    ((contDiffOn_vfX (ι := ι) a).of_le (by norm_num))

lemma contDiffOn_factorB (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContDiffOn ℝ 1 (factorB β a v) (regularModel κ ι) := by
  unfold factorB
  exact contDiffOn_dir_one_reg (contDiffOn_factorQ β a hv)
    ((contDiffOn_vfX (ι := ι) a).of_le (by norm_num))

lemma contDiffOn_factorC (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContDiffOn ℝ 1 (factorC β a v) (regularModel κ ι) := by
  unfold factorC
  have hYq : ContDiffOn ℝ 1 (fun z => dir (vfY β a) (dir (vfY β a) v) z) (regularModel κ ι) :=
    contDiffOn_dir_one_reg (contDiffOn_factorQ β a hv)
      ((contDiffOn_vfY β a).of_le (by norm_num))
  have hr : ContDiffOn ℝ 1 (fun z : RealConeModel κ ι => (‖z.cone a‖)⁻¹) (regularModel κ ι) :=
    (contDiffOn_r_inv_two (ι := ι) a).of_le (by norm_num)
  have hp : ContDiffOn ℝ 1 (factorP β a v) (regularModel κ ι) :=
    (contDiffOn_factorP β a hv).of_le (by norm_num)
  exact hYq.add (hr.mul hp)

lemma contDiffOn_factorWX (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContDiffOn ℝ 1 (factorWX β a v) (regularModel κ ι) := by
  unfold factorWX
  have hp : ContDiffOn ℝ 1 (factorP β a v) (regularModel κ ι) :=
    (contDiffOn_factorP β a hv).of_le (by norm_num)
  have hq : ContDiffOn ℝ 1 (factorQ β a v) (regularModel κ ι) :=
    (contDiffOn_factorQ β a hv).of_le (by norm_num)
  exact (hp.mul (contDiffOn_factorC β a hv)).sub (hq.mul (contDiffOn_factorB β a hv))

lemma contDiffOn_factorWY (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContDiffOn ℝ 1 (factorWY β a v) (regularModel κ ι) := by
  unfold factorWY
  have hp : ContDiffOn ℝ 1 (factorP β a v) (regularModel κ ι) :=
    (contDiffOn_factorP β a hv).of_le (by norm_num)
  have hq : ContDiffOn ℝ 1 (factorQ β a v) (regularModel κ ι) :=
    (contDiffOn_factorQ β a hv).of_le (by norm_num)
  exact (hq.mul (contDiffOn_factorA β a hv)).sub (hp.mul (contDiffOn_factorB β a hv))

lemma contDiffOn_factorW (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContDiffOn ℝ 1 (factorW β a v) (regularModel κ ι) := by
  unfold factorW
  exact ((contDiffOn_factorWX β a hv).smul
      ((contDiffOn_vfX (ι := ι) a).of_le (by norm_num))).add
    ((contDiffOn_factorWY β a hv).smul ((contDiffOn_vfY β a).of_le (by norm_num)))

/-! ### The flux and its divergence -/

lemma divergence_congr_eventually {V W : RealConeModel κ ι → RealConeModel κ ι}
    {y : RealConeModel κ ι} (h : V =ᶠ[𝓝 y] W) :
    divergence V y = divergence W y := by
  unfold divergence
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (fun z => V z k) =ᶠ[𝓝 y] fun z => W z k :=
    h.mono fun z hz => congrArg (fun v : RealConeModel κ ι => v k) hz
  rw [hk.fderiv_eq]

lemma divergence_eq_zero_of_eventuallyEq_zero {V : RealConeModel κ ι → RealConeModel κ ι}
    {y : RealConeModel κ ι} (h : V =ᶠ[𝓝 y] 0) :
    divergence V y = 0 := by
  unfold divergence
  apply Finset.sum_eq_zero
  intro k _
  have hk : (fun z => V z k) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
    h.mono fun z hz => by
      have hzk : V z k = 0 := by
        have := congrArg (fun w : RealConeModel κ ι => w k) hz
        simpa using this
      simp [hzk]
  rw [hk.fderiv_eq]
  simp

lemma tsupport_divergence_subset {V : RealConeModel κ ι → RealConeModel κ ι} :
    tsupport (fun y => divergence V y) ⊆ tsupport V := by
  intro y hy
  by_contra hyt
  have hUopen : IsOpen (tsupport V)ᶜ := (isClosed_tsupport V).isOpen_compl
  have hzero_fun : divergence V =ᶠ[𝓝 y] 0 := by
    filter_upwards [hUopen.mem_nhds hyt] with z hz
    apply divergence_eq_zero_of_eventuallyEq_zero
    filter_upwards [hUopen.mem_nhds hz] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  exact (notMem_tsupport_iff_eventuallyEq.mpr hzero_fun) hy

/-- The divergence of `f X_a + g Y_a` in the factor frame. -/
lemma divergence_smul_frame_combo (β : κ → ConeAngle) (a : κ)
    {f g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι)
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    divergence (fun z => f z • vfX a z + g z • vfY β a z) y =
      f y * (‖y.cone a‖)⁻¹ + dir (vfX a) f y + dir (vfY β a) g y := by
  have hdivA : divergence (fun z => f z • vfX a z) y =
      f y * (‖y.cone a‖)⁻¹ + dir (vfX a) f y := by
    have hXcoord : ∀ k : RealConeIndex κ ι,
        DifferentiableAt ℝ (fun z => (vfX a z) k) y :=
      fun k => differentiableAt_apply_field (vfX a) (differentiableAt_vfX a hy) k
    have h := divergence_smul_field hf hXcoord
    have hdivX := divergence_vfX (ι := ι) a hy
    rw [hdivX] at h
    simpa [dir] using h
  have hdivB : divergence (fun z => g z • vfY β a z) y = dir (vfY β a) g y := by
    have hYcoord : ∀ k : RealConeIndex κ ι,
        DifferentiableAt ℝ (fun z => (vfY β a z) k) y :=
      fun k => differentiableAt_apply_field (vfY β a) (differentiableAt_vfY β a hy) k
    have h := divergence_smul_field hg hYcoord
    have hdivY := divergence_vfY β a hy
    rw [hdivY] at h
    simpa [dir] using h
  have hcoordA : ∀ k : RealConeIndex κ ι,
      DifferentiableAt ℝ (fun z => (f z • vfX a z) k) y := fun k =>
    differentiableAt_apply_field (fun z => f z • vfX a z)
      (hf.smul (differentiableAt_vfX a hy)) k
  have hcoordB : ∀ k : RealConeIndex κ ι,
      DifferentiableAt ℝ (fun z => (g z • vfY β a z) k) y := fun k =>
    differentiableAt_apply_field (fun z => g z • vfY β a z)
      (hg.smul (differentiableAt_vfY β a hy)) k
  have h := divergence_fun_add hcoordA hcoordB
  change divergence (fun z => (fun z => f z • vfX a z) z + (fun z => g z • vfY β a z) z) y = _
  rw [h, hdivA, hdivB]

/-- `dir W ψ` in terms of the frame coefficients of `W`. -/
lemma dir_factorW (β : κ → ConeAngle) (a : κ) {v : RealConeModel κ ι → ℝ}
    {ψ : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} :
    dir (factorW β a v) ψ y =
      factorWX β a v y * dir (vfX a) ψ y + factorWY β a v y * dir (vfY β a) ψ y := by
  unfold dir factorW
  rw [map_add, map_smul, map_smul]
  simp

lemma factorP_mul_factorQ_eq (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    factorP β a v y * factorQ β a v y =
      dir (vfX a) v y * dir (vfY β a) v y := rfl

/-- **The factor flux decomposes through `Hfield`**:
`W = 2 Hfield - Y_a(pq) X_a + X_a(pq) Y_a`. -/
lemma factorW_eq_Hfield (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    factorW β a v y =
      (2 : ℝ) • Hfield β a v y
        - (dir (vfY β a) (fun z => factorP β a v z * factorQ β a v z) y) • vfX a y
        + (dir (vfX a) (fun z => factorP β a v z * factorQ β a v z) y) • vfY β a y := by
  have hv2 : ContDiffAt ℝ 2 v y :=
    (hv.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
  have hp : DifferentiableAt ℝ (fun z => dir (vfX a) v z) y :=
    differentiableAt_dir_X β a hv2 hy
  have hq : DifferentiableAt ℝ (fun z => dir (vfY β a) v z) y :=
    differentiableAt_dir_Y β a hv2 hy
  have hYpq : dir (vfY β a)
        (fun z => dir (vfX a) v z * dir (vfY β a) v z) y =
      dir (vfX a) v y * dir (vfY β a) (dir (vfY β a) v) y +
        dir (vfY β a) v y * dir (vfY β a) (dir (vfX a) v) y :=
    dir_mul (V := vfY β a) hp hq
  have hXpq : dir (vfX a)
        (fun z => dir (vfX a) v z * dir (vfY β a) v z) y =
      dir (vfX a) v y * dir (vfX a) (dir (vfY β a) v) y +
        dir (vfY β a) v y * dir (vfX a) (dir (vfX a) v) y :=
    dir_mul (V := vfX a) hp hq
  have hcomm : dir (vfY β a) (dir (vfX a) v) y =
      dir (vfX a) (dir (vfY β a) v) y +
        (‖y.cone a‖)⁻¹ * dir (vfY β a) v y := dir_Y_dir_X_eq β a hv2 hy
  unfold factorW factorWX factorWY factorA factorB factorC factorP factorQ Hfield
  rw [hYpq, hXpq, hcomm]
  simp only [smul_add, smul_sub, add_smul, sub_smul, smul_smul]
  module

/-- **The factorwise Bochner divergence identity**:
`div W = 2 (A C - B²)`. -/
lemma divergence_factorW_eq_quadratic (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    divergence (factorW β a v) y =
      2 * (factorA β a v y * factorC β a v y - factorB β a v y ^ 2) := by
  have hv2 : ContDiffAt ℝ 2 v y :=
    (hv.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
  let pq : RealConeModel κ ι → ℝ :=
    fun z => dir (vfX a) v z * dir (vfY β a) v z
  have hpq2 : ContDiffAt ℝ 2 pq y := by
    have h := ((contDiffOn_factorP β a hv).mul (contDiffOn_factorQ β a hv)).contDiffAt
      (isOpen_regularModel.mem_nhds hy)
    simpa [pq, factorP, factorQ] using h
  have hYpq_diff : DifferentiableAt ℝ (fun z => dir (vfY β a) pq z) y :=
    differentiableAt_dir_Y β a hpq2 hy
  have hXpq_diff : DifferentiableAt ℝ (fun z => dir (vfX a) pq z) y :=
    differentiableAt_dir_X β a hpq2 hy
  let Z : RealConeModel κ ι → RealConeModel κ ι :=
    fun z => (-(dir (vfY β a) pq z)) • vfX a z + (dir (vfX a) pq z) • vfY β a z
  -- `W = 2 Hfield + Z` near `y`
  have hW_event : factorW β a v =ᶠ[𝓝 y] fun z => (2 : ℝ) • Hfield β a v z + Z z := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    have hzW := factorW_eq_Hfield β a hz hv
    rw [hzW]
    simp only [Z, pq, factorP, factorQ, neg_smul, sub_eq_add_neg, add_assoc]
  -- `div Z = 0`
  have hdivZ : divergence Z y = 0 := by
    have hf : DifferentiableAt ℝ (fun z => -(dir (vfY β a) pq z)) y := hYpq_diff.neg
    have hg : DifferentiableAt ℝ (fun z => dir (vfX a) pq z) y := hXpq_diff
    have h := divergence_smul_frame_combo (β := β) (a := a) (f := fun z => -(dir (vfY β a) pq z))
      (g := fun z => dir (vfX a) pq z) hy hf hg
    have hf_dir : dir (vfX a) (fun z => -(dir (vfY β a) pq z)) y =
        - dir (vfX a) (fun z => dir (vfY β a) pq z) y := by
      have h' := dir_neg (V := vfX a) (f := fun z => dir (vfY β a) pq z) hYpq_diff
      simpa using h'
    have hcomm : dir (vfY β a) (fun z => dir (vfX a) pq z) y =
        dir (vfX a) (fun z => dir (vfY β a) pq z) y +
          (‖y.cone a‖)⁻¹ * dir (vfY β a) pq y :=
      dir_Y_dir_X_eq β a hpq2 hy
    rw [h, hf_dir, hcomm]
    ring
  -- `div (2 • Hfield)`
  have hHdiff : DifferentiableAt ℝ (Hfield β a v) y :=
    contDiffOn_one_differentiableAt (M8.contDiffOn_Hfield_m8 β a hv) hy
  have hdiv2H : divergence (fun z => (2 : ℝ) • Hfield β a v z) y =
      2 * (factorA β a v y * factorC β a v y - factorB β a v y ^ 2) := by
    have hcoord : ∀ k : RealConeIndex κ ι,
        DifferentiableAt ℝ (fun z => (Hfield β a v z) k) y := fun k =>
      differentiableAt_apply_field (Hfield β a v) hHdiff k
    rw [divergence_const_smul_field (c := (2 : ℝ)) (V := Hfield β a v) hcoord]
    rw [divergence_Hfield_eq β a hy hv]
    unfold factorA factorB factorC
    ring
  -- add the two pieces
  have hZdiff : DifferentiableAt ℝ Z y := by
    have hf : DifferentiableAt ℝ (fun z => -(dir (vfY β a) pq z)) y := hYpq_diff.neg
    have hg : DifferentiableAt ℝ (fun z => dir (vfX a) pq z) y := hXpq_diff
    exact (hf.smul (differentiableAt_vfX a hy)).add
      (hg.smul (differentiableAt_vfY β a hy))
  have hdivAdd : divergence (fun z => (2 : ℝ) • Hfield β a v z + Z z) y =
      divergence (fun z => (2 : ℝ) • Hfield β a v z) y + divergence Z y := by
    apply divergence_fun_add
    · intro k
      exact differentiableAt_apply_field (fun z => (2 : ℝ) • Hfield β a v z)
        (hHdiff.const_smul (2 : ℝ)) k
    · intro k
      exact differentiableAt_apply_field Z hZdiff k
  calc divergence (factorW β a v) y
      = divergence (fun z => (2 : ℝ) • Hfield β a v z + Z z) y :=
          divergence_congr_eventually hW_event
    _ = divergence (fun z => (2 : ℝ) • Hfield β a v z) y + divergence Z y := hdivAdd
    _ = 2 * (factorA β a v y * factorC β a v y - factorB β a v y ^ 2) := by
          rw [hdiv2H, hdivZ, add_zero]

/-- **The factorwise Bochner identity in Laplacian form**:
`div W = (Δ_a v)² - |H_a|²`. -/
lemma divergence_factorW_eq (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    divergence (factorW β a v) y =
      factorLap β a v y ^ 2 - factorHessNormSq β a v y := by
  rw [divergence_factorW_eq_quadratic β a hy hv]
  exact (factorLap_sq_sub_hessNormSq β a v y).symm

/-- The same identity with `D2Op.lap a` in place of `factorLap`. -/
lemma divergence_factorW_eq_lap (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    divergence (factorW β a v) y =
      (D2Op.lap a : D2Op β ι).eval v y ^ 2 - factorHessNormSq β a v y := by
  rw [divergence_factorW_eq β a hy hv]
  have hv2 : ContDiffAt ℝ 2 v y :=
    (hv.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
  rw [factorLap_eq_D2Op_lap β a hv2 hy]

/-! ### Integrability helpers and the Young inequality -/

lemma dir_eq_zero_of_eventuallyEq_zero {V : RealConeModel κ ι → RealConeModel κ ι}
    {f : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (h : f =ᶠ[𝓝 y] 0) :
    dir V f y = 0 := by
  rw [dir_congr_eventually h]
  simp

lemma integrable_of_continuousOn_hasCompactSupport {f : RealConeModel κ ι → ℝ}
    (hf : ContinuousOn f (regularModel κ ι))
    (hfs : HasCompactSupport f) (hsub : tsupport f ⊆ regularModel κ ι) :
    Integrable f := by
  have hmeas : AEStronglyMeasurable f volume :=
    SwarmM6.aestronglyMeasurable_of_continuousOn_regular hf
  have hbound : ∃ M : ℝ, ∀ y ∈ regularModel κ ι, |f y| ≤ M := by
    obtain ⟨B, hB⟩ := hfs.isCompact.exists_bound_of_continuousOn (hf.mono hsub)
    refine ⟨max B 0, fun y hy => ?_⟩
    by_cases hyt : y ∈ tsupport f
    · have h1 : ‖f y‖ ≤ B := hB y hyt
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have hzero : f y = 0 := image_eq_zero_of_notMem_tsupport hyt
      rw [hzero, abs_zero]
      exact le_max_right _ _
  obtain ⟨M, hM⟩ := hbound
  exact M8.integrable_of_aeBound_compact_m8 hmeas hM hfs

lemma HasCompactSupport.sq_tsupport_subset {ψ : RealConeModel κ ι → ℝ}
    (hψs : HasCompactSupport ψ) :
    HasCompactSupport (fun y => ψ y ^ 2) ∧
      tsupport (fun y => ψ y ^ 2) ⊆ tsupport ψ := by
  have hEq : (fun y : RealConeModel κ ι => ψ y ^ 2) = fun y => ψ y * ψ y := by
    funext y; ring
  constructor
  · simpa [Function.comp_def] using hψs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  · rw [hEq]
    exact tsupport_mul_subset_left

/-- `ψ² g` is integrable when `g` is continuous on the regular part and `ψ` is a smooth
compactly supported cutoff supported in the regular part. -/
lemma integrable_test_sq_mul {g ψ : RealConeModel κ ι → ℝ}
    (hg : ContinuousOn g (regularModel κ ι))
    (hψc : ContinuousOn ψ (regularModel κ ι))
    (hψs : HasCompactSupport ψ) (hψreg : tsupport ψ ⊆ regularModel κ ι) :
    Integrable (fun y => ψ y ^ 2 * g y) := by
  obtain ⟨hF_s, hF_sub⟩ := HasCompactSupport.sq_tsupport_subset hψs
  have hF_c : ContinuousOn (fun y : RealConeModel κ ι => ψ y ^ 2) (regularModel κ ι) :=
    hψc.pow 2
  have hcont : ContinuousOn (fun y => ψ y ^ 2 * g y) (regularModel κ ι) :=
    hF_c.mul hg
  have hcomp : HasCompactSupport (fun y => ψ y ^ 2 * g y) := by
    have h := hF_s.mul_right (f' := g)
    exact h
  have hsub : tsupport (fun y => ψ y ^ 2 * g y) ⊆ regularModel κ ι :=
    (tsupport_mul_subset_left).trans (hF_sub.trans hψreg)
  exact integrable_of_continuousOn_hasCompactSupport hcont hcomp hsub

/-- `ψ g` is integrable when `g` is continuous on the regular part and `ψ` is a smooth
compactly supported cutoff supported in the regular part. -/
lemma integrable_test_mul {g ψ : RealConeModel κ ι → ℝ}
    (hg : ContinuousOn g (regularModel κ ι))
    (hψc : ContinuousOn ψ (regularModel κ ι))
    (hψs : HasCompactSupport ψ) (hψreg : tsupport ψ ⊆ regularModel κ ι) :
    Integrable (fun y => ψ y * g y) := by
  have hcont : ContinuousOn (fun y => ψ y * g y) (regularModel κ ι) := hψc.mul hg
  have hcomp : HasCompactSupport (fun y => ψ y * g y) := hψs.mul_right (f' := g)
  have hsub : tsupport (fun y => ψ y * g y) ⊆ regularModel κ ι :=
    (tsupport_mul_subset_left).trans hψreg
  exact integrable_of_continuousOn_hasCompactSupport hcont hcomp hsub

/-- The Young/AM-GM core used in the integrated factorwise Bochner inequality. -/
lemma young_core {ψ w1 w2 x y H V : ℝ}
    (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hw : w1 ^ 2 + w2 ^ 2 ≤ H * V) :
    2 * (ψ * (w1 * x + w2 * y)) ≤
      (1 / 2 : ℝ) * (ψ ^ 2 * H) + 2 * ((x ^ 2 + y ^ 2) * V) := by
  let S := w1 * x + w2 * y
  let G := x ^ 2 + y ^ 2
  let u := ψ * S
  let A : ℝ := (1 / 2 : ℝ) * (ψ ^ 2 * H)
  let B : ℝ := 2 * (G * V)
  let R : ℝ := A + B
  have hG : 0 ≤ G := by positivity
  have hCS : S ^ 2 ≤ (w1 ^ 2 + w2 ^ 2) * G := by
    dsimp [S, G]
    nlinarith [sq_nonneg (w1 * y - w2 * x)]
  have hu2 : u ^ 2 ≤ ψ ^ 2 * H * G * V := by
    have h1 : S ^ 2 ≤ H * V * G := by
      have := mul_le_mul_of_nonneg_right hw hG
      nlinarith
    have h2 : u ^ 2 = ψ ^ 2 * S ^ 2 := by dsimp [u]; ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ψ)
    nlinarith
  have hR : 0 ≤ R := by
    dsimp [R, A, B]
    positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsqR : R ^ 2 - 4 * u ^ 2 = (A - B) ^ 2 + 4 * (ψ ^ 2 * H * G * V - u ^ 2) := by
    dsimp [R, A, B]
    ring
  have hnonneg : 0 ≤ R ^ 2 - 4 * u ^ 2 := by
    rw [hsqR]
    nlinarith [sq_nonneg (A - B)]
  have h4 : (2 * u) ^ 2 ≤ R ^ 2 := by nlinarith
  have habs : |2 * u| ≤ |R| := (sq_le_sq).mp h4
  rw [abs_of_nonneg hR] at habs
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg (by positivity : 0 ≤ 2 * u)] at habs
    have : 2 * u ≤ R := by linarith
    simpa [R, A, B, u, S, G] using this
  · have hpos : 0 ≤ (1 / 2 : ℝ) * (ψ ^ 2 * H) + 2 * ((x ^ 2 + y ^ 2) * V) := by
      positivity
    have h2u : 2 * (ψ * (w1 * x + w2 * y)) ≤ 0 := by
      have : u ≤ 0 := le_of_lt (lt_of_not_ge hu)
      dsimp [u, S] at this
      linarith
    linarith

lemma factorGradSq_nonneg (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    0 ≤ factorGradSq β a v y := by
  unfold factorGradSq
  positivity

lemma factorHessNormSq_nonneg (β : κ → ConeAngle) (a : κ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    0 ≤ factorHessNormSq β a v y := by
  unfold factorHessNormSq
  positivity

/-- Pointwise form of the Young step in the factorwise Bochner inequality. -/
lemma factorW_pairing_le (β : κ → ConeAngle) (a : κ)
    (v ψ : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    2 * (ψ y * (factorWX β a v y * dir (vfX a) ψ y +
        factorWY β a v y * dir (vfY β a) ψ y)) ≤
      (1 / 2 : ℝ) * (ψ y ^ 2 * factorHessNormSq β a v y) +
        2 * (factorGradSq β a ψ y * factorGradSq β a v y) := by
  have hw := factorW_coeff_sq_le β a v y
  have hH := factorHessNormSq_nonneg β a v y
  have hV := factorGradSq_nonneg β a v y
  have hx : factorGradSq β a ψ y =
      dir (vfX a) ψ y ^ 2 + dir (vfY β a) ψ y ^ 2 := rfl
  rw [hx]
  have := young_core (ψ := ψ y) (w1 := factorWX β a v y) (w2 := factorWY β a v y)
    (x := dir (vfX a) ψ y) (y := dir (vfY β a) ψ y)
    (H := factorHessNormSq β a v y) (V := factorGradSq β a v y) hH hV hw
  simpa only [mul_assoc] using this

/-! ### The integrated cutoff identity and inequality -/

lemma continuousOn_dir_of_contDiffOn_one {ψ : RealConeModel κ ι → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (regularModel κ ι))
    {V : RealConeModel κ ι → RealConeModel κ ι} (hV : ContinuousOn V (regularModel κ ι)) :
    ContinuousOn (dir V ψ) (regularModel κ ι) := by
  have hfd : ContinuousOn (fderiv ℝ ψ) (regularModel κ ι) :=
    hψ.continuousOn_fderiv_of_isOpen isOpen_regularModel le_rfl
  exact hfd.clm_apply hV

/-- For a smooth cutoff `ψ` supported in the regular part, `∫ div(ψ² W) = 0`. -/
lemma integral_divergence_test_mul_factorW (β : κ → ConeAngle) (a : κ)
    {v ψ : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι))
    (hψ : ContDiffOn ℝ 1 ψ (regularModel κ ι))
    (hψs : HasCompactSupport ψ) (hψreg : tsupport ψ ⊆ regularModel κ ι) :
    ∫ y, divergence (fun z => ψ z ^ 2 • factorW β a v z) y = 0 := by
  let F : RealConeModel κ ι → ℝ := fun y => ψ y ^ 2
  let ξ : RealConeModel κ ι → RealConeModel κ ι :=
    fun y => F y • factorW β a v y
  have hW1 : ContDiffOn ℝ 1 (factorW β a v) (regularModel κ ι) :=
    contDiffOn_factorW β a hv
  have hψ1' : ContDiffOn ℝ 1 ψ (regularModel κ ι) := hψ
  have hF1 : ContDiffOn ℝ 1 F (regularModel κ ι) := by
    have hEq : F = fun y => ψ y * ψ y := by funext y; dsimp [F]; ring
    rw [hEq]
    exact hψ1'.mul hψ1'
  have hξ1 : ContDiffOn ℝ 1 ξ (regularModel κ ι) := hF1.smul hW1
  obtain ⟨hFs, hFsub⟩ := HasCompactSupport.sq_tsupport_subset hψs
  have hFs' : HasCompactSupport F := hFs
  have hξs : HasCompactSupport ξ := by
    have htmp : HasCompactSupport ((fun y : RealConeModel κ ι => ψ y ^ 2) • factorW β a v) :=
      hFs'.smul_right (f' := factorW β a v)
    exact htmp
  have hξreg : tsupport ξ ⊆ regularModel κ ι := by
    have hsub : tsupport ξ ⊆ tsupport F := by
      simpa [ξ, F, Pi.smul_apply] using tsupport_smul_subset_left F (factorW β a v)
    exact hsub.trans (hFsub.trans hψreg)
  have hξb : ∃ M : ℝ, ∀ y ∈ regularModel κ ι, ‖ξ y‖ ≤ M := by
    obtain ⟨B, hB⟩ := hξs.isCompact.exists_bound_of_continuousOn
      (hξ1.continuousOn.mono hξreg)
    refine ⟨max B 0, fun y hy => ?_⟩
    by_cases hyt : y ∈ tsupport ξ
    · exact (hB y hyt).trans (le_max_left _ _)
    · have hzero : ξ y = 0 := image_eq_zero_of_notMem_tsupport hyt
      simp [hzero]
  have hξd : ∃ R : ℝ, ∀ y : RealConeModel κ ι, R < ‖y‖ → ξ y = 0 := by
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall
      (0 : RealConeModel κ ι)).1 hξs.isCompact.isBounded
    refine ⟨r, fun y hy => ?_⟩
    have hyt : y ∉ tsupport ξ := by
      intro hmem
      have h1 : ‖y‖ ≤ r := by
        have := hr hmem
        simpa [Metric.mem_closedBall, dist_eq_norm] using this
      linarith
    exact image_eq_zero_of_notMem_tsupport hyt
  have hdivξ_cont : ContinuousOn (fun y => divergence ξ y) (regularModel κ ι) :=
    M8.continuousOn_divergence_m8 hξ1
  have hdivξ_comp : HasCompactSupport (fun y => divergence ξ y) :=
    M8.hasCompactSupport_divergence_m8 hξs
  have hdivξ_sub : tsupport (fun y => divergence ξ y) ⊆ regularModel κ ι :=
    (tsupport_divergence_subset).trans hξreg
  have hdivξ_int : Integrable (fun y => divergence ξ y) :=
    integrable_of_continuousOn_hasCompactSupport hdivξ_cont hdivξ_comp hdivξ_sub
  have hzero := integral_divergence_eq_zero' hξ1 hξb hξd hdivξ_int
  simpa [ξ, F] using hzero

lemma divergence_test_smul_factorW_eq (β : κ → ConeAngle) (a : κ)
    {v ψ : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι))
    (hψ : ContDiffOn ℝ 1 ψ (regularModel κ ι))
    (hy : y ∈ regularModel κ ι) :
    divergence (fun z => ψ z ^ 2 • factorW β a v z) y =
      ψ y ^ 2 * divergence (factorW β a v) y +
        2 * ψ y * (factorWX β a v y * dir (vfX a) ψ y +
          factorWY β a v y * dir (vfY β a) ψ y) := by
  let F : RealConeModel κ ι → ℝ := fun y => ψ y ^ 2
  have hψ_diff : DifferentiableAt ℝ ψ y :=
    (hψ.contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
  have hF_diff : DifferentiableAt ℝ F y := by
    have hEq : F = fun z => ψ z * ψ z := by funext z; dsimp [F]; ring
    rw [hEq]
    exact hψ_diff.mul hψ_diff
  have hW1 : ContDiffOn ℝ 1 (factorW β a v) (regularModel κ ι) :=
    contDiffOn_factorW β a hv
  have hW_diff : DifferentiableAt ℝ (factorW β a v) y :=
    (hW1.contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
  have hcoord : ∀ k : RealConeIndex κ ι,
      DifferentiableAt ℝ (fun z => (factorW β a v z) k) y := fun k =>
    differentiableAt_apply_field (factorW β a v) hW_diff k
  have hdiv := divergence_smul_field (f := F) (V := factorW β a v) hF_diff hcoord
  have hFderiv : fderiv ℝ F y (factorW β a v y) =
      2 * ψ y * dir (factorW β a v) ψ y := by
    have hEq : F = fun z => ψ z * ψ z := by funext z; dsimp [F]; ring
    have hdir : fderiv ℝ F y (factorW β a v y) = dir (factorW β a v) F y := rfl
    rw [hdir, hEq, dir_mul (V := factorW β a v) hψ_diff hψ_diff]
    ring
  have hmain : divergence (fun z => F z • factorW β a v z) y =
      F y * divergence (factorW β a v) y + fderiv ℝ F y (factorW β a v y) := hdiv
  rw [show divergence (fun z => ψ z ^ 2 • factorW β a v z) y =
      divergence (fun z => F z • factorW β a v z) y from rfl]
  rw [hmain, hFderiv, dir_factorW]

/-- The integrated product rule: `∫ ψ² div W = - ∫ 2 ψ (w1 Xψ + w2 Yψ)`. -/
lemma integral_divergence_factorW_mul_test (β : κ → ConeAngle) (a : κ)
    {v ψ : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι))
    (hψ : ContDiffOn ℝ 1 ψ (regularModel κ ι))
    (hψs : HasCompactSupport ψ) (hψreg : tsupport ψ ⊆ regularModel κ ι) :
    ∫ y, ψ y ^ 2 * divergence (factorW β a v) y =
      - ∫ y, 2 * ψ y * (factorWX β a v y * dir (vfX a) ψ y +
          factorWY β a v y * dir (vfY β a) ψ y) := by
  let S : RealConeModel κ ι → ℝ := fun y =>
    factorWX β a v y * dir (vfX a) ψ y + factorWY β a v y * dir (vfY β a) ψ y
  have hzero := integral_divergence_test_mul_factorW β a hv hψ hψs hψreg
  have hXψ : ContinuousOn (fun y => dir (vfX a) ψ y) (regularModel κ ι) :=
    continuousOn_dir_of_contDiffOn_one hψ ((contDiffOn_vfX (ι := ι) a).continuousOn)
  have hYψ : ContinuousOn (fun y => dir (vfY β a) ψ y) (regularModel κ ι) :=
    continuousOn_dir_of_contDiffOn_one hψ ((contDiffOn_vfY β a).continuousOn)
  have hS_cont : ContinuousOn S (regularModel κ ι) := by
    exact ((contDiffOn_factorWX β a hv).continuousOn.mul hXψ).add
      ((contDiffOn_factorWY β a hv).continuousOn.mul hYψ)
  have hdivW_cont : ContinuousOn (fun y => divergence (factorW β a v) y)
      (regularModel κ ι) :=
    M8.continuousOn_divergence_m8 (contDiffOn_factorW β a hv)
  have iA : Integrable (fun y => ψ y ^ 2 * divergence (factorW β a v) y) :=
    integrable_test_sq_mul hdivW_cont hψ.continuousOn hψs hψreg
  have iB : Integrable (fun y => 2 * (ψ y * S y)) :=
    (integrable_test_mul hS_cont hψ.continuousOn hψs hψreg).const_mul 2
  have hcongr : (fun y => divergence (fun z => ψ z ^ 2 • factorW β a v z) y) =ᵐ[volume]
      fun y => ψ y ^ 2 * divergence (factorW β a v) y + 2 * (ψ y * S y) := by
    filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    rw [divergence_test_smul_factorW_eq β a hv hψ hy]
    dsimp [S]
    ring
  have hsplit : (∫ y, ψ y ^ 2 * divergence (factorW β a v) y) +
      ∫ y, 2 * (ψ y * S y) = 0 := by
    calc (∫ y, ψ y ^ 2 * divergence (factorW β a v) y) + ∫ y, 2 * (ψ y * S y)
        = ∫ y, (ψ y ^ 2 * divergence (factorW β a v) y + 2 * (ψ y * S y)) := by
          rw [integral_add iA iB]
      _ = ∫ y, divergence (fun z => ψ z ^ 2 • factorW β a v z) y :=
          (integral_congr_ae hcongr).symm
      _ = 0 := hzero
  have hfinal : ∫ y, ψ y ^ 2 * divergence (factorW β a v) y =
      - ∫ y, 2 * (ψ y * S y) := by linarith
  calc ∫ y, ψ y ^ 2 * divergence (factorW β a v) y
      = - ∫ y, 2 * (ψ y * S y) := hfinal
    _ = - ∫ y, 2 * ψ y * (factorWX β a v y * dir (vfX a) ψ y +
          factorWY β a v y * dir (vfY β a) ψ y) := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp [S]
          ring

/-- **Integrated factorwise Bochner cutoff inequality**:
`∫ ψ² |H_a|² ≤ 2 ∫ ψ² (Δ_a v)² + 4 ∫ |∇_a ψ|² |∇_a v|²`. -/
theorem integrated_cutoff_inequality (β : κ → ConeAngle) (a : κ)
    {v ψ : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι))
    (hψ : ContDiffOn ℝ 1 ψ (regularModel κ ι))
    (hψs : HasCompactSupport ψ) (hψreg : tsupport ψ ⊆ regularModel κ ι) :
    (∫ y, ψ y ^ 2 * factorHessNormSq β a v y)
      ≤ 2 * (∫ y, ψ y ^ 2 * factorLap β a v y ^ 2)
        + 4 * (∫ y, factorGradSq β a ψ y * factorGradSq β a v y) := by
  let S : RealConeModel κ ι → ℝ := fun y =>
    factorWX β a v y * dir (vfX a) ψ y + factorWY β a v y * dir (vfY β a) ψ y
  -- continuity of the ingredients
  have hXψ : ContinuousOn (fun y => dir (vfX a) ψ y) (regularModel κ ι) :=
    continuousOn_dir_of_contDiffOn_one hψ ((contDiffOn_vfX (ι := ι) a).continuousOn)
  have hYψ : ContinuousOn (fun y => dir (vfY β a) ψ y) (regularModel κ ι) :=
    continuousOn_dir_of_contDiffOn_one hψ ((contDiffOn_vfY β a).continuousOn)
  have hS_cont : ContinuousOn S (regularModel κ ι) := by
    exact ((contDiffOn_factorWX β a hv).continuousOn.mul hXψ).add
      ((contDiffOn_factorWY β a hv).continuousOn.mul hYψ)
  have hA_cont : ContinuousOn (factorA β a v) (regularModel κ ι) :=
    (contDiffOn_factorA β a hv).continuousOn
  have hB_cont : ContinuousOn (factorB β a v) (regularModel κ ι) :=
    (contDiffOn_factorB β a hv).continuousOn
  have hC_cont : ContinuousOn (factorC β a v) (regularModel κ ι) :=
    (contDiffOn_factorC β a hv).continuousOn
  have hH_cont : ContinuousOn (factorHessNormSq β a v) (regularModel κ ι) := by
    have h1 : ContinuousOn (fun y => factorA β a v y ^ 2 +
        2 * factorB β a v y ^ 2 + factorC β a v y ^ 2) (regularModel κ ι) :=
      ((hA_cont.pow 2).add ((hB_cont.pow 2).const_mul 2)).add (hC_cont.pow 2)
    exact h1
  have hLap_cont : ContinuousOn (factorLap β a v) (regularModel κ ι) := by
    have hEq : factorLap β a v = fun y => factorA β a v y + factorC β a v y := by
      funext y
      exact factorLap_eq_factorA_add_factorC β a v y
    rw [hEq]
    exact hA_cont.add hC_cont
  have hGV_cont : ContinuousOn (factorGradSq β a v) (regularModel κ ι) := by
    have hP : ContinuousOn (fun y => dir (vfX a) v y) (regularModel κ ι) :=
      (contDiffOn_factorP β a hv).continuousOn
    have hQ : ContinuousOn (fun y => dir (vfY β a) v y) (regularModel κ ι) :=
      (contDiffOn_factorQ β a hv).continuousOn
    change ContinuousOn (fun y => dir (vfX a) v y ^ 2 + dir (vfY β a) v y ^ 2)
      (regularModel κ ι)
    exact (hP.pow 2).add (hQ.pow 2)
  have hGψ_cont : ContinuousOn (factorGradSq β a ψ) (regularModel κ ι) := by
    change ContinuousOn (fun y => dir (vfX a) ψ y ^ 2 + dir (vfY β a) ψ y ^ 2)
      (regularModel κ ι)
    exact (hXψ.pow 2).add (hYψ.pow 2)
  -- integrability of the terms
  have iLap : Integrable (fun y => ψ y ^ 2 * factorLap β a v y ^ 2) :=
    integrable_test_sq_mul (hLap_cont.pow 2) hψ.continuousOn hψs hψreg
  have iH : Integrable (fun y => ψ y ^ 2 * factorHessNormSq β a v y) :=
    integrable_test_sq_mul hH_cont hψ.continuousOn hψs hψreg
  have iPair0 : Integrable (fun y => ψ y * S y) :=
    integrable_test_mul hS_cont hψ.continuousOn hψs hψreg
  have iPair : Integrable (fun y => 2 * (ψ y * S y)) := iPair0.const_mul 2
  have iG : Integrable (fun y => factorGradSq β a ψ y * factorGradSq β a v y) := by
    have hcont : ContinuousOn (fun y => factorGradSq β a ψ y * factorGradSq β a v y)
        (regularModel κ ι) := hGψ_cont.mul hGV_cont
    have hsupp : Function.support (fun y => factorGradSq β a ψ y * factorGradSq β a v y) ⊆
        tsupport ψ := by
      intro y hy
      by_contra hyt
      have hzero : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyt
      have hX0 : dir (vfX a) ψ y = 0 := dir_eq_zero_of_eventuallyEq_zero hzero
      have hY0 : dir (vfY β a) ψ y = 0 := dir_eq_zero_of_eventuallyEq_zero hzero
      apply hy
      simp [factorGradSq, hX0, hY0]
    have hsubψ : tsupport (fun y => factorGradSq β a ψ y * factorGradSq β a v y) ⊆
        tsupport ψ := closure_minimal hsupp (isClosed_tsupport ψ)
    have hcomp : HasCompactSupport
        (fun y => factorGradSq β a ψ y * factorGradSq β a v y) :=
      IsCompact.of_isClosed_subset hψs.isCompact
        (isClosed_tsupport (fun y => factorGradSq β a ψ y * factorGradSq β a v y)) hsubψ
    exact integrable_of_continuousOn_hasCompactSupport hcont hcomp (hsubψ.trans hψreg)
  -- the divergence integral identity
  have hdivInt := integral_divergence_factorW_mul_test β a hv hψ hψs hψreg
  have hdivInt' : ∫ y, ψ y ^ 2 * divergence (factorW β a v) y =
      - ∫ y, 2 * (ψ y * S y) := by
    rw [hdivInt]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp [S]
    ring
  have hid_ae : (fun y => ψ y ^ 2 * divergence (factorW β a v) y) =ᵐ[volume]
      fun y => ψ y ^ 2 * factorLap β a v y ^ 2 -
        ψ y ^ 2 * factorHessNormSq β a v y := by
    filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    rw [divergence_factorW_eq β a hy hv]
    ring
  have hIntDiv : ∫ y, ψ y ^ 2 * divergence (factorW β a v) y =
      (∫ y, ψ y ^ 2 * factorLap β a v y ^ 2) -
        ∫ y, ψ y ^ 2 * factorHessNormSq β a v y := by
    rw [integral_congr_ae hid_ae, integral_sub iLap iH]
  -- the integrated Young inequality
  have hpoint : ∀ᵐ y ∂volume,
      2 * (ψ y * S y) ≤
        (1 / 2 : ℝ) * (ψ y ^ 2 * factorHessNormSq β a v y) +
          2 * (factorGradSq β a ψ y * factorGradSq β a v y) := by
    filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    have h := factorW_pairing_le β a v ψ y
    dsimp [S]
    linarith [h]
  have iYoung : Integrable (fun y =>
      (1 / 2 : ℝ) * (ψ y ^ 2 * factorHessNormSq β a v y) +
        2 * (factorGradSq β a ψ y * factorGradSq β a v y)) :=
    (iH.const_mul (1 / 2 : ℝ)).add (iG.const_mul 2)
  have hYoung : ∫ y, 2 * (ψ y * S y) ≤
      ∫ y, ((1 / 2 : ℝ) * (ψ y ^ 2 * factorHessNormSq β a v y) +
        2 * (factorGradSq β a ψ y * factorGradSq β a v y)) :=
    integral_mono_ae iPair iYoung hpoint
  have hYoung_split :
      ∫ y, ((1 / 2 : ℝ) * (ψ y ^ 2 * factorHessNormSq β a v y) +
        2 * (factorGradSq β a ψ y * factorGradSq β a v y)) =
      (1 / 2 : ℝ) * (∫ y, ψ y ^ 2 * factorHessNormSq β a v y) +
        2 * (∫ y, factorGradSq β a ψ y * factorGradSq β a v y) := by
    rw [integral_add (iH.const_mul (1 / 2 : ℝ)) (iG.const_mul 2)]
    rw [integral_const_mul (1 / 2 : ℝ) (fun y => ψ y ^ 2 * factorHessNormSq β a v y),
      integral_const_mul (2 : ℝ) (fun y => factorGradSq β a ψ y * factorGradSq β a v y)]
  -- conclude
  have hEqH : ∫ y, ψ y ^ 2 * factorHessNormSq β a v y =
      (∫ y, ψ y ^ 2 * factorLap β a v y ^ 2) + ∫ y, 2 * (ψ y * S y) := by
    have h := hdivInt'
    rw [hIntDiv] at h
    linarith
  have hstep := hYoung
  rw [hYoung_split] at hstep
  linarith

/-- The integrated cutoff inequality with the paper's operator `Δ_{β_a}` (`D2Op.lap a`). -/
theorem integrated_cutoff_inequality_lap (β : κ → ConeAngle) (a : κ)
    {v ψ : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι))
    (hψ : ContDiffOn ℝ 1 ψ (regularModel κ ι))
    (hψs : HasCompactSupport ψ) (hψreg : tsupport ψ ⊆ regularModel κ ι) :
    (∫ y, ψ y ^ 2 * factorHessNormSq β a v y)
      ≤ 2 * (∫ y, ψ y ^ 2 * (D2Op.lap a : D2Op β ι).eval v y ^ 2)
        + 4 * (∫ y, factorGradSq β a ψ y * factorGradSq β a v y) := by
  have h := integrated_cutoff_inequality (β := β) (a := a) hv hψ hψs hψreg
  have heq : (fun y => ψ y ^ 2 * factorLap β a v y ^ 2) =ᵐ[volume]
      fun y => ψ y ^ 2 * (D2Op.lap a : D2Op β ι).eval v y ^ 2 := by
    filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    have hv2 : ContDiffAt ℝ 2 v y :=
      (hv.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
    rw [factorLap_eq_D2Op_lap β a hv2 hy]
  rwa [integral_congr_ae heq] at h

/-- Single-cone specialization (`κ = Unit`, `ι = Empty`). -/
theorem integrated_cutoff_inequality_singleCone (β : Unit → ConeAngle)
    {v ψ : RealConeModel Unit Empty → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel Unit Empty))
    (hψ : ContDiffOn ℝ 1 ψ (regularModel Unit Empty))
    (hψs : HasCompactSupport ψ) (hψreg : tsupport ψ ⊆ regularModel Unit Empty) :
    (∫ y, ψ y ^ 2 * factorHessNormSq β () v y)
      ≤ 2 * (∫ y, ψ y ^ 2 * factorLap β () v y ^ 2)
        + 4 * (∫ y, factorGradSq β () ψ y * factorGradSq β () v y) :=
  integrated_cutoff_inequality (β := β) (a := ()) hv hψ hψs hψreg

end ConicalKahler.Sobolev.SwarmM6Factor
