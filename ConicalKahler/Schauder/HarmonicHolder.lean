module

public import ConicalKahler.Schauder.HarmonicBound
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Hölder estimates for harmonic functions

The same induction as for `harmonic_bound`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### `harmonic_holder` -/

/-- The estimates of `harmonic_holder` at the centre `p` of a ball of radius `R`. -/
def HarmonicHolderAt (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (μ C c : ℝ)
    (p : RealConeModel κ ι) (R : ℝ) : Prop :=
  ∀ (h : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
    (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
    (∀ D : D2Op β ι, ∃ τ : ℝ,
      |τ| ≤ C * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
      ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R → |D.eval U y - τ| ≤
        C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R)) ∧
    ∀ i : ι, ∃ τ : ℝ,
      |τ| ≤ C * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
      ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R →
        |fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
          C * (‖y - p‖ / R) ^ μ * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R)

theorem HarmonicHolderAt.mono {β : κ → ConeAngle} {e : RealConeIndex κ ι ≃ Fin d}
    {μ C C' c c' : ℝ} {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) (hC : C ≤ C') (hc : c' ≤ c)
    (h : HarmonicHolderAt β e μ C c p R) : HarmonicHolderAt β e μ C' c' p R := by
  intro h' U hh hU
  obtain ⟨h1, h2⟩ := h h' U hh hU
  have hs := Real.sqrt_nonneg (scaledNormSq h'.fst (ball (coordIso e p) R) R)
  have hR' : 0 ≤ R⁻¹ := (inv_pos.mpr hR).le
  have hp : ∀ y : RealConeModel κ ι, 0 ≤ (‖y - p‖ / R) ^ μ := fun y => by positivity
  refine ⟨fun D => ?_, fun i => ?_⟩
  · obtain ⟨τ, hτ, hy⟩ := h1 D
    refine ⟨τ, hτ.trans (by gcongr), fun y hyr hyp => (hy y hyr (hyp.trans_le ?_)).trans ?_⟩
    · gcongr
    · have := hp y
      gcongr
  · obtain ⟨τ, hτ, hy⟩ := h2 i
    refine ⟨τ, hτ.trans (by gcongr), fun y hyr hyp => (hy y hyr (hyp.trans_le ?_)).trans ?_⟩
    · gcongr
    · have := hp y
      gcongr

set_option maxHeartbeats 2000000


/-- A function with globally bounded derivative is globally Lipschitz. -/
theorem abs_sub_le_of_deriv_bound {f : ℝ → ℝ} {M : ℝ}
    (hf : Differentiable ℝ f) (hb : ∀ t, |deriv f t| ≤ M) (a b : ℝ) :
    |f a - f b| ≤ M * |a - b| := by
  have h1 : ‖f a - f b‖ ≤ M * ‖a - b‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun x _ => hf x) (fun x _ => ?_) convex_univ (Set.mem_univ b) (Set.mem_univ a)
    simpa [Real.norm_eq_abs] using hb x
  simpa [Real.norm_eq_abs] using h1

/-- The derivative (as a real map) of `Complex.arg` at a point of the slit plane. -/
theorem hasFDerivAt_arg_real {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasFDerivAt Complex.arg (Complex.imCLM.comp (z⁻¹ • (1 : ℂ →L[ℝ] ℂ))) z := by
  have hlog : HasFDerivAt Complex.log (z⁻¹ • (1 : ℂ →L[ℝ] ℂ)) z :=
    (Complex.hasStrictFDerivAt_log_real hz).hasFDerivAt
  have h := Complex.imCLM.hasFDerivAt.comp z hlog
  convert h using 1
  funext y
  exact (Complex.log_im y).symm

/-- Near a positive real number `t`, the argument of `w` is bounded by a constant times
`‖w - t‖ / t`. -/
theorem abs_arg_le_of_near_pos {t0 : ℝ} (ht0 : 0 < t0) {w : ℂ}
    (hw : ‖w - (t0 : ℂ)‖ ≤ t0 / 2) :
    |Complex.arg w| ≤ 2 * ‖w - (t0 : ℂ)‖ / t0 := by
  set s : Set ℂ := Metric.closedBall (t0 : ℂ) (t0 / 2) with hs
  have hconvex : Convex ℝ s := convex_closedBall _ _
  have hsub_slit : s ⊆ Complex.slitPlane := by
    intro z hz
    have hz' : ‖z - (t0 : ℂ)‖ ≤ t0 / 2 := by simpa [hs, Metric.mem_closedBall, dist_eq_norm] using hz
    have hre : 0 < z.re := by
      have h1 : |(z - (t0 : ℂ)).re| ≤ ‖z - (t0 : ℂ)‖ := Complex.abs_re_le_norm _
      have h2 : (z - (t0 : ℂ)).re = z.re - t0 := by simp
      rw [h2] at h1
      have := (abs_le.mp h1).1
      linarith
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hdiff : ∀ z ∈ s, DifferentiableAt ℝ Complex.arg z := by
    intro z hz
    have h := (hasFDerivAt_arg_real (hsub_slit hz)).differentiableAt
    exact h
  have hbound : ∀ z ∈ s, ‖fderiv ℝ Complex.arg z‖ ≤ 2 / t0 := by
    intro z hz
    have hz_slit := hsub_slit hz
    have hz_re : 0 < z.re := by
      have hz' : ‖z - (t0 : ℂ)‖ ≤ t0 / 2 := by simpa [hs, Metric.mem_closedBall, dist_eq_norm] using hz
      have h1 : |(z - (t0 : ℂ)).re| ≤ ‖z - (t0 : ℂ)‖ := Complex.abs_re_le_norm _
      have h2 : (z - (t0 : ℂ)).re = z.re - t0 := by simp
      rw [h2] at h1
      linarith [(abs_le.mp h1).1]
    have hzn : t0 / 2 ≤ ‖z‖ := by
      have hz' : ‖z - (t0 : ℂ)‖ ≤ t0 / 2 := by simpa [hs, Metric.mem_closedBall, dist_eq_norm] using hz
      have hnorm_t0 : ‖(t0 : ℂ)‖ = t0 := by simp [abs_of_pos ht0]
      have htri := norm_sub_norm_le (t0 : ℂ) z
      rw [hnorm_t0, norm_sub_rev] at htri
      linarith
    have hzn0 : 0 < ‖z‖ := by linarith
    have hfderiv_eq : fderiv ℝ Complex.arg z =
        Complex.imCLM.comp (z⁻¹ • (1 : ℂ →L[ℝ] ℂ)) :=
      (hasFDerivAt_arg_real hz_slit).fderiv
    rw [hfderiv_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    change ‖(z⁻¹ • v).im‖ ≤ (2 / t0) * ‖v‖
    rw [Real.norm_eq_abs]
    have hsm : z⁻¹ • v = z⁻¹ * v := rfl
    rw [hsm]
    have h1 : |(z⁻¹ * v).im| ≤ ‖z⁻¹ * v‖ := Complex.abs_im_le_norm _
    have h2 : ‖z⁻¹ * v‖ = ‖z‖⁻¹ * ‖v‖ := by rw [norm_mul, norm_inv]
    have h3 : ‖z‖⁻¹ ≤ 2 / t0 := by
      calc ‖z‖⁻¹ ≤ (t0 / 2)⁻¹ := inv_anti₀ (by positivity) hzn
        _ = 2 / t0 := by field_simp
    calc |(z⁻¹ * v).im| ≤ ‖z⁻¹ * v‖ := h1
      _ = ‖z‖⁻¹ * ‖v‖ := h2
      _ ≤ (2 / t0) * ‖v‖ := by gcongr
  have hw_s : w ∈ s := by
    rw [hs, Metric.mem_closedBall, dist_eq_norm]
    simpa using hw
  have ht_s : (t0 : ℂ) ∈ s := by
    rw [hs, Metric.mem_closedBall, dist_eq_norm]
    simp
    positivity
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := s)
    hdiff hbound hconvex ht_s hw_s
  have hargt : Complex.arg (t0 : ℂ) = 0 := by
    rw [Complex.arg_ofReal_of_nonneg ht0.le]
  rw [hargt, sub_zero, Real.norm_eq_abs] at hmvt
  calc |Complex.arg w| ≤ (2 / t0) * ‖w - (t0 : ℂ)‖ := hmvt
    _ = 2 * ‖w - (t0 : ℂ)‖ / t0 := by ring


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma hasFDerivAt_comp_affine (V : F → ℝ) (A : E →L[ℝ] F) (q : F) {x : E}
    (hV : DifferentiableAt ℝ V (A x + q)) :
    HasFDerivAt (fun z => V (A z + q)) ((fderiv ℝ V (A x + q)).comp A) x :=
  hV.hasFDerivAt.comp x (A.hasFDerivAt.add_const q)

lemma fderiv_comp_affine_apply (V : F → ℝ) (A : E →L[ℝ] F) (q : F) {x : E}
    (hV : DifferentiableAt ℝ V (A x + q)) :
    fderiv ℝ (fun z => V (A z + q)) x = (fderiv ℝ V (A x + q)).comp A :=
  (hasFDerivAt_comp_affine V A q hV).fderiv

lemma second_fderiv_comp_affine_apply (V : F → ℝ) (A : E →L[ℝ] F) (q : F) {x : E}
    (hev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ V (A z + q))
    (hd : DifferentiableAt ℝ (fderiv ℝ V) (A x + q)) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun z => V (A z + q))) x v w =
      fderiv ℝ (fderiv ℝ V) (A x + q) (A v) (A w) := by
  have hH : HasFDerivAt (fun z => fderiv ℝ V (A z + q))
      ((fderiv ℝ (fderiv ℝ V) (A x + q)).comp A) x :=
    hd.hasFDerivAt.comp x (A.hasFDerivAt.add_const q)
  let mk := m5_compRightCLM A
  have hmk : HasFDerivAt (fun T : F →L[ℝ] ℝ => T.comp A) mk (fderiv ℝ V (A x + q)) :=
    mk.hasFDerivAt
  have hcomp : HasFDerivAt (fun z => (fderiv ℝ V (A z + q)).comp A)
      (mk.comp ((fderiv ℝ (fderiv ℝ V) (A x + q)).comp A)) x := by
    have h := hmk.comp x hH
    simpa [Function.comp_def, m5_compRightCLM_apply] using h
  have hev' : (fderiv ℝ (fun z => V (A z + q))) =ᶠ[𝓝 x]
      fun z => (fderiv ℝ V (A z + q)).comp A := by
    filter_upwards [hev] with z hz
    exact fderiv_comp_affine_apply V A q hz
  rw [hev'.fderiv_eq, hcomp.fderiv]
  simp [mk, m5_compRightCLM_apply]

/-- Addition of a constant to one polar angle. -/
def rotatePolar (b : κ) (t : ℝ) (c : PolarPoint κ ι) : PolarPoint κ ι :=
  c + Pi.single (.θ b) t

@[simp] lemma rotatePolar_r (b : κ) (t : ℝ) (c : PolarPoint κ ι) (a : κ) :
    rotatePolar b t c (.r a) = c (.r a) := by
  simp [rotatePolar, Pi.single_apply]

@[simp] lemma rotatePolar_s (b : κ) (t : ℝ) (c : PolarPoint κ ι) (i : ι) :
    rotatePolar b t c (.s i) = c (.s i) := by
  simp [rotatePolar, Pi.single_apply]

@[simp] lemma rotatePolar_θ_self (b : κ) (t : ℝ) (c : PolarPoint κ ι) :
    rotatePolar b t c (.θ b) = c (.θ b) + t := by
  simp [rotatePolar, Pi.single_apply]

@[simp] lemma rotatePolar_θ_ne {a b : κ} (h : a ≠ b) (t : ℝ) (c : PolarPoint κ ι) :
    rotatePolar b t c (.θ a) = c (.θ a) := by
  simp [rotatePolar, Pi.single_apply, ConeVar.θ.injEq, h]

lemma hasFDerivAt_rotatePolar (b : κ) (t : ℝ) (c : PolarPoint κ ι) :
    HasFDerivAt (rotatePolar b t) (ContinuousLinearMap.id ℝ (PolarPoint κ ι)) c := by
  simpa [rotatePolar] using
    (hasFDerivAt_id (𝕜 := ℝ) c).add_const (Pi.single (.θ b) t : PolarPoint κ ι)

lemma contDiff_rotatePolar (b : κ) (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (rotatePolar (ι := ι) b t) := by
  unfold rotatePolar
  fun_prop

lemma toModel_rotatePolar (b : κ) (t : ℝ) (c : PolarPoint κ ι) :
    (rotatePolar b t c).toModel = coneRot b t c.toModel := by
  apply RealConeModel.ext_cone_eucl
  · intro a
    by_cases h : a = b
    · subst a
      simp only [PolarPoint.cone_toModel, rotatePolar_r, rotatePolar_θ_self,
        polarMap, coneRot_apply, cone_coneRotₗ, if_pos]
      push_cast
      rw [show (c (.θ b) + t) * Complex.I =
        c (.θ b) * Complex.I + t * Complex.I by ring, Complex.exp_add]
      ring
    · simp only [PolarPoint.cone_toModel, rotatePolar_r, rotatePolar_θ_ne h,
        coneRot_apply, cone_coneRotₗ, if_neg h]
  · intro i
    simp only [PolarPoint.eucl_toModel, rotatePolar_s, coneRot_apply, eucl_coneRotₗ]

lemma pd_comp_rotatePolar {V : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (b : κ) (t : ℝ) (hV : DifferentiableAt ℝ V (rotatePolar b t c)) (k : ConeVar κ ι) :
    pd k (fun c' => V (rotatePolar b t c')) c = pd k V (rotatePolar b t c) := by
  have hAff := hasFDerivAt_comp_affine V (ContinuousLinearMap.id ℝ (PolarPoint κ ι))
    (Pi.single (.θ b) t) hV
  have hcompDiff : DifferentiableAt ℝ (fun c' => V (rotatePolar b t c')) c :=
    hV.comp c (hasFDerivAt_rotatePolar b t c).differentiableAt
  rw [pd_eq_fderiv hcompDiff k, pd_eq_fderiv hV k]
  have h := congrArg (fun L : PolarPoint κ ι →L[ℝ] ℝ => L (Pi.single k 1)) hAff.fderiv
  simpa [rotatePolar] using h

lemma pd_pd_comp_rotatePolar {V : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (b : κ) (t : ℝ) (hV : ContDiffAt ℝ 2 V (rotatePolar b t c)) (k l : ConeVar κ ι) :
    pd k (pd l (fun c' => V (rotatePolar b t c'))) c =
      pd k (pd l V) (rotatePolar b t c) := by
  have hCont : ContDiffAt ℝ 2 (fun c' => V (rotatePolar b t c')) c :=
    hV.comp c (contDiff_rotatePolar (n := 2) b t).contDiffAt
  rw [pd_pd_eq_fderiv hCont k l, pd_pd_eq_fderiv hV k l]
  have ht : Tendsto (rotatePolar b t) (𝓝 c) (𝓝 (rotatePolar b t c)) :=
    (contDiff_rotatePolar (n := 0) b t).continuous.continuousAt.tendsto
  have hev : ∀ᶠ z in 𝓝 c, DifferentiableAt ℝ V (rotatePolar b t z) := by
    filter_upwards [ht.eventually (hV.eventually (by simp))] with z hz
    exact hz.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ V) (rotatePolar b t c) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simpa [rotatePolar] using
    (second_fderiv_comp_affine_apply V (ContinuousLinearMap.id ℝ (PolarPoint κ ι))
      (Pi.single (.θ b) t) hev hd (Pi.single k 1) (Pi.single l 1))

lemma D2Op_apply_comp_rotatePolar {β : κ → ConeAngle} {V : PolarPoint κ ι → ℝ}
    {c : PolarPoint κ ι} (b₀ : κ) (t : ℝ)
    (hV : ContDiffAt ℝ 2 V (rotatePolar b₀ t c)) (D : D2Op β ι) :
    D.apply (fun c' => V (rotatePolar b₀ t c')) c = D.apply V (rotatePolar b₀ t c) := by
  have hVd : DifferentiableAt ℝ V (rotatePolar b₀ t c) := hV.differentiableAt (by norm_num)
  cases D with
  | ss i j =>
      simp only [D2Op.apply]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.s i) (.s j)]
  | rs a i =>
      simp only [D2Op.apply]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.s i)]
  | θs a i =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.θ a) (.s i)]
  | rr a a' hab =>
      simp only [D2Op.apply]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.r a')]
  | θθ a a' hab =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.θ a) (.θ a')]
  | rθ a a' hab =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.θ a')]
  | lap a =>
      simp only [D2Op.apply, coneLaplacian, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.r a),
        pd_pd_comp_rotatePolar b₀ t hV (.θ a) (.θ a),
        pd_comp_rotatePolar b₀ t hVd (.r a)]
  | rrPure a h =>
      simp only [D2Op.apply]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.r a)]
  | θθPure a h =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.θ a) (.θ a)]
  | rθPure a h =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.θ a)]


lemma toModel_rotatePolar_period (b : κ) (k : ℤ) (c : PolarPoint κ ι) :
    (rotatePolar b (k * (2 * Real.pi)) c).toModel = c.toModel := by
  rw [toModel_rotatePolar]
  apply RealConeModel.ext_cone_eucl
  · intro a
    by_cases h : a = b
    · subst a
      simp only [coneRot_apply, cone_coneRotₗ, if_pos]
      have hexp : Complex.exp (((k * (2 * Real.pi) : ℝ) * Complex.I)) = 1 := by
        rw [show ((k * (2 * Real.pi) : ℝ) * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I]
        simp
      rw [hexp, one_mul]
    · simp [coneRot_apply, cone_coneRotₗ, h]
  · intro i
    simp [coneRot_apply]

lemma D2Op_apply_rotatePolar_period {β : κ → ConeAngle} (b : κ) (k : ℤ)
    (U : RealConeModel κ ι → ℝ) (c : PolarPoint κ ι)
    (hU : ContDiffAt ℝ 2 (fun c' => U c'.toModel)
      (rotatePolar b (k * (2 * Real.pi)) c)) (D : D2Op β ι) :
    D.apply (fun c' => U c'.toModel) (rotatePolar b (k * (2 * Real.pi)) c) =
      D.apply (fun c' => U c'.toModel) c := by
  have h := D2Op_apply_comp_rotatePolar (β := β) b (k * (2 * Real.pi)) hU D
  simp only [Function.comp_apply, toModel_rotatePolar_period] at h
  exact h.symm

lemma polarOf_coneRot_eq_rotatePolar (b : κ) (t : ℝ) (y : RealConeModel κ ι)
    (hy : y.cone b ≠ 0) :
    ∃ k : ℤ, polarOf (coneRot b t y) =
      rotatePolar b (t + k * (2 * Real.pi)) (polarOf y) := by
  have hRotNe : (coneRot b t y).cone b ≠ 0 := by
    simp only [coneRot_apply, cone_coneRotₗ, ↓reduceIte]
    exact mul_ne_zero (Complex.exp_ne_zero _) hy
  have hdir (z : ℂ) (hz : z ≠ 0) :
      Complex.exp (Complex.arg z * Complex.I) = z / (‖z‖ : ℂ) := by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).2
    rw [mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hexp : Complex.exp (Complex.arg ((coneRot b t y).cone b) * Complex.I) =
      Complex.exp ((t + Complex.arg (y.cone b) : ℝ) * Complex.I) := by
    rw [show (t + Complex.arg (y.cone b) : ℝ) * Complex.I =
      t * Complex.I + Complex.arg (y.cone b) * Complex.I by push_cast; ring, Complex.exp_add,
      hdir _ hRotNe, hdir _ hy]
    simp only [coneRot_apply, cone_coneRotₗ, if_pos, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    push_cast
    field_simp [norm_ne_zero_iff.mpr hy]
    <;> ring_nf
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hθmul : Complex.arg ((coneRot b t y).cone b) * Complex.I =
      (t + Complex.arg (y.cone b) + k * (2 * Real.pi) : ℝ) * Complex.I := by
    calc
      Complex.arg ((coneRot b t y).cone b) * Complex.I =
          (t + Complex.arg (y.cone b) : ℝ) * Complex.I +
            (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (t + Complex.arg (y.cone b) + k * (2 * Real.pi) : ℝ) * Complex.I := by
        push_cast
        ring
  have hθC : (Complex.arg ((coneRot b t y).cone b) : ℂ) =
      ((t + Complex.arg (y.cone b) + k * (2 * Real.pi) : ℝ) : ℂ) :=
    mul_right_cancel₀ (M₀ := ℂ) Complex.I_ne_zero hθmul
  have hθ : Complex.arg ((coneRot b t y).cone b) =
      t + Complex.arg (y.cone b) + k * (2 * Real.pi) :=
    Complex.ofReal_injective hθC
  refine ⟨k, ?_⟩
  ext x
  cases x with
  | r a =>
      simp only [polarOf, rotatePolar_r]
      by_cases h : a = b
      · subst a
        simp [coneRot_apply, cone_coneRotₗ, norm_mul, Complex.norm_exp_ofReal_mul_I]
      · simp [coneRot_apply, cone_coneRotₗ, h]
  | θ a =>
      by_cases h : a = b
      · subst a
        simpa only [polarOf, rotatePolar_θ_self, add_comm, add_left_comm, add_assoc] using hθ
      · simp [polarOf, rotatePolar_θ_ne h, coneRot_apply, cone_coneRotₗ, h]
  | s i =>
      simp [polarOf, rotatePolar_s, coneRot_apply]

lemma D2Op_eval_coneRot {β : κ → ConeAngle} (b : κ) (t : ℝ)
    (U : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι)
    (hy : y ∈ regularModel κ ι) (hU : ContDiffAt ℝ 2 U (coneRot b t y)) (D : D2Op β ι) :
    D.eval (fun z => U (coneRot b t z)) y = D.eval U (coneRot b t y) := by
  obtain ⟨k, hk⟩ := polarOf_coneRot_eq_rotatePolar b t y (hy b)
  let c : PolarPoint κ ι := polarOf y
  let c₁ : PolarPoint κ ι := rotatePolar b t c
  have hc₁model : c₁.toModel = coneRot b t y := by
    dsimp [c₁, c]
    rw [toModel_rotatePolar, polarOf_toModel]
  have hUcomp (c' : PolarPoint κ ι) (hc' : c'.toModel = coneRot b t y) :
      ContDiffAt ℝ 2 (fun z => U z.toModel) c' := by
    have hU' : ContDiffAt ℝ 2 U c'.toModel := by rwa [hc']
    exact hU'.comp c' (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffAt
  have hUc₁ : ContDiffAt ℝ 2 (fun z => U z.toModel) c₁ := hUcomp c₁ hc₁model
  have hcomp := D2Op_apply_comp_rotatePolar (β := β) b t hUc₁ D
  have hsplit : polarOf (coneRot b t y) = rotatePolar b (k * (2 * Real.pi)) c₁ := by
    rw [hk]
    dsimp [c₁, c]
    ext x
    cases x with
    | r a => simp
    | θ a =>
        by_cases h : a = b
        · subst a
          simp [rotatePolar, add_assoc]
        · simp [rotatePolar_θ_ne h]
    | s i => simp
  have hperiod : D.apply (fun z => U z.toModel) (polarOf (coneRot b t y)) =
      D.apply (fun z => U z.toModel) c₁ := by
    rw [hsplit]
    apply D2Op_apply_rotatePolar_period (β := β) b k U c₁ ?_ D
    apply hUcomp
    rw [toModel_rotatePolar_period]
    exact hc₁model
  change D.apply (fun z => U (coneRot b t z.toModel)) c =
    D.apply (fun z => U z.toModel) (polarOf (coneRot b t y))
  rw [hperiod]
  simpa only [Function.comp_apply, toModel_rotatePolar] using hcomp

lemma scaledNormSq_isoPair [NeZero d] (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼) {Ω Ω' : Set 𝔼}
    (hΩ : MeasurableSet Ω) (hΩ' : L ⁻¹' Ω = Ω') (v : L2Pair volume Ω) (R : ℝ) :
    scaledNormSq (isoPair L hΩ hΩ' v).fst Ω' R = scaledNormSq v.fst Ω R := by
  unfold scaledNormSq
  congr 1
  calc
    (∫ x in Ω', (isoPair L hΩ hΩ' v).fst x ^ 2) =
        ∫ x in Ω', v.fst (L x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [isoLp_ae L hΩ hΩ' v.fst] with x hx
      change (isoLp L ℝ hΩ hΩ' v.fst : 𝔼 → ℝ) x ^ 2 = _
      rw [hx]
    _ = ∫ y in Ω, v.fst y ^ 2 := setIntegral_comp_iso L hΩ hΩ' (fun y => v.fst y ^ 2)

lemma rotE_preimage_ball_center (e : RealConeIndex κ ι ≃ Fin d) (b : κ) (t : ℝ)
    (p : RealConeModel κ ι) (R : ℝ) :
    rotE e b t ⁻¹' ball (coordIso e p) R =
      ball (coordIso e (coneRot b (-t) p)) R := by
  have hforward : rotE e b t (coordIso e (coneRot b (-t) p)) = coordIso e p := by
    rw [rotE_apply]
    simp only [LinearIsometryEquiv.symm_apply_apply]
    rw [coneRot_add]
    simp [coneRot_apply, coneRotₗ_zero]
  have hcenter : (rotE e b t).symm (coordIso e p) = coordIso e (coneRot b (-t) p) := by
    have h := congrArg (rotE e b t).symm hforward
    simp only [LinearIsometryEquiv.symm_apply_apply] at h
    exact h.symm
  rw [← hcenter]
  exact (rotE e b t).preimage_ball (coordIso e p) R




/-- A rotation of a cone factor preserves `IsRep`. -/
theorem isRep_isoPair_rotE [NeZero d] {e : RealConeIndex κ ι ≃ Fin d} {b : κ} {t : ℝ}
    {p : RealConeModel κ ι} {R : ℝ}
    {h : L2Pair volume (ball (coordIso e p) R)} {U : RealConeModel κ ι → ℝ}
    (hU : IsRep e h U) :
    IsRep e (isoPair (rotE e b t) Metric.isOpen_ball.measurableSet
        (rotE_preimage_ball_center e b t p R) h)
      (fun z => U (coneRot b t z)) := by
  let L := rotE e b t
  set p' : RealConeModel κ ι := coneRot b (-t) p with hp'
  set Ω : Set 𝔼 := ball (coordIso e p) R with hΩdef
  set Ω' : Set 𝔼 := ball (coordIso e p') R with hΩ'def
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hΩ'eq : rotE e b t ⁻¹' Ω = Ω' := by
    simpa [L, Ω, Ω', p'] using rotE_preimage_ball_center e b t p R
  refine ⟨?_, ?_⟩
  · have hae := swarm_isoLp_ae_rotE e hΩ hΩ'eq hU.ae_eq
    simpa [isoPair_fst, Ω', p'] using hae
  · refine ContDiffOn.comp (n := 2)
      (s := coordIso e ⁻¹' Ω' ∩ regularModel κ ι)
      (t := coordIso e ⁻¹' Ω ∩ regularModel κ ι)
      (g := U) (f := fun z => coneRot b t z) hU.contDiffOn ?_ ?_
    · exact (LinearIsometryEquiv.contDiff (n := 2) (coneRot (ι := ι) b t)).contDiffOn
    · intro y hy
      have hyΩ' : coordIso e y ∈ Ω' := hy.1
      have hLy : L (coordIso e y) = coordIso e (coneRot b t y) := by
        simp [L, rotE_apply]
      have hmem : L (coordIso e y) ∈ Ω := by
        have : coordIso e y ∈ L ⁻¹' Ω := by
          rw [show L ⁻¹' Ω = Ω' from hΩ'eq]
          exact hyΩ'
        exact this
      refine ⟨?_, (swarm_regularModel_coneRot_iff b t y).mpr hy.2⟩
      change coordIso e (coneRot b t y) ∈ Ω
      rwa [← hLy]

/-- A Hölder estimate at the rotated centre pulls back to the original centre. -/
theorem HarmonicHolderAt.pullback_coneRot [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {μ C c : ℝ} {b : κ} {t : ℝ}
    {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) (hc1 : c ≤ 1)
    (hrot : HarmonicHolderAt β e μ C c (coneRot b (-t) p) R) :
    HarmonicHolderAt β e μ C c p R := by
  intro h U hh hU
  let p' : RealConeModel κ ι := coneRot b (-t) p
  let L := rotE e b t
  let h' : L2Pair volume (ball (coordIso e p') R) :=
    isoPair L Metric.isOpen_ball.measurableSet (rotE_preimage_ball_center e b t p R) h
  let U' : RealConeModel κ ι → ℝ := fun z => U (coneRot b t z)
  have hh' : (coneCoeff β e).IsWeakSolution 0 h' := by
    have h0 := cone_isWeakSolution_rot β e b t (Ω := ball (coordIso e p) R)
      (Ω' := ball (coordIso e p') R) Metric.isOpen_ball.measurableSet
      (rotE_preimage_ball_center e b t p R) hh
    simpa [h', L] using h0
  have hU' : IsRep e h' U' := by
    simpa [h', U', L, p'] using isRep_isoPair_rotE (b := b) (t := t) hU
  obtain ⟨hD0, hiD0⟩ := hrot h' U' hh' hU'
  set NR : ℝ := √(scaledNormSq h.fst (ball (coordIso e p) R) R) with hNR
  set Nr : ℝ := √(scaledNormSq h'.fst (ball (coordIso e p') R) R) with hNr
  have hNr_eq : Nr = NR := by
    rw [hNr, hNR]
    congr 1
    have h := scaledNormSq_isoPair L Metric.isOpen_ball.measurableSet
      (rotE_preimage_ball_center e b t p R) h R
    simpa [h', L, p', NR, Nr] using h
  refine ⟨fun D => ?_, fun i => ?_⟩
  · obtain ⟨τ, hτ, hyp⟩ := hD0 D
    refine ⟨τ, ?_, ?_⟩
    · rw [hNr_eq] at hτ; exact hτ
    · intro y hy hyr
      have hδR : ‖y - p‖ < R := by
        have : ‖y - p‖ < c * R := hyr
        nlinarith [hR, hc1]
      let y' : RealConeModel κ ι := coneRot b (-t) y
      have hy'reg : y' ∈ regularModel κ ι :=
        (swarm_regularModel_coneRot_iff b (-t) y).mpr hy
      have hy'dist : ‖y' - p'‖ = ‖y - p‖ := by
        rw [show y' - p' = coneRot b (-t) (y - p) by simp [y', p', map_sub]]
        exact (coneRot b (-t)).norm_map (y - p)
      have hy'mem : y' ∈ coordIso e ⁻¹' ball (coordIso e p') R ∩ regularModel κ ι := by
        refine ⟨?_, hy'reg⟩
        rw [mem_preimage, mem_ball, dist_eq_norm]
        have hdistE : ‖(coordIso e) y' - (coordIso e) p'‖ = ‖y' - p'‖ := by
          rw [← map_sub, (coordIso e).norm_map, hy'dist]
        rw [hdistE, hy'dist]
        exact hδR
      have hopen : IsOpen (coordIso e ⁻¹' ball (coordIso e p') R ∩ regularModel κ ι) :=
        (Metric.isOpen_ball.preimage (coordIso e).continuous).inter isOpen_regularModel
      have hcontU' : ContDiffAt ℝ 2 U' y' :=
        hU'.contDiffOn.contDiffAt (hopen.mem_nhds hy'mem)
      have hDval : D.eval U y = D.eval U' y' := by
        have hUeq : U = fun z => U' (coneRot b (-t) z) := by
          funext z
          simp only [U', Function.comp_apply]
          rw [coneRot_add]
          simp [coneRot_apply, coneRotₗ_zero]
        rw [hUeq]
        exact D2Op_eval_coneRot b (-t) U' y hy hcontU' D
      have hbound := hyp y' hy'reg (by rw [hy'dist]; exact hyr)
      rw [hy'dist, hNr_eq] at hbound
      rwa [hDval]
  · obtain ⟨τ, hτ, hyp⟩ := hiD0 i
    refine ⟨τ, ?_, ?_⟩
    · rw [hNr_eq] at hτ; exact hτ
    · intro y hy hyr
      have hδR : ‖y - p‖ < R := by
        have : ‖y - p‖ < c * R := hyr
        nlinarith [hR, hc1]
      let y' : RealConeModel κ ι := coneRot b (-t) y
      have hy'reg : y' ∈ regularModel κ ι :=
        (swarm_regularModel_coneRot_iff b (-t) y).mpr hy
      have hy'dist : ‖y' - p'‖ = ‖y - p‖ := by
        rw [show y' - p' = coneRot b (-t) (y - p) by simp [y', p', map_sub]]
        exact (coneRot b (-t)).norm_map (y - p)
      have hy'mem : y' ∈ coordIso e ⁻¹' ball (coordIso e p') R ∩ regularModel κ ι := by
        refine ⟨?_, hy'reg⟩
        rw [mem_preimage, mem_ball, dist_eq_norm]
        have hdistE : ‖(coordIso e) y' - (coordIso e) p'‖ = ‖y' - p'‖ := by
          rw [← map_sub, (coordIso e).norm_map, hy'dist]
        rw [hdistE, hy'dist]
        exact hδR
      have hopen : IsOpen (coordIso e ⁻¹' ball (coordIso e p') R ∩ regularModel κ ι) :=
        (Metric.isOpen_ball.preimage (coordIso e).continuous).inter isOpen_regularModel
      have hcontU' : ContDiffAt ℝ 2 U' y' :=
        hU'.contDiffOn.contDiffAt (hopen.mem_nhds hy'mem)
      have hfd_eq : fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) =
          fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr i) 1) := by
        have hUeq : U = U' ∘ (fun z : RealConeModel κ ι => coneRot b (-t) z) := by
          funext z
          simp only [Function.comp_apply, U']
          rw [coneRot_add]
          simp [coneRot_apply, coneRotₗ_zero]
        have hUdiff : DifferentiableAt ℝ U' y' := hcontU'.differentiableAt (by norm_num)
        have hLdiff : DifferentiableAt ℝ (fun z : RealConeModel κ ι => coneRot b (-t) z) y :=
          ((coneRot b (-t)).toContinuousLinearEquiv.toContinuousLinearMap).differentiableAt
        have hcomp := fderiv_comp (𝕜 := ℝ) y hUdiff hLdiff
        have hfL : fderiv ℝ (fun z : RealConeModel κ ι => coneRot b (-t) z) y =
            ((coneRot b (-t)).toContinuousLinearEquiv.toContinuousLinearMap : RealConeModel κ ι →L[ℝ] RealConeModel κ ι) :=
          ((coneRot b (-t)).toContinuousLinearEquiv.toContinuousLinearMap).fderiv
        rw [hUeq, hcomp, hfL]
        change fderiv ℝ U' y' ((coneRot b (-t)) (EuclideanSpace.single (Sum.inr i) 1)) =
          fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr i) 1)
        have hvec : (coneRot b (-t)) (EuclideanSpace.single (Sum.inr i) 1) =
            EuclideanSpace.single (Sum.inr i) 1 := by
          apply RealConeModel.ext_cone_eucl
          · intro a
            rw [coneRot_apply, cone_coneRotₗ]
            simp [RealConeModel.cone_single_inr]
          · intro j
            rw [coneRot_apply, eucl_coneRotₗ]
        rw [hvec]
      have hbound := hyp y' hy'reg (by rw [hy'dist]; exact hyr)
      rw [hy'dist, hNr_eq] at hbound
      rw [hfd_eq]
      exact hbound



/-- The `IsRep` statement for a pair obtained by flattening transport, restricted to a ball
contained in the image of the flattening map. -/
theorem isRep_flatten_restrict [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {h : L2Pair volume Ω}
    {h' : L2Pair volume (flatMapE β b e e' '' Ω)}
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e h U)
    (hae : ∀ᵐ x ∂volume.restrict Ω, h'.fst (flatMapE β b e e' x) = h.fst x)
    {p' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)} {R0 : ℝ}
    (hTmeas : MeasurableSet (flatMapE β b e e' '' Ω))
    (hsub : ball (coordIso e' p') R0 ⊆ flatMapE β b e e' '' Ω) :
    IsRep e' (L2Pair.restrict hsub h') (fun z => U (unflatten β b z)) := by
  let Φ := flatMapE β b e e'
  let Ψ := flatMapEInv β b e e'
  let U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ :=
    fun z => U (unflatten β b z)
  have hJ0 : ENNReal.ofReal (β b).beta ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (β b).pos
  have hΨmp := m9measurePreserving_flatMapEInv β b hb e e' hΩ hs
  have hT : Φ '' Ω = flatMapE β b e e' '' Ω := rfl
  refine ⟨?_, ?_⟩
  · -- almost everywhere equality on the ball
    have hPsrc : ∀ᵐ x ∂volume.restrict Ω,
        h'.fst (Φ x) = U ((coordIso e).symm x) := by
      filter_upwards [hae, hU.ae_eq] with x h1 h2
      rw [h1, h2]
    have hPsrc_scaled : ∀ᵐ x ∂(ENNReal.ofReal (β b).beta • volume.restrict Ω),
        h'.fst (Φ x) = U ((coordIso e).symm x) :=
      (Measure.ae_ennreal_smul_measure_iff hJ0).mpr hPsrc
    have hQT : ∀ᵐ y ∂volume.restrict (Φ '' Ω),
        h'.fst y = U ((coordIso e).symm (Ψ y)) := by
      have htmp := hΨmp.quasiMeasurePreserving.ae hPsrc_scaled
      filter_upwards [htmp, ae_restrict_mem hTmeas] with y hy hmem
      have hΦΨ : Φ (flatMapEInv β b e e' y) = y :=
        flatMapE_apply_flatMapEInv_of_mem_image β b hb e e' hs hmem
      rw [hΦΨ] at hy
      simpa [Ψ] using hy
    have hQball : ∀ᵐ y ∂volume.restrict (ball (coordIso e' p') R0),
        h'.fst y = U ((coordIso e).symm (Ψ y)) :=
      ae_restrict_of_ae_restrict_of_subset hsub hQT
    have hUball : (L2Pair.restrict hsub h').fst =ᵐ[volume.restrict (ball (coordIso e' p') R0)]
        fun z => U' ((coordIso e').symm z) := by
      filter_upwards [hQball, restrictLp_ae hsub h'.fst] with z hz hzres
      rw [L2Pair.restrict_fst, hzres, hz]
      simp [U', Ψ, flatMapEInv, unflatten]
    simpa [L2Pair.restrict_fst, U'] using hUball
  · -- smoothness on the ball
    have hSopen : IsOpen (coordIso e' ⁻¹' ball (coordIso e' p') R0 ∩
        regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :=
      (isOpen_ball.preimage (coordIso e').continuous).inter isOpen_regularModel
    intro zE hzE
    rw [contDiffWithinAt_iff_contDiffAt (hSopen.mem_nhds hzE)]
    have hzE_ball : coordIso e' zE ∈ ball (coordIso e' p') R0 := hzE.1
    have hzE_reg : zE ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := hzE.2
    have hzE_T : coordIso e' zE ∈ Φ '' Ω := hsub hzE_ball
    obtain ⟨x, hxΩ, hxeq⟩ := hzE_T
    let y : RealConeModel κ ι := (coordIso e).symm x
    let z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := (coordIso e').symm (Φ x)
    have hzE_eq : zE = z := by
      have h := congrArg (coordIso e').symm hxeq
      simp only [LinearIsometryEquiv.symm_apply_apply] at h
      exact h.symm
    have hz_eq : z = flatten β b y := by
      simp [z, y, Φ, flatMapE]
    have hz_reg : z ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := by
      rwa [hzE_eq] at hzE_reg
    have hy_slit : y.cone b ∈ Complex.slitPlane := hs x hxΩ
    have hy_reg : y ∈ regularModel κ ι := by
      intro a
      by_cases hab : a = b
      · subst hab
        exact Complex.slitPlane_ne_zero hy_slit
      · have hzcone : z.cone ⟨a, hab⟩ ≠ 0 := fun h0 => hz_reg ⟨a, hab⟩ h0
        simpa [hz_eq, flatten_cone] using hzcone
    have hy_x : y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι := by
      refine ⟨?_, hy_reg⟩
      simpa [y] using hxΩ
    have hcontU : ContDiffAt ℝ 2 U y :=
      hU.contDiffOn.contDiffAt
        (((hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel).mem_nhds hy_x)
    have htarget_slit : targetPlane (κ := κ) (ι := ι) b z ∈ Complex.slitPlane := by
      rw [hz_eq]
      exact targetPlane_flatten_mem_slitPlane β b hb hy_slit
    have hcont_unflat : ContDiffAt ℝ 2 (fun w => unflatten β b w) z :=
      (contDiffAt_unflatten β b htarget_slit).of_le (by norm_num)
    have hunf_z : unflatten β b z = y := by
      rw [hz_eq]
      exact unflatten_flatten β b hb hy_slit
    have hcontU' : ContDiffAt ℝ 2 U (unflatten β b z) := by
      rwa [hunf_z]
    have hcomp : ContDiffAt ℝ 2 U' z := hcontU'.comp z hcont_unflat
    rw [hzE_eq]
    exact hcomp


/-- `scaledNormSq` is the `L²` norm squared divided by `ρ ^ d`. -/
theorem scaledNormSq_eq_norm_sq [NeZero d] {B : Set 𝔼} {ρ : ℝ}
    (f : Lp ℝ 2 (volume.restrict B)) :
    scaledNormSq (f : 𝔼 → ℝ) B ρ = (ρ ^ d)⁻¹ * ‖f‖ ^ 2 := by
  rw [scaledNormSq, norm_sq_eq_integral_L2 f]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs, sq_abs]


/-- Uniform version of `eval_flatten_aux` over all second-order operators. -/
theorem eval_flatten_uniform (β : κ → ConeAngle) (b : κ) :
    ∃ (m : D2Op β ι → Fin 3 → ℝ → ℝ)
      (Dsm : D2Op β ι → Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m1 : D2Op β ι → Fin 2 → ℝ → ℝ) (M0 : ℝ), 0 ≤ M0 ∧
      (∀ D j, Differentiable ℝ (m D j) ∧
        ∀ t, |m D j t| ≤ M0 ∧ |deriv (m D j) t| ≤ M0) ∧
      (∀ D j, Differentiable ℝ (m1 D j) ∧
        ∀ t, |m1 D j t| ≤ M0 ∧ |deriv (m1 D j) t| ≤ M0) ∧
      ∀ (U : RealConeModel κ ι → ℝ)
        (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
        (y : RealConeModel κ ι), y ∈ regularModel κ ι → y.cone b ∈ Complex.slitPlane →
        ContDiffAt ℝ 2 U' (flatten β b y) → U =ᶠ[𝓝 y] (fun z => U' (flatten β b z)) →
        ∀ D : D2Op β ι, D.eval U y =
          ∑ j, m D j (y.cone b).arg * (Dsm D j).eval U' (flatten β b y) +
            ‖y.cone b‖⁻¹ * ∑ i, m1 D i (y.cone b).arg *
              fderiv ℝ U' (flatten β b y)
                (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) := by
  classical
  letI : Fintype (D2Op β ι) := Fintype.ofFinite (D2Op β ι)
  choose m Dsm m1 M hprops using
    fun D : D2Op β ι => eval_flatten_aux (β := β) b D
  let M0 : ℝ := ∑ D : D2Op β ι, max (M D) 0
  have hM0 : 0 ≤ M0 := Finset.sum_nonneg fun D _ => le_max_right _ _
  have hMle : ∀ D, M D ≤ M0 := by
    intro D
    have h1 : M D ≤ max (M D) 0 := le_max_left _ _
    have h2 : max (M D) 0 ≤ M0 := by
      refine Finset.single_le_sum (f := fun D => max (M D) 0)
        (fun D _ => le_max_right _ _) (Finset.mem_univ D)
    exact h1.trans h2
  refine ⟨m, Dsm, m1, M0, hM0, ?_, ?_, ?_⟩
  · intro D j
    obtain ⟨hP1, hP2, hP3⟩ := hprops D
    obtain ⟨hdiff, hbd⟩ := hP1 j
    exact ⟨hdiff, fun t => ⟨(hbd t).1.trans (hMle D), (hbd t).2.trans (hMle D)⟩⟩
  · intro D j
    obtain ⟨hP1, hP2, hP3⟩ := hprops D
    obtain ⟨hdiff, hbd⟩ := hP2 j
    exact ⟨hdiff, fun t => ⟨(hbd t).1.trans (hMle D), (hbd t).2.trans (hMle D)⟩⟩
  · intro U U' y hy hslit hU' hUeq D
    exact (hprops D).2.2 U U' y hy hslit hU' hUeq


theorem div_mul_inv_eq (a b c : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
    a / (c * b) = (a / b) * c⁻¹ := by
  field_simp [hb, hc]

theorem inv_mul_sq (a b : ℝ) : (b * a)⁻¹ ^ 2 = b⁻¹ ^ 2 * a⁻¹ ^ 2 := by
  rw [mul_inv, mul_pow]

set_option maxHeartbeats 4000000 in
/-- Far-field Hölder estimate at a point whose `b`-cone coordinate is positive real. -/
theorem harmonicHolder_far_pos [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (b : κ)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {C0 c0 : ℝ} (hc0 : 0 < c0)
    (hIH : ∀ (p' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) (R' : ℝ), 0 < R' →
      HarmonicHolderAt (fun a : {a : κ // a ≠ b} => β a.1) e' μ C0 c0 p' R') :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R → R ≤ ‖p.cone b‖ / 2 →
      (∃ t0 : ℝ, 0 < t0 ∧ p.cone b = (t0 : ℂ)) → HarmonicHolderAt β e μ C c p R := by
  classical
  obtain ⟨cfl, hcfl, hflat⟩ := flatten_ball (ι := ι) β b (hβ b).le
  obtain ⟨m, Dsm, m1, M0, hM0, hm_bd, hm1_bd, hformula⟩ :=
    eval_flatten_uniform (ι := ι) β b
  set Q : ℝ := cfl⁻¹ with hQ
  set A : ℝ := 1 + Q with hA
  set KN : ℝ := √((β b).beta * Q ^ d) with hKN
  set c : ℝ := min (min (c0 * cfl / 4) (cfl / 4)) (1 / 4) with hcdef
  have hQ0 : 0 ≤ Q := by positivity
  have hQpos : 0 < Q := by rw [hQ]; positivity
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hA0 : 0 ≤ A := by linarith
  have hKN0 : 0 ≤ KN := Real.sqrt_nonneg _
  have hc0' : 0 < c := by
    rw [hcdef]
    exact lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hc_le_c0fl : c ≤ c0 * cfl := by
    calc c ≤ c0 * cfl / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
      _ ≤ c0 * cfl := by nlinarith [hc0, hcfl]
  have hc_le_cfl : c ≤ cfl := by
    calc c ≤ cfl / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
      _ ≤ cfl := by linarith [hcfl]
  have hc_le_quarter : c ≤ 1 / 4 := min_le_right _ _
  set C1 : ℝ := (1 + |C0|) * (1 + M0) * (1 + KN) * A ^ (4 + μ) with hC1def
  set C : ℝ := C1 * 100 with hCdef
  have hApow0 : 0 ≤ A ^ (4 + μ) := Real.rpow_nonneg hA0 _
  have hC10 : 0 ≤ C1 := by
    rw [hC1def]; positivity
  have hC_ge_C1 : C1 ≤ C := by
    rw [hCdef]; nlinarith [hC10]
  have hC10_le : 10 * C1 ≤ C := by
    rw [hCdef]; nlinarith [hC10]
  have hC0nonneg : 0 ≤ C := by positivity
  have hQpow_le : ∀ e : ℝ, 0 ≤ e → e ≤ 4 + μ → Q ^ e ≤ A ^ (4 + μ) := by
    intro e he0 hee
    calc Q ^ e ≤ A ^ e := Real.rpow_le_rpow hQ0 (by rw [hA]; linarith) he0
      _ ≤ A ^ (4 + μ) := Real.rpow_le_rpow_of_exponent_le hA1 hee
  have hmaster : ∀ {a b' cc' e k : ℝ}, 0 ≤ a → a ≤ 1 + |C0| → 0 ≤ b' → b' ≤ 1 + M0 →
      0 ≤ cc' → cc' ≤ 1 + KN → 0 ≤ e → e ≤ 4 + μ → 0 ≤ k → k ≤ 10 →
      a * b' * cc' * Q ^ e * k ≤ 10 * C1 := by
    intro a b' cc' e k ha hab hb hbb hcc hccb he0 hee hk hkk
    rw [hC1def]
    calc a * b' * cc' * Q ^ e * k
        ≤ (1 + |C0|) * (1 + M0) * (1 + KN) * A ^ (4 + μ) * 10 := by
          gcongr
          · exact hQpow_le e he0 hee
      _ = _ := by ring
  refine ⟨C, c, hc0', ?_⟩
  intro p R hR hRt0 hp_pos
  obtain ⟨t0, ht0, hpcone⟩ := hp_pos
  have hRt : R ≤ t0 / 2 := by
    have : ‖p.cone b‖ = t0 := by rw [hpcone]; simp [abs_of_pos ht0]
    linarith
  set p' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := flatten β b p with hp'
  set R0 : ℝ := cfl * R with hR0def
  have hR0 : 0 < R0 := mul_pos hcfl hR
  have hflatp := hflat p t0 R ht0 hpcone hR hRt
  obtain ⟨hflat_slit, hflat_lip⟩ := hflatp
  have hflat_sub : ball (coordIso e' p') R0 ⊆
      flatMapE β b e e' '' ball (coordIso e p) R := by
    intro z hz
    have hz' : ‖(coordIso e').symm z - p'‖ < R0 := by
      have hdist : ‖(coordIso e').symm z - p'‖ = ‖z - coordIso e' p'‖ := by
        rw [show (coordIso e').symm z - p' = (coordIso e').symm (z - coordIso e' p') by
          simp [map_sub]]
        exact (coordIso e').symm.norm_map (z - coordIso e' p')
      rw [hdist]
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzball : (coordIso e').symm z ∈ Metric.ball (flatten β b p) (cfl * R) := by
      simpa [p', R0, Metric.mem_ball, dist_eq_norm] using hz'
    obtain ⟨y, hy, hyz⟩ := hflat_lip hzball
    refine ⟨coordIso e y, ?_, ?_⟩
    · have hynorm : ‖y - p‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      rw [Metric.mem_ball, dist_eq_norm]
      have h := (coordIso e).norm_map (y - p)
      rw [map_sub] at h
      rw [h]
      exact hynorm
    · simp only [flatMapE]
      rw [LinearIsometryEquiv.symm_apply_apply, hyz]
      exact (coordIso e').apply_symm_apply z
  intro h U hh hU
  have hΩ : IsOpen (ball (coordIso e p) R) := isOpen_ball
  have hs : ∀ x ∈ ball (coordIso e p) R,
      ((coordIso e).symm x).cone b ∈ Complex.slitPlane := by
    intro x hx
    have hxball : (coordIso e).symm x ∈ Metric.ball p R := by
      rw [← swarm_preimage_ball_coordIso e p R, mem_preimage,
        LinearIsometryEquiv.apply_symm_apply]
      exact hx
    exact (hflat_slit _ hxball).1
  obtain ⟨hTopen, hTinj, F', h', hweakF', haeF, haev, hnormF, hnormv⟩ :=
    flatten_transport β b (hβ b).le e e' hΩ hs hh (flatMapE β b e e') (fun x => rfl)
  have hTmeas : MeasurableSet (flatMapE β b e e' '' ball (coordIso e p) R) :=
    hTopen.measurableSet
  have hF'0 : F' = 0 := by
    have h0 : ‖F'‖ = 0 := by
      have hsq : ‖F'‖ ^ 2 = 0 := by simpa using hnormF
      nlinarith [norm_nonneg F']
    exact norm_eq_zero.mp h0
  have hweak0 : (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution 0 h' := by
    simpa [hF'0] using hweakF'
  let hball : L2Pair volume (ball (coordIso e' p') R0) :=
    L2Pair.restrict hflat_sub h'
  have hballWeak : (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution 0 hball := by
    have hres := hweak0.restrict hflat_sub
    rw [map_zero] at hres
    simpa [hball] using hres
  let U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ :=
    fun z => U (unflatten β b z)
  have hballRep : IsRep e' hball U' :=
    isRep_flatten_restrict (β := β) (e := e) (b := b) (e' := e') (hβ b).le hΩ hs hU
      haev hTmeas hflat_sub
  obtain ⟨hDsmall, hismall⟩ := hIH p' R0 hR0 hball U' hballWeak hballRep
  set NR : ℝ := √(scaledNormSq h.fst (ball (coordIso e p) R) R) with hNRdef
  set N0 : ℝ := √(scaledNormSq hball.fst (ball (coordIso e' p') R0) R0) with hN0def
  have hNR0 : 0 ≤ NR := Real.sqrt_nonneg _
  have hN00 : 0 ≤ N0 := Real.sqrt_nonneg _
  have hscR0 : 0 ≤ scaledNormSq h.fst (ball (coordIso e p) R) R := by
    rw [scaledNormSq]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hR.le _))
      (integral_nonneg fun x => sq_nonneg _)
  have hN0_le : N0 ≤ KN * NR := by
    have hsc0 : 0 ≤ scaledNormSq hball.fst (ball (coordIso e' p') R0) R0 := by
      rw [scaledNormSq]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hR0.le _))
        (integral_nonneg fun x => sq_nonneg _)
    have hNRsq : NR ^ 2 = scaledNormSq h.fst (ball (coordIso e p) R) R := by
      rw [hNRdef, Real.sq_sqrt hscR0]
    have hN0sq : N0 ^ 2 = scaledNormSq hball.fst (ball (coordIso e' p') R0) R0 := by
      rw [hN0def, Real.sq_sqrt hsc0]
    have hKNsq : KN ^ 2 = (β b).beta * Q ^ d := by
      rw [hKN, Real.sq_sqrt]
      exact mul_nonneg (β b).pos.le (pow_nonneg hQ0 d)
    have hmain : scaledNormSq hball.fst (ball (coordIso e' p') R0) R0 ≤
        (β b).beta * Q ^ d * scaledNormSq h.fst (ball (coordIso e p) R) R := by
      have h1 : scaledNormSq hball.fst (ball (coordIso e' p') R0) R0 =
          (R0 ^ d)⁻¹ * ‖hball.fst‖ ^ 2 := by
        rw [scaledNormSq_eq_norm_sq]
      have h2 : ‖hball.fst‖ ^ 2 ≤ ‖h'.fst‖ ^ 2 := by
        rw [show hball.fst = restrictLp hflat_sub h'.fst from L2Pair.restrict_fst hflat_sub h']
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_restrictLp_le hflat_sub h'.fst) 2
      have h3 : ‖h.fst‖ ^ 2 = R ^ d * scaledNormSq h.fst (ball (coordIso e p) R) R := by
        have hsh := scaledNormSq_eq_norm_sq (d := d) (B := ball (coordIso e p) R) (ρ := R) h.fst
        rw [hsh]
        field_simp [pow_ne_zero d hR.ne']
      calc scaledNormSq hball.fst (ball (coordIso e' p') R0) R0
          = (R0 ^ d)⁻¹ * ‖hball.fst‖ ^ 2 := h1
        _ ≤ (R0 ^ d)⁻¹ * ‖h'.fst‖ ^ 2 := by gcongr
        _ = (R0 ^ d)⁻¹ * ((β b).beta * ‖h.fst‖ ^ 2) := by rw [hnormv]
        _ = (β b).beta * ((R0 ^ d)⁻¹ * (R ^ d * scaledNormSq h.fst (ball (coordIso e p) R) R)) := by
            rw [h3]; ring
        _ = (β b).beta * Q ^ d * scaledNormSq h.fst (ball (coordIso e p) R) R := by
            have hratio : R / R0 = Q := by
              rw [hQ, hR0def]
              field_simp [hcfl.ne', hR.ne']
            have hpowratio : (R0 ^ d)⁻¹ * R ^ d = Q ^ d := by
              rw [← hratio, div_pow, div_eq_mul_inv]
              ring
            rw [← hpowratio]; ring
    have hsqle : N0 ^ 2 ≤ (KN * NR) ^ 2 := by
      rw [hN0sq, mul_pow, hKNsq, hNRsq]
      exact hmain
    exact (pow_le_pow_iff_left₀ hN00 (mul_nonneg hKN0 hNR0) two_ne_zero).mp (by
      simpa [mul_pow] using hsqle)
  refine ⟨fun D => ?_, fun i => ?_⟩
  · -- estimate for a second-order operator `D`
    have hDex : ∀ j : Fin 3, ∃ τ : ℝ,
        |τ| ≤ C0 * R0⁻¹ ^ 2 * N0 ∧
        ∀ y' ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2), ‖y' - p'‖ < c0 * R0 →
          |(Dsm D j).eval U' y' - τ| ≤
            C0 * (‖y' - p'‖ / R0) ^ μ * R0⁻¹ ^ 2 * N0 :=
      fun j => hDsmall (Dsm D j)
    choose τj hτj_bd hτj_h using hDex
    have hIex : ∀ i : Fin 2, ∃ τ : ℝ,
        |τ| ≤ C0 * R0⁻¹ * N0 ∧
        ∀ y' ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2), ‖y' - p'‖ < c0 * R0 →
          |fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τ| ≤
            C0 * (‖y' - p'‖ / R0) ^ μ * R0⁻¹ * N0 :=
      fun i => hismall (Sum.inr i)
    choose τi hτi_bd hτi_h using hIex
    have hτj_le : ∀ j : Fin 3, |τj j| ≤ |C0| * R0⁻¹ ^ 2 * N0 := by
      intro j
      have hB0 : 0 ≤ (R0⁻¹ ^ 2 * N0) := by positivity
      have h1 := mul_le_mul_of_nonneg_right (le_abs_self C0) hB0
      calc |τj j| ≤ C0 * R0⁻¹ ^ 2 * N0 := hτj_bd j
        _ = C0 * (R0⁻¹ ^ 2 * N0) := by ring
        _ ≤ |C0| * (R0⁻¹ ^ 2 * N0) := h1
        _ = |C0| * R0⁻¹ ^ 2 * N0 := by ring
    have hτi_le : ∀ i : Fin 2, |τi i| ≤ |C0| * R0⁻¹ * N0 := by
      intro i
      have hB0 : 0 ≤ (R0⁻¹ * N0) := by positivity
      have h1 := mul_le_mul_of_nonneg_right (le_abs_self C0) hB0
      calc |τi i| ≤ C0 * R0⁻¹ * N0 := hτi_bd i
        _ = C0 * (R0⁻¹ * N0) := by ring
        _ ≤ |C0| * (R0⁻¹ * N0) := h1
        _ = |C0| * R0⁻¹ * N0 := by ring
    let τ : ℝ := (∑ j : Fin 3, m D j 0 * τj j) +
      t0⁻¹ * (∑ i : Fin 2, m1 D i 0 * τi i)
    have hR0_inv : R0⁻¹ = Q * R⁻¹ := by
      rw [hQ, hR0def]
      field_simp [hcfl.ne', hR.ne']
    have hR0_inv_sq : R0⁻¹ ^ 2 = Q ^ 2 * R⁻¹ ^ 2 := by
      rw [hR0_inv]; ring
    have hτ_bd : |τ| ≤ C * R⁻¹ ^ 2 * NR := by
      have hsumj : |∑ j : Fin 3, m D j 0 * τj j| ≤
          3 * (M0 * (|C0| * R0⁻¹ ^ 2 * N0)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
            |m D j 0 * τj j| ≤ M0 * (|C0| * R0⁻¹ ^ 2 * N0) := by
          intro j _
          rw [abs_mul]
          have hm := (hm_bd D j).2 0
          have h0 : 0 ≤ |C0| * R0⁻¹ ^ 2 * N0 := by positivity
          exact mul_le_mul hm.1 (hτj_le j) (abs_nonneg _) hM0
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [nsmul_eq_mul]
      have hsumi : |∑ i : Fin 2, m1 D i 0 * τi i| ≤
          2 * (M0 * (|C0| * R0⁻¹ * N0)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
            |m1 D i 0 * τi i| ≤ M0 * (|C0| * R0⁻¹ * N0) := by
          intro i _
          rw [abs_mul]
          have hm := (hm1_bd D i).2 0
          have h0 : 0 ≤ |C0| * R0⁻¹ * N0 := by positivity
          exact mul_le_mul hm.1 (hτi_le i) (abs_nonneg _) hM0
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [nsmul_eq_mul]
      have ht0inv : t0⁻¹ ≤ (2 * R)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      have ht0inv0 : 0 ≤ t0⁻¹ := by positivity
      have hcoef : 4 * (M0 * |C0| * KN * Q ^ 2 * 1) ≤ C := by
        have hbase := hmaster (a := |C0|) (b' := M0) (cc' := KN) (e := 2) (k := 4)
          (abs_nonneg C0) (by linarith) hM0 (by linarith) hKN0 (by linarith)
          (by norm_num) (by linarith [hμ0]) (by norm_num) (by norm_num)
        have hbase' : M0 * |C0| * KN * Q ^ 2 * 4 ≤ 10 * C1 := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using hbase
        have h10C : 10 * C1 ≤ C := hC10_le
        calc 4 * (M0 * |C0| * KN * Q ^ 2 * 1)
            = M0 * |C0| * KN * Q ^ 2 * 4 := by ring
          _ ≤ 10 * C1 := hbase'
          _ ≤ C := h10C
      have hkey : 3 * (M0 * (|C0| * R0⁻¹ ^ 2 * N0)) +
            t0⁻¹ * (2 * (M0 * (|C0| * R0⁻¹ * N0))) ≤ C * R⁻¹ ^ 2 * NR := by
        calc 3 * (M0 * (|C0| * R0⁻¹ ^ 2 * N0)) +
              t0⁻¹ * (2 * (M0 * (|C0| * R0⁻¹ * N0)))
            ≤ 3 * (M0 * (|C0| * (Q ^ 2 * R⁻¹ ^ 2) * (KN * NR))) +
              (2 * R)⁻¹ * (2 * (M0 * (|C0| * (Q * R⁻¹) * (KN * NR)))) := by
              simp_rw [hR0_inv_sq, hR0_inv]
              gcongr
          _ = (M0 * |C0| * KN * (3 * Q ^ 2 + Q)) * R⁻¹ ^ 2 * NR := by
              field_simp [hR.ne']
          _ ≤ C * R⁻¹ ^ 2 * NR := by
              have hsumQ : 3 * Q ^ 2 + Q ≤ 4 * A ^ (4 + μ) := by
                have h1 : Q ^ 2 ≤ A ^ (4 + μ) := by
                  simpa [Real.rpow_two] using hQpow_le 2 (by norm_num) (by linarith)
                have h2 : Q ≤ A ^ (4 + μ) := by
                  simpa [Real.rpow_one] using hQpow_le 1 (by norm_num) (by linarith)
                nlinarith [h1, h2, hQ0]
              have hcoef2 : M0 * |C0| * KN * (3 * Q ^ 2 + Q) ≤ C := by
                have hMle : M0 ≤ 1 + M0 := by linarith
                have hCle : |C0| ≤ 1 + |C0| := by linarith
                have hKNle : KN ≤ 1 + KN := by linarith
                have hstep : M0 * |C0| * KN ≤ (1 + M0) * (1 + |C0|) * (1 + KN) := by
                  calc M0 * |C0| * KN ≤ M0 * |C0| * (1 + KN) := by
                        exact mul_le_mul_of_nonneg_left hKNle (by positivity)
                    _ ≤ M0 * (1 + |C0|) * (1 + KN) := by
                        exact mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hCle hM0) (by positivity)
                    _ ≤ (1 + M0) * (1 + |C0|) * (1 + KN) := by
                        exact mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right hMle (by positivity)) (by positivity)
                calc M0 * |C0| * KN * (3 * Q ^ 2 + Q)
                    ≤ ((1 + M0) * (1 + |C0|) * (1 + KN)) * (4 * A ^ (4 + μ)) := by
                      exact mul_le_mul hstep hsumQ (by positivity) (by positivity)
                  _ ≤ (1 + M0) * (1 + |C0|) * (1 + KN) * A ^ (4 + μ) * 100 := by
                      have hprod0 : 0 ≤ (1 + M0) * (1 + |C0|) * (1 + KN) := by positivity
                      nlinarith [hApow0, hprod0]
                  _ = C := by rw [hCdef, hC1def]; ring
              have hR2 : 0 ≤ R⁻¹ ^ 2 * NR := by positivity
              calc (M0 * |C0| * KN * (3 * Q ^ 2 + Q)) * R⁻¹ ^ 2 * NR
                  = (M0 * |C0| * KN * (3 * Q ^ 2 + Q)) * (R⁻¹ ^ 2 * NR) := by ring
                _ ≤ C * (R⁻¹ ^ 2 * NR) := by gcongr
                _ = C * R⁻¹ ^ 2 * NR := by ring
      calc |τ| = |(∑ j : Fin 3, m D j 0 * τj j) +
            t0⁻¹ * (∑ i : Fin 2, m1 D i 0 * τi i)| := rfl
        _ ≤ |∑ j : Fin 3, m D j 0 * τj j| +
            |t0⁻¹ * (∑ i : Fin 2, m1 D i 0 * τi i)| := abs_add_le _ _
        _ ≤ 3 * (M0 * (|C0| * R0⁻¹ ^ 2 * N0)) +
            t0⁻¹ * (2 * (M0 * (|C0| * R0⁻¹ * N0))) := by
            rw [abs_mul, abs_of_nonneg ht0inv0]
            exact add_le_add hsumj (mul_le_mul_of_nonneg_left hsumi ht0inv0)
        _ ≤ C * R⁻¹ ^ 2 * NR := hkey
    refine ⟨τ, hτ_bd, ?_⟩
    intro y hy hyr
    have hδR : ‖y - p‖ < R := by
      have : ‖y - p‖ < c * R := hyr
      nlinarith [hR, hc_le_quarter]
    have hδ0 : 0 ≤ ‖y - p‖ := norm_nonneg _
    have hu_nonneg : 0 ≤ ‖y - p‖ / R := div_nonneg hδ0 hR.le
    have hu_lt : ‖y - p‖ / R < 1 := (div_lt_one hR).mpr hδR
    have hu_le_one : ‖y - p‖ / R ≤ 1 := hu_lt.le
    have hu_le_rpow : ‖y - p‖ / R ≤ (‖y - p‖ / R) ^ μ := by
      rcases eq_or_lt_of_le hu_nonneg with h0 | hpos
      · rw [← h0]
        simp [Real.zero_rpow hμ0.ne']
      · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hu_le_one hμ1
    have hrpow_nonneg : 0 ≤ (‖y - p‖ / R) ^ μ := Real.rpow_nonneg hu_nonneg _
    have hδc0 : ‖y - p‖ < c0 * R0 := by
      have : ‖y - p‖ < c * R := hyr
      have hcR : c * R ≤ c0 * R0 := by
        rw [hR0def]
        calc c * R ≤ (c0 * cfl) * R := by gcongr
          _ = c0 * (cfl * R) := by ring
      exact this.trans_le hcR
    have hyball : y ∈ Metric.ball p R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hδR
    obtain ⟨hslit, hlip⟩ := hflat_slit y hyball
    let y' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := flatten β b y
    have hy'reg : y' ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := by
      intro a
      change (flatten β b y).cone a ≠ 0
      rw [flatten_cone]
      exact hy a.1
    have hy'dist : ‖y' - p'‖ ≤ ‖y - p‖ := by simpa [y', p'] using hlip
    have hy'memR0 : ‖y' - p'‖ < R0 := by
      have : ‖y - p‖ < c * R := hyr
      have hcR : c * R ≤ R0 := by
        rw [hR0def]
        calc c * R ≤ cfl * R := by gcongr
          _ = R0 := by rw [hR0def]
      exact lt_of_le_of_lt hy'dist (this.trans_le hcR)
    have hy'memc0 : ‖y' - p'‖ < c0 * R0 := lt_of_le_of_lt hy'dist hδc0
    have hcontU' : ContDiffAt ℝ 2 U' y' := by
      have hopen : IsOpen (coordIso e' ⁻¹' ball (coordIso e' p') R0 ∩
          regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :=
        (isOpen_ball.preimage (coordIso e').continuous).inter isOpen_regularModel
      have hmem : y' ∈ coordIso e' ⁻¹' ball (coordIso e' p') R0 ∩
          regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := by
        refine ⟨?_, hy'reg⟩
        rw [mem_preimage, mem_ball, dist_eq_norm, ← map_sub, (coordIso e').norm_map]
        exact hy'memR0
      exact hballRep.contDiffOn.contDiffAt (hopen.mem_nhds hmem)
    have hUeq : U =ᶠ[𝓝 y] fun z => U' (flatten β b z) := by
      have hopenSlit : IsOpen {z : RealConeModel κ ι | z.cone b ∈ Complex.slitPlane} :=
        Complex.isOpen_slitPlane.preimage (continuous_cone b)
      filter_upwards [hopenSlit.mem_nhds hslit] with z hz
      simp only [U']
      rw [unflatten_flatten β b (hβ b).le hz]
    have hDval := hformula U U' y hy hslit hcontU' hUeq D
    have hcone_dist : ‖y.cone b - (t0 : ℂ)‖ ≤ ‖y - p‖ := by
      have hcone_eq : y.cone b - (t0 : ℂ) = (y - p).cone b := by
        rw [cone_sub, hpcone]
      rw [hcone_eq]
      exact norm_cone_le (y - p) b
    have hθ_le : |(y.cone b).arg| ≤ 2 * ‖y - p‖ / t0 := by
      have hnear : ‖y.cone b - (t0 : ℂ)‖ ≤ t0 / 2 :=
        le_trans hcone_dist (le_trans hδR.le hRt)
      calc |(y.cone b).arg| ≤ 2 * ‖y.cone b - (t0 : ℂ)‖ / t0 :=
            abs_arg_le_of_near_pos ht0 hnear
        _ ≤ 2 * ‖y - p‖ / t0 := by gcongr
    have hθ_le' : |(y.cone b).arg| ≤ ‖y - p‖ / R := by
      calc |(y.cone b).arg| ≤ 2 * ‖y - p‖ / t0 := hθ_le
        _ ≤ ‖y - p‖ / R := by
          rw [div_le_div_iff₀ ht0 hR]
          nlinarith [hδ0, hRt]
    have hr_ge : t0 / 2 ≤ ‖y.cone b‖ := by
      have h1 : ‖(t0 : ℂ)‖ - ‖y.cone b‖ ≤ ‖(t0 : ℂ) - y.cone b‖ := norm_sub_norm_le _ _
      rw [show ‖(t0 : ℂ)‖ = t0 by simp [abs_of_pos ht0]] at h1
      rw [norm_sub_rev] at h1
      linarith [hcone_dist]
    have hrinv_le : ‖y.cone b‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR (by linarith [hRt, hR])
    have hm_le : ∀ j : Fin 3, |m D j (y.cone b).arg| ≤ M0 := fun j => ((hm_bd D j).2 _).1
    have hm1_le : ∀ i : Fin 2, |m1 D i (y.cone b).arg| ≤ M0 := fun i => ((hm1_bd D i).2 _).1
    have hm_lip : ∀ j : Fin 3,
        |m D j (y.cone b).arg - m D j 0| ≤ M0 * (‖y - p‖ / R) := by
      intro j
      have h := abs_sub_le_of_deriv_bound (f := m D j) (M := M0) (hm_bd D j).1
        (fun t => ((hm_bd D j).2 t).2) (y.cone b).arg 0
      calc |m D j (y.cone b).arg - m D j 0| ≤ M0 * |(y.cone b).arg| := by simpa using h
        _ ≤ M0 * (‖y - p‖ / R) := by gcongr
    have hm1_lip : ∀ i : Fin 2,
        |m1 D i (y.cone b).arg - m1 D i 0| ≤ M0 * (‖y - p‖ / R) := by
      intro i
      have h := abs_sub_le_of_deriv_bound (f := m1 D i) (M := M0) (hm1_bd D i).1
        (fun t => ((hm1_bd D i).2 t).2) (y.cone b).arg 0
      calc |m1 D i (y.cone b).arg - m1 D i 0| ≤ M0 * |(y.cone b).arg| := by simpa using h
        _ ≤ M0 * (‖y - p‖ / R) := by gcongr
    have hy'pow : (‖y' - p'‖ / R0) ^ μ ≤ (‖y - p‖ / R) ^ μ * Q ^ μ := by
      have hδR0 : ‖y' - p'‖ / R0 ≤ (‖y - p‖ / R) * Q := by
        rw [hQ, hR0def]
        calc ‖y' - p'‖ / (cfl * R) ≤ ‖y - p‖ / (cfl * R) :=
              div_le_div_of_nonneg_right hy'dist (mul_pos hcfl hR).le
          _ = (‖y - p‖ / R) * cfl⁻¹ := by
              field_simp [hcfl.ne', hR.ne']
      calc (‖y' - p'‖ / R0) ^ μ ≤ ((‖y - p‖ / R) * Q) ^ μ :=
            Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hR0.le) hδR0 hμ0.le
        _ = (‖y - p‖ / R) ^ μ * Q ^ μ := Real.mul_rpow hu_nonneg hQ0
    have hX_nonneg : 0 ≤ (‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR) := by positivity
    have hX1_nonneg : 0 ≤ (‖y - p‖ / R) ^ μ * (R⁻¹ * NR) := by positivity
    have hbase10mu : 0 ≤ (‖y - p‖ / R) ^ μ := hrpow_nonneg
    have hR2_nonneg : 0 ≤ R⁻¹ ^ 2 * NR := by positivity
    have hR1_nonneg : 0 ≤ R⁻¹ * NR := by positivity
    have htm1 : ∀ j : Fin 3,
        |m D j (y.cone b).arg * ((Dsm D j).eval U' y' - τj j)| ≤
          (10 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
      intro j
      rw [abs_mul]
      have hbase := hτj_h j y' hy'reg hy'memc0
      have hbase_abs : |(Dsm D j).eval U' y' - τj j| ≤
          |C0| * ((‖y' - p'‖ / R0) ^ μ) * (R0⁻¹ ^ 2 * N0) := by
        have hB0 : 0 ≤ (‖y' - p'‖ / R0) ^ μ * (R0⁻¹ ^ 2 * N0) := by positivity
        have h1 := mul_le_mul_of_nonneg_right (le_abs_self C0) hB0
        calc |(Dsm D j).eval U' y' - τj j|
            ≤ C0 * (‖y' - p'‖ / R0) ^ μ * R0⁻¹ ^ 2 * N0 := hbase
          _ = C0 * ((‖y' - p'‖ / R0) ^ μ * (R0⁻¹ ^ 2 * N0)) := by ring
          _ ≤ |C0| * ((‖y' - p'‖ / R0) ^ μ * (R0⁻¹ ^ 2 * N0)) := h1
          _ = |C0| * (‖y' - p'‖ / R0) ^ μ * (R0⁻¹ ^ 2 * N0) := by ring
      have hbase2 : |(Dsm D j).eval U' y' - τj j| ≤
          |C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * (Q ^ 2 * R⁻¹ ^ 2) * (KN * NR) := by
        have hD0 : 0 ≤ Q ^ 2 * R⁻¹ ^ 2 := by positivity
        have hU0 : 0 ≤ (‖y - p‖ / R) ^ μ * Q ^ μ := by positivity
        calc |(Dsm D j).eval U' y' - τj j|
            ≤ |C0| * (‖y' - p'‖ / R0) ^ μ * (R0⁻¹ ^ 2 * N0) := hbase_abs
          _ = |C0| * (‖y' - p'‖ / R0) ^ μ * ((Q ^ 2 * R⁻¹ ^ 2) * N0) := by
              rw [hR0_inv_sq]
          _ ≤ |C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * ((Q ^ 2 * R⁻¹ ^ 2) * N0) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hy'pow (abs_nonneg C0)) (by positivity)
          _ = |C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * (Q ^ 2 * R⁻¹ ^ 2) * N0 := by ring
          _ ≤ |C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * (Q ^ 2 * R⁻¹ ^ 2) * (KN * NR) := by
              exact mul_le_mul_of_nonneg_left hN0_le (by positivity)
      calc |m D j (y.cone b).arg| * |(Dsm D j).eval U' y' - τj j|
          ≤ M0 * (|C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * (Q ^ 2 * R⁻¹ ^ 2) * (KN * NR)) := by
            exact mul_le_mul (hm_le j) hbase2 (abs_nonneg _) hM0
        _ = (M0 * |C0| * KN * Q ^ (μ + 2) * 1) *
              ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
            rw [Real.rpow_add hQpos μ 2]
            norm_num
            ring
        _ ≤ (10 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
            have hc := hmaster (a := |C0|) (b' := M0) (cc' := KN) (e := μ + 2) (k := 1)
              (abs_nonneg C0) (by linarith) hM0 (by linarith) hKN0 (by linarith)
              (by linarith [hμ0]) (by linarith [hμ0]) (by norm_num) (by norm_num)
            have hcoef' : M0 * |C0| * KN * Q ^ (μ + 2) * 1 ≤ 10 * C1 := by
              simpa [mul_assoc, mul_comm, mul_left_comm] using hc
            exact mul_le_mul_of_nonneg_right hcoef' hX_nonneg
    have htm2 : ∀ j : Fin 3,
        |(m D j (y.cone b).arg - m D j 0) * τj j| ≤
          (10 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
      intro j
      rw [abs_mul]
      have hτj_abs : |τj j| ≤ |C0| * (Q ^ 2 * R⁻¹ ^ 2) * (KN * NR) := by
        calc |τj j| ≤ |C0| * R0⁻¹ ^ 2 * N0 := hτj_le j
          _ = |C0| * (Q ^ 2 * R⁻¹ ^ 2) * N0 := by rw [hR0_inv_sq]
          _ ≤ |C0| * (Q ^ 2 * R⁻¹ ^ 2) * (KN * NR) := by
              exact mul_le_mul_of_nonneg_left hN0_le (by positivity)
      calc |m D j (y.cone b).arg - m D j 0| * |τj j|
          ≤ (M0 * (‖y - p‖ / R)) * (|C0| * (Q ^ 2 * R⁻¹ ^ 2) * (KN * NR)) := by
            exact mul_le_mul (hm_lip j) hτj_abs (abs_nonneg _) (by positivity)
        _ = (M0 * |C0| * KN * Q ^ 2 * 1) *
              ((‖y - p‖ / R) * (R⁻¹ ^ 2 * NR)) := by ring
        _ ≤ (M0 * |C0| * KN * Q ^ 2 * 1) *
              ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
            gcongr
        _ ≤ (10 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
            have hc := hmaster (a := |C0|) (b' := M0) (cc' := KN) (e := 2) (k := 1)
              (abs_nonneg C0) (by linarith) hM0 (by linarith) hKN0 (by linarith)
              (by norm_num) (by linarith [hμ0]) (by norm_num) (by norm_num)
            have hcoef' : M0 * |C0| * KN * Q ^ 2 * 1 ≤ 10 * C1 := by
              simpa [mul_assoc, mul_comm, mul_left_comm] using hc
            exact mul_le_mul_of_nonneg_right hcoef' hX_nonneg
    have htmi : ∀ i : Fin 2,
        |‖y.cone b‖⁻¹ * (m1 D i (y.cone b).arg *
          (fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τi i))| ≤
          (10 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
      intro i
      rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg (y.cone b)))]
      have hbase := hτi_h i y' hy'reg hy'memc0
      have hbase_abs : |fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τi i| ≤
          |C0| * ((‖y' - p'‖ / R0) ^ μ) * (R0⁻¹ * N0) := by
        have hB0 : 0 ≤ (‖y' - p'‖ / R0) ^ μ * (R0⁻¹ * N0) := by positivity
        have h1 := mul_le_mul_of_nonneg_right (le_abs_self C0) hB0
        calc |fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τi i|
            ≤ C0 * (‖y' - p'‖ / R0) ^ μ * R0⁻¹ * N0 := hbase
          _ = C0 * ((‖y' - p'‖ / R0) ^ μ * (R0⁻¹ * N0)) := by ring
          _ ≤ |C0| * ((‖y' - p'‖ / R0) ^ μ * (R0⁻¹ * N0)) := h1
          _ = |C0| * (‖y' - p'‖ / R0) ^ μ * (R0⁻¹ * N0) := by ring
      have hbase2 : |fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τi i| ≤
          |C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * (Q * R⁻¹) * (KN * NR) := by
        calc |fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τi i|
            ≤ |C0| * (‖y' - p'‖ / R0) ^ μ * (R0⁻¹ * N0) := hbase_abs
          _ = |C0| * (‖y' - p'‖ / R0) ^ μ * ((Q * R⁻¹) * N0) := by rw [hR0_inv]
          _ ≤ |C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * ((Q * R⁻¹) * N0) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hy'pow (abs_nonneg C0)) (by positivity)
          _ = |C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * (Q * R⁻¹) * N0 := by ring
          _ ≤ |C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * (Q * R⁻¹) * (KN * NR) := by
              exact mul_le_mul_of_nonneg_left hN0_le (by positivity)
      calc ‖y.cone b‖⁻¹ * (|m1 D i (y.cone b).arg| *
            |fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τi i|)
          ≤ R⁻¹ * (M0 * (|C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * (Q * R⁻¹) * (KN * NR))) := by
            gcongr
            exact hm1_le i
        _ = (M0 * |C0| * KN * Q ^ (μ + 1) * 1) *
              ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
            rw [Real.rpow_add hQpos μ 1]
            norm_num
            ring
        _ ≤ (10 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
            have hc := hmaster (a := |C0|) (b' := M0) (cc' := KN) (e := μ + 1) (k := 1)
              (abs_nonneg C0) (by linarith) hM0 (by linarith) hKN0 (by linarith)
              (by linarith [hμ0]) (by linarith [hμ0]) (by norm_num) (by norm_num)
            have hcoef' : M0 * |C0| * KN * Q ^ (μ + 1) * 1 ≤ 10 * C1 := by
              simpa [mul_assoc, mul_comm, mul_left_comm] using hc
            exact mul_le_mul_of_nonneg_right hcoef' hX_nonneg
    have htm4 : ∀ i : Fin 2,
        |(‖y.cone b‖⁻¹ * m1 D i (y.cone b).arg - t0⁻¹ * m1 D i 0) * τi i| ≤
          (10 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
      intro i
      rw [abs_mul]
      have hcoefdiff : |‖y.cone b‖⁻¹ * m1 D i (y.cone b).arg - t0⁻¹ * m1 D i 0| ≤
          2 * M0 * (‖y - p‖ / R) * R⁻¹ := by
        have ht0inv0 : 0 ≤ t0⁻¹ := by positivity
        have hr_pos : 0 < ‖y.cone b‖ := by linarith [hRt, hR]
        have hr_ge2 : t0 / 2 ≤ ‖y.cone b‖ := hr_ge
        have hΔnorm : |‖y.cone b‖ - t0| ≤ ‖y - p‖ := by
          have h := abs_norm_sub_norm_le (y.cone b) (t0 : ℂ)
          rw [show ‖(t0 : ℂ)‖ = t0 by simp [abs_of_pos ht0]] at h
          exact h.trans hcone_dist
        have hΔinv : |‖y.cone b‖⁻¹ - t0⁻¹| ≤ ‖y - p‖ / (2 * R ^ 2) := by
          have heq : ‖y.cone b‖⁻¹ - t0⁻¹ =
              -(‖y.cone b‖ - t0) / (‖y.cone b‖ * t0) := by
            field_simp [hr_pos.ne', ht0.ne']
            ring
          rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos hr_pos ht0)]
          have hdenpos : 0 < (t0 / 2) * t0 := by positivity
          have hdenle : (t0 / 2) * t0 ≤ ‖y.cone b‖ * t0 := by gcongr
          have hden2R : 2 * R ^ 2 ≤ (t0 / 2) * t0 := by nlinarith [hRt, hR, ht0]
          calc |‖y.cone b‖ - t0| / (‖y.cone b‖ * t0)
              ≤ ‖y - p‖ / (‖y.cone b‖ * t0) := by gcongr
            _ ≤ ‖y - p‖ / ((t0 / 2) * t0) := by
                exact div_le_div_of_nonneg_left hδ0 hdenpos hdenle
            _ ≤ ‖y - p‖ / (2 * R ^ 2) := by
                exact div_le_div_of_nonneg_left hδ0 (by positivity) hden2R
        have hsplit : ‖y.cone b‖⁻¹ * m1 D i (y.cone b).arg - t0⁻¹ * m1 D i 0 =
            ‖y.cone b‖⁻¹ * (m1 D i (y.cone b).arg - m1 D i 0) +
              (‖y.cone b‖⁻¹ - t0⁻¹) * m1 D i 0 := by ring
        rw [hsplit]
        calc |‖y.cone b‖⁻¹ * (m1 D i (y.cone b).arg - m1 D i 0) +
              (‖y.cone b‖⁻¹ - t0⁻¹) * m1 D i 0|
            ≤ |‖y.cone b‖⁻¹ * (m1 D i (y.cone b).arg - m1 D i 0)| +
              |(‖y.cone b‖⁻¹ - t0⁻¹) * m1 D i 0| := abs_add_le _ _
          _ ≤ R⁻¹ * (M0 * (‖y - p‖ / R)) + (‖y - p‖ / (2 * R ^ 2)) * M0 := by
              gcongr
              · rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
                exact mul_le_mul hrinv_le (hm1_lip i) (abs_nonneg _) (by positivity)
              · rw [abs_mul]
                exact mul_le_mul hΔinv ((hm1_bd D i).2 0).1 (abs_nonneg _) (by positivity)
          _ ≤ 2 * M0 * (‖y - p‖ / R) * R⁻¹ := by
              set u : ℝ := ‖y - p‖ / R with hu_def
              have hu0 : 0 ≤ u := by rw [hu_def]; exact hu_nonneg
              have hδeq : ‖y - p‖ = u * R := by
                rw [hu_def]; field_simp [hR.ne']
              have h1 : ‖y - p‖ / (2 * R ^ 2) = u * (2 * R)⁻¹ := by
                rw [hδeq]; field_simp [hR.ne']
              rw [h1]
              have h2 : (2 * R)⁻¹ ≤ R⁻¹ := by
                rw [inv_le_inv₀ (by positivity) hR]; linarith
              have hM0u : 0 ≤ M0 * u := mul_nonneg hM0 hu0
              have hb2 : u * (2 * R)⁻¹ * M0 ≤ M0 * u * R⁻¹ := by
                have hle := mul_le_mul_of_nonneg_right h2 hM0u
                calc u * (2 * R)⁻¹ * M0 = (2 * R)⁻¹ * (M0 * u) := by ring
                  _ ≤ R⁻¹ * (M0 * u) := hle
                  _ = M0 * u * R⁻¹ := by ring
              have hb1 : R⁻¹ * (M0 * u) = M0 * u * R⁻¹ := by ring
              calc R⁻¹ * (M0 * u) + u * (2 * R)⁻¹ * M0
                  ≤ M0 * u * R⁻¹ + M0 * u * R⁻¹ := by
                    rw [hb1]; exact add_le_add le_rfl hb2
                _ = 2 * M0 * u * R⁻¹ := by ring
      have hτi_abs : |τi i| ≤ |C0| * (Q * R⁻¹) * (KN * NR) := by
        calc |τi i| ≤ |C0| * R0⁻¹ * N0 := hτi_le i
          _ = |C0| * (Q * R⁻¹) * N0 := by rw [hR0_inv]
          _ ≤ |C0| * (Q * R⁻¹) * (KN * NR) :=
              mul_le_mul_of_nonneg_left hN0_le (by positivity)
      calc |‖y.cone b‖⁻¹ * m1 D i (y.cone b).arg - t0⁻¹ * m1 D i 0| * |τi i|
          ≤ (2 * M0 * (‖y - p‖ / R) * R⁻¹) * (|C0| * (Q * R⁻¹) * (KN * NR)) := by
            exact mul_le_mul hcoefdiff hτi_abs (abs_nonneg _) (by positivity)
        _ = (M0 * |C0| * KN * Q ^ 1 * 2) * ((‖y - p‖ / R) * (R⁻¹ ^ 2 * NR)) := by
            ring
        _ ≤ (M0 * |C0| * KN * Q ^ 1 * 2) *
              ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
            gcongr
        _ ≤ (10 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
            have hc := hmaster (a := |C0|) (b' := M0) (cc' := KN) (e := 1) (k := 2)
              (abs_nonneg C0) (by linarith) hM0 (by linarith) hKN0 (by linarith)
              (by norm_num) (by linarith [hμ0]) (by norm_num) (by norm_num)
            have hcoef' : M0 * |C0| * KN * Q ^ 1 * 2 ≤ 10 * C1 := by
              simpa [mul_assoc, mul_comm, mul_left_comm] using hc
            exact mul_le_mul_of_nonneg_right hcoef' hX_nonneg
    have hsplit_eq : D.eval U y - τ =
        (∑ j : Fin 3, (m D j (y.cone b).arg * ((Dsm D j).eval U' y' - τj j) +
          (m D j (y.cone b).arg - m D j 0) * τj j)) +
        (∑ i : Fin 2, (‖y.cone b‖⁻¹ *
            (m1 D i (y.cone b).arg *
              (fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τi i)) +
          (‖y.cone b‖⁻¹ * m1 D i (y.cone b).arg - t0⁻¹ * m1 D i 0) * τi i)) := by
      have h1 : (∑ j : Fin 3, m D j (y.cone b).arg * (Dsm D j).eval U' y') -
          (∑ j : Fin 3, m D j 0 * τj j) =
          ∑ j : Fin 3, (m D j (y.cone b).arg * ((Dsm D j).eval U' y' - τj j) +
            (m D j (y.cone b).arg - m D j 0) * τj j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h2 : ‖y.cone b‖⁻¹ *
            (∑ i : Fin 2, m1 D i (y.cone b).arg *
              fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) -
          t0⁻¹ * (∑ i : Fin 2, m1 D i 0 * τi i) =
          ∑ i : Fin 2, (‖y.cone b‖⁻¹ *
              (m1 D i (y.cone b).arg *
                (fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τi i)) +
            (‖y.cone b‖⁻¹ * m1 D i (y.cone b).arg - t0⁻¹ * m1 D i 0) * τi i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      calc D.eval U y - τ =
          ((∑ j : Fin 3, m D j (y.cone b).arg * (Dsm D j).eval U' y') -
            (∑ j : Fin 3, m D j 0 * τj j)) +
          ((‖y.cone b‖⁻¹ *
              (∑ i : Fin 2, m1 D i (y.cone b).arg *
                fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1))) -
            t0⁻¹ * (∑ i : Fin 2, m1 D i 0 * τi i)) := by
            dsimp only [τ]
            rw [hDval]
            ring
        _ = _ := by rw [h1, h2]
    have hterm_bound : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        |m D j (y.cone b).arg * ((Dsm D j).eval U' y' - τj j) +
          (m D j (y.cone b).arg - m D j 0) * τj j| ≤
          (20 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
      intro j _
      calc |m D j (y.cone b).arg * ((Dsm D j).eval U' y' - τj j) +
            (m D j (y.cone b).arg - m D j 0) * τj j|
          ≤ |m D j (y.cone b).arg * ((Dsm D j).eval U' y' - τj j)| +
            |(m D j (y.cone b).arg - m D j 0) * τj j| := abs_add_le _ _
        _ ≤ (10 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) +
            (10 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) :=
            add_le_add (htm1 j) (htm2 j)
        _ = (20 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by ring
    have hterm_bound_i : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        |‖y.cone b‖⁻¹ * (m1 D i (y.cone b).arg *
            (fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τi i)) +
          (‖y.cone b‖⁻¹ * m1 D i (y.cone b).arg - t0⁻¹ * m1 D i 0) * τi i| ≤
          (20 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
      intro i _
      calc |‖y.cone b‖⁻¹ * (m1 D i (y.cone b).arg *
            (fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τi i)) +
          (‖y.cone b‖⁻¹ * m1 D i (y.cone b).arg - t0⁻¹ * m1 D i 0) * τi i|
          ≤ |‖y.cone b‖⁻¹ * (m1 D i (y.cone b).arg *
              (fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τi i))| +
            |(‖y.cone b‖⁻¹ * m1 D i (y.cone b).arg - t0⁻¹ * m1 D i 0) * τi i| := abs_add_le _ _
        _ ≤ _ := add_le_add (htmi i) (htm4 i)
        _ = (20 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by ring
    calc |D.eval U y - τ|
        = |(∑ j : Fin 3, (m D j (y.cone b).arg * ((Dsm D j).eval U' y' - τj j) +
          (m D j (y.cone b).arg - m D j 0) * τj j)) +
        (∑ i : Fin 2, (‖y.cone b‖⁻¹ *
            (m1 D i (y.cone b).arg *
              (fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τi i)) +
          (‖y.cone b‖⁻¹ * m1 D i (y.cone b).arg - t0⁻¹ * m1 D i 0) * τi i))| := by
          rw [hsplit_eq]
      _ ≤ |∑ j : Fin 3, (m D j (y.cone b).arg * ((Dsm D j).eval U' y' - τj j) +
            (m D j (y.cone b).arg - m D j 0) * τj j)| +
          |∑ i : Fin 2, (‖y.cone b‖⁻¹ *
              (m1 D i (y.cone b).arg *
                (fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) - τi i)) +
            (‖y.cone b‖⁻¹ * m1 D i (y.cone b).arg - t0⁻¹ * m1 D i 0) * τi i)| := abs_add_le _ _
      _ ≤ (∑ j : Fin 3, (20 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR))) +
          (∑ i : Fin 2, (20 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR))) := by
          gcongr
          · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bound)
          · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bound_i)
      _ = C * ((‖y - p‖ / R) ^ μ * (R⁻¹ ^ 2 * NR)) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
            Fintype.card_fin, Fintype.card_fin]
          simp only [nsmul_eq_mul]
          rw [hCdef]
          ring
      _ = C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * NR := by ring
  · -- first derivative estimate in the Euclidean direction `i`
    obtain ⟨τ, hτbd, hτh⟩ : ∃ τ : ℝ,
        |τ| ≤ C0 * R0⁻¹ * N0 ∧
        ∀ y' ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2), ‖y' - p'‖ < c0 * R0 →
          |fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inl i)) 1) - τ| ≤
            C0 * (‖y' - p'‖ / R0) ^ μ * R0⁻¹ * N0 := hismall (Sum.inl i)
    have hR0_inv : R0⁻¹ = Q * R⁻¹ := by
      rw [hQ, hR0def]
      field_simp [hcfl.ne', hR.ne']
    refine ⟨τ, ?_, ?_⟩
    · have hτ_le : |τ| ≤ |C0| * R0⁻¹ * N0 := by
        have hB0 : 0 ≤ R0⁻¹ * N0 := by positivity
        have h1 := mul_le_mul_of_nonneg_right (le_abs_self C0) hB0
        calc |τ| ≤ C0 * R0⁻¹ * N0 := hτbd
          _ = C0 * (R0⁻¹ * N0) := by ring
          _ ≤ |C0| * (R0⁻¹ * N0) := h1
          _ = |C0| * R0⁻¹ * N0 := by ring
      have hR1_nonneg : 0 ≤ R⁻¹ * NR := by positivity
      calc |τ| ≤ |C0| * R0⁻¹ * N0 := hτ_le
        _ = |C0| * (Q * R⁻¹) * N0 := by rw [hR0_inv]
        _ ≤ |C0| * (Q * R⁻¹) * (KN * NR) := by gcongr
        _ = (|C0| * KN * Q ^ 1 * 1) * (R⁻¹ * NR) := by ring
        _ ≤ (10 * C1) * (R⁻¹ * NR) := by
            have hc := hmaster (a := |C0|) (b' := 1) (cc' := KN) (e := 1) (k := 1)
              (abs_nonneg C0) (by linarith) (by norm_num) (by linarith) hKN0 (by linarith)
              (by norm_num) (by linarith [hμ0]) (by norm_num) (by norm_num)
            have hcoef' : |C0| * KN * Q ^ 1 * 1 ≤ 10 * C1 := by
              simpa [mul_assoc, mul_comm, mul_left_comm] using hc
            exact mul_le_mul_of_nonneg_right hcoef' hR1_nonneg
        _ ≤ C * (R⁻¹ * NR) := mul_le_mul_of_nonneg_right hC10_le hR1_nonneg
        _ = C * R⁻¹ * NR := by ring
    · intro y hy hyr
      have hδR : ‖y - p‖ < R := by
        have : ‖y - p‖ < c * R := hyr
        nlinarith [hR, hc_le_quarter]
      have hδ0 : 0 ≤ ‖y - p‖ := norm_nonneg _
      have hu_nonneg : 0 ≤ ‖y - p‖ / R := div_nonneg hδ0 hR.le
      have hu_lt : ‖y - p‖ / R < 1 := (div_lt_one hR).mpr hδR
      have hu_le_rpow : ‖y - p‖ / R ≤ (‖y - p‖ / R) ^ μ := by
        rcases eq_or_lt_of_le hu_nonneg with h0 | hpos
        · rw [← h0]
          simp [Real.zero_rpow hμ0.ne']
        · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hu_lt.le hμ1
      have hδc0 : ‖y - p‖ < c0 * R0 := by
        have : ‖y - p‖ < c * R := hyr
        have hcR : c * R ≤ c0 * R0 := by
          rw [hR0def]
          calc c * R ≤ (c0 * cfl) * R := by gcongr
            _ = c0 * (cfl * R) := by ring
        exact this.trans_le hcR
      have hyball : y ∈ Metric.ball p R := by
        simpa [Metric.mem_ball, dist_eq_norm] using hδR
      obtain ⟨hslit, hlip⟩ := hflat_slit y hyball
      let y' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := flatten β b y
      have hy'reg : y' ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := by
        intro a
        change (flatten β b y).cone a ≠ 0
        rw [flatten_cone]
        exact hy a.1
      have hy'dist : ‖y' - p'‖ ≤ ‖y - p‖ := by simpa [y', p'] using hlip
      have hy'memR0 : ‖y' - p'‖ < R0 := by
        have : ‖y - p‖ < c * R := hyr
        have hcR : c * R ≤ R0 := by
          rw [hR0def]
          calc c * R ≤ cfl * R := by gcongr
            _ = R0 := by rw [hR0def]
        exact lt_of_le_of_lt hy'dist (this.trans_le hcR)
      have hy'memc0 : ‖y' - p'‖ < c0 * R0 := lt_of_le_of_lt hy'dist hδc0
      have hcontU' : ContDiffAt ℝ 2 U' y' := by
        have hopen : IsOpen (coordIso e' ⁻¹' ball (coordIso e' p') R0 ∩
            regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :=
          (isOpen_ball.preimage (coordIso e').continuous).inter isOpen_regularModel
        have hmem : y' ∈ coordIso e' ⁻¹' ball (coordIso e' p') R0 ∩
            regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := by
          refine ⟨?_, hy'reg⟩
          rw [mem_preimage, mem_ball, dist_eq_norm, ← map_sub, (coordIso e').norm_map]
          exact hy'memR0
        exact hballRep.contDiffOn.contDiffAt (hopen.mem_nhds hmem)
      have hUeq : U =ᶠ[𝓝 y] fun z => U' (flatten β b z) := by
        have hopenSlit : IsOpen {z : RealConeModel κ ι | z.cone b ∈ Complex.slitPlane} :=
          Complex.isOpen_slitPlane.preimage (continuous_cone b)
        filter_upwards [hopenSlit.mem_nhds hslit] with z hz
        simp only [U']
        rw [unflatten_flatten β b (hβ b).le hz]
      have hfl_at : HasFDerivAt (flatten β b) (flattenDeriv β b y) y :=
        hasFDerivAt_flatten (β := β) (b := b) hslit
      have hfd_eq : fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) =
          fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inl i)) 1) := by
        have hUdiff : DifferentiableAt ℝ U' y' := hcontU'.differentiableAt (by norm_num)
        have hcomp : fderiv ℝ U y = (fderiv ℝ U' y').comp (flattenDeriv β b y) := by
          rw [hUeq.fderiv_eq]
          have hfun : (fun z => U' (flatten β b z)) = U' ∘ flatten β b := rfl
          rw [hfun, fderiv_comp (𝕜 := ℝ) y hUdiff hfl_at.differentiableAt]
          congr 1
          exact hfl_at.fderiv
        have h := congrArg (fun L : RealConeModel κ ι →L[ℝ] ℝ =>
            L (EuclideanSpace.single (Sum.inr i) 1)) hcomp
        simp only [ContinuousLinearMap.comp_apply] at h
        have hvec : flattenDeriv β b y (EuclideanSpace.single (Sum.inr i) 1) =
            EuclideanSpace.single (Sum.inr (Sum.inl i)) 1 := by
          apply RealConeModel.ext_cone_eucl
          · intro a
            simp [flattenDeriv, RealConeModel.cone_single_inr]
          · intro j
            rcases j with i' | k
            · simp [flattenDeriv, RealConeModel.eucl_single_inr]
            · fin_cases k <;> simp [flattenDeriv, RealConeModel.cone_single_inr,
                RealConeModel.eucl_single_inr]
        rw [hvec] at h
        exact h
      have hy'pow : (‖y' - p'‖ / R0) ^ μ ≤ (‖y - p‖ / R) ^ μ * Q ^ μ := by
        have hδR0 : ‖y' - p'‖ / R0 ≤ (‖y - p‖ / R) * Q := by
          rw [hQ, hR0def]
          calc ‖y' - p'‖ / (cfl * R) ≤ ‖y - p‖ / (cfl * R) :=
                div_le_div_of_nonneg_right hy'dist (mul_pos hcfl hR).le
            _ = (‖y - p‖ / R) * cfl⁻¹ := by field_simp [hcfl.ne', hR.ne']
        calc (‖y' - p'‖ / R0) ^ μ ≤ ((‖y - p‖ / R) * Q) ^ μ :=
              Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hR0.le) hδR0 hμ0.le
          _ = (‖y - p‖ / R) ^ μ * Q ^ μ := Real.mul_rpow hu_nonneg hQ0
      have hbase := hτh y' hy'reg hy'memc0
      have hbase_abs :
          |fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inl i)) 1) - τ| ≤
            |C0| * (‖y' - p'‖ / R0) ^ μ * (R0⁻¹ * N0) := by
        have hB0 : 0 ≤ (‖y' - p'‖ / R0) ^ μ * (R0⁻¹ * N0) := by positivity
        have h1 := mul_le_mul_of_nonneg_right (le_abs_self C0) hB0
        calc |fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inl i)) 1) - τ|
            ≤ C0 * (‖y' - p'‖ / R0) ^ μ * R0⁻¹ * N0 := hbase
          _ = C0 * ((‖y' - p'‖ / R0) ^ μ * (R0⁻¹ * N0)) := by ring
          _ ≤ |C0| * ((‖y' - p'‖ / R0) ^ μ * (R0⁻¹ * N0)) := h1
          _ = |C0| * (‖y' - p'‖ / R0) ^ μ * (R0⁻¹ * N0) := by ring
      have hbase2 :
          |fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inl i)) 1) - τ| ≤
            |C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * (Q * R⁻¹) * (KN * NR) := by
        calc |fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inl i)) 1) - τ|
            ≤ |C0| * (‖y' - p'‖ / R0) ^ μ * (R0⁻¹ * N0) := hbase_abs
          _ = |C0| * (‖y' - p'‖ / R0) ^ μ * ((Q * R⁻¹) * N0) := by rw [hR0_inv]
          _ ≤ |C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * ((Q * R⁻¹) * N0) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hy'pow (abs_nonneg C0)) (by positivity)
          _ = |C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * (Q * R⁻¹) * N0 := by ring
          _ ≤ |C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * (Q * R⁻¹) * (KN * NR) := by
              exact mul_le_mul_of_nonneg_left hN0_le (by positivity)
      have hX1_nonneg : 0 ≤ (‖y - p‖ / R) ^ μ * (R⁻¹ * NR) := by positivity
      calc |fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) - τ|
          = |fderiv ℝ U' y' (EuclideanSpace.single (Sum.inr (Sum.inl i)) 1) - τ| := by
            rw [hfd_eq]
        _ ≤ |C0| * ((‖y - p‖ / R) ^ μ * Q ^ μ) * (Q * R⁻¹) * (KN * NR) := hbase2
        _ = (|C0| * KN * Q ^ (μ + 1) * 1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ * NR)) := by
            rw [Real.rpow_add hQpos μ 1]
            norm_num
            ring
        _ ≤ (10 * C1) * ((‖y - p‖ / R) ^ μ * (R⁻¹ * NR)) := by
            have hc := hmaster (a := |C0|) (b' := 1) (cc' := KN) (e := μ + 1) (k := 1)
              (abs_nonneg C0) (by linarith) (by norm_num) (by linarith) hKN0 (by linarith)
              (by linarith [hμ0]) (by linarith [hμ0]) (by norm_num) (by norm_num)
            have hcoef' : |C0| * KN * Q ^ (μ + 1) * 1 ≤ 10 * C1 := by
              simpa [mul_assoc, mul_comm, mul_left_comm] using hc
            exact mul_le_mul_of_nonneg_right hcoef' hX1_nonneg
        _ ≤ C * ((‖y - p‖ / R) ^ μ * (R⁻¹ * NR)) :=
            mul_le_mul_of_nonneg_right hC10_le hX1_nonneg
        _ = C * (‖y - p‖ / R) ^ μ * R⁻¹ * NR := by ring

/-- Far-field Hölder estimate obtained by rotating the `b`-cone coordinate to a positive real. -/
theorem harmonicHolder_far_m5 [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (b : κ)
    (IH : ∀ e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d, ∃ C c : ℝ, 0 < c ∧
      ∀ (p : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) (R : ℝ), 0 < R →
        HarmonicHolderAt (fun a : {a : κ // a ≠ b} => β a.1) e' μ C c p R) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HarmonicHolderAt β e μ C c p R := by
  classical
  obtain ⟨e'⟩ := swarm_flattenIndexEquiv (d := d) b e
  obtain ⟨C0, c0, hc0, hIH⟩ := IH e'
  obtain ⟨C, c, hc, hpos⟩ :=
    harmonicHolder_far_pos (hd := hd) (β := β) (hβ := hβ) (e := e) (hμ0 := hμ0)
      (hμ1 := hμ1) (hμ := hμ) (b := b) (e' := e') (C0 := C0) (c0 := c0) hc0 hIH
  refine ⟨C, min c 1, lt_min hc (by norm_num), ?_⟩
  intro p R hR hRb
  let t : ℝ := Complex.arg (p.cone b)
  let q : RealConeModel κ ι := coneRot b (-t) p
  have hq_cone : q.cone b = (‖p.cone b‖ : ℂ) := by
    dsimp [q, t]
    rw [coneRot_apply, cone_coneRotₗ]
    simp only [if_pos rfl]
    exact swarm_exp_neg_arg_mul (p.cone b)
  have hpnorm_pos : 0 < ‖p.cone b‖ := by
    have h2 : 2 * R ≤ ‖p.cone b‖ := by linarith
    nlinarith [hR]
  have hqnorm : ‖q.cone b‖ = ‖p.cone b‖ := by
    rw [hq_cone]
    simp
  have hqcond : R ≤ ‖q.cone b‖ / 2 := by rw [hqnorm]; exact hRb
  have hqpos : ∃ t0 : ℝ, 0 < t0 ∧ q.cone b = (t0 : ℂ) :=
    ⟨‖p.cone b‖, hpnorm_pos, hq_cone⟩
  have hqholder : HarmonicHolderAt β e μ C c q R := hpos q R hR hqcond hqpos
  have hqholder' : HarmonicHolderAt β e μ C (min c 1) q R :=
    HarmonicHolderAt.mono (C' := C) (c' := min c 1) hR le_rfl (min_le_left _ _) hqholder
  have hqholder'' : HarmonicHolderAt β e μ C (min c 1) (coneRot b (-t) p) R := by
    simpa [q] using hqholder'
  exact HarmonicHolderAt.pullback_coneRot (b := b) (t := t) (p := p) (C := C)
    (c := min c 1) hR (min_le_right _ _) hqholder''


/-- Far from the singular set of the factor `b`: flatten as in `harmonicBound_far`. The
constant `τ` is the combination of the constants at `flatten β b p` with the coefficients of
`eval_flatten` taken at `p`; these coefficients have Lipschitz constant `C / ‖p.cone b‖`. -/
theorem harmonicHolder_far [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (b : κ)
    (IH : ∀ e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d, ∃ C c : ℝ, 0 < c ∧
      ∀ (p : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) (R : ℝ), 0 < R →
        HarmonicHolderAt (fun a : {a : κ // a ≠ b} => β a.1) e' μ C c p R) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HarmonicHolderAt β e μ C c p R := by
  exact harmonicHolder_far_m5 hd β hβ e hμ0 hμ1 hμ b IH

set_option maxHeartbeats 200000

set_option maxHeartbeats 2000000



/-- Extend a Lipschitz function on the regular part to an arbitrary centre. -/
lemma m8v_exists_limit_of_lipschitzOn_regular
    (g : RealConeModel κ ι → ℝ) {M B : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ y ∈ regularModel κ ι, ∀ z ∈ regularModel κ ι,
      |g y - g z| ≤ M * ‖y - z‖)
    (p : RealConeModel κ ι)
    (hB : ∀ᶠ y : regularModel κ ι in comap Subtype.val (𝓝 p), |g y| ≤ B) :
    ∃ τ : ℝ, |τ| ≤ B ∧ ∀ y ∈ regularModel κ ι, |g y - τ| ≤ M * ‖y - p‖ := by
  classical
  have hae : ∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι := by
    rw [show (∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι) ↔
      ∀ᵐ y : RealConeModel κ ι, ∀ a, y.cone a ≠ 0 from Iff.rfl, ae_all_iff]
    exact fun a => ae_cone_ne_zero a
  have hs : Dense (regularModel κ ι) := Measure.dense_of_ae hae
  let f : regularModel κ ι → ℝ := fun y => g y
  let K : NNReal := ⟨M, hM⟩
  have hf : LipschitzWith K f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y z
    change |g y - g z| ≤ M * dist (y : RealConeModel κ ι) z
    simpa only [dist_eq_norm] using hlip y y.property z z.property
  let F : RealConeModel κ ι → ℝ := hs.extend f
  have hF : LipschitzWith K F := hs.lipschitzWith_extend hf
  letI : (comap (Subtype.val : regularModel κ ι → RealConeModel κ ι) (𝓝 p)).NeBot :=
    hs.isDenseInducing_val.comap_nhds_neBot p
  have hlim : Tendsto f (comap Subtype.val (𝓝 p)) (𝓝 (F p)) :=
    hs.extend_spec hf.uniformContinuous p
  have hupper : F p ≤ B := by
    apply le_of_tendsto hlim
    filter_upwards [hB] with y hy
    exact (abs_le.mp hy).2
  have hlower : -B ≤ F p := by
    apply ge_of_tendsto hlim
    filter_upwards [hB] with y hy
    exact (abs_le.mp hy).1
  refine ⟨F p, abs_le.mpr ⟨hlower, hupper⟩, ?_⟩
  intro y hy
  have hyF : F y = g y := by
    exact hs.extend_eq hf.continuous ⟨y, hy⟩
  have hdist := (lipschitzWith_iff_dist_le_mul.mp hF) p y
  change dist (F p) (F y) ≤ M * dist p y at hdist
  rw [hyF] at hdist
  rw [Real.dist_eq, dist_eq_norm] at hdist
  rw [abs_sub_comm, norm_sub_rev] at hdist
  exact hdist


/-- Restrict a Hölder estimate from a smaller concentric ball to a larger one. -/
lemma m8v_harmonicHolderAt_restrict_radius {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {μ C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hμ0 : 0 < μ) {p : RealConeModel κ ι} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (h : HarmonicHolderAt β e μ C c p r) :
    HarmonicHolderAt β e μ (C * (R / r) ^ (d + 2) * (R / r) ^ μ)
      (c * (r / R)) p R := by
  classical
  intro hpair U hh hU
  have hsub : ball (coordIso e p) r ⊆ ball (coordIso e p) R :=
    Metric.ball_subset_ball hrR
  let hpair_r : L2Pair volume (ball (coordIso e p) r) := L2Pair.restrict hsub hpair
  have hh_r : (coneCoeff β e).IsWeakSolution 0 hpair_r := by
    have hrestrict := hh.restrict hsub
    simpa [hpair_r] using hrestrict
  have hU_r : IsRep e hpair_r U := m9_isRep_restrict hsub hU
  obtain ⟨hD, hI⟩ := h hpair_r U hh_r hU_r
  have hSNeq : scaledNormSq hpair_r.fst (ball (coordIso e p) r) r =
      scaledNormSq hpair.fst (ball (coordIso e p) r) r :=
    m5_scaledNormSq_restrict_fst hsub hpair r
  let t : ℝ := R / r
  let NR : ℝ := √(scaledNormSq hpair.fst (ball (coordIso e p) R) R)
  have ht : 1 ≤ t := by
    dsimp [t]
    exact (one_le_div hr).mpr hrR
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hNR0 : 0 ≤ NR := Real.sqrt_nonneg _
  have htμ : 1 ≤ t ^ μ := Real.one_le_rpow ht hμ0.le
  have hN : √(scaledNormSq hpair_r.fst (ball (coordIso e p) r) r) ≤ t ^ d * NR := by
    rw [hSNeq]
    simpa only [t, NR] using
      (m9_sqrt_scaledNormSq_le_of_subset hr hR hrR hsub (Lp.memLp hpair.fst))
  have hrinv : r⁻¹ = t * R⁻¹ := by
    dsimp [t]
    field_simp [hr.ne', hR.ne']
  have hcr : c * (r / R) * R = c * r := by
    field_simp [hR.ne']
  have hδr (y : RealConeModel κ ι) : ‖y - p‖ / r = (‖y - p‖ / R) * t := by
    dsimp [t]
    field_simp [hr.ne', hR.ne']
  have hpowδ (y : RealConeModel κ ι) :
      (‖y - p‖ / r) ^ μ = (‖y - p‖ / R) ^ μ * t ^ μ := by
    rw [hδr, Real.mul_rpow (div_nonneg (norm_nonneg _) hR.le) ht0]
  have htd : t ^ d * t ^ 2 = t ^ (d + 2) := by rw [pow_add]
  have htd1 : t ^ d * t = t ^ (d + 1) := by rw [pow_add, pow_one]
  refine ⟨fun D => ?_, fun i => ?_⟩
  · obtain ⟨τ, hτ, hy⟩ := hD D
    refine ⟨τ, ?_, ?_⟩
    · calc
        |τ| ≤ C * r⁻¹ ^ 2 * √(scaledNormSq hpair_r.fst (ball (coordIso e p) r) r) := hτ
        _ ≤ C * r⁻¹ ^ 2 * (t ^ d * NR) := by gcongr
        _ = C * t ^ (d + 2) * R⁻¹ ^ 2 * NR := by
          rw [hrinv]
          rw [← htd]
          ring
        _ ≤ (C * t ^ (d + 2) * t ^ μ) * R⁻¹ ^ 2 * NR := by
          have hnonneg : 0 ≤ C * t ^ (d + 2) * R⁻¹ ^ 2 * NR := by positivity
          nlinarith
    · intro y hyr hδ
      rw [hcr] at hδ
      calc
        |D.eval U y - τ| ≤ C * (‖y - p‖ / r) ^ μ * r⁻¹ ^ 2 *
            √(scaledNormSq hpair_r.fst (ball (coordIso e p) r) r) := hy y hyr hδ
        _ ≤ C * (‖y - p‖ / r) ^ μ * r⁻¹ ^ 2 * (t ^ d * NR) := by gcongr
        _ = (C * t ^ (d + 2) * t ^ μ) * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * NR := by
          rw [hpowδ, hrinv, ← htd]
          ring
  · obtain ⟨τ, hτ, hy⟩ := hI i
    refine ⟨τ, ?_, ?_⟩
    · calc
        |τ| ≤ C * r⁻¹ * √(scaledNormSq hpair_r.fst (ball (coordIso e p) r) r) := hτ
        _ ≤ C * r⁻¹ * (t ^ d * NR) := by gcongr
        _ = C * t ^ (d + 1) * R⁻¹ * NR := by
          rw [hrinv, ← htd1]
          ring
        _ ≤ (C * t ^ (d + 2) * t ^ μ) * R⁻¹ * NR := by
          have hpow : t ^ (d + 1) ≤ t ^ (d + 2) := pow_le_pow_right₀ ht (by omega)
          have hcoef : C * t ^ (d + 1) ≤ C * t ^ (d + 2) * t ^ μ := by
            calc
              C * t ^ (d + 1) ≤ C * t ^ (d + 2) := mul_le_mul_of_nonneg_left hpow hC
              _ ≤ C * t ^ (d + 2) * t ^ μ := by
                have : 0 ≤ C * t ^ (d + 2) := by positivity
                nlinarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hR.le)) hNR0
    · intro y hyr hδ
      rw [hcr] at hδ
      calc
        |fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
            C * (‖y - p‖ / r) ^ μ * r⁻¹ *
              √(scaledNormSq hpair_r.fst (ball (coordIso e p) r) r) := hy y hyr hδ
        _ ≤ C * (‖y - p‖ / r) ^ μ * r⁻¹ * (t ^ d * NR) := by gcongr
        _ = (C * t ^ (d + 1) * t ^ μ) * (‖y - p‖ / R) ^ μ * R⁻¹ * NR := by
          rw [hpowδ, hrinv, ← htd1]
          ring
        _ ≤ (C * t ^ (d + 2) * t ^ μ) * (‖y - p‖ / R) ^ μ * R⁻¹ * NR := by
          have hpow : t ^ (d + 1) ≤ t ^ (d + 2) := pow_le_pow_right₀ ht (by omega)
          have hfactor : 0 ≤ (‖y - p‖ / R) ^ μ * R⁻¹ * NR := by positivity
          have hcoef : C * t ^ (d + 1) * t ^ μ ≤ C * t ^ (d + 2) * t ^ μ := by
            gcongr
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hfactor

/-- Scaled-norm bound on a subball from decay on a concentric larger ball. -/
lemma m8v_sqrt_scaledNormSq_le_of_decay {W f : 𝔼 → ℝ} {x y : 𝔼}
    {r s S A N μ : ℝ} (hr : 0 < r) (hs : 0 < s) (hS : 0 < S)
    (hrs : r ≤ s) (hsS : s ≤ S)
    (hsub : ball x r ⊆ ball y s) (hsubS : ball y s ⊆ ball y S)
    (hWmem : MemLp W 2 (volume.restrict (ball y S)))
    (hdecay : scaledNormSq W (ball y s) s ≤
      (s / S) ^ (2 * (2 + μ)) * scaledNormSq f (ball y S) S)
    (hbig : √(scaledNormSq f (ball y S) S) ≤ A * N) :
    √(scaledNormSq W (ball x r) r) ≤
      (s / r) ^ d * (s / S) ^ (2 + μ) * (A * N) := by
  have hWmems : MemLp W 2 (volume.restrict (ball y s)) :=
    MemLp.mono_measure (Measure.restrict_mono hsubS le_rfl) hWmem
  have hsmall := m9_sqrt_scaledNormSq_le_of_subset hr hs hrs hsub hWmems
  have hsqrt : √(scaledNormSq W (ball y s) s) ≤
      (s / S) ^ (2 + μ) * (A * N) := by
    calc
      √(scaledNormSq W (ball y s) s) ≤
          √((s / S) ^ (2 * (2 + μ)) * scaledNormSq f (ball y S) S) :=
        Real.sqrt_le_sqrt hdecay
      _ = (s / S) ^ (2 + μ) * √(scaledNormSq f (ball y S) S) := by
        rw [Real.sqrt_mul (Real.rpow_nonneg (div_nonneg hs.le hS.le) _),
          m5_sqrt_rpow_even (div_nonneg hs.le hS.le) μ]
      _ ≤ (s / S) ^ (2 + μ) * (A * N) := by
        exact mul_le_mul_of_nonneg_left hbig
          (Real.rpow_nonneg (div_nonneg hs.le hS.le) _)
  calc
    √(scaledNormSq W (ball x r) r) ≤ (s / r) ^ d * √(scaledNormSq W (ball y s) s) :=
      hsmall
    _ ≤ (s / r) ^ d * ((s / S) ^ (2 + μ) * (A * N)) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = (s / r) ^ d * (s / S) ^ (2 + μ) * (A * N) := by ring

/-- Subtract an explicit representative from a weak-solution representative. -/
lemma m8v_isRep_sub {β : κ → ConeAngle} {e : RealConeIndex κ ι ≃ Fin d}
    {Ω : Set 𝔼} {h Ppair : L2Pair volume Ω}
    {U Psh : RealConeModel κ ι → ℝ}
    (hU : IsRep e h U) (hP : IsRep e Ppair Psh) :
    IsRep e (h - Ppair) (fun y => U y - Psh y) ∧
      (h - Ppair).fst =ᵐ[volume.restrict Ω]
        fun x => (h.fst : 𝔼 → ℝ) x - Psh ((coordIso e).symm x) := by
  have hae : (h - Ppair).fst =ᵐ[volume.restrict Ω]
      fun x => (h.fst : 𝔼 → ℝ) x - Psh ((coordIso e).symm x) := by
    filter_upwards [Lp.coeFn_sub h.fst Ppair.fst, hP.ae_eq] with x hxsub hxP
    rw [m9_fst_sub_l2Pair]
    exact hxsub.trans (congrArg (fun z => (h.fst : 𝔼 → ℝ) x - z) hxP)
  refine ⟨?_, hae⟩
  · refine ⟨?_, ?_⟩
    · filter_upwards [hae, hU.ae_eq] with x hx hxU
      rw [hx, hxU]
    · simpa only [Pi.sub_apply] using hU.contDiffOn.sub hP.contDiffOn

/-- Tangential derivatives of an explicit polynomial have a Lipschitz limit at any centre. -/
lemma m8v_explicitH2_tangential_limit {β : κ → ConeAngle}
    {P : RealConeModel κ ι → ℝ} {C R₂ NP : ℝ} (hC : 0 ≤ C) (hNP : 0 ≤ NP)
    (hR₂ : 0 < R₂)
    (hpoint : ∀ z ∈ ball (0 : RealConeModel κ ι) R₂ ∩ regularModel κ ι,
      ‖fderiv ℝ P z‖ ≤ C * R₂⁻¹ * NP)
    (hlip : ∀ i : ι, ∀ z ∈ regularModel κ ι, ∀ z' ∈ regularModel κ ι,
      |fderiv ℝ P z (EuclideanSpace.single (Sum.inr i) 1) -
        fderiv ℝ P z' (EuclideanSpace.single (Sum.inr i) 1)| ≤
        C * R₂⁻¹ ^ 2 * ‖z - z'‖ * NP)
    {z₀ : RealConeModel κ ι} (hz₀ : ‖z₀‖ < R₂) (i : ι) :
    ∃ τ : ℝ, |τ| ≤ C * R₂⁻¹ * NP ∧
      ∀ z ∈ regularModel κ ι,
        |fderiv ℝ P z (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
          (C * R₂⁻¹ ^ 2 * NP) * ‖z - z₀‖ := by
  classical
  let g : RealConeModel κ ι → ℝ := fun z =>
    fderiv ℝ P z (EuclideanSpace.single (Sum.inr i) 1)
  let M : ℝ := C * R₂⁻¹ ^ 2 * NP
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlip' : ∀ z ∈ regularModel κ ι, ∀ z' ∈ regularModel κ ι,
      |g z - g z'| ≤ M * ‖z - z'‖ := by
    intro z hz z' hz'
    have h := hlip i z hz z' hz'
    simpa only [g, M, mul_assoc, mul_comm, mul_left_comm] using h
  have hz₀mem : z₀ ∈ ball (0 : RealConeModel κ ι) R₂ :=
    mem_ball_zero_iff.mpr hz₀
  have hev : ∀ᶠ z : regularModel κ ι in comap Subtype.val (𝓝 z₀),
      (z : RealConeModel κ ι) ∈ ball (0 : RealConeModel κ ι) R₂ :=
    preimage_mem_comap (Metric.isOpen_ball.mem_nhds hz₀mem)
  have hB : ∀ᶠ z : regularModel κ ι in comap Subtype.val (𝓝 z₀),
      |g z| ≤ C * R₂⁻¹ * NP := by
    filter_upwards [hev] with z hz
    have hb := hpoint z ⟨hz, z.property⟩
    have hle := (fderiv ℝ P (z : RealConeModel κ ι)).le_opNorm
      (EuclideanSpace.single (Sum.inr i) (1 : ℝ))
    calc
      |g z| ≤ ‖fderiv ℝ P (z : RealConeModel κ ι)‖ *
          ‖(EuclideanSpace.single (Sum.inr i) (1 : ℝ) : RealConeModel κ ι)‖ := by
        simpa only [g, Real.norm_eq_abs] using hle
      _ = ‖fderiv ℝ P (z : RealConeModel κ ι)‖ := by
        rw [m5_norm_single_inr, mul_one]
      _ ≤ C * R₂⁻¹ * NP := hb
  obtain ⟨τ, hτ, hzy⟩ := m8v_exists_limit_of_lipschitzOn_regular g hM hlip' z₀ hB
  exact ⟨τ, hτ, hzy⟩

/-- Convert a decaying scaled norm into first- and second-derivative Hölder factors. -/
lemma m8v_scaled_pointwise_algebra {δ R Nw N B μ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hδR : δ / R ≤ 1)
    (hNw0 : 0 ≤ Nw) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hNw : Nw ≤ B * (δ / R) ^ (2 + μ) * N) :
    δ⁻¹ ^ 2 * Nw ≤ B * (δ / R) ^ μ * R⁻¹ ^ 2 * N ∧
      δ⁻¹ * Nw ≤ B * (δ / R) ^ μ * R⁻¹ * N := by
  have hx0 : 0 ≤ δ / R := div_nonneg hδ.le hR.le
  have hpow : (δ / R) ^ (2 + μ) = (δ / R) ^ μ * (δ / R) ^ 2 := by
    rw [show 2 + μ = μ + 2 by ring, Real.rpow_add (div_pos hδ hR), Real.rpow_two]
  constructor
  · calc
      δ⁻¹ ^ 2 * Nw ≤ δ⁻¹ ^ 2 * (B * (δ / R) ^ (2 + μ) * N) :=
        mul_le_mul_of_nonneg_left hNw (sq_nonneg _)
      _ = B * (δ / R) ^ μ * R⁻¹ ^ 2 * N := by
        rw [hpow]
        field_simp [hδ.ne', hR.ne'] <;> ring
  · have hfactor : 0 ≤ B * (δ / R) ^ μ * R⁻¹ * N := by positivity
    calc
      δ⁻¹ * Nw ≤ δ⁻¹ * (B * (δ / R) ^ (2 + μ) * N) :=
        mul_le_mul_of_nonneg_left hNw (inv_nonneg.mpr hδ.le)
      _ = (B * (δ / R) ^ μ * R⁻¹ * N) * (δ / R) := by
        rw [hpow]
        field_simp [hδ.ne', hR.ne'] <;> ring
      _ ≤ (B * (δ / R) ^ μ * R⁻¹ * N) * 1 :=
        mul_le_mul_of_nonneg_left hδR hfactor
      _ = B * (δ / R) ^ μ * R⁻¹ * N := by ring

/-- Bounds for the two constants supplied by `hfar` on the inner ball. -/
lemma m8v_inner_constant_algebra {ϱ R Nw N B μ : ℝ}
    (hϱ : 0 < ϱ) (hR : 0 < R) (hϱR : ϱ / R ≤ 1)
    (hNw0 : 0 ≤ Nw) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hNw : Nw ≤ B * (ϱ / R) ^ (2 + μ) * N) :
    (ϱ / 2)⁻¹ ^ 2 * Nw ≤ 4 * B * (ϱ / R) ^ μ * R⁻¹ ^ 2 * N ∧
      (ϱ / 2)⁻¹ * Nw ≤ 2 * B * (ϱ / R) ^ μ * R⁻¹ * N := by
  obtain ⟨h2, h1⟩ := m8v_scaled_pointwise_algebra hϱ hR hϱR hNw0 hB hN hNw
  have hrinv2 : (ϱ / 2)⁻¹ ^ 2 = 4 * ϱ⁻¹ ^ 2 := by
    field_simp [hϱ.ne'] <;> norm_num
  have hrinv1 : (ϱ / 2)⁻¹ = 2 * ϱ⁻¹ := by
    field_simp [hϱ.ne'] <;> ring
  constructor
  · calc
      (ϱ / 2)⁻¹ ^ 2 * Nw = 4 * (ϱ⁻¹ ^ 2 * Nw) := by rw [hrinv2]; ring
      _ ≤ 4 * (B * (ϱ / R) ^ μ * R⁻¹ ^ 2 * N) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 4 * B * (ϱ / R) ^ μ * R⁻¹ ^ 2 * N := by ring
  · calc
      (ϱ / 2)⁻¹ * Nw = 2 * (ϱ⁻¹ * Nw) := by rw [hrinv1]; ring
      _ ≤ 2 * (B * (ϱ / R) ^ μ * R⁻¹ * N) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 2 * B * (ϱ / R) ^ μ * R⁻¹ * N := by ring

/-- Convert the inner constant bounds into Hölder bounds at distance `δ`. -/
lemma m8v_inner_holder_algebra {δ ϱ R Nw N B μ : ℝ}
    (hδ : 0 ≤ δ) (hϱ : 0 < ϱ) (hR : 0 < R)
    (h2 : (ϱ / 2)⁻¹ ^ 2 * Nw ≤ 4 * B * (ϱ / R) ^ μ * R⁻¹ ^ 2 * N)
    (h1 : (ϱ / 2)⁻¹ * Nw ≤ 2 * B * (ϱ / R) ^ μ * R⁻¹ * N) :
    (δ / (ϱ / 2)) ^ μ * (ϱ / 2)⁻¹ ^ 2 * Nw ≤
        (4 * B * 2 ^ μ) * (δ / R) ^ μ * R⁻¹ ^ 2 * N ∧
      (δ / (ϱ / 2)) ^ μ * (ϱ / 2)⁻¹ * Nw ≤
        (2 * B * 2 ^ μ) * (δ / R) ^ μ * R⁻¹ * N := by
  have hδr0 : 0 ≤ δ / (ϱ / 2) := div_nonneg hδ (by positivity)
  have hpow0 : 0 ≤ (δ / (ϱ / 2)) ^ μ := Real.rpow_nonneg hδr0 _
  have hprod : (δ / (ϱ / 2)) ^ μ * (ϱ / R) ^ μ = 2 ^ μ * (δ / R) ^ μ := by
    rw [← Real.mul_rpow hδr0 (div_nonneg hϱ.le hR.le)]
    have hbase : δ / (ϱ / 2) * (ϱ / R) = 2 * (δ / R) := by
      field_simp [hϱ.ne', hR.ne'] <;> ring
    rw [hbase, Real.mul_rpow (by norm_num) (div_nonneg hδ hR.le)]
  constructor
  · calc
      (δ / (ϱ / 2)) ^ μ * (ϱ / 2)⁻¹ ^ 2 * Nw =
          (δ / (ϱ / 2)) ^ μ * ((ϱ / 2)⁻¹ ^ 2 * Nw) := by ring
      _ ≤ (δ / (ϱ / 2)) ^ μ * (4 * B * (ϱ / R) ^ μ * R⁻¹ ^ 2 * N) :=
        mul_le_mul_of_nonneg_left h2 hpow0
      _ = 4 * B * ((δ / (ϱ / 2)) ^ μ * (ϱ / R) ^ μ) * R⁻¹ ^ 2 * N := by ring
      _ = (4 * B * 2 ^ μ) * (δ / R) ^ μ * R⁻¹ ^ 2 * N := by rw [hprod]; ring
  · calc
      (δ / (ϱ / 2)) ^ μ * (ϱ / 2)⁻¹ * Nw =
          (δ / (ϱ / 2)) ^ μ * ((ϱ / 2)⁻¹ * Nw) := by ring
      _ ≤ (δ / (ϱ / 2)) ^ μ * (2 * B * (ϱ / R) ^ μ * R⁻¹ * N) :=
        mul_le_mul_of_nonneg_left h1 hpow0
      _ = 2 * B * ((δ / (ϱ / 2)) ^ μ * (ϱ / R) ^ μ) * R⁻¹ * N := by ring
      _ = (2 * B * 2 ^ μ) * (δ / R) ^ μ * R⁻¹ * N := by rw [hprod]; ring

/-- Normalize the outer decay norm using `s ≤ a * δ` and `R₂ = R / 2`. -/
lemma m8v_outer_norm_algebra {δ R s Nw N A a μ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hA : 0 ≤ A) (hN : 0 ≤ N) (hμ0 : 0 < μ) (hsδ : s ≤ a * δ)
    (hNw : Nw ≤ (s / δ) ^ d * (s / (R / 2)) ^ (2 + μ) * (A * N)) :
    Nw ≤ (a ^ d * (2 * a) ^ (2 + μ) * A) * (δ / R) ^ (2 + μ) * N := by
  have hsδ' : s / δ ≤ a := (div_le_iff₀ hδ).mpr hsδ
  have hsR : s / (R / 2) ≤ (2 * a) * (δ / R) := by
    calc
      s / (R / 2) ≤ (a * δ) / (R / 2) := by gcongr
      _ = (2 * a) * (δ / R) := by field_simp [hR.ne']
  have hpow1 : (s / δ) ^ d ≤ a ^ d :=
    pow_le_pow_left₀ (div_nonneg hs hδ.le) hsδ' d
  have hpow2 : (s / (R / 2)) ^ (2 + μ) ≤ ((2 * a) * (δ / R)) ^ (2 + μ) := by
    apply Real.rpow_le_rpow (div_nonneg hs (by positivity)) hsR
    linarith
  calc
    Nw ≤ (s / δ) ^ d * (s / (R / 2)) ^ (2 + μ) * (A * N) := hNw
    _ ≤ a ^ d * (s / (R / 2)) ^ (2 + μ) * (A * N) := by gcongr
    _ ≤ a ^ d * ((2 * a) * (δ / R)) ^ (2 + μ) * (A * N) := by gcongr
    _ = (a ^ d * (2 * a) ^ (2 + μ) * A) * (δ / R) ^ (2 + μ) * N := by
      rw [Real.mul_rpow (mul_nonneg (by norm_num) ha) (div_nonneg hδ.le hR.le)]
      ring

/-- Assemble the far, intermediate, and large-radius regimes. -/
lemma m8v_harmonicHolder_near_assemble [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    {C₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfar : ∀ (b : κ) (p : RealConeModel κ ι) (R : ℝ), 0 < R →
      R ≤ ‖p.cone b‖ / 2 → HarmonicHolderAt β e μ C₀ c₀ p R) [Nonempty κ]
    {Clarge clarge : ℝ} (hclarge : 0 < clarge)
    (hlarge : ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R → ∀ (b : κ),
      (∀ a, ‖p.cone a‖ ≤ ‖p.cone b‖) →
      4 * ((Fintype.card κ : ℝ) + 1) * ‖p.cone b‖ < R →
      HarmonicHolderAt β e μ Clarge clarge p R) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R →
      HarmonicHolderAt β e μ C c p R := by
  classical
  let Cfar : ℝ := max C₀ 0
  let K : ℝ := 4 * ((Fintype.card κ : ℝ) + 1)
  let Cmid : ℝ := Cfar * (2 * K) ^ (d + 2) * (2 * K) ^ μ
  let C : ℝ := max Cfar (max Cmid Clarge)
  let c : ℝ := min (min c₀ (c₀ / (2 * K))) clarge
  have hCfar : 0 ≤ Cfar := le_max_right _ _
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have h2K : 0 < 2 * K := by positivity
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (lt_min hc₀ (div_pos hc₀ h2K)) hclarge
  have hfar' : ∀ (b : κ) (p : RealConeModel κ ι) (R : ℝ), 0 < R →
      R ≤ ‖p.cone b‖ / 2 → HarmonicHolderAt β e μ Cfar c₀ p R :=
    fun b p R hR hRb => HarmonicHolderAt.mono hR (le_max_left _ _) le_rfl (hfar b p R hR hRb)
  have hc_c0 : c ≤ c₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hc_mid : c ≤ c₀ / (2 * K) := (min_le_left _ _).trans (min_le_right _ _)
  have hc_large : c ≤ clarge := min_le_right _ _
  have hC_far : Cfar ≤ C := le_max_left _ _
  have hC_mid : Cmid ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_large : Clarge ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, c, hc, fun p R hR => ?_⟩
  obtain ⟨b, -, hbmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset κ) (fun a : κ => ‖p.cone a‖)
      Finset.univ_nonempty
  have hbmax' : ∀ a, ‖p.cone a‖ ≤ ‖p.cone b‖ := fun a => hbmax a (Finset.mem_univ a)
  by_cases hcase₁ : R ≤ ‖p.cone b‖ / 2
  · exact HarmonicHolderAt.mono hR hC_far hc_c0 (hfar' b p R hR hcase₁)
  · have hcase₁' : ‖p.cone b‖ / 2 < R := lt_of_not_ge hcase₁
    by_cases hcase₂ : R ≤ K * ‖p.cone b‖
    · have hϱpos : 0 < ‖p.cone b‖ := by
        have hϱ0 := norm_nonneg (p.cone b)
        by_contra h
        have hϱ0' : ‖p.cone b‖ = 0 := le_antisymm (le_of_not_gt h) hϱ0
        rw [hϱ0'] at hcase₁' hcase₂
        norm_num at hcase₁' hcase₂
        linarith
      let r : ℝ := ‖p.cone b‖ / 2
      have hr : 0 < r := by dsimp [r]; positivity
      have hrR : r ≤ R := hcase₁'.le
      have hrestrict := m8v_harmonicHolderAt_restrict_radius (d := d) hCfar hc₀ hμ0
        hr hR hrR (hfar' b p r hr (by dsimp [r]; exact le_rfl))
      let t : ℝ := R / r
      have ht : 1 ≤ t := (one_le_div hr).mpr hrR
      have htK : t ≤ 2 * K := by
        dsimp [t, r]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hCoef : Cfar * t ^ (d + 2) * t ^ μ ≤ C := by
        calc
          Cfar * t ^ (d + 2) * t ^ μ ≤ Cfar * (2 * K) ^ (d + 2) * (2 * K) ^ μ := by
            gcongr
          _ = Cmid := rfl
          _ ≤ C := hC_mid
      have hcCoef : c ≤ c₀ * (r / R) := by
        have hratio : c₀ / (2 * K) ≤ c₀ * (r / R) := by
          have ht0 : 0 < t := zero_lt_one.trans_le ht
          have heq : c₀ * (r / R) = c₀ / t := by
            dsimp [t]
            field_simp [hR.ne', hr.ne']
          rw [heq]
          apply (div_le_div_iff₀ h2K ht0).mpr
          exact mul_le_mul_of_nonneg_left htK hc₀.le
        exact hc_mid.trans hratio
      exact HarmonicHolderAt.mono hR hCoef hcCoef hrestrict
    · have hcase₂' : K * ‖p.cone b‖ < R := lt_of_not_ge hcase₂
      apply HarmonicHolderAt.mono hR hC_large hc_large
      apply hlarge p R hR b hbmax'
      simpa only [K] using hcase₂'

/-- General norm normalization with ball radius `r = q * δ`. -/
lemma m8v_norm_algebra_general {r δ R s Nw N A a q μ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hR : 0 < R) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hA : 0 ≤ A) (hN : 0 ≤ N) (hμ0 : 0 < μ)
    (hrq : r = q * δ) (hsr : s ≤ a * r)
    (hNw : Nw ≤ (s / r) ^ d * (s / (R / 2)) ^ (2 + μ) * (A * N)) :
    Nw ≤ (a ^ d * (2 * a * q) ^ (2 + μ) * A) * (δ / R) ^ (2 + μ) * N := by
  have hsr' : s / r ≤ a := (div_le_iff₀ hr).mpr hsr
  have hsR : s / (R / 2) ≤ (2 * a * q) * (δ / R) := by
    calc
      s / (R / 2) ≤ (a * r) / (R / 2) := by gcongr
      _ = (2 * a * q) * (δ / R) := by
        rw [hrq]
        field_simp [hR.ne'] <;> ring
  have hpow1 : (s / r) ^ d ≤ a ^ d :=
    pow_le_pow_left₀ (div_nonneg hs hr.le) hsr' d
  have hpow2 : (s / (R / 2)) ^ (2 + μ) ≤ ((2 * a * q) * (δ / R)) ^ (2 + μ) := by
    apply Real.rpow_le_rpow (div_nonneg hs (by positivity)) hsR
    linarith
  calc
    Nw ≤ (s / r) ^ d * (s / (R / 2)) ^ (2 + μ) * (A * N) := hNw
    _ ≤ a ^ d * (s / (R / 2)) ^ (2 + μ) * (A * N) := by gcongr
    _ ≤ a ^ d * ((2 * a * q) * (δ / R)) ^ (2 + μ) * (A * N) := by gcongr
    _ = (a ^ d * (2 * a * q) ^ (2 + μ) * A) * (δ / R) ^ (2 + μ) * N := by
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg (by norm_num) ha) hq)
        (div_nonneg hδ.le hR.le)]
      ring

/-- A triangle-inequality criterion for inclusion of coordinate balls. -/
lemma m8v_ball_subset_coord {e : RealConeIndex κ ι ≃ Fin d}
    {x y : RealConeModel κ ι} {r R : ℝ} (h : dist x y + r ≤ R) :
    ball (coordIso e x) r ⊆ ball (coordIso e y) R := by
  rw [← (coordIso e).image_ball x r, ← (coordIso e).image_ball y R]
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, ?_, rfl⟩
  rw [Metric.mem_ball] at hz ⊢
  calc
    dist z y ≤ dist z x + dist x y := dist_triangle _ _ _
    _ < r + dist x y := by gcongr
    _ = dist x y + r := by ring
    _ ≤ R := h

set_option maxHeartbeats 4000000 in
/-- The large-radius regime, using the vertex expansion with exponent `μ`. -/
lemma m8v_harmonicHolder_large [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    {C₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfar : ∀ (b : κ) (p : RealConeModel κ ι) (R : ℝ), 0 < R →
      R ≤ ‖p.cone b‖ / 2 → HarmonicHolderAt β e μ C₀ c₀ p R) [Nonempty κ] :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R → ∀ (b : κ),
      (∀ a, ‖p.cone a‖ ≤ ‖p.cone b‖) →
      4 * ((Fintype.card κ : ℝ) + 1) * ‖p.cone b‖ < R →
      HarmonicHolderAt β e μ C c p R := by
  classical
  obtain ⟨CH2, hCH2, hH2⟩ := explicitH2_bounds (κ := κ) (ι := ι) (d := d) β hβ e
  obtain ⟨CHBraw, hCHBraw⟩ := harmonic_bound (κ := κ) (ι := ι) (d := d) hd β hβ e
  let CHB : ℝ := max CHBraw 0
  have hCHB : 0 ≤ CHB := le_max_right _ _
  have hHB : ∀ (q : RealConeModel κ ι) (S : ℝ)
      (v : L2Pair volume (ball (coordIso e q) S)) (V : RealConeModel κ ι → ℝ),
      q ∈ regularModel κ ι → 0 < S → (coneCoeff β e).IsWeakSolution 0 v → IsRep e v V →
      ‖fderiv ℝ V q‖ ≤ CHB * S⁻¹ * √(scaledNormSq v.fst (ball (coordIso e q) S) S) ∧
      ∀ D : D2Op β ι, |D.eval V q| ≤
        CHB * S⁻¹ ^ 2 * √(scaledNormSq v.fst (ball (coordIso e q) S) S) := by
    intro q S v V hq hS hv hV
    obtain ⟨-, h2, h3⟩ := hCHBraw q S v V hq hS hv hV
    have hcoef : CHBraw ≤ CHB := le_max_left _ _
    refine ⟨h2.trans ?_, fun D => (h3 D).trans ?_⟩
    · gcongr
    · gcongr
  let Cfar : ℝ := max C₀ 0
  have hCfar : 0 ≤ Cfar := le_max_right _ _
  have hfar' : ∀ (b : κ) (p : RealConeModel κ ι) (R : ℝ), 0 < R →
      R ≤ ‖p.cone b‖ / 2 → HarmonicHolderAt β e μ Cfar c₀ p R :=
    fun b p R hR hRb => HarmonicHolderAt.mono hR (le_max_left _ _) le_rfl (hfar b p R hR hRb)
  let n : ℝ := (Fintype.card κ : ℝ)
  let c' : ℝ := min (c₀ / 2) (1 / 16)
  let A0 : ℝ := 2 * (n + 1)
  let B0 : ℝ := A0 ^ d * (2 * A0 * (1 / 2)) ^ (2 + μ) * 2 ^ d
  let a : ℝ := 2 + n / c'
  let B : ℝ := a ^ d * (2 * a * 1) ^ (2 + μ) * 2 ^ d
  let CA : ℝ := 4 * Cfar * B0
  let CB : ℝ := CA * 2 ^ μ
  let CC : ℝ := CA * (1 / c') ^ μ
  let CD : ℝ := 4 * CH2 * 2 ^ d
  let CE : ℝ := CHB * B
  let C : ℝ := CA + CB + CC + CD + CE
  have hn0 : 0 ≤ n := by dsimp [n]; positivity
  have hc' : 0 < c' := by dsimp [c']; exact lt_min (by positivity) (by norm_num)
  have hc'c0 : c' ≤ c₀ / 2 := min_le_left _ _
  have hc'R : c' ≤ 1 / 16 := min_le_right _ _
  have hA0 : 0 ≤ A0 := by dsimp [A0]; positivity
  have hB0 : 0 ≤ B0 := by dsimp [B0]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hCA0 : 0 ≤ CA := by dsimp [CA]; positivity
  have hCB0 : 0 ≤ CB := by dsimp [CB]; positivity
  have hCC0 : 0 ≤ CC := by dsimp [CC]; positivity
  have hCD0 : 0 ≤ CD := by dsimp [CD]; positivity
  have hCE0 : 0 ≤ CE := by dsimp [CE]; positivity
  have hCA_CD : CA + CD ≤ C := by dsimp [C]; linarith
  have hCC_CD : CC + CD ≤ C := by dsimp [C]; linarith
  have hCB_le : CB ≤ C := by dsimp [C]; linarith
  have hCE_CC : CE + CC ≤ C := by dsimp [C]; linarith
  have hCB_CD : CB + CD ≤ C := by dsimp [C]; linarith
  have hCE_CC_CD : CE + CC + CD ≤ C := by dsimp [C]; linarith
  have hCA_le : CA ≤ C := by linarith
  have hCC_le : CC ≤ C := by linarith
  have hCD_le : CD ≤ C := by linarith
  have hCE_le : CE ≤ C := by linarith
  have hCA_half : 2 * Cfar * B0 ≤ CA := by dsimp [CA]; nlinarith [mul_nonneg hCfar hB0]
  have hCB_half : Cfar * (2 * B0 * 2 ^ μ) ≤ CB := by
    dsimp [CB, CA]
    have hpow : 0 ≤ (2 : ℝ) ^ μ := Real.rpow_nonneg (by norm_num) _
    nlinarith [mul_nonneg (mul_nonneg hCfar hB0) hpow]
  have hCC_half : (2 * Cfar * B0) * (1 / c') ^ μ ≤ CC := by
    dsimp [CC, CA]
    have hpow : 0 ≤ (1 / c') ^ μ := Real.rpow_nonneg (by positivity) _
    nlinarith [mul_nonneg (mul_nonneg hCfar hB0) hpow]
  have hCD_half : 2 * CH2 * 2 ^ d ≤ CD := by dsimp [CD]; nlinarith
  refine ⟨C, c', hc', ?_⟩
  intro p R hR b hmax hlarge
  intro hpair U hh hU
  let ϱ : ℝ := ‖p.cone b‖
  let p₀ : RealConeModel κ ι := vertexOf p
  let R₂ : ℝ := R / 2
  have hϱ0 : 0 ≤ ϱ := norm_nonneg _
  have hR₂ : 0 < R₂ := by dsimp [R₂]; positivity
  have hlarge' : 4 * (n + 1) * ϱ < R := by simpa only [n, ϱ] using hlarge
  have hnR : n * ϱ < R / 4 := by nlinarith
  have hdist : ‖p - p₀‖ ≤ n * ϱ := by
    simpa only [n, p₀] using norm_sub_vertexOf_le hϱ0 hmax
  have hdistR₂ : ‖p - p₀‖ < R₂ := by dsimp [R₂]; linarith
  have hp₀cone : ∀ a, p₀.cone a = 0 := by intro a; simp [p₀, vertexOf]
  have hp₀eq : p₀ = m9_pureEucl (κ := κ) (ι := ι) p.eucl := by rfl
  have hsub0 : ball (coordIso e p₀) R₂ ⊆ ball (coordIso e p) R := by
    apply m8v_ball_subset_coord
    have hdist' : dist p₀ p = ‖p - p₀‖ := by rw [dist_eq_norm, norm_sub_rev]
    rw [hdist']
    dsimp [R₂]
    linarith
  let h0 : L2Pair volume (ball (coordIso e p₀) R₂) := L2Pair.restrict hsub0 hpair
  have hh0 : (coneCoeff β e).IsWeakSolution 0 h0 := by
    have hrestrict := hh.restrict hsub0
    simpa [h0] using hrestrict
  obtain ⟨P, hP, hP_N, hdecay⟩ :=
    vertex_expansion (κ := κ) (ι := ι) (d := d) hd β hβ e (μ := μ)
      hμ1 hμ hp₀cone hR₂ hh0
  let Psh : RealConeModel κ ι → ℝ := fun y => P (y - p₀)
  have hβle : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  have hPsh_mem : Psh ∈ explicitH2 (ι := ι) β := by
    dsimp only [Psh]
    rw [hp₀eq]
    exact m9_contDiffOn_sub_pureEucl_mem_explicitH2 hβle hP p.eucl
  have hPsh_contDiff : ContDiffOn ℝ 2 Psh (regularModel κ ι) := by
    dsimp only [Psh]
    rw [hp₀eq]
    exact m9_contDiffOn_sub_pureEucl_of_explicitH2 hβle hP p.eucl
  obtain ⟨Ppair, hPweak, hPrep⟩ :=
    m9_exists_isRep_explicitH2 (κ := κ) (ι := ι) (d := d) hβle hPsh_mem e
      (Ω := ball (coordIso e p₀) R₂) Metric.isOpen_ball Metric.isBounded_ball
  let w0 : L2Pair volume (ball (coordIso e p₀) R₂) := h0 - Ppair
  let U_w : RealConeModel κ ι → ℝ := fun y => U y - Psh y
  have hh_w0 : (coneCoeff β e).IsWeakSolution 0 w0 :=
    m9_isWeakSolution_zero_sub hh0 hPweak
  obtain ⟨hUw0, hae_w0⟩ := m8v_isRep_sub (β := β) (m9_isRep_restrict hsub0 hU) hPrep
  have hUw0' : IsRep e w0 U_w := hUw0
  let Wfun : 𝔼 → ℝ := fun x => (h0.fst : 𝔼 → ℝ) x - P ((coordIso e).symm x - p₀)
  have hae_wW : (w0.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p₀) R₂)] Wfun := by
    filter_upwards [hae_w0] with x hx
    rw [hx]
  have hWmem : MemLp Wfun 2 (volume.restrict (ball (coordIso e p₀) R₂)) :=
    MemLp.ae_eq hae_wW (Lp.memLp w0.fst)
  let N : ℝ := √(scaledNormSq hpair.fst (ball (coordIso e p) R) R)
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hbig : √(scaledNormSq h0.fst (ball (coordIso e p₀) R₂) R₂) ≤ 2 ^ d * N := by
    rw [show scaledNormSq h0.fst (ball (coordIso e p₀) R₂) R₂ =
      scaledNormSq hpair.fst (ball (coordIso e p₀) R₂) R₂ from
        m5_scaledNormSq_restrict_fst hsub0 hpair R₂]
    have h := m9_sqrt_scaledNormSq_le_of_subset hR₂ hR (by dsimp [R₂]; linarith)
      hsub0 (Lp.memLp hpair.fst)
    have hratio : R / R₂ = 2 := by dsimp [R₂]; field_simp
    rw [hratio] at h
    exact h
  have hWdecay : ∀ s : ℝ, 0 < s → s ≤ R₂ →
      scaledNormSq Wfun (ball (coordIso e p₀) s) s ≤
        (s / R₂) ^ (2 * (2 + μ)) * scaledNormSq h0.fst (ball (coordIso e p₀) R₂) R₂ := by
    intro s hs hsR₂
    have h := hdecay s hs hsR₂
    simpa only [Wfun] using h
  have hNP0 : 0 ≤ √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R₂) R₂) :=
    Real.sqrt_nonneg _
  have hNP : √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R₂) R₂) ≤
      2 ^ d * N := (Real.sqrt_le_sqrt hP_N).trans hbig
  have hR₂inv : R₂⁻¹ = 2 * R⁻¹ := by dsimp [R₂]; field_simp [hR.ne']
  have hH2P := hH2 P hP R₂ hR₂
  have hP_D : ∀ D : D2Op β ι, ∃ τ : ℝ,
      |τ| ≤ CD * R⁻¹ ^ 2 * N ∧ ∀ z ∈ regularModel κ ι, D.eval P z = τ := by
    intro D
    obtain ⟨τ, hτ, hconst⟩ := hH2P.2.1 D
    refine ⟨τ, ?_, hconst⟩
    calc
      |τ| ≤ CH2 * R₂⁻¹ ^ 2 *
          √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R₂) R₂) := hτ
      _ ≤ CH2 * R₂⁻¹ ^ 2 * (2 ^ d * N) := by gcongr
      _ = CD * R⁻¹ ^ 2 * N := by rw [hR₂inv]; dsimp [CD]; ring
  have hP_i : ∀ i : ι, ∃ τ : ℝ,
      |τ| ≤ (2 * CH2 * 2 ^ d) * R⁻¹ * N ∧
      ∀ y ∈ regularModel κ ι,
        |fderiv ℝ Psh y (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
          CD * (‖y - p‖ / R) * R⁻¹ * N := by
    intro i
    have hpoint : ∀ z ∈ ball (0 : RealConeModel κ ι) R₂ ∩ regularModel κ ι,
        ‖fderiv ℝ P z‖ ≤ CH2 * R₂⁻¹ *
          √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R₂) R₂) :=
      fun z hz => (hH2P.1 z hz).2.2
    have hlip : ∀ i : ι, ∀ z ∈ regularModel κ ι, ∀ z' ∈ regularModel κ ι,
        |fderiv ℝ P z (EuclideanSpace.single (Sum.inr i) 1) -
          fderiv ℝ P z' (EuclideanSpace.single (Sum.inr i) 1)| ≤
          CH2 * R₂⁻¹ ^ 2 * ‖z - z'‖ *
            √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R₂) R₂) :=
      hH2P.2.2
    obtain ⟨τ, hτ, hlim⟩ := m8v_explicitH2_tangential_limit (β := β) (P := P) (C := CH2)
      (R₂ := R₂) (NP := √(scaledNormSq (fun x => P ((coordIso e).symm x))
        (ball (0 : 𝔼) R₂) R₂)) hCH2 hNP0 hR₂ hpoint hlip hdistR₂ i
    refine ⟨τ, ?_, ?_⟩
    · calc
        |τ| ≤ CH2 * R₂⁻¹ *
            √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R₂) R₂) := hτ
        _ ≤ CH2 * R₂⁻¹ * (2 ^ d * N) := by gcongr
        _ = (2 * CH2 * 2 ^ d) * R⁻¹ * N := by rw [hR₂inv]; ring
    · intro y hy
      have hy_z : y - p₀ ∈ regularModel κ ι := by
        rw [hp₀eq]
        exact (m9_mem_regularModel_sub_pureEucl_iff (κ := κ) (ι := ι) p.eucl y).mpr hy
      have hPdiff : DifferentiableAt ℝ P (y - p₀) :=
        (explicitH2_le_classicalHarmonic hβle hP).differentiableAt hy_z
      have hfd : fderiv ℝ Psh y (EuclideanSpace.single (Sum.inr i) 1) =
          fderiv ℝ P (y - p₀) (EuclideanSpace.single (Sum.inr i) 1) := by
        dsimp only [Psh]
        rw [hp₀eq]
        exact m9_fderiv_sub_pureEucl_apply P p.eucl y _ (by simpa only [hp₀eq] using hPdiff)
      have h := hlim (y - p₀) hy_z
      have hdist_eq : (y - p₀) - (p - p₀) = y - p := by abel
      rw [hdist_eq] at h
      rw [hfd]
      calc
        |fderiv ℝ P (y - p₀) (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
            (CH2 * R₂⁻¹ ^ 2 *
              √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R₂) R₂)) *
              ‖y - p‖ := h
        _ ≤ (CH2 * R₂⁻¹ ^ 2 * (2 ^ d * N)) * ‖y - p‖ := by gcongr
        _ = CD * (‖y - p‖ / R) * R⁻¹ * N := by
          rw [hR₂inv]
          dsimp [CD]
          field_simp [hR.ne'] <;> ring
  have hδ16 : ∀ y : RealConeModel κ ι, ‖y - p‖ < c' * R → ‖y - p‖ < R / 16 := by
    intro y hδ
    calc
      ‖y - p‖ < c' * R := hδ
      _ ≤ (1 / 16) * R := mul_le_mul_of_nonneg_right hc'R hR.le
      _ = R / 16 := by ring
  have hdistR4 : ‖p - p₀‖ < R / 4 := hdist.trans_lt hnR
  have hcd : ∀ y ∈ regularModel κ ι, ‖y - p‖ < c' * R →
      ContDiffAt ℝ 2 U y ∧ ContDiffAt ℝ 2 U_w y ∧ ContDiffAt ℝ 2 Psh y := by
    intro y hy hδ
    have hδR : ‖y - p‖ < R := by linarith [hδ16 y hδ]
    have hy_p : y ∈ ball p R := by rw [Metric.mem_ball, dist_eq_norm]; exact hδR
    have htri := dist_triangle y p p₀
    simp only [dist_eq_norm] at htri
    have hy_p0norm : ‖y - p₀‖ < R₂ := by
      dsimp [R₂]
      linarith [hδ16 y hδ]
    have hy_p0 : y ∈ ball p₀ R₂ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hy_p0norm
    have hy_p_mem : y ∈ coordIso e ⁻¹' ball (coordIso e p) R := by
      rw [swarm_preimage_ball_coordIso]
      exact hy_p
    have hy_p0_mem : y ∈ coordIso e ⁻¹' ball (coordIso e p₀) R₂ := by
      rw [swarm_preimage_ball_coordIso]
      exact hy_p0
    have hUcd : ContDiffAt ℝ 2 U y :=
      hU.contDiffOn.contDiffAt
        (((Metric.isOpen_ball.preimage (coordIso e).continuous).inter
          isOpen_regularModel).mem_nhds ⟨hy_p_mem, hy⟩)
    have hUwcd : ContDiffAt ℝ 2 U_w y :=
      hUw0'.contDiffOn.contDiffAt
        (((Metric.isOpen_ball.preimage (coordIso e).continuous).inter
          isOpen_regularModel).mem_nhds ⟨hy_p0_mem, hy⟩)
    have hPshcd : ContDiffAt ℝ 2 Psh y :=
      hPsh_contDiff.contDiffAt (isOpen_regularModel.mem_nhds hy)
    exact ⟨hUcd, hUwcd, hPshcd⟩
  have houter : ∀ y ∈ regularModel κ ι, 0 < ‖y - p‖ → c' * ϱ ≤ ‖y - p‖ →
      ‖y - p‖ < c' * R →
      (∀ D : D2Op β ι, |D.eval U_w y| ≤
        CE * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N) ∧
      (∀ i : ι, |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1)| ≤
        CE * (‖y - p‖ / R) ^ μ * R⁻¹ * N) := by
    intro y hy hδpos hϱδ hδR
    let δ : ℝ := ‖y - p‖
    let s : ℝ := 2 * δ + n * ϱ
    have hδpos' : 0 < δ := hδpos
    have hδ16' : δ < R / 16 := hδ16 y hδR
    have hs0 : 0 < s := by
      dsimp [s]
      nlinarith [mul_nonneg hn0 hϱ0]
    have hsR₂ : s ≤ R₂ := by
      dsimp [s, R₂]
      linarith
    have hδs : δ ≤ s := by
      dsimp [s]
      nlinarith [mul_nonneg hn0 hϱ0]
    have hsub_y : ball (coordIso e y) δ ⊆ ball (coordIso e p₀) s := by
      apply m8v_ball_subset_coord
      have htri := dist_triangle y p p₀
      simp only [dist_eq_norm] at htri
      have hdist' : dist y p₀ ≤ δ + n * ϱ := by
        calc
          dist y p₀ ≤ ‖y - p‖ + ‖p - p₀‖ := by simpa only [dist_eq_norm] using htri
          _ ≤ δ + n * ϱ := by dsimp [δ]; gcongr
      dsimp [s]
      linarith
    have hsubS : ball (coordIso e p₀) s ⊆ ball (coordIso e p₀) R₂ :=
      Metric.ball_subset_ball hsR₂
    have hnormW := m8v_sqrt_scaledNormSq_le_of_decay (d := d) (W := Wfun)
      (f := (h0.fst : 𝔼 → ℝ)) (x := coordIso e y) (y := coordIso e p₀)
      (r := δ) (s := s) (S := R₂) (A := 2 ^ d) (N := N) (μ := μ)
      hδpos' hs0 hR₂ hδs hsR₂ hsub_y hsubS hWmem (hWdecay s hs0 hsR₂) hbig
    have hsub_pair : ball (coordIso e y) δ ⊆ ball (coordIso e p₀) R₂ :=
      hsub_y.trans hsubS
    let wy : L2Pair volume (ball (coordIso e y) δ) := L2Pair.restrict hsub_pair w0
    have hh_wy : (coneCoeff β e).IsWeakSolution 0 wy := by
      have hrestrict := hh_w0.restrict hsub_pair
      simpa [wy] using hrestrict
    have hU_wy : IsRep e wy U_w := m9_isRep_restrict hsub_pair hUw0'
    have hSNwy : scaledNormSq wy.fst (ball (coordIso e y) δ) δ =
        scaledNormSq Wfun (ball (coordIso e y) δ) δ := by
      dsimp only [wy]
      rw [m5_scaledNormSq_restrict_fst hsub_pair w0 δ]
      exact m5_scaledNormSq_congr_ae
        (ae_restrict_of_ae_restrict_of_subset hsub_pair hae_wW)
    have hnormwy : √(scaledNormSq wy.fst (ball (coordIso e y) δ) δ) ≤
        (s / δ) ^ d * (s / R₂) ^ (2 + μ) * (2 ^ d * N) := by
      rw [hSNwy]
      exact hnormW
    have hratio : ϱ ≤ δ / c' := by
      apply (le_div_iff₀ hc').mpr
      simpa only [δ, mul_comm] using hϱδ
    have hnratio : n * ϱ ≤ (n / c') * δ := by
      calc
        n * ϱ ≤ n * (δ / c') := mul_le_mul_of_nonneg_left hratio hn0
        _ = (n / c') * δ := by ring
    have hsδ : s ≤ a * δ := by
      dsimp [s, a]
      linarith
    have hnorm := m8v_norm_algebra_general (d := d) (r := δ) (δ := δ) (R := R)
      (s := s) (Nw := √(scaledNormSq wy.fst (ball (coordIso e y) δ) δ))
      (N := N) (A := 2 ^ d) (a := a) (q := 1) (μ := μ)
      hδpos' hδpos' hR hs0.le ha (by norm_num) (by positivity) hN0 hμ0
      (by ring) hsδ (by simpa only [R₂] using hnormwy)
    have hnormB : √(scaledNormSq wy.fst (ball (coordIso e y) δ) δ) ≤
        B * (δ / R) ^ (2 + μ) * N := by simpa only [B] using hnorm
    have hδR1 : δ / R ≤ 1 := (div_le_one hR).mpr (by linarith)
    obtain ⟨halg2, halg1⟩ := m8v_scaled_pointwise_algebra hδpos' hR hδR1
      (Real.sqrt_nonneg _) hB hN0 hnormB
    have hbound := hHB y δ wy U_w hy hδpos' hh_wy hU_wy
    constructor
    · intro D
      calc
        |D.eval U_w y| ≤ CHB * δ⁻¹ ^ 2 *
            √(scaledNormSq wy.fst (ball (coordIso e y) δ) δ) := hbound.2 D
        _ ≤ CHB * (B * (δ / R) ^ μ * R⁻¹ ^ 2 * N) :=
          by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left halg2 hCHB
        _ = CE * (δ / R) ^ μ * R⁻¹ ^ 2 * N := by dsimp [CE]; ring
    · intro i
      have hdir : |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1)| ≤
          ‖fderiv ℝ U_w y‖ := by
        have h := (fderiv ℝ U_w y).le_opNorm
          (EuclideanSpace.single (Sum.inr i) (1 : ℝ))
        simpa only [Real.norm_eq_abs, m5_norm_single_inr, mul_one] using h
      calc
        |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1)| ≤ ‖fderiv ℝ U_w y‖ := hdir
        _ ≤ CHB * δ⁻¹ * √(scaledNormSq wy.fst (ball (coordIso e y) δ) δ) := hbound.1
        _ ≤ CHB * (B * (δ / R) ^ μ * R⁻¹ * N) :=
          by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left halg1 hCHB
        _ = CE * (δ / R) ^ μ * R⁻¹ * N := by dsimp [CE]; ring
  have hinner : 0 < ϱ →
      (∀ D : D2Op β ι, ∃ τ : ℝ, |τ| ≤ CA * (ϱ / R) ^ μ * R⁻¹ ^ 2 * N ∧
        ∀ y ∈ regularModel κ ι, ‖y - p‖ < c' * ϱ →
          |D.eval U_w y - τ| ≤ CB * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N) ∧
      (∀ i : ι, ∃ τ : ℝ, |τ| ≤ (2 * Cfar * B0) * (ϱ / R) ^ μ * R⁻¹ * N ∧
        ∀ y ∈ regularModel κ ι, ‖y - p‖ < c' * ϱ →
          |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
            (Cfar * (2 * B0 * 2 ^ μ)) * (‖y - p‖ / R) ^ μ * R⁻¹ * N) := by
    intro hϱpos
    let r : ℝ := ϱ / 2
    let s : ℝ := (n + 1) * ϱ
    have hr : 0 < r := by dsimp [r]; positivity
    have hs : 0 < s := by dsimp [s]; positivity
    have hϱR4 : ϱ < R / 4 := by nlinarith
    have hsR₂ : s ≤ R₂ := by dsimp [s, R₂]; linarith
    have hrs : r ≤ s := by dsimp [r, s]; nlinarith
    have hsub_pr : ball (coordIso e p) r ⊆ ball (coordIso e p₀) s := by
      apply m8v_ball_subset_coord
      have hpp : dist p p₀ = ‖p - p₀‖ := dist_eq_norm _ _
      rw [hpp]
      dsimp [r, s]
      linarith
    have hsubS : ball (coordIso e p₀) s ⊆ ball (coordIso e p₀) R₂ :=
      Metric.ball_subset_ball hsR₂
    have hnormW := m8v_sqrt_scaledNormSq_le_of_decay (d := d) (W := Wfun)
      (f := (h0.fst : 𝔼 → ℝ)) (x := coordIso e p) (y := coordIso e p₀)
      (r := r) (s := s) (S := R₂) (A := 2 ^ d) (N := N) (μ := μ)
      hr hs hR₂ hrs hsR₂ hsub_pr hsubS hWmem (hWdecay s hs hsR₂) hbig
    have hsub_pair : ball (coordIso e p) r ⊆ ball (coordIso e p₀) R₂ :=
      hsub_pr.trans hsubS
    let wr : L2Pair volume (ball (coordIso e p) r) := L2Pair.restrict hsub_pair w0
    have hh_wr : (coneCoeff β e).IsWeakSolution 0 wr := by
      have hrestrict := hh_w0.restrict hsub_pair
      simpa [wr] using hrestrict
    have hU_wr : IsRep e wr U_w := m9_isRep_restrict hsub_pair hUw0'
    have hSNwr : scaledNormSq wr.fst (ball (coordIso e p) r) r =
        scaledNormSq Wfun (ball (coordIso e p) r) r := by
      dsimp only [wr]
      rw [m5_scaledNormSq_restrict_fst hsub_pair w0 r]
      exact m5_scaledNormSq_congr_ae
        (ae_restrict_of_ae_restrict_of_subset hsub_pair hae_wW)
    have hnormwr : √(scaledNormSq wr.fst (ball (coordIso e p) r) r) ≤
        (s / r) ^ d * (s / R₂) ^ (2 + μ) * (2 ^ d * N) := by
      rw [hSNwr]
      exact hnormW
    have hsr : s ≤ A0 * r := by
      dsimp [s, A0, r]
      ring_nf
      exact le_rfl
    have hnorm := m8v_norm_algebra_general (d := d) (r := r) (δ := ϱ) (R := R)
      (s := s) (Nw := √(scaledNormSq wr.fst (ball (coordIso e p) r) r))
      (N := N) (A := 2 ^ d) (a := A0) (q := 1 / 2) (μ := μ)
      hr hϱpos hR hs.le hA0 (by norm_num) (by positivity) hN0 hμ0
      (by dsimp [r]; ring) hsr (by simpa only [R₂] using hnormwr)
    have hnormB : √(scaledNormSq wr.fst (ball (coordIso e p) r) r) ≤
        B0 * (ϱ / R) ^ (2 + μ) * N := by simpa only [B0] using hnorm
    have hϱR0 : 0 ≤ ϱ / R := div_nonneg hϱ0 hR.le
    have hϱR1 : ϱ / R ≤ 1 := (div_le_one hR).mpr (by linarith)
    obtain ⟨hconst2, hconst1⟩ := m8v_inner_constant_algebra hϱpos hR hϱR1
      (Real.sqrt_nonneg _) hB0 hN0 hnormB
    obtain ⟨hDw, hIw⟩ := hfar' b p r hr (by dsimp [r]; exact le_rfl) wr U_w hh_wr hU_wr
    have hδc0 : ∀ y : RealConeModel κ ι, ‖y - p‖ < c' * ϱ → ‖y - p‖ < c₀ * r := by
      intro y hδ
      calc
        ‖y - p‖ < c' * ϱ := hδ
        _ ≤ (c₀ / 2) * ϱ := mul_le_mul_of_nonneg_right hc'c0 hϱ0
        _ = c₀ * r := by dsimp [r]; ring
    constructor
    · intro D
      obtain ⟨τ, hτ, hy⟩ := hDw D
      refine ⟨τ, ?_, ?_⟩
      · calc
          |τ| ≤ Cfar * (r⁻¹ ^ 2 * √(scaledNormSq wr.fst (ball (coordIso e p) r) r)) := by
            simpa only [mul_assoc] using hτ
          _ ≤ Cfar * (4 * B0 * (ϱ / R) ^ μ * R⁻¹ ^ 2 * N) := by
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_left hconst2 hCfar
          _ = CA * (ϱ / R) ^ μ * R⁻¹ ^ 2 * N := by dsimp [CA]; ring
      · intro y hyr hδ
        obtain ⟨hh2, -⟩ := m8v_inner_holder_algebra (δ := ‖y - p‖) (ϱ := ϱ)
          (R := R) (Nw := √(scaledNormSq wr.fst (ball (coordIso e p) r) r))
          (N := N) (B := B0) (μ := μ) (norm_nonneg _) hϱpos hR hconst2 hconst1
        calc
          |D.eval U_w y - τ| ≤ Cfar * ((‖y - p‖ / r) ^ μ * r⁻¹ ^ 2 *
              √(scaledNormSq wr.fst (ball (coordIso e p) r) r)) := by
            simpa only [mul_assoc] using hy y hyr (hδc0 y hδ)
          _ ≤ Cfar * ((4 * B0 * 2 ^ μ) * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N) := by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh2 hCfar
          _ = CB * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N := by dsimp [CB, CA]; ring
    · intro i
      obtain ⟨τ, hτ, hy⟩ := hIw i
      refine ⟨τ, ?_, ?_⟩
      · calc
          |τ| ≤ Cfar * (r⁻¹ * √(scaledNormSq wr.fst (ball (coordIso e p) r) r)) := by
            simpa only [mul_assoc] using hτ
          _ ≤ Cfar * (2 * B0 * (ϱ / R) ^ μ * R⁻¹ * N) := by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hconst1 hCfar
          _ = (2 * Cfar * B0) * (ϱ / R) ^ μ * R⁻¹ * N := by ring
      · intro y hyr hδ
        obtain ⟨-, hh1⟩ := m8v_inner_holder_algebra (δ := ‖y - p‖) (ϱ := ϱ)
          (R := R) (Nw := √(scaledNormSq wr.fst (ball (coordIso e p) r) r))
          (N := N) (B := B0) (μ := μ) (norm_nonneg _) hϱpos hR hconst2 hconst1
        calc
          |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
              Cfar * ((‖y - p‖ / r) ^ μ * r⁻¹ *
                √(scaledNormSq wr.fst (ball (coordIso e p) r) r)) := by
            simpa only [mul_assoc] using hy y hyr (hδc0 y hδ)
          _ ≤ Cfar * ((2 * B0 * 2 ^ μ) * (‖y - p‖ / R) ^ μ * R⁻¹ * N) := by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh1 hCfar
          _ = (Cfar * (2 * B0 * 2 ^ μ)) * (‖y - p‖ / R) ^ μ * R⁻¹ * N := by ring
  have hU_D : ∀ (D : D2Op β ι) (y : RealConeModel κ ι), y ∈ regularModel κ ι →
      ‖y - p‖ < c' * R → D.eval U y = D.eval U_w y + D.eval Psh y := by
    intro D y hy hδ
    obtain ⟨-, hUwcd, hPshcd⟩ := hcd y hy hδ
    have hfun : U = fun z => U_w z + Psh z := by funext z; simp [U_w]
    rw [hfun]
    exact m9_D2Op_eval_add hUwcd hPshcd
  have hPsh_D : ∀ (D : D2Op β ι) (τ : ℝ),
      (∀ z ∈ regularModel κ ι, D.eval P z = τ) →
      ∀ y ∈ regularModel κ ι, D.eval Psh y = τ := by
    intro D τ hτ y hy
    have hy_z : y - p₀ ∈ regularModel κ ι := by
      rw [hp₀eq]
      exact (m9_mem_regularModel_sub_pureEucl_iff (κ := κ) (ι := ι) p.eucl y).mpr hy
    dsimp only [Psh]
    rw [hp₀eq, m9_D2Op_eval_sub_pureEucl]
    exact hτ _ hy_z
  have hU_i : ∀ (i : ι) (y : RealConeModel κ ι), y ∈ regularModel κ ι →
      ‖y - p‖ < c' * R →
      fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) =
        fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1) +
          fderiv ℝ Psh y (EuclideanSpace.single (Sum.inr i) 1) := by
    intro i y hy hδ
    obtain ⟨-, hUwcd, hPshcd⟩ := hcd y hy hδ
    have hfun : U = fun z => U_w z + Psh z := by funext z; simp [U_w]
    have hadd := fderiv_add (𝕜 := ℝ) (x := y)
      (hUwcd.differentiableAt (by norm_num)) (hPshcd.differentiableAt (by norm_num))
    have h := congrArg (fun L : RealConeModel κ ι →L[ℝ] ℝ =>
      L (EuclideanSpace.single (Sum.inr i) 1)) hadd
    rw [hfun]
    exact h
  have hP_power : ∀ y : RealConeModel κ ι, ‖y - p‖ < c' * R →
      CD * (‖y - p‖ / R) * R⁻¹ * N ≤
        CD * (‖y - p‖ / R) ^ μ * R⁻¹ * N := by
    intro y hδ
    have hx0 : 0 ≤ ‖y - p‖ / R := div_nonneg (norm_nonneg _) hR.le
    have hx1 : ‖y - p‖ / R ≤ 1 := (div_le_one hR).mpr (by linarith [hδ16 y hδ])
    have hpow := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 hμ0.le hμ1
    rw [Real.rpow_one] at hpow
    gcongr
  have abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    rw [sub_eq_add_neg]
    simpa using abs_add_le a (-b)
  by_cases hϱzero : ϱ = 0
  · have houter_zero : ∀ y ∈ regularModel κ ι, ‖y - p‖ < c' * R →
        (∀ D : D2Op β ι, |D.eval U_w y| ≤
          CE * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N) ∧
        (∀ i : ι, |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1)| ≤
          CE * (‖y - p‖ / R) ^ μ * R⁻¹ * N) := by
      intro y hy hδ
      have hpb : p.cone b = 0 := by
        have hnorm : ‖p.cone b‖ = 0 := by simpa only [ϱ] using hϱzero
        exact norm_eq_zero.mp hnorm
      have hne : y ≠ p := by
        intro heq
        subst y
        exact hy b hpb
      have hδpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hout : c' * ϱ ≤ ‖y - p‖ := by simp [hϱzero]
      exact houter y hy hδpos hout hδ
    refine ⟨?_, ?_⟩
    · intro D
      obtain ⟨τP, hτP, hconstP⟩ := hP_D D
      refine ⟨τP, ?_, ?_⟩
      · apply hτP.trans
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right hCD_le (by positivity : 0 ≤ R⁻¹ ^ 2 * N)
      · intro y hy hδ
        have hrew : D.eval U y - τP = D.eval U_w y := by
          rw [hU_D D y hy hδ, hPsh_D D τP hconstP y hy]
          ring
        rw [hrew]
        apply ((houter_zero y hy hδ).1 D).trans
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCE_le (by positivity)
    · intro i
      obtain ⟨τP, hτP, hPlip⟩ := hP_i i
      refine ⟨τP, ?_, ?_⟩
      · calc
          |τP| ≤ (2 * CH2 * 2 ^ d) * R⁻¹ * N := hτP
          _ ≤ CD * R⁻¹ * N := by
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_right hCD_half (by positivity : 0 ≤ R⁻¹ * N)
          _ ≤ C * R⁻¹ * N := by
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_right hCD_le (by positivity : 0 ≤ R⁻¹ * N)
      · intro y hy hδ
        have hfd := hU_i i y hy hδ
        have hrew : fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) - τP =
            fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1) +
              (fderiv ℝ Psh y (EuclideanSpace.single (Sum.inr i) 1) - τP) := by
          rw [hfd]
          ring
        rw [hrew]
        have ho := (houter_zero y hy hδ).2 i
        have hP : |fderiv ℝ Psh y (EuclideanSpace.single (Sum.inr i) 1) - τP| ≤
            CD * (‖y - p‖ / R) ^ μ * R⁻¹ * N := (hPlip y hy).trans (hP_power y hδ)
        have hCE_CD : CE + CD ≤ C := by dsimp [C]; linarith
        calc
          |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1) +
              (fderiv ℝ Psh y (EuclideanSpace.single (Sum.inr i) 1) - τP)| ≤
              |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1)| +
                |fderiv ℝ Psh y (EuclideanSpace.single (Sum.inr i) 1) - τP| :=
            abs_add_le _ _
          _ ≤ CE * (‖y - p‖ / R) ^ μ * R⁻¹ * N +
              CD * (‖y - p‖ / R) ^ μ * R⁻¹ * N := add_le_add ho hP
          _ = (CE + CD) * (‖y - p‖ / R) ^ μ * R⁻¹ * N := by ring
          _ ≤ C * (‖y - p‖ / R) ^ μ * R⁻¹ * N := by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCE_CD (by positivity)
  -- LARGE_PROOF_CONTINUE
  · have hϱpos : 0 < ϱ := lt_of_le_of_ne hϱ0 (Ne.symm hϱzero)
    have hϱR0 : 0 ≤ ϱ / R := div_nonneg hϱ0 hR.le
    have hϱR4 : ϱ < R / 4 := by nlinarith
    have hϱR1 : ϱ / R ≤ 1 := (div_le_one hR).mpr (by linarith)
    obtain ⟨hDw, hIw⟩ := hinner hϱpos
    have htau_outer : ∀ (A τ δ S : ℝ), 0 ≤ A → 0 ≤ S →
        |τ| ≤ A * (ϱ / R) ^ μ * S * N → c' * ϱ ≤ δ →
        |τ| ≤ (A * (1 / c') ^ μ) * (δ / R) ^ μ * S * N := by
      intro A τ δ S hA hS hτ hout
      have hδ0 : 0 ≤ δ := (mul_nonneg hc'.le hϱ0).trans hout
      have hratio0 : ϱ ≤ δ / c' := (le_div_iff₀ hc').mpr (by simpa [mul_comm] using hout)
      have hratio : ϱ / R ≤ (1 / c') * (δ / R) := by
        calc
          ϱ / R ≤ (δ / c') / R := by gcongr
          _ = (1 / c') * (δ / R) := by ring
      have hpow := Real.rpow_le_rpow (div_nonneg hϱ0 hR.le) hratio hμ0.le
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 / c')
        (div_nonneg hδ0 hR.le)] at hpow
      calc
        |τ| ≤ A * (ϱ / R) ^ μ * S * N := hτ
        _ ≤ A * ((1 / c') ^ μ * (δ / R) ^ μ) * S * N := by gcongr
        _ = (A * (1 / c') ^ μ) * (δ / R) ^ μ * S * N := by ring
    refine ⟨?_, ?_⟩
    · intro D
      obtain ⟨τw, hτw, hyw⟩ := hDw D
      have hτw_weak : |τw| ≤ CA * R⁻¹ ^ 2 * N := by
        calc
          |τw| ≤ CA * (ϱ / R) ^ μ * R⁻¹ ^ 2 * N := hτw
          _ ≤ CA * R⁻¹ ^ 2 * N := by
            have hpow := Real.rpow_le_one hϱR0 hϱR1 hμ0.le
            have hfactor : 0 ≤ CA * R⁻¹ ^ 2 * N := by positivity
            calc
              CA * (ϱ / R) ^ μ * R⁻¹ ^ 2 * N = (CA * R⁻¹ ^ 2 * N) * (ϱ / R) ^ μ := by ring
              _ ≤ (CA * R⁻¹ ^ 2 * N) * 1 := mul_le_mul_of_nonneg_left hpow hfactor
              _ = CA * R⁻¹ ^ 2 * N := by ring
      obtain ⟨τP, hτP, hconstP⟩ := hP_D D
      refine ⟨τw + τP, ?_, ?_⟩
      · calc
          |τw + τP| ≤ |τw| + |τP| := abs_add_le _ _
          _ ≤ CA * R⁻¹ ^ 2 * N + CD * R⁻¹ ^ 2 * N := add_le_add hτw_weak hτP
          _ = (CA + CD) * R⁻¹ ^ 2 * N := by ring
          _ ≤ C * R⁻¹ ^ 2 * N := by
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_right hCA_CD (by positivity : 0 ≤ R⁻¹ ^ 2 * N)
      · intro y hy hδ
        have hrew : D.eval U y - (τw + τP) = D.eval U_w y - τw := by
          rw [hU_D D y hy hδ, hPsh_D D τP hconstP y hy]
          ring
        rw [hrew]
        by_cases hin : ‖y - p‖ < c' * ϱ
        · calc
            |D.eval U_w y - τw| ≤ CB * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N :=
              hyw y hy hin
            _ ≤ C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N := by
              simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCB_le (by positivity)
        · have hout : c' * ϱ ≤ ‖y - p‖ := le_of_not_gt hin
          have hδpos : 0 < ‖y - p‖ := by
            have : 0 < c' * ϱ := mul_pos hc' hϱpos
            linarith
          have ho := (houter y hy hδpos hout hδ).1 D
          have hτw_outer : |τw| ≤ CC * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N := by
            simpa only [CC] using htau_outer CA τw ‖y - p‖ (R⁻¹ ^ 2) hCA0
              (sq_nonneg _) hτw hout
          calc
            |D.eval U_w y - τw| ≤ |D.eval U_w y| + |τw| := abs_sub_le_add _ _
            _ ≤ CE * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N +
                CC * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N := add_le_add ho hτw_outer
            _ = (CE + CC) * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N := by ring
            _ ≤ C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N := by
              simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCE_CC (by positivity)
    · intro i
      obtain ⟨τw, hτw, hyw⟩ := hIw i
      have hτw_weak : |τw| ≤ (2 * Cfar * B0) * R⁻¹ * N := by
        calc
          |τw| ≤ (2 * Cfar * B0) * (ϱ / R) ^ μ * R⁻¹ * N := hτw
          _ ≤ (2 * Cfar * B0) * R⁻¹ * N := by
            have hpow := Real.rpow_le_one hϱR0 hϱR1 hμ0.le
            have hfactor : 0 ≤ (2 * Cfar * B0) * R⁻¹ * N := by positivity
            calc
              (2 * Cfar * B0) * (ϱ / R) ^ μ * R⁻¹ * N =
                  ((2 * Cfar * B0) * R⁻¹ * N) * (ϱ / R) ^ μ := by ring
              _ ≤ ((2 * Cfar * B0) * R⁻¹ * N) * 1 :=
                mul_le_mul_of_nonneg_left hpow hfactor
              _ = (2 * Cfar * B0) * R⁻¹ * N := by ring
      obtain ⟨τP, hτP, hPlip⟩ := hP_i i
      refine ⟨τw + τP, ?_, ?_⟩
      · calc
          |τw + τP| ≤ |τw| + |τP| := abs_add_le _ _
          _ ≤ (2 * Cfar * B0) * R⁻¹ * N + (2 * CH2 * 2 ^ d) * R⁻¹ * N :=
            add_le_add hτw_weak hτP
          _ ≤ CA * R⁻¹ * N + CD * R⁻¹ * N := by
            apply add_le_add
            · simpa only [mul_assoc] using
                mul_le_mul_of_nonneg_right hCA_half (by positivity : 0 ≤ R⁻¹ * N)
            · simpa only [mul_assoc] using
                mul_le_mul_of_nonneg_right hCD_half (by positivity : 0 ≤ R⁻¹ * N)
          _ = (CA + CD) * R⁻¹ * N := by ring
          _ ≤ C * R⁻¹ * N := by
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_right hCA_CD (by positivity : 0 ≤ R⁻¹ * N)
      · intro y hy hδ
        have hfd := hU_i i y hy hδ
        have hrew : fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) - (τw + τP) =
            (fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1) - τw) +
              (fderiv ℝ Psh y (EuclideanSpace.single (Sum.inr i) 1) - τP) := by
          rw [hfd]
          ring
        rw [hrew]
        have hP : |fderiv ℝ Psh y (EuclideanSpace.single (Sum.inr i) 1) - τP| ≤
            CD * (‖y - p‖ / R) ^ μ * R⁻¹ * N := (hPlip y hy).trans (hP_power y hδ)
        by_cases hin : ‖y - p‖ < c' * ϱ
        · have hrem : |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1) - τw| ≤
              CB * (‖y - p‖ / R) ^ μ * R⁻¹ * N := by
            apply (hyw y hy hin).trans
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCB_half (by positivity)
          calc
            |(fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1) - τw) +
                (fderiv ℝ Psh y (EuclideanSpace.single (Sum.inr i) 1) - τP)| ≤
                |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1) - τw| +
                  |fderiv ℝ Psh y (EuclideanSpace.single (Sum.inr i) 1) - τP| :=
              abs_add_le _ _
            _ ≤ CB * (‖y - p‖ / R) ^ μ * R⁻¹ * N +
                CD * (‖y - p‖ / R) ^ μ * R⁻¹ * N := add_le_add hrem hP
            _ = (CB + CD) * (‖y - p‖ / R) ^ μ * R⁻¹ * N := by ring
            _ ≤ C * (‖y - p‖ / R) ^ μ * R⁻¹ * N := by
              simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCB_CD (by positivity)
        · have hout : c' * ϱ ≤ ‖y - p‖ := le_of_not_gt hin
          have hδpos : 0 < ‖y - p‖ := by
            have : 0 < c' * ϱ := mul_pos hc' hϱpos
            linarith
          have ho := (houter y hy hδpos hout hδ).2 i
          have hτw_outer : |τw| ≤ CC * (‖y - p‖ / R) ^ μ * R⁻¹ * N := by
            apply (htau_outer (2 * Cfar * B0) τw ‖y - p‖ R⁻¹ (by positivity)
              (inv_nonneg.mpr hR.le) hτw hout).trans
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCC_half (by positivity)
          have hrem : |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1) - τw| ≤
              (CE + CC) * (‖y - p‖ / R) ^ μ * R⁻¹ * N := by
            calc
              |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1) - τw| ≤
                  |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1)| + |τw| :=
                abs_sub_le_add _ _
              _ ≤ CE * (‖y - p‖ / R) ^ μ * R⁻¹ * N +
                  CC * (‖y - p‖ / R) ^ μ * R⁻¹ * N := add_le_add ho hτw_outer
              _ = (CE + CC) * (‖y - p‖ / R) ^ μ * R⁻¹ * N := by ring
          calc
            |(fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1) - τw) +
                (fderiv ℝ Psh y (EuclideanSpace.single (Sum.inr i) 1) - τP)| ≤
                |fderiv ℝ U_w y (EuclideanSpace.single (Sum.inr i) 1) - τw| +
                  |fderiv ℝ Psh y (EuclideanSpace.single (Sum.inr i) 1) - τP| :=
              abs_add_le _ _
            _ ≤ (CE + CC) * (‖y - p‖ / R) ^ μ * R⁻¹ * N +
                CD * (‖y - p‖ / R) ^ μ * R⁻¹ * N := add_le_add hrem hP
            _ = (CE + CC + CD) * (‖y - p‖ / R) ^ μ * R⁻¹ * N := by ring
            _ ≤ C * (‖y - p‖ / R) ^ μ * R⁻¹ * N := by
              simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCE_CC_CD (by positivity)

/-- Fresh proof of the exact tracked `harmonicHolder_near` statement. -/
theorem m8v_harmonicHolder_near [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) {C₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfar : ∀ (b : κ) (p : RealConeModel κ ι) (R : ℝ), 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HarmonicHolderAt β e μ C₀ c₀ p R) [Nonempty κ] :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R →
      HarmonicHolderAt β e μ C c p R := by
  obtain ⟨Clarge, clarge, hclarge, hlarge⟩ :=
    m8v_harmonicHolder_large (κ := κ) (ι := ι) (d := d) hd β hβ e hμ0 hμ1 hμ hc₀ hfar
  exact m8v_harmonicHolder_near_assemble (κ := κ) (ι := ι) (d := d) hd β hβ e hμ0 hμ1 hμ
    hc₀ hfar hclarge hlarge

/-- Near the singular set, with `P` and `w = h - P` as in `harmonicBound_near`, now with the
exponent `μ`. Put `τ = D P + τ_w`, with `τ_w` from `hfar` for `w` on `ball p (ϱ / 2)`, and `τ_w = 0`
if `ϱ = 0`. For `‖y - p‖ < c' ϱ` use `hfar`; for `‖y - p‖ ≥ c' ϱ` use `harmonic_bound` for `w` on
`ball y ‖y - p‖`. -/
theorem harmonicHolder_near [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) {C₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfar : ∀ (b : κ) (p : RealConeModel κ ι) (R : ℝ), 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HarmonicHolderAt β e μ C₀ c₀ p R) [Nonempty κ] :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R →
      HarmonicHolderAt β e μ C c p R := by
  exact m8v_harmonicHolder_near hd β hβ e hμ0 hμ1 hμ hc₀ hfar

set_option maxHeartbeats 200000

theorem harmonicHolder_all [NeZero d] (hd : 2 ≤ d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (n : ℕ) :
    ∀ {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι],
      Fintype.card κ = n → ∀ (β : κ → ConeAngle), (∀ a, (β a).beta < 1) →
      (∀ a, μ ≤ holderExponentBound (β a).beta) → ∀ (e : RealConeIndex κ ι ≃ Fin d),
      ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R →
        HarmonicHolderAt β e μ C c p R := by
  induction n with
  | zero =>
    intro κ ι _ _ _ _ hn β hβ hμ e
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hn
    obtain ⟨C, c, hc, hC⟩ := harmonic_holder_empty hd β hβ e hμ0 hμ1 hμ
    exact ⟨C, c, hc, fun p R hR h U hh hU => hC p R h U hR hh hU⟩
  | succ n ih =>
    intro κ ι _ _ _ _ hn β hβ hμ e
    have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    have hfar : ∀ b : κ, ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R →
        R ≤ ‖p.cone b‖ / 2 → HarmonicHolderAt β e μ C c p R := by
      intro b
      have hc : Fintype.card {a : κ // a ≠ b} = n := by
        rw [swarm_card_cone_ne, hn, Nat.add_sub_cancel]
      exact harmonicHolder_far hd β hβ e hμ0 hμ1 hμ b fun e' =>
        ih (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2) hc (fun a => β a.1) (fun a => hβ a.1)
          (fun a => hμ a.1) e'
    choose C c hc hC using hfar
    obtain ⟨b₀, -, hb₀⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
    exact harmonicHolder_near hd β hβ e hμ0 hμ1 hμ (C₀ := ∑ b, |C b|) (hc b₀)
      fun b p R hR hRb => HarmonicHolderAt.mono hR
        ((le_abs_self _).trans (Finset.single_le_sum (f := fun b => |C b|)
          (fun b _ => abs_nonneg _) (Finset.mem_univ b))) (hb₀ b (Finset.mem_univ b))
        (hC b p R hR hRb)

theorem harmonic_holder [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ)
      (h : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ), 0 < R →
      (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
      (∀ D : D2Op β ι, ∃ τ : ℝ,
        |τ| ≤ C * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
        ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R → |D.eval U y - τ| ≤
          C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R)) ∧
      ∀ i : ι, ∃ τ : ℝ,
        |τ| ≤ C * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
        ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R →
          |fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
            C * (‖y - p‖ / R) ^ μ * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) := by
  obtain ⟨C, c, hc, hC⟩ := harmonicHolder_all hd hμ0 hμ1 _ rfl β hβ hμ e
  exact ⟨C, c, hc, fun p R h U hR hh hU => hC p R hR h U hh hU⟩

end ConicalKahler.Sobolev
