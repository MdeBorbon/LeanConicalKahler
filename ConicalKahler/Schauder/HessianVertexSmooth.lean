module

public import ConicalKahler.Schauder.HessianVertexCutoff
public import ConicalKahler.Schauder.HessianVertexBochner
public import ConicalKahler.Schauder.EvalContinuous



@[expose] public section
noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M7VertexLocal

open RealConeModel
open SwarmM2 SwarmM6
open ConicalKahler.Sobolev.M7VertexCutoff

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

lemma m7v_differentiableAt_frameDirFun (β : κ → ConeAngle) (k : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    DifferentiableAt ℝ (frameDirFun_m5 β k v) y := by
  cases k with
  | r a => exact differentiableAt_dir β hv (differentiableAt_vfX a hy)
  | θ a => exact differentiableAt_dir β hv (differentiableAt_vfY β a hy)
  | s i => exact differentiableAt_dir β hv (differentiableAt_const (vfS (κ := κ) (ι := ι) i))

lemma m7v_frameD_eventuallyEq_dir (β : κ → ConeAngle) (k : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    frameD β k v =ᶠ[𝓝 y] frameDirFun_m5 β k v := by
  filter_upwards [isOpen_regularModel.mem_nhds hy, hv.eventually (by norm_num)] with z hz hvz
  exact frameD_eq_dir_m5 β k hz (hvz.differentiableAt (by norm_num))

lemma m7v_differentiableAt_frameD (β : κ → ConeAngle) (k : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    DifferentiableAt ℝ (frameD β k v) y :=
  (m7v_differentiableAt_frameDirFun β k hv hy).congr_of_eventuallyEq
    (m7v_frameD_eventuallyEq_dir β k hv hy)

lemma m7v_frameD_nested_eq_dir (β : κ → ConeAngle) (k l : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    frameD β k (frameD β l v) y =
      dir (frameField_m5 β k) (dir (frameField_m5 β l) v) y := by
  have hinner : DifferentiableAt ℝ (frameD β l v) y :=
    m7v_differentiableAt_frameD β l hv hy
  rw [frameD_eq_dirField_m5 β k hy hinner]
  have heq : frameD β l v =ᶠ[𝓝 y] dir (frameField_m5 β l) v := by
    filter_upwards [m7v_frameD_eventuallyEq_dir β l hv hy] with z hz
    simpa [frameDirFun_eq_dir_m5] using hz
  exact dir_congr_eventually heq

lemma m7v_eval_eq_frameD (β : κ → ConeAngle) {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hv : ContDiffAt ℝ 2 v y)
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
  have hvd : DifferentiableAt ℝ v y := hv.differentiableAt (by norm_num)
  have hra : ∀ a, ‖y.cone a‖ ≠ 0 := fun a => (norm_pos_iff.mpr (hy a)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [m7v_frameD_nested_eq_dir β (.s i) (.s j) hv hy]
    simpa [frameField_m5, vfOfVar] using (ss_eval_eq_dir β i j hy hv)
  · intro a i
    rw [m7v_frameD_nested_eq_dir β (.r a) (.s i) hv hy]
    simpa [frameField_m5, vfOfVar] using (rs_eval_eq_dir β a i hy hv)
  · intro a i
    rw [m7v_frameD_nested_eq_dir β (.θ a) (.s i) hv hy]
    simpa [frameField_m5, vfOfVar] using (θs_eval_eq_dir β a i hy hv)
  · intro a b h
    rw [m7v_frameD_nested_eq_dir β (.r a) (.r b) hv hy]
    simpa [frameField_m5, vfOfVar] using (rr_eval_eq_dir β h hy hv)
  · intro a b h
    rw [m7v_frameD_nested_eq_dir β (.θ a) (.θ b) hv hy]
    simpa [frameField_m5, vfOfVar] using (θθ_eval_eq_dir β h hy hv)
  · intro a b h
    rw [m7v_frameD_nested_eq_dir β (.r a) (.θ b) hv hy]
    simpa [frameField_m5, vfOfVar] using (rθ_eval_eq_dir β h hy hv)
  · intro a
    rw [m7v_frameD_nested_eq_dir β (.r a) (.r a) hv hy,
      frameD_eq_dirField_m5 β (.r a) hy hvd,
      m7v_frameD_nested_eq_dir β (.θ a) (.θ a) hv hy]
    simpa [frameField_m5, vfOfVar] using (lap_eval_eq β a hv hy)
  · intro a h
    rw [m7v_frameD_nested_eq_dir β (.r a) (.r a) hv hy]
    simpa [frameField_m5, vfOfVar] using (rrPure_eval_eq_dir β h hy hv)
  · intro a h
    rw [m7v_frameD_nested_eq_dir β (.θ a) (.θ a) hv hy]
    have hL := θθPure_eval_eq_dir β h hy hv
    have hRR := dir_R_dir_R β a hv hy
    simp only [vfOfVar] at hL
    rw [hL, hRR]
    simp only [frameField_m5]
    have hr0 : (‖y.cone a‖ ^ 2)⁻¹ * ((β a).beta * ‖y.cone a‖) ^ 2 =
        (β a).beta ^ 2 := by
      have h := hra a
      field_simp
    calc (‖y.cone a‖ ^ 2)⁻¹ * (((β a).beta * ‖y.cone a‖) ^ 2 *
          dir (vfY β a) (dir (vfY β a) v) y)
        = ((‖y.cone a‖ ^ 2)⁻¹ * ((β a).beta * ‖y.cone a‖) ^ 2) *
          dir (vfY β a) (dir (vfY β a) v) y := by ring
      _ = (β a).beta ^ 2 * dir (vfY β a) (dir (vfY β a) v) y := by rw [hr0]
  · intro a h
    rw [m7v_frameD_nested_eq_dir β (.r a) (.θ a) hv hy,
      frameD_eq_dirField_m5 β (.θ a) hy hvd]
    have hL := rθPure_eval_eq_dir β h hy hv
    have hXR := dir_X_dir_R β a hv hy
    rw [hL]
    simp only [vfOfVar] at *
    rw [hXR]
    simp only [frameField_m5]
    have hr : ‖y.cone a‖ ≠ 0 := hra a
    field_simp [hr]
    ring

lemma m7v_frameD_first_le (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {M1 : ℝ} {y : RealConeModel κ ι} (hU : DifferentiableAt ℝ U y)
    (hy : y ∈ regularModel κ ι) (hU1 : ‖fderiv ℝ U y‖ ≤ M1) (k : ConeVar κ ι) :
    |frameD β k U y| ≤ m4Kβ β * M1 := by
  rw [frameD_eq_dirField_m5 β k hy hU]
  change |fderiv ℝ U y (frameField_m5 β k y)| ≤ m4Kβ β * M1
  have h1 : |fderiv ℝ U y (frameField_m5 β k y)| ≤
      ‖fderiv ℝ U y‖ * ‖frameField_m5 β k y‖ := by
    simpa [Real.norm_eq_abs] using (fderiv ℝ U y).le_opNorm (frameField_m5 β k y)
  have hfield := m4_norm_frameField_le β k hy
  have hM1nn : 0 ≤ M1 := (norm_nonneg _).trans hU1
  have h2 := mul_le_mul hU1 hfield (norm_nonneg _) hM1nn
  calc |fderiv ℝ U y (frameField_m5 β k y)|
      ≤ ‖fderiv ℝ U y‖ * ‖frameField_m5 β k y‖ := h1
    _ ≤ M1 * m4Kβ β := h2
    _ = m4Kβ β * M1 := by ring

lemma m7v_frameD_frameD_mul (β : κ → ConeAngle) {η U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hη : ContDiffAt ℝ 2 η y) (hU : ContDiffAt ℝ 2 U y) (k l : ConeVar κ ι) :
    frameD β k (frameD β l (fun z => η z * U z)) y =
      η y * frameD β k (frameD β l U) y +
      frameD β l U y * frameD β k η y +
      U y * frameD β k (frameD β l η) y +
      frameD β l η y * frameD β k U y := by
  have hηU : ContDiffAt ℝ 2 (fun z => η z * U z) y := hη.mul hU
  rw [m7v_frameD_nested_eq_dir β k l hηU hy]
  have hηy : DifferentiableAt ℝ η y := hη.differentiableAt (by norm_num)
  have hUy : DifferentiableAt ℝ U y := hU.differentiableAt (by norm_num)
  have hev : (fun z => dir (frameField_m5 β l) (fun z => η z * U z) z) =ᶠ[𝓝 y]
      fun z => η z * dir (frameField_m5 β l) U z +
        U z * dir (frameField_m5 β l) η z := by
    filter_upwards [isOpen_regularModel.mem_nhds hy,
      hη.eventually (by norm_num), hU.eventually (by norm_num)] with z hz hηz hUz
    exact SwarmM2.dir_mul (hηz.differentiableAt (by norm_num))
      (hUz.differentiableAt (by norm_num))
  rw [SwarmM2.dir_congr_eventually (V := frameField_m5 β k) hev]
  have hdirlU : DifferentiableAt ℝ (fun z => dir (frameField_m5 β l) U z) y := by
    have h := m7v_differentiableAt_frameDirFun β l hU hy
    have hfun : frameDirFun_m5 β l U = fun z => dir (frameField_m5 β l) U z := by
      funext z; exact frameDirFun_eq_dir_m5 β l U z
    rwa [hfun] at h
  have hdirlη : DifferentiableAt ℝ (fun z => dir (frameField_m5 β l) η z) y := by
    have h := m7v_differentiableAt_frameDirFun β l hη hy
    have hfun : frameDirFun_m5 β l η = fun z => dir (frameField_m5 β l) η z := by
      funext z; exact frameDirFun_eq_dir_m5 β l η z
    rwa [hfun] at h
  rw [SwarmM2.dir_add (V := frameField_m5 β k)
    (f := fun z => η z * dir (frameField_m5 β l) U z)
    (g := fun z => U z * dir (frameField_m5 β l) η z)
    (hηy.mul hdirlU) (hUy.mul hdirlη)]
  rw [SwarmM2.dir_mul (V := frameField_m5 β k) (f := η)
    (g := fun z => dir (frameField_m5 β l) U z) hηy hdirlU]
  rw [SwarmM2.dir_mul (V := frameField_m5 β k) (f := U)
    (g := fun z => dir (frameField_m5 β l) η z) hUy hdirlη]
  have hUU : dir (frameField_m5 β k) (dir (frameField_m5 β l) U) y =
      frameD β k (frameD β l U) y := (m7v_frameD_nested_eq_dir β k l hU hy).symm
  have hηη : dir (frameField_m5 β k) (dir (frameField_m5 β l) η) y =
      frameD β k (frameD β l η) y := (m7v_frameD_nested_eq_dir β k l hη hy).symm
  have hUl : dir (frameField_m5 β l) U y = frameD β l U y :=
    (frameD_eq_dirField_m5 β l hy hUy).symm
  have hηl : dir (frameField_m5 β l) η y = frameD β l η y :=
    (frameD_eq_dirField_m5 β l hy hηy).symm
  have hUk : dir (frameField_m5 β k) U y = frameD β k U y :=
    (frameD_eq_dirField_m5 β k hy hUy).symm
  have hηk : dir (frameField_m5 β k) η y = frameD β k η y :=
    (frameD_eq_dirField_m5 β k hy hηy).symm
  rw [hUU, hηη, hUl, hηl, hUk, hηk]
  ring

lemma m7v_nested_coeff_bound (β : κ → ConeAngle) {E U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hE2 : ContDiffAt ℝ 2 E y) (hU2 : ContDiffAt ℝ 2 U y)
    (k l : ConeVar κ ι) (c : ℝ) (hc : |c| ≤ 1)
    {M0 M1 M2 C0 D1 : ℝ} (hM0nn : 0 ≤ M0) (hM1nn : 0 ≤ M1) (hM2nn : 0 ≤ M2)
    (hC0nn : 0 ≤ C0) (hD1nn : 0 ≤ D1)
    (hE0 : |E y| ≤ 1) (hU0 : |U y| ≤ M0) (hU1 : ‖fderiv ℝ U y‖ ≤ M1)
    (hE1 : ∀ k : ConeVar κ ι, |frameD β k E y| ≤ D1)
    (hHU : |c * frameD β k (frameD β l U) y| ≤ M2)
    (hHE : |frameD β k (frameD β l E) y| ≤ C0) :
    |c * frameD β k (frameD β l (fun z => E z * U z)) y| ≤
      M2 + C0 * M0 + 2 * D1 * (m4Kβ β * M1) := by
  have hmul := m7v_frameD_frameD_mul β hy hE2 hU2 k l
  have hEq : c * frameD β k (frameD β l (fun z => E z * U z)) y =
      E y * (c * frameD β k (frameD β l U) y) +
      (c * frameD β l U y) * frameD β k E y +
      (c * U y) * frameD β k (frameD β l E) y +
      (c * frameD β l E y) * frameD β k U y := by
    rw [hmul]
    ring
  rw [hEq]
  have hUd : DifferentiableAt ℝ U y := hU2.differentiableAt (by norm_num)
  have hU1b := m7v_frameD_first_le β hUd hy hU1 l
  have hUk := m7v_frameD_first_le β hUd hy hU1 k
  have h1 : |E y * (c * frameD β k (frameD β l U) y)| ≤ M2 := by
    rw [abs_mul]
    have := mul_le_mul hE0 hHU (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simpa using this
  have h2 : |(c * frameD β l U y) * frameD β k E y| ≤ D1 * (m4Kβ β * M1) := by
    rw [abs_mul, abs_mul]
    have hcU : |c| * |frameD β l U y| ≤ m4Kβ β * M1 := by
      have := mul_le_mul hc hU1b (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      simpa using this
    have hE1k := hE1 k
    rw [mul_comm D1 (m4Kβ β * M1)]
    exact mul_le_mul hcU hE1k (abs_nonneg _) (mul_nonneg (m4Kβ_pos β).le hM1nn)
  have h3 : |(c * U y) * frameD β k (frameD β l E) y| ≤ C0 * M0 := by
    rw [abs_mul, abs_mul]
    have hcU : |c| * |U y| ≤ M0 := by
      have := mul_le_mul hc hU0 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      simpa using this
    rw [mul_comm C0 M0]
    exact mul_le_mul hcU hHE (abs_nonneg _) hM0nn
  have h4 : |(c * frameD β l E y) * frameD β k U y| ≤ D1 * (m4Kβ β * M1) := by
    rw [abs_mul, abs_mul]
    have hcE : |c| * |frameD β l E y| ≤ D1 := by
      have := mul_le_mul hc (hE1 l) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      simpa using this
    exact mul_le_mul hcE hUk (abs_nonneg _) hD1nn
  have hfin := m4_four_abs_le h1 h2 h3 h4 hM2nn
    (mul_nonneg hD1nn (mul_nonneg (m4Kβ_pos β).le hM1nn))
    (mul_nonneg hC0nn hM0nn)
  simpa [mul_assoc] using hfin

end ConicalKahler.Sobolev.M7VertexLocal


@[expose] public section
noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M7VertexProduct

open RealConeModel
open ConicalKahler.Sobolev.M7VertexCutoff
open ConicalKahler.Sobolev.M7VertexLocal
open ConicalKahler.Sobolev.M7VertexBochner

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma m7v_cutoff_fderiv_norm_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B1 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1) (hB1nn : 0 ≤ B1) (hR : 0 < R)
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    (p : RealConeModel κ ι) (y : RealConeModel κ ι) :
    ‖fderiv ℝ (m4Cutoff ψ p R) y‖ ≤ B1 * R⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hB1nn (inv_nonneg.mpr hR.le))
  intro v
  rw [m4Cutoff_fderiv (hψ.differentiable (by simp)) p R y v, Real.norm_eq_abs]
  by_cases hd : deriv ψ (‖y - p‖ ^ 2 / R ^ 2) = 0
  · simp [hd] <;> positivity
  · have hu : ‖y - p‖ ^ 2 / R ^ 2 ∈ tsupport ψ := by
      by_contra hu
      exact hd (deriv_of_notMem_tsupport hu)
    have hu' := hsupp hu
    have hdist : ‖y - p‖ ≤ R / 2 := by
      have hR2 : 0 < R ^ 2 := by positivity
      have hu2 : ‖y - p‖ ^ 2 / R ^ 2 < 1 / 4 := hu'.2
      rw [div_lt_iff₀ hR2] at hu2
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ R / 2)).mp
      nlinarith
    have hcoef : |2 * deriv ψ (‖y - p‖ ^ 2 / R ^ 2) / R ^ 2| ≤
        2 * B1 / R ^ 2 := by
      simpa only [m4Alpha] using m4Alpha_abs_le (ψ := ψ) hB1 hR p y
    rw [abs_mul]
    calc
      |2 * deriv ψ (‖y - p‖ ^ 2 / R ^ 2) / R ^ 2| * |⟪y - p, v⟫_ℝ| ≤
          (2 * B1 / R ^ 2) * (‖y - p‖ * ‖v‖) := by
        exact mul_le_mul hcoef (abs_real_inner_le_norm _ _) (abs_nonneg _)
          (by positivity)
      _ ≤ (2 * B1 / R ^ 2) * ((R / 2) * ‖v‖) := by
        gcongr
      _ = B1 * R⁻¹ * ‖v‖ := by
        field_simp [hR.ne']

lemma m7v_cutoff_nested_le (β : κ → ConeAngle) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {B1 B2 R : ℝ}
    (hB1 : ∀ u, |deriv ψ u| ≤ B1) (hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2)
    (hB1nn : 0 ≤ B1) (hB2nn : 0 ≤ B2) (hR : 0 < R)
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    (p : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (k l : ConeVar κ ι) :
    |frameD β k (frameD β l (m4Cutoff ψ p R)) y| ≤
      (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
  have hC0nn : 0 ≤ (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
    exact div_nonneg (mul_nonneg (by linarith) (m4Kβ_pos β).le) (by positivity)
  cases l with
  | r b =>
      exact m4Cutoff_frameD_nested_r_le β hψ hB1 hB2 hB1nn hB2nn hR hsupp p hp hy b k
  | s i =>
      exact m4Cutoff_frameD_nested_s_le β hψ hB1 hB2 hB1nn hB2nn hR hsupp p hp hy i k
  | θ a =>
      rw [m4Cutoff_frameD_nested_theta_eq_zero β hψ p R hp hy a k, abs_zero]
      exact hC0nn

lemma m7v_cutoff_paperLaplacian_le (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B1 B2 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1)
    (hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2)
    (hB1nn : 0 ≤ B1) (hB2nn : 0 ≤ B2) (hR : 0 < R)
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    (p : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |paperLaplacian β (fun c => (m4Cutoff ψ p R) c.toModel) (polarOf y)| ≤
      (Fintype.card (κ ⊕ ι) : ℝ) * (2 * ((2 * B1 + B2) * m4Kβ β / R ^ 2)) := by
  rw [m7_paperLaplacian_eq_sum_factorLap]
  calc
    |∑ f : κ ⊕ ι, m7_factorLapVal β f (m4Cutoff ψ p R) y| ≤
        ∑ f : κ ⊕ ι, |m7_factorLapVal β f (m4Cutoff ψ p R) y| := by
      simpa using Finset.abs_sum_le_sum_abs
        (fun f : κ ⊕ ι => m7_factorLapVal β f (m4Cutoff ψ p R) y) Finset.univ
    _ ≤ ∑ _f : κ ⊕ ι, 2 * ((2 * B1 + B2) * m4Kβ β / R ^ 2) := by
      apply Finset.sum_le_sum
      intro f _
      apply abs_m7_factorLapVal_le β f hy
      intro D
      exact m4Cutoff_eval_le β hβ hψ hB1 hB2 hB1nn hB2nn hR hsupp p hp hy D
    _ = (Fintype.card (κ ⊕ ι) : ℝ) *
        (2 * ((2 * B1 + B2) * m4Kβ β / R ^ 2)) := by
      simp [mul_comm]

lemma m7v_nested_product_bound (β : κ → ConeAngle) {η U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hη : ContDiffAt ℝ 2 η y) (hU : ContDiffAt ℝ 2 U y)
    {M0 M1 M2 Ccut : ℝ} (hM0nn : 0 ≤ M0) (hM1nn : 0 ≤ M1) (hM2nn : 0 ≤ M2)
    (hCcutnn : 0 ≤ Ccut) (hη0 : |η y| ≤ 1) (hU0 : |U y| ≤ M0)
    (hU1 : ‖fderiv ℝ U y‖ ≤ M1)
    (hη1 : ∀ k : ConeVar κ ι, |frameD β k η y| ≤ Ccut)
    (hη2bound : ∀ k l : ConeVar κ ι, |frameD β k (frameD β l η) y| ≤ Ccut)
    (k l : ConeVar κ ι) (c : ℝ) (hc : |c| ≤ 1)
    (hUbound : |c * frameD β k (frameD β l U) y| ≤ M2) :
    |c * frameD β k (frameD β l (fun z => η z * U z)) y| ≤
      M2 + Ccut * M0 + 4 * (Ccut * (m4Kβ β * M1)) := by
  have h := m7v_nested_coeff_bound β hy hη hU k l c hc
    hM0nn hM1nn hM2nn hCcutnn hCcutnn hη0 hU0 hU1 hη1 hUbound (hη2bound k l)
  have hQ : 0 ≤ m4Kβ β * M1 := mul_nonneg (m4Kβ_pos β).le hM1nn
  nlinarith [mul_nonneg hCcutnn hQ]

lemma m7v_abs_four_le {A B C D WA WB WC WD : ℝ}
    (hA : |A| ≤ WA) (hB : |B| ≤ WB) (hC : |C| ≤ WC) (hD : |D| ≤ WD) :
    |A + B + C + D| ≤ WA + WB + WC + WD := by
  have hABC := abs_add_le (A + B + C) D
  have hAB := abs_add_le (A + B) C
  have hA' := abs_add_le A B
  linarith

lemma m7v_lap_eval_mul (β : κ → ConeAngle) {η U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hη : ContDiffAt ℝ 2 η y) (hU : ContDiffAt ℝ 2 U y) (a : κ) :
    (D2Op.lap a : D2Op β ι).eval (fun z => η z * U z) y =
      η y * (D2Op.lap a : D2Op β ι).eval U y +
      U y * (D2Op.lap a : D2Op β ι).eval η y +
      2 * frameD β (.r a) η y * frameD β (.r a) U y +
      2 * frameD β (.θ a) η y * frameD β (.θ a) U y := by
  have hηd : DifferentiableAt ℝ η y := hη.differentiableAt (by norm_num)
  have hUd : DifferentiableAt ℝ U y := hU.differentiableAt (by norm_num)
  have hVform := m7v_eval_eq_frameD β (hη.mul hU) hy
  have hUform := m7v_eval_eq_frameD β hU hy
  have hηform := m7v_eval_eq_frameD β hη hy
  rw [hVform.2.2.2.2.2.2.1 a, hUform.2.2.2.2.2.2.1 a,
    hηform.2.2.2.2.2.2.1 a]
  rw [m7v_frameD_frameD_mul β hy hη hU (.r a) (.r a),
    m7v_frameD_frameD_mul β hy hη hU (.θ a) (.θ a),
    m4_frameD_mul β hy hηd hUd (.r a)]
  ring

lemma m7v_rθPure_eval_mul (β : κ → ConeAngle) {η U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hη : ContDiffAt ℝ 2 η y) (hU : ContDiffAt ℝ 2 U y)
    (a : κ) (ha : (β a).beta < 1 / 2) :
    (D2Op.rθPure a ha : D2Op β ι).eval (fun z => η z * U z) y =
      η y * (D2Op.rθPure a ha : D2Op β ι).eval U y +
      U y * (D2Op.rθPure a ha : D2Op β ι).eval η y +
      (β a).beta * (frameD β (.θ a) U y * frameD β (.r a) η y) +
      (β a).beta * (frameD β (.θ a) η y * frameD β (.r a) U y) := by
  have hηd : DifferentiableAt ℝ η y := hη.differentiableAt (by norm_num)
  have hUd : DifferentiableAt ℝ U y := hU.differentiableAt (by norm_num)
  have hVform := m7v_eval_eq_frameD β (hη.mul hU) hy
  have hUform := m7v_eval_eq_frameD β hU hy
  have hηform := m7v_eval_eq_frameD β hη hy
  rw [hVform.2.2.2.2.2.2.2.2.2 a ha, hUform.2.2.2.2.2.2.2.2.2 a ha,
    hηform.2.2.2.2.2.2.2.2.2 a ha]
  rw [m7v_frameD_frameD_mul β hy hη hU (.r a) (.θ a),
    m4_frameD_mul β hy hηd hUd (.θ a)]
  ring

lemma m7v_mul_bochner_pointwise (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) {η U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hη : ContDiffAt ℝ 2 η y) (hU : ContDiffAt ℝ 2 U y)
    {M0 M1 M2 Ccut K1 : ℝ} (hM0nn : 0 ≤ M0) (hM1nn : 0 ≤ M1) (hM2nn : 0 ≤ M2)
    (hCcutnn : 0 ≤ Ccut) (hη0 : |η y| ≤ 1) (hU0 : |U y| ≤ M0)
    (hU1 : ‖fderiv ℝ U y‖ ≤ M1) (hUd : ∀ D : D2Op β ι, |D.eval U y| ≤ M2)
    (hη1 : ∀ k : ConeVar κ ι, |frameD β k η y| ≤ Ccut)
    (hη2bound : ∀ k l : ConeVar κ ι, |frameD β k (frameD β l η) y| ≤ Ccut)
    (hηD : ∀ D : D2Op β ι, |D.eval η y| ≤ Ccut)
    (hηfd : ‖fderiv ℝ η y‖ ≤ K1) :
    |(fun z => η z * U z) y| ≤ M0 ∧
      ‖fderiv ℝ (fun z => η z * U z) y‖ ≤ M1 + M0 * K1 ∧
      ∀ D : D2Op β ι, |D.eval (fun z => η z * U z) y| ≤
        M2 + Ccut * M0 + 4 * (Ccut * (m4Kβ β * M1)) := by
  have hηd : DifferentiableAt ℝ η y := hη.differentiableAt (by norm_num)
  have hUdiff : DifferentiableAt ℝ U y := hU.differentiableAt (by norm_num)
  have hQnn : 0 ≤ m4Kβ β * M1 := mul_nonneg (m4Kβ_pos β).le hM1nn
  have hCQnn : 0 ≤ Ccut * (m4Kβ β * M1) := mul_nonneg hCcutnn hQnn
  refine ⟨?_, ?_, ?_⟩
  · change |η y * U y| ≤ M0
    rw [abs_mul]
    calc
      |η y| * |U y| ≤ 1 * M0 := mul_le_mul hη0 hU0 (abs_nonneg _) zero_le_one
      _ = M0 := one_mul _
  · rw [fderiv_fun_mul hηd hUdiff]
    calc
      ‖η y • fderiv ℝ U y + U y • fderiv ℝ η y‖ ≤
          ‖η y • fderiv ℝ U y‖ + ‖U y • fderiv ℝ η y‖ := norm_add_le _ _
      _ = |η y| * ‖fderiv ℝ U y‖ + |U y| * ‖fderiv ℝ η y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * M1 + M0 * K1 := by
        exact add_le_add
          (mul_le_mul hη0 hU1 (norm_nonneg _) zero_le_one)
          (mul_le_mul hU0 hηfd (norm_nonneg _) hM0nn)
      _ = M1 + M0 * K1 := by ring
  · have hVform := m7v_eval_eq_frameD β (hη.mul hU) hy
    have hUform := m7v_eval_eq_frameD β hU hy
    intro D
    cases D with
    | ss i j =>
        rw [hVform.1 i j]
        have hUbound := hUd (D2Op.ss i j)
        rw [hUform.1 i j] at hUbound
        simpa only [one_mul] using
          (m7v_nested_product_bound β hy hη hU hM0nn hM1nn hM2nn hCcutnn
            hη0 hU0 hU1 hη1 hη2bound (.s i) (.s j) 1 (by norm_num)
            (by simpa only [one_mul] using hUbound))
    | rs a i =>
        rw [hVform.2.1 a i]
        have hUbound := hUd (D2Op.rs a i)
        rw [hUform.2.1 a i] at hUbound
        simpa only [one_mul] using
          (m7v_nested_product_bound β hy hη hU hM0nn hM1nn hM2nn hCcutnn
            hη0 hU0 hU1 hη1 hη2bound (.r a) (.s i) 1 (by norm_num)
            (by simpa only [one_mul] using hUbound))
    | θs a i =>
        rw [hVform.2.2.1 a i]
        have hUbound := hUd (D2Op.θs a i)
        rw [hUform.2.2.1 a i] at hUbound
        have hc : |(β a).beta| ≤ 1 := by
          rw [abs_of_pos (β a).pos]
          exact (hβ a).le
        exact m7v_nested_product_bound β hy hη hU hM0nn hM1nn hM2nn hCcutnn
          hη0 hU0 hU1 hη1 hη2bound (.θ a) (.s i) (β a).beta hc hUbound
    | rr a b hab =>
        rw [hVform.2.2.2.1 a b hab]
        have hUbound := hUd (D2Op.rr a b hab)
        rw [hUform.2.2.2.1 a b hab] at hUbound
        simpa only [one_mul] using
          (m7v_nested_product_bound β hy hη hU hM0nn hM1nn hM2nn hCcutnn
            hη0 hU0 hU1 hη1 hη2bound (.r a) (.r b) 1 (by norm_num)
            (by simpa only [one_mul] using hUbound))
    | θθ a b hab =>
        rw [hVform.2.2.2.2.1 a b hab]
        have hUbound := hUd (D2Op.θθ a b hab)
        rw [hUform.2.2.2.2.1 a b hab] at hUbound
        have hc : |(β a).beta * (β b).beta| ≤ 1 := by
          rw [abs_of_pos (mul_pos (β a).pos (β b).pos)]
          exact mul_le_one₀ (hβ a).le (β b).pos.le (hβ b).le
        exact m7v_nested_product_bound β hy hη hU hM0nn hM1nn hM2nn hCcutnn
          hη0 hU0 hU1 hη1 hη2bound (.θ a) (.θ b) ((β a).beta * (β b).beta) hc hUbound
    | rθ a b hab =>
        rw [hVform.2.2.2.2.2.1 a b hab]
        have hUbound := hUd (D2Op.rθ a b hab)
        rw [hUform.2.2.2.2.2.1 a b hab] at hUbound
        have hc : |(β b).beta| ≤ 1 := by
          rw [abs_of_pos (β b).pos]
          exact (hβ b).le
        exact m7v_nested_product_bound β hy hη hU hM0nn hM1nn hM2nn hCcutnn
          hη0 hU0 hU1 hη1 hη2bound (.r a) (.θ b) (β b).beta hc hUbound
    | lap a =>
        rw [m7v_lap_eval_mul β hy hη hU a]
        have hA := hUd (D2Op.lap a)
        have hB := hηD (D2Op.lap a)
        have hUr := m7v_frameD_first_le β hUdiff hy hU1 (.r a)
        have hUθ := m7v_frameD_first_le β hUdiff hy hU1 (.θ a)
        have h1 : |η y * (D2Op.lap a : D2Op β ι).eval U y| ≤ M2 := by
          rw [abs_mul]
          calc
            |η y| * |(D2Op.lap a : D2Op β ι).eval U y| ≤ 1 * M2 :=
              mul_le_mul hη0 hA (abs_nonneg _) zero_le_one
            _ = M2 := one_mul _
        have h2 : |U y * (D2Op.lap a : D2Op β ι).eval η y| ≤ M0 * Ccut := by
          rw [abs_mul]
          exact mul_le_mul hU0 hB (abs_nonneg _) hM0nn
        have h3 : |2 * frameD β (.r a) η y * frameD β (.r a) U y| ≤
            2 * (Ccut * (m4Kβ β * M1)) := by
          calc
            |2 * frameD β (.r a) η y * frameD β (.r a) U y| =
                2 * |frameD β (.r a) η y| * |frameD β (.r a) U y| := by
              simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            _ ≤ (2 * Ccut) * (m4Kβ β * M1) := by
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left (hη1 (.r a)) (by norm_num)) hUr
                (abs_nonneg _) (by positivity)
            _ = 2 * (Ccut * (m4Kβ β * M1)) := by ring
        have h4 : |2 * frameD β (.θ a) η y * frameD β (.θ a) U y| ≤
            2 * (Ccut * (m4Kβ β * M1)) := by
          calc
            |2 * frameD β (.θ a) η y * frameD β (.θ a) U y| =
                2 * |frameD β (.θ a) η y| * |frameD β (.θ a) U y| := by
              simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            _ ≤ (2 * Ccut) * (m4Kβ β * M1) := by
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left (hη1 (.θ a)) (by norm_num)) hUθ
                (abs_nonneg _) (by positivity)
            _ = 2 * (Ccut * (m4Kβ β * M1)) := by ring
        refine (m7v_abs_four_le h1 h2 h3 h4).trans (le_of_eq ?_)
        ring
    | rrPure a ha =>
        rw [hVform.2.2.2.2.2.2.2.1 a ha]
        have hUbound := hUd (D2Op.rrPure a ha)
        rw [hUform.2.2.2.2.2.2.2.1 a ha] at hUbound
        simpa only [one_mul] using
          (m7v_nested_product_bound β hy hη hU hM0nn hM1nn hM2nn hCcutnn
            hη0 hU0 hU1 hη1 hη2bound (.r a) (.r a) 1 (by norm_num)
            (by simpa only [one_mul] using hUbound))
    | θθPure a ha =>
        rw [hVform.2.2.2.2.2.2.2.2.1 a ha]
        have hUbound := hUd (D2Op.θθPure a ha)
        rw [hUform.2.2.2.2.2.2.2.2.1 a ha] at hUbound
        have hc : |(β a).beta ^ 2| ≤ 1 := by
          rw [abs_of_pos (sq_pos_of_pos (β a).pos)]
          exact pow_le_one₀ (β a).pos.le (hβ a).le
        exact m7v_nested_product_bound β hy hη hU hM0nn hM1nn hM2nn hCcutnn
          hη0 hU0 hU1 hη1 hη2bound (.θ a) (.θ a) ((β a).beta ^ 2) hc hUbound
    | rθPure a ha =>
        rw [m7v_rθPure_eval_mul β hy hη hU a ha]
        have hA := hUd (D2Op.rθPure a ha)
        have hB := hηD (D2Op.rθPure a ha)
        have hUr := m7v_frameD_first_le β hUdiff hy hU1 (.r a)
        have hUθ := m7v_frameD_first_le β hUdiff hy hU1 (.θ a)
        have hβa : |(β a).beta| ≤ 1 := by
          rw [abs_of_pos (β a).pos]
          exact (hβ a).le
        have h1 : |η y * (D2Op.rθPure a ha : D2Op β ι).eval U y| ≤ M2 := by
          rw [abs_mul]
          calc
            |η y| * |(D2Op.rθPure a ha : D2Op β ι).eval U y| ≤ 1 * M2 :=
              mul_le_mul hη0 hA (abs_nonneg _) zero_le_one
            _ = M2 := one_mul _
        have h2 : |U y * (D2Op.rθPure a ha : D2Op β ι).eval η y| ≤ M0 * Ccut := by
          rw [abs_mul]
          exact mul_le_mul hU0 hB (abs_nonneg _) hM0nn
        have h3 : |(β a).beta *
            (frameD β (.θ a) U y * frameD β (.r a) η y)| ≤
            Ccut * (m4Kβ β * M1) := by
          calc
            |(β a).beta * (frameD β (.θ a) U y * frameD β (.r a) η y)| =
                |(β a).beta| * (|frameD β (.θ a) U y| * |frameD β (.r a) η y|) := by
              simp only [abs_mul]
            _ ≤ 1 * ((m4Kβ β * M1) * Ccut) := by
              apply mul_le_mul hβa _ (by positivity) zero_le_one
              exact mul_le_mul hUθ (hη1 (.r a)) (abs_nonneg _) hQnn
            _ = Ccut * (m4Kβ β * M1) := by ring
        have h4 : |(β a).beta *
            (frameD β (.θ a) η y * frameD β (.r a) U y)| ≤
            Ccut * (m4Kβ β * M1) := by
          calc
            |(β a).beta * (frameD β (.θ a) η y * frameD β (.r a) U y)| =
                |(β a).beta| * (|frameD β (.θ a) η y| * |frameD β (.r a) U y|) := by
              simp only [abs_mul]
            _ ≤ 1 * (Ccut * (m4Kβ β * M1)) := by
              apply mul_le_mul hβa _ (by positivity) zero_le_one
              exact mul_le_mul (hη1 (.θ a)) hUr (abs_nonneg _) hCcutnn
            _ = Ccut * (m4Kβ β * M1) := by ring
        refine (m7v_abs_four_le h1 h2 h3 h4).trans ?_
        nlinarith

end ConicalKahler.Sobolev.M7VertexProduct


@[expose] public section
noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M7VertexBounds

open RealConeModel
open ConicalKahler.Sobolev.M7VertexCutoff
open ConicalKahler.Sobolev.M7VertexLocal
open ConicalKahler.Sobolev.M7VertexProduct
open ConicalKahler.Sobolev.M7VertexBochner

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma m7v_scaledNormSq_restrict_le [NeZero d] {Ω : Set 𝔼}
    {v : L2Pair volume Ω} {y : RealConeModel κ ι} {r : ℝ}
    (e : RealConeIndex κ ι ≃ Fin d) (hr : 0 < r) (hsub : ball (coordIso e y) r ⊆ Ω) :
    scaledNormSq (L2Pair.restrict hsub v).fst (ball (coordIso e y) r) r ≤
      (r ^ d)⁻¹ * ‖v.fst‖ ^ 2 := by
  have hS_eq : scaledNormSq (L2Pair.restrict hsub v).fst (ball (coordIso e y) r) r =
      (r ^ d)⁻¹ * ∫ x in ball (coordIso e y) r, (v.fst x) ^ 2 := by
    rw [scaledNormSq]
    congr 1
    refine integral_congr_ae ?_
    have hfst : ((L2Pair.restrict hsub v).fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e y) r)]
        (v.fst : 𝔼 → ℝ) := by
      have h := restrictLp_ae hsub v.fst
      simpa only [L2Pair.restrict_fst] using h
    filter_upwards [hfst] with x hx
    rw [hx]
  rw [hS_eq, norm_sq_fst_eq v]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (Lp.memLp v.fst).integrable_sq
      (Eventually.of_forall fun x => sq_nonneg (v.fst x)) hsub.eventuallyLE)
    (inv_nonneg.mpr (pow_nonneg hr.le _))

lemma m7v_near_harmonic_bounds [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {p : RealConeModel κ ι} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {f : RealConeModel κ ι → ℝ}
    (hfzero : ∀ y, (∃ a, ‖y.cone a‖ < ε) → f y = 0)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)} {U : RealConeModel κ ι → ℝ}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) R)]
      (fun x => f ((coordIso e).symm x)))
    (hv : (coneCoeff β e).IsWeakSolution F v) (hU : IsRep e v U)
    {η : RealConeModel κ ι → ℝ} (hηsupp : tsupport η ⊆ closedBall p (R / 2)) :
    ∃ M0 M1 M2 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ 0 ≤ M2 ∧
      ∀ y ∈ {y | ∃ a, ‖y.cone a‖ < ε / 2}, y ∈ tsupport η → y ∈ regularModel κ ι →
        |U y| ≤ M0 ∧ ‖fderiv ℝ U y‖ ≤ M1 ∧ ∀ D : D2Op β ι, |D.eval U y| ≤ M2 := by
  classical
  obtain ⟨C, hC⟩ := harmonic_bound hd β hβ e
  let r : ℝ := min (ε / 2) (R / 2)
  let Ch : ℝ := max C 0
  let Nrm : ℝ := Real.sqrt ((r ^ d)⁻¹ * ‖v.fst‖ ^ 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hCh : 0 ≤ Ch := le_max_right _ _
  have hCle : C ≤ Ch := le_max_left _ _
  have hNrm : 0 ≤ Nrm := Real.sqrt_nonneg _
  refine ⟨Ch * Nrm, Ch * r⁻¹ * Nrm, Ch * r⁻¹ ^ 2 * Nrm,
    by positivity, by positivity, by positivity, ?_⟩
  intro y hyN hyη hyreg
  rcases hyN with ⟨a, ha⟩
  have hrε : r ≤ ε / 2 := min_le_left _ _
  have hrR : r ≤ R / 2 := min_le_right _ _
  have hyR : ‖y - p‖ ≤ R / 2 := by
    have h := hηsupp hyη
    simpa only [mem_closedBall, dist_eq_norm] using h
  have hsubmodel : ball y r ⊆ ball p R := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hzy : ‖z - y‖ < r := by simpa only [dist_eq_norm] using hz
    calc
      ‖z - p‖ = ‖(z - y) + (y - p)‖ := by congr 1; abel
      _ ≤ ‖z - y‖ + ‖y - p‖ := norm_add_le _ _
      _ < R := by linarith
  have hsubE : ball (coordIso e y) r ⊆ ball (coordIso e p) R := by
    rw [← (coordIso e).image_ball, ← (coordIso e).image_ball]
    exact image_mono hsubmodel
  have hfzero_ball : ∀ z ∈ ball y r, f z = 0 := by
    intro z hz
    apply hfzero
    refine ⟨a, ?_⟩
    have hzy : ‖z - y‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz
    have hdecomp : z.cone a = (z - y).cone a + y.cone a := by
      rw [cone_sub]
      abel
    rw [hdecomp]
    calc
      ‖(z - y).cone a + y.cone a‖ ≤ ‖(z - y).cone a‖ + ‖y.cone a‖ := norm_add_le _ _
      _ ≤ ‖z - y‖ + ‖y.cone a‖ := add_le_add (norm_cone_le (z - y) a) le_rfl
      _ < ε := by linarith
  have hFr : restrictLp hsubE F = 0 := by
    apply Lp.ext
    filter_upwards [restrictLp_ae hsubE F,
      ae_restrict_of_ae_restrict_of_subset hsubE hF,
      ae_restrict_mem measurableSet_ball,
      Lp.coeFn_zero ℝ 2 (volume.restrict (ball (coordIso e y) r))] with x hx hFx hxmem hx0
    have hxmodel : (coordIso e).symm x ∈ ball y r := by
      rw [mem_ball] at hxmem ⊢
      have hmap := (coordIso e).dist_map ((coordIso e).symm x) y
      rw [LinearIsometryEquiv.apply_symm_apply] at hmap
      rw [← hmap]
      exact hxmem
    rw [hx, hFx, hfzero_ball _ hxmodel, hx0]
    rfl
  let hpair : L2Pair volume (ball (coordIso e y) r) := L2Pair.restrict hsubE v
  have hweak0 : (coneCoeff β e).IsWeakSolution 0 hpair := by
    have hrestrict := hv.restrict hsubE
    rw [hFr] at hrestrict
    exact hrestrict
  have hRep : IsRep e hpair U := swarm_IsRep_restrict hsubE hU
  have hb := hC y r hpair U hyreg hr hweak0 hRep
  have hSle : scaledNormSq hpair.fst (ball (coordIso e y) r) r ≤
      (r ^ d)⁻¹ * ‖v.fst‖ ^ 2 := by
    exact m7v_scaledNormSq_restrict_le e hr hsubE
  have hsqrt : Real.sqrt (scaledNormSq hpair.fst (ball (coordIso e y) r) r) ≤ Nrm := by
    exact Real.sqrt_le_sqrt hSle
  refine ⟨?_, ?_, ?_⟩
  · calc
      |U y| ≤ C * Real.sqrt (scaledNormSq hpair.fst (ball (coordIso e y) r) r) := hb.1
      _ ≤ Ch * Nrm := by
        exact mul_le_mul hCle hsqrt (Real.sqrt_nonneg _) hCh
  · calc
      ‖fderiv ℝ U y‖ ≤ C * r⁻¹ *
          Real.sqrt (scaledNormSq hpair.fst (ball (coordIso e y) r) r) := hb.2.1
      _ ≤ Ch * r⁻¹ * Nrm := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCle (inv_nonneg.mpr hr.le)) hsqrt
          (Real.sqrt_nonneg _) (mul_nonneg hCh (inv_nonneg.mpr hr.le))
  · intro D
    calc
      |D.eval U y| ≤ C * r⁻¹ ^ 2 *
          Real.sqrt (scaledNormSq hpair.fst (ball (coordIso e y) r) r) := hb.2.2 D
      _ ≤ Ch * r⁻¹ ^ 2 * Nrm := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCle (by positivity)) hsqrt
          (Real.sqrt_nonneg _) (mul_nonneg hCh (by positivity))

lemma m7v_far_compact_bounds [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) {U : RealConeModel κ ι → ℝ}
    (hU2 : ContDiffOn ℝ 2 U (coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι))
    {η : RealConeModel κ ι → ℝ} (hηc : HasCompactSupport η)
    (hηsupp : tsupport η ⊆ closedBall p (R / 2)) :
    ∃ M0 M1 M2 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ 0 ≤ M2 ∧
      ∀ y ∈ tsupport η, y ∉ {y | ∃ a, ‖y.cone a‖ < ε / 2} →
        |U y| ≤ M0 ∧ ‖fderiv ℝ U y‖ ≤ M1 ∧ ∀ D : D2Op β ι, |D.eval U y| ≤ M2 := by
  classical
  letI : Fintype (D2Op β ι) := Fintype.ofFinite (D2Op β ι)
  let N : Set (RealConeModel κ ι) := {y | ∃ a, ‖y.cone a‖ < ε / 2}
  let K : Set (RealConeModel κ ι) := tsupport η \ N
  have hNopen : IsOpen N := by
    rw [show N = ⋃ a, {y | ‖y.cone a‖ < ε / 2} by ext y; simp [N]]
    exact isOpen_iUnion fun a => isOpen_lt (continuous_cone a).norm continuous_const
  have hKcompact : IsCompact K := by
    simpa only [K] using hηc.isCompact.diff hNopen
  have hKsubball : K ⊆ ball p R := by
    intro y hy
    have hyR : ‖y - p‖ ≤ R / 2 := by
      have h := hηsupp hy.1
      simpa only [mem_closedBall, dist_eq_norm] using h
    rw [mem_ball, dist_eq_norm]
    linarith
  have hKsubreg : K ⊆ regularModel κ ι := by
    intro y hy a
    by_contra ha
    have haz : y.cone a = 0 := by simpa using ha
    apply hy.2
    exact ⟨a, by simpa [haz] using (by positivity : (0 : ℝ) < ε / 2)⟩
  have hKsubO : K ⊆ coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι := by
    intro y hy
    refine ⟨?_, hKsubreg hy⟩
    rw [swarm_preimage_ball_coordIso]
    exact hKsubball hy
  have hOopen : IsOpen (coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι) :=
    (Metric.isOpen_ball.preimage (coordIso e).continuous).inter isOpen_regularModel
  have hUc : ContinuousOn U (coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι) :=
    hU2.continuousOn
  have hDUc : ContinuousOn (fderiv ℝ U)
      (coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι) :=
    hU2.continuousOn_fderiv_of_isOpen hOopen (by norm_num)
  have hDEc (D : D2Op β ι) : ContinuousOn (D.eval U)
      (coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι) :=
    continuousOn_eval D (Metric.isOpen_ball.preimage (coordIso e).continuous) hU2
  obtain ⟨M0, hM0⟩ := hKcompact.exists_bound_of_continuousOn (hUc.mono hKsubO)
  obtain ⟨M1, hM1⟩ := hKcompact.exists_bound_of_continuousOn (hDUc.mono hKsubO)
  have hDeach : ∀ D : D2Op β ι, ∃ M : ℝ, ∀ y ∈ K, |D.eval U y| ≤ M := by
    intro D
    obtain ⟨M, hM⟩ := hKcompact.exists_bound_of_continuousOn ((hDEc D).mono hKsubO)
    exact ⟨M, fun y hy => by simpa only [Real.norm_eq_abs] using hM y hy⟩
  choose M hM using hDeach
  let M2 : ℝ := ∑ D : D2Op β ι, max (M D) 0
  refine ⟨max M0 0, max M1 0, M2, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · exact Finset.sum_nonneg fun D _ => le_max_right _ _
  · intro y hyT hyN
    have hyK : y ∈ K := ⟨hyT, hyN⟩
    have h0 := hM0 y hyK
    have h1 := hM1 y hyK
    rw [Real.norm_eq_abs] at h0
    refine ⟨h0.trans (le_max_left _ _), h1.trans (le_max_left _ _), ?_⟩
    intro D
    calc
      |D.eval U y| ≤ M D := hM D y hyK
      _ ≤ max (M D) 0 := le_max_left _ _
      _ ≤ M2 := by
        exact Finset.single_le_sum (fun D' _ => le_max_right (M D') 0) (Finset.mem_univ D)

lemma m7v_support_bounds [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {p : RealConeModel κ ι} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {f : RealConeModel κ ι → ℝ}
    (hfzero : ∀ y, (∃ a, ‖y.cone a‖ < ε) → f y = 0)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)} {U : RealConeModel κ ι → ℝ}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) R)]
      (fun x => f ((coordIso e).symm x)))
    (hv : (coneCoeff β e).IsWeakSolution F v) (hU : IsRep e v U)
    (hU2 : ContDiffOn ℝ 2 U (coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι))
    {η : RealConeModel κ ι → ℝ} (hηc : HasCompactSupport η)
    (hηsupp : tsupport η ⊆ closedBall p (R / 2)) :
    ∃ M0 M1 M2 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ 0 ≤ M2 ∧
      ∀ y ∈ tsupport η, y ∈ regularModel κ ι →
        |U y| ≤ M0 ∧ ‖fderiv ℝ U y‖ ≤ M1 ∧ ∀ D : D2Op β ι, |D.eval U y| ≤ M2 := by
  obtain ⟨N0, N1, N2, hN0, hN1, hN2, hN⟩ :=
    m7v_near_harmonic_bounds hd β hβ e hR hε hfzero hF hv hU hηsupp
  obtain ⟨F0, F1, F2, hF0, hF1, hF2, hFar⟩ :=
    m7v_far_compact_bounds β e hR hε hU2 hηc hηsupp
  refine ⟨max N0 F0, max N1 F1, max N2 F2,
    hN0.trans (le_max_left _ _), hN1.trans (le_max_left _ _),
    hN2.trans (le_max_left _ _), ?_⟩
  intro y hyT hyreg
  by_cases hyN : y ∈ {y | ∃ a, ‖y.cone a‖ < ε / 2}
  · obtain ⟨h0, h1, h2⟩ := hN y hyN hyT hyreg
    exact ⟨h0.trans (le_max_left _ _), h1.trans (le_max_left _ _),
      fun D => (h2 D).trans (le_max_left _ _)⟩
  · obtain ⟨h0, h1, h2⟩ := hFar y hyT hyN
    exact ⟨h0.trans (le_max_right _ _), h1.trans (le_max_right _ _),
      fun D => (h2 D).trans (le_max_right _ _)⟩

lemma m7v_cutoff_bochner_bounds [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, 0 ≤ ψ u) (hψ1 : ∀ u, ψ u ≤ 1)
    {B1 B2 : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1)
    (hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2) (hB1nn : 0 ≤ B1) (hB2nn : 0 ≤ B2)
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    {p : RealConeModel κ ι} (hp : ∀ a, p.cone a = 0) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) {f : RealConeModel κ ι → ℝ}
    (hfzero : ∀ y, (∃ a, ‖y.cone a‖ < ε) → f y = 0)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)} {U : RealConeModel κ ι → ℝ}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) R)]
      (fun x => f ((coordIso e).symm x)))
    (hv : (coneCoeff β e).IsWeakSolution F v) (hU : IsRep e v U) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι,
        |(m4Cutoff ψ p R * U) y| ≤ M ∧
        ‖fderiv ℝ (m4Cutoff ψ p R * U) y‖ ≤ M ∧
        ∀ D : D2Op β ι, |D.eval (m4Cutoff ψ p R * U) y| ≤ M := by
  classical
  let η : RealConeModel κ ι → ℝ := m4Cutoff ψ p R
  let O : Set (RealConeModel κ ι) := coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι
  change ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ O, |(η * U) y| ≤ M ∧
    ‖fderiv ℝ (η * U) y‖ ≤ M ∧ ∀ D : D2Op β ι, |D.eval (η * U) y| ≤ M
  have hzero : ∀ u, u ∉ Set.Ioo (-1 : ℝ) (1 / 4) → ψ u = 0 := by
    intro u hu
    apply image_eq_zero_of_notMem_tsupport
    intro hut
    exact hu (hsupp hut)
  have hηc : HasCompactSupport η := by
    dsimp only [η]
    exact m4Cutoff_hasCompactSupport hzero hR
  have hηsupp : tsupport η ⊆ closedBall p (R / 2) := by
    dsimp only [η]
    exact closure_minimal (m4Cutoff_support_subset_closedBall hzero hR) isClosed_closedBall
  have hOopen : IsOpen O := by
    dsimp only [O]
    exact (Metric.isOpen_ball.preimage (coordIso e).continuous).inter isOpen_regularModel
  obtain ⟨M0, M1, M2, hM0nn, hM1nn, hM2nn, hSupport⟩ :=
    m7v_support_bounds hd β hβ e hR hε hfzero hF hv hU hU.contDiffOn hηc hηsupp
  have hsum : 0 ≤ 2 * B1 + B2 := by linarith
  have hKβnn : 0 ≤ m4Kβ β := (m4Kβ_pos β).le
  let C0 : ℝ := 2 * ((2 * B1 + B2) * m4Kβ β / R ^ 2)
  let K1 : ℝ := B1 * R⁻¹
  let Ccut : ℝ := C0 + K1
  have hC0nn : 0 ≤ C0 := by dsimp only [C0]; positivity
  have hK1nn : 0 ≤ K1 := by dsimp only [K1]; positivity
  have hCcutnn : 0 ≤ Ccut := add_nonneg hC0nn hK1nn
  have hC0cut : C0 ≤ Ccut := by
    dsimp only [Ccut]
    exact le_add_of_nonneg_right hK1nn
  have hK1cut : K1 ≤ Ccut := by
    dsimp only [Ccut]
    exact le_add_of_nonneg_left hC0nn
  have hbasecut : (2 * B1 + B2) * m4Kβ β / R ^ 2 ≤ Ccut := by
    have hbase0 : 0 ≤ (2 * B1 + B2) * m4Kβ β / R ^ 2 := by positivity
    have h1 : (2 * B1 + B2) * m4Kβ β / R ^ 2 ≤ C0 := by
      dsimp only [C0]
      linarith
    exact h1.trans hC0cut
  let V1 : ℝ := M1 + M0 * K1
  let V2 : ℝ := M2 + Ccut * M0 + 4 * (Ccut * (m4Kβ β * M1))
  let M : ℝ := max M0 (max V1 V2)
  have hV1nn : 0 ≤ V1 := by dsimp only [V1]; positivity
  have hV2nn : 0 ≤ V2 := by dsimp only [V2]; positivity
  have hMnon : 0 ≤ M := by
    dsimp only [M]
    exact hM0nn.trans (le_max_left _ _)
  have hM0M : M0 ≤ M := by dsimp only [M]; exact le_max_left _ _
  have hV1M : V1 ≤ M := by
    dsimp only [M]
    exact (le_max_left V1 V2).trans (le_max_right M0 (max V1 V2))
  have hV2M : V2 ≤ M := by
    dsimp only [M]
    exact (le_max_right V1 V2).trans (le_max_right M0 (max V1 V2))
  refine ⟨M, hMnon, ?_⟩
  intro y hy
  by_cases hyT : y ∈ tsupport η
  · obtain ⟨hU0, hU1, hUD⟩ := hSupport y hyT hy.2
    have hUat : ContDiffAt ℝ 2 U y := hU.contDiffOn.contDiffAt (hOopen.mem_nhds hy)
    have hηat : ContDiffAt ℝ 2 η y := by
      dsimp only [η]
      exact (m4Cutoff_contDiff hψ p R).contDiffAt.of_le (by norm_num)
    have hη0 : |η y| ≤ 1 := by
      dsimp only [η]
      exact m4Cutoff_abs_le_one hψ0 hψ1 p R y
    have hη1 : ∀ k : ConeVar κ ι, |frameD β k η y| ≤ Ccut := by
      intro k
      dsimp only [η]
      have h := m4Cutoff_frameD_first_le β hψ hB1 hB1nn hR hsupp p hp hy.2 k
      have hK : B1 / R ≤ Ccut := by simpa only [K1, div_eq_mul_inv] using hK1cut
      exact h.trans hK
    have hη2bound : ∀ k l : ConeVar κ ι, |frameD β k (frameD β l η) y| ≤ Ccut := by
      intro k l
      dsimp only [η]
      exact (m7v_cutoff_nested_le β hψ hB1 hB2 hB1nn hB2nn hR hsupp p hp hy.2 k l).trans
        hbasecut
    have hηD : ∀ D : D2Op β ι, |D.eval η y| ≤ Ccut := by
      intro D
      dsimp only [η]
      have h := m4Cutoff_eval_le β hβ hψ hB1 hB2 hB1nn hB2nn hR hsupp p hp hy.2 D
      change |D.eval (m4Cutoff ψ p R) y| ≤ C0 at h
      exact h.trans hC0cut
    have hηfd : ‖fderiv ℝ η y‖ ≤ K1 := by
      dsimp only [η, K1]
      exact m7v_cutoff_fderiv_norm_le hψ hB1 hB1nn hR hsupp p y
    have hprod := m7v_mul_bochner_pointwise β hβ hy.2 hηat hUat
      hM0nn hM1nn hM2nn hCcutnn hη0 hU0 hU1 hUD hη1 hη2bound hηD hηfd
    have hprod0 : |(fun z => η z * U z) y| ≤ M0 := hprod.1
    have hprod1 : ‖fderiv ℝ (fun z => η z * U z) y‖ ≤ V1 := by
      simpa only [V1] using hprod.2.1
    have hprod2 : ∀ D : D2Op β ι, |D.eval (fun z => η z * U z) y| ≤ V2 := by
      simpa only [V2] using hprod.2.2
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Pi.mul_apply] using hprod0.trans hM0M
    · change ‖fderiv ℝ (fun z => η z * U z) y‖ ≤ M
      exact hprod1.trans hV1M
    · intro D
      change |D.eval (fun z => η z * U z) y| ≤ M
      exact (hprod2 D).trans hV2M
  · have hyV : y ∉ tsupport (η * U) := fun h => hyT (tsupport_mul_subset_left h)
    have hV0 : (η * U) y = 0 := image_eq_zero_of_notMem_tsupport hyV
    have hfd0 : fderiv ℝ (η * U) y = 0 := fderiv_eq_zero_of_notMem_tsupport hyV
    refine ⟨?_, ?_, ?_⟩
    · rw [hV0, abs_zero]
      exact hMnon
    · rw [hfd0, norm_zero]
      exact hMnon
    · intro D
      rw [d2Op_eval_eq_zero_of_notMem_tsupport D hyV, abs_zero]
      exact hMnon

end ConicalKahler.Sobolev.M7VertexBounds


@[expose] public section
noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M7VertexExplicit

open RealConeModel
open ConicalKahler.Sobolev.M7VertexBochner

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma m7v_bochner_setIntegral_explicit [NeZero d]
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {C_B : ℝ}
    (hC_B : ∀ v : RealConeModel κ ι → ℝ, ContDiffOn ℝ 3 v (regularModel κ ι) →
      HasCompactSupport v →
      (∃ M : ℝ, ∀ y ∈ regularModel κ ι, |v y| ≤ M ∧ ‖fderiv ℝ v y‖ ≤ M ∧
        ∀ D : D2Op β ι, |D.eval v y| ≤ M) →
      ∀ D : D2Op β ι, ∫ y, D.eval v y ^ 2 ≤
        C_B * ∫ y, paperLaplacian β (fun c => v c.toModel) (polarOf y) ^ 2)
    {U V : RealConeModel κ ι → ℝ} {S : Set (RealConeModel κ ι)}
    (hS : MeasurableSet S) (hV : ContDiffOn ℝ 3 V (regularModel κ ι))
    (hVs : HasCompactSupport V)
    {M : ℝ} (hM : ∀ y ∈ regularModel κ ι,
      |V y| ≤ M ∧ ‖fderiv ℝ V y‖ ≤ M ∧ ∀ D : D2Op β ι, |D.eval V y| ≤ M)
    (hUV : ∀ y ∈ S, U =ᶠ[𝓝 y] V) :
    ∀ D : D2Op β ι, IntegrableOn (fun y => D.eval U y ^ 2) S ∧
      ∫ y in S, D.eval U y ^ 2 ≤
        C_B * ∫ y, paperLaplacian β (fun c => V c.toModel) (polarOf y) ^ 2 := by
  intro D
  have hV2 : ContDiffOn ℝ 2 V (regularModel κ ι) := hV.of_le (by norm_num)
  let hM0 : ∀ y ∈ regularModel κ ι, |V y| ≤ M ∧ ‖fderiv ℝ V y‖ ≤ M :=
    fun y hy => ⟨(hM y hy).1, (hM y hy).2.1⟩
  have hIntV : Integrable (fun y => D.eval V y ^ 2) :=
    integrable_d2Op_eval_sq_of_compact β e hV2 hVs hM0 D
      (fun y hy => (hM y hy).2.2 D)
  have hIneq := hC_B V hV hVs ⟨M, hM⟩ D
  have hEq : Set.EqOn (fun y => D.eval U y ^ 2) (fun y => D.eval V y ^ 2) S := by
    intro y hy
    change D.eval U y ^ 2 = D.eval V y ^ 2
    rw [d2Op_eval_congr_nhds D (hUV y hy)]
  have hIntU : IntegrableOn (fun y => D.eval U y ^ 2) S :=
    hIntV.integrableOn.congr_fun (fun y hy => (hEq hy).symm) hS
  refine ⟨hIntU, ?_⟩
  calc
    ∫ y in S, D.eval U y ^ 2 = ∫ y in S, D.eval V y ^ 2 :=
      setIntegral_congr_fun hS hEq
    _ ≤ ∫ y, D.eval V y ^ 2 :=
      integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun y => sq_nonneg (D.eval V y)) hIntV
    _ ≤ C_B * ∫ y, paperLaplacian β (fun c => V c.toModel) (polarOf y) ^ 2 := hIneq

lemma m7v_normalize_product_rhs_algebra_explicit {R lam Λ K₁ K₂ Γ F G U I J : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hΓ : 0 ≤ Γ) (hF : 0 ≤ F) (hG : 0 ≤ G) (hU : 0 ≤ U)
    (hI : 0 ≤ I) (hJ : 0 ≤ J) (hIF : I ≤ F) (hJU : J ≤ U)
    (hCacc : lam * G ≤ (R / 2) ^ 2 * F + (1 + 4 * Λ * Γ ^ 2) / (R / 2) ^ 2 * U) :
    3 * I + 3 * (2 * Λ * K₁ * R⁻¹) ^ 2 * G + 3 * (K₂ * R⁻¹ ^ 2) ^ 2 * J ≤
      (3 + 3 * (2 * Λ * K₁) ^ 2 / (4 * lam) +
        12 * (2 * Λ * K₁) ^ 2 * (1 + 4 * Λ * Γ ^ 2) / lam + 3 * K₂ ^ 2) *
        (F + R⁻¹ ^ 4 * U) := by
  let A : ℝ := 2 * Λ * K₁
  let C : ℝ := 3 + 3 * A ^ 2 / (4 * lam) +
    12 * A ^ 2 * (1 + 4 * Λ * Γ ^ 2) / lam + 3 * K₂ ^ 2
  change 3 * I + 3 * (2 * Λ * K₁ * R⁻¹) ^ 2 * G + 3 * (K₂ * R⁻¹ ^ 2) ^ 2 * J ≤
    C * (F + R⁻¹ ^ 4 * U)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hG' : G ≤ ((R / 2) ^ 2 * F + (1 + 4 * Λ * Γ ^ 2) / (R / 2) ^ 2 * U) / lam := by
    apply (le_div_iff₀ hlam).2
    simpa [mul_comm] using hCacc
  have hstep : 3 * I + 3 * (2 * Λ * K₁ * R⁻¹) ^ 2 * G +
      3 * (K₂ * R⁻¹ ^ 2) ^ 2 * J ≤
      3 * F + 3 * (A * R⁻¹) ^ 2 *
        (((R / 2) ^ 2 * F + (1 + 4 * Λ * Γ ^ 2) / (R / 2) ^ 2 * U) / lam) +
      3 * (K₂ * R⁻¹ ^ 2) ^ 2 * U := by
    have h1 : 3 * I ≤ 3 * F := mul_le_mul_of_nonneg_left hIF (by norm_num)
    have h2 : 3 * (2 * Λ * K₁ * R⁻¹) ^ 2 * G ≤
        3 * (A * R⁻¹) ^ 2 *
          (((R / 2) ^ 2 * F + (1 + 4 * Λ * Γ ^ 2) / (R / 2) ^ 2 * U) / lam) := by
      have h2a : 3 * (2 * Λ * K₁ * R⁻¹) ^ 2 * G ≤ 3 * (A * R⁻¹) ^ 2 * G := by
        dsimp [A]
        ring_nf
        rfl
      have h2b : 3 * (A * R⁻¹) ^ 2 * G ≤
          3 * (A * R⁻¹) ^ 2 *
            (((R / 2) ^ 2 * F + (1 + 4 * Λ * Γ ^ 2) / (R / 2) ^ 2 * U) / lam) := by
        exact mul_le_mul_of_nonneg_left hG' (by positivity)
      exact h2a.trans h2b
    have h3 : 3 * (K₂ * R⁻¹ ^ 2) ^ 2 * J ≤ 3 * (K₂ * R⁻¹ ^ 2) ^ 2 * U :=
      mul_le_mul_of_nonneg_left hJU (by positivity)
    exact add_le_add (add_le_add h1 h2) h3
  refine hstep.trans ?_
  have halg : 3 * F + 3 * (A * R⁻¹) ^ 2 *
        (((R / 2) ^ 2 * F + (1 + 4 * Λ * Γ ^ 2) / (R / 2) ^ 2 * U) / lam) +
      3 * (K₂ * R⁻¹ ^ 2) ^ 2 * U =
      (3 + 3 * A ^ 2 / (4 * lam)) * F +
        (12 * A ^ 2 * (1 + 4 * Λ * Γ ^ 2) / lam + 3 * K₂ ^ 2) * (R⁻¹ ^ 4 * U) := by
    field_simp [hR.ne', hlam.ne']
    ring
  rw [halg]
  have hCF : 3 + 3 * A ^ 2 / (4 * lam) ≤ C := by
    dsimp [C]
    have : 0 ≤ 12 * A ^ 2 * (1 + 4 * Λ * Γ ^ 2) / lam + 3 * K₂ ^ 2 := by positivity
    linarith
  have hCU : 12 * A ^ 2 * (1 + 4 * Λ * Γ ^ 2) / lam + 3 * K₂ ^ 2 ≤ C := by
    dsimp [C]
    have : 0 ≤ 3 + 3 * A ^ 2 / (4 * lam) := by positivity
    linarith
  calc
    (3 + 3 * A ^ 2 / (4 * lam)) * F +
        (12 * A ^ 2 * (1 + 4 * Λ * Γ ^ 2) / lam + 3 * K₂ ^ 2) * (R⁻¹ ^ 4 * U) ≤
      C * F + C * (R⁻¹ ^ 4 * U) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hCF hF
        · exact mul_le_mul_of_nonneg_right hCU (by positivity)
    _ = C * (F + R⁻¹ ^ 4 * U) := by ring

lemma m7v_normalize_hessian_integral_explicit {C₀ C_A X Y : ℝ}
    (hC₀ : 0 ≤ C₀) (hXY : X ≤ C_A * Y) :
    C₀ * X ≤ (C₀ * C_A) * Y := by
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hXY hC₀

lemma m7v_integrableOn_coordIso {e : RealConeIndex κ ι ≃ Fin d}
    (p : RealConeModel κ ι) (r : ℝ) {g : 𝔼 → ℝ} :
    IntegrableOn (fun y : RealConeModel κ ι => g (coordIso e y)) (ball p r) ↔
      IntegrableOn g (ball (coordIso e p) r) := by
  have hmp : MeasurePreserving (coordIso e) (volume : Measure (RealConeModel κ ι))
      (volume : Measure 𝔼) :=
    LinearIsometryEquiv.measurePreserving (coordIso e)
  have hemb : MeasurableEmbedding (coordIso e) :=
    (LinearIsometryEquiv.toHomeomorph (coordIso e)).measurableEmbedding
  have h := hmp.integrableOn_comp_preimage hemb (f := g) (s := ball (coordIso e p) r)
  rw [swarm_preimage_ball_coordIso] at h
  exact h

lemma m7v_isRep_laplacian_ae [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R : ℝ}
    {f : RealConeModel κ ι → ℝ} (hf : ContDiff ℝ ∞ f)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)} {U : RealConeModel κ ι → ℝ}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) R)]
      (fun x => f ((coordIso e).symm x)))
    (hv : (coneCoeff β e).IsWeakSolution F v) (hU : IsRep e v U) :
    ∀ᵐ y : RealConeModel κ ι,
      y ∈ coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι →
        paperLaplacian β (fun c => U c.toModel) (polarOf y) = -F (coordIso e y) := by
  let fE : 𝔼 → ℝ := fun x => f ((coordIso e).symm x)
  have hfE_mem : MemLp fE 2 (volume.restrict (ball (coordIso e p) R)) :=
    (memLp_congr_ae hF).mp (Lp.memLp F)
  have hfE_cont : Continuous fE := by
    dsimp only [fE]
    exact hf.continuous.comp (coordIso e).symm.continuous
  have hF_toLp : hfE_mem.toLp fE = F := by
    apply Lp.ext
    filter_upwards [hfE_mem.coeFn_toLp, hF] with x hx hxF
    rw [hx, hxF]
  have hv' : (coneCoeff β e).IsWeakSolution (hfE_mem.toLp fE) v := by
    rw [hF_toLp]
    exact hv
  let L := coordIso e
  have hpre : L ⁻¹' ball (L p) R = ball p R := L.isometry.preimage_ball p R
  have hmp : MeasurePreserving L (volume.restrict (ball p R))
      (volume.restrict (ball (L p) R)) := by
    rw [← hpre]
    exact L.measurePreserving.restrict_preimage measurableSet_ball
  have hae := hmp.quasiMeasurePreserving.ae hF
  have hFmodel : ∀ᵐ y ∂volume.restrict (ball p R), F (L y) = f y := by
    filter_upwards [hae] with y hy
    simpa only [L, LinearIsometryEquiv.symm_apply_apply] using hy
  have hFmodel' : ∀ᵐ y ∂volume, y ∈ ball p R → F (L y) = f y :=
    (ae_restrict_iff' measurableSet_ball).mp hFmodel
  filter_upwards [hFmodel', ae_regular_model e] with y hyF hyreg
  intro hyO
  have hyR : y ∈ ball p R := by
    have h := hyO.1
    rw [swarm_preimage_ball_coordIso] at h
    exact h
  have hyOc : coordIso e y ∈ ball (coordIso e p) R := by
    exact hyO.1
  have hcΩ : coordIso e (polarOf y).toModel ∈ ball (coordIso e p) R := by
    simpa only [polarOf_toModel] using hyOc
  have hpoint := m9_isRep_paperLaplacian β e Metric.isOpen_ball hU hfE_mem
    hfE_cont.continuousOn hv' (c := polarOf y) (polarOf_r_pos hyreg) hcΩ
  have hpoint' : paperLaplacian β (fun c => U c.toModel) (polarOf y) = -f y := by
    have hneg := congrArg (fun x : ℝ => -x) hpoint
    simpa [fE, polarOf_toModel] using hneg
  change paperLaplacian β (fun c => U c.toModel) (polarOf y) = -F (L y)
  rw [hyF hyR]
  exact hpoint'

lemma m7v_integral_inputs [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)} {U : RealConeModel κ ι → ℝ}
    (hv : (coneCoeff β e).IsWeakSolution F v) (hU : IsRep e v U) :
    IntegrableOn (fun y => F (coordIso e y) ^ 2) (ball p (R / 2)) ∧
    IntegrableOn (fun y => U y ^ 2) (ball p (R / 2)) ∧
    IntegrableOn (fun y => ‖fderiv ℝ U y‖ ^ 2) (ball p (R / 2)) := by
  have hrR : R / 2 ≤ R := by linarith
  have hsubE : ball (coordIso e p) (R / 2) ⊆ ball (coordIso e p) R :=
    ball_subset_ball hrR
  have hFbig : IntegrableOn (fun x => F x ^ 2) (ball (coordIso e p) R) :=
    (Lp.memLp F).integrable_sq
  have hFbase := hFbig.mono_set hsubE
  have hfint : IntegrableOn (fun y => F (coordIso e y) ^ 2) (ball p (R / 2)) := by
    have h := (m7v_integrableOn_coordIso (e := e) p (R / 2) (g := fun x => F x ^ 2)).mpr hFbase
    simpa only [Function.comp_apply] using h
  have hVbig : IntegrableOn (fun x => v.fst x ^ 2) (ball (coordIso e p) R) :=
    (Lp.memLp v.fst).integrable_sq
  have hVbase := hVbig.mono_set hsubE
  have haeU : (fun x => v.fst x ^ 2) =ᵐ[volume.restrict (ball (coordIso e p) (R / 2))]
      (fun x => U ((coordIso e).symm x) ^ 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubE hU.ae_eq] with x hx
    rw [hx]
  have hUbE := hVbase.congr_fun_ae haeU
  have hUint : IntegrableOn (fun y => U y ^ 2) (ball p (R / 2)) := by
    have h := (m7v_integrableOn_coordIso (e := e) p (R / 2)
      (g := fun x => U ((coordIso e).symm x) ^ 2)).mpr hUbE
    simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using h
  have hGbig : IntegrableOn (fun x => ‖v.snd x‖ ^ 2) (ball (coordIso e p) R) :=
    (Lp.memLp v.snd).norm.integrable_sq
  have hGbase := hGbig.mono_set hsubE
  have hgrad := m9_isRep_gradient_ae β e (Ω := ball (coordIso e p) R) Metric.isOpen_ball hv hU
  have haeG : (fun x => ‖v.snd x‖ ^ 2) =ᵐ[volume.restrict (ball (coordIso e p) (R / 2))]
      (fun x => ‖gradient (fun z => U ((coordIso e).symm z)) x‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubE hgrad] with x hx
    rw [← hx]
  have hGbE := hGbase.congr_fun_ae haeG
  have hGm := (m7v_integrableOn_coordIso (e := e) p (R / 2)
    (g := fun x => ‖gradient (fun z => U ((coordIso e).symm z)) x‖ ^ 2)).mpr hGbE
  have hGradint : IntegrableOn (fun y => ‖fderiv ℝ U y‖ ^ 2) (ball p (R / 2)) := by
    apply hGm.congr_fun _ measurableSet_ball
    intro y _
    change ‖gradient (fun z => U ((coordIso e).symm z)) (coordIso e y)‖ ^ 2 =
      ‖fderiv ℝ U y‖ ^ 2
    rw [m9_gradient_comp_coordIso_norm]
    simp
  exact ⟨hfint, hUint, hGradint⟩

lemma m7v_caccioppoli_model_explicit [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R Γ : ℝ} (hR : 0 < R)
    (hΓcac : ∀ (c : CoeffField 𝔼 volume)
      (_ : ∀ t : ℝ, 0 < t → ∀ x, c.A (t • x) = c.A x) {Ω : Set 𝔼} (_ : IsOpen Ω)
      (q : 𝔼) {ρ : ℝ} (_ : 0 < ρ) (_ : ball q (2 * ρ) ⊆ Ω)
      {F : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω} (_ : c.IsWeakSolution F v),
      c.lam * ∫ x in ball q ρ, ‖v.snd x‖ ^ 2 ≤
        ρ ^ 2 * (∫ x in ball q (2 * ρ), F x ^ 2) +
          (1 + 4 * c.Λ * Γ ^ 2) / ρ ^ 2 * ∫ x in ball q (2 * ρ), v.fst x ^ 2)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)}
    (hv : (coneCoeff β e).IsWeakSolution F v) {U : RealConeModel κ ι → ℝ}
    (hU : IsRep e v U) :
    (coneCoeff β e).lam * ∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2 ≤
      (R / 2) ^ 2 * ‖F‖ ^ 2 +
        (1 + 4 * (coneCoeff β e).Λ * Γ ^ 2) / (R / 2) ^ 2 * ‖v.fst‖ ^ 2 := by
  let q : 𝔼 := coordIso e p
  let u : 𝔼 → ℝ := fun x => U ((coordIso e).symm x)
  have hR2 : 0 < R / 2 := by positivity
  have hsub : ball q (2 * (R / 2)) ⊆ ball q R := by
    rw [show 2 * (R / 2) = R by ring]
  have h := hΓcac (coneCoeff β e) (fun t ht x => coneCoeffA_smul β e ht.ne' x)
    (Ω := ball q R) isOpen_ball q hR2 hsub hv
  rw [show 2 * (R / 2) = R by ring] at h
  rw [← norm_sq_eq_integral_real F, ← norm_sq_eq_integral_real v.fst] at h
  have hgrad := m9_isRep_gradient_ae β e (Ω := ball q R) isOpen_ball hv hU
  have hgrad' := ae_restrict_of_ae_restrict_of_subset
    (Metric.ball_subset_ball (show R / 2 ≤ R by linarith)) hgrad
  have hleft : (∫ x in ball q (R / 2), ‖v.snd x‖ ^ 2) =
      ∫ x in ball q (R / 2), ‖gradient u x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hgrad'] with x hx
    rw [hx]
  rw [hleft] at h
  have hEuclidean : (∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2) =
      ∫ x in ball (coordIso e p) (R / 2),
        ‖gradient (fun z => U ((coordIso e).symm z)) x‖ ^ 2 := by
    rw [m9_setIntegral_coordIso e p (R / 2) (fun y => ‖fderiv ℝ U y‖ ^ 2)]
    apply integral_congr_ae
    filter_upwards with x
    rw [m9_gradient_comp_coordIso_norm]
  rw [hEuclidean]
  simpa only [q, u] using h

end ConicalKahler.Sobolev.M7VertexExplicit


@[expose] public section
noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M7VertexSmooth

open RealConeModel
open ConicalKahler.Sobolev.M7VertexCutoff
open ConicalKahler.Sobolev.M7VertexLocal
open ConicalKahler.Sobolev.M7VertexProduct
open ConicalKahler.Sobolev.M7VertexBochner
open ConicalKahler.Sobolev.M7VertexBounds
open ConicalKahler.Sobolev.M7VertexExplicit

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem m7v_hessianBound_vertex_smooth [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, ∀ (p : RealConeModel κ ι) (R ε : ℝ) (f : RealConeModel κ ι → ℝ)
      (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
      (v : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
      (∀ a, p.cone a = 0) → 0 < R → 0 < ε → ContDiff ℝ ∞ f →
      (∀ y, (∃ a, ‖y.cone a‖ < ε) → f y = 0) →
      (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) R)] (fun x => f ((coordIso e).symm x)) →
      (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) (ball p (R / 4)) ∧
      ∫ y in ball p (R / 4), D.eval U y ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
  classical
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1, hψone, hψzero, hψsupp⟩ := m4_exists_psi
  obtain ⟨B1, B2, hB1nn, hB2nn, hB12⟩ := m4_psi_deriv_bounds hψ hψc
  have hB1 : ∀ u, |deriv ψ u| ≤ B1 := fun u => (hB12 u).1
  have hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2 := fun u => (hB12 u).2
  obtain ⟨C_B, hC_B⟩ := product_bochner (κ := κ) (ι := ι) β hβ
  obtain ⟨Γ, hΓ, hΓraw⟩ := exists_caccioppoli_ball_scaled (d := d)
  have hsum : 0 ≤ 2 * B1 + B2 := by linarith
  have hKβnn : 0 ≤ m4Kβ β := (m4Kβ_pos β).le
  let K1 : ℝ := B1
  let K2 : ℝ := (Fintype.card (κ ⊕ ι) : ℝ) * (2 * (2 * B1 + B2) * m4Kβ β)
  let A : ℝ := 2 * (coneCoeff β e).Λ * K1
  let CA : ℝ := 3 + 3 * A ^ 2 / (4 * (coneCoeff β e).lam) +
    12 * A ^ 2 * (1 + 4 * (coneCoeff β e).Λ * Γ ^ 2) / (coneCoeff β e).lam + 3 * K2 ^ 2
  let C : ℝ := max C_B 0 * CA
  have hK1nn : 0 ≤ K1 := by dsimp only [K1]; exact hB1nn
  have hK2nn : 0 ≤ K2 := by dsimp only [K2]; positivity
  have hlampos : 0 < (coneCoeff β e).lam := (coneCoeff β e).lam_pos
  have hΛnn : 0 ≤ (coneCoeff β e).Λ := (coneCoeff β e).Λ_pos.le
  have hAnn : 0 ≤ A := by dsimp only [A]; positivity
  have hCAnn : 0 ≤ CA := by
    dsimp only [CA]
    positivity
  have hC0nn : 0 ≤ max C_B 0 := le_max_right _ _
  have hCnn : 0 ≤ C := mul_nonneg hC0nn hCAnn
  refine ⟨C, ?_⟩
  intro p R ε f F v U hp hR hε hf hfzero hF hv hU D
  let η : RealConeModel κ ι → ℝ := m4Cutoff ψ p R
  let O : Set (RealConeModel κ ι) := coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι
  let S : Set (RealConeModel κ ι) := ball p (R / 4)
  have hzero : ∀ u, u ∉ Set.Ioo (-1 : ℝ) (1 / 4) → ψ u = 0 := by
    intro u hu
    apply image_eq_zero_of_notMem_tsupport
    intro hut
    exact hu (hψsupp hut)
  have hqcont : Continuous (fun y : RealConeModel κ ι => ‖y - p‖ ^ 2 / R ^ 2) := by
    fun_prop
  have hηsupp_ball : tsupport η ⊆ ball p (R / 2) := by
    intro y hy
    have hysub : tsupport (ψ ∘ fun z : RealConeModel κ ι => ‖z - p‖ ^ 2 / R ^ 2) ⊆
        (fun z : RealConeModel κ ι => ‖z - p‖ ^ 2 / R ^ 2) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hqcont
    have hy' : ‖y - p‖ ^ 2 / R ^ 2 ∈ tsupport ψ := by
      apply hysub
      exact hy
    have hq' := hψsupp hy'
    rw [mem_ball, dist_eq_norm]
    have hR2 : 0 < R ^ 2 := by positivity
    have hq2 : ‖y - p‖ ^ 2 / R ^ 2 < 1 / 4 := hq'.2
    rw [div_lt_iff₀ hR2] at hq2
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ R / 2)).mp
    nlinarith
  have hηsupp_closed : tsupport η ⊆ closedBall p (R / 2) :=
    hηsupp_ball.trans ball_subset_closedBall
  have hηc : HasCompactSupport η := by
    dsimp only [η]
    exact m4Cutoff_hasCompactSupport hzero hR
  have hOopen : IsOpen O := by
    dsimp only [O]
    exact (Metric.isOpen_ball.preimage (coordIso e).continuous).inter isOpen_regularModel
  have hBO : ∀ y ∈ ball p (R / 2), y ∈ regularModel κ ι → y ∈ O := by
    intro y hy hyreg
    refine ⟨?_, hyreg⟩
    rw [swarm_preimage_ball_coordIso]
    exact Metric.ball_subset_ball (by linarith) hy
  have hOsupp : ∀ y ∈ regularModel κ ι, y ∉ O → y ∉ tsupport (η * U) := by
    intro y hyreg hyO
    have hyR : y ∉ ball p R := by
      intro hyR
      apply hyO
      refine ⟨?_, hyreg⟩
      rw [swarm_preimage_ball_coordIso]
      exact hyR
    intro hyV
    apply hyR
    have hyη := hηsupp_ball (tsupport_mul_subset_left hyV)
    exact Metric.ball_subset_ball (by linarith) hyη
  have hU3 : ContDiffOn ℝ 3 U O := by
    dsimp only [O]
    exact IsRep.contDiffOn_three hd β hβ e Metric.isOpen_ball hf.contDiffOn hF hv hU
  have hηdiff : ContDiff ℝ ∞ η := by
    dsimp only [η]
    exact m4Cutoff_contDiff hψ p R
  have hV : ContDiffOn ℝ 3 (η * U) O :=
    (hηdiff.contDiffOn.of_le (by norm_num)).mul hU3
  have hVs : HasCompactSupport (η * U) := hηc.mul_right
  obtain ⟨M, hM0, hM⟩ := m7v_cutoff_bochner_bounds hd β hβ e hψ hψ0 hψ1
    hB1 hB2 hB1nn hB2nn hψsupp hp hR hε hfzero hF hv hU
  have hM' : ∀ y ∈ O, |(η * U) y| ≤ M ∧ ‖fderiv ℝ (η * U) y‖ ≤ M ∧
      ∀ D : D2Op β ι, |D.eval (η * U) y| ≤ M := by
    simpa only [η, O] using hM
  have hUV : ∀ y ∈ S, U =ᶠ[𝓝 y] (η * U) := by
    intro y hy
    have hy' : y ∈ ball p (R / 4) := by exact hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with z hz
    have hηone : η z = 1 := by
      dsimp only [η]
      exact m4Cutoff_eq_one hψone hR hz
    simp [hηone]
  have hU2 : ContDiffOn ℝ 2 U O := by
    dsimp only [O]
    exact hU.contDiffOn
  have hη0 : ∀ y, 0 ≤ η y ∧ η y ≤ 1 := by
    intro y
    dsimp only [η, m4Cutoff]
    exact ⟨hψ0 _, hψ1 _⟩
  have hΔU : ∀ᵐ y : RealConeModel κ ι, y ∈ O →
      paperLaplacian β (fun c => U c.toModel) (polarOf y) = -F (coordIso e y) := by
    simpa only [O] using m7v_isRep_laplacian_ae β e hf hF hv hU
  have hηgrad : ∀ y, ‖fderiv ℝ η y‖ ≤ K1 * R⁻¹ := by
    intro y
    dsimp only [η, K1]
    exact m7v_cutoff_fderiv_norm_le hψ hB1 hB1nn hR hψsupp p y
  have hηlap : ∀ y ∈ regularModel κ ι,
      |paperLaplacian β (fun c => η c.toModel) (polarOf y)| ≤ K2 * R⁻¹ ^ 2 := by
    intro y hy
    have h := m7v_cutoff_paperLaplacian_le β hβ hψ hB1 hB2 hB1nn hB2nn hR hψsupp p hp hy
    dsimp only [η] at h ⊢
    calc
      |paperLaplacian β (fun c => (m4Cutoff ψ p R) c.toModel) (polarOf y)| ≤
          (Fintype.card (κ ⊕ ι) : ℝ) * (2 * ((2 * B1 + B2) * m4Kβ β / R ^ 2)) := h
      _ = K2 * R⁻¹ ^ 2 := by
        dsimp only [K2]
        field_simp [hR.ne']
  obtain ⟨hfint, hUint, hGradint⟩ := m7v_integral_inputs β e hR hv hU
  have hVglobal : ContDiffOn ℝ 3 (η * U) (regularModel κ ι) := by
    intro y hy
    by_cases hyO : y ∈ O
    · exact (hV.contDiffAt (hOopen.mem_nhds hyO)).contDiffWithinAt
    · have hyT : y ∉ tsupport (η * U) := hOsupp y hy hyO
      have hzero' : (η * U) =ᶠ[𝓝 y] 0 := eventuallyEq_zero_of_notMem_tsupport hyT
      exact (contDiffAt_const.congr_of_eventuallyEq hzero').contDiffWithinAt
  have hMglobal : ∀ y ∈ regularModel κ ι, |(η * U) y| ≤ M ∧
      ‖fderiv ℝ (η * U) y‖ ≤ M ∧ ∀ D : D2Op β ι, |D.eval (η * U) y| ≤ M := by
    intro y hy
    by_cases hyO : y ∈ O
    · exact hM' y hyO
    · have hyT : y ∉ tsupport (η * U) := hOsupp y hy hyO
      have hV0 : (η * U) y = 0 := image_eq_zero_of_notMem_tsupport hyT
      have hD0 : fderiv ℝ (η * U) y = 0 := fderiv_eq_zero_of_notMem_tsupport hyT
      constructor
      · simp [hV0, hM0]
      constructor
      · simp [hD0, hM0]
      · intro D'
        rw [d2Op_eval_eq_zero_of_notMem_tsupport D' hyT]
        simpa only [abs_zero] using hM0
  have hBoch := m7v_bochner_setIntegral_explicit β hβ e hC_B
    (S := S) (by dsimp only [S]; exact measurableSet_ball) hVglobal hVs hMglobal hUV
  obtain ⟨hIntLap, hLap⟩ := integrable_paperLaplacian_mul_sq_and_le β e
    hR hK1nn hK2nn hOopen hBO hOsupp hU2 hηdiff hη0 hηsupp_ball hΔU hηgrad hηlap
    hfint hUint hGradint
  let C0 : ℝ := max C_B 0
  let I : ℝ := ∫ y in ball p (R / 2), F (coordIso e y) ^ 2
  let G : ℝ := ∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2
  let J : ℝ := ∫ y in ball p (R / 2), U y ^ 2
  have hC0nn' : 0 ≤ C0 := by dsimp only [C0]; exact le_max_right _ _
  have hEst : ∀ D' : D2Op β ι, IntegrableOn (fun y => D'.eval U y ^ 2) S ∧
      ∫ y in S, D'.eval U y ^ 2 ≤ C0 * (3 * I +
        3 * (2 * coneΛ β * K1 * R⁻¹) ^ 2 * G + 3 * (K2 * R⁻¹ ^ 2) ^ 2 * J) := by
    intro D'
    obtain ⟨hInt, hIneq⟩ := hBoch D'
    refine ⟨hInt, hIneq.trans ?_⟩
    calc
      C_B * (∫ y, paperLaplacian β (fun c => (η * U) c.toModel) (polarOf y) ^ 2) ≤
          C0 * (∫ y, paperLaplacian β (fun c => (η * U) c.toModel) (polarOf y) ^ 2) := by
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (integral_nonneg fun y => sq_nonneg _)
      _ ≤ C0 * (3 * I + 3 * (2 * coneΛ β * K1 * R⁻¹) ^ 2 * G +
          3 * (K2 * R⁻¹ ^ 2) ^ 2 * J) := by
        apply mul_le_mul_of_nonneg_left _ hC0nn'
        simpa only [I, G, J, K1, K2] using hLap
  have hIf : I ≤ ‖F‖ ^ 2 := by
    dsimp only [I]
    exact setIntegral_comp_coordIso_lp_le e (p := p) (R := R) (r := R / 2) (by linarith) F
  have hIu : J ≤ ‖v.fst‖ ^ 2 := by
    dsimp only [J]
    exact setIntegral_isRep_le e (p := p) (R := R) (r := R / 2) (by linarith) hU
  have hCacc : (coneCoeff β e).lam * G ≤
      (R / 2) ^ 2 * ‖F‖ ^ 2 +
        (1 + 4 * (coneCoeff β e).Λ * Γ ^ 2) / (R / 2) ^ 2 * ‖v.fst‖ ^ 2 := by
    dsimp only [G]
    exact m7v_caccioppoli_model_explicit β e hR hΓraw hv hU
  have hI0 : 0 ≤ I := by dsimp only [I]; positivity
  have hG0 : 0 ≤ G := by dsimp only [G]; positivity
  have hJ0 : 0 ≤ J := by dsimp only [J]; positivity
  have hAlg := m7v_normalize_product_rhs_algebra_explicit
    (R := R) (lam := (coneCoeff β e).lam) (Λ := (coneCoeff β e).Λ)
    (K₁ := K1) (K₂ := K2) (Γ := Γ) (F := ‖F‖ ^ 2) (G := G) (U := ‖v.fst‖ ^ 2)
    (I := I) (J := J) hR (coneCoeff β e).lam_pos (coneCoeff β e).Λ_pos.le
    hK1nn hK2nn hΓ (sq_nonneg ‖F‖) hG0 (sq_nonneg ‖v.fst‖) hI0 hJ0 hIf hIu hCacc
  change 3 * I + 3 * (2 * (coneCoeff β e).Λ * K1 * R⁻¹) ^ 2 * G +
      3 * (K2 * R⁻¹ ^ 2) ^ 2 * J ≤ CA * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) at hAlg
  have hFinal : ∀ D' : D2Op β ι, IntegrableOn (fun y => D'.eval U y ^ 2) S ∧
      ∫ y in S, D'.eval U y ^ 2 ≤ (C0 * CA) * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
    intro D'
    obtain ⟨hInt, hbound⟩ := hEst D'
    refine ⟨hInt, hbound.trans ?_⟩
    exact m7v_normalize_hessian_integral_explicit hC0nn' hAlg
  simpa only [S, C, C0] using hFinal D

end ConicalKahler.Sobolev.M7VertexSmooth
