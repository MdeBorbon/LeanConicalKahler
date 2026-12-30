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

/-! ### `frameD` as a directional derivative -/

noncomputable def frameDirFun_m5 (β : κ → ConeAngle) (k : ConeVar κ ι)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  match k with
  | .r a => dir (vfX a) v y
  | .θ a => dir (vfY β a) v y
  | .s i => dir (fun _ : RealConeModel κ ι => vfS (κ := κ) i) v y

lemma frameD_eq_dir_m5 (β : κ → ConeAngle) (k : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : DifferentiableAt ℝ v y) :
    frameD β k v y = frameDirFun_m5 β k v y := by
  have hcP : polarOf y ∈ regularPolar κ ι := fun a => polarOf_r_pos hy a
  have hvd : DifferentiableAt ℝ v (polarOf y).toModel := by
    rwa [polarOf_toModel]
  cases k with
  | r a =>
      simp only [frameD, frameDirFun_m5]
      have h := pd_eq_dir β hcP hvd (.r a)
      simpa [vfOfVar, polarOf_toModel] using h
  | θ a =>
      simp only [frameD, frameDirFun_m5]
      have h := pd_eq_dir β hcP hvd (.θ a)
      rw [polarOf_toModel] at h
      simp only [vfOfVar] at h
      rw [h]
      have hR := dir_R_eq_mul_dir_Y β a (g := v) hy
      rw [hR]
      have hb : (β a).beta ≠ 0 := (β a).pos.ne'
      have hr : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
      field_simp [hb, hr]
  | s i =>
      simp only [frameD, frameDirFun_m5]
      have h := pd_eq_dir β hcP hvd (.s i)
      simpa [vfOfVar, polarOf_toModel] using h

lemma frameD_eventuallyEq_dir_m5 (β : κ → ConeAngle) (k : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 2 v (regularModel κ ι))
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    frameD β k v =ᶠ[𝓝 y] frameDirFun_m5 β k v := by
  filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
  exact frameD_eq_dir_m5 β k hz
    ((hv.contDiffAt (isOpen_regularModel.mem_nhds hz)).differentiableAt (by norm_num))

lemma differentiableAt_frameDirFun_m5 (β : κ → ConeAngle) (k : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 2 v (regularModel κ ι))
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    DifferentiableAt ℝ (frameDirFun_m5 β k v) y := by
  have h2 : ContDiffAt ℝ 2 v y := hv.contDiffAt (isOpen_regularModel.mem_nhds hy)
  cases k with
  | r a =>
      exact differentiableAt_dir β h2 (differentiableAt_vfX a hy)
  | θ a =>
      exact differentiableAt_dir β h2 (differentiableAt_vfY β a hy)
  | s i =>
      exact differentiableAt_dir β h2
        (differentiableAt_const (vfS (κ := κ) (ι := ι) i))

lemma differentiableAt_frameD_m5 (β : κ → ConeAngle) (k : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 2 v (regularModel κ ι))
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    DifferentiableAt ℝ (frameD β k v) y :=
  (differentiableAt_frameDirFun_m5 β k hv hy).congr_of_eventuallyEq
    (frameD_eventuallyEq_dir_m5 β k hv hy)

theorem contDiffOn_frameD_m5 (β : κ → ConeAngle) (k : ConeVar κ ι) {n : ℕ}
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ (n + 1) v (regularModel κ ι)) :
    ContDiffOn ℝ n (frameD β k v) (regularModel κ ι) := by
  intro y hy
  have hyopen := isOpen_regularModel.mem_nhds hy
  have hv_at : ContDiffAt ℝ (n + 1) v y := hv.contDiffAt hyopen
  have heq : frameD β k v =ᶠ[𝓝 y] frameDirFun_m5 β k v := by
    filter_upwards [hyopen] with z hz
    exact frameD_eq_dir_m5 β k hz
      ((hv.contDiffAt (isOpen_regularModel.mem_nhds hz)).differentiableAt (by simp))
  have hdir : ContDiffAt ℝ n (frameDirFun_m5 β k v) y := by
    cases k with
    | r a =>
        exact contDiffAt_dir_of_field hv_at
          (((contDiffOn_vfX (ι := ι) a).contDiffAt hyopen).of_le (by simp))
    | θ a =>
        exact contDiffAt_dir_of_field hv_at
          (((contDiffOn_vfY β a).contDiffAt hyopen).of_le (by simp))
    | s i =>
        exact contDiffAt_dir_of_field hv_at
          (contDiffAt_const (n := (n : WithTop ℕ∞)) (c := vfS (κ := κ) (ι := ι) i) (x := y))
  exact (hdir.congr_of_eventuallyEq heq).contDiffWithinAt


noncomputable def frameField_m5 (β : κ → ConeAngle) :
    ConeVar κ ι → RealConeModel κ ι → RealConeModel κ ι
  | .r a => vfX a
  | .θ a => vfY β a
  | .s i => fun _ : RealConeModel κ ι => vfS (κ := κ) i

lemma frameDirFun_eq_dir_m5 (β : κ → ConeAngle) (k : ConeVar κ ι)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    frameDirFun_m5 β k v y = dir (frameField_m5 β k) v y := by
  cases k <;> rfl

lemma frameD_eq_dirField_m5 (β : κ → ConeAngle) (k : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : DifferentiableAt ℝ v y) :
    frameD β k v y = dir (frameField_m5 β k) v y := by
  rw [frameD_eq_dir_m5 β k hy hv, frameDirFun_eq_dir_m5]

lemma frameD_nested_eq_dir_m5 (β : κ → ConeAngle) (k l : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 2 v (regularModel κ ι))
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    frameD β k (frameD β l v) y =
      dir (frameField_m5 β k) (dir (frameField_m5 β l) v) y := by
  have hinner : DifferentiableAt ℝ (frameD β l v) y := differentiableAt_frameD_m5 β l hv hy
  rw [frameD_eq_dirField_m5 β k hy hinner]
  have heq : frameD β l v =ᶠ[𝓝 y] dir (frameField_m5 β l) v := by
    filter_upwards [frameD_eventuallyEq_dir_m5 β l hv hy] with z hz
    simpa [frameDirFun_eq_dir_m5] using hz
  exact dir_congr_eventually heq

theorem eval_eq_frameD_m5 (β : κ → ConeAngle) {v : RealConeModel κ ι → ℝ}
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
  have hv2 : ContDiffAt ℝ 2 v y := hv.contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hvd : DifferentiableAt ℝ v y := hv2.differentiableAt (by norm_num)
  have hra : ∀ a, ‖y.cone a‖ ≠ 0 := fun a => (norm_pos_iff.mpr (hy a)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [frameD_nested_eq_dir_m5 β (.s i) (.s j) hv hy]
    simpa [frameField_m5, vfOfVar] using (ss_eval_eq_dir β i j hy hv2)
  · intro a i
    rw [frameD_nested_eq_dir_m5 β (.r a) (.s i) hv hy]
    simpa [frameField_m5, vfOfVar] using (rs_eval_eq_dir β a i hy hv2)
  · intro a i
    rw [frameD_nested_eq_dir_m5 β (.θ a) (.s i) hv hy]
    simpa [frameField_m5, vfOfVar] using (θs_eval_eq_dir β a i hy hv2)
  · intro a b h
    rw [frameD_nested_eq_dir_m5 β (.r a) (.r b) hv hy]
    simpa [frameField_m5, vfOfVar] using (rr_eval_eq_dir β h hy hv2)
  · intro a b h
    rw [frameD_nested_eq_dir_m5 β (.θ a) (.θ b) hv hy]
    simpa [frameField_m5, vfOfVar] using (θθ_eval_eq_dir β h hy hv2)
  · intro a b h
    rw [frameD_nested_eq_dir_m5 β (.r a) (.θ b) hv hy]
    simpa [frameField_m5, vfOfVar] using (rθ_eval_eq_dir β h hy hv2)
  · intro a
    rw [frameD_nested_eq_dir_m5 β (.r a) (.r a) hv hy,
      frameD_eq_dirField_m5 β (.r a) hy hvd,
      frameD_nested_eq_dir_m5 β (.θ a) (.θ a) hv hy]
    simpa [frameField_m5, vfOfVar] using (lap_eval_eq β a hv2 hy)
  · intro a h
    rw [frameD_nested_eq_dir_m5 β (.r a) (.r a) hv hy]
    simpa [frameField_m5, vfOfVar] using (rrPure_eval_eq_dir β h hy hv2)
  · intro a h
    rw [frameD_nested_eq_dir_m5 β (.θ a) (.θ a) hv hy]
    have hL := θθPure_eval_eq_dir β h hy hv2
    have hRR := dir_R_dir_R β a hv2 hy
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
    rw [frameD_nested_eq_dir_m5 β (.r a) (.θ a) hv hy,
      frameD_eq_dirField_m5 β (.θ a) hy hvd]
    have hL := rθPure_eval_eq_dir β h hy hv2
    have hXR := dir_X_dir_R β a hv2 hy
    rw [hL]
    simp only [vfOfVar] at *
    rw [hXR]
    simp only [frameField_m5]
    have hr : ‖y.cone a‖ ≠ 0 := hra a
    field_simp [hr]
    ring



/-! ### Divergence form of `frameDiv` -/

noncomputable def frameVF_m5 (β : κ → ConeAngle)
    (g : ConeVar κ ι → RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    RealConeModel κ ι :=
  (∑ a : κ, (g (.r a) y • vfX a y + g (.θ a) y • vfY β a y)) +
    ∑ i : ι, g (.s i) y • vfS (κ := κ) i

lemma contDiffOn_frameVF_m5 (β : κ → ConeAngle)
    {g : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hg : ∀ k, ContDiffOn ℝ 1 (g k) (regularModel κ ι)) :
    ContDiffOn ℝ 1 (frameVF_m5 β g) (regularModel κ ι) := by
  unfold frameVF_m5
  refine ContDiffOn.add ?_ ?_
  · refine ContDiffOn.sum fun a _ => ?_
    refine ContDiffOn.add ?_ ?_
    · exact (hg (.r a)).smul ((contDiffOn_vfX (ι := ι) a).of_le (by simp))
    · exact (hg (.θ a)).smul ((contDiffOn_vfY β a).of_le (by simp))
  · refine ContDiffOn.sum fun i _ => ?_
    exact (hg (.s i)).smul ((SwarmM2.contDiff_vfS (κ := κ) (ι := ι) i).contDiffOn.of_le (by simp))

lemma divergence_frameVF_eq_frameDiv_m5 (β : κ → ConeAngle)
    {g : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hg : ∀ k, ContDiffOn ℝ 1 (g k) (regularModel κ ι))
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    divergence (frameVF_m5 β g) y = frameDiv β g y := by
  have hgdiff : ∀ k, DifferentiableAt ℝ (g k) y := fun k =>
    ((hg k).contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
  have hFr_diff : ∀ a, DifferentiableAt ℝ
      (fun z : RealConeModel κ ι => g (.r a) z • vfX (ι := ι) a z) y := fun a =>
    (hgdiff (.r a)).smul (differentiableAt_vfX a hy)
  have hFθ_diff : ∀ a, DifferentiableAt ℝ
      (fun z : RealConeModel κ ι => g (.θ a) z • vfY β a z) y := fun a =>
    (hgdiff (.θ a)).smul (differentiableAt_vfY β a hy)
  have hFs_diff : ∀ i, DifferentiableAt ℝ
      (fun z : RealConeModel κ ι => g (.s i) z • vfS (κ := κ) i) y := fun i =>
    (hgdiff (.s i)).smul (differentiableAt_const (vfS (κ := κ) (ι := ι) i))
  have hsum1 : DifferentiableAt ℝ
      (fun z : RealConeModel κ ι => ∑ a : κ,
        (g (.r a) z • vfX (ι := ι) a z + g (.θ a) z • vfY β a z)) y :=
    DifferentiableAt.fun_sum fun a _ => (hFr_diff a).add (hFθ_diff a)
  have hsum2 : DifferentiableAt ℝ
      (fun z : RealConeModel κ ι => ∑ i : ι, g (.s i) z • vfS (κ := κ) i) y :=
    DifferentiableAt.fun_sum fun i _ => hFs_diff i
  unfold frameVF_m5
  rw [divergence_fun_add
      (V := fun z : RealConeModel κ ι => ∑ a : κ,
        (g (.r a) z • vfX (ι := ι) a z + g (.θ a) z • vfY β a z))
      (W := fun z : RealConeModel κ ι => ∑ i : ι, g (.s i) z • vfS (κ := κ) i)
      (fun k => differentiableAt_apply_field _ hsum1 k)
      (fun k => differentiableAt_apply_field _ hsum2 k)]
  rw [divergence_fun_sum Finset.univ
      (fun a z => g (.r a) z • vfX (ι := ι) a z + g (.θ a) z • vfY β a z)
      (fun a _ k => differentiableAt_apply_field _ ((hFr_diff a).add (hFθ_diff a)) k)]
  rw [divergence_fun_sum Finset.univ
      (fun i z => g (.s i) z • vfS (κ := κ) i)
      (fun i _ k => differentiableAt_apply_field _ (hFs_diff i) k)]
  have hterm_a : ∀ a : κ,
      divergence (fun z : RealConeModel κ ι =>
        g (.r a) z • vfX (ι := ι) a z + g (.θ a) z • vfY β a z) y =
      frameD β (.r a) (g (.r a)) y + ‖y.cone a‖⁻¹ * g (.r a) y +
        frameD β (.θ a) (g (.θ a)) y := by
    intro a
    rw [divergence_fun_add
      (fun k => differentiableAt_apply_field _ (hFr_diff a) k)
      (fun k => differentiableAt_apply_field _ (hFθ_diff a) k)]
    rw [divergence_smul_field (hgdiff (.r a))
      (fun k => differentiableAt_apply_field _ (differentiableAt_vfX a hy) k)]
    rw [divergence_smul_field (hgdiff (.θ a))
      (fun k => differentiableAt_apply_field _ (differentiableAt_vfY β a hy) k)]
    rw [divergence_vfX a hy, divergence_vfY β a hy]
    have hdir_r : fderiv ℝ (g (.r a)) y (vfX (ι := ι) a y) =
        frameD β (.r a) (g (.r a)) y :=
      (frameD_eq_dirField_m5 β (.r a) hy (hgdiff (.r a))).symm
    have hdir_θ : fderiv ℝ (g (.θ a)) y (vfY β a y) =
        frameD β (.θ a) (g (.θ a)) y :=
      (frameD_eq_dirField_m5 β (.θ a) hy (hgdiff (.θ a))).symm
    rw [hdir_r, hdir_θ]
    ring
  have hterm_s : ∀ i : ι,
      divergence (fun z : RealConeModel κ ι => g (.s i) z • vfS (κ := κ) i) y =
      frameD β (.s i) (g (.s i)) y := by
    intro i
    rw [divergence_smul_field (hgdiff (.s i))
      (fun k => differentiableAt_apply_field _
        (differentiableAt_const (vfS (κ := κ) (ι := ι) i)) k)]
    have hdivv : divergence (fun _ : RealConeModel κ ι => vfS (κ := κ) i) y = 0 := by
      simpa using congrFun (divergence_vfS (κ := κ) (ι := ι) i) y
    rw [hdivv, mul_zero, zero_add]
    exact (frameD_eq_dirField_m5 β (.s i) hy (hgdiff (.s i))).symm
  simp_rw [hterm_a, hterm_s]
  rfl

lemma norm_frameVF_le_m5 (β : κ → ConeAngle)
    {g : ConeVar κ ι → RealConeModel κ ι → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hb : ∀ k, ∀ y ∈ regularModel κ ι, |g k y| ≤ M)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    ‖frameVF_m5 β g y‖ ≤ (∑ a : κ, (M + M * ((β a).beta)⁻¹)) + ∑ _i : ι, M := by
  unfold frameVF_m5
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, norm_vfX (hy a)]
      have h1 : |g (.r a) y| * 1 ≤ M * 1 :=
        mul_le_mul (hb (.r a) y hy) le_rfl zero_le_one hM0
      simpa using h1
    · rw [norm_smul, Real.norm_eq_abs, norm_vfY β (hy a)]
      exact mul_le_mul (hb (.θ a) y hy) le_rfl (inv_nonneg.mpr (β a).pos.le) hM0
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, norm_vfS]
    have h1 : |g (.s i) y| * 1 ≤ M * 1 :=
      mul_le_mul (hb (.s i) y hy) le_rfl zero_le_one hM0
    simpa using h1

lemma frameVF_eq_zero_m5 (β : κ → ConeAngle)
    {g : ConeVar κ ι → RealConeModel κ ι → ℝ} {R : ℝ}
    (hR : ∀ k y, R < ‖y‖ → g k y = 0) {y : RealConeModel κ ι} (hy : R < ‖y‖) :
    frameVF_m5 β g y = 0 := by
  unfold frameVF_m5
  have h1 : ∀ a : κ, g (.r a) y = 0 := fun a => hR (.r a) y hy
  have h2 : ∀ a : κ, g (.θ a) y = 0 := fun a => hR (.θ a) y hy
  have h3 : ∀ i : ι, g (.s i) y = 0 := fun i => hR (.s i) y hy
  simp [h1, h2, h3]

theorem integral_frameDiv_eq_zero_m5 (β : κ → ConeAngle)
    {g : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hg : ∀ k, ContDiffOn ℝ 1 (g k) (regularModel κ ι))
    (hb : ∃ M : ℝ, ∀ k, ∀ y ∈ regularModel κ ι, |g k y| ≤ M)
    (hs : ∃ R : ℝ, ∀ k y, R < ‖y‖ → g k y = 0) (hi : Integrable (frameDiv β g)) :
    ∫ y, frameDiv β g y = 0 := by
  obtain ⟨M₀, hM₀⟩ := hb
  set M : ℝ := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ k, ∀ y ∈ regularModel κ ι, |g k y| ≤ M := fun k y hy =>
    (hM₀ k y hy).trans (le_max_left _ _)
  obtain ⟨R, hR⟩ := hs
  have hVsmooth : ContDiffOn ℝ 1 (frameVF_m5 β g) (regularModel κ ι) :=
    contDiffOn_frameVF_m5 β hg
  have hVbound : ∃ B : ℝ, ∀ y ∈ regularModel κ ι, ‖frameVF_m5 β g y‖ ≤ B :=
    ⟨(∑ a : κ, (M + M * ((β a).beta)⁻¹)) + ∑ _i : ι, M,
      fun y hy => norm_frameVF_le_m5 β hM0 hM hy⟩
  have hVzero : ∃ R : ℝ, ∀ y, R < ‖y‖ → frameVF_m5 β g y = 0 :=
    ⟨R, fun y hy => frameVF_eq_zero_m5 β hR hy⟩
  have hae : (fun y => divergence (frameVF_m5 β g) y) =ᵐ[volume] frameDiv β g := by
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    exact divergence_frameVF_eq_frameDiv_m5 β hg hy
  have hdiv_int : Integrable (fun y => divergence (frameVF_m5 β g) y) :=
    hi.congr hae.symm
  have hzero : ∫ y, divergence (frameVF_m5 β g) y = 0 :=
    integral_divergence_eq_zero' hVsmooth hVbound hVzero hdiv_int
  calc ∫ y, frameDiv β g y = ∫ y, divergence (frameVF_m5 β g) y :=
        integral_congr_ae hae.symm
    _ = 0 := hzero


end ConicalKahler.Sobolev
