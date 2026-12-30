module

public import ConicalKahler.Schauder.ProductBochnerBase

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev
namespace SwarmM2

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The unit radial field of a cone factor. -/
noncomputable def vfX (a : κ) (y : RealConeModel κ ι) : RealConeModel κ ι :=
  (‖y.cone a‖)⁻¹ • coneIncl a (y.cone a)

/-- The angular velocity field ∂/∂θ of a cone factor, magnitude r. -/
noncomputable def vfR (a : κ) (y : RealConeModel κ ι) : RealConeModel κ ι := rotJ a y

/-- The constant Euclidean coordinate field. -/
noncomputable def vfS (i : ι) : RealConeModel κ ι :=
  EuclideanSpace.single (Sum.inr i) (1 : ℝ)

/-- The field `Y_a = (β_a r_a)⁻¹ ∂_{θ_a}`. -/
noncomputable def vfY (β : κ → ConeAngle) (a : κ) (y : RealConeModel κ ι) :
    RealConeModel κ ι :=
  (((β a).beta * ‖y.cone a‖)⁻¹) • vfR a y

/-- Directional derivative of a scalar function along a vector field. -/
noncomputable def dir (V : RealConeModel κ ι → RealConeModel κ ι)
    (f : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  fderiv ℝ f y (V y)

/-- The vector field attached to a polar coordinate variable. -/
noncomputable def vfOfVar (β : κ → ConeAngle) :
    ConeVar κ ι → RealConeModel κ ι → RealConeModel κ ι
  | .r a => vfX a
  | .θ a => vfR a
  | .s i => fun _ => vfS i

lemma norm_coneIncl (a : κ) (z : ℂ) : ‖coneIncl (ι := ι) a z‖ = ‖z‖ := by
  have h : ‖coneIncl (ι := ι) a z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [RealConeModel.norm_sq_eq]
    have h1 : ∑ b, ‖(coneIncl (ι := ι) a z).cone b‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [cone_coneIncl, hb]
      · simp
    rw [h1, Finset.sum_eq_zero]
    · simp
    · intro i _
      simp [eucl_coneIncl]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma norm_vfX {a : κ} {y : RealConeModel κ ι} (hy : y.cone a ≠ 0) : ‖vfX a y‖ = 1 := by
  have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr hy
  rw [vfX, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), norm_coneIncl]
  field_simp

lemma norm_vfR (a : κ) (y : RealConeModel κ ι) : ‖vfR a y‖ = ‖y.cone a‖ := by
  have h : ‖vfR a y‖ ^ 2 = ‖y.cone a‖ ^ 2 := by
    rw [RealConeModel.norm_sq_eq]
    have h1 : ∑ b, ‖(vfR a y).cone b‖ ^ 2 = ‖y.cone a‖ ^ 2 := by
      rw [Finset.sum_eq_single a]
      · simp [vfR]
      · intro b _ hb
        simp [vfR, cone_rotJ, hb]
      · simp
    rw [h1, Finset.sum_eq_zero]
    · simp
    · intro i _
      simp [vfR, eucl_rotJ]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma norm_vfY (β : κ → ConeAngle) {a : κ} {y : RealConeModel κ ι}
    (hy : y.cone a ≠ 0) : ‖vfY β a y‖ = ((β a).beta)⁻¹ := by
  have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr hy
  have hb : 0 < (β a).beta := (β a).pos
  rw [vfY, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hb hr)), norm_vfR]
  field_simp

lemma norm_vfS (i : ι) : ‖vfS (κ := κ) i‖ = 1 := by
  simp [vfS]

/-- Projection onto the cone factor `a`. -/
noncomputable def coneSel (a : κ) : RealConeModel κ ι →L[ℝ] RealConeModel κ ι :=
  (coneIncl (ι := ι) a).comp (coneProj (ι := ι) a)

@[simp] lemma coneSel_apply (a : κ) (y : RealConeModel κ ι) :
    coneSel a y = coneIncl (ι := ι) a (y.cone a) := rfl

lemma vfX_eq (a : κ) (y : RealConeModel κ ι) :
    vfX a y = (‖y.cone a‖)⁻¹ • coneSel a y := rfl

lemma contDiffOn_vfX (a : κ) : ContDiffOn ℝ ∞ (vfX a) (regularModel κ ι) := by
  have hlin : ContDiffOn ℝ ∞ (coneSel a) (regularModel κ ι) := by
    have h := (coneSel (ι := ι) a : RealConeModel κ ι →L[ℝ] RealConeModel κ ι).contDiff
      (𝕜 := ℝ) (n := ∞)
    exact h.contDiffOn
  have hnorm : ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => ‖y.cone a‖)
      (regularModel κ ι) := by
    have h1 : ContDiff ℝ ∞ (fun y : RealConeModel κ ι => (coneProj (ι := ι) a) y) :=
      (coneProj (ι := ι) a).contDiff
    exact ContDiffOn.norm ℝ h1.contDiffOn (fun y hy => by simpa using hy a)
  have hinv : ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => (‖y.cone a‖)⁻¹)
      (regularModel κ ι) := by
    simpa [Pi.inv_def] using hnorm.inv (fun y hy => norm_ne_zero_iff.mpr (hy a))
  have hvf : (vfX (ι := ι) a : RealConeModel κ ι → RealConeModel κ ι) =
      fun y : RealConeModel κ ι => (‖y.cone a‖)⁻¹ • coneSel (ι := ι) a y := by
    funext y; exact vfX_eq (ι := ι) a y
  rw [hvf]
  exact hinv.smul hlin

lemma contDiffOn_vfY (β : κ → ConeAngle) (a : κ) :
    ContDiffOn ℝ ∞ (vfY β a) (regularModel κ ι) := by
  have hnorm : ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => ‖y.cone a‖)
      (regularModel κ ι) := by
    have h1 : ContDiff ℝ ∞ (fun y : RealConeModel κ ι => (coneProj (ι := ι) a) y) :=
      (coneProj (ι := ι) a).contDiff
    exact ContDiffOn.norm ℝ h1.contDiffOn (fun y hy => by simpa using hy a)
  have hden : ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => (β a).beta * ‖y.cone a‖)
      (regularModel κ ι) := contDiffOn_const.mul hnorm
  have hinv : ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => ((β a).beta * ‖y.cone a‖)⁻¹)
      (regularModel κ ι) := by
    simpa [Pi.inv_def] using hden.inv (fun y hy => by
      exact mul_ne_zero ((β a).pos.ne') (norm_ne_zero_iff.mpr (hy a)))
  have hR : ContDiffOn ℝ ∞ (vfR a) (regularModel κ ι) :=
    ((rotJ (ι := ι) a).contDiff (n := ∞)).contDiffOn
  exact hinv.smul hR

lemma contDiff_vfR (a : κ) : ContDiff ℝ ∞ (vfR (ι := ι) a) :=
  (rotJ (ι := ι) a).contDiff (n := ∞)

lemma contDiff_vfS (i : ι) : ContDiff ℝ ∞ (fun _ : RealConeModel κ ι => vfS (κ := κ) i) :=
  contDiff_const

lemma contDiffOn_vfOfVar (β : κ → ConeAngle) (k : ConeVar κ ι) :
    ContDiffOn ℝ ∞ (vfOfVar (ι := ι) β k) (regularModel κ ι) := by
  cases k with
  | r a => exact contDiffOn_vfX a
  | θ a => exact (contDiff_vfR a).contDiffOn
  | s i => exact (contDiff_vfS i).contDiffOn

lemma differentiableAt_vfOfVar (β : κ → ConeAngle) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (k : ConeVar κ ι) :
    DifferentiableAt ℝ (vfOfVar (ι := ι) β k) y :=
  ((contDiffOn_vfOfVar β k).contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt
    (by simp)

/-- `dir V g` is differentiable at regular points when `g` is `C²`. -/
lemma differentiableAt_dir (β : κ → ConeAngle) {V : RealConeModel κ ι → RealConeModel κ ι}
    {g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hg : ContDiffAt ℝ 2 g y)
    (hV : DifferentiableAt ℝ V y) : DifferentiableAt ℝ (dir V g) y := by
  have hD : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfun : dir V g = fun z => fderiv ℝ g z (V z) := rfl
  rw [hfun]
  exact hD.clm_apply hV

/-- The radial field equals the radial unit vector of the polar angle. -/
lemma vfX_toModel_eq_radialVec {c : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι) (a : κ) :
    vfX a c.toModel = radialVec a (c (.θ a)) := by
  have hr : 0 < c (.r a) := hc a
  have hnorm : ‖polarMap (c (.r a), c (.θ a))‖ = c (.r a) := by
    simp [polarMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
  rw [vfX, PolarPoint.cone_toModel, hnorm, radialVec]
  have hinv : (c (.r a))⁻¹ • coneIncl (ι := ι) a (polarMap (c (.r a), c (.θ a))) =
      coneIncl (ι := ι) a ((c (.r a))⁻¹ • polarMap (c (.r a), c (.θ a))) := by
    exact ((coneIncl (ι := ι) a).map_smul (c (.r a))⁻¹ (polarMap (c (.r a), c (.θ a)))).symm
  rw [hinv]
  congr 1
  simp only [polarMap, Complex.real_smul]
  have hne : (c (.r a) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  congr 1
  rw [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Derivative of `toModel` along one polar coordinate is the corresponding field. -/
lemma hasDerivAt_toModel_update {c : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι)
    (β : κ → ConeAngle) (k : ConeVar κ ι) :
    HasDerivAt (fun t => PolarPoint.toModel (Function.update c k t))
      (vfOfVar (ι := ι) β k c.toModel) (c k) := by
  cases k with
  | r a =>
      have hγ : HasDerivAt (fun t : ℝ => c.toModel + (t - c (.r a)) •
          radialVec a (c (.θ a))) (radialVec a (c (.θ a))) (c (.r a)) := by
        simpa using (((hasDerivAt_id (c (.r a))).sub_const (c (.r a))).smul_const
          (radialVec (ι := ι) a (c (.θ a)))).const_add c.toModel
      have heq : (fun t => PolarPoint.toModel (Function.update c (.r a) t)) =
          fun t : ℝ => c.toModel + (t - c (.r a)) • radialVec a (c (.θ a)) := by
        funext t; rw [toModel_update_r]
      rw [heq, show c (.r a) = c (.r a) from rfl, vfOfVar, vfX_toModel_eq_radialVec hc a]
      exact hγ
  | θ a =>
      have hγ : HasDerivAt (angularCurve c a) (vfR a c.toModel) (c (.θ a)) := by
        have h := hasDerivAt_angularCurve c a (c (.θ a))
        have h' : coneIncl (ι := ι) a (polarMap (c (.r a), c (.θ a)) * Complex.I) =
            rotJ a c.toModel := by
          rw [← rotJ_angularCurve, angularCurve_self]
        simpa [vfR, h'] using h
      have heq : (fun t => PolarPoint.toModel (Function.update c (.θ a) t)) =
          angularCurve c a := by
        funext t; rw [toModel_update_θ]; rfl
      rw [heq]; exact hγ
  | s i =>
      have hγ : HasDerivAt (fun t : ℝ => c.toModel + (t - c (.s i)) •
          (vfS (κ := κ) i : RealConeModel κ ι))
          (vfS (κ := κ) i) (c (.s i)) := by
        simpa using (((hasDerivAt_id (c (.s i))).sub_const (c (.s i))).smul_const
          (vfS (κ := κ) i : RealConeModel κ ι)).const_add c.toModel
      have heq : (fun t => PolarPoint.toModel (Function.update c (.s i) t)) =
          fun t : ℝ => c.toModel + (t - c (.s i)) • (vfS (κ := κ) i : RealConeModel κ ι) := by
        funext t; rw [toModel_update_s]; rfl
      rw [heq]; simpa [vfOfVar] using hγ

/-- First polar coordinate derivative as a directional derivative on the real model. -/
lemma pd_eq_dir (β : κ → ConeAngle) {c : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι)
    {g : RealConeModel κ ι → ℝ} (hg : DifferentiableAt ℝ g c.toModel) (k : ConeVar κ ι) :
    pd k (fun c' => g c'.toModel) c = dir (vfOfVar β k) g c.toModel := by
  unfold pd dir
  have hγ := hasDerivAt_toModel_update hc β k
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt_of_eq (c k) hγ (by simp)
  exact hcomp.deriv

/-- Mixed polar partial derivatives commute on `C²` functions. -/
lemma pd_pd_comm {U : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι} (hU : ContDiffAt ℝ 2 U c)
    (k l : ConeVar κ ι) : pd k (pd l U) c = pd l (pd k U) c := by
  rw [pd_pd_eq_fderiv hU k l, pd_pd_eq_fderiv hU l k]
  have hs := hU.isSymmSndFDerivAt (show minSmoothness ℝ 2 ≤ 2 by simp)
  exact hs.eq (Pi.single l 1) (Pi.single k 1) |>.symm

/-- Second polar derivatives as iterated directional derivatives. -/
lemma pd_pd_eq_dir_dir (β : κ → ConeAngle) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) {g : RealConeModel κ ι → ℝ} (hg : ContDiffAt ℝ 2 g y)
    (k l : ConeVar κ ι) :
    pd k (pd l (fun c => g c.toModel)) (polarOf y) =
      dir (vfOfVar β k) (dir (vfOfVar β l) g) y := by
  set c := polarOf y with hcdef
  have hcP : c ∈ regularPolar κ ι := fun a => polarOf_r_pos hy a
  have hyc : c.toModel = y := polarOf_toModel y
  have hgd : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hcont : ContinuousAt (fun c' : PolarPoint κ ι => c'.toModel) c :=
    (PolarPoint.contDiff_toModel (n := 1)).continuous.continuousAt
  have hgd' : ∀ᶠ c' in 𝓝 c, DifferentiableAt ℝ g c'.toModel := by
    have h1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z := hgd
    have h2 := hcont.tendsto
    rw [hyc] at h2
    exact h2.eventually h1
  have hloc : (pd l (fun c' => g c'.toModel)) =ᶠ[𝓝 c]
      fun c' => (dir (vfOfVar β l) g) c'.toModel := by
    filter_upwards [isOpen_regularPolar.mem_nhds hcP, hgd'] with c' hc' hdiff
    exact pd_eq_dir β hc' hdiff l
  have hupd : Tendsto (fun t : ℝ => Function.update c k t) (𝓝 (c k)) (𝓝 c) := by
    rw [tendsto_pi_nhds]
    intro j
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      change Tendsto (fun t : ℝ => t) (𝓝 (c j)) (𝓝 (c j))
      exact tendsto_id
    · simpa [Function.update_of_ne hj] using tendsto_const_nhds
  have hline : (fun t : ℝ => pd l (fun c' => g c'.toModel) (Function.update c k t))
      =ᶠ[𝓝 (c k)] fun t => (dir (vfOfVar β l) g)
        (PolarPoint.toModel (Function.update c k t)) :=
    hupd.eventually hloc
  have h1 : pd k (pd l (fun c' => g c'.toModel)) c =
      pd k (fun c' => (dir (vfOfVar β l) g) c'.toModel) c := by
    unfold pd
    exact hline.deriv_eq
  rw [h1]
  have hdiff_dir : DifferentiableAt ℝ (dir (vfOfVar β l) g) c.toModel := by
    rw [hyc]
    exact differentiableAt_dir β hg (differentiableAt_vfOfVar β hy l)
  have h2 := pd_eq_dir β hcP hdiff_dir k
  rwa [hyc] at h2

/-- Coordinate vector fields commute as derivations on `C²` functions. -/
lemma dir_dir_comm (β : κ → ConeAngle) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) {g : RealConeModel κ ι → ℝ} (hg : ContDiffAt ℝ 2 g y)
    (k l : ConeVar κ ι) :
    dir (vfOfVar β k) (dir (vfOfVar β l) g) y =
      dir (vfOfVar β l) (dir (vfOfVar β k) g) y := by
  set c := polarOf y with hcdef
  have hcP : c ∈ regularPolar κ ι := fun a => polarOf_r_pos hy a
  have hyc : c.toModel = y := polarOf_toModel y
  have hgc : ContDiffAt ℝ 2 g c.toModel := by rw [hyc]; exact hg
  have hU : ContDiffAt ℝ 2 (fun c' => g c'.toModel) c :=
    hgc.comp c (PolarPoint.contDiff_toModel (n := 2)).contDiffAt
  have h := pd_pd_comm hU k l
  rw [pd_pd_eq_dir_dir β hy hg k l, pd_pd_eq_dir_dir β hy hg l k] at h
  exact h


/-! ### Calculus of the directional derivative `dir` -/

@[simp] lemma dir_zero (V : RealConeModel κ ι → RealConeModel κ ι) (y : RealConeModel κ ι) :
    dir V (0 : RealConeModel κ ι → ℝ) y = 0 := by simp [dir]

@[simp] lemma dir_const (V : RealConeModel κ ι → RealConeModel κ ι) (c : ℝ)
    (y : RealConeModel κ ι) : dir V (fun _ => c) y = 0 := by
  simp [dir]

lemma dir_add {V : RealConeModel κ ι → RealConeModel κ ι} {f g : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    dir V (fun z => f z + g z) y = dir V f y + dir V g y := by
  change fderiv ℝ (f + g) y (V y) = fderiv ℝ f y (V y) + fderiv ℝ g y (V y)
  rw [fderiv_add hf hg]
  rfl

lemma dir_sub {V : RealConeModel κ ι → RealConeModel κ ι} {f g : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    dir V (fun z => f z - g z) y = dir V f y - dir V g y := by
  change fderiv ℝ (f - g) y (V y) = fderiv ℝ f y (V y) - fderiv ℝ g y (V y)
  rw [fderiv_sub hf hg]
  rfl

lemma dir_const_mul {V : RealConeModel κ ι → RealConeModel κ ι} {f : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (c : ℝ) (hf : DifferentiableAt ℝ f y) :
    dir V (fun z => c * f z) y = c * dir V f y := by
  have h : (fun z => c * f z) = c • f := rfl
  rw [h, dir, fderiv_const_smul hf]
  rfl

lemma dir_mul {V : RealConeModel κ ι → RealConeModel κ ι} {f g : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    dir V (fun z => f z * g z) y = f y * dir V g y + g y * dir V f y := by
  change fderiv ℝ (f * g) y (V y) = f y * fderiv ℝ g y (V y) + g y * fderiv ℝ f y (V y)
  rw [fderiv_mul hf hg]
  simp [add_apply, smul_eq_mul]

lemma dir_neg {V : RealConeModel κ ι → RealConeModel κ ι} {f : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hf : DifferentiableAt ℝ f y) :
    dir V (fun z => -f z) y = -dir V f y := by
  change fderiv ℝ (-f) y (V y) = -fderiv ℝ f y (V y)
  rw [fderiv_neg]
  rfl

lemma dir_congr_eventually {V : RealConeModel κ ι → RealConeModel κ ι}
    {f g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (h : f =ᶠ[𝓝 y] g) : dir V f y = dir V g y := by
  simp only [dir]
  rw [h.fderiv_eq]

/-- `dir` only sees the value of the field at the point. -/
lemma dir_congr_field {V W : RealConeModel κ ι → RealConeModel κ ι}
    {f : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (h : V y = W y) :
    dir V f y = dir W f y := by
  simp [dir, h]

/-! ### Smoothness of `dir` -/


lemma contDiffAt_dir_of (β : κ → ConeAngle) {g : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} {n : ℕ} (hg : ContDiffAt ℝ (n + 1) g y)
    (k : ConeVar κ ι) (hy : y ∈ regularModel κ ι) :
    ContDiffAt ℝ n (dir (vfOfVar β k) g) y := by
  have hD : ContDiffAt ℝ n (fderiv ℝ g) y := hg.fderiv_right (by simp)
  have hV : ContDiffAt ℝ n (vfOfVar (ι := ι) β k) y :=
    ((contDiffOn_vfOfVar β k).contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by simp)
  have h := hD.clm_apply hV
  unfold dir
  exact h

lemma dir_inv {V : RealConeModel κ ι → RealConeModel κ ι} {f : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hf : DifferentiableAt ℝ f y) (hf0 : f y ≠ 0) :
    dir V (fun z => (f z)⁻¹) y = - ((f y) ^ 2)⁻¹ * dir V f y := by
  have hcomp := (hasFDerivAt_inv (𝕜 := ℝ) (x := f y) hf0).comp y hf.hasFDerivAt
  have h' : HasFDerivAt (fun z => (f z)⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℝ (-((f y) ^ 2)⁻¹) ∘SL fderiv ℝ f y) y := by
    simpa only [Function.comp_def] using hcomp
  unfold dir
  rw [h'.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  ring

@[simp] lemma cone_vfX_self (a : κ) (y : RealConeModel κ ι) :
    (vfX a y).cone a = (‖y.cone a‖)⁻¹ • y.cone a := by
  rw [vfX]
  simp only [cone_smul, cone_coneIncl]
  simp [Complex.real_smul]

@[simp] lemma cone_vfX_of_ne {a b : κ} (h : b ≠ a) (y : RealConeModel κ ι) :
    (vfX a y).cone b = 0 := by
  rw [vfX]
  simp [cone_smul, cone_coneIncl, h]

@[simp] lemma eucl_vfX (a : κ) (y : RealConeModel κ ι) (i : ι) : (vfX a y).eucl i = 0 := by
  rw [vfX]
  simp [eucl_smul, eucl_coneIncl]

@[simp] lemma cone_vfY_self (β : κ → ConeAngle) (a : κ) (y : RealConeModel κ ι) :
    (vfY β a y).cone a =
      (((β a).beta * ‖y.cone a‖)⁻¹) • (Complex.I * y.cone a) := by
  rw [vfY, vfR]
  simp only [smul_smul, cone_smul, cone_rotJ]
  simp [Complex.real_smul, smul_smul]

@[simp] lemma cone_vfY_of_ne (β : κ → ConeAngle) {a b : κ} (h : b ≠ a)
    (y : RealConeModel κ ι) : (vfY β a y).cone b = 0 := by
  rw [vfY, vfR]
  simp [cone_smul, cone_rotJ, h]

@[simp] lemma eucl_vfY (β : κ → ConeAngle) (a : κ) (y : RealConeModel κ ι) (i : ι) :
    (vfY β a y).eucl i = 0 := by
  rw [vfY, vfR]
  simp [eucl_smul, eucl_rotJ]

@[simp] lemma cone_vfS (a : κ) (i : ι) : (vfS (κ := κ) i).cone a = 0 := by
  apply Complex.ext <;> simp [vfS, cone]

@[simp] lemma eucl_vfS (i j : ι) :
    (vfS (κ := κ) i).eucl j = if j = i then 1 else 0 := by
  simp [vfS, eucl, eq_comm]

@[simp] lemma cone_vfR_self (a : κ) (y : RealConeModel κ ι) :
    (vfR a y).cone a = Complex.I * y.cone a := by
  simp [vfR]

lemma inner_cone_rotJ_self (a : κ) (y : RealConeModel κ ι) :
    ⟪y.cone a, (vfR a y).cone a⟫_ℝ = 0 := by
  rw [cone_vfR_self, Complex.inner]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im]
  ring

/-! ### The radius functions and their derivatives -/

/-- The derivative of the norm on an inner product space away from `0`. -/
lemma hasFDerivAt_norm_of_ne' {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x : F} (hx : x ≠ 0) :
    HasFDerivAt (fun y : F => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt hx2
  have he : (fun y : F => √(‖y‖ ^ 2)) = fun y => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [he, Real.sqrt_sq (norm_nonneg x)] at h2
  convert h2 using 1
  ext v
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp

lemma fderiv_norm_coneProj (a : κ) {y : RealConeModel κ ι} (hy : y.cone a ≠ 0)
    (w : RealConeModel κ ι) :
    fderiv ℝ (fun z : RealConeModel κ ι => ‖z.cone a‖) y w =
      (‖y.cone a‖)⁻¹ * ⟪y.cone a, w.cone a⟫_ℝ := by
  have hnorm := hasFDerivAt_norm_of_ne' (F := ℂ) hy
  have hcomp : HasFDerivAt ((fun z : ℂ => ‖z‖) ∘ fun z : RealConeModel κ ι =>
      (coneProj (ι := ι) a) z)
      (((‖y.cone a‖)⁻¹ • innerSL ℝ (y.cone a)).comp (coneProj (ι := ι) a)) y :=
    hnorm.comp y (coneProj (ι := ι) a).hasFDerivAt
  have h2 : (fun z : RealConeModel κ ι => ‖z.cone a‖) =
      (fun z : ℂ => ‖z‖) ∘ fun z : RealConeModel κ ι => (coneProj (ι := ι) a) z := rfl
  rw [h2, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul]
  rfl

lemma fderiv_norm_coneProj' (a : κ) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (w : RealConeModel κ ι) :
    fderiv ℝ (fun z : RealConeModel κ ι => ‖z.cone a‖) y w =
      (‖y.cone a‖)⁻¹ * ⟪y.cone a, w.cone a⟫_ℝ :=
  fderiv_norm_coneProj a (hy a) w

lemma dir_r_eq (a : κ) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (V : RealConeModel κ ι → RealConeModel κ ι) :
    dir V (fun z => ‖z.cone a‖) y = (‖y.cone a‖)⁻¹ * ⟪y.cone a, (V y).cone a⟫_ℝ :=
  fderiv_norm_coneProj' a hy (V y)

lemma dir_r_X (a : κ) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    dir (vfX a) (fun z => ‖z.cone a‖) y = 1 := by
  rw [dir_r_eq a hy]
  rw [cone_vfX_self, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr (hy a)
  field_simp

lemma dir_r_R (a : κ) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    dir (vfR a) (fun z => ‖z.cone a‖) y = 0 := by
  rw [dir_r_eq a hy, inner_cone_rotJ_self]
  simp

lemma dir_r_Y (β : κ → ConeAngle) (a : κ) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    dir (vfY β a) (fun z => ‖z.cone a‖) y = 0 := by
  rw [dir_r_eq a hy, cone_vfY_self]
  have hin : ⟪y.cone a, Complex.I * y.cone a⟫_ℝ = 0 := by
    simpa [vfR] using inner_cone_rotJ_self a y
  rw [real_inner_smul_right, hin]
  simp

lemma dir_r_S (β : κ → ConeAngle) (a : κ) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (i : ι) :
    dir (fun _ : RealConeModel κ ι => vfS (κ := κ) i) (fun z => ‖z.cone a‖) y = 0 := by
  rw [dir_r_eq a hy, cone_vfS]
  simp

lemma dir_eq_smul_dir_of_field_eq_smul {V W : RealConeModel κ ι → RealConeModel κ ι}
    {c : RealConeModel κ ι → ℝ} {g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (h : ∀ z, V z = c z • W z) :
    dir V g y = c y * dir W g y := by
  simp only [dir, h y]
  rw [map_smul]
  rfl

/-- `Y = (β r)⁻¹ R`. -/
lemma vfY_eq_smul_vfR (β : κ → ConeAngle) (a : κ) (y : RealConeModel κ ι) :
    vfY β a y = (((β a).beta * ‖y.cone a‖)⁻¹) • vfR a y := rfl

/-- `R = (β r) Y`. -/
lemma vfR_eq_smul_vfY (β : κ → ConeAngle) (a : κ) {y : RealConeModel κ ι}
    (hy : y.cone a ≠ 0) :
    vfR a y = ((β a).beta * ‖y.cone a‖) • vfY β a y := by
  rw [vfY, smul_smul]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr : ‖y.cone a‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [mul_inv_cancel₀ (mul_ne_zero hb hr), one_smul]

lemma dir_R_eq_mul_dir_Y (β : κ → ConeAngle) (a : κ) {g : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    dir (vfR a) g y = ((β a).beta * ‖y.cone a‖) * dir (vfY β a) g y := by
  rw [dir, vfR_eq_smul_vfY β a (hy a), map_smul, dir, smul_eq_mul]

lemma dir_Y_eq_mul_dir_R (β : κ → ConeAngle) (a : κ) {g : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} :
    dir (vfY β a) g y = (((β a).beta * ‖y.cone a‖)⁻¹) * dir (vfR a) g y := by
  rw [dir, vfY_eq_smul_vfR β a y, map_smul, dir, smul_eq_mul]

lemma dir_X_r_inv (a : κ) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    dir (vfX a) (fun z => (‖z.cone a‖)⁻¹) y = - ((‖y.cone a‖) ^ 2)⁻¹ := by
  have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr (hy a)
  have hdiff : DifferentiableAt ℝ (fun z : RealConeModel κ ι => ‖z.cone a‖) y :=
    ((coneProj (ι := ι) a).differentiableAt.norm ℝ (hy a))
  rw [dir_inv (V := vfX a) (f := fun z => ‖z.cone a‖) hdiff
    (ne_of_gt hr), dir_r_X a hy]
  ring

lemma dir_R_r_inv (a : κ) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    dir (vfR a) (fun z => (‖z.cone a‖)⁻¹) y = 0 := by
  have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr (hy a)
  have hdiff : DifferentiableAt ℝ (fun z : RealConeModel κ ι => ‖z.cone a‖) y :=
    ((coneProj (ι := ι) a).differentiableAt.norm ℝ (hy a))
  rw [dir_inv (V := vfR a) (f := fun z => ‖z.cone a‖) hdiff
    (ne_of_gt hr), dir_r_R a hy]
  ring

lemma dir_S_r_inv (β : κ → ConeAngle) (a : κ) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (i : ι) :
    dir (fun _ : RealConeModel κ ι => vfS (κ := κ) i) (fun z => (‖z.cone a‖)⁻¹) y = 0 := by
  have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr (hy a)
  have hdiff : DifferentiableAt ℝ (fun z : RealConeModel κ ι => ‖z.cone a‖) y :=
    ((coneProj (ι := ι) a).differentiableAt.norm ℝ (hy a))
  rw [dir_inv (V := fun _ : RealConeModel κ ι => vfS (κ := κ) i)
    (f := fun z => ‖z.cone a‖) hdiff
    (ne_of_gt hr), dir_r_S β a hy i]
  ring



/-! ### Basic second-derivative identities for a single cone factor -/

lemma differentiableAt_r (a : κ) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    DifferentiableAt ℝ (fun z : RealConeModel κ ι => ‖z.cone a‖) y :=
  ((coneProj (ι := ι) a).differentiableAt.norm ℝ (hy a))

lemma differentiableAt_dir_Y (β : κ → ConeAngle) (a : κ) {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    DifferentiableAt ℝ (dir (vfY β a) v) y := by
  have hD : DifferentiableAt ℝ (fderiv ℝ v) y :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hY : DifferentiableAt ℝ (vfY β a) y :=
    ((contDiffOn_vfY β a).contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt
      (by simp)
  exact hD.clm_apply hY

lemma differentiableAt_dir_X (β : κ → ConeAngle) (a : κ) {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    DifferentiableAt ℝ (dir (vfX a) v) y := by
  have hD : DifferentiableAt ℝ (fderiv ℝ v) y :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hX : DifferentiableAt ℝ (vfX a) y :=
    ((contDiffOn_vfX a).contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt
      (by simp)
  exact hD.clm_apply hX

/-- Expanding `X_a` applied to `dir R_a v = (β_a r_a) dir Y_a v`. -/
lemma dir_X_dir_R (β : κ → ConeAngle) (a : κ) {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    dir (vfX a) (dir (vfR a) v) y =
      (β a).beta * dir (vfY β a) v y +
        (β a).beta * ‖y.cone a‖ * dir (vfX a) (dir (vfY β a) v) y := by
  have hloc : (dir (vfR a) v) =ᶠ[𝓝 y]
      fun z => ((β a).beta * ‖z.cone a‖) * dir (vfY β a) v z := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    exact dir_R_eq_mul_dir_Y β a hz
  rw [dir_congr_eventually hloc]
  have hr : DifferentiableAt ℝ (fun z : RealConeModel κ ι => (β a).beta * ‖z.cone a‖) y :=
    (differentiableAt_r a hy).const_mul (β a).beta
  have hq : DifferentiableAt ℝ (dir (vfY β a) v) y := differentiableAt_dir_Y β a hv hy
  rw [dir_mul hr hq, dir_const_mul (β a).beta (differentiableAt_r a hy), dir_r_X a hy]
  ring

/-- The mixed identity `X_a(Y_a v) = Y_a(X_a v) - (Y_a v)/r_a`. -/
lemma dir_X_dir_Y_eq (β : κ → ConeAngle) (a : κ) {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    dir (vfX a) (dir (vfY β a) v) y =
      dir (vfY β a) (dir (vfX a) v) y -
        (‖y.cone a‖)⁻¹ * dir (vfY β a) v y := by
  have hcomm := dir_dir_comm (β := β) hy hv (ConeVar.θ a) (ConeVar.r a)
  simp only [vfOfVar] at hcomm
  have hR : dir (vfR a) (dir (vfX a) v) y =
      ((β a).beta * ‖y.cone a‖) * dir (vfY β a) (dir (vfX a) v) y :=
    dir_R_eq_mul_dir_Y β a hy
  have hX := dir_X_dir_R β a hv hy
  have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr (hy a)
  have hb : 0 < (β a).beta := (β a).pos
  -- hcomm : dir R (dir X v) = dir X (dir R v)
  rw [hR, hX] at hcomm
  have hbne : (β a).beta ≠ 0 := hb.ne'
  have hrne : ‖y.cone a‖ ≠ 0 := hr.ne'
  have hcomm' : (β a).beta * ‖y.cone a‖ * dir (vfY β a) (dir (vfX a) v) y =
      (β a).beta * dir (vfY β a) v y +
        (β a).beta * ‖y.cone a‖ * dir (vfX a) (dir (vfY β a) v) y := hcomm
  have h3 : dir (vfY β a) (dir (vfX a) v) y =
      dir (vfX a) (dir (vfY β a) v) y + (‖y.cone a‖)⁻¹ * dir (vfY β a) v y := by
    have h4 : (β a).beta * ‖y.cone a‖ * dir (vfY β a) (dir (vfX a) v) y =
        (β a).beta * ‖y.cone a‖ *
          (dir (vfX a) (dir (vfY β a) v) y + (‖y.cone a‖)⁻¹ * dir (vfY β a) v y) := by
      rw [hcomm']; field_simp [hbne, hrne]; ring
    exact mul_left_cancel₀ (mul_ne_zero hbne hrne) h4
  linarith [h3]

/-- `dir R_a (dir R_a v) = (β_a r_a)^2 dir Y_a (dir Y_a v)`. -/
lemma dir_R_dir_R (β : κ → ConeAngle) (a : κ) {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    dir (vfR a) (dir (vfR a) v) y =
      ((β a).beta * ‖y.cone a‖) ^ 2 * dir (vfY β a) (dir (vfY β a) v) y := by
  -- first replace the inner `dir R v` by `(β r) * dir Y v` near y
  have hloc : (dir (vfR a) v) =ᶠ[𝓝 y]
      fun z => ((β a).beta * ‖z.cone a‖) * dir (vfY β a) v z := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    exact dir_R_eq_mul_dir_Y β a hz
  rw [dir_congr_eventually hloc]
  -- outer `dir R` is a scalar multiple of `dir Y` at y
  rw [dir_R_eq_mul_dir_Y β a hy]
  have hr : DifferentiableAt ℝ (fun z : RealConeModel κ ι => (β a).beta * ‖z.cone a‖) y :=
    (differentiableAt_r a hy).const_mul (β a).beta
  have hq : DifferentiableAt ℝ (dir (vfY β a) v) y := differentiableAt_dir_Y β a hv hy
  rw [dir_mul hr hq, dir_const_mul (β a).beta (differentiableAt_r a hy), dir_r_Y β a hy]
  ring

/-- The cone Laplacian of `D2Op.lap a` in terms of the fields `X_a, Y_a`. -/
lemma lap_eval_eq (β : κ → ConeAngle) (a : κ) {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    (D2Op.lap (β := β) (ι := ι) a).eval v y =
      dir (vfX a) (dir (vfX a) v) y + (‖y.cone a‖)⁻¹ * dir (vfX a) v y +
        dir (vfY β a) (dir (vfY β a) v) y := by
  have hcP : polarOf y ∈ regularPolar κ ι := fun b => polarOf_r_pos hy b
  have hdiffv : DifferentiableAt ℝ v (polarOf y).toModel := by
    rw [polarOf_toModel y]; exact hv.differentiableAt (by norm_num)
  have hrr := pd_pd_eq_dir_dir β hy hv (ConeVar.r a) (ConeVar.r a)
  have htt := pd_pd_eq_dir_dir β hy hv (ConeVar.θ a) (ConeVar.θ a)
  simp only [vfOfVar] at hrr htt
  unfold D2Op.eval
  rw [D2Op.apply]
  dsimp only [coneLaplacian]
  rw [hrr, pd_eq_dir β hcP hdiffv (.r a), htt]
  rw [polarOf_toModel y]
  simp only [polarOf, vfOfVar]
  have hRR := dir_R_dir_R β a hv hy
  rw [hRR]
  have hr : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hc : (β a).beta * ‖y.cone a‖ ≠ 0 := mul_ne_zero hb hr
  field_simp [hc]

/-- Euclidean diagonal operator `ss i i` equals `S_i²`. -/
lemma ss_eval_eq (β : κ → ConeAngle) (i : ι) {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    (D2Op.ss (β := β) (ι := ι) i i).eval v y =
      dir (vfOfVar β (.s i)) (dir (vfOfVar β (.s i)) v) y := by
  have h := pd_pd_eq_dir_dir β hy hv (ConeVar.s i) (ConeVar.s i)
  simpa [D2Op.eval, D2Op.apply, vfOfVar] using h


/-! ### Divergence: linearity, product rule, and the cone fields -/

lemma divergence_vfS (i : ι) :
    divergence (fun _ : RealConeModel κ ι => vfS (κ := κ) i) = fun _ => 0 := by
  funext y
  classical
  unfold divergence
  apply Finset.sum_eq_zero
  intro k _
  have hconst : (fun z : RealConeModel κ ι => vfS (κ := κ) i k) = fun _ => vfS (κ := κ) i k := rfl
  rw [hconst, fderiv_const_apply]
  simp

lemma divergence_vfR (a : κ) :
    divergence (vfR (ι := ι) a) = fun _ => 0 := by
  funext y
  unfold divergence
  apply Finset.sum_eq_zero
  intro k _
  have hlin : HasFDerivAt (fun z : RealConeModel κ ι => (vfR a z) k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (rotJ (ι := ι) a)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (rotJ (ι := ι) a)).hasFDerivAt
  rw [hlin.fderiv]
  change (rotJ (ι := ι) a (EuclideanSpace.single k 1)) k = 0
  exact rotJ_single_apply a k

lemma differentiableAt_apply_field (V : RealConeModel κ ι → RealConeModel κ ι)
    {y : RealConeModel κ ι} (hV : DifferentiableAt ℝ V y) (k : RealConeIndex κ ι) :
    DifferentiableAt ℝ (fun z => V z k) y :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp y hV

lemma divergence_fun_add {V W : RealConeModel κ ι → RealConeModel κ ι}
    {y : RealConeModel κ ι}
    (hV : ∀ k, DifferentiableAt ℝ (fun z => V z k) y)
    (hW : ∀ k, DifferentiableAt ℝ (fun z => W z k) y) :
    divergence (fun z => V z + W z) y = divergence V y + divergence W y := by
  unfold divergence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcomp : (fun z : RealConeModel κ ι => (V z + W z) k) =
      fun z => V z k + W z k := by funext z; rw [PiLp.add_apply]
  rw [hcomp, fderiv_fun_add (hV k) (hW k)]
  rfl

lemma divergence_fun_sub {V W : RealConeModel κ ι → RealConeModel κ ι}
    {y : RealConeModel κ ι}
    (hV : ∀ k, DifferentiableAt ℝ (fun z => V z k) y)
    (hW : ∀ k, DifferentiableAt ℝ (fun z => W z k) y) :
    divergence (fun z => V z - W z) y = divergence V y - divergence W y := by
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcomp : (fun z : RealConeModel κ ι => (V z - W z) k) =
      fun z => V z k - W z k := by funext z; rw [PiLp.sub_apply]
  rw [hcomp, fderiv_fun_sub (hV k) (hW k)]
  rfl

lemma divergence_fun_sum {α : Type*} (s : Finset α) (F : α → RealConeModel κ ι → RealConeModel κ ι)
    {y : RealConeModel κ ι}
    (hF : ∀ a ∈ s, ∀ k, DifferentiableAt ℝ (fun z => F a z k) y) :
    divergence (fun z => ∑ a ∈ s, F a z) y = ∑ a ∈ s, divergence (F a) y := by
  classical
  unfold divergence
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcomp : (fun z : RealConeModel κ ι => (∑ b ∈ s, F b z) k) =
      fun z => ∑ b ∈ s, F b z k := by
    funext z
    exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) k) (fun b => F b z) s
  rw [hcomp, fderiv_fun_sum (fun b hb => hF b hb k), ContinuousLinearMap.sum_apply]

lemma divergence_const_smul_field {c : ℝ} {V : RealConeModel κ ι → RealConeModel κ ι}
    {y : RealConeModel κ ι}
    (hV : ∀ k, DifferentiableAt ℝ (fun z => V z k) y) :
    divergence (fun z => c • V z) y = c * divergence V y := by
  unfold divergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcomp : (fun z : RealConeModel κ ι => (c • V z) k) = fun z => c * V z k := by
    funext z; rw [PiLp.smul_apply, smul_eq_mul]
  rw [hcomp, fderiv_const_mul (hV k)]
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul]

lemma divergence_smul_field {f : RealConeModel κ ι → ℝ}
    {V : RealConeModel κ ι → RealConeModel κ ι} {y : RealConeModel κ ι}
    (hf : DifferentiableAt ℝ f y)
    (hV : ∀ k, DifferentiableAt ℝ (fun z => V z k) y) :
    divergence (fun z => f z • V z) y =
      f y * divergence V y + fderiv ℝ f y (V y) := by
  unfold divergence
  let L := fderiv ℝ f y
  have hsum : (∑ k, V y k * L (EuclideanSpace.single k 1)) = L (V y) := by
    have h := sum_fderiv_mul_apply L (V y)
    calc (∑ k, V y k * L (EuclideanSpace.single k 1))
        = ∑ k, L (EuclideanSpace.single k 1) * V y k := by
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = L (V y) := h
  have hterm : ∀ k, fderiv ℝ (fun z : RealConeModel κ ι => (f z • V z) k) y
      (EuclideanSpace.single k 1) =
      f y * fderiv ℝ (fun z : RealConeModel κ ι => V z k) y (EuclideanSpace.single k 1) +
        V y k * L (EuclideanSpace.single k 1) := by
    intro k
    have hcomp : (fun z : RealConeModel κ ι => (f z • V z) k) =
        fun z => f z * V z k := by
      funext z; rw [PiLp.smul_apply, smul_eq_mul]
    have hfun : (fun z : RealConeModel κ ι => f z * V z k) =
        f * (fun z => V z k) := rfl
    rw [hcomp, hfun, fderiv_mul hf (hV k)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Pi.mul_apply]
    ring
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]


lemma cone_coneSel_self (a : κ) (y : RealConeModel κ ι) :
    (coneSel a y).cone a = y.cone a := by
  simp [coneSel]

lemma cone_coneSel_of_ne {a b : κ} (h : b ≠ a) (y : RealConeModel κ ι) :
    (coneSel a y).cone b = 0 := by
  simp [coneSel, h]

lemma eucl_coneSel (a : κ) (y : RealConeModel κ ι) (i : ι) : (coneSel a y).eucl i = 0 := by
  simp [coneSel]

lemma coneSel_single_inl_self (a : κ) (i : Fin 2) :
    coneSel (ι := ι) a (EuclideanSpace.single (Sum.inl (i, a)) (1 : ℝ)) =
      EuclideanSpace.single (Sum.inl (i, a)) (1 : ℝ) := by
  apply RealConeModel.ext_cone_eucl
  · intro c
    by_cases hc : c = a
    · subst c
      rw [cone_coneSel_self]
    · rw [cone_coneSel_of_ne hc]
      have h : RealConeModel.cone (κ := κ) (ι := ι) (EuclideanSpace.single (Sum.inl (i, a)) (1 : ℝ)) c = 0 := by
        rw [cone_single_inl]
        simp [Ne.symm hc]
      rw [h]
  · intro j
    change (coneSel (ι := ι) a (EuclideanSpace.single (Sum.inl (i, a)) (1 : ℝ))).eucl j =
      RealConeModel.eucl (EuclideanSpace.single (Sum.inl (i, a)) (1 : ℝ)) j
    rw [eucl_coneSel, eucl_single_inl]

lemma coneSel_single_inl_of_ne {a b : κ} (h : b ≠ a) (i : Fin 2) :
    coneSel (ι := ι) a (EuclideanSpace.single (Sum.inl (i, b)) (1 : ℝ)) = 0 := by
  apply RealConeModel.ext_cone_eucl
  · intro c
    by_cases hc : c = a
    · subst c
      rw [cone_coneSel_self]
      have h0 : RealConeModel.cone (κ := κ) (ι := ι) (EuclideanSpace.single (Sum.inl (i, b)) (1 : ℝ)) a = 0 := by
        rw [cone_single_inl]
        simp [h]
      rw [h0]
      simp [cone_zero]
    · rw [cone_coneSel_of_ne hc]
      simp [cone_zero]
  · intro j
    change (coneSel (ι := ι) a (EuclideanSpace.single (Sum.inl (i, b)) (1 : ℝ))).eucl j =
      RealConeModel.eucl (0 : RealConeModel κ ι) j
    rw [eucl_coneSel]
    simp [RealConeModel.eucl]

lemma coneSel_single_inr (a : κ) (i : ι) :
    coneSel (ι := ι) a (EuclideanSpace.single (Sum.inr i) (1 : ℝ)) = 0 := by
  apply RealConeModel.ext_cone_eucl
  · intro c
    by_cases hc : c = a
    · subst c
      rw [cone_coneSel_self]
      have h0 : RealConeModel.cone (κ := κ) (ι := ι) (EuclideanSpace.single (Sum.inr i) (1 : ℝ)) a = 0 := by
        rw [cone_single_inr]
      rw [h0]
      simp [cone_zero]
    · rw [cone_coneSel_of_ne hc]
      simp [cone_zero]
  · intro j
    rw [eucl_coneSel]
    simp [RealConeModel.eucl]

lemma eval_coneSel_single_inl_self (a : κ) (i : Fin 2) :
    (coneSel (ι := ι) a (EuclideanSpace.single (Sum.inl (i, a)) (1 : ℝ)) :
        RealConeModel κ ι) (Sum.inl (i, a)) = 1 := by
  rw [coneSel_single_inl_self]
  simp

lemma eval_coneSel_single_inl_of_ne {a b : κ} (h : b ≠ a) (i : Fin 2) :
    (coneSel (ι := ι) a (EuclideanSpace.single (Sum.inl (i, b)) (1 : ℝ)) :
        RealConeModel κ ι) (Sum.inl (i, b)) = 0 := by
  rw [coneSel_single_inl_of_ne h]
  simp

lemma eval_coneSel_single_inr (a : κ) (i : ι) :
    (coneSel (ι := ι) a (EuclideanSpace.single (Sum.inr i) (1 : ℝ)) :
        RealConeModel κ ι) (Sum.inr i) = 0 := by
  rw [coneSel_single_inr]
  simp

lemma divergence_coneSel (a : κ) :
    divergence (coneSel (ι := ι) a) = fun _ => 2 := by
  funext y
  unfold divergence
  have hterm : ∀ k : RealConeIndex κ ι,
      fderiv ℝ (fun z : RealConeModel κ ι => (coneSel a z) k) y
        (EuclideanSpace.single k 1) = (coneSel a (EuclideanSpace.single k 1)) k := by
    intro k
    have hlin : HasFDerivAt (fun z : RealConeModel κ ι => (coneSel a z) k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (coneSel a)) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (coneSel a)).hasFDerivAt
    rw [hlin.fderiv]
    rfl
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinner : ∀ x : Fin 2, (∑ b : κ,
      (coneSel (ι := ι) a (EuclideanSpace.single (Sum.inl (x, b)) (1 : ℝ)) :
        RealConeModel κ ι) (Sum.inl (x, b))) = 1 := by
    intro x
    rw [Finset.sum_eq_single a]
    · exact eval_coneSel_single_inl_self (ι := ι) a x
    · intro b _ hb
      exact eval_coneSel_single_inl_of_ne (ι := ι) hb x
    · simp
  have h1 : (∑ x : Fin 2, ∑ b : κ,
      (coneSel (ι := ι) a (EuclideanSpace.single (Sum.inl (x, b)) (1 : ℝ)) :
        RealConeModel κ ι) (Sum.inl (x, b))) = 2 := by
    rw [Fin.sum_univ_two, hinner 0, hinner 1]
    norm_num
  have h2 : (∑ i : ι,
      (coneSel (ι := ι) a (EuclideanSpace.single (Sum.inr i) (1 : ℝ)) :
        RealConeModel κ ι) (Sum.inr i)) = 0 :=
    Finset.sum_eq_zero fun i _ => eval_coneSel_single_inr (ι := ι) a i
  rw [h1, h2]
  norm_num

lemma dir_coneSel_r (a : κ) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    dir (coneSel (ι := ι) a) (fun z => ‖z.cone a‖) y = ‖y.cone a‖ := by
  rw [dir_r_eq a hy, cone_coneSel_self, real_inner_self_eq_norm_sq]
  have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr (hy a)
  field_simp

lemma divergence_vfX (a : κ) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    divergence (vfX a) y = (‖y.cone a‖)⁻¹ := by
  have hfun : (vfX (ι := ι) a : RealConeModel κ ι → RealConeModel κ ι) =
      fun z => (‖z.cone a‖)⁻¹ • coneSel (ι := ι) a z := by
    funext z; exact vfX_eq (ι := ι) a z
  rw [hfun]
  have hf : DifferentiableAt ℝ (fun z : RealConeModel κ ι => (‖z.cone a‖)⁻¹) y := by
    have hr : DifferentiableAt ℝ (fun z : RealConeModel κ ι => ‖z.cone a‖) y := differentiableAt_r a hy
    exact hr.inv (norm_ne_zero_iff.mpr (hy a))
  have hV : ∀ k, DifferentiableAt ℝ (fun z => (coneSel (ι := ι) a z) k) y := fun k =>
    differentiableAt_apply_field (coneSel (ι := ι) a) (coneSel a).differentiableAt k
  rw [divergence_smul_field hf hV]
  have hdiv : divergence (coneSel (ι := ι) a) y = 2 := by
    simpa using congrFun (divergence_coneSel (ι := ι) a) y
  rw [hdiv]
  change ‖y.cone a‖⁻¹ * 2 + dir (coneSel (ι := ι) a) (fun z => (‖z.cone a‖)⁻¹) y =
    (‖y.cone a‖)⁻¹
  rw [dir_inv (V := coneSel (ι := ι) a) (f := fun z => ‖z.cone a‖)
      (differentiableAt_r a hy) (norm_ne_zero_iff.mpr (hy a)), dir_coneSel_r a hy]
  have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr (hy a)
  field_simp
  norm_num

lemma dir_R_r_inv_const (β : κ → ConeAngle) (a : κ) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    dir (vfR a) (fun z => ((β a).beta * ‖z.cone a‖)⁻¹) y = 0 := by
  have hfun : (fun z : RealConeModel κ ι => ((β a).beta * ‖z.cone a‖)⁻¹) =
      fun z => ((β a).beta * ‖z.cone a‖)⁻¹ := rfl
  have hdiff : DifferentiableAt ℝ (fun z : RealConeModel κ ι => (β a).beta * ‖z.cone a‖) y :=
    (differentiableAt_r a hy).const_mul (β a).beta
  have hne : (β a).beta * ‖y.cone a‖ ≠ 0 :=
    mul_ne_zero (β a).pos.ne' (norm_ne_zero_iff.mpr (hy a))
  -- derivative of constant multiple times r inverse
  have hprod : (fun z : RealConeModel κ ι => ((β a).beta * ‖z.cone a‖)⁻¹) =
      fun z => ((β a).beta)⁻¹ * (‖z.cone a‖)⁻¹ := by
    funext z
    rw [mul_inv]
  have hdiff_inv : DifferentiableAt ℝ (fun z : RealConeModel κ ι => (‖z.cone a‖)⁻¹) y :=
    (differentiableAt_r a hy).inv (norm_ne_zero_iff.mpr (hy a))
  rw [hprod, dir_const_mul (V := vfR a) (f := fun z => (‖z.cone a‖)⁻¹)
    ((β a).beta)⁻¹ hdiff_inv]
  rw [dir_inv (V := vfR a) (f := fun z => ‖z.cone a‖) (differentiableAt_r a hy)
    (norm_ne_zero_iff.mpr (hy a)), dir_r_R a hy]
  ring

lemma divergence_vfY (β : κ → ConeAngle) (a : κ) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    divergence (vfY β a) y = 0 := by
  have hfun : (vfY (ι := ι) β a : RealConeModel κ ι → RealConeModel κ ι) =
      fun z => (((β a).beta * ‖z.cone a‖)⁻¹) • vfR a z := by
    funext z; exact vfY_eq_smul_vfR (ι := ι) β a z
  rw [hfun]
  have hf : DifferentiableAt ℝ (fun z : RealConeModel κ ι => ((β a).beta * ‖z.cone a‖)⁻¹) y := by
    have h := (differentiableAt_r a hy).const_mul (β a).beta
    exact h.inv (mul_ne_zero (β a).pos.ne' (norm_ne_zero_iff.mpr (hy a)))
  have hV : ∀ k, DifferentiableAt ℝ (fun z => (vfR a z) k) y := fun k =>
    differentiableAt_apply_field (vfR a) (rotJ (ι := ι) a).differentiableAt k
  rw [divergence_smul_field hf hV]
  have hdiv : divergence (vfR (ι := ι) a) y = 0 := by
    simpa using congrFun (divergence_vfR (ι := ι) a) y
  rw [hdiv]
  have hdir : fderiv ℝ (fun z : RealConeModel κ ι => ((β a).beta * ‖z.cone a‖)⁻¹) y (vfR a y) = 0 := by
    rw [← dir, dir_R_r_inv_const β a hy]
  rw [hdir]
  ring

lemma differentiableAt_vfX (a : κ) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    DifferentiableAt ℝ (vfX a) y :=
  ((contDiffOn_vfX a).contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by simp)

lemma differentiableAt_vfR (a : κ) (y : RealConeModel κ ι) :
    DifferentiableAt ℝ (vfR (ι := ι) a) y :=
  (rotJ (ι := ι) a).differentiableAt

lemma differentiableAt_vfY (β : κ → ConeAngle) (a : κ) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) : DifferentiableAt ℝ (vfY β a) y :=
  ((contDiffOn_vfY β a).contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by simp)


/-! ### Generic cross-factor identities -/

lemma contDiffAt_dir_of_field {V : RealConeModel κ ι → RealConeModel κ ι}
    {g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} {n : ℕ}
    (hg : ContDiffAt ℝ (n + 1) g y) (hV : ContDiffAt ℝ n V y) :
    ContDiffAt ℝ n (dir V g) y := by
  have hD : ContDiffAt ℝ n (fderiv ℝ g) y := hg.fderiv_right (by simp)
  unfold dir
  exact hD.clm_apply hV

lemma contDiffAt_dir_three {V : RealConeModel κ ι → RealConeModel κ ι}
    {g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hg : ContDiffAt ℝ 3 g y) (hV : ContDiffAt ℝ 2 V y) :
    ContDiffAt ℝ 2 (dir V g) y := by
  have hD : ContDiffAt ℝ 2 (fderiv ℝ g) y := hg.fderiv_right (by norm_num)
  unfold dir
  exact hD.clm_apply hV

lemma contDiffAt_dir_two {V : RealConeModel κ ι → RealConeModel κ ι}
    {g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hg : ContDiffAt ℝ 2 g y) (hV : ContDiffAt ℝ 1 V y) :
    ContDiffAt ℝ 1 (dir V g) y := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ g) y := hg.fderiv_right (by norm_num)
  unfold dir
  exact hD.clm_apply hV

lemma contDiffOn_dir_two_reg {V : RealConeModel κ ι → RealConeModel κ ι}
    {g : RealConeModel κ ι → ℝ}
    (hg : ContDiffOn ℝ 3 g (regularModel κ ι))
    (hV : ContDiffOn ℝ 2 V (regularModel κ ι)) :
    ContDiffOn ℝ 2 (dir V g) (regularModel κ ι) := by
  intro y hy
  exact (contDiffAt_dir_three (hg.contDiffAt (isOpen_regularModel.mem_nhds hy))
    (hV.contDiffAt (isOpen_regularModel.mem_nhds hy))).contDiffWithinAt

lemma contDiffOn_dir_one_reg {V : RealConeModel κ ι → RealConeModel κ ι}
    {g : RealConeModel κ ι → ℝ}
    (hg : ContDiffOn ℝ 2 g (regularModel κ ι))
    (hV : ContDiffOn ℝ 1 V (regularModel κ ι)) :
    ContDiffOn ℝ 1 (dir V g) (regularModel κ ι) := by
  intro y hy
  exact (contDiffAt_dir_two (hg.contDiffAt (isOpen_regularModel.mem_nhds hy))
    (hV.contDiffAt (isOpen_regularModel.mem_nhds hy))).contDiffWithinAt

lemma contDiffOn_one_differentiableAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : RealConeModel κ ι → F} {y : RealConeModel κ ι}
    (hf : ContDiffOn ℝ 1 f (regularModel κ ι)) (hy : y ∈ regularModel κ ι) :
    DifferentiableAt ℝ f y :=
  ((hf.contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num))

lemma contDiffOn_two_differentiableAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : RealConeModel κ ι → F} {y : RealConeModel κ ι}
    (hf : ContDiffOn ℝ 2 f (regularModel κ ι)) (hy : y ∈ regularModel κ ι) :
    DifferentiableAt ℝ f y :=
  ((hf.contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num))

lemma differentiableAt_dir_of_contDiffOn {V : RealConeModel κ ι → RealConeModel κ ι}
    {g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hg : ContDiffOn ℝ 2 g (regularModel κ ι))
    (hV : ContDiffOn ℝ 1 V (regularModel κ ι)) (hy : y ∈ regularModel κ ι) :
    DifferentiableAt ℝ (dir V g) y :=
  contDiffOn_one_differentiableAt (contDiffOn_dir_one_reg hg hV) hy

lemma differentiableAt_dir_three_of_contDiffOn {V : RealConeModel κ ι → RealConeModel κ ι}
    {g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hg : ContDiffOn ℝ 3 g (regularModel κ ι))
    (hV : ContDiffOn ℝ 2 V (regularModel κ ι)) (hy : y ∈ regularModel κ ι) :
    DifferentiableAt ℝ (dir V g) y :=
  contDiffOn_two_differentiableAt (contDiffOn_dir_two_reg hg hV) hy

lemma dir_fun_sum {α : Type*} (s : Finset α) (f : α → RealConeModel κ ι → ℝ)
    (V : RealConeModel κ ι → RealConeModel κ ι) {y : RealConeModel κ ι}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) y) :
    dir V (fun z => ∑ a ∈ s, f a z) y = ∑ a ∈ s, dir V (f a) y := by
  classical
  unfold dir
  rw [fderiv_fun_sum hf, ContinuousLinearMap.sum_apply]

noncomputable def gradF {α : Type*} [Fintype α]
    (V : α → RealConeModel κ ι → RealConeModel κ ι)
    (f : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : RealConeModel κ ι :=
  ∑ a : α, dir (V a) f y • V a y

noncomputable def LapF {α : Type*} [Fintype α]
    (V : α → RealConeModel κ ι → RealConeModel κ ι)
    (dV : α → RealConeModel κ ι → ℝ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  ∑ a : α, (dir (V a) (dir (V a) v) y + dV a y * dir (V a) v y)

/-- The cross Bochner field for two distinct factors. -/
noncomputable def crossField {α β : Type*} [Fintype α] [Fintype β]
    (V : α → RealConeModel κ ι → RealConeModel κ ι)
    (W : β → RealConeModel κ ι → RealConeModel κ ι)
    (dW : β → RealConeModel κ ι → ℝ)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : RealConeModel κ ι :=
  LapF W dW v y • gradF V v y -
    ∑ a : α, (dir (V a) v y) • gradF W (dir (V a) v) y

lemma differentiableAt_gradF {α : Type*} [Fintype α]
    {V : α → RealConeModel κ ι → RealConeModel κ ι}
    {f : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hV : ∀ a, DifferentiableAt ℝ (V a) y)
    (hf : ∀ a, DifferentiableAt ℝ (dir (V a) f) y) :
    DifferentiableAt ℝ (gradF V f) y := by
  unfold gradF
  exact DifferentiableAt.fun_sum fun a _ => (hf a).smul (hV a)

lemma differentiableAt_apply_gradF {α : Type*} [Fintype α]
    {V : α → RealConeModel κ ι → RealConeModel κ ι}
    {f : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hV : ∀ a, DifferentiableAt ℝ (V a) y)
    (hf : ∀ a, DifferentiableAt ℝ (dir (V a) f) y) (k : RealConeIndex κ ι) :
    DifferentiableAt ℝ (fun z => (gradF V f z) k) y :=
  differentiableAt_apply_field (gradF V f) (differentiableAt_gradF hV hf) k

lemma fderiv_gradF {α : Type*} [Fintype α]
    (V : α → RealConeModel κ ι → RealConeModel κ ι)
    (g f : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    fderiv ℝ f y (gradF V g y) =
      ∑ a : α, dir (V a) g y * dir (V a) f y := by
  unfold gradF
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]
  change dir (V a) g y * fderiv ℝ f y (V a y) = _
  rfl

lemma divergence_gradF {α : Type*} [Fintype α]
    (V : α → RealConeModel κ ι → RealConeModel κ ι)
    (dV : α → RealConeModel κ ι → ℝ)
    {f : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hV : ∀ a, DifferentiableAt ℝ (V a) y)
    (hdiv : ∀ a, divergence (V a) y = dV a y)
    (hf : ∀ a, DifferentiableAt ℝ (dir (V a) f) y) :
    divergence (gradF V f) y = LapF V dV f y := by
  unfold gradF LapF
  rw [divergence_fun_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [divergence_smul_field (hf a) (fun k => differentiableAt_apply_field (V a) (hV a) k),
      hdiv a]
    have hdir_def : dir (V a) (dir (V a) f) y =
        fderiv ℝ (dir (V a) f) y (V a y) := rfl
    rw [hdir_def]
    ring
  · intro a _ k
    exact differentiableAt_apply_field (fun z => dir (V a) f z • V a z) ((hf a).smul (hV a)) k

lemma dir_LapF_cross {α β : Type*} [Fintype α] [Fintype β]
    {V : α → RealConeModel κ ι → RealConeModel κ ι}
    {W : β → RealConeModel κ ι → RealConeModel κ ι}
    {dW : β → RealConeModel κ ι → ℝ}
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι)
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι))
    (hV : ∀ a, ContDiffOn ℝ 2 (V a) (regularModel κ ι))
    (hW : ∀ b, ContDiffOn ℝ 2 (W b) (regularModel κ ι))
    (hdW : ∀ b, ContDiffOn ℝ 1 (dW b) (regularModel κ ι))
    (hcomm : ∀ a b (g : RealConeModel κ ι → ℝ), ContDiffOn ℝ 2 g (regularModel κ ι) →
      ∀ x ∈ regularModel κ ι,
        dir (V a) (dir (W b) g) x = dir (W b) (dir (V a) g) x)
    (hcomm_div : ∀ a b, ∀ x ∈ regularModel κ ι, dir (V a) (dW b) x = 0)
    (a : α) :
    dir (V a) (LapF W dW v) y = LapF W dW (dir (V a) v) y := by
  have hreg := isOpen_regularModel.mem_nhds hy
  unfold LapF
  have hsummand : ∀ b : β,
      DifferentiableAt ℝ (fun z => dir (W b) (dir (W b) v) z + dW b z * dir (W b) v z) y := by
    intro b
    have h2 : ContDiffOn ℝ 2 (dir (W b) v) (regularModel κ ι) :=
      contDiffOn_dir_two_reg hv (hW b)
    have h1 : ContDiffOn ℝ 1 (dir (W b) (dir (W b) v)) (regularModel κ ι) :=
      contDiffOn_dir_one_reg h2 ((hW b).of_le (by norm_num))
    exact (contDiffOn_one_differentiableAt h1 hy |>.add
      ((contDiffOn_one_differentiableAt (hdW b) hy).mul (contDiffOn_two_differentiableAt h2 hy)))
  rw [dir_fun_sum Finset.univ
    (fun b z => dir (W b) (dir (W b) v) z + dW b z * dir (W b) v z)
    (V a) (fun b _ => hsummand b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h2W : ContDiffOn ℝ 2 (dir (W b) v) (regularModel κ ι) :=
    contDiffOn_dir_two_reg hv (hW b)
  have hdWdiff : DifferentiableAt ℝ (dW b) y := contDiffOn_one_differentiableAt (hdW b) hy
  have hdir2 : DifferentiableAt ℝ (dir (W b) v) y := contDiffOn_two_differentiableAt h2W hy
  have hAdd := dir_add (V := V a)
    (f := fun z => dir (W b) (dir (W b) v) z)
    (g := fun z => dW b z * dir (W b) v z)
    (contDiffOn_one_differentiableAt
      (contDiffOn_dir_one_reg h2W ((hW b).of_le (by norm_num))) hy)
    (hdWdiff.mul hdir2)
  have hMul := dir_mul (V := V a) (f := dW b)
    (g := fun z => dir (W b) v z) hdWdiff hdir2
  rw [hAdd, hMul, hcomm_div a b y hy, mul_zero, add_zero]
  have hc1 : dir (V a) (dir (W b) (dir (W b) v)) y =
      dir (W b) (dir (W b) (dir (V a) v)) y := by
    have hstep1 : dir (V a) (dir (W b) (dir (W b) v)) y =
        dir (W b) (dir (V a) (dir (W b) v)) y :=
      hcomm a b (dir (W b) v) h2W y hy
    have hfun_eq : (fun x => dir (V a) (dir (W b) v) x) =ᶠ[𝓝 y]
        fun x => dir (W b) (dir (V a) v) x := by
      filter_upwards [hreg] with x hx
      exact hcomm a b v (hv.of_le (by norm_num)) x hx
    have hstep2 : dir (W b) (dir (V a) (dir (W b) v)) y =
        dir (W b) (dir (W b) (dir (V a) v)) y := by
      exact dir_congr_eventually (V := W b) hfun_eq
    rw [hstep1, hstep2]
  rw [hc1]
  have hcomm_val : dir (V a) (dir (W b) v) y = dir (W b) (dir (V a) v) y :=
    hcomm a b v (hv.of_le (by norm_num)) y hy
  rw [hcomm_val]

lemma cross_div_identity {α β : Type*} [Fintype α] [Fintype β]
    (V : α → RealConeModel κ ι → RealConeModel κ ι)
    (W : β → RealConeModel κ ι → RealConeModel κ ι)
    (dV : α → RealConeModel κ ι → ℝ)
    (dW : β → RealConeModel κ ι → ℝ)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι)
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι))
    (hVc : ∀ a, ContDiffOn ℝ 2 (V a) (regularModel κ ι))
    (hWc : ∀ b, ContDiffOn ℝ 2 (W b) (regularModel κ ι))
    (hdVc : ∀ a, ContDiffOn ℝ 1 (dV a) (regularModel κ ι))
    (hdWc : ∀ b, ContDiffOn ℝ 1 (dW b) (regularModel κ ι))
    (hdivV : ∀ a, divergence (V a) y = dV a y)
    (hdivW : ∀ b, divergence (W b) y = dW b y)
    (hcomm : ∀ a b (g : RealConeModel κ ι → ℝ), ContDiffOn ℝ 2 g (regularModel κ ι) →
      ∀ x ∈ regularModel κ ι,
        dir (V a) (dir (W b) g) x = dir (W b) (dir (V a) g) x)
    (hcomm_divV : ∀ a b, ∀ x ∈ regularModel κ ι, dir (V a) (dW b) x = 0)
    (hcomm_divW : ∀ b a, ∀ x ∈ regularModel κ ι, dir (W b) (dV a) x = 0) :
    divergence (crossField V W dW v) y =
      LapF V dV v y * LapF W dW v y -
        ∑ a : α, ∑ b : β, (dir (W b) (dir (V a) v) y) ^ 2 := by
  have hreg := isOpen_regularModel.mem_nhds hy
  have hVd : ∀ a, DifferentiableAt ℝ (V a) y := fun a => contDiffOn_two_differentiableAt (hVc a) hy
  have hWd : ∀ b, DifferentiableAt ℝ (W b) y := fun b => contDiffOn_two_differentiableAt (hWc b) hy
  have hdirVv_c2 : ∀ a, ContDiffOn ℝ 2 (dir (V a) v) (regularModel κ ι) := fun a =>
    contDiffOn_dir_two_reg hv (hVc a)
  have hdirWv_c2 : ∀ b, ContDiffOn ℝ 2 (dir (W b) v) (regularModel κ ι) := fun b =>
    contDiffOn_dir_two_reg hv (hWc b)
  have hca : ∀ a, DifferentiableAt ℝ (dir (V a) v) y := fun a => contDiffOn_two_differentiableAt (hdirVv_c2 a) hy
  have hdirWv : ∀ b, DifferentiableAt ℝ (dir (W b) v) y := fun b => contDiffOn_two_differentiableAt (hdirWv_c2 b) hy
  have hdirW2c1 : ∀ b, ContDiffOn ℝ 1 (dir (W b) (dir (W b) v)) (regularModel κ ι) := fun b =>
    contDiffOn_dir_one_reg (hdirWv_c2 b) ((hWc b).of_le (by norm_num))
  have hdirW2 : ∀ b, DifferentiableAt ℝ (dir (W b) (dir (W b) v)) y := fun b =>
    contDiffOn_one_differentiableAt (hdirW2c1 b) hy
  have hLapWdiff : DifferentiableAt ℝ (LapF W dW v) y := by
    unfold LapF
    exact DifferentiableAt.fun_sum fun b _ =>
      (hdirW2 b).add ((contDiffOn_one_differentiableAt (hdWc b) hy).mul (hdirWv b))
  have hgradVdiff : DifferentiableAt ℝ (gradF V v) y := by
    refine differentiableAt_gradF hVd fun a => ?_
    exact contDiffOn_one_differentiableAt (contDiffOn_dir_one_reg (hv.of_le (by norm_num)) ((hVc a).of_le (by norm_num))) hy
  have hgradWdiff : ∀ a, DifferentiableAt ℝ (gradF W (dir (V a) v)) y := by
    intro a
    refine differentiableAt_gradF hWd fun b => ?_
    have h2 : ContDiffOn ℝ 2 (dir (V a) v) (regularModel κ ι) := hdirVv_c2 a
    exact contDiffOn_one_differentiableAt (contDiffOn_dir_one_reg h2 ((hWc b).of_le (by norm_num))) hy
  have hLapW_dirV : ∀ a, LapF W dW (dir (V a) v) y =
      dir (V a) (LapF W dW v) y := fun a =>
    (dir_LapF_cross hy hv hVc hWc hdWc hcomm hcomm_divV a).symm
  -- differentiability of the sum field
  have hsumdiff_field : ∀ k : RealConeIndex κ ι,
      DifferentiableAt ℝ (fun z => (∑ a : α, (dir (V a) v z) •
        gradF W (dir (V a) v) z) k) y := by
    intro k
    have hsum : DifferentiableAt ℝ
        (fun z => ∑ a : α, (dir (V a) v z) • gradF W (dir (V a) v) z) y :=
      DifferentiableAt.fun_sum fun a _ => (hca a).smul (hgradWdiff a)
    exact differentiableAt_apply_field _ hsum k
  have hcross_eq : crossField V W dW v =
      fun z => (fun w => LapF W dW v w • gradF V v w) z -
        (fun w => ∑ a : α, (dir (V a) v w) • gradF W (dir (V a) v) w) z := by
    funext z; rfl
  rw [hcross_eq]
  rw [divergence_fun_sub]
  · rw [divergence_smul_field hLapWdiff
      (fun k => differentiableAt_apply_field (gradF V v) hgradVdiff k)]
    rw [divergence_gradF V dV hVd hdivV (fun a => by
      exact contDiffOn_one_differentiableAt (contDiffOn_dir_one_reg (hv.of_le (by norm_num))
        ((hVc a).of_le (by norm_num))) hy)]
    have hLk : fderiv ℝ (LapF W dW v) y (gradF V v y) =
        ∑ a : α, dir (V a) v y * LapF W dW (dir (V a) v) y := by
      rw [fderiv_gradF V v (LapF W dW v) y]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hLapW_dirV a]
    have hdivsum : divergence (fun w => ∑ a : α, (dir (V a) v w) •
        gradF W (dir (V a) v) w) y =
        ∑ a : α, (dir (V a) v y * LapF W dW (dir (V a) v) y +
          ∑ b : β, (dir (W b) (dir (V a) v) y) ^ 2) := by
      rw [divergence_fun_sum Finset.univ
        (fun a w => (dir (V a) v w) • gradF W (dir (V a) v) w) (by
          intro a _ k
          exact differentiableAt_apply_field _
            ((hca a).smul (hgradWdiff a)) k)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [divergence_smul_field (hca a)
        (fun k => differentiableAt_apply_field _ (hgradWdiff a) k)]
      have hdivgrad : divergence (gradF W (dir (V a) v)) y =
          LapF W dW (dir (V a) v) y :=
        divergence_gradF W dW hWd hdivW (fun b => by
          have h2 : ContDiffOn ℝ 2 (dir (V a) v) (regularModel κ ι) := hdirVv_c2 a
          exact contDiffOn_one_differentiableAt (contDiffOn_dir_one_reg h2 ((hWc b).of_le (by norm_num))) hy)
      rw [hdivgrad]
      have hgradWapply : fderiv ℝ (dir (V a) v) y (gradF W (dir (V a) v) y) =
          ∑ b : β, (dir (W b) (dir (V a) v) y) ^ 2 := by
        rw [fderiv_gradF W (dir (V a) v) (dir (V a) v) y]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [hgradWapply]
    rw [hdivsum, hLk, Finset.sum_add_distrib]
    ring
  · intro k
    exact differentiableAt_apply_field _ (hLapWdiff.smul hgradVdiff) k
  · exact hsumdiff_field

/-! ### Commutation for the cone factor fields -/

lemma dir_r_eq_zero_of_cone_zero (a : κ) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (V : RealConeModel κ ι → RealConeModel κ ι) (hV : (V y).cone a = 0) :
    dir V (fun z => ‖z.cone a‖) y = 0 := by
  rw [dir_r_eq a hy, hV]
  simp

lemma dir_r_inv_eq_zero_of_cone_zero (a : κ) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (V : RealConeModel κ ι → RealConeModel κ ι)
    (hV : (V y).cone a = 0) :
    dir V (fun z => (‖z.cone a‖)⁻¹) y = 0 := by
  rw [dir_inv (V := V) (f := fun z => ‖z.cone a‖) (differentiableAt_r a hy)
    (norm_ne_zero_iff.mpr (hy a)), dir_r_eq_zero_of_cone_zero a hy V hV]
  ring

lemma dir_div_cone_eq_zero (β : κ → ConeAngle) (a : κ) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (V : RealConeModel κ ι → RealConeModel κ ι)
    (hV : (V y).cone a = 0) :
    dir V (fun z => ((β a).beta * ‖z.cone a‖)⁻¹) y = 0 := by
  have hprod : (fun z : RealConeModel κ ι => ((β a).beta * ‖z.cone a‖)⁻¹) =
      fun z => ((β a).beta)⁻¹ * (‖z.cone a‖)⁻¹ := by
    funext z; rw [mul_inv]
  have hdiff : DifferentiableAt ℝ (fun z : RealConeModel κ ι => (‖z.cone a‖)⁻¹) y :=
    (differentiableAt_r a hy).inv (norm_ne_zero_iff.mpr (hy a))
  rw [hprod, dir_const_mul (V := V) (f := fun z => (‖z.cone a‖)⁻¹)
    ((β a).beta)⁻¹ hdiff, dir_r_inv_eq_zero_of_cone_zero a hy V hV]
  ring

/-- `Y_a` commutes with a coordinate field of another factor. -/
lemma dir_Y_comm_coord (β : κ → ConeAngle) (a : κ) {w : ConeVar κ ι}
    {g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι)
    (hg : ContDiffOn ℝ 2 g (regularModel κ ι))
    (hcone : (vfOfVar (ι := ι) β w y).cone a = 0) :
    dir (vfY β a) (dir (vfOfVar β w) g) y =
      dir (vfOfVar β w) (dir (vfY β a) g) y := by
  have hreg := isOpen_regularModel.mem_nhds hy
  set c : RealConeModel κ ι → ℝ := fun z => ((β a).beta * ‖z.cone a‖)⁻¹ with hcdef
  have hcsmooth : DifferentiableAt ℝ c y := by
    have h1 : DifferentiableAt ℝ (fun z : RealConeModel κ ι => (β a).beta * ‖z.cone a‖) y :=
      (differentiableAt_r a hy).const_mul (β a).beta
    exact h1.inv (mul_ne_zero (β a).pos.ne' (norm_ne_zero_iff.mpr (hy a)))
  have hRfield : ContDiffOn ℝ 1 (vfOfVar (ι := ι) β (.θ a)) (regularModel κ ι) :=
    (contDiffOn_vfOfVar β (.θ a)).of_le (by norm_num)
  have hRgdiff : DifferentiableAt ℝ (dir (vfOfVar β (.θ a)) g) y :=
    contDiffOn_one_differentiableAt (contDiffOn_dir_one_reg hg hRfield) hy
  have hWgdiff : DifferentiableAt ℝ (dir (vfOfVar β w) g) y := by
    have hW1 : ContDiffOn ℝ 1 (vfOfVar (ι := ι) β w) (regularModel κ ι) :=
      (contDiffOn_vfOfVar β w).of_le (by norm_num)
    exact contDiffOn_one_differentiableAt (contDiffOn_dir_one_reg hg hW1) hy
  -- rewrite left
  rw [dir_Y_eq_mul_dir_R β a (g := dir (vfOfVar β w) g)]
  -- rewrite right
  have hloc : (fun z => dir (vfY β a) g z) =ᶠ[𝓝 y] fun z => c z * dir (vfR a) g z := by
    filter_upwards [hreg] with z hz
    exact dir_Y_eq_mul_dir_R β a
  rw [dir_congr_eventually (V := vfOfVar (ι := ι) β w) hloc]
  have hWc : dir (vfOfVar β w) c y = 0 := by
    have h' : (vfOfVar (ι := ι) β w y).cone a = 0 := hcone
    simpa [hcdef] using dir_div_cone_eq_zero β a hy (vfOfVar β w) h'
  have hcomm := dir_dir_comm (β := β) hy (g := g) (hg.contDiffAt hreg)
    (ConeVar.θ a) w
  have hMul := dir_mul (V := vfOfVar (ι := ι) β w) (f := c)
    (g := fun z => dir (vfR a) g z) hcsmooth hRgdiff
  rw [hMul, hWc, mul_zero, add_zero]
  -- need dir W (dir R g) = dir R (dir W g)
  have hRw : dir (vfR a) (dir (vfOfVar β w) g) y =
      dir (vfOfVar β w) (dir (vfR a) g) y := by
    have h := dir_dir_comm (β := β) hy (g := g) (hg.contDiffAt hreg) w (ConeVar.θ a)
    simp only [vfOfVar] at h
    exact h.symm
  rw [hRw]

/-- `Y_a` and `Y_b` commute for distinct cone factors. -/
lemma dir_Y_comm_Y (β : κ → ConeAngle) {a b : κ} (hab : a ≠ b)
    {g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι)
    (hg : ContDiffOn ℝ 2 g (regularModel κ ι)) :
    dir (vfY β a) (dir (vfY β b) g) y =
      dir (vfY β b) (dir (vfY β a) g) y := by
  have hreg := isOpen_regularModel.mem_nhds hy
  set ca : RealConeModel κ ι → ℝ := fun z => ((β a).beta * ‖z.cone a‖)⁻¹ with hcadef
  set cb : RealConeModel κ ι → ℝ := fun z => ((β b).beta * ‖z.cone b‖)⁻¹ with hcbdef
  have hcadiff : DifferentiableAt ℝ ca y := by
    have h1 := (differentiableAt_r a hy).const_mul (β a).beta
    exact h1.inv (mul_ne_zero (β a).pos.ne' (norm_ne_zero_iff.mpr (hy a)))
  have hcbdiff : DifferentiableAt ℝ cb y := by
    have h1 := (differentiableAt_r b hy).const_mul (β b).beta
    exact h1.inv (mul_ne_zero (β b).pos.ne' (norm_ne_zero_iff.mpr (hy b)))
  have hRb1 : ContDiffOn ℝ 1 (vfOfVar (ι := ι) β (.θ b)) (regularModel κ ι) :=
    (contDiffOn_vfOfVar β (.θ b)).of_le (by norm_num)
  have hRa1 : ContDiffOn ℝ 1 (vfOfVar (ι := ι) β (.θ a)) (regularModel κ ι) :=
    (contDiffOn_vfOfVar β (.θ a)).of_le (by norm_num)
  have hRbg_diff : DifferentiableAt ℝ (dir (vfOfVar β (.θ b)) g) y :=
    contDiffOn_one_differentiableAt (contDiffOn_dir_one_reg hg hRb1) hy
  have hRag_diff : DifferentiableAt ℝ (dir (vfOfVar β (.θ a)) g) y :=
    contDiffOn_one_differentiableAt (contDiffOn_dir_one_reg hg hRa1) hy
  -- rewrite inner Y_b on left
  have hlocb : (fun z => dir (vfY β b) g z) =ᶠ[𝓝 y] fun z => cb z * dir (vfR b) g z := by
    filter_upwards [hreg] with z hz; exact dir_Y_eq_mul_dir_R β b
  rw [dir_congr_eventually (V := vfY β a) hlocb]
  -- rewrite outer Y_a on left
  rw [dir_Y_eq_mul_dir_R β a (g := fun z => cb z * dir (vfR b) g z)]
  -- compute dir R_a (cb * dir R_b g)
  have hcbderiv : dir (vfOfVar β (.θ a)) cb y = 0 := by
    have hcone : (vfOfVar (ι := ι) β (.θ a) y).cone b = 0 := by
      simp [vfOfVar, vfR, Ne.symm hab]
    simpa [hcbdef] using dir_div_cone_eq_zero β b hy (vfOfVar β (.θ a)) hcone
  -- rewrite right similarly
  have hloca : (fun z => dir (vfY β a) g z) =ᶠ[𝓝 y] fun z => ca z * dir (vfR a) g z := by
    filter_upwards [hreg] with z hz; exact dir_Y_eq_mul_dir_R β a
  rw [dir_congr_eventually (V := vfY β b) hloca]
  rw [dir_Y_eq_mul_dir_R β b (g := fun z => ca z * dir (vfR a) g z)]
  have hcaderiv : dir (vfOfVar β (.θ b)) ca y = 0 := by
    have hcone : (vfOfVar (ι := ι) β (.θ b) y).cone a = 0 := by
      simp [vfOfVar, vfR, hab]
    simpa [hcadef] using dir_div_cone_eq_zero β a hy (vfOfVar β (.θ b)) hcone
  -- expand dir R_a of product on left
  have hMulA := dir_mul (V := vfOfVar (ι := ι) β (.θ a)) (f := cb)
    (g := fun z => dir (vfR b) g z) hcbdiff hRbg_diff
  have hMulB := dir_mul (V := vfOfVar (ι := ι) β (.θ b)) (f := ca)
    (g := fun z => dir (vfR a) g z) hcadiff hRag_diff
  simp only [vfOfVar] at hcbderiv hcaderiv
  simp only [vfOfVar] at hMulA hMulB
  rw [hMulA, hcbderiv, mul_zero, add_zero]
  rw [hMulB, hcaderiv, mul_zero, add_zero]
  -- factor scalar commutation: dir R_a(dir R_b g) = dir R_b(dir R_a g), with scalars swapped
  have hcomm := dir_dir_comm (β := β) hy (g := g) (hg.contDiffAt hreg)
    (ConeVar.θ a) (ConeVar.θ b)
  simp only [vfOfVar] at hcomm
  rw [hcomm]
  ring

lemma dir_Y_comm_S (β : κ → ConeAngle) (a : κ) (i : ι)
    {g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι)
    (hg : ContDiffOn ℝ 2 g (regularModel κ ι)) :
    dir (vfY β a) (dir (vfOfVar β (.s i)) g) y =
      dir (vfOfVar β (.s i)) (dir (vfY β a) g) y :=
  dir_Y_comm_coord β a hy hg (by simp [vfOfVar, cone_vfS])


/-! ### Concrete factor data: cone factors and Euclidean factors -/

noncomputable def coneField (β : κ → ConeAngle) (a : κ) (j : Fin 2) :
    RealConeModel κ ι → RealConeModel κ ι :=
  if j = 0 then vfX a else vfY β a

noncomputable def coneDiv (a : κ) (j : Fin 2) : RealConeModel κ ι → ℝ :=
  if j = 0 then fun y => (‖y.cone a‖)⁻¹ else fun _ => 0

noncomputable def euclField (i : ι) (_ : Unit) :
    RealConeModel κ ι → RealConeModel κ ι :=
  fun _ => vfS (κ := κ) i

noncomputable def euclDiv (_ : Unit) : RealConeModel κ ι → ℝ := fun _ => 0

lemma fin2_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

@[simp] lemma coneField_zero (β : κ → ConeAngle) (a : κ) :
    coneField (ι := ι) β a 0 = vfX (ι := ι) a := by
  unfold coneField
  exact if_pos rfl
@[simp] lemma coneField_one (β : κ → ConeAngle) (a : κ) :
    coneField (ι := ι) β a 1 = vfY (ι := ι) β a := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  unfold coneField
  exact if_neg h
@[simp] lemma coneDiv_zero (a : κ) :
    coneDiv (ι := ι) a 0 = fun y => (‖y.cone a‖)⁻¹ := by
  unfold coneDiv
  exact if_pos rfl
@[simp] lemma coneDiv_one (a : κ) :
    coneDiv (ι := ι) a 1 = fun _ => 0 := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  unfold coneDiv
  exact if_neg h

lemma contDiffOn_r_inv_two (a : κ) :
    ContDiffOn ℝ 2 (fun y : RealConeModel κ ι => (‖y.cone a‖)⁻¹) (regularModel κ ι) := by
  have h1 : ContDiff ℝ ∞ (fun y : RealConeModel κ ι => (coneProj (ι := ι) a) y) :=
    (coneProj (ι := ι) a).contDiff
  have hnorm : ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => ‖y.cone a‖)
      (regularModel κ ι) :=
    ContDiffOn.norm ℝ h1.contDiffOn (fun y hy => by simpa using hy a)
  have hinv : ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => (‖y.cone a‖)⁻¹)
      (regularModel κ ι) := by
    simpa [Pi.inv_def] using hnorm.inv (fun y hy => norm_ne_zero_iff.mpr (hy a))
  exact hinv.of_le (by norm_num)

lemma contDiffOn_coneField (β : κ → ConeAngle) (a : κ) (j : Fin 2) :
    ContDiffOn ℝ 2 (coneField β a j) (regularModel κ ι) := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [coneField_zero]
    exact (contDiffOn_vfX (ι := ι) a).of_le (by norm_num)
  · rw [coneField_one]
    exact (contDiffOn_vfY (ι := ι) β a).of_le (by norm_num)

lemma contDiffOn_coneDiv (a : κ) (j : Fin 2) :
    ContDiffOn ℝ 1 (coneDiv (ι := ι) a j) (regularModel κ ι) := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [coneDiv_zero]
    exact (contDiffOn_r_inv_two (ι := ι) a).of_le (by norm_num)
  · rw [coneDiv_one]
    exact contDiffOn_const

lemma contDiffOn_euclField (i : ι) (u : Unit) :
    ContDiffOn ℝ 2 (euclField (κ := κ) i u) (regularModel κ ι) :=
  contDiffOn_const

lemma contDiffOn_euclDiv (u : Unit) :
    ContDiffOn ℝ 1 (euclDiv (κ := κ) (ι := ι) u) (regularModel κ ι) :=
  contDiffOn_const

lemma divergence_coneField (β : κ → ConeAngle) (a : κ) (j : Fin 2)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    divergence (coneField β a j) y = coneDiv a j y := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [coneField_zero, coneDiv_zero]
    exact divergence_vfX (ι := ι) a hy
  · rw [coneField_one, coneDiv_one]
    exact divergence_vfY (ι := ι) β a hy

lemma divergence_euclField (i : ι) (u : Unit) (y : RealConeModel κ ι) :
    divergence (euclField (κ := κ) i u) y = euclDiv u y := by
  have h : euclField (κ := κ) i u = fun _ : RealConeModel κ ι => vfS (κ := κ) i := rfl
  have h2 : euclDiv (κ := κ) (ι := ι) u = fun _ : RealConeModel κ ι => (0 : ℝ) := rfl
  rw [h, h2]
  exact congrFun (divergence_vfS (κ := κ) (ι := ι) i) y

lemma LapF_cone_eq (β : κ → ConeAngle) (a : κ) {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    LapF (coneField β a) (coneDiv (ι := ι) a) v y =
      (D2Op.lap (β := β) (ι := ι) a).eval v y := by
  rw [lap_eval_eq β a hv hy]
  unfold LapF
  rw [Fin.sum_univ_two]
  rw [coneField_zero, coneField_one, coneDiv_zero, coneDiv_one]
  simp only [zero_mul, add_zero]

lemma LapF_eucl_eq (β : κ → ConeAngle) (i : ι) {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    LapF (euclField (κ := κ) i) (euclDiv (ι := ι)) v y =
      (D2Op.ss (β := β) (ι := ι) i i).eval v y := by
  rw [ss_eval_eq β i hv hy]
  unfold LapF
  have he : euclField (κ := κ) i = fun _ : Unit => vfOfVar (ι := ι) β (ConeVar.s i) := by
    funext u; rfl
  have hd : euclDiv (κ := κ) (ι := ι) = fun _ : Unit => (fun _ : RealConeModel κ ι => (0 : ℝ)) := by
    funext u; rfl
  rw [he, hd]
  simp

/-- `coneDiv` is annihilated by any field with zero component in that factor. -/
lemma dir_coneDiv_eq_zero (a : κ) (j : Fin 2) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (V : RealConeModel κ ι → RealConeModel κ ι)
    (hV : (V y).cone a = 0) :
    dir V (coneDiv (ι := ι) a j) y = 0 := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [coneDiv_zero]
    exact dir_r_inv_eq_zero_of_cone_zero a hy V hV
  · rw [coneDiv_one]
    exact dir_zero V y

lemma dir_euclDiv_eq_zero (u : Unit) (V : RealConeModel κ ι → RealConeModel κ ι)
    (y : RealConeModel κ ι) :
    dir V (euclDiv (κ := κ) (ι := ι) u) y = 0 := by
  have h : euclDiv (κ := κ) (ι := ι) u = fun _ : RealConeModel κ ι => (0 : ℝ) := rfl
  rw [h]
  exact dir_zero V y

lemma comm_cone_cone (β : κ → ConeAngle) {a b : κ} (hab : a ≠ b)
    {g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι)
    (hg : ContDiffOn ℝ 2 g (regularModel κ ι)) (j k : Fin 2) :
    dir (coneField β a j) (dir (coneField β b k) g) y =
      dir (coneField β b k) (dir (coneField β a j) g) y := by
  have hreg := isOpen_regularModel.mem_nhds hy
  rcases fin2_eq_zero_or_one j with rfl | rfl <;> rcases fin2_eq_zero_or_one k with rfl | rfl
  · rw [coneField_zero]
    have h := dir_dir_comm (β := β) hy (g := g) (hg.contDiffAt hreg) (ConeVar.r a) (ConeVar.r b)
    simpa [vfOfVar] using h
  · rw [coneField_zero, coneField_one]
    have hcone : (vfOfVar (ι := ι) β (ConeVar.r a) y).cone b = 0 := by
      simp [vfOfVar, cone_vfX_of_ne (Ne.symm hab)]
    have h := dir_Y_comm_coord β b hy hg hcone
    simpa [vfOfVar] using h.symm
  · rw [coneField_zero, coneField_one]
    have hcone : (vfOfVar (ι := ι) β (ConeVar.r b) y).cone a = 0 := by
      simp [vfOfVar, cone_vfX_of_ne hab]
    have h := dir_Y_comm_coord β a hy hg hcone
    simpa [vfOfVar] using h
  · rw [coneField_one]
    exact dir_Y_comm_Y β hab hy hg

lemma comm_cone_eucl (β : κ → ConeAngle) (a : κ) (i : ι)
    {g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι)
    (hg : ContDiffOn ℝ 2 g (regularModel κ ι)) (j : Fin 2) (u : Unit) :
    dir (coneField β a j) (dir (euclField (κ := κ) i u) g) y =
      dir (euclField (κ := κ) i u) (dir (coneField β a j) g) y := by
  have hreg := isOpen_regularModel.mem_nhds hy
  have he : euclField (κ := κ) i u = fun _ : RealConeModel κ ι => vfS (κ := κ) i := rfl
  rw [he]
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [coneField_zero]
    have h := dir_dir_comm (β := β) hy (g := g) (hg.contDiffAt hreg) (ConeVar.r a) (ConeVar.s i)
    simpa [vfOfVar] using h
  · rw [coneField_one]
    have h := dir_Y_comm_S β a i hy hg
    simpa [vfOfVar] using h

lemma comm_eucl_eucl (β : κ → ConeAngle) (i j : ι)
    {g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι)
    (hg : ContDiffOn ℝ 2 g (regularModel κ ι)) (u v : Unit) :
    dir (euclField (κ := κ) i u) (dir (euclField (κ := κ) j v) g) y =
      dir (euclField (κ := κ) j v) (dir (euclField (κ := κ) i u) g) y := by
  have hreg := isOpen_regularModel.mem_nhds hy
  have hei : euclField (κ := κ) i u = fun _ : RealConeModel κ ι => vfS (κ := κ) i := rfl
  have hej : euclField (κ := κ) j v = fun _ : RealConeModel κ ι => vfS (κ := κ) j := rfl
  rw [hei, hej]
  have h := dir_dir_comm (β := β) hy (g := g) (hg.contDiffAt hreg) (ConeVar.s i) (ConeVar.s j)
  simpa [vfOfVar] using h

end SwarmM2

end ConicalKahler.Sobolev

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev
namespace SwarmM6

open RealConeModel
open SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Almost every point of the real model lies in the regular part. -/
lemma ae_mem_regularModel :
    ∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι := by
  simp only [regularModel, Set.mem_setOf_eq]
  exact ae_all_iff.mpr fun a => ae_cone_ne_zero (ι := ι) a

/-- A function that is almost everywhere bounded and almost everywhere zero outside a ball
is integrable. -/
lemma integrable_of_ae_bound_of_ae_zero_outside
    {f : RealConeModel κ ι → ℝ} {M R : ℝ}
    (hmeas : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ y : RealConeModel κ ι, |f y| ≤ M)
    (hz : ∀ᵐ y : RealConeModel κ ι, R < ‖y‖ → f y = 0) :
    Integrable f volume := by
  have hsfin : volume (Metric.closedBall (0 : RealConeModel κ ι) R) < (⊤ : ℝ≥0∞) :=
    (isCompact_closedBall (0 : RealConeModel κ ι) R).measure_lt_top
  have hOn : IntegrableOn f (Metric.closedBall (0 : RealConeModel κ ι) R) volume := by
    refine Measure.integrableOn_of_bounded (M := max M 0) hsfin.ne hmeas ?_
    filter_upwards [ae_restrict_of_ae hb] with y hy
    rw [Real.norm_eq_abs]
    exact le_max_of_le_left hy
  refine hOn.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [hz] with y hy hynot
  apply hy
  have hle : ¬ ‖y‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hynot
  linarith

/-- `integral_divergence_eq_zero` without a dimension parameter or a coordinate equivalence. -/
lemma integral_divergence_eq_zero'
    {W : RealConeModel κ ι → RealConeModel κ ι}
    (hW : ContDiffOn ℝ 1 W (regularModel κ ι))
    (hb : ∃ M : ℝ, ∀ y ∈ regularModel κ ι, ‖W y‖ ≤ M)
    (hs : ∃ R : ℝ, ∀ y, R < ‖y‖ → W y = 0)
    (hi : Integrable (fun y => divergence W y)) :
    ∫ y, divergence W y = 0 := by
  classical
  by_cases hne : Nonempty (RealConeIndex κ ι)
  · letI : Nonempty (RealConeIndex κ ι) := hne
    let e : RealConeIndex κ ι ≃ Fin (Fintype.card (RealConeIndex κ ι)) :=
      Fintype.equivFin (RealConeIndex κ ι)
    exact integral_divergence_eq_zero (d := Fintype.card (RealConeIndex κ ι)) e hW hb hs hi
  · have hzero : (fun y => divergence W y) = fun _ : RealConeModel κ ι => (0 : ℝ) := by
      funext y
      unfold divergence
      apply Finset.sum_eq_zero
      intro k _
      exact absurd ⟨k⟩ hne
    rw [hzero]
    simp

/-- A function continuous on the regular part is almost everywhere strongly measurable. -/
lemma aestronglyMeasurable_of_continuousOn_regular
    {f : RealConeModel κ ι → ℝ}
    (hf : ContinuousOn f (regularModel κ ι)) : AEStronglyMeasurable f volume := by
  classical
  have hm : MeasurableSet (regularModel κ ι) := isOpen_regularModel.measurableSet
  have hpiece : AEStronglyMeasurable
      ((regularModel κ ι).piecewise f (fun _ : RealConeModel κ ι => (0 : ℝ))) volume :=
    AEStronglyMeasurable.piecewise hm (hf.aestronglyMeasurable hm) aestronglyMeasurable_const
  refine hpiece.congr ?_
  filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
  exact Set.piecewise_eq_of_mem _ _ _ hy

/-- Directional derivatives of compactly supported functions have compact support. -/
lemma hasCompactSupport_dir {g : RealConeModel κ ι → ℝ} (hg : HasCompactSupport g)
    (V : RealConeModel κ ι → RealConeModel κ ι) : HasCompactSupport (dir V g) := by
  refine (hg.fderiv (𝕜 := ℝ)).mono' ?_
  intro x hx
  rw [Function.mem_support] at hx
  apply subset_closure
  rw [Function.mem_support]
  intro hzero
  apply hx
  simp [dir, hzero]

lemma hasCompactSupport_finset_sum {α G : Type*} [NormedAddCommGroup G] (s : Finset α)
    {f : α → RealConeModel κ ι → G} (hf : ∀ a ∈ s, HasCompactSupport (f a)) :
    HasCompactSupport (fun y => s.sum (fun a => f a y)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : HasCompactSupport (fun _ : RealConeModel κ ι => (0 : G)) :=
        HasCompactSupport.zero
      simpa using h0
  | insert a s ha ih =>
      have h1 : HasCompactSupport (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : HasCompactSupport (fun y => s.sum (fun b => f b y)) :=
        ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
      have h3 : HasCompactSupport (fun y => f a y + s.sum (fun b => f b y)) := h1.add h2
      simpa [Finset.sum_insert ha] using h3

lemma exists_ball_zero_of_hasCompactSupport {G : Type*} [NormedAddCommGroup G]
    {f : RealConeModel κ ι → G} (hf : HasCompactSupport f) :
    ∃ R : ℝ, ∀ y, R < ‖y‖ → f y = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall (0 : RealConeModel κ ι)
  refine ⟨R, fun y hy => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hyR : y ∈ Metric.closedBall (0 : RealConeModel κ ι) R := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hyR
  linarith

lemma contDiffOn_gradF
    {α : Type*} [Fintype α]
    {V : α → RealConeModel κ ι → RealConeModel κ ι}
    {f : RealConeModel κ ι → ℝ}
    (hf : ContDiffOn ℝ 3 f (regularModel κ ι))
    (hV : ∀ a, ContDiffOn ℝ 2 (V a) (regularModel κ ι)) :
    ContDiffOn ℝ 2 (gradF V f) (regularModel κ ι) := by
  unfold gradF
  refine ContDiffOn.sum fun a _ => ?_
  exact (contDiffOn_dir_two_reg hf (hV a)).smul (hV a)

lemma contDiffOn_gradF_one
    {α : Type*} [Fintype α]
    {V : α → RealConeModel κ ι → RealConeModel κ ι}
    {f : RealConeModel κ ι → ℝ}
    (hf : ContDiffOn ℝ 2 f (regularModel κ ι))
    (hV : ∀ a, ContDiffOn ℝ 2 (V a) (regularModel κ ι)) :
    ContDiffOn ℝ 1 (gradF V f) (regularModel κ ι) := by
  unfold gradF
  refine ContDiffOn.sum fun a _ => ?_
  have hdir : ContDiffOn ℝ 1 (dir (V a) f) (regularModel κ ι) :=
    contDiffOn_dir_one_reg hf ((hV a).of_le (by norm_num))
  exact hdir.smul ((hV a).of_le (by norm_num))

lemma contDiffOn_LapF
    {α : Type*} [Fintype α]
    {V : α → RealConeModel κ ι → RealConeModel κ ι}
    {dV : α → RealConeModel κ ι → ℝ}
    {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι))
    (hV : ∀ a, ContDiffOn ℝ 2 (V a) (regularModel κ ι))
    (hdV : ∀ a, ContDiffOn ℝ 1 (dV a) (regularModel κ ι)) :
    ContDiffOn ℝ 1 (LapF V dV v) (regularModel κ ι) := by
  unfold LapF
  refine ContDiffOn.sum fun a _ => ?_
  have h2 : ContDiffOn ℝ 2 (dir (V a) v) (regularModel κ ι) :=
    contDiffOn_dir_two_reg hv (hV a)
  have h1 : ContDiffOn ℝ 1 (dir (V a) (dir (V a) v)) (regularModel κ ι) :=
    contDiffOn_dir_one_reg h2 ((hV a).of_le (by norm_num))
  exact h1.add ((hdV a).mul (h2.of_le (by norm_num)))

lemma contDiffOn_crossField
    {α β : Type*} [Fintype α] [Fintype β]
    {V : α → RealConeModel κ ι → RealConeModel κ ι}
    {W : β → RealConeModel κ ι → RealConeModel κ ι}
    {dW : β → RealConeModel κ ι → ℝ}
    {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι))
    (hV : ∀ a, ContDiffOn ℝ 2 (V a) (regularModel κ ι))
    (hW : ∀ b, ContDiffOn ℝ 2 (W b) (regularModel κ ι))
    (hdW : ∀ b, ContDiffOn ℝ 1 (dW b) (regularModel κ ι)) :
    ContDiffOn ℝ 1 (crossField V W dW v) (regularModel κ ι) := by
  unfold crossField
  have hgradV : ContDiffOn ℝ 2 (gradF V v) (regularModel κ ι) := contDiffOn_gradF hv hV
  have hlapW : ContDiffOn ℝ 1 (LapF W dW v) (regularModel κ ι) :=
    contDiffOn_LapF hv hW hdW
  have hfirst : ContDiffOn ℝ 1 (fun y => LapF W dW v y • gradF V v y)
      (regularModel κ ι) :=
    hlapW.smul (hgradV.of_le (by norm_num))
  have hsecond : ContDiffOn ℝ 1
      (fun y => ∑ a : α, (dir (V a) v y) • gradF W (dir (V a) v) y)
      (regularModel κ ι) := by
    refine ContDiffOn.sum fun a _ => ?_
    have hdir2 : ContDiffOn ℝ 2 (dir (V a) v) (regularModel κ ι) :=
      contDiffOn_dir_two_reg hv (hV a)
    have hdir1 : ContDiffOn ℝ 1 (dir (V a) v) (regularModel κ ι) :=
      hdir2.of_le (by norm_num)
    have hgradW : ContDiffOn ℝ 1 (gradF W (dir (V a) v)) (regularModel κ ι) :=
      contDiffOn_gradF_one hdir2 hW
    exact hdir1.smul hgradW
  exact hfirst.sub hsecond

lemma hasCompactSupport_gradF {α : Type*} [Fintype α]
    {V : α → RealConeModel κ ι → RealConeModel κ ι}
    {f : RealConeModel κ ι → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (gradF V f) := by
  unfold gradF
  refine hasCompactSupport_finset_sum Finset.univ fun a _ => ?_
  exact (hasCompactSupport_dir hf (V a)).smul_right

lemma hasCompactSupport_LapF {α : Type*} [Fintype α]
    {V : α → RealConeModel κ ι → RealConeModel κ ι}
    {dV : α → RealConeModel κ ι → ℝ}
    {v : RealConeModel κ ι → ℝ} (hv : HasCompactSupport v) :
    HasCompactSupport (LapF V dV v) := by
  unfold LapF
  refine hasCompactSupport_finset_sum Finset.univ fun a _ => ?_
  have hd : HasCompactSupport (dir (V a) v) := hasCompactSupport_dir hv (V a)
  have h1 : HasCompactSupport (dir (V a) (dir (V a) v)) :=
    hasCompactSupport_dir hd (V a)
  have h2 : HasCompactSupport (fun y => dV a y * dir (V a) v y) := hd.mul_left
  exact h1.add h2

lemma hasCompactSupport_crossField
    {α β : Type*} [Fintype α] [Fintype β]
    {V : α → RealConeModel κ ι → RealConeModel κ ι}
    {W : β → RealConeModel κ ι → RealConeModel κ ι}
    {dW : β → RealConeModel κ ι → ℝ}
    {v : RealConeModel κ ι → ℝ} (hv : HasCompactSupport v) :
    HasCompactSupport (crossField V W dW v) := by
  unfold crossField
  have hLap : HasCompactSupport (LapF W dW v) := hasCompactSupport_LapF hv
  have hgradV : HasCompactSupport (gradF V v) := hasCompactSupport_gradF hv
  have hfirst : HasCompactSupport (fun y => LapF W dW v y • gradF V v y) :=
    hLap.smul_right
  have hsecond : HasCompactSupport
      (fun y => ∑ a : α, (dir (V a) v y) • gradF W (dir (V a) v) y) := by
    refine hasCompactSupport_finset_sum Finset.univ fun a _ => ?_
    have hd : HasCompactSupport (dir (V a) v) := hasCompactSupport_dir hv (V a)
    have hgradW : HasCompactSupport (gradF W (dir (V a) v)) := hasCompactSupport_gradF hd
    exact hd.smul_right
  exact hfirst.sub hsecond

lemma norm_gradF_le {α : Type*} [Fintype α]
    {V : α → RealConeModel κ ι → RealConeModel κ ι}
    {f : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    {Mf MV : ℝ} (hMf : 0 ≤ Mf) (hMV : 0 ≤ MV)
    (hdir : ∀ a, |dir (V a) f y| ≤ Mf)
    (hVb : ∀ a, ‖V a y‖ ≤ MV) :
    ‖gradF V f y‖ ≤ (Fintype.card α : ℝ) * (Mf * MV) := by
  unfold gradF
  calc ‖∑ a : α, dir (V a) f y • V a y‖
      ≤ ∑ a : α, ‖dir (V a) f y • V a y‖ := norm_sum_le _ _
    _ ≤ ∑ _a : α, Mf * MV := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hdir a) (hVb a) (norm_nonneg _) hMf
    _ = (Fintype.card α : ℝ) * (Mf * MV) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma norm_crossField_le
    {α β : Type*} [Fintype α] [Fintype β]
    {V : α → RealConeModel κ ι → RealConeModel κ ι}
    {W : β → RealConeModel κ ι → RealConeModel κ ι}
    {dW : β → RealConeModel κ ι → ℝ}
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    {M_L M_V M_mix M_fV M_fW : ℝ}
    (hML : 0 ≤ M_L) (hMV : 0 ≤ M_V) (hMx : 0 ≤ M_mix)
    (hMfV : 0 ≤ M_fV) (hMfW : 0 ≤ M_fW)
    (hL : |LapF W dW v y| ≤ M_L)
    (hdirV : ∀ a, |dir (V a) v y| ≤ M_V)
    (hmix : ∀ a b, |dir (W b) (dir (V a) v) y| ≤ M_mix)
    (hfV : ∀ a, ‖V a y‖ ≤ M_fV)
    (hfW : ∀ b, ‖W b y‖ ≤ M_fW) :
    ‖crossField V W dW v y‖ ≤
      M_L * ((Fintype.card α : ℝ) * (M_V * M_fV)) +
        (Fintype.card α : ℝ) * (M_V * ((Fintype.card β : ℝ) * (M_mix * M_fW))) := by
  unfold crossField
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖LapF W dW v y • gradF V v y‖ ≤
      M_L * ((Fintype.card α : ℝ) * (M_V * M_fV)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hL (norm_gradF_le hMV hMfV hdirV hfV) (norm_nonneg _) hML
  have h2 : ‖∑ a : α, (dir (V a) v y) • gradF W (dir (V a) v) y‖ ≤
      (Fintype.card α : ℝ) *
        (M_V * ((Fintype.card β : ℝ) * (M_mix * M_fW))) := by
    calc ‖∑ a : α, (dir (V a) v y) • gradF W (dir (V a) v) y‖
        ≤ ∑ a : α, ‖(dir (V a) v y) • gradF W (dir (V a) v) y‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _a : α, M_V * ((Fintype.card β : ℝ) * (M_mix * M_fW)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hgradW : ‖gradF W (dir (V a) v) y‖ ≤
              (Fintype.card β : ℝ) * (M_mix * M_fW) :=
            norm_gradF_le hMx hMfW (fun b => hmix a b) hfW
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hdirV a) hgradW (norm_nonneg _) hMV
      _ = (Fintype.card α : ℝ) *
            (M_V * ((Fintype.card β : ℝ) * (M_mix * M_fW))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [h1, h2]

lemma integrable_of_bound_on_regular
    {f : RealConeModel κ ι → ℝ} {M : ℝ}
    (hfreg : ContinuousOn f (regularModel κ ι))
    (hb : ∀ y ∈ regularModel κ ι, |f y| ≤ M)
    (hc : HasCompactSupport f) : Integrable f volume := by
  have hmeas : AEStronglyMeasurable f volume := aestronglyMeasurable_of_continuousOn_regular hfreg
  have hbae : ∀ᵐ y : RealConeModel κ ι, |f y| ≤ M := by
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    exact hb y hy
  obtain ⟨R, hR⟩ := exists_ball_zero_of_hasCompactSupport hc
  refine integrable_of_ae_bound_of_ae_zero_outside (R := R) hmeas hbae ?_
  exact Filter.Eventually.of_forall hR

/-- Integrated form of `cross_div_identity`: the integral of the product of the two factor
Laplacians equals the integral of the sum of squares of the mixed second derivatives. -/
lemma integral_crossField_eq
    {α β : Type*} [Fintype α] [Fintype β]
    {V : α → RealConeModel κ ι → RealConeModel κ ι}
    {W : β → RealConeModel κ ι → RealConeModel κ ι}
    {dV : α → RealConeModel κ ι → ℝ}
    {dW : β → RealConeModel κ ι → ℝ}
    {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι))
    (hv_supp : HasCompactSupport v)
    (hV : ∀ a, ContDiffOn ℝ 2 (V a) (regularModel κ ι))
    (hW : ∀ b, ContDiffOn ℝ 2 (W b) (regularModel κ ι))
    (hdV : ∀ a, ContDiffOn ℝ 1 (dV a) (regularModel κ ι))
    (hdW : ∀ b, ContDiffOn ℝ 1 (dW b) (regularModel κ ι))
    (hdivV : ∀ a, ∀ y ∈ regularModel κ ι, divergence (V a) y = dV a y)
    (hdivW : ∀ b, ∀ y ∈ regularModel κ ι, divergence (W b) y = dW b y)
    (hcomm : ∀ a b (g : RealConeModel κ ι → ℝ),
      ContDiffOn ℝ 2 g (regularModel κ ι) → ∀ x ∈ regularModel κ ι,
        dir (V a) (dir (W b) g) x = dir (W b) (dir (V a) g) x)
    (hcomm_divV : ∀ a b, ∀ x ∈ regularModel κ ι, dir (V a) (dW b) x = 0)
    (hcomm_divW : ∀ b a, ∀ x ∈ regularModel κ ι, dir (W b) (dV a) x = 0)
    {ML MW MV Mmix MfV MfW : ℝ}
    (hML : 0 ≤ ML) (hMW : 0 ≤ MW) (hMV : 0 ≤ MV) (hMmix : 0 ≤ Mmix)
    (hMfV : 0 ≤ MfV) (hMfW : 0 ≤ MfW)
    (hLapV : ∀ y ∈ regularModel κ ι, |LapF V dV v y| ≤ ML)
    (hLapW : ∀ y ∈ regularModel κ ι, |LapF W dW v y| ≤ MW)
    (hdirV : ∀ y ∈ regularModel κ ι, ∀ a, |dir (V a) v y| ≤ MV)
    (hmix : ∀ y ∈ regularModel κ ι, ∀ a b,
      |dir (W b) (dir (V a) v) y| ≤ Mmix)
    (hfV : ∀ y ∈ regularModel κ ι, ∀ a, ‖V a y‖ ≤ MfV)
    (hfW : ∀ y ∈ regularModel κ ι, ∀ b, ‖W b y‖ ≤ MfW) :
    ∫ y, LapF V dV v y * LapF W dW v y =
      ∫ y, ∑ a : α, ∑ b : β, (dir (W b) (dir (V a) v) y) ^ 2 := by
  classical
  have hreg_open := isOpen_regularModel (κ := κ) (ι := ι)
  -- smoothness and support of the cross field
  have hcross_smooth : ContDiffOn ℝ 1 (crossField V W dW v) (regularModel κ ι) :=
    contDiffOn_crossField hv hV hW hdW
  have hcross_supp : HasCompactSupport (crossField V W dW v) :=
    hasCompactSupport_crossField hv_supp
  -- uniform bound for the cross field
  let Mcross : ℝ :=
    MW * ((Fintype.card α : ℝ) * (MV * MfV)) +
      (Fintype.card α : ℝ) * (MV * ((Fintype.card β : ℝ) * (Mmix * MfW)))
  have hcross_bound : ∀ y ∈ regularModel κ ι, ‖crossField V W dW v y‖ ≤ Mcross := by
    intro y hy
    exact norm_crossField_le hMW hMV hMmix hMfV hMfW
      (hLapW y hy) (hdirV y hy) (hmix y hy) (hfV y hy) (hfW y hy)
  -- product and mixed sum are bounded and compactly supported
  have hLapV_smooth : ContDiffOn ℝ 1 (LapF V dV v) (regularModel κ ι) :=
    contDiffOn_LapF hv hV hdV
  have hLapW_smooth : ContDiffOn ℝ 1 (LapF W dW v) (regularModel κ ι) :=
    contDiffOn_LapF hv hW hdW
  have hLapV_supp : HasCompactSupport (LapF V dV v) := hasCompactSupport_LapF hv_supp
  have hLapW_supp : HasCompactSupport (LapF W dW v) := hasCompactSupport_LapF hv_supp
  have hprod_cont : ContinuousOn (fun y => LapF V dV v y * LapF W dW v y) (regularModel κ ι) :=
    hLapV_smooth.continuousOn.mul hLapW_smooth.continuousOn
  have hprod_bound : ∀ y ∈ regularModel κ ι,
      |LapF V dV v y * LapF W dW v y| ≤ ML * MW := by
    intro y hy
    rw [abs_mul]
    exact mul_le_mul (hLapV y hy) (hLapW y hy) (abs_nonneg _) hML
  have hprod_supp : HasCompactSupport (fun y => LapF V dV v y * LapF W dW v y) :=
    hLapV_supp.mul_right
  have hprod_int : Integrable (fun y => LapF V dV v y * LapF W dW v y) volume :=
    integrable_of_bound_on_regular hprod_cont hprod_bound hprod_supp
  -- mixed derivative sum
  have hmix_cont : ContinuousOn
      (fun y => ∑ a : α, ∑ b : β, (dir (W b) (dir (V a) v) y) ^ 2)
      (regularModel κ ι) := by
    refine continuousOn_finsetSum Finset.univ fun a _ => ?_
    refine continuousOn_finsetSum Finset.univ fun b _ => ?_
    have hdirV_smooth : ContDiffOn ℝ 2 (dir (V a) v) (regularModel κ ι) :=
      contDiffOn_dir_two_reg hv (hV a)
    have hdir2 : ContDiffOn ℝ 1 (dir (W b) (dir (V a) v)) (regularModel κ ι) :=
      contDiffOn_dir_one_reg hdirV_smooth ((hW b).of_le (by norm_num))
    exact (hdir2.continuousOn).pow 2
  have hmix_bound : ∀ y ∈ regularModel κ ι,
      |∑ a : α, ∑ b : β, (dir (W b) (dir (V a) v) y) ^ 2| ≤
        (Fintype.card α : ℝ) * ((Fintype.card β : ℝ) * Mmix ^ 2) := by
    intro y hy
    have hnonneg : ∀ a b, 0 ≤ (dir (W b) (dir (V a) v) y) ^ 2 := fun a b => sq_nonneg _
    have h1 : |∑ a : α, ∑ b : β, (dir (W b) (dir (V a) v) y) ^ 2| =
        ∑ a : α, ∑ b : β, (dir (W b) (dir (V a) v) y) ^ 2 := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hnonneg a b)]
    rw [h1]
    calc ∑ a : α, ∑ b : β, (dir (W b) (dir (V a) v) y) ^ 2
        ≤ ∑ a : α, ∑ _b : β, Mmix ^ 2 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have h := hmix y hy a b
          have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
          simpa [sq_abs] using h'
      _ = (Fintype.card α : ℝ) * ((Fintype.card β : ℝ) * Mmix ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmix_supp : HasCompactSupport
      (fun y => ∑ a : α, ∑ b : β, (dir (W b) (dir (V a) v) y) ^ 2) := by
    refine hasCompactSupport_finset_sum Finset.univ fun a _ => ?_
    refine hasCompactSupport_finset_sum Finset.univ fun b _ => ?_
    have hdirV_supp : HasCompactSupport (dir (V a) v) := hasCompactSupport_dir hv_supp (V a)
    have hdir2_supp : HasCompactSupport (dir (W b) (dir (V a) v)) :=
      hasCompactSupport_dir hdirV_supp (W b)
    refine hdir2_supp.mono' ?_
    intro y hy
    rw [Function.mem_support] at hy
    apply subset_closure
    rw [Function.mem_support]
    intro hz
    apply hy
    simp [hz]
  have hmix_int : Integrable
      (fun y => ∑ a : α, ∑ b : β, (dir (W b) (dir (V a) v) y) ^ 2) volume :=
    integrable_of_bound_on_regular hmix_cont hmix_bound hmix_supp
  -- the pointwise divergence identity almost everywhere
  have hpt : (fun y => divergence (crossField V W dW v) y) =ᵐ[volume]
      fun y => LapF V dV v y * LapF W dW v y -
        ∑ a : α, ∑ b : β, (dir (W b) (dir (V a) v) y) ^ 2 := by
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    exact cross_div_identity V W dV dW hy hv hV hW hdV hdW (fun a => hdivV a y hy)
      (fun b => hdivW b y hy) hcomm hcomm_divV hcomm_divW
  have hdiv_int : Integrable (fun y => divergence (crossField V W dW v) y) volume := by
    refine (hprod_int.sub hmix_int).congr ?_
    filter_upwards [hpt] with y hy
    exact hy.symm
  have hzero : ∫ y, divergence (crossField V W dW v) y = 0 :=
    integral_divergence_eq_zero' hcross_smooth
      ⟨Mcross, hcross_bound⟩
      (exists_ball_zero_of_hasCompactSupport hcross_supp) hdiv_int
  have hEq : ∫ y, (LapF V dV v y * LapF W dW v y -
      ∑ a : α, ∑ b : β, (dir (W b) (dir (V a) v) y) ^ 2) = 0 := by
    rw [← hzero]
    exact (integral_congr_ae hpt).symm
  have hsub := integral_sub hprod_int hmix_int
  rw [hsub] at hEq
  linarith

/-! ### Uniform factor data -/

noncomputable def coneB (β : κ → ConeAngle) : ℝ :=
  1 + ∑ a, ((β a).beta)⁻¹

lemma one_le_coneB (β : κ → ConeAngle) : 1 ≤ coneB β := by
  unfold coneB
  have hsum : 0 ≤ ∑ a, ((β a).beta)⁻¹ :=
    Finset.sum_nonneg fun a _ => inv_nonneg.mpr (β a).pos.le
  linarith

lemma coneB_nonneg (β : κ → ConeAngle) : 0 ≤ coneB β :=
  le_trans zero_le_one (one_le_coneB β)

lemma inv_beta_le_coneB (β : κ → ConeAngle) (a : κ) :
    ((β a).beta)⁻¹ ≤ coneB β := by
  unfold coneB
  have hterm : ((β a).beta)⁻¹ ≤ ∑ b, ((β b).beta)⁻¹ :=
    Finset.single_le_sum (f := fun b => ((β b).beta)⁻¹)
      (fun b _ => inv_nonneg.mpr (β b).pos.le) (Finset.mem_univ a)
  linarith

noncomputable def euclField2 (i : ι) (j : Fin 2) :
    RealConeModel κ ι → RealConeModel κ ι :=
  if j = 0 then euclField (κ := κ) i () else fun _ => 0

@[simp] lemma euclField_unit (i : ι) :
    euclField (κ := κ) (ι := ι) i () =
      fun _ : RealConeModel κ ι => vfS (κ := κ) i := rfl

@[simp] lemma euclField2_zero (i : ι) :
    euclField2 (κ := κ) i 0 = euclField (κ := κ) i () := by
  unfold euclField2
  exact if_pos rfl

@[simp] lemma euclField2_one (i : ι) :
    euclField2 (κ := κ) i 1 = fun _ : RealConeModel κ ι => (0 : RealConeModel κ ι) := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  unfold euclField2
  exact if_neg h

lemma contDiffOn_euclField2 (i : ι) (j : Fin 2) :
    ContDiffOn ℝ 2 (euclField2 (κ := κ) i j) (regularModel κ ι) := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [euclField2_zero]
    exact contDiffOn_euclField (κ := κ) (ι := ι) i ()
  · rw [euclField2_one]
    exact contDiffOn_const

lemma divergence_zero_field (y : RealConeModel κ ι) :
    divergence (fun _ : RealConeModel κ ι => (0 : RealConeModel κ ι)) y = 0 := by
  unfold divergence
  apply Finset.sum_eq_zero
  intro k _
  simp

lemma divergence_euclField2 (i : ι) (j : Fin 2) (y : RealConeModel κ ι) :
    divergence (euclField2 (κ := κ) i j) y = 0 := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [euclField2_zero]
    rw [divergence_euclField]
    rfl
  · rw [euclField2_one]
    exact divergence_zero_field y

noncomputable def factorField (β : κ → ConeAngle) :
    κ ⊕ ι → Fin 2 → RealConeModel κ ι → RealConeModel κ ι
  | .inl a => coneField β a
  | .inr i => euclField2 (κ := κ) i

noncomputable def factorDiv (β : κ → ConeAngle) :
    κ ⊕ ι → Fin 2 → RealConeModel κ ι → ℝ
  | .inl a => coneDiv (ι := ι) a
  | .inr _ => fun _ _ => 0

@[simp] lemma factorField_inl (β : κ → ConeAngle) (a : κ) (j : Fin 2) :
    factorField (ι := ι) β (Sum.inl a) j = coneField (ι := ι) β a j := rfl

@[simp] lemma factorField_inr (β : κ → ConeAngle) (i : ι) (j : Fin 2) :
    factorField (κ := κ) β (Sum.inr i) j = euclField2 (κ := κ) i j := rfl

@[simp] lemma factorDiv_inl (β : κ → ConeAngle) (a : κ) (j : Fin 2) :
    factorDiv (ι := ι) β (Sum.inl a) j = coneDiv (ι := ι) a j := rfl

@[simp] lemma factorDiv_inr (β : κ → ConeAngle) (i : ι) (j : Fin 2) :
    factorDiv (κ := κ) β (Sum.inr i) j = fun _ : RealConeModel κ ι => (0 : ℝ) := rfl

lemma contDiffOn_factorField (β : κ → ConeAngle) (f : κ ⊕ ι) (j : Fin 2) :
    ContDiffOn ℝ 2 (factorField β f j) (regularModel κ ι) := by
  cases f with
  | inl a => exact contDiffOn_coneField β a j
  | inr i => exact contDiffOn_euclField2 i j

lemma contDiffOn_factorDiv (β : κ → ConeAngle) (f : κ ⊕ ι) (j : Fin 2) :
    ContDiffOn ℝ 1 (factorDiv β f j) (regularModel κ ι) := by
  cases f with
  | inl a => exact contDiffOn_coneDiv a j
  | inr _ => exact contDiffOn_const

lemma divergence_factorField (β : κ → ConeAngle) (f : κ ⊕ ι) (j : Fin 2)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    divergence (factorField β f j) y = factorDiv β f j y := by
  cases f with
  | inl a => exact divergence_coneField β a j hy
  | inr i =>
      change divergence (euclField2 (κ := κ) i j) y = 0
      exact divergence_euclField2 i j y

lemma dir_zero_field (g : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    dir (fun _ : RealConeModel κ ι => (0 : RealConeModel κ ι)) g y = 0 := by
  change fderiv ℝ g y 0 = 0
  exact map_zero _

@[simp] lemma dir_zero_field_fun (g : RealConeModel κ ι → ℝ) :
    dir (fun _ : RealConeModel κ ι => (0 : RealConeModel κ ι)) g = 0 := by
  funext y
  exact dir_zero_field g y

lemma LapF_eucl2_eq (β : κ → ConeAngle) (i : ι) {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    LapF (euclField2 (κ := κ) i) (factorDiv β (Sum.inr i)) v y =
      (D2Op.ss (β := β) (ι := ι) i i).eval v y := by
  rw [← LapF_eucl_eq β i hv hy]
  unfold LapF
  rw [Fin.sum_univ_two]
  rw [euclField2_zero, euclField2_one]
  have h0 : factorDiv β (Sum.inr i) 0 y = 0 := rfl
  have h1 : factorDiv β (Sum.inr i) 1 y = 0 := rfl
  rw [h0, h1]
  rw [Fintype.sum_unique]
  simp [euclDiv, dir_zero_field]

lemma LapF_factorField_eq (β : κ → ConeAngle) (f : κ ⊕ ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    LapF (factorField β f) (factorDiv β f) v y =
      match f with
      | .inl a => (D2Op.lap (β := β) (ι := ι) a).eval v y
      | .inr i => (D2Op.ss (β := β) (ι := ι) i i).eval v y := by
  cases f with
  | inl a => exact LapF_cone_eq β a hv hy
  | inr i => exact LapF_eucl2_eq β i hv hy

lemma norm_coneField_le (β : κ → ConeAngle) {a : κ} {j : Fin 2}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    ‖coneField β a j y‖ ≤ coneB β := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [coneField_zero, norm_vfX (a := a) (y := y) (hy a)]
    exact one_le_coneB β
  · rw [coneField_one, norm_vfY β (hy a)]
    exact inv_beta_le_coneB β a

lemma norm_euclField2_le (β : κ → ConeAngle) (i : ι) (j : Fin 2)
    (y : RealConeModel κ ι) :
    ‖euclField2 (κ := κ) i j y‖ ≤ coneB β := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [euclField2_zero]
    have h : euclField (κ := κ) (ι := ι) i () = fun _ : RealConeModel κ ι => vfS (κ := κ) i := rfl
    rw [h, norm_vfS]
    exact one_le_coneB β
  · rw [euclField2_one]
    simp [coneB_nonneg β]

lemma norm_factorField_le (β : κ → ConeAngle) (f : κ ⊕ ι) (j : Fin 2)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    ‖factorField β f j y‖ ≤ coneB β := by
  cases f with
  | inl a => exact norm_coneField_le β hy
  | inr i => exact norm_euclField2_le β i j y

lemma abs_dir_le_of_fderiv_bound
    {V : RealConeModel κ ι → RealConeModel κ ι} {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} {M B : ℝ} (hM0 : 0 ≤ M)
    (hM : ‖fderiv ℝ v y‖ ≤ M) (hV : ‖V y‖ ≤ B) :
    |dir V v y| ≤ M * B := by
  have hop := (fderiv ℝ v y).le_opNorm (V y)
  have h2 := hop.trans (mul_le_mul hM hV (norm_nonneg _) hM0)
  simpa [dir, Real.norm_eq_abs] using h2

lemma abs_dir_factorField_le (β : κ → ConeAngle) {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ‖fderiv ℝ v y‖ ≤ M) (f : κ ⊕ ι) (j : Fin 2) :
    |dir (factorField β f j) v y| ≤ M * coneB β :=
  abs_dir_le_of_fderiv_bound hM0 hM (norm_factorField_le β f j hy)

lemma comm_factorField (β : κ → ConeAngle) {f g : κ ⊕ ι} (hfg : f ≠ g)
    {h : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hh : ContDiffOn ℝ 2 h (regularModel κ ι))
    (j k : Fin 2) :
    dir (factorField β f j) (dir (factorField β g k) h) y =
      dir (factorField β g k) (dir (factorField β f j) h) y := by
  cases f with
  | inl a =>
    cases g with
    | inl b =>
        simp only [factorField_inl]
        have hab : a ≠ b := by
          intro hab; exact hfg (by simp [hab])
        exact comm_cone_cone β hab hy hh j k
    | inr i =>
        simp only [factorField_inl, factorField_inr]
        rcases fin2_eq_zero_or_one k with rfl | rfl
        · rw [euclField2_zero]
          exact comm_cone_eucl β a i hy hh j ()
        · rw [euclField2_one]
          simp
  | inr i =>
    cases g with
    | inl a =>
        simp only [factorField_inl, factorField_inr]
        rcases fin2_eq_zero_or_one j with rfl | rfl
        · rw [euclField2_zero]
          exact (comm_cone_eucl β a i hy hh k ()).symm
        · rw [euclField2_one]
          simp
    | inr j' =>
        simp only [factorField_inr]
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
          rcases fin2_eq_zero_or_one k with rfl | rfl
        · rw [euclField2_zero, euclField2_zero]
          exact comm_eucl_eucl β i j' hy hh () ()
        · rw [euclField2_zero, euclField2_one]
          simp
        · rw [euclField2_one, euclField2_zero]
          simp
        · rw [euclField2_one, euclField2_one]

lemma dir_factorDiv_eq_zero (β : κ → ConeAngle) {f g : κ ⊕ ι} (hfg : f ≠ g)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (j k : Fin 2) :
    dir (factorField β f j) (factorDiv β g k) y = 0 := by
  cases f with
  | inl a =>
    cases g with
    | inl b =>
        simp only [factorField_inl, factorDiv_inl]
        have hab : a ≠ b := by
          intro hab; exact hfg (by simp [hab])
        rcases fin2_eq_zero_or_one j with rfl | rfl
        · rw [coneField_zero]
          refine dir_coneDiv_eq_zero b k hy (vfX a) ?_
          rw [cone_vfX_of_ne (Ne.symm hab)]
        · rw [coneField_one]
          refine dir_coneDiv_eq_zero b k hy (vfY β a) ?_
          rw [cone_vfY_of_ne β (Ne.symm hab)]
    | inr i =>
        simp only [factorField_inl, factorDiv_inr]
        simp [dir_zero]
  | inr i =>
    cases g with
    | inl b =>
        simp only [factorField_inr, factorDiv_inl]
        rcases fin2_eq_zero_or_one j with rfl | rfl
        · rw [euclField2_zero]
          refine dir_coneDiv_eq_zero b k hy (euclField (κ := κ) i ()) ?_
          have h : euclField (κ := κ) (ι := ι) i () = fun _ : RealConeModel κ ι => vfS (κ := κ) i := rfl
          rw [h]
          simp [cone_vfS]
        · rw [euclField2_one]
          exact dir_zero_field _ y
    | inr j' =>
        simp only [factorField_inr, factorDiv_inr]
        simp [dir_zero]

lemma dir_X_dir_R_eq (β : κ → ConeAngle) {a b : κ} (hab : a ≠ b)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffAt ℝ 2 v y) :
    dir (vfX a) (dir (vfR b) v) y =
      (β b).beta * ‖y.cone b‖ * dir (vfX a) (dir (vfY β b) v) y := by
  have hloc : (dir (vfR b) v) =ᶠ[𝓝 y]
      fun z => ((β b).beta * ‖z.cone b‖) * dir (vfY β b) v z := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    exact dir_R_eq_mul_dir_Y β b hz
  rw [dir_congr_eventually (V := vfX a) hloc]
  have hdiff_r : DifferentiableAt ℝ
      (fun z : RealConeModel κ ι => (β b).beta * ‖z.cone b‖) y :=
    (differentiableAt_r b hy).const_mul (β b).beta
  have hdiff_q : DifferentiableAt ℝ (dir (vfY β b) v) y :=
    differentiableAt_dir_Y β b hv hy
  rw [dir_mul hdiff_r hdiff_q]
  have hXr : dir (vfX (ι := ι) a) (fun z : RealConeModel κ ι => ‖z.cone b‖) y = 0 :=
    dir_r_eq_zero_of_cone_zero b hy (vfX a) (cone_vfX_of_ne (Ne.symm hab) y)
  have hXc : dir (vfX (ι := ι) a)
      (fun z : RealConeModel κ ι => (β b).beta * ‖z.cone b‖) y = 0 := by
    rw [dir_const_mul _ (differentiableAt_r b hy), hXr, mul_zero]
  rw [hXc, mul_zero, add_zero]

lemma dir_R_dir_R_cross (β : κ → ConeAngle) {a b : κ} (hab : a ≠ b)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffAt ℝ 2 v y) :
    dir (vfR a) (dir (vfR b) v) y =
      ((β a).beta * ‖y.cone a‖) * ((β b).beta * ‖y.cone b‖) *
        dir (vfY β a) (dir (vfY β b) v) y := by
  have hloc : (dir (vfR b) v) =ᶠ[𝓝 y]
      fun z => ((β b).beta * ‖z.cone b‖) * dir (vfY β b) v z := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    exact dir_R_eq_mul_dir_Y β b hz
  rw [dir_congr_eventually (V := vfR a) hloc]
  rw [dir_R_eq_mul_dir_Y β a hy]
  have hdiff_r : DifferentiableAt ℝ
      (fun z : RealConeModel κ ι => (β b).beta * ‖z.cone b‖) y :=
    (differentiableAt_r b hy).const_mul (β b).beta
  have hdiff_q : DifferentiableAt ℝ (dir (vfY β b) v) y :=
    differentiableAt_dir_Y β b hv hy
  have hYa_rb : dir (vfY β a) (fun z : RealConeModel κ ι => ‖z.cone b‖) y = 0 :=
    dir_r_eq_zero_of_cone_zero b hy (vfY β a) (cone_vfY_of_ne β (Ne.symm hab) y)
  have hYa_c : dir (vfY β a)
      (fun z : RealConeModel κ ι => (β b).beta * ‖z.cone b‖) y = 0 := by
    rw [dir_const_mul _ (differentiableAt_r b hy), hYa_rb, mul_zero]
  rw [dir_mul hdiff_r hdiff_q, hYa_c, mul_zero, add_zero]
  ring

lemma rr_eval_eq_dir (β : κ → ConeAngle) {a b : κ} (hab : a ≠ b)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffAt ℝ 2 v y) :
    (D2Op.rr (β := β) (ι := ι) a b hab).eval v y =
      dir (vfOfVar (ι := ι) β (.r a)) (dir (vfOfVar (ι := ι) β (.r b)) v) y := by
  have h := pd_pd_eq_dir_dir β hy hv (ConeVar.r a) (ConeVar.r b)
  simpa [D2Op.eval, D2Op.apply, vfOfVar] using h

lemma rθ_eval_eq_dir (β : κ → ConeAngle) {a b : κ} (hab : a ≠ b)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffAt ℝ 2 v y) :
    (D2Op.rθ (β := β) (ι := ι) a b hab).eval v y =
      (β b).beta * dir (vfX a) (dir (vfY β b) v) y := by
  have h := pd_pd_eq_dir_dir β hy hv (ConeVar.r a) (ConeVar.θ b)
  unfold D2Op.eval
  rw [D2Op.apply]
  have hpolar : polarOf y (.r b) = ‖y.cone b‖ := rfl
  rw [hpolar, h]
  simp only [vfOfVar] at ⊢
  rw [dir_X_dir_R_eq β hab hy hv]
  have hr : ‖y.cone b‖ ≠ 0 := norm_ne_zero_iff.mpr (hy b)
  field_simp [hr]

lemma θθ_eval_eq_dir (β : κ → ConeAngle) {a b : κ} (hab : a ≠ b)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffAt ℝ 2 v y) :
    (D2Op.θθ (β := β) (ι := ι) a b hab).eval v y =
      (β a).beta * (β b).beta *
        dir (vfY β a) (dir (vfY β b) v) y := by
  have h := pd_pd_eq_dir_dir β hy hv (ConeVar.θ a) (ConeVar.θ b)
  unfold D2Op.eval
  rw [D2Op.apply]
  have hra : polarOf y (.r a) = ‖y.cone a‖ := rfl
  have hrb : polarOf y (.r b) = ‖y.cone b‖ := rfl
  rw [hra, hrb, h]
  simp only [vfOfVar] at ⊢
  rw [dir_R_dir_R_cross β hab hy hv]
  have hra0 : ‖y.cone a‖ ≠ 0 := norm_ne_zero_iff.mpr (hy a)
  have hrb0 : ‖y.cone b‖ ≠ 0 := norm_ne_zero_iff.mpr (hy b)
  field_simp [hra0, hrb0]

lemma rs_eval_eq_dir (β : κ → ConeAngle) (a : κ) (i : ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffAt ℝ 2 v y) :
    (D2Op.rs (β := β) (ι := ι) a i).eval v y =
      dir (vfOfVar (ι := ι) β (.r a)) (dir (vfOfVar (ι := ι) β (.s i)) v) y := by
  have h := pd_pd_eq_dir_dir β hy hv (ConeVar.r a) (ConeVar.s i)
  simpa [D2Op.eval, D2Op.apply, vfOfVar] using h

lemma θs_eval_eq_dir (β : κ → ConeAngle) (a : κ) (i : ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffAt ℝ 2 v y) :
    (D2Op.θs (β := β) (ι := ι) a i).eval v y =
      (β a).beta * dir (vfY β a) (dir (vfOfVar (ι := ι) β (.s i)) v) y := by
  have h := pd_pd_eq_dir_dir β hy hv (ConeVar.θ a) (ConeVar.s i)
  unfold D2Op.eval
  rw [D2Op.apply]
  have hpolar : polarOf y (.r a) = ‖y.cone a‖ := rfl
  rw [hpolar, h]
  simp only [vfOfVar] at ⊢
  rw [dir_R_eq_mul_dir_Y β a hy]
  have hr : ‖y.cone a‖ ≠ 0 := norm_ne_zero_iff.mpr (hy a)
  field_simp [hr]

lemma ss_eval_eq_dir (β : κ → ConeAngle) (i j : ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffAt ℝ 2 v y) :
    (D2Op.ss (β := β) (ι := ι) i j).eval v y =
      dir (vfOfVar (ι := ι) β (.s i)) (dir (vfOfVar (ι := ι) β (.s j)) v) y := by
  have h := pd_pd_eq_dir_dir β hy hv (ConeVar.s i) (ConeVar.s j)
  simpa [D2Op.eval, D2Op.apply, vfOfVar] using h
lemma coneB_sq_ge_one (β : κ → ConeAngle) : 1 ≤ (coneB β) ^ 2 := by
  have h := one_le_coneB β
  have h0 := coneB_nonneg β
  nlinarith

lemma abs_le_M_mul_coneB_sq (β : κ → ConeAngle) {M x : ℝ} (hM0 : 0 ≤ M)
    (h : |x| ≤ M) : |x| ≤ M * (coneB β) ^ 2 := by
  have hB2 := coneB_sq_ge_one β
  calc |x| ≤ M := h
    _ ≤ M * (coneB β) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hB2 hM0
      simpa using this

lemma abs_le_M_mul_coneB_sq_of_mul_le (β : κ → ConeAngle) {c x M : ℝ}
    (hc : 0 < c) (hcB : c⁻¹ ≤ (coneB β) ^ 2) (hM0 : 0 ≤ M)
    (h : |c * x| ≤ M) : |x| ≤ M * (coneB β) ^ 2 := by
  have hx : |x| ≤ M * c⁻¹ := by
    rw [abs_mul, abs_of_pos hc] at h
    have hmul : |x| * c ≤ M := by simpa [mul_comm] using h
    have hxdiv : |x| ≤ M / c := (le_div_iff₀ hc).mpr hmul
    simpa [div_eq_mul_inv] using hxdiv
  exact hx.trans (mul_le_mul_of_nonneg_left hcB hM0)

lemma zero_le_M_mul_coneB_sq (β : κ → ConeAngle) {M : ℝ} (hM0 : 0 ≤ M) :
    0 ≤ M * (coneB β) ^ 2 :=
  mul_nonneg hM0 (sq_nonneg _)

lemma inv_beta_le_coneB_sq (β : κ → ConeAngle) (a : κ) :
    ((β a).beta)⁻¹ ≤ (coneB β) ^ 2 := by
  have h1 := inv_beta_le_coneB β a
  have h2 := coneB_sq_ge_one β
  have h3 : coneB β ≤ (coneB β) ^ 2 := by
    have h0 := one_le_coneB β
    nlinarith
  exact h1.trans h3

lemma inv_beta_mul_le_coneB_sq (β : κ → ConeAngle) (a b : κ) :
    (((β a).beta * (β b).beta)⁻¹) ≤ (coneB β) ^ 2 := by
  rw [mul_inv]
  have hB1 := one_le_coneB β
  have hB2 := coneB_sq_ge_one β
  calc ((β a).beta)⁻¹ * ((β b).beta)⁻¹
      ≤ coneB β * coneB β := by
        refine mul_le_mul (inv_beta_le_coneB β a) (inv_beta_le_coneB β b)
          (inv_nonneg.mpr (β b).pos.le) (le_trans zero_le_one hB1)
    _ = (coneB β) ^ 2 := by ring

lemma abs_mixed_factorField_le (β : κ → ConeAngle)
    {f g : κ ⊕ ι} (hfg : f ≠ g)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι)
    (hv3 : ContDiffOn ℝ 3 v (regularModel κ ι))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hD : ∀ D : D2Op β ι, |D.eval v y| ≤ M)
    (j k : Fin 2) :
    |dir (factorField β g k) (dir (factorField β f j) v) y| ≤
      M * (coneB β) ^ 2 := by
  have hv2on : ContDiffOn ℝ 2 v (regularModel κ ι) := hv3.of_le (by norm_num)
  have hv2 : ContDiffAt ℝ 2 v y :=
    (hv3.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
  cases f with
  | inl a =>
    cases g with
    | inl b =>
        simp only [factorField_inl]
        have hab : a ≠ b := by
          intro hab; exact hfg (by simp [hab])
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
          rcases fin2_eq_zero_or_one k with rfl | rfl
        · simp only [coneField_zero]
          have hcomm := (comm_cone_cone β hab hy hv2on (0 : Fin 2) (0 : Fin 2)).symm
          simp only [coneField_zero] at hcomm
          have hDrr := rr_eval_eq_dir β hab hy hv2
          simp only [vfOfVar] at hDrr
          have hEq : dir (vfX b) (dir (vfX a) v) y =
              (D2Op.rr (β := β) (ι := ι) a b hab).eval v y := by
            rw [hDrr]
            exact hcomm
          rw [hEq]
          exact abs_le_M_mul_coneB_sq β hM0 (hD _)
        · simp only [coneField_zero, coneField_one]
          have hcomm := (comm_cone_cone β hab hy hv2on (0 : Fin 2) (1 : Fin 2)).symm
          simp only [coneField_zero, coneField_one] at hcomm
          have hDrθ := rθ_eval_eq_dir β hab hy hv2
          have hEq : (β b).beta * dir (vfY β b) (dir (vfX a) v) y =
              (D2Op.rθ (β := β) (ι := ι) a b hab).eval v y := by
            rw [hDrθ, hcomm]
          exact abs_le_M_mul_coneB_sq_of_mul_le β (β b).pos
            (inv_beta_le_coneB_sq β b) hM0 (by rw [hEq]; exact hD _)
        · simp only [coneField_zero, coneField_one]
          have hDrθ := rθ_eval_eq_dir β (Ne.symm hab) hy hv2
          have hEq : (β a).beta * dir (vfX b) (dir (vfY β a) v) y =
              (D2Op.rθ (β := β) (ι := ι) b a (Ne.symm hab)).eval v y := by
            rw [hDrθ]
          exact abs_le_M_mul_coneB_sq_of_mul_le β (β a).pos
            (inv_beta_le_coneB_sq β a) hM0 (by rw [hEq]; exact hD _)
        · simp only [coneField_one]
          have hcomm := comm_cone_cone β hab hy hv2on (1 : Fin 2) (1 : Fin 2)
          simp only [coneField_one] at hcomm
          have hDθθ := θθ_eval_eq_dir β hab hy hv2
          have hEq : ((β a).beta * (β b).beta) *
              dir (vfY β b) (dir (vfY β a) v) y =
              (D2Op.θθ (β := β) (ι := ι) a b hab).eval v y := by
            rw [hDθθ, ← hcomm]
          exact abs_le_M_mul_coneB_sq_of_mul_le β (mul_pos (β a).pos (β b).pos)
            (inv_beta_mul_le_coneB_sq β a b) hM0 (by rw [hEq]; exact hD _)
    | inr i =>
        simp only [factorField_inl, factorField_inr]
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
          rcases fin2_eq_zero_or_one k with rfl | rfl
        · simp only [coneField_zero, euclField2_zero, euclField_unit]
          have hcomm := (comm_cone_eucl β a i hy hv2on (0 : Fin 2) ()).symm
          simp only [coneField_zero, euclField_unit] at hcomm
          have hDrs := rs_eval_eq_dir β a i hy hv2
          simp only [vfOfVar] at hDrs
          have hEq : dir (fun _ : RealConeModel κ ι => vfS (κ := κ) i)
              (dir (vfX a) v) y = (D2Op.rs (β := β) (ι := ι) a i).eval v y := by
            rw [hDrs]
            exact hcomm
          rw [hEq]
          exact abs_le_M_mul_coneB_sq β hM0 (hD _)
        · simp only [euclField2_one]
          simp only [dir_zero_field_fun, Pi.zero_apply, dir_zero, abs_zero]
          exact zero_le_M_mul_coneB_sq β hM0
        · simp only [coneField_one, euclField2_zero, euclField_unit]
          have hcomm := (comm_cone_eucl β a i hy hv2on (1 : Fin 2) ()).symm
          simp only [coneField_one, euclField_unit] at hcomm
          have hDθs := θs_eval_eq_dir β a i hy hv2
          simp only [vfOfVar] at hDθs
          have hEq : (β a).beta *
              dir (fun _ : RealConeModel κ ι => vfS (κ := κ) i)
                (dir (vfY β a) v) y =
              (D2Op.θs (β := β) (ι := ι) a i).eval v y := by
            rw [hDθs]
            rw [hcomm]
          exact abs_le_M_mul_coneB_sq_of_mul_le β (β a).pos
            (inv_beta_le_coneB_sq β a) hM0 (by rw [hEq]; exact hD _)
        · simp only [euclField2_one, euclField2_one]
          simp only [dir_zero_field_fun, Pi.zero_apply, dir_zero, abs_zero]
          exact zero_le_M_mul_coneB_sq β hM0
  | inr i =>
    cases g with
    | inl a =>
        simp only [factorField_inl, factorField_inr]
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
          rcases fin2_eq_zero_or_one k with rfl | rfl
        · simp only [coneField_zero, euclField2_zero, euclField_unit]
          have hDrs := rs_eval_eq_dir β a i hy hv2
          simp only [vfOfVar] at hDrs
          have hEq : dir (vfX a) (dir (fun _ : RealConeModel κ ι => vfS (κ := κ) i) v) y =
              (D2Op.rs (β := β) (ι := ι) a i).eval v y := by
            rw [hDrs]
          rw [hEq]
          exact abs_le_M_mul_coneB_sq β hM0 (hD _)
        · simp only [coneField_one, euclField2_zero, euclField_unit]
          have hDθs := θs_eval_eq_dir β a i hy hv2
          simp only [vfOfVar] at hDθs
          have hEq : (β a).beta *
              dir (vfY β a) (dir (fun _ : RealConeModel κ ι => vfS (κ := κ) i) v) y =
              (D2Op.θs (β := β) (ι := ι) a i).eval v y := by
            rw [hDθs]
          exact abs_le_M_mul_coneB_sq_of_mul_le β (β a).pos
            (inv_beta_le_coneB_sq β a) hM0 (by rw [hEq]; exact hD _)
        · simp only [euclField2_one]
          simp only [dir_zero_field_fun, Pi.zero_apply, dir_zero, abs_zero]
          exact zero_le_M_mul_coneB_sq β hM0
        · simp only [euclField2_one]
          simp only [dir_zero_field_fun, Pi.zero_apply, dir_zero, abs_zero]
          exact zero_le_M_mul_coneB_sq β hM0
    | inr i' =>
        simp only [factorField_inr]
        have hii : i ≠ i' := by
          intro h; exact hfg (by simp [h])
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
          rcases fin2_eq_zero_or_one k with rfl | rfl
        · simp only [euclField2_zero, euclField_unit]
          have hcomm := (comm_eucl_eucl β i i' hy hv2on () ()).symm
          simp only [euclField_unit] at hcomm
          have hDss := ss_eval_eq_dir β i i' hy hv2
          simp only [vfOfVar] at hDss
          have hEq : dir (fun _ : RealConeModel κ ι => vfS (κ := κ) i')
              (dir (fun _ : RealConeModel κ ι => vfS (κ := κ) i) v) y =
              (D2Op.ss (β := β) (ι := ι) i i').eval v y := by
            rw [hDss]
            exact hcomm
          rw [hEq]
          exact abs_le_M_mul_coneB_sq β hM0 (hD _)
        · simp only [euclField2_one]
          simp only [dir_zero_field_fun, Pi.zero_apply, dir_zero, abs_zero]
          exact zero_le_M_mul_coneB_sq β hM0
        · simp only [euclField2_one]
          simp only [dir_zero_field_fun, Pi.zero_apply, dir_zero, abs_zero]
          exact zero_le_M_mul_coneB_sq β hM0
        · simp only [euclField2_one]
          simp only [dir_zero_field_fun, Pi.zero_apply, dir_zero, abs_zero]
          exact zero_le_M_mul_coneB_sq β hM0
noncomputable def factorLapVal (β : κ → ConeAngle) (f : κ ⊕ ι)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  match f with
  | .inl a => (D2Op.lap (β := β) (ι := ι) a).eval v y
  | .inr i => (D2Op.ss (β := β) (ι := ι) i i).eval v y

lemma LapF_factorField_eq_val (β : κ → ConeAngle) (f : κ ⊕ ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    LapF (factorField β f) (factorDiv β f) v y = factorLapVal β f v y := by
  cases f with
  | inl a => exact LapF_cone_eq β a hv hy
  | inr i => exact LapF_eucl2_eq β i hv hy

lemma abs_factorLapVal_le (β : κ → ConeAngle) (f : κ ⊕ ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffAt ℝ 2 v y)
    {M : ℝ} (hD : ∀ D : D2Op β ι, |D.eval v y| ≤ M) :
    |factorLapVal β f v y| ≤ M := by
  cases f with
  | inl a =>
      simpa [factorLapVal] using hD (D2Op.lap (β := β) (ι := ι) a)
  | inr i =>
      simpa [factorLapVal] using hD (D2Op.ss (β := β) (ι := ι) i i)

lemma paperLaplacian_eq_sum_factorLap (β : κ → ConeAngle)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    paperLaplacian β (fun c => v c.toModel) (polarOf y) =
      ∑ f : κ ⊕ ι, factorLapVal β f v y := by
  unfold paperLaplacian
  rw [Fintype.sum_sum_type]
  rfl

lemma integral_mul_le_integral_sum_sq
    {ρ : Type*} [Fintype ρ] {L : ρ → RealConeModel κ ι → ℝ}
    (hint : ∀ f g : ρ, Integrable (fun y => L f y * L g y) volume)
    (hnonneg : ∀ f g : ρ, 0 ≤ ∫ y, L f y * L g y)
    (f g : ρ) :
    ∫ y, L f y * L g y ≤ ∫ y, (∑ h : ρ, L h y) ^ 2 := by
  have hexp : (fun y : RealConeModel κ ι => (∑ h : ρ, L h y) ^ 2) =
      fun y => ∑ a : ρ, ∑ b : ρ, L a y * L b y := by
    funext y
    rw [sq, Finset.sum_mul_sum]
  rw [hexp]
  have hI : ∫ y, ∑ a : ρ, ∑ b : ρ, L a y * L b y =
      ∑ a : ρ, ∑ b : ρ, ∫ y, L a y * L b y := by
    rw [integral_finset_sum _ (fun a _ => integrable_finsetSum _ fun b _ => hint a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact integral_finset_sum _ fun b _ => hint a b
  rw [hI]
  have h1 : ∫ y, L f y * L g y ≤ ∑ b : ρ, ∫ y, L f y * L b y :=
    Finset.single_le_sum (fun b _ => hnonneg f b) (Finset.mem_univ g)
  have h2 : ∑ b : ρ, ∫ y, L f y * L b y ≤
      ∑ a : ρ, ∑ b : ρ, ∫ y, L a y * L b y :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hnonneg a b)
      (Finset.mem_univ f)
  exact h1.trans h2

lemma ae_factorLapVal_eq_LapF (β : κ → ConeAngle) (f : κ ⊕ ι)
    {v : RealConeModel κ ι → ℝ}
    (hv3 : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    (fun y => factorLapVal β f v y) =ᵐ[volume]
      fun y => LapF (factorField β f) (factorDiv β f) v y := by
  filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
  have hv2 : ContDiffAt ℝ 2 v y :=
    (hv3.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
  exact (LapF_factorField_eq_val β f hv2 hy).symm

lemma integrable_factorLapVal_mul (β : κ → ConeAngle) (f g : κ ⊕ ι)
    {v : RealConeModel κ ι → ℝ}
    (hv3 : ContDiffOn ℝ 3 v (regularModel κ ι))
    (hv_supp : HasCompactSupport v)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hLapf : ∀ y ∈ regularModel κ ι, |factorLapVal β f v y| ≤ M)
    (hLapg : ∀ y ∈ regularModel κ ι, |factorLapVal β g v y| ≤ M) :
    Integrable (fun y => factorLapVal β f v y * factorLapVal β g v y) volume := by
  have hf_smooth : ContDiffOn ℝ 1
      (LapF (factorField β f) (factorDiv β f) v) (regularModel κ ι) :=
    contDiffOn_LapF hv3 (fun j => contDiffOn_factorField β f j)
      (fun j => contDiffOn_factorDiv β f j)
  have hg_smooth : ContDiffOn ℝ 1
      (LapF (factorField β g) (factorDiv β g) v) (regularModel κ ι) :=
    contDiffOn_LapF hv3 (fun j => contDiffOn_factorField β g j)
      (fun j => contDiffOn_factorDiv β g j)
  have hf_bound : ∀ y ∈ regularModel κ ι,
      |LapF (factorField β f) (factorDiv β f) v y| ≤ M := by
    intro y hy
    have hv2 : ContDiffAt ℝ 2 v y :=
      (hv3.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
    rw [LapF_factorField_eq_val β f hv2 hy]
    exact hLapf y hy
  have hg_bound : ∀ y ∈ regularModel κ ι,
      |LapF (factorField β g) (factorDiv β g) v y| ≤ M := by
    intro y hy
    have hv2 : ContDiffAt ℝ 2 v y :=
      (hv3.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
    rw [LapF_factorField_eq_val β g hv2 hy]
    exact hLapg y hy
  have hprod_smooth : ContinuousOn
      (fun y => LapF (factorField β f) (factorDiv β f) v y *
        LapF (factorField β g) (factorDiv β g) v y) (regularModel κ ι) :=
    hf_smooth.continuousOn.mul hg_smooth.continuousOn
  have hprod_bound : ∀ y ∈ regularModel κ ι,
      |LapF (factorField β f) (factorDiv β f) v y *
        LapF (factorField β g) (factorDiv β g) v y| ≤ M * M := by
    intro y hy
    rw [abs_mul]
    exact mul_le_mul (hf_bound y hy) (hg_bound y hy) (abs_nonneg _) hM0
  have hprod_supp : HasCompactSupport
      (fun y => LapF (factorField β f) (factorDiv β f) v y *
        LapF (factorField β g) (factorDiv β g) v y) :=
    (hasCompactSupport_LapF hv_supp).mul_right
  have hprod_int : Integrable
      (fun y => LapF (factorField β f) (factorDiv β f) v y *
        LapF (factorField β g) (factorDiv β g) v y) volume :=
    integrable_of_bound_on_regular hprod_smooth hprod_bound hprod_supp
  refine hprod_int.congr ?_
  have hf_ae := ae_factorLapVal_eq_LapF β f hv3
  have hg_ae := ae_factorLapVal_eq_LapF β g hv3
  filter_upwards [hf_ae, hg_ae] with y hfy hgy
  rw [hfy, hgy]

lemma abs_deriv_le_of_periodic {g : ℝ → ℝ} {T C : ℝ} (hT : 0 < T)
    (hper : ∀ t, g (t + T) = g t)
    (hg : ContDiff ℝ 2 g) (hC0 : 0 ≤ C)
    (hbound : ∀ t, |deriv (deriv g) t| ≤ C) :
    ∀ t, |deriv g t| ≤ T * C := by
  intro t
  let f : ℝ → ℝ := deriv g
  have hf_diff : ∀ x, DifferentiableAt ℝ f x := fun x => hg.differentiable_deriv_two x
  have hf_cont : Continuous f := hg.continuous_deriv (by norm_num)
  have hg_deriv : ∀ x, HasDerivAt g (f x) x := by
    intro x
    exact (hg.differentiable (by norm_num) x).hasDerivAt
  have hTle : t ≤ t + T := by linarith
  have hzero : ∫ s in t..(t + T), f s = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := t + T)
      (fun s _ => hg_deriv s) (hf_cont.intervalIntegrable _ _)
    rw [h, hper t, sub_self]
  have hconst : ∫ s in t..(t + T), f t = T * f t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring_nf
  have havg : f t = (1 / T) * ∫ s in t..(t + T), (f t - f s) := by
    have hsub : ∫ s in t..(t + T), (f t - f s) =
        (∫ s in t..(t + T), f t) - (∫ s in t..(t + T), f s) := by
      exact intervalIntegral.integral_sub (μ := volume) (a := t) (b := t + T)
        (f := fun _ : ℝ => f t) (g := f)
        (intervalIntegrable_const (c := f t)) (hf_cont.intervalIntegrable _ _)
    rw [hsub, hzero, sub_zero, hconst]
    field_simp [hT.ne']
  have hlip : ∀ s ∈ Set.Icc t (t + T), |f t - f s| ≤ C * T := by
    intro s hs
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := f)
      (s := Set.Icc t (t + T)) (C := C)
      (fun x _ => hf_diff x)
      (fun x _ => by rw [Real.norm_eq_abs]; exact hbound x)
      (convex_Icc t (t + T)) hs (Set.left_mem_Icc.mpr hTle)
    have h1 : ‖f t - f s‖ ≤ C * ‖t - s‖ := by simpa using h
    have h2 : ‖t - s‖ ≤ T := by
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [hs.1]), neg_sub]
      linarith [hs.2]
    calc |f t - f s| = ‖f t - f s‖ := (Real.norm_eq_abs _).symm
      _ ≤ C * ‖t - s‖ := h1
      _ ≤ C * T := mul_le_mul_of_nonneg_left h2 hC0
  have hint_abs : |∫ s in t..(t + T), (f t - f s)| ≤
      ∫ s in t..(t + T), |f t - f s| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) hTle
        (f := fun s => f t - f s) (a := t) (b := t + T)
  have hmono : ∫ s in t..(t + T), |f t - f s| ≤ ∫ s in t..(t + T), (C * T) := by
    have h1 : Continuous fun s : ℝ => |f t - f s| := (continuous_const.sub hf_cont).abs
    refine intervalIntegral.integral_mono_on hTle ?_ intervalIntegrable_const ?_
    · exact h1.intervalIntegrable _ _
    · intro s hs
      exact hlip s hs
  have hval : ∫ s in t..(t + T), (C * T) = T * (C * T) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring_nf
  calc |f t| = |(1 / T) * ∫ s in t..(t + T), (f t - f s)| := congrArg abs havg
    _ = (1 / T) * |∫ s in t..(t + T), (f t - f s)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / T)]
    _ ≤ (1 / T) * ∫ s in t..(t + T), |f t - f s| := by
        gcongr
    _ ≤ (1 / T) * (T * (C * T)) := by
        gcongr
        exact hmono.trans_eq hval
    _ = T * C := by
        field_simp [hT.ne']

lemma angularCurve_mem_regularModel {c : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι)
    (a : κ) (t : ℝ) : angularCurve c a t ∈ regularModel κ ι := by
  intro b
  by_cases h : b = a
  · subst h
    rw [cone_angularCurve]
    exact polarMap_ne_zero (hc b)
  · have hcb : (angularCurve c a t).cone b = c.toModel.cone b := by
      simp [angularCurve, cone_coneIncl, h]
    rw [hcb, PolarPoint.cone_toModel]
    exact polarMap_ne_zero (hc b)

lemma angularCurve_periodic (c : PolarPoint κ ι) (a : κ) (t : ℝ) :
    angularCurve c a (t + 2 * Real.pi) = angularCurve c a t := by
  simp [angularCurve, polarMap_add_two_pi]

lemma contDiff_angularCurve (c : PolarPoint κ ι) (a : κ) :
    ContDiff ℝ 2 (angularCurve c a) := by
  unfold angularCurve
  have h1 : ContDiff ℝ 2 (fun t : ℝ => polarMap (c (.r a), t)) :=
    contDiff_polarMap.comp (contDiff_const.prodMk contDiff_id)
  exact contDiff_const.add ((coneIncl (ι := ι) a).contDiff.comp (h1.sub contDiff_const))

lemma deriv_angularCurve_comp (β : κ → ConeAngle) {c : PolarPoint κ ι}
    (hc : c ∈ regularPolar κ ι) (a : κ) {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) (t : ℝ) :
    deriv (fun t => v (angularCurve c a t)) t =
      dir (vfR a) v (angularCurve c a t) := by
  have hmem : angularCurve c a t ∈ regularModel κ ι := angularCurve_mem_regularModel hc a t
  have hv_at : DifferentiableAt ℝ v (angularCurve c a t) :=
    (hv.contDiffAt (isOpen_regularModel.mem_nhds hmem)).differentiableAt (by norm_num)
  have hcurve : HasDerivAt (angularCurve c a) (vfR a (angularCurve c a t)) t := by
    change HasDerivAt (angularCurve c a) (rotJ a (angularCurve c a t)) t
    rw [rotJ_angularCurve]
    exact hasDerivAt_angularCurve c a t
  have h := hv_at.hasFDerivAt.comp_hasDerivAt t hcurve
  simpa [Function.comp_def, dir] using h.deriv

lemma deriv_deriv_angularCurve_comp (β : κ → ConeAngle) {c : PolarPoint κ ι}
    (hc : c ∈ regularPolar κ ι) (a : κ) {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) (t : ℝ) :
    deriv (deriv (fun t => v (angularCurve c a t))) t =
      dir (vfR a) (dir (vfR a) v) (angularCurve c a t) := by
  have hderiv_eq : deriv (fun t => v (angularCurve c a t)) =
      fun t => dir (vfR a) v (angularCurve c a t) := by
    funext s
    exact deriv_angularCurve_comp β hc a hv s
  rw [hderiv_eq]
  have hmem : angularCurve c a t ∈ regularModel κ ι := angularCurve_mem_regularModel hc a t
  have hv2at : ContDiffAt ℝ 2 v (angularCurve c a t) :=
    (hv.contDiffAt (isOpen_regularModel.mem_nhds hmem)).of_le (by norm_num)
  have hf_diff : DifferentiableAt ℝ (dir (vfR a) v) (angularCurve c a t) :=
    differentiableAt_dir β hv2at (differentiableAt_vfR a _)
  have hcurve : HasDerivAt (angularCurve c a) (vfR a (angularCurve c a t)) t := by
    change HasDerivAt (angularCurve c a) (rotJ a (angularCurve c a t)) t
    rw [rotJ_angularCurve]
    exact hasDerivAt_angularCurve c a t
  exact (hf_diff.hasFDerivAt.comp_hasDerivAt t hcurve).deriv

lemma rrPure_eval_eq_dir (β : κ → ConeAngle) {a : κ} (h : (β a).beta < 1 / 2)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffAt ℝ 2 v y) :
    (D2Op.rrPure (β := β) (ι := ι) a h).eval v y =
      dir (vfOfVar (ι := ι) β (.r a)) (dir (vfOfVar (ι := ι) β (.r a)) v) y := by
  have hpd := pd_pd_eq_dir_dir β hy hv (ConeVar.r a) (ConeVar.r a)
  simpa [D2Op.eval, D2Op.apply, vfOfVar] using hpd

lemma θθPure_eval_eq_dir (β : κ → ConeAngle) {a : κ} (h : (β a).beta < 1 / 2)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffAt ℝ 2 v y) :
    (D2Op.θθPure (β := β) (ι := ι) a h).eval v y =
      (‖y.cone a‖ ^ 2)⁻¹ *
        dir (vfOfVar (ι := ι) β (.θ a)) (dir (vfOfVar (ι := ι) β (.θ a)) v) y := by
  have hpd := pd_pd_eq_dir_dir β hy hv (ConeVar.θ a) (ConeVar.θ a)
  unfold D2Op.eval
  rw [D2Op.apply]
  have hp : polarOf y (.r a) = ‖y.cone a‖ := rfl
  rw [hp, ← inv_pow, hpd]

lemma rθPure_eval_eq_dir (β : κ → ConeAngle) {a : κ} (h : (β a).beta < 1 / 2)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hv : ContDiffAt ℝ 2 v y) :
    (D2Op.rθPure (β := β) (ι := ι) a h).eval v y =
      (‖y.cone a‖)⁻¹ *
        dir (vfOfVar (ι := ι) β (.r a)) (dir (vfOfVar (ι := ι) β (.θ a)) v) y := by
  have hpd := pd_pd_eq_dir_dir β hy hv (ConeVar.r a) (ConeVar.θ a)
  unfold D2Op.eval
  rw [D2Op.apply]
  have hp : polarOf y (.r a) = ‖y.cone a‖ := rfl
  rw [hp, hpd]

lemma abs_dir_Y_le_mul_norm (β : κ → ConeAngle) {a : κ} (ha : (β a).beta < 1 / 2)
    {v : RealConeModel κ ι → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hD : ∀ y ∈ regularModel κ ι, ∀ D : D2Op β ι, |D.eval v y| ≤ M) :
    ∀ y ∈ regularModel κ ι,
      |dir (vfY β a) v y| ≤ (2 * Real.pi * coneB β * M) * ‖y.cone a‖ := by
  intro y hy
  let c : PolarPoint κ ι := polarOf y
  have hc : c ∈ regularPolar κ ι := fun b => polarOf_r_pos hy b
  let r : ℝ := ‖y.cone a‖
  have hrpos : 0 < r := norm_pos_iff.mpr (hy a)
  have hcr : c (.r a) = r := rfl
  let g : ℝ → ℝ := fun t => v (angularCurve c a t)
  have hg2 : ContDiff ℝ 2 g := by
    have hcomp : ContDiff ℝ 2 (fun t : ℝ => v (angularCurve c a t)) :=
      (hv.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp_contDiff
        (contDiff_angularCurve c a) (fun t => angularCurve_mem_regularModel hc a t)
    simpa [g, Function.comp_def] using hcomp
  have hper : ∀ t, g (t + 2 * Real.pi) = g t := by
    intro t
    simp [g, angularCurve_periodic c a t]
  have hbound2 : ∀ t, |deriv (deriv g) t| ≤ r ^ 2 * M := by
    intro t
    have hmem : angularCurve c a t ∈ regularModel κ ι := angularCurve_mem_regularModel hc a t
    have hv2_t : ContDiffAt ℝ 2 v (angularCurve c a t) :=
      (hv.contDiffAt (isOpen_regularModel.mem_nhds hmem)).of_le (by norm_num)
    have hsec : deriv (deriv g) t = dir (vfR a) (dir (vfR a) v) (angularCurve c a t) := by
      simpa [g] using deriv_deriv_angularCurve_comp β hc a hv t
    have hth := θθPure_eval_eq_dir (β := β) (a := a) ha hmem hv2_t
    simp only [vfOfVar] at hth
    have hrt : ‖(angularCurve c a t).cone a‖ = r := by
      rw [cone_angularCurve, norm_polarMap, hcr, abs_of_pos hrpos]
    have hdir_eq : dir (vfR a) (dir (vfR a) v) (angularCurve c a t) =
        r ^ 2 * (D2Op.θθPure (β := β) (ι := ι) a ha).eval v (angularCurve c a t) := by
      rw [hth, hrt]
      field_simp [hrpos.ne']
    have hDth := hD (angularCurve c a t) hmem (D2Op.θθPure (β := β) (ι := ι) a ha)
    rw [hsec, hdir_eq, abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left hDth (sq_nonneg r)
  have hC0 : 0 ≤ r ^ 2 * M := mul_nonneg (sq_nonneg r) hM0
  have hbound1 := abs_deriv_le_of_periodic (T := 2 * Real.pi) (C := r ^ 2 * M)
    (by nlinarith [Real.pi_pos]) hper hg2 hC0 hbound2
  have hd0 : deriv g (c (.θ a)) = dir (vfR a) v y := by
    have h := deriv_angularCurve_comp β hc a hv (c (.θ a))
    rw [angularCurve_self c a] at h
    have hyc : c.toModel = y := by simpa [c] using polarOf_toModel y
    simpa [g, hyc] using h
  have hval := hbound1 (c (.θ a))
  rw [hd0] at hval
  have hR := dir_R_eq_mul_dir_Y β a (g := v) hy
  have hineq : (β a).beta * r * |dir (vfY β a) v y| ≤
      2 * Real.pi * (r ^ 2 * M) := by
    have hrw : dir (vfR a) v y = (β a).beta * r * dir (vfY β a) v y := by
      rw [hR]
    rw [hrw, abs_mul, abs_mul, abs_of_pos (β a).pos, abs_of_pos hrpos] at hval
    linarith [hval]
  have hβpos : 0 < (β a).beta := (β a).pos
  have hq : |dir (vfY β a) v y| * ((β a).beta * r) ≤
      2 * Real.pi * (r ^ 2 * M) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hineq
  have hqdiv : |dir (vfY β a) v y| ≤
      (2 * Real.pi * (r ^ 2 * M)) / ((β a).beta * r) :=
    (le_div_iff₀ (mul_pos hβpos hrpos)).mpr hq
  calc |dir (vfY β a) v y|
      ≤ (2 * Real.pi * (r ^ 2 * M)) / ((β a).beta * r) := hqdiv
    _ = (2 * Real.pi * M * ((β a).beta)⁻¹) * r := by
        field_simp [hβpos.ne', hrpos.ne']
    _ ≤ (2 * Real.pi * coneB β * M) * r := by
        have hcoef : 2 * Real.pi * M * ((β a).beta)⁻¹ ≤
            2 * Real.pi * coneB β * M := by
          have hpi0 : 0 ≤ 2 * Real.pi := by positivity
          have hleft : 2 * Real.pi * M * ((β a).beta)⁻¹ =
              (2 * Real.pi * M) * ((β a).beta)⁻¹ := by ring
          have hright : 2 * Real.pi * coneB β * M =
              (2 * Real.pi * M) * coneB β := by ring
          rw [hleft, hright]
          exact mul_le_mul_of_nonneg_left (inv_beta_le_coneB β a)
            (mul_nonneg hpi0 hM0)
        exact mul_le_mul_of_nonneg_right hcoef hrpos.le
    _ = (2 * Real.pi * coneB β * M) * ‖y.cone a‖ := by rfl

lemma dir_Y_r_inv (β : κ → ConeAngle) (a : κ) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    dir (vfY β a) (fun z => (‖z.cone a‖)⁻¹) y = 0 := by
  rw [dir_Y_eq_mul_dir_R β a (g := fun z => (‖z.cone a‖)⁻¹), dir_R_r_inv a hy, mul_zero]

lemma dir_Y_dir_X_eq (β : κ → ConeAngle) (a : κ) {v : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hv : ContDiffAt ℝ 2 v y) (hy : y ∈ regularModel κ ι) :
    dir (vfY β a) (dir (vfX a) v) y =
      dir (vfX a) (dir (vfY β a) v) y +
        (‖y.cone a‖)⁻¹ * dir (vfY β a) v y := by
  have h := dir_X_dir_Y_eq β a hv hy
  linarith

noncomputable def Hfield (β : κ → ConeAngle) (a : κ) (v : RealConeModel κ ι → ℝ)
    (y : RealConeModel κ ι) : RealConeModel κ ι :=
  let r := ‖y.cone a‖
  let p := dir (vfX a) v y
  let q := dir (vfY β a) v y
  let Hθ := dir (vfY β a) (dir (vfY β a) v) y + r⁻¹ * p
  let Xq := dir (vfX a) (dir (vfY β a) v) y
  (p * Hθ + (q ^ 2 - p ^ 2) * (1 / 2 : ℝ) * r⁻¹) • vfX a y -
    (p * Xq) • vfY β a y

lemma divergence_Hfield_eq (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι)
    (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    divergence (Hfield β a v) y =
      dir (vfX a) (dir (vfX a) v) y *
        (dir (vfY β a) (dir (vfY β a) v) y +
          (‖y.cone a‖)⁻¹ * dir (vfX a) v y) -
        (dir (vfX a) (dir (vfY β a) v) y) ^ 2 := by
  let r : RealConeModel κ ι → ℝ := fun z => ‖z.cone a‖
  let p : RealConeModel κ ι → ℝ := fun z => dir (vfX a) v z
  let q : RealConeModel κ ι → ℝ := fun z => dir (vfY β a) v z
  let Yq : RealConeModel κ ι → ℝ := fun z => dir (vfY β a) (dir (vfY β a) v) z
  let Xq : RealConeModel κ ι → ℝ := fun z => dir (vfX a) (dir (vfY β a) v) z
  let Hθ : RealConeModel κ ι → ℝ := fun z => Yq z + (r z)⁻¹ * p z
  let A : RealConeModel κ ι → ℝ :=
    fun z => p z * Hθ z + (q z ^ 2 - p z ^ 2) * (1 / 2 : ℝ) * (r z)⁻¹
  let C : RealConeModel κ ι → ℝ := fun z => p z * Xq z
  have hrpos : 0 < r y := norm_pos_iff.mpr (hy a)
  have hv3at : ContDiffAt ℝ 3 v y := hv.contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hv2 : ContDiffAt ℝ 2 v y := hv3at.of_le (by norm_num)
  have hp2 : ContDiffAt ℝ 2 p y := by
    have h := contDiffOn_dir_two_reg hv ((contDiffOn_vfX (ι := ι) a).of_le (by norm_num))
    exact h.contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hq2 : ContDiffAt ℝ 2 q y := by
    have h := contDiffOn_dir_two_reg hv ((contDiffOn_vfY β a).of_le (by norm_num))
    exact h.contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hXq_smooth : ContDiffOn ℝ 1 (fun z => dir (vfX a) (dir (vfY β a) v) z)
      (regularModel κ ι) := by
    have hqon : ContDiffOn ℝ 2 q (regularModel κ ι) := by
      have h := contDiffOn_dir_two_reg hv ((contDiffOn_vfY β a).of_le (by norm_num))
      simpa [q] using h
    exact contDiffOn_dir_one_reg hqon ((contDiffOn_vfX (ι := ι) a).of_le (by norm_num))
  have hYq_smooth : ContDiffOn ℝ 1 (fun z => dir (vfY β a) (dir (vfY β a) v) z)
      (regularModel κ ι) := by
    have hqon : ContDiffOn ℝ 2 q (regularModel κ ι) := by
      have h := contDiffOn_dir_two_reg hv ((contDiffOn_vfY β a).of_le (by norm_num))
      simpa [q] using h
    exact contDiffOn_dir_one_reg hqon ((contDiffOn_vfY β a).of_le (by norm_num))
  have hp_diff : DifferentiableAt ℝ p y := contDiffOn_two_differentiableAt
    (contDiffOn_dir_two_reg hv ((contDiffOn_vfX (ι := ι) a).of_le (by norm_num))) hy
  have hq_diff : DifferentiableAt ℝ q y := contDiffOn_two_differentiableAt
    (contDiffOn_dir_two_reg hv ((contDiffOn_vfY β a).of_le (by norm_num))) hy
  have hXq_diff : DifferentiableAt ℝ Xq y := contDiffOn_one_differentiableAt hXq_smooth hy
  have hYq_diff : DifferentiableAt ℝ Yq y := contDiffOn_one_differentiableAt hYq_smooth hy
  have hr_diff : DifferentiableAt ℝ r y := differentiableAt_r a hy
  have hrinv_diff : DifferentiableAt ℝ (fun z : RealConeModel κ ι => (r z)⁻¹) y :=
    hr_diff.inv (ne_of_gt hrpos)
  have hHθ_diff : DifferentiableAt ℝ Hθ y := by
    exact hYq_diff.add (hrinv_diff.mul hp_diff)
  have hA_diff : DifferentiableAt ℝ A y := by
    have h1 : DifferentiableAt ℝ (fun z : RealConeModel κ ι => p z * Hθ z) y :=
      hp_diff.mul hHθ_diff
    have h2 : DifferentiableAt ℝ
        (fun z : RealConeModel κ ι => (q z ^ 2 - p z ^ 2) * (1 / 2 : ℝ) * (r z)⁻¹) y :=
      (((hq_diff.pow 2).sub (hp_diff.pow 2)).mul_const _).mul hrinv_diff
    exact h1.add h2
  have hC_diff : DifferentiableAt ℝ C y := hp_diff.mul hXq_diff
  have hHfield_eq : Hfield β a v = fun z => A z • vfX a z - C z • vfY β a z := by
    funext z
    simp [Hfield, A, C, Hθ, p, q, Yq, Xq, r]
  have hX_diff_field : ∀ k, DifferentiableAt ℝ
      (fun z : RealConeModel κ ι => (vfX a z) k) y := fun k =>
    differentiableAt_apply_field (vfX a) (differentiableAt_vfX a hy) k
  have hY_diff_field : ∀ k, DifferentiableAt ℝ
      (fun z : RealConeModel κ ι => (vfY β a z) k) y := fun k =>
    differentiableAt_apply_field (vfY β a) (differentiableAt_vfY β a hy) k
  have hdiv_sub : divergence (fun z => A z • vfX a z - C z • vfY β a z) y =
      divergence (fun z => A z • vfX a z) y - divergence (fun z => C z • vfY β a z) y :=
    divergence_fun_sub
      (fun k => differentiableAt_apply_field _ (hA_diff.smul (differentiableAt_vfX a hy)) k)
      (fun k => differentiableAt_apply_field _ (hC_diff.smul (differentiableAt_vfY β a hy)) k)
  have hdivA : divergence (fun z => A z • vfX a z) y =
      A y * (r y)⁻¹ + dir (vfX a) A y := by
    rw [divergence_smul_field hA_diff hX_diff_field]
    have hdivX := divergence_vfX (ι := ι) a hy
    have hrY : r y = ‖y.cone a‖ := rfl
    rw [hdivX]
    rfl
  have hdivC : divergence (fun z => C z • vfY β a z) y = dir (vfY β a) C y := by
    rw [divergence_smul_field hC_diff hY_diff_field]
    have hdivY := divergence_vfY β a hy
    rw [hdivY, mul_zero, zero_add]
    rfl
  have hdiv_eq : divergence (Hfield β a v) y =
      A y * (r y)⁻¹ + dir (vfX a) A y - dir (vfY β a) C y := by
    rw [hHfield_eq, hdiv_sub, hdivA, hdivC]
  -- derivative of A along X
  have hXrinv : dir (vfX a) (fun z : RealConeModel κ ι => (r z)⁻¹) y =
      -((r y) ^ 2)⁻¹ := by
    simpa [r] using dir_X_r_inv (ι := ι) a hy
  have hYrinv : dir (vfY β a) (fun z : RealConeModel κ ι => (r z)⁻¹) y = 0 := by
    simpa [r] using dir_Y_r_inv β a hy
  have hXr : dir (vfX a) r y = 1 := by simpa [r] using dir_r_X (ι := ι) a hy
  have hYr : dir (vfY β a) r y = 0 := by simpa [r] using dir_r_Y β a hy
  have hXp : dir (vfX a) p y = dir (vfX a) (dir (vfX a) v) y := rfl
  have hYp : dir (vfY β a) p y =
      dir (vfX a) (dir (vfY β a) v) y + (r y)⁻¹ * q y := by
    have h := dir_Y_dir_X_eq β a hv2 hy
    change dir (vfY β a) (fun z => dir (vfX a) v z) y =
      dir (vfX a) (fun z => dir (vfY β a) v z) y +
        (r y)⁻¹ * dir (vfY β a) v y
    exact h
  have hXq_val : dir (vfX a) q y = Xq y := rfl
  have hYq_val : dir (vfY β a) q y = Yq y := rfl
  have hX_Yq : dir (vfX a) Yq y = dir (vfY β a) Xq y - (r y)⁻¹ * Yq y := by
    have hq2' : ContDiffAt ℝ 2 q y := hq2
    have h := dir_X_dir_Y_eq β a (v := q) hq2' hy
    simpa [Yq, Xq, r] using h
  have hY_Xq : dir (vfY β a) Xq y = dir (vfX a) Yq y + (r y)⁻¹ * Yq y := by
    linarith [hX_Yq]
  have hXHθ : dir (vfX a) Hθ y =
      dir (vfX a) Yq y +
        (dir (vfX a) (fun z : RealConeModel κ ι => (r z)⁻¹) y * p y +
          (r y)⁻¹ * dir (vfX a) p y) := by
    change dir (vfX a) (fun z : RealConeModel κ ι => Yq z + (r z)⁻¹ * p z) y = _
    rw [dir_add (V := vfX a) (f := Yq)
      (g := fun z : RealConeModel κ ι => (r z)⁻¹ * p z) hYq_diff
      (hrinv_diff.mul hp_diff)]
    rw [dir_mul (V := vfX a) (f := fun z : RealConeModel κ ι => (r z)⁻¹)
      (g := p) hrinv_diff hp_diff]
    ring
  have hq2_diff : DifferentiableAt ℝ (fun z : RealConeModel κ ι => q z ^ 2) y :=
    hq_diff.pow 2
  have hp2_diff : DifferentiableAt ℝ (fun z : RealConeModel κ ι => p z ^ 2) y :=
    hp_diff.pow 2
  have hdiff_qp : DifferentiableAt ℝ (fun z : RealConeModel κ ι => q z ^ 2 - p z ^ 2) y :=
    hq2_diff.sub hp2_diff
  have hA1 : dir (vfX a) (fun z : RealConeModel κ ι => p z * Hθ z) y =
      p y * dir (vfX a) Hθ y + Hθ y * dir (vfX a) p y := by
    rw [dir_mul hp_diff hHθ_diff]
  have hAfoo : dir (vfX a) (fun z : RealConeModel κ ι =>
        (q z ^ 2 - p z ^ 2) * (1 / 2 : ℝ)) y =
      (1 / 2 : ℝ) * (2 * q y * dir (vfX a) q y - 2 * p y * dir (vfX a) p y) := by
    have heq : (fun z : RealConeModel κ ι => (q z ^ 2 - p z ^ 2) * (1 / 2 : ℝ)) =
        fun z => (1 / 2 : ℝ) * (q z ^ 2 - p z ^ 2) := by
      funext z; ring
    rw [heq]
    rw [dir_const_mul (V := vfX a)
      (f := fun z : RealConeModel κ ι => q z ^ 2 - p z ^ 2) (1 / 2 : ℝ) hdiff_qp]
    rw [dir_sub hq2_diff hp2_diff]
    have hq_sq : dir (vfX a) (fun z : RealConeModel κ ι => q z ^ 2) y =
        2 * q y * dir (vfX a) q y := by
      have hfun : (fun z : RealConeModel κ ι => q z ^ 2) =
          (fun z => q z * q z) := by funext z; exact pow_two _
      rw [hfun, dir_mul hq_diff hq_diff]
      ring
    have hp_sq : dir (vfX a) (fun z : RealConeModel κ ι => p z ^ 2) y =
        2 * p y * dir (vfX a) p y := by
      have hfun : (fun z : RealConeModel κ ι => p z ^ 2) =
          (fun z => p z * p z) := by funext z; exact pow_two _
      rw [hfun, dir_mul hp_diff hp_diff]
      ring
    rw [hq_sq, hp_sq]
  have hA2 : dir (vfX a) (fun z : RealConeModel κ ι =>
        (q z ^ 2 - p z ^ 2) * (1 / 2 : ℝ) * (r z)⁻¹) y =
      (q y ^ 2 - p y ^ 2) * (1 / 2 : ℝ) *
          dir (vfX a) (fun z : RealConeModel κ ι => (r z)⁻¹) y +
        (r y)⁻¹ * ((1 / 2 : ℝ) * (2 * q y * dir (vfX a) q y - 2 * p y * dir (vfX a) p y)) := by
    have hdiff_foo : DifferentiableAt ℝ
        (fun z : RealConeModel κ ι => (q z ^ 2 - p z ^ 2) * (1 / 2 : ℝ)) y :=
      hdiff_qp.mul_const _
    rw [dir_mul (V := vfX a)
      (f := fun z : RealConeModel κ ι => (q z ^ 2 - p z ^ 2) * (1 / 2 : ℝ))
      (g := fun z : RealConeModel κ ι => (r z)⁻¹) hdiff_foo hrinv_diff]
    rw [hAfoo]
  have hA_add := dir_add (V := vfX a)
    (f := fun z : RealConeModel κ ι => p z * Hθ z)
    (g := fun z : RealConeModel κ ι => (q z ^ 2 - p z ^ 2) * (1 / 2 : ℝ) * (r z)⁻¹)
    (hp_diff.mul hHθ_diff)
    ((((hq_diff.pow 2).sub (hp_diff.pow 2)).mul_const _).mul hrinv_diff)
  have hX_A : dir (vfX a) A y =
      (p y * dir (vfX a) Hθ y + Hθ y * dir (vfX a) p y) +
        (1 / 2 : ℝ) *
          ((2 * q y * dir (vfX a) q y - 2 * p y * dir (vfX a) p y) * (r y)⁻¹ +
            (q y ^ 2 - p y ^ 2) * dir (vfX a) (fun z : RealConeModel κ ι => (r z)⁻¹) y) := by
    change dir (vfX a) (fun z : RealConeModel κ ι =>
      p z * Hθ z + (q z ^ 2 - p z ^ 2) * (1 / 2 : ℝ) * (r z)⁻¹) y = _
    rw [hA_add, hA1, hA2]
    ring
  have hY_C : dir (vfY β a) C y =
      dir (vfY β a) p y * Xq y + p y * dir (vfY β a) Xq y := by
    change dir (vfY β a) (fun z => p z * Xq z) y =
      dir (vfY β a) p y * Xq y + p y * dir (vfY β a) Xq y
    rw [dir_mul hp_diff hXq_diff]
    ring
  rw [hdiv_eq]
  change A y * (r y)⁻¹ + dir (vfX a) A y - dir (vfY β a) C y =
    dir (vfX a) p y * Hθ y - Xq y ^ 2
  rw [hX_A, hY_C, hXHθ, hY_Xq, hYp, hXrinv, hXp]
  have hrinv_sq : ((r y) ^ 2)⁻¹ = ((r y)⁻¹) ^ 2 := by rw [inv_pow]
  simp only [A, Hθ]
  rw [hrinv_sq]
  ring

end SwarmM6
end ConicalKahler.Sobolev


namespace ConicalKahler.Sobolev.M8

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real
open RealConeModel
open SwarmM2 SwarmM6

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma measurable_indicator_of_continuousOn_m8 {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {O : Set X} (hO : IsOpen O)
    {g : X → ℝ} (hg : ContinuousOn g O) : Measurable (O.indicator g) := by
  classical
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap (O.indicator g) (MeasurableSpace.generateFrom {s | IsOpen s}) ≤ _
  rw [MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro t ⟨U, hU, rfl⟩
  have hpre : (O.indicator g) ⁻¹' U = (O ∩ g ⁻¹' U) ∪ (Oᶜ ∩ if (0 : ℝ) ∈ U then univ else ∅) := by
    ext x
    by_cases hx : x ∈ O <;> simp [hx]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · exact (hg.isOpen_inter_preimage hO hU).measurableSet
  · by_cases h0 : (0 : ℝ) ∈ U
    · simp [h0, hO.measurableSet.compl]
    · simp [h0]

lemma measurable_polarOf_m8 : Measurable (polarOf : RealConeModel κ ι → PolarPoint κ ι) := by
  have h : (polarOf : RealConeModel κ ι → PolarPoint κ ι) =
      fun y (k : ConeVar κ ι) => polarOf y k := rfl
  rw [h]
  refine measurable_pi_iff.mpr fun k => ?_
  cases k with
  | r a =>
      show Measurable fun y : RealConeModel κ ι => ‖((y.cone a) : ℂ)‖
      exact (continuous_norm.comp (continuous_cone a)).measurable
  | θ a =>
      show Measurable fun y : RealConeModel κ ι => Complex.arg (y.cone a)
      exact Complex.measurable_arg.comp (continuous_cone a).measurable
  | s i =>
      show Measurable fun y : RealConeModel κ ι => y.eucl i
      exact (PiLp.continuous_apply 2 (fun _ : RealConeIndex κ ι => ℝ) (Sum.inr i)).measurable

lemma pd_eq_fderiv_m8 {F : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (hc : DifferentiableAt ℝ F c) (k : ConeVar κ ι) :
    pd k F c = fderiv ℝ F c (Pi.single k (1 : ℝ)) := by
  unfold pd
  have hfun : (fun t : ℝ => F (Function.update c k t)) =
      fun t => F (c + (t - c k) • (Pi.single k (1 : ℝ) : PolarPoint κ ι)) := by
    funext t
    congr 1
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hfun]
  have hγ : HasDerivAt (fun t : ℝ => c + (t - c k) • (Pi.single k (1 : ℝ) : PolarPoint κ ι))
      (Pi.single k (1 : ℝ) : PolarPoint κ ι) (c k) := by
    have h := ((hasDerivAt_id (c k)).sub_const (c k)).smul_const
      (Pi.single k (1 : ℝ) : PolarPoint κ ι)
    simpa using h.const_add c
  exact (hc.hasFDerivAt.comp_hasDerivAt_of_eq (c k) hγ (by simp)).deriv

lemma continuousOn_pd_m8 {O : Set (PolarPoint κ ι)} (hO : IsOpen O)
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {F : PolarPoint κ ι → ℝ}
    (hF : ContDiffOn ℝ n F O) (k : ConeVar κ ι) :
    ContinuousOn (fun c => pd k F c) O := by
  have hfd : ContinuousOn (fderiv ℝ F) O := hF.continuousOn_fderiv_of_isOpen hO hn
  have heval : ContinuousOn (fun c => fderiv ℝ F c (Pi.single k (1 : ℝ))) O :=
    hfd.clm_apply continuousOn_const
  refine heval.congr ?_
  intro c hc
  exact pd_eq_fderiv_m8 ((hF.contDiffAt (hO.mem_nhds hc)).differentiableAt (by
    intro h; rw [h] at hn; exact absurd hn (by norm_num))) k

lemma contDiffOn_one_pd_m8 {O : Set (PolarPoint κ ι)} (hO : IsOpen O)
    {F : PolarPoint κ ι → ℝ} (hF : ContDiffOn ℝ 2 F O) (k : ConeVar κ ι) :
    ContDiffOn ℝ 1 (fun c => pd k F c) O := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ F) O := hF.fderiv_of_isOpen hO (by norm_num)
  have heval : ContDiffOn ℝ 1 (fun c => fderiv ℝ F c (Pi.single k (1 : ℝ))) O :=
    hfd.clm_apply contDiffOn_const
  refine heval.congr ?_
  intro c hc
  exact pd_eq_fderiv_m8 ((hF.contDiffAt (hO.mem_nhds hc)).differentiableAt (by norm_num)) k

lemma continuousOn_d2Op_apply_m8 {O : Set (PolarPoint κ ι)} (hO : IsOpen O)
    (hr : ∀ c ∈ O, ∀ a, c (.r a) ≠ 0) {β : κ → ConeAngle} {F : PolarPoint κ ι → ℝ}
    (hF : ContDiffOn ℝ 2 F O) (D : D2Op β ι) :
    ContinuousOn (fun c => D.apply F c) O := by
  have hc1 : ∀ k : ConeVar κ ι, ContDiffOn ℝ 1 (fun c => pd k F c) O := fun k =>
    contDiffOn_one_pd_m8 hO hF k
  have hc2 : ∀ k l : ConeVar κ ι, ContinuousOn (fun c => pd k (pd l F) c) O := fun k l =>
    continuousOn_pd_m8 hO (n := 1) le_rfl (hc1 l) k
  have hcont_r : ∀ a : κ, ContinuousOn (fun c : PolarPoint κ ι => c (.r a)) O := fun a =>
    (continuous_apply _).continuousOn
  have hinv : ∀ a : κ, ContinuousOn (fun c : PolarPoint κ ι => (c (.r a))⁻¹) O := fun a =>
    (hcont_r a).inv₀ (fun c hc => hr c hc a)
  cases D with
  | ss i j => exact hc2 (.s i) (.s j)
  | rs a i => exact hc2 (.r a) (.s i)
  | θs a i => exact (hinv a).mul (hc2 (.θ a) (.s i))
  | rr a b _ => exact hc2 (.r a) (.r b)
  | θθ a b _ =>
      have h1 : ContinuousOn (fun c : PolarPoint κ ι => (c (.r a) * c (.r b))⁻¹) O :=
        ((hcont_r a).mul (hcont_r b)).inv₀ (fun c hc => mul_ne_zero (hr c hc a) (hr c hc b))
      exact h1.mul (hc2 (.θ a) (.θ b))
  | rθ a b _ => exact (hinv b).mul (hc2 (.r a) (.θ b))
  | lap a =>
      have h1 : ContinuousOn (fun c => pd (.r a) (pd (.r a) F) c) O := hc2 (.r a) (.r a)
      have h2 : ContinuousOn (fun c => (c (.r a))⁻¹ * pd (.r a) F c) O :=
        (hinv a).mul (continuousOn_pd_m8 hO (n := 2) (by norm_num) hF (.r a))
      have h3 : ContinuousOn
          (fun c : PolarPoint κ ι => ((β a).beta * c (.r a))⁻¹ ^ 2 *
            pd (.θ a) (pd (.θ a) F) c) O := by
        have hβ : ContinuousOn (fun c : PolarPoint κ ι => ((β a).beta * c (.r a))⁻¹ ^ 2) O :=
          ((continuousOn_const.mul (hcont_r a)).inv₀
            (fun c hc => mul_ne_zero (β a).pos.ne' (hr c hc a))).pow 2
        exact hβ.mul (hc2 (.θ a) (.θ a))
      exact (h1.add h2).add h3
  | rrPure a _ => exact hc2 (.r a) (.r a)
  | θθPure a _ =>
      have h1 : ContinuousOn (fun c : PolarPoint κ ι => (c (.r a))⁻¹ ^ 2) O := (hinv a).pow 2
      exact h1.mul (hc2 (.θ a) (.θ a))
  | rθPure a _ => exact (hinv a).mul (hc2 (.r a) (.θ a))

lemma eval_zero_of_notMem_tsupport_m8 {β : κ → ConeAngle} (D : D2Op β ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∉ tsupport v) :
    D.eval v y = 0 := by
  have hcont : ContinuousAt (PolarPoint.toModel (κ := κ) (ι := ι)) (polarOf y) :=
    (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 0)).continuous.continuousAt
  have hv : v =ᶠ[𝓝 y] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hy
  have hcont' : Filter.Tendsto (PolarPoint.toModel (κ := κ) (ι := ι))
      (𝓝 (polarOf y)) (𝓝 y) := by
    rw [ContinuousAt] at hcont
    rw [polarOf_toModel y] at hcont
    exact hcont
  have hU : (fun c : PolarPoint κ ι => v c.toModel) =ᶠ[𝓝 (polarOf y)] fun _ => (0 : ℝ) := by
    filter_upwards [hcont'.eventually hv] with c hc
    exact hc
  rw [D2Op.eval, D2Op.apply_congr hU]
  convert D2Op.apply_zero D (polarOf y) using 1

lemma hasCompactSupport_eval_m8 {β : κ → ConeAngle} (D : D2Op β ι)
    {v : RealConeModel κ ι → ℝ} (hv : HasCompactSupport v) : HasCompactSupport (D.eval v) := by
  refine hv.mono' ?_
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hyt
  exact hy (eval_zero_of_notMem_tsupport_m8 D hyt)

lemma aestronglyMeasurable_eval_m8 {β : κ → ConeAngle} (D : D2Op β ι)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    AEStronglyMeasurable (D.eval v) volume := by
  classical
  have hFcd : ContDiffOn ℝ 2 (fun c : PolarPoint κ ι => v c.toModel) (regularPolar κ ι) := by
    have hf : ContDiffOn ℝ 2 (fun c : PolarPoint κ ι => PolarPoint.toModel c) (regularPolar κ ι) :=
      (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffOn
    refine (hv.of_le (by norm_num)).comp hf fun c hc => toModel_mem_regularModel hc
  have hr : ∀ c ∈ regularPolar κ ι, ∀ a, c (.r a) ≠ 0 := fun c hc a => (hc a).ne'
  have hcont := continuousOn_d2Op_apply_m8 isOpen_regularPolar hr hFcd D
  have hE : Measurable ((regularPolar κ ι).indicator
      (fun c : PolarPoint κ ι => D.apply (fun c' => v c'.toModel) c)) :=
    measurable_indicator_of_continuousOn_m8 isOpen_regularPolar hcont
  have hcomp : Measurable (fun y : RealConeModel κ ι =>
      (regularPolar κ ι).indicator (fun c : PolarPoint κ ι =>
        D.apply (fun c' => v c'.toModel) c) (polarOf y)) :=
    hE.comp measurable_polarOf_m8
  refine hcomp.aestronglyMeasurable.congr ?_
  filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
  have hmem : polarOf y ∈ regularPolar κ ι := fun a => polarOf_r_pos hy a
  rw [Set.indicator_of_mem hmem]
  rfl

lemma integrable_of_aeBound_compact_m8 {f : RealConeModel κ ι → ℝ} {M : ℝ}
    (hmeas : AEStronglyMeasurable f volume)
    (hb : ∀ y ∈ regularModel κ ι, |f y| ≤ M) (hc : HasCompactSupport f) : Integrable f volume := by
  have hbae : ∀ᵐ y : RealConeModel κ ι, |f y| ≤ M := by
    filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    exact hb y hy
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : RealConeModel κ ι)
  refine SwarmM6.integrable_of_ae_bound_of_ae_zero_outside (R := R) hmeas hbae ?_
  filter_upwards [] with y
  intro hyR
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hyR' := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hyR'
  linarith

lemma integrable_eval_sq_m8 {β : κ → ConeAngle} (D : D2Op β ι)
    {v : RealConeModel κ ι → ℝ} (hv3 : ContDiffOn ℝ 3 v (regularModel κ ι))
    (hvs : HasCompactSupport v) {M : ℝ}
    (hb : ∀ y ∈ regularModel κ ι, ∀ D : D2Op β ι, |D.eval v y| ≤ M) :
    Integrable (fun y => D.eval v y ^ 2) volume := by
  refine integrable_of_aeBound_compact_m8 (f := fun y => D.eval v y ^ 2) (M := M ^ 2) ?_ ?_ ?_
  · have hfun : (fun y => D.eval v y ^ 2) = D.eval v ^ 2 := by
      funext y
      simp
    rw [hfun]
    exact (aestronglyMeasurable_eval_m8 D hv3).pow 2
  · intro y hy
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (D.eval v y)) (hb y hy D) 2
  · simpa only [Function.comp_def] using
      (hasCompactSupport_eval_m8 D hvs).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)

lemma hasCompactSupport_divergence_m8 {W : RealConeModel κ ι → RealConeModel κ ι}
    (hW : HasCompactSupport W) : HasCompactSupport (divergence W) := by
  refine hW.mono' ?_
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hyt
  apply hy
  have hWzero : W =ᶠ[𝓝 y] fun _ => (0 : RealConeModel κ ι) :=
    notMem_tsupport_iff_eventuallyEq.mp hyt
  unfold divergence
  apply Finset.sum_eq_zero
  intro k _
  have hcomp : (fun z => W z k) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hWzero] with z hz
    rw [hz]
    rfl
  rw [hcomp.fderiv_eq]
  simp

lemma continuousOn_divergence_m8 {W : RealConeModel κ ι → RealConeModel κ ι}
    (hW : ContDiffOn ℝ 1 W (regularModel κ ι)) :
    ContinuousOn (divergence W) (regularModel κ ι) := by
  unfold divergence
  refine continuousOn_finsetSum Finset.univ fun k _ => ?_
  have hproj : ContDiffOn ℝ 1 (fun _ : RealConeModel κ ι =>
      EuclideanSpace.proj (𝕜 := ℝ) k) (regularModel κ ι) := contDiffOn_const
  have hWk : ContDiffOn ℝ 1 (fun y => W y k) (regularModel κ ι) := by
    simpa using hproj.clm_apply hW
  exact (hWk.continuousOn_fderiv_of_isOpen isOpen_regularModel le_rfl).clm_apply
    continuousOn_const

lemma contDiffOn_Hfield_m8 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv3 : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContDiffOn ℝ 1 (Hfield β a v) (regularModel κ ι) := by
  let r : RealConeModel κ ι → ℝ := fun z => ‖z.cone a‖
  let p : RealConeModel κ ι → ℝ := fun z => dir (vfX a) v z
  let q : RealConeModel κ ι → ℝ := fun z => dir (vfY β a) v z
  let Yq : RealConeModel κ ι → ℝ := fun z => dir (vfY β a) (dir (vfY β a) v) z
  let Xq : RealConeModel κ ι → ℝ := fun z => dir (vfX a) (dir (vfY β a) v) z
  let Hθ : RealConeModel κ ι → ℝ := fun z => Yq z + (r z)⁻¹ * p z
  let A : RealConeModel κ ι → ℝ :=
    fun z => p z * Hθ z + (q z ^ 2 - p z ^ 2) * (1 / 2 : ℝ) * (r z)⁻¹
  let C : RealConeModel κ ι → ℝ := fun z => p z * Xq z
  have hp2 : ContDiffOn ℝ 2 p (regularModel κ ι) := by
    exact SwarmM2.contDiffOn_dir_two_reg hv3
      ((SwarmM2.contDiffOn_vfX (ι := ι) a).of_le (by norm_num))
  have hq2 : ContDiffOn ℝ 2 q (regularModel κ ι) := by
    exact SwarmM2.contDiffOn_dir_two_reg hv3
      ((SwarmM2.contDiffOn_vfY β a).of_le (by norm_num))
  have hYq1 : ContDiffOn ℝ 1 Yq (regularModel κ ι) := by
    exact SwarmM2.contDiffOn_dir_one_reg hq2
      ((SwarmM2.contDiffOn_vfY β a).of_le (by norm_num))
  have hXq1 : ContDiffOn ℝ 1 Xq (regularModel κ ι) := by
    exact SwarmM2.contDiffOn_dir_one_reg hq2
      ((SwarmM2.contDiffOn_vfX (ι := ι) a).of_le (by norm_num))
  have hr1 : ContDiffOn ℝ 1 (fun z => (r z)⁻¹) (regularModel κ ι) := by
    exact (SwarmM2.contDiffOn_r_inv_two (ι := ι) a).of_le (by norm_num)
  have hp1 : ContDiffOn ℝ 1 p (regularModel κ ι) := hp2.of_le (by norm_num)
  have hq1 : ContDiffOn ℝ 1 q (regularModel κ ι) := hq2.of_le (by norm_num)
  have hHθ : ContDiffOn ℝ 1 Hθ (regularModel κ ι) := hYq1.add (hr1.mul hp1)
  have hA : ContDiffOn ℝ 1 A (regularModel κ ι) := by
    exact (hp1.mul hHθ).add ((((hq1.pow 2).sub (hp1.pow 2)).mul
      (contDiffOn_const (c := (1 / 2 : ℝ)))).mul hr1)
  have hC : ContDiffOn ℝ 1 C (regularModel κ ι) := hp1.mul hXq1
  have hfield : Hfield β a v = fun z => A z • vfX a z - C z • vfY β a z := by
    funext z
    simp [Hfield, A, C, Hθ, p, q, Yq, Xq, r]
  rw [hfield]
  exact (hA.smul ((SwarmM2.contDiffOn_vfX (ι := ι) a).of_le (by norm_num))).sub
    (hC.smul ((SwarmM2.contDiffOn_vfY β a).of_le (by norm_num)))

lemma hasCompactSupport_Hfield_m8 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hvs : HasCompactSupport v) :
    HasCompactSupport (Hfield β a v) := by
  let r : RealConeModel κ ι → ℝ := fun z => ‖z.cone a‖
  let p : RealConeModel κ ι → ℝ := fun z => dir (vfX a) v z
  let q : RealConeModel κ ι → ℝ := fun z => dir (vfY β a) v z
  let Yq : RealConeModel κ ι → ℝ := fun z => dir (vfY β a) (dir (vfY β a) v) z
  let Xq : RealConeModel κ ι → ℝ := fun z => dir (vfX a) (dir (vfY β a) v) z
  let Hθ : RealConeModel κ ι → ℝ := fun z => Yq z + (r z)⁻¹ * p z
  let A : RealConeModel κ ι → ℝ :=
    fun z => p z * Hθ z + (q z ^ 2 - p z ^ 2) * (1 / 2 : ℝ) * (r z)⁻¹
  let C : RealConeModel κ ι → ℝ := fun z => p z * Xq z
  have hp : HasCompactSupport p := SwarmM6.hasCompactSupport_dir hvs _
  have hq : HasCompactSupport q := SwarmM6.hasCompactSupport_dir hvs _
  have hYq : HasCompactSupport Yq := SwarmM6.hasCompactSupport_dir
    (SwarmM6.hasCompactSupport_dir hvs _) _
  have hXq : HasCompactSupport Xq := SwarmM6.hasCompactSupport_dir
    (SwarmM6.hasCompactSupport_dir hvs _) _
  have hHθ : HasCompactSupport Hθ := hYq.add hp.mul_left
  have hp2 : HasCompactSupport (fun z => p z ^ 2) := by
    simpa only [Function.comp_def] using hp.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hq2 : HasCompactSupport (fun z => q z ^ 2) := by
    simpa only [Function.comp_def] using hq.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hA : HasCompactSupport A := by
    exact (hp.mul_right).add (((hq2.sub hp2).mul_right).mul_right)
  have hC : HasCompactSupport C := hp.mul_right
  have hfield : Hfield β a v = fun z => A z • vfX a z - C z • vfY β a z := by
    funext z
    simp [Hfield, A, C, Hθ, p, q, Yq, Xq, r]
  rw [hfield]
  exact hA.smul_right.sub hC.smul_right

structure PureCtx (β : κ → ConeAngle) (a : κ) (v : RealConeModel κ ι → ℝ) where
  hv3 : ContDiffOn ℝ 3 v (regularModel κ ι)
  hvs : HasCompactSupport v
  M : ℝ
  hM0 : 0 ≤ M
  hb : ∀ y ∈ regularModel κ ι, |v y| ≤ M ∧ ‖fderiv ℝ v y‖ ≤ M ∧
    ∀ D : D2Op β ι, |D.eval v y| ≤ M
  ha : (β a).beta < 1 / 2

def PureCtx.hD {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (D : D2Op β ι) : |D.eval v y| ≤ ctx.M := (ctx.hb y hy).2.2 D

def PureCtx.hfderiv {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    ‖fderiv ℝ v y‖ ≤ ctx.M := (ctx.hb y hy).2.1

def PureCtx.hv2 {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    ContDiffAt ℝ 2 v y :=
  (ctx.hv3.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)

noncomputable def m8K (β : κ → ConeAngle) (M : ℝ) : ℝ :=
  2 * Real.pi * coneB β * M
noncomputable def m8P (β : κ → ConeAngle) (M : ℝ) : ℝ := M * coneB β
noncomputable def m8R (β : κ → ConeAngle) (M : ℝ) : ℝ := M * (2 + (coneB β) ^ 2)
noncomputable def m8S (β : κ → ConeAngle) (M : ℝ) : ℝ := M * (2 + 2 * (coneB β) ^ 2)
noncomputable def m8X (β : κ → ConeAngle) (M : ℝ) : ℝ :=
  (M + m8K β M) * (coneB β) ^ 2
noncomputable def m8A (β : κ → ConeAngle) (M : ℝ) : ℝ :=
  m8P β M * m8S β M + (1 / 2 : ℝ) * (m8P β M * m8K β M + m8P β M * m8R β M)
noncomputable def m8C (β : κ → ConeAngle) (M : ℝ) : ℝ := m8P β M * m8X β M
noncomputable def m8H (β : κ → ConeAngle) (M : ℝ) : ℝ :=
  m8A β M + m8C β M * coneB β
noncomputable def m8D (β : κ → ConeAngle) (M : ℝ) : ℝ :=
  M * m8S β M + (m8X β M) ^ 2

lemma m8K_nonneg (β : κ → ConeAngle) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ m8K β M := by
  unfold m8K
  have hB := SwarmM6.coneB_nonneg β
  positivity
lemma m8P_nonneg (β : κ → ConeAngle) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ m8P β M := by
  unfold m8P
  have hB := SwarmM6.coneB_nonneg β
  positivity
lemma m8R_nonneg (β : κ → ConeAngle) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ m8R β M := by
  unfold m8R
  positivity
lemma m8S_nonneg (β : κ → ConeAngle) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ m8S β M := by
  unfold m8S
  positivity
lemma m8X_nonneg (β : κ → ConeAngle) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ m8X β M := by
  unfold m8X
  have := m8K_nonneg β hM
  positivity
lemma m8A_nonneg (β : κ → ConeAngle) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ m8A β M := by
  unfold m8A
  have hP := m8P_nonneg β hM
  have hK := m8K_nonneg β hM
  have hR := m8R_nonneg β hM
  have hS := m8S_nonneg β hM
  positivity
lemma m8C_nonneg (β : κ → ConeAngle) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ m8C β M := by
  unfold m8C
  have hP := m8P_nonneg β hM
  have hX := m8X_nonneg β hM
  positivity
lemma m8H_nonneg (β : κ → ConeAngle) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ m8H β M := by
  unfold m8H
  have hA := m8A_nonneg β hM
  have hC := m8C_nonneg β hM
  have hB := SwarmM6.coneB_nonneg β
  positivity
lemma m8D_nonneg (β : κ → ConeAngle) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ m8D β M := by
  unfold m8D
  have hS := m8S_nonneg β hM
  positivity

lemma abs_dir_X_le_m8P {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |dir (vfX a) v y| ≤ m8P β ctx.M := by
  apply SwarmM6.abs_dir_le_of_fderiv_bound ctx.hM0 (ctx.hfderiv hy)
  rw [SwarmM2.norm_vfX (hy a)]
  exact SwarmM6.one_le_coneB β

lemma abs_dir_Y_le_m8P {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |dir (vfY β a) v y| ≤ m8P β ctx.M := by
  apply SwarmM6.abs_dir_le_of_fderiv_bound ctx.hM0 (ctx.hfderiv hy)
  rw [SwarmM2.norm_vfY β (hy a)]
  exact SwarmM6.inv_beta_le_coneB β a

lemma abs_dir_Y_le_m8K_mul_norm {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |dir (vfY β a) v y| ≤ m8K β ctx.M * ‖y.cone a‖ := by
  simpa [m8K, mul_assoc] using
    SwarmM6.abs_dir_Y_le_mul_norm β ctx.ha ctx.hv3 ctx.hM0
      (fun z hz D => ctx.hD hz D) y hy

lemma abs_dir_XX_le_m8 {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |dir (vfX a) (dir (vfX a) v) y| ≤ ctx.M := by
  have hEq : (D2Op.rrPure (β := β) (ι := ι) a ctx.ha).eval v y =
      dir (vfX a) (dir (vfX a) v) y := by
    simpa [vfOfVar] using SwarmM6.rrPure_eval_eq_dir β ctx.ha hy (ctx.hv2 hy)
  rw [← hEq]
  exact ctx.hD hy _

lemma abs_dir_YY_le_m8 {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |dir (vfY β a) (dir (vfY β a) v) y| ≤ ctx.M * (coneB β) ^ 2 := by
  have hθ := SwarmM6.θθPure_eval_eq_dir β ctx.ha hy (ctx.hv2 hy)
  have hRR := SwarmM2.dir_R_dir_R β a (ctx.hv2 hy) hy
  have hEq : (D2Op.θθPure (β := β) (ι := ι) a ctx.ha).eval v y =
      (β a).beta ^ 2 * dir (vfY β a) (dir (vfY β a) v) y := by
    simp only [vfOfVar] at hθ
    rw [hθ, hRR]
    have hr : ‖y.cone a‖ ≠ 0 := norm_ne_zero_iff.mpr (hy a)
    field_simp [hr, (β a).pos.ne']
  apply SwarmM6.abs_le_M_mul_coneB_sq_of_mul_le β (sq_pos_of_pos (β a).pos)
    (by simpa [pow_two] using SwarmM6.inv_beta_mul_le_coneB_sq β a a) ctx.hM0
  rw [← hEq]
  exact ctx.hD hy _

lemma abs_rinv_dir_X_le_m8R {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |‖y.cone a‖⁻¹ * dir (vfX a) v y| ≤ m8R β ctx.M := by
  have hlap := SwarmM2.lap_eval_eq β a (ctx.hv2 hy) hy
  have hEq : ‖y.cone a‖⁻¹ * dir (vfX a) v y =
      (D2Op.lap (β := β) (ι := ι) a).eval v y -
        dir (vfX a) (dir (vfX a) v) y - dir (vfY β a) (dir (vfY β a) v) y := by
    rw [hlap]
    ring
  rw [hEq]
  have h1 := norm_sub_le ((D2Op.lap (β := β) (ι := ι) a).eval v y -
    dir (vfX a) (dir (vfX a) v) y) (dir (vfY β a) (dir (vfY β a) v) y)
  have h2 := norm_sub_le ((D2Op.lap (β := β) (ι := ι) a).eval v y)
    (dir (vfX a) (dir (vfX a) v) y)
  simp only [Real.norm_eq_abs] at h1 h2
  have hL := ctx.hD hy (D2Op.lap (β := β) (ι := ι) a)
  have hX := abs_dir_XX_le_m8 ctx hy
  have hY := abs_dir_YY_le_m8 ctx hy
  dsimp [m8R]
  linarith

lemma abs_rinv_dir_Y_le_m8K {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |‖y.cone a‖⁻¹ * dir (vfY β a) v y| ≤ m8K β ctx.M := by
  have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr (hy a)
  rw [show ‖y.cone a‖⁻¹ * dir (vfY β a) v y =
    dir (vfY β a) v y / ‖y.cone a‖ by ring]
  rw [abs_div, abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  simpa [m8K, mul_comm] using abs_dir_Y_le_m8K_mul_norm ctx hy

lemma abs_dir_XY_le_m8X {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |dir (vfX a) (dir (vfY β a) v) y| ≤ m8X β ctx.M := by
  have hr : ‖y.cone a‖ ≠ 0 := norm_ne_zero_iff.mpr (hy a)
  have hθ := SwarmM6.rθPure_eval_eq_dir β ctx.ha hy (ctx.hv2 hy)
  have hXR := SwarmM2.dir_X_dir_R β a (ctx.hv2 hy) hy
  have hEq : (β a).beta * dir (vfX a) (dir (vfY β a) v) y =
      (D2Op.rθPure (β := β) (ι := ι) a ctx.ha).eval v y -
        (β a).beta * (‖y.cone a‖⁻¹ * dir (vfY β a) v y) := by
    simp only [vfOfVar] at hθ
    rw [hθ, hXR]
    field_simp [hr, (β a).pos.ne']
    ring
  have hβq : |(β a).beta * (‖y.cone a‖⁻¹ * dir (vfY β a) v y)| ≤
      (β a).beta * m8K β ctx.M := by
    rw [abs_mul, abs_of_pos (β a).pos]
    exact mul_le_mul_of_nonneg_left (abs_rinv_dir_Y_le_m8K ctx hy) (β a).pos.le
  have hmain : |(β a).beta * dir (vfX a) (dir (vfY β a) v) y| ≤
      ctx.M + (β a).beta * m8K β ctx.M := by
    rw [hEq]
    have hsub := norm_sub_le ((D2Op.rθPure (β := β) (ι := ι) a ctx.ha).eval v y)
      ((β a).beta * (‖y.cone a‖⁻¹ * dir (vfY β a) v y))
    simp only [Real.norm_eq_abs] at hsub
    have hD := ctx.hD hy (D2Op.rθPure (β := β) (ι := ι) a ctx.ha)
    linarith
  have hβK : (β a).beta * m8K β ctx.M ≤ m8K β ctx.M := by
    have hK0 := m8K_nonneg β ctx.hM0
    have hβ1 : (β a).beta ≤ 1 := by linarith [ctx.ha]
    exact mul_le_of_le_one_left hK0 hβ1
  have hmain' : |(β a).beta * dir (vfX a) (dir (vfY β a) v) y| ≤
      ctx.M + m8K β ctx.M := by linarith
  have hK0 := m8K_nonneg β ctx.hM0
  have h := SwarmM6.abs_le_M_mul_coneB_sq_of_mul_le β (β a).pos
    (SwarmM6.inv_beta_le_coneB_sq β a) (add_nonneg ctx.hM0 hK0) hmain'
  simpa [m8X] using h

lemma abs_Hθ_le_m8S {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |dir (vfY β a) (dir (vfY β a) v) y + ‖y.cone a‖⁻¹ * dir (vfX a) v y| ≤
      m8S β ctx.M := by
  have hadd := norm_add_le (dir (vfY β a) (dir (vfY β a) v) y)
    (‖y.cone a‖⁻¹ * dir (vfX a) v y)
  simp only [Real.norm_eq_abs] at hadd
  have hY := abs_dir_YY_le_m8 ctx hy
  have hP := abs_rinv_dir_X_le_m8R ctx hy
  calc
    |dir (vfY β a) (dir (vfY β a) v) y + ‖y.cone a‖⁻¹ * dir (vfX a) v y| ≤
        |dir (vfY β a) (dir (vfY β a) v) y| + |‖y.cone a‖⁻¹ * dir (vfX a) v y| := hadd
    _ ≤ ctx.M * (coneB β) ^ 2 + m8R β ctx.M := add_le_add hY hP
    _ = m8S β ctx.M := by dsimp [m8R, m8S]; ring

noncomputable def m8Hθ (β : κ → ConeAngle) (a : κ) (v : RealConeModel κ ι → ℝ)
    (y : RealConeModel κ ι) : ℝ :=
  dir (vfY β a) (dir (vfY β a) v) y + ‖y.cone a‖⁻¹ * dir (vfX a) v y
noncomputable def m8Afield (β : κ → ConeAngle) (a : κ) (v : RealConeModel κ ι → ℝ)
    (y : RealConeModel κ ι) : ℝ :=
  dir (vfX a) v y * m8Hθ β a v y +
    ((dir (vfY β a) v y) ^ 2 - (dir (vfX a) v y) ^ 2) * (1 / 2 : ℝ) * ‖y.cone a‖⁻¹
noncomputable def m8Cfield (β : κ → ConeAngle) (a : κ) (v : RealConeModel κ ι → ℝ)
    (y : RealConeModel κ ι) : ℝ :=
  dir (vfX a) v y * dir (vfX a) (dir (vfY β a) v) y

lemma Hfield_eq_m8A_C (β : κ → ConeAngle) (a : κ) (v : RealConeModel κ ι → ℝ)
    (y : RealConeModel κ ι) :
    Hfield β a v y = m8Afield β a v y • vfX a y - m8Cfield β a v y • vfY β a y := by
  rfl

lemma contDiffOn_m8Hθ_m8 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv3 : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContDiffOn ℝ 1 (m8Hθ β a v) (regularModel κ ι) := by
  have hq2 : ContDiffOn ℝ 2 (dir (vfY β a) v) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_two_reg hv3 ((SwarmM2.contDiffOn_vfY β a).of_le (by norm_num))
  have hYq : ContDiffOn ℝ 1 (dir (vfY β a) (dir (vfY β a) v)) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_one_reg hq2 ((SwarmM2.contDiffOn_vfY β a).of_le (by norm_num))
  have hp2 : ContDiffOn ℝ 2 (dir (vfX a) v) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_two_reg hv3 ((SwarmM2.contDiffOn_vfX (ι := ι) a).of_le (by norm_num))
  have hr : ContDiffOn ℝ 1 (fun y : RealConeModel κ ι => ‖y.cone a‖⁻¹) (regularModel κ ι) :=
    (SwarmM2.contDiffOn_r_inv_two (ι := ι) a).of_le (by norm_num)
  exact hYq.add (hr.mul (hp2.of_le (by norm_num)))

lemma hasCompactSupport_m8Hθ_m8 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hvs : HasCompactSupport v) :
    HasCompactSupport (m8Hθ β a v) := by
  have hYq : HasCompactSupport (dir (vfY β a) (dir (vfY β a) v)) :=
    SwarmM6.hasCompactSupport_dir (SwarmM6.hasCompactSupport_dir hvs _) _
  have hp : HasCompactSupport (dir (vfX a) v) := SwarmM6.hasCompactSupport_dir hvs _
  exact hYq.add hp.mul_left

lemma contDiffOn_m8XY_m8 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hv3 : ContDiffOn ℝ 3 v (regularModel κ ι)) :
    ContDiffOn ℝ 1 (fun y => dir (vfX a) (dir (vfY β a) v) y) (regularModel κ ι) := by
  have hq2 : ContDiffOn ℝ 2 (dir (vfY β a) v) (regularModel κ ι) :=
    SwarmM2.contDiffOn_dir_two_reg hv3 ((SwarmM2.contDiffOn_vfY β a).of_le (by norm_num))
  exact SwarmM2.contDiffOn_dir_one_reg hq2 ((SwarmM2.contDiffOn_vfX (ι := ι) a).of_le (by norm_num))

lemma hasCompactSupport_m8XY_m8 (β : κ → ConeAngle) (a : κ)
    {v : RealConeModel κ ι → ℝ} (hvs : HasCompactSupport v) :
    HasCompactSupport (fun y => dir (vfX a) (dir (vfY β a) v) y) :=
  SwarmM6.hasCompactSupport_dir (SwarmM6.hasCompactSupport_dir hvs _) _

lemma integrable_sq_of_continuousOn_bound_support_m8 {f : RealConeModel κ ι → ℝ} {B : ℝ}
    (hcont : ContinuousOn f (regularModel κ ι))
    (hb : ∀ y ∈ regularModel κ ι, |f y| ≤ B) (hfs : HasCompactSupport f) :
    Integrable (fun y => f y ^ 2) volume := by
  refine integrable_of_aeBound_compact_m8 (f := fun y => f y ^ 2) (M := B ^ 2) ?_ ?_ ?_
  · have hfun : (fun y => f y ^ 2) = f ^ 2 := by funext y; simp
    rw [hfun]
    exact (SwarmM6.aestronglyMeasurable_of_continuousOn_regular hcont).pow 2
  · intro y hy
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f y)) (hb y hy) 2
  · simpa only [Function.comp_def] using hfs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)

lemma abs_m8Afield_le_m8A {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |m8Afield β a v y| ≤ m8A β ctx.M := by
  have hp := abs_dir_X_le_m8P ctx hy
  have hq := abs_dir_Y_le_m8P ctx hy
  have hqK := abs_rinv_dir_Y_le_m8K ctx hy
  have hpR := abs_rinv_dir_X_le_m8R ctx hy
  have hS := abs_Hθ_le_m8S ctx hy
  have hfirst : |dir (vfX a) v y * m8Hθ β a v y| ≤ m8P β ctx.M * m8S β ctx.M := by
    rw [abs_mul]
    exact mul_le_mul hp hS (abs_nonneg _) (m8P_nonneg β ctx.hM0)
  have hqmul : |dir (vfY β a) v y * (‖y.cone a‖⁻¹ * dir (vfY β a) v y)| ≤
      m8P β ctx.M * m8K β ctx.M := by
    rw [abs_mul]
    exact mul_le_mul hq hqK (abs_nonneg _) (m8P_nonneg β ctx.hM0)
  have hpmul : |dir (vfX a) v y * (‖y.cone a‖⁻¹ * dir (vfX a) v y)| ≤
      m8P β ctx.M * m8R β ctx.M := by
    rw [abs_mul]
    exact mul_le_mul hp hpR (abs_nonneg _) (m8P_nonneg β ctx.hM0)
  have hsecond : |((dir (vfY β a) v y) ^ 2 - (dir (vfX a) v y) ^ 2) *
      (1 / 2 : ℝ) * ‖y.cone a‖⁻¹| ≤
      (1 / 2 : ℝ) * (m8P β ctx.M * m8K β ctx.M + m8P β ctx.M * m8R β ctx.M) := by
    rw [show ((dir (vfY β a) v y) ^ 2 - (dir (vfX a) v y) ^ 2) *
      (1 / 2 : ℝ) * ‖y.cone a‖⁻¹ = (1 / 2 : ℝ) *
        (dir (vfY β a) v y * (‖y.cone a‖⁻¹ * dir (vfY β a) v y) -
          dir (vfX a) v y * (‖y.cone a‖⁻¹ * dir (vfX a) v y)) by ring]
    have hsub := norm_sub_le
      (dir (vfY β a) v y * (‖y.cone a‖⁻¹ * dir (vfY β a) v y))
      (dir (vfX a) v y * (‖y.cone a‖⁻¹ * dir (vfX a) v y))
    simp only [Real.norm_eq_abs] at hsub
    calc
      |(1 / 2 : ℝ) * (dir (vfY β a) v y * (‖y.cone a‖⁻¹ * dir (vfY β a) v y) -
          dir (vfX a) v y * (‖y.cone a‖⁻¹ * dir (vfX a) v y))| =
          (1 / 2 : ℝ) * |dir (vfY β a) v y * (‖y.cone a‖⁻¹ * dir (vfY β a) v y) -
            dir (vfX a) v y * (‖y.cone a‖⁻¹ * dir (vfX a) v y)| := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (|dir (vfY β a) v y * (‖y.cone a‖⁻¹ * dir (vfY β a) v y)| +
            |dir (vfX a) v y * (‖y.cone a‖⁻¹ * dir (vfX a) v y)|) :=
              mul_le_mul_of_nonneg_left hsub (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (m8P β ctx.M * m8K β ctx.M + m8P β ctx.M * m8R β ctx.M) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
            exact add_le_add hqmul hpmul
  have hadd := norm_add_le (dir (vfX a) v y * m8Hθ β a v y)
    (((dir (vfY β a) v y) ^ 2 - (dir (vfX a) v y) ^ 2) * (1 / 2 : ℝ) * ‖y.cone a‖⁻¹)
  simp only [Real.norm_eq_abs] at hadd
  change |dir (vfX a) v y * m8Hθ β a v y +
    ((dir (vfY β a) v y) ^ 2 - (dir (vfX a) v y) ^ 2) * (1 / 2 : ℝ) * ‖y.cone a‖⁻¹| ≤ _
  calc
    |dir (vfX a) v y * m8Hθ β a v y +
        ((dir (vfY β a) v y) ^ 2 - (dir (vfX a) v y) ^ 2) * (1 / 2 : ℝ) * ‖y.cone a‖⁻¹| ≤
        |dir (vfX a) v y * m8Hθ β a v y| +
          |((dir (vfY β a) v y) ^ 2 - (dir (vfX a) v y) ^ 2) * (1 / 2 : ℝ) * ‖y.cone a‖⁻¹| := hadd
    _ ≤ m8P β ctx.M * m8S β ctx.M +
          (1 / 2 : ℝ) * (m8P β ctx.M * m8K β ctx.M + m8P β ctx.M * m8R β ctx.M) :=
      add_le_add hfirst hsecond
    _ = m8A β ctx.M := by rfl

lemma abs_m8Cfield_le_m8C {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |m8Cfield β a v y| ≤ m8C β ctx.M := by
  rw [m8Cfield, abs_mul]
  exact mul_le_mul (abs_dir_X_le_m8P ctx hy) (abs_dir_XY_le_m8X ctx hy)
    (abs_nonneg _) (m8P_nonneg β ctx.hM0)

lemma norm_Hfield_le_m8H {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    ‖Hfield β a v y‖ ≤ m8H β ctx.M := by
  rw [Hfield_eq_m8A_C]
  calc
    ‖m8Afield β a v y • vfX a y - m8Cfield β a v y • vfY β a y‖ ≤
        ‖m8Afield β a v y • vfX a y‖ + ‖m8Cfield β a v y • vfY β a y‖ := norm_sub_le _ _
    _ = |m8Afield β a v y| * ‖vfX a y‖ + |m8Cfield β a v y| * ‖vfY β a y‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ m8A β ctx.M * 1 + m8C β ctx.M * coneB β := by
      rw [SwarmM2.norm_vfX (hy a), SwarmM2.norm_vfY β (hy a)]
      have hA := abs_m8Afield_le_m8A ctx hy
      have hC := abs_m8Cfield_le_m8C ctx hy
      have hB := SwarmM6.inv_beta_le_coneB β a
      have hA0 := m8A_nonneg β ctx.hM0
      have hC0 := m8C_nonneg β ctx.hM0
      have hB0 := SwarmM6.coneB_nonneg β
      have hβ0 : 0 ≤ (β a).beta⁻¹ := inv_nonneg.mpr (β a).pos.le
      gcongr
    _ = m8H β ctx.M := by dsimp [m8H]; ring

lemma abs_divergence_Hfield_le_m8D {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |divergence (Hfield β a v) y| ≤ m8D β ctx.M := by
  rw [SwarmM6.divergence_Hfield_eq β a hy ctx.hv3]
  change |dir (vfX a) (dir (vfX a) v) y * m8Hθ β a v y -
    dir (vfX a) (dir (vfY β a) v) y ^ 2| ≤ m8D β ctx.M
  have hsub := norm_sub_le
    (dir (vfX a) (dir (vfX a) v) y * m8Hθ β a v y)
    (dir (vfX a) (dir (vfY β a) v) y ^ 2)
  simp only [Real.norm_eq_abs] at hsub
  have hprod : |dir (vfX a) (dir (vfX a) v) y * m8Hθ β a v y| ≤ ctx.M * m8S β ctx.M := by
    rw [abs_mul]
    exact mul_le_mul (abs_dir_XX_le_m8 ctx hy) (abs_Hθ_le_m8S ctx hy)
      (abs_nonneg _) ctx.hM0
  have hsq : |dir (vfX a) (dir (vfY β a) v) y ^ 2| ≤ (m8X β ctx.M) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_dir_XY_le_m8X ctx hy) 2
  calc
    |dir (vfX a) (dir (vfX a) v) y * m8Hθ β a v y - dir (vfX a) (dir (vfY β a) v) y ^ 2| ≤
        |dir (vfX a) (dir (vfX a) v) y * m8Hθ β a v y| +
          |dir (vfX a) (dir (vfY β a) v) y ^ 2| := hsub
    _ ≤ ctx.M * m8S β ctx.M + (m8X β ctx.M) ^ 2 := add_le_add hprod hsq
    _ = m8D β ctx.M := by rfl

lemma integrable_divergence_Hfield_m8 {β : κ → ConeAngle} {a : κ} {v : RealConeModel κ ι → ℝ}
    (ctx : PureCtx β a v) : Integrable (fun y => divergence (Hfield β a v) y) volume := by
  refine integrable_of_aeBound_compact_m8 (f := fun y => divergence (Hfield β a v) y)
    (M := m8D β ctx.M) ?_ ?_ ?_
  · exact SwarmM6.aestronglyMeasurable_of_continuousOn_regular
      (continuousOn_divergence_m8 (contDiffOn_Hfield_m8 β a ctx.hv3))
  · intro y hy
    exact abs_divergence_Hfield_le_m8D ctx hy
  · exact hasCompactSupport_divergence_m8 (hasCompactSupport_Hfield_m8 β a ctx.hvs)

lemma integral_divergence_Hfield_eq_zero_m8 {β : κ → ConeAngle} {a : κ}
    {v : RealConeModel κ ι → ℝ} (ctx : PureCtx β a v) :
    ∫ y, divergence (Hfield β a v) y = 0 := by
  apply SwarmM6.integral_divergence_eq_zero' (contDiffOn_Hfield_m8 β a ctx.hv3)
  · exact ⟨m8H β ctx.M, fun y hy => norm_Hfield_le_m8H ctx hy⟩
  · exact SwarmM6.exists_ball_zero_of_hasCompactSupport (hasCompactSupport_Hfield_m8 β a ctx.hvs)
  · exact integrable_divergence_Hfield_m8 ctx

lemma integral_lap_sq_eq_Hfield_m8 {β : κ → ConeAngle} {a : κ}
    {v : RealConeModel κ ι → ℝ} (ctx : PureCtx β a v) :
    (∫ y, (D2Op.lap (β := β) (ι := ι) a).eval v y ^ 2) =
      ∫ y, dir (vfX a) (dir (vfX a) v) y ^ 2 +
        2 * dir (vfX a) (dir (vfY β a) v) y ^ 2 + m8Hθ β a v y ^ 2 := by
  have hL : Integrable (fun y => (D2Op.lap (β := β) (ι := ι) a).eval v y ^ 2) volume :=
    integrable_eval_sq_m8 (D2Op.lap (β := β) (ι := ι) a) ctx.hv3 ctx.hvs
      (fun y hy D => ctx.hD hy D)
  have hA : Integrable (fun y => dir (vfX a) (dir (vfX a) v) y ^ 2) volume := by
    apply integrable_sq_of_continuousOn_bound_support_m8
      (f := fun y => dir (vfX a) (dir (vfX a) v) y)
    · have hp2 : ContDiffOn ℝ 2 (dir (vfX a) v) (regularModel κ ι) :=
        SwarmM2.contDiffOn_dir_two_reg ctx.hv3
          ((SwarmM2.contDiffOn_vfX (ι := ι) a).of_le (by norm_num))
      exact (SwarmM2.contDiffOn_dir_one_reg hp2
        ((SwarmM2.contDiffOn_vfX (ι := ι) a).of_le (by norm_num))).continuousOn
    · intro y hy
      exact abs_dir_XX_le_m8 ctx hy
    · exact SwarmM6.hasCompactSupport_dir (SwarmM6.hasCompactSupport_dir ctx.hvs _) _
  have hC : Integrable (fun y => dir (vfX a) (dir (vfY β a) v) y ^ 2) volume := by
    apply integrable_sq_of_continuousOn_bound_support_m8
      (f := fun y => dir (vfX a) (dir (vfY β a) v) y)
    · exact (contDiffOn_m8XY_m8 β a ctx.hv3).continuousOn
    · intro y hy
      exact abs_dir_XY_le_m8X ctx hy
    · exact hasCompactSupport_m8XY_m8 β a ctx.hvs
  have hH : Integrable (fun y => m8Hθ β a v y ^ 2) volume := by
    apply integrable_sq_of_continuousOn_bound_support_m8 (f := m8Hθ β a v)
    · exact (contDiffOn_m8Hθ_m8 β a ctx.hv3).continuousOn
    · intro y hy
      exact abs_Hθ_le_m8S ctx hy
    · exact hasCompactSupport_m8Hθ_m8 β a ctx.hvs
  have hdiv : Integrable (fun y => divergence (Hfield β a v) y) volume :=
    integrable_divergence_Hfield_m8 ctx
  have hC2 : Integrable (fun y => 2 * dir (vfX a) (dir (vfY β a) v) y ^ 2) volume :=
    hC.const_mul 2
  have hAB : Integrable (fun y => dir (vfX a) (dir (vfX a) v) y ^ 2 +
      2 * dir (vfX a) (dir (vfY β a) v) y ^ 2) volume :=
    (hA.add hC2).congr (Eventually.of_forall fun _ => rfl)
  have hsum : Integrable (fun y => dir (vfX a) (dir (vfX a) v) y ^ 2 +
      2 * dir (vfX a) (dir (vfY β a) v) y ^ 2 + m8Hθ β a v y ^ 2) volume :=
    (hAB.add hH).congr (Eventually.of_forall fun _ => rfl)
  have hpoint : (fun y => (D2Op.lap (β := β) (ι := ι) a).eval v y ^ 2 -
      (dir (vfX a) (dir (vfX a) v) y ^ 2 +
        2 * dir (vfX a) (dir (vfY β a) v) y ^ 2 + m8Hθ β a v y ^ 2)) =ᵐ[volume]
      (fun y => 2 * divergence (Hfield β a v) y) := by
    filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    have hlap := SwarmM2.lap_eval_eq β a (ctx.hv2 hy) hy
    have hd := SwarmM6.divergence_Hfield_eq β a hy ctx.hv3
    rw [hlap, hd]
    dsimp [m8Hθ]
    ring
  have hEq := integral_congr_ae hpoint
  have hzero : (∫ y, 2 * divergence (Hfield β a v) y) = 0 := by
    rw [integral_const_mul, integral_divergence_Hfield_eq_zero_m8 ctx, mul_zero]
  rw [hzero] at hEq
  rw [integral_sub hL hsum] at hEq
  linarith

end ConicalKahler.Sobolev.M8

namespace ConicalKahler.Sobolev.M8

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real
open RealConeModel
open SwarmM2 SwarmM6

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The vector field represented by `frameD`. -/
noncomputable def frameField_m8 (β : κ → ConeAngle) :
    ConeVar κ ι → RealConeModel κ ι → RealConeModel κ ι
  | .r a => vfX a
  | .θ a => vfY β a
  | .s i => fun _ => vfS i

lemma differentiableAt_frameField_m8 (β : κ → ConeAngle) (k : ConeVar κ ι)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    DifferentiableAt ℝ (frameField_m8 β k) y := by
  cases k with
  | r a => exact differentiableAt_vfX a hy
  | θ a => exact differentiableAt_vfY β a hy
  | s i => exact differentiableAt_const _

lemma frameD_eq_dir_m8 (β : κ → ConeAngle) (k : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hv : DifferentiableAt ℝ v y) (hy : y ∈ regularModel κ ι) :
    frameD β k v y = dir (frameField_m8 β k) v y := by
  have hc : polarOf y ∈ regularPolar κ ι := fun a => polarOf_r_pos hy a
  have hv' : DifferentiableAt ℝ v (polarOf y).toModel := by
    rwa [polarOf_toModel]
  have h := pd_eq_dir β hc hv' k
  rw [polarOf_toModel] at h
  cases k with
  | r a =>
      change pd (.r a) (fun c => v c.toModel) (polarOf y) = dir (vfX a) v y
      simpa only [vfOfVar] using h
  | θ a =>
      change ((β a).beta * ‖y.cone a‖)⁻¹ *
        pd (.θ a) (fun c => v c.toModel) (polarOf y) = dir (vfY β a) v y
      simp only [vfOfVar] at h
      rw [h]
      exact (dir_Y_eq_mul_dir_R β a (g := v) (y := y)).symm
  | s i =>
      change pd (.s i) (fun c => v c.toModel) (polarOf y) =
        dir (fun _ : RealConeModel κ ι => vfS (κ := κ) i) v y
      simpa only [vfOfVar, vfS] using h

lemma frameD_eventuallyEq_dir_m8 (β : κ → ConeAngle) (k : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 1 v (regularModel κ ι))
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    frameD β k v =ᶠ[𝓝 y] dir (frameField_m8 β k) v := by
  filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
  apply frameD_eq_dir_m8 β k ?_ hz
  exact (hv.contDiffAt (isOpen_regularModel.mem_nhds hz)).differentiableAt (by norm_num)

lemma frameD_frameD_eq_dir_dir_m8 (β : κ → ConeAngle) (k l : ConeVar κ ι)
    {v : RealConeModel κ ι → ℝ} (hv : ContDiffOn ℝ 2 v (regularModel κ ι))
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    frameD β k (frameD β l v) y =
      dir (frameField_m8 β k) (dir (frameField_m8 β l) v) y := by
  have hloc : frameD β l v =ᶠ[𝓝 y] dir (frameField_m8 β l) v :=
    frameD_eventuallyEq_dir_m8 β l (hv.of_le (by norm_num)) hy
  have hdirdiff : DifferentiableAt ℝ (dir (frameField_m8 β l) v) y :=
    differentiableAt_dir β (hv.contDiffAt (isOpen_regularModel.mem_nhds hy))
      (differentiableAt_frameField_m8 β l hy)
  have hdiff : DifferentiableAt ℝ (frameD β l v) y :=
    hdirdiff.congr_of_eventuallyEq hloc
  rw [frameD_eq_dir_m8 β k hdiff hy]
  exact dir_congr_eventually hloc

/-- Fresh-name proof of the exact `integral_lap_sq` target. -/
theorem integral_lap_sq_m8 (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    {v : RealConeModel κ ι → ℝ} (hv : BochnerFn β v) {a : κ} (ha : (β a).beta < 1 / 2) :
    ∫ y, (D2Op.lap a : D2Op β ι).eval v y ^ 2 =
      ∫ y, (frameD β (.r a) (frameD β (.r a) v) y ^ 2 +
        2 * frameD β (.r a) (frameD β (.θ a) v) y ^ 2 +
        (frameD β (.θ a) (frameD β (.θ a) v) y + ‖y.cone a‖⁻¹ * frameD β (.r a) v y) ^ 2) := by
  obtain ⟨M, hM⟩ := hv.bounded
  let ctx : PureCtx β a v :=
    { hv3 := hv.contDiffOn
      hvs := hv.hasCompactSupport
      M := max M 0
      hM0 := le_max_right _ _
      hb := fun y hy =>
        ⟨(hM y hy).1.trans (le_max_left _ _),
          (hM y hy).2.1.trans (le_max_left _ _),
          fun D => (hM y hy).2.2 D |>.trans (le_max_left _ _)⟩
      ha := ha }
  refine (integral_lap_sq_eq_Hfield_m8 ctx).trans (integral_congr_ae ?_)
  filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
  have hv2 : ContDiffOn ℝ 2 v (regularModel κ ι) := hv.contDiffOn.of_le (by norm_num)
  have hrr : frameD β (.r a) (frameD β (.r a) v) y =
      dir (vfX a) (dir (vfX a) v) y := by
    simpa only [frameField_m8] using
      (frameD_frameD_eq_dir_dir_m8 β (.r a) (.r a) hv2 hy)
  have hrθ : frameD β (.r a) (frameD β (.θ a) v) y =
      dir (vfX a) (dir (vfY β a) v) y := by
    simpa only [frameField_m8] using
      (frameD_frameD_eq_dir_dir_m8 β (.r a) (.θ a) hv2 hy)
  have hθθ : frameD β (.θ a) (frameD β (.θ a) v) y =
      dir (vfY β a) (dir (vfY β a) v) y := by
    simpa only [frameField_m8] using
      (frameD_frameD_eq_dir_dir_m8 β (.θ a) (.θ a) hv2 hy)
  have hr0 : frameD β (.r a) v y = dir (vfX a) v y := by
    have hd : DifferentiableAt ℝ v y :=
      (hv2.contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
    simpa only [frameField_m8] using frameD_eq_dir_m8 β (.r a) hd hy
  rw [hrr, hrθ, hθθ, hr0]
  rfl

end ConicalKahler.Sobolev.M8
