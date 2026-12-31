module

public import ConicalKahler.Sobolev.LogCutoffLaplacianFinset
public import ConicalKahler.Sobolev.Classical
public import ConicalKahler.Schauder.HessianVertexBase
public import ConicalKahler.Schauder.HessianVertexGeneralAux

/-!
# Cone divergence-form Laplacian of the logarithmic cutoffs

The cutoffs are radial in each cone plane.  Consequently their cone flux agrees
with their Euclidean gradient at regular points.  This file uses that observation
to transfer the tracked Euclidean `L¹` Laplacian estimates to the cone
divergence-form operator, both for Lebesgue measure and for `coneVolume`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.ConeCutoffLaplacian

open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.LogCutoffLaplacian

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The squared radius of one cone factor has zero derivative in every angular
direction.  This is the Cartesian form of radiality. -/
lemma fderiv_norm_sq_cone_rotJ (a b : κ) (y : RealConeModel κ ι) :
    fderiv ℝ (fun z : RealConeModel κ ι => ‖z.cone b‖ ^ 2) y (rotJ a y) = 0 := by
  have h := ((coneProj (ι := ι) b).hasFDerivAt (x := y)).norm_sq
  change fderiv ℝ (fun z : RealConeModel κ ι => ‖(coneProj (ι := ι) b) z‖ ^ 2)
    y (rotJ a y) = 0
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    coneProj_apply, innerSL_apply_apply]
  by_cases hba : b = a
  · subst b
    rw [cone_rotJ, ite_eq_left rfl, ← inner_rotJ, real_inner_comm, inner_rotJ_self]
    simp
  · rw [cone_rotJ, ite_eq_right hba, inner_zero_right]
    simp

end ConicalKahler.Sobolev.ConeCutoffLaplacian

namespace ConicalKahler.Sobolev.ConeCutoffLaplacian

open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.LogCutoffLaplacian

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Every plane-cutoff factor is radial, hence has zero derivative in every
angular direction of the real cone model. -/
lemma fderiv_planeCut_comp_coordIso_rotJ (e : RealConeIndex κ ι ≃ Fin d)
    {m : ℕ} (hm : 0 < m) (a b : κ) (y : RealConeModel κ ι) :
    fderiv ℝ (fun z : RealConeModel κ ι =>
      planeCut m (coneCoords e b).1 (coneCoords e b).2 (coordIso e z)) y (rotJ a y) = 0 := by
  let q : RealConeModel κ ι → ℝ := fun z =>
    planeSq (coneCoords e b).1 (coneCoords e b).2 (coordIso e z)
  have hqeq : q = fun z => ‖z.cone b‖ ^ 2 := by
    funext z
    exact M10VertexApprox.m10_planeSq_coordIso e b z
  have hq0 : fderiv ℝ q y (rotJ a y) = 0 := by
    rw [hqeq]
    exact fderiv_norm_sq_cone_rotJ a b y
  have hq : DifferentiableAt ℝ q y := by
    rw [hqeq]
    exact DifferentiableAt.norm_sq ℝ (coneProj (ι := ι) b).differentiableAt
  have hD : HasDerivAt (logCut m) (deriv (logCut m) (q y)) (q y) :=
    ((contDiff_logCut hm).differentiable (by simp) (q y)).hasDerivAt
  have hcomp := hD.comp_hasFDerivAt y hq.hasFDerivAt
  have hcomp' : HasFDerivAt (fun z => logCut m (q z))
      (deriv (logCut m) (q y) • fderiv ℝ q y) y := by
    simpa only [Function.comp_def] using hcomp
  change fderiv ℝ (fun z => logCut m (q z)) y (rotJ a y) = 0
  rw [hcomp'.fderiv]
  simp [hq0]

/-- The product logarithmic cutoff has zero derivative in every angular
direction, since all of its factors are radial in their own cone planes. -/
lemma fderiv_cutProd_comp_coordIso_rotJ (e : RealConeIndex κ ι ≃ Fin d)
    (n : ℕ) (s : Finset κ) (a : κ) (y : RealConeModel κ ι) :
    fderiv ℝ (fun z : RealConeModel κ ι =>
      SwarmM10.cutProd e n s (coordIso e z)) y (rotJ a y) = 0 := by
  classical
  let g : κ → RealConeModel κ ι → ℝ := fun b z =>
    planeCut (n + 1) (coneCoords e b).1 (coneCoords e b).2 (coordIso e z)
  have hg : ∀ b ∈ s, DifferentiableAt ℝ (g b) y := by
    intro b _
    exact ((contDiff_planeCut n.succ_pos (coneCoords e b).1 (coneCoords e b).2).comp
      (coordIso e).contDiff).differentiable (by simp) y
  unfold SwarmM10.cutProd
  change fderiv ℝ (fun z => ∏ b ∈ s, g b z) y (rotJ a y) = 0
  rw [fderiv_finsetProd hg, sum_apply]
  simp only [smul_apply]
  apply Finset.sum_eq_zero
  intro b _
  rw [show fderiv ℝ (g b) y (rotJ a y) = 0 from
    fderiv_planeCut_comp_coordIso_rotJ e n.succ_pos a b y]
  simp

/-- At a regular point the inverse cone metric fixes the gradient of the
product logarithmic cutoff: all angular projections of that gradient vanish. -/
lemma coneInvOp_gradient_cutProd_comp (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ)
    {y : RealConeModel κ ι} (hy : ∀ a, y.cone a ≠ 0) :
    coneInvOp β y (gradient (fun z : RealConeModel κ ι =>
      SwarmM10.cutProd e n s (coordIso e z)) y) =
    gradient (fun z : RealConeModel κ ι =>
      SwarmM10.cutProd e n s (coordIso e z)) y := by
  let u : RealConeModel κ ι → ℝ := fun z => SwarmM10.cutProd e n s (coordIso e z)
  have hzero (a : κ) : ⟪gradient u y, rotJ a y⟫_ℝ = 0 := by
    rw [inner_gradient]
    exact fderiv_cutProd_comp_coordIso_rotJ e n s a y
  change coneInvOp β y (gradient u y) = gradient u y
  rw [coneInvOp_eq_add_sum β hy]
  simp [hzero]

/-- In Euclidean coordinates, the cone flux of a product logarithmic cutoff
is its ordinary gradient at every regular point. -/
lemma coneFlux_cutProd_of_regular (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ) {x : 𝔼}
    (hx : ∀ a, ((coordIso e).symm x).cone a ≠ 0) :
    coneFlux β e (SwarmM10.cutProd e n s) x =
      gradient (SwarmM10.cutProd e n s) x := by
  rw [coneFlux]
  rw [coneInvOp_gradient_cutProd_comp β e n s (y := (coordIso e).symm x) hx]
  rw [gradient_comp_linearIsometryEquiv]
  simp

/-- For a `C²` scalar function, divergence of its Euclidean gradient is the
coordinate-line Laplacian used in the tracked cutoff estimates. -/
lemma divergence_gradient_eq_euclideanCoordLaplacian {f : 𝔼 → ℝ}
    (hf : ContDiff ℝ 2 f) (x : 𝔼) :
    divergence (gradient f) x = euclideanCoordLaplacian f x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [euclideanCoordLaplacian_eq_fderiv hf x]
  unfold divergence
  apply Finset.sum_congr rfl
  intro k _
  have hgrad : (fun y => gradient f y k) =
      fun y => fderiv ℝ f y (EuclideanSpace.single k 1) := by
    funext y
    exact gradient_apply_single_eq f y k
  rw [hgrad]
  have h := fderiv_clm_apply (c := fderiv ℝ f)
    (u := fun _ : 𝔼 => EuclideanSpace.single k (1 : ℝ)) hD (differentiableAt_const _)
  have happ := congrArg (fun L : 𝔼 →L[ℝ] ℝ => L (EuclideanSpace.single k (1 : ℝ))) h
  simpa using happ

variable [NeZero d]

/-- Off the singular set, the cone divergence-form Laplacian of a product
logarithmic cutoff is exactly its Euclidean coordinate Laplacian. -/
lemma divergence_coneFlux_cutProd_of_notMem_singular (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ) {x : 𝔼}
    (hx : x ∉ coneSingular e) :
    divergence (coneFlux β e (SwarmM10.cutProd e n s)) x =
      euclideanCoordLaplacian (SwarmM10.cutProd e n s) x := by
  have hxreg : ∀ a, ((coordIso e).symm x).cone a ≠ 0 := by
    intro a ha
    apply hx
    rw [coneSingular_eq]
    exact ⟨a, ha⟩
  have hmem : x ∈ (Set.univ : Set 𝔼) \ coneSingular e := ⟨Set.mem_univ x, hx⟩
  have hev : coneFlux β e (SwarmM10.cutProd e n s) =ᶠ[𝓝 x]
      gradient (SwarmM10.cutProd e n s) := by
    filter_upwards [(isOpen_regularPart e isOpen_univ).mem_nhds hmem] with y hy
    apply coneFlux_cutProd_of_regular
    intro a ha
    apply hy.2
    rw [coneSingular_eq]
    exact ⟨a, ha⟩
  rw [divergence_congr hev]
  exact divergence_gradient_eq_euclideanCoordLaplacian
    ((SwarmM10.contDiff_cutProd e n s).of_le (by simp)) x

/-- The same regular-point identity for the coefficient-field presentation
`div (coneCoeffA β e · (∇χ))` of the cone Laplacian. -/
lemma divergence_coneCoeffA_gradient_cutProd_of_notMem_singular (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ) {x : 𝔼}
    (hx : x ∉ coneSingular e) :
    divergence (fun y => coneCoeffA β e y (gradient (SwarmM10.cutProd e n s) y)) x =
      euclideanCoordLaplacian (SwarmM10.cutProd e n s) x := by
  have hfun : (fun y => coneCoeffA β e y (gradient (SwarmM10.cutProd e n s) y)) =
      coneFlux β e (SwarmM10.cutProd e n s) := by
    funext y
    exact coneCoeffA_gradient β e (SwarmM10.cutProd e n s) y
  rw [hfun]
  exact divergence_coneFlux_cutProd_of_notMem_singular β e n s hx

/-- The cone divergence-form Laplacian of a product logarithmic cutoff in the
coordinates numbered by `e`.  This is `div (g⁻¹ ∇χ)`; at regular points the
next theorem identifies it with the ordinary coordinate Laplacian. -/
noncomputable def coneCutoffDivergence (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ) (x : 𝔼) : ℝ :=
  divergence (fun y => coneCoeffA β e y (gradient (SwarmM10.cutProd e n s) y)) x

lemma coneCutoffDivergence_eq_euclideanCoordLaplacian (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ) {x : 𝔼}
    (hx : x ∉ coneSingular e) :
    coneCutoffDivergence β e n s x =
      euclideanCoordLaplacian (SwarmM10.cutProd e n s) x :=
  divergence_coneCoeffA_gradient_cutProd_of_notMem_singular β e n s hx

/-- The two integrands agree almost everywhere on every fixed ball, because
the singular set is null. -/
lemma integral_abs_coneCutoffDivergence_eq_euclidean (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) (n : ℕ) :
    (∫ x in Metric.closedBall (0 : 𝔼) R, |coneCutoffDivergence β e n s x|) =
    ∫ x in Metric.closedBall (0 : 𝔼) R,
      |euclideanCoordLaplacian (SwarmM10.cutProd e n s) x| := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_notMem_coneSingular e)] with x hx
  rw [coneCutoffDivergence_eq_euclideanCoordLaplacian β e n s hx]

/-- Explicit `O(1/(n+1))` Lebesgue-`L¹` bound for the cone divergence-form
Laplacian of the product logarithmic cutoff. -/
lemma integral_closedBall_abs_coneCutoffDivergence_le {C : ℝ}
    (hC : ∀ x : ℝ, |deriv (deriv Real.smoothTransition) x| ≤ C)
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (s : Finset κ) (R : ℝ) (n : ℕ) :
    (∫ x in Metric.closedBall (0 : 𝔼) R, |coneCutoffDivergence β e n s x|) ≤
      (4 * π * C * ∑ a ∈ s, LogCutoffEnergy.transverseVolume e a R) /
        ((n + 1 : ℕ) : ℝ) := by
  rw [integral_abs_coneCutoffDivergence_eq_euclidean β e s R n]
  exact LogCutoffLaplacianFinset.integral_closedBall_abs_euclideanCoordLaplacian_cutProd_le_finset_inv
    hC e s R n

/-- The Lebesgue-`L¹` norm of the cone divergence-form Laplacian of the
product logarithmic cutoff tends to zero on every fixed closed ball. -/
lemma tendsto_integral_abs_coneCutoffDivergence (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) :
    Tendsto (fun n : ℕ =>
      ∫ x in Metric.closedBall (0 : 𝔼) R, |coneCutoffDivergence β e n s x|)
      atTop (𝓝 0) := by
  simpa only [integral_abs_coneCutoffDivergence_eq_euclidean β e s R] using
    (LogCutoffLaplacianFinset.tendsto_integral_abs_euclideanCoordLaplacian_cutProd_finset e s R)

lemma prod_coneAngle_nonneg (β : κ → ConeAngle) : 0 ≤ ∏ a, (β a).beta :=
  Finset.prod_nonneg fun a _ => (β a).pos.le

/-- `coneVolume` is the constant density `∏ βₐ` times Lebesgue measure, so
the weighted cutoff-Laplacian integral is exactly that constant times the
Lebesgue integral. -/
lemma integral_abs_coneCutoffDivergence_coneVolume_eq (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) (n : ℕ) :
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      |coneCutoffDivergence β e n s x| ∂(coneVolume β e)) =
    (∏ a, (β a).beta) *
      ∫ x in Metric.closedBall (0 : 𝔼) R, |coneCutoffDivergence β e n s x| := by
  rw [coneVolume_eq, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (prod_coneAngle_nonneg β)]
  simp only [smul_eq_mul]

/-- Explicit weighted `L¹(coneVolume)` bound for the cone cutoff Laplacian. -/
lemma integral_closedBall_abs_coneCutoffDivergence_coneVolume_le {C : ℝ}
    (hC : ∀ x : ℝ, |deriv (deriv Real.smoothTransition) x| ≤ C)
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (s : Finset κ) (R : ℝ) (n : ℕ) :
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      |coneCutoffDivergence β e n s x| ∂(coneVolume β e)) ≤
    (∏ a, (β a).beta) *
      ((4 * π * C * ∑ a ∈ s, LogCutoffEnergy.transverseVolume e a R) /
        ((n + 1 : ℕ) : ℝ)) := by
  rw [integral_abs_coneCutoffDivergence_coneVolume_eq]
  exact mul_le_mul_of_nonneg_left
    (integral_closedBall_abs_coneCutoffDivergence_le hC β e s R n)
    (prod_coneAngle_nonneg β)

/-- The weighted `L¹(coneVolume)` norm of the cone cutoff Laplacian tends to
zero on every fixed closed ball. -/
lemma tendsto_integral_abs_coneCutoffDivergence_coneVolume (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in Metric.closedBall (0 : 𝔼) R,
      |coneCutoffDivergence β e n s x| ∂(coneVolume β e)) atTop (𝓝 0) := by
  have h := (tendsto_integral_abs_coneCutoffDivergence β e s R).const_mul
    (∏ a, (β a).beta)
  simp only [mul_zero] at h
  refine h.congr fun n => ?_
  exact (integral_abs_coneCutoffDivergence_coneVolume_eq β e s R n).symm

/-- The cone-volume integral of the ordinary gradient norm is the constant
volume density times its Lebesgue integral. -/
lemma integral_norm_gradient_cutProd_coneVolume_eq (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) (n : ℕ) :
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      ‖gradient (SwarmM10.cutProd e n s) x‖ ∂(coneVolume β e)) =
    (∏ a, (β a).beta) *
      ∫ x in Metric.closedBall (0 : 𝔼) R,
        ‖gradient (SwarmM10.cutProd e n s) x‖ := by
  rw [coneVolume_eq, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (prod_coneAngle_nonneg β)]
  simp only [smul_eq_mul]

/-- The cone-weighted `L¹` gradient of the product logarithmic cutoff tends
to zero on every fixed closed ball. -/
lemma tendsto_integral_norm_gradient_cutProd_coneVolume (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in Metric.closedBall (0 : 𝔼) R,
      ‖gradient (SwarmM10.cutProd e n s) x‖ ∂(coneVolume β e)) atTop (𝓝 0) := by
  have h := (LogCutoffLaplacianFinset.tendsto_integral_norm_gradient_cutProd_finset
    e s R).const_mul (∏ a, (β a).beta)
  simp only [mul_zero] at h
  refine h.congr fun n => ?_
  exact (integral_norm_gradient_cutProd_coneVolume_eq β e s R n).symm

/-- The coordinate operator used in the integral estimates is literally the
divergence of the transported model flux `coneFlux`. -/
lemma coneCutoffDivergence_eq_divergence_coneFlux (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ) (x : 𝔼) :
    coneCutoffDivergence β e n s x =
      divergence (coneFlux β e (SwarmM10.cutProd e n s)) x := by
  unfold coneCutoffDivergence
  congr 1
  funext y
  exact coneCoeffA_gradient β e (SwarmM10.cutProd e n s) y

/-- Model-space form of the regular-point identity: for
`χₙ(y) = cutProd e n s (coordIso e y)`, the divergence of
`coneInvOp β y (gradient χₙ y)` is the Euclidean coordinate Laplacian. -/
lemma divergence_coneInvOp_gradient_cutProd_comp_of_regular (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ)
    {y : RealConeModel κ ι} (hy : ∀ a, y.cone a ≠ 0) :
    divergence (fun z => coneInvOp β z (gradient (fun w : RealConeModel κ ι =>
      SwarmM10.cutProd e n s (coordIso e w)) z)) y =
    euclideanCoordLaplacian (SwarmM10.cutProd e n s) (coordIso e y) := by
  let W : RealConeModel κ ι → RealConeModel κ ι := fun z =>
    coneInvOp β z (gradient (fun w : RealConeModel κ ι =>
      SwarmM10.cutProd e n s (coordIso e w)) z)
  have h := divergence_coordIso e W (coordIso e y)
  have hx : coordIso e y ∉ coneSingular e := by
    intro hS
    rw [coneSingular_eq] at hS
    obtain ⟨a, ha⟩ := hS
    rw [LinearIsometryEquiv.symm_apply_apply] at ha
    exact hy a ha
  calc
    divergence (fun z => coneInvOp β z (gradient (fun w : RealConeModel κ ι =>
        SwarmM10.cutProd e n s (coordIso e w)) z)) y = divergence W y := rfl
    _ = divergence (coneFlux β e (SwarmM10.cutProd e n s)) (coordIso e y) := by
      change divergence W y =
        divergence (fun x => coordIso e (W ((coordIso e).symm x))) (coordIso e y)
      simpa only [LinearIsometryEquiv.symm_apply_apply] using h.symm
    _ = euclideanCoordLaplacian (SwarmM10.cutProd e n s) (coordIso e y) :=
      divergence_coneFlux_cutProd_of_notMem_singular β e n s hx

/-- The product logarithmic cutoff viewed on the real cone model. -/
noncomputable def modelCutProd (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ)
    (s : Finset κ) : RealConeModel κ ι → ℝ :=
  fun y => SwarmM10.cutProd e n s (coordIso e y)

/-- The model-space cone divergence-form Laplacian of `modelCutProd`. -/
noncomputable def modelConeCutoffDivergence (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ)
    (y : RealConeModel κ ι) : ℝ :=
  divergence (fun z => coneInvOp β z (gradient (modelCutProd e n s) z)) y

lemma coordIso_notMem_coneSingular_of_regular (e : RealConeIndex κ ι ≃ Fin d)
    {y : RealConeModel κ ι} (hy : ∀ a, y.cone a ≠ 0) :
    coordIso e y ∉ coneSingular e := by
  intro hS
  rw [coneSingular_eq] at hS
  obtain ⟨a, ha⟩ := hS
  rw [LinearIsometryEquiv.symm_apply_apply] at ha
  exact hy a ha

lemma modelConeCutoffDivergence_eq_coordinate (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ)
    {y : RealConeModel κ ι} (hy : ∀ a, y.cone a ≠ 0) :
    modelConeCutoffDivergence β e n s y =
      coneCutoffDivergence β e n s (coordIso e y) := by
  rw [modelConeCutoffDivergence]
  change divergence (fun z => coneInvOp β z (gradient (fun w : RealConeModel κ ι =>
    SwarmM10.cutProd e n s (coordIso e w)) z)) y = _
  rw [divergence_coneInvOp_gradient_cutProd_comp_of_regular β e n s hy,
    coneCutoffDivergence_eq_euclideanCoordLaplacian β e n s
      (coordIso_notMem_coneSingular_of_regular e hy)]

/-- Change of variables from a model closed ball to its Euclidean coordinate
ball for the absolute cone cutoff Laplacian. -/
lemma integral_abs_modelConeCutoffDivergence_eq_coordinate (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) (n : ℕ) :
    (∫ y in Metric.closedBall (0 : RealConeModel κ ι) R,
      |modelConeCutoffDivergence β e n s y|) =
    ∫ x in Metric.closedBall (0 : 𝔼) R, |coneCutoffDivergence β e n s x| := by
  let L := coordIso e
  have hpre : L ⁻¹' Metric.closedBall (0 : 𝔼) R =
      Metric.closedBall (0 : RealConeModel κ ι) R := by
    convert L.isometry.preimage_closedBall (0 : RealConeModel κ ι) R using 1; simp
  have hmp : MeasurePreserving L
      (volume.restrict (Metric.closedBall (0 : RealConeModel κ ι) R))
      (volume.restrict (Metric.closedBall (0 : 𝔼) R)) := by
    rw [← hpre]
    exact L.measurePreserving.restrict_preimage measurableSet_closedBall
  have h := hmp.integral_comp L.toHomeomorph.measurableEmbedding
    (fun x => |coneCutoffDivergence β e n s x|)
  calc
    (∫ y in Metric.closedBall (0 : RealConeModel κ ι) R,
        |modelConeCutoffDivergence β e n s y|) =
        ∫ y in Metric.closedBall (0 : RealConeModel κ ι) R,
          |coneCutoffDivergence β e n s (L y)| := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae
        (ae_mem_regularModel (κ := κ) (ι := ι))] with y hy
      simpa only [L] using congrArg (fun r : ℝ => |r|)
        (modelConeCutoffDivergence_eq_coordinate β e n s hy)
    _ = ∫ x in Metric.closedBall (0 : 𝔼) R, |coneCutoffDivergence β e n s x| := by
      simpa only [L, Function.comp_apply] using h

/-- Direct model-space explicit `O(1/(n+1))` bound for the divergence of
`coneInvOp β · (gradient (modelCutProd e n s))`. -/
lemma integral_closedBall_abs_modelConeCutoffDivergence_le {C : ℝ}
    (hC : ∀ x : ℝ, |deriv (deriv Real.smoothTransition) x| ≤ C)
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (s : Finset κ) (R : ℝ) (n : ℕ) :
    (∫ y in Metric.closedBall (0 : RealConeModel κ ι) R,
      |modelConeCutoffDivergence β e n s y|) ≤
      (4 * π * C * ∑ a ∈ s, LogCutoffEnergy.transverseVolume e a R) /
        ((n + 1 : ℕ) : ℝ) := by
  rw [integral_abs_modelConeCutoffDivergence_eq_coordinate]
  exact integral_closedBall_abs_coneCutoffDivergence_le hC β e s R n

/-- Direct model-space Lebesgue-`L¹` zero limit for the cone divergence-form
Laplacian of the product logarithmic cutoff. -/
lemma tendsto_integral_abs_modelConeCutoffDivergence (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) :
    Tendsto (fun n : ℕ => ∫ y in Metric.closedBall (0 : RealConeModel κ ι) R,
      |modelConeCutoffDivergence β e n s y|) atTop (𝓝 0) := by
  simpa only [integral_abs_modelConeCutoffDivergence_eq_coordinate β e s R] using
    (tendsto_integral_abs_coneCutoffDivergence β e s R)

end ConicalKahler.Sobolev.ConeCutoffLaplacian
