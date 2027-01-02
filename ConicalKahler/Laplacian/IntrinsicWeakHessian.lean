module

public import ConicalKahler.Laplacian.IntrinsicHessianOps
public import ConicalKahler.Schauder.HessianVertexGeneralAux
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Intrinsic weak covariant Hessian on the regular part of a product of cones

This file defines the weak covariant Hessian of a `W^{1,2}` function on the regular locus
`regularModel κ ι = {y | ∀ a, y.cone a ≠ 0}` of the real cone model, in the orthonormal frame
`E_k` used throughout the project.

The frame components `H_{ij}` are required to be square integrable on the whole domain `Ω` and
to satisfy, for every compactly supported smooth test function `φ` supported in `Ω` and away
from the singular set,

  `∫_Ω H_{ij} φ = -∫_Ω (E_j u) (E_i φ + div(E_i) φ) - ∫_Ω φ · du(∇_{E_i} E_j)`.

The singular set is Lebesgue-null; test functions are supported away from it, and the identity
on `Ω ∩ regularModel` extends to `Ω` almost everywhere.

Main declarations:

* `frameConnAt`, `frameGradOfPair`, `WeakHessianPairing`, `IsWeakFrameGradOn`,
  `WeakHessianIdentity`, `IsWeakHessianOn`.
* `divFrame_eq_divergence_frameField`, `frameD_eq_inner_gradient`,
  `isWeakFrameGradOn_of_mem_W12`: the frame weak gradient induced by a pair in `W^{1,2}`.
* `isWeakHessianOn_of_contDiffOn_regular`: classical `C²` representatives give the weak Hessian
  with components `orthHess` (and `frameHess`).
* uniqueness, locality, symmetry and the trace identity (below).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-! ### Connection coefficients and the frame on the real model -/

/-- Connection coefficients `∇_{E_i} E_j = ∑_m frameConnAt β i j m E_m` evaluated at a point of
the real model. -/
noncomputable def frameConnAt (β : κ → ConeAngle) (i j m : ConeVar κ ι)
    (y : RealConeModel κ ι) : ℝ :=
  frameConn β i j m (polarOf y)

/-- The frame components of a Euclidean vector field `G`: `du_k(y) = ⟨G(y), E_k(y)⟩`. -/
noncomputable def frameGradOfPair (β : κ → ConeAngle)
    (G : RealConeModel κ ι → RealConeModel κ ι) (k : ConeVar κ ι)
    (y : RealConeModel κ ι) : ℝ :=
  ⟪G y, frameField_m5 β k y⟫_ℝ

/-- The pairing of the weak Hessian component `H_{ij}` with a test function `φ` on `Ω`. -/
noncomputable def WeakHessianPairing (β : κ → ConeAngle) (Ω : Set (RealConeModel κ ι))
    (du : ConeVar κ ι → RealConeModel κ ι → ℝ) (i j : ConeVar κ ι)
    (φ : RealConeModel κ ι → ℝ) : ℝ :=
  - (∫ y in Ω, du j y * adjFrame β i φ y ∂volume) -
    ∫ y in Ω, φ y * (∑ m, frameConnAt β i j m y * du m y) ∂volume

/-- `du` are weak frame derivatives of `u` on `Ω` against test functions supported in
`Ω ∩ regularModel`. -/
def IsWeakFrameGradOn (β : κ → ConeAngle) (Ω : Set (RealConeModel κ ι))
    (u : RealConeModel κ ι → ℝ) (du : ConeVar κ ι → RealConeModel κ ι → ℝ) : Prop :=
  ∀ (k : ConeVar κ ι) (φ : RealConeModel κ ι → ℝ),
    IsTestFn (Ω ∩ regularModel κ ι) φ →
    ∫ y in Ω, u y * adjFrame β k φ y ∂volume = -∫ y in Ω, du k y * φ y ∂volume

/-- The distributional identity defining the weak Hessian components, without the `L²`
requirement. -/
def WeakHessianIdentity (β : κ → ConeAngle) (Ω : Set (RealConeModel κ ι))
    (du : ConeVar κ ι → RealConeModel κ ι → ℝ)
    (H : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ) : Prop :=
  ∀ (i j : ConeVar κ ι) (φ : RealConeModel κ ι → ℝ),
    IsTestFn (Ω ∩ regularModel κ ι) φ →
    ∫ y in Ω, H i j y * φ y ∂volume = WeakHessianPairing β Ω du i j φ

/-- **Intrinsic weak covariant Hessian of `(u, du)` on `Ω`.**

`du` are the weak frame first derivatives, `u` and `du` are square integrable on `Ω`, the frame
components `H i j` are square integrable on `Ω`, and the distributional pairing formula holds for
every smooth compactly supported test function supported in `Ω` away from the singular set. -/
structure IsWeakHessianOn (β : κ → ConeAngle) (Ω : Set (RealConeModel κ ι))
    (u : RealConeModel κ ι → ℝ) (du : ConeVar κ ι → RealConeModel κ ι → ℝ)
    (H : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ) : Prop where
  u_memLp : MemLp u 2 (volume.restrict Ω)
  weakGrad : IsWeakFrameGradOn β Ω u du
  du_memLp : ∀ k, MemLp (du k) 2 (volume.restrict Ω)
  hess_memLp : ∀ i j, MemLp (H i j) 2 (volume.restrict Ω)
  pairing : WeakHessianIdentity β Ω du H

/-! ### Elementary frame identities on the regular part -/

lemma contDiffOn_frameField (β : κ → ConeAngle) (k : ConeVar κ ι) :
    ContDiffOn ℝ ∞ (frameField_m5 β k) (regularModel κ ι) := by
  cases k with
  | r a => exact contDiffOn_vfX a
  | θ a => exact contDiffOn_vfY β a
  | s i => exact (contDiff_vfS (κ := κ) (ι := ι) i).contDiffOn

lemma divFrame_eq_divergence_frameField (β : κ → ConeAngle) (k : ConeVar κ ι)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    divFrame β k y = divergence (frameField_m5 β k) y := by
  cases k with
  | r a =>
      simpa [divFrame, frameField_m5] using (divergence_vfX (ι := ι) a hy).symm
  | θ a =>
      simpa [divFrame, frameField_m5] using (divergence_vfY β a hy).symm
  | s i =>
      have h := congrFun (divergence_vfS (κ := κ) (ι := ι) i) y
      simpa [divFrame, frameField_m5] using h.symm

lemma frameD_eq_inner_gradient (β : κ → ConeAngle) (k : ConeVar κ ι)
    {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hU : DifferentiableAt ℝ U y) :
    frameD β k U y = ⟪gradient U y, frameField_m5 β k y⟫_ℝ := by
  rw [frameD_eq_dirField_m5 β k hy hU, SwarmM2.dir, inner_gradient]

/-- `frameD k U` is the derivative of `U` along the smooth frame field `E_k`. -/
lemma frameD_eq_dir (β : κ → ConeAngle) (k : ConeVar κ ι)
    {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hU : DifferentiableAt ℝ U y) :
    frameD β k U y = dir (frameField_m5 β k) U y :=
  frameD_eq_dirField_m5 β k hy hU

lemma frameD_add (β : κ → ConeAngle) (k : ConeVar κ ι)
    {U V : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hU : DifferentiableAt ℝ U y) (hV : DifferentiableAt ℝ V y) :
    frameD β k (fun z => U z + V z) y = frameD β k U y + frameD β k V y := by
  have hfun : (fun z => U z + V z) = U + V := rfl
  rw [hfun, frameD_eq_dirField_m5 β k hy (by simpa using hU.add hV),
    frameD_eq_dirField_m5 β k hy hU, frameD_eq_dirField_m5 β k hy hV]
  exact SwarmM2.dir_add hU hV

lemma frameD_sub (β : κ → ConeAngle) (k : ConeVar κ ι)
    {U V : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hU : DifferentiableAt ℝ U y) (hV : DifferentiableAt ℝ V y) :
    frameD β k (fun z => U z - V z) y = frameD β k U y - frameD β k V y := by
  have hfun : (fun z => U z - V z) = U - V := rfl
  rw [hfun, frameD_eq_dirField_m5 β k hy (by simpa using hU.sub hV),
    frameD_eq_dirField_m5 β k hy hU, frameD_eq_dirField_m5 β k hy hV]
  exact SwarmM2.dir_sub hU hV

lemma frameD_const_mul (β : κ → ConeAngle) (k : ConeVar κ ι) (c : ℝ)
    {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hU : DifferentiableAt ℝ U y) :
    frameD β k (fun z => c * U z) y = c * frameD β k U y := by
  have hfun : (fun z => c * U z) = c • U := rfl
  rw [hfun, frameD_eq_dirField_m5 β k hy (by simpa using hU.const_smul c),
    frameD_eq_dirField_m5 β k hy hU]
  exact SwarmM2.dir_const_mul c hU

lemma frameD_sum {α : Type*} (β : κ → ConeAngle) (k : ConeVar κ ι) (s : Finset α)
    {F : α → RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) y) :
    frameD β k (fun z => ∑ a ∈ s, F a z) y = ∑ a ∈ s, frameD β k (F a) y := by
  classical
  have hdiff : DifferentiableAt ℝ (fun z => ∑ a ∈ s, F a z) y :=
    DifferentiableAt.fun_sum fun a ha => hF a ha
  rw [frameD_eq_dirField_m5 β k hy hdiff]
  have h := SwarmM2.dir_fun_sum s F (frameField_m5 β k) hF
  rw [h]
  exact Finset.sum_congr rfl fun a ha => (frameD_eq_dirField_m5 β k hy (hF a ha)).symm

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.Sobolev

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- A smooth function on an open subset of the real cone model times a test function on that
subset is a test function. -/
lemma IsTestFn.mul_contDiffOn_real {W : Set (RealConeModel κ ι)} (hW : IsOpen W)
    {φ η : RealConeModel κ ι → ℝ} (hφ : IsTestFn W φ)
    (hη : ContDiffOn ℝ ∞ η W) : IsTestFn W (fun x => φ x * η x) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, hφ.hasCompactSupport.mul_right,
    (tsupport_mul_subset_left).trans hφ.tsupport_subset⟩
  by_cases hx : x ∈ tsupport φ
  · exact (hφ.contDiff.contDiffAt.mul
      ((hη x (hφ.tsupport_subset hx)).contDiffAt (hW.mem_nhds (hφ.tsupport_subset hx))))
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

/-- The coordinate components of `frameField_m5` are smooth on the regular part. -/
lemma contDiffOn_frameField_coord (β : κ → ConeAngle) (k : ConeVar κ ι) (j : RealConeIndex κ ι) :
    ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => frameField_m5 β k y j) (regularModel κ ι) := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn
    (ConicalKahler.IntrinsicHessian.contDiffOn_frameField (κ := κ) (ι := ι) β k)

/-- `adjFrame k φ` is globally smooth when `φ` is a smooth test function supported in the
regular part (it vanishes in a neighbourhood of the singular set). -/
lemma contDiff_adjFrame_of_isTestFn (β : κ → ConeAngle) (k : ConeVar κ ι)
    {φ : RealConeModel κ ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hreg : tsupport φ ⊆ regularModel κ ι) :
    ContDiff ℝ ∞ (M2VertexLimit.adjFrame β k φ) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport φ
  · have hxreg : x ∈ regularModel κ ι := hreg hx
    have hregN : regularModel κ ι ∈ 𝓝 x := isOpen_regularModel.mem_nhds hxreg
    have hφreg : ContDiffOn ℝ 2 φ (regularModel κ ι) :=
      hφ.contDiffOn.of_le (by simp)
    change ContDiffAt ℝ ∞
      (fun z : RealConeModel κ ι => frameD β k φ z + M2VertexLimit.divFrame β k z * φ z) x
    refine ContDiffAt.add ?_ ?_
    · refine contDiffAt_infty.mpr fun n => ?_
      have hdir : ContDiffAt ℝ n
          (fun z : RealConeModel κ ι => SwarmM2.dir (frameField_m5 β k) φ z) x := by
        exact SwarmM2.contDiffAt_dir_of_field (n := n)
          ((contDiffAt_infty.mp hφ.contDiffAt) (n + 1))
          (((ConicalKahler.IntrinsicHessian.contDiffOn_frameField (κ := κ) (ι := ι) β k).contDiffAt hregN).of_le (by simp))
      refine hdir.congr_of_eventuallyEq ?_
      filter_upwards [frameD_eventuallyEq_dir_m5 β k hφreg hxreg] with z hz
      have hzf : frameDirFun_m5 β k φ z = SwarmM2.dir (frameField_m5 β k) φ z :=
        frameDirFun_eq_dir_m5 (κ := κ) (ι := ι) β k φ z
      rw [← hzf]
      exact hz
    · exact ((M2VertexLimit.contDiffOn_divFrame (κ := κ) (ι := ι) β k).contDiffAt hregN).mul hφ.contDiffAt
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with z hz
    exact M2VertexLimit.adjFrame_eq_zero_of_notMem_tsupport β k hz

/-- `adjFrame k φ` is a test function on the regular part when `φ` is one. -/
lemma isTestFn_adjFrame (β : κ → ConeAngle) (k : ConeVar κ ι)
    {φ : RealConeModel κ ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ regularModel κ ι) :
    IsTestFn (regularModel κ ι) (M2VertexLimit.adjFrame β k φ) := by
  refine ⟨contDiff_adjFrame_of_isTestFn β k hφ hφreg, ?_, ?_⟩
  · exact IsCompact.of_isClosed_subset hφs.isCompact (isClosed_tsupport _)
      (M2VertexLimit.tsupport_adjFrame_subset β k φ)
  · exact (M2VertexLimit.tsupport_adjFrame_subset β k φ).trans hφreg

/-- Pointwise identity: on a regular point, the formal frame adjoint `adjFrame k φ` is the sum
of the Euclidean coordinate derivatives of `φ * E_k`. -/
lemma adjFrame_eq_sum_fderiv (β : κ → ConeAngle) (k : ConeVar κ ι)
    {φ : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hφ : DifferentiableAt ℝ φ y) :
    M2VertexLimit.adjFrame β k φ y =
      ∑ j : RealConeIndex κ ι,
        fderiv ℝ (fun z : RealConeModel κ ι => φ z * frameField_m5 β k z j) y
          (EuclideanSpace.single j (1 : ℝ)) := by
  have hcoord_diff : ∀ j : RealConeIndex κ ι,
      DifferentiableAt ℝ (fun z : RealConeModel κ ι => frameField_m5 β k z j) y := by
    intro j
    have hcd := (contDiffOn_frameField_coord β k j).contDiffAt
      (isOpen_regularModel.mem_nhds hy)
    exact hcd.differentiableAt (by simp)
  have hterm : ∀ j : RealConeIndex κ ι,
      fderiv ℝ (fun z : RealConeModel κ ι => φ z * frameField_m5 β k z j) y
          (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ φ y (EuclideanSpace.single j 1) * frameField_m5 β k y j +
          φ y * fderiv ℝ (fun z : RealConeModel κ ι => frameField_m5 β k z j) y
            (EuclideanSpace.single j 1) := by
    intro j
    have hfun : (fun z : RealConeModel κ ι => φ z * frameField_m5 β k z j) =
        φ * fun z => frameField_m5 β k z j := rfl
    rw [hfun, fderiv_mul hφ (hcoord_diff j)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ j : RealConeIndex κ ι,
      fderiv ℝ φ y (EuclideanSpace.single j 1) * frameField_m5 β k y j) =
      fderiv ℝ φ y (frameField_m5 β k y) := by
    have h := sum_fderiv_mul_apply (κ := κ) (ι := ι) (fderiv ℝ φ y) (frameField_m5 β k y)
    simpa [mul_comm] using h
  have h2 : (∑ j : RealConeIndex κ ι,
      fderiv ℝ (fun z : RealConeModel κ ι => frameField_m5 β k z j) y
        (EuclideanSpace.single j 1)) = M2VertexLimit.divFrame β k y := by
    rw [ConicalKahler.IntrinsicHessian.divFrame_eq_divergence_frameField β k hy]
    rfl
  rw [h1, h2]
  change frameD β k φ y + M2VertexLimit.divFrame β k y * φ y =
    fderiv ℝ φ y (frameField_m5 β k y) + φ y * M2VertexLimit.divFrame β k y
  rw [frameD_eq_dirField_m5 β k hy hφ]
  rw [mul_comm (M2VertexLimit.divFrame β k y) (φ y)]
  rfl

/-- The weak-gradient identity of a pair in `W^{1,2}` on the real cone model, in integral
form. -/
theorem integral_fst_mul_fderiv_realCone {Ω : Set (RealConeModel κ ι)}
    {v : L2Pair volume Ω} (hv : v ∈ W12 volume Ω) {φ : RealConeModel κ ι → ℝ}
    (hφ : IsTestFn Ω φ) (w : RealConeModel κ ι) :
    ∫ x in Ω, v.fst x * fderiv ℝ φ x w = -∫ x in Ω, φ x * ⟪v.snd x, w⟫_ℝ := by
  have h := hv φ hφ w
  rw [L2.inner_def, L2.inner_def] at h
  have h1 : ∫ x in Ω, ⟪v.fst x, ((hφ.memLp_fderiv_apply (μ := volume) w 2 Ω).toLp
      (fun x => fderiv ℝ φ x w)) x⟫_ℝ = ∫ x in Ω, v.fst x * fderiv ℝ φ x w := by
    refine integral_congr_ae ?_
    filter_upwards [(hφ.memLp_fderiv_apply (μ := volume) w 2 Ω).coeFn_toLp] with x hx
    rw [hx]
    simp [mul_comm]
  have h2 : ∫ x in Ω, ⟪v.snd x, ((hφ.memLp_smul_vec (μ := volume) w 2 Ω).toLp
      (fun x => φ x • w)) x⟫_ℝ = ∫ x in Ω, φ x * ⟪v.snd x, w⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [(hφ.memLp_smul_vec (μ := volume) w 2 Ω).coeFn_toLp] with x hx
    rw [hx, real_inner_smul_right]
  rw [h1, h2] at h
  exact h

end ConicalKahler.Sobolev

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The frame vector fields are almost everywhere strongly measurable (they are continuous on
the conull open regular part). -/
lemma frameField_aestronglyMeasurable_restrict (β : κ → ConeAngle) (k : ConeVar κ ι)
    (Ω : Set (RealConeModel κ ι)) :
    AEStronglyMeasurable (frameField_m5 β k) (volume.restrict Ω) := by
  have hreg : AEStronglyMeasurable (frameField_m5 β k) (volume.restrict (regularModel κ ι)) :=
    (contDiffOn_frameField β k).continuousOn.aestronglyMeasurable isOpen_regularModel.measurableSet
  have hsub : AEStronglyMeasurable (frameField_m5 β k)
      (volume.restrict (Ω ∩ regularModel κ ι)) :=
    hreg.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hcongr : volume.restrict Ω = volume.restrict (Ω ∩ regularModel κ ι) := by
    refine Measure.restrict_congr_set ?_
    rw [Filter.eventuallyEq_set]
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    exact ⟨fun hΩ => ⟨hΩ, hy⟩, fun h => h.1⟩
  rwa [hcongr]

/-- The frame weak gradient of a pair in `L²(Ω) × L²(Ω; ℝ^d)` is square integrable on `Ω`. -/
lemma memLp_frameGradOfPair (β : κ → ConeAngle) {Ω : Set (RealConeModel κ ι)}
    (v : L2Pair volume Ω) (k : ConeVar κ ι) :
    MemLp (frameGradOfPair β (fun y => v.snd y) k) 2 (volume.restrict Ω) := by
  have hv : MemLp (fun y => v.snd y) 2 (volume.restrict Ω) := Lp.memLp v.snd
  have hf_aesm : AEStronglyMeasurable
      (fun y => ⟪v.snd y, frameField_m5 β k y⟫_ℝ) (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable v.snd).inner (frameField_aestronglyMeasurable_restrict β k Ω)
  change MemLp (fun y => ⟪v.snd y, frameField_m5 β k y⟫_ℝ) 2 (volume.restrict Ω)
  refine MemLp.of_le_mul (c := m4Kβ β) hv hf_aesm ?_
  filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hy
  have h1 : ‖⟪v.snd y, frameField_m5 β k y⟫_ℝ‖ ≤
      ‖v.snd y‖ * ‖frameField_m5 β k y‖ := norm_inner_le_norm _ _
  have h2 : ‖frameField_m5 β k y‖ ≤ m4Kβ β := m4_norm_frameField_le β k hy
  calc ‖⟪v.snd y, frameField_m5 β k y⟫_ℝ‖
      ≤ ‖v.snd y‖ * ‖frameField_m5 β k y‖ := h1
    _ ≤ ‖v.snd y‖ * m4Kβ β := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = m4Kβ β * ‖v.snd y‖ := by ring

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Pointwise divergence identity: `Dφ(V) + div(V) φ` is the sum of the Euclidean coordinate
derivatives of `φ V`. -/
lemma fderiv_add_divergence_eq_sum {V : RealConeModel κ ι → RealConeModel κ ι}
    {φ : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hφ : DifferentiableAt ℝ φ y)
    (hV : ∀ j : RealConeIndex κ ι,
      DifferentiableAt ℝ (fun z : RealConeModel κ ι => V z j) y) :
    fderiv ℝ φ y (V y) + divergence V y * φ y =
      ∑ j : RealConeIndex κ ι,
        fderiv ℝ (fun z : RealConeModel κ ι => φ z * V z j) y
          (EuclideanSpace.single j (1 : ℝ)) := by
  have hterm : ∀ j : RealConeIndex κ ι,
      fderiv ℝ (fun z : RealConeModel κ ι => φ z * V z j) y
          (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ φ y (EuclideanSpace.single j 1) * V y j +
          φ y * fderiv ℝ (fun z : RealConeModel κ ι => V z j) y
            (EuclideanSpace.single j (1 : ℝ)) := by
    intro j
    have hfun : (fun z : RealConeModel κ ι => φ z * V z j) =
        φ * fun z => V z j := rfl
    rw [hfun, fderiv_mul hφ (hV j)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ j : RealConeIndex κ ι,
      fderiv ℝ φ y (EuclideanSpace.single j 1) * V y j) =
      fderiv ℝ φ y (V y) := by
    have h := sum_fderiv_mul_apply (κ := κ) (ι := ι) (fderiv ℝ φ y) (V y)
    simpa [mul_comm] using h
  have h2 : (∑ j : RealConeIndex κ ι,
      fderiv ℝ (fun z : RealConeModel κ ι => V z j) y
        (EuclideanSpace.single j 1)) = divergence V y := rfl
  rw [h1, h2, mul_comm (divergence V y) (φ y)]

/-- **Weak gradient against a smooth vector field.** If `v = (u, G) ∈ W^{1,2}(Ω)` and `V` is
smooth on the regular part, then for a test function `φ` supported in `Ω` away from the
singular set,

  `∫_Ω u (Dφ(V) + div(V) φ) = -∫_Ω φ ⟨G, V⟩`.

Applying this to the frame field `E_k` gives the weak frame derivative identity. -/
theorem integral_fst_mul_vectorField_adjoin {Ω : Set (RealConeModel κ ι)}
    {v : L2Pair volume Ω} (hv : v ∈ W12 volume Ω)
    {V : RealConeModel κ ι → RealConeModel κ ι} {φ : RealConeModel κ ι → ℝ}
    (hφ : IsTestFn (Ω ∩ regularModel κ ι) φ)
    (hV : ∀ j : RealConeIndex κ ι,
      ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => V y j) (regularModel κ ι)) :
    ∫ y in Ω, v.fst y * (fderiv ℝ φ y (V y) + divergence V y * φ y) ∂volume =
      - ∫ y in Ω, φ y * ⟪v.snd y, V y⟫_ℝ ∂volume := by
  have hφreg : IsTestFn (regularModel κ ι) φ := hφ.mono inter_subset_right
  have hψj : ∀ j : RealConeIndex κ ι,
      IsTestFn Ω (fun y : RealConeModel κ ι => φ y * V y j) := by
    intro j
    have hprod : IsTestFn (regularModel κ ι) (fun y : RealConeModel κ ι => φ y * V y j) :=
      hφreg.mul_contDiffOn_real isOpen_regularModel (hV j)
    exact ⟨hprod.contDiff, hprod.hasCompactSupport,
      (tsupport_mul_subset_left).trans (hφ.tsupport_subset.trans inter_subset_left)⟩
  have hint1 : ∀ j : RealConeIndex κ ι, Integrable (fun y : RealConeModel κ ι =>
      v.fst y * fderiv ℝ (fun z : RealConeModel κ ι => φ z * V z j) y
        (EuclideanSpace.single j (1 : ℝ))) (volume.restrict Ω) := by
    intro j
    exact integrable_mul_of_memLp_two (Lp.memLp v.fst)
      ((hψj j).memLp_fderiv_apply (μ := volume) (EuclideanSpace.single j 1) 2 Ω)
  have hint2 : ∀ j : RealConeIndex κ ι, Integrable (fun y : RealConeModel κ ι =>
      φ y * V y j * ⟪v.snd y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ)
      (volume.restrict Ω) := by
    intro j
    have h1 : MemLp (fun y : RealConeModel κ ι => φ y * V y j) 2 (volume.restrict Ω) :=
      (hψj j).memLp 2 Ω
    have h2 : MemLp (fun y : RealConeModel κ ι =>
        ⟪v.snd y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) 2 (volume.restrict Ω) :=
      (Lp.memLp v.snd).inner_const _
    exact integrable_mul_of_memLp_two h1 h2
  have hL : ∫ y in Ω, v.fst y * (fderiv ℝ φ y (V y) + divergence V y * φ y) ∂volume =
      ∑ j : RealConeIndex κ ι, ∫ y in Ω, v.fst y *
        fderiv ℝ (fun z : RealConeModel κ ι => φ z * V z j) y
          (EuclideanSpace.single j (1 : ℝ)) ∂volume := by
    rw [← integral_finsetSum Finset.univ (fun j _ => hint1 j)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hy
    have hVdiff : ∀ j : RealConeIndex κ ι,
        DifferentiableAt ℝ (fun z : RealConeModel κ ι => V z j) y := fun j =>
      ((hV j).contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by simp)
    have h := fderiv_add_divergence_eq_sum (V := V) (φ := φ) (y := y)
      (hφ.differentiable y) hVdiff
    rw [h, Finset.mul_sum]
  rw [hL]
  have hR : ∀ j : RealConeIndex κ ι,
      ∫ y in Ω, v.fst y * fderiv ℝ (fun z : RealConeModel κ ι => φ z * V z j) y
          (EuclideanSpace.single j (1 : ℝ)) ∂volume =
        - ∫ y in Ω, φ y * V y j * ⟪v.snd y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ ∂volume := by
    intro j
    have h := integral_fst_mul_fderiv_realCone (κ := κ) (ι := ι) hv (hψj j)
      (EuclideanSpace.single j (1 : ℝ))
    have hcongr : ∫ y in Ω, φ y * V y j * ⟪v.snd y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ ∂volume
        = ∫ y in Ω, (fun z : RealConeModel κ ι => φ z * V z j) y *
            ⟪v.snd y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ ∂volume := rfl
    rw [h, hcongr]
  simp_rw [hR]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ (fun j _ => hint2 j)]
  rw [neg_inj]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hy
  have hsum : (∑ j : RealConeIndex κ ι,
      V y j * ⟪v.snd y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) =
      ⟪v.snd y, V y⟫_ℝ := by
    have hcoord : ∀ j : RealConeIndex κ ι,
        ⟪v.snd y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = v.snd y j := by
      intro j
      simp [EuclideanSpace.inner_single_right]
    simp_rw [hcoord]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  calc (∑ j : RealConeIndex κ ι,
        φ y * V y j * ⟪v.snd y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ)
      = φ y * (∑ j : RealConeIndex κ ι,
          V y j * ⟪v.snd y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = φ y * ⟪v.snd y, V y⟫_ℝ := by rw [hsum]

end ConicalKahler.Sobolev

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **Frame weak derivatives from a weak gradient pair.** If `v = (u, G) ∈ W^{1,2}(Ω)`, then
`du_k(y) = ⟨G(y), E_k(y)⟩` are the weak frame derivatives of `u` on `Ω`. -/
theorem isWeakFrameGradOn_of_mem_W12 (β : κ → ConeAngle) {Ω : Set (RealConeModel κ ι)}
    {v : L2Pair volume Ω} (hv : v ∈ W12 volume Ω) :
    IsWeakFrameGradOn β Ω v.fst (frameGradOfPair β (fun y => v.snd y)) := by
  intro k φ hφ
  have h := ConicalKahler.Sobolev.integral_fst_mul_vectorField_adjoin (κ := κ) (ι := ι) hv
    (V := frameField_m5 β k) (φ := φ) hφ (fun j => contDiffOn_frameField_coord β k j)
  have hL : ∫ y in Ω, v.fst y * adjFrame β k φ y ∂volume =
      ∫ y in Ω, v.fst y * (fderiv ℝ φ y (frameField_m5 β k y) +
        divergence (frameField_m5 β k) y * φ y) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hy
    have hφd : DifferentiableAt ℝ φ y := hφ.differentiable y
    have hfd : frameD β k φ y = fderiv ℝ φ y (frameField_m5 β k y) :=
      frameD_eq_dirField_m5 β k hy hφd
    have hdiv : divFrame β k y = divergence (frameField_m5 β k) y :=
      divFrame_eq_divergence_frameField β k hy
    change v.fst y * (frameD β k φ y + divFrame β k y * φ y) = _
    rw [hfd, hdiv]
  have hR : ∫ y in Ω, φ y * ⟪v.snd y, frameField_m5 β k y⟫_ℝ ∂volume =
      ∫ y in Ω, frameGradOfPair β (fun z => v.snd z) k y * φ y ∂volume := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [frameGradOfPair, mul_comm]
  rw [hL, h, hR]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The classical frame Hessian expression `E_i (E_j U) - ∑_m c_{ij}^m E_m U` on the real
model. On the regular part it agrees with `orthHess β i j (U ∘ toModel) (polarOf ·)`. -/
noncomputable def frameHessD (β : κ → ConeAngle) (i j : ConeVar κ ι)
    (U : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  frameD β i (frameD β j U) y -
    ∑ m : ConeVar κ ι, frameConnAt β i j m y * frameD β m U y

/-- `frameConnAt` is smooth on the regular part. -/
lemma contDiffOn_frameConnAt (β : κ → ConeAngle) (i j m : ConeVar κ ι) :
    ContDiffOn ℝ ∞ (frameConnAt β i j m) (regularModel κ ι) := by
  have hinv : ∀ a : κ, ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => (‖y.cone a‖)⁻¹)
      (regularModel κ ι) := by
    intro a
    have h := M2VertexLimit.contDiffOn_divFrame (κ := κ) (ι := ι) β (.r a)
    convert h using 1
    funext y
    simp [M2VertexLimit.divFrame]
  cases i <;> cases j <;> cases m <;>
    unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn
  all_goals try simp [polarOf]
  all_goals
    first
    | exact contDiffOn_const
    | (split_ifs
       · simpa [polarOf] using hinv _
       · exact contDiffOn_const)
    | (split_ifs
       · simpa [polarOf] using (hinv _).neg
       · exact contDiffOn_const)

/-- Integration by parts for a smooth function on the regular part and a test function supported
in the regular part. -/
lemma isWeakFrameGradOn_of_contDiffOn_regular (β : κ → ConeAngle)
    {Ω : Set (RealConeModel κ ι)} {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) :
    IsWeakFrameGradOn β Ω U (fun k y => frameD β k U y) := by
  intro k φ hφ
  have hφreg : tsupport φ ⊆ regularModel κ ι :=
    hφ.tsupport_subset.trans inter_subset_right
  have hU1 : ContDiffOn ℝ 1 U (regularModel κ ι) := hU.of_le (by norm_num)
  have hfrc : ContinuousOn (frameD β k U) (regularModel κ ι) := by
    have h := contDiffOn_frameD_m5 β k (n := 1) (v := U) hU
    exact h.continuousOn
  have hφcd : ContDiffOn ℝ 1 φ (regularModel κ ι) :=
    (hφ.contDiff.of_le (by simp)).contDiffOn
  have hibp := M2VertexLimit.integral_frameD_mul_eq_neg β k hU1 hfrc hφcd
    hφ.hasCompactSupport hφreg
  have h1 : ∫ y in Ω, U y * adjFrame β k φ y ∂volume =
      ∫ y, U y * adjFrame β k φ y ∂volume := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [M2VertexLimit.adjFrame_eq_zero_of_notMem_tsupport (ψ := φ) (y := y) β k ?_]
    · ring
    intro hmem
    exact hy (hφ.tsupport_subset hmem).1
  have h2 : ∫ y in Ω, frameD β k U y * φ y ∂volume =
      ∫ y, frameD β k U y * φ y ∂volume := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have hφy : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hy (hφ.tsupport_subset hmem).1)
    rw [hφy, mul_zero]
  rw [h1, h2, hibp, neg_neg]

/-- The weak-Hessian distributional identity for classical `C²` representatives on the regular
part. -/
theorem weakHessianIdentity_of_contDiffOn_regular (β : κ → ConeAngle)
    {Ω : Set (RealConeModel κ ι)} {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) :
    WeakHessianIdentity β Ω (fun k y => frameD β k U y)
      (fun i j y => frameHessD β i j U y) := by
  intro i j φ hφ
  have hφreg : tsupport φ ⊆ regularModel κ ι :=
    hφ.tsupport_subset.trans inter_subset_right
  have hU1 : ContDiffOn ℝ 1 U (regularModel κ ι) := hU.of_le (by norm_num)
  have hUfr : ∀ m : ConeVar κ ι, ContinuousOn (frameD β m U) (regularModel κ ι) := by
    intro m
    have h := contDiffOn_frameD_m5 β m (n := 1) (v := U) hU
    exact h.continuousOn
  have hUfr2 : ContinuousOn (frameD β i (frameD β j U)) (regularModel κ ι) := by
    have h1 : ContDiffOn ℝ 1 (frameD β j U) (regularModel κ ι) :=
      contDiffOn_frameD_m5 β j (n := 1) (v := U) hU
    have h2 := contDiffOn_frameD_m5 β i (n := 0) h1
    simpa using h2.continuousOn
  have hφs : HasCompactSupport φ := hφ.hasCompactSupport
  have hφcd : ContDiffOn ℝ ∞ φ (regularModel κ ι) := hφ.contDiff.contDiffOn
  -- the connection coefficient times the test function
  have hcφ : ∀ m : ConeVar κ ι,
      ContDiffOn ℝ 1 (fun y : RealConeModel κ ι => frameConnAt β i j m y * φ y)
        (regularModel κ ι) ∧
      HasCompactSupport (fun y : RealConeModel κ ι => frameConnAt β i j m y * φ y) ∧
      tsupport (fun y : RealConeModel κ ι => frameConnAt β i j m y * φ y) ⊆
        regularModel κ ι := by
    intro m
    have hc : ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => frameConnAt β i j m y)
        (regularModel κ ι) := contDiffOn_frameConnAt β i j m
    have hcd : ContDiffOn ℝ 1 (fun y : RealConeModel κ ι => frameConnAt β i j m y * φ y)
        (regularModel κ ι) := (hc.mul hφcd).of_le (by simp)
    have hsub : tsupport (fun y : RealConeModel κ ι => frameConnAt β i j m y * φ y) ⊆
        tsupport φ := tsupport_mul_subset_right
    have hcomp : HasCompactSupport (fun y : RealConeModel κ ι => frameConnAt β i j m y * φ y) :=
      IsCompact.of_isClosed_subset hφs.isCompact (isClosed_tsupport _) hsub
    exact ⟨hcd, hcomp, hsub.trans hφreg⟩
  -- integrability of the two terms
  have hintA : Integrable (fun y : RealConeModel κ ι =>
      frameD β i (frameD β j U) y * φ y) := by
    have hsub : tsupport (fun y : RealConeModel κ ι =>
        frameD β i (frameD β j U) y * φ y) ⊆ tsupport φ := tsupport_mul_subset_right
    exact integrable_of_continuousOn_hasCompactSupport
      (hUfr2.mul hφ.contDiff.continuous.continuousOn)
      (IsCompact.of_isClosed_subset hφs.isCompact (isClosed_tsupport _) hsub)
      (hsub.trans hφreg)
  have hintB : ∀ m : ConeVar κ ι, Integrable (fun y : RealConeModel κ ι =>
      frameD β m U y * (frameConnAt β i j m y * φ y)) := by
    intro m
    have hc := hcφ m
    have hsub : tsupport (fun y : RealConeModel κ ι =>
        frameD β m U y * (frameConnAt β i j m y * φ y)) ⊆
        tsupport (fun y => frameConnAt β i j m y * φ y) := tsupport_mul_subset_right
    exact integrable_of_continuousOn_hasCompactSupport
      ((hUfr m).mul hc.1.continuousOn)
      (IsCompact.of_isClosed_subset hc.2.1 (isClosed_tsupport _) hsub)
      (hsub.trans hc.2.2)
  -- global integrals
  have hLHS : ∫ y in Ω, frameHessD β i j U y * φ y ∂volume =
      ∫ y, U y * adjFrame β j (adjFrame β i φ) y ∂volume -
        ∑ m : ConeVar κ ι, ∫ y, frameD β m U y *
          (frameConnAt β i j m y * φ y) ∂volume := by
    have hset : ∫ y in Ω, frameHessD β i j U y * φ y ∂volume =
        ∫ y, frameHessD β i j U y * φ y ∂volume := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      have hφy : φ y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hmem => hy (hφ.tsupport_subset hmem).1)
      simp [hφy]
    rw [hset]
    have hpt : (fun y : RealConeModel κ ι => frameHessD β i j U y * φ y) =
        fun y => frameD β i (frameD β j U) y * φ y -
          ∑ m : ConeVar κ ι, frameD β m U y * (frameConnAt β i j m y * φ y) := by
      funext y
      change (frameD β i (frameD β j U) y -
        ∑ m : ConeVar κ ι, frameConnAt β i j m y * frameD β m U y) * φ y = _
      rw [sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have hsum : Integrable (fun y : RealConeModel κ ι =>
        ∑ m : ConeVar κ ι, frameD β m U y * (frameConnAt β i j m y * φ y)) :=
      integrable_finsetSum Finset.univ (fun m _ => hintB m)
    rw [hpt, integral_sub hintA hsum,
      integral_finsetSum Finset.univ (fun m _ => hintB m)]
    rw [show ∫ y, frameD β i (frameD β j U) y * φ y ∂volume =
        ∫ y, U y * adjFrame β j (adjFrame β i φ) y ∂volume from
      M2VertexLimit.integral_frameD_frameD_mul_eq β i j hU hφ.contDiff hφs hφreg]
  -- the pairing, with the first term integrated by parts
  have hfirst : ∫ y, frameD β j U y * adjFrame β i φ y ∂volume =
      - ∫ y, U y * adjFrame β j (adjFrame β i φ) y ∂volume := by
    have hφ2 : ContDiffOn ℝ 2 φ (regularModel κ ι) := (hφ.contDiff.of_le (by simp)).contDiffOn
    have hadj := M2VertexLimit.adjFrame_test β i hφ2 hφs hφreg
    exact M2VertexLimit.integral_frameD_mul_eq_neg β j hU1 (hUfr j) hadj.1 hadj.2.1 hadj.2.2
  have hpair : WeakHessianPairing β Ω (fun k y => frameD β k U y) i j φ =
      ∫ y, U y * adjFrame β j (adjFrame β i φ) y ∂volume -
        ∑ m : ConeVar κ ι, ∫ y, frameD β m U y *
          (frameConnAt β i j m y * φ y) ∂volume := by
    unfold WeakHessianPairing
    have hset1 : ∫ y in Ω, frameD β j U y * adjFrame β i φ y ∂volume =
        ∫ y, frameD β j U y * adjFrame β i φ y ∂volume := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      rw [M2VertexLimit.adjFrame_eq_zero_of_notMem_tsupport (ψ := φ) (y := y) β i ?_]
      · ring
      intro hmem
      exact hy (hφ.tsupport_subset hmem).1
    have hset2 : ∫ y in Ω, φ y * (∑ m : ConeVar κ ι,
          frameConnAt β i j m y * frameD β m U y) ∂volume =
        ∑ m : ConeVar κ ι, ∫ y, frameD β m U y *
          (frameConnAt β i j m y * φ y) ∂volume := by
      have hzero : ∀ y, y ∉ Ω →
          φ y * (∑ m : ConeVar κ ι, frameConnAt β i j m y * frameD β m U y) = 0 := by
        intro y hy
        have hφy : φ y = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hmem => hy (hφ.tsupport_subset hmem).1)
        rw [hφy, zero_mul]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      have hpt : (fun y : RealConeModel κ ι =>
          φ y * (∑ m : ConeVar κ ι, frameConnAt β i j m y * frameD β m U y)) =
          fun y => ∑ m : ConeVar κ ι, frameD β m U y * (frameConnAt β i j m y * φ y) := by
        funext y
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      rw [hpt, integral_finsetSum Finset.univ (fun m _ => hintB m)]
    rw [hset1, hset2, hfirst]
    ring
  rw [hpair, hLHS]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- A classical `C²` representative on the regular part, with all its frame derivatives and frame
Hessian components square integrable on `Ω`, gives an intrinsic weak Hessian on `Ω`. -/
theorem isWeakHessianOn_of_contDiffOn_regular (β : κ → ConeAngle)
    {Ω : Set (RealConeModel κ ι)} {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hU_memLp : MemLp U 2 (volume.restrict Ω))
    (hDU_memLp : ∀ k : ConeVar κ ι,
      MemLp (fun y : RealConeModel κ ι => frameD β k U y) 2 (volume.restrict Ω))
    (hH_memLp : ∀ i j : ConeVar κ ι,
      MemLp (fun y : RealConeModel κ ι => frameHessD β i j U y) 2 (volume.restrict Ω)) :
    IsWeakHessianOn β Ω U (fun k y => frameD β k U y)
      (fun i j y => frameHessD β i j U y) where
  u_memLp := hU_memLp
  weakGrad := isWeakFrameGradOn_of_contDiffOn_regular β hU
  du_memLp := hDU_memLp
  hess_memLp := hH_memLp
  pairing := weakHessianIdentity_of_contDiffOn_regular β hU

/-- A pair in `W^{1,2}(Ω)` together with a weak Hessian identity for the induced frame weak
gradient and square-integrable `H` defines an intrinsic weak Hessian on `Ω`. -/
theorem isWeakHessianOn_of_mem_W12 (β : κ → ConeAngle) {Ω : Set (RealConeModel κ ι)}
    {v : L2Pair volume Ω} {H : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hv : v ∈ W12 volume Ω)
    (hH_memLp : ∀ i j : ConeVar κ ι, MemLp (H i j) 2 (volume.restrict Ω))
    (hpair : WeakHessianIdentity β Ω (frameGradOfPair β (fun y => v.snd y)) H) :
    IsWeakHessianOn β Ω v.fst (frameGradOfPair β (fun y => v.snd y)) H where
  u_memLp := Lp.memLp v.fst
  weakGrad := isWeakFrameGradOn_of_mem_W12 β hv
  du_memLp := fun k => memLp_frameGradOfPair β v k
  hess_memLp := hH_memLp
  pairing := hpair

/-- **Uniqueness of the intrinsic weak Hessian.** Two square-integrable functions satisfying the
weak Hessian identity for the same weak first derivatives agree almost everywhere on `Ω`. -/
theorem ae_eq_of_weakHessianIdentity (β : κ → ConeAngle) {Ω : Set (RealConeModel κ ι)}
    (hΩ : IsOpen Ω) {du : ConeVar κ ι → RealConeModel κ ι → ℝ}
    {H H' : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hH : WeakHessianIdentity β Ω du H)
    (hH' : WeakHessianIdentity β Ω du H')
    (hH_mem : ∀ i j : ConeVar κ ι, MemLp (H i j) 2 (volume.restrict Ω))
    (hH'_mem : ∀ i j : ConeVar κ ι, MemLp (H' i j) 2 (volume.restrict Ω)) :
    ∀ i j : ConeVar κ ι, H i j =ᵐ[volume.restrict Ω] H' i j := by
  intro i j
  set W : Set (RealConeModel κ ι) := Ω ∩ regularModel κ ι with hWdef
  have hW : IsOpen W := hΩ.inter isOpen_regularModel
  have hdiff : MemLp (fun y : RealConeModel κ ι => H i j y - H' i j y) 2
      (volume.restrict Ω) := (hH_mem i j).sub (hH'_mem i j)
  have hloc : LocallyIntegrableOn (fun y : RealConeModel κ ι => H i j y - H' i j y)
      W volume := by
    have h1 : LocallyIntegrable (fun y : RealConeModel κ ι => H i j y - H' i j y)
        (volume.restrict Ω) := hdiff.locallyIntegrable (by norm_num)
    exact (locallyIntegrableOn_of_locallyIntegrable_restrict h1).mono_set inter_subset_left
  have hzero : ∀ᵐ x ∂volume, x ∈ W →
      (fun y : RealConeModel κ ι => H i j y - H' i j y) x = 0 := by
    refine hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro g hg hgs hgW
    have hgtest : IsTestFn W g := ⟨hg, hgs, hgW⟩
    have hgΩ : IsTestFn (Ω ∩ regularModel κ ι) g := hgtest.mono (by
      intro y hy; exact hy)
    have hpairH := hH i j g hgΩ
    have hpairH' := hH' i j g hgΩ
    have hset : ∫ x, g x • (fun y : RealConeModel κ ι => H i j y - H' i j y) x ∂volume =
        ∫ y in Ω, (H i j y - H' i j y) * g y ∂volume := by
      have hsupp : ∀ y, y ∉ Ω → (H i j y - H' i j y) * g y = 0 := by
        intro y hy
        have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hy ((hgW hmem).1))
        rw [hgy, mul_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [smul_eq_mul, mul_comm]
    have hsub_int : ∫ y in Ω, (H i j y - H' i j y) * g y ∂volume =
        ∫ y in Ω, H i j y * g y ∂volume - ∫ y in Ω, H' i j y * g y ∂volume := by
      have hi1 : Integrable (fun y : RealConeModel κ ι => H i j y * g y)
          (volume.restrict Ω) := by
        exact integrable_mul_of_memLp_two (hH_mem i j) (hgtest.memLp 2 Ω)
      have hi2 : Integrable (fun y : RealConeModel κ ι => H' i j y * g y)
          (volume.restrict Ω) := by
        exact integrable_mul_of_memLp_two (hH'_mem i j) (hgtest.memLp 2 Ω)
      have hpt : (fun y : RealConeModel κ ι => (H i j y - H' i j y) * g y) =
          fun y => H i j y * g y - H' i j y * g y := by
        funext y; ring
      rw [hpt, integral_sub hi1 hi2]
    rw [hset, hsub_int, hpairH, hpairH', sub_self]
  have haeΩ : (fun y : RealConeModel κ ι => H i j y - H' i j y) =ᵐ[volume.restrict Ω] 0 := by
    change ∀ᵐ x ∂volume.restrict Ω, (fun y : RealConeModel κ ι => H i j y - H' i j y) x = 0
    rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hzero, ae_mem_regularModel (κ := κ) (ι := ι)] with x hx hxreg hxΩ
    exact hx ⟨hxΩ, hxreg⟩
  filter_upwards [haeΩ] with x hx
  exact sub_eq_zero.mp hx

/-- **Uniqueness of `IsWeakHessianOn`.** -/
theorem IsWeakHessianOn.ae_eq (β : κ → ConeAngle) {Ω : Set (RealConeModel κ ι)}
    (hΩ : IsOpen Ω) {u : RealConeModel κ ι → ℝ}
    {du : ConeVar κ ι → RealConeModel κ ι → ℝ}
    {H H' : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hH : IsWeakHessianOn β Ω u du H) (hH' : IsWeakHessianOn β Ω u du H') :
    ∀ i j : ConeVar κ ι, H i j =ᵐ[volume.restrict Ω] H' i j :=
  ae_eq_of_weakHessianIdentity β hΩ hH.pairing hH'.pairing hH.hess_memLp hH'.hess_memLp

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **Locality of the intrinsic weak Hessian.** If two weak Hessians on `Ω` and `Ω'` have the
same weak first derivatives on an open subset `W ⊆ Ω ∩ Ω'` of the regular part, then their
components agree almost everywhere on `W`. -/
theorem IsWeakHessianOn.ae_eq_on_open (β : κ → ConeAngle)
    {Ω Ω' : Set (RealConeModel κ ι)}
    {u v : RealConeModel κ ι → ℝ}
    {du dv : ConeVar κ ι → RealConeModel κ ι → ℝ}
    {H H' : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hH : IsWeakHessianOn β Ω u du H) (hH' : IsWeakHessianOn β Ω' v dv H')
    {W : Set (RealConeModel κ ι)} (hW : IsOpen W) (hWΩ : W ⊆ Ω) (hWΩ' : W ⊆ Ω')
    (hWreg : W ⊆ regularModel κ ι)
    (hdu : ∀ k : ConeVar κ ι, du k =ᵐ[volume.restrict W] dv k) :
    ∀ i j : ConeVar κ ι, H i j =ᵐ[volume.restrict W] H' i j := by
  intro i j
  have hloc : LocallyIntegrableOn (fun y : RealConeModel κ ι => H i j y - H' i j y)
      W volume := by
    have h1 : LocallyIntegrable (fun y : RealConeModel κ ι => H i j y)
        (volume.restrict Ω) := (hH.hess_memLp i j).locallyIntegrable (by norm_num)
    have h2 : LocallyIntegrable (fun y : RealConeModel κ ι => H' i j y)
        (volume.restrict Ω') := (hH'.hess_memLp i j).locallyIntegrable (by norm_num)
    have hloc1 : LocallyIntegrableOn (fun y : RealConeModel κ ι => H i j y) W volume :=
      (locallyIntegrableOn_of_locallyIntegrable_restrict h1).mono_set hWΩ
    have hloc2 : LocallyIntegrableOn (fun y : RealConeModel κ ι => H' i j y) W volume :=
      (locallyIntegrableOn_of_locallyIntegrable_restrict h2).mono_set hWΩ'
    exact hloc1.sub hloc2
  have hzero : ∀ᵐ x ∂volume, x ∈ W →
      (fun y : RealConeModel κ ι => H i j y - H' i j y) x = 0 := by
    refine hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro g hg hgs hgW
    have hgWtest : IsTestFn W g := ⟨hg, hgs, hgW⟩
    have htestΩ : IsTestFn (Ω ∩ regularModel κ ι) g :=
      ⟨hg, hgs, fun y hy => ⟨hWΩ (hgW hy), hWreg (hgW hy)⟩⟩
    have htestΩ' : IsTestFn (Ω' ∩ regularModel κ ι) g :=
      ⟨hg, hgs, fun y hy => ⟨hWΩ' (hgW hy), hWreg (hgW hy)⟩⟩
    have hpair := hH.pairing i j g htestΩ
    have hpair' := hH'.pairing i j g htestΩ'
    have hpairEq : WeakHessianPairing β Ω du i j g =
        WeakHessianPairing β Ω' dv i j g := by
      unfold WeakHessianPairing
      have hts : tsupport (adjFrame β i g) ⊆ W :=
        (M2VertexLimit.tsupport_adjFrame_subset β i g).trans hgW
      have hfirstEq : ∫ y in Ω, du j y * adjFrame β i g y ∂volume =
          ∫ y in Ω', dv j y * adjFrame β i g y ∂volume := by
        have hΩW : ∫ y in Ω, du j y * adjFrame β i g y ∂volume =
            ∫ y in W, du j y * adjFrame β i g y ∂volume := by
          have hzeroΩ : ∀ y, y ∉ Ω → du j y * adjFrame β i g y = 0 := by
            intro y hy
            rw [M2VertexLimit.adjFrame_eq_zero_of_notMem_tsupport (ψ := g) (y := y) β i ?_]
            · ring
            intro hmem
            exact hy (hWΩ (hgW hmem))
          have hzeroW : ∀ y, y ∉ W → du j y * adjFrame β i g y = 0 := by
            intro y hy
            rw [M2VertexLimit.adjFrame_eq_zero_of_notMem_tsupport (ψ := g) (y := y) β i ?_]
            · ring
            intro hmem
            exact hy (hgW hmem)
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ,
            setIntegral_eq_integral_of_forall_compl_eq_zero hzeroW]
        have hΩ'W : ∫ y in Ω', dv j y * adjFrame β i g y ∂volume =
            ∫ y in W, dv j y * adjFrame β i g y ∂volume := by
          have hzeroΩ' : ∀ y, y ∉ Ω' → dv j y * adjFrame β i g y = 0 := by
            intro y hy
            rw [M2VertexLimit.adjFrame_eq_zero_of_notMem_tsupport (ψ := g) (y := y) β i ?_]
            · ring
            intro hmem
            exact hy (hWΩ' (hgW hmem))
          have hzeroW : ∀ y, y ∉ W → dv j y * adjFrame β i g y = 0 := by
            intro y hy
            rw [M2VertexLimit.adjFrame_eq_zero_of_notMem_tsupport (ψ := g) (y := y) β i ?_]
            · ring
            intro hmem
            exact hy (hgW hmem)
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ',
            setIntegral_eq_integral_of_forall_compl_eq_zero hzeroW]
        have hW_eq : ∫ y in W, du j y * adjFrame β i g y ∂volume =
            ∫ y in W, dv j y * adjFrame β i g y ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hdu j] with y hy
          rw [hy]
        rw [hΩW, hW_eq, ← hΩ'W]
      have hsecondEq : ∫ y in Ω, g y * (∑ m : ConeVar κ ι,
            frameConnAt β i j m y * du m y) ∂volume =
          ∫ y in Ω', g y * (∑ m : ConeVar κ ι,
            frameConnAt β i j m y * dv m y) ∂volume := by
        have hΩW : ∫ y in Ω, g y * (∑ m : ConeVar κ ι,
              frameConnAt β i j m y * du m y) ∂volume =
            ∫ y in W, g y * (∑ m : ConeVar κ ι,
              frameConnAt β i j m y * du m y) ∂volume := by
          have hzeroΩ : ∀ y, y ∉ Ω → g y * (∑ m : ConeVar κ ι,
                frameConnAt β i j m y * du m y) = 0 := by
            intro y hy
            have hgy : g y = 0 :=
              image_eq_zero_of_notMem_tsupport (fun hmem => hy (hWΩ (hgW hmem)))
            rw [hgy, zero_mul]
          have hzeroW : ∀ y, y ∉ W → g y * (∑ m : ConeVar κ ι,
                frameConnAt β i j m y * du m y) = 0 := by
            intro y hy
            have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hy (hgW hmem))
            rw [hgy, zero_mul]
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ,
            setIntegral_eq_integral_of_forall_compl_eq_zero hzeroW]
        have hΩ'W : ∫ y in Ω', g y * (∑ m : ConeVar κ ι,
              frameConnAt β i j m y * dv m y) ∂volume =
            ∫ y in W, g y * (∑ m : ConeVar κ ι,
              frameConnAt β i j m y * dv m y) ∂volume := by
          have hzeroΩ' : ∀ y, y ∉ Ω' → g y * (∑ m : ConeVar κ ι,
                frameConnAt β i j m y * dv m y) = 0 := by
            intro y hy
            have hgy : g y = 0 :=
              image_eq_zero_of_notMem_tsupport (fun hmem => hy (hWΩ' (hgW hmem)))
            rw [hgy, zero_mul]
          have hzeroW : ∀ y, y ∉ W → g y * (∑ m : ConeVar κ ι,
                frameConnAt β i j m y * dv m y) = 0 := by
            intro y hy
            have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hy (hgW hmem))
            rw [hgy, zero_mul]
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ',
            setIntegral_eq_integral_of_forall_compl_eq_zero hzeroW]
        have hW_eq : ∫ y in W, g y * (∑ m : ConeVar κ ι,
              frameConnAt β i j m y * du m y) ∂volume =
            ∫ y in W, g y * (∑ m : ConeVar κ ι,
              frameConnAt β i j m y * dv m y) ∂volume := by
          refine integral_congr_ae ?_
          have hae_all : ∀ᵐ y ∂volume.restrict W, ∀ m : ConeVar κ ι,
              du m y = dv m y := ae_all_iff.mpr hdu
          filter_upwards [hae_all] with y hy
          simp_rw [hy]
        rw [hΩW, hW_eq, ← hΩ'W]
      rw [hfirstEq, hsecondEq]
    -- integrability of H*g and H'*g on Ω and Ω'
    have htestΩ'' : IsTestFn Ω g := ⟨hg, hgs, fun y hy => hWΩ (hgW hy)⟩
    have htestΩ''' : IsTestFn Ω' g := ⟨hg, hgs, fun y hy => hWΩ' (hgW hy)⟩
    have hi1Ω' : IntegrableOn (fun y : RealConeModel κ ι => H i j y * g y) Ω volume :=
      integrable_mul_of_memLp_two (hH.hess_memLp i j) (htestΩ''.memLp 2 Ω)
    have hi2Ω' : IntegrableOn (fun y : RealConeModel κ ι => H' i j y * g y) Ω' volume :=
      integrable_mul_of_memLp_two (hH'.hess_memLp i j) (htestΩ'''.memLp 2 Ω')
    have hW_H : ∫ y in W, H i j y * g y ∂volume = ∫ y in Ω, H i j y * g y ∂volume := by
      have hzeroW : ∀ y, y ∉ W → H i j y * g y = 0 := by
        intro y hy
        have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hy (hgW hmem))
        rw [hgy, mul_zero]
      have hzeroΩ : ∀ y, y ∉ Ω → H i j y * g y = 0 := by
        intro y hy
        have hgy : g y = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hmem => hy (hWΩ (hgW hmem)))
        rw [hgy, mul_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroW,
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ]
    have hW_H' : ∫ y in W, H' i j y * g y ∂volume = ∫ y in Ω', H' i j y * g y ∂volume := by
      have hzeroW : ∀ y, y ∉ W → H' i j y * g y = 0 := by
        intro y hy
        have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hy (hgW hmem))
        rw [hgy, mul_zero]
      have hzeroΩ : ∀ y, y ∉ Ω' → H' i j y * g y = 0 := by
        intro y hy
        have hgy : g y = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hmem => hy (hWΩ' (hgW hmem)))
        rw [hgy, mul_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroW,
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ]
    have hi1W : IntegrableOn (fun y : RealConeModel κ ι => H i j y * g y) W volume :=
      hi1Ω'.mono_set hWΩ
    have hi2W : IntegrableOn (fun y : RealConeModel κ ι => H' i j y * g y) W volume :=
      hi2Ω'.mono_set hWΩ'
    -- compare the integral against `g`
    have hglob : ∫ y, g y • (fun z : RealConeModel κ ι => H i j z - H' i j z) y ∂volume = 0 := by
      have hzero_c : ∀ y, y ∉ W →
          g y • (fun z : RealConeModel κ ι => H i j z - H' i j z) y = 0 := by
        intro y hy
        have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hy (hgW hmem))
        simp [hgy]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W)
        (f := fun y : RealConeModel κ ι => g y • (fun z => H i j z - H' i j z) y)
        (by simpa [smul_eq_mul] using hzero_c)]
      have hpt : (fun y : RealConeModel κ ι =>
          g y • (fun z : RealConeModel κ ι => H i j z - H' i j z) y) =
          fun y => H i j y * g y - H' i j y * g y := by
        funext y; simp [smul_eq_mul]; ring
      rw [hpt]
      rw [integral_sub hi1W hi2W, hW_H, hW_H', hpair, hpair', hpairEq, sub_self]
    exact hglob
  have haeW : (fun y : RealConeModel κ ι => H i j y - H' i j y) =ᵐ[volume.restrict W] 0 := by
    change ∀ᵐ x ∂volume.restrict W,
      (fun y : RealConeModel κ ι => H i j y - H' i j y) x = 0
    rw [ae_restrict_iff' hW.measurableSet]
    filter_upwards [hzero] with x hx hxW
    exact hx hxW
  filter_upwards [haeW] with x hx
  exact sub_eq_zero.mp hx

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma frameConnAt_theta_r_theta (β : κ → ConeAngle) (a : κ) (y : RealConeModel κ ι) :
    frameConnAt β (.θ a) (.r a) (.θ a) y = (‖y.cone a‖)⁻¹ := by
  unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn
  simp [polarOf]

lemma frameConnAt_r_theta_theta (β : κ → ConeAngle) (a : κ) (y : RealConeModel κ ι) :
    frameConnAt β (.r a) (.θ a) (.θ a) y = 0 := by
  unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn
  simp [polarOf]

lemma frameConnAt_theta_theta_r (β : κ → ConeAngle) (a : κ) (y : RealConeModel κ ι) :
    frameConnAt β (.θ a) (.θ a) (.r a) y = -(‖y.cone a‖)⁻¹ := by
  unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn
  simp [polarOf]

lemma frameConnAt_r_theta_theta' (β : κ → ConeAngle) (a : κ) (y : RealConeModel κ ι) :
    frameConnAt β (.θ a) (.θ a) (.θ a) y = 0 := by
  unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn
  simp [polarOf]

lemma sum_frameConn_diff_theta_r (β : κ → ConeAngle) (a : κ) (V : RealConeModel κ ι → ℝ)
    (y : RealConeModel κ ι) :
    (∑ m : ConeVar κ ι,
        (frameConnAt β (.θ a) (.r a) m y - frameConnAt β (.r a) (.θ a) m y) *
          frameD β m V y) =
      (‖y.cone a‖)⁻¹ * frameD β (.θ a) V y := by
  rw [Finset.sum_eq_single (.θ a)]
  · rw [frameConnAt_theta_r_theta, frameConnAt_r_theta_theta]
    ring
  · intro m _ hm
    cases m with
    | r b =>
        unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn
        simp [polarOf]
    | θ b =>
        have hba : b ≠ a := fun h => hm (by rw [h])
        have hab : a ≠ b := Ne.symm hba
        unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn
        simp [hab]
    | s i =>
        unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn
        simp [polarOf]
  · simp

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma sum_frameConn_diff_r_theta (β : κ → ConeAngle) (a : κ) (V : RealConeModel κ ι → ℝ)
    (y : RealConeModel κ ι) :
    (∑ m : ConeVar κ ι,
        (frameConnAt β (.r a) (.θ a) m y - frameConnAt β (.θ a) (.r a) m y) *
          frameD β m V y) =
      -((‖y.cone a‖)⁻¹ * frameD β (.θ a) V y) := by
  have hneg : (∑ m : ConeVar κ ι,
        (frameConnAt β (.r a) (.θ a) m y - frameConnAt β (.θ a) (.r a) m y) *
          frameD β m V y) =
      - ∑ m : ConeVar κ ι,
        (frameConnAt β (.θ a) (.r a) m y - frameConnAt β (.r a) (.θ a) m y) *
          frameD β m V y := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hneg, sum_frameConn_diff_theta_r]

/-- **Frame commutator identity**: the commutator of two frame derivatives is the first-order
operator given by the difference of the connection coefficients. -/
lemma frameD_comm_frameConn (β : κ → ConeAngle) (i j : ConeVar κ ι)
    {V : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hV : ContDiffOn ℝ 2 V (regularModel κ ι)) (hy : y ∈ regularModel κ ι) :
    frameD β i (frameD β j V) y - frameD β j (frameD β i V) y =
      ∑ m : ConeVar κ ι,
        (frameConnAt β i j m y - frameConnAt β j i m y) * frameD β m V y := by
  have hVat : ContDiffAt ℝ 2 V y := hV.contDiffAt (isOpen_regularModel.mem_nhds hy)
  rw [frameD_nested_eq_dir_m5 β i j hV hy, frameD_nested_eq_dir_m5 β j i hV hy]
  have hfd : ∀ m : ConeVar κ ι, frameD β m V y = dir (frameField_m5 β m) V y := by
    intro m
    exact frameD_eq_dirField_m5 β m hy (hVat.differentiableAt (by norm_num))
  simp_rw [hfd]
  cases i with
  | r a =>
    cases j with
    | r b =>
        have hcom := dir_dir_comm (β := β) hy (g := V) hVat (ConeVar.r a) (ConeVar.r b)
        simp only [vfOfVar] at hcom
        have hcom' : dir (frameField_m5 β (.r a)) (dir (frameField_m5 β (.r b)) V) y =
            dir (frameField_m5 β (.r b)) (dir (frameField_m5 β (.r a)) V) y := by
          simpa [frameField_m5, vfOfVar] using hcom
        rw [hcom', sub_self]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        cases m with
        | r c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        | θ c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        | s k => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
    | θ b =>
        by_cases hab : a = b
        · subst hab
          have hcomm := dir_X_dir_Y_eq β a hVat hy
          have hsum := sum_frameConn_diff_r_theta β a V y
          have hcomm' : dir (frameField_m5 β (.r a)) (dir (frameField_m5 β (.θ a)) V) y =
              dir (frameField_m5 β (.θ a)) (dir (frameField_m5 β (.r a)) V) y -
                (‖y.cone a‖)⁻¹ * dir (frameField_m5 β (.θ a)) V y := by
            simpa [frameField_m5] using hcomm
          have hsum_dir : (∑ x : ConeVar κ ι,
              (frameConnAt β (.r a) (.θ a) x y - frameConnAt β (.θ a) (.r a) x y) *
                dir (frameField_m5 β x) V y) =
              -((‖y.cone a‖)⁻¹ * dir (frameField_m5 β (.θ a)) V y) := by
            simpa [hfd] using hsum
          rw [hcomm', hsum_dir]
          ring
        · have hne : b ≠ a := Ne.symm hab
          have hcone : (vfOfVar (ι := ι) β (.r a) y).cone b = 0 := by
            simpa [vfOfVar] using cone_vfX_of_ne (κ := κ) (ι := ι) (a := a) (b := b) hne y
          have hcomm := dir_Y_comm_coord (β := β) b (w := .r a) (g := V) hy hV hcone
          simp only [vfOfVar] at hcomm
          have hcomm' : dir (frameField_m5 β (.r a)) (dir (frameField_m5 β (.θ b)) V) y =
              dir (frameField_m5 β (.θ b)) (dir (frameField_m5 β (.r a)) V) y := by
            simpa [frameField_m5, vfOfVar] using hcomm.symm
          rw [hcomm', sub_self]
          symm
          refine Finset.sum_eq_zero fun m _ => ?_
          cases m with
          | r c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp [hab, hne]
          | θ c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp [hab, hne]
          | s k => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp [hab, hne]
    | s i =>
        have hcom := dir_dir_comm (β := β) hy (g := V) hVat (ConeVar.r a) (ConeVar.s i)
        simp only [vfOfVar] at hcom
        have hcom' : dir (frameField_m5 β (.r a)) (dir (frameField_m5 β (.s i)) V) y =
            dir (frameField_m5 β (.s i)) (dir (frameField_m5 β (.r a)) V) y := by
          simpa [frameField_m5, vfOfVar] using hcom
        rw [hcom', sub_self]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        cases m with
        | r c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        | θ c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        | s k => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
  | θ a =>
    cases j with
    | r b =>
        by_cases hab : a = b
        · subst hab
          have hcomm := dir_X_dir_Y_eq β a hVat hy
          have hsum := sum_frameConn_diff_theta_r β a V y
          have hcomm' : dir (frameField_m5 β (.r a)) (dir (frameField_m5 β (.θ a)) V) y =
              dir (frameField_m5 β (.θ a)) (dir (frameField_m5 β (.r a)) V) y -
                (‖y.cone a‖)⁻¹ * dir (frameField_m5 β (.θ a)) V y := by
            simpa [frameField_m5] using hcomm
          have hsum_dir : (∑ x : ConeVar κ ι,
              (frameConnAt β (.θ a) (.r a) x y - frameConnAt β (.r a) (.θ a) x y) *
                dir (frameField_m5 β x) V y) =
              (‖y.cone a‖)⁻¹ * dir (frameField_m5 β (.θ a)) V y := by
            simpa [hfd] using hsum
          rw [hsum_dir]
          linarith
        · have hab' : a ≠ b := hab
          have hcone : (vfOfVar (ι := ι) β (.r b) y).cone a = 0 := by
            simpa [vfOfVar] using cone_vfX_of_ne (κ := κ) (ι := ι) (a := b) (b := a) hab' y
          have hcomm := dir_Y_comm_coord (β := β) a (w := .r b) (g := V) hy hV hcone
          simp only [vfOfVar] at hcomm
          have hcomm' : dir (frameField_m5 β (.θ a)) (dir (frameField_m5 β (.r b)) V) y =
              dir (frameField_m5 β (.r b)) (dir (frameField_m5 β (.θ a)) V) y := by
            simpa [frameField_m5, vfOfVar] using hcomm
          rw [hcomm', sub_self]
          symm
          refine Finset.sum_eq_zero fun m _ => ?_
          cases m with
          | r c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp [hab, Ne.symm hab]
          | θ c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp [hab, Ne.symm hab]
          | s k => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp [hab, Ne.symm hab]
    | θ b =>
        by_cases hab : a = b
        · subst hab
          rw [sub_self]
          symm
          refine Finset.sum_eq_zero fun m _ => ?_
          ring
        · have hcomm := dir_Y_comm_Y (β := β) hab (g := V) hy hV
          have hcomm' : dir (frameField_m5 β (.θ a)) (dir (frameField_m5 β (.θ b)) V) y =
              dir (frameField_m5 β (.θ b)) (dir (frameField_m5 β (.θ a)) V) y := by
            simpa [frameField_m5, vfOfVar] using hcomm
          rw [hcomm', sub_self]
          symm
          refine Finset.sum_eq_zero fun m _ => ?_
          cases m with
          | r c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp [hab, Ne.symm hab]
          | θ c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp [hab, Ne.symm hab]
          | s k => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp [hab, Ne.symm hab]
    | s i =>
        have hcomm := dir_Y_comm_S β a i (g := V) hy hV
        have hcomm' : dir (frameField_m5 β (.θ a)) (dir (frameField_m5 β (.s i)) V) y =
            dir (frameField_m5 β (.s i)) (dir (frameField_m5 β (.θ a)) V) y := by
          simpa [frameField_m5, vfOfVar] using hcomm
        rw [hcomm', sub_self]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        cases m with
        | r c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        | θ c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        | s k => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
  | s i =>
    cases j with
    | r a =>
        have hcom := dir_dir_comm (β := β) hy (g := V) hVat (ConeVar.s i) (ConeVar.r a)
        simp only [vfOfVar] at hcom
        have hcom' : dir (frameField_m5 β (.s i)) (dir (frameField_m5 β (.r a)) V) y =
            dir (frameField_m5 β (.r a)) (dir (frameField_m5 β (.s i)) V) y := by
          simpa [frameField_m5, vfOfVar] using hcom
        rw [hcom', sub_self]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        cases m with
        | r c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        | θ c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        | s k => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
    | θ a =>
        have hcomm := dir_Y_comm_S β a i (g := V) hy hV
        have hcomm' : dir (frameField_m5 β (.s i)) (dir (frameField_m5 β (.θ a)) V) y =
            dir (frameField_m5 β (.θ a)) (dir (frameField_m5 β (.s i)) V) y := by
          simpa [frameField_m5, vfOfVar] using hcomm.symm
        rw [hcomm', sub_self]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        cases m with
        | r c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        | θ c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        | s k => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
    | s j =>
        have hcom := dir_dir_comm (β := β) hy (g := V) hVat (ConeVar.s i) (ConeVar.s j)
        simp only [vfOfVar] at hcom
        have hcom' : dir (frameField_m5 β (.s i)) (dir (frameField_m5 β (.s j)) V) y =
            dir (frameField_m5 β (.s j)) (dir (frameField_m5 β (.s i)) V) y := by
          simpa [frameField_m5, vfOfVar] using hcom
        rw [hcom', sub_self]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        cases m with
        | r c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        | θ c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        | s k => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma frameD_const (β : κ → ConeAngle) (k : ConeVar κ ι) (c : ℝ)
    (y : RealConeModel κ ι) : frameD β k (fun _ => c) y = 0 := by
  cases k <;> simp [frameD, pd]

/-- Derivative of the frame divergence `divFrame β (.r a) = ‖y.cone a‖⁻¹` along a frame
field. -/
lemma frameD_divFrame_r (β : κ → ConeAngle) (k : ConeVar κ ι) (a : κ)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    frameD β k (fun z : RealConeModel κ ι => divFrame β (.r a) z) y =
      if k = .r a then -((‖y.cone a‖) ^ 2)⁻¹ else 0 := by
  have hdiff : DifferentiableAt ℝ (fun z : RealConeModel κ ι => divFrame β (.r a) z) y := by
    change DifferentiableAt ℝ (fun z : RealConeModel κ ι => (‖z.cone a‖)⁻¹) y
    exact (differentiableAt_r a hy).inv (norm_ne_zero_iff.mpr (hy a))
  rw [frameD_eq_dirField_m5 β k hy hdiff]
  cases k with
  | r b =>
      by_cases h : b = a
      · subst h
        simp only [frameField_m5, if_true]
        change dir (vfX b) (fun z : RealConeModel κ ι => (‖z.cone b‖)⁻¹) y = -
          ((‖y.cone b‖) ^ 2)⁻¹
        exact dir_X_r_inv b hy
      · have hba : b ≠ a := h
        have hab : a ≠ b := Ne.symm hba
        have hcone : (vfX b y).cone a = 0 :=
          cone_vfX_of_ne (κ := κ) (ι := ι) (a := b) (b := a) hab y
        have hzero := dir_r_inv_eq_zero_of_cone_zero a hy (vfX b) hcone
        simp only [frameField_m5]
        have hneq : (ConeVar.r b : ConeVar κ ι) ≠ .r a := by
          intro heq; cases heq; exact hba rfl
        rw [if_neg hneq]
        change dir (vfX b) (fun z : RealConeModel κ ι => (‖z.cone a‖)⁻¹) y = 0
        exact hzero
  | θ b =>
      simp only [frameField_m5]
      have hcond : (ConeVar.θ b : ConeVar κ ι) ≠ .r a := by intro h; cases h
      rw [if_neg hcond]
      change dir (vfY β b) (fun z : RealConeModel κ ι => (‖z.cone a‖)⁻¹) y = 0
      by_cases h : b = a
      · subst h
        exact ConicalKahler.Sobolev.SwarmM6.dir_Y_r_inv β b hy
      · have hba : b ≠ a := h
        have hcone : (vfY β b y).cone a = 0 :=
          cone_vfY_of_ne β (a := b) (b := a) (Ne.symm hba) y
        exact dir_r_inv_eq_zero_of_cone_zero a hy (vfY β b) hcone
  | s i =>
      simp only [frameField_m5]
      have hcond : (ConeVar.s i : ConeVar κ ι) ≠ .r a := by intro h; cases h
      rw [if_neg hcond]
      change dir (fun _ : RealConeModel κ ι => vfS (κ := κ) (ι := ι) i)
        (fun z : RealConeModel κ ι => (‖z.cone a‖)⁻¹) y = 0
      exact dir_S_r_inv β a hy i

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma frameD_divFrame (β : κ → ConeAngle) (k i : ConeVar κ ι)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    frameD β k (fun z : RealConeModel κ ι => divFrame β i z) y =
      match i with
      | .r a => if k = .r a then -((‖y.cone a‖) ^ 2)⁻¹ else 0
      | _ => 0 := by
  cases i with
  | r a => exact frameD_divFrame_r β k a hy
  | θ a =>
      have hfun : (fun z : RealConeModel κ ι => divFrame β (.θ a) z) = 0 := by
        funext z; rfl
      rw [hfun]
      exact frameD_zero_apply β k y
  | s i =>
      have hfun : (fun z : RealConeModel κ ι => divFrame β (.s i) z) = 0 := by
        funext z; rfl
      rw [hfun]
      exact frameD_zero_apply β k y

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma frameD_divFrame_symm (β : κ → ConeAngle) (i j : ConeVar κ ι)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    frameD β j (fun z : RealConeModel κ ι => divFrame β i z) y =
      frameD β i (fun z : RealConeModel κ ι => divFrame β j z) y := by
  rw [frameD_divFrame β j i hy, frameD_divFrame β i j hy]
  cases i with
  | r a =>
      cases j with
      | r b =>
          by_cases h : b = a
          · subst h; simp
          · have hba : b ≠ a := h
            have hab : a ≠ b := Ne.symm hba
            simp [hba, hab]
      | θ b => simp
      | s k => simp
  | θ a =>
      cases j with
      | r b => simp
      | θ b => simp
      | s k => simp
  | s i =>
      cases j with
      | r b => simp
      | θ b => simp
      | s k => simp

lemma frameConnAt_sub_eq_zero_of_not_special (β : κ → ConeAngle) {i j : ConeVar κ ι}
    (h1 : ∀ a, ¬(i = .θ a ∧ j = .r a))
    (h2 : ∀ a, ¬(i = .r a ∧ j = .θ a))
    (m : ConeVar κ ι) (y : RealConeModel κ ι) :
    frameConnAt β i j m y = frameConnAt β j i m y := by
  cases i with
  | r a =>
      cases j with
      | r b =>
          cases m <;> unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn <;> simp
      | θ b =>
          have hba : b ≠ a := by
            intro h
            apply h2 a
            exact ⟨rfl, by rw [h]⟩
          have hab : a ≠ b := Ne.symm hba
          cases m <;> unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn <;> simp [hab, hba]
      | s c =>
          cases m <;> unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn <;> simp
  | θ a =>
      cases j with
      | r b =>
          have hba : b ≠ a := by
            intro h
            apply h1 a
            exact ⟨rfl, by rw [h]⟩
          have hab : a ≠ b := Ne.symm hba
          cases m <;> unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn <;> simp [hab, hba]
      | θ b =>
          by_cases hab : a = b
          · subst hab
            cases m <;> unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn <;> simp
          · cases m <;> unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn <;>
              simp [hab, Ne.symm hab]
      | s c =>
          cases m <;> unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn <;> simp
  | s i =>
      cases j with
      | r b =>
          cases m <;> unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn <;> simp
      | θ b =>
          cases m <;> unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn <;> simp
      | s k =>
          cases m <;> unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn <;> simp

lemma frameConnAt_sub_fun_eq_zero_of_not_special (β : κ → ConeAngle) {i j : ConeVar κ ι}
    (h1 : ∀ a, ¬(i = .θ a ∧ j = .r a))
    (h2 : ∀ a, ¬(i = .r a ∧ j = .θ a))
    (m : ConeVar κ ι) :
    (fun y : RealConeModel κ ι => frameConnAt β i j m y - frameConnAt β j i m y) = 0 := by
  funext y
  simp [frameConnAt_sub_eq_zero_of_not_special β h1 h2 m y]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma frameD_neg (β : κ → ConeAngle) (k : ConeVar κ ι)
    {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hU : DifferentiableAt ℝ U y) :
    frameD β k (fun z : RealConeModel κ ι => -U z) y = - frameD β k U y := by
  have hfun : (fun z : RealConeModel κ ι => -U z) = -U := rfl
  rw [hfun, frameD_eq_dirField_m5 β k hy (by simpa using hU.neg),
    frameD_eq_dirField_m5 β k hy hU]
  exact SwarmM2.dir_neg hU

/-- **Zero-order compatibility identity** for the frame connection coefficients:
`E_j d_i - E_i d_j + ∑_m (E_m g_m + d_m g_m) = 0`, where `g_m = c_{ij}^m - c_{ji}^m`. -/
lemma frameD_zero_order_identity (β : κ → ConeAngle) (i j : ConeVar κ ι)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    frameD β j (fun z : RealConeModel κ ι => divFrame β i z) y -
      frameD β i (fun z : RealConeModel κ ι => divFrame β j z) y +
      ∑ m : ConeVar κ ι,
        (frameD β m (fun z : RealConeModel κ ι =>
            frameConnAt β i j m z - frameConnAt β j i m z) y +
          divFrame β m y * (frameConnAt β i j m y - frameConnAt β j i m y)) = 0 := by
  rw [frameD_divFrame_symm β i j hy, sub_self, zero_add]
  have hinvdiff : ∀ a : κ,
      DifferentiableAt ℝ (fun z : RealConeModel κ ι => (‖z.cone a‖)⁻¹) y := fun a =>
    (differentiableAt_r a hy).inv (norm_ne_zero_iff.mpr (hy a))
  by_cases h1 : ∃ a, i = .θ a ∧ j = .r a
  · rcases h1 with ⟨a, rfl, rfl⟩
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m = .θ a
    · subst hm
      have hfun : (fun z : RealConeModel κ ι =>
          frameConnAt β (.θ a) (.r a) (.θ a) z -
            frameConnAt β (.r a) (.θ a) (.θ a) z) =
          fun z => (‖z.cone a‖)⁻¹ := by
        funext z
        rw [frameConnAt_theta_r_theta, frameConnAt_r_theta_theta, sub_zero]
      rw [hfun]
      have hfr : frameD β (.θ a) (fun z : RealConeModel κ ι => (‖z.cone a‖)⁻¹) y = 0 := by
        rw [frameD_eq_dirField_m5 β (.θ a) hy (hinvdiff a)]
        change dir (vfY β a) (fun z : RealConeModel κ ι => (‖z.cone a‖)⁻¹) y = 0
        exact ConicalKahler.Sobolev.SwarmM6.dir_Y_r_inv β a hy
      rw [hfr]
      have hdiv : divFrame β (.θ a) y = 0 := rfl
      rw [hdiv, zero_mul, add_zero]
    · have hzero : (fun z : RealConeModel κ ι =>
          frameConnAt β (.θ a) (.r a) m z - frameConnAt β (.r a) (.θ a) m z) = 0 := by
        funext z
        have hm' : m ≠ .θ a := hm
        cases m with
        | r c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        | θ c =>
            have hca : c ≠ a := fun h => hm' (by rw [h])
            unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn
            simp [hca, Ne.symm hca]
        | s k => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
      rw [hzero]
      have hval : frameConnAt β (.θ a) (.r a) m y -
          frameConnAt β (.r a) (.θ a) m y = 0 := congrFun hzero y
      simp [hval]
  · by_cases h2 : ∃ a, i = .r a ∧ j = .θ a
    · rcases h2 with ⟨a, rfl, rfl⟩
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : m = .θ a
      · subst hm
        have hfun : (fun z : RealConeModel κ ι =>
            frameConnAt β (.r a) (.θ a) (.θ a) z -
              frameConnAt β (.θ a) (.r a) (.θ a) z) =
            fun z => -((‖z.cone a‖)⁻¹) := by
          funext z
          rw [frameConnAt_r_theta_theta, frameConnAt_theta_r_theta]
          ring
        rw [hfun]
        have hfr : frameD β (.θ a)
            (fun z : RealConeModel κ ι => -((‖z.cone a‖)⁻¹)) y = 0 := by
          rw [frameD_neg β (.θ a) hy (hinvdiff a)]
          have hfr0 : frameD β (.θ a) (fun z : RealConeModel κ ι => (‖z.cone a‖)⁻¹) y = 0 := by
            rw [frameD_eq_dirField_m5 β (.θ a) hy (hinvdiff a)]
            change dir (vfY β a) (fun z : RealConeModel κ ι => (‖z.cone a‖)⁻¹) y = 0
            exact ConicalKahler.Sobolev.SwarmM6.dir_Y_r_inv β a hy
          rw [hfr0, neg_zero]
        rw [hfr]
        have hdiv : divFrame β (.θ a) y = 0 := rfl
        rw [hdiv, zero_mul, add_zero]
      · have hzero : (fun z : RealConeModel κ ι =>
            frameConnAt β (.r a) (.θ a) m z -
              frameConnAt β (.θ a) (.r a) m z) = 0 := by
          funext z
          have hm' : m ≠ .θ a := hm
          cases m with
          | r c => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
          | θ c =>
              have hca : c ≠ a := fun h => hm' (by rw [h])
              unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn
              simp [hca, Ne.symm hca]
          | s k => unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn; simp
        rw [hzero]
        have hval : frameConnAt β (.r a) (.θ a) m y -
            frameConnAt β (.θ a) (.r a) m y = 0 := congrFun hzero y
        simp [hval]
    · have hnot1 : ∀ a, ¬(i = .θ a ∧ j = .r a) := fun a h => h1 ⟨a, h⟩
      have hnot2 : ∀ a, ¬(i = .r a ∧ j = .θ a) := fun a h => h2 ⟨a, h⟩
      refine Finset.sum_eq_zero fun m _ => ?_
      have hfun := frameConnAt_sub_fun_eq_zero_of_not_special β hnot1 hnot2 m
      have hval := congrFun hfun y
      rw [hfun]
      simp [hval]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma adjFrame_sub_fun (β : κ → ConeAngle) (k : ConeVar κ ι)
    {f g : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    adjFrame β k (fun z => f z - g z) y = adjFrame β k f y - adjFrame β k g y := by
  have hfd : frameD β k (fun z : RealConeModel κ ι => f z - g z) y =
      frameD β k f y - frameD β k g y := frameD_sub β k hy hf hg
  change frameD β k (fun z => f z - g z) y + divFrame β k y * (f y - g y) =
    (frameD β k f y + divFrame β k y * f y) -
      (frameD β k g y + divFrame β k y * g y)
  rw [hfd]
  ring

/-- Product rule expansion of `adjFrame` for a product `c * φ`. -/
lemma adjFrame_mul_expand (β : κ → ConeAngle) (k : ConeVar κ ι)
    {c φ : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hc : DifferentiableAt ℝ c y) (hφ : DifferentiableAt ℝ φ y) :
    adjFrame β k (fun z => c z * φ z) y =
      c y * frameD β k φ y + φ y * frameD β k c y +
        divFrame β k y * (c y * φ y) := by
  change frameD β k (fun z => c z * φ z) y + divFrame β k y * (c y * φ y) = _
  rw [m4_frameD_mul β hy hc hφ k]

/-- Expansion of `adjFrame k (adjFrame l φ)` on the regular part. -/
lemma adjFrame_adjFrame_expand (β : κ → ConeAngle) (k l : ConeVar κ ι)
    {φ : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hφ : ContDiffOn ℝ 2 φ (regularModel κ ι)) :
    adjFrame β k (adjFrame β l φ) y =
      frameD β k (frameD β l φ) y +
      φ y * frameD β k (fun z => divFrame β l z) y +
      divFrame β l y * frameD β k φ y +
      divFrame β k y * frameD β l φ y +
      divFrame β k y * divFrame β l y * φ y := by
  have hφd : DifferentiableAt ℝ φ y :=
    (hφ.contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
  have hdl : DifferentiableAt ℝ (divFrame β l) y :=
    ((M2VertexLimit.contDiffOn_divFrame (κ := κ) (ι := ι) β l).contDiffAt
      (isOpen_regularModel.mem_nhds hy)).differentiableAt (by simp)
  have hEl : DifferentiableAt ℝ (frameD β l φ) y :=
    differentiableAt_frameD_m5 β l hφ hy
  have hdlφ : DifferentiableAt ℝ (fun z : RealConeModel κ ι => divFrame β l z * φ z) y :=
    hdl.mul hφd
  change frameD β k (fun z : RealConeModel κ ι =>
      frameD β l φ z + divFrame β l z * φ z) y +
      divFrame β k y * (frameD β l φ y + divFrame β l y * φ y) = _
  rw [frameD_add β k hy hEl hdlφ, m4_frameD_mul β hy hdl hφd k]
  ring

/-- The formal-adjoint operator identity:
`A_j A_i + ∑_m A_m(c_{ij}^m ·) = A_i A_j + ∑_m A_m(c_{ji}^m ·)`. -/
lemma adjFrame_second_symm (β : κ → ConeAngle) (i j : ConeVar κ ι)
    {φ : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hφ : ContDiffOn ℝ 2 φ (regularModel κ ι)) :
    adjFrame β j (adjFrame β i φ) y +
        ∑ m : ConeVar κ ι,
          adjFrame β m (fun z => frameConnAt β i j m z * φ z) y =
      adjFrame β i (adjFrame β j φ) y +
        ∑ m : ConeVar κ ι,
          adjFrame β m (fun z => frameConnAt β j i m z * φ z) y := by
  have hφd : DifferentiableAt ℝ φ y :=
    (hφ.contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
  have hconn_diff : ∀ m : ConeVar κ ι, DifferentiableAt ℝ (frameConnAt β i j m) y := by
    intro m
    exact ((contDiffOn_frameConnAt β i j m).contDiffAt
      (isOpen_regularModel.mem_nhds hy)).differentiableAt (by simp)
  have hconn_diff' : ∀ m : ConeVar κ ι, DifferentiableAt ℝ (frameConnAt β j i m) y := by
    intro m
    exact ((contDiffOn_frameConnAt β j i m).contDiffAt
      (isOpen_regularModel.mem_nhds hy)).differentiableAt (by simp)
  have hsumExpand : ∀ (a b : ConeVar κ ι),
      (∑ m : ConeVar κ ι,
          adjFrame β m (fun z => frameConnAt β a b m z * φ z) y) =
        ∑ m : ConeVar κ ι,
          (frameConnAt β a b m y * frameD β m φ y +
            φ y * frameD β m (fun z => frameConnAt β a b m z) y +
            divFrame β m y * (frameConnAt β a b m y * φ y)) := by
    intro a b
    refine Finset.sum_congr rfl fun m _ => ?_
    have hc : DifferentiableAt ℝ (frameConnAt β a b m) y := by
      exact ((contDiffOn_frameConnAt β a b m).contDiffAt
        (isOpen_regularModel.mem_nhds hy)).differentiableAt (by simp)
    exact adjFrame_mul_expand β m hy hc hφd
  rw [adjFrame_adjFrame_expand β j i hy hφ, adjFrame_adjFrame_expand β i j hy hφ,
    hsumExpand i j, hsumExpand j i]
  have hcomm_eq : frameD β i (frameD β j φ) y =
      frameD β j (frameD β i φ) y +
        ∑ m : ConeVar κ ι,
          (frameConnAt β i j m y - frameConnAt β j i m y) * frameD β m φ y := by
    have h := frameD_comm_frameConn β i j hφ hy
    linarith
  have hzero_eq : (∑ m : ConeVar κ ι,
        (frameD β m (fun z : RealConeModel κ ι =>
            frameConnAt β i j m z - frameConnAt β j i m z) y +
          divFrame β m y * (frameConnAt β i j m y - frameConnAt β j i m y))) =
      - (frameD β j (fun z : RealConeModel κ ι => divFrame β i z) y -
          frameD β i (fun z : RealConeModel κ ι => divFrame β j z) y) := by
    have h := frameD_zero_order_identity β i j hy
    linarith
  have hsumdiff :
      (∑ m : ConeVar κ ι,
        (frameConnAt β i j m y * frameD β m φ y +
          φ y * frameD β m (fun z => frameConnAt β i j m z) y +
          divFrame β m y * (frameConnAt β i j m y * φ y))) -
      (∑ m : ConeVar κ ι,
        (frameConnAt β j i m y * frameD β m φ y +
          φ y * frameD β m (fun z => frameConnAt β j i m z) y +
          divFrame β m y * (frameConnAt β j i m y * φ y))) =
      (∑ m : ConeVar κ ι,
        (frameConnAt β i j m y - frameConnAt β j i m y) * frameD β m φ y) +
      φ y * (∑ m : ConeVar κ ι,
        (frameD β m (fun z => frameConnAt β i j m z - frameConnAt β j i m z) y +
          divFrame β m y * (frameConnAt β i j m y - frameConnAt β j i m y))) := by
    rw [← Finset.sum_sub_distrib]
    have hstep : (∑ m : ConeVar κ ι,
        ((frameConnAt β i j m y * frameD β m φ y +
            φ y * frameD β m (fun z => frameConnAt β i j m z) y +
            divFrame β m y * (frameConnAt β i j m y * φ y)) -
          (frameConnAt β j i m y * frameD β m φ y +
            φ y * frameD β m (fun z => frameConnAt β j i m z) y +
            divFrame β m y * (frameConnAt β j i m y * φ y)))) =
        ∑ m : ConeVar κ ι,
          ((frameConnAt β i j m y - frameConnAt β j i m y) * frameD β m φ y +
            φ y * (frameD β m (fun z => frameConnAt β i j m z) y -
              frameD β m (fun z => frameConnAt β j i m z) y) +
            divFrame β m y * ((frameConnAt β i j m y - frameConnAt β j i m y) * φ y)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hstep]
    have hstep2 : (∑ m : ConeVar κ ι,
          ((frameConnAt β i j m y - frameConnAt β j i m y) * frameD β m φ y +
            φ y * (frameD β m (fun z => frameConnAt β i j m z) y -
              frameD β m (fun z => frameConnAt β j i m z) y) +
            divFrame β m y * ((frameConnAt β i j m y - frameConnAt β j i m y) * φ y))) =
        (∑ m : ConeVar κ ι,
          (frameConnAt β i j m y - frameConnAt β j i m y) * frameD β m φ y) +
        φ y * (∑ m : ConeVar κ ι,
          (frameD β m (fun z => frameConnAt β i j m z - frameConnAt β j i m z) y +
            divFrame β m y * (frameConnAt β i j m y - frameConnAt β j i m y))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hderiv := frameD_sub β m hy (hconn_diff m) (hconn_diff' m)
      rw [hderiv]
      ring
    exact hstep2
  have hS : (∑ m : ConeVar κ ι,
        (frameConnAt β i j m y * frameD β m φ y +
          φ y * frameD β m (fun z => frameConnAt β i j m z) y +
          divFrame β m y * (frameConnAt β i j m y * φ y))) =
      (∑ m : ConeVar κ ι,
        (frameConnAt β j i m y * frameD β m φ y +
          φ y * frameD β m (fun z => frameConnAt β j i m z) y +
          divFrame β m y * (frameConnAt β j i m y * φ y))) +
      (∑ m : ConeVar κ ι,
        (frameConnAt β i j m y - frameConnAt β j i m y) * frameD β m φ y) +
      φ y * (∑ m : ConeVar κ ι,
        (frameD β m (fun z => frameConnAt β i j m z - frameConnAt β j i m z) y +
          divFrame β m y * (frameConnAt β i j m y - frameConnAt β j i m y))) := by
    linarith [hsumdiff]
  rw [hS, hcomm_eq, hzero_eq]
  ring

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- A function continuous on the regular part is almost everywhere strongly measurable on any
restricted domain (the singular set is null). -/
lemma aestronglyMeasurable_restrict_of_continuousOn_regular (β : κ → ConeAngle)
    {f : RealConeModel κ ι → ℝ} (hf : ContinuousOn f (regularModel κ ι))
    (Ω : Set (RealConeModel κ ι)) :
    AEStronglyMeasurable f (volume.restrict Ω) := by
  have hreg : AEStronglyMeasurable f (volume.restrict (regularModel κ ι)) :=
    hf.aestronglyMeasurable isOpen_regularModel.measurableSet
  have hsub : AEStronglyMeasurable f (volume.restrict (Ω ∩ regularModel κ ι)) :=
    hreg.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hcongr : volume.restrict Ω = volume.restrict (Ω ∩ regularModel κ ι) := by
    refine Measure.restrict_congr_set ?_
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    exact ⟨fun hΩ => ⟨hΩ, hy⟩, fun h => h.1⟩
  rwa [hcongr]

/-- A `C¹` function on the regular part, compactly supported in the regular part, is in
`L²` on every restricted domain. -/
lemma memLp_two_of_contDiffOn_one_regular (β : κ → ConeAngle)
    {f : RealConeModel κ ι → ℝ} (hf : ContDiffOn ℝ 1 f (regularModel κ ι))
    (hcomp : HasCompactSupport f) (hsub : tsupport f ⊆ regularModel κ ι)
    (Ω : Set (RealConeModel κ ι)) :
    MemLp f 2 (volume.restrict Ω) := by
  have haesm : AEStronglyMeasurable f (volume.restrict Ω) :=
    aestronglyMeasurable_restrict_of_continuousOn_regular β hf.continuousOn Ω
  rw [memLp_two_iff_integrable_sq haesm]
  have hcont : ContinuousOn (fun y : RealConeModel κ ι => f y ^ 2) (regularModel κ ι) :=
    hf.continuousOn.pow 2
  have hsubsq : tsupport (fun y : RealConeModel κ ι => f y ^ 2) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro y hy
    have hy' : f y ^ 2 ≠ 0 := hy
    by_contra hyf
    have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hyf
    rw [hfy] at hy'
    norm_num at hy'
  have hcompsq : HasCompactSupport (fun y : RealConeModel κ ι => f y ^ 2) :=
    IsCompact.of_isClosed_subset hcomp.isCompact (isClosed_tsupport _) hsubsq
  have hglob : Integrable (fun y : RealConeModel κ ι => f y ^ 2) :=
    integrable_of_continuousOn_hasCompactSupport hcont hcompsq (hsubsq.trans hsub)
  exact hglob.mono_measure (Measure.restrict_le_self)

/-- `adjFrame k φ` is smooth on the regular part when `φ` is smooth on the regular part. -/
lemma contDiffOn_adjFrame (β : κ → ConeAngle) (k : ConeVar κ ι)
    {φ : RealConeModel κ ι → ℝ} (hφ : ContDiffOn ℝ ∞ φ (regularModel κ ι)) :
    ContDiffOn ℝ ∞ (adjFrame β k φ) (regularModel κ ι) := by
  rw [contDiffOn_infty]
  intro n
  have hφn1 : ContDiffOn ℝ (n + 1) φ (regularModel κ ι) := (contDiffOn_infty.mp hφ) (n + 1)
  have hφn : ContDiffOn ℝ n φ (regularModel κ ι) := (contDiffOn_infty.mp hφ) n
  have hfr : ContDiffOn ℝ n (frameD β k φ) (regularModel κ ι) :=
    contDiffOn_frameD_m5 β k hφn1
  have hdiv : ContDiffOn ℝ n (divFrame β k) (regularModel κ ι) :=
    (M2VertexLimit.contDiffOn_divFrame (κ := κ) (ι := ι) β k).of_le (by simp)
  change ContDiffOn ℝ n (fun y : RealConeModel κ ι =>
    frameD β k φ y + divFrame β k y * φ y) (regularModel κ ι)
  exact hfr.add (hdiv.mul hφn)

/-- For a weak first-order frame gradient, the Hessian pairing equals the `u`-integral against
the formal-adjoint expression. -/
lemma WeakHessianPairing_eq_integral_adjFrame (β : κ → ConeAngle)
    {Ω : Set (RealConeModel κ ι)} {u : RealConeModel κ ι → ℝ}
    {du : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω))
    (hdu : ∀ k : ConeVar κ ι, MemLp (du k) 2 (volume.restrict Ω))
    (hgrad : IsWeakFrameGradOn β Ω u du) (hΩ : IsOpen Ω)
    (i j : ConeVar κ ι) {φ : RealConeModel κ ι → ℝ}
    (hφ : IsTestFn (Ω ∩ regularModel κ ι) φ) :
    WeakHessianPairing β Ω du i j φ =
      ∫ y in Ω, u y * (adjFrame β j (adjFrame β i φ) y +
        ∑ m : ConeVar κ ι,
          adjFrame β m (fun z => frameConnAt β i j m z * φ z) y) ∂volume := by
  set W : Set (RealConeModel κ ι) := Ω ∩ regularModel κ ι with hWdef
  have hW : IsOpen W := hΩ.inter isOpen_regularModel
  have hφreg : tsupport φ ⊆ regularModel κ ι :=
    hφ.tsupport_subset.trans inter_subset_right
  have hφ2 : ContDiffOn ℝ 2 φ (regularModel κ ι) :=
    (hφ.contDiff.of_le (by simp)).contDiffOn
  -- test function `adjFrame i φ`
  have hφAdj : IsTestFn W (adjFrame β i φ) := by
    refine ⟨contDiff_adjFrame_of_isTestFn β i hφ.contDiff hφreg, ?_, ?_⟩
    · exact IsCompact.of_isClosed_subset hφ.hasCompactSupport.isCompact
        (isClosed_tsupport _) (M2VertexLimit.tsupport_adjFrame_subset β i φ)
    · exact (M2VertexLimit.tsupport_adjFrame_subset β i φ).trans hφ.tsupport_subset
  -- test functions `c_{ij}^m φ`
  have hψ : ∀ m : ConeVar κ ι,
      IsTestFn W (fun z : RealConeModel κ ι => frameConnAt β i j m z * φ z) := by
    intro m
    have hconnW : ContDiffOn ℝ ∞ (fun z : RealConeModel κ ι => frameConnAt β i j m z) W :=
      (contDiffOn_frameConnAt β i j m).mono inter_subset_right
    have hprod := hφ.mul_contDiffOn_real hW hconnW
    convert hprod using 1
    funext z
    ring
  -- first term
  have hfirst : ∫ y in Ω, du j y * adjFrame β i φ y ∂volume =
      - ∫ y in Ω, u y * adjFrame β j (adjFrame β i φ) y ∂volume := by
    have h := hgrad j (adjFrame β i φ) hφAdj
    linarith
  -- integrability of `du_m * (c φ)`
  have hint_du : ∀ m : ConeVar κ ι, Integrable (fun y : RealConeModel κ ι =>
      du m y * (frameConnAt β i j m y * φ y)) (volume.restrict Ω) := by
    intro m
    have hψm : MemLp (fun z : RealConeModel κ ι => frameConnAt β i j m z * φ z) 2
        (volume.restrict Ω) := (hψ m).memLp 2 Ω
    exact integrable_mul_of_memLp_two (hdu m) hψm
  -- integrability of `u * adjFrame_m (c φ)`
  have hint_uadj : ∀ m : ConeVar κ ι, Integrable (fun y : RealConeModel κ ι =>
      u y * adjFrame β m (fun z => frameConnAt β i j m z * φ z) y)
      (volume.restrict Ω) := by
    intro m
    have hψm := hψ m
    have hregψ : tsupport (fun z : RealConeModel κ ι => frameConnAt β i j m z * φ z) ⊆
        regularModel κ ι := hψm.tsupport_subset.trans inter_subset_right
    have hcd : ContDiff ℝ ∞ (adjFrame β m
        (fun z : RealConeModel κ ι => frameConnAt β i j m z * φ z)) :=
      contDiff_adjFrame_of_isTestFn β m hψm.contDiff hregψ
    have hcomp : HasCompactSupport (adjFrame β m
        (fun z : RealConeModel κ ι => frameConnAt β i j m z * φ z)) :=
      IsCompact.of_isClosed_subset hψm.hasCompactSupport.isCompact (isClosed_tsupport _)
        (M2VertexLimit.tsupport_adjFrame_subset β m _)
    have hmem : MemLp (adjFrame β m (fun z : RealConeModel κ ι =>
        frameConnAt β i j m z * φ z)) 2 (volume.restrict Ω) :=
      (hcd.continuous.memLp_of_hasCompactSupport hcomp).restrict Ω
    exact integrable_mul_of_memLp_two hu hmem
  -- integrability of `u * adjFrame j (adjFrame i φ)`
  have hint_uadj2 : Integrable (fun y : RealConeModel κ ι =>
      u y * adjFrame β j (adjFrame β i φ) y) (volume.restrict Ω) := by
    have hφinf : ContDiffOn ℝ ∞ φ (regularModel κ ι) := hφ.contDiff.contDiffOn
    have hadj1 : ContDiffOn ℝ ∞ (adjFrame β i φ) (regularModel κ ι) :=
      contDiffOn_adjFrame β i hφinf
    have hadj := M2VertexLimit.adjFrame_test β i hφ2 hφ.hasCompactSupport hφreg
    have hφadj2 : ContDiffOn ℝ 2 (adjFrame β i φ) (regularModel κ ι) :=
      (contDiffOn_adjFrame β i hφinf).of_le (by simp)
    have hadj2 := M2VertexLimit.adjFrame_test β j hφadj2 hadj.2.1 hadj.2.2
    have hmem : MemLp (adjFrame β j (adjFrame β i φ)) 2 (volume.restrict Ω) :=
      memLp_two_of_contDiffOn_one_regular β hadj2.1 hadj2.2.1 hadj2.2.2 Ω
    exact integrable_mul_of_memLp_two hu hmem
  -- rewrite the second pairing term as a sum of weak-gradient pairings
  have hsecond : ∫ y in Ω, φ y * (∑ m : ConeVar κ ι,
        frameConnAt β i j m y * du m y) ∂volume =
      ∑ m : ConeVar κ ι, ∫ y in Ω, du m y *
        (frameConnAt β i j m y * φ y) ∂volume := by
    have hpt : (fun y : RealConeModel κ ι => φ y * (∑ m : ConeVar κ ι,
        frameConnAt β i j m y * du m y)) =
        fun y => ∑ m : ConeVar κ ι, du m y * (frameConnAt β i j m y * φ y) := by
      funext y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hpt, integral_finsetSum Finset.univ (fun m _ => hint_du m)]
  -- weak-gradient identity summed over m
  have hsum_weak : (∑ m : ConeVar κ ι, ∫ y in Ω, du m y *
        (frameConnAt β i j m y * φ y) ∂volume) =
      - ∑ m : ConeVar κ ι, ∫ y in Ω, u y *
        adjFrame β m (fun z => frameConnAt β i j m z * φ z) y ∂volume := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h := hgrad m (fun z => frameConnAt β i j m z * φ z) (hψ m)
    linarith
  have hsecond_int : ∫ y in Ω, u y * (∑ m : ConeVar κ ι,
        adjFrame β m (fun z => frameConnAt β i j m z * φ z) y) ∂volume =
      ∑ m : ConeVar κ ι, ∫ y in Ω, u y *
        adjFrame β m (fun z => frameConnAt β i j m z * φ z) y ∂volume := by
    rw [← integral_finsetSum Finset.univ (fun m _ => hint_uadj m)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change u y * (∑ m : ConeVar κ ι,
      adjFrame β m (fun z => frameConnAt β i j m z * φ z) y) = _
    rw [Finset.mul_sum]
  have hint_usum : Integrable (fun y : RealConeModel κ ι =>
      u y * (∑ m : ConeVar κ ι,
        adjFrame β m (fun z => frameConnAt β i j m z * φ z) y)) (volume.restrict Ω) := by
    have hpt : (fun y : RealConeModel κ ι => u y * (∑ m : ConeVar κ ι,
        adjFrame β m (fun z => frameConnAt β i j m z * φ z) y)) =
        fun y => ∑ m : ConeVar κ ι, u y *
          adjFrame β m (fun z => frameConnAt β i j m z * φ z) y := by
      funext y; rw [Finset.mul_sum]
    rw [hpt]
    exact integrable_finsetSum Finset.univ (fun m _ => hint_uadj m)
  -- combine the two `u`-integrals
  have hadd : ∫ y in Ω, u y * (adjFrame β j (adjFrame β i φ) y +
        ∑ m : ConeVar κ ι,
          adjFrame β m (fun z => frameConnAt β i j m z * φ z) y) ∂volume =
      ∫ y in Ω, u y * adjFrame β j (adjFrame β i φ) y ∂volume +
        ∫ y in Ω, u y * (∑ m : ConeVar κ ι,
          adjFrame β m (fun z => frameConnAt β i j m z * φ z) y) ∂volume := by
    rw [← integral_add hint_uadj2 hint_usum]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    ring
  unfold WeakHessianPairing
  rw [hfirst, hsecond, hsum_weak, hadd, hsecond_int]
  ring

/-- **Symmetry of the weak Hessian pairing** for a weak frame gradient. -/
theorem WeakHessianPairing_symm (β : κ → ConeAngle)
    {Ω : Set (RealConeModel κ ι)} {u : RealConeModel κ ι → ℝ}
    {du : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω))
    (hdu : ∀ k : ConeVar κ ι, MemLp (du k) 2 (volume.restrict Ω))
    (hgrad : IsWeakFrameGradOn β Ω u du) (hΩ : IsOpen Ω)
    (i j : ConeVar κ ι) {φ : RealConeModel κ ι → ℝ}
    (hφ : IsTestFn (Ω ∩ regularModel κ ι) φ) :
    WeakHessianPairing β Ω du i j φ = WeakHessianPairing β Ω du j i φ := by
  rw [WeakHessianPairing_eq_integral_adjFrame β hu hdu hgrad hΩ i j hφ,
    WeakHessianPairing_eq_integral_adjFrame β hu hdu hgrad hΩ j i hφ]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hy
  have hφ2 : ContDiffOn ℝ 2 φ (regularModel κ ι) :=
    (hφ.contDiff.of_le (by simp)).contDiffOn
  rw [adjFrame_second_symm β i j hy hφ2]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **Symmetry of the intrinsic weak Hessian.** On an open domain `Ω`, the frame components
of a weak Hessian satisfy `H_{ij} = H_{ji}` almost everywhere on `Ω`. -/
theorem IsWeakHessianOn.symm (β : κ → ConeAngle) {Ω : Set (RealConeModel κ ι)}
    (hΩ : IsOpen Ω) {u : RealConeModel κ ι → ℝ}
    {du : ConeVar κ ι → RealConeModel κ ι → ℝ}
    {H : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hH : IsWeakHessianOn β Ω u du H) :
    ∀ i j : ConeVar κ ι, H i j =ᵐ[volume.restrict Ω] H j i := by
  have hH' : WeakHessianIdentity β Ω du (fun k l y => H l k y) := by
    intro k l φ hφ
    rw [hH.pairing l k φ hφ]
    exact (WeakHessianPairing_symm β hH.u_memLp hH.du_memLp hH.weakGrad hΩ k l hφ).symm
  have hae := ae_eq_of_weakHessianIdentity β hΩ hH.pairing hH'
    hH.hess_memLp (fun k l => hH.hess_memLp l k)
  intro i j
  exact hae i j

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Trace coefficient identity: `div(E_m) + ∑_k c_{kk}^m = 0` for the orthonormal cone
frame. -/
lemma divFrame_add_sum_frameConn_diag (β : κ → ConeAngle) (m : ConeVar κ ι)
    (y : RealConeModel κ ι) :
    divFrame β m y + ∑ k : ConeVar κ ι, frameConnAt β k k m y = 0 := by
  cases m with
  | r a =>
      rw [Finset.sum_eq_single (.θ a)]
      · unfold divFrame frameConnAt ConicalKahler.IntrinsicHessian.frameConn
        simp [polarOf]
      · intro k _ hk
        cases k with
        | r b =>
            unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn
            simp
        | θ b =>
            have hba : b ≠ a := fun h => hk (by rw [h])
            unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn
            simp [hba]
        | s i =>
            unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn
            simp
      · intro h; simp at h
  | θ a =>
      have hdiv : divFrame β (.θ a) y = 0 := rfl
      rw [hdiv, zero_add]
      refine Finset.sum_eq_zero fun k _ => ?_
      cases k <;> unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn <;> simp
  | s i =>
      have hdiv : divFrame β (.s i) y = 0 := rfl
      rw [hdiv, zero_add]
      refine Finset.sum_eq_zero fun k _ => ?_
      cases k <;> unfold frameConnAt ConicalKahler.IntrinsicHessian.frameConn <;> simp

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma IsTestFn.adjFrame_isTestFn_Ω (β : κ → ConeAngle) (k : ConeVar κ ι)
    {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : IsTestFn (Ω ∩ regularModel κ ι) φ) :
    IsTestFn Ω (adjFrame β k φ) := by
  have hφreg : tsupport φ ⊆ regularModel κ ι :=
    hφ.tsupport_subset.trans inter_subset_right
  refine ⟨contDiff_adjFrame_of_isTestFn β k hφ.contDiff hφreg, ?_, ?_⟩
  · exact IsCompact.of_isClosed_subset hφ.hasCompactSupport.isCompact (isClosed_tsupport _)
      (M2VertexLimit.tsupport_adjFrame_subset β k φ)
  · exact ((M2VertexLimit.tsupport_adjFrame_subset β k φ).trans hφ.tsupport_subset).trans
      inter_subset_left

lemma IsTestFn.mul_frameConnAt_isTestFn_Ω (β : κ → ConeAngle) (i j m : ConeVar κ ι)
    {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hΩ : IsOpen Ω) (hφ : IsTestFn (Ω ∩ regularModel κ ι) φ) :
    IsTestFn Ω (fun z : RealConeModel κ ι => φ z * frameConnAt β i j m z) := by
  set W : Set (RealConeModel κ ι) := Ω ∩ regularModel κ ι with hWdef
  have hW : IsOpen W := hΩ.inter isOpen_regularModel
  have hconnW : ContDiffOn ℝ ∞ (fun z : RealConeModel κ ι => frameConnAt β i j m z) W :=
    (contDiffOn_frameConnAt β i j m).mono inter_subset_right
  have hprod : IsTestFn W (fun z : RealConeModel κ ι => φ z * frameConnAt β i j m z) :=
    hφ.mul_contDiffOn_real hW hconnW
  exact ⟨hprod.contDiff, hprod.hasCompactSupport,
    hprod.tsupport_subset.trans inter_subset_left⟩

lemma memLp_frameD_of_isTestFn (β : κ → ConeAngle) (k : ConeVar κ ι)
    {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : IsTestFn (Ω ∩ regularModel κ ι) φ) :
    MemLp (fun y : RealConeModel κ ι => frameD β k φ y) 2 (volume.restrict Ω) := by
  have hφ2 : ContDiffOn ℝ 2 φ (regularModel κ ι) :=
    (hφ.contDiff.of_le (by simp)).contDiffOn
  have hcd : ContDiffOn ℝ 1 (fun y : RealConeModel κ ι => frameD β k φ y)
      (regularModel κ ι) := contDiffOn_frameD_m5 β k hφ2
  have hsub : tsupport (fun y : RealConeModel κ ι => frameD β k φ y) ⊆
      tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro y hy
    by_contra hyt
    exact hy (M2VertexLimit.frameD_eq_zero_of_notMem_tsupport β k hyt)
  have hcomp : HasCompactSupport (fun y : RealConeModel κ ι => frameD β k φ y) :=
    IsCompact.of_isClosed_subset hφ.hasCompactSupport.isCompact (isClosed_tsupport _) hsub
  have hreg : tsupport (fun y : RealConeModel κ ι => frameD β k φ y) ⊆ regularModel κ ι :=
    hsub.trans (hφ.tsupport_subset.trans inter_subset_right)
  exact memLp_two_of_contDiffOn_one_regular β hcd hcomp hreg Ω

/-- **Trace identity at the distributional level**: for any weak Hessian with frame weak
derivatives `du`, the sum of the diagonal pairings equals the `u`-session against
`-∑_k du_k E_k φ`. -/
lemma sum_diag_WeakHessianPairing (β : κ → ConeAngle) {Ω : Set (RealConeModel κ ι)}
    {du : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hdu : ∀ k : ConeVar κ ι, MemLp (du k) 2 (volume.restrict Ω))
    (hΩ : IsOpen Ω) {φ : RealConeModel κ ι → ℝ}
    (hφ : IsTestFn (Ω ∩ regularModel κ ι) φ) :
    (∑ k : ConeVar κ ι, WeakHessianPairing β Ω du k k φ) =
      - ∫ y in Ω, (∑ k : ConeVar κ ι, du k y * frameD β k φ y) ∂volume := by
  have hφAdj : ∀ k : ConeVar κ ι, IsTestFn Ω (adjFrame β k φ) :=
    fun k => IsTestFn.adjFrame_isTestFn_Ω β k hφ
  have hintAdj : ∀ k : ConeVar κ ι, Integrable (fun y : RealConeModel κ ι =>
      du k y * adjFrame β k φ y) (volume.restrict Ω) := fun k =>
    integrable_mul_of_memLp_two (hdu k) ((hφAdj k).memLp 2 Ω)
  have hintCon : ∀ k : ConeVar κ ι, Integrable (fun y : RealConeModel κ ι =>
      φ y * (∑ m : ConeVar κ ι,
        frameConnAt β k k m y * du m y)) (volume.restrict Ω) := by
    intro k
    have hpt : (fun y : RealConeModel κ ι => φ y * (∑ m : ConeVar κ ι,
        frameConnAt β k k m y * du m y)) =
        fun y => ∑ m : ConeVar κ ι, du m y *
          (φ y * frameConnAt β k k m y) := by
      funext y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hpt]
    refine integrable_finsetSum Finset.univ fun m _ => ?_
    have hψ : IsTestFn Ω (fun z : RealConeModel κ ι => φ z * frameConnAt β k k m z) :=
      IsTestFn.mul_frameConnAt_isTestFn_Ω β k k m hΩ hφ
    exact integrable_mul_of_memLp_two (hdu m) (hψ.memLp 2 Ω)
  -- expand the sum of pairings
  have hsum : (∑ k : ConeVar κ ι, WeakHessianPairing β Ω du k k φ) =
      - (∫ y in Ω, (∑ k : ConeVar κ ι, du k y * adjFrame β k φ y) ∂volume) -
        ∫ y in Ω, (∑ k : ConeVar κ ι, φ y * (∑ m : ConeVar κ ι,
          frameConnAt β k k m y * du m y)) ∂volume := by
    have hterm : ∀ k : ConeVar κ ι, WeakHessianPairing β Ω du k k φ =
        - (∫ y in Ω, du k y * adjFrame β k φ y ∂volume) -
          ∫ y in Ω, φ y * (∑ m : ConeVar κ ι,
            frameConnAt β k k m y * du m y) ∂volume := fun k => rfl
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    · rw [integral_finsetSum Finset.univ (fun k _ => hintAdj k)]
    · rw [integral_finsetSum Finset.univ (fun k _ => hintCon k)]
  -- pointwise identity of the two integrands
  have hintP : Integrable (fun y : RealConeModel κ ι =>
      ∑ k : ConeVar κ ι, du k y * adjFrame β k φ y) (volume.restrict Ω) :=
    integrable_finsetSum Finset.univ (fun k _ => hintAdj k)
  have hintQ : Integrable (fun y : RealConeModel κ ι =>
      ∑ k : ConeVar κ ι, φ y * (∑ m : ConeVar κ ι,
        frameConnAt β k k m y * du m y)) (volume.restrict Ω) :=
    integrable_finsetSum Finset.univ (fun k _ => hintCon k)
  have hintR : Integrable (fun y : RealConeModel κ ι =>
      ∑ k : ConeVar κ ι, du k y * frameD β k φ y) (volume.restrict Ω) := by
    refine integrable_finsetSum Finset.univ fun k _ => ?_
    exact integrable_mul_of_memLp_two (hdu k) (memLp_frameD_of_isTestFn β k hφ)
  have hPQ : ∫ y in Ω, ((∑ k : ConeVar κ ι, du k y * adjFrame β k φ y) +
        ∑ k : ConeVar κ ι, φ y * (∑ m : ConeVar κ ι,
          frameConnAt β k k m y * du m y)) ∂volume =
      ∫ y in Ω, (∑ k : ConeVar κ ι, du k y * frameD β k φ y) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hy
    -- algebra at a regular point
    have hQrewrite : (∑ k : ConeVar κ ι, φ y * (∑ m : ConeVar κ ι,
        frameConnAt β k k m y * du m y)) =
        ∑ m : ConeVar κ ι, φ y * ((∑ k : ConeVar κ ι,
          frameConnAt β k k m y) * du m y) := by
      have h1 : (∑ k : ConeVar κ ι, φ y * (∑ m : ConeVar κ ι,
          frameConnAt β k k m y * du m y)) =
          ∑ k : ConeVar κ ι, ∑ m : ConeVar κ ι,
            φ y * (frameConnAt β k k m y * du m y) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_mul]
    rw [hQrewrite]
    have hPrewrite : (∑ k : ConeVar κ ι, du k y * adjFrame β k φ y) =
        (∑ k : ConeVar κ ι, du k y * frameD β k φ y) +
        ∑ k : ConeVar κ ι, du k y * (divFrame β k y * φ y) := by
      simp only [M2VertexLimit.adjFrame]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hPrewrite, add_assoc]
    have hextra : (∑ k : ConeVar κ ι, du k y * (divFrame β k y * φ y)) +
        (∑ m : ConeVar κ ι, φ y * ((∑ k : ConeVar κ ι,
          frameConnAt β k k m y) * du m y)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hsumc : (∑ l : ConeVar κ ι, frameConnAt β l l k y) = - divFrame β k y := by
        have h := divFrame_add_sum_frameConn_diag β k y
        linarith
      rw [hsumc]
      ring
    rw [hextra, add_zero]
  rw [hsum, sub_eq_add_neg, ← neg_add, ← integral_add hintP hintQ, hPQ]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma re_mul_starRingEnd_comm (z w : ℂ) :
    (z * (starRingEnd ℂ) w).re = ((starRingEnd ℂ) z * w).re := by
  simp [Complex.mul_re]

lemma inner_vfX (a : κ) {y : RealConeModel κ ι} (hy : y.cone a ≠ 0)
    (G : RealConeModel κ ι) :
    ⟪G, vfX a y⟫_ℝ = ((starRingEnd ℂ) (y.cone a) * G.cone a).re / ‖y.cone a‖ := by
  rw [inner_eq_cone_eucl]
  have h1 : ∑ b : κ, ⟪G.cone b, (vfX a y).cone b⟫_ℝ = ⟪G.cone a, (vfX a y).cone a⟫_ℝ := by
    rw [Finset.sum_eq_single a]
    · intro b _ hb; rw [cone_vfX_of_ne hb y]; simp
    · intro h; simp at h
  have h2 : ∑ i : ι, G.eucl i * (vfX a y).eucl i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_; simp [eucl_vfX]
  rw [h1, h2, add_zero, cone_vfX_self]
  have hr : (‖y.cone a‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hy
  simp only [Complex.inner, Complex.real_smul]
  rw [mul_assoc, Complex.re_ofReal_mul, re_mul_starRingEnd_comm]
  field_simp [hr]

lemma inner_vfY (β : κ → ConeAngle) (a : κ) {y : RealConeModel κ ι}
    (hy : y.cone a ≠ 0) (G : RealConeModel κ ι) :
    ⟪G, vfY β a y⟫_ℝ =
      ((starRingEnd ℂ) (y.cone a) * G.cone a).im / ((β a).beta * ‖y.cone a‖) := by
  rw [inner_eq_cone_eucl]
  have h1 : ∑ b : κ, ⟪G.cone b, (vfY β a y).cone b⟫_ℝ = ⟪G.cone a, (vfY β a y).cone a⟫_ℝ := by
    rw [Finset.sum_eq_single a]
    · intro b _ hb; rw [cone_vfY_of_ne β hb y]; simp
    · intro h; simp at h
  have h2 : ∑ i : ι, G.eucl i * (vfY β a y).eucl i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_; simp [eucl_vfY]
  rw [h1, h2, add_zero]
  have hy' : (((β a).beta * ‖y.cone a‖)⁻¹ : ℝ) • (Complex.I * y.cone a) = (vfY β a y).cone a := by
    rw [cone_vfY_self]
  rw [← hy']
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr : (‖y.cone a‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hy
  simp only [Complex.inner, Complex.real_smul]
  rw [mul_assoc, Complex.re_ofReal_mul]
  have hI : (Complex.I * y.cone a * (starRingEnd ℂ) (G.cone a)).re =
      ((starRingEnd ℂ) (y.cone a) * G.cone a).im := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hI]
  field_simp [hb, hr]

lemma inner_vfS (i : ι) (G : RealConeModel κ ι) :
    ⟪G, vfS (κ := κ) (ι := ι) i⟫_ℝ = G.eucl i := by
  rw [inner_eq_cone_eucl]
  have h1 : ∑ a : κ, ⟪G.cone a, (vfS (κ := κ) (ι := ι) i).cone a⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [cone_vfS]; simp
  have h2 : ∑ j : ι, G.eucl j * (vfS (κ := κ) (ι := ι) i).eucl j = G.eucl i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [eucl_vfS]
      simp [hj]
    · intro h; simp at h
  rw [h1, h2, zero_add]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma sum_ConeVar (f : ConeVar κ ι → ℝ) :
    (∑ k : ConeVar κ ι, f k) =
      (∑ a : κ, f (.r a)) + (∑ a : κ, f (.θ a)) + ∑ i : ι, f (.s i) := by
  let g : κ ⊕ κ ⊕ ι → ℝ := fun x => match x with
    | .inl a => f (.r a)
    | .inr (.inl a) => f (.θ a)
    | .inr (.inr i) => f (.s i)
  have h := Fintype.sum_equiv ConeVar.equivSum f g (fun k => by cases k <;> rfl)
  rw [h, Fintype.sum_sum_type]
  have h2 : (∑ x : κ ⊕ ι, g (.inr x)) =
      (∑ a : κ, f (.θ a)) + ∑ i : ι, f (.s i) := by
    rw [Fintype.sum_sum_type]
  rw [h2]
  change (∑ a : κ, f (.r a)) +
      ((∑ a : κ, f (.θ a)) + ∑ i : ι, f (.s i)) = _
  rw [add_assoc]

/-- Per-factor identity relating the inverse-cone metric to the orthonormal-frame inner
products. -/
lemma paperConeBilin_invAngles_eq_frame (β : κ → ConeAngle) (a : κ)
    {y : RealConeModel κ ι} (hy : y.cone a ≠ 0) (G H : RealConeModel κ ι) :
    paperConeBilin (invAngles β a).beta (y.cone a) (G.cone a) (H.cone a) =
      ⟪G, frameField_m5 β (.r a) y⟫_ℝ * ⟪H, frameField_m5 β (.r a) y⟫_ℝ +
        ⟪G, frameField_m5 β (.θ a) y⟫_ℝ * ⟪H, frameField_m5 β (.θ a) y⟫_ℝ := by
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr : (‖y.cone a‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hy
  have hinv : (invAngles β a).beta = (β a).beta⁻¹ := rfl
  rw [hinv]
  simp only [frameField_m5]
  rw [inner_vfX a hy G, inner_vfX a hy H, inner_vfY β a hy G, inner_vfY β a hy H]
  unfold paperConeBilin
  rw [Complex.normSq_eq_norm_sq]
  have hnorm : ‖y.cone a‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp [hb, hr, hnorm]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **Frame decomposition of the metric gradient.** At a regular point, the sum over the
orthonormal frame of `⟨G, E_k⟩ ⟨H, E_k⟩` equals the Euclidean inner product `⟨g⁻¹ G, H⟩`. -/
lemma sum_frame_inner_eq_inner_coneInvOp (β : κ → ConeAngle) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (G H : RealConeModel κ ι) :
    (∑ k : ConeVar κ ι,
        ⟪G, frameField_m5 β k y⟫_ℝ * ⟪H, frameField_m5 β k y⟫_ℝ) =
      ⟪coneInvOp β y G, H⟫_ℝ := by
  rw [sum_ConeVar, inner_coneInvOp, productConeBilin]
  simp only [frameField_m5]
  have h_s : (∑ i : ι,
      ⟪G, (fun _ : RealConeModel κ ι => vfS (κ := κ) (ι := ι) i) y⟫_ℝ *
        ⟪H, (fun _ : RealConeModel κ ι => vfS (κ := κ) (ι := ι) i) y⟫_ℝ) =
      ∑ i : ι, G.eucl i * H.eucl i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_vfS, inner_vfS]
  have h_cone : (∑ a : κ, ⟪G, vfX a y⟫_ℝ * ⟪H, vfX a y⟫_ℝ) +
        (∑ a : κ, ⟪G, vfY β a y⟫_ℝ * ⟪H, vfY β a y⟫_ℝ) =
      ∑ a : κ, paperConeBilin (invAngles β a).beta (y.cone a) (G.cone a) (H.cone a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (paperConeBilin_invAngles_eq_frame β a (hy a) G H).symm
  rw [h_s]
  rw [h_cone]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The diagonal sum of the Hessian pairing for a pair in `W^{1,2}` equals minus the
Dirichlet form pairing against the test function. -/
theorem sum_diag_pairing_eq_dirichlet (β : κ → ConeAngle)
    {Ω : Set (RealConeModel κ ι)} {v : L2Pair volume Ω} (hv : v ∈ W12 volume Ω)
    (hΩ : IsOpen Ω) {φ : RealConeModel κ ι → ℝ}
    (hφ : IsTestFn (Ω ∩ regularModel κ ι) φ) :
    (∑ k : ConeVar κ ι,
        WeakHessianPairing β Ω (frameGradOfPair β (fun y => v.snd y)) k k φ) =
      - ∫ y in Ω, ⟪coneInvOp β y (v.snd y), gradient φ y⟫_ℝ ∂volume := by
  rw [sum_diag_WeakHessianPairing β
    (fun k => memLp_frameGradOfPair β v k) hΩ hφ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hy
  have hφd : DifferentiableAt ℝ φ y := hφ.differentiable y
  have hfd : ∀ k : ConeVar κ ι,
      frameD β k φ y = ⟪gradient φ y, frameField_m5 β k y⟫_ℝ := fun k =>
    frameD_eq_inner_gradient β k hy hφd
  simp only [frameGradOfPair]
  simp_rw [hfd]
  exact sum_frame_inner_eq_inner_coneInvOp β hy (v.snd y) (gradient φ y)

/-- **Trace identity for the weak Hessian of a pair in `W^{1,2}`.** The integral of the trace
against a test function equals minus the integral of the inverse-metric gradient pairing. -/
theorem IsWeakHessianOn.trace_pairing (β : κ → ConeAngle)
    {Ω : Set (RealConeModel κ ι)} {v : L2Pair volume Ω}
    {H : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hH : IsWeakHessianOn β Ω v.fst (frameGradOfPair β (fun y => v.snd y)) H)
    (hv : v ∈ W12 volume Ω) (hΩ : IsOpen Ω) {φ : RealConeModel κ ι → ℝ}
    (hφ : IsTestFn (Ω ∩ regularModel κ ι) φ) :
    (∑ k : ConeVar κ ι, ∫ y in Ω, H k k y * φ y ∂volume) =
      - ∫ y in Ω, ⟪coneInvOp β y (v.snd y), gradient φ y⟫_ℝ ∂volume := by
  have hsum : (∑ k : ConeVar κ ι, ∫ y in Ω, H k k y * φ y ∂volume) =
      ∑ k : ConeVar κ ι,
        WeakHessianPairing β Ω (frameGradOfPair β (fun y => v.snd y)) k k φ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hH.pairing k k φ hφ
  rw [hsum, sum_diag_pairing_eq_dirichlet β hv hΩ hφ]

/-- **Trace identity with a right-hand side.** If `-div(g⁻¹ ∇u) = f` weakly on `Ω` (i.e.
`∫ ⟨g⁻¹ ∇u, ∇φ⟩ = ∫ f φ` for all test functions), then the trace of the weak Hessian
represents `-f`: `∑_k ∫ H_{kk} φ = -∫ f φ`. -/
theorem IsWeakHessianOn.trace_eq_of_weakSolution (β : κ → ConeAngle)
    {Ω : Set (RealConeModel κ ι)} {v : L2Pair volume Ω}
    {H : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ}
    {f : RealConeModel κ ι → ℝ}
    (hH : IsWeakHessianOn β Ω v.fst (frameGradOfPair β (fun y => v.snd y)) H)
    (hv : v ∈ W12 volume Ω) (hΩ : IsOpen Ω)
    (hweak : ∀ (φ : RealConeModel κ ι → ℝ), IsTestFn (Ω ∩ regularModel κ ι) φ →
      ∫ y in Ω, ⟪coneInvOp β y (v.snd y), gradient φ y⟫_ℝ ∂volume =
        ∫ y in Ω, f y * φ y ∂volume)
    {φ : RealConeModel κ ι → ℝ} (hφ : IsTestFn (Ω ∩ regularModel κ ι) φ) :
    (∑ k : ConeVar κ ι, ∫ y in Ω, H k k y * φ y ∂volume) =
      - ∫ y in Ω, f y * φ y ∂volume := by
  rw [hH.trace_pairing β hv hΩ hφ, hweak φ hφ]

/-- The trace of the classical intrinsic Hessian is the paper's Laplacian. -/
theorem sum_orthHess_diag_eq_paperLaplacian (β : κ → ConeAngle)
    (U : PolarPoint κ ι → ℝ) {c : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι) :
    (∑ k : ConeVar κ ι, orthHess β k k U c) = paperLaplacian β U c := by
  rw [sum_ConeVar (fun k => orthHess β k k U c)]
  rw [← Finset.sum_add_distrib]
  exact orthHess_trace_eq_paperLaplacian β U hc

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma polarOf_toModel_mem_regularPolar {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) : polarOf y ∈ regularPolar κ ι :=
  fun a => polarOf_r_pos hy a

lemma orthD_toModel_eq_frameD (β : κ → ConeAngle) (k : ConeVar κ ι)
    {U : RealConeModel κ ι → ℝ} {c : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι) :
    orthD β k (fun c' => U c'.toModel) c = frameD β k U c.toModel := by
  have hy : c.toModel ∈ regularModel κ ι := by
    intro a
    rw [PolarPoint.cone_toModel]
    exact polarMap_ne_zero (hc a)
  have hc' : polarOf c.toModel ∈ regularPolar κ ι := polarOf_toModel_mem_regularPolar hy
  have hpd : pd k (fun c' => U c'.toModel) c =
      pd k (fun c' => U c'.toModel) (polarOf c.toModel) :=
    pd_toModel_eq_of_toModel_eq_m9 U hc hc' (polarOf_toModel c.toModel).symm k
  cases k with
  | r a =>
      change (orthScale β (.r a) c)⁻¹ * pd (.r a) (fun c' => U c'.toModel) c =
        frameD β (.r a) U c.toModel
      rw [hpd]
      change (orthScale β (.r a) c)⁻¹ * pd (.r a) (fun c' => U c'.toModel) (polarOf c.toModel) =
        pd (.r a) (fun c' => U c'.toModel) (polarOf c.toModel)
      simp [orthScale]
  | θ a =>
      have hnorm : ‖c.toModel.cone a‖ = c (.r a) := by
        rw [PolarPoint.cone_toModel, polarMap, norm_mul, Complex.norm_exp_ofReal_mul_I,
          mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc a)]
      change (orthScale β (.θ a) c)⁻¹ * pd (.θ a) (fun c' => U c'.toModel) c =
        frameD β (.θ a) U c.toModel
      rw [hpd]
      change (orthScale β (.θ a) c)⁻¹ * pd (.θ a) (fun c' => U c'.toModel) (polarOf c.toModel) =
        ((β a).beta * ‖c.toModel.cone a‖)⁻¹ *
          pd (.θ a) (fun c' => U c'.toModel) (polarOf c.toModel)
      rw [hnorm]
      simp [orthScale]
  | s i =>
      change (orthScale β (.s i) c)⁻¹ * pd (.s i) (fun c' => U c'.toModel) c =
        frameD β (.s i) U c.toModel
      rw [hpd]
      change (orthScale β (.s i) c)⁻¹ * pd (.s i) (fun c' => U c'.toModel) (polarOf c.toModel) =
        pd (.s i) (fun c' => U c'.toModel) (polarOf c.toModel)
      simp [orthScale]

lemma orthD_orthD_toModel_eq_frameD (β : κ → ConeAngle) (i j : ConeVar κ ι)
    {U : RealConeModel κ ι → ℝ} {c : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι) :
    orthD β i (orthD β j (fun c' => U c'.toModel)) c =
      frameD β i (frameD β j U) c.toModel := by
  have hy : c.toModel ∈ regularModel κ ι := by
    intro a
    rw [PolarPoint.cone_toModel]
    exact polarMap_ne_zero (hc a)
  have hc' : polarOf c.toModel ∈ regularPolar κ ι := polarOf_toModel_mem_regularPolar hy
  have hev : (fun c' => orthD β j (fun c'' => U c''.toModel) c') =ᶠ[𝓝 c]
      fun c' => frameD β j U c'.toModel := by
    filter_upwards [isOpen_regularPolar.mem_nhds hc] with c' hc'
    exact orthD_toModel_eq_frameD β j hc'
  have hpd : pd i (fun c' : PolarPoint κ ι =>
      orthD β j (fun c'' => U c''.toModel) c') c =
      pd i (fun c' : PolarPoint κ ι => frameD β j U c'.toModel) c :=
    pd_congr hev i
  have hpd' : pd i (fun c' : PolarPoint κ ι => frameD β j U c'.toModel) c =
      pd i (fun c' : PolarPoint κ ι => frameD β j U c'.toModel) (polarOf c.toModel) :=
    pd_toModel_eq_of_toModel_eq_m9 (fun z => frameD β j U z) hc hc'
      (polarOf_toModel c.toModel).symm i
  cases i with
  | r a =>
      change (orthScale β (.r a) c)⁻¹ * pd (.r a)
        (fun c' : PolarPoint κ ι => orthD β j (fun c'' => U c''.toModel) c') c =
          frameD β (.r a) (frameD β j U) c.toModel
      rw [hpd, hpd']
      change (orthScale β (.r a) c)⁻¹ * pd (.r a)
        (fun c' : PolarPoint κ ι => frameD β j U c'.toModel) (polarOf c.toModel) =
          pd (.r a) (fun c' : PolarPoint κ ι => frameD β j U c'.toModel) (polarOf c.toModel)
      simp [orthScale]
  | θ a =>
      have hnorm : ‖c.toModel.cone a‖ = c (.r a) := by
        rw [PolarPoint.cone_toModel, polarMap, norm_mul, Complex.norm_exp_ofReal_mul_I,
          mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc a)]
      change (orthScale β (.θ a) c)⁻¹ * pd (.θ a)
        (fun c' : PolarPoint κ ι => orthD β j (fun c'' => U c''.toModel) c') c =
          frameD β (.θ a) (frameD β j U) c.toModel
      rw [hpd, hpd']
      change (orthScale β (.θ a) c)⁻¹ * pd (.θ a)
        (fun c' : PolarPoint κ ι => frameD β j U c'.toModel) (polarOf c.toModel) =
          ((β a).beta * ‖c.toModel.cone a‖)⁻¹ *
            pd (.θ a) (fun c' : PolarPoint κ ι => frameD β j U c'.toModel) (polarOf c.toModel)
      rw [hnorm]
      simp [orthScale]
  | s i =>
      change (orthScale β (.s i) c)⁻¹ * pd (.s i)
        (fun c' : PolarPoint κ ι => orthD β j (fun c'' => U c''.toModel) c') c =
          frameD β (.s i) (frameD β j U) c.toModel
      rw [hpd, hpd']
      change (orthScale β (.s i) c)⁻¹ * pd (.s i)
        (fun c' : PolarPoint κ ι => frameD β j U c'.toModel) (polarOf c.toModel) =
          pd (.s i) (fun c' : PolarPoint κ ι => frameD β j U c'.toModel) (polarOf c.toModel)
      simp [orthScale]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma pd_s_scaleInv_theta (β : κ → ConeAngle) (a : κ) (i : ι) (c : PolarPoint κ ι) :
    pd (.s i) (scaleInv β (.θ a)) c = 0 := by
  simp [pd, scaleInv, orthScale, Function.update_of_ne (by simp : (ConeVar.s i) ≠ .r a)]

lemma frameHess_eq_orthHess_rr_gen (β : κ → ConeAngle) (a b : κ)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    frameHess β (.r a) (.r b) U c = orthHess β (.r a) (.r b) U c := by
  have hsum : (∑ m : ConeVar κ ι,
      frameConn β (.r a) (.r b) m c * orthD β m U c) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m <;> unfold frameConn <;> simp
  unfold frameHess
  rw [hsum, sub_zero]
  simp only [orthD_r]
  exact (ConicalKahler.IntrinsicHessianOps.orthHess_rr_gen β a b U c).symm

lemma frameHess_eq_orthHess_ss_gen (β : κ → ConeAngle) (i j : ι)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    frameHess β (.s i) (.s j) U c = orthHess β (.s i) (.s j) U c := by
  have hsum : (∑ m : ConeVar κ ι,
      frameConn β (.s i) (.s j) m c * orthD β m U c) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m <;> unfold frameConn <;> simp
  unfold frameHess
  rw [hsum, sub_zero]
  simp only [orthD_s]
  exact (ConicalKahler.IntrinsicHessianOps.orthHess_ss_gen β i j U c).symm

lemma frameHess_eq_orthHess_rs (β : κ → ConeAngle) (a : κ) (i : ι)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    frameHess β (.r a) (.s i) U c = orthHess β (.r a) (.s i) U c := by
  have hsum : (∑ m : ConeVar κ ι,
      frameConn β (.r a) (.s i) m c * orthD β m U c) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m <;> unfold frameConn <;> simp
  unfold frameHess
  rw [hsum, sub_zero]
  simp only [orthD_r, orthD_s]
  exact (ConicalKahler.IntrinsicHessianOps.orthHess_rs β a i U c).symm

lemma frameHess_eq_orthHess_sr (β : κ → ConeAngle) (i : ι) (a : κ)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    frameHess β (.s i) (.r a) U c = orthHess β (.s i) (.r a) U c := by
  have hsum : (∑ m : ConeVar κ ι,
      frameConn β (.s i) (.r a) m c * orthD β m U c) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m <;> unfold frameConn <;> simp
  unfold frameHess
  rw [hsum, sub_zero]
  simp only [orthD_r, orthD_s]
  exact (ConicalKahler.IntrinsicHessianOps.orthHess_sr β i a U c).symm

lemma frameHess_eq_orthHess_θs (β : κ → ConeAngle) (a : κ) (i : ι)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    frameHess β (.θ a) (.s i) U c = orthHess β (.θ a) (.s i) U c := by
  have hsum : (∑ m : ConeVar κ ι,
      frameConn β (.θ a) (.s i) m c * orthD β m U c) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m <;> unfold frameConn <;> simp
  unfold frameHess
  rw [hsum, sub_zero, orthD_eq_scaleInv]
  simp only [orthD_s]
  exact (ConicalKahler.IntrinsicHessianOps.orthHess_θs β a i U c).symm

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma orthD_eq_fun (β : κ → ConeAngle) (k : ConeVar κ ι) (U : PolarPoint κ ι → ℝ) :
    orthD β k U = fun c => scaleInv β k c * pd k U c := by
  funext c
  exact orthD_eq_scaleInv β k U c

lemma frameHess_eq_orthHess_sθ (β : κ → ConeAngle) (i : ι) (a : κ)
    {U : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι} (hU : ContDiffAt ℝ 2 U c)
    (hc : c ∈ regularPolar κ ι) :
    frameHess β (.s i) (.θ a) U c = orthHess β (.s i) (.θ a) U c := by
  have hsum : (∑ m : ConeVar κ ι,
      frameConn β (.s i) (.θ a) m c * orthD β m U c) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m <;> unfold frameConn <;> simp
  unfold frameHess
  rw [hsum, sub_zero, orthD_s]
  rw [orthD_eq_fun β (.θ a) U]
  rw [pd_mul_local (differentiableAt_scaleInv_theta β a (hc a).ne')
      (differentiableAt_pd_local hU (.θ a)) (.s i)]
  rw [pd_s_scaleInv_theta]
  rw [ConicalKahler.IntrinsicHessianOps.orthHess_sθ β i a U c]
  simp [scaleInv, orthScale]

lemma frameHess_eq_orthHess_θθ_of_ne (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    {U : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι} (hU : ContDiffAt ℝ 2 U c)
    (hc : c ∈ regularPolar κ ι) :
    frameHess β (.θ a) (.θ b) U c = orthHess β (.θ a) (.θ b) U c := by
  have hsum : (∑ m : ConeVar κ ι,
      frameConn β (.θ a) (.θ b) m c * orthD β m U c) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m <;> unfold frameConn <;> simp [hab, Ne.symm hab]
  unfold frameHess
  rw [hsum, sub_zero, ConicalKahler.IntrinsicHessianOps.orthHess_θθ_of_ne β a b hab U c,
    orthD_eq_scaleInv, orthD_eq_fun β (.θ b) U]
  rw [pd_mul_local (differentiableAt_scaleInv_theta β b (hc b).ne')
      (differentiableAt_pd_local hU (.θ b)) (.θ a)]
  rw [pd_scaleInv_theta_of_ne_r β b (by simp) c]
  simp only [scaleInv_theta, zero_mul, zero_add]
  have hba : (β a).beta ≠ 0 := (β a).pos.ne'
  have hbb : (β b).beta ≠ 0 := (β b).pos.ne'
  have hra : c (.r a) ≠ 0 := (hc a).ne'
  have hrb : c (.r b) ≠ 0 := (hc b).ne'
  field_simp [hba, hbb, hra, hrb]

lemma frameHess_eq_orthHess_rθ_of_ne (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    {U : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι} (hU : ContDiffAt ℝ 2 U c)
    (hc : c ∈ regularPolar κ ι) :
    frameHess β (.r a) (.θ b) U c = orthHess β (.r a) (.θ b) U c := by
  have hsum : (∑ m : ConeVar κ ι,
      frameConn β (.r a) (.θ b) m c * orthD β m U c) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m <;> unfold frameConn <;> simp [hab, Ne.symm hab]
  unfold frameHess
  rw [hsum, sub_zero, ConicalKahler.IntrinsicHessianOps.orthHess_rθ_of_ne β a b hab U c,
    orthD_eq_scaleInv]
  simp only [scaleInv_r, one_mul]
  rw [orthD_eq_fun β (.θ b) U]
  rw [pd_mul_local (differentiableAt_scaleInv_theta β b (hc b).ne')
      (differentiableAt_pd_local hU (.θ b)) (.r a)]
  have hne : (ConeVar.r a : ConeVar κ ι) ≠ .r b := by
    intro h; cases h; exact hab rfl
  rw [pd_scaleInv_theta_of_ne_r β b hne c]
  simp only [scaleInv_theta, zero_mul, zero_add]

lemma frameHess_eq_orthHess_θr_of_ne (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    {U : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι} (hU : ContDiffAt ℝ 2 U c)
    (hc : c ∈ regularPolar κ ι) :
    frameHess β (.θ a) (.r b) U c = orthHess β (.θ a) (.r b) U c := by
  have hsum : (∑ m : ConeVar κ ι,
      frameConn β (.θ a) (.r b) m c * orthD β m U c) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m <;> unfold frameConn <;> simp [hab, Ne.symm hab]
  unfold frameHess
  rw [hsum, sub_zero, ConicalKahler.IntrinsicHessianOps.orthHess_θr_of_ne β a b hab U c]
  simp only [orthD_eq_scaleInv, orthD_r, scaleInv_theta]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- On the regular polar domain the frame-connection Hessian equals the diagonal-frame
`orthHess` for all pairs of frame indices. -/
theorem frameHess_eq_orthHess_all (β : κ → ConeAngle) (k l : ConeVar κ ι)
    {U : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι} (hU : ContDiffAt ℝ 2 U c)
    (hc : c ∈ regularPolar κ ι) :
    frameHess β k l U c = orthHess β k l U c := by
  cases k with
  | r a =>
      cases l with
      | r b => exact frameHess_eq_orthHess_rr_gen β a b U c
      | θ b =>
          by_cases h : a = b
          · subst h; exact frameHess_eq_orthHess_rθ β a hU (hc a).ne'
          · exact frameHess_eq_orthHess_rθ_of_ne β a b h hU hc
      | s i => exact frameHess_eq_orthHess_rs β a i U c
  | θ a =>
      cases l with
      | r b =>
          by_cases h : a = b
          · subst h; exact frameHess_eq_orthHess_θr β a hU (hc a).ne'
          · exact frameHess_eq_orthHess_θr_of_ne β a b h hU hc
      | θ b =>
          by_cases h : a = b
          · subst h; exact frameHess_eq_orthHess_tt β a hU (hc a).ne'
          · exact frameHess_eq_orthHess_θθ_of_ne β a b h hU hc
      | s i => exact frameHess_eq_orthHess_θs β a i U c
  | s i =>
      cases l with
      | r a => exact frameHess_eq_orthHess_sr β i a U c
      | θ a => exact frameHess_eq_orthHess_sθ β i a hU hc
      | s j => exact frameHess_eq_orthHess_ss_gen β i j U c

lemma frameHessD_eq_frameHess (β : κ → ConeAngle) (i j : ConeVar κ ι)
    {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) (hy : y ∈ regularModel κ ι) :
    frameHessD β i j U y =
      frameHess β i j (fun c => U c.toModel) (polarOf y) := by
  have hc : polarOf y ∈ regularPolar κ ι := polarOf_toModel_mem_regularPolar hy
  unfold frameHessD frameHess
  rw [orthD_orthD_toModel_eq_frameD β i j hc, polarOf_toModel y]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold frameConnAt
  rw [orthD_toModel_eq_frameD β m hc, polarOf_toModel y]

lemma frameHessD_eq_orthHess (β : κ → ConeAngle) (i j : ConeVar κ ι)
    {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) (hy : y ∈ regularModel κ ι) :
    frameHessD β i j U y =
      orthHess β i j (fun c => U c.toModel) (polarOf y) := by
  rw [frameHessD_eq_frameHess β i j hU hy]
  have hc : polarOf y ∈ regularPolar κ ι := polarOf_toModel_mem_regularPolar hy
  have hVat : ContDiffAt ℝ 2 (fun c : PolarPoint κ ι => U c.toModel) (polarOf y) := by
    have hy' : ContDiffAt ℝ 2 U ((polarOf y).toModel) := by
      rw [polarOf_toModel y]
      exact hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
    exact hy'.comp (polarOf y) (PolarPoint.contDiff_toModel (n := 2)).contDiffAt
  exact frameHess_eq_orthHess_all β i j hVat hc

/-- The weak-Hessian distributional identity with the `orthHess` components. -/
theorem weakHessianIdentity_of_contDiffOn_regular_orthHess (β : κ → ConeAngle)
    {Ω : Set (RealConeModel κ ι)} {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) :
    WeakHessianIdentity β Ω (fun k y => frameD β k U y)
      (fun i j y => orthHess β i j (fun c => U c.toModel) (polarOf y)) := by
  intro i j φ hφ
  have hbase := weakHessianIdentity_of_contDiffOn_regular β hU i j φ hφ
  rw [← hbase]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hy
  rw [frameHessD_eq_orthHess β i j hU hy]

/-- A classical `C²` representative on the regular part gives an intrinsic weak Hessian whose
frame components are the `orthHess` components. -/
theorem isWeakHessianOn_of_contDiffOn_regular_orthHess (β : κ → ConeAngle)
    {Ω : Set (RealConeModel κ ι)} {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hU_memLp : MemLp U 2 (volume.restrict Ω))
    (hDU_memLp : ∀ k : ConeVar κ ι,
      MemLp (fun y : RealConeModel κ ι => frameD β k U y) 2 (volume.restrict Ω))
    (hH_memLp : ∀ i j : ConeVar κ ι,
      MemLp (fun y : RealConeModel κ ι =>
        orthHess β i j (fun c => U c.toModel) (polarOf y)) 2 (volume.restrict Ω)) :
    IsWeakHessianOn β Ω U (fun k y => frameD β k U y)
      (fun i j y => orthHess β i j (fun c => U c.toModel) (polarOf y)) where
  u_memLp := hU_memLp
  weakGrad := isWeakFrameGradOn_of_contDiffOn_regular β hU
  du_memLp := hDU_memLp
  hess_memLp := hH_memLp
  pairing := weakHessianIdentity_of_contDiffOn_regular_orthHess β hU

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **Local agreement with `orthHess`.** If a weak Hessian on `Ω` has the same weak first
derivatives on an open regular subset `W` as a classical `C²` function `U` (on the regular
part), then its components agree with `orthHess U` almost everywhere on `W`. -/
theorem IsWeakHessianOn.ae_eq_orthHess_on_open (β : κ → ConeAngle)
    {Ω Ω' : Set (RealConeModel κ ι)} {u : RealConeModel κ ι → ℝ}
    {du : ConeVar κ ι → RealConeModel κ ι → ℝ}
    {H : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hH : IsWeakHessianOn β Ω u du H)
    {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hU_memLp : MemLp U 2 (volume.restrict Ω'))
    (hDU_memLp : ∀ k : ConeVar κ ι,
      MemLp (fun y : RealConeModel κ ι => frameD β k U y) 2 (volume.restrict Ω'))
    (hOrth_memLp : ∀ i j : ConeVar κ ι,
      MemLp (fun y : RealConeModel κ ι =>
        orthHess β i j (fun c => U c.toModel) (polarOf y)) 2 (volume.restrict Ω'))
    {W : Set (RealConeModel κ ι)} (hW : IsOpen W) (hWΩ : W ⊆ Ω) (hWΩ' : W ⊆ Ω')
    (hWreg : W ⊆ regularModel κ ι)
    (hdu : ∀ k : ConeVar κ ι,
      du k =ᵐ[volume.restrict W] fun y => frameD β k U y) :
    ∀ i j : ConeVar κ ι, H i j =ᵐ[volume.restrict W]
      fun y => orthHess β i j (fun c => U c.toModel) (polarOf y) := by
  have hHclass : IsWeakHessianOn β Ω' U (fun k y => frameD β k U y)
      (fun i j y => orthHess β i j (fun c => U c.toModel) (polarOf y)) :=
    isWeakHessianOn_of_contDiffOn_regular_orthHess β hU hU_memLp hDU_memLp hOrth_memLp
  exact hH.ae_eq_on_open β hHclass hW hWΩ hWΩ' hWreg hdu

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Trace identity in the sign convention of the repository's `IsWeakSolution (-F)`: if the
Dirichlet pairing equals `-∫ F φ`, then the trace of the weak Hessian represents `F`. -/
theorem IsWeakHessianOn.trace_eq_of_weakSolution_neg (β : κ → ConeAngle)
    {Ω : Set (RealConeModel κ ι)} {v : L2Pair volume Ω}
    {H : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ}
    {F : RealConeModel κ ι → ℝ}
    (hH : IsWeakHessianOn β Ω v.fst (frameGradOfPair β (fun y => v.snd y)) H)
    (hv : v ∈ W12 volume Ω) (hΩ : IsOpen Ω)
    (hweak : ∀ (φ : RealConeModel κ ι → ℝ), IsTestFn (Ω ∩ regularModel κ ι) φ →
      ∫ y in Ω, ⟪coneInvOp β y (v.snd y), gradient φ y⟫_ℝ ∂volume =
        - ∫ y in Ω, F y * φ y ∂volume)
    {φ : RealConeModel κ ι → ℝ} (hφ : IsTestFn (Ω ∩ regularModel κ ι) φ) :
    (∑ k : ConeVar κ ι, ∫ y in Ω, H k k y * φ y ∂volume) =
      ∫ y in Ω, F y * φ y ∂volume := by
  rw [hH.trace_pairing β hv hΩ hφ, hweak φ hφ, neg_neg]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma contDiffOn_frameD_local (β : κ → ConeAngle) (k : ConeVar κ ι)
    {W : Set (RealConeModel κ ι)} (hW : IsOpen W) (hWreg : W ⊆ regularModel κ ι)
    {U : RealConeModel κ ι → ℝ} {n : ℕ} (hU : ContDiffOn ℝ (n + 1) U W) :
    ContDiffOn ℝ n (frameD β k U) W := by
  rw [hW.contDiffOn_iff] at hU ⊢
  intro y hy
  have hWmem : W ∈ 𝓝 y := hW.mem_nhds hy
  have hUat : ContDiffAt ℝ (n + 1) U y := hU hy
  have hdir : ContDiffAt ℝ n (SwarmM2.dir (frameField_m5 β k) U) y := by
    exact SwarmM2.contDiffAt_dir_of_field hUat
      (((contDiffOn_frameField (κ := κ) (ι := ι) β k).contDiffAt
        (isOpen_regularModel.mem_nhds (hWreg hy))).of_le (by simp))
  refine hdir.congr_of_eventuallyEq ?_
  filter_upwards [hWmem] with z hz
  have hzdiff : DifferentiableAt ℝ U z :=
    (hU hz).differentiableAt (by simp)
  exact frameD_eq_dirField_m5 β k (hWreg hz) hzdiff

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **Local integration by parts for a frame derivative** on an open subset of the regular
part. -/
lemma integral_frameD_mul_eq_neg_local (β : κ → ConeAngle) (k : ConeVar κ ι)
    {W : Set (RealConeModel κ ι)} (hW : IsOpen W) (hWreg : W ⊆ regularModel κ ι)
    {U ψ : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 1 U W) (hψ : IsTestFn W ψ) :
    ∫ y, frameD β k U y * ψ y ∂volume =
      - ∫ y, U y * adjFrame β k ψ y ∂volume := by
  have hη : ∀ j : RealConeIndex κ ι,
      ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => frameField_m5 β k y j) W := fun j =>
    (contDiffOn_frameField_coord β k j).mono hWreg
  let φj : RealConeIndex κ ι → RealConeModel κ ι → ℝ :=
    fun j y => ψ y * frameField_m5 β k y j
  have hφj : ∀ j : RealConeIndex κ ι, IsTestFn W (φj j) := fun j =>
    hψ.mul_contDiffOn_real hW (hη j)
  have hDUcont : ∀ j : RealConeIndex κ ι,
      ContinuousOn (fun x : RealConeModel κ ι => fderiv ℝ U x (EuclideanSpace.single j 1)) W := by
    intro j
    exact (hU.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const
  have hint1 : ∀ j : RealConeIndex κ ι, Integrable (fun x : RealConeModel κ ι =>
      U x * fderiv ℝ (φj j) x (EuclideanSpace.single j 1)) := by
    intro j
    have hsub : tsupport (fun x : RealConeModel κ ι =>
        fderiv ℝ (φj j) x (EuclideanSpace.single j 1)) ⊆ W :=
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans (hφj j).tsupport_subset
    exact integrable_mul_of_continuousOn hW hU.continuousOn
      ((hφj j).continuous_fderiv_apply (EuclideanSpace.single j 1))
      hsub ((hφj j).hasCompactSupport_fderiv_apply (EuclideanSpace.single j 1))
  have hint2 : ∀ j : RealConeIndex κ ι, Integrable (fun x : RealConeModel κ ι =>
      fderiv ℝ U x (EuclideanSpace.single j 1) * φj j x) := by
    intro j
    have hsub : tsupport (φj j) ⊆ W := (hφj j).tsupport_subset
    exact integrable_mul_of_continuousOn hW (hDUcont j) (hφj j).continuous hsub
      (hφj j).hasCompactSupport
  have hsum_lhs : ∫ x, U x * adjFrame β k ψ x ∂volume =
      ∑ j : RealConeIndex κ ι, ∫ x,
        U x * fderiv ℝ (φj j) x (EuclideanSpace.single j 1) ∂volume := by
    rw [← integral_finsetSum Finset.univ (fun j _ => hint1 j)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with x hx
    have h := adjFrame_eq_sum_fderiv (β := β) (k := k) (φ := ψ) (y := x) hx
      (hψ.differentiable x)
    calc U x * adjFrame β k ψ x =
        U x * ∑ j : RealConeIndex κ ι,
          fderiv ℝ (fun z : RealConeModel κ ι => ψ z * frameField_m5 β k z j) x
            (EuclideanSpace.single j 1) := by rw [h]
    _ = ∑ j : RealConeIndex κ ι, U x *
          fderiv ℝ (fun z : RealConeModel κ ι => ψ z * frameField_m5 β k z j) x
            (EuclideanSpace.single j 1) := Finset.mul_sum _ _ _
  have hsum_rhs : ∫ x, frameD β k U x * ψ x ∂volume =
      ∑ j : RealConeIndex κ ι, ∫ x,
        fderiv ℝ U x (EuclideanSpace.single j 1) * φj j x ∂volume := by
    rw [← integral_finsetSum Finset.univ (fun j _ => hint2 j)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with x hx
    by_cases hψx : ψ x = 0
    · have hzero : ∀ j : RealConeIndex κ ι, φj j x = 0 := fun j => by
        simp [φj, hψx]
      simp [hψx, hzero]
    · have hxW : x ∈ W := by
        by_contra hxnot
        exact hψx (image_eq_zero_of_notMem_tsupport (fun hmem => hxnot (hψ.tsupport_subset hmem)))
      have hUdiff : DifferentiableAt ℝ U x :=
        (hU.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by norm_num)
      have hfd : frameD β k U x = fderiv ℝ U x (frameField_m5 β k x) :=
        frameD_eq_dirField_m5 β k hx hUdiff
      rw [hfd]
      have hsum := sum_fderiv_mul_apply (κ := κ) (ι := ι) (fderiv ℝ U x)
        (frameField_m5 β k x)
      have hterm : ∀ j : RealConeIndex κ ι,
          fderiv ℝ U x (EuclideanSpace.single j 1) * φj j x =
            ψ x * (fderiv ℝ U x (EuclideanSpace.single j 1) *
              frameField_m5 β k x j) := by
        intro j
        simp only [φj]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, hsum]
      ring
  have hstep : ∀ j : RealConeIndex κ ι,
      ∫ x, U x * fderiv ℝ (φj j) x (EuclideanSpace.single j 1) ∂volume =
        - ∫ x, fderiv ℝ U x (EuclideanSpace.single j 1) * φj j x ∂volume := by
    intro j
    exact integral_mul_fderiv_eq_neg_of_contDiffOn hW hU (hφj j)
      (EuclideanSpace.single j 1)
  rw [hsum_lhs, hsum_rhs]
  simp_rw [hstep]
  rw [Finset.sum_neg_distrib, neg_neg]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma integral_frameD_frameD_mul_eq_local (β : κ → ConeAngle) (i j : ConeVar κ ι)
    {W : Set (RealConeModel κ ι)} (hW : IsOpen W) (hWreg : W ⊆ regularModel κ ι)
    {U φ : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 2 U W) (hφ : IsTestFn W φ) :
    ∫ y, frameD β i (frameD β j U) y * φ y ∂volume =
      ∫ y, U y * adjFrame β j (adjFrame β i φ) y ∂volume := by
  have hU1 : ContDiffOn ℝ 1 U W := hU.of_le (by norm_num)
  have hUj1 : ContDiffOn ℝ 1 (frameD β j U) W :=
    contDiffOn_frameD_local β j hW hWreg hU
  have hφW : IsTestFn (W) φ := hφ
  have hφi : IsTestFn W (adjFrame β i φ) := by
    have hφ' : IsTestFn (W ∩ regularModel κ ι) φ := hφ.mono (by intro y hy; exact ⟨hy, hWreg hy⟩)
    exact IsTestFn.adjFrame_isTestFn_Ω β i hφ'
  have h1 := integral_frameD_mul_eq_neg_local β i hW hWreg hUj1 hφ
  have h2 := integral_frameD_mul_eq_neg_local β j hW hWreg hU1 hφi
  rw [h1, h2, neg_neg]

lemma isWeakFrameGradOn_of_contDiffOn_local (β : κ → ConeAngle)
    {W : Set (RealConeModel κ ι)} (hW : IsOpen W) (hWreg : W ⊆ regularModel κ ι)
    {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 2 U W) :
    IsWeakFrameGradOn β W U (fun k y => frameD β k U y) := by
  intro k φ hφ
  have hφW : IsTestFn W φ := hφ.mono inter_subset_left
  have hU1 : ContDiffOn ℝ 1 U W := hU.of_le (by norm_num)
  have h := integral_frameD_mul_eq_neg_local β k hW hWreg hU1 hφW
  have hzero1 : ∀ y, y ∉ W → U y * adjFrame β k φ y = 0 := by
    intro y hy
    rw [M2VertexLimit.adjFrame_eq_zero_of_notMem_tsupport (ψ := φ) (y := y) β k ?_]
    · ring
    intro hmem
    exact hy (hφW.tsupport_subset hmem)
  have hzero2 : ∀ y, y ∉ W → frameD β k U y * φ y = 0 := by
    intro y hy
    have hφy : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hy (hφW.tsupport_subset hmem))
    rw [hφy, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun y => U y * adjFrame β k φ y) hzero1,
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun y => frameD β k U y * φ y) hzero2]
  linarith

theorem weakHessianIdentity_local_of_contDiffOn (β : κ → ConeAngle)
    {W : Set (RealConeModel κ ι)} (hW : IsOpen W) (hWreg : W ⊆ regularModel κ ι)
    {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 2 U W) :
    WeakHessianIdentity β W (fun k y => frameD β k U y)
      (fun i j y => frameHessD β i j U y) := by
  intro i j φ hφ
  have hφW : IsTestFn W φ := hφ.mono inter_subset_left
  have hU1 : ContDiffOn ℝ 1 U W := hU.of_le (by norm_num)
  have hUfr : ∀ m : ConeVar κ ι, ContinuousOn (frameD β m U) W := fun m =>
    (contDiffOn_frameD_local β m hW hWreg hU).continuousOn
  have hUfr2 : ContinuousOn (frameD β i (frameD β j U)) W := by
    have h1 : ContDiffOn ℝ 1 (frameD β j U) W := contDiffOn_frameD_local β j hW hWreg hU
    have h2 := contDiffOn_frameD_local β i hW hWreg h1
    exact h2.continuousOn
  have hcφ : ∀ m : ConeVar κ ι,
      ContDiffOn ℝ 1 (fun y : RealConeModel κ ι => frameConnAt β i j m y * φ y) W ∧
      HasCompactSupport (fun y : RealConeModel κ ι => frameConnAt β i j m y * φ y) ∧
      tsupport (fun y : RealConeModel κ ι => frameConnAt β i j m y * φ y) ⊆ W := by
    intro m
    have hconnW : ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => frameConnAt β i j m y) W :=
      (contDiffOn_frameConnAt β i j m).mono hWreg
    have hφinf : ContDiffOn ℝ ∞ φ (regularModel κ ι) := hφ.contDiff.contDiffOn
    have hφinfW : ContDiffOn ℝ ∞ φ W := hφinf.mono hWreg
    have hcd : ContDiffOn ℝ 1 (fun y : RealConeModel κ ι => frameConnAt β i j m y * φ y) W :=
      (hconnW.mul hφinfW).of_le (by simp)
    have hsub : tsupport (fun y : RealConeModel κ ι => frameConnAt β i j m y * φ y) ⊆
        tsupport φ := tsupport_mul_subset_right
    have hcomp : HasCompactSupport (fun y : RealConeModel κ ι => frameConnAt β i j m y * φ y) :=
      IsCompact.of_isClosed_subset hφ.hasCompactSupport.isCompact (isClosed_tsupport _) hsub
    exact ⟨hcd, hcomp, hsub.trans hφW.tsupport_subset⟩
  have hintA : Integrable (fun y : RealConeModel κ ι =>
      frameD β i (frameD β j U) y * φ y) :=
    integrable_mul_of_continuousOn hW hUfr2 hφW.continuous hφW.tsupport_subset hφW.hasCompactSupport
  have hcφTest : ∀ m : ConeVar κ ι,
      IsTestFn W (fun y : RealConeModel κ ι => frameConnAt β i j m y * φ y) := by
    intro m
    have h := IsTestFn.mul_frameConnAt_isTestFn_Ω β i j m hW hφ
    convert h using 1
    funext y; ring
  have hintB : ∀ m : ConeVar κ ι, Integrable (fun y : RealConeModel κ ι =>
      frameD β m U y * (frameConnAt β i j m y * φ y)) := by
    intro m
    exact integrable_mul_of_continuousOn hW (hUfr m) (hcφTest m).continuous
      (hcφTest m).tsupport_subset (hcφTest m).hasCompactSupport
  have hLHS : ∫ y in W, frameHessD β i j U y * φ y ∂volume =
      ∫ y, U y * adjFrame β j (adjFrame β i φ) y ∂volume -
        ∑ m : ConeVar κ ι, ∫ y, frameD β m U y *
          (frameConnAt β i j m y * φ y) ∂volume := by
    have hpt : (fun y : RealConeModel κ ι => frameHessD β i j U y * φ y) =
        fun y => frameD β i (frameD β j U) y * φ y -
          ∑ m : ConeVar κ ι, frameD β m U y * (frameConnAt β i j m y * φ y) := by
      funext y
      change (frameD β i (frameD β j U) y -
        ∑ m : ConeVar κ ι, frameConnAt β i j m y * frameD β m U y) * φ y = _
      rw [sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have hsum : Integrable (fun y : RealConeModel κ ι =>
        ∑ m : ConeVar κ ι, frameD β m U y * (frameConnAt β i j m y * φ y)) :=
      integrable_finsetSum Finset.univ (fun m _ => hintB m)
    -- the set integral over W equals the global integral since φ has support in W
    have hzero : ∀ y, y ∉ W → frameHessD β i j U y * φ y = 0 := by
      intro y hy
      have hgy : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hφW.tsupport_subset h))
      rw [hgy, mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, hpt,
      integral_sub hintA hsum, integral_finsetSum Finset.univ (fun m _ => hintB m)]
    rw [show ∫ y, frameD β i (frameD β j U) y * φ y ∂volume =
        ∫ y, U y * adjFrame β j (adjFrame β i φ) y ∂volume from
      integral_frameD_frameD_mul_eq_local β i j hW hWreg hU hφW]
  have hpair : WeakHessianPairing β W (fun k y => frameD β k U y) i j φ =
      ∫ y, U y * adjFrame β j (adjFrame β i φ) y ∂volume -
        ∑ m : ConeVar κ ι, ∫ y, frameD β m U y *
          (frameConnAt β i j m y * φ y) ∂volume := by
    unfold WeakHessianPairing
    have hφi : IsTestFn W (adjFrame β i φ) :=
      IsTestFn.adjFrame_isTestFn_Ω β i hφ
    have hfirst : ∫ y, frameD β j U y * adjFrame β i φ y ∂volume =
        - ∫ y, U y * adjFrame β j (adjFrame β i φ) y ∂volume :=
      integral_frameD_mul_eq_neg_local β j hW hWreg hU1 hφi
    have hset1 : ∫ y in W, frameD β j U y * adjFrame β i φ y ∂volume =
        ∫ y, frameD β j U y * adjFrame β i φ y ∂volume := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      rw [M2VertexLimit.adjFrame_eq_zero_of_notMem_tsupport (ψ := φ) (y := y) β i ?_]
      · ring
      intro hmem
      exact hy (hφW.tsupport_subset hmem)
    have hset2 : ∫ y in W, φ y * (∑ m : ConeVar κ ι,
          frameConnAt β i j m y * frameD β m U y) ∂volume =
        ∑ m : ConeVar κ ι, ∫ y, frameD β m U y *
          (frameConnAt β i j m y * φ y) ∂volume := by
      have hzero : ∀ y, y ∉ W → φ y * (∑ m : ConeVar κ ι,
            frameConnAt β i j m y * frameD β m U y) = 0 := by
        intro y hy
        have hφy : φ y = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hmem => hy (hφW.tsupport_subset hmem))
        rw [hφy, zero_mul]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      have hpt : (fun y : RealConeModel κ ι =>
          φ y * (∑ m : ConeVar κ ι, frameConnAt β i j m y * frameD β m U y)) =
          fun y => ∑ m : ConeVar κ ι, frameD β m U y * (frameConnAt β i j m y * φ y) := by
        funext y
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      rw [hpt, integral_finsetSum Finset.univ (fun m _ => hintB m)]
    rw [hset1, hset2, hfirst]
    ring
  rw [hpair, hLHS]

end ConicalKahler.IntrinsicHessian

namespace ConicalKahler.IntrinsicHessian

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

lemma frameHessD_eq_frameHess_noSmooth (β : κ → ConeAngle) (i j : ConeVar κ ι)
    {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    frameHessD β i j U y =
      frameHess β i j (fun c => U c.toModel) (polarOf y) := by
  have hc : polarOf y ∈ regularPolar κ ι := polarOf_toModel_mem_regularPolar hy
  unfold frameHessD frameHess
  rw [orthD_orthD_toModel_eq_frameD β i j hc, polarOf_toModel y]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold frameConnAt
  rw [orthD_toModel_eq_frameD β m hc, polarOf_toModel y]

lemma frameHessD_eq_orthHess_of_mem (β : κ → ConeAngle) (i j : ConeVar κ ι)
    {W : Set (RealConeModel κ ι)} (hW : IsOpen W) (hWreg : W ⊆ regularModel κ ι)
    {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 2 U W)
    {y : RealConeModel κ ι} (hy : y ∈ W) :
    frameHessD β i j U y =
      orthHess β i j (fun c => U c.toModel) (polarOf y) := by
  have hyreg : y ∈ regularModel κ ι := hWreg hy
  rw [frameHessD_eq_frameHess_noSmooth β i j hyreg]
  have hc : polarOf y ∈ regularPolar κ ι := polarOf_toModel_mem_regularPolar hyreg
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (hW.mem_nhds hy)
  have hVat : ContDiffAt ℝ 2 (fun c : PolarPoint κ ι => U c.toModel) (polarOf y) := by
    have hy' : ContDiffAt ℝ 2 U ((polarOf y).toModel) := by
      rw [polarOf_toModel y]; exact hUat
    exact hy'.comp (polarOf y) (PolarPoint.contDiff_toModel (n := 2)).contDiffAt
  exact frameHess_eq_orthHess_all β i j hVat hc

theorem weakHessianIdentity_local_of_contDiffOn_orthHess (β : κ → ConeAngle)
    {W : Set (RealConeModel κ ι)} (hW : IsOpen W) (hWreg : W ⊆ regularModel κ ι)
    {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 2 U W) :
    WeakHessianIdentity β W (fun k y => frameD β k U y)
      (fun i j y => orthHess β i j (fun c => U c.toModel) (polarOf y)) := by
  intro i j φ hφ
  have hbase := weakHessianIdentity_local_of_contDiffOn β hW hWreg hU i j φ hφ
  rw [← hbase]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hW.measurableSet] with y hy
  rw [frameHessD_eq_orthHess_of_mem β i j hW hWreg hU hy]

theorem isWeakHessianOn_of_contDiffOn_open_orthHess (β : κ → ConeAngle)
    {W : Set (RealConeModel κ ι)} (hW : IsOpen W) (hWreg : W ⊆ regularModel κ ι)
    {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 2 U W)
    (hU_memLp : MemLp U 2 (volume.restrict W))
    (hDU_memLp : ∀ k : ConeVar κ ι,
      MemLp (fun y : RealConeModel κ ι => frameD β k U y) 2 (volume.restrict W))
    (hH_memLp : ∀ i j : ConeVar κ ι,
      MemLp (fun y : RealConeModel κ ι =>
        orthHess β i j (fun c => U c.toModel) (polarOf y)) 2 (volume.restrict W)) :
    IsWeakHessianOn β W U (fun k y => frameD β k U y)
      (fun i j y => orthHess β i j (fun c => U c.toModel) (polarOf y)) where
  u_memLp := hU_memLp
  weakGrad := isWeakFrameGradOn_of_contDiffOn_local β hW hWreg hU
  du_memLp := hDU_memLp
  hess_memLp := hH_memLp
  pairing := weakHessianIdentity_local_of_contDiffOn_orthHess β hW hWreg hU

/-- **Local classical agreement**: if `H` is a weak Hessian on `Ω` whose weak first derivatives
agree on `W = Ω ∩ regularModel` with the derivatives of a `C²` function `U` (given only on `W`),
then `H` agrees with `orthHess U` almost everywhere on `W`. -/
theorem IsWeakHessianOn.ae_eq_orthHess_of_local_classical (β : κ → ConeAngle)
    {Ω : Set (RealConeModel κ ι)} (hΩ : IsOpen Ω)
    {u : RealConeModel κ ι → ℝ}
    {du : ConeVar κ ι → RealConeModel κ ι → ℝ}
    {H : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hH : IsWeakHessianOn β Ω u du H)
    {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ω ∩ regularModel κ ι))
    (hU_memLp : MemLp U 2 (volume.restrict (Ω ∩ regularModel κ ι)))
    (hDU_memLp : ∀ k : ConeVar κ ι,
      MemLp (fun y : RealConeModel κ ι => frameD β k U y) 2
        (volume.restrict (Ω ∩ regularModel κ ι)))
    (hH_memLp : ∀ i j : ConeVar κ ι,
      MemLp (fun y : RealConeModel κ ι =>
        orthHess β i j (fun c => U c.toModel) (polarOf y)) 2
        (volume.restrict (Ω ∩ regularModel κ ι)))
    (hdu : ∀ k : ConeVar κ ι,
      du k =ᵐ[volume.restrict (Ω ∩ regularModel κ ι)]
        fun y => frameD β k U y) :
    ∀ i j : ConeVar κ ι, H i j =ᵐ[volume.restrict (Ω ∩ regularModel κ ι)]
      fun y => orthHess β i j (fun c => U c.toModel) (polarOf y) := by
  set W : Set (RealConeModel κ ι) := Ω ∩ regularModel κ ι with hWdef
  have hW : IsOpen W := hΩ.inter isOpen_regularModel
  have hHclass : IsWeakHessianOn β W U (fun k y => frameD β k U y)
      (fun i j y => orthHess β i j (fun c => U c.toModel) (polarOf y)) :=
    isWeakHessianOn_of_contDiffOn_open_orthHess β hW inter_subset_right hU
      hU_memLp hDU_memLp hH_memLp
  exact hH.ae_eq_on_open β hHclass hW inter_subset_left subset_rfl inter_subset_right hdu

end ConicalKahler.IntrinsicHessian
