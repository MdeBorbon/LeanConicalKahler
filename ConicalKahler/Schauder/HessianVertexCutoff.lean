module

public import ConicalKahler.Schauder.ProductBochner


set_option autoImplicit false

/-!
# Radial cutoffs at a vertex point (member m4)

Self-contained helpers for the vertex case of `hessianBound_vertex_smooth`.
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M7VertexCutoff

open RealConeModel
open SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- A one-variable smooth cutoff, equal to one on `[0, 1/16]` and supported in `(-1, 1/4)`. -/
lemma m4_exists_psi :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ u, 0 ≤ ψ u) ∧ (∀ u, ψ u ≤ 1) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (1 / 16), ψ u = 1) ∧
      (∀ u, u ∉ Set.Ioo (-1 : ℝ) (1 / 4) → ψ u = 0) ∧
      tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4) := by
  have hK : IsCompact (Set.Icc (0 : ℝ) (1 / 16)) := isCompact_Icc
  have hΩ : IsOpen (Set.Ioo (-1 : ℝ) (1 / 4)) := isOpen_Ioo
  have hKΩ : Set.Icc (0 : ℝ) (1 / 16) ⊆ Set.Ioo (-1 : ℝ) (1 / 4) := by
    intro u hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨ψ, hψ, hrange, hone⟩ := exists_cutoff hK hΩ hKΩ
  refine ⟨ψ, hψ.contDiff, hψ.hasCompactSupport, fun u => (hrange u).1, fun u => (hrange u).2, hone, ?_, hψ.tsupport_subset⟩
  intro u hu
  have hnot : u ∉ tsupport ψ := fun h => hu (hψ.tsupport_subset h)
  exact image_eq_zero_of_notMem_tsupport hnot

/-- The radial cutoff at a vertex point `p` of radius `R`. -/
def m4Cutoff (ψ : ℝ → ℝ) (p : RealConeModel κ ι) (R : ℝ) : RealConeModel κ ι → ℝ :=
  fun y => ψ (‖y - p‖ ^ 2 / R ^ 2)

lemma m4Cutoff_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (p : RealConeModel κ ι) (R : ℝ) :
    ContDiff ℝ ∞ (m4Cutoff ψ p R) := by
  unfold m4Cutoff
  have hq : ContDiff ℝ ∞ (fun y : RealConeModel κ ι => ‖y - p‖ ^ 2) :=
    ((contDiff_id (E := RealConeModel κ ι)).sub contDiff_const).norm_sq ℝ
  have hu : ContDiff ℝ ∞ (fun y : RealConeModel κ ι => ‖y - p‖ ^ 2 / R ^ 2) := by
    simpa [div_eq_mul_inv] using hq.mul (contDiff_const (c := (R ^ 2)⁻¹))
  exact hψ.comp hu

lemma m4Cutoff_eq_one {ψ : ℝ → ℝ}
    (hone : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 16), ψ u = 1)
    {p y : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) (hy : y ∈ ball p (R / 4)) :
    m4Cutoff ψ p R y = 1 := by
  apply hone
  constructor
  · exact div_nonneg (sq_nonneg _) (sq_nonneg R)
  · have hd : ‖y - p‖ < R / 4 := by
      have := Metric.mem_ball.mp hy
      simpa [dist_eq_norm] using this
    have hR2pos : 0 < R ^ 2 := by positivity
    rw [div_le_iff₀ hR2pos]
    have hsq : ‖y - p‖ ^ 2 ≤ (R / 4) ^ 2 := by
      nlinarith [norm_nonneg (y - p), hd, hR]
    have h16 : (R / 4) ^ 2 = R ^ 2 / 16 := by ring
    nlinarith

lemma m4Cutoff_zero_of_notMem {ψ : ℝ → ℝ}
    (hzero : ∀ u, u ∉ Set.Ioo (-1 : ℝ) (1 / 4) → ψ u = 0)
    {p y : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) (hy : y ∉ ball p (R / 2)) :
    m4Cutoff ψ p R y = 0 := by
  apply hzero
  intro hu
  apply hy
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : 0 ≤ ‖y - p‖ ^ 2 / R ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg R)
  have h2 : ‖y - p‖ ^ 2 / R ^ 2 < 1 / 4 := hu.2
  have hR2pos : 0 < R ^ 2 := by positivity
  have hlt : ‖y - p‖ ^ 2 < R ^ 2 / 4 := by
    rw [div_lt_iff₀ hR2pos] at h2
    nlinarith
  have hsq : ‖y - p‖ ^ 2 < (R / 2) ^ 2 := by
    have : (R / 2) ^ 2 = R ^ 2 / 4 := by ring
    nlinarith
  nlinarith [norm_nonneg (y - p), hR]

lemma m4Cutoff_support_subset_closedBall {ψ : ℝ → ℝ}
    (hzero : ∀ u, u ∉ Set.Ioo (-1 : ℝ) (1 / 4) → ψ u = 0)
    {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) :
    Function.support (m4Cutoff ψ p R) ⊆ closedBall p (R / 2) := by
  intro y hy
  by_contra hnot
  have hgt : R / 2 < dist y p := by
    rw [Metric.mem_closedBall] at hnot
    exact lt_of_not_ge hnot
  have hnotball : y ∉ ball p (R / 2) := by
    rw [Metric.mem_ball]; exact not_lt.mpr hgt.le
  exact hy (m4Cutoff_zero_of_notMem hzero hR hnotball)

lemma m4Cutoff_hasCompactSupport {ψ : ℝ → ℝ}
    (hzero : ∀ u, u ∉ Set.Ioo (-1 : ℝ) (1 / 4) → ψ u = 0)
    {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (m4Cutoff ψ p R) := by
  exact HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall p (R / 2)) (m4Cutoff_support_subset_closedBall hzero hR)

/-- Uniform bounds for the first two derivatives of a compactly supported smooth cutoff. -/
lemma m4_psi_deriv_bounds {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ B1 B2 : ℝ, 0 ≤ B1 ∧ 0 ≤ B2 ∧
      ∀ u : ℝ, |deriv ψ u| ≤ B1 ∧ |deriv (deriv ψ) u| ≤ B2 := by
  have h1c : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have h1s : HasCompactSupport (deriv ψ) := hc.deriv
  obtain ⟨B1, hB1⟩ := h1c.bounded_above_of_compact_support h1s
  have hderiv : ContDiff ℝ ∞ (deriv ψ) := by
    simpa using (contDiff_infty_iff_deriv.mp hψ).2
  have h2c : Continuous (deriv (deriv ψ)) := hderiv.continuous_deriv (by simp)
  have h2s : HasCompactSupport (deriv (deriv ψ)) := h1s.deriv
  obtain ⟨B2, hB2⟩ := h2c.bounded_above_of_compact_support h2s
  refine ⟨max B1 0, max B2 0, le_max_right _ _, le_max_right _ _, fun u => ?_⟩
  constructor
  · have h1 : |deriv ψ u| ≤ B1 := by simpa [Real.norm_eq_abs] using hB1 u
    exact h1.trans (le_max_left _ _)
  · have h2 : |deriv (deriv ψ) u| ≤ B2 := by simpa [Real.norm_eq_abs] using hB2 u
    exact h2.trans (le_max_left _ _)

/-- The derivative of the radial cutoff. -/
lemma m4Cutoff_fderiv {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (p : RealConeModel κ ι) (R : ℝ)
    (y v : RealConeModel κ ι) :
    fderiv ℝ (m4Cutoff ψ p R) y v =
      (2 * deriv ψ (‖y - p‖ ^ 2 / R ^ 2) / R ^ 2) * ⟪y - p, v⟫_ℝ := by
  have hsub : HasFDerivAt (fun z : RealConeModel κ ι => z - p)
      (ContinuousLinearMap.id ℝ (RealConeModel κ ι)) y :=
    (hasFDerivAt_id y).sub_const p
  have hq := hsub.norm_sq
  have hq' := hq.const_smul (R ^ 2)⁻¹
  rw [show (R ^ 2)⁻¹ • (fun z : RealConeModel κ ι => ‖z - p‖ ^ 2) =
      (fun z : RealConeModel κ ι => ‖z - p‖ ^ 2 / R ^ 2) by
    funext z; rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]] at hq'
  have hd : HasDerivAt ψ (deriv ψ (‖y - p‖ ^ 2 / R ^ 2)) (‖y - p‖ ^ 2 / R ^ 2) :=
    (hψ (‖y - p‖ ^ 2 / R ^ 2)).hasDerivAt
  have hcomp := hd.comp_hasFDerivAt y hq'
  have hfun : (ψ ∘ fun z : RealConeModel κ ι => ‖z - p‖ ^ 2 / R ^ 2) = m4Cutoff ψ p R := rfl
  rw [hfun] at hcomp
  have hv := congrArg (fun L : RealConeModel κ ι →L[ℝ] ℝ => L v) hcomp.fderiv
  rw [inner_sub_left]
  simpa [innerSL_apply_apply, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hv

/-- Inner products of `y - p` with the frame fields at a vertex `p`. -/
lemma m4_inner_sub_vfX {p y : RealConeModel κ ι} (hp : ∀ a, p.cone a = 0) (a : κ)
    (hy : y ∈ regularModel κ ι) :
    ⟪y - p, vfX a y⟫_ℝ = ‖y.cone a‖ := by
  rw [inner_eq_cone_eucl]
  have hsum2 : (∑ x : ι, (y - p).eucl x * (vfX a y).eucl x) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [eucl_vfX]
  rw [hsum2, add_zero]
  rw [Finset.sum_eq_single a]
  · rw [cone_sub, hp a, sub_zero, cone_vfX_self, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr (hy a)
    field_simp [hr.ne']
  · intro b _ hb
    rw [cone_sub, cone_vfX_of_ne hb, inner_zero_right]
  · intro h
    simp at h

lemma m4_inner_sub_vfY (β : κ → ConeAngle) {p y : RealConeModel κ ι}
    (hp : ∀ a, p.cone a = 0) (a : κ) (hy : y ∈ regularModel κ ι) :
    ⟪y - p, vfY β a y⟫_ℝ = 0 := by
  rw [inner_eq_cone_eucl]
  have hsum2 : (∑ x : ι, (y - p).eucl x * (vfY β a y).eucl x) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [eucl_vfY]
  rw [hsum2, add_zero]
  rw [Finset.sum_eq_single a]
  · rw [cone_sub, hp a, sub_zero, cone_vfY_self, real_inner_smul_right]
    have hin : ⟪y.cone a, Complex.I * y.cone a⟫_ℝ = 0 := by
      simpa [vfR] using inner_cone_rotJ_self a y
    rw [hin, mul_zero]
  · intro b _ hb
    rw [cone_sub, cone_vfY_of_ne β hb, inner_zero_right]
  · intro h
    simp at h

lemma m4_inner_sub_vfS {p y : RealConeModel κ ι} (i : ι) :
    ⟪y - p, vfS (κ := κ) i⟫_ℝ = y.eucl i - p.eucl i := by
  rw [inner_eq_cone_eucl]
  have hsum1 : (∑ a : κ, ⟪(y - p).cone a, (vfS (κ := κ) i).cone a⟫_ℝ) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [cone_vfS]
  rw [hsum1, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [eucl_vfS]
    simp
  · intro j _ hj
    rw [eucl_vfS]
    simp [hj]
  · intro h
    simp at h

/-- First frame derivatives of the radial cutoff. -/
lemma m4Cutoff_frameD_r (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (a : κ) :
    frameD β (.r a) (m4Cutoff ψ p R) y =
      (2 * deriv ψ (‖y - p‖ ^ 2 / R ^ 2) / R ^ 2) * ‖y.cone a‖ := by
  have hdiff : DifferentiableAt ℝ (m4Cutoff ψ p R) y :=
    (m4Cutoff_contDiff hψ p R).differentiable (by simp) y
  rw [frameD_eq_dirField_m5 β (.r a) hy hdiff]
  change fderiv ℝ (m4Cutoff ψ p R) y (vfX a y) = _
  rw [m4Cutoff_fderiv (hψ.differentiable (by simp)) p R y (vfX a y), m4_inner_sub_vfX hp a hy]

lemma m4Cutoff_frameD_theta (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (a : κ) :
    frameD β (.θ a) (m4Cutoff ψ p R) y = 0 := by
  have hdiff : DifferentiableAt ℝ (m4Cutoff ψ p R) y :=
    (m4Cutoff_contDiff hψ p R).differentiable (by simp) y
  rw [frameD_eq_dirField_m5 β (.θ a) hy hdiff]
  change fderiv ℝ (m4Cutoff ψ p R) y (vfY β a y) = 0
  rw [m4Cutoff_fderiv (hψ.differentiable (by simp)) p R y (vfY β a y), m4_inner_sub_vfY β hp a hy, mul_zero]

lemma m4Cutoff_frameD_s (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (i : ι) :
    frameD β (.s i) (m4Cutoff ψ p R) y =
      (2 * deriv ψ (‖y - p‖ ^ 2 / R ^ 2) / R ^ 2) * (y.eucl i - p.eucl i) := by
  have hdiff : DifferentiableAt ℝ (m4Cutoff ψ p R) y :=
    (m4Cutoff_contDiff hψ p R).differentiable (by simp) y
  rw [frameD_eq_dirField_m5 β (.s i) hy hdiff]
  change fderiv ℝ (m4Cutoff ψ p R) y (vfS (κ := κ) i) = _
  rw [m4Cutoff_fderiv (hψ.differentiable (by simp)) p R y (vfS i), m4_inner_sub_vfS i]

/-- The first-derivative coefficient `2 ψ'(‖y-p‖²/R²)/R²` of the radial cutoff. -/
noncomputable def m4Alpha (ψ : ℝ → ℝ) (p : RealConeModel κ ι) (R : ℝ)
    (y : RealConeModel κ ι) : ℝ :=
  2 * deriv ψ (‖y - p‖ ^ 2 / R ^ 2) / R ^ 2

lemma m4Alpha_eq_cutoff_deriv (ψ : ℝ → ℝ) (p : RealConeModel κ ι) (R : ℝ)
    (y : RealConeModel κ ι) :
    m4Alpha ψ p R y = (2 / R ^ 2) * m4Cutoff (deriv ψ) p R y := by
  unfold m4Alpha m4Cutoff
  ring

lemma m4Cutoff_frameD_r_eq_alpha (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (a : κ) :
    frameD β (.r a) (m4Cutoff ψ p R) y = m4Alpha ψ p R y * ‖y.cone a‖ := by
  simpa [m4Alpha] using m4Cutoff_frameD_r β hψ p R hp hy a

lemma m4Cutoff_frameD_s_eq_alpha (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (i : ι) :
    frameD β (.s i) (m4Cutoff ψ p R) y = m4Alpha ψ p R y * (y.eucl i - p.eucl i) := by
  simpa [m4Alpha] using m4Cutoff_frameD_s β hψ p R hp hy i

lemma m4Alpha_fderiv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (p : RealConeModel κ ι)
    (R : ℝ) (y v : RealConeModel κ ι) :
    fderiv ℝ (m4Alpha ψ p R) y v =
      (4 * deriv (deriv ψ) (‖y - p‖ ^ 2 / R ^ 2) / R ^ 4) * ⟪y - p, v⟫_ℝ := by
  have hderiv : ContDiff ℝ ∞ (deriv ψ) := by
    simpa using (contDiff_infty_iff_deriv.mp hψ).2
  have hfun : m4Alpha ψ p R = fun y => (2 / R ^ 2) * m4Cutoff (deriv ψ) p R y := by
    funext y
    exact m4Alpha_eq_cutoff_deriv ψ p R y
  rw [hfun]
  have hdiff : DifferentiableAt ℝ (m4Cutoff (deriv ψ) p R) y :=
    (m4Cutoff_contDiff hderiv p R).differentiable (by simp) y
  rw [fderiv_const_mul hdiff]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [m4Cutoff_fderiv (hderiv.differentiable (by simp)) p R y v]
  field_simp
  ring

lemma m4Alpha_abs_le {ψ : ℝ → ℝ} {B1 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1)
    (hR : 0 < R) (p : RealConeModel κ ι) (y : RealConeModel κ ι) :
    |m4Alpha ψ p R y| ≤ 2 * B1 / R ^ 2 := by
  unfold m4Alpha
  have hR2 : 0 < R ^ 2 := by positivity
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2), abs_of_pos hR2]
  have hd := hB1 (‖y - p‖ ^ 2 / R ^ 2)
  calc 2 * |deriv ψ (‖y - p‖ ^ 2 / R ^ 2)| / R ^ 2
      ≤ 2 * B1 / R ^ 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hR2.le

lemma m4Alpha_dir_norm_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B2 R : ℝ} (hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2) (hB2nn : 0 ≤ B2) (hR : 0 < R)
    (p : RealConeModel κ ι) (y : RealConeModel κ ι)
    (V : RealConeModel κ ι → RealConeModel κ ι) :
    |dir V (m4Alpha ψ p R) y| ≤ (4 * B2 / R ^ 4) * ‖y - p‖ * ‖V y‖ := by
  unfold dir
  rw [m4Alpha_fderiv hψ p R y (V y)]
  have hinner : |⟪y - p, V y⟫_ℝ| ≤ ‖y - p‖ * ‖V y‖ := abs_real_inner_le_norm _ _
  have hcoef : |4 * deriv (deriv ψ) (‖y - p‖ ^ 2 / R ^ 2) / R ^ 4| ≤ 4 * B2 / R ^ 4 := by
    have hR4 : 0 < R ^ 4 := by positivity
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), abs_of_pos hR4]
    have hd := hB2 (‖y - p‖ ^ 2 / R ^ 2)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hR4.le
  rw [abs_mul]
  calc |4 * deriv (deriv ψ) (‖y - p‖ ^ 2 / R ^ 2) / R ^ 4| * |⟪y - p, V y⟫_ℝ|
      ≤ (4 * B2 / R ^ 4) * (‖y - p‖ * ‖V y‖) := by
        have hcoefnn : 0 ≤ 4 * B2 / R ^ 4 := by
          exact div_nonneg (mul_nonneg (by norm_num) hB2nn) (by positivity)
        exact mul_le_mul hcoef hinner (abs_nonneg _) hcoefnn
    _ = (4 * B2 / R ^ 4) * ‖y - p‖ * ‖V y‖ := by ring

lemma m4Alpha_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (p : RealConeModel κ ι) (R : ℝ) :
    ContDiff ℝ ∞ (m4Alpha ψ p R) := by
  have hderiv : ContDiff ℝ ∞ (deriv ψ) := by
    simpa using (contDiff_infty_iff_deriv.mp hψ).2
  have hfun : m4Alpha ψ p R = fun y => (2 / R ^ 2) * m4Cutoff (deriv ψ) p R y := by
    funext y
    exact m4Alpha_eq_cutoff_deriv ψ p R y
  rw [hfun]
  exact contDiff_const.mul (m4Cutoff_contDiff hderiv p R)

lemma m4_deriv_zero_of_ge_quarter {ψ : ℝ → ℝ}
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4)) {u : ℝ} (hu : 1 / 4 ≤ u) :
    deriv ψ u = 0 := by
  apply deriv_of_notMem_tsupport
  intro hmem
  have := hsupp hmem
  linarith [this.2]

lemma m4Alpha_eventually_zero_of_gt {ψ : ℝ → ℝ}
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) {y : RealConeModel κ ι}
    (hy : R / 2 < ‖y - p‖) :
    m4Alpha ψ p R =ᶠ[𝓝 y] 0 := by
  have hu_gt : 1 / 4 < ‖y - p‖ ^ 2 / R ^ 2 := by
    have hR2pos : 0 < R ^ 2 := by positivity
    rw [lt_div_iff₀ hR2pos]
    have hsq : (R / 2) ^ 2 < ‖y - p‖ ^ 2 := by
      nlinarith [norm_nonneg (y - p), hy, hR]
    nlinarith
  have hcontu : ContinuousAt (fun z : RealConeModel κ ι => ‖z - p‖ ^ 2 / R ^ 2) y := by
    fun_prop
  filter_upwards [hcontu.eventually (Ioi_mem_nhds hu_gt)] with z hz
  unfold m4Alpha
  rw [m4_deriv_zero_of_ge_quarter hsupp hz.le]
  simp

/-- Uniform bound for the frame vector fields. -/
noncomputable def m4Kβ (β : κ → ConeAngle) : ℝ :=
  1 + ∑ a : κ, ((β a).beta)⁻¹

lemma m4Kβ_pos (β : κ → ConeAngle) : 0 < m4Kβ β := by
  unfold m4Kβ
  have hnonneg : 0 ≤ ∑ a : κ, ((β a).beta)⁻¹ :=
    Finset.sum_nonneg fun a _ => inv_nonneg.mpr (β a).pos.le
  linarith

lemma m4Kβ_ge_one (β : κ → ConeAngle) : 1 ≤ m4Kβ β := by
  unfold m4Kβ
  have hnonneg : 0 ≤ ∑ a : κ, ((β a).beta)⁻¹ :=
    Finset.sum_nonneg fun a _ => inv_nonneg.mpr (β a).pos.le
  linarith

lemma m4_norm_frameField_le (β : κ → ConeAngle) (k : ConeVar κ ι)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    ‖frameField_m5 β k y‖ ≤ m4Kβ β := by
  have hK1 : (1 : ℝ) ≤ m4Kβ β := m4Kβ_ge_one β
  have hKpos : 0 < m4Kβ β := m4Kβ_pos β
  cases k with
  | r a =>
      simp only [frameField_m5]
      rw [SwarmM2.norm_vfX (hy a)]
      exact hK1
  | θ a =>
      simp only [frameField_m5]
      rw [SwarmM2.norm_vfY β (hy a)]
      unfold m4Kβ
      have hterm : ((β a).beta)⁻¹ ≤ ∑ b : κ, ((β b).beta)⁻¹ :=
        Finset.single_le_sum (f := fun b : κ => ((β b).beta)⁻¹)
          (fun b _ => inv_nonneg.mpr (β b).pos.le) (Finset.mem_univ a)
      linarith
  | s i =>
      simp only [frameField_m5]
      rw [SwarmM2.norm_vfS]
      exact hK1

lemma m4_dir_norm_cone_le (β : κ → ConeAngle) (k : ConeVar κ ι) (b : κ)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |dir (frameField_m5 β k) (fun z : RealConeModel κ ι => ‖z.cone b‖) y| ≤ 1 := by
  cases k with
  | r a =>
      simp only [frameField_m5]
      by_cases hab : a = b
      · subst hab
        rw [dir_r_X a hy, abs_one]
      · have h0 : dir (vfX a) (fun z : RealConeModel κ ι => ‖z.cone b‖) y = 0 := by
          rw [dir_r_eq b hy, SwarmM2.cone_vfX_of_ne (a := a) (b := b) (Ne.symm hab)]
          simp
        rw [h0, abs_zero]
        norm_num
  | θ a =>
      simp only [frameField_m5]
      by_cases hab : a = b
      · subst hab
        rw [dir_r_Y β a hy, abs_zero]
        norm_num
      · have h0 : dir (vfY β a) (fun z : RealConeModel κ ι => ‖z.cone b‖) y = 0 := by
          rw [dir_r_eq b hy, SwarmM2.cone_vfY_of_ne β (a := a) (b := b) (Ne.symm hab)]
          simp
        rw [h0, abs_zero]
        norm_num
  | s i =>
      simp only [frameField_m5]
      rw [dir_r_S β b hy i, abs_zero]
      norm_num

lemma m4_abs_eucl_diff_le_norm (p y : RealConeModel κ ι) (i : ι) :
    |y.eucl i - p.eucl i| ≤ ‖y - p‖ := by
  have hsq := RealConeModel.norm_sq_eq (y - p)
  have hterm : (y - p).eucl i ^ 2 ≤ ‖y - p‖ ^ 2 := by
    rw [hsq]
    have hmem := Finset.mem_univ i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ (y - p).eucl j ^ 2 :=
      fun j _ => sq_nonneg _
    have hsum := Finset.single_le_sum (f := fun j : ι => (y - p).eucl j ^ 2) hnonneg hmem
    have hcone_nonneg : 0 ≤ ∑ a : κ, ‖(y - p).cone a‖ ^ 2 :=
      Finset.sum_nonneg fun a _ => sq_nonneg _
    linarith
  have h := abs_le_of_sq_le_sq hterm (norm_nonneg (y - p))
  rwa [eucl_sub] at h

lemma m4_dir_cone_norm_le_norm_sub (p y : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0)
    (b : κ) : ‖y.cone b‖ ≤ ‖y - p‖ := by
  have h := norm_cone_le (y - p) b
  simpa [cone_sub, hp b, sub_zero] using h

lemma m4_dir_alpha_mul_le (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B1 B2 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1) (hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2)
    (hB1nn : 0 ≤ B1) (hB2nn : 0 ≤ B2) (hR : 0 < R)
    (p : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hdist : ‖y - p‖ ≤ R / 2) (k : ConeVar κ ι)
    {g : RealConeModel κ ι → ℝ} (hgdiff : DifferentiableAt ℝ g y)
    (hgval : |g y| ≤ R / 2) (hdirg : |dir (frameField_m5 β k) g y| ≤ m4Kβ β) :
    |dir (frameField_m5 β k) (fun z => m4Alpha ψ p R z * g z) y| ≤
      (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
  have hαdiff : DifferentiableAt ℝ (m4Alpha ψ p R) y :=
    (m4Alpha_contDiff hψ p R).differentiable (by simp) y
  rw [SwarmM2.dir_mul hαdiff hgdiff]
  have hR2 : 0 < R ^ 2 := by positivity
  have hR4 : 0 < R ^ 4 := by positivity
  have hR0 : 0 ≤ R / 2 := by positivity
  have hα := m4Alpha_abs_le hB1 hR p y
  have hd1 := m4Alpha_dir_norm_bound hψ hB2 hB2nn hR p y (frameField_m5 β k)
  have hfield := m4_norm_frameField_le β k hy
  have hcoefnn : 0 ≤ 4 * B2 / R ^ 4 :=
    div_nonneg (mul_nonneg (by norm_num) hB2nn) hR4.le
  have hαnn : 0 ≤ 2 * B1 / R ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hB1nn) hR2.le
  have hinner : ‖y - p‖ * ‖frameField_m5 β k y‖ ≤ (R / 2) * m4Kβ β :=
    mul_le_mul hdist hfield (norm_nonneg _) hR0
  have hα1 : |m4Alpha ψ p R y| * |dir (frameField_m5 β k) g y| ≤
      (2 * B1 / R ^ 2) * m4Kβ β :=
    mul_le_mul hα hdirg (abs_nonneg _) hαnn
  have h2' : |g y| * |dir (frameField_m5 β k) (m4Alpha ψ p R) y| ≤
      (R / 2) * ((4 * B2 / R ^ 4) * ‖y - p‖ * ‖frameField_m5 β k y‖) :=
    mul_le_mul hgval hd1 (abs_nonneg _) hR0
  have hmid : (R / 2) * ((4 * B2 / R ^ 4) * ‖y - p‖ * ‖frameField_m5 β k y‖) ≤
      B2 * m4Kβ β / R ^ 2 := by
    have hstep : (R / 2) * ((4 * B2 / R ^ 4) * ‖y - p‖ * ‖frameField_m5 β k y‖) =
        ((R / 2) * (4 * B2 / R ^ 4)) * (‖y - p‖ * ‖frameField_m5 β k y‖) := by ring
    rw [hstep]
    have hle : ((R / 2) * (4 * B2 / R ^ 4)) * (‖y - p‖ * ‖frameField_m5 β k y‖) ≤
        ((R / 2) * (4 * B2 / R ^ 4)) * ((R / 2) * m4Kβ β) :=
      mul_le_mul_of_nonneg_left hinner (mul_nonneg hR0 hcoefnn)
    have heq : ((R / 2) * (4 * B2 / R ^ 4)) * ((R / 2) * m4Kβ β) =
        B2 * m4Kβ β / R ^ 2 := by
      field_simp
      ring
    exact hle.trans_eq heq
  calc |m4Alpha ψ p R y * dir (frameField_m5 β k) g y +
        g y * dir (frameField_m5 β k) (m4Alpha ψ p R) y|
      ≤ |m4Alpha ψ p R y * dir (frameField_m5 β k) g y| +
          |g y * dir (frameField_m5 β k) (m4Alpha ψ p R) y| := abs_add_le _ _
    _ = |m4Alpha ψ p R y| * |dir (frameField_m5 β k) g y| +
          |g y| * |dir (frameField_m5 β k) (m4Alpha ψ p R) y| := by
        rw [abs_mul, abs_mul]
    _ ≤ (2 * B1 / R ^ 2) * m4Kβ β +
          (R / 2) * ((4 * B2 / R ^ 4) * ‖y - p‖ * ‖frameField_m5 β k y‖) :=
        add_le_add hα1 h2'
    _ ≤ (2 * B1 / R ^ 2) * m4Kβ β + B2 * m4Kβ β / R ^ 2 := by
        linarith [hmid]
    _ = (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
        field_simp

lemma m4Cutoff_frameDir_theta_eventually_zero (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (a : κ) :
    (fun z => dir (frameField_m5 β (.θ a)) (m4Cutoff ψ p R) z) =ᶠ[𝓝 y] 0 := by
  filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
  have hdiff : DifferentiableAt ℝ (m4Cutoff ψ p R) z :=
    (m4Cutoff_contDiff hψ p R).differentiable (by simp) z
  rw [← frameD_eq_dirField_m5 β (.θ a) hz hdiff]
  exact m4Cutoff_frameD_theta β hψ p R hp hz a

lemma m4Cutoff_frameDir_r_eventually_eq (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (b : κ) :
    (fun z => dir (frameField_m5 β (.r b)) (m4Cutoff ψ p R) z) =ᶠ[𝓝 y]
      fun z => m4Alpha ψ p R z * ‖z.cone b‖ := by
  filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
  have hdiff : DifferentiableAt ℝ (m4Cutoff ψ p R) z :=
    (m4Cutoff_contDiff hψ p R).differentiable (by simp) z
  rw [← frameD_eq_dirField_m5 β (.r b) hz hdiff]
  exact m4Cutoff_frameD_r_eq_alpha β hψ p R hp hz b

lemma m4Cutoff_frameDir_s_eventually_eq (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (i : ι) :
    (fun z => dir (frameField_m5 β (.s i)) (m4Cutoff ψ p R) z) =ᶠ[𝓝 y]
      fun z => m4Alpha ψ p R z * (z.eucl i - p.eucl i) := by
  filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
  have hdiff : DifferentiableAt ℝ (m4Cutoff ψ p R) z :=
    (m4Cutoff_contDiff hψ p R).differentiable (by simp) z
  rw [← frameD_eq_dirField_m5 β (.s i) hz hdiff]
  exact m4Cutoff_frameD_s_eq_alpha β hψ p R hp hz i

lemma m4_differentiableAt_eucl (i : ι) (y : RealConeModel κ ι) :
    DifferentiableAt ℝ (fun z : RealConeModel κ ι => z.eucl i) y := by
  change DifferentiableAt ℝ (fun z : RealConeModel κ ι =>
    EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i) z) y
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i)).differentiableAt

lemma m4_dir_eucl_sub_const (β : κ → ConeAngle) (k : ConeVar κ ι) (p y : RealConeModel κ ι)
    (i : ι) :
    dir (frameField_m5 β k) (fun z : RealConeModel κ ι => z.eucl i - p.eucl i) y =
      (frameField_m5 β k y).eucl i := by
  unfold dir
  have hL : (fun z : RealConeModel κ ι => z.eucl i - p.eucl i) =
      fun z => (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i) z) - p.eucl i := rfl
  rw [hL]
  have hlin : HasFDerivAt
      (fun z : RealConeModel κ ι => EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i) z)
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i)).hasFDerivAt
  rw [(hlin.sub_const (p.eucl i)).fderiv]
  rfl

lemma m4_abs_eucl_field_le (β : κ → ConeAngle) (k : ConeVar κ ι)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (i : ι) :
    |(frameField_m5 β k y).eucl i| ≤ m4Kβ β := by
  have hcoord : |(frameField_m5 β k y).eucl i| ≤ ‖frameField_m5 β k y‖ := by
    have hsq := RealConeModel.norm_sq_eq (frameField_m5 β k y)
    have hterm : (frameField_m5 β k y).eucl i ^ 2 ≤ ‖frameField_m5 β k y‖ ^ 2 := by
      rw [hsq]
      have hsum := Finset.single_le_sum (f := fun j : ι => (frameField_m5 β k y).eucl j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hcone_nonneg : 0 ≤ ∑ a : κ, ‖(frameField_m5 β k y).cone a‖ ^ 2 :=
        Finset.sum_nonneg fun a _ => sq_nonneg _
      linarith
    exact abs_le_of_sq_le_sq hterm (norm_nonneg _)
  exact hcoord.trans (m4_norm_frameField_le β k hy)

lemma m4Cutoff_frameD_nested_r_le (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B1 B2 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1) (hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2)
    (hB1nn : 0 ≤ B1) (hB2nn : 0 ≤ B2) (hR : 0 < R)
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    (p : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (b : κ) (k : ConeVar κ ι) :
    |frameD β k (frameD β (.r b) (m4Cutoff ψ p R)) y| ≤
      (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
  have hη2 : ContDiffOn ℝ 2 (m4Cutoff ψ p R) (regularModel κ ι) :=
    (m4Cutoff_contDiff hψ p R).contDiffOn.of_le (by simp)
  rw [frameD_nested_eq_dir_m5 β k (.r b) hη2 hy]
  have hev := m4Cutoff_frameDir_r_eventually_eq β hψ p R hp hy b
  rw [SwarmM2.dir_congr_eventually (V := frameField_m5 β k) hev]
  by_cases hdist : ‖y - p‖ ≤ R / 2
  · have hgd : DifferentiableAt ℝ (fun z : RealConeModel κ ι => ‖z.cone b‖) y :=
      differentiableAt_r b hy
    have hgval : |‖y.cone b‖| ≤ R / 2 := by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact (m4_dir_cone_norm_le_norm_sub p y hp b).trans hdist
    have hdirg : |dir (frameField_m5 β k) (fun z : RealConeModel κ ι => ‖z.cone b‖) y| ≤
        m4Kβ β := (m4_dir_norm_cone_le β k b hy).trans (m4Kβ_ge_one β)
    exact m4_dir_alpha_mul_le β hψ hB1 hB2 hB1nn hB2nn hR p hp hy hdist k hgd hgval hdirg
  · have hgt : R / 2 < ‖y - p‖ := lt_of_not_ge hdist
    have hz := m4Alpha_eventually_zero_of_gt hsupp hR hgt
    have hevz : (fun z : RealConeModel κ ι => m4Alpha ψ p R z * ‖z.cone b‖) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hz] with z hz
      simp [hz]
    rw [SwarmM2.dir_congr_eventually (V := frameField_m5 β k) hevz, SwarmM2.dir_zero]
    have hCnn : 0 ≤ (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
      have hK : 0 ≤ m4Kβ β := (m4Kβ_pos β).le
      have hnum : 0 ≤ 2 * B1 + B2 := by linarith
      exact div_nonneg (mul_nonneg hnum hK) (by positivity)
    simpa using hCnn

lemma m4Cutoff_frameD_nested_s_le (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B1 B2 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1) (hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2)
    (hB1nn : 0 ≤ B1) (hB2nn : 0 ≤ B2) (hR : 0 < R)
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    (p : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (i : ι) (k : ConeVar κ ι) :
    |frameD β k (frameD β (.s i) (m4Cutoff ψ p R)) y| ≤
      (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
  have hη2 : ContDiffOn ℝ 2 (m4Cutoff ψ p R) (regularModel κ ι) :=
    (m4Cutoff_contDiff hψ p R).contDiffOn.of_le (by simp)
  rw [frameD_nested_eq_dir_m5 β k (.s i) hη2 hy]
  have hev := m4Cutoff_frameDir_s_eventually_eq β hψ p R hp hy i
  rw [SwarmM2.dir_congr_eventually (V := frameField_m5 β k) hev]
  by_cases hdist : ‖y - p‖ ≤ R / 2
  · have hgd : DifferentiableAt ℝ (fun z : RealConeModel κ ι => z.eucl i - p.eucl i) y :=
      (m4_differentiableAt_eucl i y).sub_const (p.eucl i)
    have hgval : |y.eucl i - p.eucl i| ≤ R / 2 :=
      (m4_abs_eucl_diff_le_norm p y i).trans hdist
    have hdirg : |dir (frameField_m5 β k) (fun z : RealConeModel κ ι => z.eucl i - p.eucl i) y| ≤
        m4Kβ β := by
      rw [m4_dir_eucl_sub_const β k p y i]
      exact m4_abs_eucl_field_le β k hy i
    exact m4_dir_alpha_mul_le β hψ hB1 hB2 hB1nn hB2nn hR p hp hy hdist k hgd hgval hdirg
  · have hgt : R / 2 < ‖y - p‖ := lt_of_not_ge hdist
    have hz := m4Alpha_eventually_zero_of_gt hsupp hR hgt
    have hevz : (fun z : RealConeModel κ ι => m4Alpha ψ p R z * (z.eucl i - p.eucl i)) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hz] with z hz
      simp [hz]
    rw [SwarmM2.dir_congr_eventually (V := frameField_m5 β k) hevz, SwarmM2.dir_zero]
    have hCnn : 0 ≤ (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
      have hK : 0 ≤ m4Kβ β := (m4Kβ_pos β).le
      have hnum : 0 ≤ 2 * B1 + B2 := by linarith
      exact div_nonneg (mul_nonneg hnum hK) (by positivity)
    simpa using hCnn

lemma m4Cutoff_frameD_nested_theta_eq_zero (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (a : κ) (k : ConeVar κ ι) :
    frameD β k (frameD β (.θ a) (m4Cutoff ψ p R)) y = 0 := by
  have hη2 : ContDiffOn ℝ 2 (m4Cutoff ψ p R) (regularModel κ ι) :=
    (m4Cutoff_contDiff hψ p R).contDiffOn.of_le (by simp)
  rw [frameD_nested_eq_dir_m5 β k (.θ a) hη2 hy]
  have hev := m4Cutoff_frameDir_theta_eventually_zero β hψ p R hp hy a
  rw [SwarmM2.dir_congr_eventually (V := frameField_m5 β k) hev, SwarmM2.dir_zero]

lemma m4Cutoff_eval_le (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B1 B2 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1) (hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2)
    (hB1nn : 0 ≤ B1) (hB2nn : 0 ≤ B2) (hR : 0 < R)
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    (p : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (D : D2Op β ι) :
    |D.eval (m4Cutoff ψ p R) y| ≤ 2 * ((2 * B1 + B2) * m4Kβ β / R ^ 2) := by
  set C0 : ℝ := (2 * B1 + B2) * m4Kβ β / R ^ 2 with hC0
  have hK : 0 ≤ m4Kβ β := (m4Kβ_pos β).le
  have hnum : 0 ≤ 2 * B1 + B2 := by linarith
  have hC0nn : 0 ≤ C0 := by
    rw [hC0]; exact div_nonneg (mul_nonneg hnum hK) (by positivity)
  have hη2 : ContDiffOn ℝ 2 (m4Cutoff ψ p R) (regularModel κ ι) :=
    (m4Cutoff_contDiff hψ p R).contDiffOn.of_le (by simp)
  have hbase : ∀ k l : ConeVar κ ι,
      |frameD β k (frameD β l (m4Cutoff ψ p R)) y| ≤ C0 := by
    intro k l
    cases l with
    | r b => exact m4Cutoff_frameD_nested_r_le β hψ hB1 hB2 hB1nn hB2nn hR hsupp p hp hy b k
    | s i => exact m4Cutoff_frameD_nested_s_le β hψ hB1 hB2 hB1nn hB2nn hR hsupp p hp hy i k
    | θ a =>
        rw [m4Cutoff_frameD_nested_theta_eq_zero β hψ p R hp hy a k, abs_zero]
        exact hC0nn
  have hαle : |m4Alpha ψ p R y| ≤ C0 := by
    have hα := m4Alpha_abs_le hB1 hR p y
    have hK1 := m4Kβ_ge_one β
    have hR2 : 0 < R ^ 2 := by positivity
    have hnum2 : 2 * B1 ≤ (2 * B1 + B2) * m4Kβ β := by
      have := mul_le_mul_of_nonneg_left hK1 (by linarith : 0 ≤ 2 * B1 + B2)
      linarith
    calc |m4Alpha ψ p R y| ≤ 2 * B1 / R ^ 2 := hα
      _ ≤ ((2 * B1 + B2) * m4Kβ β) / R ^ 2 := div_le_div_of_nonneg_right hnum2 hR2.le
      _ = C0 := by rw [hC0]
  have hβle : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  cases D with
  | ss i j =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.1 i j]
    exact (hbase (.s i) (.s j)).trans (by linarith)
  | rs a i =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.1 a i]
    exact (hbase (.r a) (.s i)).trans (by linarith)
  | θs a i =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.1 a i]
    have hβ1 : (β a).beta ≤ 1 := hβle a
    calc |(β a).beta * frameD β (.θ a) (frameD β (.s i) (m4Cutoff ψ p R)) y|
        = |(β a).beta| * |frameD β (.θ a) (frameD β (.s i) (m4Cutoff ψ p R)) y| := by
          rw [abs_mul]
      _ ≤ 1 * C0 := by
          exact mul_le_mul (by rw [abs_of_pos (β a).pos]; exact hβ1) (hbase (.θ a) (.s i))
            (abs_nonneg _) (by norm_num)
      _ = C0 := one_mul _
      _ ≤ 2 * C0 := by linarith
  | rr a b hab =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.1 a b hab]
    exact (hbase (.r a) (.r b)).trans (by linarith)
  | θθ a b hab =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.2.1 a b hab]
    have hβa := hβle a
    have hβb := hβle b
    have hprod : |(β a).beta * (β b).beta| ≤ 1 := by
      rw [abs_of_pos (mul_pos (β a).pos (β b).pos)]
      exact mul_le_one₀ hβa (β b).pos.le hβb
    calc |(β a).beta * (β b).beta *
          frameD β (.θ a) (frameD β (.θ b) (m4Cutoff ψ p R)) y|
        = |(β a).beta * (β b).beta| *
          |frameD β (.θ a) (frameD β (.θ b) (m4Cutoff ψ p R)) y| := by rw [abs_mul]
      _ ≤ 1 * C0 := by
          exact mul_le_mul hprod (hbase (.θ a) (.θ b)) (abs_nonneg _) (by norm_num)
      _ = C0 := one_mul _
      _ ≤ 2 * C0 := by linarith
  | rθ a b hab =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.2.2.1 a b hab]
    have hβ1 : (β b).beta ≤ 1 := hβle b
    calc |(β b).beta * frameD β (.r a) (frameD β (.θ b) (m4Cutoff ψ p R)) y|
        = |(β b).beta| * |frameD β (.r a) (frameD β (.θ b) (m4Cutoff ψ p R)) y| := by
          rw [abs_mul]
      _ ≤ 1 * C0 := by
          exact mul_le_mul (by rw [abs_of_pos (β b).pos]; exact hβ1) (hbase (.r a) (.θ b))
            (abs_nonneg _) (by norm_num)
      _ = C0 := one_mul _
      _ ≤ 2 * C0 := by linarith
  | lap a =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.2.2.2.1 a]
    have h1 := hbase (.r a) (.r a)
    have h2 := m4Cutoff_frameD_r_eq_alpha β hψ p R hp hy a
    have h3zero : frameD β (.θ a) (frameD β (.θ a) (m4Cutoff ψ p R)) y = 0 :=
      m4Cutoff_frameD_nested_theta_eq_zero β hψ p R hp hy a (.θ a)
    have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr (hy a)
    have hmid : ‖y.cone a‖⁻¹ * frameD β (.r a) (m4Cutoff ψ p R) y = m4Alpha ψ p R y := by
      rw [h2]; field_simp [hr.ne']
    have hsum : |frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y +
          ‖y.cone a‖⁻¹ * frameD β (.r a) (m4Cutoff ψ p R) y +
          frameD β (.θ a) (frameD β (.θ a) (m4Cutoff ψ p R)) y| ≤
        |frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y| +
        |m4Alpha ψ p R y| := by
      have ht1 := abs_add_le
        (frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y +
          ‖y.cone a‖⁻¹ * frameD β (.r a) (m4Cutoff ψ p R) y)
        (frameD β (.θ a) (frameD β (.θ a) (m4Cutoff ψ p R)) y)
      have ht2 := abs_add_le
        (frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y)
        (‖y.cone a‖⁻¹ * frameD β (.r a) (m4Cutoff ψ p R) y)
      rw [h3zero, add_zero]
      calc |frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y +
            ‖y.cone a‖⁻¹ * frameD β (.r a) (m4Cutoff ψ p R) y|
          ≤ |frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y| +
              |‖y.cone a‖⁻¹ * frameD β (.r a) (m4Cutoff ψ p R) y| := ht2
        _ = |frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y| +
              |m4Alpha ψ p R y| := by rw [hmid]
    have hlap : |frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y| +
        |m4Alpha ψ p R y| ≤ 2 * C0 := by
      linarith [h1, hαle]
    exact hsum.trans hlap
  | rrPure a ha =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.2.2.2.2.1 a ha]
    exact (hbase (.r a) (.r a)).trans (by linarith)
  | θθPure a ha =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.2.2.2.2.2.1 a ha]
    have hβ1 := hβle a
    have hβsq : |(β a).beta ^ 2| ≤ 1 := by
      rw [abs_of_pos (sq_pos_of_pos (β a).pos)]
      exact pow_le_one₀ (β a).pos.le hβ1
    calc |(β a).beta ^ 2 *
          frameD β (.θ a) (frameD β (.θ a) (m4Cutoff ψ p R)) y|
        = |(β a).beta ^ 2| *
          |frameD β (.θ a) (frameD β (.θ a) (m4Cutoff ψ p R)) y| := by rw [abs_mul]
      _ ≤ 1 * C0 := by
          exact mul_le_mul hβsq (hbase (.θ a) (.θ a)) (abs_nonneg _) (by norm_num)
      _ = C0 := one_mul _
      _ ≤ 2 * C0 := by linarith
  | rθPure a ha =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.2.2.2.2.2.2 a ha]
    have h1 : frameD β (.r a) (frameD β (.θ a) (m4Cutoff ψ p R)) y = 0 :=
      m4Cutoff_frameD_nested_theta_eq_zero β hψ p R hp hy a (.r a)
    have h2 : frameD β (.θ a) (m4Cutoff ψ p R) y = 0 :=
      m4Cutoff_frameD_theta β hψ p R hp hy a
    rw [h1, h2, mul_zero, add_zero, mul_zero, abs_zero]
    linarith

lemma m4Cutoff_abs_le_one {ψ : ℝ → ℝ} (h0 : ∀ u, 0 ≤ ψ u) (h1 : ∀ u, ψ u ≤ 1)
    (p : RealConeModel κ ι) (R : ℝ) (y : RealConeModel κ ι) :
    |m4Cutoff ψ p R y| ≤ 1 := by
  unfold m4Cutoff
  rw [abs_of_nonneg (h0 _)]
  exact h1 _

lemma m4Cutoff_frameD_first_le (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B1 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1) (hB1nn : 0 ≤ B1) (hR : 0 < R)
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    (p : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (k : ConeVar κ ι) :
    |frameD β k (m4Cutoff ψ p R) y| ≤ B1 / R := by
  have hα := m4Alpha_abs_le hB1 hR p y
  have hαnn : 0 ≤ 2 * B1 / R ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hB1nn) (by positivity)
  have hval : B1 / R * 1 = B1 / R := mul_one _
  have hr_le : ∀ b : κ, |‖y.cone b‖| ≤ R / 2 ∨ frameD β (.r b) (m4Cutoff ψ p R) y = 0 := by
    intro b
    by_cases hdist : ‖y - p‖ ≤ R / 2
    · left
      rw [abs_of_nonneg (norm_nonneg _)]
      exact (m4_dir_cone_norm_le_norm_sub p y hp b).trans hdist
    · right
      have hgt : R / 2 < ‖y - p‖ := lt_of_not_ge hdist
      have hu_gt : 1 / 4 < ‖y - p‖ ^ 2 / R ^ 2 := by
        have hR2pos : 0 < R ^ 2 := by positivity
        rw [lt_div_iff₀ hR2pos]
        have hsq : (R / 2) ^ 2 < ‖y - p‖ ^ 2 := by
          nlinarith [norm_nonneg (y - p), hgt, hR]
        nlinarith
      rw [m4Cutoff_frameD_r_eq_alpha β hψ p R hp hy b]
      have hz : m4Alpha ψ p R y = 0 := by
        unfold m4Alpha
        rw [m4_deriv_zero_of_ge_quarter hsupp hu_gt.le]
        simp
      rw [hz, zero_mul]
  have hs_le : ∀ i : ι, |(y.eucl i - p.eucl i)| ≤ R / 2 ∨
      frameD β (.s i) (m4Cutoff ψ p R) y = 0 := by
    intro i
    by_cases hdist : ‖y - p‖ ≤ R / 2
    · left
      exact (m4_abs_eucl_diff_le_norm p y i).trans hdist
    · right
      have hgt : R / 2 < ‖y - p‖ := lt_of_not_ge hdist
      have hu_gt : 1 / 4 < ‖y - p‖ ^ 2 / R ^ 2 := by
        have hR2pos : 0 < R ^ 2 := by positivity
        rw [lt_div_iff₀ hR2pos]
        have hsq : (R / 2) ^ 2 < ‖y - p‖ ^ 2 := by
          nlinarith [norm_nonneg (y - p), hgt, hR]
        nlinarith
      rw [m4Cutoff_frameD_s_eq_alpha β hψ p R hp hy i]
      have hz : m4Alpha ψ p R y = 0 := by
        unfold m4Alpha
        rw [m4_deriv_zero_of_ge_quarter hsupp hu_gt.le]
        simp
      rw [hz, zero_mul]
  cases k with
  | r b =>
      rw [m4Cutoff_frameD_r_eq_alpha β hψ p R hp hy b]
      rcases hr_le b with hv | hv
      · rw [abs_mul]
        calc |m4Alpha ψ p R y| * |‖y.cone b‖|
            ≤ (2 * B1 / R ^ 2) * (R / 2) :=
              mul_le_mul hα hv (abs_nonneg _) hαnn
          _ = B1 / R := by field_simp
      · rw [← m4Cutoff_frameD_r_eq_alpha β hψ p R hp hy b, hv, abs_zero]
        exact div_nonneg hB1nn hR.le
  | θ a =>
      rw [m4Cutoff_frameD_theta β hψ p R hp hy a, abs_zero]
      exact div_nonneg hB1nn hR.le
  | s i =>
      rw [m4Cutoff_frameD_s_eq_alpha β hψ p R hp hy i]
      rcases hs_le i with hv | hv
      · rw [abs_mul]
        calc |m4Alpha ψ p R y| * |y.eucl i - p.eucl i|
            ≤ (2 * B1 / R ^ 2) * (R / 2) :=
              mul_le_mul hα hv (abs_nonneg _) hαnn
          _ = B1 / R := by field_simp
      · rw [← m4Cutoff_frameD_s_eq_alpha β hψ p R hp hy i, hv, abs_zero]
        exact div_nonneg hB1nn hR.le

lemma m4_frameD_first_le (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU2 : ContDiffOn ℝ 2 U (regularModel κ ι)) {M1 : ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hU1 : ‖fderiv ℝ U y‖ ≤ M1) (k : ConeVar κ ι) :
    |frameD β k U y| ≤ m4Kβ β * M1 := by
  have hdiff : DifferentiableAt ℝ U y :=
    (hU2.contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
  rw [frameD_eq_dirField_m5 β k hy hdiff]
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

lemma m4_frameD_mul (β : κ → ConeAngle) {η U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hη : DifferentiableAt ℝ η y)
    (hU : DifferentiableAt ℝ U y) (k : ConeVar κ ι) :
    frameD β k (fun z => η z * U z) y =
      η y * frameD β k U y + U y * frameD β k η y := by
  have hdiff : DifferentiableAt ℝ (fun z => η z * U z) y := hη.mul hU
  rw [frameD_eq_dirField_m5 β k hy hdiff]
  change dir (frameField_m5 β k) (fun z => η z * U z) y = _
  rw [SwarmM2.dir_mul hη hU]
  have hη' : frameD β k η y = dir (frameField_m5 β k) η y := by
    rw [frameD_eq_dirField_m5 β k hy hη]
  have hU' : frameD β k U y = dir (frameField_m5 β k) U y := by
    rw [frameD_eq_dirField_m5 β k hy hU]
  rw [hη', hU']

lemma m4_frameD_frameD_mul (β : κ → ConeAngle) {η U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hη : ContDiffOn ℝ 2 η (regularModel κ ι)) (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (k l : ConeVar κ ι) :
    frameD β k (frameD β l (fun z => η z * U z)) y =
      η y * frameD β k (frameD β l U) y +
      frameD β l U y * frameD β k η y +
      U y * frameD β k (frameD β l η) y +
      frameD β l η y * frameD β k U y := by
  have hηU : ContDiffOn ℝ 2 (fun z => η z * U z) (regularModel κ ι) := hη.mul hU
  rw [frameD_nested_eq_dir_m5 β k l hηU hy]
  have hηd : ∀ z ∈ regularModel κ ι, DifferentiableAt ℝ η z := fun z hz =>
    (hη.contDiffAt (isOpen_regularModel.mem_nhds hz)).differentiableAt (by norm_num)
  have hUd : ∀ z ∈ regularModel κ ι, DifferentiableAt ℝ U z := fun z hz =>
    (hU.contDiffAt (isOpen_regularModel.mem_nhds hz)).differentiableAt (by norm_num)
  have hev : (fun z => dir (frameField_m5 β l) (fun z => η z * U z) z) =ᶠ[𝓝 y]
      fun z => η z * dir (frameField_m5 β l) U z +
        U z * dir (frameField_m5 β l) η z := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    exact SwarmM2.dir_mul (hηd z hz) (hUd z hz)
  rw [SwarmM2.dir_congr_eventually (V := frameField_m5 β k) hev]
  have hηy := hηd y hy
  have hUy := hUd y hy
  have hdirlU : DifferentiableAt ℝ (fun z => dir (frameField_m5 β l) U z) y := by
    have h := differentiableAt_frameDirFun_m5 β l hU hy
    have hfun : frameDirFun_m5 β l U = fun z => dir (frameField_m5 β l) U z := by
      funext z; exact frameDirFun_eq_dir_m5 β l U z
    rwa [hfun] at h
  have hdirlη : DifferentiableAt ℝ (fun z => dir (frameField_m5 β l) η z) y := by
    have h := differentiableAt_frameDirFun_m5 β l hη hy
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
      frameD β k (frameD β l U) y := (frameD_nested_eq_dir_m5 β k l hU hy).symm
  have hηη : dir (frameField_m5 β k) (dir (frameField_m5 β l) η) y =
      frameD β k (frameD β l η) y := (frameD_nested_eq_dir_m5 β k l hη hy).symm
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

lemma m4_four_abs_le {A B C D M2 X Y : ℝ}
    (hA : |A| ≤ M2) (hB : |B| ≤ X) (hC : |C| ≤ Y) (hD : |D| ≤ X)
    (hM2nn : 0 ≤ M2) (hXnn : 0 ≤ X) (hYnn : 0 ≤ Y) :
    |A + B + C + D| ≤ M2 + Y + 2 * X := by
  have hABC := abs_add_le (A + B + C) D
  have hAB := abs_add_le (A + B) C
  have hA' := abs_add_le A B
  linarith [hABC, hAB, hA', hA, hB, hC, hD]

lemma m4_nested_coeff_bound (β : κ → ConeAngle) {E U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hE2 : ContDiffOn ℝ 2 E (regularModel κ ι))
    (hU2 : ContDiffOn ℝ 2 U (regularModel κ ι))
    (k l : ConeVar κ ι) (c : ℝ) (hc : |c| ≤ 1)
    {M0 M1 M2 C0 D1 : ℝ} (hM0nn : 0 ≤ M0) (hM1nn : 0 ≤ M1) (hM2nn : 0 ≤ M2)
    (hC0nn : 0 ≤ C0) (hD1nn : 0 ≤ D1)
    (hE0 : |E y| ≤ 1) (hU0 : |U y| ≤ M0) (hU1 : ‖fderiv ℝ U y‖ ≤ M1)
    (hE1 : ∀ k : ConeVar κ ι, |frameD β k E y| ≤ D1)
    (hHU : |c * frameD β k (frameD β l U) y| ≤ M2)
    (hHE : |frameD β k (frameD β l E) y| ≤ C0) :
    |c * frameD β k (frameD β l (fun z => E z * U z)) y| ≤
      M2 + C0 * M0 + 2 * D1 * (m4Kβ β * M1) := by
  have hmul := m4_frameD_frameD_mul β hy hE2 hU2 k l
  have hEq : c * frameD β k (frameD β l (fun z => E z * U z)) y =
      E y * (c * frameD β k (frameD β l U) y) +
      (c * frameD β l U y) * frameD β k E y +
      (c * U y) * frameD β k (frameD β l E) y +
      (c * frameD β l E y) * frameD β k U y := by
    rw [hmul]
    ring
  rw [hEq]
  have hU1b := m4_frameD_first_le β hU2 hy hU1 l
  have hUk := m4_frameD_first_le β hU2 hy hU1 k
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

end ConicalKahler.Sobolev.M7VertexCutoff
