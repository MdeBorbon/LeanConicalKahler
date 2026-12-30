module

public import Mathlib.Analysis.Calculus.Rademacher
public import CalabiYau.Analysis.Sobolev.Tools.Convolution
public import CalabiYau.Analysis.Sobolev.Tools.Mollification.WeakDerivative
public import ConicalKahler.Sobolev.Capacity
public import ConicalKahler.Sobolev.ConeApprox
public import ConicalKahler.Sobolev.Scaling

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Function InnerProductSpace
open scoped ContDiff ENNReal NNReal BigOperators

namespace ConicalKahler.Sobolev.M6ConeBallRatio2

open RealConeModel

/-- The gradient and the continuous-linear derivative have the same norm. -/
theorem norm_gradient_eq_norm_fderiv_general {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (η : E → ℝ) (q : E) :
    ‖gradient η q‖ = ‖fderiv ℝ η q‖ :=
  (toDual ℝ E).symm.norm_map _

section MetricCutoff

variable {X : Type*} [PseudoMetricSpace X]

/-- A cutoff defined directly from the distance in a pseudo-metric space. -/
noncomputable def metricConeCutoff (p : X) (r R : ℝ) (x : X) : ℝ :=
  Real.smoothTransition ((R - dist x p) / (R - r))

@[simp] lemma metricConeCutoff_apply (p : X) (r R : ℝ) (x : X) :
    metricConeCutoff p r R x = Real.smoothTransition ((R - dist x p) / (R - r)) := rfl

lemma metricConeCutoff_nonneg (p : X) (r R : ℝ) (x : X) :
    0 ≤ metricConeCutoff p r R x :=
  Real.smoothTransition.nonneg _

lemma metricConeCutoff_le_one (p : X) (r R : ℝ) (x : X) :
    metricConeCutoff p r R x ≤ 1 :=
  Real.smoothTransition.le_one _

lemma metricConeCutoff_eq_one_of_dist_le {p : X} {r R : ℝ} (hrR : r < R)
    {x : X} (hx : dist x p ≤ r) : metricConeCutoff p r R x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hRr : 0 < R - r := sub_pos.mpr hrR
  rw [le_div_iff₀ hRr, one_mul]
  linarith

lemma metricConeCutoff_eq_zero_of_dist_ge {p : X} {r R : ℝ} (hrR : r < R)
    {x : X} (hx : R ≤ dist x p) : metricConeCutoff p r R x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hrR.le)

lemma metricConeCutoff_support {p : X} {r R : ℝ} (hrR : r < R) :
    Function.support (metricConeCutoff p r R) = Metric.ball p R := by
  ext x
  simp only [Function.mem_support, Metric.mem_ball]
  constructor
  · intro hx
    by_contra h
    push Not at h
    exact hx (metricConeCutoff_eq_zero_of_dist_ge hrR h)
  · intro hx
    have hpos : 0 < (R - dist x p) / (R - r) :=
      div_pos (sub_pos.mpr hx) (sub_pos.mpr hrR)
    simpa [metricConeCutoff] using (Real.smoothTransition.pos_of_pos hpos).ne'

lemma metricConeCutoff_tsupport_subset {p : X} {r R : ℝ} (hrR : r < R) :
    tsupport (metricConeCutoff p r R) ⊆ Metric.closedBall p R := by
  rw [tsupport, metricConeCutoff_support hrR]
  exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall

/-- A bound on the derivative of the smooth step gives a global Lipschitz
bound for the smooth step itself. -/
lemma lipschitzWith_smoothTransition {C : ℝ}
    (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C) :
    LipschitzWith (Real.toNNReal C) Real.smoothTransition := by
  have hC0 : 0 ≤ C := (abs_nonneg (deriv Real.smoothTransition 0)).trans (hC 0)
  apply lipschitzWith_of_nnnorm_deriv_le (𝕜 := ℝ)
    ((show ContDiff ℝ (∞ : ℕ∞ω) Real.smoothTransition from
      Real.smoothTransition.contDiff).differentiable (by simp))
  intro x
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hC0]
  exact hC x

lemma dist_smoothTransition_le {C : ℝ}
    (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C) (a b : ℝ) :
    dist (Real.smoothTransition a) (Real.smoothTransition b) ≤ C * dist a b := by
  have hC0 : 0 ≤ C := (abs_nonneg (deriv Real.smoothTransition 0)).trans (hC 0)
  have h := (lipschitzWith_smoothTransition hC).dist_le_mul a b
  simpa [Real.coe_toNNReal _ hC0] using h

/-- The distance-based cutoff is Lipschitz with the optimal radial scaling
`C / (R - r)`; no distance-comparison constant enters this statement. -/
lemma lipschitzWith_metricConeCutoff {p : X} {r R : ℝ} (hrR : r < R)
    {C : ℝ} (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C) :
    LipschitzWith (Real.toNNReal (C / (R - r))) (metricConeCutoff p r R) := by
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hC0 : 0 ≤ C := (abs_nonneg (deriv Real.smoothTransition 0)).trans (hC 0)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (div_nonneg hC0 hRr.le)]
  have hdist : dist ((R - dist x p) / (R - r)) ((R - dist y p) / (R - r)) =
      dist (dist x p) (dist y p) / (R - r) := by
    simp only [Real.dist_eq]
    rw [show (R - dist x p) / (R - r) - (R - dist y p) / (R - r) =
      (-(dist x p - dist y p)) / (R - r) by ring]
    rw [abs_div, abs_neg, abs_of_pos hRr]
  calc
    dist (metricConeCutoff p r R x) (metricConeCutoff p r R y)
        ≤ C * dist ((R - dist x p) / (R - r)) ((R - dist y p) / (R - r)) :=
      dist_smoothTransition_le hC _ _
    _ = C * (dist (dist x p) (dist y p) / (R - r)) := by rw [hdist]
    _ ≤ C * (dist x y / (R - r)) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      apply div_le_div_of_nonneg_right _ hRr.le
      simpa using (LipschitzWith.dist_left p).dist_le_mul x y
    _ = C / (R - r) * dist x y := by ring

lemma continuous_metricConeCutoff {p : X} {r R : ℝ} (hrR : r < R)
    {C : ℝ} (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C) :
    Continuous (metricConeCutoff p r R) :=
  (lipschitzWith_metricConeCutoff hrR hC).continuous

/-- Existence form with the universal derivative bound from `Capacity`. -/
theorem exists_lipschitzWith_metricConeCutoff {p : X} {r R : ℝ} (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      LipschitzWith (Real.toNNReal (C / (R - r))) (metricConeCutoff p r R) := by
  obtain ⟨C, hC0, hC⟩ := ConicalKahler.Sobolev.exists_bound_deriv_smoothTransition
  exact ⟨C, hC0, lipschitzWith_metricConeCutoff hrR hC⟩

end MetricCutoff

section CoordinateMetricCutoff

variable {d : ℕ} {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The closed product-cone ball in the coordinates numbered by `e`, matching
`ConeApprox.coneBall` for open balls. -/
def closedConeBall (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (ρ : ℝ) : Set 𝔼 :=
  {x | dist (ConeProduct.mk ((coordIso e).symm x) : ConeProduct β ι)
        (ConeProduct.mk p : ConeProduct β ι) ≤ ρ}

lemma coneBall_subset_closedConeBall (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (ρ : ℝ) : coneBall β e p ρ ⊆ closedConeBall β e p ρ := by
  rintro _ ⟨q, hq, rfl⟩
  change dist (ConeProduct.mk ((coordIso e).symm (coordIso e q)) : ConeProduct β ι)
    (ConeProduct.mk p : ConeProduct β ι) ≤ ρ
  rw [(coordIso e).symm_apply_apply]
  exact Metric.ball_subset_closedBall hq

lemma closedConeBall_subset_closedBall (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (ρ : ℝ) :
    closedConeBall β e p ρ ⊆ Metric.closedBall (coordIso e p) (ρ / ConeProduct.lowerConst β) := by
  intro x hx
  change dist (ConeProduct.mk ((coordIso e).symm x) : ConeProduct β ι)
    (ConeProduct.mk p : ConeProduct β ι) ≤ ρ at hx
  rw [Metric.mem_closedBall, ← (coordIso e).symm.dist_map x (coordIso e p),
    (coordIso e).symm_apply_apply, dist_eq_norm]
  apply (le_div_iff₀ (ConeProduct.lowerConst_pos β)).2
  simpa [mul_comm] using (ConeProduct.dist_bounds_uniform (β := β)
    ((coordIso e).symm x) p).1.trans hx

lemma isClosed_closedConeBall (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (ρ : ℝ) : IsClosed (closedConeBall β e p ρ) := by
  have hcont : Continuous fun x : 𝔼 =>
      (ConeProduct.mk ((coordIso e).symm x) : ConeProduct β ι) :=
    (ConeProduct.homeomorph β ι).continuous.comp (coordIso e).symm.continuous
  have h := isClosed_le (f := fun x : 𝔼 =>
      dist (ConeProduct.mk ((coordIso e).symm x) : ConeProduct β ι)
        (ConeProduct.mk p : ConeProduct β ι))
    (g := fun _ : 𝔼 => ρ) (hcont.dist continuous_const) continuous_const
  simpa [closedConeBall] using h

lemma isCompact_closedConeBall (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (ρ : ℝ) : IsCompact (closedConeBall β e p ρ) := by
  refine (isCompact_closedBall (x := coordIso e p)
    (r := ρ / ConeProduct.lowerConst β)).of_isClosed_subset
    (isClosed_closedConeBall β e p ρ) ?_
  exact closedConeBall_subset_closedBall β e p ρ

/-- The distance-based cutoff transported to the `coneCoeff` coordinate space. -/
noncomputable def coneMetricCutoff (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (r R : ℝ) : 𝔼 → ℝ :=
  fun x => metricConeCutoff (ConeProduct.mk p : ConeProduct β ι) r R
    (ConeProduct.mk ((coordIso e).symm x))

lemma coneMetricCutoff_nonneg (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (r R : ℝ) (x : 𝔼) : 0 ≤ coneMetricCutoff β e p r R x :=
  metricConeCutoff_nonneg _ _ _ _

lemma coneMetricCutoff_le_one (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (r R : ℝ) (x : 𝔼) : coneMetricCutoff β e p r R x ≤ 1 :=
  metricConeCutoff_le_one _ _ _ _

lemma coneMetricCutoff_eq_one_of_mem_closedConeBall
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (p : RealConeModel κ ι)
    {r R : ℝ} (hrR : r < R) {x : 𝔼} (hx : x ∈ closedConeBall β e p r) :
    coneMetricCutoff β e p r R x = 1 := by
  apply metricConeCutoff_eq_one_of_dist_le hrR
  simpa [closedConeBall, Metric.mem_closedBall] using hx

lemma coneMetricCutoff_eq_zero_of_notMem_closedConeBall
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (p : RealConeModel κ ι)
    {r R : ℝ} (hrR : r < R) {x : 𝔼} (hx : x ∉ closedConeBall β e p R) :
    coneMetricCutoff β e p r R x = 0 := by
  apply metricConeCutoff_eq_zero_of_dist_ge hrR
  have hlt : R < dist (ConeProduct.mk ((coordIso e).symm x) : ConeProduct β ι)
      (ConeProduct.mk p : ConeProduct β ι) := by
    simpa [closedConeBall, not_le] using hx
  exact hlt.le

lemma coneMetricCutoff_support (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) {r R : ℝ} (hrR : r < R) :
    Function.support (coneMetricCutoff β e p r R) = coneBall β e p R := by
  ext x
  constructor
  · intro hx
    have hx' : ConeProduct.mk ((coordIso e).symm x) ∈
        Function.support (metricConeCutoff (ConeProduct.mk p : ConeProduct β ι) r R) := hx
    rw [metricConeCutoff_support hrR] at hx'
    exact ⟨(coordIso e).symm x, hx', (coordIso e).apply_symm_apply x⟩
  · rintro ⟨q, hq, rfl⟩
    have hq' : ConeProduct.mk q ∈
        Function.support (metricConeCutoff (ConeProduct.mk p : ConeProduct β ι) r R) := by
      rwa [metricConeCutoff_support hrR]
    simpa [coneMetricCutoff, (coordIso e).symm_apply_apply] using hq'

lemma coneMetricCutoff_tsupport_subset (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) {r R : ℝ} (hrR : r < R) :
    tsupport (coneMetricCutoff β e p r R) ⊆ closedConeBall β e p R := by
  rw [tsupport, coneMetricCutoff_support β e p hrR]
  exact closure_minimal (coneBall_subset_closedConeBall β e p R)
    (isClosed_closedConeBall β e p R)

lemma hasCompactSupport_coneMetricCutoff (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) {r R : ℝ} (hrR : r < R) :
    HasCompactSupport (coneMetricCutoff β e p r R) := by
  rw [HasCompactSupport]
  exact (isCompact_closedConeBall β e p R).of_isClosed_subset (isClosed_tsupport _)
    (coneMetricCutoff_tsupport_subset β e p hrR)

lemma lipschitzWith_coneMetricCutoff (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) {r R : ℝ} (hrR : r < R)
    {C : ℝ} (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C) :
    LipschitzWith (Real.toNNReal (C / (R - r)) * Real.toNNReal (ConeProduct.upperConst β))
      (coneMetricCutoff β e p r R) := by
  have h1 : LipschitzWith (Real.toNNReal (C / (R - r)))
      (metricConeCutoff (ConeProduct.mk p : ConeProduct β ι) r R) :=
    lipschitzWith_metricConeCutoff hrR hC
  have h2 : LipschitzWith (Real.toNNReal (ConeProduct.upperConst β))
      (fun x : 𝔼 => (ConeProduct.mk ((coordIso e).symm x) : ConeProduct β ι)) := by
    have h := (ConeProduct.lipschitzWith_mk (β := β) (ι := ι)).comp (coordIso e).symm.lipschitz
    simpa only [Function.comp_def, mul_one] using h
  exact h1.comp h2

lemma continuous_coneMetricCutoff (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) {r R : ℝ} (hrR : r < R)
    {C : ℝ} (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C) :
    Continuous (coneMetricCutoff β e p r R) :=
  (lipschitzWith_coneMetricCutoff β e p hrR hC).continuous

end CoordinateMetricCutoff


section BodyCutoffApprox

variable {d : ℕ} [NeZero d]

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The almost-everywhere derivative of a globally Lipschitz function is a
weak partial derivative on every domain.  The proof is integration by parts
for Lipschitz functions from Mathlib's Rademacher development. -/
theorem hasWeakPartialDeriv_of_lipschitzWith {K : ℝ≥0} {η : 𝔼 → ℝ}
    (hη : LipschitzWith K η) (i : Fin d) (Ω : Set 𝔼) :
    Sobolev.Euclidean.HasWeakPartialDeriv i
      (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) η Ω := by
  apply Sobolev.Euclidean.HasWeakPartialDeriv.restrict (Set.subset_univ Ω)
  intro φ hφ_smooth hφ_compact _
  let v : 𝔼 := EuclideanSpace.single i 1
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, LipschitzWith D φ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hφ_compact hφ_smooth (by simp)
  have key := hη.integral_lineDeriv_mul_eq (μ := volume) hD hφ_compact v
  have hηline : (fun x => lineDeriv ℝ η x v) =ᵐ[volume]
      (fun x => fderiv ℝ η x v) := by
    filter_upwards [hη.ae_differentiableAt] with x hx
    exact hx.lineDeriv_eq_fderiv
  have hηline' : (fun x => lineDeriv ℝ η x v * φ x) =ᵐ[volume]
      (fun x => fderiv ℝ η x v * φ x) := by
    filter_upwards [hηline] with x hx
    rw [hx]
  rw [integral_congr_ae hηline'] at key
  have hφline : ∀ x, lineDeriv ℝ φ x (-v) = -fderiv ℝ φ x v := by
    intro x
    rw [(hφ_smooth.differentiable (by simp) x).lineDeriv_eq_fderiv]
    simp
  simp_rw [hφline, neg_mul, integral_neg] at key
  simp only [Measure.restrict_univ]
  change (∫ x, η x * fderiv ℝ φ x v) = -∫ x, fderiv ℝ η x v * φ x
  calc
    (∫ x, η x * fderiv ℝ φ x v) = ∫ x, fderiv ℝ φ x v * η x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => mul_comm _ _
    _ = -∫ x, fderiv ℝ η x v * φ x := by linarith

/-- A compactly supported Lipschitz function and each canonical derivative
component are in `L²` on an arbitrary domain. -/
theorem memLp_of_lipschitzWith {K : ℝ≥0} {η : 𝔼 → ℝ}
    (hη : LipschitzWith K η) (hη_compact : HasCompactSupport η) (Ω : Set 𝔼) :
    MemLp η 2 (volume.restrict Ω) ∧
      ∀ i : Fin d, MemLp (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) 2
        (volume.restrict Ω) := by
  constructor
  · exact (hη.continuous.memLp_of_hasCompactSupport hη_compact).restrict Ω
  · intro i
    apply MemLp.restrict
    apply HasCompactSupport.memLp_of_bound (hη_compact.fderiv_apply (𝕜 := ℝ) _)
      (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable
      (K * ‖EuclideanSpace.single i (1 : ℝ)‖)
    exact Filter.Eventually.of_forall fun x => by
      calc
        ‖fderiv ℝ η x (EuclideanSpace.single i 1)‖ ≤ ‖fderiv ℝ η x‖ *
            ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * ‖EuclideanSpace.single i (1 : ℝ)‖ := by
          gcongr
          exact norm_fderiv_le_of_lipschitz ℝ hη

/-- Canonical `W^{1,2}` membership of a compactly supported Lipschitz
function, with weak gradient given by `fderiv`. -/
theorem memW1p_of_lipschitzWith {K : ℝ≥0} {η : 𝔼 → ℝ}
    (hη : LipschitzWith K η) (hη_compact : HasCompactSupport η) (Ω : Set 𝔼) :
    Sobolev.Euclidean.MemW1p 2 η Ω := by
  obtain ⟨hηLp, hdLp⟩ := memLp_of_lipschitzWith hη hη_compact Ω
  refine ⟨hηLp, fun i => ⟨fun x => fderiv ℝ η x (EuclideanSpace.single i 1),
    hdLp i, hasWeakPartialDeriv_of_lipschitzWith hη i Ω⟩⟩

/-- The normalized mollifier integral of the norm is one. -/
theorem integral_norm_mollifierEps {ε : ℝ} (hε : 0 < ε) :
    ∫ x, ‖Sobolev.mollifierEps (d := d) hε x‖ = 1 := by
  calc
    (∫ x, ‖Sobolev.mollifierEps (d := d) hε x‖) =
        ∫ x, Sobolev.mollifierEps (d := d) hε x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Sobolev.mollifierEps_nonneg hε x)]
    _ = 1 := Sobolev.mollifierEps_integral_eq_one hε

/-- Mollification preserves a global Lipschitz bound. -/
theorem lipschitzWith_mollifyEps {K : ℝ≥0} {η : 𝔼 → ℝ}
    (hη : LipschitzWith K η) (hη_compact : HasCompactSupport η)
    {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith K (Sobolev.mollifyEps (d := d) hε η) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hη' : ∀ a b, ‖η a - η b‖ ≤ (K : ℝ) * ‖a - b‖ := by
    intro a b
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hη.dist_le_mul a b
  have h := Sobolev.convolution_lipschitz_with
    (f := Sobolev.mollifierEps (d := d) hε) (η := η)
    (Sobolev.mollifierEps_integrable hε) hη.continuous hη_compact hη' x y
  rw [integral_norm_mollifierEps hε] at h
  simpa only [Sobolev.mollifyEps, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs,
    mul_one] using h

/-- Mollification preserves a pointwise norm bound. -/
theorem norm_mollifyEps_le {q : 𝔼 → ℝ} (hq_meas : AEStronglyMeasurable q volume)
    {M : ℝ} (hqM : ∀ x, ‖q x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) (x : 𝔼) :
    ‖Sobolev.mollifyEps (d := d) hε q x‖ ≤ M := by
  have h := Sobolev.convolution_sup_le_holder
    (f := Sobolev.mollifierEps (d := d) hε) (η := q)
    (Sobolev.mollifierEps_integrable hε) hq_meas hqM x
  rw [integral_norm_mollifierEps hε, mul_one] at h
  exact h

/-- Support of a mollifier is contained in the `ε`-cthickening of the
original support. -/
theorem tsupport_mollifyEps_subset {η : 𝔼 → ℝ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (Sobolev.mollifyEps (d := d) hε η) ⊆
      Metric.cthickening ε (tsupport η) := by
  apply closure_minimal _ Metric.isClosed_cthickening
  have hs := support_convolution_subset
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (f := Sobolev.mollifierEps (d := d) hε) (g := η)
  apply hs.trans
  intro x hx
  rcases Set.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
  have ha' : a ∈ Metric.closedBall (0 : 𝔼) ε :=
    Sobolev.mollifierEps_support_subset_closedBall_eps hε ha
  have hb' : b ∈ tsupport η := subset_tsupport η hb
  refine Metric.mem_cthickening_of_dist_le (x := a + b) (y := b)
    (δ := ε) (tsupport η) hb' ?_
  simpa [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm,
    add_left_comm, add_assoc] using ha'

/-- A mollifier of a compactly supported function has compact support. -/
theorem hasCompactSupport_mollifyEps {η : 𝔼 → ℝ}
    (hη_compact : HasCompactSupport η) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (Sobolev.mollifyEps (d := d) hε η) := by
  apply HasCompactSupport.intro' (K := Metric.cthickening ε (tsupport η))
    (hη_compact.isCompact.cthickening (r := ε)) Metric.isClosed_cthickening
  intro x hx
  by_contra hne
  exact hx (tsupport_mollifyEps_subset hε (subset_tsupport _ (mem_support.mpr hne)))

/-- Coordinatewise convergence of derivatives gives convergence of gradients
in a finite-dimensional Euclidean space.  No differentiability of the limit
is required. -/
theorem tendsto_gradient_of_tendsto_fderiv_apply {φ : ℕ → 𝔼 → ℝ} {η : 𝔼 → ℝ}
    (x : 𝔼) (h : ∀ i : Fin d, Tendsto
      (fun n => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)) atTop
      (𝓝 (fderiv ℝ η x (EuclideanSpace.single i 1)))) :
    Tendsto (fun n => gradient (φ n) x) atTop (𝓝 (gradient η x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : ∀ i : Fin d, Tendsto (fun n =>
      ‖(gradient (φ n) x - gradient η x).ofLp i‖ ^ 2) atTop (𝓝 0) := by
    intro i
    have hi := ((h i).sub_const (fderiv ℝ η x (EuclideanSpace.single i 1))).norm.pow 2
    simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, PiLp.sub_apply, gradient_apply_single] using hi
  have hs := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hc i
  simpa only [EuclideanSpace.norm_eq, Finset.sum_const_zero, Real.sqrt_zero] using hs.sqrt

/-- Dominated convergence for the square of a mollified, bounded locally
integrable function, weighted by a fixed integrable function. -/
theorem tendsto_setIntegral_mollifyEps_sq_mul {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {q w : 𝔼 → ℝ} {Ω : Set 𝔼} (hq_local : LocallyIntegrable q volume)
    (hq_meas : AEStronglyMeasurable q volume) {M : ℝ} (hqM : ∀ x, ‖q x‖ ≤ M)
    (hw : Integrable w (volume.restrict Ω)) :
    Tendsto (fun n => ∫ x in Ω,
      (Sobolev.mollifyEps (d := d) (hε_pos n) q x) ^ 2 * w x) atTop
      (𝓝 (∫ x in Ω, q x ^ 2 * w x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => M ^ 2 * ‖w x‖)
  · filter_upwards with n
    exact ((Sobolev.mollifyEps_continuous (d := d) (hε_pos n) hq_local).pow 2).aestronglyMeasurable.mul
      hw.aestronglyMeasurable
  · filter_upwards with n
    filter_upwards with x
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_mollifyEps_le hq_meas hqM (hε_pos n) x) 2)
      (norm_nonneg _)
  · exact hw.norm.const_mul (M ^ 2)
  · filter_upwards [ae_restrict_of_ae
      (Sobolev.ae_tendsto_mollifyEps_of_locallyIntegrable hε_pos hε_lim hq_local)] with x hx
    exact (hx.pow 2).mul_const (w x)

/-- The gradients of the mollifiers converge almost everywhere to the
canonical gradient of the Lipschitz limit. -/
theorem ae_tendsto_gradient_mollifyEps {K : ℝ≥0} {η : 𝔼 → ℝ}
    (hη : LipschitzWith K η) (hη_compact : HasCompactSupport η)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (Ω : Set 𝔼) :
    ∀ᵐ x ∂(volume.restrict Ω), Tendsto
      (fun n => gradient (Sobolev.mollifyEps (d := d) (hε_pos n) η) x) atTop
      (𝓝 (gradient η x)) := by
  have hη_local : LocallyIntegrable η volume := hη.continuous.locallyIntegrable
  have hdLp : ∀ i : Fin d, MemLp
      (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) 2 volume := by
    intro i
    simpa only [Measure.restrict_univ] using
      (memLp_of_lipschitzWith hη hη_compact Set.univ).2 i
  have hd_local : ∀ i : Fin d, LocallyIntegrable
      (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) volume := fun i =>
    (hdLp i).locallyIntegrable (by norm_num)
  have hall : ∀ᵐ x ∂volume, ∀ i : Fin d, Tendsto
      (fun n => Sobolev.mollifyEps (d := d) (hε_pos n)
        (fun y => fderiv ℝ η y (EuclideanSpace.single i 1)) x) atTop
      (𝓝 (fderiv ℝ η x (EuclideanSpace.single i 1))) :=
    ae_all_iff.mpr fun i =>
      Sobolev.ae_tendsto_mollifyEps_of_locallyIntegrable hε_pos hε_lim (hd_local i)
  filter_upwards [ae_restrict_of_ae hall] with x hx
  apply tendsto_gradient_of_tendsto_fderiv_apply x
  intro i
  have hderiv (n : ℕ) (y : 𝔼) :
      fderiv ℝ (Sobolev.mollifyEps (d := d) (hε_pos n) η) y
          (EuclideanSpace.single i 1) =
        Sobolev.mollifyEps (d := d) (hε_pos n)
          (fun z => fderiv ℝ η z (EuclideanSpace.single i 1)) y :=
    Sobolev.mollifyEps_partial_eq_mollifyEps_weakPartial (hε_pos n) hη_local
      (hasWeakPartialDeriv_of_lipschitzWith hη i Set.univ) y
  simp_rw [hderiv]
  exact hx i

/-- Dominated convergence for the squared gradient of mollifiers of a
compactly supported Lipschitz function, with a fixed integrable weight. -/
theorem tendsto_setIntegral_gradient_mollifyEps_sq_mul {K : ℝ≥0} {η : 𝔼 → ℝ}
    (hη : LipschitzWith K η) (hη_compact : HasCompactSupport η)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {w : 𝔼 → ℝ} {Ω : Set 𝔼} (hw : Integrable w (volume.restrict Ω)) :
    Tendsto (fun n => ∫ x in Ω,
      ‖gradient (Sobolev.mollifyEps (d := d) (hε_pos n) η) x‖ ^ 2 * w x) atTop
      (𝓝 (∫ x in Ω, ‖gradient η x‖ ^ 2 * w x)) := by
  have hη_local : LocallyIntegrable η volume := hη.continuous.locallyIntegrable
  have hdLp : ∀ i : Fin d, MemLp
      (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) 2 volume := by
    intro i
    simpa only [Measure.restrict_univ] using
      (memLp_of_lipschitzWith hη hη_compact Set.univ).2 i
  have hd_local : ∀ i : Fin d, LocallyIntegrable
      (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) volume := fun i =>
    (hdLp i).locallyIntegrable (by norm_num)
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => (K : ℝ) ^ 2 * ‖w x‖)
  · filter_upwards with n
    have hsmooth := Sobolev.mollifyEps_contDiff (d := d) (hε_pos n) hη_local
    have hcont : Continuous (fun x =>
        ‖gradient (Sobolev.mollifyEps (d := d) (hε_pos n) η) x‖ ^ 2) := by
      simp_rw [norm_gradient_eq_norm_fderiv_general]
      exact (hsmooth.continuous_fderiv (by simp)).norm.pow 2
    exact hcont.aestronglyMeasurable.mul hw.aestronglyMeasurable
  · filter_upwards with n
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), norm_gradient_eq_norm_fderiv_general]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _)
        (norm_fderiv_le_of_lipschitz ℝ
          (lipschitzWith_mollifyEps hη hη_compact (hε_pos n))) 2)
      (norm_nonneg _)
  · exact hw.norm.const_mul ((K : ℝ) ^ 2)
  · have hae : ∀ᵐ x ∂(volume.restrict Ω), ∀ i : Fin d, Tendsto
        (fun n => fderiv ℝ (Sobolev.mollifyEps (d := d) (hε_pos n) η) x
          (EuclideanSpace.single i 1)) atTop
        (𝓝 (fderiv ℝ η x (EuclideanSpace.single i 1))) := by
      have hall : ∀ᵐ x ∂volume, ∀ i : Fin d, Tendsto
          (fun n => Sobolev.mollifyEps (d := d) (hε_pos n)
            (fun y => fderiv ℝ η y (EuclideanSpace.single i 1)) x) atTop
          (𝓝 (fderiv ℝ η x (EuclideanSpace.single i 1))) :=
        ae_all_iff.mpr fun i =>
          Sobolev.ae_tendsto_mollifyEps_of_locallyIntegrable hε_pos hε_lim (hd_local i)
      filter_upwards [ae_restrict_of_ae hall] with x hx
      intro i
      have hderiv (n : ℕ) (y : 𝔼) :
          fderiv ℝ (Sobolev.mollifyEps (d := d) (hε_pos n) η) y
              (EuclideanSpace.single i 1) =
            Sobolev.mollifyEps (d := d) (hε_pos n)
              (fun z => fderiv ℝ η z (EuclideanSpace.single i 1)) y :=
        Sobolev.mollifyEps_partial_eq_mollifyEps_weakPartial (hε_pos n) hη_local
          (hasWeakPartialDeriv_of_lipschitzWith hη i Set.univ) y
      simp_rw [hderiv]
      exact hx i
    filter_upwards [hae] with x hx
    exact ((tendsto_gradient_of_tendsto_fderiv_apply x hx).norm.pow 2).mul_const (w x)

/-- Caccioppoli with the value and gradient weights split into separate
integrals, convenient for passing to a limit. -/
theorem caccioppoli_norm_split (c : CoeffField 𝔼 volume) {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) {f : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω}
    (hv : c.IsWeakSolution f v) {η : 𝔼 → ℝ} (hη : IsTestFn Ω η) :
    c.lam * ∫ x in Ω, η x ^ 2 * ‖v.snd x‖ ^ 2 ≤
      (∫ x in Ω, η x ^ 2 * f x ^ 2) + (∫ x in Ω, η x ^ 2 * v.fst x ^ 2) +
        (4 * c.Λ) * ∫ x in Ω, ‖gradient η x‖ ^ 2 * v.fst x ^ 2 := by
  have h := caccioppoli_norm c hΩ hv hη
  obtain ⟨M, -, hM, hMg⟩ := exists_bound_testFn hη
  have hu := Lp.memLp v.fst
  have hηc := hη.continuous
  have hgc := hη.continuous_gradient
  have hη2 : ∀ x, η x ^ 2 ≤ M ^ 2 := fun x => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  have hg2 : ∀ x, ‖gradient η x‖ ^ 2 ≤ M ^ 2 := fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (hMg x) 2
  have Iu2 : Integrable (fun x => η x ^ 2 * v.fst x ^ 2) (volume.restrict Ω) := by
    refine Integrable.mono' (hu.integrable_sq.const_mul (M ^ 2))
      ((hηc.pow 2).aestronglyMeasurable.mul (hu.aestronglyMeasurable.pow 2))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hη2 x) (sq_nonneg _)
  have Ig2 : Integrable (fun x => ‖gradient η x‖ ^ 2 * v.fst x ^ 2)
      (volume.restrict Ω) := by
    refine Integrable.mono' (hu.integrable_sq.const_mul (M ^ 2))
      ((hgc.norm.pow 2).aestronglyMeasurable.mul (hu.aestronglyMeasurable.pow 2))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hg2 x) (sq_nonneg _)
  have hsplit : ∫ x in Ω, (η x ^ 2 + 4 * c.Λ * ‖gradient η x‖ ^ 2) * v.fst x ^ 2 =
      (∫ x in Ω, η x ^ 2 * v.fst x ^ 2) +
        4 * c.Λ * ∫ x in Ω, ‖gradient η x‖ ^ 2 * v.fst x ^ 2 := by
    rw [← integral_const_mul, ← integral_add Iu2 (Ig2.const_mul _)]
    congr 1
    funext x
    ring
  rw [hsplit] at h
  linarith

/-- **Caccioppoli for a compactly supported Lipschitz cutoff.**  The
canonical almost-everywhere gradient is used on the right.  Mollifiers are
smooth test functions on `Ω`, have the same Lipschitz bound, and all weighted
integrals converge by dominated convergence. -/
theorem caccioppoli_norm_of_lipschitzWith (c : CoeffField 𝔼 volume)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : Lp ℝ 2 (volume.restrict Ω)}
    {v : L2Pair volume Ω} (hv : c.IsWeakSolution f v)
    {K : ℝ≥0} {η : 𝔼 → ℝ} (hη : LipschitzWith K η)
    (hη_compact : HasCompactSupport η) {δ : ℝ}
    (hδsub : Metric.cthickening δ (tsupport η) ⊆ Ω)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hεδ : ∀ n, ε n ≤ δ) :
    c.lam * ∫ x in Ω, η x ^ 2 * ‖v.snd x‖ ^ 2 ≤
      (∫ x in Ω, η x ^ 2 * f x ^ 2) + (∫ x in Ω, η x ^ 2 * v.fst x ^ 2) +
        (4 * c.Λ) * ∫ x in Ω, ‖gradient η x‖ ^ 2 * v.fst x ^ 2 := by
  have hη_local : LocallyIntegrable η volume := hη.continuous.locallyIntegrable
  have hη_meas : AEStronglyMeasurable η volume := hη.continuous.aestronglyMeasurable
  obtain ⟨M, -, hηM⟩ := Sobolev.exists_norm_bound_of_continuous_compactSupport
    hη.continuous hη_compact
  have hφtest : ∀ n, IsTestFn Ω (Sobolev.mollifyEps (d := d) (hε_pos n) η) := by
    intro n
    refine ⟨Sobolev.mollifyEps_contDiff (d := d) (hε_pos n) hη_local,
      hasCompactSupport_mollifyEps hη_compact (hε_pos n), ?_⟩
    exact (tsupport_mollifyEps_subset (hε_pos n)).trans
      ((Metric.cthickening_mono (hεδ n) (tsupport η)).trans hδsub)
  have hleft := tendsto_setIntegral_mollifyEps_sq_mul (q := η)
    (w := fun x => ‖v.snd x‖ ^ 2) hε_pos hε_lim hη_local hη_meas hηM
    (Lp.memLp v.snd).norm.integrable_sq
  have hforce := tendsto_setIntegral_mollifyEps_sq_mul (q := η)
    (w := fun x => f x ^ 2) hε_pos hε_lim hη_local hη_meas hηM
    (Lp.memLp f).integrable_sq
  have hvalue := tendsto_setIntegral_mollifyEps_sq_mul (q := η)
    (w := fun x => v.fst x ^ 2) hε_pos hε_lim hη_local hη_meas hηM
    (Lp.memLp v.fst).integrable_sq
  have hgrad := tendsto_setIntegral_gradient_mollifyEps_sq_mul hη hη_compact
    hε_pos hε_lim (Lp.memLp v.fst).integrable_sq
  let L : ℕ → ℝ := fun n => c.lam * ∫ x in Ω,
    (Sobolev.mollifyEps (d := d) (hε_pos n) η x) ^ 2 * ‖v.snd x‖ ^ 2
  let R : ℕ → ℝ := fun n =>
    (∫ x in Ω, (Sobolev.mollifyEps (d := d) (hε_pos n) η x) ^ 2 * f x ^ 2) +
    (∫ x in Ω, (Sobolev.mollifyEps (d := d) (hε_pos n) η x) ^ 2 * v.fst x ^ 2) +
    (4 * c.Λ) * ∫ x in Ω,
      ‖gradient (Sobolev.mollifyEps (d := d) (hε_pos n) η) x‖ ^ 2 * v.fst x ^ 2
  have hLlim : Tendsto L atTop (𝓝 (c.lam * ∫ x in Ω, η x ^ 2 * ‖v.snd x‖ ^ 2)) := by
    exact hleft.const_mul (c.lam)
  have hRlim : Tendsto R atTop (𝓝 (
      (∫ x in Ω, η x ^ 2 * f x ^ 2) + (∫ x in Ω, η x ^ 2 * v.fst x ^ 2) +
        (4 * c.Λ) * ∫ x in Ω, ‖gradient η x‖ ^ 2 * v.fst x ^ 2)) := by
    exact (hforce.add hvalue).add (hgrad.const_mul (4 * c.Λ))
  apply le_of_tendsto_of_tendsto hLlim hRlim
  filter_upwards with n
  exact caccioppoli_norm_split c hΩ hv (hφtest n)

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Caccioppoli for the actual distance-based product-cone cutoff.  The
outer closed cone ball may be compactly contained in any open weak-solution
domain; no smoothness of the cutoff or regularity of its centre is assumed. -/
theorem cone_caccioppoli_coneMetricCutoff (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (p : RealConeModel κ ι) {r R : ℝ}
    (hrR : r < R) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hRΩ : closedConeBall β e p R ⊆ Ω)
    {f : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω}
    (hv : (coneCoeff β e).IsWeakSolution f v) :
    coneLam β * ∫ x in Ω, (coneMetricCutoff β e p r R x) ^ 2 * ‖v.snd x‖ ^ 2 ≤
      (∫ x in Ω, (coneMetricCutoff β e p r R x) ^ 2 * f x ^ 2) +
      (∫ x in Ω, (coneMetricCutoff β e p r R x) ^ 2 * v.fst x ^ 2) +
      (4 * coneΛ β) * ∫ x in Ω,
        ‖gradient (coneMetricCutoff β e p r R) x‖ ^ 2 * v.fst x ^ 2 := by
  obtain ⟨C, -, hC⟩ := exists_bound_deriv_smoothTransition
  let K : ℝ≥0 := Real.toNNReal (C / (R - r)) * Real.toNNReal (ConeProduct.upperConst β)
  have hηlip : LipschitzWith K (coneMetricCutoff β e p r R) :=
    lipschitzWith_coneMetricCutoff β e p hrR hC
  have hηcompact : HasCompactSupport (coneMetricCutoff β e p r R) :=
    hasCompactSupport_coneMetricCutoff β e p hrR
  have hsub : tsupport (coneMetricCutoff β e p r R) ⊆ Ω :=
    (coneMetricCutoff_tsupport_subset β e p hrR).trans hRΩ
  obtain ⟨δ, hδ_pos, hδsub⟩ := hηcompact.isCompact.exists_cthickening_subset_open hΩ hsub
  let ε : ℕ → ℝ := fun n => δ / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) δ).comp
      (tendsto_add_atTop_nat 1)
    simpa [ε, Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have hεδ : ∀ n, ε n ≤ δ := by
    intro n
    dsimp [ε]
    apply div_le_self hδ_pos.le
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact caccioppoli_norm_of_lipschitzWith (coneCoeff β e) hΩ hv hηlip hηcompact
    hδsub hε_pos hε_lim hεδ

/-- Convert a weighted Caccioppoli inequality into an unweighted estimate on
any measurable subset where the cutoff equals one. -/
theorem caccioppoli_norm_of_weighted_on_subset (c : CoeffField 𝔼 volume)
    {Ω B : Set 𝔼} (hB : MeasurableSet B) (hBΩ : B ⊆ Ω)
    {f : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω}
    {η : 𝔼 → ℝ} (hη_cont : Continuous η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hηone : ∀ x ∈ B, η x = 1) {Γ : ℝ} (_hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ x, ‖gradient η x‖ ≤ Γ)
    (hcac : c.lam * ∫ x in Ω, η x ^ 2 * ‖v.snd x‖ ^ 2 ≤
      (∫ x in Ω, η x ^ 2 * f x ^ 2) + (∫ x in Ω, η x ^ 2 * v.fst x ^ 2) +
        (4 * c.Λ) * ∫ x in Ω, ‖gradient η x‖ ^ 2 * v.fst x ^ 2) :
    c.lam * ∫ x in B, ‖v.snd x‖ ^ 2 ≤
      (∫ x in Ω, f x ^ 2) + (1 + 4 * c.Λ * Γ ^ 2) * ∫ x in Ω, v.fst x ^ 2 := by
  have hη2 : ∀ x, η x ^ 2 ≤ 1 := fun x => by nlinarith [(hη01 x).1, (hη01 x).2]
  have hG2 : Integrable (fun x => ‖v.snd x‖ ^ 2) (volume.restrict Ω) :=
    (Lp.memLp v.snd).norm.integrable_sq
  have hF2 : Integrable (fun x => f x ^ 2) (volume.restrict Ω) :=
    (Lp.memLp f).integrable_sq
  have hU2 : Integrable (fun x => v.fst x ^ 2) (volume.restrict Ω) :=
    (Lp.memLp v.fst).integrable_sq
  have hGweight : Integrable (fun x => η x ^ 2 * ‖v.snd x‖ ^ 2)
      (volume.restrict Ω) :=
    hG2.bdd_mul (hη_cont.pow 2).aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hη2 x)
  have hFweight : Integrable (fun x => η x ^ 2 * f x ^ 2) (volume.restrict Ω) :=
    hF2.bdd_mul (hη_cont.pow 2).aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hη2 x)
  have hUweight : Integrable (fun x => η x ^ 2 * v.fst x ^ 2) (volume.restrict Ω) :=
    hU2.bdd_mul (hη_cont.pow 2).aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hη2 x)
  have hgradmeas : AEStronglyMeasurable (fun x => ‖gradient η x‖ ^ 2)
      (volume.restrict Ω) := by
    have heq : (fun x => ‖gradient η x‖ ^ 2) = (fun x => ‖fderiv ℝ η x‖ ^ 2) := by
      funext x
      rw [norm_gradient_eq_norm_fderiv_general]
    rw [heq]
    exact ((measurable_fderiv ℝ η).norm.pow_const 2).aestronglyMeasurable
  have hGradweight : Integrable (fun x => ‖gradient η x‖ ^ 2 * v.fst x ^ 2)
      (volume.restrict Ω) :=
    hU2.bdd_mul hgradmeas (c := Γ ^ 2) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hΓ x) 2)
  have hleft : (∫ x in B, ‖v.snd x‖ ^ 2) ≤
      ∫ x in Ω, η x ^ 2 * ‖v.snd x‖ ^ 2 := by
    calc
      (∫ x in B, ‖v.snd x‖ ^ 2) = ∫ x in B, η x ^ 2 * ‖v.snd x‖ ^ 2 := by
        apply setIntegral_congr_fun hB
        intro x hx
        simp [hηone x hx]
      _ ≤ ∫ x in Ω, η x ^ 2 * ‖v.snd x‖ ^ 2 :=
        setIntegral_mono_set hGweight (Eventually.of_forall fun x => by positivity)
          hBΩ.eventuallyLE
  have hRforce : (∫ x in Ω, η x ^ 2 * f x ^ 2) ≤ ∫ x in Ω, f x ^ 2 := by
    apply integral_mono hFweight hF2
    intro x
    exact mul_le_of_le_one_left (sq_nonneg _) (hη2 x)
  have hRvalue : (∫ x in Ω, η x ^ 2 * v.fst x ^ 2) ≤ ∫ x in Ω, v.fst x ^ 2 := by
    apply integral_mono hUweight hU2
    intro x
    exact mul_le_of_le_one_left (sq_nonneg _) (hη2 x)
  have hRgrad : (∫ x in Ω, ‖gradient η x‖ ^ 2 * v.fst x ^ 2) ≤
      Γ ^ 2 * ∫ x in Ω, v.fst x ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono hGradweight (hU2.const_mul (Γ ^ 2))
    intro x
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hΓ x) 2) (sq_nonneg _)
  calc
    c.lam * (∫ x in B, ‖v.snd x‖ ^ 2) ≤
        c.lam * ∫ x in Ω, η x ^ 2 * ‖v.snd x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hleft c.lam_pos.le
    _ ≤ (∫ x in Ω, η x ^ 2 * f x ^ 2) + (∫ x in Ω, η x ^ 2 * v.fst x ^ 2) +
        (4 * c.Λ) * ∫ x in Ω, ‖gradient η x‖ ^ 2 * v.fst x ^ 2 := hcac
    _ ≤ (∫ x in Ω, f x ^ 2) + (∫ x in Ω, v.fst x ^ 2) +
        (4 * c.Λ) * (Γ ^ 2 * ∫ x in Ω, v.fst x ^ 2) :=
      add_le_add (add_le_add hRforce hRvalue)
        (mul_le_mul_of_nonneg_left hRgrad (mul_nonneg (by norm_num) c.Λ_pos.le))
    _ = (∫ x in Ω, f x ^ 2) + (1 + 4 * c.Λ * Γ ^ 2) * ∫ x in Ω, v.fst x ^ 2 := by
      ring

/-- **Exact ratio-two Caccioppoli on product-cone geodesic balls.**  The
constant is independent of the centre.  The weak solution is only assumed on
the open outer ball `B(p, 2r)`; the proof uses an intermediate cutoff radius
`3r/2` and smooth mollifiers supported in that outer ball. -/
theorem exists_cone_caccioppoli_doubleConeBall (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {r : ℝ} (hr : 0 < r) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ (p : RealConeModel κ ι)
      {f : Lp ℝ 2 (volume.restrict (coneBall β e p (2 * r)))}
      {v : L2Pair volume (coneBall β e p (2 * r))},
      (coneCoeff β e).IsWeakSolution f v →
      coneLam β * ∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2 ≤
        (∫ x in coneBall β e p (2 * r), f x ^ 2) +
          (1 + 4 * coneΛ β * Γ ^ 2) *
            ∫ x in coneBall β e p (2 * r), v.fst x ^ 2 := by
  obtain ⟨C, -, hC⟩ := exists_bound_deriv_smoothTransition
  let K : ℝ≥0 := Real.toNNReal (C / (r / 2)) * Real.toNNReal (ConeProduct.upperConst β)
  refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
  intro p f v hv
  have hrR : r < 3 * r / 2 := by linarith
  have hR2 : 3 * r / 2 < 2 * r := by linarith
  let η : 𝔼 → ℝ := coneMetricCutoff β e p r (3 * r / 2)
  have hK : LipschitzWith K η := by
    dsimp [η, K]
    simpa only [show 3 * r / 2 - r = r / 2 by ring] using
      (lipschitzWith_coneMetricCutoff β e p hrR hC)
  have hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x =>
    ⟨coneMetricCutoff_nonneg β e p r (3 * r / 2) x,
      coneMetricCutoff_le_one β e p r (3 * r / 2) x⟩
  have hηone_closed : ∀ x ∈ closedConeBall β e p r, η x = 1 := fun x hx =>
    coneMetricCutoff_eq_one_of_mem_closedConeBall β e p hrR hx
  have hRΩ : closedConeBall β e p (3 * r / 2) ⊆ coneBall β e p (2 * r) := by
    intro x hx
    have hx' : dist (ConeProduct.mk ((coordIso e).symm x) : ConeProduct β ι)
        (ConeProduct.mk p : ConeProduct β ι) ≤ 3 * r / 2 := hx
    refine ⟨(coordIso e).symm x, ?_, (coordIso e).apply_symm_apply x⟩
    change dist (ConeProduct.mk ((coordIso e).symm x) : ConeProduct β ι)
      (ConeProduct.mk p : ConeProduct β ι) < 2 * r
    linarith
  have hinner : coneBall β e p r ⊆ coneBall β e p (2 * r) := by
    rintro x ⟨q, hq, rfl⟩
    refine ⟨q, ?_, rfl⟩
    change dist (ConeProduct.mk q : ConeProduct β ι) (ConeProduct.mk p) < r at hq
    change dist (ConeProduct.mk q : ConeProduct β ι) (ConeProduct.mk p) < 2 * r
    linarith
  have hweighted := cone_caccioppoli_coneMetricCutoff β e p hrR
    (isOpen_coneBall β e p (2 * r)) hRΩ hv
  have hΓ : ∀ x, ‖gradient η x‖ ≤ (K : ℝ) := by
    intro x
    rw [norm_gradient_eq_norm_fderiv_general]
    exact norm_fderiv_le_of_lipschitz ℝ hK
  exact caccioppoli_norm_of_weighted_on_subset (coneCoeff β e)
    (isOpen_coneBall β e p r).measurableSet hinner hK.continuous hη01
    (fun x hx => hηone_closed x (coneBall_subset_closedConeBall β e p r hx))
    K.coe_nonneg hΓ (by simpa only [η, coneCoeff] using hweighted)

/-- **Localized weak-equation closure for a Lipschitz cutoff.**  The weak
equation holds against the nonsmooth cutoff pair, with the canonical
almost-everywhere gradient.  This is the limit of the usual smooth `cutPair`
identities, not an additional analytic hypothesis. -/
theorem isWeakSolution_cutPair_integral_of_lipschitzWith (c : CoeffField 𝔼 volume)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : Lp ℝ 2 (volume.restrict Ω)}
    {v : L2Pair volume Ω} (hv : c.IsWeakSolution f v)
    {K : ℝ≥0} {η : 𝔼 → ℝ} (hη : LipschitzWith K η)
    (hη_compact : HasCompactSupport η) (hsub : tsupport η ⊆ Ω) :
    (∫ x in Ω, ⟪c.A x (v.snd x),
      (η x ^ 2 • v.snd x + (2 * η x * v.fst x) • (gradient η x))⟫_ℝ) =
      ∫ x in Ω, f x * (η x ^ 2 * v.fst x) := by
  have hη_local : LocallyIntegrable η volume := hη.continuous.locallyIntegrable
  have hη_meas : AEStronglyMeasurable η volume := hη.continuous.aestronglyMeasurable
  obtain ⟨M, hM0, hηM⟩ := Sobolev.exists_norm_bound_of_continuous_compactSupport
    hη.continuous hη_compact
  obtain ⟨δ, hδ_pos, hδsub⟩ := hη_compact.isCompact.exists_cthickening_subset_open hΩ hsub
  let ε : ℕ → ℝ := fun n => δ / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) δ).comp
      (tendsto_add_atTop_nat 1)
    simpa [ε, Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have hεδ : ∀ n, ε n ≤ δ := by
    intro n
    dsimp [ε]
    apply div_le_self hδ_pos.le
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  let φ : ℕ → 𝔼 → ℝ := fun n => Sobolev.mollifyEps (d := d) (hε_pos n) η
  have hφtest : ∀ n, IsTestFn Ω (φ n) := by
    intro n
    refine ⟨Sobolev.mollifyEps_contDiff (d := d) (hε_pos n) hη_local,
      hasCompactSupport_mollifyEps hη_compact (hε_pos n), ?_⟩
    exact (tsupport_mollifyEps_subset (hε_pos n)).trans
      ((Metric.cthickening_mono (hεδ n) (tsupport η)).trans hδsub)
  let D : ℕ → 𝔼 → ℝ := fun n x => ⟪c.A x (v.snd x),
    (φ n x ^ 2 • v.snd x + (2 * φ n x * v.fst x) • (gradient (φ n) x))⟫_ℝ
  let D₀ : 𝔼 → ℝ := fun x => ⟪c.A x (v.snd x),
    (η x ^ 2 • v.snd x + (2 * η x * v.fst x) • (gradient η x))⟫_ℝ
  let R : ℕ → 𝔼 → ℝ := fun n x => f x * (φ n x ^ 2 * v.fst x)
  let R₀ : 𝔼 → ℝ := fun x => f x * (η x ^ 2 * v.fst x)
  change (∫ x in Ω, D₀ x) = ∫ x in Ω, R₀ x
  have hkey : ∀ n, (∫ x in Ω, D n x) = ∫ x in Ω, R n x := by
    intro n
    have key := hv.forall_H01 (cutPair_mem_H01 hΩ hv.1 (hφtest n))
    rw [CoeffField.dirichletForm_apply, CoeffField.inner_mulOp, cutPair_snd, cutPair_fst,
      L2.inner_def] at key
    have e1 : (∫ x in Ω, ⟪c.A x (v.snd x),
        (memLp_cutSnd (v := v) (hφtest n)).toLp (cutSnd v (φ n)) x⟫_ℝ) =
        ∫ x in Ω, D n x := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_cutSnd (v := v) (hφtest n)).coeFn_toLp] with x hx
      rw [hx]
      simp only [D, cutSnd]
    have e2 : (∫ x in Ω, ⟪f x,
        (memLp_cutFst (v := v) (hφtest n)).toLp (cutFst v (φ n)) x⟫_ℝ) =
        ∫ x in Ω, R n x := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_cutFst (v := v) (hφtest n)).coeFn_toLp] with x hx
      rw [hx]
      simp only [R, cutFst, RCLike.inner_apply', conj_trivial]
    rw [e1, e2] at key
    exact key
  have hright : Tendsto (fun n => ∫ x in Ω, R n x) atTop (𝓝 (∫ x in Ω, R₀ x)) := by
    have h := tendsto_setIntegral_mollifyEps_sq_mul (q := η)
      (w := fun x => f x * v.fst x) hε_pos hε_lim hη_local hη_meas hηM
      (integrable_mul_of_memLp_two (Lp.memLp f) (Lp.memLp v.fst))
    have hseq : (fun n => ∫ x in Ω, R n x) =
        (fun n => ∫ x in Ω, φ n x ^ 2 * (f x * v.fst x)) := by
      funext n
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [R]
      ring
    have hlim : (∫ x in Ω, R₀ x) = ∫ x in Ω, η x ^ 2 * (f x * v.fst x) := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [R₀]
      ring
    rw [hseq, hlim]
    exact h
  have hu := Lp.memLp v.fst
  have hG := Lp.memLp v.snd
  have hGm := Lp.aestronglyMeasurable v.snd
  have hAGm := c.aestronglyMeasurable_apply (ν := volume.restrict Ω) hGm
  have hAint : Integrable (fun x => ⟪c.A x (v.snd x), v.snd x⟫_ℝ)
      (volume.restrict Ω) :=
    (L2.integrable_inner (c.mulOp Ω v.snd) v.snd).congr (by
      filter_upwards [c.mulOp_ae Ω v.snd] with x hx
      rw [hx])
  have hUGint : Integrable (fun x => |v.fst x| * ‖v.snd x‖) (volume.restrict Ω) :=
    integrable_mul_of_memLp_two hu.abs hG.norm
  let bound : 𝔼 → ℝ := fun x =>
    M ^ 2 * ‖⟪c.A x (v.snd x), v.snd x⟫_ℝ‖ +
      (2 * M * c.Λ * (K : ℝ)) * (|v.fst x| * ‖v.snd x‖)
  have hboundint : Integrable bound (volume.restrict Ω) := by
    exact (hAint.norm.const_mul (M ^ 2)).add
      (hUGint.const_mul (2 * M * c.Λ * (K : ℝ)))
  have hleft : Tendsto (fun n => ∫ x in Ω, D n x) atTop (𝓝 (∫ x in Ω, D₀ x)) := by
    apply tendsto_integral_filter_of_dominated_convergence bound
    · filter_upwards with n
      have hφc : Continuous (φ n) :=
        Sobolev.mollifyEps_continuous (d := d) (hε_pos n) hη_local
      have hφgc : Continuous (gradient (φ n)) := by
        apply Continuous.comp (toDual ℝ 𝔼).symm.continuous
        exact (Sobolev.mollifyEps_contDiff (d := d) (hε_pos n) hη_local).continuous_fderiv
          (by simp)
      have hvec : AEStronglyMeasurable (fun x =>
          φ n x ^ 2 • v.snd x + (2 * φ n x * v.fst x) • gradient (φ n) x)
          (volume.restrict Ω) :=
        ((hφc.pow 2).aestronglyMeasurable.smul hGm).add
          (((continuous_const.mul hφc).aestronglyMeasurable.mul hu.aestronglyMeasurable).smul
            hφgc.aestronglyMeasurable)
      exact hAGm.inner hvec
    · filter_upwards with n
      filter_upwards [ae_restrict_of_ae c.ae_norm_apply_le] with x hx
      have hηb : ‖φ n x‖ ≤ M := norm_mollifyEps_le hη_meas hηM (hε_pos n) x
      have hgb : ‖gradient (φ n) x‖ ≤ (K : ℝ) := by
        rw [norm_gradient_eq_norm_fderiv_general]
        exact norm_fderiv_le_of_lipschitz ℝ
          (lipschitzWith_mollifyEps hη hη_compact (hε_pos n))
      have hA : ‖φ n x ^ 2 * ⟪c.A x (v.snd x), v.snd x⟫_ℝ‖ ≤
          M ^ 2 * ‖⟪c.A x (v.snd x), v.snd x⟫_ℝ‖ := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hηb 2) (norm_nonneg _)
      have hinner : |⟪c.A x (v.snd x), gradient (φ n) x⟫_ℝ| ≤
          c.Λ * ‖v.snd x‖ * (K : ℝ) := by
        calc
          |⟪c.A x (v.snd x), gradient (φ n) x⟫_ℝ| ≤
              ‖c.A x (v.snd x)‖ * ‖gradient (φ n) x‖ := abs_real_inner_le_norm _ _
          _ ≤ (c.Λ * ‖v.snd x‖) * (K : ℝ) :=
            mul_le_mul (hx _) hgb (norm_nonneg _) (mul_nonneg c.Λ_pos.le (norm_nonneg _))
          _ = c.Λ * ‖v.snd x‖ * (K : ℝ) := by ring
      have hB : ‖(2 * φ n x * v.fst x) * ⟪c.A x (v.snd x), gradient (φ n) x⟫_ℝ‖ ≤
          (2 * M * c.Λ * (K : ℝ)) * (|v.fst x| * ‖v.snd x‖) := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_two]
        calc
          2 * |φ n x| * |v.fst x| * |⟪c.A x (v.snd x), gradient (φ n) x⟫_ℝ| ≤
              2 * M * |v.fst x| * (c.Λ * ‖v.snd x‖ * (K : ℝ)) := by
            gcongr
            · simpa only [Real.norm_eq_abs] using hηb
          _ = (2 * M * c.Λ * (K : ℝ)) * (|v.fst x| * ‖v.snd x‖) := by ring
      dsimp only [D, bound]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact (norm_add_le _ _).trans (add_le_add hA hB)
    · exact hboundint
    · filter_upwards [ae_restrict_of_ae
        (Sobolev.ae_tendsto_mollifyEps_of_locallyIntegrable hε_pos hε_lim hη_local),
        ae_tendsto_gradient_mollifyEps hη hη_compact hε_pos hε_lim Ω] with x hxη hxgrad
      have hscalar : Tendsto (fun n => 2 * φ n x * v.fst x) atTop
          (𝓝 (2 * η x * v.fst x)) := by
        simpa only [φ] using (hxη.const_mul (2 : ℝ)).mul_const (v.fst x)
      have hvec := (hxη.pow 2).smul_const (v.snd x) |>.add (hscalar.smul hxgrad)
      exact (tendsto_const_nhds (x := c.A x (v.snd x))).inner hvec
  have hleft' : Tendsto (fun n => ∫ x in Ω, R n x) atTop (𝓝 (∫ x in Ω, D₀ x)) :=
    hleft.congr' (Eventually.of_forall hkey)
  exact tendsto_nhds_unique hleft' hright

/-- The localized weak equation for the actual product-cone distance cutoff
and an actual `coneCoeff` weak solution. -/
theorem cone_isWeakSolution_coneMetricCutoff_cutPair (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (p : RealConeModel κ ι) {r R : ℝ}
    (hrR : r < R) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hRΩ : closedConeBall β e p R ⊆ Ω)
    {f : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω}
    (hv : (coneCoeff β e).IsWeakSolution f v) :
    (∫ x in Ω, ⟪coneCoeffA β e x (v.snd x),
      (coneMetricCutoff β e p r R x) ^ 2 • v.snd x +
        (2 * coneMetricCutoff β e p r R x * v.fst x) •
          (gradient (coneMetricCutoff β e p r R) x)⟫_ℝ) =
      ∫ x in Ω, f x * ((coneMetricCutoff β e p r R x) ^ 2 * v.fst x) := by
  obtain ⟨C, -, hC⟩ := exists_bound_deriv_smoothTransition
  let K : ℝ≥0 := Real.toNNReal (C / (R - r)) * Real.toNNReal (ConeProduct.upperConst β)
  have hηlip : LipschitzWith K (coneMetricCutoff β e p r R) :=
    lipschitzWith_coneMetricCutoff β e p hrR hC
  have hηcompact : HasCompactSupport (coneMetricCutoff β e p r R) :=
    hasCompactSupport_coneMetricCutoff β e p hrR
  have hsub : tsupport (coneMetricCutoff β e p r R) ⊆ Ω :=
    (coneMetricCutoff_tsupport_subset β e p hrR).trans hRΩ
  simpa only [coneCoeff] using
    (isWeakSolution_cutPair_integral_of_lipschitzWith (coneCoeff β e) hΩ hv
      hηlip hηcompact hsub)

end BodyCutoffApprox

section BodyScaled

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {d : ℕ} [NeZero d]

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Monotonicity of actual product-cone balls in their radius. -/
theorem coneBall_mono (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) {r R : ℝ} (h : r ≤ R) :
    coneBall β e p r ⊆ coneBall β e p R := by
  rintro x ⟨q, hq, rfl⟩
  refine ⟨q, ?_, rfl⟩
  change dist (ConeProduct.mk q : ConeProduct β ι) (ConeProduct.mk p) < r at hq
  change dist (ConeProduct.mk q : ConeProduct β ι) (ConeProduct.mk p) < R
  exact hq.trans_le h

/-- Change of variables for a function integrated over an actual cone ball. -/
theorem setIntegral_coneBall_comp_smul (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {t : ℝ} (ht : 0 < t)
    (p : RealConeModel κ ι) (s : ℝ) (F : 𝔼 → ℝ) :
    (∫ x in coneBall β e p s, F (t • x)) =
      (t ^ d)⁻¹ * ∫ y in coneBall β e (t • p) (t * s), F y := by
  rw [← dilDom_coneBall β e ht p s]
  rw [setIntegral_comp_smul_dilDom ht
    (isOpen_coneBall β e (t • p) (t * s)).measurableSet]
  exact smul_eq_mul _ _

/-- **Scaled Caccioppoli on actual product-cone distance balls.**  The constant
`Γ` is obtained at radius one and is then independent of both the centre and
the radius.  The weak solution is only assumed on the open outer cone ball. -/
theorem exists_cone_caccioppoli_doubleConeBall_scaled
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ {r : ℝ} (_ : 0 < r) (p : RealConeModel κ ι)
      {f : Lp ℝ 2 (volume.restrict (coneBall β e p (2 * r)))}
      {v : L2Pair volume (coneBall β e p (2 * r))},
      (coneCoeff β e).IsWeakSolution f v →
      coneLam β * ∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2 ≤
        r ^ 2 * (∫ x in coneBall β e p (2 * r), f x ^ 2) +
          (1 + 4 * coneΛ β * Γ ^ 2) / r ^ 2 *
            ∫ x in coneBall β e p (2 * r), v.fst x ^ 2 := by
  obtain ⟨Γ, hΓ, hcac⟩ :=
    exists_cone_caccioppoli_doubleConeBall β e (r := 1) zero_lt_one
  refine ⟨Γ, hΓ, ?_⟩
  intro r hr p f v hv
  let q : RealConeModel κ ι := r⁻¹ • p
  have hq : r • q = p := by
    dsimp [q]
    simp [hr.ne']
  have hΩm : MeasurableSet (coneBall β e p (2 * r)) :=
    (isOpen_coneBall β e p (2 * r)).measurableSet
  have hA : ∀ x, (coneCoeff β e).A (r • x) = (coneCoeff β e).A x :=
    fun x => coneCoeffA_smul β e hr.ne' x
  have hdil := hv.dilate hr hA hΩm
  have hdom : dilDom r (coneBall β e p (2 * r)) = coneBall β e q (2 * 1) := by
    rw [← hq]
    simpa only [mul_one, show 2 * r = r * 2 by ring] using
      (dilDom_coneBall β e hr q (2 * 1))
  have hsub : coneBall β e q (2 * 1) ⊆ dilDom r (coneBall β e p (2 * r)) := by
    rw [hdom]
  have hinner : coneBall β e q 1 ⊆ coneBall β e q (2 * 1) := by
    rintro x ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    change dist (ConeProduct.mk z : ConeProduct β ι) (ConeProduct.mk q) < 1 at hz
    change dist (ConeProduct.mk z : ConeProduct β ι) (ConeProduct.mk q) < 2 * 1
    norm_num only [mul_one]
    linarith
  have hinnerDil : coneBall β e q 1 ⊆ dilDom r (coneBall β e p (2 * r)) :=
    hinner.trans hsub
  have hres_snd : (L2Pair.restrict hsub (Sobolev.dilate hr hΩm v)).snd =ᵐ[
      volume.restrict (coneBall β e q (2 * 1))] (Sobolev.dilate hr hΩm v).snd := by
    simpa only [L2Pair.restrict_snd] using
      (restrictLp_ae hsub (Sobolev.dilate hr hΩm v).snd)
  have hres_fst : (L2Pair.restrict hsub (Sobolev.dilate hr hΩm v)).fst =ᵐ[
      volume.restrict (coneBall β e q (2 * 1))] (Sobolev.dilate hr hΩm v).fst := by
    simpa only [L2Pair.restrict_fst] using
      (restrictLp_ae hsub (Sobolev.dilate hr hΩm v).fst)
  have hres_f := restrictLp_ae hsub (r ^ 2 • dilLp hr hΩm f)
  have key := hcac q (hdil.restrict hsub)
  have T1 : (∫ x in coneBall β e q 1,
      ‖(L2Pair.restrict hsub (Sobolev.dilate hr hΩm v)).snd x‖ ^ 2) =
      (r ^ d)⁻¹ * (r ^ 2 * ∫ y in coneBall β e p r, ‖v.snd y‖ ^ 2) := by
    calc
      (∫ x in coneBall β e q 1,
          ‖(L2Pair.restrict hsub (Sobolev.dilate hr hΩm v)).snd x‖ ^ 2) =
          ∫ x in coneBall β e q 1,
            (fun y => r ^ 2 * ‖v.snd y‖ ^ 2) (r • x) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hinner hres_snd,
          ae_restrict_of_ae_restrict_of_subset hinnerDil
            (Lp.coeFn_smul r (dilLp hr hΩm v.snd)),
          ae_restrict_of_ae_restrict_of_subset hinnerDil (dilLp_ae hr hΩm v.snd)]
          with x h0 h1 h2
        rw [h0, dilate_snd, h1, Pi.smul_apply, h2, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs]
      _ = (r ^ d)⁻¹ * ∫ y in coneBall β e (r • q) (r * 1),
            r ^ 2 * ‖v.snd y‖ ^ 2 :=
        setIntegral_coneBall_comp_smul β e hr q 1
          (fun y => r ^ 2 * ‖v.snd y‖ ^ 2)
      _ = (r ^ d)⁻¹ * (r ^ 2 * ∫ y in coneBall β e p r, ‖v.snd y‖ ^ 2) := by
        rw [hq, mul_one, integral_const_mul]
  have T2 : (∫ x in coneBall β e q (2 * 1),
      (restrictLp hsub (r ^ 2 • dilLp hr hΩm f)) x ^ 2) =
      (r ^ d)⁻¹ * (r ^ 4 * ∫ y in coneBall β e p (2 * r), f y ^ 2) := by
    calc
      (∫ x in coneBall β e q (2 * 1),
          (restrictLp hsub (r ^ 2 • dilLp hr hΩm f)) x ^ 2) =
          ∫ x in coneBall β e q (2 * 1),
            (fun y => r ^ 4 * f y ^ 2) (r • x) := by
        apply integral_congr_ae
        filter_upwards [hres_f,
          ae_restrict_of_ae_restrict_of_subset hsub
            (Lp.coeFn_smul (r ^ 2) (dilLp hr hΩm f)),
          ae_restrict_of_ae_restrict_of_subset hsub (dilLp_ae hr hΩm f)]
          with x h0 h1 h2
        rw [h0, h1, Pi.smul_apply, h2, smul_eq_mul]
        ring
      _ = (r ^ d)⁻¹ * ∫ y in coneBall β e (r • q) (r * (2 * 1)),
            r ^ 4 * f y ^ 2 :=
        setIntegral_coneBall_comp_smul β e hr q (2 * 1)
          (fun y => r ^ 4 * f y ^ 2)
      _ = (r ^ d)⁻¹ * (r ^ 4 * ∫ y in coneBall β e p (2 * r), f y ^ 2) := by
        rw [hq, show r * (2 * 1) = 2 * r by ring, integral_const_mul]
  have T3 : (∫ x in coneBall β e q (2 * 1),
      (L2Pair.restrict hsub (Sobolev.dilate hr hΩm v)).fst x ^ 2) =
      (r ^ d)⁻¹ * ∫ y in coneBall β e p (2 * r), v.fst y ^ 2 := by
    calc
      (∫ x in coneBall β e q (2 * 1),
          (L2Pair.restrict hsub (Sobolev.dilate hr hΩm v)).fst x ^ 2) =
          ∫ x in coneBall β e q (2 * 1), (fun y => v.fst y ^ 2) (r • x) := by
        apply integral_congr_ae
        filter_upwards [hres_fst,
          ae_restrict_of_ae_restrict_of_subset hsub (dilLp_ae hr hΩm v.fst)]
          with x h0 h1
        rw [h0, dilate_fst, h1]
      _ = (r ^ d)⁻¹ * ∫ y in coneBall β e (r • q) (r * (2 * 1)),
            v.fst y ^ 2 :=
        setIntegral_coneBall_comp_smul β e hr q (2 * 1) (fun y => v.fst y ^ 2)
      _ = (r ^ d)⁻¹ * ∫ y in coneBall β e p (2 * r), v.fst y ^ 2 := by
        rw [hq, show r * (2 * 1) = 2 * r by ring]
  rw [T1, T2, T3] at key
  have hpos : 0 < r ^ 2 * (r ^ d)⁻¹ := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  calc
    coneLam β * (∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2) *
        (r ^ 2 * (r ^ d)⁻¹) =
        coneLam β * ((r ^ d)⁻¹ *
          (r ^ 2 * ∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2)) := by ring
    _ ≤ (r ^ d)⁻¹ * (r ^ 4 * ∫ x in coneBall β e p (2 * r), f x ^ 2) +
        (1 + 4 * coneΛ β * Γ ^ 2) *
          ((r ^ d)⁻¹ * ∫ x in coneBall β e p (2 * r), v.fst x ^ 2) := key
    _ = (r ^ 2 * (∫ x in coneBall β e p (2 * r), f x ^ 2) +
          (1 + 4 * coneΛ β * Γ ^ 2) / r ^ 2 *
            ∫ x in coneBall β e p (2 * r), v.fst x ^ 2) *
        (r ^ 2 * (r ^ d)⁻¹) := by
      field_simp [hr.ne']

/-- The scaled cone-ball estimate for a weak solution on any larger domain.
No openness or regularity of the larger domain is needed. -/
theorem exists_cone_caccioppoli_coneBall_scaled_of_subset
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ {Ω : Set 𝔼} (p : RealConeModel κ ι)
      {r : ℝ} (_ : 0 < r) (_ : coneBall β e p (2 * r) ⊆ Ω)
      {f : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω},
      (coneCoeff β e).IsWeakSolution f v →
      coneLam β * ∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2 ≤
        r ^ 2 * (∫ x in coneBall β e p (2 * r), f x ^ 2) +
          (1 + 4 * coneΛ β * Γ ^ 2) / r ^ 2 *
            ∫ x in coneBall β e p (2 * r), v.fst x ^ 2 := by
  obtain ⟨Γ, hΓ, hcac⟩ := exists_cone_caccioppoli_doubleConeBall_scaled β e
  refine ⟨Γ, hΓ, ?_⟩
  intro Ω p r hr hp f v hv
  have h := hcac hr p (hv.restrict hp)
  have hinner : coneBall β e p r ⊆ coneBall β e p (2 * r) :=
    coneBall_mono β e p (by linarith)
  have hleft : (∫ x in coneBall β e p r,
      ‖(L2Pair.restrict hp v).snd x‖ ^ 2) =
      ∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hinner
      (restrictLp_ae hp v.snd)] with x hx
    rw [L2Pair.restrict_snd, hx]
  have hforce : (∫ x in coneBall β e p (2 * r), (restrictLp hp f) x ^ 2) =
      ∫ x in coneBall β e p (2 * r), f x ^ 2 := by
    apply integral_congr_ae
    filter_upwards [restrictLp_ae hp f] with x hx
    rw [hx]
  have hvalue : (∫ x in coneBall β e p (2 * r),
      (L2Pair.restrict hp v).fst x ^ 2) =
      ∫ x in coneBall β e p (2 * r), v.fst x ^ 2 := by
    apply integral_congr_ae
    filter_upwards [restrictLp_ae hp v.fst] with x hx
    rw [L2Pair.restrict_fst, hx]
  rw [hleft, hforce, hvalue] at h
  exact h

/-- **Normalised radius-uniform Caccioppoli on actual cone balls.**  All
energies are normalised by the radius, and `Γ` is independent of centre, radius,
and the ambient domain. -/
theorem exists_cone_scaled_caccioppoli_coneBall_normalized
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ {Ω : Set 𝔼} (p : RealConeModel κ ι)
      {r : ℝ} (_ : 0 < r) (_ : coneBall β e p (2 * r) ⊆ Ω)
      {f : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω},
      (coneCoeff β e).IsWeakSolution f v →
      coneLam β * ((r ^ d)⁻¹ * ∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2) ≤
        (2 : ℝ) ^ d *
          (r ^ 2 * scaledNormSq f (coneBall β e p (2 * r)) (2 * r) +
            (1 + 4 * coneΛ β * Γ ^ 2) / r ^ 2 *
              scaledNormSq v.fst (coneBall β e p (2 * r)) (2 * r)) := by
  obtain ⟨Γ, hΓ, hcac⟩ := exists_cone_caccioppoli_coneBall_scaled_of_subset β e
  refine ⟨Γ, hΓ, ?_⟩
  intro Ω p r hr hp f v hv
  have h := hcac p hr hp hv
  calc
    coneLam β * ((r ^ d)⁻¹ * ∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2) =
        (r ^ d)⁻¹ * (coneLam β * ∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2) := by
          ring
    _ ≤ (r ^ d)⁻¹ *
        (r ^ 2 * (∫ x in coneBall β e p (2 * r), f x ^ 2) +
          (1 + 4 * coneΛ β * Γ ^ 2) / r ^ 2 *
            ∫ x in coneBall β e p (2 * r), v.fst x ^ 2) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (pow_nonneg hr.le d))
    _ = (2 : ℝ) ^ d *
          (r ^ 2 * scaledNormSq f (coneBall β e p (2 * r)) (2 * r) +
            (1 + 4 * coneΛ β * Γ ^ 2) / r ^ 2 *
              scaledNormSq v.fst (coneBall β e p (2 * r)) (2 * r)) := by
      rw [scaledNormSq, scaledNormSq, mul_pow]
      have hrd : r ^ d ≠ 0 := pow_ne_zero d hr.ne'
      field_simp

/-- A single positive constant controls the normalised gradient energy on
actual product-cone balls by the scaled forcing and value energies.  The
constant is independent of the weak solution, centre, radius, and domain. -/
theorem exists_cone_scaled_gradient_energy_bound_coneBall
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Set 𝔼} (p : RealConeModel κ ι)
      {r : ℝ} (_ : 0 < r) (_ : coneBall β e p (2 * r) ⊆ Ω)
      {f : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω},
      (coneCoeff β e).IsWeakSolution f v →
      (r ^ d)⁻¹ * (∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2) ≤
        C * (r ^ 2 * scaledNormSq f (coneBall β e p (2 * r)) (2 * r) +
          (1 / r ^ 2) * scaledNormSq v.fst (coneBall β e p (2 * r)) (2 * r)) := by
  obtain ⟨Γ, hΓ, hcac⟩ := exists_cone_scaled_caccioppoli_coneBall_normalized β e
  let A : ℝ := 1 + 4 * coneΛ β * Γ ^ 2
  have hΛ : 0 < coneΛ β := zero_lt_one.trans_le (one_le_coneΛ β)
  have hA : 1 ≤ A := by
    dsimp [A]
    nlinarith [sq_nonneg Γ, mul_nonneg hΛ.le (sq_nonneg Γ)]
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  refine ⟨((2 : ℝ) ^ d * A) * (coneLam β)⁻¹,
    mul_pos (mul_pos (pow_pos (by norm_num) d) hA0) (inv_pos.mpr (coneLam_pos β)), ?_⟩
  intro Ω p r hr hp f v hv
  let F : ℝ := r ^ 2 * scaledNormSq f (coneBall β e p (2 * r)) (2 * r)
  let U : ℝ := (1 / r ^ 2) * scaledNormSq v.fst (coneBall β e p (2 * r)) (2 * r)
  change (r ^ d)⁻¹ * (∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2) ≤
    ((2 : ℝ) ^ d * A) * (coneLam β)⁻¹ * (F + U)
  have hF : 0 ≤ F := by
    dsimp [F, scaledNormSq]
    exact mul_nonneg (sq_nonneg r)
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg (show 0 ≤ 2 * r by positivity) d))
        (integral_nonneg fun x => sq_nonneg _))
  have hU : 0 ≤ U := by
    dsimp [U, scaledNormSq]
    exact mul_nonneg (by positivity)
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg (show 0 ≤ 2 * r by positivity) d))
        (integral_nonneg fun x => sq_nonneg _))
  have hcompare : F + A * U ≤ A * (F + U) := by
    have hmul : 0 ≤ (A - 1) * F := mul_nonneg (sub_nonneg.mpr hA) hF
    nlinarith
  have hmain : coneLam β * ((r ^ d)⁻¹ *
      ∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2) ≤ (2 : ℝ) ^ d * A * (F + U) := by
    calc
      coneLam β * ((r ^ d)⁻¹ * ∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2) ≤
          (2 : ℝ) ^ d *
            (r ^ 2 * scaledNormSq f (coneBall β e p (2 * r)) (2 * r) +
              (1 + 4 * coneΛ β * Γ ^ 2) / r ^ 2 *
                scaledNormSq v.fst (coneBall β e p (2 * r)) (2 * r)) := hcac p hr hp hv
      _ = (2 : ℝ) ^ d * (F + A * U) := by
        dsimp [F, U, A]
        ring
      _ ≤ (2 : ℝ) ^ d * (A * (F + U)) :=
        mul_le_mul_of_nonneg_left hcompare (by positivity)
      _ = (2 : ℝ) ^ d * A * (F + U) := by ring
  calc
    (r ^ d)⁻¹ * (∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2) =
        (coneLam β)⁻¹ * (coneLam β * ((r ^ d)⁻¹ *
          ∫ x in coneBall β e p r, ‖v.snd x‖ ^ 2)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (coneLam_pos β).ne', one_mul]
    _ ≤ (coneLam β)⁻¹ * ((2 : ℝ) ^ d * A * (F + U)) :=
      mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr (coneLam_pos β).le)
    _ = ((2 : ℝ) ^ d * A) * (coneLam β)⁻¹ * (F + U) := by ring

end BodyScaled

end ConicalKahler.Sobolev.M6ConeBallRatio2
