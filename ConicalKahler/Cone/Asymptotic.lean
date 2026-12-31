module

public import ConicalKahler.Cone.QuasiIsometricExample

/-!
# Uniform leading-order cone asymptotics in an adapted chart

This member file defines a fixed-chart asymptotic cone condition by an explicit uniform
`1 ± ε` comparison of Hermitian quadratic forms.  The tangent vector is quantified
*inside* the estimate, so the bound is uniform in the tangent direction (including `v = 0`).
It also defines the corresponding existential-chart condition along a smooth divisor and
proves that it implies the existing quasi-isometric `IsConeAlong` condition.

The rescaling counterexample at the end is deliberately **identity-chart relative**.  An
unnormalised existential-chart definition does not by itself make constant rescaling a
counterexample: a linear coordinate change can absorb a constant factor.  No global
strictness, chart invariance, or Donaldson regularity is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexOrder
open Set Filter ContinuousAlternatingMap

namespace ConicalKahler.ConeAsymptotic

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [ChartedSpace (E n) X]
  [IsManifold 𝓘(ℂ, E n) ω X]

/-- **Uniform asymptotic comparison in a fixed adapted chart.**  For every `ε > 0` there is
`δ > 0` such that, at every chart point within distance `δ` of the chart centre and off the
divisor, the defect of the adapted Hermitian quadratic form from the model is at most
`ε * q_model`, simultaneously for every tangent vector `v`.

This is an explicit uniform `1 ± ε` condition; it does not divide by `q_model`, which can be
zero when `v = 0`. -/
def ConeAsymptoticIn (D : SmoothDivisor n X) (β : ConeAngle)
    (ω₀ : KahlerForm n D.complement) {p : X} (χ : DivisorChart n X D.carrier p) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (z : E n) (hz : z ∈ χ.coord.target), dist z (χ.coord p) < δ →
      ∀ (haway : z 0 ≠ 0) (v : E n),
        |metricQuadraticInAdaptedChart D ω₀ χ z hz haway v -
          modelConeQuadratic (singleConeWeights β) z v| ≤
            ε * modelConeQuadratic (singleConeWeights β) z v

/-- **Asymptotic cone condition along a smooth divisor.**  At every divisor point some
adapted chart satisfies `ConeAsymptoticIn`.  The chart is not asserted to be unique or
normalised, and no invariance under arbitrary adapted chart changes is included. -/
def IsAsymptoticCone (D : SmoothDivisor n X) (β : ConeAngle)
    (ω₀ : KahlerForm n D.complement) : Prop :=
  ∀ p : X, p ∈ D.carrier → ∃ χ : DivisorChart n X D.carrier p, ConeAsymptoticIn D β ω₀ χ

section Basic

variable {D : SmoothDivisor n X} {β : ConeAngle} {ω₀ : KahlerForm n D.complement} {p : X}
  {χ : DivisorChart n X D.carrier p}

/-- The uniform asymptotic estimate persists under shrinking the adapted chart. -/
theorem ConeAsymptoticIn.restrOpen (h : ConeAsymptoticIn D β ω₀ χ)
    (s : Set X) (hs : IsOpen s) (hp : p ∈ s) :
    ConeAsymptoticIn D β ω₀ (χ.restrOpen s hs hp) := by
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro z hz hdist haway v
  rw [metricQuadraticInAdaptedChart_restrOpen]
  exact hbound z (χ.restrOpen_target_subset s hs hp hz) hdist haway v

/-- A fixed-chart asymptotic estimate gives, after shrinking to a coordinate ball, the
existing two-sided comparison with constant `C = 2`. -/
theorem ConeAsymptoticIn.exists_coneComparableIn_restrOpen
    (h : ConeAsymptoticIn D β ω₀ χ) :
    ∃ (s : Set X) (hs : IsOpen s) (hp : p ∈ s),
      ConeComparableIn D β ω₀ (χ.restrOpen s hs hp) 2 := by
  obtain ⟨δ, hδ, hbound⟩ := h (1 / 2) (by norm_num)
  let V : Set (E n) := Metric.ball (χ.coord p) δ
  let s : Set X := χ.coord.source ∩ χ.coord ⁻¹' V
  have hs : IsOpen s :=
    χ.coord.continuousOn.isOpen_inter_preimage χ.coord.open_source Metric.isOpen_ball
  have hps : p ∈ s := by
    refine ⟨χ.center_mem, ?_⟩
    change χ.coord p ∈ V
    simp [V, Metric.mem_ball, hδ]
  refine ⟨s, hs, hps, ?_⟩
  intro z hz haway v
  have hzold : z ∈ χ.coord.target := χ.restrOpen_target_subset s hs hps hz
  have hzV : z ∈ V := by
    have hmem := hz.2.2
    rw [Set.mem_preimage, χ.coord.right_inv hzold] at hmem
    exact hmem
  have hdist : dist z (χ.coord p) < δ := by
    simpa [V, Metric.mem_ball] using hzV
  let qω := metricQuadraticInAdaptedChart D ω₀ χ z hzold haway v
  let q := modelConeQuadratic (singleConeWeights β) z v
  have hb : |qω - q| ≤ (1 / 2) * q := hbound z hzold hdist haway v
  rw [metricQuadraticInAdaptedChart_restrOpen]
  change 2⁻¹ * q ≤ qω ∧ qω ≤ 2 * q
  have habs := abs_le.mp hb
  have hq : 0 ≤ q := modelConeQuadratic_nonneg _ _ _
  have hinv : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [hinv]
  constructor <;> nlinarith [habs.1, habs.2]

/-- The existential-chart asymptotic cone condition implies the existing quasi-isometric
`IsConeAlong` condition. -/
theorem IsAsymptoticCone.isConeAlong {D : SmoothDivisor n X} {β : ConeAngle}
    {ω₀ : KahlerForm n D.complement} (h : IsAsymptoticCone D β ω₀) :
    IsConeAlong D β ω₀ := by
  intro p hp
  obtain ⟨χ, hχ⟩ := h p hp
  obtain ⟨s, hs, hps, hcomp⟩ := hχ.exists_coneComparableIn_restrOpen
  exact ⟨χ.restrOpen s hs hps, 2, by norm_num, hcomp⟩

end Basic

/-! ### The standard model -/

/-- The standard model has exactly zero quadratic-form defect in its identity chart. -/
theorem modelOnHyperplane_isAsymptoticCone (β : ConeAngle) :
    IsAsymptoticCone (coordHyperplane n) β (modelOnHyperplane β) := by
  intro p hp
  refine ⟨coordHyperplaneChart n p, ?_⟩
  intro ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro z hz hdist haway v
  rw [modelOnHyperplane, metricQuadraticInAdaptedChart_model]
  simp only [sub_self, abs_zero]
  exact mul_nonneg hε.le (modelConeQuadratic_nonneg _ _ _)

/-- The underlying form of `standardConeKahlerForm` is asymptotic to its cone model. -/
theorem standardConeKahlerForm_isAsymptoticCone (β : ConeAngle) :
    IsAsymptoticCone (coordHyperplane n) β (standardConeKahlerForm (n := n) β).form :=
  modelOnHyperplane_isAsymptoticCone β

/-! ### The perturbed cone form -/

/-- The perturbed form from `Cone/QuasiIsometricExample.lean` satisfies the uniform
asymptotic condition.  The explicit radius is `(ε / 4) ^ (2 * β)⁻¹`; the defect is bounded by
`4 * ‖z₀‖ ^ (2β) * q_model`. -/
theorem perturbedConeForm_isAsymptoticCone (β : ConeAngle) :
    IsAsymptoticCone (coordHyperplane n) β (perturbedConeForm β) := by
  intro p hp
  refine ⟨coordHyperplaneChart n p, ?_⟩
  intro ε hε
  let η : ℝ := ε / 4
  let δ : ℝ := η ^ (2 * β.beta)⁻¹
  have hη : 0 < η := div_pos hε (by norm_num)
  have hβ := β.pos
  have hβ2 : 0 < 2 * β.beta := by positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos hη _
  refine ⟨δ, hδ, ?_⟩
  intro z hz hdist haway v
  change dist z p < δ at hdist
  have hcoord : ‖z 0‖ < δ := by
    have hle := PiLp.dist_apply_le z p (0 : Fin n)
    rw [show p 0 = 0 from hp, dist_zero_right] at hle
    exact hle.trans_lt hdist
  have hnormη : ‖z 0‖ < η ^ (2 * β.beta)⁻¹ := hcoord
  have hpow : ‖z 0‖ ^ (2 * β.beta) < η := by
    have h := Real.rpow_lt_rpow (norm_nonneg (z 0)) hnormη hβ2
    rw [← Real.rpow_mul hη.le, inv_mul_cancel₀ hβ2.ne', Real.rpow_one] at h
    exact h
  rw [metricQuadraticInAdaptedChart_coordHyperplaneChart,
    perturbedConeForm, SeparableProfile.kahlerForm_apply_I_smul]
  change |(2 * ∑ j, (perturbedConeSeparable β).weight z j * Complex.normSq (v j)) / 2 -
    modelConeQuadratic (singleConeWeights β) z v| ≤ _
  rw [mul_div_cancel_left₀ _ two_ne_zero, perturbedCone_quadratic_eq β haway]
  let q := modelConeQuadratic (singleConeWeights β) z v
  let a := modelWeight (singleConeWeights β) z 0 * Complex.normSq (v 0)
  let r := ‖z 0‖ ^ (2 * β.beta)
  have hq : 0 ≤ q := modelConeQuadratic_nonneg _ _ _
  have ha : 0 ≤ a := mul_nonneg (modelWeight_nonneg _ _ _) (Complex.normSq_nonneg _)
  have haq : a ≤ q := by
    exact Finset.single_le_sum
      (f := fun j => modelWeight (singleConeWeights β) z j * Complex.normSq (v j))
      (fun j _ => mul_nonneg (modelWeight_nonneg _ _ _) (Complex.normSq_nonneg _))
      (Finset.mem_univ 0)
  have hr : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) _
  have hrer : 4 * r ≤ ε := by
    dsimp [r, η] at hpow ⊢
    linarith
  have hdef : q + 4 * r * a - q = 4 * r * a := by ring
  rw [hdef, abs_of_nonneg (by positivity : 0 ≤ 4 * r * a)]
  calc
    4 * r * a ≤ 4 * r * q := mul_le_mul_of_nonneg_left haq (by positivity)
    _ = (4 * r) * q := by ring
    _ ≤ ε * q := mul_le_mul_of_nonneg_right hrer hq

/-! ### Constant rescaling in the identity chart

The following example is deliberately chart-relative.  It proves strictness of the
fixed-chart asymptotic estimate over fixed-chart quasi-isometry; it does **not** prove that
`twoModelOnHyperplane` fails the existential-chart `IsAsymptoticCone` condition. -/

/-- A positive constant multiple of a Kähler form, with smoothness, closedness and positivity
transported explicitly. -/
noncomputable def scaledModelOnHyperplane (β : ConeAngle) (c : ℝ) (hc : 0 < c) :
    KahlerForm n (coordHyperplane n).complement where
  toFormField := c • (modelOnHyperplane β).toFormField
  isSmooth' := (modelOnHyperplane β).isSmooth.smul c
  isPositive' := fun x => ((modelOnHyperplane β).isPositive x).smul hc
  isClosed' := (modelOnHyperplane β).isClosed.smul c

/-- In the identity adapted chart, scaling the form scales its Hermitian quadratic form. -/
theorem metricQuadraticInAdaptedChart_scaledModelOnHyperplane
    (β : ConeAngle) (c : ℝ) (hc : 0 < c) (p : E n) {z : E n}
    (hz : z ∈ (coordHyperplaneChart n p).coord.target) (haway : z 0 ≠ 0) (v : E n) :
    metricQuadraticInAdaptedChart (coordHyperplane n)
        (scaledModelOnHyperplane β c hc) (coordHyperplaneChart n p) z hz haway v =
      c * modelConeQuadratic (singleConeWeights β) z v := by
  rw [metricQuadraticInAdaptedChart_coordHyperplaneChart]
  change (c • modelOnHyperplane β ⟨z, haway⟩) ![v, Complex.I • v] / 2 = _
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hmodel : modelOnHyperplane β ⟨z, haway⟩ ![v, Complex.I • v] / 2 =
      modelConeQuadratic (singleConeWeights β) z v := by
    rw [← metricQuadraticInAdaptedChart_coordHyperplaneChart
      (modelOnHyperplane β) p hz haway v, modelOnHyperplane,
      metricQuadraticInAdaptedChart_model]
  calc
    c * modelOnHyperplane β ⟨z, haway⟩ ![v, Complex.I • v] / 2 =
        c * (modelOnHyperplane β ⟨z, haway⟩ ![v, Complex.I • v] / 2) := by ring
    _ = _ := by rw [hmodel]

/-- Twice the standard model cone form. -/
noncomputable def twoModelOnHyperplane (β : ConeAngle) :
    KahlerForm n (coordHyperplane n).complement :=
  scaledModelOnHyperplane β 2 (by norm_num)

/-- The quadratic form of `twoModelOnHyperplane` in the identity chart. -/
theorem metricQuadraticInAdaptedChart_twoModelOnHyperplane
    (β : ConeAngle) (p : E n) {z : E n}
    (hz : z ∈ (coordHyperplaneChart n p).coord.target) (haway : z 0 ≠ 0) (v : E n) :
    metricQuadraticInAdaptedChart (coordHyperplane n)
        (twoModelOnHyperplane β) (coordHyperplaneChart n p) z hz haway v =
      2 * modelConeQuadratic (singleConeWeights β) z v := by
  simpa [twoModelOnHyperplane] using
    metricQuadraticInAdaptedChart_scaledModelOnHyperplane β 2 (by norm_num) p hz haway v

/-- Twice the model is quasi-isometric to the model with constant `C = 2`. -/
theorem twoModelOnHyperplane_isConeAlong (β : ConeAngle) :
    IsConeAlong (coordHyperplane n) β (twoModelOnHyperplane β) := by
  intro p hp
  refine ⟨coordHyperplaneChart n p, 2, by norm_num, ?_⟩
  intro z hz haway v
  rw [metricQuadraticInAdaptedChart_twoModelOnHyperplane]
  have hq : 0 ≤ modelConeQuadratic (singleConeWeights β) z v :=
    modelConeQuadratic_nonneg _ _ _
  have hinv : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [hinv]
  constructor <;> nlinarith

/-- Twice the model is **not** asymptotic in the identity chart at the origin.  At the
off-divisor point `z = (δ/2)e₀` and in direction `v = e₀`, its defect is exactly `q_model > 0`,
contradicting the estimate with `ε = 1/2`.

This is an identity-chart statement only; a different unnormalised adapted chart is not
ruled out. -/
theorem twoModelOnHyperplane_not_coneAsymptoticIn_identityChart (β : ConeAngle) :
    ¬ ConeAsymptoticIn (coordHyperplane n) β (twoModelOnHyperplane β)
      (coordHyperplaneChart n 0) := by
  intro h
  obtain ⟨δ, hδ, hbound⟩ := h (1 / 2) (by norm_num)
  let z : E n := EuclideanSpace.single 0 ((δ / 2 : ℝ) : ℂ)
  let v : E n := EuclideanSpace.single 0 1
  have hδ2 : 0 < δ / 2 := by linarith
  have hz0 : z 0 ≠ 0 := by
    simp [z, hδ.ne']
  have hv : v ≠ 0 := by
    intro hv
    have hzero := congrArg (fun w : E n => w 0) hv
    simp [v] at hzero
  have hzmem : z ∈ (coordHyperplaneChart n (0 : E n)).coord.target := by
    change z ∈ (Set.univ : Set (E n))
    exact Set.mem_univ z
  have hnorm : ‖z‖ = δ / 2 := by
    simp [z, PiLp.norm_single, Real.norm_eq_abs, hδ.le]
  have hdist : dist z ((coordHyperplaneChart n (0 : E n)).coord 0) < δ := by
    change dist z (0 : E n) < δ
    rw [dist_zero_right, hnorm]
    linarith
  have hzdom : z ∈ modelDomain (singleConeWeights β) :=
    mem_modelDomain_single.mpr hz0
  let q := modelConeQuadratic (singleConeWeights β) z v
  have hq : 0 < q := modelConeQuadratic_pos hzdom hv
  have hb := hbound z hzmem hdist hz0 v
  rw [metricQuadraticInAdaptedChart_twoModelOnHyperplane] at hb
  change |2 * q - q| ≤ (1 / 2) * q at hb
  rw [show 2 * q - q = q by ring, abs_of_pos hq] at hb
  linarith

/-- A quasi-isometric cone form which fails the fixed identity-chart asymptotic estimate.
No existential-chart converse or global strictness theorem is asserted. -/
theorem exists_isConeAlong_not_coneAsymptoticIn_identityChart (β : ConeAngle) :
    ∃ ω₀ : KahlerForm n (coordHyperplane n).complement,
      IsConeAlong (coordHyperplane n) β ω₀ ∧
        ¬ ConeAsymptoticIn (coordHyperplane n) β ω₀ (coordHyperplaneChart n 0) :=
  ⟨twoModelOnHyperplane β, twoModelOnHyperplane_isConeAlong β,
    twoModelOnHyperplane_not_coneAsymptoticIn_identityChart β⟩

end ConicalKahler.ConeAsymptotic
