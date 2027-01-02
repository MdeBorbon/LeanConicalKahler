module

public import ConicalKahler.Laplacian.IntrinsicHessianOps

/-!
# Numerical intrinsic-Hessian and `𝒟₂` dictionary tests

The computations use regular polar points only.  They cover angles above, at, and below `1/2`,
mixed derivatives on a product, the first-order correction in a pure conical operator, and the
divergent intrinsic-Hessian integral for a linear coordinate.
-/

@[expose] public section

noncomputable section

open ConicalKahler ConicalKahler.IntrinsicHessian ConicalKahler.IntrinsicHessianOps
open MeasureTheory Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Test.M10.Hessian

/-- Angle `2/3` on one cone factor. -/
noncomputable def angleTwoThirds : Fin 1 → ConeAngle := fun _ => ⟨2 / 3, by norm_num⟩

/-- Angle `1/2` on one cone factor. -/
noncomputable def angleHalf : Fin 1 → ConeAngle := fun _ => ⟨1 / 2, by norm_num⟩

/-- Angle `1/3` on one cone factor. -/
noncomputable def angleThird : Fin 1 → ConeAngle := fun _ => ⟨1 / 3, by norm_num⟩

/-- Angle `1` on one cone factor. -/
noncomputable def angleOne : Fin 1 → ConeAngle := fun _ => ⟨1, by norm_num⟩

/-- Two distinct angles on a product. -/
noncomputable def productAngles : Fin 2 → ConeAngle :=
  ![⟨1 / 2, by norm_num⟩, ⟨1 / 3, by norm_num⟩]

/-- A regular point with radius `2`, angle `0`, and Euclidean coordinate `3`. -/
noncomputable def samplePoint : PolarPoint (Fin 1) (Fin 1) := fun k =>
  match k with
  | .r _ => 2
  | .θ _ => 0
  | .s _ => 3

/-- A regular point on the two-cone product, with radii `2` and `3`. -/
noncomputable def productPoint : PolarPoint (Fin 2) (Fin 1) := fun k =>
  match k with
  | .r a => if a = 0 then 2 else 3
  | .θ _ => 0
  | .s _ => 4

/-- The sample point is in the regular polar domain. -/
theorem samplePoint_mem_regular : samplePoint ∈ regularPolar (Fin 1) (Fin 1) := by
  intro a
  fin_cases a
  norm_num [samplePoint]

/-- The product sample point has both radii strictly positive. -/
theorem productPoint_mem_regular : productPoint ∈ regularPolar (Fin 2) (Fin 1) := by
  intro a
  fin_cases a <;> norm_num [productPoint]

/-- For `β = 2/3`, the angular Hessian of `r cos θ` at `(2,0)` is `-5/8`. -/
theorem linear_angular_twoThirds :
    orthHess angleTwoThirds (.θ 0) (.θ 0)
      (coordRePolar (κ := Fin 1) (ι := Fin 1) 0) samplePoint = -5 / 8 := by
  rw [orthHess_coordRePolar_tt angleTwoThirds 0 samplePoint (by norm_num [samplePoint])]
  norm_num [samplePoint, angleTwoThirds]

/-- For `β = 1/2`, the angular Hessian of `r cos θ` at `(2,0)` is `-3/2`. -/
theorem linear_angular_half :
    orthHess angleHalf (.θ 0) (.θ 0)
      (coordRePolar (κ := Fin 1) (ι := Fin 1) 0) samplePoint = -3 / 2 := by
  rw [orthHess_coordRePolar_tt angleHalf 0 samplePoint (by norm_num [samplePoint])]
  norm_num [samplePoint, angleHalf]

/-- For `β = 1/3`, the angular Hessian of `r cos θ` at `(2,0)` is `-4`. -/
theorem linear_angular_third :
    orthHess angleThird (.θ 0) (.θ 0)
      (coordRePolar (κ := Fin 1) (ι := Fin 1) 0) samplePoint = -4 := by
  rw [orthHess_coordRePolar_tt angleThird 0 samplePoint (by norm_num [samplePoint])]
  norm_num [samplePoint, angleThird]

/-- In the Euclidean case `β = 1`, this intrinsic angular component vanishes. -/
theorem linear_angular_euclidean :
    orthHess angleOne (.θ 0) (.θ 0)
      (coordRePolar (κ := Fin 1) (ι := Fin 1) 0) samplePoint = 0 := by
  rw [orthHess_coordRePolar_tt angleOne 0 samplePoint (by norm_num [samplePoint])]
  norm_num [samplePoint, angleOne]

/-- The pure angular operator at `β = 1/3`. -/
noncomputable def pureAngularThird : D2Op angleThird (Fin 1) :=
  .θθPure 0 (by norm_num [angleThird])

/-- The pure angular operator includes the first-order correction: its value here is `-1/2`. -/
theorem pure_angular_third_value :
    pureAngularThird.apply (coordRePolar (κ := Fin 1) (ι := Fin 1) 0) samplePoint = -1 / 2 := by
  simp only [pureAngularThird, D2Op.apply]
  rw [pd_theta_pd_theta_coordRePolar]
  norm_num [samplePoint]

/-- The trace identity specialised to the regular sample point. -/
theorem trace_at_sample (U : PolarPoint (Fin 1) (Fin 1) → ℝ) :
    (orthHess angleTwoThirds (.r 0) (.r 0) U samplePoint +
      orthHess angleTwoThirds (.θ 0) (.θ 0) U samplePoint) +
      ∑ i : Fin 1, orthHess angleTwoThirds (.s i) (.s i) U samplePoint =
        paperLaplacian angleTwoThirds U samplePoint := by
  simpa [Fin.sum_univ_one] using
    (orthHess_trace_eq_paperLaplacian angleTwoThirds U samplePoint_mem_regular)

/-- A function with a mixed radial-angular derivative on two distinct cone factors. -/
noncomputable def mixedPolar : PolarPoint (Fin 2) (Fin 1) → ℝ :=
  fun c => c (.r 0) * c (.θ 1)

/-- The first angular derivative of `mixedPolar`. -/
theorem pd_theta_one_mixed (c : PolarPoint (Fin 2) (Fin 1)) :
    pd (.θ 1) mixedPolar c = c (.r 0) := by
  simp [mixedPolar, pd]

/-- The mixed derivative `∂_{r₀}∂_{θ₁}` of `mixedPolar` is one. -/
theorem pd_r_zero_theta_one_mixed (c : PolarPoint (Fin 2) (Fin 1)) :
    pd (.r 0) (pd (.θ 1) mixedPolar) c = 1 := by
  have h : pd (.θ 1) mixedPolar = fun d => d (.r 0) := by
    funext d
    exact pd_theta_one_mixed d
  rw [h]
  simp [pd]

/-- A mixed conical-conical `𝒟₂` operator has value `1/3` at the product sample point. -/
theorem mixed_rθ_value :
    (D2Op.rθ 0 1 (by decide) : D2Op productAngles (Fin 1)).apply mixedPolar productPoint = 1 / 3 := by
  rw [D2Op.apply_rθ productAngles 0 1 (by decide) mixedPolar (c := productPoint)
    (by norm_num [productPoint])]
  rw [orthHess_rθ_of_ne productAngles 0 1 (by decide) mixedPolar productPoint]
  rw [pd_r_zero_theta_one_mixed]
  norm_num [productPoint, productAngles]

/-- The full `𝒟₂` dictionary applies at the regular point of the mixed product. -/
theorem dictionary_mixed_product (U : PolarPoint (Fin 2) (Fin 1) → ℝ)
    (D : D2Op productAngles (Fin 1)) :
    D.apply U productPoint = d2ToOrthHess productAngles U productPoint D := by
  exact D2Op.apply_eq_dictionary productAngles U productPoint_mem_regular D

/-- Angle `2/3` on the single two-dimensional cone used for the integral computation. -/
noncomputable def unitTwoThirds : Unit → ConeAngle := fun _ => ⟨2 / 3, by norm_num⟩

/-- Angle `1/2` on the single two-dimensional cone used for the integral computation. -/
noncomputable def unitHalf : Unit → ConeAngle := fun _ => ⟨1 / 2, by norm_num⟩

/-- Angle `1/3` on the single two-dimensional cone used for the integral computation. -/
noncomputable def unitThird : Unit → ConeAngle := fun _ => ⟨1 / 3, by norm_num⟩

/-- The squared angular intrinsic Hessian of the linear coordinate, integrated on the unit ball. -/
noncomputable def singleConeHessianIntegral (β : Unit → ConeAngle) : ℝ≥0∞ :=
  ∫⁻ y in Metric.ball (0 : RealConeModel Unit Empty) 1,
    ENNReal.ofReal ((orthHess β (.θ ()) (.θ ())
      (coordRePolar (κ := Unit) (ι := Empty) ()) (polarOfM3 y)) ^ 2)
    ∂(productConeVolume (ι := Empty) β)

/-- For `β = 2/3`, the linear coordinate has divergent intrinsic-Hessian `L²` integral. -/
theorem singleCone_integral_twoThirds : singleConeHessianIntegral unitTwoThirds = ⊤ := by
  simpa [singleConeHessianIntegral] using
    (lintegral_singleCone_hessian_coordRe_sq unitTwoThirds (by norm_num [unitTwoThirds]))

/-- For `β = 1/2`, the linear coordinate has divergent intrinsic-Hessian `L²` integral. -/
theorem singleCone_integral_half : singleConeHessianIntegral unitHalf = ⊤ := by
  simpa [singleConeHessianIntegral] using
    (lintegral_singleCone_hessian_coordRe_sq unitHalf (by norm_num [unitHalf]))

/-- For `β = 1/3`, the linear coordinate has divergent intrinsic-Hessian `L²` integral. -/
theorem singleCone_integral_third : singleConeHessianIntegral unitThird = ⊤ := by
  simpa [singleConeHessianIntegral] using
    (lintegral_singleCone_hessian_coordRe_sq unitThird (by norm_num [unitThird]))

end ConicalKahler.Test.M10.Hessian
