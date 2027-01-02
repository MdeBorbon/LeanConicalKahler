module

public import ConicalKahler.Schauder.MixedStratumVanishing

/-!
# Concrete tests for the mixed-stratum vanishing module

The mixed-operator predicates and the annihilation of `explicitH2` polynomials are
instantiated on `C(S¹_{π}) × C(S¹_{2π/3}) × ℝ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open ConicalKahler ConicalKahler.Sobolev
open RealConeModel
open ConicalKahler.Sobolev.MixedStratumVanishing
open scoped Real InnerProductSpace

namespace ConicalKahler.Test.MixedStratum

/-- Two cone factors with angles `1/2` and `1/3`, and one Euclidean line. -/
noncomputable def productAngles : Fin 2 → ConeAngle :=
  ![⟨1 / 2, by norm_num⟩, ⟨1 / 3, by norm_num⟩]

/-- A regular point with both cone coordinates equal to `1`. -/
noncomputable def regPoint : RealConeModel (Fin 2) (Fin 1) :=
  RealConeModel.ofCones (fun _ => (1 : ℂ)) (fun _ => 0)

lemma regPoint_mem_regular : regPoint ∈ regularModel (Fin 2) (Fin 1) := by
  intro a
  change (1 : ℂ) ≠ 0
  norm_num

/-- Every monotone coordinate operator is mixed. -/
example : MixedAtCone (β := productAngles) (ι := Fin 1) 0 (D2Op.rs 0 0) := rfl

/-- Cross-cone operators involving the selected factor are mixed at it. -/
example : MixedAtCone (β := productAngles) (ι := Fin 1) 0
    (D2Op.rr 0 1 (by decide : (0 : Fin 2) ≠ 1)) := Or.inl rfl

/-- Pure Euclidean derivatives are not mixed. -/
example : ¬ MixedAtCone (β := productAngles) (ι := Fin 1) 0 (D2Op.ss 0 0) := id

/-- The cross-cone operator `∂²_{r₀ ∂r₁}` annihilates `r₀² - r₁²` at a regular point. -/
theorem mixed_rr_rsq_zero :
    (D2Op.rr (β := productAngles) 0 1 (by decide : (0 : Fin 2) ≠ 1)).eval
        (fun y : RealConeModel (Fin 2) (Fin 1) =>
          ‖y.cone 0‖ ^ 2 - ‖y.cone 1‖ ^ 2) regPoint = 0 :=
  mixed_eval_explicitH2_zero
    (β := productAngles)
    (D := D2Op.rr 0 1 (by decide : (0 : Fin 2) ≠ 1))
    (by simp [IsMixedD2])
    (rsq_sub_rsq_mem_explicitH2 (β := productAngles) 0 1)
    regPoint_mem_regular

/-- The mixed angular-Radial operator `(r₀ r₁)⁻¹ ∂²_{θ₀ θ₁}` also annihilates `r₀² - r₁²`. -/
theorem mixed_theta_theta_rsq_zero :
    (D2Op.θθ (β := productAngles) 0 1 (by decide : (0 : Fin 2) ≠ 1)).eval
        (fun y : RealConeModel (Fin 2) (Fin 1) =>
          ‖y.cone 0‖ ^ 2 - ‖y.cone 1‖ ^ 2) regPoint = 0 :=
  mixed_eval_explicitH2_zero
    (β := productAngles)
    (D := D2Op.θθ 0 1 (by decide : (0 : Fin 2) ≠ 1))
    (by simp [IsMixedD2])
    (rsq_sub_rsq_mem_explicitH2 (β := productAngles) 0 1)
    regPoint_mem_regular

end ConicalKahler.Test.MixedStratum
