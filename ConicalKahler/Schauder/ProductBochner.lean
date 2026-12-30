module

public import ConicalKahler.Schauder.Statement

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The singular set does not contribute to the divergence theorem for bounded fields. -/
theorem integral_divergence_eq_zero [NeZero d] (e : RealConeIndex κ ι ≃ Fin d)
    {W : RealConeModel κ ι → RealConeModel κ ι} (hW : ContDiffOn ℝ 1 W (regularModel κ ι))
    (hb : ∃ M : ℝ, ∀ y ∈ regularModel κ ι, ‖W y‖ ≤ M) (hs : ∃ R : ℝ, ∀ y, R < ‖y‖ → W y = 0)
    (hi : Integrable (fun y => divergence W y)) : ∫ y, divergence W y = 0 := by sorry

theorem circle_inequality {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ C : ℝ, ∀ z : ℝ → ℂ, ContDiff ℝ 1 z → (∀ t, z (t + 2 * Real.pi) = z t) →
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖z t‖ ^ 2 ≤
        C * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv z t + (b : ℂ) * Complex.I * z t‖ ^ 2 := by sorry

theorem product_bochner (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1) :
    ∃ C : ℝ, ∀ v : RealConeModel κ ι → ℝ, ContDiffOn ℝ 3 v (regularModel κ ι) →
      HasCompactSupport v →
      (∃ M : ℝ, ∀ y ∈ regularModel κ ι, |v y| ≤ M ∧ ‖fderiv ℝ v y‖ ≤ M ∧
        ∀ D : D2Op β ι, |D.eval v y| ≤ M) →
      ∀ D : D2Op β ι, ∫ y, D.eval v y ^ 2 ≤
        C * ∫ y, paperLaplacian β (fun c => v c.toModel) (polarOf y) ^ 2 := by sorry

end ConicalKahler.Sobolev
