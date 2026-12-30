module

public import ConicalKahler.Schauder.HarmonicBound

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem harmonic_holder [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ)
      (h : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ), 0 < R →
      (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
      (∀ D : D2Op β ι, ∃ τ : ℝ,
        |τ| ≤ C * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
        ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R → |D.eval U y - τ| ≤
          C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R)) ∧
      ∀ i : ι, ∃ τ : ℝ,
        |τ| ≤ C * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
        ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R →
          |fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
            C * (‖y - p‖ / R) ^ μ * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) := by sorry

end ConicalKahler.Sobolev
