module

public import ConicalKahler.Schauder.Regularity
public import ConicalKahler.Schauder.HarmonicBound
public import ConicalKahler.Schauder.ProductBochner

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem hessian_bound [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ)
      (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
      (v : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ), 0 < R →
      (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) (ball p (c * R)) ∧
      ∫ y in ball p (c * R), D.eval U y ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by sorry

end ConicalKahler.Sobolev
