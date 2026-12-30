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

/-- `cone_vertex_decay` at any vertex point `p` and any radius `R`. -/
theorem vertex_expansion [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) {p : RealConeModel κ ι}
    (hp : ∀ a, p.cone a = 0) {R : ℝ} (hR : 0 < R) {h : L2Pair volume (ball (coordIso e p) R)}
    (hh : (coneCoeff β e).IsWeakSolution 0 h) :
    ∃ P ∈ explicitH2 β,
      scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R) R ≤
        scaledNormSq h.fst (ball (coordIso e p) R) R ∧
      ∀ r : ℝ, 0 < r → r ≤ R →
        scaledNormSq (fun x => h.fst x - P ((coordIso e).symm x - p)) (ball (coordIso e p) r) r ≤
          (r / R) ^ (2 * (2 + μ)) * scaledNormSq h.fst (ball (coordIso e p) R) R := by sorry

end ConicalKahler.Sobolev
