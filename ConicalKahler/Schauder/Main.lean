module

public import ConicalKahler.Schauder.Telescope
public import ConicalKahler.Schauder.Regularity
public import ConicalKahler.Schauder.HarmonicHolder
public import ConicalKahler.Schauder.HessianBound

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- **Theorem 1.1** (de Borbon–Edwards). -/
theorem theorem_1_1 [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (hα0 : 0 < α) (hαμ : α < μ) :
    SchauderEstimate β e α := by sorry

end ConicalKahler.Sobolev
