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

/-- A solution as a sum of weakly harmonic pieces on dyadic balls. -/
theorem telescope [NeZero d] (c : CoeffField 𝔼 volume) {α : ℝ} (hα0 : 0 < α) :
    ∃ C : ℝ, ∀ (x : 𝔼) (r H : ℝ) (g : Lp ℝ 2 (volume.restrict (ball x r)))
      (u : L2Pair volume (ball x r)), 0 < r → 0 ≤ H → c.IsWeakSolution g u →
      (∀ s : ℝ, 0 < s → s ≤ r → √(scaledNormSq g (ball x s) s) ≤ H * s ^ α) →
      ∃ (h₀ : L2Pair volume (ball x r)) (w : ∀ k : ℕ, L2Pair volume (ball x (r / 2 ^ k)))
        (G : ∀ k : ℕ, L2Pair volume (ball x (r / 2 ^ (k + 1)))),
        c.IsWeakSolution 0 h₀ ∧
        √(scaledNormSq h₀.fst (ball x r) r) ≤
          √(scaledNormSq u.fst (ball x r) r) + C * H * r ^ (2 + α) ∧
        (∀ k, c.IsWeakSolution 0 (G k) ∧
          √(scaledNormSq (G k).fst (ball x (r / 2 ^ (k + 1))) (r / 2 ^ (k + 1))) ≤
            C * H * (r / 2 ^ k) ^ (2 + α)) ∧
        (∀ k, (∃ gk : Lp ℝ 2 (volume.restrict (ball x (r / 2 ^ k))),
            (gk : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x (r / 2 ^ k))] g ∧
            c.IsWeakSolution gk (w k)) ∧
          √(scaledNormSq (w k).fst (ball x (r / 2 ^ k)) (r / 2 ^ k)) ≤
            C * H * (r / 2 ^ k) ^ (2 + α)) ∧
        ∀ m : ℕ, ∀ᵐ y ∂volume.restrict (ball x (r / 2 ^ m)),
          u.fst y = (w m).fst y + h₀.fst y - ∑ k ∈ Finset.range m, (G k).fst y := by sorry

end ConicalKahler.Sobolev
