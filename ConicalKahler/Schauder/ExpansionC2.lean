module

public import ConicalKahler.Schauder.Statement
public import ConicalKahler.Schauder.ExpansionC2Aux

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Expansions of order `2 + α` at every point give a `C²` representative. -/
theorem contDiffOn_of_expansion [NeZero d] {α : ℝ} (hα0 : 0 < α) :
    ∃ C : ℝ, ∀ (Ω : Set 𝔼) (u a : 𝔼 → ℝ) (L : 𝔼 → 𝔼 →L[ℝ] ℝ) (Q : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)
      (A r₀ : ℝ), IsOpen Ω → 0 < r₀ → 0 ≤ A → (∀ y v w, Q y v w = Q y w v) →
      (∀ y ∈ Ω, MemLp u 2 (volume.restrict (ball y r₀))) →
      (∀ y ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        √(scaledNormSq (fun x => u x - (a y + L y (x - y) + Q y (x - y) (x - y) / 2)) (ball y r) r) ≤
          A * r ^ (2 + α)) →
      u =ᵐ[volume.restrict Ω] a ∧ (∀ y ∈ Ω, HasFDerivAt a (L y) y ∧ HasFDerivAt L (Q y) y) ∧
      ∀ y ∈ Ω, ∀ y' ∈ Ω, ‖y - y'‖ ≤ r₀ / 2 → ‖Q y - Q y'‖ ≤ C * A * ‖y - y'‖ ^ α :=
  contDiffOn_of_expansion_m1 (d := d) hα0

end ConicalKahler.Sobolev
