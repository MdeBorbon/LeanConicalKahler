module

public import ConicalKahler.Schauder.Euclid
public import ConicalKahler.Schauder.Flatten

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem exists_isRep [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {f : RealConeModel κ ι → ℝ}
    (hf : ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α)
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) : ∃ U, IsRep e v U := by sorry

theorem IsRep.contDiffOn_three [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ} (hf : ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι))
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    ContDiffOn ℝ 3 U (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by sorry

end ConicalKahler.Sobolev
