module

public import ConicalKahler.Schauder.VertexAt
public import ConicalKahler.Schauder.ExpansionC2
public import ConicalKahler.Schauder.Telescope

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem exists_isRep_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {Ω : Set 𝔼} (hΩ : IsOpen Ω) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {f : RealConeModel κ ι → ℝ}
    (hf : ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α)
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) : ∃ U, IsRep e v U := by sorry

theorem IsRep.contDiffOn_three_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ} (hf : ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι))
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    ContDiffOn ℝ 3 U (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by sorry

theorem harmonic_bound_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] :
    ∃ C : ℝ, ∀ (p : RealConeModel κ ι) (R : ℝ) (h : L2Pair volume (ball (coordIso e p) R))
      (U : RealConeModel κ ι → ℝ), p ∈ regularModel κ ι → 0 < R →
      (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
      |U p| ≤ C * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
      ‖fderiv ℝ U p‖ ≤ C * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
      ∀ D : D2Op β ι, |D.eval U p| ≤ C * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R) := by sorry

theorem harmonic_holder_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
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
