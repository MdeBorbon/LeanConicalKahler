module

public import ConicalKahler.Sobolev.VertexDecay
public import ConicalKahler.Sobolev.Translation

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- `(D U)(y)` for `D ∈ 𝒟₂`, a function `U` on the real model and a regular point `y`. -/
def _root_.ConicalKahler.D2Op.eval {β : κ → ConeAngle} (D : D2Op β ι) (U : RealConeModel κ ι → ℝ)
    (y : RealConeModel κ ι) : ℝ :=
  D.apply (fun c => U c.toModel) (polarOf y)

/-- `U` represents `v` on `Ω` and is `C²` off the singular set. -/
structure IsRep (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : L2Pair volume Ω) (U : RealConeModel κ ι → ℝ) : Prop where
  ae_eq : (v.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
    fun x => U ((coordIso e).symm x)
  contDiffOn : ContDiffOn ℝ 2 U (coordIso e ⁻¹' Ω ∩ regularModel κ ι)

/-- The conclusion of **Theorem 1.1** (de Borbon–Edwards) for the exponent `α`, with radii
`0 < ρ ≤ 1/2`. The equation is `Δ u = f`; `H` bounds the pointwise Hölder coefficient of `f` at
`x`; balls and Hölder norms use the cone distance, integrals use Lebesgue measure. -/
def SchauderEstimate [NeZero d] (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (α : ℝ) :
    Prop :=
  ∃ C : ℝ, ∀ (f : RealConeModel κ ι → ℝ) (F : Lp ℝ 2 (volume.restrict (ball (0 : 𝔼) 2)))
    (u : L2Pair volume (ball (0 : 𝔼) 2)),
    (∃ H₀ : ℝ, ∀ y ∈ ball (0 : RealConeModel κ ι) 2, ∀ z ∈ ball (0 : RealConeModel κ ι) 2,
      |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk z) ^ α) →
    (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 2)] (fun x => f ((coordIso e).symm x)) →
    (coneCoeff β e).IsWeakSolution (-F) u →
    ∃ U : RealConeModel κ ι → ℝ, IsRep e u U ∧
      ∀ x ∈ ball (0 : RealConeModel κ ι) 1, ∀ H : ℝ, 0 ≤ H →
        (∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
          |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α) →
        ∀ D : D2Op β ι, ∃ τ K : ℝ, 0 ≤ K ∧ |τ| + K ≤ C * (|f x| + H + ‖u.fst‖) ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
            IntegrableOn (fun y => (D.eval U y - τ) ^ 2)
              (ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) ρ) ∧
            √((ρ ^ d)⁻¹ * ∫ y in ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) ρ,
              (D.eval U y - τ) ^ 2) ≤ K * ρ ^ α

end ConicalKahler.Sobolev

