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

/-- `r e^{iθ} ↦ r e^{itθ}`, `θ ∈ (-π, π]`. -/
def develop (t : ℝ) (w : ℂ) : ℂ := (‖w‖ : ℂ) * Complex.exp ((t * Complex.arg w : ℝ) * Complex.I)

/-- The cone factor `b` is developed onto a plane, which joins the Euclidean factor. -/
def flatten (β : κ → ConeAngle) (b : κ) (y : RealConeModel κ ι) :
    RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) :=
  ofCones (fun a => y.cone a.1) (Sum.elim y.eucl
    ![(develop (β b).beta (y.cone b)).re, (develop (β b).beta (y.cone b)).im])

theorem flatten_transport [NeZero d] (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d) (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {F : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω}
    (hv : (coneCoeff β e).IsWeakSolution F v) (Φ : 𝔼 → 𝔼)
    (hΦ : ∀ x, Φ x = coordIso e' (flatten β b ((coordIso e).symm x))) :
    IsOpen (Φ '' Ω) ∧ InjOn Φ Ω ∧
      ∃ (F' : Lp ℝ 2 (volume.restrict (Φ '' Ω))) (v' : L2Pair volume (Φ '' Ω)),
        (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution F' v' ∧
        (∀ᵐ x ∂volume.restrict Ω, F' (Φ x) = F x) ∧
        (∀ᵐ x ∂volume.restrict Ω, v'.fst (Φ x) = v.fst x) ∧
        ‖F'‖ ^ 2 = (β b).beta * ‖F‖ ^ 2 ∧ ‖v'.fst‖ ^ 2 = (β b).beta * ‖v.fst‖ ^ 2 := by sorry

theorem flatten_ball (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (t s : ℝ), 0 < t → p.cone b = (t : ℂ) → 0 < s →
      s ≤ t / 2 →
      (∀ y ∈ ball p s, y.cone b ∈ Complex.slitPlane ∧
        ‖flatten β b y - flatten β b p‖ ≤ ‖y - p‖) ∧
      ball (flatten β b p) (c * s) ⊆ flatten β b '' ball p s := by sorry

/-- The operators of `𝒟₂` after flattening the factor `b`. -/
theorem eval_flatten (β : κ → ConeAngle) (b : κ) (D : D2Op β ι) :
    ∃ (m : Fin 3 → ℝ → ℝ) (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ),
      (∀ j, Differentiable ℝ (m j) ∧ ∀ t, |m j t| ≤ M ∧ |deriv (m j) t| ≤ M) ∧
      (∀ j, Differentiable ℝ (m₁ j) ∧ ∀ t, |m₁ j t| ≤ M ∧ |deriv (m₁ j) t| ≤ M) ∧
      ∀ (U : RealConeModel κ ι → ℝ) (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
        (y : RealConeModel κ ι), y ∈ regularModel κ ι → y.cone b ∈ Complex.slitPlane →
        ContDiffAt ℝ 2 U' (flatten β b y) → U =ᶠ[𝓝 y] (fun z => U' (flatten β b z)) →
        D.eval U y = ∑ j, m j (y.cone b).arg * (D' j).eval U' (flatten β b y) +
          ‖y.cone b‖⁻¹ * ∑ i, m₁ i (y.cone b).arg *
            fderiv ℝ U' (flatten β b y) (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) := by sorry

end ConicalKahler.Sobolev
