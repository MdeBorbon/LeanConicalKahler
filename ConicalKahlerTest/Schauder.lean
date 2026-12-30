module

public import ConicalKahler

/-!
# Theorem 1.1 on `C(S¹_{4π/3}) × ℝ`

The model `C(S¹_{4π/3}) × ℝ` has one cone factor of angle `4π/3` (`β = 2/3`) and one Euclidean
line; in real coordinates it is `ℝ³`. The cone Hölder exponent bound is
`holderExponentBound (2/3) = 1/2`, so Theorem 1.1 applies with `μ = 1/2`, `α = 1/4`.
-/

namespace ConicalKahler.Test

open ConicalKahler ConicalKahler.Sobolev MeasureTheory
open scoped Real InnerProductSpace

/-- One cone of angle `4π/3`: `β = 2/3`. -/
noncomputable def angle4pi3 : Fin 1 → ConeAngle := fun _ => ⟨2 / 3, by norm_num⟩

/-- A numbering of the three real coordinates `(x, y, s)`. -/
noncomputable def coords3 : RealConeIndex (Fin 1) (Fin 1) ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (by simp)

example : holderExponentBound (2 / 3 : ℝ) = 1 / 2 := by
  norm_num [holderExponentBound]

/-- **Theorem 1.1** on `C(S¹_{4π/3}) × ℝ` with `μ = 1/2`, `α = 1/4`. -/
example : SchauderEstimate angle4pi3 coords3 (1 / 4) := by
  have hβ : ∀ a, (angle4pi3 a).beta < 1 := fun _ => by norm_num [angle4pi3]
  have hμ : ∀ a, (1 / 2 : ℝ) ≤ holderExponentBound (angle4pi3 a).beta := fun _ => by
    norm_num [angle4pi3, holderExponentBound]
  exact theorem_1_1 (by norm_num : 2 ≤ 3) angle4pi3 hβ coords3
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hμ
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)

end ConicalKahler.Test
