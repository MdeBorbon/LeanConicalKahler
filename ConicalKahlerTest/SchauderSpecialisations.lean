module

public import ConicalKahler.Schauder.HolderEstimate

/-!
# Concrete Schauder and coordinate-Hessian specialisations

These tests instantiate the public theorems at borderline and small cone angles, at a product
with intersecting singular strata, and in the purely Euclidean case.  The centre-specific
statements make the arbitrary-centre content of `hessian_bound` explicit.
-/

@[expose] public section

noncomputable section

open ConicalKahler ConicalKahler.Sobolev MeasureTheory
open RealConeModel
open scoped Real InnerProductSpace

namespace ConicalKahler.Test.M10.Schauder

/-- One cone factor with `β = 2/3` and one Euclidean line. -/
noncomputable def angleTwoThirds : Fin 1 → ConeAngle := fun _ => ⟨2 / 3, by norm_num⟩

/-- One cone factor at the borderline `β = 1/2` and one Euclidean line. -/
noncomputable def angleHalf : Fin 1 → ConeAngle := fun _ => ⟨1 / 2, by norm_num⟩

/-- One cone factor with `β = 1/3 < 1/2` and one Euclidean line. -/
noncomputable def angleThird : Fin 1 → ConeAngle := fun _ => ⟨1 / 3, by norm_num⟩

/-- Two different cone factors, one borderline and one below `1/2`, and one Euclidean line. -/
noncomputable def productAngles : Fin 2 → ConeAngle :=
  ![⟨1 / 2, by norm_num⟩, ⟨1 / 3, by norm_num⟩]

/-- The empty angle family for a purely Euclidean model. -/
noncomputable def noConeAngles : Fin 0 → ConeAngle := fun a => a.elim0

/-- Coordinates `(x, y, s)` on a one-cone model. -/
noncomputable def coordsThree : RealConeIndex (Fin 1) (Fin 1) ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (by simp)

/-- Coordinates on the five-dimensional mixed product. -/
noncomputable def coordsFive : RealConeIndex (Fin 2) (Fin 1) ≃ Fin 5 :=
  Fintype.equivFinOfCardEq (by simp)

/-- The standard coordinates on `ℝ²`, with no cone factors. -/
noncomputable def coordsEuclideanTwo : RealConeIndex (Fin 0) (Fin 2) ≃ Fin 2 :=
  Equiv.emptySum _ _

/-- Theorem 1.1 for `C(S¹_{4π/3}) × ℝ`, with `μ = 1/2` and `α = 1/4`. -/
theorem schauder_twoThirds : SchauderEstimate angleTwoThirds coordsThree (1 / 4) := by
  have hβ : ∀ a, (angleTwoThirds a).beta < 1 := fun _ => by
    norm_num [angleTwoThirds]
  have hμ : ∀ a, (1 / 2 : ℝ) ≤ holderExponentBound (angleTwoThirds a).beta := fun _ => by
    norm_num [angleTwoThirds, holderExponentBound]
  exact theorem_1_1 (by norm_num : 2 ≤ 3) angleTwoThirds hβ coordsThree
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hμ
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)

/-- Theorem 1.1 at the borderline angle `β = 1/2`, with `μ = 1` and `α = 1/2`. -/
theorem schauder_half : SchauderEstimate angleHalf coordsThree (1 / 2) := by
  have hβ : ∀ a, (angleHalf a).beta < 1 := fun _ => by
    norm_num [angleHalf]
  have hμ : ∀ a, (1 : ℝ) ≤ holderExponentBound (angleHalf a).beta := fun _ => by
    norm_num [angleHalf, holderExponentBound]
  exact theorem_1_1 (by norm_num : 2 ≤ 3) angleHalf hβ coordsThree
    (by norm_num : (1 : ℝ) ≤ 1) hμ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)

/-- Theorem 1.1 for `β = 1/3`, where the pure conical operators belong to `𝒟₂`. -/
theorem schauder_third : SchauderEstimate angleThird coordsThree (1 / 2) := by
  have hβ : ∀ a, (angleThird a).beta < 1 := fun _ => by
    norm_num [angleThird]
  have hμ : ∀ a, (1 : ℝ) ≤ holderExponentBound (angleThird a).beta := fun _ => by
    norm_num [angleThird, holderExponentBound]
  exact theorem_1_1 (by norm_num : 2 ≤ 3) angleThird hβ coordsThree
    (by norm_num : (1 : ℝ) ≤ 1) hμ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)

/-- Theorem 1.1 on `C(S¹_π) × C(S¹_{2π/3}) × ℝ`, including their intersection stratum. -/
theorem schauder_mixed_product : SchauderEstimate productAngles coordsFive (1 / 2) := by
  have hβ : ∀ a, (productAngles a).beta < 1 := by
    intro a
    fin_cases a <;> norm_num [productAngles]
  have hμ : ∀ a, (1 : ℝ) ≤ holderExponentBound (productAngles a).beta := by
    intro a
    fin_cases a <;> norm_num [productAngles, holderExponentBound]
  exact theorem_1_1 (by norm_num : 2 ≤ 5) productAngles hβ coordsFive
    (by norm_num : (1 : ℝ) ≤ 1) hμ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)

/-- The purely Euclidean specialisation on `ℝ²`, with no cone factors. -/
theorem schauder_euclidean_two : SchauderEstimate noConeAngles coordsEuclideanTwo (1 / 2) := by
  exact theorem_1_1 (by norm_num : 2 ≤ 2) noConeAngles (fun a => a.elim0) coordsEuclideanTwo
    (by norm_num : (1 : ℝ) ≤ 1) (fun a => a.elim0)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)

/-- The coordinate-Hessian estimate at an explicitly nonvertex centre. -/
theorem hessian_nonvertex_twoThirds (p : RealConeModel (Fin 1) (Fin 1))
    (_hp : p.cone 0 ≠ 0) :
    ∃ C c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R →
      HessianBoundAt angleTwoThirds coordsThree C c p R := by
  have hβ : ∀ a, (angleTwoThirds a).beta < 1 := fun _ => by
    norm_num [angleTwoThirds]
  obtain ⟨C, c, hc, h⟩ := hessian_bound (d := 3) (by norm_num) angleTwoThirds hβ coordsThree
  refine ⟨C, c, hc, ?_⟩
  intro R hR F v U hv hU D
  exact h p R F v U hR hv hU D

/-- The coordinate-Hessian estimate at the intersection of both singular strata. -/
theorem hessian_intersection_product (p : RealConeModel (Fin 2) (Fin 1))
    (_hp : ∀ a, p.cone a = 0) :
    ∃ C c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R →
      HessianBoundAt productAngles coordsFive C c p R := by
  have hβ : ∀ a, (productAngles a).beta < 1 := by
    intro a
    fin_cases a <;> norm_num [productAngles]
  obtain ⟨C, c, hc, h⟩ := hessian_bound (d := 5) (by norm_num) productAngles hβ coordsFive
  refine ⟨C, c, hc, ?_⟩
  intro R hR F v U hv hU D
  exact h p R F v U hR hv hU D

/-- At `β = 1/2`, the strict inequality required by a pure conical constructor fails. -/
theorem pure_conical_excluded_at_half : ¬ (angleHalf 0).beta < 1 / 2 := by
  norm_num [angleHalf]

/-- At `β = 1/3`, the pure radial operator is an explicit member of `𝒟₂`. -/
noncomputable def pureRadialAtThird : D2Op angleThird Empty :=
  .rrPure 0 (by norm_num [angleThird])

end ConicalKahler.Test.M10.Schauder
