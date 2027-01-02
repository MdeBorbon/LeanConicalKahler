module

public import ConicalKahler.Schauder.RadiusUpgrade
public import ConicalKahler.Schauder.RadiusCounterexample

noncomputable section

open ConicalKahler ConicalKahler.Sobolev MeasureTheory
open RealConeModel

namespace ConicalKahler.Test.M3Radius

/-- One cone of angle `4π/3` and one Euclidean line. -/
noncomputable def angleTwoThirds : Fin 1 → ConeAngle :=
  fun _ => ⟨2 / 3, by norm_num⟩

/-- Coordinates `(x, y, s)` on the three-dimensional model. -/
noncomputable def coordsThree : RealConeIndex (Fin 1) (Fin 1) ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (by simp)

lemma angleTwoThirds_lt_one : ∀ a, (angleTwoThirds a).beta < 1 := by
  intro a
  norm_num [angleTwoThirds]

lemma half_le_holderExponentBound_twoThirds :
    ∀ a, (1 / 2 : ℝ) ≤ holderExponentBound (angleTwoThirds a).beta := by
  intro a
  norm_num [angleTwoThirds, holderExponentBound]

/-- The fixed-radius theorem at `ρStar = 3/4`. -/
theorem theorem_1_1_upTo_threeQuarters :
    SchauderEstimateUpTo angleTwoThirds coordsThree (1 / 4) (3 / 4) := by
  exact theorem_1_1_upTo (d := 3) (by norm_num) angleTwoThirds angleTwoThirds_lt_one
    coordsThree (μ := 1 / 2) (α := 1 / 4) (ρStar := 3 / 4)
    (by norm_num) half_le_holderExponentBound_twoThirds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At `ρStar = 1/2`, the upgraded predicate is exactly the frozen one. -/
theorem schauderEstimateUpTo_half_iff_twoThirds :
    SchauderEstimateUpTo angleTwoThirds coordsThree (1 / 4) (1 / 2) ↔
      SchauderEstimate angleTwoThirds coordsThree (1 / 4) :=
  schauderEstimateUpTo_half_iff angleTwoThirds coordsThree (1 / 4)

/-- The half-radius instance obtained through the proved equivalence. -/
theorem theorem_1_1_upTo_half :
    SchauderEstimateUpTo angleTwoThirds coordsThree (1 / 4) (1 / 2) := by
  apply schauderEstimateUpTo_half_iff_twoThirds.mpr
  exact theorem_1_1 (d := 3) (by norm_num) angleTwoThirds angleTwoThirds_lt_one
    coordsThree (μ := 1 / 2) (α := 1 / 4) (by norm_num)
    half_le_holderExponentBound_twoThirds (by norm_num) (by norm_num)

end ConicalKahler.Test.M3Radius

noncomputable section

open ConicalKahler ConicalKahler.Sobolev MeasureTheory Metric
open RealConeModel

namespace ConicalKahler.Test.M3Counterexample

open ConicalKahler.Sobolev.M9Radius

/-- The unrestricted-radius estimate is false at the concrete exponent `α = 1/4`. -/
theorem not_unrestrictedSchauderEstimate_betaHalf_quarter :
    ¬ UnrestrictedSchauderEstimate betaHalf coordsFour (1 / 4) :=
  not_unrestrictedSchauderEstimate_betaHalf (1 / 4) (by norm_num)

/-- The explicit counterexample family has the stated `∂_s²` value on the vertex stratum. -/
lemma eval_ss_counterU_vertexPoint (N s t : ℝ) :
    (D2Op.ss (β := betaHalf) 0 0).eval (counterU N) (vertexPoint s t) =
      N ^ 2 * (Real.exp (N * (s - 2)) * Real.cos (N * t)) := by
  rw [eval_ss_counterU]
  rfl

/-- The first admissible counterexample radius is strictly between zero and one. -/
lemma rhoN_four_bounds : 0 < rhoN (4 : ℝ) ∧ rhoN (4 : ℝ) < 1 := by
  exact ⟨rhoN_pos (by norm_num), rhoN_lt_one (by norm_num)⟩

/-- The corresponding centre lies in the unit ball. -/
lemma xN_four_mem_ball : xN (4 : ℝ) ∈ ball (0 : RealConeModel (Fin 1) (Fin 2)) 1 :=
  xN_mem_ball (by norm_num)

end ConicalKahler.Test.M3Counterexample
