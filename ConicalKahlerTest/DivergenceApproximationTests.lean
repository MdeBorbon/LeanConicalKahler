module

public import ConicalKahler.Schauder.DivergenceFactor
public import ConicalKahler.Schauder.Approximation

noncomputable section

open ConicalKahler ConicalKahler.Sobolev MeasureTheory Metric
open RealConeModel
open ConicalKahler.Sobolev.SwarmM6Factor

namespace ConicalKahler.Test.M3Divergence

/-- One cone factor with `β = 2/3`. -/
noncomputable def oneAngle : Unit → ConeAngle :=
  fun _ => ⟨2 / 3, by norm_num⟩

/-- Two cone factors and one Euclidean line. -/
noncomputable def productAngles : Fin 2 → ConeAngle :=
  ![⟨1 / 2, by norm_num⟩, ⟨1 / 3, by norm_num⟩]

/-- The factorwise Bochner identity on one cone. -/
theorem divergence_factorW_eq_oneCone {v : RealConeModel Unit Empty → ℝ}
    {y : RealConeModel Unit Empty} (hy : y ∈ regularModel Unit Empty)
    (hv : ContDiffOn ℝ 3 v (regularModel Unit Empty)) :
    divergence (factorW oneAngle () v) y =
      factorLap oneAngle () v y ^ 2 - factorHessNormSq oneAngle () v y :=
  divergence_factorW_eq oneAngle () hy hv

/-- The factorwise Bochner identity on the first factor of a product. -/
theorem divergence_factorW_eq_product {v : RealConeModel (Fin 2) (Fin 1) → ℝ}
    {y : RealConeModel (Fin 2) (Fin 1)} (hy : y ∈ regularModel (Fin 2) (Fin 1))
    (hv : ContDiffOn ℝ 3 v (regularModel (Fin 2) (Fin 1))) :
    divergence (factorW productAngles 0 v) y =
      factorLap productAngles 0 v y ^ 2 - factorHessNormSq productAngles 0 v y :=
  divergence_factorW_eq productAngles 0 hy hv

/-- The integrated cutoff inequality on one cone. -/
theorem integrated_cutoff_inequality_oneCone {v ψ : RealConeModel Unit Empty → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel Unit Empty))
    (hψ : ContDiffOn ℝ 1 ψ (regularModel Unit Empty))
    (hψs : HasCompactSupport ψ) (hψreg : tsupport ψ ⊆ regularModel Unit Empty) :
    (∫ y, ψ y ^ 2 * factorHessNormSq oneAngle () v y) ≤
      2 * (∫ y, ψ y ^ 2 * factorLap oneAngle () v y ^ 2) +
        4 * (∫ y, factorGradSq oneAngle () ψ y * factorGradSq oneAngle () v y) :=
  integrated_cutoff_inequality oneAngle () hv hψ hψs hψreg

/-- The integrated cutoff inequality on a two-cone product. -/
theorem integrated_cutoff_inequality_product {v ψ : RealConeModel (Fin 2) (Fin 1) → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel (Fin 2) (Fin 1)))
    (hψ : ContDiffOn ℝ 1 ψ (regularModel (Fin 2) (Fin 1)))
    (hψs : HasCompactSupport ψ) (hψreg : tsupport ψ ⊆ regularModel (Fin 2) (Fin 1)) :
    (∫ y, ψ y ^ 2 * factorHessNormSq productAngles 0 v y) ≤
      2 * (∫ y, ψ y ^ 2 * factorLap productAngles 0 v y ^ 2) +
        4 * (∫ y, factorGradSq productAngles 0 ψ y * factorGradSq productAngles 0 v y) :=
  integrated_cutoff_inequality productAngles 0 hv hψ hψs hψreg

end ConicalKahler.Test.M3Divergence

noncomputable section

open ConicalKahler ConicalKahler.Sobolev MeasureTheory Metric
open RealConeModel
open ConicalKahler.Sobolev.M4Approx
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Test.M3Approximation

/-- One cone of angle `4π/3` and one Euclidean line. -/
noncomputable def angleTwoThirds : Fin 1 → ConeAngle :=
  fun _ => ⟨2 / 3, by norm_num⟩

/-- Coordinates `(x, y, s)` on the three-dimensional model. -/
noncomputable def coordsThree : RealConeIndex (Fin 1) (Fin 1) ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (by simp)

local notation "𝕄" => RealConeModel (Fin 1) (Fin 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The zero right-hand side on the unit ball. -/
def zeroF : Lp ℝ 2 (volume.restrict (ball (coordIso coordsThree (0 : 𝕄)) 1)) := 0

/-- The zero Sobolev pair on the unit ball. -/
def zeroV : L2Pair volume (ball (coordIso coordsThree (0 : 𝕄)) 1) := 0

lemma zeroV_isWeakSolution :
    (coneCoeff angleTwoThirds coordsThree).IsWeakSolution zeroF zeroV := by
  constructor
  · exact (W12 volume _).zero_mem
  · intro φ hφ
    simp [zeroF, zeroV]

/-- The weak-`D2Op` existence theorem specialised to the zero solution on `B₁`. -/
theorem m4_exists_weak_D2Op_zero_ball (D : D2Op angleTwoThirds (Fin 1)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ c ≤ 1 / 4 ∧
      ∃ H : Lp ℝ 2 (volume.restrict (ball (0 : 𝕄) (c * 1))),
        (∫ y in ball (0 : 𝕄) (c * 1), (H : 𝕄 → ℝ) y ^ 2) ≤
          C * (‖zeroF‖ ^ 2 + (1 : ℝ)⁻¹ ^ 4 * ‖zeroV.fst‖ ^ 2) ∧
        (∀ φ : 𝕄 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ regularModel (Fin 1) (Fin 1) →
          tsupport φ ⊆ ball (0 : 𝕄) (c * 1) →
          (∫ y in ball (0 : 𝕄) (c * 1), (H : 𝕄 → ℝ) y * φ y) =
            ∫ x in ball (coordIso coordsThree (0 : 𝕄)) (c * 1),
              (zeroV.fst : 𝔼 → ℝ) x *
                (M2VertexLimit.adjD angleTwoThirds D φ) ((coordIso coordsThree).symm x)) := by
  obtain ⟨C, c, hC, hc, hcle, h⟩ :=
    m4_exists_weak_D2Op (d := 3) (by norm_num) angleTwoThirds
      (fun a => by norm_num [angleTwoThirds]) coordsThree
  obtain ⟨H, hH, hpair⟩ := h 0 1 zeroF zeroV (by norm_num) zeroV_isWeakSolution D
  refine ⟨C, c, hC, hc, hcle, H, ?_, ?_⟩
  · simpa using hH
  · simpa using hpair

/-- A nonpositive squared `L²` integral forces the representative to be zero. -/
lemma lp_eq_zero_of_integral_sq_le_zero {c : ℝ}
    {H : Lp ℝ 2 (volume.restrict (ball (0 : 𝕄) (c * 1)))}
    (hH : (∫ y in ball (0 : 𝕄) (c * 1), (H : 𝕄 → ℝ) y ^ 2) ≤ 0) : H = 0 := by
  have hnorm : ‖H‖ ^ 2 ≤ 0 := by
    rw [norm_sq_eq_integral_L2]
    simpa only [Real.norm_eq_abs, sq_abs] using hH
  have hzero : ‖H‖ = 0 := by
    nlinarith [norm_nonneg H]
  exact norm_eq_zero.mp hzero

/-- Consequently, the weak second derivative produced for the zero solution is zero. -/
theorem m4_zero_ball_representative_eq_zero (D : D2Op angleTwoThirds (Fin 1)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ c ≤ 1 / 4 ∧
      ∃ H : Lp ℝ 2 (volume.restrict (ball (0 : 𝕄) (c * 1))),
        ((∫ y in ball (0 : 𝕄) (c * 1), (H : 𝕄 → ℝ) y ^ 2) ≤
          C * (‖zeroF‖ ^ 2 + (1 : ℝ)⁻¹ ^ 4 * ‖zeroV.fst‖ ^ 2)) ∧ H = 0 := by
  obtain ⟨C, c, hC, hc, hcle, H, hH, -⟩ := m4_exists_weak_D2Op_zero_ball D
  have hle : (∫ y in ball (0 : 𝕄) (c * 1), (H : 𝕄 → ℝ) y ^ 2) ≤ 0 := by
    simpa [zeroF, zeroV] using hH
  exact ⟨C, c, hC, hc, hcle, H, hH, lp_eq_zero_of_integral_sq_le_zero hle⟩

end ConicalKahler.Test.M3Approximation
