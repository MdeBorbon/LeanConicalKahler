module

public import ConicalKahler.Schauder.Prop25ConeBall

/-!
# Concrete specialisations of the cone-ball intrinsic Hessian estimate

The ratio-two cone-ball theorem is instantiated at the borderline cone `β = 1/2 × ℝ`,
and the scaled Proposition 2.5 corollary on the mixed product
`C(S¹_{π}) × C(S¹_{2π/3}) × ℝ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open ConicalKahler ConicalKahler.Sobolev
open RealConeModel
open scoped Real InnerProductSpace

namespace ConicalKahler.Test.Prop25ConeBall

open ConicalKahler.Sobolev.Prop25ConeBall
open ConicalKahler.Sobolev.WeakCovariant
open ConicalKahler.IntrinsicHessian

/-- One cone factor at the borderline `β = 1/2` and one Euclidean line. -/
noncomputable def angleHalf : Fin 1 → ConeAngle := fun _ => ⟨1 / 2, by norm_num⟩

/-- Two cone factors with angles `1/2` and `1/3`, and one Euclidean line. -/
noncomputable def productAngles : Fin 2 → ConeAngle :=
  ![⟨1 / 2, by norm_num⟩, ⟨1 / 3, by norm_num⟩]

/-- Coordinates `(x, y, s)` on a one-cone model. -/
noncomputable def coordsThree : RealConeIndex (Fin 1) (Fin 1) ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (by simp)

/-- Coordinates on the five-dimensional mixed product. -/
noncomputable def coordsFive : RealConeIndex (Fin 2) (Fin 1) ≃ Fin 5 :=
  Fintype.equivFinOfCardEq (by simp)

/-- The ratio-two cone-ball theorem at the borderline cone `β = 1/2`. -/
theorem prop25_coneBall_half :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : RealConeModel (Fin 1) (Fin 1)) (R : ℝ)
        (F : Lp ℝ 2 (volume.restrict (coneBall angleHalf coordsThree p (2 * R))))
        (v : L2Pair volume (coneBall angleHalf coordsThree p (2 * R))),
        0 < R → (coneCoeff angleHalf coordsThree).IsWeakSolution F v →
        ∃ (G : ConeVar (Fin 1) (Fin 1) → RealConeModel (Fin 1) (Fin 1) → ℝ)
          (A : WeakCovariantHessian angleHalf
            ((coordIso coordsThree) ⁻¹' coneBall angleHalf coordsThree p R)
            (fun y => v.fst ((coordIso coordsThree) y)) G),
          (∀ i j, (∫ x in coneBall angleHalf coordsThree p R,
              (A.H i j ((coordIso coordsThree).symm x)) ^ 2) ≤
            C * ((∫ x in coneBall angleHalf coordsThree p (2 * R), (F x) ^ 2) +
              R⁻¹ ^ 4 * (∫ x in coneBall angleHalf coordsThree p (2 * R),
                (v.fst x) ^ 2))) ∧
          ((∫ x in coneBall angleHalf coordsThree p R,
              m4_hessNormSq A ((coordIso coordsThree).symm x)) ≤
            C * ((∫ x in coneBall angleHalf coordsThree p (2 * R), (F x) ^ 2) +
              R⁻¹ ^ 4 * (∫ x in coneBall angleHalf coordsThree p (2 * R),
                (v.fst x) ^ 2))) := by
  exact m4_exists_weak_covariant_hessian_coneBall_ratio_two (κ := Fin 1) (ι := Fin 1)
    (d := 3) (by norm_num : 2 ≤ 3) angleHalf
    (fun a => by norm_num [angleHalf]) coordsThree

/-- The scaled cone-ball corollary on the mixed product `β = (1/2, 1/3)`. -/
theorem prop25_coneBall_scaled_product :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : RealConeModel (Fin 2) (Fin 1)) (R : ℝ)
        (F : Lp ℝ 2 (volume.restrict (coneBall productAngles coordsFive p (2 * R))))
        (v : L2Pair volume (coneBall productAngles coordsFive p (2 * R))),
        0 < R → (coneCoeff productAngles coordsFive).IsWeakSolution F v →
        ∃ (G : ConeVar (Fin 2) (Fin 1) → RealConeModel (Fin 2) (Fin 1) → ℝ)
          (A : WeakCovariantHessian productAngles
            ((coordIso coordsFive) ⁻¹' coneBall productAngles coordsFive p R)
            (fun y => v.fst ((coordIso coordsFive) y)) G),
          scaledNormSq (fun x => m4_hessNorm A ((coordIso coordsFive).symm x))
              (coneBall productAngles coordsFive p R) R ≤
            C * (scaledNormSq
                (fun x : EuclideanSpace ℝ (Fin 5) => (F : _ → ℝ) x)
                (coneBall productAngles coordsFive p (2 * R)) (2 * R) +
              R⁻¹ ^ 4 * scaledNormSq
                (fun x : EuclideanSpace ℝ (Fin 5) => (v.fst : _ → ℝ) x)
                (coneBall productAngles coordsFive p (2 * R)) (2 * R)) := by
  exact m4_prop_2_5_coneBall_scaled (κ := Fin 2) (ι := Fin 1)
    (d := 5) (by norm_num : 2 ≤ 5) productAngles
    (fun a => by
      fin_cases a <;> simp [productAngles] <;> norm_num) coordsFive

end ConicalKahler.Test.Prop25ConeBall
