module

public import ConicalKahler.Schauder.Prop25

/-!
# Concrete specialisations of the local intrinsic Hessian estimate

The local weak-Hessian existence and `L²` bound are instantiated at the borderline cone
`β = 1/2 × ℝ` and on the mixed product `C(S¹_{π}) × C(S¹_{2π/3}) × ℝ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open ConicalKahler ConicalKahler.Sobolev
open RealConeModel
open scoped Real InnerProductSpace

namespace ConicalKahler.Test.Prop25

open ConicalKahler.Sobolev.Prop25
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

/-- The local theorem at the borderline cone `β = 1/2`. -/
theorem prop25_local_half :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ c ≤ 1 / 4 ∧
      ∀ (p : RealConeModel (Fin 1) (Fin 1)) (R : ℝ)
        (F : Lp ℝ 2 (volume.restrict (Metric.ball ((coordIso coordsThree) p) R)))
        (v : L2Pair volume (Metric.ball ((coordIso coordsThree) p) R)),
        0 < R → (coneCoeff angleHalf coordsThree).IsWeakSolution F v →
        ∃ (G : ConeVar (Fin 1) (Fin 1) → RealConeModel (Fin 1) (Fin 1) → ℝ)
          (A : WeakCovariantHessian angleHalf (Metric.ball p (c * R))
            (fun y => v.fst ((coordIso coordsThree) y)) G),
          (∀ i j, (∫ y in Metric.ball p (c * R), A.H i j y ^ 2) ≤
            C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)) ∧
          (∀ i j (φ : RealConeModel (Fin 1) (Fin 1) → ℝ),
            RegularTest (Metric.ball p (c * R)) φ →
            (∫ y in Metric.ball p (c * R), A.H i j y * φ y) =
              ∫ y in Metric.ball p (c * R),
                v.fst ((coordIso coordsThree) y) * adjHess angleHalf i j φ y) := by
  exact m4_exists_weak_covariant_hessian_structure (κ := Fin 1) (ι := Fin 1) (d := 3)
    (by norm_num : 2 ≤ 3) angleHalf
    (fun a => by norm_num [angleHalf]) coordsThree

/-- The local theorem on the mixed product `β = (1/2, 1/3)`. -/
theorem prop25_local_product :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ c ≤ 1 / 4 ∧
      ∀ (p : RealConeModel (Fin 2) (Fin 1)) (R : ℝ)
        (F : Lp ℝ 2 (volume.restrict (Metric.ball ((coordIso coordsFive) p) R)))
        (v : L2Pair volume (Metric.ball ((coordIso coordsFive) p) R)),
        0 < R → (coneCoeff productAngles coordsFive).IsWeakSolution F v →
        ∃ (G : ConeVar (Fin 2) (Fin 1) → RealConeModel (Fin 2) (Fin 1) → ℝ)
          (A : WeakCovariantHessian productAngles (Metric.ball p (c * R))
            (fun y => v.fst ((coordIso coordsFive) y)) G),
          (∀ i j, (∫ y in Metric.ball p (c * R), A.H i j y ^ 2) ≤
            C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)) ∧
          (∀ i j (φ : RealConeModel (Fin 2) (Fin 1) → ℝ),
            RegularTest (Metric.ball p (c * R)) φ →
            (∫ y in Metric.ball p (c * R), A.H i j y * φ y) =
              ∫ y in Metric.ball p (c * R),
                v.fst ((coordIso coordsFive) y) * adjHess productAngles i j φ y) := by
  exact m4_exists_weak_covariant_hessian_structure (κ := Fin 2) (ι := Fin 1) (d := 5)
    (by norm_num : 2 ≤ 5) productAngles
    (fun a => by
      fin_cases a <;> simp [productAngles] <;> norm_num) coordsFive

/-- The zero pair is a weak solution of the homogeneous equation on any domain. -/
lemma isWeakSolution_zero {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {d : ℕ} [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (coneCoeff β e).IsWeakSolution
      (0 : Lp ℝ 2 (volume.restrict Ω)) (0 : L2Pair volume Ω) := by
  rw [CoeffField.isWeakSolution_iff]
  refine ⟨Submodule.zero_mem _, fun φ _ => ?_⟩
  have h1 : (fun x => ⟪(coneCoeff β e).A x ((0 : L2Pair volume Ω).snd x),
      gradient φ x⟫_ℝ) =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [Lp.coeFn_zero (E := EuclideanSpace ℝ (Fin d)) (p := 2)
      (μ := volume.restrict Ω)] with x hx
    have hx0 : ((0 : L2Pair volume Ω).snd) x = 0 := by
      change (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)) x = 0
      exact hx
    rw [hx0]
    simp
  have h2 : (fun x => (0 : Lp ℝ 2 (volume.restrict Ω)) x * φ x)
      =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict Ω)]
      with x hx
    have hx' : ((0 : Lp ℝ 2 (volume.restrict Ω)) :
        EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      simpa using hx
    change ((0 : Lp ℝ 2 (volume.restrict Ω)) :
      EuclideanSpace ℝ (Fin d) → ℝ) x * φ x = 0
    rw [hx']
    ring
  rw [integral_congr_ae h1, integral_congr_ae h2]

end ConicalKahler.Test.Prop25
