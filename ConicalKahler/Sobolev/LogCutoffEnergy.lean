module

public import ConicalKahler.Schauder.DivergenceAux
public import ConicalKahler.Sobolev.Intrinsic

/-!
# Small logarithmic cut-off energy on a fixed ball

This module packages the logarithmic cut-offs from `Sobolev/Capacity` and
`Schauder/DivergenceAux` into an explicit energy bound on a closed ball. The
bound is `O(1/n)` for the product over all cone factors. We then prove that
both the normalized coordinate energy and the actual Riemannian-volume energy
tend to zero, using only the almost-everywhere ellipticity bounds of `coneCoeff`
and the formula `dV_g = (∏ β_a) dx`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.LogCutoffEnergy

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The two coordinates of a cone factor are distinct.  Unlike
`coneCoords_ne`, this needs no separate `NeZero d` assumption: the equivalence
and the factor itself already rule out the empty-coordinate case. -/
theorem coneCoords_ne_of_equiv {d : ℕ} (e : RealConeIndex κ ι ≃ Fin d) (a : κ) :
    (coneCoords e a).1 ≠ (coneCoords e a).2 := by
  intro h
  have he := e.injective h
  simp at he

/-- The volume factor from the coordinates complementary to one cone plane. -/
noncomputable def transverseVolume (e : RealConeIndex κ ι ≃ Fin d) (a : κ) (R : ℝ) : ℝ :=
  (volume (Set.univ.pi fun _ : {i : Fin d // ¬(
    i = (coneCoords e a).1 ∨ i = (coneCoords e a).2)} => Icc (-R) R)).toReal

/-- Euclidean Dirichlet energy of the product logarithmic cut-off on a closed ball. -/
noncomputable def euclideanEnergy (e : RealConeIndex κ ι ≃ Fin d) (R : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Metric.closedBall (0 : 𝔼) R,
    ‖gradient (SwarmM10.cutProd e n Finset.univ) x‖ ^ 2

/-- An explicit `O(1/n)` upper bound for `euclideanEnergy`. Here `C` bounds
the derivative of `Real.smoothTransition`. -/
noncomputable def energyBound (C : ℝ) (e : RealConeIndex κ ι ≃ Fin d) (R : ℝ) (n : ℕ) : ℝ :=
  (Fintype.card κ : ℝ) * ∑ a : κ,
    (4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) * transverseVolume e a R)

/-- Normalized coordinate cone Dirichlet energy (Lebesgue measure) of the
product logarithmic cut-off on a closed ball. -/
noncomputable def coneEnergy (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (R : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Metric.closedBall (0 : 𝔼) R,
    ⟪(coneCoeff β e).A x (gradient (SwarmM10.cutProd e n Finset.univ) x),
      gradient (SwarmM10.cutProd e n Finset.univ) x⟫_ℝ

/-- The actual Riemannian Dirichlet energy, integrated against `dV_g`. -/
noncomputable def riemannianEnergy (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (R : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Metric.closedBall (0 : 𝔼) R,
    coneGradNormSq β e x (gradient (SwarmM10.cutProd e n Finset.univ) x)
    ∂(coneVolume β e)

/-- The explicit one-over-`n` bound for the Euclidean energy. -/
theorem euclideanEnergy_le_energyBound {C : ℝ}
    (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C)
    (e : RealConeIndex κ ι ≃ Fin d) (R : ℝ) (n : ℕ) :
    euclideanEnergy e R n ≤ energyBound C e R n := by
  classical
  let K : Set 𝔼 := Metric.closedBall 0 R
  let χ : ℕ → κ → 𝔼 → ℝ := fun n a =>
    planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2
  have hgrad (n : ℕ) (a : κ) : Continuous (gradient (χ n a)) :=
    (toDual ℝ 𝔼).symm.continuous.comp
      ((contDiff_planeCut n.succ_pos _ _).continuous_fderiv (by simp))
  have hgradProd (n : ℕ) : Continuous (gradient (SwarmM10.cutProd e n Finset.univ)) :=
    (toDual ℝ 𝔼).symm.continuous.comp
      ((SwarmM10.contDiff_cutProd e n Finset.univ).continuous_fderiv (by simp))
  have hint (n : ℕ) (a : κ) : IntegrableOn (fun x => ‖gradient (χ n a) x‖ ^ 2) K volume :=
    (hgrad n a).norm.pow 2 |>.continuousOn.integrableOn_compact (by simpa [K] using
      (isCompact_closedBall (0 : 𝔼) R))
  have hintProd (n : ℕ) : IntegrableOn
      (fun x => ‖gradient (SwarmM10.cutProd e n Finset.univ) x‖ ^ 2) K volume :=
    (hgradProd n).norm.pow 2 |>.continuousOn.integrableOn_compact (by simpa [K] using
      (isCompact_closedBall (0 : 𝔼) R))
  have hpoint (n : ℕ) (x : 𝔼) :
      ‖gradient (SwarmM10.cutProd e n Finset.univ) x‖ ^ 2 ≤
        (Fintype.card κ : ℝ) * ∑ a : κ, ‖gradient (χ n a) x‖ ^ 2 := by
    simpa only [χ, Finset.card_univ] using SwarmM10.norm_gradient_cutProd_sq_le e n Finset.univ x
  have hfac (n : ℕ) (a : κ) :
      (∫ x in K, ‖gradient (χ n a) x‖ ^ 2) ≤
        4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) * transverseVolume e a R := by
    simpa only [K, χ, transverseVolume] using
      integral_closedBall_norm_gradient_planeCut_le n.succ_pos (coneCoords_ne_of_equiv e a) hC R
  calc
    euclideanEnergy e R n ≤ ∫ x in K,
        (Fintype.card κ : ℝ) * ∑ a : κ, ‖gradient (χ n a) x‖ ^ 2 := by
      apply integral_mono (hintProd n)
        ((integrable_finsetSum Finset.univ (fun a _ => hint n a)).const_mul _)
      intro x
      exact hpoint n x
    _ = (Fintype.card κ : ℝ) * ∑ a : κ, ∫ x in K, ‖gradient (χ n a) x‖ ^ 2 := by
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun a _ => hint n a)]
    _ ≤ (Fintype.card κ : ℝ) * ∑ a : κ,
        (4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) * transverseVolume e a R) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun a _ => hfac n a
    _ = energyBound C e R n := by rfl

/-- The explicit energy bound tends to zero. -/
theorem tendsto_energyBound (C : ℝ) (e : RealConeIndex κ ι ≃ Fin d) (R : ℝ) :
    Tendsto (energyBound C e R) atTop (𝓝 0) := by
  classical
  have hinv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hfac (a : κ) : Tendsto (fun n : ℕ =>
      4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) * transverseVolume e a R) atTop (𝓝 0) := by
    have h := (hinv.const_mul (4 * π * C ^ 2)).mul_const (transverseVolume e a R)
    simp only [mul_zero, zero_mul] at h
    refine h.congr fun n => ?_
    simp only [div_eq_mul_inv]
  have hsum := tendsto_finsetSum Finset.univ (fun a _ => hfac a)
  have h := hsum.const_mul (Fintype.card κ : ℝ)
  simp only [Finset.sum_const_zero, mul_zero] at h
  refine h.congr fun n => ?_
  simp only [energyBound, Nat.cast_add, Nat.cast_one]

/-- The Euclidean Dirichlet energy of the all-strata logarithmic cut-off tends
to zero on every fixed closed ball. -/
theorem tendsto_euclideanEnergy (e : RealConeIndex κ ι ≃ Fin d) (R : ℝ) :
    Tendsto (euclideanEnergy e R) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_bound_deriv_smoothTransition
  exact squeeze_zero
    (fun n => integral_nonneg fun x => by positivity)
    (euclideanEnergy_le_energyBound hC e R)
    (tendsto_energyBound C e R)

/-- Nonnegativity of the cone Dirichlet energy, from lower ellipticity. -/
theorem coneEnergy_nonneg (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (R : ℝ) (n : ℕ) : 0 ≤ coneEnergy β e R n := by
  unfold coneEnergy
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae (coneCoeff β e).coercive] with x hx
  exact (mul_nonneg (coneCoeff β e).lam_pos.le (sq_nonneg _)).trans (hx _)

/-- Upper ellipticity compares the cone energy with the Euclidean energy. -/
theorem coneEnergy_le (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (R : ℝ) (n : ℕ) :
    coneEnergy β e R n ≤ (coneCoeff β e).Λ * euclideanEnergy e R n := by
  have hgrad : Continuous (gradient (SwarmM10.cutProd e n Finset.univ)) :=
    (toDual ℝ 𝔼).symm.continuous.comp
      ((SwarmM10.contDiff_cutProd e n Finset.univ).continuous_fderiv (by simp))
  have hint : IntegrableOn
      (fun x => ‖gradient (SwarmM10.cutProd e n Finset.univ) x‖ ^ 2)
      (Metric.closedBall (0 : 𝔼) R) volume :=
    hgrad.norm.pow 2 |>.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : 𝔼) R)
  unfold coneEnergy euclideanEnergy
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg
  · filter_upwards [ae_restrict_of_ae (coneCoeff β e).coercive] with x hx
    exact (mul_nonneg (coneCoeff β e).lam_pos.le (sq_nonneg _)).trans (hx _)
  · exact hint.const_mul _
  · filter_upwards [ae_restrict_of_ae (coneCoeff β e).bounded] with x hx
    exact hx _

/-- **Small normalized cone Dirichlet energy:** the explicit product logarithmic
cut-off has coordinate cone energy tending to zero on every fixed closed ball. -/
theorem tendsto_coneEnergy (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (R : ℝ) :
    Tendsto (coneEnergy β e R) atTop (𝓝 0) := by
  have h := (tendsto_euclideanEnergy e R).const_mul (coneCoeff β e).Λ
  simp only [mul_zero] at h
  exact squeeze_zero (coneEnergy_nonneg β e R) (coneEnergy_le β e R) h

/-- For every positive tolerance, some explicit logarithmic cut-off has cone
Dirichlet energy below that tolerance on the given closed ball. -/
theorem exists_coneEnergy_lt (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, coneEnergy β e R n < ε := by
  exact ((tendsto_order.1 (tendsto_coneEnergy β e R)).2 ε hε).exists

/-- The Riemannian-volume energy is the constant `dV_g = (∏ β_a) dx` times
the normalized coordinate energy. -/
theorem riemannianEnergy_eq (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (R : ℝ) (n : ℕ) :
    riemannianEnergy β e R n = (∏ a, (β a).beta) * coneEnergy β e R n := by
  have hprod : 0 ≤ ∏ a, (β a).beta := Finset.prod_nonneg fun a _ => (β a).pos.le
  rw [riemannianEnergy, coneEnergy, coneVolume_eq, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal hprod, smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_regular (ι := ι) e)] with x hx
  rw [coneGradNormSq_eq β e hx]
  rfl

/-- **Small Riemannian Dirichlet energy:** for the explicit all-strata
logarithmic cut-off, `∫ |∇_g χ_n|_g² dV_g → 0` on every fixed closed ball. -/
theorem tendsto_riemannianEnergy (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (R : ℝ) : Tendsto (riemannianEnergy β e R) atTop (𝓝 0) := by
  have h := (tendsto_coneEnergy β e R).const_mul (∏ a, (β a).beta)
  simp only [mul_zero] at h
  refine h.congr fun n => ?_
  exact (riemannianEnergy_eq β e R n).symm

/-- For every positive tolerance, some explicit logarithmic cut-off has
Riemannian Dirichlet energy below that tolerance on the given closed ball. -/
theorem exists_riemannianEnergy_lt (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, riemannianEnergy β e R n < ε := by
  exact ((tendsto_order.1 (tendsto_riemannianEnergy β e R)).2 ε hε).exists

end ConicalKahler.Sobolev.LogCutoffEnergy
