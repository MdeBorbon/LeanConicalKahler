module

public import ConicalKahler.Sobolev.LogCutoffLaplacian
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal Real
open ConicalKahler.Sobolev

/-!
# Arbitrary-strata `L¹` Euclidean Laplacian bounds for logarithmic cutoffs

The tracked module `ConicalKahler.Sobolev.LogCutoffLaplacian` proves the
all-strata (`Finset.univ`) `L¹` Laplacian limit and gradient limit for the
product logarithmic cutoff `SwarmM10.cutProd e n Finset.univ`.  This file
generalizes those statements to an arbitrary `Finset κ` of cone factors, using
the existing `abs_euclideanCoordLaplacian_cutProd_le` pointwise bound and
`integral_closedBall_abs_euclideanCoordLaplacian_planeCut_le` single-plane
bound from the tracked module.  No previous declaration is reproved: the
all-strata limits are recovered by taking `s = Finset.univ` and are already in
the tracked module.

The scope remains the **Euclidean coordinate** Laplacian on a fixed closed ball.
-/

@[expose] public section

namespace ConicalKahler.Sobolev.LogCutoffLaplacianFinset

section FinsetLaplacian

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)
variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Explicit `O(1/n)` bound for the absolute Euclidean coordinate Laplacian of
the product logarithmic cutoff over an arbitrary finite set of cone factors. -/
theorem integral_closedBall_abs_euclideanCoordLaplacian_cutProd_le_finset
    {C : ℝ} (hC : ∀ x : ℝ, |deriv (deriv Real.smoothTransition) x| ≤ C)
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) (n : ℕ) :
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      |ConicalKahler.Sobolev.LogCutoffLaplacian.euclideanCoordLaplacian
        (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x|) ≤
      ∑ a ∈ s, (4 * π * C / ((n + 1 : ℕ) : ℝ) *
        ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R) := by
  classical
  let K : Set 𝔼 := Metric.closedBall 0 R
  let f : κ → 𝔼 → ℝ := fun a =>
    planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2
  have hcont : Continuous (fun x : 𝔼 =>
      |ConicalKahler.Sobolev.LogCutoffLaplacian.euclideanCoordLaplacian
        (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x|) :=
    (ConicalKahler.Sobolev.LogCutoffLaplacian.continuous_euclideanCoordLaplacian
      (ConicalKahler.Sobolev.SwarmM10.contDiff_cutProd e n s)).abs
  have hint : IntegrableOn (fun x : 𝔼 =>
      |ConicalKahler.Sobolev.LogCutoffLaplacian.euclideanCoordLaplacian
        (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x|) K volume :=
    hcont.continuousOn.integrableOn_compact
      (by simpa [K] using isCompact_closedBall (0 : 𝔼) R)
  have hfac (a : κ) :
      IntegrableOn (fun x : 𝔼 =>
        |ConicalKahler.Sobolev.LogCutoffLaplacian.euclideanCoordLaplacian (f a) x|)
        K volume :=
    (ConicalKahler.Sobolev.LogCutoffLaplacian.continuous_euclideanCoordLaplacian
      (contDiff_planeCut n.succ_pos (coneCoords e a).1 (coneCoords e a).2)).abs.continuousOn.integrableOn_compact
        (by simpa [K] using isCompact_closedBall (0 : 𝔼) R)
  have hsumint : IntegrableOn (fun x : 𝔼 =>
      ∑ a ∈ s, |ConicalKahler.Sobolev.LogCutoffLaplacian.euclideanCoordLaplacian
        (f a) x|) K volume :=
    integrable_finsetSum s (fun a _ => hfac a)
  calc
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      |ConicalKahler.Sobolev.LogCutoffLaplacian.euclideanCoordLaplacian
        (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x|)
        ≤ ∫ x in K, ∑ a ∈ s,
          |ConicalKahler.Sobolev.LogCutoffLaplacian.euclideanCoordLaplacian (f a) x| := by
      apply setIntegral_mono_on hint hsumint (by simpa [K] using measurableSet_closedBall)
      intro x _
      simpa only [K, f] using
        ConicalKahler.Sobolev.LogCutoffLaplacian.abs_euclideanCoordLaplacian_cutProd_le e n s x
    _ = ∑ a ∈ s, ∫ x in K,
          |ConicalKahler.Sobolev.LogCutoffLaplacian.euclideanCoordLaplacian (f a) x| := by
      rw [integral_finsetSum s (fun a _ => hfac a)]
    _ ≤ ∑ a ∈ s, (4 * π * C / ((n + 1 : ℕ) : ℝ) *
        ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R) := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [K, f, ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume] using
        (ConicalKahler.Sobolev.LogCutoffLaplacian.integral_closedBall_abs_euclideanCoordLaplacian_planeCut_le
          n.succ_pos (ConicalKahler.Sobolev.LogCutoffEnergy.coneCoords_ne_of_equiv e a) hC R)

/-- The same bound divided by `(n+1)` as a single explicit `O(1/n)` constant. -/
theorem integral_closedBall_abs_euclideanCoordLaplacian_cutProd_le_finset_inv
    {C : ℝ} (hC : ∀ x : ℝ, |deriv (deriv Real.smoothTransition) x| ≤ C)
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) (n : ℕ) :
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      |ConicalKahler.Sobolev.LogCutoffLaplacian.euclideanCoordLaplacian
        (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x|) ≤
      (4 * π * C *
          ∑ a ∈ s, ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R) /
        ((n + 1 : ℕ) : ℝ) := by
  calc
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      |ConicalKahler.Sobolev.LogCutoffLaplacian.euclideanCoordLaplacian
        (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x|)
        ≤ ∑ a ∈ s, (4 * π * C / ((n + 1 : ℕ) : ℝ) *
            ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R) :=
          integral_closedBall_abs_euclideanCoordLaplacian_cutProd_le_finset hC e s R n
    _ = (4 * π * C *
          ∑ a ∈ s, ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R) /
          ((n + 1 : ℕ) : ℝ) := by
      have hsum : ∑ a ∈ s, (4 * π * C / ((n + 1 : ℕ) : ℝ) *
            ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R) =
          ∑ a ∈ s, ((4 * π * C) *
            ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R) /
            ((n + 1 : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      rw [hsum, ← Finset.sum_div]
      congr 1
      rw [Finset.mul_sum]

/-- Sum over an arbitrary finite set of factors of the `O(1/n)` plane bounds
tends to zero.  This reuses the tracked all-strata limit by squeezing the
subset sum between `0` and the full sum (all summands are nonnegative when
`0 ≤ C`). -/
theorem tendsto_sum_laplacianBound_finset (C : ℝ) (hC0 : 0 ≤ C)
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) :
    Tendsto (fun n : ℕ => ∑ a ∈ s, (4 * π * C / ((n + 1 : ℕ) : ℝ) *
      ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R)) atTop (𝓝 0) := by
  classical
  have hV : ∀ a : κ, 0 ≤ ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R :=
    fun a => ENNReal.toReal_nonneg
  have hterm_nonneg : ∀ n : ℕ, ∀ a : κ,
      0 ≤ 4 * π * C / ((n + 1 : ℕ) : ℝ) *
        ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R := by
    intro n a
    have hcoef : 0 ≤ 4 * π * C / ((n + 1 : ℕ) : ℝ) := by
      apply div_nonneg
      · positivity
      · positivity
    exact mul_nonneg hcoef (hV a)
  have hnonneg : ∀ n : ℕ, 0 ≤ ∑ a ∈ s,
      4 * π * C / ((n + 1 : ℕ) : ℝ) *
        ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R :=
    fun n => Finset.sum_nonneg fun a _ => hterm_nonneg n a
  refine squeeze_zero hnonneg (fun n => ?_)
    (ConicalKahler.Sobolev.LogCutoffLaplacian.tendsto_sum_laplacianBound C e R)
  calc ∑ a ∈ s, 4 * π * C / ((n + 1 : ℕ) : ℝ) *
        ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R
      ≤ ∑ a : κ, 4 * π * C / ((n + 1 : ℕ) : ℝ) *
        ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
          (fun a _ _ => hterm_nonneg n a)
    _ = ∑ a ∈ (Finset.univ : Finset κ),
        4 * π * C / ((n + 1 : ℕ) : ℝ) *
        ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R := rfl

/-- The `L¹` Euclidean coordinate Laplacian of the product logarithmic cutoff
over an arbitrary finite set of cone factors tends to zero on every fixed
closed ball. -/
theorem tendsto_integral_abs_euclideanCoordLaplacian_cutProd_finset
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in Metric.closedBall (0 : 𝔼) R,
      |ConicalKahler.Sobolev.LogCutoffLaplacian.euclideanCoordLaplacian
        (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x|) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ :=
    ConicalKahler.Sobolev.LogCutoffLaplacian.exists_bound_second_deriv_smoothTransition
  exact squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _)
    (fun n => integral_closedBall_abs_euclideanCoordLaplacian_cutProd_le_finset hC e s R n)
    (tendsto_sum_laplacianBound_finset C hC0 e s R)

theorem exists_integral_abs_euclideanCoordLaplacian_cutProd_finset_lt
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (∫ x in Metric.closedBall (0 : 𝔼) R,
      |ConicalKahler.Sobolev.LogCutoffLaplacian.euclideanCoordLaplacian
        (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x|) < ε :=
  ((tendsto_order.1
    (tendsto_integral_abs_euclideanCoordLaplacian_cutProd_finset e s R)).2 ε hε).exists

end FinsetLaplacian

section FinsetGradient

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)
variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Explicit metric Dirichlet energy bound for the product logarithmic cutoff
over an arbitrary finite set of cone factors. -/
theorem integral_norm_gradient_sq_cutProd_le_finset {C : ℝ}
    (hC : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C)
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) (n : ℕ) :
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      ‖gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x‖ ^ 2) ≤
      (s.card : ℝ) * ∑ a ∈ s,
        (4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
          ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R) := by
  classical
  let K : Set 𝔼 := Metric.closedBall 0 R
  let χ : ℕ → κ → 𝔼 → ℝ := fun n a =>
    planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2
  have hgrad (n : ℕ) (a : κ) : Continuous (gradient (χ n a)) :=
    (InnerProductSpace.toDual ℝ 𝔼).symm.continuous.comp
      ((contDiff_planeCut n.succ_pos _ _).continuous_fderiv (by simp))
  have hgradProd (n : ℕ) :
      Continuous (gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s)) :=
    (InnerProductSpace.toDual ℝ 𝔼).symm.continuous.comp
      ((ConicalKahler.Sobolev.SwarmM10.contDiff_cutProd e n s).continuous_fderiv (by simp))
  have hint (n : ℕ) (a : κ) : IntegrableOn (fun x => ‖gradient (χ n a) x‖ ^ 2) K volume :=
    (hgrad n a).norm.pow 2 |>.continuousOn.integrableOn_compact
      (by simpa [K] using isCompact_closedBall (0 : 𝔼) R)
  have hintProd (n : ℕ) : IntegrableOn
      (fun x => ‖gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x‖ ^ 2)
      K volume :=
    (hgradProd n).norm.pow 2 |>.continuousOn.integrableOn_compact
      (by simpa [K] using isCompact_closedBall (0 : 𝔼) R)
  have hpoint (n : ℕ) (x : 𝔼) :
      ‖gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x‖ ^ 2 ≤
        (s.card : ℝ) * ∑ a ∈ s, ‖gradient (χ n a) x‖ ^ 2 :=
    ConicalKahler.Sobolev.SwarmM10.norm_gradient_cutProd_sq_le e n s x
  have hfac (n : ℕ) (a : κ) :
      (∫ x in K, ‖gradient (χ n a) x‖ ^ 2) ≤
        4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
          ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R := by
    simpa only [K, χ, ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume] using
      ConicalKahler.Sobolev.integral_closedBall_norm_gradient_planeCut_le
        n.succ_pos (ConicalKahler.Sobolev.LogCutoffEnergy.coneCoords_ne_of_equiv e a) hC R
  calc
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      ‖gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x‖ ^ 2)
        ≤ ∫ x in K, (s.card : ℝ) * ∑ a ∈ s, ‖gradient (χ n a) x‖ ^ 2 := by
      apply integral_mono (hintProd n)
        ((integrable_finsetSum s (fun a _ => hint n a)).const_mul _)
      intro x
      exact hpoint n x
    _ = (s.card : ℝ) * ∑ a ∈ s, ∫ x in K, ‖gradient (χ n a) x‖ ^ 2 := by
      rw [integral_const_mul, integral_finsetSum s (fun a _ => hint n a)]
    _ ≤ (s.card : ℝ) * ∑ a ∈ s,
          (4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
            ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s.card)
      exact Finset.sum_le_sum fun a _ => hfac n a

/-- The explicit energy bound for an arbitrary finite set of factors tends to
zero, by comparison with the tracked all-strata energy bound. -/
theorem tendsto_energyBound_finset {C : ℝ} (hC : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C)
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) :
    Tendsto (fun n : ℕ => (s.card : ℝ) * ∑ a ∈ s,
      (4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
        ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R)) atTop (𝓝 0) := by
  classical
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hV : ∀ a : κ, 0 ≤ ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R :=
    fun a => ENNReal.toReal_nonneg
  have hterm_nonneg : ∀ n : ℕ, ∀ a : κ,
      0 ≤ 4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
        ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R := by
    intro n a
    have hcoef : 0 ≤ 4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) := by
      apply div_nonneg
      · positivity
      · positivity
    exact mul_nonneg hcoef (hV a)
  have hnonneg : ∀ n : ℕ, 0 ≤ (s.card : ℝ) * ∑ a ∈ s,
      4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
        ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R := by
    intro n
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun a _ => hterm_nonneg n a)
  refine squeeze_zero hnonneg (fun n => ?_)
    (ConicalKahler.Sobolev.LogCutoffEnergy.tendsto_energyBound C e R)
  have hsum_le : ∑ a ∈ s,
        4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
          ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R ≤
      ∑ a : κ, 4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
          ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun a _ _ => hterm_nonneg n a)
  have hcard : (s.card : ℝ) ≤ (Fintype.card κ : ℝ) := by
    exact_mod_cast Finset.card_le_univ s
  calc (s.card : ℝ) * ∑ a ∈ s,
        4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
          ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R
      ≤ (s.card : ℝ) * ∑ a : κ,
          4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
            ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R :=
        mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
    _ ≤ (Fintype.card κ : ℝ) * ∑ a : κ,
          4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
            ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R := by
        apply mul_le_mul_of_nonneg_right hcard
        exact Finset.sum_nonneg fun a _ => hterm_nonneg n a
    _ = ConicalKahler.Sobolev.LogCutoffEnergy.energyBound C e R n := rfl

/-- Cauchy--Schwarz on a closed ball for the gradient of an arbitrary product
cutoff. -/
theorem integral_norm_gradient_cutProd_le_sqrt_finset
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) (n : ℕ) :
    (∫ x in Metric.closedBall (0 : 𝔼) R,
      ‖gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x‖) ≤
      √(∫ x in Metric.closedBall (0 : 𝔼) R,
        ‖gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x‖ ^ 2) *
        √(volume (Metric.closedBall (0 : 𝔼) R)).toReal := by
  classical
  let K : Set 𝔼 := Metric.closedBall 0 R
  let μ : Measure 𝔼 := volume.restrict K
  let f : 𝔼 → ℝ := fun x =>
    ‖gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x‖
  let g : 𝔼 → ℝ := fun _ => 1
  have hgrad : Continuous (fun x : 𝔼 =>
      gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x) :=
    (InnerProductSpace.toDual ℝ 𝔼).symm.continuous.comp
      ((ConicalKahler.Sobolev.SwarmM10.contDiff_cutProd e n s).continuous_fderiv (by simp))
  have hfmeas : AEStronglyMeasurable f μ := hgrad.norm.aestronglyMeasurable
  have hgmeas : AEStronglyMeasurable g μ := aestronglyMeasurable_const
  have hfsq : Integrable (fun x => f x ^ 2) μ := by
    exact (hgrad.norm.pow 2).continuousOn.integrableOn_compact
      (by simpa [K] using isCompact_closedBall (0 : 𝔼) R)
  have hgsq : Integrable (fun x => g x ^ 2) μ := by
    change IntegrableOn (fun _ : 𝔼 => (1 : ℝ) ^ 2) K volume
    simpa only [one_pow] using
      (integrableOn_const (μ := volume) (s := K) (C := (1 : ℝ))
        (by simpa [K] using (isCompact_closedBall (0 : 𝔼) R).measure_lt_top.ne))
  have hfmem : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfmeas).mpr hfsq
  have hgmem : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgmeas).mpr hgsq
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (by simpa using hfmem) (by simpa using hgmem)
  simpa only [f, g, μ, K, Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), abs_one, one_pow, integral_const, measureReal_def,
    Measure.restrict_apply_univ, smul_eq_mul, mul_one] using h

/-- The `L¹` Euclidean gradient of the product logarithmic cutoff over an
arbitrary finite set of cone factors tends to zero on every fixed closed ball. -/
theorem tendsto_integral_norm_gradient_cutProd_finset
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in Metric.closedBall (0 : 𝔼) R,
      ‖gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x‖) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := ConicalKahler.Sobolev.exists_bound_deriv_smoothTransition
  have hE : Tendsto (fun n : ℕ => √((s.card : ℝ) * ∑ a ∈ s,
      (4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
        ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R))) atTop (𝓝 0) := by
    have h := (tendsto_energyBound_finset hC e s R).sqrt
    simp only [Real.sqrt_zero] at h
    simpa only [Real.sqrt_eq_rpow] using h
  have hbound : ∀ n : ℕ, ∫ x in Metric.closedBall (0 : 𝔼) R,
        ‖gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x‖ ≤
      √((s.card : ℝ) * ∑ a ∈ s,
        (4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
          ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R)) *
        √(volume (Metric.closedBall (0 : 𝔼) R)).toReal := by
    intro n
    have h1 := integral_norm_gradient_cutProd_le_sqrt_finset e s R n
    have h2 : (∫ x in Metric.closedBall (0 : 𝔼) R,
          ‖gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x‖ ^ 2) ≤
        (s.card : ℝ) * ∑ a ∈ s,
          (4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
            ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R) :=
      integral_norm_gradient_sq_cutProd_le_finset hC e s R n
    have hV : 0 ≤ √(volume (Metric.closedBall (0 : 𝔼) R)).toReal := Real.sqrt_nonneg _
    calc ∫ x in Metric.closedBall (0 : 𝔼) R,
          ‖gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x‖
        ≤ √(∫ x in Metric.closedBall (0 : 𝔼) R,
            ‖gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x‖ ^ 2) *
            √(volume (Metric.closedBall (0 : 𝔼) R)).toReal := h1
      _ ≤ √((s.card : ℝ) * ∑ a ∈ s,
            (4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) *
              ConicalKahler.Sobolev.LogCutoffEnergy.transverseVolume e a R)) *
            √(volume (Metric.closedBall (0 : 𝔼) R)).toReal :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) hV
  have hlim := hE.mul_const √(volume (Metric.closedBall (0 : 𝔼) R)).toReal
  simp only [zero_mul] at hlim
  exact squeeze_zero (fun n => integral_nonneg fun x => norm_nonneg _) hbound hlim

theorem exists_integral_norm_gradient_cutProd_finset_lt
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (∫ x in Metric.closedBall (0 : 𝔼) R,
      ‖gradient (ConicalKahler.Sobolev.SwarmM10.cutProd e n s) x‖) < ε :=
  ((tendsto_order.1
    (tendsto_integral_norm_gradient_cutProd_finset e s R)).2 ε hε).exists

end FinsetGradient

end ConicalKahler.Sobolev.LogCutoffLaplacianFinset
