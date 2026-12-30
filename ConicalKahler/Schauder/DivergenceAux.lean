module

public import ConicalKahler.Sobolev.Classical
public import ConicalKahler.Sobolev.Capacity
public import ConicalKahler.Sobolev.Restrict
public import ConicalKahler.Sobolev.Caccioppoli
public import ConicalKahler.Schauder.Statement
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev

namespace SwarmM10

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Integration by parts for a vector field which is C¹ on an open set containing
the support of the test function. -/
theorem integral_divergence_mul_test_on [NeZero d] {Ω U : Set 𝔼} (hU : IsOpen U)
    (hUΩ : U ⊆ Ω) {V : 𝔼 → 𝔼} (hV : ∀ k, ContDiffOn ℝ 1 (fun y => V y k) U)
    {φ : 𝔼 → ℝ} (hφ : IsTestFn U φ) :
    (∫ x in Ω, divergence V x * φ x) = -∫ x in Ω, ⟪V x, gradient φ x⟫_ℝ := by
  have hint1 : ∀ k, Integrable (fun x => V x k * fderiv ℝ φ x (EuclideanSpace.single k 1))
      (volume.restrict Ω) := fun k =>
    (integrable_mul_of_continuousOn hU (hV k).continuousOn (hφ.continuous_fderiv_apply _)
      ((tsupport_fderiv_apply_subset ℝ _).trans hφ.tsupport_subset)
      (hφ.hasCompactSupport_fderiv_apply _)).integrableOn
  have hint2 : ∀ k, Integrable
      (fun x => fderiv ℝ (fun y => V y k) x (EuclideanSpace.single k 1) * φ x)
      (volume.restrict Ω) := fun k =>
    (integrable_mul_of_continuousOn hU
      (((hV k).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
      hφ.continuous hφ.tsupport_subset hφ.hasCompactSupport).integrableOn
  have h2 : (∫ x in Ω, ⟪V x, gradient φ x⟫_ℝ) =
      ∑ k, ∫ x in Ω, V x k * fderiv ℝ φ x (EuclideanSpace.single k 1) := by
    rw [← integral_finsetSum _ fun k _ => hint1 k]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradient_apply_single_eq]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h2]
  simp_rw [setIntegral_mul_fderiv_eq_neg_of_contDiffOn hU hUΩ (hV _) hφ]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun k _ => hint2 k]
  rw [neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [divergence, Finset.sum_mul]

theorem integral_divergence_mul_test [NeZero d] {U : Set 𝔼} (hU : IsOpen U)
    {V : 𝔼 → 𝔼} (hV : ∀ k, ContDiffOn ℝ 1 (fun y => V y k) U)
    {φ : 𝔼 → ℝ} (hφ : IsTestFn U φ) :
    (∫ x, divergence V x * φ x) = -∫ x, ⟪V x, gradient φ x⟫_ℝ := by
  simpa using integral_divergence_mul_test_on (Ω := (univ : Set 𝔼)) hU (subset_univ U) hV hφ

end SwarmM10
end ConicalKahler.Sobolev

namespace ConicalKahler.Sobolev
namespace SwarmM10

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

section Cutoffs

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The product of the logarithmic cutoffs for a finite collection of cone factors. -/
noncomputable def cutProd (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ) (x : 𝔼) : ℝ :=
  ∏ a ∈ s, planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2 x

theorem cutProd_nonneg (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ) (x : 𝔼) :
    0 ≤ cutProd e n s x := by
  classical
  exact Finset.prod_nonneg fun a _ => planeCut_nonneg _ _ _ _

theorem cutProd_le_one (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ) (x : 𝔼) :
    cutProd e n s x ≤ 1 := by
  classical
  unfold cutProd
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h0 : 0 ≤ (∏ b ∈ s, planeCut (n + 1) (coneCoords e b).1 (coneCoords e b).2 x) :=
        Finset.prod_nonneg fun b _ => planeCut_nonneg _ _ _ _
      exact (mul_le_mul (planeCut_le_one _ _ _ _) ih h0 zero_le_one).trans_eq (one_mul 1)

theorem contDiff_cutProd (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ) :
    ContDiff ℝ ∞ (cutProd e n s) := by
  classical
  unfold cutProd
  exact contDiff_prod fun a _ => contDiff_planeCut n.succ_pos _ _

theorem cutProd_eq_one (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ) {x : 𝔼}
    (hx : ∀ a ∈ s, planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2 x = 1) :
    cutProd e n s x = 1 := by
  classical
  unfold cutProd
  exact Finset.prod_eq_one hx

/-- The support of a finite product is contained in each factor's support. -/
theorem tsupport_finset_prod_subset {X : Type*} [TopologicalSpace X] {α : Type*}
    [CommMonoidWithZero α] [NoZeroDivisors α] (s : Finset κ) (f : κ → X → α) :
    tsupport (fun x => ∏ a ∈ s, f a x) ⊆ ⋂ a ∈ s, tsupport (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      intro x hx
      have h₁ : x ∈ tsupport (f a) := by
        exact tsupport_mul_subset_left hx
      have h₂ : x ∈ tsupport (fun y => ∏ b ∈ s, f b y) := by
        exact tsupport_mul_subset_right hx
      refine Set.mem_iInter.mpr fun b => Set.mem_iInter.mpr fun hb => ?_
      rcases Finset.mem_insert.mp hb with hba | hbs
      · subst b; exact h₁
      · exact Set.mem_iInter.mp (Set.mem_iInter.mp (ih h₂) b) hbs

theorem tsupport_cutProd_subset (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ) :
    tsupport (cutProd e n s) ⊆ ⋂ a ∈ s, tsupport
      (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) := by
  classical
  exact tsupport_finset_prod_subset s (fun a => planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2)

theorem cutProd_support_avoid (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ)
    {x : 𝔼} (hx : x ∈ tsupport (cutProd e n s)) {a : κ} (ha : a ∈ s) :
    x ∉ planeZero (coneCoords e a).1 (coneCoords e a).2 := by
  have h := (tsupport_cutProd_subset e n s) hx
  have hmem : x ∈ tsupport (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) := by
    exact (Set.mem_iInter.mp (Set.mem_iInter.mp h a) ha)
  have h' := tsupport_planeCut_subset n.succ_pos (coneCoords e a).1 (coneCoords e a).2 hmem
  change Real.exp (-2 * ((n + 1 : ℕ) : ℝ)) ≤
    planeSq (coneCoords e a).1 (coneCoords e a).2 x at h'
  intro hz
  change planeSq (coneCoords e a).1 (coneCoords e a).2 x = 0 at hz
  rw [hz] at h'
  have := Real.exp_pos (-2 * ((n + 1 : ℕ) : ℝ))
  linarith

end Cutoffs

section CutoffLimits

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

theorem tendsto_cutProd (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) {x : 𝔼}
    (hx : ∀ a ∈ s, x ∉ planeZero (coneCoords e a).1 (coneCoords e a).2) :
    Tendsto (fun n => cutProd e n s x) atTop (𝓝 1) := by
  classical
  have hfac : ∀ a ∈ s, Tendsto
      (fun n => planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2 x) atTop (𝓝 1) := by
    intro a ha
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_planeCut_eq_one (hx a ha)] with n hn
    rw [hn]
  have h := tendsto_finsetProd s hfac
  simpa [cutProd] using h

theorem tendsto_cutProd_univ (e : RealConeIndex κ ι ≃ Fin d) {x : 𝔼}
    (hx : x ∉ coneSingular e) : Tendsto (fun n => cutProd e n Finset.univ x) atTop (𝓝 1) := by
  apply tendsto_cutProd
  simp only [coneSingular, Set.mem_iUnion, not_exists] at hx
  exact fun a _ => hx a

end CutoffLimits

section CutoffGradient

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

theorem norm_fderiv_cutProd_le (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ)
    (x : 𝔼) :
    ‖fderiv ℝ (cutProd e n s) x‖ ≤
      ∑ a ∈ s, ‖fderiv ℝ (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ := by
  classical
  unfold cutProd
  rw [fderiv_finsetProd (u := s)
    (g := fun a => planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2)
    (fun a _ => (contDiff_planeCut n.succ_pos _ _).differentiable (by simp) x)]
  calc
    ‖∑ a ∈ s, (∏ j ∈ s.erase a,
        planeCut (n + 1) (coneCoords e j).1 (coneCoords e j).2 x) •
        fderiv ℝ (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖
        ≤ ∑ a ∈ s, ‖(∏ j ∈ s.erase a,
          planeCut (n + 1) (coneCoords e j).1 (coneCoords e j).2 x) •
          fderiv ℝ (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a ∈ s, ‖fderiv ℝ (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ := by
      apply Finset.sum_le_sum
      intro a ha
      have h0 : 0 ≤ ∏ j ∈ s.erase a,
          planeCut (n + 1) (coneCoords e j).1 (coneCoords e j).2 x :=
        Finset.prod_nonneg fun j _ => planeCut_nonneg _ _ _ _
      have h1 : (∏ j ∈ s.erase a,
          planeCut (n + 1) (coneCoords e j).1 (coneCoords e j).2 x) ≤ 1 := by
        simpa [cutProd] using cutProd_le_one e n (s.erase a) x
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      calc
        _ ≤ 1 * ‖fderiv ℝ (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = _ := one_mul _

theorem norm_gradient_cutProd_sq_le (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (s : Finset κ)
    (x : 𝔼) :
    ‖gradient (cutProd e n s) x‖ ^ 2 ≤
      (s.card : ℝ) * ∑ a ∈ s,
        ‖gradient (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ ^ 2 := by
  have h := norm_fderiv_cutProd_le e n s x
  have hsq : ‖fderiv ℝ (cutProd e n s) x‖ ^ 2 ≤
      (s.card : ℝ) * ∑ a ∈ s,
        ‖fderiv ℝ (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ ^ 2 := by
    calc
      ‖fderiv ℝ (cutProd e n s) x‖ ^ 2 ≤
          (∑ a ∈ s, ‖fderiv ℝ (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  simpa only [norm_gradient_eq_norm_fderiv] using hsq

end CutoffGradient

section EnergyLimits

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

theorem tendsto_integral_sq_mul_norm_gradient_planeCut [NeZero d] {U : Set 𝔼} {φ : 𝔼 → ℝ}
    (hφ : IsTestFn U φ) {i₀ i₁ : Fin d} (hi : i₀ ≠ i₁) :
    Tendsto (fun n => ∫ x, φ x ^ 2 *
      ‖gradient (planeCut (n + 1) i₀ i₁) x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_bound_deriv_smoothTransition
  obtain ⟨M, -, hMφ, -⟩ := exists_bound_testFn hφ
  obtain ⟨R, hR⟩ : ∃ R, tsupport φ ⊆ Metric.closedBall (0 : 𝔼) R :=
    hφ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  have hout : ∀ x, x ∉ Metric.closedBall (0 : 𝔼) R → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hR h)
  have hgχ : ∀ n : ℕ, Continuous (gradient (planeCut (n + 1) i₀ i₁)) := fun n =>
    (toDual ℝ 𝔼).symm.continuous.comp ((contDiff_planeCut n.succ_pos i₀ i₁).continuous_fderiv (by simp))
  let V := (volume (Set.univ.pi fun _ : {i : Fin d // ¬(i = i₀ ∨ i = i₁)} =>
    Icc (-R) R)).toReal
  have hbound : ∀ n : ℕ, (∫ x, φ x ^ 2 * ‖gradient (planeCut (n + 1) i₀ i₁) x‖ ^ 2) ≤
      M ^ 2 * (4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) * V) := fun n =>
    (integral_sq_mul_norm_gradient_le hMφ hout hφ.continuous hφ.hasCompactSupport (hgχ n)).trans
      (mul_le_mul_of_nonneg_left
        (integral_closedBall_norm_gradient_planeCut_le n.succ_pos hi hC R) (sq_nonneg _))
  have h0 : Tendsto (fun n : ℕ => M ^ 2 * (4 * π * C ^ 2 / ((n + 1 : ℕ) : ℝ) * V)) atTop
      (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hh := ((h.const_mul (4 * π * C ^ 2)).mul_const V).const_mul (M ^ 2)
    simp only [mul_zero, zero_mul] at hh
    refine hh.congr fun n => ?_
    simp only [div_eq_mul_inv]
  exact squeeze_zero (fun n => integral_nonneg fun x => by positivity) hbound h0

end EnergyLimits

section ProductEnergyLimit

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

theorem tendsto_integral_sq_mul_norm_gradient_cutProd [NeZero d]
    (e : RealConeIndex κ ι ≃ Fin d) (s : Finset κ) {U : Set 𝔼} {φ : 𝔼 → ℝ}
    (hφ : IsTestFn U φ) :
    Tendsto (fun n => ∫ x, φ x ^ 2 * ‖gradient (cutProd e n s) x‖ ^ 2) atTop (𝓝 0) := by
  classical
  have hfac : ∀ a ∈ s, Tendsto (fun n => ∫ x, φ x ^ 2 *
      ‖gradient (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ ^ 2)
      atTop (𝓝 0) := fun a _ =>
    tendsto_integral_sq_mul_norm_gradient_planeCut hφ (coneCoords_ne e a)
  have hsum : Tendsto (fun n => ∑ a ∈ s, ∫ x, φ x ^ 2 *
      ‖gradient (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ ^ 2)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s hfac
  have hint : ∀ (χ : 𝔼 → ℝ), ContDiff ℝ ∞ χ →
      Integrable (fun x => φ x ^ 2 * ‖gradient χ x‖ ^ 2) := by
    intro χ hχ
    have hg : Continuous (gradient χ) :=
      (toDual ℝ 𝔼).symm.continuous.comp (hχ.continuous_fderiv (by simp))
    have hc : Continuous (fun x => φ x ^ 2 * ‖gradient χ x‖ ^ 2) :=
      (hφ.continuous.pow 2).mul (hg.norm.pow 2)
    have hs : HasCompactSupport (fun x => φ x ^ 2) :=
      hφ.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    exact hc.integrable_of_hasCompactSupport hs.mul_right
  have hpoint : ∀ n x, φ x ^ 2 * ‖gradient (cutProd e n s) x‖ ^ 2 ≤
      (s.card : ℝ) * ∑ a ∈ s, φ x ^ 2 *
        ‖gradient (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ ^ 2 := by
    intro n x
    calc
      φ x ^ 2 * ‖gradient (cutProd e n s) x‖ ^ 2 ≤ φ x ^ 2 *
          ((s.card : ℝ) * ∑ a ∈ s,
            ‖gradient (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_gradient_cutProd_sq_le e n s x) (sq_nonneg _)
      _ = (s.card : ℝ) * (φ x ^ 2 * ∑ a ∈ s,
            ‖gradient (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ ^ 2) := by ring
      _ = _ := by rw [Finset.mul_sum]
  have hbound : ∀ n, (∫ x, φ x ^ 2 * ‖gradient (cutProd e n s) x‖ ^ 2) ≤
      (s.card : ℝ) * ∑ a ∈ s, ∫ x, φ x ^ 2 *
        ‖gradient (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ ^ 2 := by
    intro n
    calc
      (∫ x, φ x ^ 2 * ‖gradient (cutProd e n s) x‖ ^ 2) ≤
          ∫ x, (s.card : ℝ) * ∑ a ∈ s, φ x ^ 2 *
            ‖gradient (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ ^ 2 := by
        apply integral_mono (hint _ (contDiff_cutProd e n s))
        · exact (integrable_finsetSum s (fun a _ => hint _
            (contDiff_planeCut n.succ_pos _ _))).const_mul _
        · exact hpoint n
      _ = _ := by
        rw [integral_const_mul, integral_finsetSum s (fun a _ => hint _
          (contDiff_planeCut n.succ_pos _ _))]
  have hlim : Tendsto (fun n => (s.card : ℝ) * ∑ a ∈ s, ∫ x, φ x ^ 2 *
      ‖gradient (planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2) x‖ ^ 2)
      atTop (𝓝 0) := by
    simpa using hsum.const_mul (s.card : ℝ)
  exact squeeze_zero (fun n => integral_nonneg fun x => by positivity) hbound hlim

end ProductEnergyLimit

section IntegralCutoff

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

theorem aestronglyMeasurable_of_continuousOn_coneRegular (e : RealConeIndex κ ι ≃ Fin d)
    {V : 𝔼 → 𝔼} (hV : ContinuousOn V (univ \ coneSingular e)) :
    AEStronglyMeasurable V volume := by
  classical
  let U := univ \ coneSingular e
  have hU : IsOpen U := isOpen_regularPart e isOpen_univ
  have hUm : MeasurableSet U := hU.measurableSet
  change ContinuousOn V U at hV
  have hpiece : AEStronglyMeasurable (U.piecewise V (fun _ => (0 : 𝔼))) volume :=
    AEStronglyMeasurable.piecewise hUm (hV.aestronglyMeasurable hUm) aestronglyMeasurable_const
  apply hpiece.congr
  filter_upwards [ae_notMem_coneSingular e] with x hx
  exact Set.piecewise_eq_of_mem _ _ _ (show x ∈ U from ⟨mem_univ _, hx⟩)

theorem tendsto_integral_mul_cutProd (e : RealConeIndex κ ι ≃ Fin d) {f : 𝔼 → ℝ}
    (hf : Integrable f) :
    Tendsto (fun n => ∫ x, f x * cutProd e n Finset.univ x) atTop (𝓝 (∫ x, f x)) := by
  classical
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) ?_ hf.norm ?_ ?_
  · intro n
    exact hf.aestronglyMeasurable.mul
      (contDiff_cutProd e n Finset.univ).continuous.aestronglyMeasurable
  · intro n
    filter_upwards [] with x
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (cutProd_nonneg e n Finset.univ x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (cutProd_le_one e n Finset.univ x)
  · filter_upwards [ae_notMem_coneSingular e] with x hx
    simpa using (tendsto_cutProd_univ e hx).const_mul (f x)

end IntegralCutoff

section FluxLimit

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

theorem tendsto_integral_phi_inner_gradient_cutProd [NeZero d]
    (e : RealConeIndex κ ι ≃ Fin d) {V : 𝔼 → 𝔼} (hVae : AEStronglyMeasurable V volume)
    {M R : ℝ} (hM : ∀ x ∈ univ \ coneSingular e, ‖V x‖ ≤ M)
    (hVs : ∀ x, R < ‖x‖ → V x = 0) {U : Set 𝔼} {φ : 𝔼 → ℝ} (hφ : IsTestFn U φ) :
    Tendsto (fun n => ∫ x, φ x *
      ⟪V x, gradient (cutProd e n Finset.univ) x⟫_ℝ) atTop (𝓝 0) := by
  classical
  have hMae : ∀ᵐ x, ‖V x‖ ≤ M := by
    filter_upwards [ae_notMem_coneSingular e] with x hx
    exact hM x ⟨mem_univ _, hx⟩
  have hVsupp : HasCompactSupport V := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : 𝔼) R) ?_
    intro x hx
    apply hVs x
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  let A : 𝔼 → ℝ := fun x => ‖V x‖
  have hA : MemLp A 2 volume := by
    change MemLp (fun x => ‖V x‖) 2 volume
    apply hVsupp.norm.memLp_of_bound hVae.norm M
    filter_upwards [hMae] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (V x))] using hx
  have hg : ∀ n, Continuous (gradient (cutProd e n Finset.univ)) := fun n =>
    (toDual ℝ 𝔼).symm.continuous.comp
      ((contDiff_cutProd e n Finset.univ).continuous_fderiv (by simp))
  let B : ℕ → 𝔼 → ℝ := fun n x => ‖φ x‖ * ‖gradient (cutProd e n Finset.univ) x‖
  have hBcont : ∀ n, Continuous (B n) := by
    intro n
    exact hφ.continuous.norm.mul (hg n).norm
  have hBsupp : ∀ n, HasCompactSupport (B n) := by
    intro n
    exact hφ.hasCompactSupport.norm.mul_right
  have hB : ∀ n, MemLp (B n) 2 volume := fun n =>
    (hBcont n).memLp_of_hasCompactSupport (hBsupp n)
  have hE : Tendsto (fun n => ∫ x, B n x ^ 2) atTop (𝓝 0) := by
    simpa [B, mul_pow, Real.norm_eq_abs, sq_abs] using
      (tendsto_integral_sq_mul_norm_gradient_cutProd e Finset.univ hφ)
  have hBnorm : ∀ n, ‖(hB n).toLp (B n)‖ = √(∫ x, B n x ^ 2) := by
    intro n
    calc
      ‖(hB n).toLp (B n)‖ = √(‖(hB n).toLp (B n)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ = √(∫ x, ‖B n x‖ ^ 2) := by rw [norm_toLp_sq (hB n)]
      _ = √(∫ x, B n x ^ 2) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [] with x
        simp [Real.norm_eq_abs, sq_abs]
  have hCS : ∀ n, (∫ x, A x * B n x) ≤ ‖hA.toLp A‖ * ‖(hB n).toLp (B n)‖ := by
    intro n
    rw [← inner_toLp_real hA (hB n)]
    exact real_inner_le_norm _ _
  have hJ : ∀ n, |∫ x, φ x * ⟪V x, gradient (cutProd e n Finset.univ) x⟫_ℝ| ≤
      ‖hA.toLp A‖ * ‖(hB n).toLp (B n)‖ := by
    intro n
    calc
      |∫ x, φ x * ⟪V x, gradient (cutProd e n Finset.univ) x⟫_ℝ| =
          ‖∫ x, φ x * ⟪V x, gradient (cutProd e n Finset.univ) x⟫_ℝ‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, A x * B n x := by
        apply norm_integral_le_of_norm_le (hA.integrable_mul (hB n))
        filter_upwards [] with x
        change ‖φ x * ⟪V x, gradient (cutProd e n Finset.univ) x⟫_ℝ‖ ≤ A x * B n x
        calc
          ‖φ x * ⟪V x, gradient (cutProd e n Finset.univ) x⟫_ℝ‖ =
              ‖φ x‖ * |⟪V x, gradient (cutProd e n Finset.univ) x⟫_ℝ| := by
            simp only [norm_mul, Real.norm_eq_abs]
          _ ≤ ‖φ x‖ * (‖V x‖ * ‖gradient (cutProd e n Finset.univ) x‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (norm_nonneg _)
          _ = A x * B n x := by dsimp [A, B]; ring
      _ ≤ _ := hCS n
  have hnormlim : Tendsto (fun n => ‖(hB n).toLp (B n)‖) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hE
    rw [Real.sqrt_zero] at hs
    apply hs.congr
    intro n
    exact (hBnorm n).symm
  have hprod : Tendsto (fun n => ‖hA.toLp A‖ * ‖(hB n).toLp (B n)‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hnormlim)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun n => abs_nonneg _) hJ hprod

end FluxLimit

section CoordinateDivergence

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

theorem integral_divergence_eq_zero_coord [NeZero d] (e : RealConeIndex κ ι ≃ Fin d)
    {V : 𝔼 → 𝔼} (hV : ContDiffOn ℝ 1 V (univ \ coneSingular e))
    (hb : ∃ M : ℝ, ∀ x ∈ univ \ coneSingular e, ‖V x‖ ≤ M)
    (hs : ∃ R : ℝ, ∀ x, R < ‖x‖ → V x = 0)
    (hi : Integrable (fun x => divergence V x)) :
    ∫ x, divergence V x = 0 := by
  classical
  let U : Set 𝔼 := univ \ coneSingular e
  have hU : IsOpen U := isOpen_regularPart e isOpen_univ
  have hV' : ContDiffOn ℝ 1 V U := by simpa [U] using hV
  obtain ⟨M, hM⟩ := hb
  obtain ⟨R, hVs⟩ := hs
  have hM' : ∀ x ∈ U, ‖V x‖ ≤ M := by simpa [U] using hM
  have hVae : AEStronglyMeasurable V volume :=
    aestronglyMeasurable_of_continuousOn_coneRegular e hV.continuousOn
  let R₀ : ℝ := max R 0
  have hRle : R ≤ R₀ := le_max_left _ _
  have hR0 : 0 ≤ R₀ := le_max_right _ _
  obtain ⟨φ, hφΩ, hφ01, hφK⟩ := exists_cutoff
    (K := Metric.closedBall (0 : 𝔼) (R₀ + 1)) (Ω := Metric.ball (0 : 𝔼) (R₀ + 2))
    (isCompact_closedBall (0 : 𝔼) (R₀ + 1))
    (isOpen_ball : IsOpen (Metric.ball (0 : 𝔼) (R₀ + 2)))
    (Metric.closedBall_subset_ball (by dsimp [R₀]; linarith))
  have hφ : IsTestFn univ φ := hφΩ.mono (subset_univ _)
  have hφ_one_of_norm_le : ∀ {x : 𝔼}, ‖x‖ ≤ R₀ → φ x = 1 := by
    intro x hx
    apply hφK x
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hψ : ∀ n, IsTestFn U (fun x => cutProd e n Finset.univ x * φ x) := by
    intro n
    refine ⟨(contDiff_cutProd e n Finset.univ).mul hφ.contDiff,
      hφ.hasCompactSupport.mul_left, ?_⟩
    intro x hx
    have hxχ : x ∈ tsupport (cutProd e n Finset.univ) := tsupport_mul_subset_left hx
    refine ⟨mem_univ _, ?_⟩
    simp only [coneSingular, Set.mem_iUnion, not_exists]
    intro a
    exact cutProd_support_avoid e n Finset.univ hxχ (Finset.mem_univ a)
  have hVk : ∀ k, ContDiffOn ℝ 1 (fun x => V x k) U := by
    intro k
    have hproj : ContDiffOn ℝ 1 (fun _ : 𝔼 => EuclideanSpace.proj (𝕜 := ℝ) k) U :=
      contDiffOn_const
    simpa using hproj.clm_apply hV'
  have hflux : ∀ x, ⟪V x, gradient φ x⟫_ℝ = 0 := by
    intro x
    by_cases hx : ‖x‖ ≤ R₀
    · have hxball : x ∈ Metric.ball (0 : 𝔼) (R₀ + 1) := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      have hlocal : φ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hxball] with y hy
        apply hφK y
        rw [Metric.mem_closedBall, dist_zero_right]
        simpa only [dist_zero_right] using (Metric.mem_ball.mp hy).le
      have hg : gradient φ x = 0 := by
        have hh := hlocal.gradient_eq
        simpa using hh
      rw [hg, inner_zero_right]
    · have hxR : R < ‖x‖ := hRle.trans_lt (lt_of_not_ge hx)
      rw [hVs x hxR]
      simp
  have hdivφ : ∀ x, divergence V x * φ x = divergence V x := by
    intro x
    by_cases hx : ‖x‖ ≤ R₀
    · rw [hφ_one_of_norm_le hx, mul_one]
    · have hxR : R < ‖x‖ := hRle.trans_lt (lt_of_not_ge hx)
      have hlocal : V =ᶠ[𝓝 x] fun _ => (0 : 𝔼) := by
        have hopen : IsOpen {y : 𝔼 | R₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
        have hxmem : x ∈ {y : 𝔼 | R₀ < ‖y‖} := lt_of_not_ge hx
        filter_upwards [hopen.mem_nhds hxmem] with y hy
        exact hVs y (hRle.trans_lt hy)
      have hdiv : divergence V x = 0 := by
        unfold divergence
        apply Finset.sum_eq_zero
        intro k hk
        have hcomp : (fun y => V y k) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hlocal] with y hy
          rw [hy]
          rfl
        rw [hcomp.fderiv_eq]
        simp
      rw [hdiv, zero_mul]
  have hφint : Integrable (fun x => divergence V x * φ x) := by
    apply hi.mul_bdd hφ.continuous.aestronglyMeasurable (c := 1)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 x).1]
    exact (hφ01 x).2
  have hleft : Tendsto (fun n => ∫ x, divergence V x *
      (cutProd e n Finset.univ x * φ x)) atTop (𝓝 (∫ x, divergence V x)) := by
    have h := tendsto_integral_mul_cutProd e hφint
    have hlim : (∫ x, divergence V x * φ x) = ∫ x, divergence V x :=
      integral_congr_ae (Eventually.of_forall hdivφ)
    rw [hlim] at h
    apply h.congr
    intro n
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have hright_integrand : ∀ n x, ⟪V x, gradient (fun y =>
      cutProd e n Finset.univ y * φ y) x⟫_ℝ =
      φ x * ⟪V x, gradient (cutProd e n Finset.univ) x⟫_ℝ := by
    intro n x
    rw [gradient_mul ((contDiff_cutProd e n Finset.univ).differentiable (by simp))
      hφ.differentiable x]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hflux x]
    simp
  have hright : Tendsto (fun n => ∫ x, ⟪V x, gradient (fun y =>
      cutProd e n Finset.univ y * φ y) x⟫_ℝ) atTop (𝓝 0) := by
    have h := tendsto_integral_phi_inner_gradient_cutProd e hVae hM' hVs hφ
    apply h.congr
    intro n
    apply integral_congr_ae
    filter_upwards [] with x
    exact (hright_integrand n x).symm
  have hibp : ∀ n, (∫ x, divergence V x * (cutProd e n Finset.univ x * φ x)) =
      -∫ x, ⟪V x, gradient (fun y => cutProd e n Finset.univ y * φ y) x⟫_ℝ := fun n =>
    integral_divergence_mul_test hU hVk (hψ n)
  have hneg : Tendsto (fun n => -∫ x, ⟪V x, gradient (fun y =>
      cutProd e n Finset.univ y * φ y) x⟫_ℝ) atTop (𝓝 0) := by
    simpa using hright.neg
  have hI0 : Tendsto (fun n => ∫ x, divergence V x *
      (cutProd e n Finset.univ x * φ x)) atTop (𝓝 0) := by
    apply hneg.congr
    intro n
    exact (hibp n).symm
  exact tendsto_nhds_unique hleft hI0

end CoordinateDivergence

section ModelDivergence

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Fresh-named proof of the target singular divergence theorem. -/
theorem swarm_integral_divergence_eq_zero [NeZero d] (e : RealConeIndex κ ι ≃ Fin d)
    {W : RealConeModel κ ι → RealConeModel κ ι} (hW : ContDiffOn ℝ 1 W (regularModel κ ι))
    (hb : ∃ M : ℝ, ∀ y ∈ regularModel κ ι, ‖W y‖ ≤ M)
    (hs : ∃ R : ℝ, ∀ y, R < ‖y‖ → W y = 0)
    (hi : Integrable (fun y => divergence W y)) : ∫ y, divergence W y = 0 := by
  classical
  let U : Set 𝔼 := univ \ coneSingular e
  let V : 𝔼 → 𝔼 := fun x => coordIso e (W ((coordIso e).symm x))
  have hmap : MapsTo (coordIso e).symm U (regularModel κ ι) := by
    intro x hx
    have hx' : x ∉ coneSingular e := hx.2
    rw [coneSingular_eq] at hx'
    intro a ha
    exact hx' ⟨a, ha⟩
  have hWc : ContDiffOn ℝ 1 (fun x => W ((coordIso e).symm x)) U :=
    hW.comp (coordIso e).symm.contDiff.contDiffOn hmap
  have hV : ContDiffOn ℝ 1 V U := by
    have hh := (coordIso e).contDiff.comp_contDiffOn hWc
    simpa [V, Function.comp_def] using hh
  obtain ⟨M, hM⟩ := hb
  have hbV : ∃ M : ℝ, ∀ x ∈ U, ‖V x‖ ≤ M := by
    refine ⟨M, fun x hx => ?_⟩
    have h := hM _ (hmap hx)
    simpa [V] using h
  obtain ⟨R, hR⟩ := hs
  have hsV : ∃ R : ℝ, ∀ x, R < ‖x‖ → V x = 0 := by
    refine ⟨R, fun x hx => ?_⟩
    have hx' : R < ‖(coordIso e).symm x‖ := by simpa using hx
    have h := hR _ hx'
    simp [V, h]
  have hicomp : Integrable (fun x => divergence W ((coordIso e).symm x)) := by
    have hh := (coordIso e).symm.measurePreserving.integrable_comp_emb
      (coordIso e).symm.toMeasurableEquiv.measurableEmbedding (g := fun y => divergence W y)
    exact hh.mpr hi
  have hiV : Integrable (fun x => divergence V x) := by
    apply hicomp.congr
    filter_upwards [] with x
    exact (divergence_coordIso e W x).symm
  have hzero : ∫ x, divergence V x = 0 :=
    integral_divergence_eq_zero_coord e (by simpa [U] using hV) (by simpa [U] using hbV)
      hsV hiV
  have hEq : (∫ x, divergence V x) = ∫ y, divergence W y := by
    calc
      (∫ x, divergence V x) = ∫ x, divergence W ((coordIso e).symm x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact divergence_coordIso e W x
      _ = ∫ y, divergence W y := by
        simpa [Function.comp_def] using
          (coordIso e).symm.measurePreserving.integral_comp
            (coordIso e).symm.toMeasurableEquiv.measurableEmbedding (fun y => divergence W y)
  rw [hEq] at hzero
  exact hzero

end ModelDivergence

end SwarmM10
end ConicalKahler.Sobolev
