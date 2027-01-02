module

public import ConicalKahler.Schauder.Main

/-!
# Radius upgrade for the cone-ball Schauder estimate

The frozen theorem handles radii at most `1 / 2`.  This file proves the same
estimate up to any fixed radius `ρStar < 1`, with a constant depending on
`ρStar`.  The covering radius `(1 - r) / 2` keeps all auxiliary balls inside
the cone ball of radius one about the original centre.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The covering step on a cone ball of any fixed radius `r < 1`. -/
theorem m7_integral_eval_sq_ball [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {r : ℝ} (_hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : RealConeModel κ ι → ℝ) (F : Lp ℝ 2 (volume.restrict (ball (0 : 𝔼) 2)))
      (u : L2Pair volume (ball (0 : 𝔼) 2)) (U : RealConeModel κ ι → ℝ),
      (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 2)] (fun x => f ((coordIso e).symm x)) →
      (coneCoeff β e).IsWeakSolution (-F) u → IsRep e u U →
      ∀ x ∈ ball (0 : RealConeModel κ ι) 1, ∀ A : ℝ,
        (∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 → |f y| ≤ A) →
        ∀ D : D2Op β ι,
          IntegrableOn (fun y => D.eval U y ^ 2)
            (ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) r) ∧
          ∫ y in ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) r,
            D.eval U y ^ 2 ≤ C * (A ^ 2 + ‖u.fst‖ ^ 2) := by
  classical
  obtain ⟨C₀, c, hc, hC₀⟩ := hessian_bound hd β hβ e
  set R : ℝ := (1 - r) / 2 with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  set s : ℝ := min c 1 * R with hs
  have hs0 : 0 < s := by positivity
  have hsR : s ≤ R := by
    rw [hs]
    calc min c 1 * R ≤ 1 * R := by gcongr; exact min_le_right _ _
      _ = R := one_mul R
  have hsc : s ≤ c * R := by
    rw [hs]
    gcongr
    exact min_le_left _ _
  obtain ⟨t, -, htfin, ht⟩ := (isCompact_closedBall (0 : RealConeModel κ ι) 2).finite_cover_balls hs0
  lift t to Finset (RealConeModel κ ι) using htfin
  set V : ℝ := (volume (ball (0 : 𝔼) R)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨t.card * (|C₀| * (V + R⁻¹ ^ 4)), by positivity, ?_⟩
  intro f F u U hF hu hU x hx A hA D
  have hdle : ∀ p q : RealConeModel κ ι,
      dist (ConeProduct.mk p : ConeProduct β ι) (ConeProduct.mk q) ≤ ‖p - q‖ := fun p q =>
    (ConeProduct.dist_bounds_of_le_one (fun a => (hβ a).le) le_rfl zero_le_one
      (fun a => (β a).pos.le) p q).2
  have h0 : ∀ y : RealConeModel κ ι,
      dist (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι) (ConeProduct.mk y) = ‖y‖ := by
    intro y
    rw [ConeProduct.dist_of_cone_eq_zero (fun a => cone_zero a)]
    simp
  set B : Set (RealConeModel κ ι) :=
    ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) r with hB
  have hx1 : ‖x‖ < 1 := by simpa using hx
  set T : Finset (RealConeModel κ ι) := t.filter fun p => (ball p s ∩ B).Nonempty
  have hT : T ⊆ t := Finset.filter_subset _ _
  have hBT : B ⊆ ⋃ p ∈ T, ball p s := by
    intro y hy
    have hy1 : dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < r := by
      rw [dist_comm]
      exact hy
    have hy2 : y ∈ closedBall (0 : RealConeModel κ ι) 2 := by
      rw [mem_closedBall_zero_iff, ← h0 y]
      have := dist_triangle (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)
        (ConeProduct.mk x) (ConeProduct.mk y)
      rw [h0 x] at this
      linarith
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp (ht hy2)
    refine mem_iUnion₂.mpr ⟨p, ?_, hyp⟩
    exact Finset.mem_filter.mpr ⟨hp, y, hyp, hy⟩
  have hone : ∀ p ∈ T, IntegrableOn (fun y => D.eval U y ^ 2) (ball p s) ∧
      ∫ y in ball p s, D.eval U y ^ 2 ≤ |C₀| * (V + R⁻¹ ^ 4) * (A ^ 2 + ‖u.fst‖ ^ 2) := by
    intro p hp
    obtain ⟨-, z, hzp, hzB⟩ := Finset.mem_filter.mp hp
    have hz1 : dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk z) < r := by
      rw [dist_comm]
      exact hzB
    have hball : ∀ y ∈ ball p R,
        dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 := by
      intro y hy
      have h1 := dist_triangle (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk z)
        (ConeProduct.mk y)
      have h2 := dist_triangle (ConeProduct.mk z : ConeProduct β ι) (ConeProduct.mk p)
        (ConeProduct.mk y)
      have h3 := hdle z p
      have h4 := hdle p y
      rw [mem_ball, dist_eq_norm] at hzp hy
      rw [norm_sub_rev] at hy
      rw [hR] at hy hsR
      linarith
    have hsub2 : ball p R ⊆ ball (0 : RealConeModel κ ι) 2 := by
      intro y hy
      rw [mem_ball_zero_iff, ← h0 y]
      have := dist_triangle (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)
        (ConeProduct.mk x) (ConeProduct.mk y)
      rw [h0 x] at this
      linarith [hball y hy]
    have hsubE : ball (coordIso e p) R ⊆ ball (0 : 𝔼) 2 := by
      rw [← map_zero (coordIso e), ← (coordIso e).image_ball, ← (coordIso e).image_ball]
      exact image_mono hsub2
    obtain ⟨hi, hb⟩ := hC₀ p R (restrictLp hsubE (-F)) (L2Pair.restrict hsubE u) U (by positivity)
      (hu.restrict hsubE) (swarm_IsRep_restrict hsubE hU) D
    have hsb : ball p s ⊆ ball p (c * R) := ball_subset_ball hsc
    refine ⟨hi.mono_set hsb, (setIntegral_mono_set hi (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hsb)).trans (hb.trans ?_)⟩
    have hF' : ‖restrictLp hsubE (-F)‖ ^ 2 ≤ A ^ 2 * V := by
      rw [map_neg, norm_neg]
      exact norm_restrictLp_sq_le hF hsubE fun y hy => hA y (hball y hy)
    have hu' : ‖(L2Pair.restrict hsubE u).fst‖ ^ 2 ≤ ‖u.fst‖ ^ 2 := by
      rw [L2Pair.restrict_fst]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_restrictLp_le hsubE u.fst) 2
    have hA2 : 0 ≤ A ^ 2 := sq_nonneg _
    have hu2 : 0 ≤ ‖u.fst‖ ^ 2 := sq_nonneg _
    have hRi : 0 ≤ R⁻¹ ^ 4 := by positivity
    calc C₀ * (‖restrictLp hsubE (-F)‖ ^ 2 + R⁻¹ ^ 4 * ‖(L2Pair.restrict hsubE u).fst‖ ^ 2)
        ≤ |C₀| * (‖restrictLp hsubE (-F)‖ ^ 2 + R⁻¹ ^ 4 * ‖(L2Pair.restrict hsubE u).fst‖ ^ 2) := by
          gcongr
          exact le_abs_self _
      _ ≤ |C₀| * (A ^ 2 * V + R⁻¹ ^ 4 * ‖u.fst‖ ^ 2) := by gcongr
      _ ≤ |C₀| * (V + R⁻¹ ^ 4) * (A ^ 2 + ‖u.fst‖ ^ 2) := by
          rw [mul_assoc]
          gcongr
          nlinarith [mul_nonneg hV0 hu2, mul_nonneg hRi hA2]
  have hiU : IntegrableOn (fun y => D.eval U y ^ 2) (⋃ p ∈ T, ball p s) :=
    (integrableOn_finset_iUnion).mpr fun p hp => (hone p hp).1
  refine ⟨hiU.mono_set hBT, ?_⟩
  calc ∫ y in B, D.eval U y ^ 2 ≤ ∫ y in ⋃ p ∈ T, ball p s, D.eval U y ^ 2 :=
        setIntegral_mono_set hiU (Eventually.of_forall fun y => sq_nonneg _)
          (Eventually.of_forall hBT)
    _ ≤ ∑ p ∈ T, ∫ y in ball p s, D.eval U y ^ 2 :=
        setIntegral_finset_biUnion_le T _ (fun y => sq_nonneg _)
          (fun p _ => isOpen_ball.measurableSet) fun p hp => (hone p hp).1
    _ ≤ ∑ _p ∈ T, |C₀| * (V + R⁻¹ ^ 4) * (A ^ 2 + ‖u.fst‖ ^ 2) :=
        Finset.sum_le_sum fun p hp => (hone p hp).2
    _ = T.card * (|C₀| * (V + R⁻¹ ^ 4) * (A ^ 2 + ‖u.fst‖ ^ 2)) := by simp
    _ ≤ t.card * (|C₀| * (V + R⁻¹ ^ 4) * (A ^ 2 + ‖u.fst‖ ^ 2)) := by
        gcongr
    _ = t.card * (|C₀| * (V + R⁻¹ ^ 4)) * (A ^ 2 + ‖u.fst‖ ^ 2) := by ring

/-- The conclusion of Theorem 1.1 with the radius restriction replaced by
`0 < ρ ≤ ρStar`.  The constant is allowed to depend on `ρStar`. -/
def SchauderEstimateUpTo [NeZero d] (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (α ρStar : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (f : RealConeModel κ ι → ℝ) (F : Lp ℝ 2 (volume.restrict (ball (0 : 𝔼) 2)))
    (u : L2Pair volume (ball (0 : 𝔼) 2)),
    (∃ H₀ : ℝ, ∀ y ∈ ball (0 : RealConeModel κ ι) 2, ∀ z ∈ ball (0 : RealConeModel κ ι) 2,
      |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk z) ^ α) →
    (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 2)] (fun x => f ((coordIso e).symm x)) →
    (coneCoeff β e).IsWeakSolution (-F) u →
    ∃ U : RealConeModel κ ι → ℝ, IsRep e u U ∧
      ∀ x ∈ ball (0 : RealConeModel κ ι) 1, ∀ H : ℝ, 0 ≤ H →
        (∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
          |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α) →
        ∀ D : D2Op β ι, ∃ τ K : ℝ, 0 ≤ K ∧ |τ| + K ≤ C * (|f x| + H + ‖u.fst‖) ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρStar →
            IntegrableOn (fun y => (D.eval U y - τ) ^ 2)
              (ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) ρ) ∧
            √((ρ ^ d)⁻¹ * ∫ y in ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) ρ,
              (D.eval U y - τ) ^ 2) ≤ K * ρ ^ α

/-- **Radius-corrected Theorem 1.1.**  For every fixed `0 < ρStar < 1`, the
Campanato estimate holds for all `0 < ρ ≤ ρStar`, with a constant depending on
`ρStar`.  The proof preserves and reuses the frozen radius-`1/2` theorem. -/
theorem theorem_1_1_upTo [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ α ρStar : ℝ}
    (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    (hα0 : 0 < α) (hαμ : α < μ) (hρStar0 : 0 < ρStar) (hρStar1 : ρStar < 1) :
    SchauderEstimateUpTo β e α ρStar := by
  obtain ⟨C₂, hC₂, hbig⟩ := m7_integral_eval_sq_ball hd β hβ e (r := ρStar) hρStar0 hρStar1
  obtain ⟨C₀, hMain⟩ := theorem_1_1 hd β hβ e hμ1 hμ hα0 hαμ
  have hα1 : α < 1 := hαμ.trans_le hμ1
  set l : ℝ := ConeProduct.lowerConst β with hl
  have hl0 : 0 < l := ConeProduct.lowerConst_pos β
  set V : ℝ := (volume (ball (0 : RealConeModel κ ι) (ρStar / l))).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set ρ₁ : ℝ := 1 / 2 with hρ₁
  have hρ₁0 : 0 < ρ₁ := by rw [hρ₁]; norm_num
  have hρ₁1 : ρ₁ ≤ 1 := by rw [hρ₁]; norm_num
  set K₂ : ℝ := √(ρ₁ ^ (d + 2))⁻¹ * √(2 * C₂ + 2 * C₀ ^ 2 * V) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨C₀ + K₂, ?_⟩
  intro f F u hf hF hu
  obtain ⟨U, hU, hmain⟩ := hMain f F u hf hF hu
  refine ⟨U, hU, ?_⟩
  intro x hx H hH hfx D
  obtain ⟨τ, K, hK, hτK, hρ⟩ := hmain x hx H hH hfx D
  set N : ℝ := |f x| + H + ‖u.fst‖ with hN
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  change |τ| + K ≤ C₀ * N at hτK
  have hτ : |τ| ≤ C₀ * N := by linarith
  have hA : ∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
      |f y| ≤ |f x| + H := by
    intro y hy
    have h1 := hfx y hy
    have h2 : dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α ≤ 1 :=
      Real.rpow_le_one dist_nonneg hy.le hα0.le
    have h3 : |f y| ≤ |f x| + |f y - f x| := by
      calc |f y| = |f x + (f y - f x)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith
  obtain ⟨hib, hbb⟩ := hbig f F u U hF hu hU x hx (|f x| + H) hA D
  have hK₂N : 0 ≤ K₂ * N := mul_nonneg hK₂0 hN0
  refine ⟨τ, K + K₂ * N, by positivity, ?_, ?_⟩
  · calc |τ| + (K + K₂ * N) = (|τ| + K) + K₂ * N := by ring
      _ ≤ C₀ * N + K₂ * N := add_le_add hτK (le_refl _)
      _ = (C₀ + K₂) * N := by ring
  intro ρ hρ0 hρStar
  by_cases hsmall : ρ ≤ 1 / 2
  · obtain ⟨hi, hb⟩ := hρ ρ hρ0 hsmall
    refine ⟨hi, ?_⟩
    have hKle : K ≤ K + K₂ * N := by linarith
    exact hb.trans (mul_le_mul_of_nonneg_right hKle (by positivity))
  · rw [not_le] at hsmall
    have hρ₁ρ : ρ₁ < ρ := by rw [hρ₁]; exact hsmall
    set B : Set (RealConeModel κ ι) :=
      ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) ρ with hB
    set B₂ : Set (RealConeModel κ ι) :=
      ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) ρStar with hB₂
    have hBB : B ⊆ B₂ := preimage_mono (ball_subset_ball hρStar)
    have hsub : ∀ q : ℝ, ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) q ⊆
        ball x (q / l) := fun q =>
      (ConeProduct.ball_subset hl0 (zero_lt_one.trans_le (ConeProduct.one_le_upperConst β))
        ConeProduct.dist_bounds_uniform x q).2
    have hfin : volume (ball x (ρStar / l)) < ⊤ := measure_ball_lt_top
    have hfin₂ : volume B₂ < ⊤ := (measure_mono (hsub ρStar)).trans_lt hfin
    have hV₂ : (volume B₂).toReal ≤ V := by
      rw [hV, ← Measure.addHaar_ball_center volume x]
      exact ENNReal.toReal_mono hfin.ne (measure_mono (hsub ρStar))
    have hB₂2 : B₂ ⊆ ball (0 : RealConeModel κ ι) 2 := by
      intro y hy
      have hy1 : dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < ρStar := by
        rw [dist_comm]
        exact hy
      have h1 := dist_triangle (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)
        (ConeProduct.mk x) (ConeProduct.mk y)
      rw [ConeProduct.dist_of_cone_eq_zero (fun a => cone_zero a),
        ConeProduct.dist_of_cone_eq_zero (fun a => cone_zero a), zero_sub, zero_sub, norm_neg,
        norm_neg] at h1
      have hx1 : ‖x‖ < 1 := by simpa using hx
      rw [mem_ball_zero_iff]
      linarith
    have hae : ∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι := by
      rw [show (∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι) ↔
        ∀ᵐ y : RealConeModel κ ι, ∀ a, y.cone a ≠ 0 from Iff.rfl, ae_all_iff]
      exact fun a => ae_cone_ne_zero a
    have hmeas : AEStronglyMeasurable (D.eval U) (volume.restrict B₂) := by
      have hcont : ContinuousOn (D.eval U) (ball (0 : RealConeModel κ ι) 2 ∩ regularModel κ ι) := by
        refine continuousOn_eval D isOpen_ball ?_
        have h1 := hU.contDiffOn
        rw [← map_zero (coordIso e), swarm_preimage_ball_coordIso] at h1
        exact h1
      have h2 := hcont.aestronglyMeasurable (μ := volume)
        (isOpen_ball.inter isOpen_regularModel).measurableSet
      have h3 : volume.restrict (ball (0 : RealConeModel κ ι) 2 ∩ regularModel κ ι) =
          volume.restrict (ball (0 : RealConeModel κ ι) 2) :=
        Measure.restrict_congr_set (inter_ae_eq_left_of_ae_eq_univ
          (eventuallyEqSet_univ.mpr hae))
      rw [h3] at h2
      exact h2.mono_measure (Measure.restrict_mono hB₂2 le_rfl)
    have hconst : IntegrableOn (fun _ : RealConeModel κ ι => 2 * τ ^ 2) B₂ :=
      integrableOn_const hfin₂.ne
    have hdom : IntegrableOn (fun y => 2 * D.eval U y ^ 2 + 2 * τ ^ 2) B₂ :=
      (hib.const_mul 2).add hconst
    have hpt : ∀ y, (D.eval U y - τ) ^ 2 ≤ 2 * D.eval U y ^ 2 + 2 * τ ^ 2 := fun y => by
      nlinarith [sq_nonneg (D.eval U y + τ)]
    have hint : IntegrableOn (fun y => (D.eval U y - τ) ^ 2) B₂ := by
      refine Integrable.mono' hdom ((hmeas.sub aestronglyMeasurable_const).pow 2)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt y
    refine ⟨hint.mono_set hBB, ?_⟩
    have hρd : 0 < ρ ^ d := by positivity
    rw [show (K + K₂ * N) * ρ ^ α = √(((K + K₂ * N) * ρ ^ α) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_mul_le_iff₀ hρd, mul_comm]
    have hA0 : 0 ≤ |f x| + H := by positivity
    have hu0 : 0 ≤ ‖u.fst‖ := norm_nonneg _
    have hNsq : (|f x| + H) ^ 2 + ‖u.fst‖ ^ 2 ≤ N ^ 2 := by
      rw [hN]
      nlinarith [mul_nonneg hA0 hu0]
    have hτsq : τ ^ 2 ≤ (C₀ * N) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
    have hstep : ∫ y in B, (D.eval U y - τ) ^ 2 ≤ (2 * C₂ + 2 * C₀ ^ 2 * V) * N ^ 2 := by
      calc ∫ y in B, (D.eval U y - τ) ^ 2 ≤ ∫ y in B₂, (D.eval U y - τ) ^ 2 :=
            setIntegral_mono_set hint (Eventually.of_forall fun y => sq_nonneg _)
              (Eventually.of_forall hBB)
        _ ≤ ∫ y in B₂, (2 * D.eval U y ^ 2 + 2 * τ ^ 2) :=
            integral_mono hint hdom hpt
        _ = 2 * (∫ y in B₂, D.eval U y ^ 2) + (volume B₂).toReal * (2 * τ ^ 2) := by
            rw [integral_add (hib.const_mul 2) hconst, integral_const_mul, setIntegral_const,
              smul_eq_mul, Measure.real]
        _ ≤ 2 * (C₂ * ((|f x| + H) ^ 2 + ‖u.fst‖ ^ 2)) + V * (2 * (C₀ * N) ^ 2) := by
            gcongr
        _ ≤ 2 * (C₂ * N ^ 2) + V * (2 * (C₀ * N) ^ 2) := by gcongr
        _ = (2 * C₂ + 2 * C₀ ^ 2 * V) * N ^ 2 := by ring
    have hS0 : 0 ≤ 2 * C₂ + 2 * C₀ ^ 2 * V := by positivity
    have hK₂sq : K₂ ^ 2 = (ρ₁ ^ (d + 2))⁻¹ * (2 * C₂ + 2 * C₀ ^ 2 * V) := by
      rw [hK₂, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hS0]
    have hpow : ρ₁ ^ (d + 2) ≤ (ρ ^ α) ^ 2 * ρ ^ d := by
      have h1 : ρ₁ ≤ ρ ^ α := by
        calc ρ₁ = ρ₁ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ρ₁ ^ α := Real.rpow_le_rpow_of_exponent_ge hρ₁0 hρ₁1 hα1.le
          _ ≤ ρ ^ α := Real.rpow_le_rpow hρ₁0.le hρ₁ρ.le hα0.le
      calc ρ₁ ^ (d + 2) = ρ₁ ^ 2 * ρ₁ ^ d := by ring
        _ ≤ (ρ ^ α) ^ 2 * ρ ^ d := by gcongr
    refine hstep.trans ?_
    calc (2 * C₂ + 2 * C₀ ^ 2 * V) * N ^ 2
        = K₂ ^ 2 * N ^ 2 * ρ₁ ^ (d + 2) := by
          rw [hK₂sq]
          field_simp
      _ ≤ K₂ ^ 2 * N ^ 2 * ((ρ ^ α) ^ 2 * ρ ^ d) := by gcongr
      _ = (K₂ * N * ρ ^ α) ^ 2 * ρ ^ d := by ring
      _ ≤ ((K + K₂ * N) * ρ ^ α) ^ 2 * ρ ^ d := by
        have hle : K₂ * N ≤ K + K₂ * N := by linarith
        gcongr

/-- At radius `1 / 2`, the generalized statement is exactly the frozen
`SchauderEstimate`; no hypothesis or conclusion has been changed. -/
theorem schauderEstimateUpTo_half_iff [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (α : ℝ) :
    SchauderEstimateUpTo β e α (1 / 2) ↔ SchauderEstimate β e α := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun f F u hf hF hu => ?_⟩
    obtain ⟨U, hU, h⟩ := hC f F u hf hF hu
    refine ⟨U, hU, fun x hx H hH hfx D => ?_⟩
    obtain ⟨τ, K, hK, hbound, hρ⟩ := h x hx H hH hfx D
    exact ⟨τ, K, hK, hbound, fun ρ hρ0 hρhalf => hρ ρ hρ0 hρhalf⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, fun f F u hf hF hu => ?_⟩
    obtain ⟨U, hU, h⟩ := hC f F u hf hF hu
    refine ⟨U, hU, fun x hx H hH hfx D => ?_⟩
    obtain ⟨τ, K, hK, hbound, hρ⟩ := h x hx H hH hfx D
    exact ⟨τ, K, hK, hbound, fun ρ hρ0 hρhalf => hρ ρ hρ0 hρhalf⟩

end ConicalKahler.Sobolev
