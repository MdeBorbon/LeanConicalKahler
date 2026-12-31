module

public import ConicalKahler.Schauder.FlattenDeriv

set_option autoImplicit false

/-!
# The cut threshold for balls in a two-dimensional cone (Appendix A.1)

For `0 < β < 1`, write `p = polarMap (d, 0)` with `d > 0`, and let `oppositeDist β d` be
the threshold function for the distance from `p` to the opposite ray
`{polarMap (s, π) | s > 0}`:

* `d * sin (πβ)` when `0 < β ≤ 1/2`;
* `d` when `1/2 ≤ β < 1`.

The main theorem `cone_ball_avoids_oppositeRay_iff` proves that the open unit cone ball
about `p` is disjoint from the opposite ray if and only if `1 ≤ oppositeDist β d`.
In particular, for `0 < β ≤ 1/2` this is `d ≥ 1 / sin (πβ)`, and for `1/2 ≤ β < 1`
it is `d ≥ 1`. This is the corrected threshold of Appendix A.1 (`PAPER_REVIEW.md`, V6).

The module also reuses `ConicalKahler.Sobolev.develop` to prove a developing bijection and a
centre-to-point distance formula when `R < oppositeDist β d`. Under the stronger bound
`R < β * d`, it constructs an actual `IsometryEquiv` for the global `ConeTwo` metric.

**Scope.** Pairwise preservation of the global cone distance under only
`R < oppositeDist β d` is false; an explicit counterexample is proved below. Thus the weaker
bijection theorem must not be read as a global metric-isometry theorem. No intrinsic length
metric on the ball, product-cone statement, or Lemma 4.1 is formalised here.
-/

@[expose] public section

noncomputable section

open Real
open scoped Real

namespace ConicalKahler.ConeBallGeometry

/-! ### Elementary hinge estimates -/

theorem mul_sin_le_hingeDist' (d s φ : ℝ) : d * Real.sin φ ≤ hingeDist d s φ := by
  rw [hingeDist]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (s - d * Real.cos φ), Real.sin_sq_add_cos_sq φ]

theorem hingeDist_cos' {d φ : ℝ} (hd : 0 ≤ d) (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π) :
    hingeDist d (d * Real.cos φ) φ = d * Real.sin φ := by
  rw [hingeDist, ← Real.sqrt_sq (mul_nonneg hd (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ))]
  congr 1
  nlinarith [Real.sin_sq_add_cos_sq φ]

/-- The cone distance from `(d, 0)` to `(s, π)` when `0 < β ≤ 1`. -/
theorem coneDist_opposite_ray' {β d s : ℝ} (hβ1 : β ≤ 1) (hd : 0 < d) (hs : 0 < s) :
    coneDist β (polarMap (d, 0)) (polarMap (s, π)) = hingeDist d s (β * Real.pi) := by
  rw [coneDist, coneVertexAngle, angle_polarMap hd hs (by rw [zero_sub, abs_neg,
      abs_of_pos Real.pi_pos]),
    zero_sub, abs_neg, abs_of_pos Real.pi_pos, norm_polarMap_of_nonneg hd.le,
    norm_polarMap_of_nonneg hs.le,
    min_eq_left (mul_le_of_le_one_left Real.pi_pos.le hβ1)]

/-! ### Distance to the opposite ray -/

/-- The threshold function for the distance from `(d, 0)` to the opposite ray. -/
def oppositeDist (β d : ℝ) : ℝ :=
  if β ≤ 1 / 2 then d * Real.sin (β * Real.pi) else d

theorem oppositeDist_le_coneDist {β d s : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hd : 0 < d) (hs : 0 < s) :
    oppositeDist β d ≤ coneDist β (polarMap (d, 0)) (polarMap (s, π)) := by
  rw [coneDist_opposite_ray' hβ1 hd hs]
  unfold oppositeDist
  by_cases h : β ≤ 1 / 2
  · simp only [h, ↓reduceIte]
    exact mul_sin_le_hingeDist' d s (β * Real.pi)
  · simp only [h, ↓reduceIte]
    rw [hingeDist]
    apply Real.le_sqrt_of_sq_le
    have hge : (1 / 2 : ℝ) ≤ β := (not_le.mp h).le
    have hbπlower : Real.pi / 2 ≤ β * Real.pi := by
      nlinarith [mul_le_mul_of_nonneg_right hge Real.pi_pos.le]
    have hbπ : β * Real.pi ≤ Real.pi + Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hcos : Real.cos (β * Real.pi) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hbπlower hbπ
    nlinarith [mul_nonneg hd.le hs.le]

/-- If `cos (πβ) ≤ 0` and `d < 1`, there is a positive radius `s` with
`hingeDist d s (πβ) < 1`. -/
theorem exists_hingeDist_lt_one {β d : ℝ}
    (hcos : Real.cos (β * Real.pi) ≤ 0) (hd : 0 < d) (hd1 : d < 1) :
    ∃ s : ℝ, 0 < s ∧ hingeDist d s (β * Real.pi) < 1 := by
  have hgap : 0 < 1 - d ^ 2 := by nlinarith
  set C : ℝ := -2 * d * Real.cos (β * Real.pi)
  have hC : 0 ≤ C := by
    dsimp [C]
    nlinarith
  refine ⟨min 1 ((1 - d ^ 2) / (4 * (C + 1))), ?_, ?_⟩
  · have hXpos : 0 < (1 - d ^ 2) / (4 * (C + 1)) := by positivity
    exact lt_min (by norm_num) hXpos
  · set s : ℝ := min 1 ((1 - d ^ 2) / (4 * (C + 1)))
    have hs1 : s ≤ 1 := min_le_left _ _
    have hsX : s ≤ (1 - d ^ 2) / (4 * (C + 1)) := min_le_right _ _
    have hs0 : 0 < s := lt_min (by norm_num) (by positivity : 0 < (1 - d ^ 2) / (4 * (C + 1)))
    have hs_sq : s ^ 2 ≤ s := by nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hs1)]
    have hs_le : s ≤ (1 - d ^ 2) / 4 := by
      have hden : (1 : ℝ) ≤ 4 * (C + 1) := by linarith
      have hXle : (1 - d ^ 2) / (4 * (C + 1)) ≤ (1 - d ^ 2) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 4)]
        nlinarith
      linarith
    have hCs : C * s ≤ C * ((1 - d ^ 2) / (4 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hsX hC
    have hCfrac : C * ((1 - d ^ 2) / (4 * (C + 1))) ≤ (1 - d ^ 2) / 4 := by
      rw [mul_div_assoc']
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 4)]
      nlinarith
    have hle : d ^ 2 + s ^ 2 - 2 * d * s * Real.cos (β * Real.pi) < 1 := by
      have htail : d ^ 2 + s ^ 2 - 2 * d * s * Real.cos (β * Real.pi) =
          d ^ 2 + s ^ 2 + C * s := by
        dsimp [C]; ring
      rw [htail]
      nlinarith
    rw [hingeDist, Real.sqrt_lt (hinge_expr_nonneg hd.le hs0.le (β * Real.pi))
      (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using hle

/-- The open unit cone ball about `(d,0)` misses the opposite ray iff `1 ≤ oppositeDist β d`. -/
theorem cone_ball_avoids_oppositeRay_iff {β d : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hd : 0 < d) :
    (∀ s : ℝ, 0 < s → 1 ≤ coneDist β (polarMap (d, 0)) (polarMap (s, π))) ↔
      1 ≤ oppositeDist β d := by
  constructor
  · intro h
    unfold oppositeDist
    by_cases hβ : β ≤ 1 / 2
    · simp only [hβ, ↓reduceIte]
      by_contra hnot
      have hlt : d * Real.sin (β * Real.pi) < 1 := lt_of_not_ge hnot
      rcases lt_or_eq_of_le hβ with hβlt | hβeq
      · -- `β < 1/2`: the minimum is attained at `s = d cos (πβ) > 0`
        have hβπ0 : 0 ≤ β * Real.pi := mul_nonneg hβ0.le Real.pi_pos.le
        have hβπ2 : β * Real.pi ≤ Real.pi / 2 := by
          calc β * Real.pi ≤ (1 / 2) * Real.pi :=
                mul_le_mul_of_nonneg_right hβlt.le Real.pi_pos.le
            _ = Real.pi / 2 := by ring
        have hβππ : β * Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
        have hβπ2lt : β * Real.pi < Real.pi / 2 := by
          calc β * Real.pi < (1 / 2) * Real.pi :=
                mul_lt_mul_of_pos_right hβlt Real.pi_pos
            _ = Real.pi / 2 := by ring
        have hcos_pos : 0 < Real.cos (β * Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβπ2lt⟩
        set s : ℝ := d * Real.cos (β * Real.pi)
        have hs : 0 < s := mul_pos hd hcos_pos
        have hcone := h s hs
        have hdist := coneDist_opposite_ray' hβ1.le hd hs
        rw [hdist, hingeDist_cos' hd.le hβπ0 hβππ] at hcone
        linarith
      · -- `β = 1/2`: `cos (πβ) = 0`, use a small radius
        subst hβeq
        have hcos0 : Real.cos ((1 / 2 : ℝ) * Real.pi) ≤ 0 := by
          rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring]
          simp
        have hsin1 : Real.sin ((1 / 2 : ℝ) * Real.pi) = 1 := by
          rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
        rw [hsin1, mul_one] at hlt
        obtain ⟨s, hs, hsmall⟩ := exists_hingeDist_lt_one hcos0 hd hlt
        have hcone := h s hs
        have hdist := coneDist_opposite_ray' hβ1.le hd hs
        rw [hdist] at hcone
        linarith
    · simp only [hβ, ↓reduceIte]
      by_contra hnot
      have hlt : d < 1 := lt_of_not_ge hnot
      have hβπlower : Real.pi / 2 ≤ β * Real.pi := by
        have hge : (1 / 2 : ℝ) ≤ β := (not_le.mp hβ).le
        calc Real.pi / 2 = (1 / 2) * Real.pi := by ring
          _ ≤ β * Real.pi := mul_le_mul_of_nonneg_right hge Real.pi_pos.le
      have hβπ : β * Real.pi ≤ Real.pi + Real.pi / 2 := by nlinarith [Real.pi_pos]
      have hcos_nonpos : Real.cos (β * Real.pi) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hβπlower hβπ
      obtain ⟨s, hs, hsmall⟩ := exists_hingeDist_lt_one hcos_nonpos hd hlt
      have hcone := h s hs
      have hdist := coneDist_opposite_ray' hβ1.le hd hs
      rw [hdist] at hcone
      linarith
  · intro h s hs
    exact h.trans (oppositeDist_le_coneDist hβ0 hβ1.le hd hs)

theorem cone_ball_avoids_oppositeRay_threshold_half_le {β d : ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 2) (hd : 0 < d) :
    (∀ s : ℝ, 0 < s → 1 ≤ coneDist β (polarMap (d, 0)) (polarMap (s, π))) ↔
      1 ≤ d * Real.sin (β * Real.pi) := by
  have hβ1 : β < 1 := by nlinarith
  rw [cone_ball_avoids_oppositeRay_iff hβ0 hβ1 hd]
  unfold oppositeDist
  simp only [hβ, ↓reduceIte]

theorem cone_ball_avoids_oppositeRay_threshold_half_lt {β d : ℝ}
    (hβ0 : 0 < β) (hβ2 : 1 / 2 < β) (hβ1 : β < 1) (hd : 0 < d) :
    (∀ s : ℝ, 0 < s → 1 ≤ coneDist β (polarMap (d, 0)) (polarMap (s, π))) ↔
      1 ≤ d := by
  have hnot : ¬ β ≤ 1 / 2 := by linarith
  rw [cone_ball_avoids_oppositeRay_iff hβ0 hβ1 hd]
  unfold oppositeDist
  simp only [hnot, ↓reduceIte]

/-- **Corrected Appendix A.1 threshold, `0 < β ≤ 1/2`.** The open unit ball at `(d,0)` misses
the opposite ray iff `d ≥ 1 / sin (πβ)` (equivalently `1 ≤ d * sin (πβ)`). -/
theorem cone_ball_avoids_oppositeRay_iff_one_div_sin {β d : ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 2) (hd : 0 < d) :
    (∀ s : ℝ, 0 < s → 1 ≤ coneDist β (polarMap (d, 0)) (polarMap (s, π))) ↔
      1 / Real.sin (β * Real.pi) ≤ d := by
  have hβπ0 : 0 ≤ β * Real.pi := mul_nonneg hβ0.le Real.pi_pos.le
  have hβπle : β * Real.pi ≤ Real.pi / 2 := by
    calc β * Real.pi ≤ (1 / 2) * Real.pi :=
          mul_le_mul_of_nonneg_right hβ Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hβππ : β * Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (β * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) hβππ
  have hsin := cone_ball_avoids_oppositeRay_threshold_half_le hβ0 hβ hd
  rw [hsin]
  exact (div_le_iff₀ hsin_pos).symm


/-! ### The developing map -/

/-- The single-valued developing map on the cut plane, reusing the project's `develop` API. -/
abbrev developingMap (β : ℝ) (p : ℂ) : ℂ :=
  ConicalKahler.Sobolev.develop β p

theorem developingMap_real {β d : ℝ} (hd : 0 ≤ d) :
    developingMap β (d : ℂ) = (d : ℂ) := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [developingMap, ConicalKahler.Sobolev.develop]
  · exact ConicalKahler.Sobolev.develop_ofReal_pos β d hd

theorem developingMap_polarMap {β r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-π) π) :
    developingMap β (polarMap (r, θ)) = polarMap (r, β * θ) := by
  have hp : polarMap (r, θ) =
      (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    simp [polarMap, Complex.exp_mul_I]
  have harg : Complex.arg (polarMap (r, θ)) = θ := by
    rw [hp]
    exact Complex.arg_mul_cos_add_sin_mul_I hr hθ
  change (‖polarMap (r, θ)‖ : ℂ) *
    Complex.exp (((β * Complex.arg (polarMap (r, θ)) : ℝ) : ℂ) * Complex.I) = _
  rw [harg, norm_polarMap_of_nonneg hr.le]
  rfl

/-! ### Distance comparisons in Euclidean coordinates -/

/-- `‖q - d‖ = hingeDist d ‖q‖ (arg q)`. -/
theorem norm_sub_real_eq_hingeDist_arg (q : ℂ) (d : ℝ) :
    ‖q - (d : ℂ)‖ = hingeDist d ‖q‖ (Complex.arg q) := by
  have hq : q = polarMap (‖q‖, Complex.arg q) := by
    simp [polarMap, Complex.norm_mul_exp_arg_mul_I]
  have hd : (d : ℂ) = polarMap (d, 0) := by simp [polarMap]
  calc ‖q - (d : ℂ)‖ = ‖(d : ℂ) - q‖ := norm_sub_rev _ _
    _ = ‖polarMap (d, 0) - q‖ := by rw [hd]
    _ = ‖polarMap (d, 0) - polarMap (‖q‖, Complex.arg q)‖ :=
        congrArg (fun z => ‖polarMap (d, 0) - z‖) hq
    _ = hingeDist d ‖q‖ (0 - Complex.arg q) :=
        (hingeDist_eq_norm_sub d ‖q‖ 0 (Complex.arg q)).symm
    _ = hingeDist d ‖q‖ (Complex.arg q) := by rw [zero_sub, hingeDist_neg]

/-- If `|arg q| ≥ πβ` then `q` lies outside the open developing wedge, and its Euclidean
distance from `(d,0)` is at least `oppositeDist β d`. -/
theorem oppositeDist_le_norm_sub_real {β d : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    {q : ℂ} (harg : β * Real.pi ≤ |Complex.arg q|) :
    oppositeDist β d ≤ ‖q - (d : ℂ)‖ := by
  rw [norm_sub_real_eq_hingeDist_arg]
  have hphi_eq : hingeDist d ‖q‖ |Complex.arg q| = hingeDist d ‖q‖ (Complex.arg q) := by
    by_cases hsign : 0 ≤ Complex.arg q
    · rw [abs_of_nonneg hsign]
    · have hneg : Complex.arg q < 0 := lt_of_not_ge hsign
      rw [abs_of_neg hneg, hingeDist_neg]
  have hφ0 : 0 ≤ |Complex.arg q| := abs_nonneg _
  have hφπ : |Complex.arg q| ≤ Real.pi := Complex.abs_arg_le_pi q
  unfold oppositeDist
  by_cases hβ : β ≤ 1 / 2
  · simp only [hβ, ↓reduceIte]
    have hβπ0 : 0 ≤ β * Real.pi := mul_nonneg hβ0.le Real.pi_pos.le
    have hβπhalf : β * Real.pi ≤ Real.pi / 2 := by
      calc β * Real.pi ≤ (1 / 2) * Real.pi :=
            mul_le_mul_of_nonneg_right hβ Real.pi_pos.le
        _ = Real.pi / 2 := by ring
    rcases le_total |Complex.arg q| (Real.pi / 2) with hle | hge
    · have hsin : Real.sin (β * Real.pi) ≤ Real.sin |Complex.arg q| :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], hβπhalf⟩ ⟨by linarith [Real.pi_pos], hle⟩ harg
      calc d * Real.sin (β * Real.pi) ≤ d * Real.sin |Complex.arg q| :=
            mul_le_mul_of_nonneg_left hsin hd.le
        _ ≤ hingeDist d ‖q‖ |Complex.arg q| := mul_sin_le_hingeDist' d ‖q‖ |Complex.arg q|
        _ = hingeDist d ‖q‖ (Complex.arg q) := hphi_eq
    · have hcos : Real.cos |Complex.arg q| ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
      have hnegcos : 0 ≤ -Real.cos |Complex.arg q| := by linarith
      have hnn : 0 ≤ 2 * d * ‖q‖ * (-Real.cos |Complex.arg q|) :=
        mul_nonneg (mul_nonneg (by positivity) (norm_nonneg q)) hnegcos
      have hle : d ≤ hingeDist d ‖q‖ |Complex.arg q| := by
        rw [hingeDist]
        apply Real.le_sqrt_of_sq_le
        nlinarith [sq_nonneg ‖q‖, hnn]
      have hsin_le_one : Real.sin (β * Real.pi) ≤ 1 := Real.sin_le_one _
      have hd_le : d * Real.sin (β * Real.pi) ≤ d := by
        have hsin0 : 0 ≤ Real.sin (β * Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hβπ0 (by linarith [Real.pi_pos])
        nlinarith [hsin0]
      exact (hd_le.trans hle).trans (le_of_eq hphi_eq)
  · simp only [hβ, ↓reduceIte]
    have hhalf : (1 / 2 : ℝ) ≤ β := (not_le.mp hβ).le
    have hphige : Real.pi / 2 ≤ |Complex.arg q| := by
      have : Real.pi / 2 = (1 / 2) * Real.pi := by ring
      rw [this]
      exact le_trans (mul_le_mul_of_nonneg_right hhalf Real.pi_pos.le) harg
    have hcos : Real.cos |Complex.arg q| ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hphige (by linarith [Real.pi_pos])
    have hnegcos : 0 ≤ -Real.cos |Complex.arg q| := by linarith
    have hnn : 0 ≤ 2 * d * ‖q‖ * (-Real.cos |Complex.arg q|) :=
      mul_nonneg (mul_nonneg (by positivity) (norm_nonneg q)) hnegcos
    have hle : d ≤ hingeDist d ‖q‖ |Complex.arg q| := by
      rw [hingeDist]
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg ‖q‖, hnn]
    exact hle.trans (le_of_eq hphi_eq)

/-! ### The inverse construction and bijectivity -/

/-- `oppositeDist β d ≤ d` for `0 < β < 1`. -/
theorem oppositeDist_le_self {β d : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d) :
    oppositeDist β d ≤ d := by
  unfold oppositeDist
  split_ifs with h
  · have hsin : Real.sin (β * Real.pi) ≤ 1 := Real.sin_le_one _
    have hsin0 : 0 ≤ Real.sin (β * Real.pi) := by
      have hβπ0 : 0 ≤ β * Real.pi := mul_nonneg hβ0.le Real.pi_pos.le
      have hβπhalf : β * Real.pi ≤ Real.pi := by
        calc β * Real.pi ≤ (1 / 2) * Real.pi :=
              mul_le_mul_of_nonneg_right h Real.pi_pos.le
          _ ≤ Real.pi := by linarith [Real.pi_pos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hβπ0 hβπhalf
    nlinarith
  · exact le_rfl

theorem mul_le_oppositeDist {β d : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d) :
    β * d ≤ oppositeDist β d := by
  unfold oppositeDist
  split_ifs with h
  · have hβπ0 : 0 ≤ β * Real.pi := mul_nonneg hβ0.le Real.pi_pos.le
    have hβπhalf : β * Real.pi ≤ Real.pi / 2 := by
      calc
        β * Real.pi ≤ (1 / 2) * Real.pi := mul_le_mul_of_nonneg_right h Real.pi_pos.le
        _ = Real.pi / 2 := by ring
    have hJ := Real.mul_le_sin hβπ0 hβπhalf
    have htwo : 2 * β ≤ Real.sin (β * Real.pi) := by
      calc
        2 * β = 2 / Real.pi * (β * Real.pi) := by
          field_simp [Real.pi_ne_zero]
        _ ≤ Real.sin (β * Real.pi) := hJ
    have hβsin : β ≤ Real.sin (β * Real.pi) := by linarith
    calc
      β * d ≤ Real.sin (β * Real.pi) * d := mul_le_mul_of_nonneg_right hβsin hd.le
      _ = d * Real.sin (β * Real.pi) := by ring
  · calc
      β * d ≤ 1 * d := mul_le_mul_of_nonneg_right hβ1.le hd.le
      _ = d := one_mul d

/-- A point of the cone ball of radius `< oppositeDist` is nonzero. -/
theorem ne_zero_of_coneDist_lt {β d R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hR : R < oppositeDist β d) {p : ℂ} (hp : coneDist β (d : ℂ) p < R) : p ≠ 0 := by
  intro hzero
  rw [hzero] at hp
  have h0 : coneDist β (d : ℂ) 0 = d := by
    rw [coneDist_comm, coneDist_vertex_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  rw [h0] at hp
  have hRd : R < d := lt_of_lt_of_le hR (oppositeDist_le_self hβ0 hβ1 hd)
  linarith

/-- A point of the cone ball of radius `< oppositeDist` does not lie on the negative real axis,
i.e. it lies in the open cut sector `-π < arg p < π`. -/
theorem arg_ne_pi_of_coneDist_lt {β d R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hR : R < oppositeDist β d) {p : ℂ} (hp : coneDist β (d : ℂ) p < R) :
    Complex.arg p ≠ Real.pi := by
  intro hpi
  have hpne := ne_zero_of_coneDist_lt hβ0 hβ1 hd hR hp
  have hrpos : 0 < ‖p‖ := norm_pos_iff.mpr hpne
  have hpp : p = polarMap (‖p‖, Real.pi) := by
    calc p = (‖p‖ : ℂ) * Complex.exp ((Complex.arg p : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I p).symm
      _ = (‖p‖ : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I) := by rw [hpi]
      _ = polarMap (‖p‖, Real.pi) := by simp [polarMap]
  have hle := oppositeDist_le_coneDist (β := β) (d := d) (s := ‖p‖) hβ0 hβ1.le hd hrpos
  have hle' : oppositeDist β d ≤ coneDist β (d : ℂ) p := by
    rw [hpp]
    simpa [polarMap] using hle
  linarith

/-! ### Centre distances and ball membership -/

/-- Away from the vertex, development preserves the distance to a point on the positive real
axis. This is a centre-to-point identity, not a pairwise isometry statement on an arbitrary ball. -/
theorem coneDist_center_eq_norm_developingMap_sub {β d : ℝ}
    (_hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d) {p : ℂ} (hp : p ≠ 0) :
    coneDist β (d : ℂ) p = ‖developingMap β p - (d : ℂ)‖ := by
  have hrpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have harg_mem : Complex.arg p ∈ Set.Ioc (-π) π :=
    ⟨Complex.neg_pi_lt_arg p, Complex.arg_le_pi p⟩
  have hp_eq : p = polarMap (‖p‖, Complex.arg p) := by
    simp [polarMap, Complex.norm_mul_exp_arg_mul_I]
  have hdev : developingMap β p = polarMap (‖p‖, β * Complex.arg p) := by
    conv_lhs => rw [hp_eq]
    exact developingMap_polarMap hrpos harg_mem
  have hd_eq : developingMap β (d : ℂ) = (d : ℂ) := developingMap_real hd.le
  have hdist := coneDist_polarMap_eq_developing (β := β) (r := d) (s := ‖p‖)
    (θ := 0) (φ := Complex.arg p) hd hrpos
    (by rw [zero_sub, abs_neg]; exact Complex.abs_arg_le_pi p)
    (by
      rw [zero_sub, abs_neg]
      have hφ : |Complex.arg p| ≤ Real.pi := Complex.abs_arg_le_pi p
      have hφ0 : 0 ≤ |Complex.arg p| := abs_nonneg _
      nlinarith [Real.pi_pos])
  have hd0 : (d : ℂ) = polarMap (d, 0) := by simp [polarMap]
  have hsub : ‖developingMap β p - developingMap β (d : ℂ)‖ = coneDist β (d : ℂ) p := by
    rw [hd_eq, hdev]
    conv_rhs => rw [hp_eq]
    rw [hd0, norm_sub_rev]
    simpa [mul_zero] using hdist.symm
  rw [hd_eq] at hsub
  exact hsub.symm

/-- A cone ball with `R < β * d` lies in the right half-plane. -/
theorem re_pos_of_coneDist_lt_of_radius_lt_mul {β d R : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hR : R < β * d) {p : ℂ}
    (hp : coneDist β (d : ℂ) p < R) : 0 < p.re := by
  have hlower := mul_norm_sub_le_coneDist hβ0.le hβ1 (d : ℂ) p
  have hlt : β * ‖(d : ℂ) - p‖ < β * d := hlower.trans_lt (hp.trans hR)
  have hnorm : ‖(d : ℂ) - p‖ < d := lt_of_mul_lt_mul_left hlt hβ0.le
  have hre : |d - p.re| ≤ ‖(d : ℂ) - p‖ := by
    simpa using Complex.abs_re_le_norm ((d : ℂ) - p)
  have habs : |d - p.re| < d := hre.trans_lt hnorm
  have hupper := (abs_lt.mp habs).2
  linarith

/-- **Pairwise developing identity on a sufficiently small cone ball.** If `R < β * d`, then
`developingMap β` preserves every pairwise global cone distance in the ball, not merely distances
to the centre. -/
theorem coneDist_eq_norm_developingMap_sub_of_radius_lt_mul {β d R : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hR : R < β * d) {p q : ℂ}
    (hp : coneDist β (d : ℂ) p < R) (hq : coneDist β (d : ℂ) q < R) :
    coneDist β p q = ‖developingMap β p - developingMap β q‖ := by
  have hpre : 0 < p.re := re_pos_of_coneDist_lt_of_radius_lt_mul hβ0 hβ1.le hR hp
  have hqre : 0 < q.re := re_pos_of_coneDist_lt_of_radius_lt_mul hβ0 hβ1.le hR hq
  have hp0 : p ≠ 0 := by
    intro h
    subst p
    simp at hpre
  have hq0 : q ≠ 0 := by
    intro h
    subst q
    simp at hqre
  have hparg : |Complex.arg p| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpre)
  have hqarg : |Complex.arg q| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hqre)
  have hdiff : |Complex.arg p - Complex.arg q| < Real.pi := by
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp hparg).1, (abs_lt.mp hparg).2,
      (abs_lt.mp hqarg).1, (abs_lt.mp hqarg).2]
  have hβdiff : β * |Complex.arg p - Complex.arg q| ≤ Real.pi := by
    calc
      β * |Complex.arg p - Complex.arg q| ≤ 1 * |Complex.arg p - Complex.arg q| :=
        mul_le_mul_of_nonneg_right hβ1.le (abs_nonneg _)
      _ = |Complex.arg p - Complex.arg q| := one_mul _
      _ ≤ Real.pi := hdiff.le
  have hp_eq : p = polarMap (‖p‖, Complex.arg p) := by
    simp [polarMap, Complex.norm_mul_exp_arg_mul_I]
  have hq_eq : q = polarMap (‖q‖, Complex.arg q) := by
    simp [polarMap, Complex.norm_mul_exp_arg_mul_I]
  change coneDist β p q =
    ‖polarMap (‖p‖, β * Complex.arg p) - polarMap (‖q‖, β * Complex.arg q)‖
  conv_lhs => rw [hp_eq, hq_eq]
  exact coneDist_polarMap_eq_developing (norm_pos_iff.mpr hp0) (norm_pos_iff.mpr hq0)
    hdiff.le hβdiff

/-- The developing map sends a cone ball of radius `R < oppositeDist β d` into the Euclidean
ball with the same centre and radius. -/
theorem developingMap_mem_ball {β d R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    {p : ℂ} (hR : R < oppositeDist β d) (hp : coneDist β (d : ℂ) p < R) :
    ‖developingMap β p - (d : ℂ)‖ < R := by
  rw [← coneDist_center_eq_norm_developingMap_sub hβ0 hβ1 hd
    (ne_zero_of_coneDist_lt hβ0 hβ1 hd hR hp)]
  exact hp

/-- The developing map is injective on any cone ball with `R < oppositeDist β d`. -/
theorem developingMap_injOn_coneBall {β d R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hR : R < oppositeDist β d) :
    Set.InjOn (developingMap β) {p : ℂ | coneDist β (d : ℂ) p < R} := by
  intro p hp q hq hpq
  apply ConicalKahler.Sobolev.injective_develop hβ0 hβ1.le
    (Complex.mem_slitPlane_iff_arg.mpr
      ⟨arg_ne_pi_of_coneDist_lt hβ0 hβ1 hd hR hp,
        ne_zero_of_coneDist_lt hβ0 hβ1 hd hR hp⟩)
    (Complex.mem_slitPlane_iff_arg.mpr
      ⟨arg_ne_pi_of_coneDist_lt hβ0 hβ1 hd hR hq,
        ne_zero_of_coneDist_lt hβ0 hβ1 hd hR hq⟩)
  exact hpq

/-- **Developing ball, set-theoretic form.** If `0 < β < 1`, `0 < d`, and
`R < oppositeDist β d`, then `developingMap β` maps the open cone ball about `(d,0)` of radius `R`
bijectively onto the open Euclidean ball about `(d,0)` of radius `R`. This statement alone does
not assert pairwise preservation of the global cone distance; see the counterexample below. -/
theorem developingMap_bijOn_coneBall {β d R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hR : R < oppositeDist β d) :
    Set.BijOn (developingMap β) {p : ℂ | coneDist β (d : ℂ) p < R}
      (Metric.ball (d : ℂ) R) := by
  have hsurj : Set.SurjOn (developingMap β) {p : ℂ | coneDist β (d : ℂ) p < R}
      (Metric.ball (d : ℂ) R) := by
    intro q hq
    have hqdist : ‖q - (d : ℂ)‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hq
    have hqne : q ≠ 0 := by
      intro hzero
      rw [hzero] at hqdist
      have h0 : ‖(0 : ℂ) - (d : ℂ)‖ = d := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      rw [h0] at hqdist
      have hRd : R < d := lt_of_lt_of_le hR (oppositeDist_le_self hβ0 hβ1 hd)
      linarith
    have harg_lt : |Complex.arg q| < β * Real.pi := by
      by_contra hnot
      have hge : β * Real.pi ≤ |Complex.arg q| := le_of_not_gt hnot
      have hlow := oppositeDist_le_norm_sub_real hβ0 hβ1 hd hge
      linarith
    set θ : ℝ := Complex.arg q / β
    have hθ_abs : |θ| < Real.pi := by
      have habs : |θ| = |Complex.arg q| / β := by
        simp only [θ, abs_div, abs_of_pos hβ0]
      rw [habs]
      rw [div_lt_iff₀ hβ0]
      linarith
    have hθ_mem : θ ∈ Set.Ioc (-π) π :=
      ⟨(abs_lt.mp hθ_abs).1, (abs_lt.mp hθ_abs).2.le⟩
    have hrq : 0 < ‖q‖ := norm_pos_iff.mpr hqne
    refine ⟨polarMap (‖q‖, θ), ?_, ?_⟩
    · -- `p` lies in the cone ball
      show coneDist β (d : ℂ) (polarMap (‖q‖, θ)) < R
      have hβθ : β * θ = Complex.arg q := by
        simp only [θ]
        field_simp [hβ0.ne']
      have hpq : polarMap (‖q‖, Complex.arg q) = q := by
        simp [polarMap, Complex.norm_mul_exp_arg_mul_I]
      have hdist := coneDist_polarMap_eq_developing (β := β) (r := d) (s := ‖q‖)
        (θ := 0) (φ := θ) hd hrq
        (by rw [zero_sub, abs_neg]; linarith [hθ_abs])
        (by
          rw [zero_sub, abs_neg]
          calc β * |θ| = |β * θ| := by rw [abs_mul, abs_of_pos hβ0]
            _ = |Complex.arg q| := by rw [hβθ]
            _ ≤ Real.pi := Complex.abs_arg_le_pi q)
      have hd0 : (d : ℂ) = polarMap (d, 0) := by simp [polarMap]
      have h0 : polarMap (d, β * 0) = (d : ℂ) := by simp [polarMap]
      have hdist' : coneDist β (d : ℂ) (polarMap (‖q‖, θ)) = ‖q - (d : ℂ)‖ := by
        rw [hd0, hdist, h0, hβθ, hpq, norm_sub_rev, ← hd0]
      rw [hdist']
      exact hqdist
    · -- `developingMap` sends it to `q`
      have hdev_p : developingMap β (polarMap (‖q‖, θ)) = polarMap (‖q‖, β * θ) :=
        developingMap_polarMap hrq hθ_mem
      have hβθ : β * θ = Complex.arg q := by
        simp only [θ]
        field_simp [hβ0.ne']
      rw [hdev_p, hβθ]
      simp [polarMap, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨?_, developingMap_injOn_coneBall hβ0 hβ1 hd hR, hsurj⟩
  · intro p hp
    simpa [Metric.mem_ball, dist_eq_norm] using developingMap_mem_ball hβ0 hβ1 hd hR hp


/-- The cone ball as a set in the metric type `ConeTwo β`. -/
def coneBallConeTwo (β : ConeAngle) (d R : ℝ) : Set (ConeTwo β) :=
  {p | coneDist β.beta (d : ℂ) p.coord < R}

theorem mem_coneBallConeTwo_iff {β : ConeAngle} {d R : ℝ} (p : ConeTwo β) :
    p ∈ coneBallConeTwo β d R ↔ dist p (ConeTwo.mk (d : ℂ)) < R := by
  simp [coneBallConeTwo, ConeTwo.dist_eq, coneDist_comm]

/-- Under the stronger bound `R < β * d`, development is an isometric equivalence from the
cone-ball subtype with its global `ConeTwo` metric onto the Euclidean ball subtype. -/
noncomputable def developingMapConeBallIsometryEquiv (β : ConeAngle) {d R : ℝ}
    (hβ1 : β.beta < 1) (hd : 0 < d) (hR : R < β.beta * d) :
    (coneBallConeTwo β d R) ≃ᵢ (Metric.ball (d : ℂ) R) := by
  have hβ0 : 0 < β.beta := β.pos
  have hRopp : R < oppositeDist β.beta d :=
    hR.trans_le (mul_le_oppositeDist hβ0 hβ1 hd)
  have hbijℂ := developingMap_bijOn_coneBall hβ0 hβ1 hd hRopp
  have hbij : Set.BijOn (fun p : ConeTwo β => developingMap β.beta p.coord)
      (coneBallConeTwo β d R) (Metric.ball (d : ℂ) R) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      apply hbijℂ.1
      exact hp
    · intro p hp q hq hpq
      apply ConeTwo.coord_injective
      apply hbijℂ.2.1 hp hq
      exact hpq
    · intro q hq
      obtain ⟨p, hp, hpq⟩ := hbijℂ.2.2 hq
      refine ⟨ConeTwo.mk p, hp, ?_⟩
      exact hpq
  let e := hbij.equiv (fun p : ConeTwo β => developingMap β.beta p.coord)
  refine { toEquiv := e, isometry_toFun := ?_ }
  apply Isometry.of_dist_eq
  intro p q
  simp only [e, Set.BijOn.equiv, Set.MapsTo.restrict, Subtype.dist_eq,
    ConeTwo.dist_eq, dist_eq_norm]
  exact (coneDist_eq_norm_developingMap_sub_of_radius_lt_mul hβ0 hβ1 hR p.2 q.2).symm

/-- Exact hinge evaluations used in the cut-crossing counterexample. -/
theorem hingeDist_special_angles :
    hingeDist 1 (1 / 2) (Real.pi / 3) = Real.sqrt 3 / 2 ∧
      hingeDist (1 / 2) (1 / 2) (Real.pi / 3) = 1 / 2 ∧
        hingeDist (1 / 2) (1 / 2) (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
    rw [show (3 / 4 : ℝ) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hingeDist, Real.cos_pi_div_three]
    convert hsqrt using 1
    norm_num
  · rw [hingeDist, Real.cos_pi_div_three]
    norm_num
  · rw [hingeDist, show 2 * Real.pi / 3 = Real.pi / 3 + Real.pi / 3 by ring,
      Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    convert hsqrt using 1
    congr 1
    nlinarith [h3]

/-- Avoiding the opposite ray is not enough for pairwise preservation of the **global** cone
distance. These two points lie on opposite sides of the cut; their shortest cone path crosses the
cut outside the ball. Development is still a bijection and preserves both centre distances. -/
theorem developingMap_not_pairwise_isometry_on_oppositeDist_ball :
    ∃ (β d R : ℝ) (p q : ℂ),
      0 < β ∧ β < 1 ∧ 0 < d ∧ R < oppositeDist β d ∧
        coneDist β (d : ℂ) p < R ∧ coneDist β (d : ℂ) q < R ∧
        coneDist β p q ≠ ‖developingMap β p - developingMap β q‖ := by
  let β : ℝ := 1 / 2
  let d : ℝ := 1
  let R : ℝ := 9 / 10
  let r : ℝ := 1 / 2
  let p : ℂ := polarMap (r, 2 * Real.pi / 3)
  let q : ℂ := polarMap (r, -(2 * Real.pi / 3))
  have hβ0 : 0 < β := by norm_num [β]
  have hβ1 : β < 1 := by norm_num [β]
  have hd : 0 < d := by norm_num [d]
  have hr : 0 < r := by norm_num [r]
  have hβpi : β * Real.pi = Real.pi / 2 := by dsimp [β]; ring
  have hopp : oppositeDist β d = 1 := by
    unfold oppositeDist
    split_ifs with h
    · rw [hβpi, Real.sin_pi_div_two]
      norm_num [d]
    · norm_num [β] at h
  have hR : R < oppositeDist β d := by rw [hopp]; norm_num [R]
  have hp0 : p ≠ 0 := by
    dsimp [p]
    exact polarMap_ne_zero hr
  have hq0 : q ≠ 0 := by
    dsimp [q]
    exact polarMap_ne_zero hr
  have hθp : 2 * Real.pi / 3 ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  have hθq : -(2 * Real.pi / 3) ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  have hdevp : developingMap β p = polarMap (r, Real.pi / 3) := by
    have hangle : β * (2 * Real.pi / 3) = Real.pi / 3 := by dsimp [β]; ring
    dsimp [p]
    rw [developingMap_polarMap hr hθp, hangle]
  have hdevq : developingMap β q = polarMap (r, -(Real.pi / 3)) := by
    have hangle : β * (-(2 * Real.pi / 3)) = -(Real.pi / 3) := by dsimp [β]; ring
    dsimp [q]
    rw [developingMap_polarMap hr hθq, hangle]
  have hq_lift : q = polarMap (r, 4 * Real.pi / 3) := by
    dsimp [q]
    rw [show 4 * Real.pi / 3 = -(2 * Real.pi / 3) + 2 * Real.pi by ring,
      polarMap_add_two_pi]
  have hcentre_p : ‖polarMap (r, Real.pi / 3) - (d : ℂ)‖ = Real.sqrt 3 / 2 := by
    have hd0 : (d : ℂ) = polarMap (1, 0) := by simp [d, polarMap]
    rw [hd0, norm_sub_rev, ← hingeDist_eq_norm_sub, zero_sub, hingeDist_neg]
    dsimp [r]
    exact hingeDist_special_angles.1
  have hcentre_q : ‖polarMap (r, -(Real.pi / 3)) - (d : ℂ)‖ = Real.sqrt 3 / 2 := by
    have hd0 : (d : ℂ) = polarMap (1, 0) := by simp [d, polarMap]
    rw [hd0, norm_sub_rev, ← hingeDist_eq_norm_sub,
      show 0 - -(Real.pi / 3) = Real.pi / 3 by ring]
    dsimp [r]
    exact hingeDist_special_angles.1
  have hcpval : coneDist β (d : ℂ) p = Real.sqrt 3 / 2 := by
    calc
      coneDist β (d : ℂ) p = ‖developingMap β p - (d : ℂ)‖ :=
        coneDist_center_eq_norm_developingMap_sub hβ0 hβ1 hd hp0
      _ = ‖polarMap (r, Real.pi / 3) - (d : ℂ)‖ := by rw [hdevp]
      _ = Real.sqrt 3 / 2 := hcentre_p
  have hcqval : coneDist β (d : ℂ) q = Real.sqrt 3 / 2 := by
    calc
      coneDist β (d : ℂ) q = ‖developingMap β q - (d : ℂ)‖ :=
        coneDist_center_eq_norm_developingMap_sub hβ0 hβ1 hd hq0
      _ = ‖polarMap (r, -(Real.pi / 3)) - (d : ℂ)‖ := by rw [hdevq]
      _ = Real.sqrt 3 / 2 := hcentre_q
  have hsqrtR : Real.sqrt 3 / 2 < R := by
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    dsimp [R]
    nlinarith [sq_nonneg (Real.sqrt 3 - 9 / 5)]
  have habs : |2 * Real.pi / 3 - 4 * Real.pi / 3| = 2 * Real.pi / 3 := by
    rw [show 2 * Real.pi / 3 - 4 * Real.pi / 3 = -(2 * Real.pi / 3) by ring,
      abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi / 3)]
  have hangle : |2 * Real.pi / 3 - 4 * Real.pi / 3| ≤ Real.pi := by
    rw [habs]
    nlinarith [Real.pi_pos]
  have hβangle : β * |2 * Real.pi / 3 - 4 * Real.pi / 3| ≤ Real.pi := by
    rw [habs]
    dsimp [β]
    nlinarith [Real.pi_pos]
  have hpair : coneDist β p q = hingeDist r r (Real.pi / 3) := by
    change coneDist β (polarMap (r, 2 * Real.pi / 3)) q = _
    rw [hq_lift]
    rw [coneDist_polarMap_eq_developing (β := β) (r := r) (s := r)
      (θ := 2 * Real.pi / 3) (φ := 4 * Real.pi / 3) hr hr hangle hβangle]
    have h1 : β * (2 * Real.pi / 3) = Real.pi / 3 := by dsimp [β]; ring
    have h2 : β * (4 * Real.pi / 3) = 2 * Real.pi / 3 := by dsimp [β]; ring
    rw [h1, h2, ← hingeDist_eq_norm_sub]
    rw [show Real.pi / 3 - 2 * Real.pi / 3 = -(Real.pi / 3) by ring, hingeDist_neg]
  have hpair_value : coneDist β p q = 1 / 2 := by
    rw [hpair]
    dsimp [r]
    exact hingeDist_special_angles.2.1
  have hdevdist : ‖developingMap β p - developingMap β q‖ = Real.sqrt 3 / 2 := by
    rw [hdevp, hdevq, ← hingeDist_eq_norm_sub]
    rw [show Real.pi / 3 - -(Real.pi / 3) = 2 * Real.pi / 3 by ring]
    dsimp [r]
    exact hingeDist_special_angles.2.2
  refine ⟨β, d, R, p, q, hβ0, hβ1, hd, hR, ?_, ?_, ?_⟩
  · rw [hcpval]
    exact hsqrtR
  · rw [hcqval]
    exact hsqrtR
  · rw [hpair_value, hdevdist]
    intro h
    have hs : Real.sqrt 3 = 1 := by linarith
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [hs] at h3
    norm_num at h3

end ConicalKahler.ConeBallGeometry
