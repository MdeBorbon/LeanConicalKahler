module

public import ConicalKahler.Real.LengthDistance

set_option autoImplicit false

/-!
# Radial segments are minimizing for the cone length distance

This module adds the same-ray case missing from `Real/LengthDistance.lean`.  The
endpoints may include the vertex.  All lengths use the metric and admissibility
notions from that module; no new metric or length functional is introduced.
-/

@[expose] public section

open scoped Real
open Set Filter MeasureTheory
open InnerProductGeometry
open ConicalKahler

namespace ConicalKahler.LengthDistance.RadialMinimizing

/-- The affine radial coordinate of the segment from radius `a` to radius `b`. -/
noncomputable def radialCoeff (a b t : ℝ) : ℝ := (1 - t) * a + t * b

/-- The constant-angle segment from `(a : ℂ) * p` to `(b : ℂ) * p`. -/
noncomputable def radialSegment (p : ℂ) (a b : ℝ) : ℝ → ℂ :=
  fun t => ((radialCoeff a b t : ℝ) : ℂ) * p

theorem radialCoeff_pos {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (ht : t ∈ Ioo 0 1) : 0 < radialCoeff a b t := by
  rcases ha.eq_or_lt with rfl | ha'
  · have hb' : 0 < b := by linarith
    simpa [radialCoeff] using mul_pos ht.1 hb'
  rcases hb.eq_or_lt with rfl | hb'
  · simpa [radialCoeff] using mul_pos (sub_pos.mpr ht.2) ha'
  · unfold radialCoeff
    exact add_pos (mul_pos (sub_pos.mpr ht.2) ha') (mul_pos ht.1 hb')

theorem hasDerivAt_radialCoeff (a b t : ℝ) :
    HasDerivAt (radialCoeff a b) (b - a) t := by
  have h := (((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const a).add
    ((hasDerivAt_id t).mul_const b)
  unfold radialCoeff
  convert h using 1
  · funext s
    simp only [Pi.add_apply, id_eq]
  · ring

theorem radialSegment_eq_polar (p : ℂ) (a b : ℝ) :
    radialSegment p a b = fun s => polarMap (radialCoeff a b s * ‖p‖, Complex.arg p) := by
  funext s
  calc
    radialSegment p a b s = ((radialCoeff a b s : ℝ) : ℂ) *
        polarMap (‖p‖, Complex.arg p) := by simp only [radialSegment, polarMap_norm_arg]
    _ = polarMap (radialCoeff a b s * ‖p‖, Complex.arg p) := by
      simp [polarMap, Complex.ofReal_mul, mul_assoc]

theorem speed_radialSegment (β : ℝ) {p : ℂ} {a b t : ℝ}
    (ht : radialCoeff a b t ≠ 0) :
    speed β (radialSegment p a b) t = |b - a| * ‖p‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [radialSegment, speed, paperConeMetric]
  rw [radialSegment_eq_polar]
  have hr : HasDerivAt (fun s => radialCoeff a b s * ‖p‖) ((b - a) * ‖p‖) t :=
    (hasDerivAt_radialCoeff a b t).mul_const ‖p‖
  have hθ : HasDerivAt (fun _ : ℝ => Complex.arg p) 0 t := hasDerivAt_const t _
  have hpos : radialCoeff a b t * ‖p‖ ≠ 0 :=
    mul_ne_zero ht (norm_ne_zero_iff.mpr hp)
  rw [speed_polarCurve hr hθ hpos]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  rw [show ((b - a) * ‖p‖) ^ 2 = (|b - a| * ‖p‖) ^ 2 by
    simp only [mul_pow, sq_abs]]
  exact Real.sqrt_sq (mul_nonneg (abs_nonneg _) (norm_nonneg _))

theorem radialSegment_zero (p : ℂ) (a b : ℝ) :
    radialSegment p a b 0 = (a : ℂ) * p := by
  simp [radialSegment, radialCoeff]

theorem radialSegment_one (p : ℂ) (a b : ℝ) :
    radialSegment p a b 1 = (b : ℂ) * p := by
  simp [radialSegment, radialCoeff]

theorem continuous_radialCoeff (a b : ℝ) : Continuous (radialCoeff a b) := by
  unfold radialCoeff
  fun_prop

theorem contDiff_radialCoeff (a b : ℝ) : ContDiff ℝ 1 (radialCoeff a b) := by
  unfold radialCoeff
  fun_prop

theorem continuous_radialSegment (p : ℂ) (a b : ℝ) : Continuous (radialSegment p a b) := by
  rw [radialSegment_eq_polar]
  exact continuous_polarMap.comp
    (((continuous_radialCoeff a b).mul continuous_const).prodMk continuous_const)

theorem contDiff_radialSegment (p : ℂ) (a b : ℝ) :
    ContDiff ℝ 1 (radialSegment p a b) := by
  rw [radialSegment_eq_polar]
  exact contDiff_polarMap.comp
    (((contDiff_radialCoeff a b).mul contDiff_const).prodMk contDiff_const)

/-- The length of a same-ray segment is exactly the formal cone distance.  The
nonnegativity hypotheses ensure that the two endpoints lie on the same ray. -/
theorem curveLength_radialSegment (β : ℝ) {p : ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    curveLength β (radialSegment p a b) 0 1 =
      coneDist β ((a : ℂ) * p) ((b : ℂ) * p) := by
  rw [coneDist_radial β p ha hb, abs_sub_comm]
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst a
    subst b
    simp [radialSegment, radialCoeff, curveLength, speed, paperConeMetric]
  · have habpos : 0 < a + b :=
      lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    unfold curveLength
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (fun t ht =>
      speed_radialSegment β (ne_of_gt (radialCoeff_pos ha hb habpos ht)))]
    simp

/-- For `p ≠ 0` and `0 < a + b`, the radial segment is admissible in the sense
of `LengthDistance`.  These hypotheses exclude a constant curve at the vertex. -/
theorem admissible_radialSegment (β : ℝ) {p : ℂ} {a b : ℝ} (hp : p ≠ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    Admissible β ((a : ℂ) * p) ((b : ℂ) * p) (radialSegment p a b) := by
  refine ⟨(continuous_radialSegment p a b).continuousOn,
    (contDiff_radialSegment p a b).contDiffOn, ?_,
    radialSegment_zero p a b, radialSegment_one p a b, ?_⟩
  · intro t ht
    exact mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (radialCoeff_pos ha hb hab ht))) hp
  · have hconst : IntervalIntegrable (fun _ : ℝ => |b - a| * ‖p‖) volume 0 1 :=
      intervalIntegrable_const
    refine hconst.congr_uIoo ?_
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      simpa [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    exact (speed_radialSegment β (ne_of_gt (radialCoeff_pos ha hb hab ht'))).symm

/-- **Radial segments are minimizing.**  Every admissible competitor has length
at least that of the same-ray radial segment. -/
theorem curveLength_radialSegment_le (β : ℝ) (hβ : 0 < β) {p : ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {γ : ℝ → ℂ}
    (hγ : Admissible β ((a : ℂ) * p) ((b : ℂ) * p) γ) :
    curveLength β (radialSegment p a b) 0 1 ≤ curveLength β γ 0 1 := by
  rw [curveLength_radialSegment β ha hb]
  exact admissible_lower_bound hβ hγ

/-- The radial length equals the infimum in the length-distance theorem.
For `a = b = 0` this is an infimum statement, not a claim that the constant
vertex curve satisfies the interior-avoidance condition in `Admissible`. -/
theorem curveLength_radialSegment_eq_sInf (β : ℝ) (hβ : 0 < β) {p : ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    curveLength β (radialSegment p a b) 0 1 =
      sInf (AdmissibleLengths β ((a : ℂ) * p) ((b : ℂ) * p)) := by
  rw [curveLength_radialSegment β ha hb, coneDist_eq_sInf_curveLength hβ]

/-- The literal radial curve `t ↦ (t : ℂ) * p`, integrated over `[a,b]`, has
length equal to the cone distance whenever `0 ≤ a ≤ b`. -/
theorem curveLength_radialRay (β : ℝ) {p : ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    curveLength β (fun t : ℝ => (t : ℂ) * p) a b =
      coneDist β ((a : ℂ) * p) ((b : ℂ) * p) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp [curveLength, coneDist_self]
  have hb : 0 ≤ b := ha.trans hab'.le
  rw [coneDist_radial β p ha hb, abs_sub_comm]
  have hfun : (fun t : ℝ => (t : ℂ) * p) = radialSegment p 0 1 := by
    funext t
    simp [radialSegment, radialCoeff]
  rw [hfun]
  unfold curveLength
  rw [intervalIntegral.integral_congr_Ioo_of_le hab'.le (fun t ht => by
    have ht0 : 0 < t := ha.trans_lt ht.1
    have hs := speed_radialSegment (p := p) (a := 0) (b := 1) (t := t) (β := β)
      (by simpa [radialCoeff] using ne_of_gt ht0)
    simpa using hs)]
  simp [abs_of_nonneg (sub_nonneg.mpr hab'.le)]

end ConicalKahler.LengthDistance.RadialMinimizing
