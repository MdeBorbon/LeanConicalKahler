module

public import ConicalKahler.Schauder.Statement

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev

open ConicalKahler
open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- `r e^{iθ} ↦ r e^{itθ}`, `θ ∈ (-π, π]`. -/
def develop (t : ℝ) (w : ℂ) : ℂ := (‖w‖ : ℂ) * Complex.exp ((t * Complex.arg w : ℝ) * Complex.I)

/-- The cone factor `b` is developed onto a plane, which joins the Euclidean factor. -/
def flatten (β : κ → ConeAngle) (b : κ) (y : RealConeModel κ ι) :
    RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) :=
  ofCones (fun a => y.cone a.1) (Sum.elim y.eucl
    ![(develop (β b).beta (y.cone b)).re, (develop (β b).beta (y.cone b)).im])

theorem flatten_transport [NeZero d] (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d) (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {F : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω}
    (hv : (coneCoeff β e).IsWeakSolution F v) (Φ : 𝔼 → 𝔼)
    (hΦ : ∀ x, Φ x = coordIso e' (flatten β b ((coordIso e).symm x))) :
    IsOpen (Φ '' Ω) ∧ InjOn Φ Ω ∧
      ∃ (F' : Lp ℝ 2 (volume.restrict (Φ '' Ω))) (v' : L2Pair volume (Φ '' Ω)),
        (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution F' v' ∧
        (∀ᵐ x ∂volume.restrict Ω, F' (Φ x) = F x) ∧
        (∀ᵐ x ∂volume.restrict Ω, v'.fst (Φ x) = v.fst x) ∧
        ‖F'‖ ^ 2 = (β b).beta * ‖F‖ ^ 2 ∧ ‖v'.fst‖ ^ 2 = (β b).beta * ‖v.fst‖ ^ 2 := by sorry

lemma develop_re (t : ℝ) (w : ℂ) :
    (develop t w).re = ‖w‖ * Real.cos (t * Complex.arg w) := by
  rw [develop, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

lemma develop_im (t : ℝ) (w : ℂ) :
    (develop t w).im = ‖w‖ * Real.sin (t * Complex.arg w) := by
  rw [develop, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

lemma develop_one (w : ℂ) : develop 1 w = w := by
  simpa [develop] using Complex.norm_mul_exp_arg_mul_I w


lemma develop_norm (t : ℝ) (w : ℂ) : ‖develop t w‖ = ‖w‖ := by
  rw [develop, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w)]

lemma develop_arg_eq {t : ℝ} (ht0 : 0 < t) {w : ℂ} (hw : w ≠ 0)
    (harg : |t * Complex.arg w| < Real.pi) :
    Complex.arg (develop t w) = t * Complex.arg w := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hmem : t * Complex.arg w ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Set.mem_Ioc]
    exact ⟨(abs_lt.mp harg).1, (abs_lt.mp harg).2.le⟩
  rw [develop]
  have h := (toIocMod_eq_self (hp := Real.two_pi_pos) (a := -Real.pi)
    (b := t * Complex.arg w)).mpr ?_
  · rw [Complex.arg_real_mul _ hpos, Complex.arg_exp_mul_I]
    exact h
  · convert hmem using 2
    ring

lemma develop_ofReal_pos (c r : ℝ) (hr : 0 < r) :
    develop c (r : ℂ) = (r : ℂ) := by
  rw [develop, Complex.arg_ofReal_of_nonneg hr.le]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

lemma develop_mul_arg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {w : ℂ} (hw : w ≠ 0)
    (harg : |Complex.arg w| < Real.pi / 2) :
    develop ((β)⁻¹) (develop β w) = w := by
  have h1 : ‖develop β w‖ = ‖w‖ := develop_norm β w
  have hargβ : |β * Complex.arg w| < Real.pi := by
    have h1 := (abs_lt.mp harg).1
    have h2 := (abs_lt.mp harg).2
    rw [abs_mul, abs_of_pos hβ0]
    nlinarith [Real.pi_pos]
  have hargd : Complex.arg (develop β w) = β * Complex.arg w :=
    develop_arg_eq hβ0 hw hargβ
  have hβne : β ≠ 0 := hβ0.ne'
  have hinv : |β⁻¹ * Complex.arg (develop β w)| < Real.pi := by
    rw [hargd, ← mul_assoc, inv_mul_cancel₀ hβne, one_mul]
    linarith [(abs_lt.mp harg).2, Real.pi_pos]
  have hdne : develop β w ≠ 0 := by
    intro h
    have hn := develop_norm β w
    rw [h, norm_zero] at hn
    exact hw (norm_eq_zero.mp hn.symm)
  -- direct computation
  have hnorm : ‖develop β w‖ = ‖w‖ := develop_norm β w
  have harg2 : Complex.arg (develop (β⁻¹) (develop β w)) = β⁻¹ * Complex.arg (develop β w) :=
    develop_arg_eq (inv_pos.mpr hβ0) hdne hinv
  have hnorm2 : ‖develop (β⁻¹) (develop β w)‖ = ‖develop β w‖ := develop_norm _ _
  apply Complex.ext_norm_arg
  · rw [hnorm2, hnorm]
  · rw [harg2, hargd, ← mul_assoc, inv_mul_cancel₀ hβne, one_mul]

lemma normSq_develop_diff (t : ℝ) (w v : ℂ) :
    ‖develop t w - develop t v‖ ^ 2 =
      ‖w‖ ^ 2 + ‖v‖ ^ 2 - 2 * ‖w‖ * ‖v‖ *
        Real.cos (t * Complex.arg w - t * Complex.arg v) := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    develop_re, develop_re, develop_im, develop_im]
  rw [Real.cos_sub]
  have hc1 := Real.cos_sq_add_sin_sq (t * Complex.arg w)
  have hc2 := Real.cos_sq_add_sin_sq (t * Complex.arg v)
  ring_nf
  nlinarith [hc1, hc2]

lemma normSq_diff_eq (w v : ℂ) :
    ‖w - v‖ ^ 2 =
      ‖w‖ ^ 2 + ‖v‖ ^ 2 - 2 * ‖w‖ * ‖v‖ *
        Real.cos (Complex.arg w - Complex.arg v) := by
  have h := normSq_develop_diff 1 w v
  rw [develop_one w, develop_one v] at h
  simpa [one_mul] using h

lemma mul_sin_le_sin {β x : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hx0 : 0 ≤ x)
    (hxpi : x ≤ Real.pi) :
    β * Real.sin x ≤ Real.sin (β * x) := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show x ∈ Set.Icc (0 : ℝ) Real.pi from ⟨hx0, hxpi⟩)
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show 0 ≤ β from hβ0) (show 0 ≤ 1 - β by linarith) (by ring : β + (1 - β) = 1)
  simpa [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] using h

lemma one_sub_cos_eq (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_add (x / 2) (x / 2)
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  rw [show x / 2 + x / 2 = x by ring] at h
  nlinarith

lemma one_sub_cos_mul_le {β δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hδ : |δ| ≤ Real.pi) :
    β ^ 2 * (1 - Real.cos δ) ≤ 1 - Real.cos (β * δ) := by
  rw [one_sub_cos_eq, one_sub_cos_eq]
  have hδ2 : 0 ≤ |δ| / 2 := by positivity
  have hδ2le : |δ| / 2 ≤ Real.pi := by linarith [abs_nonneg δ]
  have hsin := mul_sin_le_sin hβ0 hβ1 hδ2 hδ2le
  have hβδabs : |β * δ| = β * |δ| := by
    rw [abs_mul, abs_of_nonneg hβ0]
  have h1 : Real.sin (δ / 2) ^ 2 = Real.sin (|δ| / 2) ^ 2 := by
    have h := Real.abs_sin_eq_sin_abs_of_abs_le_pi (x := δ / 2) (by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [abs_nonneg δ])
    have := congrArg (fun r => r ^ 2) h
    simpa [sq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg hδ2] using this
  have h2 : Real.sin (β * δ / 2) ^ 2 = Real.sin (β * |δ| / 2) ^ 2 := by
    have habs_arg : |β * δ / 2| = β * |δ| / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hβ0, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hβδ2 : |β * δ / 2| ≤ Real.pi := by
      rw [habs_arg]
      have hbδ : β * |δ| ≤ Real.pi := by nlinarith [abs_nonneg δ, hβ1, hδ]
      linarith
    have h := Real.abs_sin_eq_sin_abs_of_abs_le_pi (x := β * δ / 2) hβδ2
    rw [habs_arg] at h
    have := congrArg (fun r => r ^ 2) h
    simpa [sq_abs] using this
  have hsin2 : (β * Real.sin (|δ| / 2)) ^ 2 ≤ Real.sin (β * (|δ| / 2)) ^ 2 := by
    have hs0 : 0 ≤ β * Real.sin (|δ| / 2) := by
      apply mul_nonneg hβ0
      exact Real.sin_nonneg_of_nonneg_of_le_pi hδ2 (by linarith [abs_nonneg δ])
    have hsin0 : 0 ≤ Real.sin (β * (|δ| / 2)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · apply mul_nonneg hβ0 hδ2
      · have : β * (|δ| / 2) ≤ 1 * Real.pi := by nlinarith [abs_nonneg δ]
        linarith
    exact pow_le_pow_left₀ hs0 hsin 2
  calc β ^ 2 * (2 * Real.sin (δ / 2) ^ 2)
      = 2 * (β * Real.sin (|δ| / 2)) ^ 2 := by rw [h1]; ring
    _ ≤ 2 * Real.sin (β * (|δ| / 2)) ^ 2 := by gcongr
    _ = 2 * Real.sin (β * δ / 2) ^ 2 := by
        have harg : β * (|δ| / 2) = β * |δ| / 2 := by ring
        rw [harg, h2]


variable {β : κ → ConeAngle} {b : κ}

lemma flatten_cone (y : RealConeModel κ ι) (a : {a : κ // a ≠ b}) :
    (flatten β b y).cone a = y.cone a.1 := by simp [flatten]

lemma flatten_eucl_inl (y : RealConeModel κ ι) (i : ι) :
    (flatten β b y).eucl (Sum.inl i) = y.eucl i := by simp [flatten]

lemma flatten_eucl_inr_zero (y : RealConeModel κ ι) :
    (flatten β b y).eucl (Sum.inr (0 : Fin 2)) = (develop (β b).beta (y.cone b)).re := by
  simp [flatten]

lemma flatten_eucl_inr_one (y : RealConeModel κ ι) :
    (flatten β b y).eucl (Sum.inr (1 : Fin 2)) = (develop (β b).beta (y.cone b)).im := by
  simp [flatten]

lemma norm_flatten_sub (y p : RealConeModel κ ι) :
    ‖flatten β b y - flatten β b p‖ ^ 2
      = (∑ a : {a : κ // a ≠ b}, ‖y.cone a.1 - p.cone a.1‖ ^ 2)
        + (∑ i : ι, (y.eucl i - p.eucl i) ^ 2)
        + ‖develop (β b).beta (y.cone b) - develop (β b).beta (p.cone b)‖ ^ 2 := by
  rw [RealConeModel.norm_sq_eq]
  simp only [cone_sub, eucl_sub, flatten_cone]
  rw [Fintype.sum_sum_type]
  simp only [Fin.sum_univ_two, flatten_eucl_inl, flatten_eucl_inr_zero, flatten_eucl_inr_one]
  have hcomplex : ‖develop (β b).beta (y.cone b) - develop (β b).beta (p.cone b)‖ ^ 2 =
      (develop (β b).beta (y.cone b)).re ^ 2 - 2 * (develop (β b).beta (y.cone b)).re *
          (develop (β b).beta (p.cone b)).re +
        (develop (β b).beta (p.cone b)).re ^ 2 +
      ((develop (β b).beta (y.cone b)).im ^ 2 - 2 * (develop (β b).beta (y.cone b)).im *
          (develop (β b).beta (p.cone b)).im +
        (develop (β b).beta (p.cone b)).im ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [hcomplex]
  ring

lemma develop_lipschitz_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {w v : ℂ}
    (hw : 0 < w.re) (hv : 0 < v.re) :
    ‖develop t w - develop t v‖ ≤ ‖w - v‖ := by
  have hwarg : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hvarg : |Complex.arg v| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv)
  have hδlt : |Complex.arg w - Complex.arg v| < Real.pi := by
    have h1 := (abs_lt.mp hwarg)
    have h2 := (abs_lt.mp hvarg)
    rw [abs_lt]
    constructor <;> linarith
  have hδle : |Complex.arg w - Complex.arg v| ≤ Real.pi := hδlt.le
  have htδ_le : t * |Complex.arg w - Complex.arg v| ≤ |Complex.arg w - Complex.arg v| := by
    calc t * |Complex.arg w - Complex.arg v|
        ≤ 1 * |Complex.arg w - Complex.arg v| := by gcongr
      _ = |Complex.arg w - Complex.arg v| := one_mul _
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (x := t * |Complex.arg w - Complex.arg v|) (y := |Complex.arg w - Complex.arg v|)
    (by positivity) (by linarith) htδ_le
  have hcos' : Real.cos (Complex.arg w - Complex.arg v) ≤
      Real.cos (t * Complex.arg w - t * Complex.arg v) := by
    rw [← Real.cos_abs (Complex.arg w - Complex.arg v)]
    have ht : t * Complex.arg w - t * Complex.arg v =
        t * (Complex.arg w - Complex.arg v) := by ring
    rw [ht, ← Real.cos_abs (t * (Complex.arg w - Complex.arg v)), abs_mul, abs_of_pos ht0]
    exact hcos
  have hsq : ‖develop t w - develop t v‖ ^ 2 ≤ ‖w - v‖ ^ 2 := by
    rw [normSq_develop_diff, normSq_diff_eq]
    nlinarith [norm_nonneg w, norm_nonneg v, mul_nonneg (norm_nonneg w) (norm_nonneg v), hcos']
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hroot

lemma develop_lipschitz_ge {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {w v : ℂ}
    (hw : 0 < w.re) (hv : 0 < v.re) :
    β * ‖w - v‖ ≤ ‖develop β w - develop β v‖ := by
  have hwarg : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hvarg : |Complex.arg v| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv)
  have hδle : |Complex.arg w - Complex.arg v| ≤ Real.pi := by
    have h1 := (abs_lt.mp hwarg)
    have h2 := (abs_lt.mp hvarg)
    rw [abs_le]
    constructor <;> linarith
  have hδ : |Complex.arg w - Complex.arg v| ≤ Real.pi := hδle
  have h1 : β ^ 2 * (1 - Real.cos (Complex.arg w - Complex.arg v)) ≤
      1 - Real.cos (β * (Complex.arg w - Complex.arg v)) :=
    one_sub_cos_mul_le hβ0.le hβ1 hδ
  have hβδ : β * Complex.arg w - β * Complex.arg v =
      β * (Complex.arg w - Complex.arg v) := by ring
  have hβ2le : β ^ 2 ≤ 1 := by nlinarith
  have hsq : (β * ‖w - v‖) ^ 2 ≤ ‖develop β w - develop β v‖ ^ 2 := by
    rw [mul_pow, normSq_develop_diff, normSq_diff_eq, hβδ]
    calc β ^ 2 * (‖w‖ ^ 2 + ‖v‖ ^ 2 - 2 * ‖w‖ * ‖v‖ *
            Real.cos (Complex.arg w - Complex.arg v))
        = β ^ 2 * ((‖w‖ - ‖v‖) ^ 2 + 2 * ‖w‖ * ‖v‖ *
            (1 - Real.cos (Complex.arg w - Complex.arg v))) := by ring
      _ = β ^ 2 * (‖w‖ - ‖v‖) ^ 2 + (2 * ‖w‖ * ‖v‖) *
            (β ^ 2 * (1 - Real.cos (Complex.arg w - Complex.arg v))) := by ring
      _ ≤ (‖w‖ - ‖v‖) ^ 2 + (2 * ‖w‖ * ‖v‖) *
            (1 - Real.cos (β * (Complex.arg w - Complex.arg v))) := by
          have hdiff : β ^ 2 * (‖w‖ - ‖v‖) ^ 2 ≤ (‖w‖ - ‖v‖) ^ 2 := by
            nlinarith [sq_nonneg (‖w‖ - ‖v‖), hβ2le]
          have hmul := mul_le_mul_of_nonneg_left h1
            (by positivity : (0 : ℝ) ≤ 2 * ‖w‖ * ‖v‖)
          exact add_le_add hdiff hmul
      _ = ‖w‖ ^ 2 + ‖v‖ ^ 2 - 2 * ‖w‖ * ‖v‖ *
            Real.cos (β * (Complex.arg w - Complex.arg v)) := by ring
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at hroot


lemma sum_split_ne (b : κ) (f : κ → ℝ) :
    (∑ a : κ, f a) = f b + ∑ a : {a : κ // a ≠ b}, f a.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ b)]
  congr 1
  exact Finset.sum_subtype (Finset.univ.erase b) (fun x => by simp) f

lemma flatten_lipschitz_le (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1) {y p : RealConeModel κ ι}
    (hy : 0 < (y.cone b).re) (hp : 0 < (p.cone b).re) :
    ‖flatten β b y - flatten β b p‖ ≤ ‖y - p‖ := by
  have hβpos : 0 < (β b).beta := (β b).pos
  have hdev := develop_lipschitz_le hβpos hb hy hp
  have hdevsq : ‖develop (β b).beta (y.cone b) - develop (β b).beta (p.cone b)‖ ^ 2 ≤
      ‖y.cone b - p.cone b‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdev 2
  have hsq : ‖flatten β b y - flatten β b p‖ ^ 2 ≤ ‖y - p‖ ^ 2 := by
    rw [norm_flatten_sub, RealConeModel.norm_sub_sq_eq]
    rw [sum_split_ne b (fun a => ‖y.cone a - p.cone a‖ ^ 2)]
    nlinarith [hdevsq]
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hroot

lemma flatten_lipschitz_ge (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1) {y p : RealConeModel κ ι}
    (hy : 0 < (y.cone b).re) (hp : 0 < (p.cone b).re) :
    (β b).beta * ‖y - p‖ ≤ ‖flatten β b y - flatten β b p‖ := by
  have hβpos : 0 < (β b).beta := (β b).pos
  have hdev := develop_lipschitz_ge hβpos hb hy hp
  have hdevsq : (β b).beta ^ 2 * ‖y.cone b - p.cone b‖ ^ 2 ≤
      ‖develop (β b).beta (y.cone b) - develop (β b).beta (p.cone b)‖ ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hβpos.le (norm_nonneg _)) hdev 2
    rwa [mul_pow] at h
  have hsplit : (∑ a : κ, ‖y.cone a - p.cone a‖ ^ 2) =
      ‖y.cone b - p.cone b‖ ^ 2 + ∑ a : {a : κ // a ≠ b}, ‖y.cone a.1 - p.cone a.1‖ ^ 2 :=
    sum_split_ne b (fun a => ‖y.cone a - p.cone a‖ ^ 2)
  have hβ2le : (β b).beta ^ 2 ≤ 1 := by nlinarith
  have hsum_sub_nonneg : 0 ≤ ∑ a : {a : κ // a ≠ b}, ‖y.cone a.1 - p.cone a.1‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_eucl_nonneg : 0 ≤ ∑ i : ι, (y.eucl i - p.eucl i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : ((β b).beta * ‖y - p‖) ^ 2 ≤ ‖flatten β b y - flatten β b p‖ ^ 2 := by
    rw [mul_pow, norm_flatten_sub, RealConeModel.norm_sub_sq_eq, hsplit]
    nlinarith [hdevsq, hβ2le, hsum_sub_nonneg, hsum_eucl_nonneg]
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (mul_nonneg hβpos.le (norm_nonneg _)),
    Real.sqrt_sq (norm_nonneg _)] at hroot

lemma cone_norm_sq_le (q : RealConeModel κ ι) (a : κ) : ‖q.cone a‖ ^ 2 ≤ ‖q‖ ^ 2 := by
  rw [RealConeModel.norm_sq_eq]
  have h1 : ‖q.cone a‖ ^ 2 ≤ ∑ b : κ, ‖q.cone b‖ ^ 2 :=
    Finset.single_le_sum (f := fun b : κ => ‖q.cone b‖ ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  have h2 : 0 ≤ ∑ i : ι, q.eucl i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

lemma flatten_eucl_pair_sq_le_norm_sq (q : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    q.eucl (Sum.inr (0 : Fin 2)) ^ 2 + q.eucl (Sum.inr (1 : Fin 2)) ^ 2 ≤ ‖q‖ ^ 2 := by
  rw [RealConeModel.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two]
  have h1 : 0 ≤ ∑ a : {a : κ // a ≠ b}, ‖q.cone a‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i : ι, q.eucl (Sum.inl i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

lemma arcsin_le_two_mul_abs_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.arcsin x ≤ 2 * x := by
  have hx1 : x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc]; constructor <;> linarith
  have hy : 2 * x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Icc]; constructor
    · linarith [Real.pi_pos]
    · nlinarith [Real.pi_gt_three]
  have hle_sin : x ≤ Real.sin (2 * x) := by
    rcases eq_or_lt_of_le hx0 with h | hpos
    · rw [← h]; simp
    · have h2lt : 2 * x < Real.pi / 2 := by nlinarith [Real.pi_gt_three]
      have hmul := Real.mul_lt_sin (by positivity : 0 < 2 * x) h2lt
      have hcoef : x ≤ 2 / Real.pi * (2 * x) := by
        have hpi : (1 : ℝ) ≤ 4 / Real.pi := by
          rw [le_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_lt_four]
        calc x = 1 * x := (one_mul _).symm
          _ ≤ (4 / Real.pi) * x := by gcongr
          _ = 2 / Real.pi * (2 * x) := by ring
      exact hcoef.trans hmul.le
  exact (Real.arcsin_le_iff_le_sin hx1 hy).mpr hle_sin

lemma abs_arcsin_le_two_mul {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.arcsin x| ≤ 2 * |x| := by
  have hupper : Real.arcsin x ≤ 2 * |x| := by
    have h1 := arcsin_le_two_mul_abs_of_nonneg (abs_nonneg x) hx
    -- arcsin |x| ≤ 2|x|; and arcsin x ≤ arcsin |x| since x ≤ |x|
    exact (Real.arcsin_le_arcsin (le_abs_self x)).trans h1
  have hlower : Real.arcsin (-x) ≤ 2 * |x| := by
    have h := arcsin_le_two_mul_abs_of_nonneg (x := |x|) (abs_nonneg x) hx
    exact (Real.arcsin_le_arcsin (neg_le_abs x)).trans h
  rw [Real.arcsin_neg] at hlower
  exact abs_le.mpr ⟨by linarith, hupper⟩

lemma develop_apply_develop_inv {β : ℝ} (hβ0 : 0 < β) {η : ℂ} (hη : η ≠ 0)
    (harg : |β⁻¹ * Complex.arg η| < Real.pi) :
    develop β (develop β⁻¹ η) = η := by
  have hinvpos : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hargw : Complex.arg (develop β⁻¹ η) = β⁻¹ * Complex.arg η :=
    develop_arg_eq hinvpos hη harg
  have hnormw : ‖develop β⁻¹ η‖ = ‖η‖ := develop_norm _ _
  rw [develop, hnormw]
  have hcancel : β * Complex.arg (develop β⁻¹ η) = Complex.arg η := by
    rw [hargw]
    field_simp
  rw [show (((β * Complex.arg (develop β⁻¹ η) : ℝ) : ℂ) * Complex.I) =
    ((Complex.arg η : ℝ) : ℂ) * Complex.I from by rw [hcancel]]
  simpa using Complex.norm_mul_exp_arg_mul_I η

theorem flatten_ball (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (t s : ℝ), 0 < t → p.cone b = (t : ℂ) → 0 < s →
      s ≤ t / 2 →
      (∀ y ∈ ball p s, y.cone b ∈ Complex.slitPlane ∧
        ‖flatten β b y - flatten β b p‖ ≤ ‖y - p‖) ∧
      ball (flatten β b p) (c * s) ⊆ flatten β b '' ball p s := by
  classical
  have hβpos : 0 < (β b).beta := (β b).pos
  refine ⟨(β b).beta / 8, by positivity, ?_⟩
  intro p t s ht hp hs hst
  have hp_re : 0 < (p.cone b).re := by simpa [hp] using ht
  constructor
  · intro y hy
    have hy_norm : ‖y - p‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hcone_le : ‖y.cone b - p.cone b‖ ≤ ‖y - p‖ := by
      have hsq := cone_norm_sq_le (y - p) b
      rw [cone_sub] at hsq
      have hroot := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hroot
    have hdist : ‖y.cone b - (t : ℂ)‖ < t / 2 := by
      rw [hp] at hcone_le
      exact lt_of_le_of_lt hcone_le (lt_of_lt_of_le hy_norm hst)
    have hre : 0 < (y.cone b).re := by
      have habs := Complex.abs_re_le_norm (y.cone b - (t : ℂ))
      have h1 : |(y.cone b).re - t| < t / 2 := by
        have hsub : (y.cone b - (t : ℂ)).re = (y.cone b).re - t := by simp
        rw [← hsub]
        exact lt_of_le_of_lt habs hdist
      linarith [(abs_lt.mp h1).1]
    exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl hre),
      flatten_lipschitz_le β b hb hre hp_re⟩
  · intro z hz
    have hz_norm : ‖z - flatten β b p‖ < (β b).beta / 8 * s := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    let η : ℂ := ⟨z.eucl (Sum.inr (0 : Fin 2)), z.eucl (Sum.inr (1 : Fin 2))⟩
    have hfl0 : (flatten β b p).eucl (Sum.inr (0 : Fin 2)) = t := by
      rw [flatten_eucl_inr_zero, hp, develop_ofReal_pos _ _ ht]
      simp
    have hfl1 : (flatten β b p).eucl (Sum.inr (1 : Fin 2)) = 0 := by
      rw [flatten_eucl_inr_one, hp, develop_ofReal_pos _ _ ht]
      simp
    have hη_dist : ‖η - (t : ℂ)‖ ≤ ‖z - flatten β b p‖ := by
      have hpair := (flatten_eucl_pair_sq_le_norm_sq (b := b) (z - flatten β b p))
      have hsq : ‖η - (t : ℂ)‖ ^ 2 =
          (z.eucl (Sum.inr (0 : Fin 2)) - t) ^ 2 +
            (z.eucl (Sum.inr (1 : Fin 2))) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        simp [η]
        ring
      have hsq' : (z.eucl (Sum.inr (0 : Fin 2)) - t) ^ 2 +
          (z.eucl (Sum.inr (1 : Fin 2))) ^ 2 ≤ ‖z - flatten β b p‖ ^ 2 := by
        simpa [eucl_sub, hfl0, hfl1] using hpair
      have hmain : ‖η - (t : ℂ)‖ ^ 2 ≤ ‖z - flatten β b p‖ ^ 2 := by
        rw [hsq]; exact hsq'
      have hroot := Real.sqrt_le_sqrt hmain
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hroot
    have hη_lt : ‖η - (t : ℂ)‖ < (β b).beta * t / 16 := by
      calc ‖η - (t : ℂ)‖ ≤ ‖z - flatten β b p‖ := hη_dist
        _ < (β b).beta / 8 * s := hz_norm
        _ ≤ (β b).beta / 8 * (t / 2) := by gcongr
        _ = (β b).beta * t / 16 := by ring
    have htq : 0 < t / 16 := by positivity
    have hβt_le : (β b).beta * t ≤ 1 * t := mul_le_mul_of_nonneg_right hb ht.le
    have habs_re : |η.re - t| < (β b).beta * t / 16 := by
      have h := Complex.abs_re_le_norm (η - (t : ℂ))
      have hsub : (η - (t : ℂ)).re = η.re - t := by simp
      rw [← hsub]
      exact lt_of_le_of_lt h hη_lt
    have hη_re_ge : 15 * t / 16 < η.re := by
      have h1 := (abs_lt.mp habs_re).1
      nlinarith [ht, hβt_le]
    have hη_re : 0 < η.re := by nlinarith [ht, hη_re_ge]
    have hηne : η ≠ 0 := by
      intro h
      rw [h] at hη_re
      simp at hη_re
    have hnorm_ge : 15 * t / 16 < ‖η‖ := lt_of_lt_of_le hη_re_ge (Complex.re_le_norm η)
    have him_lt : |η.im| < (β b).beta * t / 16 := by
      have h := Complex.abs_im_le_norm (η - (t : ℂ))
      have hsub : (η - (t : ℂ)).im = η.im := by simp
      rw [← hsub]
      exact lt_of_le_of_lt h hη_lt
    have hnormpos : 0 < ‖η‖ := by linarith
    have hratio_beta : |η.im / ‖η‖| ≤ (β b).beta / 15 := by
      have hnum : |η.im| ≤ (β b).beta * t / 16 := him_lt.le
      have hden : 15 * t / 16 ≤ ‖η‖ := hnorm_ge.le
      have hcross : |η.im| * (15 * t / 16) ≤ ((β b).beta * t / 16) * ‖η‖ :=
        mul_le_mul hnum hden (by positivity) (by positivity)
      have hdiv : |η.im| / ‖η‖ ≤ ((β b).beta * t / 16) / (15 * t / 16) := by
        rw [div_le_div_iff₀ hnormpos (by positivity)]
        exact hcross
      rw [abs_div, abs_of_pos hnormpos]
      refine hdiv.trans ?_
      have hsimp : ((β b).beta * t / 16) / (15 * t / 16) = (β b).beta / 15 := by
        field_simp
      rw [hsimp]
    have hratio_half : |η.im / ‖η‖| ≤ 1 / 2 := by
      refine hratio_beta.trans ?_
      nlinarith [hβpos, hb]
    have harg_bound : |Complex.arg η| < (β b).beta * Real.pi / 2 := by
      rw [Complex.arg_of_re_nonneg hη_re.le]
      calc |Real.arcsin (η.im / ‖η‖)| ≤ 2 * |η.im / ‖η‖| := abs_arcsin_le_two_mul hratio_half
        _ ≤ 2 * ((β b).beta / 15) := by gcongr
        _ = 2 * (β b).beta / 15 := by ring
        _ < (β b).beta * Real.pi / 2 := by nlinarith [Real.pi_gt_three, hβpos]
    let w : ℂ := develop ((β b).beta)⁻¹ η
    have hinvpos : 0 < ((β b).beta)⁻¹ := inv_pos.mpr hβpos
    have harg_w_le : |((β b).beta)⁻¹ * Complex.arg η| < Real.pi := by
      rw [abs_mul, abs_of_pos hinvpos]
      calc ((β b).beta)⁻¹ * |Complex.arg η|
          < ((β b).beta)⁻¹ * ((β b).beta * Real.pi / 2) := by gcongr
        _ = Real.pi / 2 := by field_simp
        _ < Real.pi := by linarith [Real.pi_pos]
    have harg_w_eq : Complex.arg w = ((β b).beta)⁻¹ * Complex.arg η :=
      develop_arg_eq hinvpos hηne harg_w_le
    have harg_w_lt : |Complex.arg w| < Real.pi / 2 := by
      rw [harg_w_eq, abs_mul, abs_of_pos hinvpos]
      calc ((β b).beta)⁻¹ * |Complex.arg η|
          < ((β b).beta)⁻¹ * ((β b).beta * Real.pi / 2) := by gcongr
        _ = Real.pi / 2 := by field_simp
    have hdevw : develop (β b).beta w = η :=
      develop_apply_develop_inv hβpos hηne harg_w_le
    have hwnorm : ‖w‖ = ‖η‖ := develop_norm _ _
    have hwne : w ≠ 0 := by
      intro h
      have hn := hwnorm
      rw [h, norm_zero] at hn
      exact hηne (norm_eq_zero.mp hn.symm)
    have hw_re : 0 < w.re := by
      rcases (Complex.abs_arg_lt_pi_div_two_iff.mp harg_w_lt) with h | h0
      · exact h
      · exact absurd h0 hwne
    let y : RealConeModel κ ι :=
      ofCones (fun a : κ => if h : a = b then w else z.cone ⟨a, h⟩)
        (fun i : ι => z.eucl (Sum.inl i))
    have hy_cone_b : y.cone b = w := by simp [y]
    have hy_cone_sub : ∀ a' : {a : κ // a ≠ b}, y.cone a'.1 = z.cone a' := by
      intro a'
      have hne : a'.1 ≠ b := a'.2
      simp [y, hne]
    have hy_flatten : flatten β b y = z := by
      apply RealConeModel.ext_cone_eucl
      · intro a'
        rw [flatten_cone, hy_cone_sub]
      · intro j
        cases j with
        | inl i => simp [flatten_eucl_inl, y]
        | inr k =>
            fin_cases k
            · change (flatten β b y).eucl (Sum.inr (0 : Fin 2)) = z.eucl (Sum.inr (0 : Fin 2))
              rw [flatten_eucl_inr_zero, hy_cone_b, hdevw]
            · change (flatten β b y).eucl (Sum.inr (1 : Fin 2)) = z.eucl (Sum.inr (1 : Fin 2))
              rw [flatten_eucl_inr_one, hy_cone_b, hdevw]
    refine ⟨y, ?_, hy_flatten⟩
    have hdist_le : (β b).beta * ‖y - p‖ ≤ ‖flatten β b y - flatten β b p‖ :=
      flatten_lipschitz_ge β b hb (by rw [hy_cone_b]; exact hw_re) hp_re
    have hnorm_y : ‖y - p‖ < s := by
      rw [hy_flatten] at hdist_le
      have h1 : (β b).beta * ‖y - p‖ < (β b).beta * (s / 8) := by
        calc (β b).beta * ‖y - p‖ ≤ ‖z - flatten β b p‖ := hdist_le
          _ < (β b).beta / 8 * s := hz_norm
          _ = (β b).beta * (s / 8) := by ring
      have hlt := (mul_lt_mul_iff_of_pos_left hβpos).mp h1
      linarith
    simpa [Metric.mem_ball, dist_eq_norm] using hnorm_y


/-- The polar-coordinate map corresponding to flattening the cone factor `b`. -/
noncomputable def polarFlattenMap (β : κ → ConeAngle) (b : κ) :
    PolarPoint κ ι → PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) :=
  fun c q =>
    match q with
    | .r a => c (.r a.1)
    | .θ a => c (.θ a.1)
    | .s j =>
      match j with
      | Sum.inl i => c (.s i)
      | Sum.inr k =>
        c (.r b) * (if k = 0 then Real.cos ((β b).beta * c (.θ b))
                         else Real.sin ((β b).beta * c (.θ b)))

/-- Coordinate vector in the flattened polar-coordinate space. -/
abbrev eX {κ ι : Type} [DecidableEq κ] [DecidableEq ι] (b : κ) :
    PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) :=
  Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ)

abbrev eY {κ ι : Type} [DecidableEq κ] [DecidableEq ι] (b : κ) :
    PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) :=
  Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ)

/-- The derivative of `polarFlattenMap β b` along the `k`-th polar coordinate. -/
noncomputable def dPhi (β : κ → ConeAngle) (b : κ) (c : PolarPoint κ ι) (k : ConeVar κ ι) :
    PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) :=
  match k with
  | .r a =>
    if h : a = b then
      Real.cos ((β b).beta * c (.θ b)) • eX (κ := κ) (ι := ι) b +
        Real.sin ((β b).beta * c (.θ b)) • eY (κ := κ) (ι := ι) b
    else
      Pi.single (.r ⟨a, h⟩) (1 : ℝ)
  | .θ a =>
    if h : a = b then
      (-(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b)))) • eX (κ := κ) (ι := ι) b +
        (c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b))) • eY (κ := κ) (ι := ι) b
    else
      Pi.single (.θ ⟨a, h⟩) (1 : ℝ)
  | .s i => Pi.single (.s (Sum.inl i)) (1 : ℝ)

/-- The derivative of `dPhi β b c l` along the `k`-th original polar coordinate. -/
noncomputable def ddPhi (β : κ → ConeAngle) (b : κ) (c : PolarPoint κ ι)
    (k l : ConeVar κ ι) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) :=
  if l = .r b then
    if k = .θ b then
      (β b).beta • (-Real.sin ((β b).beta * c (.θ b)) • eX (κ := κ) (ι := ι) b +
        Real.cos ((β b).beta * c (.θ b)) • eY (κ := κ) (ι := ι) b)
    else 0
  else if l = .θ b then
    if k = .r b then
      (β b).beta • (-Real.sin ((β b).beta * c (.θ b)) • eX (κ := κ) (ι := ι) b +
        Real.cos ((β b).beta * c (.θ b)) • eY (κ := κ) (ι := ι) b)
    else if k = .θ b then
      (-(c (.r b) * (β b).beta ^ 2 * Real.cos ((β b).beta * c (.θ b)))) • eX (κ := κ) (ι := ι) b +
        (-(c (.r b) * (β b).beta ^ 2 * Real.sin ((β b).beta * c (.θ b)))) • eY (κ := κ) (ι := ι) b
    else 0
  else 0

lemma hasDerivAt_affine_mul_cos (A B t : ℝ) :
    HasDerivAt (fun s => A * Real.cos (B * s)) (-A * B * Real.sin (B * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => B * s) B t := by
    simpa using (hasDerivAt_id t).const_mul B
  have h2 := (Real.hasDerivAt_cos (B * t)).comp t h1
  have h3 := h2.const_mul A
  simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using h3

lemma hasDerivAt_affine_mul_sin (A B t : ℝ) :
    HasDerivAt (fun s => A * Real.sin (B * s)) (A * B * Real.cos (B * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => B * s) B t := by
    simpa using (hasDerivAt_id t).const_mul B
  have h2 := (Real.hasDerivAt_sin (B * t)).comp t h1
  have h3 := h2.const_mul A
  simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using h3

lemma hasDerivAt_id_mul_const (A t : ℝ) :
    HasDerivAt (fun s : ℝ => s * A) A t := by
  simpa using (hasDerivAt_id t).mul_const A

lemma hasDerivAt_const_mul_id (A t : ℝ) :
    HasDerivAt (fun s : ℝ => A * s) A t := by
  simpa using (hasDerivAt_id t).const_mul A

lemma hasDerivAt_polarFlattenMap_update (β : κ → ConeAngle) (b : κ)
    (c : PolarPoint κ ι) (k : ConeVar κ ι) :
    HasDerivAt (fun t => polarFlattenMap β b (Function.update c k t))
      (dPhi β b c k) (c k) := by
  rw [hasDerivAt_pi]
  intro q
  cases q with
  | r a =>
    by_cases hk : k = .r a.1
    · subst hk
      have hd : dPhi β b c (.r a.1) (.r a) = 1 := by
        simp only [dPhi]
        rw [dite_eq_right (by simpa using a.2)]
        have hsub : (⟨a.1, a.2⟩ : {x // x ≠ b}) = a := rfl
        simp [hsub]
      rw [hd]
      have hf : (fun t => polarFlattenMap β b (Function.update c (.r a.1) t) (.r a)) =
          fun t => t := by
        funext t; simp [polarFlattenMap]
      rw [hf]
      exact hasDerivAt_id (c (.r a.1))
    · have hd0 : dPhi β b c k (.r a) = 0 := by
        cases k with
        | r a' =>
          by_cases h' : a' = b
          · subst h'; simp [dPhi, eX, eY]
          · simp only [dPhi, dif_neg h']
            have hne : (⟨a', h'⟩ : {x // x ≠ b}) ≠ a := by
              intro hsub
              apply hk
              exact congrArg (fun z : {x // x ≠ b} => ConeVar.r z.1) hsub
            simp [Pi.single_apply, hne]
        | θ a' =>
          by_cases h' : a' = b
          · subst h'; simp [dPhi, eX, eY]
          · simp [dPhi, h']
        | s i => simp [dPhi, Pi.single_apply]
      rw [hd0]
      have hf : (fun t => polarFlattenMap β b (Function.update c k t) (.r a)) =
          fun _ => c (.r a.1) := by
        funext t
        simp only [polarFlattenMap]
        rw [Function.update_of_ne (Ne.symm hk)]
      rw [hf]
      exact hasDerivAt_const _ _
  | θ a =>
    by_cases hk : k = .θ a.1
    · subst hk
      have hd : dPhi β b c (.θ a.1) (.θ a) = 1 := by
        simp only [dPhi]
        rw [dite_eq_right (by simpa using a.2)]
        have hsub : (⟨a.1, a.2⟩ : {x // x ≠ b}) = a := rfl
        simp [hsub]
      rw [hd]
      have hf : (fun t => polarFlattenMap β b (Function.update c (.θ a.1) t) (.θ a)) =
          fun t => t := by
        funext t; simp [polarFlattenMap]
      rw [hf]
      exact hasDerivAt_id (c (.θ a.1))
    · have hd0 : dPhi β b c k (.θ a) = 0 := by
        cases k with
        | r a' =>
          by_cases h' : a' = b
          · subst h'; simp [dPhi, eX, eY]
          · simp [dPhi, h']
        | θ a' =>
          by_cases h' : a' = b
          · subst h'; simp [dPhi, eX, eY]
          · simp only [dPhi, dif_neg h']
            have hne : (⟨a', h'⟩ : {x // x ≠ b}) ≠ a := by
              intro hsub
              apply hk
              exact congrArg (fun z : {x // x ≠ b} => ConeVar.θ z.1) hsub
            simp [Pi.single_apply, hne]
        | s i => simp [dPhi, Pi.single_apply]
      rw [hd0]
      have hf : (fun t => polarFlattenMap β b (Function.update c k t) (.θ a)) =
          fun _ => c (.θ a.1) := by
        funext t
        simp only [polarFlattenMap]
        rw [Function.update_of_ne (Ne.symm hk)]
      rw [hf]
      exact hasDerivAt_const _ _
  | s j =>
    cases j with
    | inl i =>
      by_cases hk : k = .s i
      · subst hk
        have hd : dPhi β b c (.s i) (.s (Sum.inl i)) = 1 := by
          simp [dPhi]
        rw [hd]
        have hf : (fun t => polarFlattenMap β b (Function.update c (.s i) t) (.s (Sum.inl i))) =
            fun t => t := by
          funext t; simp [polarFlattenMap]
        rw [hf]
        exact hasDerivAt_id (c (.s i))
      · have hd0 : dPhi β b c k (.s (Sum.inl i)) = 0 := by
          cases k with
          | r a' =>
            by_cases h' : a' = b
            · subst h'; simp [dPhi, eX, eY]
            · simp [dPhi, h']
          | θ a' =>
            by_cases h' : a' = b
            · subst h'; simp [dPhi, eX, eY]
            · simp [dPhi, h']
          | s i' =>
            have hne : i' ≠ i := by
              intro hii; apply hk; subst hii; rfl
            simp [dPhi, Pi.single_apply, hne]
        rw [hd0]
        have hf : (fun t => polarFlattenMap β b (Function.update c k t) (.s (Sum.inl i))) =
            fun _ => c (.s i) := by
          funext t
          simp only [polarFlattenMap]
          rw [Function.update_of_ne (Ne.symm hk)]
        rw [hf]
        exact hasDerivAt_const _ _
    | inr k0 =>
      by_cases h0 : k0 = 0
      · subst h0
        -- new X coordinate
        by_cases hk : k = .r b
        · subst hk
          have hd : dPhi β b c (.r b) (.s (Sum.inr (0 : Fin 2))) =
              Real.cos ((β b).beta * c (.θ b)) := by
            simp [dPhi, eX, eY]
          rw [hd]
          have hf : (fun t => polarFlattenMap β b (Function.update c (.r b) t)
              (.s (Sum.inr (0 : Fin 2)))) =
              fun t => t * Real.cos ((β b).beta * c (.θ b)) := by
            funext t; simp [polarFlattenMap]
          rw [hf]
          exact hasDerivAt_id_mul_const _ _
        · by_cases hk2 : k = .θ b
          · subst hk2
            have hd : dPhi β b c (.θ b) (.s (Sum.inr (0 : Fin 2))) =
                -(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b))) := by
              simp [dPhi, eX, eY]
            rw [hd]
            have hf : (fun t => polarFlattenMap β b (Function.update c (.θ b) t)
                (.s (Sum.inr (0 : Fin 2)))) =
                fun t => c (.r b) * Real.cos ((β b).beta * t) := by
              funext t; simp [polarFlattenMap]
            rw [hf]
            have hder := hasDerivAt_affine_mul_cos (c (.r b)) (β b).beta (c (.θ b))
            simpa [mul_assoc] using hder
          · have hd0 : dPhi β b c k (.s (Sum.inr (0 : Fin 2))) = 0 := by
              cases k with
              | r a' =>
                have hne : a' ≠ b := by intro h; apply hk; subst h; rfl
                simp [dPhi, hne]
              | θ a' =>
                have hne : a' ≠ b := by intro h; apply hk2; subst h; rfl
                simp [dPhi, hne]
              | s i' =>
                simp [dPhi, Pi.single_apply]
            rw [hd0]
            have hf : (fun t => polarFlattenMap β b (Function.update c k t)
                (.s (Sum.inr (0 : Fin 2)))) =
                fun _ => c (.r b) * Real.cos ((β b).beta * c (.θ b)) := by
              funext t
              simp only [polarFlattenMap]
              have hk_r : k ≠ .r b := hk
              have hk_θ : k ≠ .θ b := hk2
              -- update at r b and θ b unchanged
              rw [Function.update_of_ne (Ne.symm hk_r), Function.update_of_ne (Ne.symm hk_θ)]
              simp
            rw [hf]
            exact hasDerivAt_const _ _
      · have h1 : k0 = 1 := by
          fin_cases k0 <;> simp_all
        subst h1
        -- new Y coordinate
        by_cases hk : k = .r b
        · subst hk
          have hd : dPhi β b c (.r b) (.s (Sum.inr (1 : Fin 2))) =
              Real.sin ((β b).beta * c (.θ b)) := by
            simp [dPhi, eX, eY]
          rw [hd]
          have hf : (fun t => polarFlattenMap β b (Function.update c (.r b) t)
              (.s (Sum.inr (1 : Fin 2)))) =
              fun t => t * Real.sin ((β b).beta * c (.θ b)) := by
            funext t; simp [polarFlattenMap]
          rw [hf]
          exact hasDerivAt_id_mul_const _ _
        · by_cases hk2 : k = .θ b
          · subst hk2
            have hd : dPhi β b c (.θ b) (.s (Sum.inr (1 : Fin 2))) =
                c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b)) := by
              simp [dPhi, eX, eY]
            rw [hd]
            have hf : (fun t => polarFlattenMap β b (Function.update c (.θ b) t)
                (.s (Sum.inr (1 : Fin 2)))) =
                fun t => c (.r b) * Real.sin ((β b).beta * t) := by
              funext t; simp [polarFlattenMap]
            rw [hf]
            have hder := hasDerivAt_affine_mul_sin (c (.r b)) (β b).beta (c (.θ b))
            simpa [mul_assoc] using hder
          · have hd0 : dPhi β b c k (.s (Sum.inr (1 : Fin 2))) = 0 := by
              cases k with
              | r a' =>
                have hne : a' ≠ b := by intro h; apply hk; subst h; rfl
                simp [dPhi, hne]
              | θ a' =>
                have hne : a' ≠ b := by intro h; apply hk2; subst h; rfl
                simp [dPhi, hne]
              | s i' =>
                simp [dPhi, Pi.single_apply]
            rw [hd0]
            have hf : (fun t => polarFlattenMap β b (Function.update c k t)
                (.s (Sum.inr (1 : Fin 2)))) =
                fun _ => c (.r b) * Real.sin ((β b).beta * c (.θ b)) := by
              funext t
              simp only [polarFlattenMap]
              have hk_r : k ≠ .r b := hk
              have hk_θ : k ≠ .θ b := hk2
              rw [Function.update_of_ne (Ne.symm hk_r), Function.update_of_ne (Ne.symm hk_θ)]
              simp
            rw [hf]
            exact hasDerivAt_const _ _

lemma hasDerivAt_smul_cos_add_smul_sin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : ℝ) (e f : E) (t : ℝ) :
    HasDerivAt (fun s => (A * Real.cos (B * s)) • e + (A * Real.sin (B * s)) • f)
      ((-(A * B * Real.sin (B * t))) • e + (A * B * Real.cos (B * t)) • f) t := by
  have h1 := (hasDerivAt_affine_mul_cos A B t).smul_const e
  have h2 := (hasDerivAt_affine_mul_sin A B t).smul_const f
  have h := h1.add h2
  convert h using 1
  all_goals try (funext s; simp [Pi.add_apply])
  all_goals simp [neg_smul]

lemma hasDerivAt_neg_sin_add_cos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : ℝ) (e f : E) (t : ℝ) :
    HasDerivAt (fun s => (-(A * B * Real.sin (B * s))) • e + (A * B * Real.cos (B * s)) • f)
      ((-(A * B * B * Real.cos (B * t))) • e + (-(A * B * B * Real.sin (B * t))) • f) t := by
  have h1 := (hasDerivAt_affine_mul_sin (-(A * B)) B t).smul_const e
  have h2 := (hasDerivAt_affine_mul_cos (A * B) B t).smul_const f
  have h := h1.add h2
  convert h using 1
  all_goals try (funext s; simp [Pi.add_apply])
  all_goals (simp [neg_smul]; try ring_nf)

lemma hasDerivAt_id_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (t : ℝ) : HasDerivAt (fun s : ℝ => s • v) v t := by
  simpa using (hasDerivAt_id t).smul_const v

lemma hasDerivAt_dPhi_update (β : κ → ConeAngle) (b : κ)
    (c : PolarPoint κ ι) (k l : ConeVar κ ι) :
    HasDerivAt (fun t => dPhi β b (Function.update c k t) l)
      (ddPhi β b c k l) (c k) := by
  by_cases hl : l = .r b
  · subst hl
    by_cases hk : k = .θ b
    · subst hk
      have hder := hasDerivAt_smul_cos_add_smul_sin (1 : ℝ) (β b).beta
        (eX (κ := κ) (ι := ι) b) (eY (κ := κ) (ι := ι) b) (c (.θ b))
      simpa [dPhi, ddPhi, eX, eY, one_mul, smul_smul, mul_assoc, mul_comm, mul_left_comm]
        using hder
    · have hfun : (fun t => dPhi β b (Function.update c k t) (.r b)) =
          fun _ => dPhi β b c (.r b) := by
        funext t; simp [dPhi, Function.update_of_ne (Ne.symm hk)]
      rw [hfun]
      have hdd : ddPhi β b c k (.r b) = 0 := by simp [ddPhi, hk]
      rw [hdd]
      exact hasDerivAt_const _ _
  · by_cases hl2 : l = .θ b
    · subst hl2
      by_cases hk : k = .r b
      · subst hk
        have hder := hasDerivAt_id_smul_const
          (ddPhi β b c (.r b) (.θ b)) (c (.r b))
        simpa [dPhi, ddPhi, eX, eY, smul_smul, mul_assoc, mul_comm, mul_left_comm] using hder
      · by_cases hk2 : k = .θ b
        · subst hk2
          have hder := hasDerivAt_neg_sin_add_cos (c (.r b)) (β b).beta
            (eX (κ := κ) (ι := ι) b) (eY (κ := κ) (ι := ι) b) (c (.θ b))
          convert hder using 1
          · funext s; simp [dPhi, eX, eY]
          · simp [ddPhi, eX, eY, smul_smul, pow_two]; try module
        · have hfun : (fun t => dPhi β b (Function.update c k t) (.θ b)) =
              fun _ => dPhi β b c (.θ b) := by
            funext t
            simp [dPhi, Function.update_of_ne (Ne.symm hk), Function.update_of_ne (Ne.symm hk2)]
          rw [hfun]
          have hdd : ddPhi β b c k (.θ b) = 0 := by simp [ddPhi, hk, hk2]
          rw [hdd]
          exact hasDerivAt_const _ _
    · cases l with
      | r a =>
        have ha : a ≠ b := by intro h; apply hl; subst h; rfl
        have hfun : (fun t => dPhi β b (Function.update c k t) (.r a)) =
            fun _ => dPhi β b c (.r a) := by funext t; simp [dPhi, ha]
        rw [hfun]
        have hdd : ddPhi β b c k (.r a) = 0 := by simp [ddPhi, hl, hl2]
        rw [hdd]
        exact hasDerivAt_const _ _
      | θ a =>
        have ha : a ≠ b := by intro h; apply hl2; subst h; rfl
        have hfun : (fun t => dPhi β b (Function.update c k t) (.θ a)) =
            fun _ => dPhi β b c (.θ a) := by funext t; simp [dPhi, ha]
        rw [hfun]
        have hdd : ddPhi β b c k (.θ a) = 0 := by simp [ddPhi, hl, hl2]
        rw [hdd]
        exact hasDerivAt_const _ _
      | s i =>
        have hfun : (fun t => dPhi β b (Function.update c k t) (.s i)) =
            fun _ => dPhi β b c (.s i) := by funext t; simp [dPhi]
        rw [hfun]
        have hdd : ddPhi β b c k (.s i) = 0 := by simp [ddPhi, hl, hl2]
        rw [hdd]
        exact hasDerivAt_const _ _


lemma continuous_polarFlattenMap (β : κ → ConeAngle) (b : κ) :
    Continuous (polarFlattenMap (κ := κ) (ι := ι) β b) := by
  refine continuous_pi fun q => ?_
  cases q with
  | r a => exact continuous_apply (ConeVar.r a.1)
  | θ a => exact continuous_apply (ConeVar.θ a.1)
  | s j =>
    cases j with
    | inl i => exact continuous_apply (ConeVar.s i)
    | inr k =>
      fin_cases k
      · change Continuous (fun c : PolarPoint κ ι => c (.r b) * Real.cos ((β b).beta * c (.θ b)))
        fun_prop
      · change Continuous (fun c : PolarPoint κ ι => c (.r b) * Real.sin ((β b).beta * c (.θ b)))
        fun_prop

lemma fderiv_apply_eq_sum_pd {F : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (hF : DifferentiableAt ℝ F c) (v : PolarPoint κ ι) :
    fderiv ℝ F c v = ∑ q : ConeVar κ ι, v q * pd q F c := by
  have hv : v = ∑ q : ConeVar κ ι, v q • (Pi.single q (1 : ℝ) : PolarPoint κ ι) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, smul_eq_mul, pd_eq_fderiv hF q]

lemma pd_comp_polarFlattenMap {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : DifferentiableAt ℝ V (polarFlattenMap β b c)) (k : ConeVar κ ι) :
    pd k (fun c' => V (polarFlattenMap β b c')) c =
      ∑ q : ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2),
        dPhi β b c k q * pd q V (polarFlattenMap β b c) := by
  unfold pd
  have hcurve := hasDerivAt_polarFlattenMap_update β b c k
  have hcomp := hV.hasFDerivAt.comp_hasDerivAt_of_eq (c k) hcurve (by simp)
  have hderiv : deriv (fun t => V (polarFlattenMap β b (Function.update c k t))) (c k) =
      fderiv ℝ V (polarFlattenMap β b c) (dPhi β b c k) := by
    simpa [Function.comp_def] using hcomp.deriv
  rw [hderiv]
  exact fderiv_apply_eq_sum_pd hV (dPhi β b c k)

lemma pd_pd_comp_polarFlattenMap {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) (k l : ConeVar κ ι) :
    pd k (pd l (fun c' => V (polarFlattenMap β b c'))) c =
      (∑ q : ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2),
        ddPhi β b c k l q * pd q V (polarFlattenMap β b c)) +
      ∑ q : ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2),
        dPhi β b c l q *
          (∑ p : ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2),
            dPhi β b c k p * pd p (pd q V) (polarFlattenMap β b c)) := by
  set c' := polarFlattenMap β b c
  have hVd_nhds : ∀ᶠ x in 𝓝 c', DifferentiableAt ℝ V x :=
    (hV.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hDVdiff : DifferentiableAt ℝ (fderiv ℝ V) c' :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hpdq_diff : ∀ q : ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2),
      DifferentiableAt ℝ (pd q V) c' := by
    intro q
    have hev : (pd q V) =ᶠ[𝓝 c'] fun x => fderiv ℝ V x (Pi.single q 1) := by
      filter_upwards [hVd_nhds] with x hx
      exact pd_eq_fderiv hx q
    exact (hDVdiff.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hev
  -- Eventually near c, V is differentiable at Φ c'
  have hVd_Φ : ∀ᶠ x in 𝓝 c, DifferentiableAt ℝ V (polarFlattenMap β b x) :=
    (continuous_polarFlattenMap β b).continuousAt.eventually hVd_nhds
  -- The first-derivative formula holds eventually near c.
  have hG_ev : ∀ᶠ x in 𝓝 c,
      pd l (fun c' => V (polarFlattenMap β b c')) x =
        ∑ q : ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2),
          dPhi β b x l q * pd q V (polarFlattenMap β b x) := by
    filter_upwards [hVd_Φ] with x hx
    exact pd_comp_polarFlattenMap hx l
  -- derivative along the k-th coordinate curve
  have hcurve := hasDerivAt_polarFlattenMap_update β b c k
  have hupd_eq : (fun t => pd l (fun c' => V (polarFlattenMap β b c'))
        (Function.update c k t)) =ᶠ[𝓝 (c k)]
      fun t => ∑ q : ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2),
        dPhi β b (Function.update c k t) l q *
          pd q V (polarFlattenMap β b (Function.update c k t)) := by
    have hcont : Tendsto (fun t : ℝ => Function.update c k t) (𝓝 (c k)) (𝓝 c) := by
      simpa [Function.update_eq_self] using
        (hasDerivAt_update c k (c k)).continuousAt.tendsto
    exact hcont.eventually hG_ev
  have hterm : ∀ q : ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2),
      HasDerivAt (fun t => dPhi β b (Function.update c k t) l q *
          pd q V (polarFlattenMap β b (Function.update c k t)))
        (ddPhi β b c k l q * pd q V c' +
          dPhi β b c l q *
            (fderiv ℝ (pd q V) c' (dPhi β b c k))) (c k) := by
    intro q
    have hcoeff : HasDerivAt (fun t => dPhi β b (Function.update c k t) l q)
        (ddPhi β b c k l q) (c k) :=
      (hasDerivAt_pi.mp (hasDerivAt_dPhi_update β b c k l)) q
    have hp : HasDerivAt (fun t => pd q V (polarFlattenMap β b (Function.update c k t)))
        (fderiv ℝ (pd q V) c' (dPhi β b c k)) (c k) := by
      have hcomp := (hpdq_diff q).hasFDerivAt.comp_hasDerivAt_of_eq (c k) hcurve
        (by simp [c'])
      simpa [Function.comp_def] using hcomp
    have hmul := hcoeff.mul hp
    convert hmul using 1
    all_goals try (funext t; simp)
    all_goals simp [Function.update_eq_self, c']
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun q _ => hterm q
  -- replace outer pd by deriv and then use eventual equality
  change deriv (fun t => pd l (fun c' => V (polarFlattenMap β b c'))
      (Function.update c k t)) (c k) = _
  rw [hupd_eq.deriv_eq, hsum.deriv]
  rw [Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [fderiv_apply_eq_sum_pd (hpdq_diff q) (dPhi β b c k)]

lemma sum_single_mul {α : Type*} [Fintype α] [DecidableEq α] (i : α) (f : α → ℝ) :
    ∑ q, (Pi.single i (1 : ℝ) : α → ℝ) q * f q = f i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · simp

lemma sum_two_mul {α : Type*} [Fintype α] [DecidableEq α] {i j : α} (hij : i ≠ j)
    (a b : ℝ) (f : α → ℝ) :
    ∑ q, (a • (Pi.single i (1 : ℝ) : α → ℝ) + b • (Pi.single j (1 : ℝ) : α → ℝ)) q * f q =
      a * f i + b * f j := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiff : Finset.sum (Finset.univ.erase i)
      (fun q => (a • (Pi.single i (1 : ℝ) : α → ℝ) + b • (Pi.single j (1 : ℝ) : α → ℝ)) q * f q) =
      b * f j := by
    rw [Finset.sum_eq_single j]
    · simp [Pi.single_apply, Ne.symm hij]
    · intro q hq hqj
      have hqi : q ≠ i := (Finset.mem_erase.mp hq).1
      simp [Pi.single_apply, hqi, hqj]
    · simp [Ne.symm hij]
  rw [hdiff]
  simp [Pi.single_apply, Ne.symm hij]

lemma pd_comp_Φ_r_b {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : DifferentiableAt ℝ V (polarFlattenMap β b c)) :
    pd (.r b) (fun c' => V (polarFlattenMap β b c')) c =
      Real.cos ((β b).beta * c (.θ b)) *
          pd (.s (Sum.inr (0 : Fin 2))) V (polarFlattenMap β b c) +
        Real.sin ((β b).beta * c (.θ b)) *
          pd (.s (Sum.inr (1 : Fin 2))) V (polarFlattenMap β b c) := by
  rw [pd_comp_polarFlattenMap hV (.r b)]
  have hvec : dPhi β b c (.r b) =
      Real.cos ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      Real.sin ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q
    simp [dPhi, eX, eY, Pi.single_apply]
  rw [hvec]
  rw [sum_two_mul (i := ConeVar.s (Sum.inr (0 : Fin 2)))
    (j := ConeVar.s (Sum.inr (1 : Fin 2))) (by simp)]

lemma pd_comp_Φ_θ_b {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : DifferentiableAt ℝ V (polarFlattenMap β b c)) :
    pd (.θ b) (fun c' => V (polarFlattenMap β b c')) c =
      (-(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b)))) *
          pd (.s (Sum.inr (0 : Fin 2))) V (polarFlattenMap β b c) +
        (c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b))) *
          pd (.s (Sum.inr (1 : Fin 2))) V (polarFlattenMap β b c) := by
  rw [pd_comp_polarFlattenMap hV (.θ b)]
  have hvec : dPhi β b c (.θ b) =
      (-(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b)))) •
        (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      (c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b))) •
        (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q
    simp [dPhi, eX, eY, Pi.single_apply]
  rw [hvec]
  rw [sum_two_mul (i := ConeVar.s (Sum.inr (0 : Fin 2)))
    (j := ConeVar.s (Sum.inr (1 : Fin 2))) (by simp)]

lemma pd_comp_Φ_r_ne {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : DifferentiableAt ℝ V (polarFlattenMap β b c)) {a : κ} (ha : a ≠ b) :
    pd (.r a) (fun c' => V (polarFlattenMap β b c')) c =
      pd (.r ⟨a, ha⟩) V (polarFlattenMap β b c) := by
  rw [pd_comp_polarFlattenMap hV (.r a)]
  have hvec : dPhi β b c (.r a) =
      (Pi.single (.r ⟨a, ha⟩) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q
    simp [dPhi, ha]
  rw [hvec]
  exact sum_single_mul _ _

lemma pd_comp_Φ_θ_ne {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : DifferentiableAt ℝ V (polarFlattenMap β b c)) {a : κ} (ha : a ≠ b) :
    pd (.θ a) (fun c' => V (polarFlattenMap β b c')) c =
      pd (.θ ⟨a, ha⟩) V (polarFlattenMap β b c) := by
  rw [pd_comp_polarFlattenMap hV (.θ a)]
  have hvec : dPhi β b c (.θ a) =
      (Pi.single (.θ ⟨a, ha⟩) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q
    simp [dPhi, ha]
  rw [hvec]
  exact sum_single_mul _ _

lemma pd_comp_Φ_s_inl {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : DifferentiableAt ℝ V (polarFlattenMap β b c)) (i : ι) :
    pd (.s i) (fun c' => V (polarFlattenMap β b c')) c =
      pd (.s (Sum.inl i)) V (polarFlattenMap β b c) := by
  rw [pd_comp_polarFlattenMap hV (.s i)]
  have hvec : dPhi β b c (.s i) =
      (Pi.single (.s (Sum.inl i)) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := rfl
  rw [hvec]
  exact sum_single_mul _ _


lemma double_sum_single_single {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α) (f : α → α → ℝ) :
    ∑ r, (Pi.single q (1 : ℝ) : α → ℝ) r *
      (∑ s, (Pi.single p (1 : ℝ) : α → ℝ) s * f s r) = f p q := by
  rw [sum_single_mul q (fun r => ∑ s, (Pi.single p (1 : ℝ) : α → ℝ) s * f s r)]
  exact sum_single_mul p (fun s => f s q)

lemma double_sum_single_two {α : Type*} [Fintype α] [DecidableEq α]
    (q p₁ p₂ : α) (hp : p₁ ≠ p₂) (a b : ℝ) (f : α → α → ℝ) :
    ∑ r, (Pi.single q (1 : ℝ) : α → ℝ) r *
      (∑ s, (a • (Pi.single p₁ (1 : ℝ) : α → ℝ) +
        b • (Pi.single p₂ (1 : ℝ) : α → ℝ)) s * f s r) =
      a * f p₁ q + b * f p₂ q := by
  rw [sum_single_mul q (fun r => ∑ s, (a • (Pi.single p₁ (1 : ℝ) : α → ℝ) +
    b • (Pi.single p₂ (1 : ℝ) : α → ℝ)) s * f s r)]
  exact sum_two_mul hp a b (fun s => f s q)

lemma double_sum_two_single {α : Type*} [Fintype α] [DecidableEq α]
    (q₁ q₂ p : α) (hq : q₁ ≠ q₂) (a b : ℝ) (f : α → α → ℝ) :
    ∑ r, (a • (Pi.single q₁ (1 : ℝ) : α → ℝ) +
        b • (Pi.single q₂ (1 : ℝ) : α → ℝ)) r *
      (∑ s, (Pi.single p (1 : ℝ) : α → ℝ) s * f s r) =
      a * f p q₁ + b * f p q₂ := by
  rw [sum_two_mul hq a b (fun r => ∑ s, (Pi.single p (1 : ℝ) : α → ℝ) s * f s r)]
  rw [sum_single_mul p (fun s => f s q₁), sum_single_mul p (fun s => f s q₂)]

lemma double_sum_two_two {α : Type*} [Fintype α] [DecidableEq α]
    (p₁ p₂ q₁ q₂ : α) (hp : p₁ ≠ p₂) (hq : q₁ ≠ q₂)
    (a b c d : ℝ) (f : α → α → ℝ) :
    ∑ r, (a • (Pi.single q₁ (1 : ℝ) : α → ℝ) +
        b • (Pi.single q₂ (1 : ℝ) : α → ℝ)) r *
      (∑ s, (c • (Pi.single p₁ (1 : ℝ) : α → ℝ) +
        d • (Pi.single p₂ (1 : ℝ) : α → ℝ)) s * f s r) =
      a * (c * f p₁ q₁ + d * f p₂ q₁) + b * (c * f p₁ q₂ + d * f p₂ q₂) := by
  rw [sum_two_mul hq a b (fun r => ∑ s, (c • (Pi.single p₁ (1 : ℝ) : α → ℝ) +
    d • (Pi.single p₂ (1 : ℝ) : α → ℝ)) s * f s r)]
  rw [sum_two_mul hp c d (fun s => f s q₁), sum_two_mul hp c d (fun s => f s q₂)]


lemma pd_pd_swap {W : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (hW : ContDiffAt ℝ 2 W c) (k l : ConeVar κ ι) :
    pd k (pd l W) c = pd l (pd k W) c := by
  rw [pd_pd_eq_fderiv hW k l, pd_pd_eq_fderiv hW l k]
  have hEv : ∀ᶠ y in 𝓝 c, HasFDerivAt W (fderiv ℝ W y) y := by
    filter_upwards [hW.eventually (by simp)] with y hy
    exact (hy.differentiableAt (by norm_num)).hasFDerivAt
  have hx : HasFDerivAt (fderiv ℝ W) (fderiv ℝ (fderiv ℝ W) c) c :=
    ((hW.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  exact second_derivative_symmetric_of_eventually_of_real hEv hx
    (Pi.single k 1) (Pi.single l 1)

lemma pd_pd_comp_Φ_r_r_other {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) {a a' : κ} (ha : a ≠ b) (ha' : a' ≠ b) :
    pd (.r a) (pd (.r a') (fun c' => V (polarFlattenMap β b c'))) c =
      pd (.r ⟨a, ha⟩) (pd (.r ⟨a', ha'⟩) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.r a) (.r a')]
  have hd : ddPhi β b c (.r a) (.r a') = 0 := by simp [ddPhi, ha']
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.r a') =
      (Pi.single (.r ⟨a', ha'⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha']
  have hvec_k : dPhi β b c (.r a) =
      (Pi.single (.r ⟨a, ha⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha]
  rw [hvec_l, hvec_k]
  exact double_sum_single_single (.r ⟨a, ha⟩) (.r ⟨a', ha'⟩)
    (fun p q => pd p (pd q V) (polarFlattenMap β b c))

lemma pd_pd_comp_Φ_θ_θ_other {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) {a a' : κ} (ha : a ≠ b) (ha' : a' ≠ b) :
    pd (.θ a) (pd (.θ a') (fun c' => V (polarFlattenMap β b c'))) c =
      pd (.θ ⟨a, ha⟩) (pd (.θ ⟨a', ha'⟩) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.θ a) (.θ a')]
  have hd : ddPhi β b c (.θ a) (.θ a') = 0 := by simp [ddPhi, ha']
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.θ a') =
      (Pi.single (.θ ⟨a', ha'⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha']
  have hvec_k : dPhi β b c (.θ a) =
      (Pi.single (.θ ⟨a, ha⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha]
  rw [hvec_l, hvec_k]
  exact double_sum_single_single (.θ ⟨a, ha⟩) (.θ ⟨a', ha'⟩)
    (fun p q => pd p (pd q V) (polarFlattenMap β b c))

lemma pd_pd_comp_Φ_r_θ_other {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) {a a' : κ} (ha : a ≠ b) (ha' : a' ≠ b) :
    pd (.r a) (pd (.θ a') (fun c' => V (polarFlattenMap β b c'))) c =
      pd (.r ⟨a, ha⟩) (pd (.θ ⟨a', ha'⟩) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.r a) (.θ a')]
  have hd : ddPhi β b c (.r a) (.θ a') = 0 := by simp [ddPhi, ha']
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.θ a') =
      (Pi.single (.θ ⟨a', ha'⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha']
  have hvec_k : dPhi β b c (.r a) =
      (Pi.single (.r ⟨a, ha⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha]
  rw [hvec_l, hvec_k]
  exact double_sum_single_single (.r ⟨a, ha⟩) (.θ ⟨a', ha'⟩)
    (fun p q => pd p (pd q V) (polarFlattenMap β b c))

lemma pd_pd_comp_Φ_s_s_other {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) (i j : ι) :
    pd (.s i) (pd (.s j) (fun c' => V (polarFlattenMap β b c'))) c =
      pd (.s (Sum.inl i)) (pd (.s (Sum.inl j)) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.s i) (.s j)]
  have hd : ddPhi β b c (.s i) (.s j) = 0 := by simp [ddPhi]
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.s j) =
      (Pi.single (.s (Sum.inl j)) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := rfl
  have hvec_k : dPhi β b c (.s i) =
      (Pi.single (.s (Sum.inl i)) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := rfl
  rw [hvec_l, hvec_k]
  exact double_sum_single_single (.s (Sum.inl i)) (.s (Sum.inl j))
    (fun p q => pd p (pd q V) (polarFlattenMap β b c))

lemma pd_pd_comp_Φ_r_s_other {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) {a : κ} (ha : a ≠ b) (i : ι) :
    pd (.r a) (pd (.s i) (fun c' => V (polarFlattenMap β b c'))) c =
      pd (.r ⟨a, ha⟩) (pd (.s (Sum.inl i)) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.r a) (.s i)]
  have hd : ddPhi β b c (.r a) (.s i) = 0 := by simp [ddPhi]
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.s i) =
      (Pi.single (.s (Sum.inl i)) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := rfl
  have hvec_k : dPhi β b c (.r a) =
      (Pi.single (.r ⟨a, ha⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha]
  rw [hvec_l, hvec_k]
  exact double_sum_single_single (.r ⟨a, ha⟩) (.s (Sum.inl i))
    (fun p q => pd p (pd q V) (polarFlattenMap β b c))

lemma pd_pd_comp_Φ_θ_s_other {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) {a : κ} (ha : a ≠ b) (i : ι) :
    pd (.θ a) (pd (.s i) (fun c' => V (polarFlattenMap β b c'))) c =
      pd (.θ ⟨a, ha⟩) (pd (.s (Sum.inl i)) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.θ a) (.s i)]
  have hd : ddPhi β b c (.θ a) (.s i) = 0 := by simp [ddPhi]
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.s i) =
      (Pi.single (.s (Sum.inl i)) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := rfl
  have hvec_k : dPhi β b c (.θ a) =
      (Pi.single (.θ ⟨a, ha⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha]
  rw [hvec_l, hvec_k]
  exact double_sum_single_single (.θ ⟨a, ha⟩) (.s (Sum.inl i))
    (fun p q => pd p (pd q V) (polarFlattenMap β b c))


lemma pd_pd_comp_Φ_r_b_s {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) (i : ι) :
    pd (.r b) (pd (.s i) (fun c' => V (polarFlattenMap β b c'))) c =
      Real.cos ((β b).beta * c (.θ b)) *
          pd (.s (Sum.inr (0 : Fin 2))) (pd (.s (Sum.inl i)) V) (polarFlattenMap β b c) +
        Real.sin ((β b).beta * c (.θ b)) *
          pd (.s (Sum.inr (1 : Fin 2))) (pd (.s (Sum.inl i)) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.r b) (.s i)]
  have hd : ddPhi β b c (.r b) (.s i) = 0 := by simp [ddPhi]
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.s i) =
      (Pi.single (.s (Sum.inl i)) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := rfl
  have hvec_k : dPhi β b c (.r b) =
      Real.cos ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      Real.sin ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, eX, eY, Pi.single_apply]
  rw [hvec_l, hvec_k]
  rw [double_sum_single_two (α := ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2))
    (q := ConeVar.s (Sum.inl i))
    (p₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (p₂ := ConeVar.s (Sum.inr (1 : Fin 2))) (by simp)]

lemma pd_pd_comp_Φ_θ_b_s {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) (i : ι) :
    pd (.θ b) (pd (.s i) (fun c' => V (polarFlattenMap β b c'))) c =
      (-(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b)))) *
          pd (.s (Sum.inr (0 : Fin 2))) (pd (.s (Sum.inl i)) V) (polarFlattenMap β b c) +
        (c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b))) *
          pd (.s (Sum.inr (1 : Fin 2))) (pd (.s (Sum.inl i)) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.θ b) (.s i)]
  have hd : ddPhi β b c (.θ b) (.s i) = 0 := by simp [ddPhi]
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.s i) =
      (Pi.single (.s (Sum.inl i)) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := rfl
  have hvec_k : dPhi β b c (.θ b) =
      (-(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b)))) •
        (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      (c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b))) •
        (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, eX, eY, Pi.single_apply]
  rw [hvec_l, hvec_k]
  rw [double_sum_single_two (α := ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2))
    (q := ConeVar.s (Sum.inl i))
    (p₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (p₂ := ConeVar.s (Sum.inr (1 : Fin 2))) (by simp)]

lemma pd_pd_comp_Φ_r_b_r_other {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) {a : κ} (ha : a ≠ b) :
    pd (.r b) (pd (.r a) (fun c' => V (polarFlattenMap β b c'))) c =
      Real.cos ((β b).beta * c (.θ b)) *
          pd (.r ⟨a, ha⟩) (pd (.s (Sum.inr (0 : Fin 2))) V) (polarFlattenMap β b c) +
        Real.sin ((β b).beta * c (.θ b)) *
          pd (.r ⟨a, ha⟩) (pd (.s (Sum.inr (1 : Fin 2))) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.r b) (.r a)]
  have hd : ddPhi β b c (.r b) (.r a) = 0 := by simp [ddPhi, ha]
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.r a) =
      (Pi.single (.r ⟨a, ha⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha]
  have hvec_k : dPhi β b c (.r b) =
      Real.cos ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      Real.sin ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, eX, eY, Pi.single_apply]
  rw [hvec_l, hvec_k]
  rw [double_sum_single_two (α := ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2)) (q := ConeVar.r ⟨a, ha⟩)
    (p₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (p₂ := ConeVar.s (Sum.inr (1 : Fin 2))) (by simp)]
  rw [pd_pd_swap hV (.s (Sum.inr (0 : Fin 2))) (.r ⟨a, ha⟩),
    pd_pd_swap hV (.s (Sum.inr (1 : Fin 2))) (.r ⟨a, ha⟩)]

lemma pd_pd_comp_Φ_r_other_r_b {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) {a : κ} (ha : a ≠ b) :
    pd (.r a) (pd (.r b) (fun c' => V (polarFlattenMap β b c'))) c =
      Real.cos ((β b).beta * c (.θ b)) *
          pd (.r ⟨a, ha⟩) (pd (.s (Sum.inr (0 : Fin 2))) V) (polarFlattenMap β b c) +
        Real.sin ((β b).beta * c (.θ b)) *
          pd (.r ⟨a, ha⟩) (pd (.s (Sum.inr (1 : Fin 2))) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.r a) (.r b)]
  have hd : ddPhi β b c (.r a) (.r b) = 0 := by simp [ddPhi]
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.r b) =
      Real.cos ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      Real.sin ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, eX, eY, Pi.single_apply]
  have hvec_k : dPhi β b c (.r a) =
      (Pi.single (.r ⟨a, ha⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha]
  rw [hvec_l, hvec_k]
  rw [double_sum_two_single (α := ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2)) (q₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (q₂ := ConeVar.s (Sum.inr (1 : Fin 2))) (p := ConeVar.r ⟨a, ha⟩) (by simp)]

lemma pd_pd_comp_Φ_θ_b_θ_other {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) {a : κ} (ha : a ≠ b) :
    pd (.θ b) (pd (.θ a) (fun c' => V (polarFlattenMap β b c'))) c =
      (-(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b)))) *
          pd (.θ ⟨a, ha⟩) (pd (.s (Sum.inr (0 : Fin 2))) V) (polarFlattenMap β b c) +
        (c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b))) *
          pd (.θ ⟨a, ha⟩) (pd (.s (Sum.inr (1 : Fin 2))) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.θ b) (.θ a)]
  have hd : ddPhi β b c (.θ b) (.θ a) = 0 := by simp [ddPhi, ha]
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.θ a) =
      (Pi.single (.θ ⟨a, ha⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha]
  have hvec_k : dPhi β b c (.θ b) =
      (-(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b)))) •
        (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      (c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b))) •
        (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, eX, eY, Pi.single_apply]
  rw [hvec_l, hvec_k]
  rw [double_sum_single_two (α := ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2)) (q := ConeVar.θ ⟨a, ha⟩)
    (p₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (p₂ := ConeVar.s (Sum.inr (1 : Fin 2))) (by simp)]
  rw [pd_pd_swap hV (.s (Sum.inr (0 : Fin 2))) (.θ ⟨a, ha⟩),
    pd_pd_swap hV (.s (Sum.inr (1 : Fin 2))) (.θ ⟨a, ha⟩)]

lemma pd_pd_comp_Φ_θ_other_θ_b {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) {a : κ} (ha : a ≠ b) :
    pd (.θ a) (pd (.θ b) (fun c' => V (polarFlattenMap β b c'))) c =
      (-(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b)))) *
          pd (.θ ⟨a, ha⟩) (pd (.s (Sum.inr (0 : Fin 2))) V) (polarFlattenMap β b c) +
        (c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b))) *
          pd (.θ ⟨a, ha⟩) (pd (.s (Sum.inr (1 : Fin 2))) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.θ a) (.θ b)]
  have hd : ddPhi β b c (.θ a) (.θ b) = 0 := by simp [ddPhi, ha]
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.θ b) =
      (-(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b)))) •
        (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      (c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b))) •
        (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, eX, eY, Pi.single_apply]
  have hvec_k : dPhi β b c (.θ a) =
      (Pi.single (.θ ⟨a, ha⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha]
  rw [hvec_l, hvec_k]
  rw [double_sum_two_single (α := ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2)) (q₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (q₂ := ConeVar.s (Sum.inr (1 : Fin 2))) (p := ConeVar.θ ⟨a, ha⟩) (by simp)]


lemma pd_pd_comp_Φ_r_b_θ_other {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) {a : κ} (ha : a ≠ b) :
    pd (.r b) (pd (.θ a) (fun c' => V (polarFlattenMap β b c'))) c =
      Real.cos ((β b).beta * c (.θ b)) *
          pd (.θ ⟨a, ha⟩) (pd (.s (Sum.inr (0 : Fin 2))) V) (polarFlattenMap β b c) +
        Real.sin ((β b).beta * c (.θ b)) *
          pd (.θ ⟨a, ha⟩) (pd (.s (Sum.inr (1 : Fin 2))) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.r b) (.θ a)]
  have hd : ddPhi β b c (.r b) (.θ a) = 0 := by simp [ddPhi, ha]
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.θ a) =
      (Pi.single (.θ ⟨a, ha⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha]
  have hvec_k : dPhi β b c (.r b) =
      Real.cos ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      Real.sin ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, eX, eY, Pi.single_apply]
  rw [hvec_l, hvec_k]
  rw [double_sum_single_two (α := ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2))
    (q := ConeVar.θ ⟨a, ha⟩)
    (p₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (p₂ := ConeVar.s (Sum.inr (1 : Fin 2))) (by simp)]
  rw [pd_pd_swap hV (.s (Sum.inr (0 : Fin 2))) (.θ ⟨a, ha⟩),
    pd_pd_swap hV (.s (Sum.inr (1 : Fin 2))) (.θ ⟨a, ha⟩)]

lemma pd_pd_comp_Φ_r_other_θ_b {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) {a : κ} (ha : a ≠ b) :
    pd (.r a) (pd (.θ b) (fun c' => V (polarFlattenMap β b c'))) c =
      (-(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b)))) *
          pd (.r ⟨a, ha⟩) (pd (.s (Sum.inr (0 : Fin 2))) V) (polarFlattenMap β b c) +
        (c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b))) *
          pd (.r ⟨a, ha⟩) (pd (.s (Sum.inr (1 : Fin 2))) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.r a) (.θ b)]
  have hd : ddPhi β b c (.r a) (.θ b) = 0 := by simp [ddPhi, ha]
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec_l : dPhi β b c (.θ b) =
      (-(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b)))) •
        (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      (c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b))) •
        (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, eX, eY, Pi.single_apply]
  have hvec_k : dPhi β b c (.r a) =
      (Pi.single (.r ⟨a, ha⟩) (1 : ℝ) : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, ha]
  rw [hvec_l, hvec_k]
  rw [double_sum_two_single (α := ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2))
    (q₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (q₂ := ConeVar.s (Sum.inr (1 : Fin 2))) (p := ConeVar.r ⟨a, ha⟩) (by simp)]

lemma pd_pd_comp_Φ_r_b_r_b {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) :
    pd (.r b) (pd (.r b) (fun c' => V (polarFlattenMap β b c'))) c =
      Real.cos ((β b).beta * c (.θ b)) ^ 2 *
          pd (.s (Sum.inr (0 : Fin 2))) (pd (.s (Sum.inr (0 : Fin 2))) V) (polarFlattenMap β b c) +
        2 * (Real.sin ((β b).beta * c (.θ b)) * Real.cos ((β b).beta * c (.θ b))) *
          pd (.s (Sum.inr (0 : Fin 2))) (pd (.s (Sum.inr (1 : Fin 2))) V) (polarFlattenMap β b c) +
        Real.sin ((β b).beta * c (.θ b)) ^ 2 *
          pd (.s (Sum.inr (1 : Fin 2))) (pd (.s (Sum.inr (1 : Fin 2))) V) (polarFlattenMap β b c) := by
  rw [pd_pd_comp_polarFlattenMap hV (.r b) (.r b)]
  have hd : ddPhi β b c (.r b) (.r b) = 0 := by simp [ddPhi]
  rw [hd]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hvec : dPhi β b c (.r b) =
      Real.cos ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      Real.sin ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, eX, eY, Pi.single_apply]
  rw [hvec]
  rw [double_sum_two_two (α := ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2))
    (p₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (p₂ := ConeVar.s (Sum.inr (1 : Fin 2)))
    (q₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (q₂ := ConeVar.s (Sum.inr (1 : Fin 2))) (by simp) (by simp)]
  rw [pd_pd_swap hV (.s (Sum.inr (1 : Fin 2))) (.s (Sum.inr (0 : Fin 2)))]
  ring

lemma pd_pd_comp_Φ_θ_b_θ_b {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) :
    pd (.θ b) (pd (.θ b) (fun c' => V (polarFlattenMap β b c'))) c =
      (-(c (.r b) * (β b).beta ^ 2 * Real.cos ((β b).beta * c (.θ b)))) *
          pd (.s (Sum.inr (0 : Fin 2))) V (polarFlattenMap β b c) +
        (-(c (.r b) * (β b).beta ^ 2 * Real.sin ((β b).beta * c (.θ b)))) *
          pd (.s (Sum.inr (1 : Fin 2))) V (polarFlattenMap β b c) +
        c (.r b) ^ 2 * (β b).beta ^ 2 *
          (Real.sin ((β b).beta * c (.θ b)) ^ 2 *
            pd (.s (Sum.inr (0 : Fin 2))) (pd (.s (Sum.inr (0 : Fin 2))) V) (polarFlattenMap β b c) -
          2 * (Real.sin ((β b).beta * c (.θ b)) * Real.cos ((β b).beta * c (.θ b))) *
            pd (.s (Sum.inr (0 : Fin 2))) (pd (.s (Sum.inr (1 : Fin 2))) V) (polarFlattenMap β b c) +
          Real.cos ((β b).beta * c (.θ b)) ^ 2 *
            pd (.s (Sum.inr (1 : Fin 2))) (pd (.s (Sum.inr (1 : Fin 2))) V) (polarFlattenMap β b c)) := by
  rw [pd_pd_comp_polarFlattenMap hV (.θ b) (.θ b)]
  have hdd : ddPhi β b c (.θ b) (.θ b) =
      (-(c (.r b) * (β b).beta ^ 2 * Real.cos ((β b).beta * c (.θ b)))) •
        (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      (-(c (.r b) * (β b).beta ^ 2 * Real.sin ((β b).beta * c (.θ b)))) •
        (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [ddPhi, eX, eY, Pi.single_apply]
  have hvec : dPhi β b c (.θ b) =
      (-(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b)))) •
        (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      (c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b))) •
        (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, eX, eY, Pi.single_apply]
  rw [hdd, hvec]
  rw [sum_two_mul (α := ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2))
    (i := ConeVar.s (Sum.inr (0 : Fin 2)))
    (j := ConeVar.s (Sum.inr (1 : Fin 2))) (by simp)]
  rw [double_sum_two_two (α := ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2))
    (p₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (p₂ := ConeVar.s (Sum.inr (1 : Fin 2)))
    (q₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (q₂ := ConeVar.s (Sum.inr (1 : Fin 2))) (by simp) (by simp)]
  rw [pd_pd_swap hV (.s (Sum.inr (1 : Fin 2))) (.s (Sum.inr (0 : Fin 2)))]
  ring

lemma pd_pd_comp_Φ_r_b_θ_b {V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {c : PolarPoint κ ι}
    (hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c)) :
    pd (.r b) (pd (.θ b) (fun c' => V (polarFlattenMap β b c'))) c =
      -(β b).beta * Real.sin ((β b).beta * c (.θ b)) *
          pd (.s (Sum.inr (0 : Fin 2))) V (polarFlattenMap β b c) +
        (β b).beta * Real.cos ((β b).beta * c (.θ b)) *
          pd (.s (Sum.inr (1 : Fin 2))) V (polarFlattenMap β b c) +
        c (.r b) * (β b).beta *
          (-(Real.sin ((β b).beta * c (.θ b)) * Real.cos ((β b).beta * c (.θ b))) *
              pd (.s (Sum.inr (0 : Fin 2))) (pd (.s (Sum.inr (0 : Fin 2))) V) (polarFlattenMap β b c) +
            (Real.cos ((β b).beta * c (.θ b)) ^ 2 - Real.sin ((β b).beta * c (.θ b)) ^ 2) *
              pd (.s (Sum.inr (0 : Fin 2))) (pd (.s (Sum.inr (1 : Fin 2))) V) (polarFlattenMap β b c) +
            Real.sin ((β b).beta * c (.θ b)) * Real.cos ((β b).beta * c (.θ b)) *
              pd (.s (Sum.inr (1 : Fin 2))) (pd (.s (Sum.inr (1 : Fin 2))) V) (polarFlattenMap β b c)) := by
  rw [pd_pd_comp_polarFlattenMap hV (.r b) (.θ b)]
  have hdd : ddPhi β b c (.r b) (.θ b) =
      (-(β b).beta * Real.sin ((β b).beta * c (.θ b))) •
        (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      ((β b).beta * Real.cos ((β b).beta * c (.θ b))) •
        (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [ddPhi, eX, eY, Pi.single_apply]; split_ifs <;> ring
  have hvecl : dPhi β b c (.θ b) =
      (-(c (.r b) * (β b).beta * Real.sin ((β b).beta * c (.θ b)))) •
        (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      (c (.r b) * (β b).beta * Real.cos ((β b).beta * c (.θ b))) •
        (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
          PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, eX, eY, Pi.single_apply]
  have hveck : dPhi β b c (.r b) =
      Real.cos ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (0 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) +
      Real.sin ((β b).beta * c (.θ b)) • (Pi.single (.s (Sum.inr (1 : Fin 2))) (1 : ℝ) :
        PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
    funext q; simp [dPhi, eX, eY, Pi.single_apply]
  rw [hdd, hvecl, hveck]
  rw [sum_two_mul (α := ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2))
    (i := ConeVar.s (Sum.inr (0 : Fin 2)))
    (j := ConeVar.s (Sum.inr (1 : Fin 2))) (by simp)]
  rw [double_sum_two_two (α := ConeVar {a : κ // a ≠ b} (ι ⊕ Fin 2))
    (p₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (p₂ := ConeVar.s (Sum.inr (1 : Fin 2)))
    (q₁ := ConeVar.s (Sum.inr (0 : Fin 2)))
    (q₂ := ConeVar.s (Sum.inr (1 : Fin 2))) (by simp) (by simp)]
  rw [pd_pd_swap hV (.s (Sum.inr (1 : Fin 2))) (.s (Sum.inr (0 : Fin 2)))]
  ring


def SB (β : ℝ) (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |f t| ≤ M ∧ |deriv f t| ≤ M

lemma deriv_affine_sin (β t : ℝ) :
    deriv (fun s : ℝ => Real.sin (β * s)) t = β * Real.cos (β * t) := by
  have h : HasDerivAt (fun s : ℝ => Real.sin (β * s))
      (Real.cos (β * t) * β) t := by
    have h1 : HasDerivAt (fun s : ℝ => β * s) β t := by
      simpa using (hasDerivAt_id t).const_mul β
    exact (Real.hasDerivAt_sin (β * t)).comp t h1
  rw [h.deriv]; ring

lemma deriv_affine_cos (β t : ℝ) :
    deriv (fun s : ℝ => Real.cos (β * s)) t = -β * Real.sin (β * t) := by
  have h : HasDerivAt (fun s : ℝ => Real.cos (β * s))
      (-Real.sin (β * t) * β) t := by
    have h1 : HasDerivAt (fun s : ℝ => β * s) β t := by
      simpa using (hasDerivAt_id t).const_mul β
    exact (Real.hasDerivAt_cos (β * t)).comp t h1
  rw [h.deriv]; ring

lemma SB_const (β : ℝ) (c : ℝ) : SB β (fun _ => c) := by
  refine ⟨differentiable_const c, |c| + 1, by positivity, fun t => ?_⟩
  constructor
  · change |c| ≤ |c| + 1
    linarith
  · rw [deriv_const]
    simpa using (by positivity : (0:ℝ) ≤ |c| + 1)

lemma SB_sin (β : ℝ) : SB β (fun t => Real.sin (β * t)) := by
  refine ⟨by fun_prop, |β| + 1, by positivity, fun t => ?_⟩
  constructor
  · have h := Real.abs_sin_le_one (β * t)
    have hβ0 : 0 ≤ |β| := abs_nonneg β
    exact le_trans h (by linarith)
  · rw [deriv_affine_sin]
    rw [abs_mul]
    have hcos := Real.abs_cos_le_one (β * t)
    have hβ : 0 ≤ |β| := abs_nonneg β
    have h1 : |β| * |Real.cos (β * t)| ≤ |β| := by
      calc |β| * |Real.cos (β * t)| ≤ |β| * 1 :=
            mul_le_mul_of_nonneg_left hcos hβ
        _ = |β| := mul_one _
    exact le_trans h1 (by linarith)

lemma SB_cos (β : ℝ) : SB β (fun t => Real.cos (β * t)) := by
  refine ⟨by fun_prop, |β| + 1, by positivity, fun t => ?_⟩
  constructor
  · have h := Real.abs_cos_le_one (β * t)
    exact le_trans h (by linarith [abs_nonneg β])
  · rw [deriv_affine_cos]
    rw [abs_mul, abs_neg]
    have hsin := Real.abs_sin_le_one (β * t)
    have hβ : 0 ≤ |β| := abs_nonneg β
    have h1 : |β| * |Real.sin (β * t)| ≤ |β| := by
      calc |β| * |Real.sin (β * t)| ≤ |β| * 1 :=
            mul_le_mul_of_nonneg_left hsin hβ
        _ = |β| := mul_one _
    exact le_trans h1 (by linarith)

lemma SB_add {β : ℝ} {f g : ℝ → ℝ} (hf : SB β f) (hg : SB β g) :
    SB β (fun t => f t + g t) := by
  rcases hf with ⟨hfd, Mf, hMf0, hbf⟩
  rcases hg with ⟨hgd, Mg, hMg0, hbg⟩
  refine ⟨by fun_prop, Mf + Mg, by positivity, fun t => ?_⟩
  constructor
  · have h1 := hbf t |>.1
    have h2 := hbg t |>.1
    calc |f t + g t| ≤ |f t| + |g t| := abs_add_le _ _
      _ ≤ Mf + Mg := add_le_add h1 h2
  · have h1 : deriv (fun t => f t + g t) t = deriv f t + deriv g t :=
      (hfd t).hasDerivAt.add (hgd t).hasDerivAt |>.deriv
    rw [h1]
    calc |deriv f t + deriv g t| ≤ |deriv f t| + |deriv g t| := abs_add_le _ _
      _ ≤ Mf + Mg := add_le_add (hbf t).2 (hbg t).2

lemma SB_neg {β : ℝ} {f : ℝ → ℝ} (hf : SB β f) : SB β (fun t => -f t) := by
  rcases hf with ⟨hfd, M, hM0, hb⟩
  refine ⟨by fun_prop, M, hM0, fun t => ?_⟩
  constructor
  · simpa using (hb t).1
  · have h1 : deriv (fun t => -f t) t = -deriv f t :=
      (hfd t).hasDerivAt.neg.deriv
    rw [h1, abs_neg]
    exact (hb t).2

lemma SB_sub {β : ℝ} {f g : ℝ → ℝ} (hf : SB β f) (hg : SB β g) :
    SB β (fun t => f t - g t) := by
  exact SB_add hf (SB_neg hg)

lemma SB_mul {β : ℝ} {f g : ℝ → ℝ} (hf : SB β f) (hg : SB β g) :
    SB β (fun t => f t * g t) := by
  rcases hf with ⟨hfd, Mf, hMf0, hbf⟩
  rcases hg with ⟨hgd, Mg, hMg0, hbg⟩
  set M := 2 * (Mf + 1) * (Mg + 1)
  have hM0 : 0 ≤ M := by positivity
  refine ⟨by fun_prop, M, hM0, fun t => ?_⟩
  constructor
  · have h1 := (hbf t).1
    have h2 := (hbg t).1
    have h3 : |f t| ≤ Mf + 1 := by linarith
    have h4 : |g t| ≤ Mg + 1 := by linarith
    have h5 : |f t * g t| = |f t| * |g t| := abs_mul _ _
    rw [h5]
    have h6 : |f t| * |g t| ≤ (Mf + 1) * (Mg + 1) :=
      mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ Mf + 1 by positivity) (show 0 ≤ Mg + 1 by positivity)]
  · have hder : deriv (fun t => f t * g t) t =
        deriv f t * g t + f t * deriv g t :=
      (hfd t).hasDerivAt.mul (hgd t).hasDerivAt |>.deriv
    rw [hder]
    have h1 := (hbf t).2
    have h2 := (hbg t).2
    have h3 := (hbf t).1
    have h4 := (hbg t).1
    have h5 : |deriv f t * g t| ≤ Mf * (Mg + 1) := by
      rw [abs_mul]
      exact mul_le_mul h1 (by linarith) (abs_nonneg _) hMf0
    have h6 : |f t * deriv g t| ≤ (Mf + 1) * Mg := by
      rw [abs_mul]
      exact mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)
    have h7 : |deriv f t * g t + f t * deriv g t| ≤
        |deriv f t * g t| + |f t * deriv g t| := abs_add_le _ _
    have h8 : Mf * (Mg + 1) + (Mf + 1) * Mg ≤ M := by
      simp [M]; nlinarith
    linarith

lemma SB_const_mul {β : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : SB β f) :
    SB β (fun t => c * f t) := by
  have h := SB_mul (SB_const β c) hf
  convert h using 1

lemma SB_pow_two {β : ℝ} {f : ℝ → ℝ} (hf : SB β f) :
    SB β (fun t => f t ^ 2) := by
  have h := SB_mul hf hf
  convert h using 1
  funext t; ring

lemma SB_common_bounds {β : ℝ} {m : Fin 3 → ℝ → ℝ} {m₁ : Fin 2 → ℝ → ℝ}
    (hm : ∀ j, SB β (m j)) (hm₁ : ∀ j, SB β (m₁ j)) :
    (∀ j, Differentiable ℝ (m j)) ∧
    (∀ j, Differentiable ℝ (m₁ j)) ∧
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ j, ∀ t, |m j t| ≤ M ∧ |deriv (m j) t| ≤ M) ∧
      (∀ j, ∀ t, |m₁ j t| ≤ M ∧ |deriv (m₁ j) t| ≤ M) := by
  have hdiffm : ∀ j, Differentiable ℝ (m j) := fun j => (hm j).1
  have hdiffm1 : ∀ j, Differentiable ℝ (m₁ j) := fun j => (hm₁ j).1
  have hbm : ∀ j, ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |m j t| ≤ M ∧ |deriv (m j) t| ≤ M :=
    fun j => (hm j).2
  have hbm1 : ∀ j, ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |m₁ j t| ≤ M ∧ |deriv (m₁ j) t| ≤ M :=
    fun j => (hm₁ j).2
  choose Mm hMm0 hMmb using hbm
  choose Mm1 hMm10 hMm1b using hbm1
  set M := (∑ j : Fin 3, Mm j) + (∑ j : Fin 2, Mm1 j)
  have hM0 : 0 ≤ M := by
    apply add_nonneg <;> apply Finset.sum_nonneg <;> intro j _ <;> [exact hMm0 j; exact hMm10 j]
  refine ⟨hdiffm, hdiffm1, M, hM0, ?_, ?_⟩
  · intro j t
    have hle2 : Mm j ≤ ∑ i : Fin 3, Mm i :=
      Finset.single_le_sum (fun i _ => hMm0 i) (Finset.mem_univ j)
    have hsum1 : 0 ≤ ∑ i : Fin 2, Mm1 i := Finset.sum_nonneg fun i _ => hMm10 i
    have hle : Mm j ≤ M := by
      simp only [M]
      linarith
    constructor
    · exact le_trans (hMmb j t).1 hle
    · exact le_trans (hMmb j t).2 hle
  · intro j t
    have hle2 : Mm1 j ≤ ∑ i : Fin 2, Mm1 i :=
      Finset.single_le_sum (fun i _ => hMm10 i) (Finset.mem_univ j)
    have hsum0 : 0 ≤ ∑ i : Fin 3, Mm i := Finset.sum_nonneg fun i _ => hMm0 i
    have hle : Mm1 j ≤ M := by
      simp only [M]
      linarith
    constructor
    · exact le_trans (hMm1b j t).1 hle
    · exact le_trans (hMm1b j t).2 hle



@[simp] theorem polarFlattenMap_r (β : κ → ConeAngle) (b : κ)
    (c : PolarPoint κ ι) (a : {a : κ // a ≠ b}) :
    polarFlattenMap β b c (.r a) = c (.r a.1) := rfl

@[simp] theorem polarFlattenMap_θ (β : κ → ConeAngle) (b : κ)
    (c : PolarPoint κ ι) (a : {a : κ // a ≠ b}) :
    polarFlattenMap β b c (.θ a) = c (.θ a.1) := rfl

@[simp] theorem polarFlattenMap_s_inl (β : κ → ConeAngle) (b : κ)
    (c : PolarPoint κ ι) (i : ι) :
    polarFlattenMap β b c (.s (Sum.inl i)) = c (.s i) := rfl

@[simp] theorem polarFlattenMap_s_inr_zero (β : κ → ConeAngle) (b : κ)
    (c : PolarPoint κ ι) :
    polarFlattenMap β b c (.s (Sum.inr (0 : Fin 2))) =
      c (.r b) * Real.cos ((β b).beta * c (.θ b)) := by
  change c (.r b) * (if (0 : Fin 2) = 0 then _ else _) = _
  simp

@[simp] theorem polarFlattenMap_s_inr_one (β : κ → ConeAngle) (b : κ)
    (c : PolarPoint κ ι) :
    polarFlattenMap β b c (.s (Sum.inr (1 : Fin 2))) =
      c (.r b) * Real.sin ((β b).beta * c (.θ b)) := by
  change c (.r b) * (if (1 : Fin 2) = 0 then _ else _) = _
  simp


lemma polarMap_eq (r θ : ℝ) : polarMap (r, θ) = (r : ℂ) * Complex.exp (θ * Complex.I) := rfl

lemma arg_polarMap_eq {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Complex.arg (polarMap (r, θ)) = θ := by
  rw [polarMap_eq, Complex.arg_real_mul _ hr, Complex.arg_exp]
  have him : (θ * Complex.I).im = θ := by simp
  rw [him]
  rw [toIocMod_eq_iff Real.two_pi_pos]
  constructor
  · exact ⟨hθ.1, by linarith [hθ.2]⟩
  · refine ⟨0, ?_⟩
    simp

lemma develop_polarMap_eq {b r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    develop b (polarMap (r, θ)) = (r : ℂ) * Complex.exp (((b * θ : ℝ) : ℂ) * Complex.I) := by
  rw [polarMap_eq]
  unfold develop
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have harg : Complex.arg ((r : ℂ) * Complex.exp (θ * Complex.I)) = θ := by
    rw [Complex.arg_real_mul _ hr, Complex.arg_exp]
    have him : (θ * Complex.I).im = θ := by simp
    rw [him, toIocMod_eq_iff Real.two_pi_pos]
    constructor
    · exact ⟨hθ.1, by linarith [hθ.2]⟩
    · exact ⟨0, by simp⟩
  rw [harg]

lemma develop_polarMap_re {b r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (develop b (polarMap (r, θ))).re = r * Real.cos (b * θ) := by
  rw [develop_polarMap_eq hr hθ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

lemma develop_polarMap_im {b r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (develop b (polarMap (r, θ))).im = r * Real.sin (b * θ) := by
  rw [develop_polarMap_eq hr hθ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring


/-- Key local identity: near a point with `r_b > 0` and `θ_b ∈ (-π, π)`,
`flatten` of the real model is `toModel` after `polarFlattenMap`. -/
theorem toModel_polarFlattenMap_eventually (β : κ → ConeAngle) (b : κ)
    (c : PolarPoint κ ι) (hr : 0 < c (.r b))
    (hθ : c (.θ b) ∈ Set.Ioo (-Real.pi) Real.pi) :
    (fun c' => PolarPoint.toModel (polarFlattenMap β b c')) =ᶠ[𝓝 c]
      fun c' => flatten β b c'.toModel := by
  have hcont_r : ContinuousAt (fun c' : PolarPoint κ ι => c' (.r b)) c :=
    (continuous_apply _).continuousAt
  have hcont_θ : ContinuousAt (fun c' : PolarPoint κ ι => c' (.θ b)) c :=
    (continuous_apply _).continuousAt
  have hmem : ∀ᶠ c' in 𝓝 c,
      0 < c' (.r b) ∧ c' (.θ b) ∈ Set.Ioo (-Real.pi) Real.pi :=
    (hcont_r.eventually (Ioi_mem_nhds hr)).and
      (hcont_θ.eventually (Ioo_mem_nhds hθ.1 hθ.2))
  filter_upwards [hmem] with c' hc'
  refine RealConeModel.ext_cone_eucl (fun a => ?_) fun j => ?_
  · simp [flatten]
  · cases j with
    | inl i => simp [flatten]
    | inr k =>
      fin_cases k
      · change c' (.r b) * Real.cos ((β b).beta * c' (.θ b)) =
            (develop (β b).beta (c'.toModel.cone b)).re
        rw [PolarPoint.cone_toModel, develop_polarMap_re hc'.1 hc'.2]
      · change c' (.r b) * Real.sin ((β b).beta * c' (.θ b)) =
            (develop (β b).beta (c'.toModel.cone b)).im
        rw [PolarPoint.cone_toModel, develop_polarMap_im hc'.1 hc'.2]

lemma arg_mem_Ioo_of_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    Complex.arg w ∈ Set.Ioo (-Real.pi) Real.pi := by
  refine ⟨Complex.neg_pi_lt_arg w, ?_⟩
  have hle : Complex.arg w ≤ Real.pi := Complex.arg_le_pi w
  have hne := Complex.slitPlane_arg_ne_pi hw
  exact lt_of_le_of_ne hle hne

lemma polarFlattenMap_polarOf (β : κ → ConeAngle) (b : κ) (y : RealConeModel κ ι)
    (hy : y ∈ regularModel κ ι) (hs : y.cone b ∈ Complex.slitPlane) :
    polarFlattenMap β b (polarOf y) = polarOf (flatten β b y) := by
  have hyb : y.cone b ≠ 0 := hy b
  have hr : 0 < (polarOf y) (.r b) := polarOf_r_pos (fun a => hy a) b
  have hθ : (polarOf y) (.θ b) ∈ Set.Ioo (-Real.pi) Real.pi :=
    arg_mem_Ioo_of_slitPlane hs
  have hcone : y.cone b = polarMap ((polarOf y) (.r b), (polarOf y) (.θ b)) := by
    have h := congrArg (fun z : RealConeModel κ ι => z.cone b) (polarOf_toModel y).symm
    rw [h, PolarPoint.cone_toModel]
  funext q
  cases q with
  | r a => simp [polarFlattenMap, polarOf, flatten]
  | θ a => simp [polarFlattenMap, polarOf, flatten]
  | s j =>
    cases j with
    | inl i => simp [polarFlattenMap, polarOf, flatten, RealConeModel.eucl, RealConeModel.ofCones]
    | inr k =>
      fin_cases k
      · simp [polarFlattenMap, polarOf, flatten, RealConeModel.eucl, RealConeModel.ofCones]
        rw [hcone, norm_polarMap_of_nonneg (x := ((polarOf y) (.r b), (polarOf y) (.θ b))) hr.le,
          arg_polarMap_eq hr hθ, develop_polarMap_re hr hθ]
      · simp [polarFlattenMap, polarOf, flatten, RealConeModel.eucl, RealConeModel.ofCones]
        rw [hcone, norm_polarMap_of_nonneg (x := ((polarOf y) (.r b), (polarOf y) (.θ b))) hr.le,
          arg_polarMap_eq hr hθ, develop_polarMap_im hr hθ]



lemma pd_s_apply_eq {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {u : RealConeModel κ ι → ℝ} {c : PolarPoint κ ι}
    (hu : ContDiffAt ℝ 2 u c.toModel) (i : ι) :
    pd (.s i) (fun c' : PolarPoint κ ι => u c'.toModel) c =
      fderiv ℝ u c.toModel (EuclideanSpace.single (Sum.inr i) 1) := by
  simp only [pd]
  simp_rw [toModel_update_s]
  have hγ : HasDerivAt
      (fun t : ℝ => c.toModel + (t - c (.s i)) •
        (EuclideanSpace.single (Sum.inr i) 1 : RealConeModel κ ι))
      (EuclideanSpace.single (Sum.inr i) 1) (c (.s i)) := by
    simpa using (((hasDerivAt_id (c (.s i))).sub_const (c (.s i))).smul_const
      (EuclideanSpace.single (Sum.inr i) 1 : RealConeModel κ ι)).const_add c.toModel
  exact ((hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    (c (.s i)) hγ (by simp)).deriv

lemma eval_flatten_of_polar (β : κ → ConeAngle) (b : κ) (D : D2Op β ι)
    (m : Fin 3 → ℝ → ℝ)
    (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
    (m₁ : Fin 2 → ℝ → ℝ)
    (hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ) (c : PolarPoint κ ι),
      (∀ a, 0 < c (.r a)) →
      ContDiffAt ℝ 2 V (polarFlattenMap β b c) →
      D.apply (fun c' => V (polarFlattenMap β b c')) c =
        (∑ j, m j (c (.θ b)) * (D' j).apply V (polarFlattenMap β b c)) +
        (c (.r b))⁻¹ * ∑ i, m₁ i (c (.θ b)) *
          pd (.s (Sum.inr i)) V (polarFlattenMap β b c)) :
    ∀ (U : RealConeModel κ ι → ℝ)
      (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
      (y : RealConeModel κ ι), y ∈ regularModel κ ι → y.cone b ∈ Complex.slitPlane →
      ContDiffAt ℝ 2 U' (flatten β b y) → U =ᶠ[𝓝 y] (fun z => U' (flatten β b z)) →
      D.eval U y = ∑ j, m j (y.cone b).arg * (D' j).eval U' (flatten β b y) +
        ‖y.cone b‖⁻¹ * ∑ i, m₁ i (y.cone b).arg *
          fderiv ℝ U' (flatten β b y) (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) := by
  intro U U' y hy hs hU' hU
  let c := polarOf y
  let z := flatten β b y
  let V := fun c' : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) => U' c'.toModel
  have hr : 0 < c (.r b) := polarOf_r_pos (fun a => hy a) b
  have hθ : c (.θ b) ∈ Set.Ioo (-Real.pi) Real.pi := arg_mem_Ioo_of_slitPlane hs
  have hc : polarFlattenMap β b c = polarOf z := polarFlattenMap_polarOf β b y hy hs
  have hU'z : ContDiffAt ℝ 2 U' (polarOf z).toModel := by
    rwa [polarOf_toModel]
  have hV : ContDiffAt ℝ 2 V (polarFlattenMap β b c) := by
    rw [hc]
    have hcomp := ContDiffAt.comp (polarOf z) hU'z
      (PolarPoint.contDiff_toModel (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2)).contDiffAt
    simpa [V, Function.comp_def] using hcomp
  have hU'φ : ContDiffAt ℝ 2 U' (polarFlattenMap β b c).toModel := by
    rw [hc, polarOf_toModel]
    exact hU'
  have htend : Tendsto (fun c' : PolarPoint κ ι => c'.toModel) (𝓝 c) (𝓝 y) := by
    have hcont : ContinuousAt (fun c' : PolarPoint κ ι => c'.toModel) c :=
      (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := (0 : WithTop ℕ∞))).continuous.continuousAt
    have hcont' := hcont.tendsto
    change Tendsto (fun c' : PolarPoint κ ι => c'.toModel) (𝓝 c) (𝓝 (c.toModel)) at hcont'
    rwa [show c.toModel = y from polarOf_toModel y] at hcont'
  have hU_polar : ∀ᶠ c' in 𝓝 c, U c'.toModel = U' (flatten β b c'.toModel) :=
    htend.eventually hU
  have hlocal := toModel_polarFlattenMap_eventually β b c hr hθ
  have hWCmp : (fun c' : PolarPoint κ ι => U c'.toModel) =ᶠ[𝓝 c]
      (fun c' => V (polarFlattenMap β b c')) := by
    filter_upwards [hU_polar, hlocal] with c' hUc' hloc
    dsimp [V]
    rw [hloc]
    exact hUc'
  have hpd (i : Fin 2) :
      pd (.s (Sum.inr i)) V (polarFlattenMap β b c) =
        fderiv ℝ U' z (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) := by
    change pd (.s (Sum.inr i)) (fun c' : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      U' c'.toModel) (polarFlattenMap β b c) = _
    rw [pd_s_apply_eq hU'φ, hc, polarOf_toModel]
  change D.apply (fun c' : PolarPoint κ ι => U c'.toModel) c =
    (∑ j, m j (c (.θ b)) * (D' j).apply V (polarOf z)) +
      (c (.r b))⁻¹ * ∑ i, m₁ i (c (.θ b)) *
        fderiv ℝ U' z (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)
  rw [D2Op.apply_congr hWCmp D, hpol V c (fun a => polarOf_r_pos (fun a => hy a) a) hV, ← hc]
  simp_rw [hpd]

def FlattenWitness (β : κ → ConeAngle) (b : κ) (D : D2Op β ι)
    (m : Fin 3 → ℝ → ℝ)
    (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
    (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ) : Prop :=
  (∀ j, Differentiable ℝ (m j) ∧ ∀ t, |m j t| ≤ M ∧ |deriv (m j) t| ≤ M) ∧
  (∀ j, Differentiable ℝ (m₁ j) ∧ ∀ t, |m₁ j t| ≤ M ∧ |deriv (m₁ j) t| ≤ M) ∧
  ∀ (U : RealConeModel κ ι → ℝ)
    (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
    (y : RealConeModel κ ι), y ∈ regularModel κ ι → y.cone b ∈ Complex.slitPlane →
    ContDiffAt ℝ 2 U' (flatten β b y) → U =ᶠ[𝓝 y] (fun z => U' (flatten β b z)) →
    D.eval U y = ∑ j, m j (y.cone b).arg * (D' j).eval U' (flatten β b y) +
      ‖y.cone b‖⁻¹ * ∑ i, m₁ i (y.cone b).arg *
        fderiv ℝ U' (flatten β b y) (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)

lemma pack_eval_flatten (β : κ → ConeAngle) (b : κ) (D : D2Op β ι)
    (m : Fin 3 → ℝ → ℝ)
    (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
    (m₁ : Fin 2 → ℝ → ℝ)
    (hm : ∀ j, SB (β b).beta (m j)) (hm₁ : ∀ j, SB (β b).beta (m₁ j))
    (hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ) (c : PolarPoint κ ι),
      (∀ a, 0 < c (.r a)) → ContDiffAt ℝ 2 V (polarFlattenMap β b c) →
      D.apply (fun c' => V (polarFlattenMap β b c')) c =
        (∑ j, m j (c (.θ b)) * (D' j).apply V (polarFlattenMap β b c)) +
        (c (.r b))⁻¹ * ∑ i, m₁ i (c (.θ b)) *
          pd (.s (Sum.inr i)) V (polarFlattenMap β b c)) :
    ∃ (m : Fin 3 → ℝ → ℝ)
      (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ), FlattenWitness β b D m D' m₁ M := by
  obtain ⟨hdm, hdm₁, M, hM0, hbm, hbm₁⟩ := SB_common_bounds hm hm₁
  refine ⟨m, D', m₁, M, ?_, ?_, ?_⟩
  · intro j
    exact ⟨hdm j, fun t => hbm j t⟩
  · intro j
    exact ⟨hdm₁ j, fun t => hbm₁ j t⟩
  · exact eval_flatten_of_polar β b D m D' m₁ hpol

syntax "sb_trig" : tactic
macro_rules
  | `(tactic| sb_trig) => `(tactic|
      first
      | exact SB_const _ _
      | exact SB_sin _
      | exact SB_cos _
      | apply SB_add <;> sb_trig
      | apply SB_neg <;> sb_trig
      | apply SB_sub <;> sb_trig
      | apply SB_mul <;> sb_trig
      | apply SB_const_mul <;> sb_trig
      | apply SB_pow_two <;> sb_trig)

lemma eval_flatten_ss (β : κ → ConeAngle) (b : κ) (i j : ι) :
    ∃ (m : Fin 3 → ℝ → ℝ)
      (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ), FlattenWitness β b (.ss i j) m D' m₁ M := by
  let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
    .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
  let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
  let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
    ![.ss (Sum.inl i) (Sum.inl j), Z, Z]
  let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
  apply pack_eval_flatten β b (.ss i j) m D' m₁
  · intro k
    fin_cases k <;> simp [m] <;> sb_trig
  · intro k
    fin_cases k <;> simp [m₁] <;> sb_trig
  · intro V c hr hV
    simpa [m, D', m₁, Z, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
      (pd_pd_comp_Φ_s_s_other (β := β) (b := b) hV i j)

lemma eval_flatten_rs (β : κ → ConeAngle) (b : κ) (a : κ) (i : ι) :
    ∃ (m : Fin 3 → ℝ → ℝ)
      (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ), FlattenWitness β b (.rs a i) m D' m₁ M := by
  by_cases hab : a = b
  · subst a
    let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let m : Fin 3 → ℝ → ℝ :=
      ![fun t => Real.cos ((β b).beta * t), fun t => Real.sin ((β b).beta * t), fun _ => 0]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.ss (Sum.inr (0 : Fin 2)) (Sum.inl i),
        .ss (Sum.inr (1 : Fin 2)) (Sum.inl i), Z]
    let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
    apply pack_eval_flatten β b (.rs b i) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simpa [m, D', m₁, Z, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
        (pd_pd_comp_Φ_r_b_s (β := β) (b := b) hV i)
  · let a' : {a : κ // a ≠ b} := ⟨a, hab⟩
    let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.rs a' (Sum.inl i), Z, Z]
    let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
    apply pack_eval_flatten β b (.rs a i) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simpa [m, D', m₁, Z, a', D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
        (pd_pd_comp_Φ_r_s_other (β := β) (b := b) hV hab i)

lemma eval_flatten_θs (β : κ → ConeAngle) (b : κ) (a : κ) (i : ι) :
    ∃ (m : Fin 3 → ℝ → ℝ)
      (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ), FlattenWitness β b (.θs a i) m D' m₁ M := by
  by_cases hab : a = b
  · subst a
    let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let m : Fin 3 → ℝ → ℝ :=
      ![fun t => -(β b).beta * Real.sin ((β b).beta * t),
        fun t => (β b).beta * Real.cos ((β b).beta * t), fun _ => 0]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.ss (Sum.inr (0 : Fin 2)) (Sum.inl i),
        .ss (Sum.inr (1 : Fin 2)) (Sum.inl i), Z]
    let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
    apply pack_eval_flatten β b (.θs b i) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simp [m, D', m₁, Z, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two]
      rw [pd_pd_comp_Φ_θ_b_s hV]
      field_simp [ne_of_gt (hr b)]
      <;> ring
  · let a' : {a : κ // a ≠ b} := ⟨a, hab⟩
    let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.θs a' (Sum.inl i), Z, Z]
    let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
    apply pack_eval_flatten β b (.θs a i) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simpa [m, D', m₁, Z, a', D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
        (congrArg (fun x : ℝ => (c (.r a))⁻¹ * x)
          (pd_pd_comp_Φ_θ_s_other (β := β) (b := b) hV hab i))

lemma eval_flatten_rr (β : κ → ConeAngle) (b : κ) (a a' : κ) (hab : a ≠ a') :
    ∃ (m : Fin 3 → ℝ → ℝ)
      (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ), FlattenWitness β b (.rr a a' hab) m D' m₁ M := by
  by_cases ha : a = b
  · subst a
    have ha' : a' ≠ b := Ne.symm hab
    let a₁ : {a : κ // a ≠ b} := ⟨a', ha'⟩
    let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let m : Fin 3 → ℝ → ℝ :=
      ![fun t => Real.cos ((β b).beta * t), fun t => Real.sin ((β b).beta * t), fun _ => 0]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.rs a₁ (Sum.inr (0 : Fin 2)), .rs a₁ (Sum.inr (1 : Fin 2)), Z]
    let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
    apply pack_eval_flatten β b (.rr b a' hab) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simpa [m, D', m₁, Z, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
        (pd_pd_comp_Φ_r_b_r_other (β := β) (b := b) hV ha')
  · by_cases ha' : a' = b
    · subst a'
      let a₁ : {a : κ // a ≠ b} := ⟨a, ha⟩
      let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
      let m : Fin 3 → ℝ → ℝ :=
        ![fun t => Real.cos ((β b).beta * t), fun t => Real.sin ((β b).beta * t), fun _ => 0]
      let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        ![.rs a₁ (Sum.inr (0 : Fin 2)), .rs a₁ (Sum.inr (1 : Fin 2)), Z]
      let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
      apply pack_eval_flatten β b (.rr a b hab) m D' m₁
      · intro k
        fin_cases k <;> simp [m] <;> sb_trig
      · intro k
        fin_cases k <;> simp [m₁] <;> sb_trig
      · intro V c hr hV
        simpa [m, D', m₁, Z, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
          (pd_pd_comp_Φ_r_other_r_b (β := β) (b := b) hV ha)
    · let a₁ : {a : κ // a ≠ b} := ⟨a, ha⟩
      let a₂ : {a : κ // a ≠ b} := ⟨a', ha'⟩
      have hab' : a₁ ≠ a₂ := by
        intro h
        apply hab
        exact congrArg Subtype.val h
      let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
      let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
      let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        ![.rr a₁ a₂ hab', Z, Z]
      let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
      apply pack_eval_flatten β b (.rr a a' hab) m D' m₁
      · intro k
        fin_cases k <;> simp [m] <;> sb_trig
      · intro k
        fin_cases k <;> simp [m₁] <;> sb_trig
      · intro V c hr hV
        simpa [m, D', m₁, Z, a₁, a₂, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
          (pd_pd_comp_Φ_r_r_other (β := β) (b := b) hV ha ha')

lemma eval_flatten_θθ (β : κ → ConeAngle) (b : κ) (a a' : κ) (hab : a ≠ a') :
    ∃ (m : Fin 3 → ℝ → ℝ)
      (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ), FlattenWitness β b (.θθ a a' hab) m D' m₁ M := by
  by_cases ha : a = b
  · subst a
    have ha' : a' ≠ b := Ne.symm hab
    let a₁ : {a : κ // a ≠ b} := ⟨a', ha'⟩
    let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let m : Fin 3 → ℝ → ℝ :=
      ![fun t => -(β b).beta * Real.sin ((β b).beta * t),
        fun t => (β b).beta * Real.cos ((β b).beta * t), fun _ => 0]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.θs a₁ (Sum.inr (0 : Fin 2)), .θs a₁ (Sum.inr (1 : Fin 2)), Z]
    let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
    apply pack_eval_flatten β b (.θθ b a' hab) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simp [m, D', m₁, Z, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two]
      rw [pd_pd_comp_Φ_θ_b_θ_other hV ha']
      field_simp [ne_of_gt (hr b), ne_of_gt (hr a')]
      <;> ring
  · by_cases ha' : a' = b
    · subst a'
      let a₁ : {a : κ // a ≠ b} := ⟨a, ha⟩
      let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
      let m : Fin 3 → ℝ → ℝ :=
        ![fun t => -(β b).beta * Real.sin ((β b).beta * t),
          fun t => (β b).beta * Real.cos ((β b).beta * t), fun _ => 0]
      let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        ![.θs a₁ (Sum.inr (0 : Fin 2)), .θs a₁ (Sum.inr (1 : Fin 2)), Z]
      let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
      apply pack_eval_flatten β b (.θθ a b hab) m D' m₁
      · intro k
        fin_cases k <;> simp [m] <;> sb_trig
      · intro k
        fin_cases k <;> simp [m₁] <;> sb_trig
      · intro V c hr hV
        simp [m, D', m₁, Z, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two]
        rw [pd_pd_comp_Φ_θ_other_θ_b hV ha]
        field_simp [ne_of_gt (hr a), ne_of_gt (hr b)]
        <;> ring
    · let a₁ : {a : κ // a ≠ b} := ⟨a, ha⟩
      let a₂ : {a : κ // a ≠ b} := ⟨a', ha'⟩
      have hab' : a₁ ≠ a₂ := by
        intro h
        apply hab
        exact congrArg Subtype.val h
      let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
      let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
      let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        ![.θθ a₁ a₂ hab', Z, Z]
      let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
      apply pack_eval_flatten β b (.θθ a a' hab) m D' m₁
      · intro k
        fin_cases k <;> simp [m] <;> sb_trig
      · intro k
        fin_cases k <;> simp [m₁] <;> sb_trig
      · intro V c hr hV
        simpa [m, D', m₁, Z, a₁, a₂, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
          (congrArg (fun x : ℝ => (c (.r a) * c (.r a'))⁻¹ * x)
            (pd_pd_comp_Φ_θ_θ_other (β := β) (b := b) hV ha ha'))

lemma eval_flatten_rθ (β : κ → ConeAngle) (b : κ) (a a' : κ) (hab : a ≠ a') :
    ∃ (m : Fin 3 → ℝ → ℝ)
      (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ), FlattenWitness β b (.rθ a a' hab) m D' m₁ M := by
  by_cases ha : a = b
  · subst a
    have ha' : a' ≠ b := Ne.symm hab
    let a₁ : {a : κ // a ≠ b} := ⟨a', ha'⟩
    let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let m : Fin 3 → ℝ → ℝ :=
      ![fun t => Real.cos ((β b).beta * t), fun t => Real.sin ((β b).beta * t), fun _ => 0]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.θs a₁ (Sum.inr (0 : Fin 2)), .θs a₁ (Sum.inr (1 : Fin 2)), Z]
    let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
    apply pack_eval_flatten β b (.rθ b a' hab) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simp [m, D', m₁, Z, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two]
      rw [pd_pd_comp_Φ_r_b_θ_other hV ha']
      ring
  · by_cases ha' : a' = b
    · subst a'
      let a₁ : {a : κ // a ≠ b} := ⟨a, ha⟩
      let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
      let m : Fin 3 → ℝ → ℝ :=
        ![fun t => -(β b).beta * Real.sin ((β b).beta * t),
          fun t => (β b).beta * Real.cos ((β b).beta * t), fun _ => 0]
      let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        ![.rs a₁ (Sum.inr (0 : Fin 2)), .rs a₁ (Sum.inr (1 : Fin 2)), Z]
      let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
      apply pack_eval_flatten β b (.rθ a b hab) m D' m₁
      · intro k
        fin_cases k <;> simp [m] <;> sb_trig
      · intro k
        fin_cases k <;> simp [m₁] <;> sb_trig
      · intro V c hr hV
        simp [m, D', m₁, Z, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two]
        rw [pd_pd_comp_Φ_r_other_θ_b hV ha]
        field_simp [ne_of_gt (hr b)]
        <;> ring
    · let a₁ : {a : κ // a ≠ b} := ⟨a, ha⟩
      let a₂ : {a : κ // a ≠ b} := ⟨a', ha'⟩
      have hab' : a₁ ≠ a₂ := by
        intro h
        apply hab
        exact congrArg Subtype.val h
      let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
      let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
      let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        ![.rθ a₁ a₂ hab', Z, Z]
      let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
      apply pack_eval_flatten β b (.rθ a a' hab) m D' m₁
      · intro k
        fin_cases k <;> simp [m] <;> sb_trig
      · intro k
        fin_cases k <;> simp [m₁] <;> sb_trig
      · intro V c hr hV
        simpa [m, D', m₁, Z, a₁, a₂, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
          (congrArg (fun x : ℝ => (c (.r a'))⁻¹ * x)
            (pd_pd_comp_Φ_r_θ_other (β := β) (b := b) hV ha ha'))

lemma eval_flatten_lap (β : κ → ConeAngle) (b : κ) (a : κ) :
    ∃ (m : Fin 3 → ℝ → ℝ)
      (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ), FlattenWitness β b (.lap a) m D' m₁ M := by
  by_cases ha : a = b
  · subst a
    let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 1, fun _ => 0]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2)),
        .ss (Sum.inr (1 : Fin 2)) (Sum.inr (1 : Fin 2)), Z]
    let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
    apply pack_eval_flatten β b (.lap b) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simp [m, D', m₁, Z, D2Op.apply, coneLaplacian, Fin.sum_univ_three, Fin.sum_univ_two]
      rw [pd_pd_comp_Φ_r_b_r_b hV,
        pd_comp_Φ_r_b (hV.differentiableAt (by norm_num)),
        pd_pd_comp_Φ_θ_b_θ_b hV]
      have hβ := (β b).pos
      have htrig := Real.cos_sq_add_sin_sq ((β b).beta * c (.θ b))
      field_simp [ne_of_gt (hr b), ne_of_gt hβ]
      ring_nf at htrig ⊢
      linear_combination
        ((pd (.s (Sum.inr (0 : Fin 2))) (pd (.s (Sum.inr (0 : Fin 2))) V)
              (polarFlattenMap β b c) +
            pd (.s (Sum.inr (1 : Fin 2))) (pd (.s (Sum.inr (1 : Fin 2))) V)
              (polarFlattenMap β b c)) * c (.r b)) * htrig
  · let a₁ : {a : κ // a ≠ b} := ⟨a, ha⟩
    let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.lap a₁, Z, Z]
    let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
    apply pack_eval_flatten β b (.lap a) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simp [m, D', m₁, Z, a₁, D2Op.apply, coneLaplacian, Fin.sum_univ_three, Fin.sum_univ_two]
      rw [pd_pd_comp_Φ_r_r_other hV ha ha,
        pd_pd_comp_Φ_θ_θ_other hV ha ha,
        pd_comp_Φ_r_ne (hV.differentiableAt (by norm_num)) ha]

lemma eval_flatten_rrPure (β : κ → ConeAngle) (b : κ) (a : κ)
    (h : (β a).beta < 1 / 2) :
    ∃ (m : Fin 3 → ℝ → ℝ)
      (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ), FlattenWitness β b (.rrPure a h) m D' m₁ M := by
  by_cases ha : a = b
  · subst a
    let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let m : Fin 3 → ℝ → ℝ :=
      ![fun t => Real.cos ((β b).beta * t) ^ 2,
        fun t => 2 * (Real.sin ((β b).beta * t) * Real.cos ((β b).beta * t)),
        fun t => Real.sin ((β b).beta * t) ^ 2]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2)),
        .ss (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)),
        .ss (Sum.inr (1 : Fin 2)) (Sum.inr (1 : Fin 2))]
    let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
    apply pack_eval_flatten β b (.rrPure b h) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simpa [m, D', m₁, Z, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
        (pd_pd_comp_Φ_r_b_r_b (β := β) (b := b) hV)
  · let a₁ : {a : κ // a ≠ b} := ⟨a, ha⟩
    have h' : ((fun a : {a : κ // a ≠ b} => β a.1) a₁).beta < 1 / 2 := by
      simpa [a₁] using h
    let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.rrPure a₁ h', Z, Z]
    let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
    apply pack_eval_flatten β b (.rrPure a h) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simpa [m, D', m₁, Z, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
        (pd_pd_comp_Φ_r_r_other (β := β) (b := b) hV ha ha)

lemma eval_flatten_θθPure (β : κ → ConeAngle) (b : κ) (a : κ)
    (h : (β a).beta < 1 / 2) :
    ∃ (m : Fin 3 → ℝ → ℝ)
      (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ), FlattenWitness β b (.θθPure a h) m D' m₁ M := by
  by_cases ha : a = b
  · subst a
    let m : Fin 3 → ℝ → ℝ :=
      ![fun t => (β b).beta ^ 2 * Real.sin ((β b).beta * t) ^ 2,
        fun t => -2 * (β b).beta ^ 2 *
          (Real.sin ((β b).beta * t) * Real.cos ((β b).beta * t)),
        fun t => (β b).beta ^ 2 * Real.cos ((β b).beta * t) ^ 2]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2)),
        .ss (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)),
        .ss (Sum.inr (1 : Fin 2)) (Sum.inr (1 : Fin 2))]
    let m₁ : Fin 2 → ℝ → ℝ :=
      ![fun t => -(β b).beta ^ 2 * Real.cos ((β b).beta * t),
        fun t => -(β b).beta ^ 2 * Real.sin ((β b).beta * t)]
    apply pack_eval_flatten β b (.θθPure b h) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simp [m, D', m₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two]
      rw [pd_pd_comp_Φ_θ_b_θ_b hV]
      field_simp [ne_of_gt (hr b)]
      <;> ring
  · let a₁ : {a : κ // a ≠ b} := ⟨a, ha⟩
    have h' : ((fun a : {a : κ // a ≠ b} => β a.1) a₁).beta < 1 / 2 := by
      simpa [a₁] using h
    let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.θθPure a₁ h', Z, Z]
    let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
    apply pack_eval_flatten β b (.θθPure a h) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simp [m, D', m₁, Z, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two,
        pd_pd_comp_Φ_θ_θ_other (β := β) (b := b) hV ha ha]

lemma eval_flatten_rθPure (β : κ → ConeAngle) (b : κ) (a : κ)
    (h : (β a).beta < 1 / 2) :
    ∃ (m : Fin 3 → ℝ → ℝ)
      (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ), FlattenWitness β b (.rθPure a h) m D' m₁ M := by
  by_cases ha : a = b
  · subst a
    let m : Fin 3 → ℝ → ℝ :=
      ![fun t => -(β b).beta *
          (Real.sin ((β b).beta * t) * Real.cos ((β b).beta * t)),
        fun t => (β b).beta *
          (Real.cos ((β b).beta * t) ^ 2 - Real.sin ((β b).beta * t) ^ 2),
        fun t => (β b).beta *
          (Real.sin ((β b).beta * t) * Real.cos ((β b).beta * t))]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2)),
        .ss (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)),
        .ss (Sum.inr (1 : Fin 2)) (Sum.inr (1 : Fin 2))]
    let m₁ : Fin 2 → ℝ → ℝ :=
      ![fun t => -(β b).beta * Real.sin ((β b).beta * t),
        fun t => (β b).beta * Real.cos ((β b).beta * t)]
    apply pack_eval_flatten β b (.rθPure b h) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simp [m, D', m₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two]
      rw [pd_pd_comp_Φ_r_b_θ_b hV]
      field_simp [ne_of_gt (hr b)]
      <;> ring
  · let a₁ : {a : κ // a ≠ b} := ⟨a, ha⟩
    have h' : ((fun a : {a : κ // a ≠ b} => β a.1) a₁).beta < 1 / 2 := by
      simpa [a₁] using h
    let Z : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      .ss (Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
    let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
      ![.rθPure a₁ h', Z, Z]
    let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
    apply pack_eval_flatten β b (.rθPure a h) m D' m₁
    · intro k
      fin_cases k <;> simp [m] <;> sb_trig
    · intro k
      fin_cases k <;> simp [m₁] <;> sb_trig
    · intro V c hr hV
      simp [m, D', m₁, Z, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two,
        pd_pd_comp_Φ_r_θ_other (β := β) (b := b) hV ha ha]

theorem eval_flatten_aux (β : κ → ConeAngle) (b : κ) (D : D2Op β ι) :
    ∃ (m : Fin 3 → ℝ → ℝ) (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ),
      (∀ j, Differentiable ℝ (m j) ∧ ∀ t, |m j t| ≤ M ∧ |deriv (m j) t| ≤ M) ∧
      (∀ j, Differentiable ℝ (m₁ j) ∧ ∀ t, |m₁ j t| ≤ M ∧ |deriv (m₁ j) t| ≤ M) ∧
      ∀ (U : RealConeModel κ ι → ℝ) (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
        (y : RealConeModel κ ι), y ∈ regularModel κ ι → y.cone b ∈ Complex.slitPlane →
        ContDiffAt ℝ 2 U' (flatten β b y) → U =ᶠ[𝓝 y] (fun z => U' (flatten β b z)) →
        D.eval U y = ∑ j, m j (y.cone b).arg * (D' j).eval U' (flatten β b y) +
          ‖y.cone b‖⁻¹ * ∑ i, m₁ i (y.cone b).arg *
            fderiv ℝ U' (flatten β b y) (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) := by
  cases D with
  | ss i j => exact eval_flatten_ss β b i j
  | rs a i => exact eval_flatten_rs β b a i
  | θs a i => exact eval_flatten_θs β b a i
  | rr a a' hab => exact eval_flatten_rr β b a a' hab
  | θθ a a' hab => exact eval_flatten_θθ β b a a' hab
  | rθ a a' hab => exact eval_flatten_rθ β b a a' hab
  | lap a => exact eval_flatten_lap β b a
  | rrPure a h => exact eval_flatten_rrPure β b a h
  | θθPure a h => exact eval_flatten_θθPure β b a h
  | rθPure a h => exact eval_flatten_rθPure β b a h


theorem eval_flatten (β : κ → ConeAngle) (b : κ) (D : D2Op β ι) :
    ∃ (m : Fin 3 → ℝ → ℝ) (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m₁ : Fin 2 → ℝ → ℝ) (M : ℝ),
      (∀ j, Differentiable ℝ (m j) ∧ ∀ t, |m j t| ≤ M ∧ |deriv (m j) t| ≤ M) ∧
      (∀ j, Differentiable ℝ (m₁ j) ∧ ∀ t, |m₁ j t| ≤ M ∧ |deriv (m₁ j) t| ≤ M) ∧
      ∀ (U : RealConeModel κ ι → ℝ) (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
        (y : RealConeModel κ ι), y ∈ regularModel κ ι → y.cone b ∈ Complex.slitPlane →
        ContDiffAt ℝ 2 U' (flatten β b y) → U =ᶠ[𝓝 y] (fun z => U' (flatten β b z)) →
        D.eval U y = ∑ j, m j (y.cone b).arg * (D' j).eval U' (flatten β b y) +
          ‖y.cone b‖⁻¹ * ∑ i, m₁ i (y.cone b).arg *
            fderiv ℝ U' (flatten β b y) (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) := eval_flatten_aux β b D

end ConicalKahler.Sobolev
