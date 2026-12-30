module

public import ConicalKahler.Schauder.Statement

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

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


variable (β : κ → ConeAngle) (b : κ)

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
      have hpair := flatten_eucl_pair_sq_le_norm_sq b (z - flatten β b p)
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


/-- The operators of `𝒟₂` after flattening the factor `b`. -/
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
            fderiv ℝ U' (flatten β b y) (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) := by sorry

end ConicalKahler.Sobolev
