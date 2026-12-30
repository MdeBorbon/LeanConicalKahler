module

public import ConicalKahler.Schauder.Main

/-!
Generalisation of `.ultramath/smyahvgtk/m6/Campanato.lean` (prior swarm member m6)
to an arbitrary finite-dimensional real inner-product space. All declaration names
are fresh `m7` names. The mathematical proof of the Euclidean Campanato--Morrey
theorem is reused; subsequent edits adapt its hypotheses to cone-ball estimates.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ENNReal

namespace ConicalKahler.Sobolev.M7Campanato

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "𝔼" => E

/-! ### Volume and averaged integrals on balls -/

lemma m7_volume_ball_real [Nontrivial E] {x : 𝔼} {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball x r)).toReal = r ^ (Module.finrank ℝ E) * (volume (Metric.ball (0 : 𝔼) 1)).toReal := by
  haveI : Nontrivial 𝔼 := inferInstance
  rw [Measure.addHaar_ball volume x hr.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le (Module.finrank ℝ E))]

lemma m7_volume_ball01_pos [Nontrivial E] : (0 : ℝ) < (volume (Metric.ball (0 : 𝔼) 1)).toReal := by
  have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : 𝔼) 1) :=
    Metric.measure_ball_pos volume (0 : 𝔼) one_pos
  have hfin : volume (Metric.ball (0 : 𝔼) 1) ≠ ⊤ := measure_ball_lt_top.ne
  exact ENNReal.toReal_pos hpos.ne' hfin

lemma m7_volume_ball_real_ne_zero [Nontrivial E] {x : 𝔼} {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball x r)).toReal ≠ 0 := by
  rw [m7_volume_ball_real hr]
  exact mul_ne_zero (pow_pos hr (Module.finrank ℝ E)).ne' (m7_volume_ball01_pos.ne')

lemma m7_volume_ball_real_pos [Nontrivial E] {x : 𝔼} {r : ℝ} (hr : 0 < r) :
    (0 : ℝ) < (volume (Metric.ball x r)).toReal := by
  rw [m7_volume_ball_real hr]
  exact mul_pos (pow_pos hr (Module.finrank ℝ E)) m7_volume_ball01_pos

/-- The scale-invariant `L²` norm on a set used in the Schauder development. -/
def m7ScaledNormSq (f : 𝔼 → ℝ) (B : Set 𝔼) (ρ : ℝ) : ℝ :=
  (ρ ^ (Module.finrank ℝ E))⁻¹ * ∫ z in B, f z ^ 2

/-- Mean of `g` over a set `s`. -/
def m7Avg (g : 𝔼 → ℝ) (s : Set 𝔼) : ℝ := ⨍ z in s, g z ∂volume

lemma m7ScaledNormSq_nonneg (f : 𝔼 → ℝ) (B : Set 𝔼) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ m7ScaledNormSq  f B ρ := by
  unfold m7ScaledNormSq
  refine mul_nonneg (inv_nonneg.mpr (pow_pos hρ (Module.finrank ℝ E)).le) ?_
  exact integral_nonneg fun z => sq_nonneg (f z)

lemma m7Avg_eq [Nontrivial E] (g : 𝔼 → ℝ) (x : 𝔼) (r : ℝ) :
    m7Avg  g (Metric.ball x r) =
      (volume (Metric.ball x r)).toReal⁻¹ * ∫ z in Metric.ball x r, g z := by
  unfold m7Avg
  rw [setAverage_eq, Measure.real_def, smul_eq_mul]

/-- Scaling identity: `scaledNormSq` equals `V_d` times the average of the square. -/
lemma m7_scaledNormSq_eq_mul_avgSq [Nontrivial E] (f : 𝔼 → ℝ) {x : 𝔼} {r : ℝ} (hr : 0 < r) :
    m7ScaledNormSq  f (Metric.ball x r) r =
      (volume (Metric.ball (0 : 𝔼) 1)).toReal *
        ⨍ z in Metric.ball x r, f z ^ 2 ∂volume := by
  unfold m7ScaledNormSq
  rw [setAverage_eq, Measure.real_def, smul_eq_mul, m7_volume_ball_real  hr]
  have hrd : r ^ (Module.finrank ℝ E) ≠ 0 := pow_ne_zero _ hr.ne'
  have hV : (volume (Metric.ball (0 : 𝔼) 1)).toReal ≠ 0 := m7_volume_ball01_pos.ne'
  field_simp [hrd, hV]

lemma m7_integrable_sq_sub_const [Nontrivial E] {g : 𝔼 → ℝ} {x : 𝔼} {r : ℝ}
    (hg : IntegrableOn g (Metric.ball x r) volume)
    (hg2 : IntegrableOn (fun z => g z ^ 2) (Metric.ball x r) volume) (t : ℝ) :
    IntegrableOn (fun z => (g z - t) ^ 2) (Metric.ball x r) volume := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hfun : (fun z => (g z - t) ^ 2) =
      (fun z => g z ^ 2 + (-(2 * t)) * g z) + (fun _ : 𝔼 => t ^ 2) := by
    funext z
    simp only [Pi.add_apply]
    ring
  rw [hfun]
  exact (hg2.add (hg.const_mul (-(2 * t)))).add (integrable_const _)

/-- Cauchy–Schwarz for the mean value: `(⨍ g)^2 ≤ ⨍ g^2`. -/
lemma m7_sq_avg_le [Nontrivial E] {g : 𝔼 → ℝ} {x : 𝔼} {r : ℝ} (hr : 0 < r)
    (hg : IntegrableOn g (Metric.ball x r) volume)
    (hg2 : IntegrableOn (fun z => g z ^ 2) (Metric.ball x r) volume) :
    (m7Avg  g (Metric.ball x r)) ^ 2 ≤
      ⨍ z in Metric.ball x r, g z ^ 2 ∂volume := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hvol_pos : 0 < (volume (Metric.ball x r)).toReal := m7_volume_ball_real_pos hr
  have hvol_ne : (volume (Metric.ball x r)).toReal ≠ 0 := hvol_pos.ne'
  have hkey : ∀ t : ℝ, 2 * t * ∫ z in Metric.ball x r, g z ≤
      t ^ 2 * (volume (Metric.ball x r)).toReal + ∫ z in Metric.ball x r, g z ^ 2 := by
    intro t
    have hnonneg : 0 ≤ ∫ z in Metric.ball x r, (g z - t) ^ 2 :=
      integral_nonneg fun z => sq_nonneg _
    have hint1 : IntegrableOn (fun z => g z ^ 2 + (-(2 * t)) * g z) (Metric.ball x r) volume :=
      hg2.add (hg.const_mul (-(2 * t)))
    have hintc : IntegrableOn (fun _ : 𝔼 => t ^ 2) (Metric.ball x r) volume :=
      integrable_const (t ^ 2)
    have hcongr : ∫ z in Metric.ball x r, (g z - t) ^ 2 =
        ∫ z in Metric.ball x r, ((g z ^ 2 + (-(2 * t)) * g z) + t ^ 2) := by
      refine setIntegral_congr_fun measurableSet_ball (fun z _ => ?_)
      ring
    have hexp : ∫ z in Metric.ball x r, ((g z ^ 2 + (-(2 * t)) * g z) + t ^ 2) =
        (∫ z in Metric.ball x r, (g z ^ 2 + (-(2 * t)) * g z)) +
          ∫ z in Metric.ball x r, (t ^ 2) :=
      integral_add hint1 hintc
    have hexp1 : ∫ z in Metric.ball x r, (g z ^ 2 + (-(2 * t)) * g z) =
        (∫ z in Metric.ball x r, g z ^ 2) + ∫ z in Metric.ball x r, (-(2 * t)) * g z :=
      integral_add hg2 (hg.const_mul (-(2 * t)))
    have hexp2 : ∫ z in Metric.ball x r, (-(2 * t)) * g z =
        (-(2 * t)) * ∫ z in Metric.ball x r, g z := integral_const_mul _ _
    have hexpc : ∫ z in Metric.ball x r, (t ^ 2) =
        (volume (Metric.ball x r)).toReal * t ^ 2 := by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
    rw [hcongr, hexp, hexp1, hexp2, hexpc] at hnonneg
    linarith
  set t : ℝ := (volume (Metric.ball x r)).toReal⁻¹ * ∫ z in Metric.ball x r, g z with htdef
  have h := hkey t
  have hmul : t ^ 2 * (volume (Metric.ball x r)).toReal =
      (volume (Metric.ball x r)).toReal⁻¹ * (∫ z in Metric.ball x r, g z) ^ 2 := by
    rw [htdef]
    field_simp [hvol_ne]
  have h2 : 2 * t * ∫ z in Metric.ball x r, g z =
      2 * ((volume (Metric.ball x r)).toReal⁻¹ * (∫ z in Metric.ball x r, g z) ^ 2) := by
    rw [htdef]; ring
  have hfinal : (volume (Metric.ball x r)).toReal⁻¹ * (∫ z in Metric.ball x r, g z) ^ 2 ≤
      ∫ z in Metric.ball x r, g z ^ 2 := by
    rw [hmul, h2] at h
    linarith
  calc (m7Avg  g (Metric.ball x r)) ^ 2
      = ((volume (Metric.ball x r)).toReal⁻¹ * ∫ z in Metric.ball x r, g z) ^ 2 := by
        rw [m7Avg_eq]
    _ = (volume (Metric.ball x r)).toReal⁻¹ *
          ((volume (Metric.ball x r)).toReal⁻¹ * (∫ z in Metric.ball x r, g z) ^ 2) := by
        field_simp [hvol_ne]
    _ ≤ (volume (Metric.ball x r)).toReal⁻¹ * ∫ z in Metric.ball x r, g z ^ 2 :=
        mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr hvol_pos.le)
    _ = ⨍ z in Metric.ball x r, g z ^ 2 ∂volume := by
        rw [setAverage_eq, Measure.real_def, smul_eq_mul]

/-- The mean minimises the quadratic error: for any `c`, `∫ (g - mean)² ≤ ∫ (g - c)²`. -/
lemma m7_integral_sq_sub_avg_le [Nontrivial E] {g : 𝔼 → ℝ} {x : 𝔼} {r : ℝ} (hr : 0 < r)
    (hg : IntegrableOn g (Metric.ball x r) volume)
    (hg2 : IntegrableOn (fun z => g z ^ 2) (Metric.ball x r) volume) (c : ℝ) :
    ∫ z in Metric.ball x r, (g z - m7Avg  g (Metric.ball x r)) ^ 2 ≤
      ∫ z in Metric.ball x r, (g z - c) ^ 2 := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  set m : ℝ := m7Avg  g (Metric.ball x r) with hmdef
  have hvol_pos : 0 < (volume (Metric.ball x r)).toReal := m7_volume_ball_real_pos hr
  have hvol_ne : (volume (Metric.ball x r)).toReal ≠ 0 := hvol_pos.ne'
  have hint_constm : IntegrableOn (fun _ : 𝔼 => m) (Metric.ball x r) volume :=
    integrable_const m
  have hzero : ∫ z in Metric.ball x r, (g z - m) = 0 := by
    rw [integral_sub hg hint_constm, integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul]
    have hmul : volume.real (Metric.ball x r) * m = ∫ z in Metric.ball x r, g z := by
      rw [hmdef, m7Avg_eq, Measure.real_def]
      field_simp [hvol_ne]
    rw [hmul, sub_self]
  have hint_gm : IntegrableOn (fun z => g z - m) (Metric.ball x r) volume :=
    hg.sub hint_constm
  have hint_gm2 : IntegrableOn (fun z => (g z - m) ^ 2) (Metric.ball x r) volume :=
    m7_integrable_sq_sub_const hg hg2 m
  have hint_mc : IntegrableOn (fun z => (2 * (m - c)) * (g z - m)) (Metric.ball x r) volume :=
    hint_gm.const_mul (2 * (m - c))
  have hint_c2 : IntegrableOn (fun _ : 𝔼 => (m - c) ^ 2) (Metric.ball x r) volume :=
    integrable_const _
  have hcongr : ∫ z in Metric.ball x r, (g z - c) ^ 2 =
      ∫ z in Metric.ball x r, ((g z - m) ^ 2 + (2 * (m - c)) * (g z - m) + (m - c) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_ball (fun z _ => ?_)
    ring
  have step1 : ∫ z in Metric.ball x r, ((g z - m) ^ 2 + (2 * (m - c)) * (g z - m) +
        (m - c) ^ 2) =
      (∫ z in Metric.ball x r, ((g z - m) ^ 2 + (2 * (m - c)) * (g z - m))) +
        ∫ z in Metric.ball x r, ((m - c) ^ 2) :=
    integral_add (hint_gm2.add hint_mc) hint_c2
  have step2a : ∫ z in Metric.ball x r, ((g z - m) ^ 2 + (2 * (m - c)) * (g z - m)) =
      (∫ z in Metric.ball x r, (g z - m) ^ 2) +
        ∫ z in Metric.ball x r, (2 * (m - c)) * (g z - m) :=
    integral_add hint_gm2 hint_mc
  have step2b : ∫ z in Metric.ball x r, (2 * (m - c)) * (g z - m) =
      (2 * (m - c)) * ∫ z in Metric.ball x r, (g z - m) := integral_const_mul _ _
  have step3 : ∫ z in Metric.ball x r, ((m - c) ^ 2) =
      (m - c) ^ 2 * (volume (Metric.ball x r)).toReal := by
    rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
  rw [hcongr, step1, step2a, step2b, step3, hzero]
  simp only [mul_zero, add_zero]
  have hnn : 0 ≤ (m - c) ^ 2 * (volume (Metric.ball x r)).toReal :=
    mul_nonneg (sq_nonneg _) hvol_pos.le
  linarith

/-- The same inequality in terms of averages. -/
lemma m7_avg_sq_sub_avg_le [Nontrivial E] {g : 𝔼 → ℝ} {x : 𝔼} {r : ℝ} (hr : 0 < r)
    (hg : IntegrableOn g (Metric.ball x r) volume)
    (hg2 : IntegrableOn (fun z => g z ^ 2) (Metric.ball x r) volume) (c : ℝ) :
    ⨍ z in Metric.ball x r, (g z - m7Avg  g (Metric.ball x r)) ^ 2 ∂volume ≤
      ⨍ z in Metric.ball x r, (g z - c) ^ 2 ∂volume := by
  have hvol_pos : 0 < (volume (Metric.ball x r)).toReal := m7_volume_ball_real_pos hr
  have h := m7_integral_sq_sub_avg_le  hr hg hg2 c
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hvol_pos.le)

/-! ### The mean oscillation and its elementary comparison estimates -/

/-- The `L²` mean oscillation of `g` on the ball `ball x r`. -/
def m7MO (g : 𝔼 → ℝ) (x : 𝔼) (r : ℝ) : ℝ :=
  Real.sqrt (⨍ z in Metric.ball x r, (g z - m7Avg  g (Metric.ball x r)) ^ 2 ∂volume)

lemma m7MO_nonneg (g : 𝔼 → ℝ) (x : 𝔼) (r : ℝ) : 0 ≤ m7MO  g x r :=
  Real.sqrt_nonneg _

/-- `|⨍_{B(x,r)} g - c| ≤ √(⨍_{B(x,r)} (g - c)²)`. -/
lemma m7_abs_avg_sub_le [Nontrivial E] {g : 𝔼 → ℝ} {x : 𝔼} {r : ℝ} (hr : 0 < r)
    (hg : IntegrableOn g (Metric.ball x r) volume)
    (hg2 : IntegrableOn (fun z => g z ^ 2) (Metric.ball x r) volume) (c : ℝ) :
    |m7Avg  g (Metric.ball x r) - c| ≤
      Real.sqrt (⨍ z in Metric.ball x r, (g z - c) ^ 2 ∂volume) := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hvol_ne : (volume (Metric.ball x r)).toReal ≠ 0 :=
    (m7_volume_ball_real_pos hr).ne'
  have hconst : ∫ z in Metric.ball x r, c = (volume (Metric.ball x r)).toReal * c := by
    rw [integral_const, measureReal_restrict_apply_univ, Measure.real_def, smul_eq_mul]
  have hsub_avg : m7Avg  g (Metric.ball x r) - c =
      ⨍ z in Metric.ball x r, (g z - c) ∂volume := by
    rw [m7Avg_eq, setAverage_eq, Measure.real_def, smul_eq_mul]
    rw [integral_sub hg (integrable_const c), hconst]
    field_simp [hvol_ne]
  rw [hsub_avg]
  have hint : IntegrableOn (fun z => g z - c) (Metric.ball x r) volume :=
    hg.sub (integrable_const c)
  have hint2 : IntegrableOn (fun z => (g z - c) ^ 2) (Metric.ball x r) volume :=
    m7_integrable_sq_sub_const hg hg2 c
  have hsq := m7_sq_avg_le  hr hint hint2
  have h1 : |⨍ z in Metric.ball x r, (g z - c) ∂volume| ^ 2 ≤
      ⨍ z in Metric.ball x r, (g z - c) ^ 2 ∂volume := by
    rw [sq_abs]
    exact hsq
  calc |⨍ z in Metric.ball x r, (g z - c) ∂volume|
      = Real.sqrt (|⨍ z in Metric.ball x r, (g z - c) ∂volume| ^ 2) :=
        (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt (⨍ z in Metric.ball x r, (g z - c) ^ 2 ∂volume) := Real.sqrt_le_sqrt h1

/-- From a decay bound with *some* constant to the mean oscillation. -/
lemma m7MO_le_of_decay [Nontrivial E] {g : 𝔼 → ℝ} {x : 𝔼} {r A α : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (hα : 0 ≤ α)
    (hg : MemLp g 2 (volume.restrict (Metric.ball x r)))
    (hdec : ∃ c : ℝ, Real.sqrt (m7ScaledNormSq  (fun z => g z - c)
      (Metric.ball x r) r) ≤ A * r ^ α) :
    m7MO  g x r ≤
      A * r ^ α / Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) := by
  obtain ⟨c, hc⟩ := hdec
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hg_int : IntegrableOn g (Metric.ball x r) volume := hg.integrable (by norm_num)
  have hg2 : IntegrableOn (fun z => g z ^ 2) (Metric.ball x r) volume := hg.integrable_sq
  set Vd : ℝ := (volume (Metric.ball (0 : 𝔼) 1)).toReal with hVd
  have hVd_pos : 0 < Vd := m7_volume_ball01_pos
  have hmono := m7_avg_sq_sub_avg_le  hr hg_int hg2 c
  have hstep1 : m7MO  g x r ≤
      Real.sqrt (⨍ z in Metric.ball x r, (g z - c) ^ 2 ∂volume) := by
    unfold m7MO
    exact Real.sqrt_le_sqrt hmono
  have hstep2 : ⨍ z in Metric.ball x r, (g z - c) ^ 2 ∂volume =
      m7ScaledNormSq  (fun z => g z - c) (Metric.ball x r) r / Vd := by
    have h := m7_scaledNormSq_eq_mul_avgSq  (f := fun z => g z - c) (x := x) hr
    rw [hVd]
    rw [h, mul_div_cancel_left₀ _ (show (volume (Metric.ball (0 : 𝔼) 1)).toReal ≠ 0 from hVd_pos.ne')]
  have hstep3 : Real.sqrt (⨍ z in Metric.ball x r, (g z - c) ^ 2 ∂volume) =
      Real.sqrt (m7ScaledNormSq  (fun z => g z - c) (Metric.ball x r) r) /
        Real.sqrt Vd := by
    rw [hstep2, Real.sqrt_div (m7ScaledNormSq_nonneg _ _ hr)]
  have hstep4 : Real.sqrt (m7ScaledNormSq  (fun z => g z - c) (Metric.ball x r) r) /
      Real.sqrt Vd ≤ A * r ^ α / Real.sqrt Vd :=
    div_le_div_of_nonneg_right hc (Real.sqrt_nonneg _)
  exact (hstep1.trans hstep3.le).trans hstep4

/-- Comparison of the mean values across nested balls. -/
lemma m7_abs_avg_sub_avg_le [Nontrivial E] {g : 𝔼 → ℝ} {x z : 𝔼} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hsub : Metric.ball x r ⊆ Metric.ball z R)
    (hgR : MemLp g 2 (volume.restrict (Metric.ball z R))) :
    |m7Avg  g (Metric.ball x r) - m7Avg  g (Metric.ball z R)| ≤
      Real.sqrt ((R / r) ^ (Module.finrank ℝ E)) * m7MO  g z R := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball z R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  set M : ℝ := m7Avg  g (Metric.ball z R) with hMdef
  have hgx : MemLp g 2 (volume.restrict (Metric.ball x r)) :=
    hgR.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hg_int : IntegrableOn g (Metric.ball x r) volume := hgx.integrable (by norm_num)
  have hg2 : IntegrableOn (fun z => g z ^ 2) (Metric.ball x r) volume := hgx.integrable_sq
  have hfixR : IntegrableOn (fun z => (g z - M) ^ 2) (Metric.ball z R) volume :=
    m7_integrable_sq_sub_const (hgR.integrable (by norm_num)) hgR.integrable_sq M
  have hstep1 := m7_abs_avg_sub_le  hr hg_int hg2 M
  have hmono : ∫ z in Metric.ball x r, (g z - M) ^ 2 ≤
      ∫ z in Metric.ball z R, (g z - M) ^ 2 :=
    setIntegral_mono_set hfixR (Eventually.of_forall fun z => sq_nonneg _) hsub.eventuallyLE
  have hvolx : 0 < (volume (Metric.ball x r)).toReal := m7_volume_ball_real_pos hr
  have hvolR : 0 < (volume (Metric.ball z R)).toReal := m7_volume_ball_real_pos hR
  have havg_le : ⨍ y in Metric.ball x r, (g y - M) ^ 2 ∂volume ≤
      ((volume (Metric.ball z R)).toReal / (volume (Metric.ball x r)).toReal) *
        ⨍ y in Metric.ball z R, (g y - M) ^ 2 ∂volume := by
    rw [setAverage_eq, setAverage_eq, Measure.real_def, Measure.real_def, smul_eq_mul, smul_eq_mul]
    have h1 : (volume (Metric.ball x r)).toReal⁻¹ *
        ∫ y in Metric.ball x r, (g y - M) ^ 2 ≤
        (volume (Metric.ball x r)).toReal⁻¹ * ∫ y in Metric.ball z R, (g y - M) ^ 2 :=
      mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hvolx.le)
    refine h1.trans_eq ?_
    field_simp [hvolx.ne']
  have hratio : (volume (Metric.ball z R)).toReal / (volume (Metric.ball x r)).toReal =
      (R / r) ^ (Module.finrank ℝ E) := by
    rw [m7_volume_ball_real hr, m7_volume_ball_real hR]
    have hrd : r ^ (Module.finrank ℝ E) ≠ 0 := pow_ne_zero _ hr.ne'
    have hVd : (volume (Metric.ball (0 : 𝔼) 1)).toReal ≠ 0 := m7_volume_ball01_pos.ne'
    rw [div_pow]
    field_simp [hrd, hVd]
  have hMO : ⨍ y in Metric.ball z R, (g y - M) ^ 2 ∂volume =
      (m7MO  g z R) ^ 2 := by
    have hnn : 0 ≤ ⨍ y in Metric.ball z R, (g y - M) ^ 2 ∂volume := by
      rw [setAverage_eq, Measure.real_def, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (m7_volume_ball_real_pos hR).le)
        (integral_nonneg fun y => sq_nonneg _)
    unfold m7MO
    exact (Real.sq_sqrt hnn).symm
  calc |m7Avg  g (Metric.ball x r) - m7Avg  g (Metric.ball z R)|
      ≤ Real.sqrt (⨍ y in Metric.ball x r, (g y - M) ^ 2 ∂volume) := hstep1
    _ ≤ Real.sqrt (((volume (Metric.ball z R)).toReal / (volume (Metric.ball x r)).toReal) *
          ⨍ y in Metric.ball z R, (g y - M) ^ 2 ∂volume) := Real.sqrt_le_sqrt havg_le
    _ = Real.sqrt ((R / r) ^ (Module.finrank ℝ E)) * m7MO  g z R := by
        rw [hratio, hMO, Real.sqrt_mul (pow_nonneg (div_nonneg hR.le hr.le) (Module.finrank ℝ E)),
          Real.sqrt_sq (m7MO_nonneg g z R)]


/-! ### Local ball data and continuity of averages -/

/-- The local `L²` and Campanato decay information at one centre, for all radii up to `R`. -/
structure M7BallData (g : E → ℝ) (x : E) (R A α : ℝ) : Prop where
  mem : ∀ r : ℝ, 0 < r → r ≤ R → MemLp g 2 (volume.restrict (Metric.ball x r))
  decay : ∀ r : ℝ, 0 < r → r ≤ R → ∃ c : ℝ,
    Real.sqrt (m7ScaledNormSq (fun z => g z - c) (Metric.ball x r) r) ≤ A * r ^ α

lemma m7MO_le_at [Nontrivial E] {g : E → ℝ} {x : E} {R A α r : ℝ}
    (hα : 0 < α) (hA : 0 ≤ A) (h : M7BallData g x R A α)
    (hr : 0 < r) (hrR : r ≤ R) :
    m7MO g x r ≤ (A / Real.sqrt ((volume (Metric.ball (0 : E) 1)).toReal)) * r ^ α := by
  have hmem := h.mem r hr hrR
  obtain ⟨c, hc⟩ := h.decay r hr hrR
  have h := m7MO_le_of_decay hr hA hα.le hmem ⟨c, hc⟩
  calc m7MO g x r ≤ A * r ^ α / Real.sqrt ((volume (Metric.ball (0 : E) 1)).toReal) := h
    _ = (A / Real.sqrt ((volume (Metric.ball (0 : E) 1)).toReal)) * r ^ α := by ring

lemma m7_avg_sub_const [Nontrivial E] {g : E → ℝ} {x : E} {r c : ℝ} (hr : 0 < r)
    (hg : MemLp g 2 (volume.restrict (Metric.ball x r))) :
    m7Avg g (Metric.ball x r) - c = ⨍ y in Metric.ball x r, (g y - c) ∂volume := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hvol_ne : (volume (Metric.ball x r)).toReal ≠ 0 :=
    (m7_volume_ball_real_pos hr).ne'
  have hconst : ∫ _y in Metric.ball x r, c = (volume (Metric.ball x r)).toReal * c := by
    rw [integral_const, measureReal_restrict_apply_univ, Measure.real_def, smul_eq_mul]
  rw [m7Avg_eq, setAverage_eq, Measure.real_def, smul_eq_mul]
  rw [integral_sub (hg.integrable (by norm_num)) (integrable_const c), hconst]
  field_simp [hvol_ne]

lemma m7_abs_avg_sub_le_of_forall [Nontrivial E] {g : E → ℝ} {x : E} {r ε : ℝ}
    (hr : 0 < r) (hg : MemLp g 2 (volume.restrict (Metric.ball x r)))
    (h : ∀ y ∈ Metric.ball x r, |g y - g x| ≤ ε) :
    |m7Avg g (Metric.ball x r) - g x| ≤ ε := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  rw [m7_avg_sub_const hr hg, setAverage_eq, Measure.real_def, smul_eq_mul]
  set V : ℝ := (volume (Metric.ball x r)).toReal with hVdef
  have hV : 0 < V := by rw [hVdef]; exact m7_volume_ball_real_pos hr
  have hdiff : IntegrableOn (fun y => g y - g x) (Metric.ball x r) volume :=
    (hg.integrable (by norm_num)).sub (integrable_const _)
  have habs : IntegrableOn (fun y => |g y - g x|) (Metric.ball x r) volume := hdiff.abs
  have hconst : IntegrableOn (fun _ : E => ε) (Metric.ball x r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hInt : ∫ y in Metric.ball x r, |g y - g x| ≤ ∫ _y in Metric.ball x r, ε := by
    apply integral_mono_ae habs hconst
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact h y hy
  have hconstEval : ∫ _y in Metric.ball x r, ε = V * ε := by
    rw [setIntegral_const, Measure.real_def, smul_eq_mul, hVdef]
  rw [hconstEval] at hInt
  calc |V⁻¹ * ∫ y in Metric.ball x r, (g y - g x)| =
      V⁻¹ * |∫ y in Metric.ball x r, (g y - g x)| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hV.le)]
    _ ≤ V⁻¹ * ∫ y in Metric.ball x r, |g y - g x| :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hV.le)
    _ ≤ V⁻¹ * (V * ε) := mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hV.le)
    _ = ε := by field_simp [hV.ne']

lemma m7_tendsto_avg_continuousAt [Nontrivial E] {g : E → ℝ} {x : E} {R : ℝ}
    (hR : 0 < R) (hg : ∀ r : ℝ, 0 < r → r ≤ R → MemLp g 2 (volume.restrict (Metric.ball x r)))
    (hcont : ContinuousAt g x) :
    Tendsto (fun r => m7Avg g (Metric.ball x r)) (𝓝[>] 0) (𝓝 (g x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδcont⟩ := Metric.tendsto_nhds_nhds.mp hcont (ε / 2) (by linarith)
  refine ⟨min δ R, lt_min hδ hR, ?_⟩
  intro r hr0 hrDist
  rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hrDist
  have hrδ : r < δ := hrDist.trans_le (min_le_left _ _)
  have hrR : r ≤ R := (hrDist.trans_le (min_le_right _ _)).le
  have hbound : ∀ y ∈ Metric.ball x r, |g y - g x| ≤ ε / 2 := by
    intro y hy
    rw [Metric.mem_ball] at hy
    have hyδ : dist y x < δ := hy.trans hrδ
    have hlt := hδcont hyδ
    rw [Real.dist_eq] at hlt
    exact hlt.le
  have hle := m7_abs_avg_sub_le_of_forall hr0 (hg r hr0 hrR) hbound
  rw [Real.dist_eq]
  linarith

/-- One dyadic step for the ball averages at a fixed centre. -/
lemma m7_avg_double_step_at [Nontrivial E] {g : E → ℝ} {x : E} {R A α r : ℝ}
    (hα : 0 < α) (hA : 0 ≤ A) (hdata : M7BallData g x R A α)
    (hr : 0 < r) (hrR : 2 * r ≤ R) :
    |m7Avg g (Metric.ball x r) - m7Avg g (Metric.ball x (2 * r))| ≤
      (2 : ℝ) ^ (Module.finrank ℝ E) *
        ((A / Real.sqrt ((volume (Metric.ball (0 : E) 1)).toReal)) * (2 * r) ^ α) := by
  have h2r : 0 < 2 * r := by linarith
  have hsub1 : Metric.ball x r ⊆ Metric.ball x (2 * r) := Metric.ball_subset_ball (by linarith)
  have hmem : MemLp g 2 (volume.restrict (Metric.ball x (2 * r))) :=
    hdata.mem (2 * r) h2r hrR
  have havg := m7_abs_avg_sub_avg_le hr h2r hsub1 hmem
  have hratio : 2 * r / r = 2 := by field_simp
  rw [hratio] at havg
  have hMO := m7MO_le_at hα hA hdata h2r hrR
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (Module.finrank ℝ E)) ≤
      (2 : ℝ) ^ (Module.finrank ℝ E) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank ℝ E) := one_le_pow₀ (by norm_num)
    nlinarith [sq_nonneg ((2 : ℝ) ^ (Module.finrank ℝ E))]
  calc |m7Avg g (Metric.ball x r) - m7Avg g (Metric.ball x (2 * r))|
      ≤ Real.sqrt ((2 : ℝ) ^ (Module.finrank ℝ E)) * m7MO g x (2 * r) := havg
    _ ≤ (2 : ℝ) ^ (Module.finrank ℝ E) *
          ((A / Real.sqrt ((volume (Metric.ball (0 : E) 1)).toReal)) * (2 * r) ^ α) :=
      mul_le_mul hsqrt hMO (m7MO_nonneg _ _ _) (by positivity)

lemma m7_avg_chain_at [Nontrivial E] {g : E → ℝ} {x : E} {R A α r s : ℝ}
    (hα : 0 < α) (hA : 0 ≤ A) (hdata : M7BallData g x R A α)
    (hr : 0 < r) (hrs : r ≤ s) (hsR : 2 * s ≤ R) :
    |m7Avg g (Metric.ball x r) - m7Avg g (Metric.ball x s)| ≤
      ((2 : ℝ) ^ (Module.finrank ℝ E) / (1 - (2 : ℝ) ^ (-α)) +
        (2 : ℝ) ^ (Module.finrank ℝ E)) * (2 : ℝ) ^ α *
        ((A / Real.sqrt ((volume (Metric.ball (0 : E) 1)).toReal)) * s ^ α) := by
  classical
  have hs_pos : 0 < s := lt_of_lt_of_le hr hrs
  set A' : ℝ := A / Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) with hA'
  set C0 : ℝ := (2 : ℝ) ^ (Module.finrank ℝ E) / (1 - (2 : ℝ) ^ (-α)) with hC0
  have h2neg_lt : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2neg_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank ℝ E) := pow_pos (by norm_num) (Module.finrank ℝ E)
  have hA'_nonneg : 0 ≤ A' := by
    rw [hA']
    exact div_nonneg hA (Real.sqrt_nonneg _)
  have hC0_nonneg : 0 ≤ C0 := by
    rw [hC0]
    exact div_nonneg h2d_pos.le hden_pos.le
  have hpow_neg : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    have : -α + α = 0 := by ring
    rw [this, Real.rpow_zero]
  have hC0_alg : C0 * (2 : ℝ) ^ α = C0 + (2 : ℝ) ^ (Module.finrank ℝ E) * (2 : ℝ) ^ α := by
    have h1 : C0 * (1 - (2 : ℝ) ^ (-α)) = (2 : ℝ) ^ (Module.finrank ℝ E) := by
      rw [hC0]
      field_simp [hden_pos.ne']
    have h2 : C0 - C0 * (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (Module.finrank ℝ E) := by
      rw [← h1]; ring
    calc C0 * (2 : ℝ) ^ α = (C0 * (2 : ℝ) ^ (-α) + (2 : ℝ) ^ (Module.finrank ℝ E)) * (2 : ℝ) ^ α := by
          rw [← h2]; ring
      _ = C0 * ((2 : ℝ) ^ (-α) * (2 : ℝ) ^ α) + (2 : ℝ) ^ (Module.finrank ℝ E) * (2 : ℝ) ^ α := by ring
      _ = C0 + (2 : ℝ) ^ (Module.finrank ℝ E) * (2 : ℝ) ^ α := by rw [hpow_neg, mul_one]
  -- dyadic telescoping
  have htele : ∀ k : ℕ, r * (2 : ℝ) ^ k ≤ 2 * s →
      |m7Avg  g (Metric.ball x r) -
          m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k))| ≤
        C0 * (A' * (r * (2 : ℝ) ^ k) ^ α) := by
    intro k
    induction k with
    | zero =>
        intro _
        have h0 : r * (2 : ℝ) ^ (0 : ℕ) = r := by norm_num
        rw [h0, sub_self, abs_zero]
        exact mul_nonneg hC0_nonneg (mul_nonneg hA'_nonneg (Real.rpow_nonneg hr.le α))
    | succ k ih =>
        intro hle
        have hle' : r * (2 : ℝ) ^ k ≤ 2 * s := by
          have h1 : r * (2 : ℝ) ^ k ≤ r * (2 : ℝ) ^ (k + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hr.le
            exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
          linarith
        have hprev := ih hle'
        have heq2 : 2 * (r * (2 : ℝ) ^ k) = r * (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; ring
        have hrad : 2 * (r * (2 : ℝ) ^ k) ≤ R := by
          rw [heq2]
          exact hle.trans hsR
        have hstep := m7_avg_double_step_at hα hA hdata
          (r := r * (2 : ℝ) ^ k) (by positivity) hrad
        have hpow : (2 * (r * (2 : ℝ) ^ k)) ^ α =
            (2 : ℝ) ^ α * (r * (2 : ℝ) ^ k) ^ α :=
          Real.mul_rpow (by norm_num) (by positivity)
        rw [hpow] at hstep
        have htri : |m7Avg  g (Metric.ball x r) -
              m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ (k + 1)))| ≤
            |m7Avg  g (Metric.ball x r) -
                m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k))| +
              |m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k)) -
                m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ (k + 1)))| := by
          have h := abs_add_le
            (m7Avg  g (Metric.ball x r) -
              m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k)))
            (m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k)) -
              m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ (k + 1))))
          have heq : m7Avg  g (Metric.ball x r) -
                m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k)) +
              (m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k)) -
                m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ (k + 1)))) =
              m7Avg  g (Metric.ball x r) -
                m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ (k + 1))) := by ring
          rw [heq] at h
          exact h
        have hstep' : |m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k)) -
              m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ (k + 1)))| ≤
            (2 : ℝ) ^ (Module.finrank ℝ E) * (A' * ((2 : ℝ) ^ α * (r * (2 : ℝ) ^ k) ^ α)) := by
          simpa [heq2] using hstep
        have hkey : C0 * (A' * (r * (2 : ℝ) ^ k) ^ α) +
            (2 : ℝ) ^ (Module.finrank ℝ E) * (A' * ((2 : ℝ) ^ α * (r * (2 : ℝ) ^ k) ^ α)) ≤
            C0 * (A' * (r * (2 : ℝ) ^ (k + 1)) ^ α) := by
          have htpow : (r * (2 : ℝ) ^ (k + 1)) ^ α =
              (2 : ℝ) ^ α * (r * (2 : ℝ) ^ k) ^ α := by
            rw [← heq2, Real.mul_rpow (by norm_num) (by positivity)]
          rw [htpow]
          set t : ℝ := (r * (2 : ℝ) ^ k) ^ α with ht
          have ht_nonneg : 0 ≤ t := Real.rpow_nonneg (by positivity) α
          have hL : C0 * (A' * t) + (2 : ℝ) ^ (Module.finrank ℝ E) * (A' * ((2 : ℝ) ^ α * t)) =
              A' * t * (C0 + (2 : ℝ) ^ (Module.finrank ℝ E) * (2 : ℝ) ^ α) := by ring
          have hR : C0 * (A' * ((2 : ℝ) ^ α * t)) = A' * t * (C0 * (2 : ℝ) ^ α) := by ring
          rw [hL, hR, hC0_alg]
        exact (htri.trans (add_le_add hprev hstep')).trans hkey
  -- find the dyadic scale reaching `s`
  obtain ⟨K, hK⟩ : ∃ k : ℕ, s ≤ r * (2 : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := exists_nat_gt (s / r)
    refine ⟨n, ?_⟩
    have h1 : s / r ≤ (n : ℝ) := le_of_lt hn
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have := Nat.lt_two_pow_self (n := n)
      have h3 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast this
      exact h3.le
    have h3 : s ≤ r * (n : ℝ) := by
      have h4 : s ≤ (n : ℝ) * r := (div_le_iff₀ hr).mp h1
      rwa [mul_comm]
    calc s ≤ r * (n : ℝ) := h3
      _ ≤ r * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left h2 hr.le
  set k := Nat.find (p := fun m : ℕ => s ≤ r * (2 : ℝ) ^ m) ⟨K, hK⟩ with hkdef
  have hk_spec : s ≤ r * (2 : ℝ) ^ k :=
    Nat.find_spec (p := fun m : ℕ => s ≤ r * (2 : ℝ) ^ m) ⟨K, hK⟩
  have hk_min : ∀ m : ℕ, m < k → ¬ (s ≤ r * (2 : ℝ) ^ m) := by
    intro m hm
    exact Nat.find_min (p := fun m : ℕ => s ≤ r * (2 : ℝ) ^ m) ⟨K, hK⟩ hm
  have hk_le : r * (2 : ℝ) ^ k ≤ 2 * s := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, pow_zero, mul_one]
      have hs : s ≤ r := by simpa [hk0, pow_zero] using hk_spec
      linarith
    · have hprev : ¬ (s ≤ r * (2 : ℝ) ^ (k - 1)) := hk_min (k - 1) (Nat.sub_lt hkpos Nat.one_pos)
      have hlt : r * (2 : ℝ) ^ (k - 1) < s := lt_of_not_ge hprev
      have hpowk : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hkpos).symm
        conv_lhs => rw [hk1, pow_succ]
        ring
      rw [hpowk]
      nlinarith
  -- the last comparison at the top scale
  have hRtop : r * (2 : ℝ) ^ k ≤ R := hk_le.trans hsR
  have htop : |m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k)) -
        m7Avg  g (Metric.ball x s)| ≤
      (2 : ℝ) ^ (Module.finrank ℝ E) * (A' * (2 * s) ^ α) := by
    have hks : 0 < r * (2 : ℝ) ^ k := by positivity
    have hsub : Metric.ball x s ⊆ Metric.ball x (r * (2 : ℝ) ^ k) :=
      Metric.ball_subset_ball hk_spec
    have hmem : MemLp g 2 (volume.restrict (Metric.ball x (r * (2 : ℝ) ^ k))) :=
      hdata.mem _ hks hRtop
    have h := m7_abs_avg_sub_avg_le  (x := x) (z := x) (r := s)
      (R := r * (2 : ℝ) ^ k) (by linarith) hks hsub hmem
    rw [abs_sub_comm] at h
    have hratio_le : (r * (2 : ℝ) ^ k) / s ≤ 2 := by
      rw [div_le_iff₀ hs_pos]; linarith
    have hratio_nonneg : 0 ≤ (r * (2 : ℝ) ^ k) / s :=
      div_nonneg (by positivity) hs_pos.le
    have hsqrt : Real.sqrt (((r * (2 : ℝ) ^ k) / s) ^ (Module.finrank ℝ E)) ≤ (2 : ℝ) ^ (Module.finrank ℝ E) := by
      have h1 : ((r * (2 : ℝ) ^ k) / s) ^ (Module.finrank ℝ E) ≤ (2 : ℝ) ^ (Module.finrank ℝ E) :=
        pow_le_pow_left₀ hratio_nonneg hratio_le (Module.finrank ℝ E)
      have h2 : Real.sqrt (((r * (2 : ℝ) ^ k) / s) ^ (Module.finrank ℝ E)) ≤
          Real.sqrt ((2 : ℝ) ^ (Module.finrank ℝ E)) := Real.sqrt_le_sqrt h1
      exact h2.trans (by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank ℝ E) := one_le_pow₀ (by norm_num)
        nlinarith [sq_nonneg ((2 : ℝ) ^ (Module.finrank ℝ E))])
    have hMO := m7MO_le_at hα hA hdata hks hRtop
    calc |m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k)) -
          m7Avg  g (Metric.ball x s)|
        ≤ Real.sqrt (((r * (2 : ℝ) ^ k) / s) ^ (Module.finrank ℝ E)) * m7MO  g x (r * (2 : ℝ) ^ k) := h
      _ ≤ (2 : ℝ) ^ (Module.finrank ℝ E) * (A' * (r * (2 : ℝ) ^ k) ^ α) := by
          refine mul_le_mul hsqrt hMO (m7MO_nonneg _ _ _) (by positivity)
      _ ≤ (2 : ℝ) ^ (Module.finrank ℝ E) * (A' * (2 * s) ^ α) := by
          have hpowle : (r * (2 : ℝ) ^ k) ^ α ≤ (2 * s) ^ α :=
            Real.rpow_le_rpow (by positivity) hk_le hα.le
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowle hA'_nonneg)
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank ℝ E))
          linarith
  have htele_k := htele k hk_le
  have htri : |m7Avg  g (Metric.ball x r) - m7Avg  g (Metric.ball x s)| ≤
      |m7Avg  g (Metric.ball x r) - m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k))| +
        |m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k)) -
          m7Avg  g (Metric.ball x s)| := by
    have h := abs_add_le
      (m7Avg  g (Metric.ball x r) - m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k)))
      (m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k)) - m7Avg  g (Metric.ball x s))
    have heq := sub_add_sub_cancel (m7Avg  g (Metric.ball x r))
      (m7Avg  g (Metric.ball x (r * (2 : ℝ) ^ k))) (m7Avg  g (Metric.ball x s))
    rw [heq] at h
    exact h
  have hpow2 : (2 * s) ^ α = (2 : ℝ) ^ α * s ^ α := Real.mul_rpow (by norm_num) (by linarith)
  calc |m7Avg  g (Metric.ball x r) - m7Avg  g (Metric.ball x s)|
      ≤ C0 * (A' * (r * (2 : ℝ) ^ k) ^ α) + (2 : ℝ) ^ (Module.finrank ℝ E) * (A' * (2 * s) ^ α) :=
        htri.trans (add_le_add htele_k htop)
    _ ≤ C0 * (A' * (2 * s) ^ α) + (2 : ℝ) ^ (Module.finrank ℝ E) * (A' * (2 * s) ^ α) := by
        have hpowle : (r * (2 : ℝ) ^ k) ^ α ≤ (2 * s) ^ α :=
          Real.rpow_le_rpow (by positivity) hk_le hα.le
        have h1 : C0 * (A' * (r * (2 : ℝ) ^ k) ^ α) ≤ C0 * (A' * (2 * s) ^ α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowle hA'_nonneg) hC0_nonneg
        linarith
    _ = ((2 : ℝ) ^ (Module.finrank ℝ E) / (1 - (2 : ℝ) ^ (-α)) + (2 : ℝ) ^ (Module.finrank ℝ E)) * (2 : ℝ) ^ α * (A' * s ^ α) := by
        rw [hpow2]; dsimp [C0]; ring



lemma m7_avg_cross_at [Nontrivial E] {g : E → ℝ} {x y z : E} {R A α δ : ℝ}
    (hα : 0 < α) (hA : 0 ≤ A) (hdata : M7BallData g z R A α)
    (hδ : 0 < δ) (hzx : dist z x = δ / 2) (hzy : dist z y = δ / 2)
    (hR : 3 * δ / 2 ≤ R) :
    |m7Avg g (Metric.ball x δ) - m7Avg g (Metric.ball y δ)| ≤
      2 * ((3 / 2 : ℝ) ^ (Module.finrank ℝ E) * (3 / 2 : ℝ) ^ α) *
        ((A / Real.sqrt ((volume (Metric.ball (0 : E) 1)).toReal)) * δ ^ α) := by
  set A' : ℝ := A / Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) with hA'
  have hA'_nonneg : 0 ≤ A' := by
    rw [hA']; exact div_nonneg hA (Real.sqrt_nonneg _)
  have hsubx : Metric.ball x δ ⊆ Metric.ball z (3 * δ / 2) := by
    intro u hu
    rw [Metric.mem_ball] at hu ⊢
    calc dist u z ≤ dist u x + dist x z := dist_triangle _ _ _
      _ < δ + δ / 2 := by
          have hxz : dist x z = δ / 2 := by rw [dist_comm]; exact hzx
          rw [hxz]; linarith
      _ = 3 * δ / 2 := by ring
  have hsuby : Metric.ball y δ ⊆ Metric.ball z (3 * δ / 2) := by
    intro u hu
    rw [Metric.mem_ball] at hu ⊢
    calc dist u z ≤ dist u y + dist y z := dist_triangle _ _ _
      _ < δ + δ / 2 := by
          have hyz : dist y z = δ / 2 := by rw [dist_comm]; exact hzy
          rw [hyz]; linarith
      _ = 3 * δ / 2 := by ring
  have hR_pos : 0 < 3 * δ / 2 := by linarith
  have hmemz : MemLp g 2 (volume.restrict (Metric.ball z (3 * δ / 2))) :=
    hdata.mem _ hR_pos hR
  have hterm : ∀ w : 𝔼, Metric.ball w δ ⊆ Metric.ball z (3 * δ / 2) →
      |m7Avg  g (Metric.ball w δ) - m7Avg  g (Metric.ball z (3 * δ / 2))| ≤
        (3 / 2 : ℝ) ^ (Module.finrank ℝ E) * ((3 / 2 : ℝ) ^ α * (A' * δ ^ α)) := by
    intro w hw
    have h := m7_abs_avg_sub_avg_le  (x := w) (z := z) (r := δ) (R := 3 * δ / 2)
      hδ hR_pos hw hmemz
    have hratio : (3 * δ / 2) / δ = 3 / 2 := by field_simp
    rw [hratio] at h
    have hsqrt : Real.sqrt (((3 / 2 : ℝ)) ^ (Module.finrank ℝ E)) ≤ (3 / 2 : ℝ) ^ (Module.finrank ℝ E) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (Module.finrank ℝ E) := one_le_pow₀ (by norm_num)
      nlinarith [sq_nonneg ((3 / 2 : ℝ) ^ (Module.finrank ℝ E))]
    have hMO := m7MO_le_at hα hA hdata hR_pos hR
    have hpow : (3 * δ / 2) ^ α = (3 / 2 : ℝ) ^ α * δ ^ α := by
      rw [show (3 * δ / 2) = (3 / 2) * δ by ring, Real.mul_rpow (by norm_num) hδ.le]
    have hstep : |m7Avg  g (Metric.ball w δ) -
        m7Avg  g (Metric.ball z (3 * δ / 2))| ≤
        Real.sqrt ((3 / 2 : ℝ) ^ (Module.finrank ℝ E)) * m7MO  g z (3 * δ / 2) := h
    calc |m7Avg  g (Metric.ball w δ) -
          m7Avg  g (Metric.ball z (3 * δ / 2))|
        ≤ Real.sqrt ((3 / 2 : ℝ) ^ (Module.finrank ℝ E)) * m7MO  g z (3 * δ / 2) := hstep
      _ ≤ (3 / 2 : ℝ) ^ (Module.finrank ℝ E) * (A' * (3 * δ / 2) ^ α) := by
          refine mul_le_mul hsqrt hMO (m7MO_nonneg _ _ _) (by positivity)
      _ = (3 / 2 : ℝ) ^ (Module.finrank ℝ E) * ((3 / 2 : ℝ) ^ α * (A' * δ ^ α)) := by
          rw [hpow]; ring
  have hx' := hterm x hsubx
  have hy' := hterm y hsuby
  have htri : |m7Avg  g (Metric.ball x δ) - m7Avg  g (Metric.ball y δ)| ≤
      |m7Avg  g (Metric.ball x δ) - m7Avg  g (Metric.ball z (3 * δ / 2))| +
        |m7Avg  g (Metric.ball y δ) - m7Avg  g (Metric.ball z (3 * δ / 2))| := by
    have h := abs_sub_le (m7Avg  g (Metric.ball x δ))
      (m7Avg  g (Metric.ball z (3 * δ / 2))) (m7Avg  g (Metric.ball y δ))
    rwa [abs_sub_comm (m7Avg  g (Metric.ball z (3 * δ / 2)))
      (m7Avg  g (Metric.ball y δ))] at h
  calc |m7Avg  g (Metric.ball x δ) - m7Avg  g (Metric.ball y δ)|
      ≤ ((3 / 2 : ℝ) ^ (Module.finrank ℝ E) * ((3 / 2 : ℝ) ^ α * (A' * δ ^ α))) +
          ((3 / 2 : ℝ) ^ (Module.finrank ℝ E) * ((3 / 2 : ℝ) ^ α * (A' * δ ^ α))) :=
        htri.trans (add_le_add hx' hy')
    _ = 2 * ((3 / 2 : ℝ) ^ (Module.finrank ℝ E) * (3 / 2 : ℝ) ^ α) * (A' * δ ^ α) := by ring


/-- The sequence of small radii used to define the Hölder representative. -/
def m7rseq (r₀ : ℝ) (n : ℕ) : ℝ := (r₀ / 16) * (1 / 2 : ℝ) ^ n

lemma m7rseq_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ) : 0 < m7rseq r₀ n := by
  unfold m7rseq
  positivity

lemma m7rseq_le {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ) : m7rseq r₀ n ≤ r₀ / 16 := by
  unfold m7rseq
  have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [hr₀]

lemma m7rseq_antitone {r₀ : ℝ} (hr₀ : 0 ≤ r₀) : Antitone (m7rseq r₀) := by
  intro n m hnm
  unfold m7rseq
  have h1 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm
  have hr₀' : (0 : ℝ) ≤ r₀ / 16 := by linarith
  exact mul_le_mul_of_nonneg_left h1 hr₀'

lemma m7rseq_tendsto_zero (r₀ : ℝ) :
    Tendsto (m7rseq r₀) atTop (𝓝 (0 : ℝ)) := by
  unfold m7rseq
  have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  simpa using h.const_mul (r₀ / 16)

/-! ### Explicit Campanato constants -/

noncomputable def m7UnitVolSqrt : ℝ :=
  Real.sqrt ((volume (Metric.ball (0 : E) 1)).toReal)

lemma m7UnitVolSqrt_pos [Nontrivial E] : 0 < m7UnitVolSqrt (E := E) :=
  Real.sqrt_pos.mpr m7_volume_ball01_pos

noncomputable def m7AvgScale (A : ℝ) : ℝ := A / m7UnitVolSqrt (E := E)

noncomputable def m7ChainConst (α : ℝ) : ℝ :=
  ((2 : ℝ) ^ (Module.finrank ℝ E) / (1 - (2 : ℝ) ^ (-α)) +
    (2 : ℝ) ^ (Module.finrank ℝ E)) * (2 : ℝ) ^ α

noncomputable def m7CrossConst (α : ℝ) : ℝ :=
  2 * ((3 / 2 : ℝ) ^ (Module.finrank ℝ E) * (3 / 2 : ℝ) ^ α)

noncomputable def m7SmallConst (α : ℝ) : ℝ :=
  (2 * m7ChainConst (E := E) α + m7CrossConst (E := E) α) / m7UnitVolSqrt (E := E)

lemma m7AvgScale_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ m7AvgScale (E := E) A :=
  div_nonneg hA (Real.sqrt_nonneg _)

lemma m7ChainConst_nonneg {α : ℝ} (hα : 0 < α) : 0 ≤ m7ChainConst (E := E) α := by
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank ℝ E) :=
    pow_pos (by norm_num) _
  have h2neg_lt : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith
  unfold m7ChainConst
  have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank ℝ E) / (1 - (2 : ℝ) ^ (-α)) :=
    div_nonneg h2d_pos.le hden_pos.le
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) α
  positivity

lemma m7CrossConst_nonneg (α : ℝ) : 0 ≤ m7CrossConst (E := E) α := by
  unfold m7CrossConst
  have h1 : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (Module.finrank ℝ E) := by positivity
  have h2 : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) α
  positivity

lemma m7SmallConst_nonneg [Nontrivial E] {α : ℝ} (hα : 0 < α) : 0 ≤ m7SmallConst (E := E) α := by
  unfold m7SmallConst
  exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (m7ChainConst_nonneg hα))
    (m7CrossConst_nonneg α)) (m7UnitVolSqrt_pos (E := E)).le

/-- Triangle inequality along a finite sequence of real values. -/
lemma m7_abs_sub_le_sum_range (a : ℕ → ℝ) (n : ℕ) :
    |a 0 - a n| ≤ ∑ i ∈ Finset.range n, |a i - a (i + 1)| := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (abs_sub_le (a 0) (a n) (a (n + 1))).trans (add_le_add ih le_rfl)

theorem m7_campanato_rep_unit [Nontrivial E] {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    {g : E → ℝ} (hdata : ∀ x ∈ Metric.ball (0 : E) 1, M7BallData g x (1 / 2) A α) :
    ∃ g' : E → ℝ,
      (∀ x ∈ Metric.ball (0 : E) 1,
        Tendsto (fun n => m7Avg g (Metric.ball x (m7rseq (1 / 2 : ℝ) n))) atTop (𝓝 (g' x))) ∧
      ∀ x ∈ Metric.ball (0 : E) 1, ∀ s : ℝ, 0 < s → 2 * s ≤ (1 / 2 : ℝ) →
        |g' x - m7Avg g (Metric.ball x s)| ≤
          m7ChainConst (E := E) α * (m7AvgScale (E := E) A * s ^ α) := by
  classical
  have hR : 0 < (1 / 2 : ℝ) := by norm_num
  have hC1_nonneg' : 0 ≤ m7ChainConst (E := E) α := m7ChainConst_nonneg hα
  have hA'_nonneg : 0 ≤ m7AvgScale (E := E) A := m7AvgScale_nonneg hA
  have hseq_bound : ∀ n : ℕ, 2 * m7rseq (1 / 2 : ℝ) n ≤ (1 / 2 : ℝ) := by
    intro n
    have h := m7rseq_le hR n
    linarith
  have hcauchy : ∀ x ∈ Metric.ball (0 : E) 1,
      CauchySeq (fun n => m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) n))) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    -- the comparison sequence tends to zero
    have htend : Tendsto (fun n => m7ChainConst (E := E) α * (m7AvgScale (E := E) A * (m7rseq (1 / 2 : ℝ) n) ^ α)) atTop (𝓝 (0 : ℝ)) := by
      have hpow : Tendsto (fun n => (m7rseq (1 / 2 : ℝ) n) ^ α) atTop (𝓝 (0 : ℝ)) := by
        have h0 : Tendsto (m7rseq (1 / 2 : ℝ)) atTop (𝓝 (0 : ℝ)) := m7rseq_tendsto_zero (1 / 2 : ℝ)
        have := (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp h0
        simpa [Function.comp_def, Real.zero_rpow hα.ne'] using this
      have h1 : Tendsto (fun n => m7AvgScale (E := E) A * (m7rseq (1 / 2 : ℝ) n) ^ α) atTop (𝓝 (m7AvgScale (E := E) A * 0)) :=
        hpow.const_mul (m7AvgScale (E := E) A)
      have h2 := h1.const_mul (m7ChainConst (E := E) α)
      simpa using h2
    have hpos : 0 < m7ChainConst (E := E) α * (m7AvgScale (E := E) A * (m7rseq (1 / 2 : ℝ) 0) ^ α) + 1 := by
      have h0 : (0 : ℝ) ≤ m7ChainConst (E := E) α * (m7AvgScale (E := E) A * (m7rseq (1 / 2 : ℝ) 0) ^ α) := by
        refine mul_nonneg hC1_nonneg' (mul_nonneg hA'_nonneg ?_)
        exact Real.rpow_nonneg (m7rseq_pos hR 0).le α
      linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    have hnN := hN n hn
    have hmN := hN m hm
    rw [Real.dist_eq, sub_zero] at hnN hmN
    have hfn_nonneg : 0 ≤ m7ChainConst (E := E) α * (m7AvgScale (E := E) A * (m7rseq (1 / 2 : ℝ) n) ^ α) := by
      refine mul_nonneg hC1_nonneg' (mul_nonneg hA'_nonneg ?_)
      exact Real.rpow_nonneg (m7rseq_pos hR n).le α
    have hfm_nonneg : 0 ≤ m7ChainConst (E := E) α * (m7AvgScale (E := E) A * (m7rseq (1 / 2 : ℝ) m) ^ α) := by
      refine mul_nonneg hC1_nonneg' (mul_nonneg hA'_nonneg ?_)
      exact Real.rpow_nonneg (m7rseq_pos hR m).le α
    rw [abs_of_nonneg hfn_nonneg] at hnN
    rw [abs_of_nonneg hfm_nonneg] at hmN
    -- compare the two radii
    rcases le_total n m with hnm | hnm
    · have hle : m7rseq (1 / 2 : ℝ) m ≤ m7rseq (1 / 2 : ℝ) n := m7rseq_antitone hR.le hnm
      have hchain := m7_avg_chain_at (x := x) (r := m7rseq (1 / 2 : ℝ) m)
        (s := m7rseq (1 / 2 : ℝ) n) hα hA (hdata x hx) (m7rseq_pos hR m) hle (hseq_bound n)
      have hchain' : |m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) m)) -
          m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) n))| ≤
          m7ChainConst (E := E) α * (m7AvgScale (E := E) A * (m7rseq (1 / 2 : ℝ) n) ^ α) := hchain
      have hdist : dist (m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) n)))
          (m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) m))) =
          |m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) m)) -
            m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) n))| := by
        rw [Real.dist_eq, abs_sub_comm]
      rw [hdist]
      exact lt_of_le_of_lt hchain' hnN
    · have hle : m7rseq (1 / 2 : ℝ) n ≤ m7rseq (1 / 2 : ℝ) m := m7rseq_antitone hR.le hnm
      have hchain := m7_avg_chain_at (x := x) (r := m7rseq (1 / 2 : ℝ) n)
        (s := m7rseq (1 / 2 : ℝ) m) hα hA (hdata x hx) (m7rseq_pos hR n) hle (hseq_bound m)
      have hchain' : |m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) n)) -
          m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) m))| ≤
          m7ChainConst (E := E) α * (m7AvgScale (E := E) A * (m7rseq (1 / 2 : ℝ) m) ^ α) := hchain
      have hdist : dist (m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) n)))
          (m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) m))) =
          |m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) n)) -
            m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) m))| := by
        rw [Real.dist_eq]
      rw [hdist]
      exact lt_of_le_of_lt hchain' hmN
  -- the representative
  have hexist : ∀ x ∈ Metric.ball (0 : E) 1,
      ∃ L : ℝ, Tendsto (fun n => m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) n))) atTop (𝓝 L) :=
    fun x hx => cauchySeq_tendsto_of_complete (hcauchy x hx)
  let g' : 𝔼 → ℝ := fun x =>
    if hx : x ∈ Metric.ball (0 : E) 1 then Classical.choose (hexist x hx) else 0
  have hg'_spec : ∀ x (hx : x ∈ Metric.ball (0 : E) 1),
      Tendsto (fun n => m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) n))) atTop (𝓝 (g' x)) := by
    intro x hx
    have hval : g' x = Classical.choose (hexist x hx) := by
      simp only [g', dif_pos hx]
    rw [hval]
    exact Classical.choose_spec (hexist x hx)
  -- bound of the representative against the mean at any admissible radius
  have hg'_bound : ∀ x (hx : x ∈ Metric.ball (0 : E) 1), ∀ s : ℝ, 0 < s →
      2 * s ≤ (1 / 2 : ℝ) →
      |g' x - m7Avg  g (Metric.ball x s)| ≤ m7ChainConst (E := E) α * (m7AvgScale (E := E) A * s ^ α) := by
    intro x hx s hs hsR
    have htend : Tendsto (m7rseq (1 / 2 : ℝ)) atTop (𝓝 (0 : ℝ)) := m7rseq_tendsto_zero (1 / 2 : ℝ)
    have hev : ∀ᶠ n in atTop, m7rseq (1 / 2 : ℝ) n ≤ s := by
      have hlt : ∀ᶠ n in atTop, m7rseq (1 / 2 : ℝ) n < s := (tendsto_order.1 htend).2 s hs
      filter_upwards [hlt] with n hn
      exact hn.le
    have hlim : Tendsto (fun n => m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) n)))
        atTop (𝓝 (g' x)) := hg'_spec x hx
    have hlim2 : Tendsto (fun n => |m7Avg  g (Metric.ball x (m7rseq (1 / 2 : ℝ) n)) -
        m7Avg  g (Metric.ball x s)|) atTop
        (𝓝 |g' x - m7Avg  g (Metric.ball x s)|) :=
      (hlim.sub_const (m7Avg  g (Metric.ball x s))).abs
    refine le_of_tendsto hlim2 ?_
    filter_upwards [hev] with n hn
    exact m7_avg_chain_at (x := x) (r := m7rseq (1 / 2 : ℝ) n) (s := s)
      hα hA (hdata x hx) (m7rseq_pos hR n) hn hsR
  exact ⟨g', hg'_spec, hg'_bound⟩

/-- Hölder comparison at distances for which the doubled radius is admissible. -/
theorem m7_campanato_holder_small [Nontrivial E] {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    {g : E → ℝ} (hdata : ∀ x ∈ Metric.ball (0 : E) 1, M7BallData g x (1 / 2) A α) :
    ∃ g' : E → ℝ,
      (∀ x ∈ Metric.ball (0 : E) 1,
        Tendsto (fun n => m7Avg g (Metric.ball x (m7rseq (1 / 2 : ℝ) n))) atTop (𝓝 (g' x))) ∧
      ∀ x ∈ Metric.ball (0 : E) 1, ∀ y ∈ Metric.ball (0 : E) 1,
        2 * dist x y ≤ (1 / 2 : ℝ) →
          |g' x - g' y| ≤ m7SmallConst (E := E) α * (A * dist x y ^ α) := by
  obtain ⟨g', hg'_spec, hg'_bound⟩ := m7_campanato_rep_unit hα hA hdata
  refine ⟨g', hg'_spec, ?_⟩
  intro x hx y hy hδR
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hα.ne']
  · have hδ : 0 < dist x y := dist_pos.mpr hxy
    set δ : ℝ := dist x y with hδdef
    have hδR' : 2 * δ ≤ (1 / 2 : ℝ) := by simpa [hδdef] using hδR
    have hbx := hg'_bound x hx δ hδ hδR'
    have hby := hg'_bound y hy δ hδ hδR'
    have hby' : |m7Avg g (Metric.ball y δ) - g' y| ≤
        m7ChainConst (E := E) α * (m7AvgScale (E := E) A * δ ^ α) := by
      rw [abs_sub_comm]
      exact hby
    let z : E := midpoint ℝ x y
    have hzmem : z ∈ Metric.ball (0 : E) 1 := by
      exact (convex_ball (0 : E) 1).segment_subset hx hy
        (midpoint_mem_segment (𝕜 := ℝ) x y)
    have hzx : dist z x = δ / 2 := by
      dsimp [z]
      rw [dist_midpoint_left, ← hδdef]
      norm_num [div_eq_mul_inv]
      ring
    have hzy : dist z y = δ / 2 := by
      dsimp [z]
      rw [dist_midpoint_right, ← hδdef]
      norm_num [div_eq_mul_inv]
      ring
    have hcross := m7_avg_cross_at (x := x) (y := y) (z := z) (δ := δ)
      hα hA (hdata z hzmem) hδ hzx hzy (by linarith)
    change |m7Avg g (Metric.ball x δ) - m7Avg g (Metric.ball y δ)| ≤
      m7CrossConst (E := E) α * (m7AvgScale (E := E) A * δ ^ α) at hcross
    have htri : |g' x - g' y| ≤ |g' x - m7Avg g (Metric.ball x δ)| +
        |m7Avg g (Metric.ball x δ) - m7Avg g (Metric.ball y δ)| +
        |m7Avg g (Metric.ball y δ) - g' y| := by
      have h1 := abs_sub_le (g' x) (g' y) (m7Avg g (Metric.ball x δ))
      have h2 := abs_sub_le (m7Avg g (Metric.ball x δ))
        (g' y) (m7Avg g (Metric.ball y δ))
      have h2' : |m7Avg g (Metric.ball x δ) - g' y| ≤
          |m7Avg g (Metric.ball x δ) - m7Avg g (Metric.ball y δ)| +
          |m7Avg g (Metric.ball y δ) - g' y| := by
        have h := abs_sub_le (m7Avg g (Metric.ball x δ))
          (m7Avg g (Metric.ball y δ)) (g' y)
        calc |m7Avg g (Metric.ball x δ) - g' y|
            = |(m7Avg g (Metric.ball x δ) - m7Avg g (Metric.ball y δ)) +
                (m7Avg g (Metric.ball y δ) - g' y)| := by ring_nf
          _ ≤ |m7Avg g (Metric.ball x δ) - m7Avg g (Metric.ball y δ)| +
              |m7Avg g (Metric.ball y δ) - g' y| := abs_add_le _ _
      have h3 : |g' x - g' y| ≤ |g' x - m7Avg g (Metric.ball x δ)| +
          |m7Avg g (Metric.ball x δ) - g' y| := by
        have h := abs_sub_le (g' x) (g' y) (m7Avg g (Metric.ball x δ))
        calc |g' x - g' y| = |(g' x - m7Avg g (Metric.ball x δ)) +
              (m7Avg g (Metric.ball x δ) - g' y)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
    have hsum : m7ChainConst (E := E) α * (m7AvgScale (E := E) A * δ ^ α) +
        m7CrossConst (E := E) α * (m7AvgScale (E := E) A * δ ^ α) +
        m7ChainConst (E := E) α * (m7AvgScale (E := E) A * δ ^ α) =
        (2 * m7ChainConst (E := E) α + m7CrossConst (E := E) α) *
          (m7AvgScale (E := E) A * δ ^ α) := by ring
    calc |g' x - g' y|
        ≤ m7ChainConst (E := E) α * (m7AvgScale (E := E) A * δ ^ α) +
          m7CrossConst (E := E) α * (m7AvgScale (E := E) A * δ ^ α) +
          m7ChainConst (E := E) α * (m7AvgScale (E := E) A * δ ^ α) := by
            linarith [htri, hbx, hcross, hby']
      _ = (2 * m7ChainConst (E := E) α + m7CrossConst (E := E) α) *
          (m7AvgScale (E := E) A * δ ^ α) := hsum
      _ = m7SmallConst (E := E) α * (A * δ ^ α) := by
          rw [m7SmallConst, m7AvgScale]
          field_simp [(m7UnitVolSqrt_pos (E := E)).ne']
          <;> ring
      _ = m7SmallConst (E := E) α * (A * dist x y ^ α) := by rw [hδdef]

/-- Campanato--Morrey on the unit ball from estimates at centres in the ball and radii `≤ 1/2`. -/
theorem m7_campanato_holder_unit [Nontrivial E] {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    {g : E → ℝ} (hdata : ∀ x ∈ Metric.ball (0 : E) 1, M7BallData g x (1 / 2) A α) :
    ∃ g' : E → ℝ,
      (∀ x ∈ Metric.ball (0 : E) 1,
        Tendsto (fun n => m7Avg g (Metric.ball x (m7rseq (1 / 2 : ℝ) n))) atTop (𝓝 (g' x))) ∧
      (∀ x ∈ Metric.ball (0 : E) 1, ∀ y ∈ Metric.ball (0 : E) 1,
        |g' x - g' y| ≤ (32 * m7SmallConst (E := E) α) * (A * dist x y ^ α)) ∧
      (∀ x ∈ Metric.ball (0 : E) 1, ContinuousAt g x → g' x = g x) := by
  obtain ⟨g', hg'_spec, hsmall⟩ := m7_campanato_holder_small hα hA hdata
  have hCsmall : 0 ≤ m7SmallConst (E := E) α := m7SmallConst_nonneg hα
  refine ⟨g', hg'_spec, ?_, ?_⟩
  · intro x hx y hy
    by_cases hxy : x = y
    · subst y
      simp [Real.zero_rpow hα.ne']
    · have hδ : 0 < dist x y := dist_pos.mpr hxy
      set δ : ℝ := dist x y with hδdef
      have hx0 : dist x 0 < 1 := by simpa only [Metric.mem_ball] using hx
      have hy0 : dist y 0 < 1 := by simpa only [Metric.mem_ball] using hy
      have hδlt : δ < 2 := by
        rw [hδdef]
        calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
          _ < 2 := by rw [dist_comm 0 y]; linarith
      let p : ℕ → E := fun i => (1 - (i : ℝ) / 32) • x + ((i : ℝ) / 32) • y
      have hp_mem : ∀ i : ℕ, i ≤ 32 → p i ∈ Metric.ball (0 : E) 1 := by
        intro i hi
        have hi0 : 0 ≤ (i : ℝ) / 32 := by positivity
        have hi1 : (i : ℝ) / 32 ≤ 1 := by
          rw [div_le_one (by norm_num)]
          exact_mod_cast hi
        have hcoef : 0 ≤ 1 - (i : ℝ) / 32 := by linarith
        have hsum : (1 - (i : ℝ) / 32) + (i : ℝ) / 32 = 1 := by ring
        dsimp [p]
        exact (convex_ball (0 : E) 1) hx hy hcoef hi0 hsum
      have hp0 : p 0 = x := by simp [p]
      have hp32 : p 32 = y := by norm_num [p]
      have hp_dist : ∀ i : ℕ, i < 32 → dist (p i) (p (i + 1)) = δ / 32 := by
        intro i hi
        have hdiff : p (i + 1) - p i = (1 / 32 : ℝ) • (y - x) := by
          simp only [p, Nat.cast_add, Nat.cast_one]
          module
        have hnorm : ‖y - x‖ = δ := by
          rw [norm_sub_rev, ← dist_eq_norm, ← hδdef]
        rw [dist_eq_norm, norm_sub_rev, hdiff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32), hnorm]
        ring
      have hstep : ∀ i ∈ Finset.range 32,
          |g' (p i) - g' (p (i + 1))| ≤
            m7SmallConst (E := E) α * (A * δ ^ α) := by
        intro i hi
        have hi32 : i < 32 := Finset.mem_range.mp hi
        have hpi : p i ∈ Metric.ball (0 : E) 1 := hp_mem i (Nat.le_of_lt hi32)
        have hpi1 : p (i + 1) ∈ Metric.ball (0 : E) 1 := hp_mem (i + 1) (by omega)
        have hdist_eq := hp_dist i hi32
        have hradius : 2 * dist (p i) (p (i + 1)) ≤ (1 / 2 : ℝ) := by
          rw [hdist_eq]
          linarith
        have hs := hsmall (p i) hpi (p (i + 1)) hpi1 hradius
        rw [hdist_eq] at hs
        have hpow : (δ / 32) ^ α ≤ δ ^ α :=
          Real.rpow_le_rpow (by positivity) (by linarith) hα.le
        exact hs.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow hA) hCsmall)
      have hchain := m7_abs_sub_le_sum_range (fun i => g' (p i)) 32
      rw [hp0, hp32] at hchain
      calc |g' x - g' y| ≤ ∑ i ∈ Finset.range 32, |g' (p i) - g' (p (i + 1))| := hchain
        _ ≤ ∑ _i ∈ Finset.range 32, m7SmallConst (E := E) α * (A * δ ^ α) :=
          Finset.sum_le_sum hstep
        _ = (32 * m7SmallConst (E := E) α) * (A * δ ^ α) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
          ring
        _ = (32 * m7SmallConst (E := E) α) * (A * dist x y ^ α) := by rw [hδdef]
  · intro x hx hcont
    have havg := m7_tendsto_avg_continuousAt (E := E) (g := g) (x := x) (R := (1 / 2 : ℝ))
      (by norm_num) (fun r hr hrR => (hdata x hx).mem r hr hrR) hcont
    have hseq : Tendsto (m7rseq (1 / 2 : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨m7rseq_tendsto_zero _, ?_⟩
      exact Eventually.of_forall fun n => m7rseq_pos (by norm_num) n
    have hcomp := havg.comp hseq
    have hcomp' : Tendsto (fun n => m7Avg g (Metric.ball x (m7rseq (1 / 2 : ℝ) n)))
        atTop (𝓝 (g x)) := by
      simpa [Function.comp_def] using hcomp
    exact (tendsto_nhds_unique hcomp' (hg'_spec x hx)).symm




end ConicalKahler.Sobolev.M7Campanato


namespace ConicalKahler.Sobolev.M7Schauder

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal
open RealConeModel
open ConicalKahler.Sobolev.M7Campanato

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

/-- The Hölder constant in the frozen statement is nonnegative in a nontrivial model. -/
theorem m7_holderConst_nonneg [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {α H₀ : ℝ} (hα : 0 < α)
    {f : RealConeModel κ ι → ℝ}
    (hH : ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 2,
      ∀ z ∈ Metric.ball (0 : RealConeModel κ ι) 2,
        |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι)
          (ConeProduct.mk z) ^ α) : 0 ≤ H₀ := by
  haveI : Nonempty (RealConeIndex κ ι) := by
    have hc : Fintype.card (RealConeIndex κ ι) = d := by
      rw [← Fintype.card_fin d]
      exact Fintype.card_congr e
    exact Fintype.card_pos_iff.mp (by rw [hc]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  haveI : Nontrivial (RealConeModel κ ι) := inferInstance
  obtain ⟨z, hz⟩ := exists_ne (0 : RealConeModel κ ι)
  have hznorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let w : RealConeModel κ ι := ‖z‖⁻¹ • z
  have hw : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hznorm]
  have hw2 : w ∈ Metric.ball (0 : RealConeModel κ ι) 2 := by
    rw [mem_ball_zero_iff, hw]
    norm_num
  have h0 : (0 : RealConeModel κ ι) ∈ Metric.ball (0 : RealConeModel κ ι) 2 := by
    simp
  have hdist : dist (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)
      (ConeProduct.mk w) = 1 := by
    rw [ConeProduct.dist_of_cone_eq_zero (fun a => cone_zero a), zero_sub, norm_neg, hw]
  have h := hH 0 h0 w hw2
  rw [hdist, Real.one_rpow, mul_one] at h
  exact (abs_nonneg _).trans h

end ConicalKahler.Sobolev.M7Schauder

namespace ConicalKahler.Sobolev.M7Schauder

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal
open RealConeModel
open ConicalKahler.Sobolev.M7Campanato

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

/-- Measurability on `B₂` and continuity on its regular part for a second-derivative representative. -/
theorem m7_eval_measurable_and_continuous [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U ((coordIso e) ⁻¹'
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∩ regularModel κ ι))
    (D : D2Op β ι) :
    AEStronglyMeasurable (D.eval U)
        (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 2)) ∧
      ContinuousOn (D.eval U) (Metric.ball (0 : RealConeModel κ ι) 2 ∩ regularModel κ ι) := by
  have hcont : ContinuousOn (D.eval U)
      (Metric.ball (0 : RealConeModel κ ι) 2 ∩ regularModel κ ι) := by
    refine continuousOn_eval D isOpen_ball ?_
    rw [← map_zero (coordIso e), swarm_preimage_ball_coordIso] at hU
    exact hU
  have hae : ∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι :=
    M9Assembly.m9_ae_mem_regularModel e
  have h2 := hcont.aestronglyMeasurable (μ := volume)
    (isOpen_ball.inter isOpen_regularModel).measurableSet
  have h3 : volume.restrict (Metric.ball (0 : RealConeModel κ ι) 2 ∩ regularModel κ ι) =
      volume.restrict (Metric.ball (0 : RealConeModel κ ι) 2) :=
    Measure.restrict_congr_set (inter_ae_eq_left_of_ae_eq_univ
      (eventuallyEqSet_univ.mpr hae))
  rw [h3] at h2
  exact ⟨h2, hcont⟩


end ConicalKahler.Sobolev.M7Schauder

namespace ConicalKahler.Sobolev.M7Schauder

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal
open RealConeModel
open ConicalKahler.Sobolev.M7Campanato

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

/-- Build Euclidean `BallData` from the cone-ball conclusion of `SchauderEstimate`. -/
theorem m7ballData_of_estimate [NeZero d] {β : κ → ConeAngle}
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {U : RealConeModel κ ι → ℝ} {D : D2Op β ι} {A α : ℝ}
    (hmeas : AEStronglyMeasurable (D.eval U)
      (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 2)))
    (hest : ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1, ∃ τ K : ℝ, 0 ≤ K ∧ K ≤ A ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
        IntegrableOn (fun y => (D.eval U y - τ) ^ 2)
          (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) ∧
        Real.sqrt ((ρ ^ d)⁻¹ * ∫ y in
          ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
          (D.eval U y - τ) ^ 2) ≤ K * ρ ^ α) :
    ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
      M7BallData (D.eval U) x (1 / 2) A α := by
  have hfin : Module.finrank ℝ (RealConeModel κ ι) = d := by
    rw [finrank_euclideanSpace, Fintype.card_congr e, Fintype.card_fin]
  intro x hx
  have hx1 : dist x 0 < 1 := by simpa only [Metric.mem_ball] using hx
  have hEsub : ∀ ρ : ℝ, Metric.ball x ρ ⊆
      ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ := by
    intro ρ
    exact (ConeProduct.ball_subset_of_le_one (fun a => (hβ a).le)
      (ConeProduct.lowerConst_pos β) (ConeProduct.lowerConst_le_one β)
      (fun a => (ConeProduct.lowerConst_le_min β a).trans (min_le_right _ _)) x ρ).1
  have h2sub : ∀ ρ : ℝ, ρ ≤ 1 / 2 → Metric.ball x ρ ⊆
      Metric.ball (0 : RealConeModel κ ι) 2 := by
    intro ρ hρ y hy
    rw [Metric.mem_ball] at hy ⊢
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ < ρ + 1 := add_lt_add hy hx1
      _ ≤ 2 := by linarith
  constructor
  · intro ρ hρ hρR
    obtain ⟨τ, K, hK0, hKA, hestρ⟩ := hest x hx
    obtain ⟨hiCone, hbound⟩ := hestρ ρ hρ hρR
    have hi : IntegrableOn (fun y => (D.eval U y - τ) ^ 2) (Metric.ball x ρ) volume :=
      hiCone.mono_set (hEsub ρ)
    have hmeas' : AEStronglyMeasurable (D.eval U) (volume.restrict (Metric.ball x ρ)) :=
      hmeas.mono_measure (Measure.restrict_mono (h2sub ρ hρR) le_rfl)
    have hmeasSub : AEStronglyMeasurable (fun y => D.eval U y - τ)
        (volume.restrict (Metric.ball x ρ)) := hmeas'.sub aestronglyMeasurable_const
    have hmemSub : MemLp (fun y => D.eval U y - τ) 2 (volume.restrict (Metric.ball x ρ)) :=
      (memLp_two_iff_integrable_sq hmeasSub).mpr hi
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball x ρ)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hmemConst : MemLp (fun _ : RealConeModel κ ι => τ) 2
        (volume.restrict (Metric.ball x ρ)) := memLp_const τ
    have heq : (fun y => D.eval U y - τ) + (fun _ : RealConeModel κ ι => τ) =
        D.eval U := by
      funext y
      simp
    rw [← heq]
    exact hmemSub.add hmemConst
  · intro ρ hρ hρR
    obtain ⟨τ, K, hK0, hKA, hestρ⟩ := hest x hx
    obtain ⟨hiCone, hbound⟩ := hestρ ρ hρ hρR
    refine ⟨τ, ?_⟩
    have hIntMono : ∫ y in Metric.ball x ρ, (D.eval U y - τ) ^ 2 ≤
        ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
          (D.eval U y - τ) ^ 2 :=
      setIntegral_mono_set hiCone (Eventually.of_forall fun y => sq_nonneg _)
        (Eventually.of_forall (hEsub ρ))
    have hscale : m7ScaledNormSq (fun y => D.eval U y - τ) (Metric.ball x ρ) ρ ≤
        (ρ ^ d)⁻¹ * ∫ y in
          ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
          (D.eval U y - τ) ^ 2 := by
      unfold m7ScaledNormSq
      rw [hfin]
      exact mul_le_mul_of_nonneg_left hIntMono (inv_nonneg.mpr (pow_nonneg hρ.le d))
    calc Real.sqrt (m7ScaledNormSq (fun y => D.eval U y - τ) (Metric.ball x ρ) ρ)
        ≤ Real.sqrt ((ρ ^ d)⁻¹ * ∫ y in
          ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
          (D.eval U y - τ) ^ 2) := Real.sqrt_le_sqrt hscale
      _ ≤ K * ρ ^ α := hbound
      _ ≤ A * ρ ^ α := mul_le_mul_of_nonneg_right hKA (Real.rpow_nonneg hρ.le α)


end ConicalKahler.Sobolev.M7Schauder

namespace ConicalKahler.Sobolev.M7Schauder

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal
open RealConeModel
open ConicalKahler.Sobolev.M7Campanato

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

/-- **Hölder continuity of all coordinate second derivatives.**  This is the pointwise
Campanato--Morrey upgrade of `ConicalKahler.Sobolev.theorem_1_1`, with the full Hölder
constant of `f` on the right-hand side and with the original regular representative. -/
theorem m7_holder_second_derivatives [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ}
    (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    (hα0 : 0 < α) (hαμ : α < μ) :
    ∃ C : ℝ, ∀ (f : RealConeModel κ ι → ℝ)
      (F : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)))
      (u : L2Pair volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) (H₀ : ℝ),
      (∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 2,
        ∀ z ∈ Metric.ball (0 : RealConeModel κ ι) 2,
          |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι)
            (ConeProduct.mk z) ^ α) →
      (F : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)]
        (fun x => f ((coordIso e).symm x)) →
      (coneCoeff β e).IsWeakSolution (-F) u →
      ∃ U : RealConeModel κ ι → ℝ, IsRep e u U ∧
        ∀ D : D2Op β ι,
          ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 1 ∩ regularModel κ ι,
          ∀ z ∈ Metric.ball (0 : RealConeModel κ ι) 1 ∩ regularModel κ ι,
            |D.eval U y - D.eval U z| ≤
              C * (|f 0| + H₀ + ‖u.fst‖) *
                dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk z) ^ α := by
  obtain ⟨C₀, hC₀⟩ := theorem_1_1 hd β hβ e hμ1 hμ hα0 hαμ
  set l : ℝ := ConeProduct.lowerConst β with hl
  have hl0 : 0 < l := by rw [hl]; exact ConeProduct.lowerConst_pos β
  refine ⟨(32 * m7SmallConst (E := RealConeModel κ ι) α) * (2 * |C₀|) * (l⁻¹) ^ α, ?_⟩
  intro f F u H₀ hH hF hu
  have hH0 : 0 ≤ H₀ := m7_holderConst_nonneg β e hα0 hH
  haveI : Nonempty (RealConeIndex κ ι) := by
    have hc : Fintype.card (RealConeIndex κ ι) = d := by
      rw [← Fintype.card_fin d]
      exact Fintype.card_congr e
    exact Fintype.card_pos_iff.mp (by rw [hc]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  haveI : Nontrivial (RealConeModel κ ι) := inferInstance
  obtain ⟨U, hU, hest⟩ := hC₀ f F u ⟨H₀, hH⟩ hF hu
  refine ⟨U, hU, ?_⟩
  intro D
  obtain ⟨hmeas, hcont⟩ := m7_eval_measurable_and_continuous hU.contDiffOn D
  set N : ℝ := |f 0| + H₀ + ‖u.fst‖ with hNdef
  have hN : 0 ≤ N := by rw [hNdef]; positivity
  set A : ℝ := 2 * |C₀| * N with hAdef
  have hA : 0 ≤ A := by rw [hAdef]; positivity
  have h0mem : (0 : RealConeModel κ ι) ∈ Metric.ball (0 : RealConeModel κ ι) 2 := by
    simp
  have hlocalH : ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1, ∀ y,
      dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
        |f y - f x| ≤ H₀ * dist (ConeProduct.mk x : ConeProduct β ι)
          (ConeProduct.mk y) ^ α := by
    intro x hx y hy
    have hx2 : x ∈ Metric.ball (0 : RealConeModel κ ι) 2 :=
      Metric.ball_subset_ball (by norm_num) hx
    have h0x : dist (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)
        (ConeProduct.mk x) = ‖x‖ := by
      rw [ConeProduct.dist_of_cone_eq_zero (fun a => cone_zero a), zero_sub, norm_neg]
    have h0y : dist (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)
        (ConeProduct.mk y) = ‖y‖ := by
      rw [ConeProduct.dist_of_cone_eq_zero (fun a => cone_zero a), zero_sub, norm_neg]
    have hy2 : y ∈ Metric.ball (0 : RealConeModel κ ι) 2 := by
      have htriangle := dist_triangle (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)
        (ConeProduct.mk x) (ConeProduct.mk y)
      rw [h0x, h0y] at htriangle
      have hxnorm : ‖x‖ < 1 := by simpa using hx
      rw [mem_ball_zero_iff]
      linarith
    have h := hH y hy2 x hx2
    rwa [dist_comm (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk x)] at h
  have huniform : ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1, ∃ τ K : ℝ,
      0 ≤ K ∧ K ≤ A ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
        IntegrableOn (fun y => (D.eval U y - τ) ^ 2)
          (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) ∧
        Real.sqrt ((ρ ^ d)⁻¹ * ∫ y in
          ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
          (D.eval U y - τ) ^ 2) ≤ K * ρ ^ α := by
    intro x hx
    obtain ⟨τ, K, hK0, hKbound, hρ⟩ := hest x hx H₀ hH0 (hlocalH x hx) D
    have hx2 : x ∈ Metric.ball (0 : RealConeModel κ ι) 2 :=
      Metric.ball_subset_ball (by norm_num) hx
    have hxnorm : ‖x‖ < 1 := by simpa using hx
    have hdist0 : dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι) = ‖x‖ := by
      rw [dist_comm]
      simpa using ConeProduct.dist_of_cone_eq_zero (fun a => cone_zero a) x
    have hpow : (dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)) ^ α ≤ 1 := by
      rw [hdist0]
      exact Real.rpow_le_one (norm_nonneg _) hxnorm.le hα0.le
    have hdiff : |f x - f 0| ≤ H₀ := by
      calc |f x - f 0| ≤ H₀ * (dist (ConeProduct.mk x : ConeProduct β ι)
          (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)) ^ α := hH x hx2 0 h0mem
        _ ≤ H₀ * 1 := mul_le_mul_of_nonneg_left hpow hH0
        _ = H₀ := mul_one _
    have hfx : |f x| ≤ |f 0| + H₀ := by
      calc |f x| = |f 0 + (f x - f 0)| := by ring_nf
        _ ≤ |f 0| + |f x - f 0| := abs_add_le _ _
        _ ≤ |f 0| + H₀ := add_le_add le_rfl hdiff
    have hS0 : 0 ≤ |f x| + H₀ + ‖u.fst‖ := by positivity
    have hsum : |f x| + H₀ + ‖u.fst‖ ≤ 2 * N := by
      rw [hNdef]
      linarith [abs_nonneg (f 0), norm_nonneg u.fst]
    have hKA : K ≤ A := by
      calc K ≤ |τ| + K := by linarith [abs_nonneg τ]
        _ ≤ C₀ * (|f x| + H₀ + ‖u.fst‖) := hKbound
        _ ≤ |C₀| * (|f x| + H₀ + ‖u.fst‖) :=
          mul_le_mul_of_nonneg_right (le_abs_self C₀) hS0
        _ ≤ |C₀| * (2 * N) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        _ = A := by rw [hAdef]; ring
    exact ⟨τ, K, hK0, hKA, hρ⟩
  have hdata := m7ballData_of_estimate hβ e hmeas huniform
  obtain ⟨g', hg'_spec, hg'holder, hg'eq⟩ :=
    m7_campanato_holder_unit (E := RealConeModel κ ι) hα0 hA hdata
  intro y hy z hz
  have hy2 : y ∈ Metric.ball (0 : RealConeModel κ ι) 2 :=
    Metric.ball_subset_ball (by norm_num) hy.1
  have hz2 : z ∈ Metric.ball (0 : RealConeModel κ ι) 2 :=
    Metric.ball_subset_ball (by norm_num) hz.1
  have hcontY : ContinuousAt (D.eval U) y := hcont.continuousAt
    ((isOpen_ball.inter isOpen_regularModel).mem_nhds ⟨hy2, hy.2⟩)
  have hcontZ : ContinuousAt (D.eval U) z := hcont.continuousAt
    ((isOpen_ball.inter isOpen_regularModel).mem_nhds ⟨hz2, hz.2⟩)
  have hhold := hg'holder y hy.1 z hz.1
  rw [hg'eq y hy.1 hcontY, hg'eq z hz.1 hcontZ] at hhold
  have hldist : dist y z ≤ l⁻¹ *
      dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk z) := by
    rw [dist_eq_norm]
    have h := (ConeProduct.dist_bounds_uniform (β := β) y z).1
    rw [← hl] at h
    calc ‖y - z‖ = l⁻¹ * (l * ‖y - z‖) := by field_simp [hl0.ne']
      _ ≤ l⁻¹ * dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk z) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hl0.le)
  have hpow : dist y z ^ α ≤ (l⁻¹) ^ α *
      dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk z) ^ α := by
    calc dist y z ^ α ≤ (l⁻¹ * dist (ConeProduct.mk y : ConeProduct β ι)
        (ConeProduct.mk z)) ^ α :=
      Real.rpow_le_rpow dist_nonneg hldist hα0.le
      _ = (l⁻¹) ^ α * dist (ConeProduct.mk y : ConeProduct β ι)
        (ConeProduct.mk z) ^ α :=
        Real.mul_rpow (inv_nonneg.mpr hl0.le) dist_nonneg
  have hCamp0 : 0 ≤ 32 * m7SmallConst (E := RealConeModel κ ι) α :=
    mul_nonneg (by norm_num) (m7SmallConst_nonneg hα0)
  calc |D.eval U y - D.eval U z| ≤
      (32 * m7SmallConst (E := RealConeModel κ ι) α) * (A * dist y z ^ α) := hhold
    _ ≤ (32 * m7SmallConst (E := RealConeModel κ ι) α) *
        (A * ((l⁻¹) ^ α * dist (ConeProduct.mk y : ConeProduct β ι)
          (ConeProduct.mk z) ^ α)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hA) hCamp0
    _ = ((32 * m7SmallConst (E := RealConeModel κ ι) α) * (2 * |C₀|) * (l⁻¹) ^ α) *
        N * dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk z) ^ α := by
      rw [hAdef, hNdef]
      ring


end ConicalKahler.Sobolev.M7Schauder
