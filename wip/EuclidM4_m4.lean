import ConicalKahler.Schauder.Euclid

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma m4x_scaledNormSq_eq_mul_norm_sq [NeZero d] {f : 𝔼 → ℝ} {B : Set 𝔼} {ρ : ℝ}
    (hf : MemLp f 2 (volume.restrict B)) :
    scaledNormSq f B ρ = (ρ ^ d)⁻¹ * ‖hf.toLp f‖ ^ 2 := by
  rw [scaledNormSq, norm_toLp_sq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs, sq_abs]

lemma m4x_sqrt_scaledNormSq_add_le [NeZero d] {f g : 𝔼 → ℝ} {B : Set 𝔼} {ρ : ℝ}
    (hρ : 0 < ρ) (hf : MemLp f 2 (volume.restrict B))
    (hg : MemLp g 2 (volume.restrict B)) :
    √(scaledNormSq (fun x => f x + g x) B ρ) ≤
      √(scaledNormSq f B ρ) + √(scaledNormSq g B ρ) := by
  let hfg : MemLp (fun x => f x + g x) 2 (volume.restrict B) := hf.add hg
  have hto : hfg.toLp (fun x => f x + g x) = hf.toLp f + hg.toLp g := hf.toLp_add hg
  have hnv : ‖hfg.toLp (fun x => f x + g x)‖ ≤ ‖hf.toLp f‖ + ‖hg.toLp g‖ := by
    rw [hto]; exact norm_add_le _ _
  have hfac_nonneg : 0 ≤ √((ρ ^ d)⁻¹) := Real.sqrt_nonneg _
  have hsqrt : ∀ (u : 𝔼 → ℝ) (hu : MemLp u 2 (volume.restrict B)),
      √(scaledNormSq u B ρ) = √((ρ ^ d)⁻¹) * ‖hu.toLp u‖ := by
    intro u hu
    rw [m4x_scaledNormSq_eq_mul_norm_sq hu, Real.sqrt_mul (inv_nonneg.mpr (pow_pos hρ d).le),
      Real.sqrt_sq (norm_nonneg _)]
  calc √(scaledNormSq (fun x => f x + g x) B ρ)
      = √((ρ ^ d)⁻¹) * ‖hfg.toLp (fun x => f x + g x)‖ := hsqrt _ hfg
    _ ≤ √((ρ ^ d)⁻¹) * (‖hf.toLp f‖ + ‖hg.toLp g‖) :=
        mul_le_mul_of_nonneg_left hnv hfac_nonneg
    _ = √((ρ ^ d)⁻¹) * ‖hf.toLp f‖ + √((ρ ^ d)⁻¹) * ‖hg.toLp g‖ := by ring
    _ = √(scaledNormSq f B ρ) + √(scaledNormSq g B ρ) := by
        rw [hsqrt f hf, hsqrt g hg]

lemma m4x_sqrt_scaledNormSq_sub_le [NeZero d] {f g : 𝔼 → ℝ} {B : Set 𝔼} {ρ : ℝ}
    (hρ : 0 < ρ) (hf : MemLp f 2 (volume.restrict B))
    (hg : MemLp g 2 (volume.restrict B)) :
    √(scaledNormSq (fun x => f x - g x) B ρ) ≤
      √(scaledNormSq f B ρ) + √(scaledNormSq g B ρ) := by
  let hfg : MemLp (fun x => f x - g x) 2 (volume.restrict B) := hf.sub hg
  have hto : hfg.toLp (fun x => f x - g x) = hf.toLp f - hg.toLp g := hf.toLp_sub hg
  have hnv : ‖hfg.toLp (fun x => f x - g x)‖ ≤ ‖hf.toLp f‖ + ‖hg.toLp g‖ := by
    rw [hto]; exact norm_sub_le _ _
  have hfac_nonneg : 0 ≤ √((ρ ^ d)⁻¹) := Real.sqrt_nonneg _
  have hsqrt : ∀ (u : 𝔼 → ℝ) (hu : MemLp u 2 (volume.restrict B)),
      √(scaledNormSq u B ρ) = √((ρ ^ d)⁻¹) * ‖hu.toLp u‖ := by
    intro u hu
    rw [m4x_scaledNormSq_eq_mul_norm_sq hu, Real.sqrt_mul (inv_nonneg.mpr (pow_pos hρ d).le),
      Real.sqrt_sq (norm_nonneg _)]
  calc √(scaledNormSq (fun x => f x - g x) B ρ)
      = √((ρ ^ d)⁻¹) * ‖hfg.toLp (fun x => f x - g x)‖ := hsqrt _ hfg
    _ ≤ √((ρ ^ d)⁻¹) * (‖hf.toLp f‖ + ‖hg.toLp g‖) :=
        mul_le_mul_of_nonneg_left hnv hfac_nonneg
    _ = √((ρ ^ d)⁻¹) * ‖hf.toLp f‖ + √((ρ ^ d)⁻¹) * ‖hg.toLp g‖ := by ring
    _ = √(scaledNormSq f B ρ) + √(scaledNormSq g B ρ) := by
        rw [hsqrt f hf, hsqrt g hg]

lemma m4x_scaledNormSq_le_of_ae_bound [NeZero d] {f : 𝔼 → ℝ} {B : Set 𝔼} {ρ c : ℝ}
    [IsFiniteMeasure (volume.restrict B)]
    (hρ : 0 < ρ) (hc : 0 ≤ c) (hf : MemLp f 2 (volume.restrict B))
    (hbound : ∀ᵐ x ∂volume.restrict B, |f x| ≤ c) :
    √(scaledNormSq f B ρ) ≤ c * Real.sqrt ((volume B).toReal) * √((ρ ^ d)⁻¹) := by
  have hint : IntegrableOn (fun x => f x ^ 2) B volume := hf.integrable_sq
  have hle : ∀ᵐ x ∂volume.restrict B, f x ^ 2 ≤ c ^ 2 := by
    filter_upwards [hbound] with x hx
    have h := pow_le_pow_left₀ (abs_nonneg (f x)) hx 2
    rwa [sq_abs] at h
  have hcint : IntegrableOn (fun _ : 𝔼 => c ^ 2) B volume := by
    rw [IntegrableOn]
    exact integrable_const (μ := volume.restrict B) (c ^ 2)
  have hmono : ∫ x in B, f x ^ 2 ≤ ∫ x in B, c ^ 2 :=
    integral_mono_ae hint hcint hle
  have hconst : ∫ x in B, c ^ 2 = (volume B).toReal * c ^ 2 := by
    rw [setIntegral_const, smul_eq_mul]
    rfl
  have hscaled : scaledNormSq f B ρ ≤ (ρ ^ d)⁻¹ * ((volume B).toReal * c ^ 2) := by
    unfold scaledNormSq
    exact mul_le_mul_of_nonneg_left (hmono.trans_eq hconst) (inv_nonneg.mpr (pow_pos hρ d).le)
  have hsqrt := Real.sqrt_le_sqrt hscaled
  have h1 : √((ρ ^ d)⁻¹ * ((volume B).toReal * c ^ 2)) =
      c * Real.sqrt ((volume B).toReal) * √((ρ ^ d)⁻¹) := by
    have hfac : (ρ ^ d)⁻¹ * ((volume B).toReal * c ^ 2) =
        c ^ 2 * (volume B).toReal * (ρ ^ d)⁻¹ := by ring
    rw [hfac]
    have hc2 : Real.sqrt (c ^ 2 * (volume B).toReal * (ρ ^ d)⁻¹) =
        Real.sqrt (c ^ 2 * (volume B).toReal) * √((ρ ^ d)⁻¹) :=
      Real.sqrt_mul (mul_nonneg (sq_nonneg c) ENNReal.toReal_nonneg) _
    rw [hc2, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  exact hsqrt.trans_eq h1

lemma m4x_sqrt_scaledNormSq_const_bound_ball [NeZero d] {y : 𝔼} {r c : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) {f : 𝔼 → ℝ} (hf : MemLp f 2 (volume.restrict (Metric.ball y r)))
    (hbound : ∀ᵐ x ∂volume.restrict (Metric.ball y r), |f x| ≤ c) :
    √(scaledNormSq f (Metric.ball y r) r) ≤
      c * Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball y r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h := m4x_scaledNormSq_le_of_ae_bound (B := Metric.ball y r) hr hc hf hbound
  have hvol := m5_volume_ball_real (d := d) y hr
  have hcancel : Real.sqrt (r ^ d * (volume (Metric.ball (0 : 𝔼) 1)).toReal) *
      √((r ^ d)⁻¹) = Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) := by
    rw [Real.sqrt_mul (pow_nonneg hr.le d), Real.sqrt_inv]
    have hp : √(r ^ d) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hr d)).ne'
    field_simp [hp]
  calc √(scaledNormSq f (Metric.ball y r) r)
      ≤ c * Real.sqrt ((volume (Metric.ball y r)).toReal) * √((r ^ d)⁻¹) := h
    _ = c * Real.sqrt (r ^ d * (volume (Metric.ball (0 : 𝔼) 1)).toReal) *
          √((r ^ d)⁻¹) := by
        rw [show (volume (Metric.ball y r)).toReal =
          r ^ d * (volume (Metric.ball (0 : 𝔼) 1)).toReal from hvol]
    _ = c * (Real.sqrt (r ^ d * (volume (Metric.ball (0 : 𝔼) 1)).toReal) *
          √((r ^ d)⁻¹)) := by ring
    _ = c * Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) := by rw [hcancel]

lemma m4x_scaledNormSq_shift [NeZero d] {f : 𝔼 → ℝ} (y : 𝔼) {s : ℝ} (hs : 0 < s) :
    scaledNormSq (fun z => f (y + z)) (Metric.ball 0 s) s =
      scaledNormSq f (Metric.ball y s) s := by
  unfold scaledNormSq
  congr 1
  have hdom : (· + y) ⁻¹' Metric.ball y s = Metric.ball (0 : 𝔼) s := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  have h' : (∫ z in Metric.ball 0 s, f (y + z) ^ 2) =
      ∫ x in Metric.ball y s, f x ^ 2 := by
    have h2 := setIntegral_comp_add (v := y) (Ω := Metric.ball y s)
      (Ω' := Metric.ball (0 : 𝔼) s) measurableSet_ball hdom (fun x => f x ^ 2)
    simpa [add_comm] using h2
  exact h'

lemma m4x_pow_div_two_rpow {a : ℝ} (ha : 0 < a) (p : ℝ) (n : ℕ) :
    (a ^ (n + 1) : ℝ) ^ p = (a ^ p) ^ (n + 1) := by
  rw [← Real.rpow_natCast a (n + 1), ← Real.rpow_mul ha.le,
    ← Real.rpow_natCast (a ^ p) (n + 1), ← Real.rpow_mul ha.le]
  congr 1
  push_cast
  ring

lemma m4x_geom_rpow_summable_bound {p σ r : ℝ} (hp : 0 < p) (hσ : 0 < σ) (hσr : σ ≤ 2 * r) :
    Summable (fun k : ℕ => (σ / (2 : ℝ) ^ (k + 1)) ^ p) ∧
    (∑' k : ℕ, (σ / (2 : ℝ) ^ (k + 1)) ^ p) ≤
      r ^ p * (1 - (1 / 2 : ℝ) ^ p)⁻¹ := by
  set q : ℝ := (1 / 2 : ℝ) ^ p with hqdef
  have hq_nonneg : 0 ≤ q := Real.rpow_nonneg (by norm_num) p
  have hq_lt_one : q < 1 := by
    have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hp
    simpa [q] using h
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) p
  have hsum_q : Summable (fun k : ℕ => q ^ k) :=
    summable_geometric_of_lt_one hq_nonneg hq_lt_one
  have hsum_shift : Summable (fun k : ℕ => q ^ (k + 1)) := by
    have h := hsum_q.mul_left q
    simpa [pow_succ'] using h
  have hgeom_shift : ∑' k : ℕ, q ^ (k + 1) = q / (1 - q) := by
    calc ∑' k : ℕ, q ^ (k + 1)
        = ∑' k : ℕ, q * q ^ k := by
          congr 1; funext k; rw [pow_succ']
      _ = q * ∑' k : ℕ, q ^ k := tsum_mul_left
      _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq_nonneg hq_lt_one]
      _ = q / (1 - q) := by ring
  have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have h2pq : (2 : ℝ) ^ p * q = 1 := by
    rw [hqdef, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hterm : ∀ k : ℕ, (σ / (2 : ℝ) ^ (k + 1)) ^ p = σ ^ p * q ^ (k + 1) := by
    intro k
    rw [Real.div_rpow hσ.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
      m4x_pow_div_two_rpow (by norm_num : (0 : ℝ) < 2) p k]
    have hpow_mul : ((2 : ℝ) ^ p) ^ (k + 1) * q ^ (k + 1) = 1 := by
      rw [← mul_pow, h2pq, one_pow]
    rw [div_eq_mul_inv]
    congr 1
    exact inv_eq_of_mul_eq_one_right hpow_mul
  have hfun : (fun k : ℕ => (σ / (2 : ℝ) ^ (k + 1)) ^ p) =
      fun k : ℕ => σ ^ p * q ^ (k + 1) := funext hterm
  have hsum : Summable (fun k : ℕ => (σ / (2 : ℝ) ^ (k + 1)) ^ p) := by
    rw [hfun]
    exact hsum_shift.mul_left (σ ^ p)
  refine ⟨hsum, ?_⟩
  have hval : (∑' k : ℕ, (σ / (2 : ℝ) ^ (k + 1)) ^ p) = σ ^ p * (q / (1 - q)) := by
    rw [hfun, tsum_mul_left, hgeom_shift]
  have hr : 0 < r := by linarith
  have hqdiv_nonneg : 0 ≤ q / (1 - q) := div_nonneg hq_nonneg (by linarith)
  have hσpow : σ ^ p ≤ (2 * r) ^ p := Real.rpow_le_rpow hσ.le hσr hp.le
  have h2r : (2 * r) ^ p = (2 : ℝ) ^ p * r ^ p :=
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le
  have hbound : σ ^ p * (q / (1 - q)) ≤ (2 * r) ^ p * (q / (1 - q)) :=
    mul_le_mul_of_nonneg_right hσpow hqdiv_nonneg
  have hcancel : (2 * r) ^ p * q = r ^ p := by
    rw [h2r]
    calc (2 : ℝ) ^ p * r ^ p * q = r ^ p * ((2 : ℝ) ^ p * q) := by ring
      _ = r ^ p := by rw [h2pq, mul_one]
  calc (∑' k : ℕ, (σ / (2 : ℝ) ^ (k + 1)) ^ p)
      = σ ^ p * (q / (1 - q)) := hval
    _ ≤ (2 * r) ^ p * (q / (1 - q)) := hbound
    _ = ((2 * r) ^ p * q) / (1 - q) := by ring
    _ = r ^ p / (1 - q) := by rw [hcancel]
    _ = r ^ p * (1 - q)⁻¹ := by ring
    _ = r ^ p * (1 - (1 / 2 : ℝ) ^ p)⁻¹ := rfl

lemma m4x_R_shift (σ : ℝ) (m j : ℕ) :
    σ / (2 : ℝ) ^ (m + j + 1) = (σ / (2 : ℝ) ^ m) / (2 : ℝ) ^ (j + 1) := by
  rw [div_div, ← pow_add]
  congr 1

lemma m4x_summable_tsum_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {p σ r C : ℝ} (hp : 0 < p) (hσ : 0 < σ) (hr : 0 < r) (hσr : σ ≤ 2 * r) (hC : 0 ≤ C)
    {a : ℕ → E} (ha : ∀ k : ℕ, ‖a k‖ ≤ C * (σ / (2 : ℝ) ^ (k + 1)) ^ p) :
    Summable a ∧ (∑' k : ℕ, ‖a k‖) ≤ C * (r ^ p * (1 - (1 / 2 : ℝ) ^ p)⁻¹) := by
  obtain ⟨hgeom_sum, hgeom_le⟩ := m4x_geom_rpow_summable_bound hp hσ hσr
  have hmaj_sum : Summable (fun k : ℕ => C * (σ / (2 : ℝ) ^ (k + 1)) ^ p) :=
    hgeom_sum.mul_left C
  have hnorm_sum : Summable (fun k : ℕ => ‖a k‖) := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ha k) hmaj_sum
  have hsum_a : Summable a := Summable.of_norm hnorm_sum
  refine ⟨hsum_a, ?_⟩
  calc (∑' k : ℕ, ‖a k‖)
      ≤ ∑' k : ℕ, C * (σ / (2 : ℝ) ^ (k + 1)) ^ p :=
        Summable.tsum_le_tsum (fun k => ha k) hnorm_sum hmaj_sum
    _ = C * ∑' k : ℕ, (σ / (2 : ℝ) ^ (k + 1)) ^ p := tsum_mul_left
    _ ≤ C * (r ^ p * (1 - (1 / 2 : ℝ) ^ p)⁻¹) :=
        mul_le_mul_of_nonneg_left hgeom_le hC


lemma m4x_inv_mul_rpow {R a : ℝ} (hR : 0 < R) :
    R⁻¹ * R ^ (a + 1) = R ^ a := by
  have h : R ^ (a + 1) = R ^ a * R := by
    rw [Real.rpow_add hR a 1, Real.rpow_one]
  rw [h]
  field_simp [hR.ne']

lemma m4x_inv_sq_mul_rpow {R a : ℝ} (hR : 0 < R) :
    R⁻¹ ^ 2 * R ^ (a + 2) = R ^ a := by
  have h : R ^ (a + 2) = R ^ a * R ^ (2 : ℝ) := by
    rw [show a + 2 = a + (2 : ℝ) by ring, Real.rpow_add hR]
  have hR2 : R ^ (2 : ℝ) = R ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h, hR2]
  field_simp [hR.ne']

def m4x_H2Bound (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (Cpoly : ℝ) : Prop :=
  ∀ P ∈ explicitH2 (ι := ι) β, ∀ R : ℝ, 0 < R →
    |P 0| ≤ Cpoly * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
      (Metric.ball (0 : 𝔼) R) R) ∧
    ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖ ≤
      Cpoly * R⁻¹ * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R) ∧
    ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ ≤
      Cpoly * R⁻¹ ^ 2 * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R)

lemma m4x_coeff_bounds [IsEmpty κ] [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {Cpoly : ℝ} (hCpoly : 0 ≤ Cpoly)
    (hbound : m4x_H2Bound (ι := ι) β e Cpoly) {α : ℝ}
    {P : RealConeModel κ ι → ℝ} (hP : P ∈ explicitH2 (ι := ι) β)
    {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hN : √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R) ≤ B * R ^ (2 + α)) :
    |P 0| ≤ Cpoly * B * R ^ (2 + α) ∧
    ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖ ≤ Cpoly * B * R ^ (1 + α) ∧
    ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ ≤
      Cpoly * B * R ^ α := by
  obtain ⟨hb0, hb1, hb2⟩ := hbound P hP R hR
  refine ⟨?_, ?_, ?_⟩
  · calc |P 0| ≤ Cpoly * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R) := hb0
      _ ≤ Cpoly * (B * R ^ (2 + α)) := mul_le_mul_of_nonneg_left hN hCpoly
      _ = Cpoly * B * R ^ (2 + α) := by ring
  · calc ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖
        ≤ Cpoly * R⁻¹ * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
            (Metric.ball (0 : 𝔼) R) R) := hb1
      _ ≤ Cpoly * R⁻¹ * (B * R ^ (2 + α)) := by
          gcongr
      _ = Cpoly * B * (R⁻¹ * R ^ ((1 + α) + 1)) := by ring
      _ = Cpoly * B * R ^ (1 + α) := by rw [m4x_inv_mul_rpow hR]
  · calc ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖
        ≤ Cpoly * R⁻¹ ^ 2 * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
            (Metric.ball (0 : 𝔼) R) R) := hb2
      _ ≤ Cpoly * R⁻¹ ^ 2 * (B * R ^ (2 + α)) := by
          gcongr
      _ = Cpoly * B * (R⁻¹ ^ 2 * R ^ (α + 2)) := by ring
      _ = Cpoly * B * R ^ α := by rw [m4x_inv_sq_mul_rpow hR]

lemma m4x_single_P_pointwise_bound [IsEmpty κ] [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {Cpoly : ℝ} (hCpoly : 0 ≤ Cpoly)
    (hbound : m4x_H2Bound (ι := ι) β e Cpoly) {α : ℝ}
    {P : RealConeModel κ ι → ℝ} (hP : P ∈ explicitH2 (ι := ι) β)
    {R B r : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hN : √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R) ≤ B * R ^ (2 + α))
    {x : 𝔼} (hx : ‖x‖ ≤ r) :
    |P ((coordIso e).symm x)| ≤
      Cpoly * B * (R ^ (2 + α) + r * R ^ (1 + α) + (1 / 2 : ℝ) * r ^ 2 * R ^ α) := by
  set fP : 𝔼 → ℝ := fun y => P ((coordIso e).symm y) with hfP
  obtain ⟨hc0, hc1, hc2⟩ := m4x_coeff_bounds (κ := κ) (ι := ι) (d := d) hCpoly hbound hP hR hB hN
  have hquad := m5_isQuadPoly_of_mem_explicitH2 (κ := κ) (ι := ι) β e hP
  rcases hquad with ⟨c, l, B0, hrep⟩
  have htaylor : fP x = fP 0 + fderiv ℝ fP 0 x +
      (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ fP) 0) x x :=
    m5_taylor_of_quad hrep x
  have hf0 : fP 0 = P 0 := by simp [fP]
  have hc0' : |fP 0| ≤ Cpoly * B * R ^ (2 + α) := by
    rw [hf0]; exact hc0
  have hxnorm : 0 ≤ ‖x‖ := norm_nonneg _
  have hr_nonneg : 0 ≤ r := le_trans hxnorm hx
  have hLx : |fderiv ℝ fP 0 x| ≤ (Cpoly * B * R ^ (1 + α)) * r := by
    calc |fderiv ℝ fP 0 x| = ‖fderiv ℝ fP 0 x‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ fP 0‖ * ‖x‖ := (fderiv ℝ fP 0).le_opNorm x
      _ ≤ (Cpoly * B * R ^ (1 + α)) * r := by
          gcongr
  have hQxx : |(fderiv ℝ (fderiv ℝ fP) 0) x x| ≤ (Cpoly * B * R ^ α) * r ^ 2 := by
    calc |(fderiv ℝ (fderiv ℝ fP) 0) x x|
        = ‖(fderiv ℝ (fderiv ℝ fP) 0) x x‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖(fderiv ℝ (fderiv ℝ fP) 0) x‖ * ‖x‖ :=
          ((fderiv ℝ (fderiv ℝ fP) 0) x).le_opNorm x
      _ ≤ (‖fderiv ℝ (fderiv ℝ fP) 0‖ * ‖x‖) * ‖x‖ := by
          gcongr
          exact (fderiv ℝ (fderiv ℝ fP) 0).le_opNorm x
      _ = ‖fderiv ℝ (fderiv ℝ fP) 0‖ * ‖x‖ ^ 2 := by ring
      _ ≤ (Cpoly * B * R ^ α) * r ^ 2 := by
          gcongr
  have hQxx' : |(1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ fP) 0) x x| ≤
      (1 / 2 : ℝ) * ((Cpoly * B * R ^ α) * r ^ 2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    gcongr
  have htri : |fP x| ≤ |fP 0| + |fderiv ℝ fP 0 x| +
      |(1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ fP) 0) x x| := by
    rw [htaylor]
    calc |fP 0 + fderiv ℝ fP 0 x + (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ fP) 0) x x|
        ≤ |fP 0 + fderiv ℝ fP 0 x| +
            |(1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ fP) 0) x x| := abs_add_le _ _
      _ ≤ |fP 0| + |fderiv ℝ fP 0 x| +
            |(1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ fP) 0) x x| := by
          linarith [abs_add_le (fP 0) (fderiv ℝ fP 0 x)]
  have hsum_le : |fP 0| + |fderiv ℝ fP 0 x| +
      |(1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ fP) 0) x x| ≤
      Cpoly * B * R ^ (2 + α) + Cpoly * B * R ^ (1 + α) * r +
        (1 / 2 : ℝ) * (Cpoly * B * R ^ α * r ^ 2) :=
    add_le_add (add_le_add hc0' hLx) hQxx'
  have hmain := htri.trans hsum_le
  have htarget : Cpoly * B * (R ^ (2 + α) + r * R ^ (1 + α) +
      (1 / 2 : ℝ) * r ^ 2 * R ^ α) =
      Cpoly * B * R ^ (2 + α) + Cpoly * B * R ^ (1 + α) * r +
        (1 / 2 : ℝ) * (Cpoly * B * R ^ α * r ^ 2) := by ring
  rw [htarget]
  simpa [hfP] using hmain


lemma m4x_r_mul_rpow {r : ℝ} (hr : 0 < r) (a : ℝ) :
    r * r ^ a = r ^ (a + 1) := by
  calc r * r ^ a = r ^ (1 : ℝ) * r ^ a := by rw [Real.rpow_one]
    _ = r ^ ((1 : ℝ) + a) := (Real.rpow_add hr 1 a).symm
    _ = r ^ (a + 1) := by ring_nf

lemma m4x_rpow_two_mul_rpow {r : ℝ} (hr : 0 < r) (a : ℝ) :
    r ^ 2 * r ^ a = r ^ (a + 2) := by
  have hr2 : r ^ 2 = r ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hr2, ← Real.rpow_add hr]
  congr 1
  ring

lemma m4x_series_pointwise_bound [IsEmpty κ] [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {Cpoly : ℝ} (hCpoly : 0 ≤ Cpoly)
    (hbound : m4x_H2Bound (ι := ι) β e Cpoly) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (σ B r : ℝ), 0 < σ → 0 ≤ B → 0 < r → σ ≤ 2 * r →
      ∀ (P : ℕ → RealConeModel κ ι → ℝ), (∀ k, P k ∈ explicitH2 (ι := ι) β) →
      (∀ k, √(scaledNormSq (fun x : 𝔼 => P k ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) (σ / (2 : ℝ) ^ (k + 1))) (σ / (2 : ℝ) ^ (k + 1))) ≤
          B * (σ / (2 : ℝ) ^ (k + 1)) ^ (2 + α)) →
      (∀ x : 𝔼, ‖x‖ ≤ r → Summable fun k => P k ((coordIso e).symm x)) ∧
      (∀ x : 𝔼, ‖x‖ ≤ r → |∑' k, P k ((coordIso e).symm x)| ≤ Cs * B * r ^ (2 + α)) := by
  classical
  let G : ℝ → ℝ := fun p => (1 - (1 / 2 : ℝ) ^ p)⁻¹
  have hGpos : ∀ p : ℝ, 0 < p → 0 < G p := by
    intro p hp
    have hlt : (1 / 2 : ℝ) ^ p < 1 := by
      have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hp
      simpa using h
    have hsub : 0 < 1 - (1 / 2 : ℝ) ^ p := by linarith
    exact inv_pos.mpr hsub
  let Cs : ℝ := Cpoly * (G (2 + α) + G (1 + α) + G α)
  have hCs_nonneg : 0 ≤ Cs := by
    dsimp [Cs]
    exact mul_nonneg hCpoly (by
      have h1 := hGpos (2 + α) (by linarith)
      have h2 := hGpos (1 + α) (by linarith)
      have h3 := hGpos α hα0
      linarith)
  refine ⟨Cs, hCs_nonneg, ?_⟩
  intro σ B r hσ hB hr hσr P hP hN
  let R : ℕ → ℝ := fun k => σ / (2 : ℝ) ^ (k + 1)
  have hRpos : ∀ k : ℕ, 0 < R k := fun k =>
    div_pos hσ (pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1))
  obtain ⟨hsum2, hle2⟩ := m4x_geom_rpow_summable_bound (p := 2 + α) (by linarith) hσ hσr
  obtain ⟨hsum1, hle1⟩ := m4x_geom_rpow_summable_bound (p := 1 + α) (by linarith) hσ hσr
  obtain ⟨hsum0, hle0⟩ := m4x_geom_rpow_summable_bound (p := α) hα0 hσ hσr
  have hsum2R : Summable (fun k : ℕ => R k ^ (2 + α)) := hsum2
  have hsum1R : Summable (fun k : ℕ => R k ^ (1 + α)) := hsum1
  have hsum0R : Summable (fun k : ℕ => R k ^ α) := hsum0
  have hterm2 : Summable (fun k : ℕ => (1 / 2 : ℝ) * r ^ 2 * R k ^ α) :=
    hsum0R.mul_left ((1 / 2 : ℝ) * r ^ 2)
  have hsum_sum : Summable (fun k : ℕ =>
      R k ^ (2 + α) + r * R k ^ (1 + α) + (1 / 2 : ℝ) * r ^ 2 * R k ^ α) :=
    (hsum2R.add (hsum1R.mul_left r)).add hterm2
  have hmaj : Summable (fun k : ℕ => Cpoly * B *
      (R k ^ (2 + α) + r * R k ^ (1 + α) + (1 / 2 : ℝ) * r ^ 2 * R k ^ α)) :=
    hsum_sum.mul_left (Cpoly * B)
  have hsum_val : (∑' k : ℕ, (R k ^ (2 + α) + r * R k ^ (1 + α) +
        (1 / 2 : ℝ) * r ^ 2 * R k ^ α)) =
      (∑' k : ℕ, R k ^ (2 + α)) + r * (∑' k : ℕ, R k ^ (1 + α)) +
        (1 / 2 : ℝ) * r ^ 2 * (∑' k : ℕ, R k ^ α) := by
    rw [Summable.tsum_add (hsum2R.add (hsum1R.mul_left r)) hterm2]
    rw [Summable.tsum_add hsum2R (hsum1R.mul_left r)]
    rw [tsum_mul_left, tsum_mul_left]
  have hinner : (∑' k : ℕ, (R k ^ (2 + α) + r * R k ^ (1 + α) +
        (1 / 2 : ℝ) * r ^ 2 * R k ^ α)) ≤
      r ^ (2 + α) * (G (2 + α) + G (1 + α) + G α) := by
    have hA2 : (∑' k : ℕ, R k ^ (2 + α)) ≤ r ^ (2 + α) * G (2 + α) := hle2
    have hA1 : (∑' k : ℕ, R k ^ (1 + α)) ≤ r ^ (1 + α) * G (1 + α) := hle1
    have hA0 : (∑' k : ℕ, R k ^ α) ≤ r ^ α * G α := hle0
    have hG0nonneg : 0 ≤ G α := (hGpos α hα0).le
    have hG1nonneg : 0 ≤ G (1 + α) := (hGpos (1 + α) (by linarith)).le
    have hstep1 : r * (∑' k : ℕ, R k ^ (1 + α)) ≤ r * (r ^ (1 + α) * G (1 + α)) :=
      mul_le_mul_of_nonneg_left hA1 hr.le
    have hstep0 : (1 / 2 : ℝ) * r ^ 2 * (∑' k : ℕ, R k ^ α) ≤
        (1 / 2 : ℝ) * r ^ 2 * (r ^ α * G α) := by
      have hfac : 0 ≤ (1 / 2 : ℝ) * r ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left hA0 hfac
    have hrew1 : r * (r ^ (1 + α) * G (1 + α)) = r ^ (2 + α) * G (1 + α) := by
      rw [← mul_assoc, m4x_r_mul_rpow hr (1 + α)]
      congr 2
      ring
    have hrew0 : (1 / 2 : ℝ) * r ^ 2 * (r ^ α * G α) =
        (1 / 2 : ℝ) * (r ^ (2 + α) * G α) := by
      have hpow : r ^ 2 * r ^ α = r ^ (α + 2) := m4x_rpow_two_mul_rpow hr α
      calc (1 / 2 : ℝ) * r ^ 2 * (r ^ α * G α)
          = (1 / 2 : ℝ) * (r ^ 2 * r ^ α) * G α := by ring
        _ = (1 / 2 : ℝ) * r ^ (α + 2) * G α := by rw [hpow]
        _ = (1 / 2 : ℝ) * (r ^ (2 + α) * G α) := by
            rw [show α + 2 = 2 + α by ring]; ring
    have hsummed : (∑' k : ℕ, R k ^ (2 + α)) + r * (∑' k : ℕ, R k ^ (1 + α)) +
        (1 / 2 : ℝ) * r ^ 2 * (∑' k : ℕ, R k ^ α) ≤
        r ^ (2 + α) * G (2 + α) + r ^ (2 + α) * G (1 + α) +
          (1 / 2 : ℝ) * (r ^ (2 + α) * G α) := by
      have h1 := add_le_add hA2 hstep1
      have h2 := add_le_add h1 hstep0
      rwa [hrew1, hrew0] at h2
    have h2α_nonneg : 0 ≤ r ^ (2 + α) := Real.rpow_nonneg hr.le _
    have hfactor : r ^ (2 + α) * G (2 + α) + r ^ (2 + α) * G (1 + α) +
        (1 / 2 : ℝ) * (r ^ (2 + α) * G α) ≤
        r ^ (2 + α) * (G (2 + α) + G (1 + α) + G α) := by
      have hhalf : (1 / 2 : ℝ) * (r ^ (2 + α) * G α) ≤ r ^ (2 + α) * G α := by
        have : 0 ≤ r ^ (2 + α) * G α := mul_nonneg h2α_nonneg hG0nonneg
        nlinarith
      nlinarith [h2α_nonneg, hG0nonneg, hG1nonneg, hhalf]
    calc (∑' k : ℕ, (R k ^ (2 + α) + r * R k ^ (1 + α) +
          (1 / 2 : ℝ) * r ^ 2 * R k ^ α))
        = (∑' k : ℕ, R k ^ (2 + α)) + r * (∑' k : ℕ, R k ^ (1 + α)) +
            (1 / 2 : ℝ) * r ^ 2 * (∑' k : ℕ, R k ^ α) := hsum_val
      _ ≤ r ^ (2 + α) * G (2 + α) + r ^ (2 + α) * G (1 + α) +
            (1 / 2 : ℝ) * (r ^ (2 + α) * G α) := hsummed
      _ ≤ r ^ (2 + α) * (G (2 + α) + G (1 + α) + G α) := hfactor
  refine ⟨?_, ?_⟩
  · intro x hx
    have hbound_each : ∀ k : ℕ, |P k ((coordIso e).symm x)| ≤
        Cpoly * B * (R k ^ (2 + α) + r * R k ^ (1 + α) +
          (1 / 2 : ℝ) * r ^ 2 * R k ^ α) := by
      intro k
      exact m4x_single_P_pointwise_bound (κ := κ) (ι := ι) (d := d) hCpoly hbound
        (hP k) (hRpos k) hB (hN k) hx
    have habs_sum : Summable (fun k : ℕ => |P k ((coordIso e).symm x)|) :=
      Summable.of_nonneg_of_le (fun k => abs_nonneg _) hbound_each hmaj
    refine Summable.of_norm ?_
    simpa [Real.norm_eq_abs] using habs_sum
  · intro x hx
    have hbound_each : ∀ k : ℕ, |P k ((coordIso e).symm x)| ≤
        Cpoly * B * (R k ^ (2 + α) + r * R k ^ (1 + α) +
          (1 / 2 : ℝ) * r ^ 2 * R k ^ α) := by
      intro k
      exact m4x_single_P_pointwise_bound (κ := κ) (ι := ι) (d := d) hCpoly hbound
        (hP k) (hRpos k) hB (hN k) hx
    have habs_sum : Summable (fun k : ℕ => |P k ((coordIso e).symm x)|) :=
      Summable.of_nonneg_of_le (fun k => abs_nonneg _) hbound_each hmaj
    have hsum_fP : Summable (fun k : ℕ => P k ((coordIso e).symm x)) := by
      refine Summable.of_norm ?_
      simpa [Real.norm_eq_abs] using habs_sum
    have htsum_abs_le : (∑' k : ℕ, |P k ((coordIso e).symm x)|) ≤
        ∑' k : ℕ, Cpoly * B * (R k ^ (2 + α) + r * R k ^ (1 + α) +
          (1 / 2 : ℝ) * r ^ 2 * R k ^ α) :=
      Summable.tsum_le_tsum (fun k => hbound_each k) habs_sum hmaj
    have htsum_maj_eq : (∑' k : ℕ, Cpoly * B * (R k ^ (2 + α) +
          r * R k ^ (1 + α) + (1 / 2 : ℝ) * r ^ 2 * R k ^ α)) =
        Cpoly * B * (∑' k : ℕ, (R k ^ (2 + α) + r * R k ^ (1 + α) +
          (1 / 2 : ℝ) * r ^ 2 * R k ^ α)) := tsum_mul_left
    have hCB_nonneg : 0 ≤ Cpoly * B := mul_nonneg hCpoly hB
    have htsum_maj_le : (∑' k : ℕ, Cpoly * B * (R k ^ (2 + α) +
          r * R k ^ (1 + α) + (1 / 2 : ℝ) * r ^ 2 * R k ^ α)) ≤
        Cpoly * B * (r ^ (2 + α) * (G (2 + α) + G (1 + α) + G α)) := by
      rw [htsum_maj_eq]
      exact mul_le_mul_of_nonneg_left hinner hCB_nonneg
    have hnorm_tsum : |∑' k : ℕ, P k ((coordIso e).symm x)| ≤
        ∑' k : ℕ, |P k ((coordIso e).symm x)| := by
      have h := norm_tsum_le_tsum_norm (f := fun k : ℕ => P k ((coordIso e).symm x))
        (by simpa [Real.norm_eq_abs] using habs_sum)
      simpa [Real.norm_eq_abs] using h
    have hfinal : |∑' k : ℕ, P k ((coordIso e).symm x)| ≤
        Cpoly * B * (r ^ (2 + α) * (G (2 + α) + G (1 + α) + G α)) :=
      hnorm_tsum.trans (htsum_abs_le.trans htsum_maj_le)
    have hCs_eq : Cpoly * B * (r ^ (2 + α) * (G (2 + α) + G (1 + α) + G α)) =
        Cs * B * r ^ (2 + α) := by
      dsimp [Cs]; ring
    rwa [hCs_eq] at hfinal


lemma m4x_series_explicitH2 [IsEmpty κ] [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {Cpoly : ℝ} (hCpoly : 0 ≤ Cpoly)
    (hbound : m4x_H2Bound (ι := ι) β e Cpoly) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (σ B : ℝ), 0 < σ → 0 ≤ B →
      ∀ (P : ℕ → RealConeModel κ ι → ℝ), (∀ k, P k ∈ explicitH2 (ι := ι) β) →
      (∀ k, √(scaledNormSq (fun x : 𝔼 => P k ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) (σ / (2 : ℝ) ^ (k + 1))) (σ / (2 : ℝ) ^ (k + 1))) ≤
          B * (σ / (2 : ℝ) ^ (k + 1)) ^ (2 + α)) →
      ∃ q : 𝔼 → ℝ, m5_IsQuadPoly q ∧
        (∀ x, q x = ∑' k, P k ((coordIso e).symm x)) ∧
        (∀ x, Summable fun k => P k ((coordIso e).symm x)) ∧
        (∀ (m : ℕ) (r : ℝ), 0 < r → σ / (2 : ℝ) ^ m ≤ 2 * r → ∀ x : 𝔼, ‖x‖ ≤ r →
          |∑' k : ℕ, P (m + k) ((coordIso e).symm x)| ≤ Cs * B * r ^ (2 + α)) := by
  classical
  obtain ⟨Cs, hCs_nonneg, hCs⟩ :=
    m4x_series_pointwise_bound (κ := κ) (ι := ι) (d := d) hCpoly hbound hα0 hα1
  refine ⟨Cs, hCs_nonneg, ?_⟩
  intro σ B hσ hB P hP hN
  let R : ℕ → ℝ := fun k => σ / (2 : ℝ) ^ (k + 1)
  have hRpos : ∀ k : ℕ, 0 < R k := fun k =>
    div_pos hσ (pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1))
  let fP : ℕ → 𝔼 → ℝ := fun k x => P k ((coordIso e).symm x)
  let cc : ℕ → ℝ := fun k => fP k 0
  let ll : ℕ → (𝔼 →L[ℝ] ℝ) := fun k => fderiv ℝ (fP k) 0
  let QQ : ℕ → (𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) := fun k => fderiv ℝ (fderiv ℝ (fP k)) 0
  have hcb : ∀ k : ℕ, |cc k| ≤ Cpoly * B * R k ^ (2 + α) := by
    intro k
    have h := (m4x_coeff_bounds (κ := κ) (ι := ι) (d := d) hCpoly hbound
      (hP k) (hRpos k) hB (hN k)).1
    have hcc : |cc k| = |P k 0| := by
      dsimp [cc, fP]
      simp
    rw [hcc]
    exact h
  have hlb : ∀ k : ℕ, ‖ll k‖ ≤ Cpoly * B * R k ^ (1 + α) := by
    intro k
    exact (m4x_coeff_bounds (κ := κ) (ι := ι) (d := d) hCpoly hbound
      (hP k) (hRpos k) hB (hN k)).2.1
  have hQb : ∀ k : ℕ, ‖QQ k‖ ≤ Cpoly * B * R k ^ α := by
    intro k
    exact (m4x_coeff_bounds (κ := κ) (ι := ι) (d := d) hCpoly hbound
      (hP k) (hRpos k) hB (hN k)).2.2
  have hCBeq_nonneg : 0 ≤ Cpoly * B := mul_nonneg hCpoly hB
  have hσhalf_pos : 0 < σ / 2 := by positivity
  have hσ_half : σ ≤ 2 * (σ / 2) := by linarith
  have hsum_cc : Summable cc := by
    refine (m4x_summable_tsum_le (p := 2 + α) (by linarith) hσ hσhalf_pos hσ_half
      hCBeq_nonneg (a := cc) ?_).1
    intro k
    rw [Real.norm_eq_abs]
    exact hcb k
  have hsum_ll : Summable ll := by
    refine (m4x_summable_tsum_le (p := 1 + α) (by linarith) hσ hσhalf_pos hσ_half
      hCBeq_nonneg (a := ll) ?_).1
    intro k
    exact hlb k
  have hsum_QQ : Summable QQ := by
    refine (m4x_summable_tsum_le (p := α) hα0 hσ hσhalf_pos hσ_half
      hCBeq_nonneg (a := QQ) ?_).1
    intro k
    exact hQb k
  let ctot : ℝ := ∑' k, cc k
  let ltot : 𝔼 →L[ℝ] ℝ := ∑' k, ll k
  let Qtot : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := ∑' k, QQ k
  let qfun : 𝔼 → ℝ := fun x => ctot + ltot x + (1 / 2 : ℝ) * Qtot x x
  have hq_quad : m5_IsQuadPoly qfun := ⟨ctot, ltot, Qtot, fun x => rfl⟩
  have hTaylor : ∀ (k : ℕ) (x : 𝔼), fP k x = cc k + ll k x + (1 / 2 : ℝ) * QQ k x x := by
    intro k x
    obtain ⟨c, l, B0, hrep⟩ := m5_isQuadPoly_of_mem_explicitH2 (κ := κ) (ι := ι) β e (hP k)
    have h := m5_taylor_of_quad hrep x
    simpa [cc, ll, QQ, fP] using h
  have hll_eval : ∀ x : 𝔼, (∑' k, ll k x) = ltot x := by
    intro x
    let ev : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ) x
    have h := ContinuousLinearMap.map_tsum ev hsum_ll
    simpa [ev, ltot] using h.symm
  have hQQ_eval : ∀ x : 𝔼, (∑' k, QQ k x x) = Qtot x x := by
    intro x
    let ev1 : (𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) →L[ℝ] (𝔼 →L[ℝ] ℝ) :=
      (ContinuousLinearMap.apply ℝ (𝔼 →L[ℝ] ℝ)) x
    let ev2 : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ) x
    have hsum_Qx : Summable (fun k => QQ k x) := by
      have h := hsum_QQ.map ev1 ev1.continuous
      simpa [ev1, QQ, Function.comp_def] using h
    have h1 := ContinuousLinearMap.map_tsum ev1 hsum_QQ
    have h2 := ContinuousLinearMap.map_tsum ev2 hsum_Qx
    have h1' : Qtot x = ∑' k, QQ k x := by
      simpa [ev1, Qtot] using h1
    have h2' : (∑' k, QQ k x) x = ∑' k, (QQ k x) x := by
      simpa [ev2] using h2
    have hcomp : Qtot x x = ∑' k, (QQ k x) x := by
      rw [h1']; exact h2'
    exact hcomp.symm
  have hllx_sum : ∀ x : 𝔼, Summable (fun k => ll k x) := by
    intro x
    let ev : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ) x
    have h := hsum_ll.map ev ev.continuous
    simpa [ev, Function.comp_def] using h
  have hQQx_sum : ∀ x : 𝔼, Summable (fun k => QQ k x x) := by
    intro x
    let ev1 : (𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) →L[ℝ] (𝔼 →L[ℝ] ℝ) :=
      (ContinuousLinearMap.apply ℝ (𝔼 →L[ℝ] ℝ)) x
    let ev2 : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ) x
    have hQx : Summable (fun k => QQ k x) := by
      have h := hsum_QQ.map ev1 ev1.continuous
      simpa [ev1, Function.comp_def] using h
    have h := hQx.map ev2 ev2.continuous
    simpa [ev2, Function.comp_def] using h
  have hq_eq : ∀ x : 𝔼, qfun x = ∑' k, fP k x := by
    intro x
    have hQQscaled_sum : Summable (fun k => (1 / 2 : ℝ) * QQ k x x) :=
      (hQQx_sum x).mul_left (1 / 2 : ℝ)
    have hsc_sum : Summable (fun k => cc k + ll k x + (1 / 2 : ℝ) * QQ k x x) :=
      (hsum_cc.add (hllx_sum x)).add hQQscaled_sum
    have hcongr : (fun k => fP k x) =
        fun k => cc k + ll k x + (1 / 2 : ℝ) * QQ k x x := by
      funext k; exact hTaylor k x
    rw [hcongr]
    rw [Summable.tsum_add (hsum_cc.add (hllx_sum x)) hQQscaled_sum]
    rw [Summable.tsum_add hsum_cc (hllx_sum x)]
    rw [tsum_mul_left]
    rw [hll_eval x, hQQ_eval x]
  have hsum_fP : ∀ x : 𝔼, Summable (fun k => fP k x) := by
    intro x
    have hQQscaled_sum : Summable (fun k => (1 / 2 : ℝ) * QQ k x x) :=
      (hQQx_sum x).mul_left (1 / 2 : ℝ)
    have hsc_sum : Summable (fun k => cc k + ll k x + (1 / 2 : ℝ) * QQ k x x) :=
      (hsum_cc.add (hllx_sum x)).add hQQscaled_sum
    have hcongr : (fun k => cc k + ll k x + (1 / 2 : ℝ) * QQ k x x) =
        fun k => fP k x := by
      funext k; exact (hTaylor k x).symm
    rwa [hcongr] at hsc_sum
  refine ⟨qfun, hq_quad, ?_, ?_, ?_⟩
  · intro x
    have := hq_eq x
    simpa [fP] using this
  · intro x
    simpa [fP] using hsum_fP x
  · intro m r hr hσr x hx
    let σ' : ℝ := σ / (2 : ℝ) ^ m
    have hσ'pos : 0 < σ' := div_pos hσ (pow_pos (by norm_num : (0 : ℝ) < 2) m)
    have hσ'r : σ' ≤ 2 * r := by simpa [σ'] using hσr
    have hN' : ∀ k : ℕ, √(scaledNormSq (fun x : 𝔼 => P (m + k) ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) (σ' / (2 : ℝ) ^ (k + 1))) (σ' / (2 : ℝ) ^ (k + 1))) ≤
        B * (σ' / (2 : ℝ) ^ (k + 1)) ^ (2 + α) := by
      intro k
      have hEq : σ' / (2 : ℝ) ^ (k + 1) = σ / (2 : ℝ) ^ (m + k + 1) := by
        dsimp [σ']
        exact (m4x_R_shift σ m k).symm
      rw [hEq]
      have h := hN (m + k)
      simpa [Nat.add_assoc] using h
    have hres := hCs σ' B r hσ'pos hB hr hσ'r (fun k => P (m + k))
      (fun k => hP (m + k)) hN'
    exact hres.2 x hx


lemma m4x_pow_rpow {a : ℝ} (ha : 0 < a) (p : ℝ) (n : ℕ) :
    (a ^ n : ℝ) ^ p = (a ^ p) ^ n := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha.le,
    ← Real.rpow_natCast (a ^ p) n, ← Real.rpow_mul ha.le]
  congr 1
  push_cast
  ring

lemma m4x_exists_dyadic_annulus {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r) :
    ∃ m : ℕ, r / (2 : ℝ) ^ (m + 1) < s ∧ s ≤ r / (2 : ℝ) ^ m := by
  have hxpos : 0 < s / r := div_pos hs hr
  have hxle : s / r ≤ 1 := (div_le_one hr).2 hsr
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one hxpos hxle
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m, ?_, ?_⟩
  · have h := mul_lt_mul_of_pos_right hm1 hr
    have h1 : ((1 / 2 : ℝ) ^ (m + 1)) * r = r / (2 : ℝ) ^ (m + 1) := by
      rw [one_div, inv_pow]
      ring
    have h2 : s / r * r = s := div_mul_cancel₀ s hr.ne'
    rwa [h1, h2] at h
  · have h := mul_le_mul_of_nonneg_right hm2 hr.le
    have h1 : ((1 / 2 : ℝ) ^ m) * r = r / (2 : ℝ) ^ m := by
      rw [one_div, inv_pow]
      ring
    have h2 : s / r * r = s := div_mul_cancel₀ s hr.ne'
    rwa [h1, h2] at h

lemma m4x_geom_neg_sum {r s α : ℝ} (hr : 0 < r) (hs : 0 < s) (hα1 : α < 1)
    {m : ℕ} (hm : s ≤ r / (2 : ℝ) ^ m) :
    (∑ k ∈ Finset.range m, (r / (2 : ℝ) ^ (k + 1)) ^ (α - 1)) ≤
      (1 - (2 : ℝ) ^ (α - 1))⁻¹ * s ^ (α - 1) := by
  set base : ℝ := (2 : ℝ) ^ (α - 1) with hbasedef
  have hbase_pos : 0 < base := Real.rpow_pos_of_pos (by norm_num) _
  have hbase_nonneg : 0 ≤ base := hbase_pos.le
  have hbase_lt_one : base < 1 := by
    have hlt : (1 : ℝ) < 2 ∧ α - 1 < 0 := ⟨by norm_num, by linarith⟩
    have h := (Real.rpow_lt_one_iff (by norm_num : (0 : ℝ) ≤ 2)).2 (Or.inr (Or.inl hlt))
    simpa [base] using h
  have hsumm : Summable (fun j : ℕ => base ^ j) :=
    summable_geometric_of_lt_one hbase_nonneg hbase_lt_one
  have hterm : ∀ k ∈ Finset.range m,
      (r / (2 : ℝ) ^ (k + 1)) ^ (α - 1) =
        (r / (2 : ℝ) ^ m) ^ (α - 1) * base ^ (m - k - 1) := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    have hle : k + 1 ≤ m := Nat.succ_le_of_lt hkm
    have hsplit : r / (2 : ℝ) ^ (k + 1) =
        (r / (2 : ℝ) ^ m) * (2 : ℝ) ^ (m - (k + 1)) := by
      have hpow : (2 : ℝ) ^ m =
          (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (m - (k + 1)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      field_simp [pow_ne_zero (k + 1) (by norm_num : (2 : ℝ) ≠ 0),
        pow_ne_zero (m - (k + 1)) (by norm_num : (2 : ℝ) ≠ 0)]
    have hsubeq : m - k - 1 = m - (k + 1) := by omega
    rw [hsplit, Real.mul_rpow (div_nonneg hr.le (pow_nonneg (by norm_num) _))
      (pow_nonneg (by norm_num) _)]
    have hpowr : ((2 : ℝ) ^ (m - (k + 1)) : ℝ) ^ (α - 1) =
        base ^ (m - (k + 1)) := by
      dsimp [base]
      exact m4x_pow_rpow (by norm_num : (0 : ℝ) < 2) (α - 1) (m - (k + 1))
    rw [hpowr, hsubeq]
  have hfinite : (∑ k ∈ Finset.range m, base ^ (m - k - 1)) ≤ (1 - base)⁻¹ := by
    have hreflect : (∑ k ∈ Finset.range m, base ^ (m - k - 1)) =
        ∑ j ∈ Finset.range m, base ^ j := by
      have h := Finset.sum_range_reflect (fun j : ℕ => base ^ j) m
      simpa [Nat.sub_sub, Nat.add_comm] using h
    rw [hreflect]
    calc (∑ j ∈ Finset.range m, base ^ j) ≤ ∑' j : ℕ, base ^ j :=
          Summable.sum_le_tsum (Finset.range m) (fun j _ => pow_nonneg hbase_nonneg j) hsumm
      _ = (1 - base)⁻¹ := tsum_geometric_of_lt_one hbase_nonneg hbase_lt_one
  have hR_le : (r / (2 : ℝ) ^ m) ^ (α - 1) ≤ s ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos hs hm (by linarith)
  have hinv_nonneg : 0 ≤ (1 - base)⁻¹ := le_of_lt (inv_pos.mpr (sub_pos.mpr hbase_lt_one))
  calc (∑ k ∈ Finset.range m, (r / (2 : ℝ) ^ (k + 1)) ^ (α - 1))
      = ∑ k ∈ Finset.range m,
          (r / (2 : ℝ) ^ m) ^ (α - 1) * base ^ (m - k - 1) :=
        Finset.sum_congr rfl hterm
    _ = (r / (2 : ℝ) ^ m) ^ (α - 1) *
          ∑ k ∈ Finset.range m, base ^ (m - k - 1) := by rw [Finset.mul_sum]
    _ ≤ (r / (2 : ℝ) ^ m) ^ (α - 1) * (1 - base)⁻¹ :=
        mul_le_mul_of_nonneg_left hfinite (Real.rpow_nonneg (div_nonneg hr.le
          (pow_nonneg (by norm_num) _)) _)
    _ ≤ s ^ (α - 1) * (1 - base)⁻¹ :=
        mul_le_mul_of_nonneg_right hR_le hinv_nonneg
    _ = (1 - (2 : ℝ) ^ (α - 1))⁻¹ * s ^ (α - 1) := by ring


lemma m4x_continuous_of_quad {f : 𝔼 → ℝ} (hf : m5_IsQuadPoly f) : Continuous f := by
  rcases hf with ⟨c, l, B, hrep⟩
  exact (m5_differentiable_of_quad hrep).continuous

lemma m4x_IsQuadPoly_sub {f g : 𝔼 → ℝ} (hf : m5_IsQuadPoly f) (hg : m5_IsQuadPoly g) :
    m5_IsQuadPoly (fun x => f x - g x) := by
  rcases hf with ⟨cf, lf, Bf, hf⟩
  rcases hg with ⟨cg, lg, Bg, hg⟩
  refine ⟨cf - cg, lf - lg, Bf - Bg, ?_⟩
  intro x
  change f x - g x = cf - cg + (lf - lg) x + (1 / 2 : ℝ) * ((Bf - Bg) x) x
  rw [hf x, hg x]
  simp only [ContinuousLinearMap.sub_apply]
  ring

lemma m4x_symmQuad_of_quad {f : 𝔼 → ℝ} (hf : m5_IsQuadPoly f) :
    ∃ (a : ℝ) (l : 𝔼 →L[ℝ] ℝ) (B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ),
      (∀ v w, B v w = B w v) ∧ ∀ z : 𝔼, f z = a + l z + (1 / 2 : ℝ) * B z z := by
  rcases hf with ⟨c, l, B0, hrep⟩
  let B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (B0 + (B0.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ))
  refine ⟨c, l, B, ?_, ?_⟩
  · intro v w
    simp only [B, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  · intro z
    have hBzz : B z z = B0 z z := by
      simp only [B, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul]
      ring
    rw [hrep z, hBzz]

lemma m4x_memLp_shift_ball [NeZero d] {f : 𝔼 → ℝ} {y : 𝔼} {s : ℝ} (hs : 0 < s)
    (hf : MemLp f 2 (volume.restrict (Metric.ball y s))) :
    MemLp (fun z : 𝔼 => f (y + z)) 2 (volume.restrict (Metric.ball 0 s)) := by
  have hdom : (· + y) ⁻¹' Metric.ball y s = Metric.ball (0 : 𝔼) s := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  have hmp : MeasurePreserving (· + y) (volume.restrict (Metric.ball 0 s))
      (volume.restrict (Metric.ball y s)) :=
    measurePreserving_add_restrict (v := y) (Ω := Metric.ball y s)
      (Ω' := Metric.ball 0 s) measurableSet_ball hdom
  have h := hf.comp_measurePreserving hmp
  simpa [Function.comp_def, add_comm] using h

lemma m4x_memLp_ball_of_quad [NeZero d] {f : 𝔼 → ℝ} (hf : m5_IsQuadPoly f)
    {x : 𝔼} {R : ℝ} (hR : 0 < R) :
    MemLp f 2 (volume.restrict (Metric.ball x R)) :=
  m5_memLp_ball_of_continuousOn hR (m4x_continuous_of_quad hf).continuousOn

lemma m4x_vertex_shift [IsEmpty κ] [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} (hd : 2 ≤ d) (hβ : ∀ a, (β a).beta < 1)
    {y : 𝔼} {R : ℝ} (hR : 0 < R)
    {h : L2Pair volume (Metric.ball y R)}
    (hh : (coneCoeff β e).IsWeakSolution 0 h) :
    ∃ P ∈ explicitH2 (ι := ι) β,
      √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R) ≤
        √(scaledNormSq h.fst (Metric.ball y R) R) ∧
      ∀ s : ℝ, 0 < s → s ≤ R →
        √(scaledNormSq (fun z : 𝔼 => h.fst (y + z) - P ((coordIso e).symm z))
            (Metric.ball (0 : 𝔼) s) s) ≤
          (s / R) ^ 3 * √(scaledNormSq h.fst (Metric.ball y R) R) := by
  have hμ : ∀ a : κ, (1 : ℝ) ≤ holderExponentBound (β a).beta := fun a => isEmptyElim a
  have hdom : (· + y) ⁻¹' Metric.ball y R = Metric.ball ((coordIso e) 0) R := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  let ht : L2Pair volume (Metric.ball ((coordIso e) 0) R) :=
    Sobolev.transPair y measurableSet_ball hdom h
  have hA : ∀ x : 𝔼, (coneCoeff β e).A (x + y) = (coneCoeff β e).A x := by
    intro x
    change coneCoeffA β e (x + y) = coneCoeffA β e x
    rw [m5_coneCoeffA_empty β e, m5_coneCoeffA_empty β e]
  have htrans := hh.transPair y (c := coneCoeff β e) hA measurableSet_ball hdom
  have hht : (coneCoeff β e).IsWeakSolution 0 ht := by
    dsimp [ht]
    simpa using htrans
  have ht_ae : (ht.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball ((coordIso e) 0) R)]
      fun z : 𝔼 => h.fst (y + z) := by
    have h0 := transLp_ae (v := y) (E := ℝ) measurableSet_ball hdom h.fst
    filter_upwards [h0] with x hx
    simpa [ht, add_comm] using hx
  have ht_ae0 : (ht.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) R)]
      fun z : 𝔼 => h.fst (y + z) := ht_ae
  have hnormR : scaledNormSq (ht.fst : 𝔼 → ℝ) (Metric.ball (0 : 𝔼) R) R =
      scaledNormSq h.fst (Metric.ball y R) R := by
    have hcongr : scaledNormSq (ht.fst : 𝔼 → ℝ) (Metric.ball (0 : 𝔼) R) R =
        scaledNormSq (fun z : 𝔼 => h.fst (y + z)) (Metric.ball (0 : 𝔼) R) R :=
      m5_scaledNormSq_congr_ae ht_ae0
    exact hcongr.trans (m4x_scaledNormSq_shift (d := d) y hR)
  have hp0 : ∀ a : κ, (0 : RealConeModel κ ι).cone a = 0 := fun a => isEmptyElim a
  obtain ⟨P, hP, hPN, hPdec⟩ :=
    vertex_expansion hd β hβ e (μ := 1) le_rfl hμ hp0 hR hht
  refine ⟨P, hP, ?_, ?_⟩
  · have hPN' : scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R ≤
        scaledNormSq (ht.fst : 𝔼 → ℝ) (Metric.ball (0 : 𝔼) R) R := hPN
    rw [hnormR] at hPN'
    exact Real.sqrt_le_sqrt hPN'
  · intro s hs hsR
    have hdec := hPdec s hs hsR
    have hdec_eq : scaledNormSq (fun z : 𝔼 => (ht.fst : 𝔼 → ℝ) z - P ((coordIso e).symm z - 0))
        (Metric.ball (0 : 𝔼) s) s ≤
        (s / R) ^ (2 * (2 + (1 : ℝ))) * scaledNormSq (ht.fst : 𝔼 → ℝ)
          (Metric.ball (0 : 𝔼) R) R := hdec
    have hdec' : scaledNormSq (fun z : 𝔼 => (ht.fst : 𝔼 → ℝ) z - P ((coordIso e).symm z))
        (Metric.ball (0 : 𝔼) s) s ≤
        (s / R) ^ (2 * (2 + (1 : ℝ))) * scaledNormSq (ht.fst : 𝔼 → ℝ)
          (Metric.ball (0 : 𝔼) R) R := by
      simpa only [sub_zero] using hdec_eq
    have hpow : (2 * (2 + (1 : ℝ))) = (6 : ℝ) := by norm_num
    rw [hpow] at hdec'
    have hae_s : (ht.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) s)]
        fun z : 𝔼 => h.fst (y + z) :=
      ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hsR) ht_ae0
    have hdiff_ae : (fun z : 𝔼 => (ht.fst : 𝔼 → ℝ) z - P ((coordIso e).symm z))
        =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) s)]
        fun z : 𝔼 => h.fst (y + z) - P ((coordIso e).symm z) := by
      filter_upwards [hae_s] with z hz
      rw [hz]
    have hdec_shift : scaledNormSq (fun z : 𝔼 => h.fst (y + z) - P ((coordIso e).symm z))
        (Metric.ball (0 : 𝔼) s) s ≤
        (s / R) ^ (6 : ℝ) * scaledNormSq h.fst (Metric.ball y R) R := by
      have hcongr : scaledNormSq (fun z : 𝔼 => (ht.fst : 𝔼 → ℝ) z - P ((coordIso e).symm z))
          (Metric.ball (0 : 𝔼) s) s =
          scaledNormSq (fun z : 𝔼 => h.fst (y + z) - P ((coordIso e).symm z))
            (Metric.ball (0 : 𝔼) s) s :=
        m5_scaledNormSq_congr_ae hdiff_ae
      rw [← hcongr, ← hnormR]
      exact hdec'
    have hNnonneg : 0 ≤ scaledNormSq h.fst (Metric.ball y R) R :=
      m5_scaledNormSq_nonneg (f := h.fst) (B := Metric.ball y R) (ρ := R) hR
    have hsr_nonneg : 0 ≤ s / R := div_nonneg hs.le hR.le
    have hsqrt := Real.sqrt_le_sqrt hdec_shift
    have h6 : √((s / R) ^ (6 : ℝ)) = (s / R) ^ 3 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (s / R) ^ (6 : ℕ) = ((s / R) ^ 3) ^ 2 by ring,
        Real.sqrt_sq (pow_nonneg hsr_nonneg 3)]
    calc √(scaledNormSq (fun z : 𝔼 => h.fst (y + z) - P ((coordIso e).symm z))
            (Metric.ball (0 : 𝔼) s) s)
        ≤ √((s / R) ^ (6 : ℝ) * scaledNormSq h.fst (Metric.ball y R) R) := hsqrt
      _ = √((s / R) ^ (6 : ℝ)) * √(scaledNormSq h.fst (Metric.ball y R) R) := by
          rw [Real.sqrt_mul (Real.rpow_nonneg hsr_nonneg 6)]
      _ = (s / R) ^ 3 * √(scaledNormSq h.fst (Metric.ball y R) R) := by rw [h6]


lemma m4x_sqrt_scaledNormSq_le_of_six [NeZero d] {f : 𝔼 → ℝ} {B : Set 𝔼} {ρ x D : ℝ}
    (hD : 0 ≤ D) (hx : 0 ≤ x)
    (h : scaledNormSq f B ρ ≤ x ^ (6 : ℝ) * D) :
    √(scaledNormSq f B ρ) ≤ x ^ 3 * √D := by
  have hsqrt := Real.sqrt_le_sqrt h
  have hx6 : √(x ^ (6 : ℝ)) = x ^ 3 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show x ^ (6 : ℕ) = (x ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hx 3)]
  calc √(scaledNormSq f B ρ) ≤ √(x ^ (6 : ℝ) * D) := hsqrt
    _ = √(x ^ (6 : ℝ)) * √D := by rw [Real.sqrt_mul (Real.rpow_nonneg hx 6)]
    _ = x ^ 3 * √D := by rw [hx6]

lemma m4x_sqrt_scaledNormSq_finset_sum_le [NeZero d] {ι : Type*} (s : Finset ι)
    {f : ι → 𝔼 → ℝ} {B : Set 𝔼} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 (volume.restrict B)) :
    √(scaledNormSq (fun x => ∑ i ∈ s, f i x) B ρ) ≤
      ∑ i ∈ s, √(scaledNormSq (f i) B ρ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hzero : (fun x : 𝔼 => ∑ i ∈ (∅ : Finset ι), f i x) = fun _ => 0 := by
        funext x; simp
      rw [hzero, Finset.sum_empty]
      simp [scaledNormSq]
  | insert a s ha ih =>
      have hfa : MemLp (f a) 2 (volume.restrict B) := hf a (Finset.mem_insert_self _ _)
      have hfs : ∀ i ∈ s, MemLp (f i) 2 (volume.restrict B) :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsum_s_mem : MemLp (fun x => ∑ i ∈ s, f i x) 2 (volume.restrict B) :=
        memLp_finsetSum s hfs
      have hfun : (fun x : 𝔼 => ∑ i ∈ insert a s, f i x) =
          fun x => f a x + ∑ i ∈ s, f i x := by
        funext x; rw [Finset.sum_insert ha]
      rw [hfun, Finset.sum_insert ha]
      calc √(scaledNormSq (fun x => f a x + ∑ i ∈ s, f i x) B ρ)
          ≤ √(scaledNormSq (f a) B ρ) + √(scaledNormSq (fun x => ∑ i ∈ s, f i x) B ρ) :=
            m4x_sqrt_scaledNormSq_add_le hρ hfa hsum_s_mem
        _ ≤ √(scaledNormSq (f a) B ρ) + ∑ i ∈ s, √(scaledNormSq (f i) B ρ) := by
            gcongr
            exact ih hfs

lemma m4x_div_pow_mul_rpow {R s α : ℝ} (hR : 0 < R) :
    (s / R) ^ 3 * R ^ (2 + α) = s ^ 3 * R ^ (α - 1) := by
  have hpow : R ^ (2 + α) = R ^ (α - 1) * R ^ (3 : ℝ) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hR3 : R ^ (3 : ℝ) = R ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow, hR3]
  field_simp [hR.ne']

lemma m4x_pow_three_mul_rpow_sub_one {s α : ℝ} (hs : 0 < s) :
    s ^ 3 * s ^ (α - 1) = s ^ (2 + α) := by
  have h3 : s ^ 3 = s ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h3, ← Real.rpow_add hs]
  congr 1
  ring

lemma m4x_two_rpow_sub_one_lt_one {α : ℝ} (hα1 : α < 1) :
    (2 : ℝ) ^ (α - 1) < 1 := by
  have hlt : (1 : ℝ) < 2 ∧ α - 1 < 0 := ⟨by norm_num, by linarith⟩
  exact (Real.rpow_lt_one_iff (by norm_num : (0 : ℝ) ≤ 2)).2 (Or.inr (Or.inl hlt))

lemma m4x_sqrt_two_pow_le (d : ℕ) :
    Real.sqrt ((2 : ℝ) ^ d) ≤ (2 : ℝ) ^ d := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ d := le_trans zero_le_one h1
  have hsq : Real.sqrt ((2 : ℝ) ^ d) ^ 2 = (2 : ℝ) ^ d := Real.sq_sqrt h2
  by_contra hlt
  push_neg at hlt
  nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ d), h1, h2, hsq]


set_option maxHeartbeats 4000000 in
theorem expansion_at_centre_empty_m4x [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : 𝔼) (r H : ℝ) (g : Lp ℝ 2 (volume.restrict (ball y r)))
      (u : L2Pair volume (ball y r)), 0 < r → 0 ≤ H → (coneCoeff β e).IsWeakSolution g u →
      (∀ s : ℝ, 0 < s → s ≤ r → √(scaledNormSq g (ball y s) s) ≤ H * s ^ α) →
      ∃ (a : ℝ) (l : 𝔼 →L[ℝ] ℝ) (B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ), (∀ v w, B v w = B w v) ∧
        ∀ s : ℝ, 0 < s → s ≤ r →
          √(scaledNormSq (fun x => u.fst x - (a + l (x - y) + B (x - y) (x - y) / 2))
              (ball y s) s) ≤
            C * (H + r ^ (-(2 + α)) * √(scaledNormSq u.fst (ball y r) r)) * s ^ (2 + α) := by
  classical
  obtain ⟨CT, hCT⟩ := telescope (coneCoeff β e) hα0
  obtain ⟨Cpoly, hCpoly, hboundE_raw⟩ :=
    m5_explicitH2_scaled_bounds_empty (κ := κ) (ι := ι) (d := d) β e
  have hboundE : m4x_H2Bound (ι := ι) β e Cpoly := hboundE_raw
  obtain ⟨Cs, hCs_nonneg, hCs⟩ :=
    m4x_series_explicitH2 (κ := κ) (ι := ι) (d := d) hCpoly hboundE hα0 hα1
  let CT' : ℝ := max CT 0
  have hCT'_nonneg : 0 ≤ CT' := le_max_right _ _
  have hCT'_ge : CT ≤ CT' := le_max_left _ _
  let V : ℝ := Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal)
  have hV_nonneg : 0 ≤ V := Real.sqrt_nonneg _
  let Cw : ℝ := (2 : ℝ) ^ d * CT' * (2 : ℝ) ^ (2 + α)
  have hCw_nonneg : 0 ≤ Cw := by
    dsimp [Cw]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) d) hCT'_nonneg)
      (Real.rpow_nonneg (by norm_num) _)
  let qg : ℝ := (2 : ℝ) ^ (α - 1)
  have hqg_lt_one : qg < 1 := by
    dsimp [qg]; exact m4x_two_rpow_sub_one_lt_one hα1
  let Ag : ℝ := (1 - qg)⁻¹
  have hAg_nonneg : 0 ≤ Ag := le_of_lt (inv_pos.mpr (sub_pos.mpr hqg_lt_one))
  let Cg : ℝ := CT' * (2 : ℝ) ^ (2 + α) * Ag
  have hCg_nonneg : 0 ≤ Cg := by
    dsimp [Cg]
    exact mul_nonneg (mul_nonneg hCT'_nonneg (Real.rpow_nonneg (by norm_num) _)) hAg_nonneg
  let Cτ : ℝ := V * Cs * CT' * (2 : ℝ) ^ (2 + α)
  have hCτ_nonneg : 0 ≤ Cτ := by
    dsimp [Cτ]
    exact mul_nonneg (mul_nonneg (mul_nonneg hV_nonneg hCs_nonneg) hCT'_nonneg)
      (Real.rpow_nonneg (by norm_num) _)
  let C : ℝ := Cw + (1 + CT') + Cg + Cτ
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    linarith [hCw_nonneg, hCT'_nonneg, hCg_nonneg, hCτ_nonneg]
  refine ⟨C, hC_nonneg, ?_⟩
  intro y r H g u hr hH hsol hg
  let Nu : ℝ := √(scaledNormSq u.fst (Metric.ball y r) r)
  let X : ℝ := r ^ (-(2 + α)) * Nu
  have hNu_nonneg : 0 ≤ Nu := Real.sqrt_nonneg _
  have hX_nonneg : 0 ≤ X := mul_nonneg (Real.rpow_nonneg hr.le _) hNu_nonneg
  obtain ⟨h₀, w, G, hh0, hh0norm, hG, hw, hdecomp⟩ := hCT y r H g u hr hH hsol hg
  have hCT_H_le : ∀ z : ℝ, 0 ≤ z → CT * H * z ≤ CT' * H * z := by
    intro z hz
    have hHz : 0 ≤ H * z := mul_nonneg hH hz
    have h := mul_le_mul_of_nonneg_right hCT'_ge hHz
    calc CT * H * z = CT * (H * z) := by ring
      _ ≤ CT' * (H * z) := h
      _ = CT' * H * z := by ring
  have hh0norm' : √(scaledNormSq h₀.fst (Metric.ball y r) r) ≤
      √(scaledNormSq u.fst (Metric.ball y r) r) + CT' * H * r ^ (2 + α) := by
    have hstep := hCT_H_le (r ^ (2 + α)) (Real.rpow_nonneg hr.le _)
    linarith
  have hG_bound : ∀ k : ℕ, √(scaledNormSq (G k).fst
      (Metric.ball y (r / (2 : ℝ) ^ (k + 1))) (r / (2 : ℝ) ^ (k + 1))) ≤
      CT' * H * (r / (2 : ℝ) ^ k) ^ (2 + α) := by
    intro k
    have hbase := (hG k).2
    have hstep := hCT_H_le ((r / (2 : ℝ) ^ k) ^ (2 + α))
      (Real.rpow_nonneg (div_nonneg hr.le (pow_nonneg (by norm_num) _)) _)
    linarith
  have hw_bound : ∀ k : ℕ, √(scaledNormSq (w k).fst
      (Metric.ball y (r / (2 : ℝ) ^ k)) (r / (2 : ℝ) ^ k)) ≤
      CT' * H * (r / (2 : ℝ) ^ k) ^ (2 + α) := by
    intro k
    have hbase := (hw k).2
    have hstep := hCT_H_le ((r / (2 : ℝ) ^ k) ^ (2 + α))
      (Real.rpow_nonneg (div_nonneg hr.le (pow_nonneg (by norm_num) _)) _)
    linarith
  obtain ⟨P0, hP0_mem, hP0_N, hP0_dec⟩ :=
    m4x_vertex_shift (κ := κ) (ι := ι) (d := d) hd hβ hr hh0
  have hRk_pos : ∀ k : ℕ, 0 < r / (2 : ℝ) ^ (k + 1) := fun k =>
    div_pos hr (pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1))
  have hGvertex : ∀ k : ℕ, ∃ P ∈ explicitH2 (ι := ι) β,
      √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) (r / (2 : ℝ) ^ (k + 1))) (r / (2 : ℝ) ^ (k + 1))) ≤
        √(scaledNormSq (G k).fst (Metric.ball y (r / (2 : ℝ) ^ (k + 1)))
          (r / (2 : ℝ) ^ (k + 1))) ∧
      ∀ s : ℝ, 0 < s → s ≤ r / (2 : ℝ) ^ (k + 1) →
        √(scaledNormSq (fun z : 𝔼 => (G k).fst (y + z) - P ((coordIso e).symm z))
            (Metric.ball (0 : 𝔼) s) s) ≤
          (s / (r / (2 : ℝ) ^ (k + 1))) ^ 3 *
            √(scaledNormSq (G k).fst (Metric.ball y (r / (2 : ℝ) ^ (k + 1)))
              (r / (2 : ℝ) ^ (k + 1))) := fun k =>
    m4x_vertex_shift (κ := κ) (ι := ι) (d := d) hd hβ (hRk_pos k) (hG k).1
  let Pk : ℕ → RealConeModel κ ι → ℝ := fun k => Classical.choose (hGvertex k)
  have hPk_mem : ∀ k : ℕ, Pk k ∈ explicitH2 (ι := ι) β := fun k =>
    (Classical.choose_spec (hGvertex k)).1
  have hPk_N : ∀ k : ℕ, √(scaledNormSq (fun x : 𝔼 => Pk k ((coordIso e).symm x))
      (Metric.ball (0 : 𝔼) (r / (2 : ℝ) ^ (k + 1))) (r / (2 : ℝ) ^ (k + 1))) ≤
      √(scaledNormSq (G k).fst (Metric.ball y (r / (2 : ℝ) ^ (k + 1)))
        (r / (2 : ℝ) ^ (k + 1))) := fun k =>
    (Classical.choose_spec (hGvertex k)).2.1
  have hPk_dec : ∀ (k : ℕ) (s : ℝ), 0 < s → s ≤ r / (2 : ℝ) ^ (k + 1) →
      √(scaledNormSq (fun z : 𝔼 => (G k).fst (y + z) - Pk k ((coordIso e).symm z))
          (Metric.ball (0 : 𝔼) s) s) ≤
        (s / (r / (2 : ℝ) ^ (k + 1))) ^ 3 *
          √(scaledNormSq (G k).fst (Metric.ball y (r / (2 : ℝ) ^ (k + 1)))
            (r / (2 : ℝ) ^ (k + 1))) := fun k =>
    (Classical.choose_spec (hGvertex k)).2.2
  let Bser : ℝ := CT' * H * (2 : ℝ) ^ (2 + α)
  have hBser_nonneg : 0 ≤ Bser := by
    dsimp [Bser]
    exact mul_nonneg (mul_nonneg hCT'_nonneg hH) (Real.rpow_nonneg (by norm_num) _)
  have hseries_N : ∀ k : ℕ, √(scaledNormSq (fun x : 𝔼 => Pk k ((coordIso e).symm x))
      (Metric.ball (0 : 𝔼) (r / (2 : ℝ) ^ (k + 1))) (r / (2 : ℝ) ^ (k + 1))) ≤
      Bser * (r / (2 : ℝ) ^ (k + 1)) ^ (2 + α) := by
    intro k
    have hdouble : r / (2 : ℝ) ^ k = 2 * (r / (2 : ℝ) ^ (k + 1)) := by
      rw [pow_succ]
      field_simp
    calc √(scaledNormSq (fun x : 𝔼 => Pk k ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) (r / (2 : ℝ) ^ (k + 1))) (r / (2 : ℝ) ^ (k + 1)))
        ≤ √(scaledNormSq (G k).fst (Metric.ball y (r / (2 : ℝ) ^ (k + 1)))
          (r / (2 : ℝ) ^ (k + 1))) := hPk_N k
      _ ≤ CT' * H * (r / (2 : ℝ) ^ k) ^ (2 + α) := hG_bound k
      _ = Bser * (r / (2 : ℝ) ^ (k + 1)) ^ (2 + α) := by
          rw [hdouble, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hRk_pos k).le]
          dsimp [Bser]
          ring
  obtain ⟨qG, hqG_quad, hqG_eq, hqG_sum, hqG_tail⟩ :=
    hCs r Bser hr hBser_nonneg Pk hPk_mem hseries_N
  let P0f : 𝔼 → ℝ := fun z => P0 ((coordIso e).symm z)
  let Qpoly : 𝔼 → ℝ := fun z => P0f z - qG z
  have hP0_quad : m5_IsQuadPoly P0f :=
    m5_isQuadPoly_of_mem_explicitH2 (κ := κ) (ι := ι) β e hP0_mem
  have hQ_quad : m5_IsQuadPoly Qpoly := m4x_IsQuadPoly_sub hP0_quad hqG_quad
  obtain ⟨a, l, B, hBsym, hBrep⟩ := m4x_symmQuad_of_quad hQ_quad
  refine ⟨a, l, B, hBsym, ?_⟩
  intro s hs hsR
  obtain ⟨m, hm_lt, hm_le⟩ := m4x_exists_dyadic_annulus hr hs hsR
  let Rm : ℝ := r / (2 : ℝ) ^ m
  let Rk : ℕ → ℝ := fun k => r / (2 : ℝ) ^ (k + 1)
  have hRm_pos : 0 < Rm := div_pos hr (pow_pos (by norm_num : (0 : ℝ) < 2) m)
  have hs_le_Rm : s ≤ Rm := hm_le
  have hRm_double : Rm = 2 * (r / (2 : ℝ) ^ (m + 1)) := by
    dsimp [Rm]
    rw [pow_succ]
    field_simp
  have hRm_lt_two_s : Rm < 2 * s := by
    have h := hm_lt
    dsimp [Rm] at hRm_double ⊢
    linarith
  have htail_cond : r / (2 : ℝ) ^ m ≤ 2 * s := by
    have h := le_of_lt hRm_lt_two_s
    simpa [Rm] using h
  let W : 𝔼 → ℝ := fun z => (w m).fst (y + z)
  let H0 : 𝔼 → ℝ := fun z => h₀.fst (y + z)
  let Gkf : ℕ → 𝔼 → ℝ := fun k z => (G k).fst (y + z)
  let Pkf : ℕ → 𝔼 → ℝ := fun k z => Pk k ((coordIso e).symm z)
  let R2 : 𝔼 → ℝ := fun z => H0 z - P0f z
  let R3 : 𝔼 → ℝ := fun z => ∑ k ∈ Finset.range m, (Gkf k z - Pkf k z)
  let Tail : 𝔼 → ℝ := fun z => qG z - ∑ k ∈ Finset.range m, Pkf k z
  have hmem_W : MemLp W 2 (volume.restrict (Metric.ball (0 : 𝔼) s)) := by
    have hmem_wm : MemLp (w m).fst 2 (volume.restrict (Metric.ball y Rm)) :=
      Lp.memLp (w m).fst
    have hres : MemLp (w m).fst 2 (volume.restrict (Metric.ball y s)) :=
      hmem_wm.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hs_le_Rm) le_rfl)
    exact m4x_memLp_shift_ball hs hres
  have hmem_P0f : MemLp P0f 2 (volume.restrict (Metric.ball (0 : 𝔼) s)) :=
    m4x_memLp_ball_of_quad hP0_quad hs
  have hmem_H0 : MemLp H0 2 (volume.restrict (Metric.ball (0 : 𝔼) s)) := by
    have hmem_h0 : MemLp h₀.fst 2 (volume.restrict (Metric.ball y r)) := Lp.memLp h₀.fst
    have hres : MemLp h₀.fst 2 (volume.restrict (Metric.ball y s)) :=
      hmem_h0.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hsR) le_rfl)
    exact m4x_memLp_shift_ball hs hres
  have hmem_R2 : MemLp R2 2 (volume.restrict (Metric.ball (0 : 𝔼) s)) :=
    hmem_H0.sub hmem_P0f
  have hs_le_Rk : ∀ k ∈ Finset.range m, s ≤ Rk k := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    have hle : k + 1 ≤ m := Nat.succ_le_of_lt hkm
    have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    have hdiv : r / (2 : ℝ) ^ m ≤ r / (2 : ℝ) ^ (k + 1) := by
      have hpos1 : 0 < (2 : ℝ) ^ (k + 1) := pow_pos (by norm_num) _
      have hpos2 : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) _
      rw [div_le_div_iff₀ hpos2 hpos1]
      exact mul_le_mul_of_nonneg_left hpow hr.le
    exact le_trans hs_le_Rm hdiv
  have hmem_Gk_res : ∀ k ∈ Finset.range m,
      MemLp (fun z : 𝔼 => Gkf k z - Pkf k z) 2 (volume.restrict (Metric.ball (0 : 𝔼) s)) := by
    intro k hk
    have hle := hs_le_Rk k hk
    have hmem_Gk : MemLp (G k).fst 2
        (volume.restrict (Metric.ball y (r / (2 : ℝ) ^ (k + 1)))) := Lp.memLp (G k).fst
    have hres : MemLp (G k).fst 2 (volume.restrict (Metric.ball y s)) :=
      hmem_Gk.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hle) le_rfl)
    have hmem_Gk_shift : MemLp (fun z : 𝔼 => (G k).fst (y + z)) 2
        (volume.restrict (Metric.ball (0 : 𝔼) s)) := m4x_memLp_shift_ball hs hres
    have hmem_Pkf : MemLp (Pkf k) 2 (volume.restrict (Metric.ball (0 : 𝔼) s)) :=
      m4x_memLp_ball_of_quad (m5_isQuadPoly_of_mem_explicitH2 (κ := κ) (ι := ι) β e
        (hPk_mem k)) hs
    exact hmem_Gk_shift.sub hmem_Pkf
  have hmem_R3 : MemLp R3 2 (volume.restrict (Metric.ball (0 : 𝔼) s)) :=
    memLp_finsetSum (Finset.range m) hmem_Gk_res
  have hmem_Tail : MemLp Tail 2 (volume.restrict (Metric.ball (0 : 𝔼) s)) := by
    have hcont_qG : Continuous qG := m4x_continuous_of_quad hqG_quad
    have hcont_Pkf : ∀ k : ℕ, Continuous (Pkf k) := fun k =>
      m4x_continuous_of_quad (m5_isQuadPoly_of_mem_explicitH2 (κ := κ) (ι := ι) β e (hPk_mem k))
    have hcont_Tail : Continuous Tail := by
      dsimp [Tail]
      exact hcont_qG.sub (continuous_finset_sum (Finset.range m) (fun k _ => hcont_Pkf k))
    exact m5_memLp_ball_of_continuousOn hs hcont_Tail.continuousOn
  have hmem_W_R2 : MemLp (fun z : 𝔼 => W z + R2 z) 2 (volume.restrict (Metric.ball (0 : 𝔼) s)) :=
    hmem_W.add hmem_R2
  have hmem_W_R2_R3 : MemLp (fun z : 𝔼 => W z + R2 z - R3 z) 2
      (volume.restrict (Metric.ball (0 : 𝔼) s)) := hmem_W_R2.sub hmem_R3
  have hres_ae : (fun z : 𝔼 => u.fst (y + z) - Qpoly z) =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) s)]
      fun z => W z + R2 z - R3 z + Tail z := by
    have hdom_s : (· + y) ⁻¹' Metric.ball y s = Metric.ball (0 : 𝔼) s := by
      ext x
      simp [Metric.mem_ball, dist_eq_norm]
    have hmp_s : MeasurePreserving (· + y) (volume.restrict (Metric.ball (0 : 𝔼) s))
        (volume.restrict (Metric.ball y s)) :=
      measurePreserving_add_restrict (v := y) (Ω := Metric.ball y s)
        (Ω' := Metric.ball (0 : 𝔼) s) measurableSet_ball hdom_s
    have hdecomp_s := ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_ball hs_le_Rm) (hdecomp m)
    have hdecomp_shift : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : 𝔼) s),
        u.fst (y + z) = (w m).fst (y + z) + h₀.fst (y + z) -
          ∑ k ∈ Finset.range m, (G k).fst (y + z) := by
      have hq := Measure.QuasiMeasurePreserving.ae hmp_s.quasiMeasurePreserving hdecomp_s
      filter_upwards [hq] with z hz
      simpa [add_comm] using hz
    filter_upwards [hdecomp_shift] with z hz
    dsimp [W, R2, R3, Tail, H0, Gkf, Pkf, P0f, Qpoly]
    rw [hz]
    simp only [Finset.sum_sub_distrib]
    ring
  have htri_RHS : √(scaledNormSq (fun z : 𝔼 => u.fst (y + z) - Qpoly z)
      (Metric.ball (0 : 𝔼) s) s) ≤
      (√(scaledNormSq W (Metric.ball (0 : 𝔼) s) s) +
        √(scaledNormSq R2 (Metric.ball (0 : 𝔼) s) s)) +
        (∑ k ∈ Finset.range m,
          √(scaledNormSq (fun z : 𝔼 => Gkf k z - Pkf k z) (Metric.ball (0 : 𝔼) s) s)) +
        √(scaledNormSq Tail (Metric.ball (0 : 𝔼) s) s) := by
    have heq : √(scaledNormSq (fun z : 𝔼 => u.fst (y + z) - Qpoly z)
        (Metric.ball (0 : 𝔼) s) s) =
        √(scaledNormSq (fun z : 𝔼 => W z + R2 z - R3 z + Tail z)
          (Metric.ball (0 : 𝔼) s) s) := by
      rw [m5_scaledNormSq_congr_ae hres_ae]
    rw [heq]
    have h1 : √(scaledNormSq (fun z : 𝔼 => W z + R2 z - R3 z + Tail z)
        (Metric.ball (0 : 𝔼) s) s) ≤
        √(scaledNormSq (fun z : 𝔼 => W z + R2 z - R3 z)
          (Metric.ball (0 : 𝔼) s) s) +
        √(scaledNormSq Tail (Metric.ball (0 : 𝔼) s) s) :=
      m4x_sqrt_scaledNormSq_add_le hs hmem_W_R2_R3 hmem_Tail
    have h2 : √(scaledNormSq (fun z : 𝔼 => W z + R2 z - R3 z)
        (Metric.ball (0 : 𝔼) s) s) ≤
        √(scaledNormSq (fun z : 𝔼 => W z + R2 z) (Metric.ball (0 : 𝔼) s) s) +
        √(scaledNormSq R3 (Metric.ball (0 : 𝔼) s) s) :=
      m4x_sqrt_scaledNormSq_sub_le hs hmem_W_R2 hmem_R3
    have h3 : √(scaledNormSq (fun z : 𝔼 => W z + R2 z)
        (Metric.ball (0 : 𝔼) s) s) ≤
        √(scaledNormSq W (Metric.ball (0 : 𝔼) s) s) +
        √(scaledNormSq R2 (Metric.ball (0 : 𝔼) s) s) :=
      m4x_sqrt_scaledNormSq_add_le hs hmem_W hmem_R2
    have h4 : √(scaledNormSq R3 (Metric.ball (0 : 𝔼) s) s) ≤
        ∑ k ∈ Finset.range m,
          √(scaledNormSq (fun z : 𝔼 => Gkf k z - Pkf k z) (Metric.ball (0 : 𝔼) s) s) :=
      m4x_sqrt_scaledNormSq_finset_sum_le (Finset.range m) hs hmem_Gk_res
    linarith [h1, h2, h3, h4]
  have hW_bound : √(scaledNormSq W (Metric.ball (0 : 𝔼) s) s) ≤
      Cw * H * s ^ (2 + α) := by
    have hshiftW : scaledNormSq W (Metric.ball (0 : 𝔼) s) s =
        scaledNormSq (w m).fst (Metric.ball y s) s := by
      dsimp [W]
      exact m4x_scaledNormSq_shift (d := d) y hs (f := (w m).fst)
    have hsubsetW : scaledNormSq (w m).fst (Metric.ball y s) s ≤
        (Rm / s) ^ d * scaledNormSq (w m).fst (Metric.ball y Rm) Rm :=
      m5_scaledNormSq_ball_subset hs hRm_pos (Metric.ball_subset_ball hs_le_Rm)
        (Lp.memLp (w m).fst)
    have hratio_le : Rm / s ≤ 2 := by
      rw [div_le_iff₀ hs]
      linarith
    have hpow_le : (Rm / s) ^ d ≤ (2 : ℝ) ^ d :=
      pow_le_pow_left₀ (div_nonneg hRm_pos.le hs.le) hratio_le d
    have hNw_nonneg : 0 ≤ scaledNormSq (w m).fst (Metric.ball y Rm) Rm :=
      m5_scaledNormSq_nonneg (f := (w m).fst) (B := Metric.ball y Rm) (ρ := Rm) hRm_pos
    have hstep1 : scaledNormSq W (Metric.ball (0 : 𝔼) s) s ≤
        (2 : ℝ) ^ d * scaledNormSq (w m).fst (Metric.ball y Rm) Rm := by
      rw [hshiftW]
      exact hsubsetW.trans (mul_le_mul_of_nonneg_right hpow_le hNw_nonneg)
    have hsqrt1 := Real.sqrt_le_sqrt hstep1
    have hsqrt_mul : √((2 : ℝ) ^ d * scaledNormSq (w m).fst (Metric.ball y Rm) Rm) =
        √((2 : ℝ) ^ d) * √(scaledNormSq (w m).fst (Metric.ball y Rm) Rm) :=
      Real.sqrt_mul (pow_nonneg (by norm_num) d) _
    rw [hsqrt_mul] at hsqrt1
    have hsqrt2 : √((2 : ℝ) ^ d) ≤ (2 : ℝ) ^ d := m4x_sqrt_two_pow_le d
    have hNw_bound : √(scaledNormSq (w m).fst (Metric.ball y Rm) Rm) ≤
        CT' * H * Rm ^ (2 + α) := hw_bound m
    have hsqrt3 : √((2 : ℝ) ^ d) * √(scaledNormSq (w m).fst (Metric.ball y Rm) Rm) ≤
        (2 : ℝ) ^ d * (CT' * H * Rm ^ (2 + α)) := by
      exact mul_le_mul hsqrt2 hNw_bound (Real.sqrt_nonneg _)
        (pow_nonneg (by norm_num) d)
    have hRm_le : Rm ^ (2 + α) ≤ (2 * s) ^ (2 + α) :=
      Real.rpow_le_rpow hRm_pos.le (le_of_lt hRm_lt_two_s) (by linarith)
    have h2s : (2 * s) ^ (2 + α) = (2 : ℝ) ^ (2 + α) * s ^ (2 + α) :=
      Real.mul_rpow (by norm_num) hs.le
    have hCH_nonneg : 0 ≤ CT' * H := mul_nonneg hCT'_nonneg hH
    calc √(scaledNormSq W (Metric.ball (0 : 𝔼) s) s)
        ≤ (2 : ℝ) ^ d * (CT' * H * Rm ^ (2 + α)) := hsqrt1.trans hsqrt3
      _ ≤ (2 : ℝ) ^ d * (CT' * H * ((2 : ℝ) ^ (2 + α) * s ^ (2 + α))) := by
          have h := mul_le_mul_of_nonneg_left hRm_le hCH_nonneg
          have h' : CT' * H * Rm ^ (2 + α) ≤
              CT' * H * ((2 : ℝ) ^ (2 + α) * s ^ (2 + α)) := by
            calc CT' * H * Rm ^ (2 + α)
                ≤ CT' * H * (2 * s) ^ (2 + α) := h
              _ = CT' * H * ((2 : ℝ) ^ (2 + α) * s ^ (2 + α)) := by rw [h2s]
          exact mul_le_mul_of_nonneg_left h' (pow_nonneg (by norm_num) d)
      _ = Cw * H * s ^ (2 + α) := by dsimp [Cw]; ring
  have hR2_bound : √(scaledNormSq R2 (Metric.ball (0 : 𝔼) s) s) ≤
      (X + CT' * H) * s ^ (2 + α) := by
    have hdec := hP0_dec s hs hsR
    have hdiv_le1 : s / r ≤ 1 := (div_le_one hr).2 hsR
    have hdiv_nonneg : 0 ≤ s / r := div_nonneg hs.le hr.le
    have hexp : (s / r) ^ 3 ≤ (s / r) ^ (2 + α) := by
      have h3r : (s / r) ^ 3 = (s / r) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h3r]
      exact Real.rpow_le_rpow_of_exponent_ge' hdiv_nonneg hdiv_le1 (by linarith) (by linarith)
    have hN0_le : √(scaledNormSq h₀.fst (Metric.ball y r) r) ≤
        Nu + CT' * H * r ^ (2 + α) := hh0norm'
    have hstep1 : √(scaledNormSq R2 (Metric.ball (0 : 𝔼) s) s) ≤
        (s / r) ^ 3 * (Nu + CT' * H * r ^ (2 + α)) :=
      hdec.trans (mul_le_mul_of_nonneg_left hN0_le
        (pow_nonneg hdiv_nonneg 3))
    have hsum_nonneg : 0 ≤ Nu + CT' * H * r ^ (2 + α) :=
      add_nonneg hNu_nonneg (mul_nonneg (mul_nonneg hCT'_nonneg hH)
        (Real.rpow_nonneg hr.le _))
    have hstep2 : (s / r) ^ 3 * (Nu + CT' * H * r ^ (2 + α)) ≤
        (s / r) ^ (2 + α) * (Nu + CT' * H * r ^ (2 + α)) :=
      mul_le_mul_of_nonneg_right hexp hsum_nonneg
    have hsplitpow : (s / r) ^ (2 + α) * (Nu + CT' * H * r ^ (2 + α)) =
        (X + CT' * H) * s ^ (2 + α) := by
      have hrpow_pos : 0 < r ^ (2 + α) := Real.rpow_pos_of_pos hr _
      have hsr : (s / r) ^ (2 + α) = s ^ (2 + α) * (r ^ (2 + α))⁻¹ := by
        rw [Real.div_rpow hs.le hr.le, div_eq_mul_inv]
      have hneg : r ^ (-(2 + α)) = (r ^ (2 + α))⁻¹ := Real.rpow_neg hr.le (2 + α)
      dsimp [X]
      rw [hsr, hneg]
      field_simp [hrpow_pos.ne']
    exact (hstep1.trans hstep2).trans_eq hsplitpow
  have hRk_double : ∀ k : ℕ, r / (2 : ℝ) ^ k = 2 * Rk k := by
    intro k
    dsimp [Rk]
    rw [pow_succ]
    field_simp
  have hGres_bound : ∀ k ∈ Finset.range m,
      √(scaledNormSq (fun z : 𝔼 => Gkf k z - Pkf k z) (Metric.ball (0 : 𝔼) s) s) ≤
        CT' * H * (2 : ℝ) ^ (2 + α) * s ^ 3 * Rk k ^ (α - 1) := by
    intro k hk
    have hle_Rk : s ≤ Rk k := hs_le_Rk k hk
    have hRkpos : 0 < Rk k := hRk_pos k
    have hdec := hPk_dec k s hs hle_Rk
    have hNG := hG_bound k
    have hdec' : √(scaledNormSq (fun z : 𝔼 => Gkf k z - Pkf k z)
        (Metric.ball (0 : 𝔼) s) s) ≤
        (s / Rk k) ^ 3 * (CT' * H * (r / (2 : ℝ) ^ k) ^ (2 + α)) :=
      hdec.trans (mul_le_mul_of_nonneg_left hNG
        (pow_nonneg (div_nonneg hs.le hRkpos.le) 3))
    have hpow2 : (r / (2 : ℝ) ^ k) ^ (2 + α) =
        (2 : ℝ) ^ (2 + α) * Rk k ^ (2 + α) := by
      rw [hRk_double k, Real.mul_rpow (by norm_num) hRkpos.le]
    have halg := m4x_div_pow_mul_rpow (R := Rk k) (s := s) (α := α) hRkpos
    calc √(scaledNormSq (fun z : 𝔼 => Gkf k z - Pkf k z) (Metric.ball (0 : 𝔼) s) s)
        ≤ (s / Rk k) ^ 3 * (CT' * H * (r / (2 : ℝ) ^ k) ^ (2 + α)) := hdec'
      _ = (s / Rk k) ^ 3 * (CT' * H * ((2 : ℝ) ^ (2 + α) * Rk k ^ (2 + α))) := by
          rw [hpow2]
      _ = CT' * H * (2 : ℝ) ^ (2 + α) * ((s / Rk k) ^ 3 * Rk k ^ (2 + α)) := by ring
      _ = CT' * H * (2 : ℝ) ^ (2 + α) * (s ^ 3 * Rk k ^ (α - 1)) := by rw [halg]
      _ = CT' * H * (2 : ℝ) ^ (2 + α) * s ^ 3 * Rk k ^ (α - 1) := by ring
  have hsumG_bound : (∑ k ∈ Finset.range m,
      √(scaledNormSq (fun z : 𝔼 => Gkf k z - Pkf k z) (Metric.ball (0 : 𝔼) s) s)) ≤
      Cg * H * s ^ (2 + α) := by
    have hsum_le := Finset.sum_le_sum hGres_bound
    have hfactor : (∑ k ∈ Finset.range m,
        CT' * H * (2 : ℝ) ^ (2 + α) * s ^ 3 * Rk k ^ (α - 1)) =
        CT' * H * (2 : ℝ) ^ (2 + α) * s ^ 3 *
          (∑ k ∈ Finset.range m, Rk k ^ (α - 1)) := by
      rw [Finset.mul_sum]
    have hnegsum := m4x_geom_neg_sum (r := r) (s := s) (α := α) hr hs hα1 (m := m) hm_le
    have hnegsum' : (∑ k ∈ Finset.range m, Rk k ^ (α - 1)) ≤ Ag * s ^ (α - 1) := by
      simpa [Rk, Ag, qg] using hnegsum
    have hfac_nonneg : 0 ≤ CT' * H * (2 : ℝ) ^ (2 + α) * s ^ 3 := by
      exact mul_nonneg (mul_nonneg (mul_nonneg hCT'_nonneg hH)
        (Real.rpow_nonneg (by norm_num) _)) (pow_nonneg hs.le 3)
    calc (∑ k ∈ Finset.range m,
          √(scaledNormSq (fun z : 𝔼 => Gkf k z - Pkf k z) (Metric.ball (0 : 𝔼) s) s))
        ≤ ∑ k ∈ Finset.range m,
            CT' * H * (2 : ℝ) ^ (2 + α) * s ^ 3 * Rk k ^ (α - 1) := hsum_le
      _ = CT' * H * (2 : ℝ) ^ (2 + α) * s ^ 3 *
            (∑ k ∈ Finset.range m, Rk k ^ (α - 1)) := hfactor
      _ ≤ CT' * H * (2 : ℝ) ^ (2 + α) * s ^ 3 * (Ag * s ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hnegsum' hfac_nonneg
      _ = CT' * H * (2 : ℝ) ^ (2 + α) * Ag * (s ^ 3 * s ^ (α - 1)) := by ring
      _ = CT' * H * (2 : ℝ) ^ (2 + α) * Ag * s ^ (2 + α) := by
          rw [m4x_pow_three_mul_rpow_sub_one hs]
      _ = Cg * H * s ^ (2 + α) := by dsimp [Cg, Ag, qg]; ring
  have htail_eq : ∀ x : 𝔼, Tail x = ∑' k : ℕ, Pk (m + k) ((coordIso e).symm x) := by
    intro x
    dsimp [Tail, Pkf]
    have hcomm : (fun k : ℕ => Pk (m + k) ((coordIso e).symm x)) =
        fun k => Pk (k + m) ((coordIso e).symm x) := by
      funext k; rw [Nat.add_comm]
    rw [hcomm, hqG_eq x]
    have hsplit := (hqG_sum x).sum_add_tsum_nat_add m
    rw [← hsplit]
    ring
  have hTail_point : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : 𝔼) s),
      |Tail x| ≤ Cs * Bser * s ^ (2 + α) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hxball
    have hxnorm : ‖x‖ ≤ s := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hxball)
    rw [htail_eq x]
    exact hqG_tail m s hs htail_cond x hxnorm
  have hTail_bound : √(scaledNormSq Tail (Metric.ball (0 : 𝔼) s) s) ≤
      Cτ * H * s ^ (2 + α) := by
    have hM_nonneg : 0 ≤ Cs * Bser * s ^ (2 + α) :=
      mul_nonneg (mul_nonneg hCs_nonneg hBser_nonneg) (Real.rpow_nonneg hs.le _)
    have hb := m4x_sqrt_scaledNormSq_const_bound_ball (d := d) hs hM_nonneg hmem_Tail hTail_point
    refine hb.trans_eq ?_
    dsimp [Cτ, V, Bser]
    ring
  have hsum_components : √(scaledNormSq (fun z : 𝔼 => u.fst (y + z) - Qpoly z)
      (Metric.ball (0 : 𝔼) s) s) ≤
      (Cw * H + (X + CT' * H) + Cg * H + Cτ * H) * s ^ (2 + α) := by
    have hs_pow_nonneg : 0 ≤ s ^ (2 + α) := Real.rpow_nonneg hs.le _
    have h2 := add_le_add (add_le_add (add_le_add hW_bound hR2_bound) hsumG_bound) hTail_bound
    have hle := htri_RHS.trans h2
    calc √(scaledNormSq (fun z : 𝔼 => u.fst (y + z) - Qpoly z)
          (Metric.ball (0 : 𝔼) s) s)
        ≤ Cw * H * s ^ (2 + α) + (X + CT' * H) * s ^ (2 + α) +
            Cg * H * s ^ (2 + α) + Cτ * H * s ^ (2 + α) := hle
      _ = (Cw * H + (X + CT' * H) + Cg * H + Cτ * H) * s ^ (2 + α) := by ring
  have hinner : Cw * H + (X + CT' * H) + Cg * H + Cτ * H ≤ C * (H + X) := by
    dsimp [C]
    nlinarith [hH, hX_nonneg, hCw_nonneg, hCT'_nonneg, hCg_nonneg, hCτ_nonneg]
  have hshift_bound : √(scaledNormSq (fun z : 𝔼 => u.fst (y + z) - Qpoly z)
      (Metric.ball (0 : 𝔼) s) s) ≤ C * (H + X) * s ^ (2 + α) := by
    have hs_pow_nonneg : 0 ≤ s ^ (2 + α) := Real.rpow_nonneg hs.le _
    calc √(scaledNormSq (fun z : 𝔼 => u.fst (y + z) - Qpoly z)
          (Metric.ball (0 : 𝔼) s) s)
        ≤ (Cw * H + (X + CT' * H) + Cg * H + Cτ * H) * s ^ (2 + α) := hsum_components
      _ ≤ (C * (H + X)) * s ^ (2 + α) := mul_le_mul_of_nonneg_right hinner hs_pow_nonneg
      _ = C * (H + X) * s ^ (2 + α) := by ring
  have htarget_fun : (fun x : 𝔼 => u.fst x - (a + l (x - y) + B (x - y) (x - y) / 2)) =
      fun x => u.fst x - Qpoly (x - y) := by
    funext x
    rw [hBrep (x - y)]
    ring
  have hshift_eq : scaledNormSq (fun x : 𝔼 => u.fst x - Qpoly (x - y))
      (Metric.ball y s) s =
      scaledNormSq (fun z : 𝔼 => u.fst (y + z) - Qpoly z) (Metric.ball (0 : 𝔼) s) s := by
    have h := m4x_scaledNormSq_shift (d := d) y hs (f := fun x : 𝔼 => u.fst x - Qpoly (x - y))
    rw [← h]
    congr 1
    funext z
    simp
  rw [htarget_fun, hshift_eq]
  simpa [X, Nu] using hshift_bound


lemma m4x_quadE_isQuadPoly [IsEmpty κ] (i0 : ι) (e : RealConeIndex κ ι ≃ Fin d) :
    m5_IsQuadPoly (m5_quadE (κ := κ) (ι := ι) i0 e) := by
  let proj : 𝔼 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (e (Sum.inr i0))
  refine ⟨0, 0, proj.smulRight proj, fun x => ?_⟩
  simp only [m5_quadE, m5_quad, m5_eucl_coordIso_symm]
  simp [proj, ContinuousLinearMap.smulRight_apply]
  ring

lemma m4x_quad_comp_add {f : 𝔼 → ℝ} (hf : m5_IsQuadPoly f) (y : 𝔼) :
    m5_IsQuadPoly (fun z => f (y + z)) := by
  rcases hf with ⟨c, l, B, hrep⟩
  refine ⟨c + l y + (1 / 2 : ℝ) * B y y,
    l + (1 / 2 : ℝ) • ((B y) + B.flip y), B, ?_⟩
  intro z
  dsimp only
  rw [hrep (y + z)]
  simp only [map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, ContinuousLinearMap.flip_apply]
  ring

lemma m4x_scaledNormSq_const_mul [NeZero d] {f : 𝔼 → ℝ} {B : Set 𝔼} {ρ c : ℝ} :
    scaledNormSq (fun x => c * f x) B ρ = c ^ 2 * scaledNormSq f B ρ := by
  unfold scaledNormSq
  have hfun : (fun x => (c * f x) ^ 2) = fun x => c ^ 2 * f x ^ 2 := by
    funext x; ring
  rw [hfun, integral_const_mul]
  ring

lemma m4x_sqrt_scaledNormSq_const_mul [NeZero d] {f : 𝔼 → ℝ} {B : Set 𝔼} {ρ c : ℝ} :
    √(scaledNormSq (fun x => c * f x) B ρ) = |c| * √(scaledNormSq f B ρ) := by
  rw [m4x_scaledNormSq_const_mul]
  have hsq : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
  rw [hsq, Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq (abs_nonneg c)]


set_option maxHeartbeats 4000000 in
theorem exists_local_rep_empty_m4x [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {f : 𝔼 → ℝ} {y₀ : 𝔼} (hy₀ : y₀ ∈ Ω)
    {r₀ H : ℝ} (hr₀ : 0 < r₀)
    (hf : ∀ z ∈ ball y₀ r₀, ∀ z' ∈ ball y₀ r₀, |f z - f z'| ≤ H * ‖z - z'‖ ^ α)
    {F : Lp ℝ 2 (volume.restrict Ω)} (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] f)
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) :
    ∃ r : ℝ, 0 < r ∧ ball y₀ r ⊆ Ω ∧ ∃ U : 𝔼 → ℝ, ContDiffOn ℝ 2 U (ball y₀ r) ∧
      U =ᵐ[volume.restrict (ball y₀ r)] v.fst := by
  classical
  obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp hΩ y₀ hy₀
  let r : ℝ := min (ε / 4) (min (r₀ / 4) (1 / 2))
  have hr : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hr_le_one : r ≤ 1 := by
    have h1 : r ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have h2r_lt_r0 : 2 * r < r₀ := by
    have h1 : r ≤ r₀ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have h2r_lt_ε : 2 * r < ε := by
    have h1 : r ≤ ε / 4 := min_le_left _ _
    linarith
  have hr_le_2r : r ≤ 2 * r := by linarith
  have hball2_Ω : Metric.ball y₀ (2 * r) ⊆ Ω :=
    (Metric.ball_subset_ball h2r_lt_ε.le).trans hεball
  have hball2_r0 : Metric.ball y₀ (2 * r) ⊆ Metric.ball y₀ r₀ :=
    Metric.ball_subset_ball h2r_lt_r0.le
  have hr_Ω : Metric.ball y₀ r ⊆ Ω :=
    (Metric.ball_subset_ball hr_le_2r).trans hball2_Ω
  have h2r_pos : 0 < 2 * r := by linarith
  let V : ℝ := Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal)
  have hV_nonneg : 0 ≤ V := Real.sqrt_nonneg _
  let Hnn : ℝ := max H 0
  have hHnn_nonneg : 0 ≤ Hnn := le_max_right _ _
  let Hexp : ℝ := Hnn * V
  have hHexp_nonneg : 0 ≤ Hexp := mul_nonneg hHnn_nonneg hV_nonneg
  have hmem_v_ball2 : MemLp (v.fst : 𝔼 → ℝ) 2 (volume.restrict (Metric.ball y₀ (2 * r))) :=
    (Lp.memLp v.fst).mono_measure (Measure.restrict_mono hball2_Ω le_rfl)
  let Nv2 : ℝ := √(scaledNormSq v.fst (Metric.ball y₀ (2 * r)) (2 * r))
  have hNv2_nonneg : 0 ≤ Nv2 := Real.sqrt_nonneg _
  let Kv : ℝ := (2 : ℝ) ^ d * Nv2
  have hKv_nonneg : 0 ≤ Kv := mul_nonneg (pow_nonneg (by norm_num) d) hNv2_nonneg
  let Mq : ℝ := (1 / 2 : ℝ) * (‖y₀‖ + 2 * r) ^ 2
  have hMq_nonneg : 0 ≤ Mq := by
    dsimp [Mq]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  let Mf : ℝ := |f y₀| + Hnn
  have hMf_nonneg : 0 ≤ Mf := by
    dsimp [Mf]
    exact add_nonneg (abs_nonneg _) hHnn_nonneg
  let K : ℝ := Kv + Mf * (Mq * V)
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    exact add_nonneg hKv_nonneg (mul_nonneg hMf_nonneg (mul_nonneg hMq_nonneg hV_nonneg))
  obtain ⟨Cexp, hCexp_nonneg, hCexp⟩ :=
    expansion_at_centre_empty_m4x (κ := κ) (ι := ι) (d := d) hd β hβ e hα0 hα1
  let A : ℝ := Cexp * (Hexp + r ^ (-(2 + α)) * K)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg hCexp_nonneg
      (add_nonneg hHexp_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) hK_nonneg))
  obtain ⟨i0⟩ := m5_nonempty_iota (κ := κ) (ι := ι) (d := d) hd e
  have hball_sub2 : ∀ y ∈ Metric.ball y₀ r, Metric.ball y r ⊆ Metric.ball y₀ (2 * r) := by
    intro y hy
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    have hy_dist : dist y y₀ < r := by simpa [Metric.mem_ball] using hy
    calc dist z y₀ ≤ dist z y + dist y y₀ := dist_triangle _ _ _
      _ < r + r := add_lt_add hz hy_dist
      _ = 2 * r := by ring
  have hexp_tuple : ∀ y ∈ Metric.ball y₀ r,
      ∃ p : ℝ × ((𝔼 →L[ℝ] ℝ) × (𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)),
        (∀ u w : 𝔼, p.2.2 u w = p.2.2 w u) ∧
        ∀ s : ℝ, 0 < s → s ≤ r →
          √(scaledNormSq (fun x : 𝔼 => v.fst x -
              (p.1 + p.2.1 (x - y) + p.2.2 (x - y) (x - y) / 2))
            (Metric.ball y s) s) ≤ A * s ^ (2 + α) := by
    intro y hy
    have hy_r0 : y ∈ Metric.ball y₀ r₀ :=
      hball2_r0 (Metric.ball_subset_ball hr_le_2r hy)
    have hball_y_sub2 := hball_sub2 y hy
    have hball_y_Ω : Metric.ball y r ⊆ Ω := hball_y_sub2.trans hball2_Ω
    obtain ⟨rhs_q, hq_mem, hgq_mem, hrhs_q_ae, hq_weak⟩ :=
      m5_quad_isWeakSolution_ball (κ := κ) (ι := ι) (d := d) β e i0
        (x := y) (R := r) hr
    let qE : 𝔼 → ℝ := m5_quadE (κ := κ) (ι := ι) i0 e
    let qPair : L2Pair volume (Metric.ball y r) := classicalPair hq_mem hgq_mem
    let u_y : L2Pair volume (Metric.ball y r) :=
      (L2Pair.restrict hball_y_Ω v) + (f y) • qPair
    let rhs_y : Lp ℝ 2 (volume.restrict (Metric.ball y r)) :=
      restrictLp hball_y_Ω F + (f y) • rhs_q
    have hweak_y : (coneCoeff β e).IsWeakSolution rhs_y u_y := by
      have hq_smul : (coneCoeff β e).IsWeakSolution ((f y) • rhs_q) ((f y) • qPair) :=
        CoeffField.IsWeakSolution.smul (coneCoeff β e) hq_weak (f y)
      have hadd : (coneCoeff β e).IsWeakSolution
          (restrictLp hball_y_Ω F + (f y) • rhs_q)
          ((L2Pair.restrict hball_y_Ω v) + (f y) • qPair) :=
        CoeffField.IsWeakSolution.add (coneCoeff β e) (hv.restrict hball_y_Ω) hq_smul
      simpa [rhs_y, u_y] using hadd
    have hrhs_ae : (rhs_y : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball y r)]
        fun z => f z - f y := by
      have hF_ae_s : (F : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball y r)] f :=
        ae_restrict_of_ae_restrict_of_subset hball_y_Ω hF
      have hresF_ae := restrictLp_ae hball_y_Ω F
      have hadd_ae := Lp.coeFn_add (restrictLp hball_y_Ω F) ((f y) • rhs_q)
      have hsmul_ae := Lp.coeFn_smul (f y) rhs_q
      filter_upwards [hadd_ae, hresF_ae, hF_ae_s, hsmul_ae, hrhs_q_ae] with z hz_add hz_resF hz_F hz_smul hz_q
      rw [hz_add]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz_resF, hz_F, hz_smul, hz_q]
      ring
    have hrhs_bound : ∀ s : ℝ, 0 < s → s ≤ r →
        √(scaledNormSq (rhs_y : 𝔼 → ℝ) (Metric.ball y s) s) ≤ Hexp * s ^ α := by
      intro s hs hsR
      have hmem_s : MemLp (rhs_y : 𝔼 → ℝ) 2 (volume.restrict (Metric.ball y s)) :=
        (Lp.memLp rhs_y).mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hsR) le_rfl)
      have hbound_ae : ∀ᵐ z ∂volume.restrict (Metric.ball y s),
          |(rhs_y : 𝔼 → ℝ) z| ≤ Hnn * ‖z - y‖ ^ α := by
        have hae_s := ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hsR) hrhs_ae
        filter_upwards [hae_s, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz_rhs hzball
        rw [hz_rhs]
        have hz_yr : z ∈ Metric.ball y r := Metric.ball_subset_ball hsR hzball
        have hz_r0 : z ∈ Metric.ball y₀ r₀ := hball2_r0 (hball_y_sub2 hz_yr)
        have hfz := hf z hz_r0 y hy_r0
        have hHle : H * ‖z - y‖ ^ α ≤ Hnn * ‖z - y‖ ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left H 0) (Real.rpow_nonneg (norm_nonneg _) _)
        exact hfz.trans hHle
      have hres := m5_scaledNormSq_le_of_rpow_bound (d := d) hs hHnn_nonneg hα0 hmem_s hbound_ae
      refine hres.trans_eq ?_
      dsimp [Hexp]; ring
    have hfst_add_eq : u_y.fst = (L2Pair.restrict hball_y_Ω v).fst + (f y) • qPair.fst := by
      dsimp [u_y]
    have hu_y_fst_ae : (u_y.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball y r)]
        fun x => ((L2Pair.restrict hball_y_Ω v).fst : 𝔼 → ℝ) x +
          f y * (qPair.fst : 𝔼 → ℝ) x := by
      rw [hfst_add_eq]
      have hadd_ae := Lp.coeFn_add ((L2Pair.restrict hball_y_Ω v).fst) ((f y) • qPair.fst)
      have hsmul_ae := Lp.coeFn_smul (f y) qPair.fst
      filter_upwards [hadd_ae, hsmul_ae] with x hx_add hx_smul
      rw [hx_add]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx_smul]
    have hu_y_ae : (u_y.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball y r)]
        fun x => v.fst x + f y * qE x := by
      have hres : ((L2Pair.restrict hball_y_Ω v).fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball y r)] v.fst := by
        rw [L2Pair.restrict_fst]
        exact restrictLp_ae hball_y_Ω v.fst
      have hqpair : (qPair.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball y r)] qE := by
        rw [show qPair.fst = hq_mem.toLp qE from classicalPair_fst hq_mem hgq_mem]
        exact MemLp.coeFn_toLp hq_mem
      filter_upwards [hu_y_fst_ae, hres, hqpair] with x hx_u hx_v hx_q
      rw [hx_u, hx_v, hx_q]
    have hu_y_bound : √(scaledNormSq (u_y.fst : 𝔼 → ℝ) (Metric.ball y r) r) ≤ K := by
      have hcongr := m5_scaledNormSq_congr_ae (ρ := r) hu_y_fst_ae
      rw [hcongr]
      have hmem_res_v : MemLp ((L2Pair.restrict hball_y_Ω v).fst : 𝔼 → ℝ) 2 (volume.restrict (Metric.ball y r)) :=
        Lp.memLp _
      have hmem_smulq : MemLp (fun x => f y * (qPair.fst : 𝔼 → ℝ) x) 2 (volume.restrict (Metric.ball y r)) :=
        (Lp.memLp (qPair.fst : 𝔼 → ℝ)).const_mul (f y)
      have htri := m4x_sqrt_scaledNormSq_add_le hr hmem_res_v hmem_smulq
      have hN_res : √(scaledNormSq ((L2Pair.restrict hball_y_Ω v).fst : 𝔼 → ℝ) (Metric.ball y r) r) ≤ Kv := by
        have hae_fst : ((L2Pair.restrict hball_y_Ω v).fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball y r)] v.fst := by
          rw [L2Pair.restrict_fst]
          exact restrictLp_ae hball_y_Ω v.fst
        rw [m5_scaledNormSq_congr_ae hae_fst]
        have hsubv := m5_scaledNormSq_ball_subset (d := d) (x := y) (y := y₀) hr h2r_pos
          hball_y_sub2 hmem_v_ball2
        have hratio : 2 * r / r = 2 := by field_simp [hr.ne']
        rw [hratio] at hsubv
        have hsqrt := Real.sqrt_le_sqrt hsubv
        have hmul : √((2 : ℝ) ^ d * scaledNormSq v.fst (Metric.ball y₀ (2 * r)) (2 * r)) =
            √((2 : ℝ) ^ d) * Nv2 := by
          rw [Real.sqrt_mul (pow_nonneg (by norm_num) d)]
          rfl
        rw [hmul] at hsqrt
        have hsqrt2 := m4x_sqrt_two_pow_le d
        calc √(scaledNormSq v.fst (Metric.ball y r) r)
            ≤ √((2 : ℝ) ^ d) * Nv2 := hsqrt
          _ ≤ (2 : ℝ) ^ d * Nv2 := mul_le_mul_of_nonneg_right hsqrt2 hNv2_nonneg
          _ = Kv := rfl
      have hN_smulq : √(scaledNormSq (fun x => f y * (qPair.fst : 𝔼 → ℝ) x)
          (Metric.ball y r) r) ≤ Mf * (Mq * V) := by
        rw [m4x_sqrt_scaledNormSq_const_mul]
        have hqpair_norm : √(scaledNormSq (qPair.fst : 𝔼 → ℝ) (Metric.ball y r) r) ≤ Mq * V := by
          have hqpair_ae : (qPair.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball y r)] qE := by
            rw [show qPair.fst = hq_mem.toLp qE from classicalPair_fst hq_mem hgq_mem]
            exact MemLp.coeFn_toLp hq_mem
          rw [m5_scaledNormSq_congr_ae hqpair_ae]
          have hqE_point : ∀ᵐ x ∂volume.restrict (Metric.ball y r), |qE x| ≤ Mq := by
            filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hxball
            have hx_dist : ‖x - y‖ < r := by
              simpa [Metric.mem_ball, dist_eq_norm] using hxball
            have hy_dist : ‖y - y₀‖ < r := by
              simpa [Metric.mem_ball, dist_eq_norm] using hy
            have hx_norm : ‖x‖ ≤ ‖y₀‖ + 2 * r := by
              have h1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
                calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
                  _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
              have h2 : ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := by
                calc ‖y‖ = ‖(y - y₀) + y₀‖ := by rw [sub_add_cancel]
                  _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
              linarith
            have hqE_x : qE x = (1 / 2 : ℝ) * (x (e (Sum.inr i0))) ^ 2 := by
              simp [qE, m5_quadE, m5_quad, m5_eucl_coordIso_symm]
            have hcoord_le : |x (e (Sum.inr i0))| ≤ ‖x‖ := by
              have h := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ) x (e (Sum.inr i0))
              simpa using h
            have hcoord2 : (x (e (Sum.inr i0))) ^ 2 ≤ (‖y₀‖ + 2 * r) ^ 2 := by
              have h2 : (x (e (Sum.inr i0))) ^ 2 = |x (e (Sum.inr i0))| ^ 2 := (sq_abs _).symm
              rw [h2]
              have h3 : |x (e (Sum.inr i0))| ^ 2 ≤ ‖x‖ ^ 2 := by
                have := pow_le_pow_left₀ (abs_nonneg _) hcoord_le 2
                simpa using this
              have h4 : ‖x‖ ^ 2 ≤ (‖y₀‖ + 2 * r) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
              linarith
            rw [hqE_x]
            have hnonneg : 0 ≤ (1 / 2 : ℝ) * (x (e (Sum.inr i0))) ^ 2 := by positivity
            rw [abs_of_nonneg hnonneg]
            dsimp [Mq]
            nlinarith [hcoord2]
          have h := m4x_sqrt_scaledNormSq_const_bound_ball (d := d) hr hMq_nonneg hq_mem hqE_point
          simpa [V] using h
        have hfy_abs : |f y| ≤ Mf := by
          have hy0_r0 : y₀ ∈ Metric.ball y₀ r₀ := by simp [Metric.mem_ball, hr₀]
          have hfy0 := hf y hy_r0 y₀ hy0_r0
          have hdist : ‖y - y₀‖ ≤ r := by
            have h : dist y y₀ < r := by simpa [Metric.mem_ball] using hy
            simpa [dist_eq_norm] using h.le
          have hpow_le : ‖y - y₀‖ ^ α ≤ 1 := by
            have hle : ‖y - y₀‖ ≤ 1 := le_trans hdist (by linarith [hr_le_one])
            exact Real.rpow_le_one (norm_nonneg _) hle hα0.le
          have hstep1 : H * ‖y - y₀‖ ^ α ≤ Hnn := by
            have hHle : H * ‖y - y₀‖ ^ α ≤ Hnn * ‖y - y₀‖ ^ α :=
              mul_le_mul_of_nonneg_right (le_max_left H 0) (Real.rpow_nonneg (norm_nonneg _) _)
            have hnn : Hnn * ‖y - y₀‖ ^ α ≤ Hnn * 1 :=
              mul_le_mul_of_nonneg_left hpow_le hHnn_nonneg
            linarith
          have habs : |f y - f y₀| ≤ Hnn := hfy0.trans hstep1
          calc |f y| = |(f y - f y₀) + f y₀| := by ring_nf
            _ ≤ |f y - f y₀| + |f y₀| := abs_add_le _ _
            _ ≤ Hnn + |f y₀| := add_le_add_right habs _
            _ = Mf := by dsimp [Mf]; ring
        calc |f y| * √(scaledNormSq (qPair.fst : 𝔼 → ℝ) (Metric.ball y r) r)
            ≤ Mf * (Mq * V) :=
              mul_le_mul hfy_abs hqpair_norm (Real.sqrt_nonneg _) hMf_nonneg
      calc √(scaledNormSq (fun x => ((L2Pair.restrict hball_y_Ω v).fst : 𝔼 → ℝ) x +
            f y * (qPair.fst : 𝔼 → ℝ) x) (Metric.ball y r) r)
          ≤ √(scaledNormSq ((L2Pair.restrict hball_y_Ω v).fst : 𝔼 → ℝ) (Metric.ball y r) r) +
            √(scaledNormSq (fun x => f y * (qPair.fst : 𝔼 → ℝ) x) (Metric.ball y r) r) := htri
        _ ≤ Kv + Mf * (Mq * V) := add_le_add hN_res hN_smulq
        _ = K := by rfl
    obtain ⟨a_y, l_y, B_y, hBy_sym, hBy_exp⟩ :=
      hCexp y r Hexp rhs_y u_y hr hHexp_nonneg hweak_y hrhs_bound
    have hBy_exp' : ∀ s : ℝ, 0 < s → s ≤ r →
        √(scaledNormSq (fun x : 𝔼 => u_y.fst x -
            (a_y + l_y (x - y) + B_y (x - y) (x - y) / 2))
          (Metric.ball y s) s) ≤ A * s ^ (2 + α) := by
      intro s hs hsR
      have h := hBy_exp s hs hsR
      have hfac_le : Hexp + r ^ (-(2 + α)) *
          √(scaledNormSq (u_y.fst : 𝔼 → ℝ) (Metric.ball y r) r) ≤
          Hexp + r ^ (-(2 + α)) * K := by
        refine add_le_add_left ?_ Hexp
        exact mul_le_mul_of_nonneg_left hu_y_bound (Real.rpow_nonneg hr.le _)
      have hbound := mul_le_mul_of_nonneg_left hfac_le hCexp_nonneg
      calc √(scaledNormSq (fun x : 𝔼 => u_y.fst x -
            (a_y + l_y (x - y) + B_y (x - y) (x - y) / 2))
          (Metric.ball y s) s)
          ≤ Cexp * (Hexp + r ^ (-(2 + α)) *
              √(scaledNormSq (u_y.fst : 𝔼 → ℝ) (Metric.ball y r) r)) * s ^ (2 + α) := h
        _ ≤ Cexp * (Hexp + r ^ (-(2 + α)) * K) * s ^ (2 + α) :=
            mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hs.le _)
        _ = A * s ^ (2 + α) := by dsimp [A]; ring
    have hqE_quad : m5_IsQuadPoly qE := m4x_quadE_isQuadPoly (κ := κ) (ι := ι) (d := d) i0 e
    have hqE_shift_quad : m5_IsQuadPoly (fun z => qE (y + z)) :=
      m4x_quad_comp_add hqE_quad y
    obtain ⟨C0, L0, B0, hB0sym, hB0rep⟩ := m4x_symmQuad_of_quad hqE_shift_quad
    let a_v : ℝ := a_y - f y * C0
    let l_v : 𝔼 →L[ℝ] ℝ := l_y - (f y) • L0
    let B_v : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := B_y - (f y) • B0
    have hBv_sym : ∀ u w : 𝔼, B_v u w = B_v w u := by
      intro u w
      have h1 := hBy_sym u w
      have h2 := hB0sym u w
      simp only [B_v, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [h1, h2]
    have hres_ae_s : ∀ s : ℝ, 0 < s → s ≤ r →
        (fun x : 𝔼 => u_y.fst x - (a_y + l_y (x - y) + B_y (x - y) (x - y) / 2))
        =ᵐ[volume.restrict (Metric.ball y s)]
        (fun x : 𝔼 => v.fst x - (a_v + l_v (x - y) + B_v (x - y) (x - y) / 2)) := by
      intro s hs hsR
      have hu_s := ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hsR) hu_y_ae
      filter_upwards [hu_s] with x hx
      have hq_x : qE x = C0 + L0 (x - y) + (1 / 2 : ℝ) * B0 (x - y) (x - y) := by
        have h := hB0rep (x - y)
        simpa [add_sub_cancel] using h
      dsimp only
      rw [hx, hq_x]
      simp only [a_v, l_v, B_v, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      ring
    refine ⟨(a_v, (l_v, B_v)), hBv_sym, ?_⟩
    intro s hs hsR
    have hae_s := hres_ae_s s hs hsR
    have hcongr := m5_scaledNormSq_congr_ae (ρ := s) hae_s
    rw [← hcongr]
    exact hBy_exp' s hs hsR
  let pChoice : 𝔼 → ℝ × ((𝔼 →L[ℝ] ℝ) × (𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)) :=
    fun y => if hy : y ∈ Metric.ball y₀ r then Classical.choose (hexp_tuple y hy)
      else (0, (0, 0))
  let a : 𝔼 → ℝ := fun y => (pChoice y).1
  let L : 𝔼 → 𝔼 →L[ℝ] ℝ := fun y => (pChoice y).2.1
  let Q : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := fun y => (pChoice y).2.2
  have hchoice_spec : ∀ y ∈ Metric.ball y₀ r,
      (∀ u w : 𝔼, Q y u w = Q y w u) ∧
      ∀ s : ℝ, 0 < s → s ≤ r →
        √(scaledNormSq (fun x : 𝔼 => v.fst x -
          (a y + L y (x - y) + Q y (x - y) (x - y) / 2)) (Metric.ball y s) s) ≤
          A * s ^ (2 + α) := by
    intro y hy
    have hspec := Classical.choose_spec (hexp_tuple y hy)
    simpa [a, L, Q, pChoice, dif_pos hy] using hspec
  have hmem_u : ∀ y ∈ Metric.ball y₀ r,
      MemLp (fun x : 𝔼 => v.fst x) 2 (volume.restrict (Metric.ball y r)) := by
    intro y hy
    have hball_y_Ω : Metric.ball y r ⊆ Ω := (hball_sub2 y hy).trans hball2_Ω
    exact (Lp.memLp v.fst).mono_measure (Measure.restrict_mono hball_y_Ω le_rfl)
  have hsymQ : ∀ y u w : 𝔼, Q y u w = Q y w u := by
    intro y u w
    by_cases hy : y ∈ Metric.ball y₀ r
    · exact (hchoice_spec y hy).1 u w
    · simp [Q, pChoice, hy]
  have hexp_bound : ∀ y ∈ Metric.ball y₀ r, ∀ s : ℝ, 0 < s → s ≤ r →
      √(scaledNormSq (fun x : 𝔼 => (fun x : 𝔼 => v.fst x) x -
        (a y + L y (x - y) + Q y (x - y) (x - y) / 2)) (Metric.ball y s) s) ≤
        A * s ^ (2 + α) := by
    intro y hy s hs hsR
    exact (hchoice_spec y hy).2 s hs hsR
  obtain ⟨Cdiff, hCdiff⟩ := contDiffOn_of_expansion (d := d) (α := α) hα0
  have hmain := hCdiff (Metric.ball y₀ r) (fun x : 𝔼 => v.fst x) a L Q A r
    Metric.isOpen_ball hr hA_nonneg hsymQ hmem_u hexp_bound
  have hae : (fun x : 𝔼 => v.fst x) =ᵐ[volume.restrict (Metric.ball y₀ r)] a := hmain.1
  have hderiv := hmain.2.1
  have hholder := hmain.2.2
  let Bhold : ℝ := max (Cdiff * A) 0
  have hBhold_nonneg : 0 ≤ Bhold := le_max_right _ _
  have hQ_lip : ∀ y ∈ Metric.ball y₀ r, ∀ y' ∈ Metric.ball y₀ r,
      ‖y - y'‖ ≤ r / 2 → ‖Q y - Q y'‖ ≤ Bhold * ‖y - y'‖ ^ α := by
    intro y hy y' hy' hdist
    have h := hholder y hy y' hy' hdist
    have hle : Cdiff * A ≤ Bhold := le_max_left _ _
    exact h.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _))
  have hcontQ : ContinuousOn Q (Metric.ball y₀ r) := by
    intro y hy
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hB1 : 0 < Bhold + 1 := by linarith
    have hη : 0 < ε / (Bhold + 1) := div_pos hε hB1
    let δ : ℝ := min (r / 2) (min 1 ((ε / (Bhold + 1)) ^ (1 / α)))
    have hδpos : 0 < δ := lt_min (by linarith) (lt_min one_pos (Real.rpow_pos_of_pos hη _))
    refine ⟨δ, hδpos, ?_⟩
    intro z hzΩ hzdist
    have hnorm_lt : ‖y - z‖ < δ := by
      have h := hzdist
      rw [dist_eq_norm, norm_sub_rev] at h
      exact h
    have hnorm_le_half : ‖y - z‖ ≤ r / 2 := by
      have h : dist z y < r / 2 := lt_of_lt_of_le hzdist (min_le_left _ _)
      simpa [dist_eq_norm, norm_sub_rev] using h.le
    have hhold := hQ_lip y hy z hzΩ hnorm_le_half
    have hpow_le : ‖y - z‖ ^ α ≤ ε / (Bhold + 1) := by
      have hδ_le : δ ≤ (ε / (Bhold + 1)) ^ (1 / α) := by
        exact le_trans (min_le_right _ _) (min_le_right _ _)
      have h1 : ‖y - z‖ ^ α ≤ δ ^ α :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm_lt.le hα0.le
      have h2 : δ ^ α ≤ ((ε / (Bhold + 1)) ^ (1 / α)) ^ α :=
        Real.rpow_le_rpow hδpos.le hδ_le hα0.le
      have h3 : ((ε / (Bhold + 1)) ^ (1 / α)) ^ α = ε / (Bhold + 1) := by
        rw [← Real.rpow_mul hη.le (1 / α) α]
        have hmul : (1 / α) * α = 1 := by field_simp [hα0.ne']
        rw [hmul, Real.rpow_one]
      exact h1.trans (h2.trans_eq h3)
    have hprod_lt : Bhold * ‖y - z‖ ^ α < ε := by
      have hle := mul_le_mul_of_nonneg_left hpow_le hBhold_nonneg
      have hlt : Bhold * (ε / (Bhold + 1)) < ε := by
        calc Bhold * (ε / (Bhold + 1)) < (Bhold + 1) * (ε / (Bhold + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) hη
          _ = ε := by field_simp [show Bhold + 1 ≠ 0 by linarith]
      exact lt_of_le_of_lt hle hlt
    have hdist_eq : dist (Q z) (Q y) = ‖Q y - Q z‖ := by
      rw [dist_eq_norm, norm_sub_rev]
    rw [hdist_eq]
    exact lt_of_le_of_lt hhold hprod_lt
  have hdiffa : DifferentiableOn ℝ a (Metric.ball y₀ r) := by
    intro y hy
    exact (hderiv y hy).1.differentiableAt
  have hfd_a : EqOn (fderiv ℝ a) L (Metric.ball y₀ r) := by
    intro y hy
    exact (hderiv y hy).1.fderiv
  have hdiffL : DifferentiableOn ℝ L (Metric.ball y₀ r) := by
    intro y hy
    exact (hderiv y hy).2.differentiableAt
  have hfd_L : EqOn (fderiv ℝ L) Q (Metric.ball y₀ r) := by
    intro y hy
    exact (hderiv y hy).2.fderiv
  have hcont_fdL : ContinuousOn (fderiv ℝ L) (Metric.ball y₀ r) := hcontQ.congr hfd_L
  have hcomp_fdL : ContDiffOn ℝ 0 (fderiv ℝ L) (Metric.ball y₀ r) := by
    simpa using hcont_fdL
  have hL_contDiff1 : ContDiffOn ℝ 1 L (Metric.ball y₀ r) := by
    have hiff := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := (0 : ℕ∞ω))
      (f := L) (s := Metric.ball y₀ r) Metric.isOpen_ball)
    have hres : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) L (Metric.ball y₀ r) :=
      hiff.2 ⟨hdiffL, by simp, hcomp_fdL⟩
    simpa using hres
  have hfd_a_contDiff1 : ContDiffOn ℝ 1 (fderiv ℝ a) (Metric.ball y₀ r) :=
    hL_contDiff1.congr hfd_a
  have ha_contDiff2 : ContDiffOn ℝ 2 a (Metric.ball y₀ r) := by
    have hiff := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := (1 : ℕ∞ω))
      (f := a) (s := Metric.ball y₀ r) Metric.isOpen_ball)
    have hres : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) a (Metric.ball y₀ r) :=
      hiff.2 ⟨hdiffa, by simp, hfd_a_contDiff1⟩
    simpa using hres
  exact ⟨r, hr, hr_Ω, a, ha_contDiff2, by simpa using hae.symm⟩

