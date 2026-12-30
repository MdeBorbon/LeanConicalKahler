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

/-! ### Basic scaled-norm helpers -/

lemma m3_scaledNormSq_eq_mul_norm_sq [NeZero d] {f : 𝔼 → ℝ} {B : Set 𝔼} {ρ : ℝ}
    (hf : MemLp f 2 (volume.restrict B)) :
    scaledNormSq f B ρ = (ρ ^ d)⁻¹ * ‖hf.toLp f‖ ^ 2 := by
  rw [scaledNormSq, norm_toLp_sq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs, sq_abs]

lemma m3_sqrt_scaledNormSq_add_le [NeZero d] {f g : 𝔼 → ℝ} {B : Set 𝔼} {ρ : ℝ}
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
    rw [m3_scaledNormSq_eq_mul_norm_sq hu, Real.sqrt_mul (inv_nonneg.mpr (pow_pos hρ d).le),
      Real.sqrt_sq (norm_nonneg _)]
  calc √(scaledNormSq (fun x => f x + g x) B ρ)
      = √((ρ ^ d)⁻¹) * ‖hfg.toLp (fun x => f x + g x)‖ := hsqrt _ hfg
    _ ≤ √((ρ ^ d)⁻¹) * (‖hf.toLp f‖ + ‖hg.toLp g‖) :=
        mul_le_mul_of_nonneg_left hnv hfac_nonneg
    _ = √((ρ ^ d)⁻¹) * ‖hf.toLp f‖ + √((ρ ^ d)⁻¹) * ‖hg.toLp g‖ := by ring
    _ = √(scaledNormSq f B ρ) + √(scaledNormSq g B ρ) := by
        rw [hsqrt f hf, hsqrt g hg]

lemma m3_sqrt_scaledNormSq_sub_le [NeZero d] {f g : 𝔼 → ℝ} {B : Set 𝔼} {ρ : ℝ}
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
    rw [m3_scaledNormSq_eq_mul_norm_sq hu, Real.sqrt_mul (inv_nonneg.mpr (pow_pos hρ d).le),
      Real.sqrt_sq (norm_nonneg _)]
  calc √(scaledNormSq (fun x => f x - g x) B ρ)
      = √((ρ ^ d)⁻¹) * ‖hfg.toLp (fun x => f x - g x)‖ := hsqrt _ hfg
    _ ≤ √((ρ ^ d)⁻¹) * (‖hf.toLp f‖ + ‖hg.toLp g‖) :=
        mul_le_mul_of_nonneg_left hnv hfac_nonneg
    _ = √((ρ ^ d)⁻¹) * ‖hf.toLp f‖ + √((ρ ^ d)⁻¹) * ‖hg.toLp g‖ := by ring
    _ = √(scaledNormSq f B ρ) + √(scaledNormSq g B ρ) := by
        rw [hsqrt f hf, hsqrt g hg]

lemma m3_scaledNormSq_const_ball [NeZero d] {y : 𝔼} {r c : ℝ} (hr : 0 < r) :
    scaledNormSq (fun _ : 𝔼 => c) (Metric.ball y r) r =
      c ^ 2 * (volume (Metric.ball (0 : 𝔼) 1)).toReal := by
  unfold scaledNormSq
  have hvol := m5_volume_ball_real (d := d) y hr
  rw [setIntegral_const, smul_eq_mul]
  change (r ^ d)⁻¹ * ((volume (Metric.ball y r)).toReal * c ^ 2) =
    c ^ 2 * (volume (Metric.ball (0 : 𝔼) 1)).toReal
  rw [hvol]
  have hrd_ne : r ^ d ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp [hrd_ne]

lemma m3_sqrt_scaledNormSq_const_ball [NeZero d] {y : 𝔼} {r c : ℝ} (hr : 0 < r) :
    √(scaledNormSq (fun _ : 𝔼 => c) (Metric.ball y r) r) =
      |c| * Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) := by
  rw [m3_scaledNormSq_const_ball hr]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma m3_scaledNormSq_le_of_ae_bound [NeZero d] {f : 𝔼 → ℝ} {B : Set 𝔼} {ρ c : ℝ}
    [IsFiniteMeasure (volume.restrict B)]
    (hρ : 0 < ρ) (hc : 0 ≤ c) (hf : MemLp f 2 (volume.restrict B))
    (hbound : ∀ᵐ x ∂volume.restrict B, |f x| ≤ c) :
    √(scaledNormSq f B ρ) ≤ c * Real.sqrt ((volume B).toReal) * √((ρ ^ d)⁻¹) := by
  have hint : IntegrableOn (fun x => f x ^ 2) B volume := hf.integrable_sq
  have hconst_int : IntegrableOn (fun _ : 𝔼 => c ^ 2) B volume :=
    integrable_const (μ := volume.restrict B) (c ^ 2)
  have hle : ∫ x in B, f x ^ 2 ≤ ∫ x in B, c ^ 2 := by
    refine integral_mono_ae hint hconst_int ?_
    filter_upwards [hbound] with x hx
    have h := pow_le_pow_left₀ (abs_nonneg (f x)) hx 2
    simpa [sq_abs] using h
  have hconst_val : ∫ x in B, c ^ 2 = (volume B).toReal * c ^ 2 := by
    rw [setIntegral_const, smul_eq_mul]
    rfl
  have hscaled : scaledNormSq f B ρ ≤ (ρ ^ d)⁻¹ * ((volume B).toReal * c ^ 2) := by
    unfold scaledNormSq
    rw [hconst_val] at hle
    exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (pow_pos hρ d).le)
  calc √(scaledNormSq f B ρ)
      ≤ √((ρ ^ d)⁻¹ * ((volume B).toReal * c ^ 2)) := Real.sqrt_le_sqrt hscaled
    _ = c * Real.sqrt ((volume B).toReal) * √((ρ ^ d)⁻¹) := by
        have h1 : ((ρ ^ d)⁻¹ * ((volume B).toReal * c ^ 2)) =
            (c ^ 2 * (volume B).toReal) * (ρ ^ d)⁻¹ := by ring
        rw [h1, Real.sqrt_mul (by positivity)]
        have h2 : √(c ^ 2 * (volume B).toReal) =
            c * Real.sqrt ((volume B).toReal) := by
          rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
        rw [h2]

lemma m3_sqrt_scaledNormSq_const_bound_ball [NeZero d] {y : 𝔼} {r c : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) {f : 𝔼 → ℝ} (hf : MemLp f 2 (volume.restrict (Metric.ball y r)))
    (hbound : ∀ᵐ x ∂volume.restrict (Metric.ball y r), |f x| ≤ c) :
    √(scaledNormSq f (Metric.ball y r) r) ≤
      c * Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball y r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h := m3_scaledNormSq_le_of_ae_bound (B := Metric.ball y r) hr hc hf hbound
  have hvol := m5_volume_ball_real (d := d) y hr
  have hcancel : Real.sqrt (r ^ d * (volume (Metric.ball (0 : 𝔼) 1)).toReal) *
      √((r ^ d)⁻¹) = Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) := by
    rw [Real.sqrt_mul (pow_nonneg hr.le d), Real.sqrt_inv]
    have hp : √(r ^ d) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hr d)).ne'
    field_simp [hp]
  calc √(scaledNormSq f (Metric.ball y r) r)
      ≤ c * Real.sqrt ((volume (Metric.ball y r)).toReal) * √((r ^ d)⁻¹) := h
    _ = c * (Real.sqrt ((volume (Metric.ball y r)).toReal) * √((r ^ d)⁻¹)) := by ring
    _ = c * Real.sqrt (r ^ d * (volume (Metric.ball (0 : 𝔼) 1)).toReal) *
          √((r ^ d)⁻¹) := by
        rw [show (volume (Metric.ball y r)).toReal =
          r ^ d * (volume (Metric.ball (0 : 𝔼) 1)).toReal from hvol]; ring
    _ = c * (Real.sqrt (r ^ d * (volume (Metric.ball (0 : 𝔼) 1)).toReal) *
          √((r ^ d)⁻¹)) := by ring
    _ = c * Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) := by rw [hcancel]

/-! ### Quadratic polynomial basics -/

lemma m5_IsQuadPoly_smul {f : 𝔼 → ℝ} (a : ℝ) (hf : m5_IsQuadPoly f) :
    m5_IsQuadPoly (fun x => a * f x) := by
  rcases hf with ⟨c, l, B, hf⟩
  refine ⟨a * c, a • l, a • B, fun x => ?_⟩
  change a * f x = a * c + (a • l) x + (1 / 2 : ℝ) * ((a • B) x) x
  rw [hf x]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma m5_IsQuadPoly_neg {f : 𝔼 → ℝ} (hf : m5_IsQuadPoly f) :
    m5_IsQuadPoly (fun x => - f x) := by
  have := m5_IsQuadPoly_smul (-1 : ℝ) hf
  convert this using 1
  ext x
  ring

lemma m5_IsQuadPoly_add {f g : 𝔼 → ℝ} (hf : m5_IsQuadPoly f) (hg : m5_IsQuadPoly g) :
    m5_IsQuadPoly (fun x => f x + g x) := by
  rcases hf with ⟨cf, lf, Bf, hf⟩
  rcases hg with ⟨cg, lg, Bg, hg⟩
  refine ⟨cf + cg, lf + lg, Bf + Bg, fun x => ?_⟩
  change f x + g x = cf + cg + (lf + lg) x + (1 / 2 : ℝ) * ((Bf + Bg) x) x
  rw [hf x, hg x]
  simp only [ContinuousLinearMap.add_apply]
  ring

lemma m5_IsQuadPoly_sub {f g : 𝔼 → ℝ} (hf : m5_IsQuadPoly f) (hg : m5_IsQuadPoly g) :
    m5_IsQuadPoly (fun x => f x - g x) := by
  have h := m5_IsQuadPoly_add hf (m5_IsQuadPoly_neg hg)
  convert h using 1

lemma m3_quad_fderiv_at {f : 𝔼 → ℝ} {c : ℝ} {l : 𝔼 →L[ℝ] ℝ}
    {B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} (hf : ∀ x, f x = c + l x + (1 / 2 : ℝ) * B x x) (z : 𝔼) :
    fderiv ℝ f z = l + (1 / 2 : ℝ) • ((B z) + B.flip z) :=
  m5_fderiv_of_quad hf z

lemma m3_quad_second_fderiv_at {f : 𝔼 → ℝ} {c : ℝ} {l : 𝔼 →L[ℝ] ℝ}
    {B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} (hf : ∀ x, f x = c + l x + (1 / 2 : ℝ) * B x x) (z : 𝔼) :
    fderiv ℝ (fderiv ℝ f) z = (1 / 2 : ℝ) • (B + (B.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)) := by
  have hform : fderiv ℝ f = fun x => l + (1 / 2 : ℝ) • ((B x) + B.flip x) := by
    funext x; exact m5_fderiv_of_quad hf x
  rw [hform]
  let Bf : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := B.flip
  have hform2 : (fun x : 𝔼 => l + (1 / 2 : ℝ) • ((B x) + B.flip x)) =
      fun x : 𝔼 => l + (1 / 2 : ℝ) • (B x + Bf x) := rfl
  rw [hform2]
  have hB : HasFDerivAt (fun x : 𝔼 => B x) B z := B.hasFDerivAt
  have hBf : HasFDerivAt (fun x : 𝔼 => Bf x) Bf z := Bf.hasFDerivAt
  have hsum : HasFDerivAt (fun x : 𝔼 => B x + Bf x) (B + Bf) z := hB.add hBf
  have hsm : HasFDerivAt (fun x : 𝔼 => (1 / 2 : ℝ) • (B x + Bf x))
      ((1 / 2 : ℝ) • (B + Bf)) z := hsum.const_smul (1 / 2 : ℝ)
  exact (hsm.const_add l).fderiv

lemma m3_quad_taylor_at {f : 𝔼 → ℝ} (hf : m5_IsQuadPoly f) (z x : 𝔼) :
    f x = f z + fderiv ℝ f z (x - z) +
      (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ f) z) (x - z) (x - z) := by
  rcases hf with ⟨c, l, B, hrep⟩
  let g : 𝔼 → ℝ := fun t => f (z + t)
  have hg : ∀ t : 𝔼, g t =
      f z + (l + (1 / 2 : ℝ) • ((B z) + B.flip z)) t + (1 / 2 : ℝ) * B t t := by
    intro t
    change f (z + t) = f z + (l + (1 / 2 : ℝ) • ((B z) + B.flip z)) t +
      (1 / 2 : ℝ) * B t t
    rw [hrep (z + t), hrep z]
    simp only [map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, ContinuousLinearMap.flip_apply]
    ring
  have hg0 : fderiv ℝ g 0 = fderiv ℝ f z := by
    rw [m5_fderiv_of_quad hg 0, m3_quad_fderiv_at hrep z]
    simp [B.map_zero, B.flip.map_zero]
  have hg2 : fderiv ℝ (fderiv ℝ g) 0 = fderiv ℝ (fderiv ℝ f) z := by
    rw [m5_second_fderiv_of_quad hg, m3_quad_second_fderiv_at hrep z]
  have hgzero : g 0 = f z := by simp [g]
  have h := m5_taylor_of_quad hg (x - z)
  have hgx : g (x - z) = f x := by
    simp [g, add_sub_cancel]
  rw [hgx, hg0, hg2, hgzero] at h
  exact h

lemma m3_quad_second_fderiv_symm {f : 𝔼 → ℝ} (hf : m5_IsQuadPoly f) (z v w : 𝔼) :
    fderiv ℝ (fderiv ℝ f) z v w = fderiv ℝ (fderiv ℝ f) z w v := by
  rcases hf with ⟨c, l, B, hrep⟩
  rw [m3_quad_second_fderiv_at hrep z]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

lemma m3_isQuadPoly_quadE [IsEmpty κ] (i0 : ι) (e : RealConeIndex κ ι ≃ Fin d) :
    m5_IsQuadPoly (m5_quadE (κ := κ) (ι := ι) i0 e) := by
  let proj : 𝔼 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (e (Sum.inr i0))
  refine ⟨0, 0, proj.smulRight proj, fun x => ?_⟩
  simp only [m5_quadE, m5_quad, m5_eucl_coordIso_symm]
  simp [proj, ContinuousLinearMap.smulRight_apply]
  ring

end ConicalKahler.Sobolev

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma m3_explicitH2_pointwise_bound [IsEmpty κ] [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {Cpoly : ℝ} (hCpoly : 0 ≤ Cpoly)
    (hbound : ∀ P ∈ explicitH2 (ι := ι) β, ∀ R : ℝ, 0 < R →
      |P 0| ≤ Cpoly * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R) ∧
      ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖ ≤
        Cpoly * R⁻¹ * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R) ∧
      ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ ≤
        Cpoly * R⁻¹ ^ 2 * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R))
    {P : RealConeModel κ ι → ℝ} (hP : P ∈ explicitH2 (ι := ι) β)
    {R0 R1 : ℝ} (hR0 : 0 < R0) {x : 𝔼} (hx : ‖x‖ ≤ R1) :
    |P ((coordIso e).symm x)| ≤
      Cpoly * √(scaledNormSq (fun y : 𝔼 => P ((coordIso e).symm y))
        (Metric.ball (0 : 𝔼) R0) R0) * (1 + R1 / R0 + (R1 / R0) ^ 2) := by
  set fP : 𝔼 → ℝ := fun y => P ((coordIso e).symm y) with hfP
  set N : ℝ := √(scaledNormSq fP (Metric.ball (0 : 𝔼) R0) R0) with hN
  have hNnonneg : 0 ≤ N := Real.sqrt_nonneg _
  obtain ⟨hb0, hb1, hb2⟩ := hbound P hP R0 hR0
  have hquad := m5_isQuadPoly_of_mem_explicitH2 (κ := κ) (ι := ι) β e hP
  rcases hquad with ⟨c, l, B, hrep⟩
  have hfd : fderiv ℝ fP = fun y => l + (1 / 2 : ℝ) • ((B y) + B.flip y) := by
    funext y; exact m5_fderiv_of_quad hrep y
  have hsec : ∀ y, fderiv ℝ (fderiv ℝ fP) y =
      (1 / 2 : ℝ) • (B + (B.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)) := fun y =>
    m3_quad_second_fderiv_at hrep y
  have hder0 : fderiv ℝ fP 0 = l := by
    have h0 := congrFun hfd 0
    rw [h0]
    simp [B.map_zero, B.flip.map_zero]
  have hsec0 : fderiv ℝ (fderiv ℝ fP) 0 =
      (1 / 2 : ℝ) • (B + (B.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)) := hsec 0
  have htaylor : fP x = fP 0 + fderiv ℝ fP 0 x +
      (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ fP) 0) x x :=
    m5_taylor_of_quad hrep x
  have hxnonneg : 0 ≤ ‖x‖ := norm_nonneg _
  have hR1nonneg : 0 ≤ R1 := le_trans hxnonneg hx
  have hL : ‖fderiv ℝ fP 0‖ ≤ Cpoly * R0⁻¹ * N := by simpa [hfP, hN] using hb1
  have hS : ‖fderiv ℝ (fderiv ℝ fP) 0‖ ≤ Cpoly * R0⁻¹ ^ 2 * N := by
    simpa [hfP, hN] using hb2
  have h0 : |fP 0| ≤ Cpoly * N := by simpa [hfP, hN] using hb0
  have hnormx : ‖fderiv ℝ fP 0 x‖ ≤ (Cpoly * R0⁻¹ * N) * ‖x‖ :=
    le_trans ((fderiv ℝ fP 0).le_opNorm x) (mul_le_mul_of_nonneg_right hL hxnonneg)
  have hnormx2 : ‖(fderiv ℝ (fderiv ℝ fP) 0) x x‖ ≤
      (Cpoly * R0⁻¹ ^ 2 * N) * ‖x‖ ^ 2 := by
    have h1 := ((fderiv ℝ (fderiv ℝ fP) 0) x).le_opNorm x
    have h2 := (fderiv ℝ (fderiv ℝ fP) 0).le_opNorm x
    calc ‖(fderiv ℝ (fderiv ℝ fP) 0) x x‖
        ≤ ‖(fderiv ℝ (fderiv ℝ fP) 0) x‖ * ‖x‖ := h1
      _ ≤ (‖fderiv ℝ (fderiv ℝ fP) 0‖ * ‖x‖) * ‖x‖ := by
          gcongr
      _ = ‖fderiv ℝ (fderiv ℝ fP) 0‖ * ‖x‖ ^ 2 := by ring
      _ ≤ (Cpoly * R0⁻¹ ^ 2 * N) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hS (sq_nonneg _)
  have hfpx : |fP x| ≤ |fP 0| + ‖fderiv ℝ fP 0 x‖ +
      (1 / 2 : ℝ) * ‖(fderiv ℝ (fderiv ℝ fP) 0) x x‖ := by
    have h3 : |(1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ fP) 0) x x| =
        (1 / 2 : ℝ) * ‖(fderiv ℝ (fderiv ℝ fP) 0) x x‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.norm_eq_abs]
    calc |fP x|
        = |fP 0 + fderiv ℝ fP 0 x +
            (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ fP) 0) x x| := by rw [htaylor]
      _ ≤ |fP 0 + fderiv ℝ fP 0 x| +
            |(1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ fP) 0) x x| := abs_add_le _ _
      _ ≤ (|fP 0| + |fderiv ℝ fP 0 x|) +
            |(1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ fP) 0) x x| := by
          gcongr
          exact abs_add_le _ _
      _ = |fP 0| + ‖fderiv ℝ fP 0 x‖ +
            (1 / 2 : ℝ) * ‖(fderiv ℝ (fderiv ℝ fP) 0) x x‖ := by
          rw [h3]
          simp only [Real.norm_eq_abs]
  have hmain : |fP x| ≤ Cpoly * N * (1 + R1 / R0 + (R1 / R0) ^ 2) := by
    have hterm1 : |fP 0| ≤ Cpoly * N * 1 := by simpa using h0
    have hterm2 : ‖fderiv ℝ fP 0 x‖ ≤ Cpoly * N * (R1 / R0) := by
      calc ‖fderiv ℝ fP 0 x‖ ≤ (Cpoly * R0⁻¹ * N) * ‖x‖ := hnormx
        _ ≤ (Cpoly * R0⁻¹ * N) * R1 := by
            exact mul_le_mul_of_nonneg_left hx (by positivity)
        _ = Cpoly * N * (R1 / R0) := by field_simp [hR0.ne']
    have hterm3 : (1 / 2 : ℝ) * ‖(fderiv ℝ (fderiv ℝ fP) 0) x x‖ ≤
        Cpoly * N * (R1 / R0) ^ 2 := by
      have hx2 : ‖x‖ ^ 2 ≤ R1 ^ 2 := by
        exact pow_le_pow_left₀ hxnonneg hx 2
      calc (1 / 2 : ℝ) * ‖(fderiv ℝ (fderiv ℝ fP) 0) x x‖
          ≤ (1 / 2 : ℝ) * ((Cpoly * R0⁻¹ ^ 2 * N) * ‖x‖ ^ 2) := by
            gcongr
        _ ≤ (1 / 2 : ℝ) * ((Cpoly * R0⁻¹ ^ 2 * N) * R1 ^ 2) := by
            have hfac : 0 ≤ Cpoly * R0⁻¹ ^ 2 * N := by positivity
            have := mul_le_mul_of_nonneg_left hx2 hfac
            nlinarith [this]
        _ ≤ Cpoly * N * (R1 / R0) ^ 2 := by
            have hCN : 0 ≤ Cpoly * N := mul_nonneg hCpoly hNnonneg
            have hr : R0⁻¹ ^ 2 * R1 ^ 2 = (R1 / R0) ^ 2 := by
              field_simp [hR0.ne']
            have hhalf : (1 / 2 : ℝ) * (Cpoly * R0⁻¹ ^ 2 * N * R1 ^ 2) ≤
                Cpoly * N * (R0⁻¹ ^ 2 * R1 ^ 2) := by
              have : (1 / 2 : ℝ) * (Cpoly * R0⁻¹ ^ 2 * N * R1 ^ 2) =
                  (1 / 2 : ℝ) * (Cpoly * N * (R0⁻¹ ^ 2 * R1 ^ 2)) := by ring
              rw [this]
              nlinarith [hCN, sq_nonneg (R0⁻¹ * R1)]
            calc (1 / 2 : ℝ) * ((Cpoly * R0⁻¹ ^ 2 * N) * R1 ^ 2)
                = (1 / 2 : ℝ) * (Cpoly * R0⁻¹ ^ 2 * N * R1 ^ 2) := by ring
              _ ≤ Cpoly * N * (R0⁻¹ ^ 2 * R1 ^ 2) := hhalf
              _ = Cpoly * N * (R1 / R0) ^ 2 := by rw [hr]
    calc |fP x| ≤ |fP 0| + ‖fderiv ℝ fP 0 x‖ +
          (1 / 2 : ℝ) * ‖(fderiv ℝ (fderiv ℝ fP) 0) x x‖ := hfpx
      _ ≤ Cpoly * N * 1 + Cpoly * N * (R1 / R0) +
          Cpoly * N * (R1 / R0) ^ 2 := add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = Cpoly * N * (1 + R1 / R0 + (R1 / R0) ^ 2) := by ring
  simpa [hfP, hN] using hmain

lemma m3_explicitH2_norm_larger_ball [IsEmpty κ] [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {Cpoly : ℝ} (hCpoly : 0 ≤ Cpoly)
    (hbound : ∀ P ∈ explicitH2 (ι := ι) β, ∀ R : ℝ, 0 < R →
      |P 0| ≤ Cpoly * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R) ∧
      ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖ ≤
        Cpoly * R⁻¹ * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R) ∧
      ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ ≤
        Cpoly * R⁻¹ ^ 2 * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R))
    {P : RealConeModel κ ι → ℝ} (hP : P ∈ explicitH2 (ι := ι) β)
    {R t : ℝ} (hR : 0 < R) (ht : 1 ≤ t) :
    √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) (t * R)) (t * R)) ≤
      3 * Cpoly * Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) * t ^ 2 *
        √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R) := by
  set fP : 𝔼 → ℝ := fun x => P ((coordIso e).symm x) with hfP
  set N : ℝ := √(scaledNormSq fP (Metric.ball (0 : 𝔼) R) R) with hN
  have hNnonneg : 0 ≤ N := Real.sqrt_nonneg _
  have htR : 0 < t * R := mul_pos (by linarith) hR
  have hβ : ∀ a : κ, (β a).beta ≤ 1 := fun a => le_of_lt (isEmptyElim a)
  have hmem : MemLp fP 2 (volume.restrict (Metric.ball (0 : 𝔼) (t * R))) := by
    have hcl := explicitH2_le_classicalHarmonic (κ := κ) (ι := ι) (β := β) hβ hP
    exact hcl.memLp e Metric.isOpen_ball Metric.isBounded_ball
  have hbound_ae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : 𝔼) (t * R)),
      |fP x| ≤ 3 * Cpoly * N * t ^ 2 := by
    have hconst : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : 𝔼) (t * R)),
        x ∈ Metric.ball (0 : 𝔼) (t * R) :=
      ae_restrict_mem Metric.isOpen_ball.measurableSet
    filter_upwards [hconst] with x hxball
    have hxnorm : ‖x‖ ≤ t * R := by
      simpa [dist_eq_norm] using le_of_lt (Metric.mem_ball.mp hxball)
    have hpw := m3_explicitH2_pointwise_bound (κ := κ) (ι := ι) (d := d) (β := β)
      (e := e) hCpoly hbound hP hR hxnorm
    have hratio : (t * R) / R = t := by field_simp [hR.ne']
    have hpw' : |fP x| ≤ Cpoly * N * (1 + t + t ^ 2) := by
      simpa [hfP, hN, hratio] using hpw
    have hquad_le : (1 : ℝ) + t + t ^ 2 ≤ 3 * t ^ 2 := by nlinarith [sq_nonneg (t - 1), ht]
    have hCN : 0 ≤ Cpoly * N := mul_nonneg hCpoly hNnonneg
    calc |fP x| ≤ Cpoly * N * (1 + t + t ^ 2) := hpw'
      _ ≤ Cpoly * N * (3 * t ^ 2) := mul_le_mul_of_nonneg_left hquad_le hCN
      _ = 3 * Cpoly * N * t ^ 2 := by ring
  have hres := m3_sqrt_scaledNormSq_const_bound_ball (d := d) (y := (0 : 𝔼))
    (r := t * R) (c := 3 * Cpoly * N * t ^ 2) htR (by positivity) hmem hbound_ae
  have hresult : √(scaledNormSq fP (Metric.ball (0 : 𝔼) (t * R)) (t * R)) ≤
      (3 * Cpoly * N * t ^ 2) *
        Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) := hres
  calc √(scaledNormSq fP (Metric.ball (0 : 𝔼) (t * R)) (t * R))
      ≤ (3 * Cpoly * N * t ^ 2) *
          Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) := hresult
    _ = 3 * Cpoly * Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) * t ^ 2 * N := by
        ring

lemma m3_explicitH2_norm_smaller_ball [IsEmpty κ] [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {Cpoly : ℝ} (hCpoly : 0 ≤ Cpoly)
    (hbound : ∀ P ∈ explicitH2 (ι := ι) β, ∀ R : ℝ, 0 < R →
      |P 0| ≤ Cpoly * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R) ∧
      ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖ ≤
        Cpoly * R⁻¹ * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R) ∧
      ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ ≤
        Cpoly * R⁻¹ ^ 2 * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R))
    {P : RealConeModel κ ι → ℝ} (hP : P ∈ explicitH2 (ι := ι) β)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R) :
    √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) r) r) ≤
      3 * Cpoly * Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) *
        √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R) := by
  set fP : 𝔼 → ℝ := fun x => P ((coordIso e).symm x) with hfP
  set N : ℝ := √(scaledNormSq fP (Metric.ball (0 : 𝔼) R) R) with hN
  have hNnonneg : 0 ≤ N := Real.sqrt_nonneg _
  have hβ : ∀ a : κ, (β a).beta ≤ 1 := fun a => le_of_lt (isEmptyElim a)
  have hmem : MemLp fP 2 (volume.restrict (Metric.ball (0 : 𝔼) r)) := by
    have hcl := explicitH2_le_classicalHarmonic (κ := κ) (ι := ι) (β := β) hβ hP
    exact hcl.memLp e Metric.isOpen_ball Metric.isBounded_ball
  have hbound_ae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : 𝔼) r),
      |fP x| ≤ 3 * Cpoly * N := by
    have hconst : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : 𝔼) r),
        x ∈ Metric.ball (0 : 𝔼) r := ae_restrict_mem Metric.isOpen_ball.measurableSet
    filter_upwards [hconst] with x hxball
    have hxnorm : ‖x‖ ≤ R := by
      have hxr : ‖x‖ ≤ r := by simpa [dist_eq_norm] using le_of_lt (Metric.mem_ball.mp hxball)
      exact le_trans hxr hrR
    have hpw := m3_explicitH2_pointwise_bound (κ := κ) (ι := ι) (d := d) (β := β)
      (e := e) hCpoly hbound hP hR hxnorm
    have hratio : R / R = 1 := div_self hR.ne'
    have hpw' : |fP x| ≤ Cpoly * N * (1 + 1 + 1 ^ 2) := by
      simpa [hfP, hN, hratio] using hpw
    have hCN : 0 ≤ Cpoly * N := mul_nonneg hCpoly hNnonneg
    calc |fP x| ≤ Cpoly * N * (1 + 1 + 1 ^ 2) := hpw'
      _ ≤ 3 * Cpoly * N := by
          have : Cpoly * N * (1 + 1 + 1 ^ 2) = 3 * (Cpoly * N) := by ring
          rw [this]
          exact le_of_eq (by ring)
  have hres := m3_sqrt_scaledNormSq_const_bound_ball (d := d) (y := (0 : 𝔼))
    (r := r) (c := 3 * Cpoly * N) hr (by positivity) hmem hbound_ae
  calc √(scaledNormSq fP (Metric.ball (0 : 𝔼) r) r)
      ≤ (3 * Cpoly * N) *
          Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) := hres
    _ = 3 * Cpoly * Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) * N := by
        ring

end ConicalKahler.Sobolev

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

def m3_H2Bound (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (Cpoly : ℝ) : Prop :=
  ∀ P ∈ explicitH2 (ι := ι) β, ∀ R : ℝ, 0 < R →
    |P 0| ≤ Cpoly * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
      (Metric.ball (0 : 𝔼) R) R) ∧
    ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖ ≤
      Cpoly * R⁻¹ * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R) ∧
    ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ ≤
      Cpoly * R⁻¹ ^ 2 * √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R)

lemma m3_dyadic_pow_eq {a : ℝ} (ha : 0 < a) (p : ℝ) (n : ℕ) :
    (a ^ (n + 1) : ℝ) ^ p = (a ^ p) ^ (n + 1) := by
  rw [← Real.rpow_natCast a (n + 1), ← Real.rpow_mul ha.le,
    ← Real.rpow_natCast (a ^ p) (n + 1), ← Real.rpow_mul ha.le]
  congr 1
  push_cast
  ring

lemma m3_dyadic_rpow_le {σ p α : ℝ} (hσ : 0 < σ) (hp : α ≤ p) (k : ℕ) :
    (σ / (2 : ℝ) ^ (k + 1)) ^ p ≤ σ ^ p * (((1 / 2 : ℝ) ^ α) ^ (k + 1)) := by
  have hsplit : σ / (2 : ℝ) ^ (k + 1) = σ * (1 / 2 : ℝ) ^ (k + 1) := by
    rw [one_div, inv_pow]; ring
  rw [hsplit, Real.mul_rpow hσ.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
  have hmain : ((1 / 2 : ℝ) ^ (k + 1) : ℝ) ^ p ≤ ((1 / 2 : ℝ) ^ α) ^ (k + 1) := by
    rw [m3_dyadic_pow_eq (by norm_num : (0 : ℝ) < 1 / 2) p (k)]
    apply pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) p)
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp
  exact mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg hσ.le p)

lemma m3_rpow_inv_mul_pow {R a : ℝ} (hR : 0 < R) :
    R⁻¹ * R ^ (a + 1) = R ^ a := by
  have h : R ^ (a + 1) = R ^ a * R := by
    rw [Real.rpow_add hR a 1, Real.rpow_one]
  rw [h]
  field_simp [hR.ne']

lemma m3_rpow_inv_sq_mul_pow {R a : ℝ} (hR : 0 < R) :
    R⁻¹ ^ 2 * R ^ (a + 2) = R ^ a := by
  have h2 : (2 : ℝ) = 1 + 1 := by norm_num
  have h : R ^ (a + 2) = R ^ a * R ^ (2 : ℝ) := by
    rw [show a + 2 = a + (2 : ℝ) by ring, Real.rpow_add hR]
  have hR2 : R ^ (2 : ℝ) = R ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h, hR2]
  field_simp [hR.ne']

set_option maxHeartbeats 8000000 in
lemma m3_series_explicitH2 [IsEmpty κ] [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {Cpoly : ℝ} (hCpoly : 0 ≤ Cpoly)
    (hbound : m3_H2Bound (ι := ι) β e Cpoly) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (σ B : ℝ), 0 < σ → 0 ≤ B →
      ∀ (P : ℕ → RealConeModel κ ι → ℝ), (∀ k, P k ∈ explicitH2 (ι := ι) β) →
      (∀ k, √(scaledNormSq (fun x : 𝔼 => P k ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) (σ / (2 : ℝ) ^ (k + 1))) (σ / (2 : ℝ) ^ (k + 1))) ≤
          B * (σ / (2 : ℝ) ^ (k + 1)) ^ (2 + α)) →
      ∃ q : 𝔼 → ℝ, m5_IsQuadPoly q ∧
        (∀ x, q x = ∑' k, P k ((coordIso e).symm x)) ∧
        (∀ x, Summable fun k => P k ((coordIso e).symm x)) ∧
        (∀ r : ℝ, 0 < r → σ ≤ 2 * r → ∀ x : 𝔼, ‖x‖ ≤ r →
          |q x| ≤ Cs * B * r ^ (2 + α)) := by
  classical
  let qα : ℝ := (1 / 2 : ℝ) ^ α
  have hqα0 : 0 < qα := Real.rpow_pos_of_pos (by norm_num) α
  have hqα1 : qα < 1 := by
    have := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hα0
    simpa [qα] using this
  have hsum_q : Summable (fun k : ℕ => qα ^ k) :=
    summable_geometric_of_lt_one hqα0.le hqα1
  have hq_shift : Summable (fun k : ℕ => qα ^ (k + 1)) := by
    have := hsum_q.mul_left qα
    simpa [pow_succ'] using this
  have hgeom_shift : ∑' k : ℕ, qα ^ (k + 1) = qα / (1 - qα) := by
    calc ∑' k : ℕ, qα ^ (k + 1)
        = ∑' k : ℕ, qα * qα ^ k := by
          congr 1; funext k; rw [pow_succ']
      _ = qα * ∑' k : ℕ, qα ^ k := tsum_mul_left
      _ = qα * (1 - qα)⁻¹ := by rw [tsum_geometric_of_lt_one hqα0.le hqα1]
      _ = qα / (1 - qα) := by ring
  have hgeom_nonneg : 0 ≤ qα / (1 - qα) := by positivity
  let Cs : ℝ := Cpoly * (qα / (1 - qα) *
    ((2 : ℝ) ^ (2 + α) + (2 : ℝ) ^ (1 + α) + (2 : ℝ) ^ α))
  have hCs_nonneg : 0 ≤ Cs := by
    dsimp [Cs]
    positivity
  refine ⟨Cs, hCs_nonneg, ?_⟩
  intro σ B hσ hB P hP hN
  let R : ℕ → ℝ := fun k => σ / (2 : ℝ) ^ (k + 1)
  have hRpos : ∀ k, 0 < R k := fun k => div_pos hσ (pow_pos (by norm_num) (k + 1))
  let fP : ℕ → 𝔼 → ℝ := fun k x => P k ((coordIso e).symm x)
  let cc : ℕ → ℝ := fun k => fP k 0
  let ll : ℕ → 𝔼 →L[ℝ] ℝ := fun k => fderiv ℝ (fP k) 0
  let QQ : ℕ → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := fun k => fderiv ℝ (fderiv ℝ (fP k)) 0
  have hTaylor : ∀ (k : ℕ) (x : 𝔼), fP k x = cc k + ll k x + (1 / 2 : ℝ) * QQ k x x := by
    intro k x
    obtain ⟨c, l, B, hrep⟩ := m5_isQuadPoly_of_mem_explicitH2 (κ := κ) (ι := ι) β e (hP k)
    have h := m5_taylor_of_quad hrep x
    simpa [cc, ll, QQ, fP] using h
  have hcb : ∀ k, |cc k| ≤ Cpoly * B * σ ^ (2 + α) * qα ^ (k + 1) := by
    intro k
    have hb := (hbound (P k) (hP k) (R k) (hRpos k)).1
    have h0 : |cc k| ≤ Cpoly * √(scaledNormSq (fP k) (Metric.ball (0 : 𝔼) (R k)) (R k)) := by
      simpa [cc, fP, R] using hb
    have hNk : √(scaledNormSq (fP k) (Metric.ball (0 : 𝔼) (R k)) (R k)) ≤
        B * (R k) ^ (2 + α) := by simpa [fP, R] using hN k
    have h2 : (R k) ^ (2 + α) ≤ σ ^ (2 + α) * qα ^ (k + 1) := by
      have := m3_dyadic_rpow_le (σ := σ) (p := 2 + α) (α := α) hσ (by linarith) k
      simpa [R, qα] using this
    calc |cc k| ≤ Cpoly * (B * (R k) ^ (2 + α)) := by
          exact h0.trans (mul_le_mul_of_nonneg_left hNk hCpoly)
      _ = Cpoly * B * (R k) ^ (2 + α) := by ring
      _ ≤ Cpoly * B * (σ ^ (2 + α) * qα ^ (k + 1)) := by gcongr
      _ = Cpoly * B * σ ^ (2 + α) * qα ^ (k + 1) := by ring
  have hlb : ∀ k, ‖ll k‖ ≤ Cpoly * B * σ ^ (1 + α) * qα ^ (k + 1) := by
    intro k
    have hb := (hbound (P k) (hP k) (R k) (hRpos k)).2.1
    have h0 : ‖ll k‖ ≤ Cpoly * (R k)⁻¹ *
        √(scaledNormSq (fP k) (Metric.ball (0 : 𝔼) (R k)) (R k)) := by
      simpa [ll, fP, R] using hb
    have hNk : √(scaledNormSq (fP k) (Metric.ball (0 : 𝔼) (R k)) (R k)) ≤
        B * (R k) ^ (2 + α) := by simpa [fP, R] using hN k
    have hpow : (R k)⁻¹ * (R k) ^ (2 + α) = (R k) ^ (1 + α) := by
      have := m3_rpow_inv_mul_pow (R := R k) (a := 1 + α) (hRpos k)
      simpa [show 1 + α + 1 = 2 + α by ring] using this
    have h2 : (R k) ^ (1 + α) ≤ σ ^ (1 + α) * qα ^ (k + 1) := by
      have := m3_dyadic_rpow_le (σ := σ) (p := 1 + α) (α := α) hσ (by linarith) k
      simpa [R, qα] using this
    calc ‖ll k‖ ≤ Cpoly * ((R k)⁻¹ * (B * (R k) ^ (2 + α))) := by
          calc ‖ll k‖ ≤ Cpoly * (R k)⁻¹ * (B * (R k) ^ (2 + α)) := by
                exact h0.trans (mul_le_mul_of_nonneg_left hNk
                  (mul_nonneg hCpoly (inv_nonneg.mpr (hRpos k).le)))
            _ = Cpoly * ((R k)⁻¹ * (B * (R k) ^ (2 + α))) := by ring
      _ = Cpoly * B * ((R k)⁻¹ * (R k) ^ (2 + α)) := by ring
      _ = Cpoly * B * (R k) ^ (1 + α) := by rw [hpow]
      _ ≤ Cpoly * B * (σ ^ (1 + α) * qα ^ (k + 1)) := by gcongr
      _ = Cpoly * B * σ ^ (1 + α) * qα ^ (k + 1) := by ring
  have hQb : ∀ k, ‖QQ k‖ ≤ Cpoly * B * σ ^ α * qα ^ (k + 1) := by
    intro k
    have hb := (hbound (P k) (hP k) (R k) (hRpos k)).2.2
    have h0 : ‖QQ k‖ ≤ Cpoly * (R k)⁻¹ ^ 2 *
        √(scaledNormSq (fP k) (Metric.ball (0 : 𝔼) (R k)) (R k)) := by
      simpa [QQ, fP, R] using hb
    have hNk : √(scaledNormSq (fP k) (Metric.ball (0 : 𝔼) (R k)) (R k)) ≤
        B * (R k) ^ (2 + α) := by simpa [fP, R] using hN k
    have hpow : (R k)⁻¹ ^ 2 * (R k) ^ (2 + α) = (R k) ^ α := by
      have := m3_rpow_inv_sq_mul_pow (R := R k) (a := α) (hRpos k)
      simpa [show α + 2 = 2 + α by ring] using this
    have h2 : (R k) ^ α ≤ σ ^ α * qα ^ (k + 1) := by
      have := m3_dyadic_rpow_le (σ := σ) (p := α) (α := α) hσ le_rfl k
      simpa [R, qα] using this
    calc ‖QQ k‖ ≤ Cpoly * ((R k)⁻¹ ^ 2 * (B * (R k) ^ (2 + α))) := by
          calc ‖QQ k‖ ≤ Cpoly * (R k)⁻¹ ^ 2 * (B * (R k) ^ (2 + α)) := by
                exact h0.trans (mul_le_mul_of_nonneg_left hNk
                  (mul_nonneg hCpoly (sq_nonneg _)))
            _ = Cpoly * ((R k)⁻¹ ^ 2 * (B * (R k) ^ (2 + α))) := by ring
      _ = Cpoly * B * ((R k)⁻¹ ^ 2 * (R k) ^ (2 + α)) := by ring
      _ = Cpoly * B * (R k) ^ α := by rw [hpow]
      _ ≤ Cpoly * B * (σ ^ α * qα ^ (k + 1)) := by gcongr
      _ = Cpoly * B * σ ^ α * qα ^ (k + 1) := by ring
  -- summability of coefficients
  have hsum_c : Summable cc := by
    refine Summable.of_norm_bounded (f := cc)
      (hq_shift.mul_left (Cpoly * B * σ ^ (2 + α))) ?_
    intro k
    rw [Real.norm_eq_abs]
    exact hcb k
  have hsum_l : Summable ll := by
    refine Summable.of_norm_bounded (f := ll)
      (hq_shift.mul_left (Cpoly * B * σ ^ (1 + α))) ?_
    intro k
    have h := hlb k
    simpa [mul_assoc] using h
  have hsum_Q : Summable QQ := by
    refine Summable.of_norm_bounded (f := QQ)
      (hq_shift.mul_left (Cpoly * B * σ ^ α)) ?_
    intro k
    simpa [mul_assoc] using hQb k
  have hc_abs_summ : Summable (fun k => |cc k|) := by
    have h := hsum_c.norm
    simpa [Real.norm_eq_abs] using h
  have hl_norm_summ : Summable (fun k => ‖ll k‖) := hsum_l.norm
  have hQ_norm_summ : Summable (fun k => ‖QQ k‖) := hsum_Q.norm
  let ctot : ℝ := ∑' k, cc k
  let ltot : 𝔼 →L[ℝ] ℝ := ∑' k, ll k
  let Qtot : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := ∑' k, QQ k
  have hctot_bound : |ctot| ≤ Cpoly * B * σ ^ (2 + α) * (qα / (1 - qα)) := by
    have h1 : |ctot| ≤ ∑' k, |cc k| := by
      have h := norm_tsum_le_tsum_norm (f := cc)
        (by simpa [Real.norm_eq_abs] using hc_abs_summ)
      simpa [ctot, Real.norm_eq_abs] using h
    have h2 : ∑' k, |cc k| ≤ ∑' k, (Cpoly * B * σ ^ (2 + α)) * qα ^ (k + 1) := by
      refine Summable.tsum_le_tsum (fun k => ?_) hc_abs_summ
        (hq_shift.mul_left (Cpoly * B * σ ^ (2 + α)))
      simpa [mul_assoc] using hcb k
    have h3 : ∑' k, (Cpoly * B * σ ^ (2 + α)) * qα ^ (k + 1) =
        Cpoly * B * σ ^ (2 + α) * (qα / (1 - qα)) := by
      rw [tsum_mul_left, hgeom_shift]
    exact h1.trans (h2.trans_eq h3)
  have hltot_bound : ‖ltot‖ ≤ Cpoly * B * σ ^ (1 + α) * (qα / (1 - qα)) := by
    have h1 : ‖ltot‖ ≤ ∑' k, ‖ll k‖ := by
      have h := norm_tsum_le_tsum_norm (f := ll) hl_norm_summ
      simpa [ltot] using h
    have h2 : ∑' k, ‖ll k‖ ≤ ∑' k, (Cpoly * B * σ ^ (1 + α)) * qα ^ (k + 1) := by
      refine Summable.tsum_le_tsum (fun k => ?_) hl_norm_summ
        (hq_shift.mul_left (Cpoly * B * σ ^ (1 + α)))
      simpa [mul_assoc] using hlb k
    have h3 : ∑' k, (Cpoly * B * σ ^ (1 + α)) * qα ^ (k + 1) =
        Cpoly * B * σ ^ (1 + α) * (qα / (1 - qα)) := by
      rw [tsum_mul_left, hgeom_shift]
    exact h1.trans (h2.trans_eq h3)
  have hQtot_bound : ‖Qtot‖ ≤ Cpoly * B * σ ^ α * (qα / (1 - qα)) := by
    have h1 : ‖Qtot‖ ≤ ∑' k, ‖QQ k‖ := by
      have h := norm_tsum_le_tsum_norm (f := QQ) hQ_norm_summ
      simpa [Qtot] using h
    have h2 : ∑' k, ‖QQ k‖ ≤ ∑' k, (Cpoly * B * σ ^ α) * qα ^ (k + 1) := by
      refine Summable.tsum_le_tsum (fun k => ?_) hQ_norm_summ
        (hq_shift.mul_left (Cpoly * B * σ ^ α))
      simpa [mul_assoc] using hQb k
    have h3 : ∑' k, (Cpoly * B * σ ^ α) * qα ^ (k + 1) =
        Cpoly * B * σ ^ α * (qα / (1 - qα)) := by
      rw [tsum_mul_left, hgeom_shift]
    exact h1.trans (h2.trans_eq h3)
  let qfun : 𝔼 → ℝ := fun x => ctot + ltot x + (1 / 2 : ℝ) * Qtot x x
  have hqfun_quad : m5_IsQuadPoly qfun := ⟨ctot, ltot, Qtot, fun x => rfl⟩
  -- evaluation tsum identities
  have hll_eval : ∀ x : 𝔼, ∑' k, ll k x = ltot x := by
    intro x
    let ev : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ) x
    have h := ContinuousLinearMap.map_tsum ev hsum_l
    simpa [ev, ltot] using h.symm
  have hQQ_eval : ∀ x : 𝔼, ∑' k, QQ k x x = Qtot x x := by
    intro x
    let ev1 : (𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) →L[ℝ] (𝔼 →L[ℝ] ℝ) :=
      (ContinuousLinearMap.apply ℝ (𝔼 →L[ℝ] ℝ)) x
    let ev2 : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ) x
    have hsum_Qx : Summable (fun k => QQ k x) := by
      have h := hsum_Q.map ev1 ev1.continuous
      simpa [ev1, Function.comp_def] using h
    have h1 := ContinuousLinearMap.map_tsum ev1 hsum_Q
    have h2 := ContinuousLinearMap.map_tsum ev2 hsum_Qx
    have h1' : Qtot x = ∑' k, QQ k x := by
      simpa [ev1, Qtot] using h1
    have h2' : (∑' k, QQ k x) x = ∑' k, (QQ k x) x := by
      simpa [ev2] using h2
    have hcomp : Qtot x x = ∑' k, (QQ k x) x := by
      rw [h1']; exact h2'
    exact hcomp.symm
  have hpoint : ∀ x, qfun x = ∑' k, fP k x := by
    intro x
    have hllx_sum : Summable (fun k => ll k x) := by
      let ev : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ) x
      have h := hsum_l.map ev ev.continuous
      simpa [ev, Function.comp_def] using h
    have hQQx_sum : Summable (fun k => QQ k x x) := by
      let ev1 : (𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) →L[ℝ] (𝔼 →L[ℝ] ℝ) :=
        (ContinuousLinearMap.apply ℝ (𝔼 →L[ℝ] ℝ)) x
      let ev2 : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ) x
      have hQx : Summable (fun k => QQ k x) := by
        have h := hsum_Q.map ev1 ev1.continuous
        simpa [ev1, Function.comp_def] using h
      have h := hQx.map ev2 ev2.continuous
      simpa [ev2, Function.comp_def] using h
    have hQQscaled_sum : Summable (fun k => (1 / 2 : ℝ) * QQ k x x) :=
      hQQx_sum.mul_left (1 / 2 : ℝ)
    have hsc_sum : Summable (fun k => cc k + ll k x + (1 / 2 : ℝ) * QQ k x x) :=
      (hsum_c.add hllx_sum).add hQQscaled_sum
    have hcongr : (fun k => fP k x) =
        fun k => cc k + ll k x + (1 / 2 : ℝ) * QQ k x x := by
      funext k; exact hTaylor k x
    rw [hcongr]
    rw [Summable.tsum_add (hsum_c.add hllx_sum) hQQscaled_sum]
    rw [Summable.tsum_add hsum_c hllx_sum]
    rw [tsum_mul_left]
    rw [hll_eval x, hQQ_eval x]
    dsimp [qfun, ctot]
  have hsum_fP : ∀ x, Summable (fun k => fP k x) := by
    intro x
    have hllx_sum : Summable (fun k => ll k x) := by
      let ev : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ) x
      have h := hsum_l.map ev ev.continuous
      simpa [ev, Function.comp_def] using h
    have hQQx_sum : Summable (fun k => QQ k x x) := by
      let ev1 : (𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) →L[ℝ] (𝔼 →L[ℝ] ℝ) :=
        (ContinuousLinearMap.apply ℝ (𝔼 →L[ℝ] ℝ)) x
      let ev2 : (𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ) x
      have hQx : Summable (fun k => QQ k x) := by
        have h := hsum_Q.map ev1 ev1.continuous
        simpa [ev1, Function.comp_def] using h
      have h := hQx.map ev2 ev2.continuous
      simpa [ev2, Function.comp_def] using h
    have hQQscaled_sum : Summable (fun k => (1 / 2 : ℝ) * QQ k x x) :=
      hQQx_sum.mul_left (1 / 2 : ℝ)
    have hsc_sum : Summable (fun k => cc k + ll k x + (1 / 2 : ℝ) * QQ k x x) :=
      (hsum_c.add hllx_sum).add hQQscaled_sum
    have hcongr : (fun k => cc k + ll k x + (1 / 2 : ℝ) * QQ k x x) =
        fun k => fP k x := by funext k; exact (hTaylor k x).symm
    rwa [hcongr] at hsc_sum
  -- pointwise bound
  have hpoint_bound : ∀ r : ℝ, 0 < r → σ ≤ 2 * r → ∀ x : 𝔼, ‖x‖ ≤ r →
      |qfun x| ≤ Cs * B * r ^ (2 + α) := by
    intro r hr hσr x hxr
    have hrpow2 : σ ^ (2 + α) ≤ (2 * r) ^ (2 + α) :=
      Real.rpow_le_rpow hσ.le hσr (by positivity)
    have hrpow1 : σ ^ (1 + α) ≤ (2 * r) ^ (1 + α) :=
      Real.rpow_le_rpow hσ.le hσr (by positivity)
    have hrpow0 : σ ^ α ≤ (2 * r) ^ α :=
      Real.rpow_le_rpow hσ.le hσr hα0.le
    have hltot_x : |ltot x| ≤ ‖ltot‖ * r := by
      calc |ltot x| = ‖ltot x‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖ltot‖ * ‖x‖ := (ltot.le_opNorm x)
        _ ≤ ‖ltot‖ * r := mul_le_mul_of_nonneg_left hxr (norm_nonneg _)
    have hQtot_x : |Qtot x x| ≤ ‖Qtot‖ * r ^ 2 := by
      calc |Qtot x x| = ‖Qtot x x‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖Qtot x‖ * ‖x‖ := ((Qtot x).le_opNorm x)
        _ ≤ (‖Qtot‖ * ‖x‖) * ‖x‖ := by
            gcongr
            exact Qtot.le_opNorm x
        _ = ‖Qtot‖ * ‖x‖ ^ 2 := by ring
        _ ≤ ‖Qtot‖ * r ^ 2 := by
            have hx2 : ‖x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxr 2
            gcongr
    have hbase : |qfun x| ≤
        Cpoly * B * σ ^ (2 + α) * (qα / (1 - qα)) +
        Cpoly * B * σ ^ (1 + α) * (qα / (1 - qα)) * r +
        (1 / 2 : ℝ) * (Cpoly * B * σ ^ α * (qα / (1 - qα)) * r ^ 2) := by
      have hqdef : qfun x = ctot + ltot x + (1 / 2 : ℝ) * Qtot x x := rfl
      rw [hqdef]
      have h1 : |ctot + ltot x + (1 / 2 : ℝ) * Qtot x x| ≤
          |ctot + ltot x| + |(1 / 2 : ℝ) * Qtot x x| := abs_add_le _ _
      have h2 : |ctot + ltot x| ≤ |ctot| + |ltot x| := abs_add_le _ _
      have h3 : |(1 / 2 : ℝ) * Qtot x x| = (1 / 2 : ℝ) * |Qtot x x| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hterm2 : Cpoly * B * σ ^ (1 + α) * (qα / (1 - qα)) * r =
          (Cpoly * B * σ ^ (1 + α) * (qα / (1 - qα))) * r := by ring
      calc |ctot + ltot x + (1 / 2 : ℝ) * Qtot x x|
          ≤ |ctot + ltot x| + (1 / 2 : ℝ) * |Qtot x x| := by
            exact h1.trans (by rw [h3])
        _ ≤ |ctot| + |ltot x| + (1 / 2 : ℝ) * |Qtot x x| := by
            linarith [h2]
        _ ≤ |ctot| + ‖ltot‖ * r + (1 / 2 : ℝ) * (‖Qtot‖ * r ^ 2) := by
            linarith [hltot_x, hQtot_x]
        _ ≤ Cpoly * B * σ ^ (2 + α) * (qα / (1 - qα)) +
            (Cpoly * B * σ ^ (1 + α) * (qα / (1 - qα))) * r +
            (1 / 2 : ℝ) * (Cpoly * B * σ ^ α * (qα / (1 - qα)) * r ^ 2) := by
            have hA := hctot_bound
            have hBnd := hltot_bound
            have hC := hQtot_bound
            have hfac : 0 ≤ Cpoly * B * σ ^ (1 + α) * (qα / (1 - qα)) := by positivity
            have hfac2 : 0 ≤ Cpoly * B * σ ^ α * (qα / (1 - qα)) := by positivity
            have hlt : ‖ltot‖ * r ≤
                (Cpoly * B * σ ^ (1 + α) * (qα / (1 - qα))) * r :=
              mul_le_mul_of_nonneg_right hBnd hr.le
            have hQt : (1 / 2 : ℝ) * (‖Qtot‖ * r ^ 2) ≤
                (1 / 2 : ℝ) * ((Cpoly * B * σ ^ α * (qα / (1 - qα))) * r ^ 2) := by
              gcongr
            nlinarith [hA, hlt, hQt]
        _ = Cpoly * B * σ ^ (2 + α) * (qα / (1 - qα)) +
            Cpoly * B * σ ^ (1 + α) * (qα / (1 - qα)) * r +
            (1 / 2 : ℝ) * (Cpoly * B * σ ^ α * (qα / (1 - qα)) * r ^ 2) := by ring
    have hcombine : Cpoly * B * σ ^ (2 + α) * (qα / (1 - qα)) +
        Cpoly * B * σ ^ (1 + α) * (qα / (1 - qα)) * r +
        (1 / 2 : ℝ) * (Cpoly * B * σ ^ α * (qα / (1 - qα)) * r ^ 2) ≤
        Cs * B * r ^ (2 + α) := by
      have hG := hgeom_nonneg
      have hcB : 0 ≤ Cpoly * B := mul_nonneg hCpoly hB
      have h2r2 : (2 * r) ^ (2 + α) = (2 : ℝ) ^ (2 + α) * r ^ (2 + α) :=
        Real.mul_rpow (by norm_num) hr.le
      have h2r1 : (2 * r) ^ (1 + α) * r = (2 : ℝ) ^ (1 + α) * r ^ (2 + α) := by
        rw [Real.mul_rpow (by norm_num) hr.le]
        have hadd : r ^ (1 + α) * r = r ^ (2 + α) := by
          rw [show 2 + α = (1 + α) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
          ring
        calc (2 : ℝ) ^ (1 + α) * r ^ (1 + α) * r =
            (2 : ℝ) ^ (1 + α) * (r ^ (1 + α) * r) := by ring
          _ = (2 : ℝ) ^ (1 + α) * r ^ (2 + α) := by rw [hadd]
      have h2r0 : (2 * r) ^ α * r ^ 2 = (2 : ℝ) ^ α * r ^ (2 + α) := by
        rw [Real.mul_rpow (by norm_num) hr.le]
        have hr2 : r ^ 2 = r ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hradd : r ^ (2 : ℝ) * r ^ α = r ^ (2 + α) := by
          rw [← Real.rpow_add hr]
        calc (2 : ℝ) ^ α * r ^ α * r ^ 2 = (2 : ℝ) ^ α * (r ^ (2 : ℝ) * r ^ α) := by
              rw [hr2]; ring
          _ = (2 : ℝ) ^ α * r ^ (2 + α) := by rw [hradd]
      have hsum_le : (2 : ℝ) ^ (2 + α) + (2 : ℝ) ^ (1 + α) + (1 / 2 : ℝ) * (2 : ℝ) ^ α ≤
          (2 : ℝ) ^ (2 + α) + (2 : ℝ) ^ (1 + α) + (2 : ℝ) ^ α := by
        have hpos : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) α
        nlinarith
      have hstep1 : Cpoly * B * σ ^ (2 + α) * (qα / (1 - qα)) ≤
          Cpoly * B * (qα / (1 - qα)) * (2 : ℝ) ^ (2 + α) * r ^ (2 + α) := by
        have h := mul_le_mul_of_nonneg_left hrpow2 hG
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow2 hG) hcB
        calc Cpoly * B * σ ^ (2 + α) * (qα / (1 - qα))
            = Cpoly * B * (qα / (1 - qα)) * σ ^ (2 + α) := by ring
          _ ≤ Cpoly * B * (qα / (1 - qα)) * ((2 * r) ^ (2 + α)) := by gcongr
          _ = Cpoly * B * (qα / (1 - qα)) * ((2 : ℝ) ^ (2 + α) * r ^ (2 + α)) := by rw [h2r2]
          _ = Cpoly * B * (qα / (1 - qα)) * (2 : ℝ) ^ (2 + α) * r ^ (2 + α) := by ring
      have hstep2 : Cpoly * B * σ ^ (1 + α) * (qα / (1 - qα)) * r ≤
          Cpoly * B * (qα / (1 - qα)) * (2 : ℝ) ^ (1 + α) * r ^ (2 + α) := by
        calc Cpoly * B * σ ^ (1 + α) * (qα / (1 - qα)) * r
            = Cpoly * B * (qα / (1 - qα)) * (σ ^ (1 + α) * r) := by ring
          _ ≤ Cpoly * B * (qα / (1 - qα)) * ((2 * r) ^ (1 + α) * r) := by gcongr
          _ = Cpoly * B * (qα / (1 - qα)) * ((2 : ℝ) ^ (1 + α) * r ^ (2 + α)) := by rw [h2r1]
          _ = Cpoly * B * (qα / (1 - qα)) * (2 : ℝ) ^ (1 + α) * r ^ (2 + α) := by ring
      have hstep3 : (1 / 2 : ℝ) * (Cpoly * B * σ ^ α * (qα / (1 - qα)) * r ^ 2) ≤
          Cpoly * B * (qα / (1 - qα)) * ((1 / 2 : ℝ) * (2 : ℝ) ^ α) * r ^ (2 + α) := by
        calc (1 / 2 : ℝ) * (Cpoly * B * σ ^ α * (qα / (1 - qα)) * r ^ 2)
            = Cpoly * B * (qα / (1 - qα)) * ((1 / 2 : ℝ) * (σ ^ α * r ^ 2)) := by ring
          _ ≤ Cpoly * B * (qα / (1 - qα)) * ((1 / 2 : ℝ) * ((2 * r) ^ α * r ^ 2)) := by
              have h1 := mul_le_mul_of_nonneg_left hrpow0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
              gcongr
          _ = Cpoly * B * (qα / (1 - qα)) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ α * r ^ (2 + α))) := by
              rw [h2r0]
          _ = Cpoly * B * (qα / (1 - qα)) * ((1 / 2 : ℝ) * (2 : ℝ) ^ α) * r ^ (2 + α) := by ring
      calc Cpoly * B * σ ^ (2 + α) * (qα / (1 - qα)) +
          Cpoly * B * σ ^ (1 + α) * (qα / (1 - qα)) * r +
          (1 / 2 : ℝ) * (Cpoly * B * σ ^ α * (qα / (1 - qα)) * r ^ 2)
          ≤ Cpoly * B * (qα / (1 - qα)) * (2 : ℝ) ^ (2 + α) * r ^ (2 + α) +
            Cpoly * B * (qα / (1 - qα)) * (2 : ℝ) ^ (1 + α) * r ^ (2 + α) +
            Cpoly * B * (qα / (1 - qα)) * ((1 / 2 : ℝ) * (2 : ℝ) ^ α) * r ^ (2 + α) := by
              linarith [hstep1, hstep2, hstep3]
        _ = Cpoly * B * (qα / (1 - qα)) *
            ((2 : ℝ) ^ (2 + α) + (2 : ℝ) ^ (1 + α) + (1 / 2 : ℝ) * (2 : ℝ) ^ α) *
            r ^ (2 + α) := by ring
        _ ≤ Cpoly * B * (qα / (1 - qα)) *
            ((2 : ℝ) ^ (2 + α) + (2 : ℝ) ^ (1 + α) + (2 : ℝ) ^ α) * r ^ (2 + α) := by
              have hfac : 0 ≤ Cpoly * B * (qα / (1 - qα)) * r ^ (2 + α) := by positivity
              gcongr
        _ = Cs * B * r ^ (2 + α) := by
              dsimp [Cs]; ring
    exact hbase.trans hcombine
  exact ⟨qfun, hqfun_quad, hpoint, hsum_fP, hpoint_bound⟩

end ConicalKahler.Sobolev
