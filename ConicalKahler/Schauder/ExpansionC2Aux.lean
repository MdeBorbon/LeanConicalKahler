module

public import ConicalKahler.Schauder.Statement
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Pointwise

namespace ConicalKahler.Sobolev

open RealConeModel

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 300000
set_option maxSynthPendingDepth 20
set_option linter.style.haveILetI false

noncomputable section

section CoeffBound

variable {d : ℕ}

/-- Quadratic polynomial from its coefficients. -/
def swm1_quad {d : ℕ} (c : ℝ) (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun z => c + ℓ z + q z z / 2

lemma swm1_quad_continuous {d : ℕ} (c : ℝ) (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    Continuous (swm1_quad c ℓ q) := by
  unfold swm1_quad
  have hq : Continuous (fun z : EuclideanSpace ℝ (Fin d) => q z z) :=
    q.continuous.clm_apply continuous_id
  fun_prop

/-- If a symmetric quadratic vanishes on the unit ball, all coefficients vanish. -/
lemma swm1_quad_eq_zero_imp_coeffs_zero {d : ℕ} (c : ℝ)
    (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (hsym : ∀ v w, q v w = q w v)
    (hpt : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, swm1_quad c ℓ q z = 0) :
    c = 0 ∧ ℓ = 0 ∧ q = 0 := by
  have hc : c = 0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by simp [mem_ball]
    have := hpt 0 h0
    simpa [swm1_quad] using this
  have hsmall : ∀ x : EuclideanSpace ℝ (Fin d), ∃ s : ℝ, 0 < s ∧ ‖s • x‖ < 1 := by
    intro x
    refine ⟨1 / (2 * (‖x‖ + 1)), by positivity, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hden : 0 < 2 * (‖x‖ + 1) := by positivity
    have hsval : (1 / (2 * (‖x‖ + 1))) * ‖x‖ = ‖x‖ / (2 * (‖x‖ + 1)) := by field_simp
    rw [hsval, div_lt_one hden]
    linarith
  have hℓx : ∀ x : EuclideanSpace ℝ (Fin d), ℓ x = 0 := by
    intro x
    obtain ⟨s, hs, hsx⟩ := hsmall x
    have hmem1 : s • x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by rwa [mem_ball, dist_zero_right]
    have hmem2 : (-s) • x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      have hneg : (-s) • x = -(s • x) := neg_smul s x
      rw [hneg, mem_ball, dist_zero_right, norm_neg]
      simpa [mem_ball, dist_zero_right] using hmem1
    have hplus := hpt (s • x) hmem1
    have hminus := hpt ((-s) • x) hmem2
    have hplus' : c + s * ℓ x + s ^ 2 * q x x / 2 = 0 := by
      simpa [swm1_quad, map_smul, smul_eq_mul, pow_two, mul_assoc] using hplus
    have hminus' : c + (-s) * ℓ x + (-s) ^ 2 * q x x / 2 = 0 := by
      simpa [swm1_quad, map_smul, smul_eq_mul, pow_two, mul_assoc] using hminus
    have h2 : (2 * s) * ℓ x = 0 := by linarith
    have h2s : (2 * s) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h2).resolve_left h2s
  have hdiag : ∀ x : EuclideanSpace ℝ (Fin d), q x x = 0 := by
    intro x
    obtain ⟨s, hs, hsx⟩ := hsmall x
    have hmem1 : s • x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by rwa [mem_ball, dist_zero_right]
    have hplus := hpt (s • x) hmem1
    have hplus' : c + s * ℓ x + s ^ 2 * q x x / 2 = 0 := by
      simpa [swm1_quad, map_smul, smul_eq_mul, pow_two, mul_assoc] using hplus
    rw [hc, hℓx x] at hplus'
    have hsq : s ^ 2 * q x x / 2 = 0 := by simpa using hplus'
    have hsq' : s ^ 2 * q x x = 0 := by linarith
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
    exact (mul_eq_zero.mp hsq').resolve_left hs2
  have hℓ : ℓ = 0 := by
    ext x
    simpa using hℓx x
  have hq : q = 0 := by
    ext v w
    have h1 := hdiag (v + w)
    have h2 := hdiag v
    have h3 := hdiag w
    have hsum : q (v + w) (v + w) = q v v + q v w + q w v + q w w := by
      simp only [map_add, add_apply]
      ring
    rw [h1, h2, h3] at hsum
    have hs := hsym v w
    have : 2 * q v w = 0 := by linarith
    simpa using this
  exact ⟨hc, hℓ, hq⟩

/-- The subspace of symmetric continuous bilinear forms on `𝔼`. -/
def swm1_symmBilin (d : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) where
  carrier := {q | ∀ v w, q v w = q w v}
  zero_mem' := by intro v w; simp
  add_mem' := by
    intro a b ha hb v w
    simp only [ContinuousLinearMap.add_apply]
    rw [ha v w, hb v w]
  smul_mem' := by
    intro c a ha v w
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [ha v w]

/-- The finite-dimensional space of symmetric quadratic polynomial coefficients. -/
abbrev swm1_Coeff (d : ℕ) :=
  (ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) × swm1_symmBilin d

/-- The unit ball measure. -/
def swm1_unitMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)

instance swm1_unitMeasure_isFiniteMeasure (d : ℕ) :
    IsFiniteMeasure (swm1_unitMeasure d) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

/-- Evaluation of the quadratic polynomial associated to a coefficient tuple. -/
def swm1_coeffFun {d : ℕ} (p : swm1_Coeff d) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun z => p.1.1 + p.1.2 z +
    ((p.2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) z z) / 2

lemma swm1_coeffFun_continuous {d : ℕ} (p : swm1_Coeff d) :
    Continuous (swm1_coeffFun p) := by
  unfold swm1_coeffFun
  have hq : Continuous (fun z : EuclideanSpace ℝ (Fin d) =>
      ((p.2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) z z)) :=
    (p.2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.clm_apply continuous_id
  fun_prop

lemma swm1_coeffFun_memLp {d : ℕ} (p : swm1_Coeff d) :
    MemLp (swm1_coeffFun p) 2 (swm1_unitMeasure d) := by
  have hcont := swm1_coeffFun_continuous p
  refine MemLp.of_bound hcont.aestronglyMeasurable
    (|p.1.1| + ‖p.1.2‖ + ‖(p.2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have hz1 : ‖z‖ ≤ 1 := by
    rw [mem_ball, dist_zero_right] at hz
    exact le_of_lt hz
  have hℓ : |p.1.2 z| ≤ ‖p.1.2‖ := by
    calc |p.1.2 z| = ‖p.1.2 z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖p.1.2‖ * ‖z‖ := p.1.2.le_opNorm z
      _ ≤ ‖p.1.2‖ * 1 := mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)
      _ = ‖p.1.2‖ := mul_one _
  set q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (p.2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hq : |q z z| ≤ ‖q‖ := by
    calc |q z z| = ‖q z z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q z‖ * ‖z‖ := (q z).le_opNorm z
      _ ≤ (‖q‖ * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right (q.le_opNorm z) (norm_nonneg z)
      _ ≤ (‖q‖ * 1) * 1 := by gcongr
      _ = ‖q‖ := by ring
  rw [Real.norm_eq_abs, swm1_coeffFun]
  have h1 := abs_add_three p.1.1 (p.1.2 z) (q z z / 2)
  have h2 : |q z z / 2| ≤ ‖q‖ := by
    have hq2 : |q z z / 2| = |q z z| / 2 := by
      calc |q z z / 2| = |q z z| / |(2 : ℝ)| := abs_div _ _
        _ = |q z z| / 2 := by rw [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    rw [hq2]
    nlinarith [abs_nonneg (q z z)]
  linarith [abs_nonneg p.1.1]

/-- Linear map from coefficient tuples to their `L²` class on the unit ball. -/
def swm1_coeffLin (d : ℕ) :
    swm1_Coeff d →ₗ[ℝ] Lp ℝ 2 (swm1_unitMeasure d) where
  toFun p := (swm1_coeffFun_memLp p).toLp (swm1_coeffFun p)
  map_add' p q := by
    have hmem : MemLp (swm1_coeffFun p + swm1_coeffFun q) 2 (swm1_unitMeasure d) :=
      (swm1_coeffFun_memLp p).add (swm1_coeffFun_memLp q)
    have hfun : swm1_coeffFun (p + q) = swm1_coeffFun p + swm1_coeffFun q := by
      funext z
      simp [swm1_coeffFun]
      ring
    calc (swm1_coeffFun_memLp (p + q)).toLp (swm1_coeffFun (p + q))
        = hmem.toLp (swm1_coeffFun p + swm1_coeffFun q) :=
          MemLp.toLp_congr _ _ (by rw [hfun])
      _ = (swm1_coeffFun_memLp p).toLp (swm1_coeffFun p) +
            (swm1_coeffFun_memLp q).toLp (swm1_coeffFun q) :=
          MemLp.toLp_add _ _
  map_smul' c p := by
    have hmem : MemLp (c • swm1_coeffFun p) 2 (swm1_unitMeasure d) :=
      (swm1_coeffFun_memLp p).const_smul c
    have hfun : swm1_coeffFun (c • p) = c • swm1_coeffFun p := by
      funext z
      simp [swm1_coeffFun]
      ring
    calc (swm1_coeffFun_memLp (c • p)).toLp (swm1_coeffFun (c • p))
        = hmem.toLp (c • swm1_coeffFun p) :=
          MemLp.toLp_congr _ _ (by rw [hfun])
      _ = c • (swm1_coeffFun_memLp p).toLp (swm1_coeffFun p) :=
          MemLp.toLp_const_smul c _

lemma swm1_coeffLin_ker {d : ℕ} [NeZero d] :
    LinearMap.ker (swm1_coeffLin d) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro p hp
  have hzero : MemLp (0 : EuclideanSpace ℝ (Fin d) → ℝ) 2 (swm1_unitMeasure d) := MemLp.zero
  have hae : swm1_coeffFun p =ᵐ[swm1_unitMeasure d] 0 := by
    have hto : (swm1_coeffFun_memLp p).toLp (swm1_coeffFun p) =
        hzero.toLp 0 := by
      have h1 : (swm1_coeffLin d) p = hzero.toLp 0 := by
        rw [hp, MemLp.toLp_zero hzero]
      exact h1
    exact (MemLp.toLp_eq_toLp_iff (swm1_coeffFun_memLp p) hzero).mp hto
  have hEqOn : EqOn (swm1_coeffFun p) (fun _ => (0:ℝ)) (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_ball (swm1_coeffFun_continuous p).continuousOn continuousOn_const
  have hzero_coeff := swm1_quad_eq_zero_imp_coeffs_zero p.1.1 p.1.2
    (p.2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    p.2.2 (fun z hz => by
      have := hEqOn hz
      simpa [swm1_coeffFun, swm1_quad] using this)
  rcases hzero_coeff with ⟨hc, hℓ, hq⟩
  apply Prod.ext
  · apply Prod.ext
    · simpa using hc
    · simpa using hℓ
  · apply Subtype.ext
    simpa using hq


lemma swm1_finrank_E {d : ℕ} : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
  rw [finrank_euclideanSpace]
  simp

lemma swm1_scaledNormSq_eq_integral_unit {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) :
    scaledNormSq u (ball y r) r = ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, u (y + r • z) ^ 2 := by
  unfold scaledNormSq
  have h1 := Measure.setIntegral_comp_smul_of_pos volume (fun w : EuclideanSpace ℝ (Fin d) => u (y + w) ^ 2)
    (ball (0 : EuclideanSpace ℝ (Fin d)) 1) hr
  rw [swm1_finrank_E] at h1
  rw [h1]
  simp only [smul_eq_mul]
  congr 1
  have hball : ball y r = y +ᵥ (r • (ball (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [affinity_unitBall hr y]
  rw [hball]
  have hmp : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin d) => y + w) volume volume :=
    measurePreserving_add_left volume y
  have hpre : (fun w : EuclideanSpace ℝ (Fin d) => y + w) ⁻¹'
      (y +ᵥ (r • (ball (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d))))) =
      r • (ball (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d))) := by
    ext w; simp [Set.mem_vadd_set]
  conv_rhs => rw [← hpre]
  exact (hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft y) (fun x => u x ^ 2)
    (y +ᵥ (r • ball (0 : EuclideanSpace ℝ (Fin d)) 1))).symm

lemma swm1_coeffLin_norm {d : ℕ} (p : swm1_Coeff d) :
    ‖swm1_coeffLin d p‖ =
      Real.sqrt (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (swm1_coeffFun p z) ^ 2) := by
  have hmeas : AEStronglyMeasurable (swm1_coeffFun p) (swm1_unitMeasure d) :=
    (swm1_coeffFun_continuous p).aestronglyMeasurable
  have h1 : ‖swm1_coeffLin d p‖ = lpNorm (swm1_coeffFun p) 2 (swm1_unitMeasure d) := by
    rw [show swm1_coeffLin d p = (swm1_coeffFun_memLp p).toLp (swm1_coeffFun p) from rfl,
      Lp.norm_toLp, toReal_eLpNorm]
  rw [h1, lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hmeas]
  simp only [swm1_unitMeasure, ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball (fun z _ => ?_)
  rw [Real.norm_eq_abs, sq_abs]
  norm_num

example {d : ℕ} [NeZero d] : FiniteDimensional ℝ (swm1_Coeff d) := inferInstance
example {d : ℕ} [NeZero d] : NormedSpace ℝ (swm1_Coeff d) := inferInstance

lemma swm1_quad_coeff_bound_unit {d : ℕ} [NeZero d] :
    ∃ K : ℝ, 0 < K ∧ ∀ (c : ℝ) (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      (∀ v w, q v w = q w v) →
      max (max |c| ‖ℓ‖) ‖q‖ ≤
        K * Real.sqrt (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (swm1_quad c ℓ q z) ^ 2) := by
  have hker : LinearMap.ker (swm1_coeffLin d) = ⊥ := swm1_coeffLin_ker
  obtain ⟨K, hKpos, hK⟩ := LinearMap.exists_antilipschitzWith (swm1_coeffLin d) hker
  refine ⟨(K : ℝ), NNReal.coe_pos.mpr hKpos, ?_⟩
  have hbound : ∀ p : swm1_Coeff d,
      ‖p‖ ≤ (K : ℝ) * Real.sqrt (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        (swm1_coeffFun p z) ^ 2) := by
    intro p
    have hd := hK.le_mul_dist p 0
    simpa [swm1_coeffLin_norm] using hd
  intro c ℓ q hq
  let p : swm1_Coeff d := ((c, ℓ), ⟨q, hq⟩)
  have hp := hbound p
  have hc : |c| ≤ ‖p‖ := by
    calc |c| = ‖p.1.1‖ := (Real.norm_eq_abs c).symm
      _ ≤ ‖p.1‖ := norm_fst_le p.1
      _ ≤ ‖p‖ := norm_fst_le p
  have hℓ : ‖ℓ‖ ≤ ‖p‖ := by
    calc ‖ℓ‖ = ‖p.1.2‖ := rfl
      _ ≤ ‖p.1‖ := norm_snd_le p.1
      _ ≤ ‖p‖ := norm_fst_le p
  have hq' : ‖q‖ ≤ ‖p‖ := by
    have h : ‖p.2‖ = ‖q‖ := by
      simpa [p] using (Submodule.coe_norm (s := swm1_symmBilin d) p.2)
    rw [← h]
    exact norm_snd_le p
  have hmax : max (max |c| ‖ℓ‖) ‖q‖ ≤ ‖p‖ := max_le (max_le hc hℓ) hq'
  refine le_trans hmax ?_
  convert hp using 1
  simp [p, swm1_coeffFun, swm1_quad]

lemma swm1_quad_coeff_bound_ball {d : ℕ} [NeZero d] {K : ℝ}
    (hunit : ∀ (c : ℝ) (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      (∀ v w, q v w = q w v) →
      max (max |c| ‖ℓ‖) ‖q‖ ≤
        K * Real.sqrt (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (swm1_quad c ℓ q z) ^ 2))
    (y : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (c : ℝ) (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (hq : ∀ v w, q v w = q w v) :
    |c| ≤ K * Real.sqrt (scaledNormSq (fun x => swm1_quad c ℓ q (x - y)) (ball y r) r) ∧
    ‖ℓ‖ ≤ K * r⁻¹ * Real.sqrt (scaledNormSq (fun x => swm1_quad c ℓ q (x - y)) (ball y r) r) ∧
    ‖q‖ ≤ K * (r⁻¹) ^ 2 * Real.sqrt (scaledNormSq (fun x => swm1_quad c ℓ q (x - y)) (ball y r) r) := by
  let ℓ' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := r • ℓ
  let q' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (r ^ 2) • q
  have hq' : ∀ v w, q' v w = q' w v := by
    intro v w
    simp [q', ContinuousLinearMap.smul_apply, smul_eq_mul, hq v w]
  have hb := hunit c ℓ' q' hq'
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d), swm1_quad c ℓ' q' z = swm1_quad c ℓ q (r • z) := by
    intro z
    simp only [swm1_quad, ℓ', q', ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul]
    ring_nf
  have hint : ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (swm1_quad c ℓ' q' z) ^ 2 =
      scaledNormSq (fun x => swm1_quad c ℓ q (x - y)) (ball y r) r := by
    rw [swm1_scaledNormSq_eq_integral_unit (u := fun x => swm1_quad c ℓ q (x - y)) (y := y) (r := r) hr]
    refine setIntegral_congr_fun measurableSet_ball (fun z _ => ?_)
    rw [hpt z]
    have hzy : y + r • z - y = r • z := by abel
    rw [hzy]
  rw [hint] at hb
  set s0 := Real.sqrt (scaledNormSq (fun x => swm1_quad c ℓ q (x - y)) (ball y r) r) with hs0
  have hsm : 0 ≤ s0 := Real.sqrt_nonneg _
  have hc : |c| ≤ K * s0 := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hℓ' : ‖ℓ'‖ ≤ K * s0 := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hq'' : ‖q'‖ ≤ K * s0 := (le_max_right _ _).trans hb
  have hℓ_eq : ‖ℓ‖ = r⁻¹ * ‖ℓ'‖ := by
    simp only [ℓ']
    rw [norm_smul, Real.norm_of_nonneg hr.le, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hq_eq : ‖q‖ = (r ^ 2)⁻¹ * ‖q'‖ := by
    simp only [q']
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg r), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]
  refine ⟨hc, ?_, ?_⟩
  · rw [hℓ_eq]
    calc r⁻¹ * ‖ℓ'‖ ≤ r⁻¹ * (K * s0) := mul_le_mul_of_nonneg_left hℓ' (inv_nonneg.mpr hr.le)
      _ = K * r⁻¹ * s0 := by ring
  · rw [hq_eq, ← inv_pow]
    calc (r⁻¹) ^ 2 * ‖q'‖ ≤ (r⁻¹) ^ 2 * (K * s0) :=
          mul_le_mul_of_nonneg_left hq'' (sq_nonneg _)
      _ = K * (r⁻¹) ^ 2 * s0 := by ring

end CoeffBound

section ExpansionHelpers

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The quadratic polynomial attached to `(a, L, Q)` at `y`. -/
def swm1_P (a : 𝔼 → ℝ) (L : 𝔼 → 𝔼 →L[ℝ] ℝ)
    (Q : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) (y x : 𝔼) : ℝ :=
  a y + L y (x - y) + Q y (x - y) (x - y) / 2

lemma swm1_P_eq_quad (a : 𝔼 → ℝ) (L : 𝔼 → 𝔼 →L[ℝ] ℝ)
    (Q : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) (y x : 𝔼) :
    swm1_P a L Q y x = swm1_quad (a y) (L y) (Q y) (x - y) := rfl

lemma swm1_scaledNormSq_nonneg {f : 𝔼 → ℝ} {B : Set 𝔼} {r : ℝ} (hr : 0 < r) :
    0 ≤ scaledNormSq f B r := by
  unfold scaledNormSq
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le d))
    (integral_nonneg fun _ => sq_nonneg _)

lemma swm1_quad_memLp_ball (c : ℝ) (ℓ : 𝔼 →L[ℝ] ℝ)
    (q : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) (y : 𝔼) {r : ℝ} (hr : 0 < r) :
    MemLp (fun x => swm1_quad c ℓ q (x - y)) 2 (volume.restrict (ball y r)) := by
  haveI : IsFiniteMeasure (volume.restrict (ball y r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hcont : Continuous (fun x : 𝔼 => swm1_quad c ℓ q (x - y)) :=
    (swm1_quad_continuous c ℓ q).comp (continuous_id.sub continuous_const)
  refine MemLp.of_bound hcont.aestronglyMeasurable (|c| + ‖ℓ‖ * r + ‖q‖ * r ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hxr : ‖x - y‖ < r := by
    simpa [mem_ball, dist_eq_norm] using hx
  have hxle : ‖x - y‖ ≤ r := le_of_lt hxr
  have hℓ : |ℓ (x - y)| ≤ ‖ℓ‖ * r := by
    calc |ℓ (x - y)| = ‖ℓ (x - y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖x - y‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * r := mul_le_mul_of_nonneg_left hxle (norm_nonneg _)
  have hq : |q (x - y) (x - y)| ≤ ‖q‖ * r ^ 2 := by
    calc |q (x - y) (x - y)| = ‖q (x - y) (x - y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q (x - y)‖ * ‖x - y‖ := (q (x - y)).le_opNorm _
      _ ≤ (‖q‖ * ‖x - y‖) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (q.le_opNorm _) (norm_nonneg _)
      _ ≤ (‖q‖ * r) * r := by gcongr
      _ = ‖q‖ * r ^ 2 := by ring
  rw [Real.norm_eq_abs, swm1_quad]
  have h1 := abs_add_three c (ℓ (x - y)) (q (x - y) (x - y) / 2)
  have h2 : |q (x - y) (x - y) / 2| ≤ ‖q‖ * r ^ 2 := by
    have hq2 : |q (x - y) (x - y) / 2| = |q (x - y) (x - y)| / 2 := by
      calc |q (x - y) (x - y) / 2| = |q (x - y) (x - y)| / |(2 : ℝ)| := abs_div _ _
        _ = |q (x - y) (x - y)| / 2 := by rw [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    rw [hq2]
    nlinarith [abs_nonneg (q (x - y) (x - y))]
  linarith [abs_nonneg c]


/-- A scaling constant for the L² comparison of quadratic polynomials. -/
lemma swm1_scaling_bound (d : ℕ) (α : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (A δ : ℝ), 0 ≤ A → 0 < δ →
      Real.sqrt ((δ ^ d)⁻¹ * (4 * (2 * δ) ^ d * (A * (2 * δ) ^ (2 + α)) ^ 2)) ≤
        D * A * δ ^ (2 + α) := by
  refine ⟨(2 : ℝ) ^ ((d : ℝ) / 2 + 3 + α), Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  intro A δ hA hδ
  have hδle : 0 ≤ δ := hδ.le
  have hDpos : 0 < (2 : ℝ) ^ ((d : ℝ) / 2 + 3 + α) := Real.rpow_pos_of_pos (by norm_num) _
  have hδpow : 0 ≤ δ ^ (2 + α) := Real.rpow_nonneg hδle _
  refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  have h1 : (2 * δ) ^ d = (2 : ℝ) ^ d * δ ^ d := by rw [mul_pow]
  have h2 : (2 * δ) ^ (2 + α) = (2 : ℝ) ^ (2 + α) * δ ^ (2 + α) :=
    Real.mul_rpow (by norm_num) hδle
  rw [h1, h2]
  have hδd_ne : δ ^ d ≠ 0 := pow_ne_zero d hδ.ne'
  have hD2 : ((2 : ℝ) ^ ((d : ℝ) / 2 + 3 + α)) ^ 2 = (2 : ℝ) ^ ((d : ℝ) + 6 + 2 * α) := by
    rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have h2sq : ((2 : ℝ) ^ (2 + α)) ^ 2 = (2 : ℝ) ^ (4 + 2 * α) := by
    rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have h22 : (2 : ℝ) ^ d * (2 : ℝ) ^ 2 = (2 : ℝ) ^ ((d : ℝ) + 2) := by
    rw [show (2 : ℝ) ^ d = (2 : ℝ) ^ (d : ℝ) from (Real.rpow_natCast (2:ℝ) d).symm,
      show (2 : ℝ) ^ 2 = (2 : ℝ) ^ ((2:ℕ) : ℝ) from (Real.rpow_natCast (2:ℝ) 2).symm,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h23 : (2 : ℝ) ^ ((d : ℝ) + 2) * (2 : ℝ) ^ (4 + 2 * α) =
      (2 : ℝ) ^ ((d : ℝ) + 6 + 2 * α) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hcoeff : 4 * ((2 : ℝ) ^ d * ((2 : ℝ) ^ (2 + α)) ^ 2) =
      (2 : ℝ) ^ ((d : ℝ) + 6 + 2 * α) := by
    have h2sq' : ((2 : ℝ) ^ (2 + α)) ^ 2 = (2 : ℝ) ^ (4 + 2 * α) := h2sq
    calc 4 * ((2 : ℝ) ^ d * ((2 : ℝ) ^ (2 + α)) ^ 2)
        = (2 : ℝ) ^ 2 * ((2 : ℝ) ^ d * (2 : ℝ) ^ (4 + 2 * α)) := by
          rw [h2sq']; norm_num
      _ = ((2 : ℝ) ^ d * (2 : ℝ) ^ 2) * (2 : ℝ) ^ (4 + 2 * α) := by ring
      _ = (2 : ℝ) ^ ((d : ℝ) + 2) * (2 : ℝ) ^ (4 + 2 * α) := by rw [h22]
      _ = (2 : ℝ) ^ ((d : ℝ) + 6 + 2 * α) := h23
  have hsq : (δ ^ (2 + α)) ^ 2 = (δ ^ (2 + α)) ^ 2 := rfl
  have hfield : (δ ^ d)⁻¹ * (4 * ((2 : ℝ) ^ d * δ ^ d) *
        (A * ((2 : ℝ) ^ (2 + α) * δ ^ (2 + α))) ^ 2) =
      (4 * ((2 : ℝ) ^ d * ((2 : ℝ) ^ (2 + α)) ^ 2)) * A ^ 2 * (δ ^ (2 + α)) ^ 2 := by
    field_simp [hδd_ne]
  rw [hfield, hcoeff]
  have hrhs : ((2 : ℝ) ^ ((d : ℝ) / 2 + 3 + α) * A * δ ^ (2 + α)) ^ 2 =
      ((2 : ℝ) ^ ((d : ℝ) / 2 + 3 + α)) ^ 2 * A ^ 2 * (δ ^ (2 + α)) ^ 2 := by ring
  rw [hrhs, hD2]

lemma swm1_inv_mul_rpow {δ α : ℝ} (hδ : 0 < δ) :
    δ⁻¹ * δ ^ (2 + α) = δ ^ (1 + α) := by
  have h := Real.rpow_add hδ 1 (1 + α)
  have h2 : δ ^ (2 + α) = δ * δ ^ (1 + α) := by
    rw [show (2 + α : ℝ) = 1 + (1 + α) by ring, h, Real.rpow_one]
  rw [h2]
  field_simp

lemma swm1_inv_sq_mul_rpow {δ α : ℝ} (hδ : 0 < δ) :
    (δ⁻¹) ^ 2 * δ ^ (2 + α) = δ ^ α := by
  have h := Real.rpow_add hδ 2 α
  have h2 : δ ^ (2 + α) = δ ^ 2 * δ ^ α := by
    rw [h, Real.rpow_two]
  rw [h2]
  have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
  field_simp

lemma swm1_P_compare {d : ℕ} [NeZero d] {α : ℝ} {K D : ℝ}
    (hKpos : 0 < K)
    (hunit : ∀ (c : ℝ) (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      (∀ v w, q v w = q w v) →
      max (max |c| ‖ℓ‖) ‖q‖ ≤
        K * Real.sqrt (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          (swm1_quad c ℓ q z) ^ 2))
    (hD : 0 < D)
    (hscale : ∀ (A δ : ℝ), 0 ≤ A → 0 < δ →
      Real.sqrt ((δ ^ d)⁻¹ * (4 * (2 * δ) ^ d * (A * (2 * δ) ^ (2 + α)) ^ 2)) ≤
        D * A * δ ^ (2 + α))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u a : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {A r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₀ : 0 < r₀) (hA : 0 ≤ A) (hα0 : 0 < α)
    (hsymQ : ∀ y v w, Q y v w = Q y w v)
    (hmem : ∀ y ∈ Ω, MemLp u 2 (volume.restrict (ball y r₀)))
    (hexp : ∀ y ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      Real.sqrt (scaledNormSq (fun x => u x - swm1_P a L Q y x) (ball y r) r) ≤
        A * r ^ (2 + α))
    {y y' : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Ω) (hy' : y' ∈ Ω)
    (hδle : ‖y - y'‖ ≤ r₀ / 2) :
    |a y - a y' - L y' (y - y') - Q y' (y - y') (y - y') / 2| ≤
        (K * D) * A * ‖y - y'‖ ^ (2 + α) ∧
      ‖L y - L y' - Q y' (y - y')‖ ≤ (K * D) * A * ‖y - y'‖ ^ (1 + α) ∧
      ‖Q y - Q y'‖ ≤ (K * D) * A * ‖y - y'‖ ^ α := by
  rcases eq_or_ne (y - y') 0 with hsub | hne
  · have hyy : y = y' := sub_eq_zero.mp hsub
    subst hyy
    have h0 : ‖y - y‖ = 0 := by simp
    have hz2 : (0 : ℝ) ^ (2 + α) = 0 := Real.zero_rpow (by linarith)
    have hz1 : (0 : ℝ) ^ (1 + α) = 0 := Real.zero_rpow (by linarith)
    have hz0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow (by linarith : α ≠ 0)
    rw [h0, hz2, hz1, hz0]
    simp [sub_self]
  · have hδpos : 0 < ‖y - y'‖ := norm_pos_iff.mpr hne
    set δ : ℝ := ‖y - y'‖ with hδdef
    set r : ℝ := 2 * δ with hrdef
    have hrpos : 0 < r := by positivity
    have hrle : r ≤ r₀ := by
      have h2 : δ ≤ r₀ / 2 := hδle
      linarith
    set fy : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => u x - swm1_P a L Q y x with hfydef
    set fy' : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => u x - swm1_P a L Q y' x with hfy'def
    -- MemLp on ball y r
    have hmem_y_r : MemLp u 2 (volume.restrict (ball y r)) :=
      (hmem y hy).mono_measure
        (Measure.restrict_mono (ball_subset_ball (by linarith : r ≤ r₀)) le_rfl)
    have hpy_memLp_r : MemLp (fun x => swm1_quad (a y) (L y) (Q y) (x - y)) 2
        (volume.restrict (ball y r)) := swm1_quad_memLp_ball (a y) (L y) (Q y) y hrpos
    have hfy_memLp_r : MemLp fy 2 (volume.restrict (ball y r)) := by
      have h := hmem_y_r.sub hpy_memLp_r
      convert h using 1
      funext x
      simp [fy, swm1_P_eq_quad]
    have hfy_sq_int_r : Integrable (fun x => (fy x) ^ 2) (volume.restrict (ball y r)) :=
      MemLp.integrable_sq hfy_memLp_r
    -- MemLp on ball y' r
    have hmem_y'_r : MemLp u 2 (volume.restrict (ball y' r)) :=
      (hmem y' hy').mono_measure
        (Measure.restrict_mono (ball_subset_ball (by linarith : r ≤ r₀)) le_rfl)
    have hpy'_memLp_r : MemLp (fun x => swm1_quad (a y') (L y') (Q y') (x - y')) 2
        (volume.restrict (ball y' r)) := swm1_quad_memLp_ball (a y') (L y') (Q y') y' hrpos
    have hfy'_memLp_r : MemLp fy' 2 (volume.restrict (ball y' r)) := by
      have h := hmem_y'_r.sub hpy'_memLp_r
      convert h using 1
      funext x
      simp [fy', swm1_P_eq_quad]
    have hfy'_sq_int_r : Integrable (fun x => (fy' x) ^ 2) (volume.restrict (ball y' r)) :=
      MemLp.integrable_sq hfy'_memLp_r
    -- integral bounds on large balls
    have hint_eq_scaled (f : EuclideanSpace ℝ (Fin d) → ℝ) :
        ∫ x in ball y r, f x ^ 2 = r ^ d * scaledNormSq f (ball y r) r := by
      unfold scaledNormSq
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hrpos.ne'), one_mul]
    have hint_eq_scaled_y' (f : EuclideanSpace ℝ (Fin d) → ℝ) :
        ∫ x in ball y' r, f x ^ 2 = r ^ d * scaledNormSq f (ball y' r) r := by
      unfold scaledNormSq
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hrpos.ne'), one_mul]
    have hfy_scaled_le : scaledNormSq fy (ball y r) r ≤ (A * r ^ (2 + α)) ^ 2 :=
      (Real.sqrt_le_iff.mp (hexp y hy r hrpos hrle)).2
    have hfy'_scaled_le : scaledNormSq fy' (ball y' r) r ≤ (A * r ^ (2 + α)) ^ 2 :=
      (Real.sqrt_le_iff.mp (hexp y' hy' r hrpos hrle)).2
    have hfy_int_r : ∫ x in ball y r, (fy x) ^ 2 ≤ r ^ d * (A * r ^ (2 + α)) ^ 2 := by
      rw [hint_eq_scaled]
      exact mul_le_mul_of_nonneg_left hfy_scaled_le (pow_nonneg hrpos.le d)
    have hfy'_int_r : ∫ x in ball y' r, (fy' x) ^ 2 ≤ r ^ d * (A * r ^ (2 + α)) ^ 2 := by
      rw [hint_eq_scaled_y']
      exact mul_le_mul_of_nonneg_left hfy'_scaled_le (pow_nonneg hrpos.le d)
    -- inclusions of balls
    have hball_yy' : ball y δ ⊆ ball y' r := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have htri : ‖x - y'‖ ≤ ‖x - y‖ + ‖y - y'‖ := by
        have htmp : x - y' = (x - y) + (y - y') := by abel
        rw [htmp]
        exact norm_add_le _ _
      have hδ : δ = ‖y - y'‖ := hδdef
      have hr : r = 2 * δ := hrdef
      linarith
    have hball_yr : ball y δ ⊆ ball y r := ball_subset_ball (by linarith)
    have hball_yδ_r₀ : ball y δ ⊆ ball y r₀ := hball_yr.trans (ball_subset_ball hrle)
    have hball_y'δ_r₀ : ball y δ ⊆ ball y' r₀ := hball_yy'.trans (ball_subset_ball hrle)
    -- MemLp on small ball
    have hmem_y_δ : MemLp u 2 (volume.restrict (ball y δ)) :=
      (hmem y hy).mono_measure (Measure.restrict_mono hball_yδ_r₀ le_rfl)
    have hpy_memLp_δ : MemLp (fun x => swm1_quad (a y) (L y) (Q y) (x - y)) 2
        (volume.restrict (ball y δ)) := swm1_quad_memLp_ball (a y) (L y) (Q y) y hδpos
    have hfy_memLp_δ : MemLp fy 2 (volume.restrict (ball y δ)) := by
      have h := hmem_y_δ.sub hpy_memLp_δ
      convert h using 1
      funext x
      simp [fy, swm1_P_eq_quad]
    have hmem_y'_δ : MemLp u 2 (volume.restrict (ball y δ)) :=
      (hmem y' hy').mono_measure (Measure.restrict_mono hball_y'δ_r₀ le_rfl)
    have hpy'_memLp_δ : MemLp (fun x => swm1_quad (a y') (L y') (Q y') (x - y')) 2
        (volume.restrict (ball y δ)) :=
      (swm1_quad_memLp_ball (a y') (L y') (Q y') y' hrpos).mono_measure
        (Measure.restrict_mono hball_yy' le_rfl)
    have hfy'_memLp_δ : MemLp fy' 2 (volume.restrict (ball y δ)) := by
      have h := hmem_y'_δ.sub hpy'_memLp_δ
      convert h using 1
      funext x
      simp [fy', swm1_P_eq_quad]
    have hfy_sq_int_δ : Integrable (fun x => (fy x) ^ 2) (volume.restrict (ball y δ)) :=
      MemLp.integrable_sq hfy_memLp_δ
    have hfy'_sq_int_δ : Integrable (fun x => (fy' x) ^ 2) (volume.restrict (ball y δ)) :=
      MemLp.integrable_sq hfy'_memLp_δ
    -- difference function
    set Δfun : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => swm1_P a L Q y x - swm1_P a L Q y' x with hΔfundef
    have hΔ_eq : ∀ x, Δfun x = fy' x - fy x := by
      intro x
      simp [Δfun, fy, fy']
    have hΔ_memLp_δ : MemLp Δfun 2 (volume.restrict (ball y δ)) := by
      have h := hfy'_memLp_δ.sub hfy_memLp_δ
      have hfun : fy' - fy = Δfun := by
        funext x
        simp [hΔ_eq x]
      rw [hfun] at h
      exact h
    have hΔ_sq_int_δ : Integrable (fun x => (Δfun x) ^ 2)
        (volume.restrict (ball y δ)) := MemLp.integrable_sq hΔ_memLp_δ
    have hR_int_δ : Integrable (fun x => 2 * (fy x) ^ 2 + 2 * (fy' x) ^ 2)
        (volume.restrict (ball y δ)) :=
      (hfy_sq_int_δ.const_mul 2).add (hfy'_sq_int_δ.const_mul 2)
    have hpoint : ∀ x ∈ ball y δ,
        (Δfun x) ^ 2 ≤ 2 * (fy x) ^ 2 + 2 * (fy' x) ^ 2 := by
      intro x _
      rw [hΔ_eq x]
      have hsq := sq_nonneg (fy' x + fy x)
      nlinarith
    have hmono := setIntegral_mono_on (μ := volume) hΔ_sq_int_δ hR_int_δ
      measurableSet_ball hpoint
    have hR_eq : ∫ x in ball y δ, (2 * (fy x) ^ 2 + 2 * (fy' x) ^ 2) =
        2 * (∫ x in ball y δ, (fy x) ^ 2) + 2 * (∫ x in ball y δ, (fy' x) ^ 2) := by
      rw [integral_add (hfy_sq_int_δ.const_mul 2) (hfy'_sq_int_δ.const_mul 2),
        integral_const_mul, integral_const_mul]
    have hfy_δ_le : ∫ x in ball y δ, (fy x) ^ 2 ≤ r ^ d * (A * r ^ (2 + α)) ^ 2 := by
      refine (setIntegral_mono_set (μ := volume) hfy_sq_int_r ?_ ?_).trans hfy_int_r
      · exact ae_of_all _ fun x => sq_nonneg (fy x)
      · exact ae_of_all _ hball_yr
    have hfy'_δ_le : ∫ x in ball y δ, (fy' x) ^ 2 ≤ r ^ d * (A * r ^ (2 + α)) ^ 2 := by
      refine (setIntegral_mono_set (μ := volume) hfy'_sq_int_r ?_ ?_).trans hfy'_int_r
      · exact ae_of_all _ fun x => sq_nonneg (fy' x)
      · exact ae_of_all _ hball_yy'
    have hint_le : ∫ x in ball y δ, (Δfun x) ^ 2 ≤
        4 * r ^ d * (A * r ^ (2 + α)) ^ 2 := by
      rw [hR_eq] at hmono
      nlinarith [hmono, hfy_δ_le, hfy'_δ_le]
    have hΔ_scaled_le : scaledNormSq Δfun (ball y δ) δ ≤
        (δ ^ d)⁻¹ * (4 * r ^ d * (A * r ^ (2 + α)) ^ 2) := by
      unfold scaledNormSq
      exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (pow_nonneg hδpos.le d))
    have hscale' : Real.sqrt ((δ ^ d)⁻¹ * (4 * r ^ d * (A * r ^ (2 + α)) ^ 2)) ≤
        D * A * δ ^ (2 + α) := by
      have hsc := hscale A δ hA hδpos
      have hr2 : 2 * δ = r := hrdef.symm
      simpa [hr2] using hsc
    have hΔ_sqrt_le : Real.sqrt (scaledNormSq Δfun (ball y δ) δ) ≤
        D * A * δ ^ (2 + α) :=
      (Real.sqrt_le_sqrt hΔ_scaled_le).trans hscale'
    -- coefficients of the difference polynomial
    set cΔ : ℝ := a y - a y' - L y' (y - y') - Q y' (y - y') (y - y') / 2 with hcΔ
    set ℓΔ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      L y - L y' - Q y' (y - y') with hℓΔ
    set qΔ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      Q y - Q y' with hqΔ
    have hqΔ_sym : ∀ v w, qΔ v w = qΔ w v := by
      intro v w
      simp only [qΔ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
      rw [hsymQ y v w, hsymQ y' v w]
    have hΔ_fun_eq : Δfun = fun x => swm1_quad cΔ ℓΔ qΔ (x - y) := by
      funext x
      have hxy' : x - y' = (x - y) + (y - y') := by abel
      simp only [Δfun, swm1_P, cΔ, ℓΔ, qΔ, swm1_quad, hxy']
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, map_add,
        add_apply]
      rw [hsymQ y' (x - y) (y - y')]
      ring
    -- apply coefficient bound
    have hcoeff := swm1_quad_coeff_bound_ball hunit y hδpos cΔ ℓΔ qΔ hqΔ_sym
    rw [← hΔ_fun_eq] at hcoeff
    obtain ⟨hc_b, hℓ_b, hq_b⟩ := hcoeff
    refine ⟨?_, ?_, ?_⟩
    · refine hc_b.trans ?_
      calc K * Real.sqrt (scaledNormSq Δfun (ball y δ) δ)
          ≤ K * (D * A * δ ^ (2 + α)) := by
            gcongr
        _ = (K * D) * A * δ ^ (2 + α) := by ring
    · refine hℓ_b.trans ?_
      calc K * δ⁻¹ * Real.sqrt (scaledNormSq Δfun (ball y δ) δ)
          ≤ K * δ⁻¹ * (D * A * δ ^ (2 + α)) := by gcongr
        _ = (K * D) * A * δ ^ (1 + α) := by
            rw [show K * δ⁻¹ * (D * A * δ ^ (2 + α)) =
              K * D * A * (δ⁻¹ * δ ^ (2 + α)) by ring]
            rw [swm1_inv_mul_rpow hδpos]
    · refine hq_b.trans ?_
      calc K * (δ⁻¹) ^ 2 * Real.sqrt (scaledNormSq Δfun (ball y δ) δ)
          ≤ K * (δ⁻¹) ^ 2 * (D * A * δ ^ (2 + α)) := by gcongr
        _ = (K * D) * A * δ ^ α := by
            rw [show K * (δ⁻¹) ^ 2 * (D * A * δ ^ (2 + α)) =
              K * D * A * ((δ⁻¹) ^ 2 * δ ^ (2 + α)) by ring]
            rw [swm1_inv_sq_mul_rpow hδpos]

lemma swm1_rpow_one_add {t β : ℝ} (ht : 0 ≤ t) (hβ : 0 < β) :
    t ^ (1 + β) = t * t ^ β := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h, Real.zero_rpow (by linarith : (1 + β) ≠ 0),
      Real.zero_rpow (ne_of_gt hβ), mul_zero]
  · rw [Real.rpow_add h 1 β, Real.rpow_one]

lemma swm1_rpow_two_add {t α : ℝ} (ht : 0 ≤ t) (hα : 0 < α) :
    t ^ (2 + α) = t ^ (1 + α) * t := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h, Real.zero_rpow (by linarith : (2 + α) ≠ 0),
      Real.zero_rpow (by linarith : (1 + α) ≠ 0), zero_mul]
  · rw [show (2 + α : ℝ) = (1 + α) + 1 by ring, Real.rpow_add h (1 + α) 1,
      Real.rpow_one]

/-- If `‖f x‖ ≤ g x * ‖x - y‖` near `y` and `g x → 0`, then `f = o(x - y)`. -/
lemma swm1_isLittleO_of_tendsto_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y : E} {g : E → ℝ}
    (hg : Tendsto g (𝓝 y) (𝓝 0))
    (hg_nn : ∀ᶠ x in 𝓝 y, 0 ≤ g x)
    (h : ∀ᶠ x in 𝓝 y, ‖f x‖ ≤ g x * ‖x - y‖) :
    f =o[𝓝 y] fun x => x - y := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h, hg_nn, hg.eventually (Iio_mem_nhds hc)] with x hx hx_nn hx_lt
  calc ‖f x‖ ≤ g x * ‖x - y‖ := hx
    _ ≤ c * ‖x - y‖ := mul_le_mul_of_nonneg_right hx_lt.le (norm_nonneg _)

/-- If `‖f x‖ ≤ C * ‖x - y‖^(1+β)` near `y` and `β > 0`, then `f = o(x - y)`. -/
lemma swm1_isLittleO_of_bound_rpow {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {y : E} {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (h : ∀ᶠ x in 𝓝 y, ‖f x‖ ≤ C * ‖x - y‖ ^ (1 + β)) :
    f =o[𝓝 y] fun x => x - y := by
  have ht : Tendsto (fun x : E => ‖x - y‖) (𝓝 y) (𝓝 0) := tendsto_norm_sub_self y
  have hpow : Tendsto (fun x : E => ‖x - y‖ ^ β) (𝓝 y) (𝓝 0) :=
    ht.rpow_const_nhds_zero hβ
  have hmul : Tendsto (fun x : E => C * ‖x - y‖ ^ β) (𝓝 y) (𝓝 0) := by
    simpa using hpow.const_mul C
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h, hmul.eventually (Iio_mem_nhds hc)] with x hx hxsmall
  calc ‖f x‖ ≤ C * ‖x - y‖ ^ (1 + β) := hx
    _ = (C * ‖x - y‖ ^ β) * ‖x - y‖ := by
        rw [swm1_rpow_one_add (norm_nonneg _) hβ]
        ring
    _ ≤ c * ‖x - y‖ := mul_le_mul_of_nonneg_right hxsmall.le (norm_nonneg _)

lemma swm1_P_derivatives {d : ℕ} [NeZero d] {α : ℝ} {K D : ℝ}
    (hKpos : 0 < K) (hD : 0 < D)
    (hunit : ∀ (c : ℝ) (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      (∀ v w, q v w = q w v) →
      max (max |c| ‖ℓ‖) ‖q‖ ≤
        K * Real.sqrt (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          (swm1_quad c ℓ q z) ^ 2))
    (hscale : ∀ (A δ : ℝ), 0 ≤ A → 0 < δ →
      Real.sqrt ((δ ^ d)⁻¹ * (4 * (2 * δ) ^ d * (A * (2 * δ) ^ (2 + α)) ^ 2)) ≤
        D * A * δ ^ (2 + α))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u a : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {A r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₀ : 0 < r₀) (hA : 0 ≤ A) (hα0 : 0 < α)
    (hsymQ : ∀ y v w, Q y v w = Q y w v)
    (hmem : ∀ y ∈ Ω, MemLp u 2 (volume.restrict (ball y r₀)))
    (hexp : ∀ y ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      Real.sqrt (scaledNormSq (fun x => u x - swm1_P a L Q y x) (ball y r) r) ≤
        A * r ^ (2 + α)) :
    (∀ y ∈ Ω, HasFDerivAt a (L y) y ∧ HasFDerivAt L (Q y) y) ∧
      ∀ y ∈ Ω, ∀ y' ∈ Ω, ‖y - y'‖ ≤ r₀ / 2 →
        ‖Q y - Q y'‖ ≤ (K * D) * A * ‖y - y'‖ ^ α := by
  have hcomp : ∀ {y y' : EuclideanSpace ℝ (Fin d)}, y ∈ Ω → y' ∈ Ω →
      ‖y - y'‖ ≤ r₀ / 2 →
      |a y - a y' - L y' (y - y') - Q y' (y - y') (y - y') / 2| ≤
          (K * D) * A * ‖y - y'‖ ^ (2 + α) ∧
        ‖L y - L y' - Q y' (y - y')‖ ≤ (K * D) * A * ‖y - y'‖ ^ (1 + α) ∧
        ‖Q y - Q y'‖ ≤ (K * D) * A * ‖y - y'‖ ^ α := by
    intro y y' hy hy' hδle
    exact swm1_P_compare hKpos hunit hD hscale hΩ hr₀ hA hα0 hsymQ hmem hexp hy hy' hδle
  have hC0pos : 0 < K * D := mul_pos hKpos hD
  refine ⟨?_, ?_⟩
  · intro y hy
    refine ⟨?_, ?_⟩
    · -- differentiability of a at y
      have hg_tend : Tendsto
          (fun x : EuclideanSpace ℝ (Fin d) =>
            (K * D) * A * ‖x - y‖ ^ (1 + α) + (‖Q y‖ / 2) * ‖x - y‖)
          (𝓝 y) (𝓝 0) := by
        have ht : Tendsto (fun x : EuclideanSpace ℝ (Fin d) => ‖x - y‖) (𝓝 y) (𝓝 0) :=
          tendsto_norm_sub_self y
        have hpow : Tendsto (fun x : EuclideanSpace ℝ (Fin d) => ‖x - y‖ ^ (1 + α))
            (𝓝 y) (𝓝 0) := ht.rpow_const_nhds_zero (by linarith)
        have h1 := hpow.const_mul ((K * D) * A)
        have h2 := ht.const_mul (‖Q y‖ / 2)
        simpa using h1.add h2
      have hg_nn : ∀ᶠ x in 𝓝 y, 0 ≤ (K * D) * A * ‖x - y‖ ^ (1 + α) +
          (‖Q y‖ / 2) * ‖x - y‖ := by
        apply Eventually.of_forall
        intro x
        exact add_nonneg (mul_nonneg (mul_nonneg hC0pos.le hA)
          (Real.rpow_nonneg (norm_nonneg _) _))
          (mul_nonneg (by positivity) (norm_nonneg _))
      have hbound_ev : ∀ᶠ x in 𝓝 y,
          ‖a x - a y - L y (x - y)‖ ≤
            ((K * D) * A * ‖x - y‖ ^ (1 + α) + (‖Q y‖ / 2) * ‖x - y‖) * ‖x - y‖ := by
        filter_upwards [hΩ.mem_nhds hy, Metric.ball_mem_nhds y (half_pos hr₀)] with x hx hxin
        have hxle : ‖x - y‖ ≤ r₀ / 2 := by
          rw [mem_ball, dist_eq_norm] at hxin
          exact le_of_lt hxin
        have hc := (hcomp hx hy hxle).1
        set R : ℝ := a x - a y - L y (x - y) with hR
        set T : ℝ := Q y (x - y) (x - y) / 2 with hT
        have hcompR : |R - T| ≤ (K * D) * A * ‖x - y‖ ^ (2 + α) := by
          simpa [R, T] using hc
        have hT_bound : |T| ≤ (‖Q y‖ / 2) * ‖x - y‖ ^ 2 := by
          have hq1 : |Q y (x - y) (x - y)| ≤ ‖Q y‖ * ‖x - y‖ ^ 2 := by
            calc |Q y (x - y) (x - y)| = ‖Q y (x - y) (x - y)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖Q y (x - y)‖ * ‖x - y‖ := (Q y (x - y)).le_opNorm _
              _ ≤ (‖Q y‖ * ‖x - y‖) * ‖x - y‖ :=
                  mul_le_mul_of_nonneg_right ((Q y).le_opNorm _) (norm_nonneg _)
              _ = ‖Q y‖ * ‖x - y‖ ^ 2 := by ring
          have hq2 : |Q y (x - y) (x - y) / 2| = |Q y (x - y) (x - y)| / 2 := by
            calc |Q y (x - y) (x - y) / 2| = |Q y (x - y) (x - y)| / |(2 : ℝ)| := abs_div _ _
              _ = |Q y (x - y) (x - y)| / 2 := by rw [abs_of_pos (show (0:ℝ) < 2 by norm_num)]
          rw [show T = Q y (x - y) (x - y) / 2 from hT, hq2]
          nlinarith
        have htri : |R| ≤ |R - T| + |T| := by
          have := abs_add_le (R - T) T
          have hsum : (R - T) + T = R := by ring
          rwa [hsum] at this
        have hR_bound : |R| ≤ (K * D) * A * ‖x - y‖ ^ (2 + α) +
            (‖Q y‖ / 2) * ‖x - y‖ ^ 2 := by linarith
        have hfactor : (K * D) * A * ‖x - y‖ ^ (2 + α) +
              (‖Q y‖ / 2) * ‖x - y‖ ^ 2 =
            ((K * D) * A * ‖x - y‖ ^ (1 + α) + (‖Q y‖ / 2) * ‖x - y‖) * ‖x - y‖ := by
          rw [swm1_rpow_two_add (norm_nonneg _) hα0]
          have hsq : ‖x - y‖ ^ 2 = ‖x - y‖ * ‖x - y‖ := sq _
          rw [hsq]
          ring
        rw [Real.norm_eq_abs, ← hfactor]
        exact hR_bound
      exact hasFDerivAt_iff_isLittleO.mpr
        (swm1_isLittleO_of_tendsto_factor hg_tend hg_nn hbound_ev)
    · -- differentiability of L at y
      have hbound_ev : ∀ᶠ x in 𝓝 y,
          ‖L x - L y - Q y (x - y)‖ ≤ ((K * D) * A) * ‖x - y‖ ^ (1 + α) := by
        filter_upwards [hΩ.mem_nhds hy, Metric.ball_mem_nhds y (half_pos hr₀)] with x hx hxin
        have hxle : ‖x - y‖ ≤ r₀ / 2 := by
          rw [mem_ball, dist_eq_norm] at hxin
          exact le_of_lt hxin
        exact (hcomp hx hy hxle).2.1
      exact hasFDerivAt_iff_isLittleO.mpr
        (swm1_isLittleO_of_bound_rpow (f := fun x => L x - L y - Q y (x - y))
          (y := y) (C := (K * D) * A) (β := α) (mul_nonneg hC0pos.le hA) hα0 hbound_ev)
  · intro y hy y' hy' hδle
    exact (hcomp hy hy' hδle).2.2

lemma swm1_volume_real_ball {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have h1 := Measure.addHaar_real_closedBall (μ := volume) x hr
  rw [swm1_finrank_E] at h1
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball (μ := volume) x r]
  exact h1

lemma swm1_scaledNormSq_quad_center_le {d : ℕ} [NeZero d]
    (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    scaledNormSq (fun z => ℓ (z - x) + q (z - x) (z - x) / 2) (ball x r) r ≤
      (‖ℓ‖ + ‖q‖ / 2) ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * r ^ 2 := by
  set C : ℝ := ‖ℓ‖ + ‖q‖ / 2 with hC
  have hCnn : 0 ≤ C := add_nonneg (norm_nonneg _) (by positivity)
  have hCrnn : 0 ≤ C * r := mul_nonneg hCnn hr0.le
  set F : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z => ℓ (z - x) + q (z - x) (z - x) / 2 with hF
  have hF_mem : MemLp F 2 (volume.restrict (ball x r)) := by
    have h := swm1_quad_memLp_ball (0:ℝ) ℓ q x hr0
    convert h using 1
    funext z
    simp [F, swm1_quad]
  have hF_sq_int : Integrable (fun z => (F z) ^ 2) (volume.restrict (ball x r)) :=
    MemLp.integrable_sq hF_mem
  haveI : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hconst_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => (C * r) ^ 2)
      (volume.restrict (ball x r)) := integrable_const _
  have hpt : ∀ z ∈ ball x r, (F z) ^ 2 ≤ (C * r) ^ 2 := by
    intro z hz
    have hzr : ‖z - x‖ < r := by
      simpa [mem_ball, dist_eq_norm] using hz
    have hzle : ‖z - x‖ ≤ r := le_of_lt hzr
    have hℓ : |ℓ (z - x)| ≤ ‖ℓ‖ * r := by
      calc |ℓ (z - x)| = ‖ℓ (z - x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ℓ‖ * ‖z - x‖ := ℓ.le_opNorm _
        _ ≤ ‖ℓ‖ * r := mul_le_mul_of_nonneg_left hzle (norm_nonneg _)
    have hq1 : |q (z - x) (z - x)| ≤ ‖q‖ * r ^ 2 := by
      calc |q (z - x) (z - x)| = ‖q (z - x) (z - x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖q (z - x)‖ * ‖z - x‖ := (q (z - x)).le_opNorm _
        _ ≤ (‖q‖ * ‖z - x‖) * ‖z - x‖ :=
            mul_le_mul_of_nonneg_right (q.le_opNorm _) (norm_nonneg _)
        _ ≤ (‖q‖ * r) * r := by gcongr
        _ = ‖q‖ * r ^ 2 := by ring
    have hq2 : |q (z - x) (z - x) / 2| ≤ (‖q‖ / 2) * r ^ 2 := by
      have hdiv : |q (z - x) (z - x) / 2| = |q (z - x) (z - x)| / 2 := by
        calc |q (z - x) (z - x) / 2| = |q (z - x) (z - x)| / |(2 : ℝ)| := abs_div _ _
          _ = |q (z - x) (z - x)| / 2 := by rw [abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      rw [hdiv]
      nlinarith [abs_nonneg (q (z - x) (z - x))]
    have hq2' : (‖q‖ / 2) * r ^ 2 ≤ (‖q‖ / 2) * r := by
      have hr2 : r ^ 2 ≤ r := by nlinarith
      exact mul_le_mul_of_nonneg_left hr2 (by positivity)
    have hF_abs : |F z| ≤ C * r := by
      have htri := abs_add_le (ℓ (z - x)) (q (z - x) (z - x) / 2)
      have h := le_trans htri (add_le_add hℓ hq2)
      have h2 := add_le_add_left hq2' (‖ℓ‖ * r)
      have h3 : ‖ℓ‖ * r + (‖q‖ / 2) * r = C * r := by
        simp [C]; ring
      linarith
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hF_abs 2
  have hint_le : ∫ z in ball x r, (F z) ^ 2 ≤ (C * r) ^ 2 * volume.real (ball x r) := by
    have hmono := setIntegral_mono_on (μ := volume) hF_sq_int hconst_int
      measurableSet_ball hpt
    calc ∫ z in ball x r, (F z) ^ 2 ≤ ∫ z in ball x r, (C * r) ^ 2 := hmono
      _ = (C * r) ^ 2 * volume.real (ball x r) := by
          rw [integral_const]
          simp [smul_eq_mul, mul_comm]
  have hV := swm1_volume_real_ball x hr0.le
  rw [hV] at hint_le
  unfold scaledNormSq
  calc (r ^ d)⁻¹ * ∫ z in ball x r, (F z) ^ 2
      ≤ (r ^ d)⁻¹ * ((C * r) ^ 2 * (r ^ d *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (pow_nonneg hr0.le d))
    _ = C ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * r ^ 2 := by
        have hrd : r ^ d ≠ 0 := pow_ne_zero d hr0.ne'
        field_simp [hrd]
    _ = (‖ℓ‖ + ‖q‖ / 2) ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * r ^ 2 := by
        rfl

lemma swm1_scaledNormSq_add_le {d : ℕ} [NeZero d] {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hf : MemLp f 2 (volume.restrict (ball x r)))
    (hg : MemLp g 2 (volume.restrict (ball x r))) :
    scaledNormSq (fun z => f z + g z) (ball x r) r ≤
      2 * scaledNormSq f (ball x r) r + 2 * scaledNormSq g (ball x r) r := by
  haveI : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hfg_mem : MemLp (fun z => f z + g z) 2 (volume.restrict (ball x r)) := by
    have h := hf.add hg
    convert h using 1
  have hf2 : Integrable (fun z => (f z) ^ 2) (volume.restrict (ball x r)) :=
    MemLp.integrable_sq hf
  have hg2 : Integrable (fun z => (g z) ^ 2) (volume.restrict (ball x r)) :=
    MemLp.integrable_sq hg
  have hfg2 : Integrable (fun z => (f z + g z) ^ 2) (volume.restrict (ball x r)) :=
    MemLp.integrable_sq hfg_mem
  have hR2 : Integrable (fun z => 2 * (f z) ^ 2 + 2 * (g z) ^ 2)
      (volume.restrict (ball x r)) := (hf2.const_mul 2).add (hg2.const_mul 2)
  have hpt : ∀ z ∈ ball x r, (f z + g z) ^ 2 ≤ 2 * (f z) ^ 2 + 2 * (g z) ^ 2 := by
    intro z _
    nlinarith [sq_nonneg (f z - g z), sq_nonneg (f z + g z)]
  have hmono := setIntegral_mono_on (μ := volume) hfg2 hR2 measurableSet_ball hpt
  have hR_eq : (∫ z in ball x r, (2 * (f z) ^ 2 + 2 * (g z) ^ 2)) =
      2 * (∫ z in ball x r, (f z) ^ 2) + 2 * (∫ z in ball x r, (g z) ^ 2) := by
    rw [integral_add (hf2.const_mul 2) (hg2.const_mul 2), integral_const_mul, integral_const_mul]
  rw [hR_eq] at hmono
  have hmono' : (∫ z in ball x r, (f z + g z) ^ 2) ≤
      2 * (∫ z in ball x r, (f z) ^ 2) + 2 * (∫ z in ball x r, (g z) ^ 2) := hmono
  unfold scaledNormSq
  calc (r ^ d)⁻¹ * (∫ z in ball x r, (f z + g z) ^ 2)
      ≤ (r ^ d)⁻¹ * (2 * (∫ z in ball x r, (f z) ^ 2) +
          2 * (∫ z in ball x r, (g z) ^ 2)) :=
        mul_le_mul_of_nonneg_left hmono' (inv_nonneg.mpr (pow_nonneg hr.le d))
    _ = 2 * ((r ^ d)⁻¹ * (∫ z in ball x r, (f z) ^ 2)) +
          2 * ((r ^ d)⁻¹ * (∫ z in ball x r, (g z) ^ 2)) := by
        rw [mul_add, mul_left_comm ((r ^ d)⁻¹) (2 : ℝ),
          mul_left_comm ((r ^ d)⁻¹) (2 : ℝ)]

lemma swm1_scaledNormSq_sub_a_tendsto_zero {d : ℕ} [NeZero d] {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u a : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {A r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₀ : 0 < r₀) (hA : 0 ≤ A) (hα0 : 0 < α)
    (hmem : ∀ y ∈ Ω, MemLp u 2 (volume.restrict (ball y r₀)))
    (hexp : ∀ y ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      Real.sqrt (scaledNormSq (fun x => u x - swm1_P a L Q y x) (ball y r) r) ≤
        A * r ^ (2 + α))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    Tendsto (fun r : ℝ => scaledNormSq (fun z => u z - a x) (ball x r) r)
      (𝓝[>] 0) (𝓝 0) := by
  set R : ℝ := min r₀ 1 with hRdef
  have hRpos : 0 < R := lt_min hr₀ one_pos
  set B : ℝ := ‖L x‖ + ‖Q x‖ / 2 with hBdef
  set V : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hVdef
  set g : ℝ → ℝ := fun r => 2 * (A * r ^ (2 + α)) ^ 2 + 2 * B ^ 2 * V * r ^ 2 with hgdef
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ht1 : Tendsto (fun r : ℝ => r ^ (2 + α)) (𝓝[>] 0) (𝓝 0) :=
      ht.rpow_const_nhds_zero (by linarith)
    have ht2 : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h := ht.rpow_const_nhds_zero (show (0 : ℝ) < 2 by norm_num)
      simpa [Real.rpow_two] using h
    have hA1 : Tendsto (fun r : ℝ => A * r ^ (2 + α)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ht1.const_mul A
    have hfirst : Tendsto (fun r : ℝ => (A * r ^ (2 + α)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h := hA1.mul hA1
      simpa [sq] using h
    have hsecond : Tendsto (fun r : ℝ => 2 * B ^ 2 * V * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ht2.const_mul (2 * B ^ 2 * V)
    have h := (hfirst.const_mul 2).add hsecond
    simpa [g] using h
  refine squeeze_zero' ?_ ?_ hg_tend
  · filter_upwards [Ioc_mem_nhdsGT hRpos] with r hr
    exact swm1_scaledNormSq_nonneg hr.1
  · filter_upwards [Ioc_mem_nhdsGT hRpos] with r hr
    have hr0 : 0 < r := hr.1
    have hrR : r ≤ R := hr.2
    have hr₀ : r ≤ r₀ := le_trans hrR (min_le_left _ _)
    have hr1 : r ≤ 1 := le_trans hrR (min_le_right _ _)
    -- first term
    set F : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z => u z - swm1_P a L Q x z with hFdef
    set G : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z => swm1_P a L Q x z - a x with hGdef
    have hmem_x_r : MemLp u 2 (volume.restrict (ball x r)) :=
      (hmem x hx).mono_measure (Measure.restrict_mono (ball_subset_ball hr₀) le_rfl)
    have hP_mem : MemLp (fun z => swm1_quad (a x) (L x) (Q x) (z - x)) 2
        (volume.restrict (ball x r)) := swm1_quad_memLp_ball (a x) (L x) (Q x) x hr0
    have hF_mem : MemLp F 2 (volume.restrict (ball x r)) := by
      have h := hmem_x_r.sub hP_mem
      convert h using 1
      funext z
      simp [F, swm1_P_eq_quad]
    have hG_eq : G = fun z => swm1_quad (0 : ℝ) (L x) (Q x) (z - x) := by
      funext z
      simp [G, swm1_P, swm1_quad]
      ring
    have hG_mem : MemLp G 2 (volume.restrict (ball x r)) := by
      rw [hG_eq]
      exact swm1_quad_memLp_ball (0:ℝ) (L x) (Q x) x hr0
    have hadd := swm1_scaledNormSq_add_le hr0 hF_mem hG_mem
    have hsum_eq : (fun z => F z + G z) = fun z => u z - a x := by
      funext z
      simp [F, G]
    have hF_scaled_le : scaledNormSq F (ball x r) r ≤ (A * r ^ (2 + α)) ^ 2 := by
      have h := hexp x hx r hr0 hr₀
      have hsqrt : Real.sqrt (scaledNormSq F (ball x r) r) ≤ A * r ^ (2 + α) := by
        simpa [F] using h
      exact (Real.sqrt_le_iff.mp hsqrt).2
    have hG_scaled_le : scaledNormSq G (ball x r) r ≤ B ^ 2 * V * r ^ 2 := by
      have h := swm1_scaledNormSq_quad_center_le (L x) (Q x) x hr0 hr1
      have hGeq2 : G = fun z => L x (z - x) + Q x (z - x) (z - x) / 2 := by
        funext z
        simp [G, swm1_P]
        ring
      rw [hGeq2]
      simpa [B, V] using h
    have h2sum : 2 * scaledNormSq F (ball x r) r + 2 * scaledNormSq G (ball x r) r ≤
        2 * (A * r ^ (2 + α)) ^ 2 + 2 * (B ^ 2 * V * r ^ 2) := by
      nlinarith [hF_scaled_le, hG_scaled_le]
    calc scaledNormSq (fun z => u z - a x) (ball x r) r
        = scaledNormSq (fun z => F z + G z) (ball x r) r := by rw [hsum_eq]
      _ ≤ 2 * scaledNormSq F (ball x r) r + 2 * scaledNormSq G (ball x r) r := hadd
      _ ≤ 2 * (A * r ^ (2 + α)) ^ 2 + 2 * (B ^ 2 * V * r ^ 2) := h2sum
      _ = g r := by simp [g]; ring

lemma swm1_closedBall_ae_eq_ball {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : r ≠ 0) :
    closedBall x r =ᵐ[volume] ball x r := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · have h : closedBall x r \ ball x r = sphere x r := closedBall_sdiff_ball
    rw [h]
    exact Measure.addHaar_sphere_of_ne_zero volume x hr
  · have h : ball x r \ closedBall x r = ∅ := Set.diff_eq_empty.mpr ball_subset_closedBall
    rw [h]
    simp

lemma swm1_setAverage_sq_ball_eq {d : ℕ} [NeZero d] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (⨍ y in ball x r, (f y) ^ 2 ∂volume) =
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        scaledNormSq f (ball x r) r := by
  rw [setAverage_eq]
  simp only [smul_eq_mul]
  have hV := swm1_volume_real_ball x hr.le
  have hrd : r ^ d ≠ 0 := pow_ne_zero d hr.ne'
  have hVpos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos
      (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
      measure_ball_lt_top.ne
  have hint_eq : (∫ y in ball x r, (f y) ^ 2) = r ^ d * scaledNormSq f (ball x r) r := by
    unfold scaledNormSq
    rw [← mul_assoc, mul_inv_cancel₀ hrd, one_mul]
  rw [hint_eq, hV]
  field_simp [hrd, hVpos.ne']

lemma swm1_setAverage_abs_le_sqrt_sq {d : ℕ} [NeZero d]
    {s : Set (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure (volume.restrict s)]
    (hmpos : 0 < volume.real s)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IntegrableOn f s volume)
    (hf2 : IntegrableOn (fun x => (f x) ^ 2) s volume) :
    (⨍ x in s, |f x| ∂volume) ≤ Real.sqrt (⨍ x in s, (f x) ^ 2 ∂volume) := by
  set μs : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict s with hμs
  set m : ℝ := volume.real s with hm
  set I : ℝ := ∫ x in s, |f x| with hI
  set J : ℝ := ∫ x in s, (f x) ^ 2 with hJ
  have hI_nonneg : 0 ≤ I := integral_nonneg fun x => abs_nonneg _
  have hJ_nonneg : 0 ≤ J := integral_nonneg fun x => sq_nonneg _
  have hm_nonneg : 0 ≤ m := by
    rw [hm, Measure.real_def]
    exact ENNReal.toReal_nonneg
  -- Hölder on `μs = volume.restrict s`
  have hf_abs_mem : MemLp (fun x => |f x|) 2 μs := by
    rw [memLp_two_iff_integrable_sq hf.abs.aestronglyMeasurable]
    have hsq : (fun x => |f x| ^ 2) = fun x => f x ^ 2 := by
      funext x; rw [sq_abs]
    rw [hsq]
    exact hf2
  have h1_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) 2 μs := by
    refine MemLp.of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ => ?_)
    simp
  have hpq : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μs) (p := 2) (q := 2) hpq
    (f := fun x => |f x|) (g := fun _ => (1 : ℝ))
    (ae_of_all _ fun x => abs_nonneg (f x)) (ae_of_all _ fun _ => by norm_num)
    (by simpa using hf_abs_mem) (by simpa using h1_mem)
  -- simplify `hcs`
  have hcs' : I ≤ Real.sqrt J * Real.sqrt m := by
    have hleft : (∫ x, |f x| * (1 : ℝ) ∂μs) = I := by
      simp [I, μs]
    have hright1 : (∫ x, |f x| ^ (2 : ℝ) ∂μs) = J := by
      simp [J, μs, Real.rpow_two, sq_abs]
    have hright2 : (∫ x, (1 : ℝ) ^ (2 : ℝ) ∂μs) = m := by
      rw [show (∫ x, (1 : ℝ) ^ (2 : ℝ) ∂μs) = ∫ x, (1 : ℝ) ∂μs by
        congr 1; funext x; norm_num]
      rw [integral_const, smul_eq_mul]
      have hru : (volume.restrict s).real Set.univ = m := by
        rw [hm, Measure.real_def, Measure.real_def]
        congr 1
        rw [Measure.restrict_apply MeasurableSet.univ]
        simp
      rw [hru, mul_one]
    rw [hleft, hright1, hright2] at hcs
    rw [← Real.sqrt_eq_rpow J, ← Real.sqrt_eq_rpow m] at hcs
    exact hcs
  have hsqrt_mul : Real.sqrt J * Real.sqrt m = Real.sqrt (J * m) := by
    rw [Real.sqrt_mul hJ_nonneg m]
  have hI_le_sqrt : I ≤ Real.sqrt (J * m) := by
    rw [← hsqrt_mul]
    exact hcs'
  have hI_sq : I ^ 2 ≤ J * m := by
    calc I ^ 2 ≤ (Real.sqrt (J * m)) ^ 2 :=
          pow_le_pow_left₀ hI_nonneg hI_le_sqrt 2
      _ = J * m := Real.sq_sqrt (mul_nonneg hJ_nonneg hm_nonneg)
  -- conclusion: averages
  rw [setAverage_eq, setAverage_eq]
  simp only [smul_eq_mul]
  have h_avg_eq : (m⁻¹ * I) = (volume.real s)⁻¹ * I := by rw [hm]
  have h_avg_sq_eq : (m⁻¹ * J) = (volume.real s)⁻¹ * J := by rw [hm]
  -- replace m⁻¹ by (volume.real s)⁻¹ via hm
  change (volume.real s)⁻¹ * I ≤ Real.sqrt ((volume.real s)⁻¹ * J)
  have hmpos' : 0 < volume.real s := hmpos
  have hsq_goal : ((volume.real s)⁻¹ * I) ^ 2 ≤ (volume.real s)⁻¹ * J := by
    have hkey : ((volume.real s)⁻¹) ^ 2 * (J * m) = (volume.real s)⁻¹ * J := by
      rw [hm]
      field_simp [hmpos'.ne']
    calc ((volume.real s)⁻¹ * I) ^ 2 = ((volume.real s)⁻¹) ^ 2 * I ^ 2 := by ring
      _ ≤ ((volume.real s)⁻¹) ^ 2 * (J * m) :=
          mul_le_mul_of_nonneg_left hI_sq (sq_nonneg _)
      _ = (volume.real s)⁻¹ * J := hkey
  have hL_nonneg : 0 ≤ (volume.real s)⁻¹ * I :=
    mul_nonneg (inv_nonneg.mpr hmpos'.le) hI_nonneg
  calc (volume.real s)⁻¹ * I = Real.sqrt (((volume.real s)⁻¹ * I) ^ 2) :=
        (Real.sqrt_sq hL_nonneg).symm
    _ ≤ Real.sqrt ((volume.real s)⁻¹ * J) := Real.sqrt_le_sqrt hsq_goal

lemma swm1_closedBall_average_tendsto_zero {d : ℕ} [NeZero d] {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u a : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {A r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₀ : 0 < r₀) (hA : 0 ≤ A) (hα0 : 0 < α)
    (hmem : ∀ y ∈ Ω, MemLp u 2 (volume.restrict (ball y r₀)))
    (hexp : ∀ y ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      Real.sqrt (scaledNormSq (fun x => u x - swm1_P a L Q y x) (ball y r) r) ≤
        A * r ^ (2 + α))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    Tendsto (fun r : ℝ =>
      ⨍ y in closedBall x r, ‖Ω.indicator u y - a x‖ ∂volume) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hΩ x hx
  set R : ℝ := min (min r₀ 1) ε with hRdef
  have hRpos : 0 < R := lt_min (lt_min hr₀ one_pos) hεpos
  set V : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hVdef
  have hVpos : 0 < V := by
    rw [hVdef, Measure.real_def]
    exact ENNReal.toReal_pos
      (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
      measure_ball_lt_top.ne
  have hmass_pos : ∀ r : ℝ, 0 < r → 0 < volume.real (closedBall x r) := by
    intro r hr
    haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    rw [Measure.addHaar_real_closedBall_eq_addHaar_real_ball (μ := volume) x r]
    rw [swm1_volume_real_ball x hr.le]
    exact mul_pos (pow_pos hr d) hVpos
  have hmass_fin : ∀ r : ℝ, volume.real (closedBall x r) ≠ 0 → True := fun _ _ => trivial
  -- limit of the squared average
  have hscaled : Tendsto (fun r : ℝ => scaledNormSq (fun z => u z - a x) (ball x r) r)
      (𝓝[>] 0) (𝓝 0) :=
    swm1_scaledNormSq_sub_a_tendsto_zero hΩ hr₀ hA hα0 hmem hexp hx
  have hlim_sq : Tendsto (fun r : ℝ =>
      ⨍ y in closedBall x r, (Ω.indicator u y - a x) ^ 2 ∂volume) (𝓝[>] 0) (𝓝 0) := by
    have hlim_mul : Tendsto (fun r : ℝ => V⁻¹ *
        scaledNormSq (fun z => u z - a x) (ball x r) r) (𝓝[>] 0) (𝓝 0) := by
      have h := hscaled.const_mul V⁻¹
      simpa using h
    refine hlim_mul.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hRpos] with r hr
    have hr0 : 0 < r := hr.1
    have hrR : r < R := hr.2
    have hr₀ : r ≤ r₀ := le_trans hrR.le (le_trans (min_le_left _ _) (min_le_left _ _))
    have hrε : r < ε := lt_of_lt_of_le hrR (min_le_right _ _)
    have hclosed_subset : closedBall x r ⊆ Ω := by
      intro z hz
      have hz' : dist z x ≤ r := by simpa [mem_closedBall] using hz
      exact hεsub (by rw [mem_ball]; linarith)
    have hcongr_fun : ∀ᵐ y ∂volume, y ∈ closedBall x r →
        (Ω.indicator u y - a x) ^ 2 = (u y - a x) ^ 2 := by
      refine Eventually.of_forall ?_
      intro y hy
      rw [Set.indicator_of_mem (hclosed_subset hy)]
    rw [setAverage_congr_fun measurableSet_closedBall hcongr_fun]
    rw [setAverage_congr (μ := volume) (swm1_closedBall_ae_eq_ball x hr0.ne')]
    rw [swm1_setAverage_sq_ball_eq x hr0]
  -- absolute average bounded by sqrt of squared average
  have hsqrt_lim : Tendsto (fun r : ℝ =>
      Real.sqrt (⨍ y in closedBall x r, (Ω.indicator u y - a x) ^ 2 ∂volume))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hlim_sq.sqrt
  refine squeeze_zero' ?_ ?_ hsqrt_lim
  · -- nonnegativity
    apply Eventually.of_forall
    intro r
    rw [setAverage_eq]
    simp only [smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr ?_) (integral_nonneg fun y => norm_nonneg _)
    rw [Measure.real_def]
    exact ENNReal.toReal_nonneg
  · filter_upwards [Ioo_mem_nhdsGT hRpos] with r hr
    have hr0 : 0 < r := hr.1
    have hrR : r < R := hr.2
    have hr₀ : r ≤ r₀ := le_trans hrR.le (le_trans (min_le_left _ _) (min_le_left _ _))
    have hr1 : r ≤ 1 := le_trans hrR.le (le_trans (min_le_left _ _) (min_le_right _ _))
    have hrε : r < ε := lt_of_lt_of_le hrR (min_le_right _ _)
    have hclosed_subset : closedBall x r ⊆ Ω := by
      intro z hz
      have hz' : dist z x ≤ r := by simpa [mem_closedBall] using hz
      exact hεsub (by rw [mem_ball]; linarith)
    haveI : IsFiniteMeasure (volume.restrict (closedBall x r)) :=
      isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    haveI : IsFiniteMeasure (volume.restrict (ball x r)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hmem_x_r : MemLp u 2 (volume.restrict (ball x r)) :=
      (hmem x hx).mono_measure (Measure.restrict_mono (ball_subset_ball hr₀) le_rfl)
    have hconst_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin d) => a x) 2
        (volume.restrict (ball x r)) := by
      refine MemLp.of_bound aestronglyMeasurable_const |a x| (ae_of_all _ fun _ => ?_)
      simpa using le_rfl
    have hdiff_mem_ball : MemLp (fun y => u y - a x) 2 (volume.restrict (ball x r)) := by
      have h := hmem_x_r.sub hconst_mem
      convert h using 1
    have hdiff_int_ball : Integrable (fun y => u y - a x) (volume.restrict (ball x r)) :=
      hdiff_mem_ball.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hdiff_sq_int_ball : Integrable (fun y => (u y - a x) ^ 2)
        (volume.restrict (ball x r)) := MemLp.integrable_sq hdiff_mem_ball
    have hset_meas : closedBall x r =ᵐ[volume] ball x r :=
      swm1_closedBall_ae_eq_ball x hr0.ne'
    have hmeas_eq_meas : volume.restrict (closedBall x r) = volume.restrict (ball x r) :=
      Measure.restrict_congr_set hset_meas
    have hdiff_sq_int_closed : Integrable (fun y => (u y - a x) ^ 2)
        (volume.restrict (closedBall x r)) := by
      rw [hmeas_eq_meas]; exact hdiff_sq_int_ball
    have hdiff_int_closed : Integrable (fun y => u y - a x)
        (volume.restrict (closedBall x r)) := by
      rw [hmeas_eq_meas]; exact hdiff_int_ball
    have hfun_ind : (fun y => Ω.indicator u y - a x) =ᵐ[volume.restrict (closedBall x r)]
        (fun y => u y - a x) := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
      rw [Set.indicator_of_mem (hclosed_subset hy)]
    have hf_int : Integrable (fun y => Ω.indicator u y - a x)
        (volume.restrict (closedBall x r)) :=
      hdiff_int_closed.congr hfun_ind.symm
    have hf2_int : Integrable (fun y => (Ω.indicator u y - a x) ^ 2)
        (volume.restrict (closedBall x r)) := by
      have hfun2 : (fun y => (Ω.indicator u y - a x) ^ 2) =ᵐ[volume.restrict (closedBall x r)]
          (fun y => (u y - a x) ^ 2) := by
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
        rw [Set.indicator_of_mem (hclosed_subset hy)]
      exact hdiff_sq_int_closed.congr hfun2.symm
    have hle := swm1_setAverage_abs_le_sqrt_sq (s := closedBall x r)
      (hmass_pos r hr0) hf_int hf2_int
    simpa [Real.norm_eq_abs] using hle


lemma swm1_setAverage_mono {s : Set 𝔼} {f g : 𝔼 → ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume)
    (h : f ≤ᵐ[volume.restrict s] g) :
    (⨍ x in s, f x) ≤ ⨍ x in s, g x := by
  simp only [setAverage_eq, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hf hg h)
    (inv_nonneg.mpr measureReal_nonneg)

lemma swm1_setAverage_add {s : Set 𝔼} {f g : 𝔼 → ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) :
    (⨍ x in s, (f x + g x)) = (⨍ x in s, f x) + ⨍ x in s, g x := by
  simp only [setAverage_eq, smul_eq_mul, integral_add hf hg, mul_add]

lemma swm1_norm_sub_le_setAverage_add_closedBall (f g : 𝔼 → ℝ) (y : 𝔼) {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (closedBall y r) volume) :
    ‖f y - g y‖ ≤ (⨍ x in closedBall y r, ‖f x - f y‖) + ⨍ x in closedBall y r, ‖f x - g y‖ := by
  have hμfin : volume (closedBall y r) ≠ (∞ : ℝ≥0∞) := measure_closedBall_lt_top.ne
  have hconst : IntegrableOn (fun _ : 𝔼 => ‖f y - g y‖) (closedBall y r) volume :=
    integrableOn_const (C := ‖f y - g y‖) hμfin enorm_ne_top
  have hconst_f : IntegrableOn (fun _ : 𝔼 => f y) (closedBall y r) volume :=
    integrableOn_const (C := f y) hμfin enorm_ne_top
  have hconst_g : IntegrableOn (fun _ : 𝔼 => g y) (closedBall y r) volume :=
    integrableOn_const (C := g y) hμfin enorm_ne_top
  have h1 : IntegrableOn (fun x => ‖f x - f y‖) (closedBall y r) volume :=
    (hf.sub hconst_f).norm
  have h2 : IntegrableOn (fun x => ‖f x - g y‖) (closedBall y r) volume :=
    (hf.sub hconst_g).norm
  rw [← setAverage_const (measure_closedBall_pos volume y hr).ne' measure_closedBall_lt_top.ne
    (‖f y - g y‖)]
  calc
    (⨍ _x in closedBall y r, ‖f y - g y‖) ≤
        ⨍ x in closedBall y r, (‖f x - f y‖ + ‖f x - g y‖) := by
      apply swm1_setAverage_mono hconst (h1.add h2)
      filter_upwards with x
      calc
        ‖f y - g y‖ ≤ ‖f y - f x‖ + ‖f x - g y‖ := by
          simpa only [dist_eq_norm] using dist_triangle (f y) (f x) (g y)
        _ = ‖f x - f y‖ + ‖f x - g y‖ := by rw [norm_sub_rev (f y) (f x)]
    _ = (⨍ x in closedBall y r, ‖f x - f y‖) + ⨍ x in closedBall y r, ‖f x - g y‖ :=
      swm1_setAverage_add h1 h2

lemma swm1_ae_eq_of_average_tendsto_zero {Ω : Set 𝔼} {u a : 𝔼 → ℝ} {r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₀ : 0 < r₀)
    (hmem : ∀ y ∈ Ω, MemLp u 2 (volume.restrict (ball y r₀)))
    (havg : ∀ x ∈ Ω, Tendsto (fun r : ℝ =>
      ⨍ y in closedBall x r, ‖Ω.indicator u y - a x‖ ∂volume) (𝓝[>] 0) (𝓝 0)) :
    u =ᵐ[volume.restrict Ω] a := by
  let f : 𝔼 → ℝ := Ω.indicator u
  have hf_li : LocallyIntegrable f volume := by
    intro x
    by_cases hx : ∃ y ∈ Ω, dist y x < r₀ / 4
    · obtain ⟨y, hyΩ, hyx⟩ := hx
      set δ : ℝ := r₀ / 2 with hδdef
      have hδpos : 0 < δ := half_pos hr₀
      refine ⟨ball x δ, Metric.ball_mem_nhds x hδpos, ?_⟩
      have hsub : ball x δ ⊆ ball y r₀ := by
        intro z hz
        rw [mem_ball, dist_eq_norm] at hz ⊢
        rw [dist_eq_norm] at hyx
        have htri : ‖z - y‖ ≤ ‖z - x‖ + ‖x - y‖ := by
          have htmp : z - y = (z - x) + (x - y) := by abel
          rw [htmp]
          exact norm_add_le _ _
        have hxy : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
        linarith
      have hmem_ball : MemLp u 2 (volume.restrict (ball x δ)) :=
        (hmem y hyΩ).mono_measure (Measure.restrict_mono hsub le_rfl)
      haveI : IsFiniteMeasure (volume.restrict (ball x δ)) :=
        isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      have hu_int : Integrable u (volume.restrict (ball x δ)) :=
        hmem_ball.integrable (by norm_num)
      have hf_int : Integrable f (volume.restrict (ball x δ)) := by
        simpa [f] using hu_int.indicator hΩ.measurableSet
      exact hf_int
    · push_neg at hx
      refine ⟨ball x (r₀ / 4), Metric.ball_mem_nhds x (by positivity), ?_⟩
      have hnot : ∀ z ∈ ball x (r₀ / 4), z ∉ Ω := by
        intro z hz hzΩ
        have hzlt : dist z x < r₀ / 4 := by simpa [mem_ball] using hz
        have hge : r₀ / 4 ≤ dist z x := hx z hzΩ
        linarith
      have hcongr : f =ᵐ[volume.restrict (ball x (r₀ / 4))] (fun _ => (0 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        simp only [f]
        rw [Set.indicator_of_notMem (hnot z hz)]
      exact (integrableOn_zero (μ := volume)).congr hcongr.symm
  let v : VitaliFamily (volume : Measure 𝔼) := Besicovitch.vitaliFamily volume
  have hld : ∀ᵐ x ∂(volume : Measure 𝔼), Tendsto (fun a : Set 𝔼 =>
      ⨍ y in a, ‖f y - f x‖ ∂volume) (v.filterAt x) (𝓝 0) :=
    VitaliFamily.ae_tendsto_average_norm_sub v hf_li
  show ∀ᵐ x ∂volume.restrict Ω, u x = a x
  rw [ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [hld] with x hld_x hx
  have hcomp_x : Tendsto (fun r : ℝ =>
      ⨍ y in closedBall x r, ‖f y - f x‖ ∂volume) (𝓝[>] 0) (𝓝 0) := by
    have h := hld_x.comp (Besicovitch.tendsto_filterAt volume x)
    simpa [Function.comp_def] using h
  have hsum_tend : Tendsto (fun r : ℝ =>
      (⨍ y in closedBall x r, ‖f y - f x‖ ∂volume) +
        (⨍ y in closedBall x r, ‖f y - a x‖ ∂volume)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hcomp_x.add (havg x hx)
  have hle_ev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ‖f x - a x‖ ≤ (⨍ y in closedBall x r, ‖f y - f x‖ ∂volume) +
        (⨍ y in closedBall x r, ‖f y - a x‖ ∂volume) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hf_int : IntegrableOn f (closedBall x r) volume :=
      hf_li.integrableOn_isCompact (isCompact_closedBall x r)
    exact swm1_norm_sub_le_setAverage_add_closedBall f a x hr hf_int
  have hzero : ‖f x - a x‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hsum_tend hle_ev
  have hdist_zero : ‖f x - a x‖ = 0 := le_antisymm hzero (norm_nonneg _)
  have hfx : f x = a x := sub_eq_zero.mp (norm_eq_zero.mp hdist_zero)
  simpa [f, Set.indicator_of_mem hx] using hfx

/-- `m1` version of `contDiffOn_of_expansion`, proved in this file. -/
theorem contDiffOn_of_expansion_m1 [NeZero d] {α : ℝ} (hα0 : 0 < α) :
    ∃ C : ℝ, ∀ (Ω : Set 𝔼) (u a : 𝔼 → ℝ) (L : 𝔼 → 𝔼 →L[ℝ] ℝ) (Q : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)
      (A r₀ : ℝ), IsOpen Ω → 0 < r₀ → 0 ≤ A → (∀ y v w, Q y v w = Q y w v) →
      (∀ y ∈ Ω, MemLp u 2 (volume.restrict (ball y r₀))) →
      (∀ y ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        √(scaledNormSq (fun x => u x - (a y + L y (x - y) + Q y (x - y) (x - y) / 2)) (ball y r) r) ≤
          A * r ^ (2 + α)) →
      u =ᵐ[volume.restrict Ω] a ∧ (∀ y ∈ Ω, HasFDerivAt a (L y) y ∧ HasFDerivAt L (Q y) y) ∧
      ∀ y ∈ Ω, ∀ y' ∈ Ω, ‖y - y'‖ ≤ r₀ / 2 → ‖Q y - Q y'‖ ≤ C * A * ‖y - y'‖ ^ α := by
  obtain ⟨K, hKpos, hunit⟩ := swm1_quad_coeff_bound_unit (d := d)
  obtain ⟨D, hDpos, hscale⟩ := swm1_scaling_bound d α
  refine ⟨K * D, ?_⟩
  intro Ω u a L Q A r₀ hΩ hr₀ hA hsym hmem hexp
  have hexp' : ∀ y ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      Real.sqrt (scaledNormSq (fun x => u x - swm1_P a L Q y x) (ball y r) r) ≤
        A * r ^ (2 + α) := by
    intro y hy r hr hr₀
    simpa [swm1_P] using hexp y hy r hr hr₀
  have hderiv := swm1_P_derivatives (d := d) hKpos hDpos hunit hscale hΩ hr₀ hA hα0 hsym hmem hexp'
  have havg : ∀ x ∈ Ω, Tendsto (fun r : ℝ =>
      ⨍ y in closedBall x r, ‖Ω.indicator u y - a x‖ ∂volume) (𝓝[>] 0) (𝓝 0) := by
    intro x hx
    exact swm1_closedBall_average_tendsto_zero (d := d) (x := x) hΩ hr₀ hA hα0 hmem hexp' hx
  have hae := swm1_ae_eq_of_average_tendsto_zero (d := d) hΩ hr₀ hmem havg
  exact ⟨hae, hderiv.1, hderiv.2⟩

end ExpansionHelpers

end

end ConicalKahler.Sobolev
