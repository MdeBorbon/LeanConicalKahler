module

public import ConicalKahler.Schauder.Statement

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The span of the explicit harmonic polynomials in `L²` of a ball of any radius. -/
def h2ToLpBall {β : κ → ConeAngle} (hβ : ∀ a, (β a).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d) (R : ℝ) :
    explicitH2 (ι := ι) β →ₗ[ℝ] Lp ℝ 2 (volume.restrict (ball (0 : 𝔼) R)) where
  toFun P := ((explicitH2_le_classicalHarmonic hβ P.2).memLp e isOpen_ball isBounded_ball).toLp _
  map_add' P Q := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp ((explicitH2_le_classicalHarmonic hβ (P + Q).2).memLp e
      isOpen_ball isBounded_ball), MemLp.coeFn_toLp ((explicitH2_le_classicalHarmonic hβ P.2).memLp
      e isOpen_ball isBounded_ball), MemLp.coeFn_toLp ((explicitH2_le_classicalHarmonic hβ
      Q.2).memLp e isOpen_ball isBounded_ball), Lp.coeFn_add (((explicitH2_le_classicalHarmonic hβ
      P.2).memLp e isOpen_ball isBounded_ball).toLp _) (((explicitH2_le_classicalHarmonic hβ
      Q.2).memLp e isOpen_ball isBounded_ball).toLp _)] with x h h₁ h₂ h₃
    rw [h, h₃, Pi.add_apply, h₁, h₂]
    rfl
  map_smul' r P := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp ((explicitH2_le_classicalHarmonic hβ (r • P).2).memLp e
      isOpen_ball isBounded_ball), MemLp.coeFn_toLp ((explicitH2_le_classicalHarmonic hβ P.2).memLp e
      isOpen_ball isBounded_ball), Lp.coeFn_smul r (((explicitH2_le_classicalHarmonic hβ
      P.2).memLp e isOpen_ball isBounded_ball).toLp _)] with x h h₁ h₂
    rw [h, RingHom.id_apply, h₂, Pi.smul_apply, h₁]
    rfl

theorem h2ToLpBall_ae {β : κ → ConeAngle} (hβ : ∀ a, (β a).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d) (R : ℝ) (P : explicitH2 (ι := ι) β) :
    (h2ToLpBall hβ e R P : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) R)]
      fun x => (P : RealConeModel κ ι → ℝ) ((coordIso e).symm x) :=
  MemLp.coeFn_toLp ((explicitH2_le_classicalHarmonic hβ P.2).memLp e isOpen_ball isBounded_ball)

/-- Orthogonal projection onto the explicit harmonic polynomials on `B_R`, with decay. -/
theorem cone_vertex_decay_ball_raw (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) {R : ℝ} (hR : 0 < R)
    {h : L2Pair volume (ball (0 : 𝔼) R)} (hh : (coneCoeff β e).IsWeakSolution 0 h) :
    ∃ P ∈ explicitH2 β,
      (∫ x in ball (0 : 𝔼) R, P ((coordIso e).symm x) ^ 2 ≤
        ∫ x in ball (0 : 𝔼) R, h.fst x ^ 2) ∧
      (∫ x in ball (0 : 𝔼) R, (h.fst x - P ((coordIso e).symm x)) ^ 2 ≤
        ∫ x in ball (0 : 𝔼) R, h.fst x ^ 2) ∧
      ∀ r : ℝ, 0 < r → r ≤ R →
        ∫ x in ball (0 : 𝔼) r, (h.fst x - P ((coordIso e).symm x)) ^ 2 ≤
          (r / R) ^ (2 * (2 + μ) + d) * ∫ x in ball (0 : 𝔼) R, h.fst x ^ 2 := by
  have hβ' : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  set K := LinearMap.range (h2ToLpBall (ι := ι) hβ' e R)
  have : FiniteDimensional ℝ K := LinearMap.finiteDimensional_range _
  have : CompleteSpace K := FiniteDimensional.complete ℝ K
  set p := K.starProjection h.fst
  obtain ⟨P', hP'⟩ := LinearMap.mem_range.mp (K.starProjection_apply_mem h.fst)
  set P : RealConeModel κ ι → ℝ := (P' : RealConeModel κ ι → ℝ)
  have hP : P ∈ explicitH2 β := P'.2
  obtain ⟨hu', hg', hPw⟩ := isWeakSolution_of_mem_explicitH2 hβ' hP e isOpen_ball isBounded_ball
  have hpP : (p : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) R)]
      fun x => P ((coordIso e).symm x) := by
    have h0 := h2ToLpBall_ae hβ' e R P'
    rw [hP'] at h0
    exact h0
  set u := h - classicalPair hu' hg'
  have hu : (coneCoeff β e).IsWeakSolution 0 u := by
    have := hh.sub hPw
    rwa [sub_zero] at this
  have hufst : (u.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) R)]
      fun x => h.fst x - P ((coordIso e).symm x) := by
    have e1 : u.fst = h.fst - hu'.toLp _ := rfl
    filter_upwards [Lp.coeFn_sub h.fst (hu'.toLp (fun x => P ((coordIso e).symm x))),
      MemLp.coeFn_toLp hu'] with x hx hx'
    rw [e1, hx, Pi.sub_apply, hx']
  have hperp : h.fst - p ∈ Kᗮ := K.sub_starProjection_mem_orthogonal _
  have horth : ∀ Q ∈ explicitH2 β, ∫ x in ball (0 : 𝔼) R,
      (h.fst x - P ((coordIso e).symm x)) * Q ((coordIso e).symm x) = 0 := by
    intro Q hQ
    have h0 := (Submodule.mem_orthogonal' K _).mp hperp (h2ToLpBall hβ' e R ⟨Q, hQ⟩)
      (LinearMap.mem_range_self _ _)
    rw [L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub h.fst p, hpP, h2ToLpBall_ae hβ' e R ⟨Q, hQ⟩] with x hx hx' hx''
    rw [hx, Pi.sub_apply, hx', hx'', RCLike.inner_apply, conj_trivial, mul_comm]
  have hpyth : ‖h.fst‖ ^ 2 = ‖h.fst - p‖ ^ 2 + ‖p‖ ^ 2 := by
    have hi : ⟪h.fst - p, p⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' K _).mp hperp p (K.starProjection_apply_mem h.fst)
    have := norm_add_sq_eq_norm_sq_add_norm_sq_real hi
    rw [sub_add_cancel] at this
    nlinarith [this]
  have hle : ‖h.fst - p‖ ^ 2 ≤ ‖h.fst‖ ^ 2 := by
    rw [hpyth]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hple : ‖p‖ ^ 2 ≤ ‖h.fst‖ ^ 2 := by
    rw [hpyth]
    nlinarith [sq_nonneg ‖h.fst - p‖]
  rw [norm_sq_eq_integral_L2, norm_sq_eq_integral_L2] at hle hple
  have hPint : ∫ x in ball (0 : 𝔼) R, P ((coordIso e).symm x) ^ 2 ≤
      ∫ x in ball (0 : 𝔼) R, h.fst x ^ 2 := by
    calc
      ∫ x in ball (0 : 𝔼) R, P ((coordIso e).symm x) ^ 2 =
          ∫ x in ball (0 : 𝔼) R, ‖p x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hpP] with x hx
        rw [hx, Real.norm_eq_abs, sq_abs]
      _ ≤ ∫ x in ball (0 : 𝔼) R, ‖h.fst x‖ ^ 2 := hple
      _ = ∫ x in ball (0 : 𝔼) R, h.fst x ^ 2 := by
        simp_rw [Real.norm_eq_abs, sq_abs]
  have hremint : ∫ x in ball (0 : 𝔼) R, (h.fst x - P ((coordIso e).symm x)) ^ 2 ≤
      ∫ x in ball (0 : 𝔼) R, h.fst x ^ 2 := by
    calc
      ∫ x in ball (0 : 𝔼) R, (h.fst x - P ((coordIso e).symm x)) ^ 2 =
          ∫ x in ball (0 : 𝔼) R, ‖(h.fst - p) x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub h.fst p, hpP] with x hx hx'
        rw [hx, Pi.sub_apply, hx', Real.norm_eq_abs, sq_abs]
      _ ≤ ∫ x in ball (0 : 𝔼) R, ‖h.fst x‖ ^ 2 := hle
      _ = ∫ x in ball (0 : 𝔼) R, h.fst x ^ 2 := by
        simp_rw [Real.norm_eq_abs, sq_abs]
  refine ⟨P, hP, hPint, hremint, fun r hr hrR => ?_⟩
  have hdec := cone_vertex_monotone_ball hd β hβ e hμ1 hμ hR hu (fun Q hQ => by
    rw [← horth Q hQ]
    refine integral_congr_ae ?_
    filter_upwards [hufst] with x hx
    rw [hx]) hr hrR le_rfl
  have hcongr : ∀ ρ, ρ ≤ R → ∫ x in ball (0 : 𝔼) ρ, u.fst x ^ 2 =
      ∫ x in ball (0 : 𝔼) ρ, (h.fst x - P ((coordIso e).symm x)) ^ 2 := fun ρ hρ =>
    integral_congr_ae (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρ) hufst] with x hx
      rw [hx])
  rw [hcongr r hrR, hcongr R le_rfl] at hdec
  exact hdec.trans (mul_le_mul_of_nonneg_left hremint
    (Real.rpow_nonneg (div_nonneg hr.le hR.le) _))

theorem scaled_factor (r R A : ℝ) (d : ℕ) (hr : 0 < r) (hR : 0 < R) :
    (r ^ d)⁻¹ * (r / R) ^ (A + d) = (r / R) ^ A * (R ^ d)⁻¹ := by
  rw [Real.rpow_add (div_pos hr hR), Real.rpow_natCast, div_pow]
  field_simp

/-- The vertex expansion at the origin, on a ball of arbitrary radius. -/
theorem vertex_expansion_zero (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) {R : ℝ} (hR : 0 < R)
    {h : L2Pair volume (ball (0 : 𝔼) R)} (hh : (coneCoeff β e).IsWeakSolution 0 h) :
    ∃ P ∈ explicitH2 β,
      scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R) R ≤
        scaledNormSq h.fst (ball (0 : 𝔼) R) R ∧
      ∀ r : ℝ, 0 < r → r ≤ R →
        scaledNormSq (fun x => h.fst x - P ((coordIso e).symm x)) (ball (0 : 𝔼) r) r ≤
          (r / R) ^ (2 * (2 + μ)) * scaledNormSq h.fst (ball (0 : 𝔼) R) R := by
  obtain ⟨P, hP, hPint, hremint, hdecay⟩ :=
    cone_vertex_decay_ball_raw hd β hβ e hμ1 hμ hR hh
  refine ⟨P, hP, ?_, ?_⟩
  · simp only [scaledNormSq]
    exact mul_le_mul_of_nonneg_left hPint (inv_nonneg.mpr (pow_nonneg hR.le _))
  · intro r hr hrR
    simp only [scaledNormSq]
    have hscale := mul_le_mul_of_nonneg_left (hdecay r hr hrR)
      (inv_nonneg.mpr (pow_nonneg hr.le d))
    calc
      (r ^ d)⁻¹ * ∫ x in ball (0 : 𝔼) r, (h.fst x - P ((coordIso e).symm x)) ^ 2 ≤
          (r ^ d)⁻¹ * ((r / R) ^ (2 * (2 + μ) + d) *
            ∫ x in ball (0 : 𝔼) R, h.fst x ^ 2) := hscale
      _ = ((r ^ d)⁻¹ * (r / R) ^ (2 * (2 + μ) + d)) *
            ∫ x in ball (0 : 𝔼) R, h.fst x ^ 2 := by ring
      _ = ((r / R) ^ (2 * (2 + μ)) * (R ^ d)⁻¹) *
            ∫ x in ball (0 : 𝔼) R, h.fst x ^ 2 := by
        rw [scaled_factor r R (2 * (2 + μ)) d hr hR]
      _ = (r / R) ^ (2 * (2 + μ)) *
            ((R ^ d)⁻¹ * ∫ x in ball (0 : 𝔼) R, h.fst x ^ 2) := by ring

/-- `vertex_expansion`, proved by translation to the origin and orthogonal projection on `B_R`. -/
theorem vertex_expansion (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) {p : RealConeModel κ ι}
    (hp : ∀ a, p.cone a = 0) {R : ℝ} (hR : 0 < R) {h : L2Pair volume (ball (coordIso e p) R)}
    (hh : (coneCoeff β e).IsWeakSolution 0 h) :
    ∃ P ∈ explicitH2 β,
      scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R) R ≤
        scaledNormSq h.fst (ball (coordIso e p) R) R ∧
      ∀ r : ℝ, 0 < r → r ≤ R →
        scaledNormSq (fun x => h.fst x - P ((coordIso e).symm x - p)) (ball (coordIso e p) r) r ≤
          (r / R) ^ (2 * (2 + μ)) * scaledNormSq h.fst (ball (coordIso e p) R) R := by
  let q := coordIso e p
  have hdom (s : ℝ) : (· + q) ⁻¹' ball q s = ball (0 : 𝔼) s := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  let ht := transPair q measurableSet_ball (hdom R) h
  have hA : ∀ x, coneCoeffA β e (x + q) = coneCoeffA β e x := by
    intro x
    simp [q, coneCoeffA, coneInvOp, coneInvOpₗ, hp]
  have htrans := hh.transPair q hA measurableSet_ball (hdom R)
  have hht : (coneCoeff β e).IsWeakSolution 0 ht := by
    dsimp [ht]
    simpa using htrans
  obtain ⟨P, hP, hPbound, hdecay⟩ :=
    vertex_expansion_zero hd β hβ e hμ1 hμ hR hht
  have ht_ae : (ht.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) R)]
      fun x => h.fst (x + q) := by
    dsimp [ht]
    exact transLp_ae _ _ _ _
  have hnorm : scaledNormSq ht.fst (ball (0 : 𝔼) R) R =
      scaledNormSq h.fst (ball q R) R := by
    simp only [scaledNormSq]
    congr 1
    calc
      ∫ x in ball (0 : 𝔼) R, ht.fst x ^ 2 =
          ∫ x in ball (0 : 𝔼) R, h.fst (x + q) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [ht_ae] with x hx
        rw [hx]
      _ = ∫ y in ball q R, h.fst y ^ 2 :=
        setIntegral_comp_add q measurableSet_ball (hdom R) (fun y => h.fst y ^ 2)
  refine ⟨P, hP, ?_, ?_⟩
  · have hbound := hPbound
    rw [hnorm] at hbound
    simpa [q] using hbound
  · intro r hr hrR
    have hremnorm : scaledNormSq (fun x => ht.fst x - P ((coordIso e).symm x))
        (ball (0 : 𝔼) r) r =
        scaledNormSq (fun y => h.fst y - P ((coordIso e).symm y - p)) (ball q r) r := by
      simp only [scaledNormSq]
      congr 1
      calc
        ∫ x in ball (0 : 𝔼) r, (ht.fst x - P ((coordIso e).symm x)) ^ 2 =
            ∫ x in ball (0 : 𝔼) r, (h.fst (x + q) - P ((coordIso e).symm x)) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR) ht_ae] with x hx
          rw [hx]
        _ = ∫ y in ball q r, (h.fst y - P ((coordIso e).symm y - p)) ^ 2 := by
          rw [← setIntegral_comp_add q measurableSet_ball (hdom r)
            (fun y => (h.fst y - P ((coordIso e).symm y - p)) ^ 2)]
          apply integral_congr_ae
          filter_upwards with x
          simp [q]
    have hd := hdecay r hr hrR
    rw [hremnorm, hnorm] at hd
    simpa [q] using hd

end ConicalKahler.Sobolev

