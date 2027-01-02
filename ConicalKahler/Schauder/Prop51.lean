module

public import ConicalKahler.Schauder.VertexAt
public import ConicalKahler.Sobolev.ConeApprox

/-!
# Proposition 5.1: geometric and projection ingredients

All balls in this file are written in the Euclidean coordinates supplied by `coordIso`.
The polynomial projection is taken on a vertex-centred ball of arbitrary radius.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Distance to the vertex of a product cone is the Euclidean norm of the real coordinates. -/
theorem prop51_dist_mk_zero (β : κ → ConeAngle) (y : RealConeModel κ ι) :
    dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk 0) = ‖y‖ := by
  rw [dist_comm]
  simpa using (ConeProduct.dist_of_cone_eq_zero (β := β) (p := (0 : RealConeModel κ ι))
    (by simp) y)

/-- A cone ball whose centre is within `η` of the vertex is contained in the vertex ball
of radius `λ + η`. -/
theorem prop51_coneBall_subset_ball_zero (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (x : RealConeModel κ ι) {lam η : ℝ} (hx : ‖x‖ < η) :
    coneBall β e x lam ⊆ ball (0 : 𝔼) (lam + η) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Metric.mem_ball, dist_zero_right, (coordIso e).norm_map]
  change dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk x) < lam at hy
  calc
    ‖y‖ = dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk 0) :=
      (prop51_dist_mk_zero β y).symm
    _ ≤ dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk x) +
        dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk 0) := dist_triangle _ _ _
    _ < lam + η := add_lt_add hy (by rwa [prop51_dist_mk_zero])

/-- If the centre is within `η` of the vertex, the vertex ball of radius `1 - η` is
contained in the unit cone ball about that centre. -/
theorem prop51_ball_zero_subset_coneBall (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (x : RealConeModel κ ι) {η : ℝ} (hx : ‖x‖ < η) :
    ball (0 : 𝔼) (1 - η) ⊆ coneBall β e x 1 := by
  intro z hz
  refine ⟨(coordIso e).symm z, ?_, (coordIso e).apply_symm_apply z⟩
  have hz' : ‖(coordIso e).symm z‖ < 1 - η := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [(coordIso e).symm.norm_map]
    exact hz
  change dist (ConeProduct.mk ((coordIso e).symm z) : ConeProduct β ι) (ConeProduct.mk x) < 1
  calc
    dist (ConeProduct.mk ((coordIso e).symm z) : ConeProduct β ι) (ConeProduct.mk x) ≤
        dist (ConeProduct.mk ((coordIso e).symm z) : ConeProduct β ι) (ConeProduct.mk 0) +
          dist (ConeProduct.mk 0 : ConeProduct β ι) (ConeProduct.mk x) := dist_triangle _ _ _
    _ = ‖(coordIso e).symm z‖ + ‖x‖ := by
      rw [prop51_dist_mk_zero, dist_comm, prop51_dist_mk_zero]
    _ < (1 - η) + η := add_lt_add hz' hx
    _ = 1 := by ring

/-- Orthogonal projection onto `explicitH2` on a vertex ball of arbitrary positive radius.
Unlike `cone_vertex_decay_ball_raw`, this statement also exposes the orthogonality needed by
`cone_decay_near_vertex`. -/
theorem prop51_exists_projection_ball [NeZero d] (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta ≤ 1) (e : RealConeIndex κ ι ≃ Fin d) {R : ℝ}
    {h : L2Pair volume (ball (0 : 𝔼) R)} :
    ∃ P ∈ explicitH2 β,
      (∀ Q ∈ explicitH2 β, ∫ x in ball (0 : 𝔼) R,
        (h.fst x - P ((coordIso e).symm x)) * Q ((coordIso e).symm x) = 0) ∧
      (∫ x in ball (0 : 𝔼) R, P ((coordIso e).symm x) ^ 2 ≤
        ∫ x in ball (0 : 𝔼) R, h.fst x ^ 2) ∧
      (∫ x in ball (0 : 𝔼) R, (h.fst x - P ((coordIso e).symm x)) ^ 2 ≤
        ∫ x in ball (0 : 𝔼) R, h.fst x ^ 2) := by
  set K := LinearMap.range (h2ToLpBall (ι := ι) hβ e R)
  have : FiniteDimensional ℝ K := LinearMap.finiteDimensional_range _
  have : CompleteSpace K := FiniteDimensional.complete ℝ K
  set p := K.starProjection h.fst
  obtain ⟨P', hP'⟩ := LinearMap.mem_range.mp (K.starProjection_apply_mem h.fst)
  set P : RealConeModel κ ι → ℝ := (P' : RealConeModel κ ι → ℝ)
  have hP : P ∈ explicitH2 β := P'.2
  have hpP : (p : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) R)]
      fun x => P ((coordIso e).symm x) := by
    have h0 := h2ToLpBall_ae hβ e R P'
    rw [hP'] at h0
    exact h0
  have hperp : h.fst - p ∈ Kᗮ := K.sub_starProjection_mem_orthogonal _
  have horth : ∀ Q ∈ explicitH2 β, ∫ x in ball (0 : 𝔼) R,
      (h.fst x - P ((coordIso e).symm x)) * Q ((coordIso e).symm x) = 0 := by
    intro Q hQ
    have h0 := (Submodule.mem_orthogonal' K _).mp hperp (h2ToLpBall hβ e R ⟨Q, hQ⟩)
      (LinearMap.mem_range_self _ _)
    rw [L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub h.fst p, hpP, h2ToLpBall_ae hβ e R ⟨Q, hQ⟩] with x hx hx' hx''
    rw [hx, Pi.sub_apply, hx', hx'', RCLike.inner_apply, conj_trivial, mul_comm]
  have hpyth : ‖h.fst‖ ^ 2 = ‖h.fst - p‖ ^ 2 + ‖p‖ ^ 2 := by
    have hi : ⟪h.fst - p, p⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' K _).mp hperp p (K.starProjection_apply_mem h.fst)
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_real hi
    rw [sub_add_cancel] at hadd
    nlinarith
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
  exact ⟨P, hP, horth, hPint, hremint⟩

/-- Projection and decay on an inner vertex ball. The set `U` may be off-centre; the two
inclusions are exactly what is needed to transport the a.e. representative from the inner ball
to `U`. -/
theorem prop51_project_and_decay [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ α lam : ℝ}
    (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    (hα0 : 0 ≤ α) (hα : α < μ) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ η₀ > 0, ∀ η, 0 ≤ η → η < η₀ → ∀ {U : Set 𝔼}
      {h : L2Pair volume (ball (0 : 𝔼) (1 - η))},
      U ⊆ ball (0 : 𝔼) (lam + η) → U ⊆ ball (0 : 𝔼) (1 - η) →
      (coneCoeff β e).IsWeakSolution 0 h →
      ∃ P ∈ explicitH2 β,
        (∀ Q ∈ explicitH2 β, ∫ x in ball (0 : 𝔼) (1 - η),
          (h.fst x - P ((coordIso e).symm x)) * Q ((coordIso e).symm x) = 0) ∧
        (∫ x in ball (0 : 𝔼) (1 - η), P ((coordIso e).symm x) ^ 2 ≤
          ∫ x in ball (0 : 𝔼) (1 - η), h.fst x ^ 2) ∧
        (∫ x in ball (0 : 𝔼) (1 - η), (h.fst x - P ((coordIso e).symm x)) ^ 2 ≤
          ∫ x in ball (0 : 𝔼) (1 - η), h.fst x ^ 2) ∧
        (lam ^ d)⁻¹ * ∫ x in U, (h.fst x - P ((coordIso e).symm x)) ^ 2 ≤
          lam ^ (2 * (2 + α)) * ∫ x in ball (0 : 𝔼) (1 - η), h.fst x ^ 2 := by
  obtain ⟨ηdec, hηdec_pos, hηdec⟩ := cone_decay_near_vertex hd β hβ e hμ1 hμ hα0 hα hlam0 hlam1
  refine ⟨min ηdec ((1 - lam) / 2), lt_min hηdec_pos (by linarith), ?_⟩
  intro η hη0 hη U h hU hUin hh
  have hηdec' : η < ηdec := hη.trans_le (min_le_left _ _)
  have hβ' : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  obtain ⟨P, hP, horth, hPint, hremint⟩ :=
    prop51_exists_projection_ball (R := 1 - η) β hβ' e (h := h)
  obtain ⟨hu', hg', hPw⟩ := isWeakSolution_of_mem_explicitH2 hβ' hP e isOpen_ball isBounded_ball
  set r := h - classicalPair hu' hg'
  have hr : (coneCoeff β e).IsWeakSolution 0 r := by
    have hsub := hh.sub hPw
    rwa [sub_zero] at hsub
  have hr_fst : (r.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) (1 - η))]
      fun x => h.fst x - P ((coordIso e).symm x) := by
    have e1 : r.fst = h.fst - hu'.toLp _ := rfl
    filter_upwards [Lp.coeFn_sub h.fst (hu'.toLp (fun x => P ((coordIso e).symm x))),
      MemLp.coeFn_toLp hu'] with x hx hx'
    rw [e1, hx, Pi.sub_apply, hx']
  have hroth : ∀ Q ∈ explicitH2 β, ∫ x in ball (0 : 𝔼) (1 - η),
      r.fst x * Q ((coordIso e).symm x) = 0 := by
    intro Q hQ
    rw [← horth Q hQ]
    refine integral_congr_ae ?_
    filter_upwards [hr_fst] with x hx
    rw [hx]
  have hdec := hηdec η hη0 hηdec' (Ω := ball (0 : 𝔼) (1 - η)) (U := U) (u := r)
    hr (Subset.rfl) hroth hU
  have hcongrU : ∫ x in U, r.fst x ^ 2 =
      ∫ x in U, (h.fst x - P ((coordIso e).symm x)) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUin hr_fst] with x hx
    rw [hx]
  have hcongrIn : ∫ x in ball (0 : 𝔼) (1 - η), r.fst x ^ 2 =
      ∫ x in ball (0 : 𝔼) (1 - η), (h.fst x - P ((coordIso e).symm x)) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hr_fst] with x hx
    rw [hx]
  rw [hcongrU, hcongrIn] at hdec
  refine ⟨P, hP, horth, hPint, hremint, ?_⟩
  exact hdec.trans (mul_le_mul_of_nonneg_left hremint (Real.rpow_nonneg hlam0.le _))

/-- Off-centre cone-ball form of `prop51_project_and_decay`. The polynomial bound and the
small-ball decay concern the same `P`. -/
theorem prop51_coneBall_project_and_decay [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ α lam : ℝ}
    (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    (hα0 : 0 ≤ α) (hα : α < μ) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ η₀ > 0, ∀ η, 0 ≤ η → η < η₀ → ∀ (x : RealConeModel κ ι)
      (h : L2Pair volume (coneBall β e x 1)), ‖x‖ < η →
      (coneCoeff β e).IsWeakSolution 0 h →
      ∃ P ∈ explicitH2 β,
        (∫ y in ball (0 : 𝔼) (1 - η), P ((coordIso e).symm y) ^ 2 ≤
          ∫ y in ball (0 : 𝔼) (1 - η), h.fst y ^ 2) ∧
        (lam ^ d)⁻¹ * ∫ y in coneBall β e x lam,
          (h.fst y - P ((coordIso e).symm y)) ^ 2 ≤
          lam ^ (2 * (2 + α)) * ∫ y in ball (0 : 𝔼) (1 - η), h.fst y ^ 2 := by
  obtain ⟨ηc, hηc_pos, hηc⟩ := prop51_project_and_decay hd β hβ e hμ1 hμ hα0 hα hlam0 hlam1
  refine ⟨min ηc ((1 - lam) / 2), lt_min hηc_pos (by linarith), ?_⟩
  intro η hη0 hη x h hx hh
  have hηc' : η < ηc := hη.trans_le (min_le_left _ _)
  have hηhalf : η < (1 - lam) / 2 := hη.trans_le (min_le_right _ _)
  have hR : 0 < 1 - η := by linarith
  have hsub : ball (0 : 𝔼) (1 - η) ⊆ coneBall β e x 1 :=
    prop51_ball_zero_subset_coneBall β e x hx
  have hU0 : coneBall β e x lam ⊆ ball (0 : 𝔼) (lam + η) :=
    prop51_coneBall_subset_ball_zero β e x hx
  have hle : lam + η ≤ 1 - η := by linarith
  have hUin : coneBall β e x lam ⊆ ball (0 : 𝔼) (1 - η) :=
    hU0.trans (Metric.ball_subset_ball hle)
  let hIn : L2Pair volume (ball (0 : 𝔼) (1 - η)) := L2Pair.restrict hsub h
  have hhIn : (coneCoeff β e).IsWeakSolution 0 hIn := by
    have hres := hh.restrict hsub
    rwa [map_zero] at hres
  obtain ⟨P, hP, -, hPint, -, hdec⟩ := hηc η hη0 hηc' hU0 hUin hhIn
  have hIn_fst : (hIn.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) (1 - η))] h.fst := by
    rw [L2Pair.restrict_fst]
    exact restrictLp_ae hsub h.fst
  have hPint' : ∫ y in ball (0 : 𝔼) (1 - η), P ((coordIso e).symm y) ^ 2 ≤
      ∫ y in ball (0 : 𝔼) (1 - η), h.fst y ^ 2 := by
    calc
      ∫ y in ball (0 : 𝔼) (1 - η), P ((coordIso e).symm y) ^ 2 ≤
          ∫ y in ball (0 : 𝔼) (1 - η), hIn.fst y ^ 2 := hPint
      _ = ∫ y in ball (0 : 𝔼) (1 - η), h.fst y ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hIn_fst] with y hy
        rw [hy]
  have hUeq : ∫ y in coneBall β e x lam, (h.fst y - P ((coordIso e).symm y)) ^ 2 =
      ∫ y in coneBall β e x lam, (hIn.fst y - P ((coordIso e).symm y)) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUin hIn_fst] with y hy
    rw [hy]
  have hIneq : ∫ y in ball (0 : 𝔼) (1 - η), h.fst y ^ 2 =
      ∫ y in ball (0 : 𝔼) (1 - η), hIn.fst y ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hIn_fst] with y hy
    rw [hy]
  refine ⟨P, hP, hPint', ?_⟩
  rw [hUeq, hIneq]
  exact hdec

/-- Scaled norms depend only on the a.e. equivalence class of the representative. -/
theorem prop51_scaledNormSq_congr_ae {B : Set 𝔼} {R : ℝ} {f g : 𝔼 → ℝ}
    (h : f =ᵐ[volume.restrict B] g) :
    scaledNormSq f B R = scaledNormSq g B R := by
  unfold scaledNormSq
  congr 1
  exact integral_congr_ae (h.mono fun x hx => by simp [hx])

/-- The square root of a scaled norm is the correspondingly scaled `Lp` norm. -/
theorem prop51_sqrt_scaledNormSq_eq_Lp [NeZero d] {B : Set 𝔼} {R : ℝ} (hR : 0 < R)
    (f : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq (f : 𝔼 → ℝ) B R) = √((R ^ d)⁻¹) * ‖f‖ := by
  have h1 : scaledNormSq (f : 𝔼 → ℝ) B R = (R ^ d)⁻¹ * ‖f‖ ^ 2 := by
    rw [scaledNormSq, norm_sq_eq_integral_real]
  rw [h1]
  have ha : 0 ≤ (R ^ d)⁻¹ := by positivity
  rw [Real.sqrt_mul ha, Real.sqrt_sq (norm_nonneg f)]

/-- At radius one the scaled and ordinary `L²` norms agree. -/
theorem prop51_sqrt_scaledNormSq_unit [NeZero d] {B : Set 𝔼}
    (f : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq (f : 𝔼 → ℝ) B 1) = ‖f‖ := by
  rw [prop51_sqrt_scaledNormSq_eq_Lp (by norm_num : (0 : ℝ) < 1) f]
  simp

/-- Restriction to a subset, with the scaling radius unchanged. -/
theorem prop51_sqrt_scaledNormSq_restrict_le [NeZero d] {B C : Set 𝔼} {R : ℝ}
    (hsub : C ⊆ B) (hR : 0 < R) (F : Lp ℝ 2 (volume.restrict B)) {f : 𝔼 → ℝ}
    (hf : (F : 𝔼 → ℝ) =ᵐ[volume.restrict B] f) :
    √(scaledNormSq f C R) ≤ √((R ^ d)⁻¹) * ‖F‖ := by
  let Fr : Lp ℝ 2 (volume.restrict C) := restrictLp hsub F
  have hfr : (Fr : 𝔼 → ℝ) =ᵐ[volume.restrict C] f := by
    filter_upwards [restrictLp_ae hsub F,
      ae_restrict_of_ae_restrict_of_subset hsub hf] with x hx hx'
    rw [hx, hx']
  rw [← prop51_scaledNormSq_congr_ae hfr, prop51_sqrt_scaledNormSq_eq_Lp hR Fr]
  exact mul_le_mul_of_nonneg_left (norm_restrictLp_le hsub F) (Real.sqrt_nonneg _)

/-- Triangle inequality for square roots of scaled norms. -/
theorem prop51_sqrt_scaledNormSq_add_le [NeZero d] {B : Set 𝔼} {R : ℝ} (hR : 0 < R)
    {f g : 𝔼 → ℝ} (hf : MemLp f 2 (volume.restrict B)) (hg : MemLp g 2 (volume.restrict B)) :
    √(scaledNormSq (fun x => f x + g x) B R) ≤
      √(scaledNormSq f B R) + √(scaledNormSq g B R) := by
  let F : Lp ℝ 2 (volume.restrict B) := hf.toLp f
  let G : Lp ℝ 2 (volume.restrict B) := hg.toLp g
  have hfg : (fun x => f x + g x) =ᵐ[volume.restrict B] ((F + G : Lp ℝ 2 (volume.restrict B)) : 𝔼 → ℝ) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, Lp.coeFn_add F G] with x hfx hgx hsum
    rw [hsum, Pi.add_apply, ← hfx, ← hgx]
  have hf' : (F : 𝔼 → ℝ) =ᵐ[volume.restrict B] f := hf.coeFn_toLp
  have hg' : (G : 𝔼 → ℝ) =ᵐ[volume.restrict B] g := hg.coeFn_toLp
  rw [prop51_scaledNormSq_congr_ae hfg, prop51_sqrt_scaledNormSq_eq_Lp hR (F + G),
    ← prop51_scaledNormSq_congr_ae hf', ← prop51_scaledNormSq_congr_ae hg',
    prop51_sqrt_scaledNormSq_eq_Lp hR F, prop51_sqrt_scaledNormSq_eq_Lp hR G]
  simpa only [mul_add] using
    (mul_le_mul_of_nonneg_left (norm_add_le F G) (Real.sqrt_nonneg ((R ^ d)⁻¹)))

/-- Square root of an even real power. -/
theorem prop51_sqrt_rpow_two {x a : ℝ} (hx : 0 < x) :
    √(x ^ (2 * a)) = x ^ a := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
  congr 1
  ring

/-- The explicit parameter choice for the key step. The intermediate exponent `α'` gives
the extra power of `lam` needed to absorb the uniform harmonic norm bound. -/
theorem prop51_exists_approximation_parameters {α α' : ℝ} (hαα' : α < α') (d : ℕ) :
    ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ ε > 0, ε ≤ 1 ∧
      lam ^ (2 + α') * 2 ≤ (1 / 2 : ℝ) * lam ^ (2 + α) ∧
      √((lam ^ d)⁻¹) * ε < (1 / 2 : ℝ) * lam ^ (2 + α) := by
  have hΔ : 0 < α' - α := sub_pos.mpr hαα'
  let lam : ℝ := (1 / 4 : ℝ) ^ (α' - α)⁻¹
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
  have hlam1 : lam < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hΔ)
  have hlam_pow : lam ^ (α' - α) = 1 / 4 := by
    dsimp [lam]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    field_simp [hΔ.ne']
    norm_num
  have hrem : lam ^ (2 + α') * 2 = (1 / 2 : ℝ) * lam ^ (2 + α) := by
    rw [show 2 + α' = (2 + α) + (α' - α) by ring, Real.rpow_add hlam0, hlam_pow]
    ring
  let A : ℝ := √((lam ^ d)⁻¹)
  have hA : 0 < A := by
    dsimp [A]
    exact Real.sqrt_pos.mpr (inv_pos.mpr (pow_pos hlam0 d))
  have hT : 0 < lam ^ (2 + α) := Real.rpow_pos_of_pos hlam0 _
  let ε : ℝ := min 1 (lam ^ (2 + α) / (4 * A))
  have hε0 : 0 < ε := by
    dsimp [ε]
    exact lt_min zero_lt_one (div_pos hT (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεA : A * ε ≤ lam ^ (2 + α) / 4 := by
    calc
      A * ε ≤ A * (lam ^ (2 + α) / (4 * A)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le
      _ = lam ^ (2 + α) / 4 := by field_simp [hA.ne']
  refine ⟨lam, ⟨hlam0, hlam1⟩, ε, hε0, hε1, hrem.le, ?_⟩
  change A * ε < (1 / 2 : ℝ) * lam ^ (2 + α)
  linarith

/-- The approximation half of Proposition 5.1, with the polynomial bound proved on the
fixed inner vertex ball. The hypotheses at radius one use the paper's scaled norm. -/
theorem prop51_key_step_inner [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ α α' : ℝ}
    (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    (hα0 : 0 < α) (hαα' : α < α') (hα'μ : α' < μ) :
    ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ η₀ > 0, η₀ < 1 / 2 ∧
      ∀ (x : RealConeModel κ ι) (f : Lp ℝ 2 (volume.restrict (coneBall β e x 1)))
        (v : L2Pair volume (coneBall β e x 1)), ‖x‖ < η₀ →
        (coneCoeff β e).IsWeakSolution f v →
        √(scaledNormSq (f : 𝔼 → ℝ) (coneBall β e x 1) 1) < δ →
        √(scaledNormSq (v.fst : 𝔼 → ℝ) (coneBall β e x 1) 1) ≤ 1 →
        ∃ P ∈ explicitH2 β,
          √(scaledNormSq (fun y => v.fst y - P ((coordIso e).symm y))
            (coneBall β e x lam) lam) < lam ^ (2 + α) ∧
          (∫ y in ball (0 : 𝔼) (1 - η₀), P ((coordIso e).symm y) ^ 2 ≤ 4) := by
  obtain ⟨lam, ⟨hlam0, hlam1⟩, ε, hε0, hε1, hrem_param, herr_param⟩ :=
    prop51_exists_approximation_parameters (α := α) (α' := α') hαα' d
  have hα'0 : 0 ≤ α' := hα0.le.trans hαα'.le
  obtain ⟨ηc, hηc_pos, hηc⟩ := prop51_coneBall_project_and_decay hd β hβ e hμ1 hμ
    hα'0 hα'μ hlam0 hlam1
  let η₀ : ℝ := min (ηc / 2) ((1 - lam) / 4)
  have hη₀pos : 0 < η₀ := by
    dsimp [η₀]
    exact lt_min (by positivity) (by linarith)
  have hηc' : η₀ < ηc := by
    have hfirst : η₀ ≤ ηc / 2 := by dsimp [η₀]; exact min_le_left _ _
    linarith
  have hηlam : lam + η₀ ≤ 1 - η₀ := by
    have hsecond : η₀ ≤ (1 - lam) / 4 := by dsimp [η₀]; exact min_le_right _ _
    linarith
  obtain ⟨δ, hδpos, hδ⟩ := cone_harmonic_approximation β e (ρ := 1) (by norm_num) hε0
  refine ⟨lam, ⟨hlam0, hlam1⟩, δ, hδpos, η₀, hη₀pos, by linarith [hηlam], ?_⟩
  intro x f v hx hsol hf hu
  rw [prop51_sqrt_scaledNormSq_unit] at hf hu
  obtain ⟨h, hh, herr⟩ := hδ x f v hsol hf
  have hsub : ball (0 : 𝔼) (1 - η₀) ⊆ coneBall β e x 1 :=
    prop51_ball_zero_subset_coneBall β e x hx
  have hUB : coneBall β e x lam ⊆ coneBall β e x 1 := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y, ?_, rfl⟩
    change dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk x) < lam at hy
    change dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk x) < 1
    exact hy.trans_le hlam1.le
  have hU0 : coneBall β e x lam ⊆ ball (0 : 𝔼) (lam + η₀) :=
    prop51_coneBall_subset_ball_zero β e x hx
  have hUin : coneBall β e x lam ⊆ ball (0 : 𝔼) (1 - η₀) :=
    hU0.trans (Metric.ball_subset_ball hηlam)
  have hh_norm : ‖h.fst‖ ≤ 2 := by
    calc
      ‖h.fst‖ ≤ ‖v.fst‖ + ‖h.fst - v.fst‖ := norm_le_norm_add_norm_sub' _ _
      _ = ‖v.fst‖ + ‖v.fst - h.fst‖ := by rw [norm_sub_rev]
      _ ≤ 1 + 1 := add_le_add hu (herr.le.trans hε1)
      _ = 2 := by norm_num
  have hInt_h : ∫ y in ball (0 : 𝔼) (1 - η₀), h.fst y ^ 2 ≤ 4 := by
    have hint : Integrable (fun y => h.fst y ^ 2) (volume.restrict (coneBall β e x 1)) :=
      (Lp.memLp h.fst).integrable_sq
    have hnn : 0 ≤ᵐ[volume.restrict (coneBall β e x 1)] fun y => h.fst y ^ 2 :=
      Eventually.of_forall fun y => sq_nonneg _
    have hmono : ∫ y in ball (0 : 𝔼) (1 - η₀), h.fst y ^ 2 ≤
        ∫ y in coneBall β e x 1, h.fst y ^ 2 := by
      exact setIntegral_mono_set (s := ball (0 : 𝔼) (1 - η₀)) (t := coneBall β e x 1)
        (μ := volume) (f := fun y => h.fst y ^ 2) (by simpa [IntegrableOn] using hint) hnn
        (Eventually.of_forall hsub)
    calc
      ∫ y in ball (0 : 𝔼) (1 - η₀), h.fst y ^ 2 ≤
          ∫ y in coneBall β e x 1, h.fst y ^ 2 := hmono
      _ = ‖h.fst‖ ^ 2 := (norm_sq_eq_integral_real h.fst).symm
      _ ≤ 4 := by nlinarith [norm_nonneg h.fst]
  obtain ⟨P, hP, hPint, hdec⟩ := hηc η₀ hη₀pos.le hηc' x h hx hh
  have hIsqrt : √(∫ y in ball (0 : 𝔼) (1 - η₀), h.fst y ^ 2) ≤ 2 := by
    have hsqrt := Real.sqrt_le_sqrt hInt_h
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsqrt
    exact hsqrt
  have hrem_sqrt : √(scaledNormSq (fun y => h.fst y - P ((coordIso e).symm y))
      (coneBall β e x lam) lam) ≤
      lam ^ (2 + α') * √(∫ y in ball (0 : 𝔼) (1 - η₀), h.fst y ^ 2) := by
    have hdec' : scaledNormSq (fun y => h.fst y - P ((coordIso e).symm y))
        (coneBall β e x lam) lam ≤
        lam ^ (2 * (2 + α')) * ∫ y in ball (0 : 𝔼) (1 - η₀), h.fst y ^ 2 := hdec
    calc
      √(scaledNormSq (fun y => h.fst y - P ((coordIso e).symm y))
          (coneBall β e x lam) lam) ≤
          √(lam ^ (2 * (2 + α')) * ∫ y in ball (0 : 𝔼) (1 - η₀), h.fst y ^ 2) :=
        Real.sqrt_le_sqrt hdec'
      _ = √(lam ^ (2 * (2 + α'))) * √(∫ y in ball (0 : 𝔼) (1 - η₀), h.fst y ^ 2) :=
        Real.sqrt_mul (Real.rpow_nonneg hlam0.le _) _
      _ = lam ^ (2 + α') * √(∫ y in ball (0 : 𝔼) (1 - η₀), h.fst y ^ 2) := by
        rw [prop51_sqrt_rpow_two hlam0]
  have hrem_half : √(scaledNormSq (fun y => h.fst y - P ((coordIso e).symm y))
      (coneBall β e x lam) lam) ≤ (1 / 2 : ℝ) * lam ^ (2 + α) := by
    calc
      _ ≤ lam ^ (2 + α') * √(∫ y in ball (0 : 𝔼) (1 - η₀), h.fst y ^ 2) := hrem_sqrt
      _ ≤ lam ^ (2 + α') * 2 :=
        mul_le_mul_of_nonneg_left hIsqrt (Real.rpow_nonneg hlam0.le _)
      _ ≤ (1 / 2 : ℝ) * lam ^ (2 + α) := hrem_param
  have hErr_ae : ((v.fst - h.fst : Lp ℝ 2 (volume.restrict (coneBall β e x 1))) : 𝔼 → ℝ) =ᵐ[
      volume.restrict (coneBall β e x 1)] fun y => v.fst y - h.fst y := by
    filter_upwards [Lp.coeFn_sub v.fst h.fst] with y hy
    rw [hy, Pi.sub_apply]
  have herr_sqrt : √(scaledNormSq (fun y => v.fst y - h.fst y)
      (coneBall β e x lam) lam) ≤ √((lam ^ d)⁻¹) * ‖v.fst - h.fst‖ :=
    prop51_sqrt_scaledNormSq_restrict_le hUB hlam0 (v.fst - h.fst) hErr_ae
  have herr_half : √(scaledNormSq (fun y => v.fst y - h.fst y)
      (coneBall β e x lam) lam) < (1 / 2 : ℝ) * lam ^ (2 + α) := by
    calc
      _ ≤ √((lam ^ d)⁻¹) * ‖v.fst - h.fst‖ := herr_sqrt
      _ < √((lam ^ d)⁻¹) * ε := mul_lt_mul_of_pos_left herr
        (Real.sqrt_pos.mpr (inv_pos.mpr (pow_pos hlam0 d)))
      _ < (1 / 2 : ℝ) * lam ^ (2 + α) := herr_param
  have hvU : MemLp (v.fst : 𝔼 → ℝ) 2 (volume.restrict (coneBall β e x lam)) :=
    (Lp.memLp v.fst).mono_measure (Measure.restrict_mono hUB le_rfl)
  have hhU : MemLp (h.fst : 𝔼 → ℝ) 2 (volume.restrict (coneBall β e x lam)) :=
    (Lp.memLp h.fst).mono_measure (Measure.restrict_mono hUB le_rfl)
  have hβ' : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  have hPinner : MemLp (fun y => P ((coordIso e).symm y)) 2
      (volume.restrict (ball (0 : 𝔼) (1 - η₀))) :=
    (explicitH2_le_classicalHarmonic hβ' hP).memLp e isOpen_ball isBounded_ball
  have hPU : MemLp (fun y => P ((coordIso e).symm y)) 2
      (volume.restrict (coneBall β e x lam)) :=
    hPinner.mono_measure (Measure.restrict_mono hUin le_rfl)
  let hErrMem : MemLp (fun y => v.fst y - h.fst y) 2
      (volume.restrict (coneBall β e x lam)) := hvU.sub hhU
  let hRemMem : MemLp (fun y => h.fst y - P ((coordIso e).symm y)) 2
      (volume.restrict (coneBall β e x lam)) := hhU.sub hPU
  have htri := prop51_sqrt_scaledNormSq_add_le (B := coneBall β e x lam) (R := lam)
    hlam0 hErrMem hRemMem
  have hfun : (fun y => v.fst y - P ((coordIso e).symm y)) =
      (fun y => (v.fst y - h.fst y) + (h.fst y - P ((coordIso e).symm y))) := by
    funext y
    ring
  refine ⟨P, hP, ?_, hPint.trans hInt_h⟩
  rw [hfun]
  calc
    _ ≤ √(scaledNormSq (fun y => v.fst y - h.fst y) (coneBall β e x lam) lam) +
        √(scaledNormSq (fun y => h.fst y - P ((coordIso e).symm y))
          (coneBall β e x lam) lam) := htri
    _ < (1 / 2 : ℝ) * lam ^ (2 + α) + (1 / 2 : ℝ) * lam ^ (2 + α) :=
      add_lt_add_of_lt_of_le herr_half hrem_half
    _ = lam ^ (2 + α) := by ring

/-- Vanishing a.e. on a vertex ball forces almost every spherical slice in that ball
to have zero squared integral. -/
theorem prop51_slice_eq_zero_ae_of_ae_zero_ball [NeZero d] {r : ℝ} {u : 𝔼 → ℝ}
    (hu : StronglyMeasurable u) (hzero : u =ᵐ[volume.restrict (ball (0 : 𝔼) r)] 0) :
    ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) r)),
      (∫⁻ w, ‖u (ρ • (w : 𝔼))‖ₑ ^ 2 ∂(sphMeasure d)) = 0 := by
  have hzero' : (fun x => ‖u x‖ₑ ^ 2) =ᵐ[volume.restrict (ball (0 : 𝔼) r)] (fun _ => 0) := by
    filter_upwards [hzero] with x hx
    rw [hx]
    simp
  have hlin : ∫⁻ x in ball (0 : 𝔼) r, ‖u x‖ₑ ^ 2 = 0 := by
    calc
      ∫⁻ x in ball (0 : 𝔼) r, ‖u x‖ₑ ^ 2 = ∫⁻ _x in ball (0 : 𝔼) r, 0 :=
        lintegral_congr_ae hzero'
      _ = 0 := by simp
  rw [restrict_ballR_eq_shell r,
    lintegral_shell_polar (hu.measurable.enorm.pow_const 2) le_rfl] at hlin
  have hmeasG : Measurable fun ρ : ℝ => ∫⁻ w, ‖u (ρ • (w : 𝔼))‖ₑ ^ 2 ∂(sphMeasure d) :=
    Measurable.lintegral_prod_right (f := fun (ρ : ℝ) (w : Sph d) => ‖u (ρ • (w : 𝔼))‖ₑ ^ 2)
      ((hu.measurable.comp (measurable_fst.smul (measurable_subtype_coe.comp
        measurable_snd))).enorm.pow_const 2)
  have hmeas : Measurable fun ρ : ℝ => ENNReal.ofReal (ρ ^ (d - 1)) *
      ∫⁻ w, ‖u (ρ • (w : 𝔼))‖ₑ ^ 2 ∂(sphMeasure d) :=
    (by fun_prop : Measurable fun ρ : ℝ => ENNReal.ofReal (ρ ^ (d - 1))).mul hmeasG
  have hae : (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (d - 1)) *
      ∫⁻ w, ‖u (ρ • (w : 𝔼))‖ₑ ^ 2 ∂(sphMeasure d)) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) r)] 0 :=
    (lintegral_eq_zero_iff' (μ := volume.restrict (Ioo (0 : ℝ) r)) hmeas.aemeasurable).mp hlin
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with ρ hρ hρmem
  change ENNReal.ofReal (ρ ^ (d - 1)) *
    (∫⁻ w, ‖u (ρ • (w : 𝔼))‖ₑ ^ 2 ∂(sphMeasure d)) = 0 at hρ
  have hweight : ENNReal.ofReal (ρ ^ (d - 1)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos hρmem.1 _
  rcases mul_eq_zero.mp hρ with h | h
  · exact (hweight h).elim
  · exact h

/-- If a function vanishes a.e. on a vertex ball, each of its ray coefficients vanishes
for a.e. radius in that ball. -/
theorem prop51_rayCoeff_eq_zero_ae_of_ae_zero_ball [NeZero d] {ι : Type*}
    (B : HilbertBasis ι ℝ (Lp ℝ 2 (sphMeasure d))) (i : ι) {r : ℝ} {u : 𝔼 → ℝ}
    (hu : StronglyMeasurable u) (hzero : u =ᵐ[volume.restrict (ball (0 : 𝔼) r)] 0) :
    ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) r)), rayCoeff u (fun w => B i w) ρ = 0 := by
  have hslice := prop51_slice_eq_zero_ae_of_ae_zero_ball hu hzero
  filter_upwards [hslice] with ρ hρ
  have hfin : (∫⁻ w, ‖u (ρ • (w : 𝔼))‖ₑ ^ 2 ∂(sphMeasure d)) < ⊤ := by
    rw [hρ]
    exact ENNReal.zero_lt_top
  have hparse : (∫⁻ w, ‖u (ρ • (w : 𝔼))‖ₑ ^ 2 ∂(sphMeasure d)) =
      ∑' j, ENNReal.ofReal (rayCoeff u (fun w => B j w) ρ ^ 2) :=
    lintegral_slice_eq_tsum B hu (r := ρ) hfin
  rw [hρ] at hparse
  have hterm := (ENNReal.tsum_eq_zero.mp hparse.symm) i
  rw [ENNReal.ofReal_eq_zero] at hterm
  have hsquare : rayCoeff u (fun w => B i w) ρ ^ 2 = 0 :=
    le_antisymm hterm (sq_nonneg _)
  exact sq_eq_zero_iff.mp hsquare

/-- **Unique continuation at the vertex on the unit ball.** A conical weak harmonic
function that vanishes a.e. on a smaller concentric ball vanishes a.e. on `B₁`. -/
theorem prop51_ae_eq_zero_of_ae_eq_zero_ball [NeZero d] {c : CoeffField 𝔼 volume}
    (hd : 2 ≤ d) (hc : c.IsConical) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {u : L2Pair volume (ball (0 : 𝔼) 1)} (hu : c.IsWeakSolution 0 u)
    (hzero : (u.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) r)] 0) :
    (u.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)] 0 := by
  classical
  obtain ⟨s, B, Γ, lam, hB, heig, -⟩ := link_spectral hc
  have := separableSpace_sph (d := d)
  have hcount : Countable s :=
    Orthonormal.countable_of_separable
      (hB ▸ B.orthonormal : Orthonormal ℝ (Subtype.val : s → Lp ℝ 2 (sphMeasure d)))
  letI := hcount
  let v : s → LinkPair d := fun i => WithLp.toLp 2 ((i : Lp ℝ 2 (sphMeasure d)), Γ i)
  let δ : s → ℝ := fun i => indicialRoot d (lam i)
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => indicialRoot_nonneg hd (heig i).1
  have hroot : ∀ i, lam i = δ i * (δ i + d - 2) := fun i => indicialRoot_spec _ (heig i).1
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hP : ∀ i, MemLp (homP (δ i) (v i)) 2 (volume.restrict (ball (0 : 𝔼) 1)) := fun i =>
    memLp_homFun_ball (δ i) (Lp.memLp (v i).fst) 1 (by linarith [hδ0 i])
  have hG : ∀ i, MemLp (homG (δ i) (v i)) 2 (volume.restrict (ball (0 : 𝔼) 1)) := fun i =>
    memLp_homG_of_isLinkEigen hd (heig i).2 (hroot i) (hδ0 i)
  choose C hC using fun i => rayCoeff_eq hd hc (heig i).2 (hroot i) (hP i) (hG i) hu
  have hvfst : ∀ i, (v i).fst = (i : Lp ℝ 2 (sphMeasure d)) := fun i => rfl
  have hC' : ∀ i, ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      rayCoeff u.fst (fun w => B i w) ρ = C i * ρ ^ δ i := by
    intro i
    have hCi := hC i
    rw [hvfst i] at hCi
    rw [hB]
    exact hCi
  have hsub : Ioo (0 : ℝ) r ⊆ Ioo (0 : ℝ) 1 := fun ρ hρ =>
    ⟨hρ.1, hρ.2.trans_le hr1⟩
  have hvol : volume (Ioo (0 : ℝ) r) ≠ 0 := by
    rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  haveI : (ae (volume.restrict (Ioo (0 : ℝ) r))).NeBot := ae_restrict_neBot.mpr hvol
  have hCi : ∀ i, C i = 0 := by
    intro i
    have hzeroRay := prop51_rayCoeff_eq_zero_ae_of_ae_zero_ball B i
      (Lp.stronglyMeasurable u.fst) hzero
    have hCsmall := ae_restrict_of_ae_restrict_of_subset hsub (hC' i)
    obtain ⟨ρ, hCρ, hzeroρ, hρmem⟩ :=
      (hCsmall.and (hzeroRay.and (ae_restrict_mem measurableSet_Ioo))).exists
    rw [hCρ] at hzeroρ
    exact (mul_eq_zero.mp hzeroρ).resolve_right (Real.rpow_pos_of_pos hρmem.1 _).ne'
  have hray : ∀ i, ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      rayCoeff u.fst (fun w => B i w) ρ = 0 := by
    intro i
    filter_upwards [hC' i] with ρ hρ
    rw [hρ, hCi i, zero_mul]
  have hrad : ∀ i, (∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal (ρ ^ (d - 1)) *
      ENNReal.ofReal (rayCoeff u.fst (fun w => B i w) ρ ^ 2)) = 0 := by
    intro i
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hray i] with ρ hρ
    simp [hρ]
  have hfin : ∫⁻ x in ball (0 : 𝔼) 1, ‖u.fst x‖ₑ ^ 2 < ⊤ := lintegral_sq_lt_top u.fst
  have htotal : ∫⁻ x in ball (0 : 𝔼) 1, ‖u.fst x‖ₑ ^ 2 = 0 := by
    rw [lintegral_ball_eq_tsum B (Lp.stronglyMeasurable u.fst) hfin]
    exact ENNReal.tsum_eq_zero.mpr hrad
  have hmeas : Measurable fun x => ‖u.fst x‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable u.fst).measurable.enorm.pow_const 2
  have hae : (fun x => ‖u.fst x‖ₑ ^ 2) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)] 0 :=
    (lintegral_eq_zero_iff' (μ := volume.restrict (ball (0 : 𝔼) 1)) hmeas.aemeasurable).mp htotal
  filter_upwards [hae] with x hx
  change ‖u.fst x‖ₑ ^ 2 = 0 at hx
  have hx0 : ‖u.fst x‖ₑ = 0 := eq_zero_of_pow_eq_zero hx
  simpa using (enorm_eq_zero.mp hx0)

/-- Dilation by a nonzero scalar preserves the regular part of the real cone model. -/
theorem prop51_regularModel_smul {R : ℝ} (hR : R ≠ 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) : R • y ∈ regularModel κ ι := by
  intro a ha
  rw [cone_smul] at ha
  exact (smul_ne_zero hR (hy a)) ha

/-- Dilation by a nonzero scalar preserves the complement of the coordinate singular set. -/
theorem prop51_smul_notMem_coneSingular [NeZero d] (e : RealConeIndex κ ι ≃ Fin d) {R : ℝ} (hR : R ≠ 0)
    {x : 𝔼} (hx : x ∉ coneSingular e) : R • x ∉ coneSingular e := by
  intro h
  have hxreg : (coordIso e).symm x ∈ regularModel κ ι := by
    intro a ha
    apply hx
    rw [coneSingular_eq]
    exact ⟨a, ha⟩
  have hsreg := prop51_regularModel_smul (κ := κ) (ι := ι) hR hxreg
  rw [coneSingular_eq] at h
  obtain ⟨a, ha⟩ := h
  apply hsreg a
  simpa using ha

/-- An explicit harmonic polynomial that vanishes a.e. on a ball vanishes pointwise on
its regular part. -/
theorem prop51_eqOn_regular_of_ae_zero_explicitH2 [NeZero d] (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta ≤ 1) (e : RealConeIndex κ ι ≃ Fin d) {R : ℝ}
    {P : RealConeModel κ ι → ℝ} (hP : P ∈ explicitH2 β)
    (hzero : (fun x => P ((coordIso e).symm x)) =ᵐ[volume.restrict (ball (0 : 𝔼) R)] 0) :
    EqOn (fun x => P ((coordIso e).symm x)) 0 (ball (0 : 𝔼) R \ coneSingular e) := by
  have hcont : ContDiffOn ℝ 2 (fun x => P ((coordIso e).symm x))
      (ball (0 : 𝔼) R \ coneSingular e) := by
    refine (explicitH2_le_classicalHarmonic hβ hP).contDiffOn.comp
      (coordIso e).symm.contDiff.contDiffOn ?_
    intro x hx
    exact IsClassicalHarmonic.coordIso_symm_mem_regularModel e hx.2
  apply Measure.eqOn_open_of_ae_eq (μ := volume)
    (ae_restrict_of_ae_restrict_of_subset sdiff_subset hzero)
    (isOpen_regularPart e isOpen_ball) hcont.continuousOn continuousOn_const

/-- **Unique continuation for `explicitH2` on arbitrary concentric balls.** -/
theorem prop51_explicitH2_ae_eq_zero_of_ae_eq_zero_ball [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    {P : RealConeModel κ ι → ℝ} (hP : P ∈ explicitH2 β)
    (hzero : (fun x => P ((coordIso e).symm x)) =ᵐ[volume.restrict (ball (0 : 𝔼) r)] 0) :
    (fun x => P ((coordIso e).symm x)) =ᵐ[volume.restrict (ball (0 : 𝔼) R)] 0 := by
  have hβ' : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  have hPoint := prop51_eqOn_regular_of_ae_zero_explicitH2 β hβ' e hP hzero
  let Q : RealConeModel κ ι → ℝ := fun y => P (R • y)
  have hQ : Q ∈ explicitH2 β := by
    dsimp [Q]
    exact comp_smul_mem_explicitH2 hR hP
  obtain ⟨huQ, hgQ, hqSol⟩ := isWeakSolution_of_mem_explicitH2
    (Ω := ball (0 : 𝔼) 1) hβ' hQ e isOpen_ball isBounded_ball
  let q : L2Pair volume (ball (0 : 𝔼) 1) := classicalPair huQ hgQ
  have hqSol' : (coneCoeff β e).IsWeakSolution 0 q := hqSol
  have hqae : (q.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      (fun x => Q ((coordIso e).symm x)) := MemLp.coeFn_toLp huQ
  have hQpoint : EqOn (fun x => Q ((coordIso e).symm x)) 0
      (ball (0 : 𝔼) (r / R) \ coneSingular e) := by
    intro x hx
    have hxnorm : ‖x‖ < r / R := mem_ball_zero_iff.mp hx.1
    have hxRnorm : R • x ∈ ball (0 : 𝔼) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      calc
        R * ‖x‖ < R * (r / R) := mul_lt_mul_of_pos_left hxnorm hR
        _ = r := by field_simp [hR.ne']
    have hxRreg : R • x ∉ coneSingular e := prop51_smul_notMem_coneSingular e hR.ne' hx.2
    have h := hPoint ⟨hxRnorm, hxRreg⟩
    simpa [Q] using h
  have hrR1 : r / R ≤ 1 := (div_le_one hR).mpr hrR
  have hQEzero : (fun x => Q ((coordIso e).symm x)) =ᵐ[
      volume.restrict (ball (0 : 𝔼) (r / R))] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_notMem_coneSingular e)] with x hx hxs
    exact hQpoint ⟨hx, hxs⟩
  have hqaeSmall := ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hrR1) hqae
  have hqzero : (q.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) (r / R))] 0 := by
    filter_upwards [hqaeSmall, hQEzero] with x hx hq
    rw [hx, hq]
  have hqzero1 := prop51_ae_eq_zero_of_ae_eq_zero_ball hd (coneCoeff_isConical β e)
    (div_pos hr hR) hrR1 hqSol' hqzero
  have hQEzero1 : (fun x => Q ((coordIso e).symm x)) =ᵐ[
      volume.restrict (ball (0 : 𝔼) 1)] 0 := by
    filter_upwards [hqzero1, hqae] with x hx hq
    rw [← hq, hx]
  have hQpoint1 := prop51_eqOn_regular_of_ae_zero_explicitH2 β hβ' e hQ hQEzero1
  have hPpoint : EqOn (fun x => P ((coordIso e).symm x)) 0
      (ball (0 : 𝔼) R \ coneSingular e) := by
    intro x hx
    let y : 𝔼 := R⁻¹ • x
    have hynorm : ‖y‖ < 1 := by
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      have hxnorm : ‖x‖ < R := mem_ball_zero_iff.mp hx.1
      calc
        R⁻¹ * ‖x‖ < R⁻¹ * R := mul_lt_mul_of_pos_left hxnorm (inv_pos.mpr hR)
        _ = 1 := by field_simp [hR.ne']
    have hyreg : y ∉ coneSingular e :=
      prop51_smul_notMem_coneSingular e (inv_ne_zero hR.ne') hx.2
    have h := hQpoint1 ⟨mem_ball_zero_iff.mpr hynorm, hyreg⟩
    dsimp [y] at h
    simpa [Q, smul_smul, hR.ne'] using h
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (ae_notMem_coneSingular e)] with x hx hxs
  simpa using hPpoint ⟨hx, hxs⟩

/-- The squared `Lp` norm of an explicit polynomial on a vertex ball is its squared integral. -/
theorem prop51_norm_h2ToLpBall_sq [NeZero d] (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta ≤ 1) (e : RealConeIndex κ ι ≃ Fin d) (S : ℝ)
    (P : explicitH2 (ι := ι) β) :
    ‖h2ToLpBall hβ e S P‖ ^ 2 =
      ∫ x in ball (0 : 𝔼) S, (P : RealConeModel κ ι → ℝ) ((coordIso e).symm x) ^ 2 := by
  rw [norm_sq_eq_integral_real]
  refine integral_congr_ae ?_
  filter_upwards [h2ToLpBall_ae hβ e S P] with x hx
  rw [hx]

/-- Restriction of `explicitH2` to a smaller vertex ball has smaller kernel. -/
theorem prop51_h2ToLpBall_ker_le [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) :
    LinearMap.ker (h2ToLpBall (ι := ι) (fun a => (hβ a).le) e r) ≤
      LinearMap.ker (h2ToLpBall (ι := ι) (fun a => (hβ a).le) e R) := by
  have hβ' : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  intro P hP
  have hPc : IsClassicalHarmonic β (P : RealConeModel κ ι → ℝ) :=
    explicitH2_le_classicalHarmonic hβ' P.2
  rw [LinearMap.mem_ker] at hP ⊢
  have hzero : (fun x => (P : RealConeModel κ ι → ℝ) ((coordIso e).symm x)) =ᵐ[
      volume.restrict (ball (0 : 𝔼) r)] 0 := by
    have h1 := Lp.eq_zero_iff_ae_eq_zero.mp hP
    filter_upwards [h1, (hPc.memLp e isOpen_ball isBounded_ball).coeFn_toLp] with x hx hx'
    exact hx'.symm.trans hx
  have hzeroR := prop51_explicitH2_ae_eq_zero_of_ae_eq_zero_ball hd β hβ e hr hR hrR P.2 hzero
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hzeroR, (hPc.memLp e isOpen_ball isBounded_ball).coeFn_toLp] with x hx hx'
  exact hx'.trans hx

/-- **Finite-dimensional norm comparison for `explicitH2` on concentric vertex balls.** -/
theorem prop51_exists_h2ToLpBall_integral_comparison [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : explicitH2 (ι := ι) β,
      (∫ x in ball (0 : 𝔼) R, (P : RealConeModel κ ι → ℝ) ((coordIso e).symm x) ^ 2) ≤
        C * ∫ x in ball (0 : 𝔼) r, (P : RealConeModel κ ι → ℝ) ((coordIso e).symm x) ^ 2 := by
  have hβ' : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  let L := h2ToLpBall (ι := ι) hβ' e r
  let T := h2ToLpBall (ι := ι) hβ' e R
  have hker : LinearMap.ker L ≤ LinearMap.ker T :=
    prop51_h2ToLpBall_ker_le hd β hβ e hr hR hrR
  let q := (LinearMap.ker L).liftQ T hker
  let σ : LinearMap.range L →ₗ[ℝ] Lp ℝ 2 (volume.restrict (ball (0 : 𝔼) R)) :=
    q ∘ₗ L.quotKerEquivRange.symm.toLinearMap
  have hσ : ∀ P, σ ⟨L P, LinearMap.mem_range_self L P⟩ = T P := by
    intro P
    simp only [σ, q, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  haveI : FiniteDimensional ℝ (LinearMap.range L) := LinearMap.finiteDimensional_range L
  let σc := LinearMap.toContinuousLinearMap σ
  have hcomp : ∀ P, ‖T P‖ ≤ ‖σc‖ * ‖L P‖ := by
    intro P
    calc
      ‖T P‖ = ‖σ ⟨L P, LinearMap.mem_range_self L P⟩‖ := by rw [hσ]
      _ = ‖σc ⟨L P, LinearMap.mem_range_self L P⟩‖ := rfl
      _ ≤ ‖σc‖ * ‖(⟨L P, LinearMap.mem_range_self L P⟩ : LinearMap.range L)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖σc‖ * ‖L P‖ := rfl
  refine ⟨‖σc‖ ^ 2, sq_nonneg _, fun P => ?_⟩
  have hsquare := pow_le_pow_left₀ (norm_nonneg (T P)) (hcomp P) 2
  rw [mul_pow] at hsquare
  dsimp [T, L] at hsquare
  rw [prop51_norm_h2ToLpBall_sq β hβ' e R P, prop51_norm_h2ToLpBall_sq β hβ' e r P] at hsquare
  exact hsquare

/-- **Proposition 5.1 (key step), for a fixed model product cone.** The constants are
independent of the centre. Balls are product-cone geodesic balls in `coordIso` coordinates,
and all norms are the paper's scaled `L²` norms. -/
theorem prop51_key_step [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ α α' : ℝ}
    (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    (hα0 : 0 < α) (hαα' : α < α') (hα'μ : α' < μ) :
    ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ η₀ > 0, ∃ C ≥ 0,
      ∀ (x : RealConeModel κ ι) (f : Lp ℝ 2 (volume.restrict (coneBall β e x 1)))
        (v : L2Pair volume (coneBall β e x 1)),
        dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk 0) < η₀ →
        (coneCoeff β e).IsWeakSolution f v →
        √(scaledNormSq (f : 𝔼 → ℝ) (coneBall β e x 1) 1) < δ →
        √(scaledNormSq (v.fst : 𝔼 → ℝ) (coneBall β e x 1) 1) ≤ 1 →
        ∃ P ∈ explicitH2 β,
          √(scaledNormSq (fun y => v.fst y - P ((coordIso e).symm y))
            (coneBall β e x lam) lam) < lam ^ (2 + α) ∧
          √(scaledNormSq (fun y => P ((coordIso e).symm y)) (coneBall β e x 1) 1) ≤ C := by
  obtain ⟨lam, ⟨hlam0, hlam1⟩, δ, hδpos, η₀, hη₀pos, hη₀half, hkey⟩ :=
    prop51_key_step_inner hd β hβ e hμ1 hμ hα0 hαα' hα'μ
  obtain ⟨C₀, hC₀, hcomp⟩ := prop51_exists_h2ToLpBall_integral_comparison hd β hβ e
    (r := 1 - η₀) (R := 1 + η₀) (by linarith) (by linarith) (by linarith)
  refine ⟨lam, ⟨hlam0, hlam1⟩, δ, hδpos, η₀, hη₀pos, 2 * √C₀, by positivity, ?_⟩
  intro x f v hxdist hsol hf hu
  have hx : ‖x‖ < η₀ := by rwa [prop51_dist_mk_zero β x] at hxdist
  obtain ⟨P, hP, hsmall, hPint⟩ := hkey x f v hx hsol hf hu
  have hcompP : (∫ y in ball (0 : 𝔼) (1 + η₀), P ((coordIso e).symm y) ^ 2) ≤
      C₀ * ∫ y in ball (0 : 𝔼) (1 - η₀), P ((coordIso e).symm y) ^ 2 := hcomp ⟨P, hP⟩
  have hcomp4 : (∫ y in ball (0 : 𝔼) (1 + η₀), P ((coordIso e).symm y) ^ 2) ≤ C₀ * 4 :=
    hcompP.trans (mul_le_mul_of_nonneg_left hPint hC₀)
  have hsub : coneBall β e x 1 ⊆ ball (0 : 𝔼) (1 + η₀) :=
    prop51_coneBall_subset_ball_zero β e x (lam := 1) (η := η₀) hx
  have hβ' : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  have hPc : IsClassicalHarmonic β P := explicitH2_le_classicalHarmonic hβ' hP
  have hint : Integrable (fun y => P ((coordIso e).symm y) ^ 2)
      (volume.restrict (ball (0 : 𝔼) (1 + η₀))) :=
    (hPc.memLp e isOpen_ball isBounded_ball).integrable_sq
  have hmono : (∫ y in coneBall β e x 1, P ((coordIso e).symm y) ^ 2) ≤
      ∫ y in ball (0 : 𝔼) (1 + η₀), P ((coordIso e).symm y) ^ 2 := by
    exact setIntegral_mono_set (s := coneBall β e x 1) (t := ball (0 : 𝔼) (1 + η₀))
      (μ := volume) (f := fun y => P ((coordIso e).symm y) ^ 2)
      (by simpa [IntegrableOn] using hint) (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hsub)
  have hOuterInt : (∫ y in coneBall β e x 1, P ((coordIso e).symm y) ^ 2) ≤ C₀ * 4 :=
    hmono.trans hcomp4
  have hscale : scaledNormSq (fun y => P ((coordIso e).symm y)) (coneBall β e x 1) 1 =
      ∫ y in coneBall β e x 1, P ((coordIso e).symm y) ^ 2 := by
    simp [scaledNormSq]
  refine ⟨P, hP, hsmall, ?_⟩
  rw [hscale]
  calc
    √(∫ y in coneBall β e x 1, P ((coordIso e).symm y) ^ 2) ≤ √(C₀ * 4) :=
      Real.sqrt_le_sqrt hOuterInt
    _ = √C₀ * √(4 : ℝ) := Real.sqrt_mul hC₀ _
    _ = 2 * √C₀ := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring

/-- The precise scaled-`L²` predicate for Proposition 5.1 on a fixed model product cone. -/
def Prop51KeyStep [NeZero d] (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (α : ℝ) : Prop :=
  ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ η₀ > 0, ∃ C ≥ 0,
    ∀ (x : RealConeModel κ ι) (f : Lp ℝ 2 (volume.restrict (coneBall β e x 1)))
      (v : L2Pair volume (coneBall β e x 1)),
      dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk 0) < η₀ →
      (coneCoeff β e).IsWeakSolution f v →
      √(scaledNormSq (f : 𝔼 → ℝ) (coneBall β e x 1) 1) < δ →
      √(scaledNormSq (v.fst : 𝔼 → ℝ) (coneBall β e x 1) 1) ≤ 1 →
      ∃ P ∈ explicitH2 β,
        √(scaledNormSq (fun y => v.fst y - P ((coordIso e).symm y))
          (coneBall β e x lam) lam) < lam ^ (2 + α) ∧
        √(scaledNormSq (fun y => P ((coordIso e).symm y)) (coneBall β e x 1) 1) ≤ C

/-- **Proposition 5.1 (key step)** with exactly the paper's exponent hypothesis `0 < α < μ`.
The intermediate exponent used in the proof is chosen as `(α + μ) / 2`. -/
theorem proposition_5_1_key_step [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ}
    (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    (hα0 : 0 < α) (hαμ : α < μ) : Prop51KeyStep β e α := by
  let α' : ℝ := (α + μ) / 2
  have hαα' : α < α' := by dsimp [α']; linarith
  have hα'μ : α' < μ := by dsimp [α']; linarith
  exact prop51_key_step hd β hβ e hμ1 hμ hα0 hαα' hα'μ

end ConicalKahler.Sobolev
