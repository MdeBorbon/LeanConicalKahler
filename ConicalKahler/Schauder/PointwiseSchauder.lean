module

public import ConicalKahler.Schauder.HolderEstimate
public import ConicalKahler.Schauder.ConeCampanatoLocalAE

/-!
# Pointwise Schauder extension to the whole unit ball

For every `D ∈ 𝒟₂`, the coordinate second derivative `D.eval U` is extended from the
regular locus to a function `g_D` on the entire unit ball which is `α`-Hölder for the
cone distance, agrees with `D.eval U` on the regular locus and almost everywhere, and whose
pointwise value is the unique Campanato constant of Theorem 1.1 (identified as the limit
of Euclidean ball averages). The local Campanato estimate also holds with `g_D` and the
pointwise Hölder coefficient of `f`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal
open ConicalKahler
open ConicalKahler.RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M7Campanato
open ConicalKahler.Sobolev.M7Schauder
open ConicalKahler.Sobolev.ConeCampanato
open ConicalKahler.Sobolev.ConeCampanatoLocalAE

namespace ConicalKahler.Sobolev.M5Pointwise

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝕄" => RealConeModel κ ι

lemma euclideanAvg_tendsto_of_coneDecay [Nontrivial 𝕄]
    {β : κ → ConeAngle} (hβ1 : ∀ a, (β a).beta ≤ 1)
    {g : 𝕄 → ℝ} {x : 𝕄} (hx : x ∈ Metric.ball (0 : 𝕄) 1)
    (hmeas : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : 𝕄) 2)))
    {τ K α : ℝ} (hα : 0 < α)
    (hdec : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      IntegrableOn (fun y => (g y - τ) ^ 2)
          (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) volume ∧
        Real.sqrt ((ρ ^ Module.finrank ℝ 𝕄)⁻¹ *
          ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
            (g y - τ) ^ 2) ≤ K * ρ ^ α) :
    Tendsto (fun r : ℝ => m7Avg g (Metric.ball x r)) (𝓝[>] 0) (𝓝 τ) := by
  classical
  have hK : 0 ≤ K := by
    obtain ⟨-, hb⟩ := hdec (1 / 2) (by norm_num) (le_refl _)
    have hsqrt_nonneg : 0 ≤ Real.sqrt
        (((1 / 2 : ℝ) ^ Module.finrank ℝ 𝕄)⁻¹ *
          ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι)
            (1 / 2 : ℝ), (g y - τ) ^ 2) := Real.sqrt_nonneg _
    by_contra hneg
    have hKneg : K < 0 := not_le.mp hneg
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have hmul : K * (1 / 2 : ℝ) ^ α < 0 := mul_neg_of_neg_of_pos hKneg hpow
    linarith
  set Vd : ℝ := (volume (Metric.ball (0 : 𝕄) 1)).toReal with hVd
  have hVd_pos : 0 < Vd := m7_volume_ball01_pos
  set Cavg : ℝ := K / Real.sqrt Vd with hCavg
  have hCavg_nonneg : 0 ≤ Cavg := div_nonneg hK (Real.sqrt_nonneg _)
  have hx0 : dist x (0 : 𝕄) < 1 := by simpa only [Metric.mem_ball] using hx
  set rmax : ℝ := min (1 / 2 : ℝ) ((1 - dist x (0 : 𝕄)) / 2) with hrmax
  have hrmax_pos : 0 < rmax := by
    rw [hrmax]
    exact lt_min (by norm_num) (by linarith)
  -- the Euclidean average tends to `τ` along `r → 0⁺`
  have hbase : Tendsto (fun r : ℝ => r ^ α) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : ContinuousAt (fun r : ℝ => r ^ α) 0 :=
      (Real.continuous_rpow_const hα.le).continuousAt
    have h0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα.ne'
    simpa [h0] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have htend : Tendsto (fun r : ℝ => Cavg * r ^ α) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hbase.const_mul Cavg
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ1, hδ1, hδ1prop⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
  refine ⟨min δ1 rmax, lt_min hδ1 hrmax_pos, ?_⟩
  intro r hr0 hrDist
  have hrpos : 0 < r := hr0
  have hdist0 : dist r (0 : ℝ) = r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hrpos]
  have hrDist' : r < min δ1 rmax := by simpa [hdist0] using hrDist
  have hrδ1 : dist r (0 : ℝ) < δ1 := by
    rw [hdist0]
    exact hrDist'.trans_le (min_le_left _ _)
  have hrrmax : r < rmax := hrDist'.trans_le (min_le_right _ _)
  have hrle_half : r ≤ 1 / 2 := le_of_lt (hrrmax.trans_le (min_le_left _ _))
  have hrball : Metric.ball x r ⊆ Metric.ball (0 : 𝕄) 2 := by
    have hr1 : r < 1 - dist x (0 : 𝕄) := by
      have hle : (1 - dist x (0 : 𝕄)) / 2 ≤ 1 - dist x (0 : 𝕄) := by
        have : dist x (0 : 𝕄) < 1 := hx0
        nlinarith
      exact hrrmax.trans_le ((min_le_right _ _).trans hle)
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    calc dist y (0 : 𝕄) ≤ dist y x + dist x (0 : 𝕄) := dist_triangle _ _ _
      _ < r + dist x (0 : 𝕄) := by linarith [hy]
      _ < 1 + 1 := by linarith [hr1, hx0]
      _ = 2 := by norm_num
  have hballs : Metric.ball x r ⊆
      ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) r :=
    (ConeProduct.ball_subset_of_le_one (β := β) hβ1 (ConeProduct.lowerConst_pos β)
      (ConeProduct.lowerConst_le_one β)
      (fun a => (ConeProduct.lowerConst_le_min β a).trans (min_le_right _ _)) x r).1
  obtain ⟨hiCone, hboundCone⟩ := hdec r hrpos hrle_half
  have hiBall : IntegrableOn (fun y => (g y - τ) ^ 2) (Metric.ball x r) volume :=
    hiCone.mono_set hballs
  have hmeasBall : AEStronglyMeasurable g (volume.restrict (Metric.ball x r)) :=
    hmeas.mono_measure (Measure.restrict_mono hrball le_rfl)
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hmemSub : MemLp (fun y => g y - τ) 2 (volume.restrict (Metric.ball x r)) :=
    (memLp_two_iff_integrable_sq (hmeasBall.sub aestronglyMeasurable_const)).mpr hiBall
  have hmemG : MemLp g 2 (volume.restrict (Metric.ball x r)) := by
    have hsum := hmemSub.add (memLp_const (μ := volume.restrict (Metric.ball x r)) τ)
    have heq : (fun y => g y - τ) + (fun _ : 𝕄 => τ) = g := by
      funext y
      simp
    rwa [heq] at hsum
  have hg_int : IntegrableOn g (Metric.ball x r) volume := hmemG.integrable (by norm_num)
  have hg2 : IntegrableOn (fun y => g y ^ 2) (Metric.ball x r) volume := hmemG.integrable_sq
  have habs := m7_abs_avg_sub_le (E := 𝕄) hrpos hg_int hg2 τ
  -- bound the average square by `(Cavg * r^α)^2`
  have hIntBallCone : ∫ y in Metric.ball x r, (g y - τ) ^ 2 ≤
      ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) r,
        (g y - τ) ^ 2 :=
    setIntegral_mono_set hiCone (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall fun y hy => hballs hy)
  have hRHSnonneg : 0 ≤ K * r ^ α := mul_nonneg hK (Real.rpow_nonneg hrpos.le α)
  have hsq_le : (r ^ Module.finrank ℝ 𝕄)⁻¹ *
      ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) r,
        (g y - τ) ^ 2 ≤ (K * r ^ α) ^ 2 :=
    ((Real.sqrt_le_iff).mp hboundCone).2
  have hscaled_le : m7ScaledNormSq (fun y => g y - τ) (Metric.ball x r) r ≤
      (K * r ^ α) ^ 2 := by
    unfold m7ScaledNormSq
    refine (mul_le_mul_of_nonneg_left hIntBallCone (inv_nonneg.mpr (pow_nonneg hrpos.le _))).trans ?_
    exact hsq_le
  have hscaled_eq : m7ScaledNormSq (fun y => g y - τ) (Metric.ball x r) r =
      Vd * ⨍ y in Metric.ball x r, (g y - τ) ^ 2 ∂volume := by
    rw [hVd]
    exact m7_scaledNormSq_eq_mul_avgSq (E := 𝕄) (f := fun y => g y - τ) hrpos
  have havg_eq : ⨍ y in Metric.ball x r, (g y - τ) ^ 2 ∂volume =
      m7ScaledNormSq (fun y => g y - τ) (Metric.ball x r) r / Vd := by
    rw [hscaled_eq]
    field_simp [hVd_pos.ne']
  have hscaled_nonneg : 0 ≤ m7ScaledNormSq (fun y => g y - τ) (Metric.ball x r) r :=
    m7ScaledNormSq_nonneg _ _ hrpos
  have hsqrt_avg : Real.sqrt (⨍ y in Metric.ball x r, (g y - τ) ^ 2 ∂volume) ≤
      Cavg * r ^ α := by
    calc Real.sqrt (⨍ y in Metric.ball x r, (g y - τ) ^ 2 ∂volume)
        = Real.sqrt (m7ScaledNormSq (fun y => g y - τ) (Metric.ball x r) r / Vd) := by
            rw [havg_eq]
      _ = Real.sqrt (m7ScaledNormSq (fun y => g y - τ) (Metric.ball x r) r) /
            Real.sqrt Vd := by
            rw [Real.sqrt_div hscaled_nonneg]
      _ ≤ Real.sqrt ((K * r ^ α) ^ 2) / Real.sqrt Vd :=
            div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hscaled_le) (Real.sqrt_nonneg _)
      _ = Cavg * r ^ α := by
            rw [Real.sqrt_sq hRHSnonneg]
            rw [hCavg]
            ring
  have havg_close : |m7Avg g (Metric.ball x r) - τ| ≤ Cavg * r ^ α :=
    habs.trans hsqrt_avg
  have hdist_rhs : dist (Cavg * r ^ α) 0 < ε := hδ1prop hr0 hrδ1
  have hCavg_r_nonneg : 0 ≤ Cavg * r ^ α :=
    mul_nonneg hCavg_nonneg (Real.rpow_nonneg hrpos.le α)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hCavg_r_nonneg] at hdist_rhs
  rw [Real.dist_eq]
  exact havg_close.trans_lt hdist_rhs


/-- Uniqueness of the Campanato constant at a point from two cone-ball decay estimates. -/
theorem campanatoConstant_unique [Nontrivial 𝕄]
    {β : κ → ConeAngle} (hβ1 : ∀ a, (β a).beta ≤ 1)
    {g : 𝕄 → ℝ} {x : 𝕄} (hx : x ∈ Metric.ball (0 : 𝕄) 1)
    (hmeas : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : 𝕄) 2)))
    {α τ K τ' K' : ℝ} (hα : 0 < α)
    (hdec : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      IntegrableOn (fun y => (g y - τ) ^ 2)
          (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) volume ∧
        Real.sqrt ((ρ ^ Module.finrank ℝ 𝕄)⁻¹ *
          ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
            (g y - τ) ^ 2) ≤ K * ρ ^ α)
    (hdec' : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      IntegrableOn (fun y => (g y - τ') ^ 2)
          (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) volume ∧
        Real.sqrt ((ρ ^ Module.finrank ℝ 𝕄)⁻¹ *
          ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
            (g y - τ') ^ 2) ≤ K' * ρ ^ α) :
    τ = τ' := by
  have h1 := euclideanAvg_tendsto_of_coneDecay (κ := κ) (ι := ι) (β := β) hβ1 hx hmeas hα hdec
  have h2 := euclideanAvg_tendsto_of_coneDecay (κ := κ) (ι := ι) (β := β) hβ1 hx hmeas hα hdec'
  exact tendsto_nhds_unique h1 h2

/-- **Pointwise Schauder theorem with extension to the whole unit ball.**
For every `D ∈ 𝒟₂` there is a function `g_D` on the model which equals `D.eval U` at every
regular point of the unit ball and almost everywhere, is `α`-Hölder for the cone distance
on the whole unit ball with a uniform bound, equals the unique Campanato constant at every
centre (identified by the limit of shrinking Euclidean averages), and satisfies the local
Campanato estimate with the pointwise Hölder coefficient of `f`. -/
theorem pointwise_schauder_extension [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ}
    (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    (hα0 : 0 < α) (hαμ : α < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : RealConeModel κ ι → ℝ)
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
        ∀ D : D2Op β ι, ∃ g : RealConeModel κ ι → ℝ,
          (∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 1 ∩ regularModel κ ι,
             g y = D.eval U y) ∧
          g =ᵐ[volume] D.eval U ∧
          (∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
             |g x| ≤ C * (|f 0| + H₀ + ‖u.fst‖)) ∧
          (∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
            ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 1,
             |g x - g y| ≤ C * (|f 0| + H₀ + ‖u.fst‖) *
               dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α) ∧
          (∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
             Tendsto (fun r : ℝ => m7Avg (D.eval U) (Metric.ball x r))
               (𝓝[>] 0) (𝓝 (g x))) ∧
          (∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1, ∀ τ : ℝ,
             (∃ K : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
                IntegrableOn (fun y => (D.eval U y - τ) ^ 2)
                  (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ)
                  volume ∧
                Real.sqrt ((ρ ^ d)⁻¹ *
                  ∫ y in ConeProduct.mk ⁻¹' Metric.ball
                    (ConeProduct.mk x : ConeProduct β ι) ρ,
                    (D.eval U y - τ) ^ 2) ≤ K * ρ ^ α) →
             τ = g x) ∧
          (∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1, ∀ H : ℝ, 0 ≤ H →
             (∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
                |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι)
                  (ConeProduct.mk y) ^ α) →
             ∃ K : ℝ, 0 ≤ K ∧ |g x| + K ≤ C * (|f x| + H + ‖u.fst‖) ∧
               ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
                 IntegrableOn (fun y => (g y - g x) ^ 2)
                   (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ)
                   volume ∧
                 Real.sqrt ((ρ ^ d)⁻¹ *
                   ∫ y in ConeProduct.mk ⁻¹' Metric.ball
                     (ConeProduct.mk x : ConeProduct β ι) ρ,
                     (g y - g x) ^ 2) ≤ K * ρ ^ α) := by
  classical
  obtain ⟨C₀, hC₀⟩ := theorem_1_1 hd β hβ e hμ1 hμ hα0 hαμ
  have hβ1 : ∀ a, (β a).beta ≤ 1 := fun a => le_of_lt (hβ a)
  set Mconst : ℝ := m2CompConst (RealConeModel κ ι) α (ConeProduct.lowerConst β) 1 with hM
  set Cfin : ℝ := 2 * |C₀| * (1 + |Mconst|) + 1 with hCfin
  have hCfin0 : 0 ≤ Cfin := by rw [hCfin]; positivity
  have hCfin_C0 : |C₀| ≤ Cfin := by
    rw [hCfin]
    have h1 : (0 : ℝ) ≤ |C₀| := abs_nonneg _
    have h2 : (0 : ℝ) ≤ |Mconst| := abs_nonneg _
    nlinarith
  have hCfin_2C0 : 2 * |C₀| ≤ Cfin := by
    rw [hCfin]
    have h1 : (0 : ℝ) ≤ 2 * |C₀| := by positivity
    have h2 : (0 : ℝ) ≤ |Mconst| := abs_nonneg _
    nlinarith
  have hCfin_MC0 : |Mconst| * (2 * |C₀|) ≤ Cfin := by
    rw [hCfin]
    have h1 : (0 : ℝ) ≤ |C₀| := abs_nonneg _
    have h2 : (0 : ℝ) ≤ |Mconst| := abs_nonneg _
    nlinarith
  refine ⟨Cfin, hCfin0, ?_⟩
  intro f F u H₀ hH hF hu
  obtain ⟨U, hU, hest⟩ := hC₀ f F u ⟨H₀, hH⟩ hF hu
  have hH0 : 0 ≤ H₀ := m7_holderConst_nonneg β e hα0 hH
  haveI : Nonempty (RealConeIndex κ ι) := by
    have hc : Fintype.card (RealConeIndex κ ι) = d := by
      rw [← Fintype.card_fin d]
      exact Fintype.card_congr e
    exact Fintype.card_pos_iff.mp (by rw [hc]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  haveI : Nontrivial (RealConeModel κ ι) := inferInstance
  refine ⟨U, hU, ?_⟩
  set N : ℝ := |f 0| + H₀ + ‖u.fst‖ with hNdef
  have hN : 0 ≤ N := by rw [hNdef]; positivity
  set A : ℝ := 2 * |C₀| * N with hAdef
  have hA : 0 ≤ A := by rw [hAdef]; positivity
  have h0mem : (0 : RealConeModel κ ι) ∈ Metric.ball (0 : RealConeModel κ ι) 2 := by simp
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
  have hf_ball : ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
      |f x| ≤ |f 0| + H₀ := by
    intro x hx
    have hx2 : x ∈ Metric.ball (0 : RealConeModel κ ι) 2 :=
      Metric.ball_subset_ball (by norm_num) hx
    have hdist0 : dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι) = ‖x‖ := by
      rw [dist_comm]
      simpa using ConeProduct.dist_of_cone_eq_zero (fun a => cone_zero a) x
    have hxnorm : ‖x‖ < 1 := by simpa using hx
    have hpow : (dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)) ^ α ≤ 1 := by
      rw [hdist0]
      exact Real.rpow_le_one (norm_nonneg _) hxnorm.le hα0.le
    have hdiff : |f x - f 0| ≤ H₀ := by
      calc |f x - f 0| ≤ H₀ * (dist (ConeProduct.mk x : ConeProduct β ι)
          (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)) ^ α := hH x hx2 0 h0mem
        _ ≤ H₀ * 1 := mul_le_mul_of_nonneg_left hpow hH0
        _ = H₀ := mul_one _
    calc |f x| = |f 0 + (f x - f 0)| := by ring_nf
      _ ≤ |f 0| + |f x - f 0| := abs_add_le _ _
      _ ≤ |f 0| + H₀ := add_le_add le_rfl hdiff
  have huniform : ∀ D : D2Op β ι, ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1, ∃ τ K : ℝ,
      0 ≤ K ∧ K ≤ A ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
        IntegrableOn (fun y => (D.eval U y - τ) ^ 2)
          (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) ∧
        Real.sqrt ((ρ ^ d)⁻¹ * ∫ y in
          ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
          (D.eval U y - τ) ^ 2) ≤ K * ρ ^ α := by
    intro D x hx
    obtain ⟨τ, K, hK0, hKbound, hρ⟩ := hest x hx H₀ hH0 (hlocalH x hx) D
    have hfx := hf_ball x hx
    have hS0 : 0 ≤ |f x| + H₀ + ‖u.fst‖ := by positivity
    have hsum : |f x| + H₀ + ‖u.fst‖ ≤ 2 * N := by
      rw [hNdef]
      linarith [abs_nonneg (f 0), norm_nonneg u.fst, hfx]
    have hKA : K ≤ A := by
      calc K ≤ |τ| + K := by linarith [abs_nonneg τ]
        _ ≤ C₀ * (|f x| + H₀ + ‖u.fst‖) := hKbound
        _ ≤ |C₀| * (|f x| + H₀ + ‖u.fst‖) :=
          mul_le_mul_of_nonneg_right (le_abs_self C₀) hS0
        _ ≤ |C₀| * (2 * N) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        _ = A := by rw [hAdef]; ring
    exact ⟨τ, K, hK0, hKA, hρ⟩
  have hfin : Module.finrank ℝ (RealConeModel κ ι) = d := by
    rw [finrank_euclideanSpace, Fintype.card_congr e, Fintype.card_fin]
  intro D
  obtain ⟨hmeas, hcontD⟩ := m7_eval_measurable_and_continuous hU.contDiffOn D
  have hdecayCone : ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∃ c : ℝ, IntegrableOn (fun y => (D.eval U y - c) ^ 2)
          (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) r) volume ∧
        Real.sqrt ((r ^ Module.finrank ℝ (RealConeModel κ ι))⁻¹ *
          ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) r,
            (D.eval U y - c) ^ 2) ≤ A * r ^ α := by
    intro x hx r hr hrR
    obtain ⟨τ, K, hK0, hKA, hρ⟩ := huniform D x hx
    obtain ⟨hi, hb⟩ := hρ r hr hrR
    refine ⟨τ, hi, ?_⟩
    rw [hfin]
    exact hb.trans (mul_le_mul_of_nonneg_right hKA (Real.rpow_nonneg hr.le α))
  obtain ⟨g', hg'holder, hg'cont, hg'spec, hg'ae⟩ :=
    m2_coneProduct_campanato_holder_le_one_ae (κ := κ) (ι := ι) (β := β) hβ1
      hα0 hA hmeas hdecayCone
  -- `gExt` is the Campanato representative `g'` on the unit ball (not a polar-coordinate
  -- extension at the singular strata); outside the unit ball it is identified with `D.eval U`
  -- so that the local cone-ball estimate keeps its original radius range.
  let gExt : RealConeModel κ ι → ℝ := fun y =>
    if y ∈ Metric.ball (0 : RealConeModel κ ι) 1 then g' y else D.eval U y
  have hgExt_on : ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 1, gExt y = g' y := by
    intro y hy
    change (if y ∈ Metric.ball (0 : RealConeModel κ ι) 1 then g' y else D.eval U y) = g' y
    simp [hy]
  have hgExt_out : ∀ y, y ∉ Metric.ball (0 : RealConeModel κ ι) 1 →
      gExt y = D.eval U y := by
    intro y hy
    change (if y ∈ Metric.ball (0 : RealConeModel κ ι) 1 then g' y else D.eval U y) =
      D.eval U y
    simp [hy]
  have hgExt_ae : gExt =ᵐ[volume] D.eval U := by
    rw [Filter.EventuallyEq, ae_iff]
    have h1 : volume {y : RealConeModel κ ι |
        y ∈ Metric.ball (0 : RealConeModel κ ι) 1 ∧ ¬ g' y = D.eval U y} = 0 := by
      have h := hg'ae
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball, ae_iff] at h
      have hset : {y : RealConeModel κ ι |
          ¬ (y ∈ Metric.ball (0 : RealConeModel κ ι) 1 → g' y = D.eval U y)} =
          {y : RealConeModel κ ι |
            y ∈ Metric.ball (0 : RealConeModel κ ι) 1 ∧ ¬ g' y = D.eval U y} := by
        ext y
        simp only [Set.mem_ofPred_eq, not_imp]
      rwa [hset] at h
    refine measure_mono_null ?_ h1
    intro y hy
    by_cases hb : y ∈ Metric.ball (0 : RealConeModel κ ι) 1
    · refine ⟨hb, ?_⟩
      intro hgy
      apply hy
      rw [hgExt_on y hb, hgy]
    · exfalso
      exact hy (hgExt_out y hb)
  -- Campanato constant identification at every point of the unit ball
  have hdec_eq : ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1, ∀ τ K : ℝ,
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
        IntegrableOn (fun y => (D.eval U y - τ) ^ 2)
          (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) volume ∧
        Real.sqrt ((ρ ^ d)⁻¹ * ∫ y in
          ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
          (D.eval U y - τ) ^ 2) ≤ K * ρ ^ α) →
      τ = gExt x := by
    intro x hx τ K hτdec
    have hτdec_fin : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
        IntegrableOn (fun y => (D.eval U y - τ) ^ 2)
          (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) volume ∧
        Real.sqrt ((ρ ^ Module.finrank ℝ (RealConeModel κ ι))⁻¹ *
          ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
            (D.eval U y - τ) ^ 2) ≤ K * ρ ^ α := by
      intro ρ hρ hρR
      obtain ⟨hi, hb⟩ := hτdec ρ hρ hρR
      refine ⟨hi, ?_⟩
      rw [hfin]
      exact hb
    have havg_tend := euclideanAvg_tendsto_of_coneDecay (κ := κ) (ι := ι) (β := β)
      hβ1 hx hmeas hα0 hτdec_fin
    have hseq : Tendsto (m7rseq (1 / 2 : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨m7rseq_tendsto_zero (1 / 2 : ℝ), ?_⟩
      exact Eventually.of_forall fun n => m7rseq_pos (by norm_num) n
    have havg_seq : Tendsto (fun n => m7Avg (D.eval U)
        (Metric.ball x (m7rseq (1 / 2 : ℝ) n))) atTop (𝓝 τ) :=
      havg_tend.comp hseq
    have hdyad : Tendsto (fun n => m7Avg (D.eval U)
        (Metric.ball x (m7rseq (1 / 2 : ℝ) n))) atTop (𝓝 (gExt x)) := by
      have hx1 : x ∈ Metric.ball (0 : RealConeModel κ ι) 1 := hx
      have hgx : gExt x = g' x := hgExt_on x hx1
      have h := hg'spec x hx
      rwa [← hgx] at h
    exact tendsto_nhds_unique havg_seq hdyad
  have hregular : ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 1 ∩ regularModel κ ι,
      gExt y = D.eval U y := by
    intro y hy
    have hy2 : y ∈ Metric.ball (0 : RealConeModel κ ι) 2 :=
      Metric.ball_subset_ball (by norm_num) hy.1
    have hcontY : ContinuousAt (D.eval U) y := hcontD.continuousAt
      ((isOpen_ball.inter isOpen_regularModel).mem_nhds ⟨hy2, hy.2⟩)
    have hgy : g' y = D.eval U y := hg'cont y hy.1 hcontY
    rw [hgExt_on y hy.1, hgy]
  have hholder : ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
      ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 1,
      |gExt x - gExt y| ≤ Cfin * (|f 0| + H₀ + ‖u.fst‖) *
        dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α := by
    intro x hx y hy
    have hgx : gExt x = g' x := hgExt_on x hx
    have hgy : gExt y = g' y := hgExt_on y hy
    rw [hgx, hgy]
    have h := hg'holder x hx y hy
    have hMnonneg : 0 ≤ |Mconst| := abs_nonneg _
    have hpow_nonneg : 0 ≤ dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk y) ^ α := Real.rpow_nonneg dist_nonneg α
    calc |g' x - g' y| ≤ Mconst * A * dist (ConeProduct.mk x : ConeProduct β ι)
          (ConeProduct.mk y) ^ α := h
      _ ≤ |Mconst| * A * dist (ConeProduct.mk x : ConeProduct β ι)
          (ConeProduct.mk y) ^ α := by
            gcongr
            exact le_abs_self Mconst
      _ = (|Mconst| * (2 * |C₀|)) * (|f 0| + H₀ + ‖u.fst‖) *
          dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α := by
            rw [hAdef, hNdef]
            ring
      _ ≤ Cfin * (|f 0| + H₀ + ‖u.fst‖) *
          dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α := by
            gcongr
  have hsup : ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
      |gExt x| ≤ Cfin * (|f 0| + H₀ + ‖u.fst‖) := by
    intro x hx
    obtain ⟨τ, K, hK0, hKbound, hρ⟩ := hest x hx H₀ hH0 (hlocalH x hx) D
    have hτg : τ = gExt x := hdec_eq x hx τ K hρ
    have hfx := hf_ball x hx
    have hS0 : 0 ≤ |f x| + H₀ + ‖u.fst‖ := by positivity
    have hsum : |f x| + H₀ + ‖u.fst‖ ≤ 2 * (|f 0| + H₀ + ‖u.fst‖) := by
      linarith [abs_nonneg (f 0), norm_nonneg u.fst, hfx]
    calc |gExt x| = |τ| := by rw [← hτg]
      _ ≤ |τ| + K := by linarith [hK0]
      _ ≤ C₀ * (|f x| + H₀ + ‖u.fst‖) := hKbound
      _ ≤ |C₀| * (|f x| + H₀ + ‖u.fst‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self C₀) hS0
      _ ≤ |C₀| * (2 * (|f 0| + H₀ + ‖u.fst‖)) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ ≤ Cfin * (|f 0| + H₀ + ‖u.fst‖) := by
        have h2 : 2 * |C₀| ≤ Cfin := hCfin_2C0
        nlinarith [abs_nonneg (f 0), hH0, norm_nonneg u.fst]
  have havg_full : ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
      Tendsto (fun r : ℝ => m7Avg (D.eval U) (Metric.ball x r))
        (𝓝[>] 0) (𝓝 (gExt x)) := by
    intro x hx
    obtain ⟨τ, K, hK0, hKA, hρ⟩ := huniform D x hx
    have hτg : τ = gExt x := hdec_eq x hx τ K hρ
    have hdec_fin : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
        IntegrableOn (fun y => (D.eval U y - τ) ^ 2)
          (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) volume ∧
        Real.sqrt ((ρ ^ Module.finrank ℝ (RealConeModel κ ι))⁻¹ *
          ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
            (D.eval U y - τ) ^ 2) ≤ K * ρ ^ α := by
      intro ρ hρ0 hρR
      obtain ⟨hi, hb⟩ := hρ ρ hρ0 hρR
      refine ⟨hi, ?_⟩
      rw [hfin]
      exact hb
    have h := euclideanAvg_tendsto_of_coneDecay (κ := κ) (ι := ι) (β := β)
      hβ1 hx hmeas hα0 hdec_fin
    rwa [hτg] at h
  refine ⟨gExt, hregular, hgExt_ae, hsup, hholder, havg_full, ?_, ?_⟩
  · intro x hx τ hτ
    obtain ⟨K, hK⟩ := hτ
    exact hdec_eq x hx τ K hK
  · intro x hx H hH Hx
    obtain ⟨τ, K, hK0, hKbound, hρ⟩ := hest x hx H hH Hx D
    have hτg : τ = gExt x := hdec_eq x hx τ K hρ
    have hmeasSet : MeasurableSet (ConeProduct.mk ⁻¹'
        Metric.ball (ConeProduct.mk x : ConeProduct β ι) (1 : ℝ)) :=
      (Metric.isOpen_ball.preimage
        (ConeProduct.lipschitzWith_mk (β := β) (κ := κ) (ι := ι)).continuous).measurableSet
    have hconeMeas : ∀ ρ : ℝ, MeasurableSet (ConeProduct.mk ⁻¹'
        Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) := by
      intro ρ
      exact (Metric.isOpen_ball.preimage
        (ConeProduct.lipschitzWith_mk (β := β) (κ := κ) (ι := ι)).continuous).measurableSet
    have hS0 : 0 ≤ |f x| + H + ‖u.fst‖ := by positivity
    have hKC : |gExt x| + K ≤ Cfin * (|f x| + H + ‖u.fst‖) := by
      calc |gExt x| + K = |τ| + K := by rw [← hτg]
        _ ≤ C₀ * (|f x| + H + ‖u.fst‖) := hKbound
        _ ≤ |C₀| * (|f x| + H + ‖u.fst‖) :=
          mul_le_mul_of_nonneg_right (le_abs_self C₀) hS0
        _ ≤ Cfin * (|f x| + H + ‖u.fst‖) :=
          mul_le_mul_of_nonneg_right hCfin_C0 hS0
    refine ⟨K, hK0, hKC, ?_⟩
    intro ρ hρ0 hρ1
    obtain ⟨hiU, hbU⟩ := hρ ρ hρ0 hρ1
    have hconeEq : ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ =
        {y : RealConeModel κ ι |
          dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < ρ} :=
      m2_coneProduct_preimage_ball_eq x ρ
    have hae_g : (fun y => (gExt y - gExt x) ^ 2) =ᵐ[
        volume.restrict (ConeProduct.mk ⁻¹' Metric.ball
          (ConeProduct.mk x : ConeProduct β ι) ρ)]
        (fun y => (D.eval U y - τ) ^ 2) := by
      filter_upwards [ae_restrict_of_ae hgExt_ae] with y hy
      rw [hy, ← hτg]
    have hiG : IntegrableOn (fun y => (gExt y - gExt x) ^ 2)
        (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) volume :=
      hiU.congr_fun_ae hae_g.symm
    have hint_eq : ∫ y in ConeProduct.mk ⁻¹' Metric.ball
          (ConeProduct.mk x : ConeProduct β ι) ρ, (gExt y - gExt x) ^ 2 =
        ∫ y in ConeProduct.mk ⁻¹' Metric.ball
          (ConeProduct.mk x : ConeProduct β ι) ρ, (D.eval U y - τ) ^ 2 := by
      refine setIntegral_congr_ae (hconeMeas ρ) ?_
      filter_upwards [hgExt_ae] with y hy _
      rw [hy, ← hτg]
    refine ⟨hiG, ?_⟩
    rw [hint_eq]
    exact hbU

end ConicalKahler.Sobolev.M5Pointwise
