module

public import ConicalKahler.Schauder.Approximation
public import ConicalKahler.Schauder.DivergenceFactor
public import ConicalKahler.Laplacian.WeakCovariantHessian
public import ConicalKahler.Sobolev.LogCutoffEnergy
public import ConicalKahler.Sobolev.ConeCutoffLaplacian

/-!
# Local intrinsic Hessian estimate for weak solutions of the cone Laplacian

Smooth approximation of an `L²` right-hand side by functions vanishing near the
singular strata, factorwise Bochner/cutoff estimates for smooth representatives,
the weak covariant Hessian in `L²`, and its `L²` bound on Euclidean-coordinate
balls.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.Prop25

open RealConeModel ConicalKahler.Sobolev.SwarmM2 ConicalKahler.Sobolev.SwarmM6
open ConicalKahler.Sobolev.SwarmM6Factor
open ConicalKahler.Sobolev.WeakCovariant
open ConicalKahler.IntrinsicHessian ConicalKahler.IntrinsicHessianOps

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The all-strata logarithmic cutoff on the real cone model. -/
noncomputable def chi (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) :
    RealConeModel κ ι → ℝ :=
  ConicalKahler.Sobolev.ConeCutoffLaplacian.modelCutProd e n Finset.univ

lemma chi_contDiff (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) : ContDiff ℝ ∞ (chi e n) := by
  unfold chi ConicalKahler.Sobolev.ConeCutoffLaplacian.modelCutProd
  exact (SwarmM10.contDiff_cutProd e n Finset.univ).comp (coordIso e).contDiff

lemma chi_nonneg (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (y : RealConeModel κ ι) :
    0 ≤ chi e n y :=
  SwarmM10.cutProd_nonneg e n Finset.univ (coordIso e y)

lemma chi_le_one (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (y : RealConeModel κ ι) :
    chi e n y ≤ 1 :=
  SwarmM10.cutProd_le_one e n Finset.univ (coordIso e y)

lemma chi_tsupport_subset_regular (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) :
    tsupport (chi e n) ⊆ regularModel κ ι := by
  intro y hy a
  have hy' : coordIso e y ∈ tsupport (SwarmM10.cutProd e n Finset.univ) := by
    have hsub : Function.support (fun z => SwarmM10.cutProd e n Finset.univ (coordIso e z)) ⊆
        (coordIso e) ⁻¹' tsupport (SwarmM10.cutProd e n Finset.univ) := by
      intro z hz
      exact subset_tsupport _ hz
    have hclosed : IsClosed ((coordIso e) ⁻¹' tsupport (SwarmM10.cutProd e n Finset.univ)) :=
      (isClosed_tsupport _).preimage (coordIso e).continuous
    exact closure_minimal hsub hclosed hy
  have hx := SwarmM10.cutProd_support_avoid e n Finset.univ hy' (Finset.mem_univ a)
  have hsq : planeSq (coneCoords e a).1 (coneCoords e a).2 (coordIso e y) ≠ 0 := by
    intro h0
    exact hx h0
  rw [M10VertexApprox.m10_planeSq_coordIso e a y] at hsq
  have hnorm : ‖y.cone a‖ ≠ 0 := by
    intro h0
    exact hsq (by simp [h0])
  exact norm_ne_zero_iff.mp hnorm

lemma chi_tendsto_one (e : RealConeIndex κ ι ≃ Fin d) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    Tendsto (fun n => chi e n y) atTop (𝓝 1) := by
  have hx := ConicalKahler.Sobolev.ConeCutoffLaplacian.coordIso_notMem_coneSingular_of_regular e
    (y := y) hy
  simpa [chi, ConicalKahler.Sobolev.ConeCutoffLaplacian.modelCutProd] using
    SwarmM10.tendsto_cutProd_univ e hx



lemma regular_of_notMem_coneSingular (e : RealConeIndex κ ι ≃ Fin d) {x : 𝔼}
    (hx : x ∉ coneSingular e) : ∀ a, ((coordIso e).symm x).cone a ≠ 0 := by
  intro a ha
  apply hx
  rw [coneSingular_eq]
  exact ⟨a, ha⟩

/-- Pointwise bound of the frame gradient by the Fréchet derivative. -/
lemma factorGradSq_le_fderiv (β : κ → ConeAngle) (a : κ)
    {f : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    factorGradSq β a f y ≤ (1 + ((β a).beta)⁻¹ ^ 2) * ‖fderiv ℝ f y‖ ^ 2 := by
  unfold factorGradSq
  have hX : |dir (vfX a) f y| ≤ ‖fderiv ℝ f y‖ := by
    have h := ContinuousLinearMap.le_opNorm (fderiv ℝ f y) (vfX a y)
    have hx := SwarmM2.norm_vfX (a := a) (y := y) (hy a)
    calc |dir (vfX a) f y| = ‖fderiv ℝ f y (vfX a y)‖ := by simp [dir]
      _ ≤ ‖fderiv ℝ f y‖ * ‖vfX a y‖ := h
      _ = ‖fderiv ℝ f y‖ := by rw [hx, mul_one]
  have hY : |dir (vfY β a) f y| ≤ ((β a).beta)⁻¹ * ‖fderiv ℝ f y‖ := by
    have h := ContinuousLinearMap.le_opNorm (fderiv ℝ f y) (vfY β a y)
    have hyv := SwarmM2.norm_vfY β (a := a) (y := y) (hy a)
    calc |dir (vfY β a) f y| = ‖fderiv ℝ f y (vfY β a y)‖ := by simp [dir]
      _ ≤ ‖fderiv ℝ f y‖ * ‖vfY β a y‖ := h
      _ = ‖fderiv ℝ f y‖ * ((β a).beta)⁻¹ := by rw [hyv]
      _ = ((β a).beta)⁻¹ * ‖fderiv ℝ f y‖ := by ring
  have hX2 : (dir (vfX a) f y) ^ 2 ≤ ‖fderiv ℝ f y‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hX 2
  have hY2 : (dir (vfY β a) f y) ^ 2 ≤
      (((β a).beta)⁻¹ * ‖fderiv ℝ f y‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hY 2
  have hY2' : (((β a).beta)⁻¹ * ‖fderiv ℝ f y‖) ^ 2 =
      ((β a).beta)⁻¹ ^ 2 * ‖fderiv ℝ f y‖ ^ 2 := by ring
  rw [hY2'] at hY2
  nlinarith

/-- Sum over all cone factors: `∑_a |∇_a f|² ≤ C_β ‖Df‖²`. -/
lemma sum_factorGradSq_le_fderiv (β : κ → ConeAngle)
    {f : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    ∑ a, factorGradSq β a f y ≤
      (∑ a, (1 + ((β a).beta)⁻¹ ^ 2)) * ‖fderiv ℝ f y‖ ^ 2 := by
  calc ∑ a, factorGradSq β a f y
      ≤ ∑ a, (1 + ((β a).beta)⁻¹ ^ 2) * ‖fderiv ℝ f y‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => factorGradSq_le_fderiv β a hy
    _ = (∑ a, (1 + ((β a).beta)⁻¹ ^ 2)) * ‖fderiv ℝ f y‖ ^ 2 := by
        rw [Finset.sum_mul]

/-- Integrability on a model ball of a continuous function. -/
lemma integrableOn_ball_of_continuous {f : RealConeModel κ ι → ℝ} {p : RealConeModel κ ι}
    {r : ℝ} (hf : Continuous f) : IntegrableOn f (ball p r) volume := by
  have hK : IsCompact (closedBall p r) := isCompact_closedBall p r
  exact (hf.continuousOn.integrableOn_compact hK).mono_set ball_subset_closedBall

lemma integrableOn_euclBall_of_continuous {f : 𝔼 → ℝ} {x : 𝔼} {r : ℝ}
    (hf : Continuous f) : IntegrableOn f (ball x r) volume := by
  have hK : IsCompact (closedBall x r) := isCompact_closedBall x r
  exact (hf.continuousOn.integrableOn_compact hK).mono_set ball_subset_closedBall

/-- The all-strata logarithmic cutoff has small factor gradient energy, controlled by
`coneEnergy`. -/
lemma integral_factorGradSq_chi_le_coneEnergy (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {r Rbig : ℝ}
    (hball : ball (coordIso e p) r ⊆ closedBall (0 : 𝔼) Rbig) (n : ℕ) (a : κ) :
    ∫ y in ball p r, factorGradSq β a (chi e n) y ≤
      ((∑ b, (1 + ((β b).beta)⁻¹ ^ 2)) / (coneCoeff β e).lam) *
        LogCutoffEnergy.coneEnergy β e Rbig n := by
  classical
  set C : ℝ := ∑ b, (1 + ((β b).beta)⁻¹ ^ 2) with hCdef
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun b _ => by positivity
  set cA := coneCoeff β e
  have hlam : 0 < cA.lam := cA.lam_pos
  let gchi : 𝔼 → 𝔼 := gradient (SwarmM10.cutProd e n Finset.univ)
  have hgrad_cont : Continuous gchi :=
    (toDual ℝ 𝔼).symm.continuous.comp
      ((SwarmM10.contDiff_cutProd e n Finset.univ).continuous_fderiv (by simp))
  -- Step 1: pointwise bound by `C ‖Dχ‖²`.
  have hpt : ∀ᵐ y ∂volume.restrict (ball p r),
      factorGradSq β a (chi e n) y ≤ C * ‖fderiv ℝ (chi e n) y‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hy
    have hsum := sum_factorGradSq_le_fderiv (β := β) (f := chi e n) hy
    have hsingle : factorGradSq β a (chi e n) y ≤ ∑ b, factorGradSq β b (chi e n) y :=
      Finset.single_le_sum (f := fun b => factorGradSq β b (chi e n) y)
        (fun b _ => factorGradSq_nonneg β b (chi e n) y) (Finset.mem_univ a)
    exact hsingle.trans (by simpa [C] using hsum)
  have hfd_cont : Continuous (fun y => fderiv ℝ (chi e n) y) :=
    (chi_contDiff e n).continuous_fderiv (by simp)
  have hRHS_cont : Continuous (fun y => C * ‖fderiv ℝ (chi e n) y‖ ^ 2) :=
    continuous_const.mul (hfd_cont.norm.pow 2)
  have hRHS_int : IntegrableOn (fun y => C * ‖fderiv ℝ (chi e n) y‖ ^ 2)
      (ball p r) volume := integrableOn_ball_of_continuous hRHS_cont
  have hgrad_cont_reg : ContinuousOn (factorGradSq β a (chi e n))
      (ball p r ∩ regularModel κ ι) := by
    have hv3 : ContDiffOn ℝ 3 (chi e n) (regularModel κ ι) :=
      (chi_contDiff e n).contDiffOn.of_le (by simp)
    have hp : ContinuousOn (factorP β a (chi e n)) (regularModel κ ι) :=
      (contDiffOn_factorP β a hv3).continuousOn
    have hq : ContinuousOn (factorQ β a (chi e n)) (regularModel κ ι) :=
      (contDiffOn_factorQ β a hv3).continuousOn
    have hsq : ContinuousOn (fun y => factorP β a (chi e n) y ^ 2 +
        factorQ β a (chi e n) y ^ 2) (regularModel κ ι) := (hp.pow 2).add (hq.pow 2)
    exact hsq.mono inter_subset_right
  have hgrad_meas : AEStronglyMeasurable (factorGradSq β a (chi e n))
      (volume.restrict (ball p r)) :=
    M2VertexLimit.m2_aestronglyMeasurable_of_continuousOn_inter_reg isOpen_ball.measurableSet hgrad_cont_reg
  have hLHS_int : IntegrableOn (factorGradSq β a (chi e n)) (ball p r) volume := by
    refine hRHS_int.mono' hgrad_meas ?_
    filter_upwards [hpt] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (factorGradSq_nonneg β a (chi e n) y)]
    exact hy
  have hstep1 : ∫ y in ball p r, factorGradSq β a (chi e n) y ≤
      C * ∫ y in ball p r, ‖fderiv ℝ (chi e n) y‖ ^ 2 := by
    have h := integral_mono_ae hLHS_int hRHS_int hpt
    rwa [integral_const_mul] at h
  -- Step 2: change to Euclidean coordinates and gradient.
  have hchange : ∫ y in ball p r, ‖fderiv ℝ (chi e n) y‖ ^ 2 =
      ∫ x in ball (coordIso e p) r, ‖gchi x‖ ^ 2 := by
    rw [m9_setIntegral_coordIso e p r (fun y => ‖fderiv ℝ (chi e n) y‖ ^ 2)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hg := m9_gradient_comp_coordIso_norm e (chi e n) x
    have hfun : (fun y => chi e n ((coordIso e).symm y)) =
        SwarmM10.cutProd e n Finset.univ := by
      funext y
      simp [chi, ConicalKahler.Sobolev.ConeCutoffLaplacian.modelCutProd]
    rw [hfun] at hg
    exact (congrArg (fun t : ℝ => t ^ 2) hg).symm
  -- Step 3: coercivity bounds the Euclidean gradient energy by `coneEnergy`.
  have hEu_int : IntegrableOn (fun x => ‖gchi x‖ ^ 2)
      (ball (coordIso e p) r) volume := integrableOn_euclBall_of_continuous (hgrad_cont.norm.pow 2)
  have hcone_nonneg : ∀ᵐ x ∂volume,
      0 ≤ coneGradNormSq β e x (gchi x) := by
    filter_upwards [ae_notMem_coneSingular e, cA.coercive] with x hx hc
    rw [coneGradNormSq_eq β e (regular_of_notMem_coneSingular e hx) (gchi x)]
    exact (mul_nonneg cA.lam_pos.le (sq_nonneg _)).trans (hc _)
  have hcone_meas : AEStronglyMeasurable (fun x => coneGradNormSq β e x (gchi x))
      (volume.restrict (ball (coordIso e p) r)) := by
    have h1 : AEStronglyMeasurable (fun x => cA.A x (gchi x))
        (volume.restrict (ball (coordIso e p) r)) :=
      cA.aestronglyMeasurable_apply hgrad_cont.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x => ⟪cA.A x (gchi x), gchi x⟫_ℝ)
        (volume.restrict (ball (coordIso e p) r)) :=
      h1.inner hgrad_cont.aestronglyMeasurable
    refine h2.congr ?_
    filter_upwards [ae_restrict_of_ae (ae_notMem_coneSingular e)] with x hx
    exact (coneGradNormSq_eq β e (regular_of_notMem_coneSingular e hx) (gchi x)).symm
  have hcone_bdd : ∀ᵐ x ∂volume.restrict (ball (coordIso e p) r),
      ‖coneGradNormSq β e x (gchi x)‖ ≤ cA.Λ * ‖gchi x‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae (ae_notMem_coneSingular e),
      ae_restrict_of_ae cA.coercive, ae_restrict_of_ae cA.bounded] with x hx hc hb
    have hval : coneGradNormSq β e x (gchi x) = ⟪cA.A x (gchi x), gchi x⟫_ℝ :=
      coneGradNormSq_eq β e (regular_of_notMem_coneSingular e hx) (gchi x)
    have hnn : 0 ≤ ⟪cA.A x (gchi x), gchi x⟫_ℝ :=
      (mul_nonneg cA.lam_pos.le (sq_nonneg _)).trans (hc _)
    rw [Real.norm_eq_abs, hval, abs_of_nonneg hnn]
    exact hb _
  have hcone_int : IntegrableOn (fun x => coneGradNormSq β e x (gchi x))
      (ball (coordIso e p) r) volume :=
    (hEu_int.const_mul cA.Λ).mono' hcone_meas hcone_bdd
  have hstep3 : ∫ x in ball (coordIso e p) r, ‖gchi x‖ ^ 2 ≤
      (1 / cA.lam) * ∫ x in ball (coordIso e p) r, coneGradNormSq β e x (gchi x) := by
    have hcoer : ∀ᵐ x ∂volume.restrict (ball (coordIso e p) r),
        cA.lam * ‖gchi x‖ ^ 2 ≤ coneGradNormSq β e x (gchi x) := by
      filter_upwards [ae_restrict_of_ae (ae_notMem_coneSingular e),
        ae_restrict_of_ae cA.coercive] with x hx hc
      rw [coneGradNormSq_eq β e (regular_of_notMem_coneSingular e hx) (gchi x)]
      exact hc _
    have hmono := integral_mono_ae (hEu_int.const_mul cA.lam) hcone_int hcoer
    rw [integral_const_mul] at hmono
    calc ∫ x in ball (coordIso e p) r, ‖gchi x‖ ^ 2
        = (1 / cA.lam) * (cA.lam * ∫ x in ball (coordIso e p) r, ‖gchi x‖ ^ 2) := by
            field_simp [hlam.ne']
      _ ≤ (1 / cA.lam) * ∫ x in ball (coordIso e p) r, coneGradNormSq β e x (gchi x) := by
            gcongr
  -- Step 4: enlarge the ball to `closedBall 0 Rbig`.
  have hEu_big : IntegrableOn (fun x => ‖gchi x‖ ^ 2) (closedBall (0 : 𝔼) Rbig) volume :=
    (hgrad_cont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 Rbig)
  have hcone_meas_big : AEStronglyMeasurable (fun x => coneGradNormSq β e x (gchi x))
      (volume.restrict (closedBall (0 : 𝔼) Rbig)) := by
    have h1 : AEStronglyMeasurable (fun x => cA.A x (gchi x))
        (volume.restrict (closedBall (0 : 𝔼) Rbig)) :=
      cA.aestronglyMeasurable_apply hgrad_cont.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x => ⟪cA.A x (gchi x), gchi x⟫_ℝ)
        (volume.restrict (closedBall (0 : 𝔼) Rbig)) :=
      h1.inner hgrad_cont.aestronglyMeasurable
    refine h2.congr ?_
    filter_upwards [ae_restrict_of_ae (ae_notMem_coneSingular e)] with x hx
    exact (coneGradNormSq_eq β e (regular_of_notMem_coneSingular e hx) (gchi x)).symm
  have hcone_bdd_big : ∀ᵐ x ∂volume.restrict (closedBall (0 : 𝔼) Rbig),
      ‖coneGradNormSq β e x (gchi x)‖ ≤ cA.Λ * ‖gchi x‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae (ae_notMem_coneSingular e),
      ae_restrict_of_ae cA.coercive, ae_restrict_of_ae cA.bounded] with x hx hc hb
    have hval : coneGradNormSq β e x (gchi x) = ⟪cA.A x (gchi x), gchi x⟫_ℝ :=
      coneGradNormSq_eq β e (regular_of_notMem_coneSingular e hx) (gchi x)
    have hnn : 0 ≤ ⟪cA.A x (gchi x), gchi x⟫_ℝ :=
      (mul_nonneg cA.lam_pos.le (sq_nonneg _)).trans (hc _)
    rw [Real.norm_eq_abs, hval, abs_of_nonneg hnn]
    exact hb _
  have hcone_big : IntegrableOn (fun x => coneGradNormSq β e x (gchi x))
      (closedBall (0 : 𝔼) Rbig) volume :=
    (hEu_big.const_mul cA.Λ).mono' hcone_meas_big hcone_bdd_big
  have hstep4 : ∫ x in ball (coordIso e p) r, coneGradNormSq β e x (gchi x) ≤
      ∫ x in closedBall (0 : 𝔼) Rbig, coneGradNormSq β e x (gchi x) := by
    refine setIntegral_mono_set hcone_big ?_ (Eventually.of_forall hball)
    filter_upwards [ae_restrict_of_ae (ae_notMem_coneSingular e),
      ae_restrict_of_ae cA.coercive] with x hx hc
    rw [coneGradNormSq_eq β e (regular_of_notMem_coneSingular e hx) (gchi x)]
    exact (mul_nonneg cA.lam_pos.le (sq_nonneg _)).trans (hc _)
  have hcone_eq_ae : (fun x => coneGradNormSq β e x (gchi x))
      =ᵐ[volume.restrict (closedBall (0 : 𝔼) Rbig)]
      (fun x => ⟪cA.A x (gchi x), gchi x⟫_ℝ) := by
    filter_upwards [ae_restrict_of_ae (ae_notMem_coneSingular e)] with x hx
    exact coneGradNormSq_eq β e (regular_of_notMem_coneSingular e hx) (gchi x)
  have hcone_eq : LogCutoffEnergy.coneEnergy β e Rbig n =
      ∫ x in closedBall (0 : 𝔼) Rbig, coneGradNormSq β e x (gchi x) := by
    change (∫ x in closedBall (0 : 𝔼) Rbig, ⟪cA.A x (gchi x), gchi x⟫_ℝ) = _
    exact integral_congr_ae hcone_eq_ae.symm
  rw [hcone_eq]
  calc ∫ y in ball p r, factorGradSq β a (chi e n) y
      ≤ C * ∫ y in ball p r, ‖fderiv ℝ (chi e n) y‖ ^ 2 := hstep1
    _ = C * ∫ x in ball (coordIso e p) r, ‖gchi x‖ ^ 2 := by rw [hchange]
    _ ≤ C * ((1 / cA.lam) * ∫ x in ball (coordIso e p) r, coneGradNormSq β e x (gchi x)) := by
          gcongr
    _ ≤ C * ((1 / cA.lam) * ∫ x in closedBall (0 : 𝔼) Rbig, coneGradNormSq β e x (gchi x)) := by
          gcongr
    _ = (C / cA.lam) * ∫ x in closedBall (0 : 𝔼) Rbig, coneGradNormSq β e x (gchi x) := by
          field_simp [hlam.ne']


/-- All factorwise Hessian/gradient quantities agree at a point when the functions agree
eventually near that point. -/
lemma factor_data_congr_of_eventuallyEq (β : κ → ConeAngle) (a : κ)
    {U V : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hUV : U =ᶠ[𝓝 y] V) :
    factorP β a U y = factorP β a V y ∧
    factorQ β a U y = factorQ β a V y ∧
    factorA β a U y = factorA β a V y ∧
    factorB β a U y = factorB β a V y ∧
    factorC β a U y = factorC β a V y ∧
    factorLap β a U y = factorLap β a V y ∧
    factorGradSq β a U y = factorGradSq β a V y ∧
    factorHessNormSq β a U y = factorHessNormSq β a V y := by
  have hXraw : dir (vfX a) U y = dir (vfX a) V y := by
    unfold dir
    rw [hUV.fderiv_eq]
  have hYraw : dir (vfY β a) U y = dir (vfY β a) V y := by
    unfold dir
    rw [hUV.fderiv_eq]
  have hXder : (fun z => (fderiv ℝ U z) (vfX a z)) =ᶠ[𝓝 y]
      (fun z => (fderiv ℝ V z) (vfX a z)) := by
    filter_upwards [hUV.eventuallyEq_nhds] with z hz
    rw [hz.fderiv_eq]
  have hYder : (fun z => (fderiv ℝ U z) (vfY β a z)) =ᶠ[𝓝 y]
      (fun z => (fderiv ℝ V z) (vfY β a z)) := by
    filter_upwards [hUV.eventuallyEq_nhds] with z hz
    rw [hz.fderiv_eq]
  have hA : factorA β a U y = factorA β a V y := by
    simp only [factorA]
    change (fderiv ℝ (fun z => (fderiv ℝ U z) (vfX a z)) y) (vfX a y) =
      (fderiv ℝ (fun z => (fderiv ℝ V z) (vfX a z)) y) (vfX a y)
    rw [hXder.fderiv_eq]
  have hB : factorB β a U y = factorB β a V y := by
    simp only [factorB]
    change (fderiv ℝ (fun z => (fderiv ℝ U z) (vfY β a z)) y) (vfX a y) =
      (fderiv ℝ (fun z => (fderiv ℝ V z) (vfY β a z)) y) (vfX a y)
    rw [hYder.fderiv_eq]
  have hYY : dir (vfY β a) (dir (vfY β a) U) y =
      dir (vfY β a) (dir (vfY β a) V) y := by
    simp only [dir]
    change (fderiv ℝ (fun z => (fderiv ℝ U z) (vfY β a z)) y) (vfY β a y) =
      (fderiv ℝ (fun z => (fderiv ℝ V z) (vfY β a z)) y) (vfY β a y)
    rw [hYder.fderiv_eq]
  have hC : factorC β a U y = factorC β a V y := by
    simp only [factorC]
    rw [hYY, hXraw]
  have hAraw : dir (vfX a) (dir (vfX a) U) y = dir (vfX a) (dir (vfX a) V) y := by
    simpa [factorA] using hA
  have hLap : factorLap β a U y = factorLap β a V y := by
    simp only [factorLap]
    rw [hAraw, hXraw, hYY]
  have hGrad : factorGradSq β a U y = factorGradSq β a V y := by
    simp only [factorGradSq]
    rw [hXraw, hYraw]
  have hHess : factorHessNormSq β a U y = factorHessNormSq β a V y := by
    simp only [factorHessNormSq]
    rw [hA, hB, hC]
  exact ⟨hXraw, hYraw, hA, hB, hC, hLap, hGrad, hHess⟩

/-- Multiplying by a smooth compactly supported cutoff supported strictly inside `ball p R`
turns a function smooth on `ball p R ∩ regularModel` into one smooth on the whole regular set. -/
lemma contDiffOn_infty_mul_of_tsupport_subset_ball (ρ U : RealConeModel κ ι → ℝ)
    {p : RealConeModel κ ι} {R r : ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρsupp : tsupport ρ ⊆ closedBall p r) (hrR : r < R)
    (hU : ContDiffOn ℝ ∞ U (ball p R ∩ regularModel κ ι)) :
    ContDiffOn ℝ ∞ (fun y => ρ y * U y) (regularModel κ ι) := by
  intro y hy
  by_cases hyR : y ∈ ball p R
  · have hUat : ContDiffAt ℝ ∞ U y :=
      hU.contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds ⟨hyR, hy⟩)
    exact ((hρ.contDiffAt).mul hUat).contDiffWithinAt
  · have hyRge : R ≤ ‖y - p‖ := by
      have h1 : ¬ ‖y - p‖ < R := by
        intro hlt
        apply hyR
        rw [Metric.mem_ball, dist_eq_norm]
        exact hlt
      linarith
    have hpos : 0 < ‖y - p‖ - r := by linarith
    have hev : (fun z => ρ z * U z) =ᶠ[𝓝 y] 0 := by
      filter_upwards [Metric.ball_mem_nhds y hpos] with z hz
      have hzout : z ∉ closedBall p r := by
        intro hmem
        have hd1 : dist z y < ‖y - p‖ - r := by
          simpa [Metric.mem_ball, dist_comm] using hz
        have hd2 : dist z p ≤ r := by
          simpa [Metric.mem_closedBall] using hmem
        have hdp : dist y p = ‖y - p‖ := dist_eq_norm y p
        have htri : dist y p ≤ dist y z + dist z p := dist_triangle y z p
        have hd1' : dist y z < ‖y - p‖ - r := by simpa [dist_comm] using hd1
        linarith
      have hρz : ρ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzout (hρsupp h))
      simp [hρz]
    exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev).contDiffWithinAt


/-- Bounds for the gradient and factor Laplacian of a smooth representative on the support
of a cutoff contained in `closedBall p r` with `r ≤ R/2`.  Near the singular set this is
`m7v_near_harmonic_bounds`; away from it, compactness. -/
lemma m4_tsupport_bounds [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {p : RealConeModel κ ι} {R r : ℝ} (hR : 0 < R) (hrR : r ≤ R / 2) (hrpos : 0 ≤ r)
    {f : RealConeModel κ ι → ℝ}
    (hfzero : ∃ ε : ℝ, 0 < ε ∧ ∀ y, (∃ a, ‖y.cone a‖ < ε) → f y = 0)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) R)]
      fun x => f ((coordIso e).symm x))
    {v : L2Pair volume (ball (coordIso e p) R)}
    (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U)
    (hUinf : ContDiffOn ℝ ∞ U (ball p R ∩ regularModel κ ι))
    {η : RealConeModel κ ι → ℝ} (hηs : HasCompactSupport η)
    (hηsupp : tsupport η ⊆ closedBall p r) (a : κ) :
    ∃ MG ML : ℝ, 0 ≤ MG ∧ 0 ≤ ML ∧
      ∀ y ∈ regularModel κ ι, y ∈ tsupport η →
        factorGradSq β a U y ≤ MG ∧ |factorLap β a U y| ≤ ML := by
  classical
  obtain ⟨ε, hε0, hfz⟩ := hfzero
  have hηsupp' : tsupport η ⊆ closedBall p (R / 2) :=
    hηsupp.trans (closedBall_subset_closedBall hrR)
  obtain ⟨M0, M1, M2, hM00, hM10, hM20, hbound⟩ :=
    M7VertexBounds.m7v_near_harmonic_bounds hd β hβ e hR hε0 (p := p) (R := R)
      (f := f) hfz hF hv hU (η := η) hηsupp'
  set CB : ℝ := ∑ b, (1 + ((β b).beta)⁻¹ ^ 2) with hCB
  have hCB0 : 0 ≤ CB := by
    dsimp [CB]; exact Finset.sum_nonneg fun b _ => by positivity
  -- compact piece away from the singular ε-neighbourhood
  let K : Set (RealConeModel κ ι) :=
    {y | y ∈ tsupport η ∧ ∀ b : κ, ε / 2 ≤ ‖y.cone b‖}
  have hKclosed : IsClosed K := by
    have hSclosed : IsClosed {y : RealConeModel κ ι | ∀ b : κ, ε / 2 ≤ ‖y.cone b‖} := by
      have hset : {y : RealConeModel κ ι | ∀ b : κ, ε / 2 ≤ ‖y.cone b‖} =
          ⋂ b : κ, {y : RealConeModel κ ι | ε / 2 ≤ ‖y.cone b‖} := by
        ext y; simp
      rw [hset]
      exact isClosed_iInter fun b => isClosed_le continuous_const
        ((continuous_cone b).norm)
    exact (isClosed_tsupport η).inter hSclosed
  have hKcompact : IsCompact K :=
    hηs.isCompact.of_isClosed_subset hKclosed (fun y hy => hy.1)
  have hrRlt : r < R := lt_of_le_of_lt hrR (by linarith)
  have hKsub : K ⊆ ball p R ∩ regularModel κ ι := by
    intro y hy
    refine ⟨?_, ?_⟩
    · exact Metric.closedBall_subset_ball hrRlt (hηsupp hy.1)
    · intro b
      have hle := hy.2 b
      have hpos : 0 < ‖y.cone b‖ := lt_of_lt_of_le (by positivity) hle
      exact norm_ne_zero_iff.mp hpos.ne'
  have hSopen : IsOpen (ball p R ∩ regularModel κ ι) :=
    Metric.isOpen_ball.inter isOpen_regularModel
  have hU2 : ContDiffOn ℝ 2 U (ball p R ∩ regularModel κ ι) := hUinf.of_le (by simp)
  have hDcont : ContinuousOn (fun y => |factorLap β a U y|)
      (ball p R ∩ regularModel κ ι) := by
    have hraw : ContinuousOn (fun y => (D2Op.lap a : D2Op β ι).eval U y)
        (ball p R ∩ regularModel κ ι) :=
      continuousOn_eval (β := β) (D2Op.lap a) (O := ball p R) Metric.isOpen_ball hU2
    refine (hraw.abs).congr fun y hy => ?_
    have hyreg : y ∈ regularModel κ ι := hy.2
    have hyopen : y ∈ ball p R ∩ regularModel κ ι := hy
    have hv2 : ContDiffAt ℝ 2 U y := hU2.contDiffAt (hSopen.mem_nhds hyopen)
    rw [factorLap_eq_D2Op_lap β a hv2 hyreg]
  have hfdcont : ContinuousOn (fun y => ‖fderiv ℝ U y‖)
      (ball p R ∩ regularModel κ ι) := by
    have hU1 : ContDiffOn ℝ 1 U (ball p R ∩ regularModel κ ι) := hUinf.of_le (by simp)
    exact (hU1.continuousOn_fderiv_of_isOpen hSopen le_rfl).norm
  obtain ⟨B2, hB2⟩ := hKcompact.exists_bound_of_continuousOn (hDcont.mono hKsub)
  obtain ⟨B1, hB1⟩ := hKcompact.exists_bound_of_continuousOn (hfdcont.mono hKsub)
  have hB1' : ∀ y ∈ K, ‖fderiv ℝ U y‖ ≤ max B1 0 := by
    intro y hy
    have h := hB1 y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hB2' : ∀ y ∈ K, |factorLap β a U y| ≤ max B2 0 := by
    intro y hy
    have h := hB2 y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  set MG : ℝ := max (CB * M1 ^ 2) (CB * (max B1 0) ^ 2)
  set ML : ℝ := max M2 (max B2 0)
  have hMG0 : 0 ≤ MG := by
    dsimp [MG]
    have : 0 ≤ CB * M1 ^ 2 := mul_nonneg hCB0 (sq_nonneg _)
    exact le_trans this (le_max_left _ _)
  have hML0 : 0 ≤ ML := le_trans hM20 (le_max_left _ _)
  refine ⟨MG, ML, hMG0, hML0, ?_⟩
  intro y hyreg hyη
  have hgrad_le : factorGradSq β a U y ≤ CB * ‖fderiv ℝ U y‖ ^ 2 := by
    have hsum := sum_factorGradSq_le_fderiv (β := β) (f := U) hyreg
    have hsingle : factorGradSq β a U y ≤ ∑ b, factorGradSq β b U y :=
      Finset.single_le_sum (f := fun b => factorGradSq β b U y)
        (fun b _ => factorGradSq_nonneg β b U y) (Finset.mem_univ a)
    exact hsingle.trans (by simpa [CB] using hsum)
  by_cases hnear : ∃ b : κ, ‖y.cone b‖ < ε / 2
  · obtain ⟨-, hfd, hD⟩ := hbound y hnear hyη hyreg
    constructor
    · refine hgrad_le.trans ?_
      have hsq : ‖fderiv ℝ U y‖ ^ 2 ≤ M1 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hfd 2
      exact mul_le_mul_of_nonneg_left hsq hCB0 |>.trans (le_max_left _ _)
    · have hyR : y ∈ ball p R := Metric.closedBall_subset_ball hrRlt (hηsupp hyη)
      have hv2 : ContDiffAt ℝ 2 U y :=
        hU2.contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds ⟨hyR, hyreg⟩)
      have hlap_eq : factorLap β a U y = (D2Op.lap a : D2Op β ι).eval U y :=
        factorLap_eq_D2Op_lap β a hv2 hyreg
      rw [hlap_eq]
      exact (hD (D2Op.lap a)).trans (le_max_left _ _)
  · have hfar : ∀ b : κ, ε / 2 ≤ ‖y.cone b‖ := by
      intro b
      have := not_exists.mp hnear b
      exact le_of_not_gt this
    have hyK : y ∈ K := ⟨hyη, hfar⟩
    constructor
    · refine hgrad_le.trans ?_
      have hsq : ‖fderiv ℝ U y‖ ^ 2 ≤ (max B1 0) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hB1' y hyK) 2
      exact mul_le_mul_of_nonneg_left hsq hCB0 |>.trans (le_max_right _ _)
    · exact (hB2' y hyK).trans (le_max_right _ _)


lemma factorGradSq_eq_zero_of_notMem_tsupport (β : κ → ConeAngle) (a : κ)
    {f : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∉ tsupport f) :
    factorGradSq β a f y = 0 := by
  have hzero : f =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
  have hfd : fderiv ℝ f y = 0 := by
    rw [hzero.fderiv_eq]
    simp
  simp [factorGradSq, factorP, factorQ, dir, hfd]

/-- Product expansion for the squared frame gradient. -/
lemma factorGradSq_mul (β : κ → ConeAngle) (a : κ)
    {f g : RealConeModel κ ι → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (y : RealConeModel κ ι) :
    factorGradSq β a (fun z => f z * g z) y =
      (g y) ^ 2 * factorGradSq β a f y + (f y) ^ 2 * factorGradSq β a g y +
        2 * f y * g y *
          (dir (vfX a) f y * dir (vfX a) g y +
            dir (vfY β a) f y * dir (vfY β a) g y) := by
  have hmulX : dir (vfX a) (fun z => f z * g z) y =
      f y * dir (vfX a) g y + g y * dir (vfX a) f y := by
    simp only [dir]
    change fderiv ℝ (f * g) y (vfX a y) =
      f y * fderiv ℝ g y (vfX a y) + g y * fderiv ℝ f y (vfX a y)
    rw [fderiv_mul (hf y) (hg y)]
    simp [add_comm]
  have hmulY : dir (vfY β a) (fun z => f z * g z) y =
      f y * dir (vfY β a) g y + g y * dir (vfY β a) f y := by
    simp only [dir]
    change fderiv ℝ (f * g) y (vfY β a y) =
      f y * fderiv ℝ g y (vfY β a y) + g y * fderiv ℝ f y (vfY β a y)
    rw [fderiv_mul (hf y) (hg y)]
    simp [add_comm]
  simp only [factorGradSq, hmulX, hmulY]
  ring

/-- Integrability of `factorGradSq` for a smooth compactly supported function. -/
lemma integrable_factorGradSq_of_contDiff_compact (β : κ → ConeAngle) (a : κ)
    {η : RealConeModel κ ι → ℝ} (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η) :
    Integrable (factorGradSq β a η) := by
  classical
  have hfd_cont : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  have hfd_comp : HasCompactSupport (fderiv ℝ η) := by
    -- fderiv is zero on an open neighbourhood of the complement of the support
    refine HasCompactSupport.of_support_subset_isCompact hηs.isCompact ?_
    intro y hy
    by_contra hyt
    have hzero : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyt
    have hfd0 : fderiv ℝ η y = 0 := by
      rw [hzero.fderiv_eq]
      simp
    exact hy hfd0
  have hRint : Integrable (fun y => ‖fderiv ℝ η y‖ ^ 2) := by
    have hcont_sq : Continuous (fun y => ‖fderiv ℝ η y‖ ^ 2) := hfd_cont.norm.pow 2
    have hIntOn : IntegrableOn (fun y => ‖fderiv ℝ η y‖ ^ 2) (tsupport η) volume :=
      hcont_sq.continuousOn.integrableOn_compact hηs.isCompact
    have hsupp : Function.support (fun y => ‖fderiv ℝ η y‖ ^ 2) ⊆ tsupport η := by
      intro y hy
      by_contra hyt
      have hzero : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyt
      have hfd0 : fderiv ℝ η y = 0 := by
        rw [hzero.fderiv_eq]
        simp
      exact hy (by simp [hfd0])
    exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hIntOn
  set CB : ℝ := ∑ b, (1 + ((β b).beta)⁻¹ ^ 2) with hCB
  have hCB0 : 0 ≤ CB := by
    dsimp [CB]; exact Finset.sum_nonneg fun b _ => by positivity
  have hmeas : AEStronglyMeasurable (factorGradSq β a η) volume := by
    have hv3 : ContDiffOn ℝ 3 η (regularModel κ ι) := hη.contDiffOn.of_le (by simp)
    have hp : ContinuousOn (factorP β a η) (regularModel κ ι) :=
      (contDiffOn_factorP β a hv3).continuousOn
    have hq : ContinuousOn (factorQ β a η) (regularModel κ ι) :=
      (contDiffOn_factorQ β a hv3).continuousOn
    have hsq : ContinuousOn (factorGradSq β a η) (regularModel κ ι) := by
      change ContinuousOn (fun y => factorP β a η y ^ 2 + factorQ β a η y ^ 2) _
      exact (hp.pow 2).add (hq.pow 2)
    have h1 := M2VertexLimit.m2_aestronglyMeasurable_of_continuousOn_inter_reg
      (S := (univ : Set (RealConeModel κ ι))) MeasurableSet.univ
      (by simpa using hsq)
    simpa using h1
  refine (hRint.const_mul CB).mono' hmeas ?_
  filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (factorGradSq_nonneg β a η y)]
  have hsum := sum_factorGradSq_le_fderiv (β := β) (f := η) hy
  have hsingle : factorGradSq β a η y ≤ ∑ b, factorGradSq β b η y :=
    Finset.single_le_sum (f := fun b => factorGradSq β b η y)
      (fun b _ => factorGradSq_nonneg β b η y) (Finset.mem_univ a)
  exact hsingle.trans (by simpa [CB] using hsum)

lemma factorGradSq_mul_le_two (β : κ → ConeAngle) (a : κ)
    {f g : RealConeModel κ ι → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (y : RealConeModel κ ι) :
    factorGradSq β a (fun z => f z * g z) y ≤
      2 * (g y) ^ 2 * factorGradSq β a f y + 2 * (f y) ^ 2 * factorGradSq β a g y := by
  have hmulX : dir (vfX a) (fun z => f z * g z) y =
      f y * dir (vfX a) g y + g y * dir (vfX a) f y := by
    simp only [dir]
    change fderiv ℝ (f * g) y (vfX a y) =
      f y * fderiv ℝ g y (vfX a y) + g y * fderiv ℝ f y (vfX a y)
    rw [fderiv_mul (hf y) (hg y)]
    simp [add_comm]
  have hmulY : dir (vfY β a) (fun z => f z * g z) y =
      f y * dir (vfY β a) g y + g y * dir (vfY β a) f y := by
    simp only [dir]
    change fderiv ℝ (f * g) y (vfY β a y) =
      f y * fderiv ℝ g y (vfY β a y) + g y * fderiv ℝ f y (vfY β a y)
    rw [fderiv_mul (hf y) (hg y)]
    simp [add_comm]
  have hXsq : (f y * dir (vfX a) g y + g y * dir (vfX a) f y) ^ 2 ≤
      2 * (f y) ^ 2 * (dir (vfX a) g y) ^ 2 +
        2 * (g y) ^ 2 * (dir (vfX a) f y) ^ 2 := by
    nlinarith [sq_nonneg (f y * dir (vfX a) g y - g y * dir (vfX a) f y)]
  have hYsq : (f y * dir (vfY β a) g y + g y * dir (vfY β a) f y) ^ 2 ≤
      2 * (f y) ^ 2 * (dir (vfY β a) g y) ^ 2 +
        2 * (g y) ^ 2 * (dir (vfY β a) f y) ^ 2 := by
    nlinarith [sq_nonneg (f y * dir (vfY β a) g y - g y * dir (vfY β a) f y)]
  simp only [factorGradSq, hmulX, hmulY]
  nlinarith

/-- A function continuous on the regular locus, globally bounded and vanishing outside a
closed ball is integrable (Lebesgue measure). -/
lemma integrable_of_contOn_regular_bound_zero {f : RealConeModel κ ι → ℝ}
    (hcont : ContinuousOn f (regularModel κ ι)) {M R0 : ℝ}
    (hb : ∀ᵐ y ∂volume, |f y| ≤ M) (hz : ∀ y, R0 < ‖y‖ → f y = 0) :
    Integrable f volume :=
  SwarmM6.integrable_of_ae_bound_of_ae_zero_outside
    (SwarmM6.aestronglyMeasurable_of_continuousOn_regular hcont) hb
    (Eventually.of_forall fun y hy => hz y hy)

lemma integrable_sq_of_contDiff_compact {η : RealConeModel κ ι → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η) :
    Integrable (fun y => η y ^ 2) := by
  have hcont : Continuous (fun y => η y ^ 2) := hη.continuous.pow 2
  have hIntOn : IntegrableOn (fun y => η y ^ 2) (tsupport η) volume :=
    hcont.continuousOn.integrableOn_compact hηs.isCompact
  have hsupp : Function.support (fun y => η y ^ 2) ⊆ tsupport η := by
    intro y hy
    by_contra hnot
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot])
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hIntOn

/-- Fatou's lemma in real form for nonnegative functions with a uniform bound on the integrals. -/
lemma m4_fatou_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {F : α → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hnonneg : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hint : ∀ n, Integrable (f n) μ)
    (hmeas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hFmeas : AEStronglyMeasurable F μ)
    (hFnonneg : ∀ᵐ x ∂μ, 0 ≤ F x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hbound : ∀ᶠ n in atTop, ∫ x, f n x ∂μ ≤ B) :
    Integrable F μ ∧ ∫ x, F x ∂μ ≤ B := by
  let G : ℕ → α → ℝ≥0∞ := fun n x => ENNReal.ofReal (f n x)
  let Ginf : α → ℝ≥0∞ := fun x => ENNReal.ofReal (F x)
  have hG_meas : ∀ n, AEMeasurable (G n) μ := fun n =>
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hmeas n).aemeasurable
  have hFatou : ∫⁻ x, Ginf x ∂μ ≤ liminf (fun n => ∫⁻ x, G n x ∂μ) atTop := by
    have hliminf : Ginf =ᵐ[μ] fun x => liminf (fun n => G n x) atTop := by
      filter_upwards [hlim] with x hx
      have hcont := (ENNReal.continuous_ofReal.tendsto (F x)).comp hx
      exact hcont.liminf_eq.symm
    rw [lintegral_congr_ae hliminf]
    exact lintegral_liminf_le' hG_meas
  have hG_eq : ∀ n, ∫⁻ x, G n x ∂μ = ENNReal.ofReal (∫ x, f n x ∂μ) := fun n =>
    (ofReal_integral_eq_lintegral_ofReal (hint n) (hnonneg n)).symm
  have hterm_le : ∀ᶠ n in atTop, ∫⁻ x, G n x ∂μ ≤ ENNReal.ofReal B := by
    filter_upwards [hbound] with n hn
    rw [hG_eq n]
    exact ENNReal.ofReal_le_ofReal hn
  have hliminf_le' : liminf (fun n => ∫⁻ x, G n x ∂μ) atTop ≤ ENNReal.ofReal B :=
    liminf_le_of_frequently_le hterm_le.frequently
  have hlin : ∫⁻ x, Ginf x ∂μ ≤ ENNReal.ofReal B := hFatou.trans hliminf_le'
  have hfin : HasFiniteIntegral F μ :=
    (hasFiniteIntegral_iff_ofReal hFnonneg).mpr (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)
  have hintF : Integrable F μ := ⟨hFmeas, hfin⟩
  refine ⟨hintF, ?_⟩
  have hint_eq := integral_eq_lintegral_of_nonneg_ae hFnonneg hFmeas
  rw [hint_eq]
  have hne : ENNReal.ofReal B ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ENNReal.toReal (∫⁻ x, Ginf x ∂μ)
      ≤ ENNReal.toReal (ENNReal.ofReal B) := ENNReal.toReal_mono hne hlin
    _ = B := ENNReal.toReal_ofReal hB0


/-- **Local factorwise Bochner inequality** for a representative smooth on the regular part
of `ball p R`, with a cutoff supported in `closedBall p r`, `2r < R`. -/
lemma m4_integrated_cutoff_local (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R)
    {f : RealConeModel κ ι → ℝ}
    (hfzero : ∃ ε : ℝ, 0 < ε ∧ ∀ y, (∃ a, ‖y.cone a‖ < ε) → f y = 0)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) R)]
      fun x => f ((coordIso e).symm x))
    {v : L2Pair volume (ball (coordIso e p) R)}
    (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U)
    (hUinf : ContDiffOn ℝ ∞ U (ball p R ∩ regularModel κ ι))
    {r : ℝ} (hr0 : 0 < r) (hrR : 2 * r < R)
    {η : RealConeModel κ ι → ℝ} (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (hηball : tsupport η ⊆ closedBall p r) (a : κ) :
    Integrable (fun y => η y ^ 2 * factorHessNormSq β a U y) ∧
      ((∫ y, η y ^ 2 * factorHessNormSq β a U y)
        ≤ 2 * (∫ y, η y ^ 2 * factorLap β a U y ^ 2)
          + 8 * (∫ y, factorGradSq β a η y * factorGradSq β a U y)) := by
  classical
  -- outer cutoff `ρ = 1` near `tsupport η`, supported inside `ball p R`
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1, hψone, hψzero, hψsupp⟩ := m4_exists_psi
  let S : ℝ := R + 2 * r
  have hSpos : 0 < S := by dsimp [S]; linarith
  have hS2R : S / 2 < R := by dsimp [S]; linarith
  have hrS4 : r < S / 4 := by dsimp [S]; linarith
  let ρ : RealConeModel κ ι → ℝ := m4Cutoff ψ p S
  have hρcont : ContDiff ℝ ∞ ρ := m4Cutoff_contDiff hψ p S
  have hρone : ∀ y ∈ ball p (S / 4), ρ y = 1 := fun y hy =>
    m4Cutoff_eq_one hψone hSpos hy
  have hρzero : ∀ y, y ∉ ball p (S / 2) → ρ y = 0 := fun y hy =>
    m4Cutoff_zero_of_notMem hψzero hSpos hy
  have hρsupp : tsupport ρ ⊆ closedBall p (S / 2) := by
    have hsub : Function.support ρ ⊆ closedBall p (S / 2) :=
      m4Cutoff_support_subset_closedBall hψzero hSpos
    exact closure_minimal hsub isClosed_closedBall
  let V : RealConeModel κ ι → ℝ := fun y => ρ y * U y
  have hVcd : ContDiffOn ℝ ∞ V (regularModel κ ι) :=
    contDiffOn_infty_mul_of_tsupport_subset_ball ρ U hρcont hρsupp hS2R hUinf
  have hV3 : ContDiffOn ℝ 3 V (regularModel κ ι) := hVcd.of_le (by simp)
  -- `V = U` near `tsupport η`
  have hηS4 : tsupport η ⊆ ball p (S / 4) :=
    hηball.trans (Metric.closedBall_subset_ball hrS4)
  have hVU_ev : ∀ y ∈ tsupport η, V =ᶠ[𝓝 y] U := by
    intro y hy
    have hyS : y ∈ ball p (S / 4) := hηS4 hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hyS] with z hz
    simp [V, hρone z hz]
  have hVU_lap : ∀ y ∈ tsupport η,
      factorLap β a V y = factorLap β a U y := fun y hy =>
    (factor_data_congr_of_eventuallyEq β a (hVU_ev y hy)).2.2.2.2.2.1
  have hVU_grad : ∀ y ∈ tsupport η,
      factorGradSq β a V y = factorGradSq β a U y := fun y hy =>
    (factor_data_congr_of_eventuallyEq β a (hVU_ev y hy)).2.2.2.2.2.2.1
  have hVU_hess : ∀ y ∈ tsupport η,
      factorHessNormSq β a V y = factorHessNormSq β a U y := fun y hy =>
    (factor_data_congr_of_eventuallyEq β a (hVU_ev y hy)).2.2.2.2.2.2.2
  -- bounds of `U` on `tsupport η`
  have hrR2 : r ≤ R / 2 := by linarith
  obtain ⟨MG, ML, hMG0, hML0, hUbounds⟩ :=
    m4_tsupport_bounds hd β hβ e hR hrR2 hr0.le hfzero hF hv hU hUinf hηs hηball a
  -- chi sequence and the m6 inequality for each n
  let χ : ℕ → RealConeModel κ ι → ℝ := fun n => chi e n
  let ψn : ℕ → RealConeModel κ ι → ℝ := fun n y => η y * χ n y
  have hψn_smooth : ∀ n, ContDiffOn ℝ 1 (ψn n) (regularModel κ ι) := by
    intro n
    have h : ContDiffOn ℝ ∞ (ψn n) (regularModel κ ι) :=
      hη.contDiffOn.mul (chi_contDiff e n).contDiffOn
    exact h.of_le (by simp)
  have hψn_supp : ∀ n, HasCompactSupport (ψn n) := by
    intro n
    exact hηs.mul_right (f' := χ n)
  have hψn_reg : ∀ n, tsupport (ψn n) ⊆ regularModel κ ι := by
    intro n
    exact (tsupport_mul_subset_right).trans (chi_tsupport_subset_regular e n)
  have hineqV : ∀ n, (∫ y, (ψn n y) ^ 2 * factorHessNormSq β a V y)
      ≤ 2 * (∫ y, (ψn n y) ^ 2 * factorLap β a V y ^ 2)
        + 4 * (∫ y, factorGradSq β a (ψn n) y * factorGradSq β a V y) := by
    intro n
    exact integrated_cutoff_inequality (β := β) (a := a) (v := V) (ψ := ψn n)
      hV3 (hψn_smooth n) (hψn_supp n) (hψn_reg n)
  have hψn_supp_eta : ∀ n, tsupport (ψn n) ⊆ tsupport η := by
    intro n
    exact tsupport_mul_subset_left
  have hψn_zero_out : ∀ n, ∀ y, y ∉ tsupport η → ψn n y = 0 := by
    intro n y hy
    have hy' : y ∉ tsupport (ψn n) := fun h => hy (hψn_supp_eta n h)
    exact image_eq_zero_of_notMem_tsupport hy'
  have hineqU : ∀ n, (∫ y, (ψn n y) ^ 2 * factorHessNormSq β a U y)
      ≤ 2 * (∫ y, (ψn n y) ^ 2 * factorLap β a U y ^ 2)
        + 4 * (∫ y, factorGradSq β a (ψn n) y * factorGradSq β a U y) := by
    intro n
    have hH : (∫ y, (ψn n y) ^ 2 * factorHessNormSq β a V y) =
        ∫ y, (ψn n y) ^ 2 * factorHessNormSq β a U y := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : ψn n y = 0
      · simp [hy]
      · have hys : y ∈ tsupport η := by
          apply hψn_supp_eta n
          exact subset_tsupport _ (show y ∈ Function.support (ψn n) from hy)
        change ψn n y ^ 2 * factorHessNormSq β a V y =
          ψn n y ^ 2 * factorHessNormSq β a U y
        rw [hVU_hess y hys]
    have hL : (∫ y, (ψn n y) ^ 2 * factorLap β a V y ^ 2) =
        ∫ y, (ψn n y) ^ 2 * factorLap β a U y ^ 2 := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : ψn n y = 0
      · simp [hy]
      · have hys : y ∈ tsupport η := by
          apply hψn_supp_eta n
          exact subset_tsupport _ (show y ∈ Function.support (ψn n) from hy)
        change ψn n y ^ 2 * factorLap β a V y ^ 2 =
          ψn n y ^ 2 * factorLap β a U y ^ 2
        rw [hVU_lap y hys]
    have hG : (∫ y, factorGradSq β a (ψn n) y * factorGradSq β a V y) =
        ∫ y, factorGradSq β a (ψn n) y * factorGradSq β a U y := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : factorGradSq β a (ψn n) y = 0
      · simp [hy]
      · have hys : y ∈ tsupport η := by
          by_contra hnot
          have hnot' : y ∉ tsupport (ψn n) := fun hmem => hnot (hψn_supp_eta n hmem)
          exact hy (factorGradSq_eq_zero_of_notMem_tsupport (β := β) (a := a)
            (f := ψn n) hnot')
        change factorGradSq β a (ψn n) y * factorGradSq β a V y =
          factorGradSq β a (ψn n) y * factorGradSq β a U y
        rw [hVU_grad y hys]
    rw [← hH, ← hL, ← hG]
    exact hineqV n

  -- bounds for `η` and congruence between the `U`- and `V`-integrals
  obtain ⟨Bψ, hBψ⟩ := hηs.isCompact.exists_bound_of_continuousOn
    (hη.continuous.continuousOn.mono (subset_univ _))
  set Bη : ℝ := max Bψ 0
  have hBη0 : 0 ≤ Bη := le_max_right _ _
  have hη_bdd : ∀ y, |η y| ≤ Bη := by
    intro y
    by_cases hy : y ∈ tsupport η
    · have h := hBψ y hy
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]
      exact hBη0
  have hη_sq_int : Integrable (fun y => η y ^ 2) :=
    integrable_sq_of_contDiff_compact hη hηs
  have hGV_cont : ContinuousOn (factorGradSq β a V) (regularModel κ ι) := by
    have hp : ContinuousOn (factorP β a V) (regularModel κ ι) :=
      (contDiffOn_factorP β a hV3).continuousOn
    have hq : ContinuousOn (factorQ β a V) (regularModel κ ι) :=
      (contDiffOn_factorQ β a hV3).continuousOn
    change ContinuousOn (fun y => factorP β a V y ^ 2 + factorQ β a V y ^ 2) _
    exact (hp.pow 2).add (hq.pow 2)
  have hLV_cont : ContinuousOn (factorLap β a V) (regularModel κ ι) := by
    have hA := contDiffOn_factorA β a hV3
    have hC := contDiffOn_factorC β a hV3
    have hEq : factorLap β a V = fun y => factorA β a V y + factorC β a V y := by
      funext y
      exact factorLap_eq_factorA_add_factorC β a V y
    rw [hEq]
    exact hA.continuousOn.add hC.continuousOn
  have hGη_cont : ContinuousOn (factorGradSq β a η) (regularModel κ ι) := by
    have hv3 : ContDiffOn ℝ 3 η (regularModel κ ι) := hη.contDiffOn.of_le (by simp)
    have hp := (contDiffOn_factorP β a hv3).continuousOn
    have hq := (contDiffOn_factorQ β a hv3).continuousOn
    change ContinuousOn (fun y => factorP β a η y ^ 2 + factorQ β a η y ^ 2) _
    exact (hp.pow 2).add (hq.pow 2)
  have hGη_int : Integrable (factorGradSq β a η) :=
    integrable_factorGradSq_of_contDiff_compact β a hη hηs
  have hEqH_UV : (∫ y, η y ^ 2 * factorHessNormSq β a U y) =
      ∫ y, η y ^ 2 * factorHessNormSq β a V y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : η y = 0
    · simp [hy]
    · have hys : y ∈ tsupport η :=
        subset_tsupport η (show y ∈ Function.support η from hy)
      change η y ^ 2 * factorHessNormSq β a U y =
        η y ^ 2 * factorHessNormSq β a V y
      rw [← hVU_hess y hys]
  have hEqL_UV : (∫ y, η y ^ 2 * factorLap β a U y ^ 2) =
      ∫ y, η y ^ 2 * factorLap β a V y ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : η y = 0
    · simp [hy]
    · have hys : y ∈ tsupport η :=
        subset_tsupport η (show y ∈ Function.support η from hy)
      change η y ^ 2 * factorLap β a U y ^ 2 = η y ^ 2 * factorLap β a V y ^ 2
      rw [← hVU_lap y hys]
  have hEqG_UV : (∫ y, factorGradSq β a η y * factorGradSq β a U y) =
      ∫ y, factorGradSq β a η y * factorGradSq β a V y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : factorGradSq β a η y = 0
    · simp [hy]
    · have hys : y ∈ tsupport η := by
        by_contra hnot
        exact hy (factorGradSq_eq_zero_of_notMem_tsupport (β := β) (a := a) (f := η) hnot)
      change factorGradSq β a η y * factorGradSq β a U y =
        factorGradSq β a η y * factorGradSq β a V y
      rw [← hVU_grad y hys]
  -- convergence of the Laplacian-square term
  let aTerm : ℕ → RealConeModel κ ι → ℝ :=
    fun n y => (ψn n y) ^ 2 * factorLap β a V y ^ 2
  let aInf : RealConeModel κ ι → ℝ :=
    fun y => η y ^ 2 * factorLap β a V y ^ 2
  have hat_cont : ∀ n, ContinuousOn (aTerm n) (regularModel κ ι) := by
    intro n
    exact ((hψn_smooth n).continuousOn.pow 2).mul (hLV_cont.pow 2)
  have hat_meas : ∀ n, AEStronglyMeasurable (aTerm n) volume := fun n =>
    SwarmM6.aestronglyMeasurable_of_continuousOn_regular (hat_cont n)
  have ha_bound_int : Integrable (fun y => ML ^ 2 * η y ^ 2) :=
    hη_sq_int.const_mul (ML ^ 2)
  have ha_bound : ∀ n, ∀ᵐ y ∂volume, ‖aTerm n y‖ ≤ ML ^ 2 * η y ^ 2 := by
    intro n
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hyreg
    by_cases hys : y ∈ tsupport η
    · have hlap_abs : |factorLap β a V y| ≤ ML := by
        have h := (hUbounds y hyreg hys).2
        rw [← hVU_lap y hys] at h
        exact h
      have hlap2 : factorLap β a V y ^ 2 ≤ ML ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hlap_abs 2
      have hχ0 := chi_nonneg e n y
      have hχ1 := chi_le_one e n y
      have hχsq : (chi e n y) ^ 2 ≤ 1 := by nlinarith
      have hψ2 : (ψn n y) ^ 2 ≤ η y ^ 2 := by
        simp only [ψn]
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) hχsq
      have hnonneg : 0 ≤ aTerm n y := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      calc aTerm n y = (ψn n y) ^ 2 * factorLap β a V y ^ 2 := rfl
        _ ≤ η y ^ 2 * ML ^ 2 :=
            mul_le_mul hψ2 hlap2 (sq_nonneg _) (sq_nonneg _)
        _ = ML ^ 2 * η y ^ 2 := by ring
    · have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hys
      simp [aTerm, ψn, hη0]
  have ha_lim : ∀ᵐ y ∂volume, Tendsto (fun n => aTerm n y) atTop (𝓝 (aInf y)) := by
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    have hχ := chi_tendsto_one e hy
    have hψt : Tendsto (fun n => ψn n y) atTop (𝓝 (η y)) := by
      have h := hχ.const_mul (η y)
      simpa [ψn, mul_comm] using h
    have h := (hψt.pow 2).mul_const (factorLap β a V y ^ 2)
    simpa [aTerm, aInf] using h
  have hA_tend : Tendsto (fun n => ∫ y, aTerm n y) atTop (𝓝 (∫ y, aInf y)) :=
    tendsto_integral_of_dominated_convergence (μ := volume)
      (bound := fun y => ML ^ 2 * η y ^ 2) (F := aTerm) (f := aInf)
      hat_meas ha_bound_int ha_bound ha_lim
  -- convergence of the first gradient term
  let pt : ℕ → RealConeModel κ ι → ℝ :=
    fun n y => (chi e n y) ^ 2 * factorGradSq β a η y * factorGradSq β a V y
  let pInf : RealConeModel κ ι → ℝ :=
    fun y => factorGradSq β a η y * factorGradSq β a V y
  have hpt_cont : ∀ n, ContinuousOn (pt n) (regularModel κ ι) := by
    intro n
    have hχc : ContinuousOn (fun y => (chi e n y) ^ 2) (regularModel κ ι) :=
      ((chi_contDiff e n).continuous.pow 2).continuousOn
    exact (hχc.mul hGη_cont).mul hGV_cont
  have hpt_meas : ∀ n, AEStronglyMeasurable (pt n) volume := fun n =>
    SwarmM6.aestronglyMeasurable_of_continuousOn_regular (hpt_cont n)
  have hp_bound_int : Integrable (fun y => MG * factorGradSq β a η y) :=
    hGη_int.const_mul MG
  have hp_bound : ∀ n, ∀ᵐ y ∂volume, ‖pt n y‖ ≤ MG * factorGradSq β a η y := by
    intro n
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hyreg
    by_cases hys : y ∈ tsupport η
    · have hGVle : factorGradSq β a V y ≤ MG := by
        have h := (hUbounds y hyreg hys).1
        rw [← hVU_grad y hys] at h
        exact h
      have hχ0 := chi_nonneg e n y
      have hχ1 := chi_le_one e n y
      have hχsq : (chi e n y) ^ 2 ≤ 1 := by nlinarith
      have hGη_nonneg : 0 ≤ factorGradSq β a η y := factorGradSq_nonneg β a η y
      have hGV_nonneg : 0 ≤ factorGradSq β a V y := factorGradSq_nonneg β a V y
      have hnonneg : 0 ≤ pt n y := by
        unfold pt
        exact mul_nonneg (mul_nonneg (sq_nonneg _) hGη_nonneg) hGV_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      calc pt n y = (chi e n y) ^ 2 * factorGradSq β a η y * factorGradSq β a V y := rfl
        _ ≤ 1 * factorGradSq β a η y * MG := by gcongr
        _ = MG * factorGradSq β a η y := by ring
    · have hGη0 := factorGradSq_eq_zero_of_notMem_tsupport (β := β) (a := a) (f := η) hys
      simp [pt, hGη0]
  have hp_lim : ∀ᵐ y ∂volume, Tendsto (fun n => pt n y) atTop (𝓝 (pInf y)) := by
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    have hχ := chi_tendsto_one e hy
    have hsq : Tendsto (fun n => (chi e n y) ^ 2) atTop (𝓝 (1 ^ 2)) := hχ.pow 2
    have h := hsq.mul_const (factorGradSq β a η y * factorGradSq β a V y)
    simpa [pt, pInf, mul_assoc] using h
  have hP_tend : Tendsto (fun n => ∫ y, pt n y) atTop (𝓝 (∫ y, pInf y)) :=
    tendsto_integral_of_dominated_convergence (μ := volume)
      (bound := fun y => MG * factorGradSq β a η y) (F := pt) (f := pInf)
      hpt_meas hp_bound_int hp_bound hp_lim

  -- the gradient term with the logarithmic cutoff gradient tends to zero
  let CB : ℝ := ∑ b, (1 + ((β b).beta)⁻¹ ^ 2)
  have hCB0 : 0 ≤ CB := by
    dsimp [CB]
    exact Finset.sum_nonneg fun b _ => by positivity
  have hχG_cont : ∀ n, ContinuousOn (factorGradSq β a (chi e n)) (regularModel κ ι) := by
    intro n
    have hv3 : ContDiffOn ℝ 3 (chi e n) (regularModel κ ι) :=
      (chi_contDiff e n).contDiffOn.of_le (by simp)
    have hp := (contDiffOn_factorP β a hv3).continuousOn
    have hq := (contDiffOn_factorQ β a hv3).continuousOn
    change ContinuousOn (fun y => factorP β a (chi e n) y ^ 2 +
      factorQ β a (chi e n) y ^ 2) _
    exact (hp.pow 2).add (hq.pow 2)
  let rball : ℝ := r + 1
  have hη_sub_ball : tsupport η ⊆ ball p rball := by
    intro y hy
    exact Metric.closedBall_subset_ball (by dsimp [rball]; linarith) (hηball hy)
  haveI hballfin : IsFiniteMeasure (volume.restrict (ball p rball)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hχG_int : ∀ n, IntegrableOn (factorGradSq β a (chi e n)) (ball p rball) volume := by
    intro n
    have hfd_cont : Continuous (fderiv ℝ (chi e n)) :=
      (chi_contDiff e n).continuous_fderiv (by simp)
    obtain ⟨Bfd_raw, hBfd⟩ := (isCompact_closedBall p rball).exists_bound_of_continuousOn
      (hfd_cont.continuousOn.mono (subset_univ _))
    have hBfd' : ∀ y ∈ closedBall p rball, ‖fderiv ℝ (chi e n) y‖ ≤ max Bfd_raw 0 := by
      intro y hy
      have h := hBfd y hy
      exact h.trans (le_max_left _ _)
    have hmeas_ball : AEStronglyMeasurable (factorGradSq β a (chi e n))
        (volume.restrict (ball p rball)) :=
      (SwarmM6.aestronglyMeasurable_of_continuousOn_regular (hχG_cont n)).mono_measure
        Measure.restrict_le_self
    have hbdd : ∀ᵐ y ∂volume.restrict (ball p rball),
        ‖factorGradSq β a (chi e n) y‖ ≤ CB * (max Bfd_raw 0) ^ 2 := by
      filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι)),
        ae_restrict_mem measurableSet_ball] with y hyreg hyball
      rw [Real.norm_eq_abs, abs_of_nonneg (factorGradSq_nonneg β a (chi e n) y)]
      have hsum := sum_factorGradSq_le_fderiv (β := β) (f := chi e n) hyreg
      have hsingle : factorGradSq β a (chi e n) y ≤
          ∑ b, factorGradSq β b (chi e n) y :=
        Finset.single_le_sum (f := fun b => factorGradSq β b (chi e n) y)
          (fun b _ => factorGradSq_nonneg β b (chi e n) y) (Finset.mem_univ a)
      have hle : factorGradSq β a (chi e n) y ≤ CB * ‖fderiv ℝ (chi e n) y‖ ^ 2 :=
        hsingle.trans (by simpa [CB] using hsum)
      have hsq : ‖fderiv ℝ (chi e n) y‖ ^ 2 ≤ (max Bfd_raw 0) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (hBfd' y (Metric.ball_subset_closedBall hyball)) 2
      exact hle.trans (mul_le_mul_of_nonneg_left hsq hCB0)
    have hconst_nn : 0 ≤ CB * (max Bfd_raw 0) ^ 2 :=
      mul_nonneg hCB0 (sq_nonneg _)
    exact (integrable_const (CB * (max Bfd_raw 0) ^ 2)).mono' hmeas_ball hbdd
  let qt : ℕ → RealConeModel κ ι → ℝ :=
    fun n y => η y ^ 2 * factorGradSq β a (chi e n) y * factorGradSq β a V y
  have hqt_cont : ∀ n, ContinuousOn (qt n) (regularModel κ ι) := by
    intro n
    exact ((hη.contDiffOn.continuousOn.pow 2).mul (hχG_cont n)).mul hGV_cont
  have hqt_zero_out_ball : ∀ n y, y ∉ ball p rball → qt n y = 0 := by
    intro n y hy
    have hyn : y ∉ tsupport η := fun hmem => hy (hη_sub_ball hmem)
    have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hyn
    simp [qt, hη0]
  have hqt_nonneg : ∀ n y, 0 ≤ qt n y := by
    intro n y
    unfold qt
    exact mul_nonneg (mul_nonneg (sq_nonneg _)
      (factorGradSq_nonneg β a (chi e n) y)) (factorGradSq_nonneg β a V y)
  have hqt_bdd : ∀ n, ∀ᵐ y ∂volume.restrict (ball p rball),
      qt n y ≤ (Bη ^ 2 * MG) * factorGradSq β a (chi e n) y := by
    intro n
    filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))]
      with y hyreg
    by_cases hys : y ∈ tsupport η
    · have hGVle : factorGradSq β a V y ≤ MG := by
        have h := (hUbounds y hyreg hys).1
        rw [← hVU_grad y hys] at h
        exact h
      have hηsq : η y ^ 2 ≤ Bη ^ 2 := by
        have h := hη_bdd y
        nlinarith [abs_nonneg (η y), sq_abs (η y)]
      have hGχ_nn : 0 ≤ factorGradSq β a (chi e n) y :=
        factorGradSq_nonneg β a (chi e n) y
      have hGV_nn : 0 ≤ factorGradSq β a V y := factorGradSq_nonneg β a V y
      calc qt n y = η y ^ 2 * factorGradSq β a (chi e n) y *
            factorGradSq β a V y := rfl
        _ ≤ Bη ^ 2 * factorGradSq β a (chi e n) y * MG := by gcongr
        _ = (Bη ^ 2 * MG) * factorGradSq β a (chi e n) y := by ring
    · have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hys
      have hq0 : qt n y = 0 := by simp [qt, hη0]
      rw [hq0]
      exact mul_nonneg (mul_nonneg (sq_nonneg Bη) hMG0)
        (factorGradSq_nonneg β a (chi e n) y)
  have hqt_int_ball : ∀ n, IntegrableOn (qt n) (ball p rball) volume := by
    intro n
    have hmeas : AEStronglyMeasurable (qt n) (volume.restrict (ball p rball)) :=
      (SwarmM6.aestronglyMeasurable_of_continuousOn_regular (hqt_cont n)).mono_measure
        Measure.restrict_le_self
    have hbdd_norm : ∀ᵐ y ∂volume.restrict (ball p rball),
        ‖qt n y‖ ≤ (Bη ^ 2 * MG) * factorGradSq β a (chi e n) y := by
      filter_upwards [hqt_bdd n] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hqt_nonneg n y)]
      exact hy
    exact ((hχG_int n).const_mul (Bη ^ 2 * MG)).mono' hmeas hbdd_norm
  have hqt_int : ∀ n, Integrable (qt n) := by
    intro n
    have hsupp : Function.support (qt n) ⊆ ball p rball := by
      intro y hy
      by_contra hnot
      exact hy (hqt_zero_out_ball n y hnot)
    exact (integrableOn_iff_integrable_of_support_subset hsupp).mp (hqt_int_ball n)
  have hQ_bound : ∀ n, (∫ y, qt n y) ≤
      (Bη ^ 2 * MG) * ∫ y in ball p rball, factorGradSq β a (chi e n) y := by
    intro n
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
      (s := ball p rball) (f := qt n) (fun y hy => hqt_zero_out_ball n y hy)]
    calc ∫ y in ball p rball, qt n y
        ≤ ∫ y in ball p rball, (Bη ^ 2 * MG) * factorGradSq β a (chi e n) y :=
          integral_mono_ae (hqt_int_ball n) ((hχG_int n).const_mul (Bη ^ 2 * MG))
            (hqt_bdd n)
      _ = (Bη ^ 2 * MG) * ∫ y in ball p rball, factorGradSq β a (chi e n) y := by
          rw [integral_const_mul]
  -- energy bound for the logarithmic cutoff
  set Rbig : ℝ := ‖coordIso e p‖ + rball + 1
  have hball_big : ball (coordIso e p) rball ⊆ closedBall (0 : 𝔼) Rbig := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖x‖ ≤ ‖x - coordIso e p‖ + ‖coordIso e p‖ := by
      calc ‖x‖ = ‖(x - coordIso e p) + coordIso e p‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - coordIso e p‖ + ‖coordIso e p‖ := norm_add_le _ _
    have h2 : ‖x - coordIso e p‖ + ‖coordIso e p‖ < rball + ‖coordIso e p‖ := by
      linarith
    dsimp [Rbig]
    linarith
  have hQ_tend : Tendsto (fun n => ∫ y, qt n y) atTop (𝓝 0) := by
    let K : ℝ := (Bη ^ 2 * MG) * (CB / (coneCoeff β e).lam)
    have hup : Tendsto (fun n => K * LogCutoffEnergy.coneEnergy β e Rbig n)
        atTop (𝓝 0) := by
      have h := (LogCutoffEnergy.tendsto_coneEnergy β e Rbig).const_mul K
      simpa using h
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hup
    · exact integral_nonneg fun y => by
        unfold qt
        exact mul_nonneg (mul_nonneg (sq_nonneg _)
          (factorGradSq_nonneg β a (chi e n) y)) (factorGradSq_nonneg β a V y)
    · calc ∫ y, qt n y ≤
          (Bη ^ 2 * MG) * ∫ y in ball p rball, factorGradSq β a (chi e n) y := hQ_bound n
        _ ≤ (Bη ^ 2 * MG) * ((CB / (coneCoeff β e).lam) *
              LogCutoffEnergy.coneEnergy β e Rbig n) := by
            gcongr
            have h := integral_factorGradSq_chi_le_coneEnergy (β := β) (e := e)
              (p := p) (r := rball) (Rbig := Rbig) hball_big n a
            simpa [CB] using h
        _ = K * LogCutoffEnergy.coneEnergy β e Rbig n := by
            dsimp [K]; ring
  -- bound the gradient term of `ψn` by the two explicit terms
  let bt : ℕ → RealConeModel κ ι → ℝ :=
    fun n y => factorGradSq β a (ψn n) y * factorGradSq β a V y
  have hbt_cont : ∀ n, ContinuousOn (bt n) (regularModel κ ι) := by
    intro n
    have hψinf : ContDiffOn ℝ ∞ (ψn n) (regularModel κ ι) :=
      hη.contDiffOn.mul (chi_contDiff e n).contDiffOn
    have hv3ψ : ContDiffOn ℝ 3 (ψn n) (regularModel κ ι) := hψinf.of_le (by simp)
    have hp := (contDiffOn_factorP β a hv3ψ).continuousOn
    have hq := (contDiffOn_factorQ β a hv3ψ).continuousOn
    have hGψ : ContinuousOn (factorGradSq β a (ψn n)) (regularModel κ ι) := by
      change ContinuousOn (fun y => factorP β a (ψn n) y ^ 2 +
        factorQ β a (ψn n) y ^ 2) _
      exact (hp.pow 2).add (hq.pow 2)
    exact hGψ.mul hGV_cont
  have hR0_le : ∀ y, ‖p‖ + r + 1 < ‖y‖ → y ∉ tsupport η := by
    intro y hy hmem
    have hmemcb : y ∈ closedBall p r := hηball hmem
    have hdist : ‖y - p‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmemcb
    have hnorm : ‖y‖ ≤ ‖p‖ + r := by
      calc ‖y‖ = ‖(y - p) + p‖ := by congr 1; abel
        _ ≤ ‖y - p‖ + ‖p‖ := norm_add_le _ _
        _ ≤ r + ‖p‖ := by linarith
        _ = ‖p‖ + r := by ring
    linarith
  have hbt_int : ∀ n, Integrable (bt n) := by
    intro n
    have hψinf : ContDiffOn ℝ ∞ (ψn n) (regularModel κ ι) :=
      hη.contDiffOn.mul (chi_contDiff e n).contDiffOn
    have hv3ψ : ContDiffOn ℝ 3 (ψn n) (regularModel κ ι) := hψinf.of_le (by simp)
    have hGψ_cont : ContinuousOn (factorGradSq β a (ψn n)) (regularModel κ ι) := by
      have hp := (contDiffOn_factorP β a hv3ψ).continuousOn
      have hq := (contDiffOn_factorQ β a hv3ψ).continuousOn
      change ContinuousOn (fun y => factorP β a (ψn n) y ^ 2 +
        factorQ β a (ψn n) y ^ 2) _
      exact (hp.pow 2).add (hq.pow 2)
    have hbt_contOn : ContinuousOn (bt n) (regularModel κ ι) := by
      exact hGψ_cont.mul hGV_cont
    -- bound `factorGradSq (ψn n)` on the compact support
    have hψinf_global : ContDiff ℝ ∞ (ψn n) := hη.mul (chi_contDiff e n)
    have hfdψ_cont : Continuous (fderiv ℝ (ψn n)) :=
      hψinf_global.continuous_fderiv (by simp)
    obtain ⟨Bfdψ, hBfdψ⟩ := hηs.isCompact.exists_bound_of_continuousOn
      (hfdψ_cont.continuousOn.mono (subset_univ _))
    have hbdd : ∀ᵐ y ∂volume, |bt n y| ≤ CB * (max Bfdψ 0) ^ 2 * MG := by
      filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hyreg
      have hbt_nn : 0 ≤ bt n y :=
        mul_nonneg (factorGradSq_nonneg β a (ψn n) y) (factorGradSq_nonneg β a V y)
      rw [abs_of_nonneg hbt_nn]
      by_cases hys : y ∈ tsupport η
      · have hGψ := hGψ_cont y hyreg
        -- use sum bound and compact bound on tsupport ψn
        have hfd_b : ‖fderiv ℝ (ψn n) y‖ ≤ max Bfdψ 0 := by
          have h := hBfdψ y hys
          exact h.trans (le_max_left _ _)
        have hsum := sum_factorGradSq_le_fderiv (β := β) (f := ψn n) hyreg
        have hsingle : factorGradSq β a (ψn n) y ≤
            ∑ b, factorGradSq β b (ψn n) y :=
          Finset.single_le_sum (f := fun b => factorGradSq β b (ψn n) y)
            (fun b _ => factorGradSq_nonneg β b (ψn n) y) (Finset.mem_univ a)
        have hGψ_le : factorGradSq β a (ψn n) y ≤
            CB * (max Bfdψ 0) ^ 2 := by
          have hle : factorGradSq β a (ψn n) y ≤
              CB * ‖fderiv ℝ (ψn n) y‖ ^ 2 :=
            hsingle.trans (by simpa [CB] using hsum)
          have hsq : ‖fderiv ℝ (ψn n) y‖ ^ 2 ≤ (max Bfdψ 0) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hfd_b 2
          exact hle.trans (mul_le_mul_of_nonneg_left hsq hCB0)
        have hGVle : factorGradSq β a V y ≤ MG := by
          have h := (hUbounds y hyreg hys).1
          rw [← hVU_grad y hys] at h
          exact h
        calc bt n y = factorGradSq β a (ψn n) y * factorGradSq β a V y := rfl
          _ ≤ (CB * (max Bfdψ 0) ^ 2) * MG :=
              mul_le_mul hGψ_le hGVle (factorGradSq_nonneg β a V y) (by positivity)
          _ = CB * (max Bfdψ 0) ^ 2 * MG := by ring
      · have hyn : y ∉ tsupport (ψn n) := fun hmem => hys (hψn_supp_eta n hmem)
        have hψ0 : factorGradSq β a (ψn n) y = 0 :=
          factorGradSq_eq_zero_of_notMem_tsupport (β := β) (a := a) (f := ψn n) hyn
        have hbt0 : bt n y = 0 := by simp [bt, hψ0]
        rw [hbt0]
        exact mul_nonneg (mul_nonneg hCB0 (sq_nonneg _)) hMG0
    refine integrable_of_contOn_regular_bound_zero (R0 := ‖p‖ + r + 1) hbt_contOn hbdd ?_
    intro y hy
    have hyn : y ∉ tsupport η := hR0_le y hy
    have hyn' : y ∉ tsupport (ψn n) := fun hmem => hyn (hψn_supp_eta n hmem)
    have hψ0 : factorGradSq β a (ψn n) y = 0 :=
      factorGradSq_eq_zero_of_notMem_tsupport (β := β) (a := a) (f := ψn n) hyn'
    simp [bt, hψ0]
  have hpt_int : ∀ n, Integrable (pt n) := by
    intro n
    exact (hGη_int.const_mul MG).mono' (hpt_meas n) (hp_bound n)
  have hbt_point : ∀ n, ∀ᵐ y ∂volume,
      bt n y ≤ 2 * pt n y + 2 * qt n y := by
    intro n
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hyreg
    have hgm := factorGradSq_mul_le_two (β := β) (a := a)
      (f := η) (g := chi e n) (hη.differentiable (by simp))
      ((chi_contDiff e n).differentiable (by simp)) y
    have hGV_nn : 0 ≤ factorGradSq β a V y := factorGradSq_nonneg β a V y
    have hm := mul_le_mul_of_nonneg_right hgm hGV_nn
    have hEqψ : (fun z => η z * chi e n z) = ψn n := rfl
    rw [hEqψ] at hm
    have hright : (2 * (chi e n y) ^ 2 * factorGradSq β a η y +
        2 * (η y) ^ 2 * factorGradSq β a (chi e n) y) * factorGradSq β a V y =
        2 * pt n y + 2 * qt n y := by
      simp only [pt, qt]
      ring
    exact hm.trans_eq hright
  have hB_bound : ∀ n, (∫ y, bt n y) ≤
      2 * (∫ y, pt n y) + 2 * (∫ y, qt n y) := by
    intro n
    have hRHS_int : Integrable (fun y => 2 * pt n y + 2 * qt n y) :=
      ((hpt_int n).const_mul 2).add ((hqt_int n).const_mul 2)
    have hle := integral_mono_ae (hbt_int n) hRHS_int (hbt_point n)
    have hsplit : (∫ y, 2 * pt n y + 2 * qt n y) =
        2 * (∫ y, pt n y) + 2 * (∫ y, qt n y) := by
      rw [integral_add ((hpt_int n).const_mul 2) ((hqt_int n).const_mul 2),
        integral_const_mul, integral_const_mul]
    rw [hsplit] at hle
    exact hle

  -- Fatou step and assembly
  have hHV_cont : ContinuousOn (factorHessNormSq β a V) (regularModel κ ι) := by
    have hAc := (contDiffOn_factorA β a hV3).continuousOn
    have hBc := (contDiffOn_factorB β a hV3).continuousOn
    have hCc := (contDiffOn_factorC β a hV3).continuousOn
    change ContinuousOn (fun y => factorA β a V y ^ 2 +
      2 * factorB β a V y ^ 2 + factorC β a V y ^ 2) _
    exact ((hAc.pow 2).add ((hBc.pow 2).const_mul 2)).add (hCc.pow 2)
  let lhsV : ℕ → RealConeModel κ ι → ℝ :=
    fun n y => (ψn n y) ^ 2 * factorHessNormSq β a V y
  let lhsInf : RealConeModel κ ι → ℝ :=
    fun y => η y ^ 2 * factorHessNormSq β a V y
  have hlhsV_int : ∀ n, Integrable (lhsV n) := by
    intro n
    exact integrable_test_sq_mul hHV_cont (hψn_smooth n).continuousOn
      (hψn_supp n) (hψn_reg n)
  have hlhsV_nonneg : ∀ n, ∀ᵐ y ∂volume, 0 ≤ lhsV n y := fun n =>
    Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (factorHessNormSq_nonneg β a V y)
  have hlhsV_meas : ∀ n, AEStronglyMeasurable (lhsV n) volume := fun n =>
    (hlhsV_int n).aestronglyMeasurable
  have hlhsInf_cont : ContinuousOn lhsInf (regularModel κ ι) :=
    (((hη.contDiffOn.continuousOn).pow 2).mul hHV_cont)
  have hlhsInf_meas : AEStronglyMeasurable lhsInf volume :=
    SwarmM6.aestronglyMeasurable_of_continuousOn_regular hlhsInf_cont
  have hlhsInf_nonneg : ∀ᵐ y ∂volume, 0 ≤ lhsInf y :=
    Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (factorHessNormSq_nonneg β a V y)
  have hlhsV_lim : ∀ᵐ y ∂volume, Tendsto (fun n => lhsV n y) atTop (𝓝 (lhsInf y)) := by
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    have hχ := chi_tendsto_one e hy
    have hψt : Tendsto (fun n => ψn n y) atTop (𝓝 (η y)) := by
      have h := hχ.const_mul (η y)
      simpa [ψn, mul_comm] using h
    have h := (hψt.pow 2).mul_const (factorHessNormSq β a V y)
    simpa [lhsV, lhsInf] using h
  have hpoint_bound : ∀ n, (∫ y, lhsV n y) ≤
      2 * (∫ y, aTerm n y) + 4 * (∫ y, bt n y) := by
    intro n
    simpa [lhsV, aTerm, bt] using hineqV n
  have hpoint_bound' : ∀ n, (∫ y, lhsV n y) ≤
      2 * (∫ y, aTerm n y) + 8 * (∫ y, pt n y) + 8 * (∫ y, qt n y) := by
    intro n
    have h1 := hpoint_bound n
    have h2 := hB_bound n
    nlinarith
  let AV : ℝ := ∫ y, aInf y
  let BV : ℝ := ∫ y, pInf y
  have hAV0 : 0 ≤ AV := by
    dsimp [AV, aInf]
    exact integral_nonneg fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hBV0 : 0 ≤ BV := by
    dsimp [BV, pInf]
    exact integral_nonneg fun y => mul_nonneg (factorGradSq_nonneg β a η y)
      (factorGradSq_nonneg β a V y)
  have hR_tend : Tendsto (fun n => 2 * (∫ y, aTerm n y) + 8 * (∫ y, pt n y) +
      8 * (∫ y, qt n y)) atTop (𝓝 (2 * AV + 8 * BV)) := by
    have h1 : Tendsto (fun n => 2 * (∫ y, aTerm n y)) atTop (𝓝 (2 * AV)) :=
      hA_tend.const_mul 2
    have h2 : Tendsto (fun n => 8 * (∫ y, pt n y)) atTop (𝓝 (8 * BV)) :=
      hP_tend.const_mul 8
    have h3 : Tendsto (fun n => 8 * (∫ y, qt n y)) atTop (𝓝 (8 * 0)) :=
      hQ_tend.const_mul 8
    have h23 : Tendsto (fun n => 8 * (∫ y, pt n y) + 8 * (∫ y, qt n y))
        atTop (𝓝 (8 * BV)) := by
      simpa using h2.add h3
    have h123 := h1.add h23
    refine h123.congr fun n => ?_
    ring
  have hmainV : (∫ y, η y ^ 2 * factorHessNormSq β a V y) ≤ 2 * AV + 8 * BV := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hB0 : 0 ≤ 2 * AV + 8 * BV := by linarith [hAV0, hBV0]
    have hlarge : ∀ᶠ n in atTop,
        2 * (∫ y, aTerm n y) + 8 * (∫ y, pt n y) + 8 * (∫ y, qt n y) ≤
          2 * AV + 8 * BV + ε := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hR_tend ε hε
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hdist := hN n hn
      rw [Real.dist_eq] at hdist
      have := (abs_lt.mp hdist).2
      linarith
    have hbound : ∀ᶠ n in atTop, (∫ y, lhsV n y) ≤ 2 * AV + 8 * BV + ε := by
      filter_upwards [hlarge] with n hn
      exact (hpoint_bound' n).trans hn
    have hFat := m4_fatou_integral_le (μ := volume) (f := lhsV) (F := lhsInf)
      (B := 2 * AV + 8 * BV + ε) (by linarith)
      hlhsV_nonneg hlhsV_int hlhsV_meas hlhsInf_meas hlhsInf_nonneg hlhsV_lim hbound
    exact hFat.2
  have hIntV : Integrable (fun y => η y ^ 2 * factorHessNormSq β a V y) := by
    -- Fatou with the uniform bound at ε = 1 gives integrability
    have hB0 : 0 ≤ 2 * AV + 8 * BV + 1 := by linarith [hAV0, hBV0]
    have hlarge : ∀ᶠ n in atTop,
        2 * (∫ y, aTerm n y) + 8 * (∫ y, pt n y) + 8 * (∫ y, qt n y) ≤
          2 * AV + 8 * BV + 1 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hR_tend 1 zero_lt_one
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hdist := hN n hn
      rw [Real.dist_eq] at hdist
      have := (abs_lt.mp hdist).2
      linarith
    have hbound : ∀ᶠ n in atTop, (∫ y, lhsV n y) ≤ 2 * AV + 8 * BV + 1 := by
      filter_upwards [hlarge] with n hn
      exact (hpoint_bound' n).trans hn
    have hFat := m4_fatou_integral_le (μ := volume) (f := lhsV) (F := lhsInf)
      (B := 2 * AV + 8 * BV + 1) hB0
      hlhsV_nonneg hlhsV_int hlhsV_meas hlhsInf_meas hlhsInf_nonneg hlhsV_lim hbound
    simpa [lhsInf] using hFat.1
  have hEqH_fun : (fun y => η y ^ 2 * factorHessNormSq β a U y)
      =ᵐ[volume] fun y => η y ^ 2 * factorHessNormSq β a V y := by
    refine Eventually.of_forall fun y => ?_
    by_cases hy : η y = 0
    · simp [hy]
    · have hys : y ∈ tsupport η :=
        subset_tsupport η (show y ∈ Function.support η from hy)
      change η y ^ 2 * factorHessNormSq β a U y =
        η y ^ 2 * factorHessNormSq β a V y
      rw [← hVU_hess y hys]
  refine ⟨hIntV.congr hEqH_fun.symm, ?_⟩
  calc ∫ y, η y ^ 2 * factorHessNormSq β a U y
      = ∫ y, η y ^ 2 * factorHessNormSq β a V y := hEqH_UV
    _ ≤ 2 * AV + 8 * BV := hmainV
    _ = 2 * (∫ y, η y ^ 2 * factorLap β a U y ^ 2) +
        8 * (∫ y, factorGradSq β a η y * factorGradSq β a U y) := by
        dsimp [AV, BV, aInf, pInf]
        rw [← hEqL_UV, ← hEqG_UV]


-- local versions of the frame-Hessian dictionary
lemma classicalHess_rr (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hUat : ContDiffAt ℝ 2 U y)
    (hy : y ∈ regularModel κ ι) (a b : κ) :
    classicalHess β U (.r a) (.r b) y = modelOrthHess β U (.r a) (.r b) y := by
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [M7VertexLocal.m7v_frameD_nested_eq_dir β (.r a) (.r b) hUat hy]
  rw [orthHess_rr_gen]
  rw [pd_pd_eq_dir_dir β hy hUat (.r a) (.r b)]
  simp [frameField_m5, vfOfVar]

lemma classicalHess_ss (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hUat : ContDiffAt ℝ 2 U y)
    (hy : y ∈ regularModel κ ι) (i j : ι) :
    classicalHess β U (.s i) (.s j) y = modelOrthHess β U (.s i) (.s j) y := by
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [M7VertexLocal.m7v_frameD_nested_eq_dir β (.s i) (.s j) hUat hy]
  rw [orthHess_ss_gen]
  rw [pd_pd_eq_dir_dir β hy hUat (.s i) (.s j)]
  simp [frameField_m5, vfOfVar]

lemma classicalHess_rs (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hUat : ContDiffAt ℝ 2 U y)
    (hy : y ∈ regularModel κ ι) (a : κ) (i : ι) :
    classicalHess β U (.r a) (.s i) y = modelOrthHess β U (.r a) (.s i) y := by
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [M7VertexLocal.m7v_frameD_nested_eq_dir β (.r a) (.s i) hUat hy]
  rw [orthHess_rs]
  rw [pd_pd_eq_dir_dir β hy hUat (.r a) (.s i)]
  simp [frameField_m5, vfOfVar]

lemma classicalHess_sr (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hUat : ContDiffAt ℝ 2 U y)
    (hy : y ∈ regularModel κ ι) (i : ι) (a : κ) :
    classicalHess β U (.s i) (.r a) y = modelOrthHess β U (.s i) (.r a) y := by
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [M7VertexLocal.m7v_frameD_nested_eq_dir β (.s i) (.r a) hUat hy]
  rw [orthHess_sr]
  rw [pd_pd_eq_dir_dir β hy hUat (.s i) (.r a)]
  simp [frameField_m5, vfOfVar]

lemma classicalHess_θs (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hUat : ContDiffAt ℝ 2 U y)
    (hy : y ∈ regularModel κ ι) (a : κ) (i : ι) :
    classicalHess β U (.θ a) (.s i) y = modelOrthHess β U (.θ a) (.s i) y := by
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [M7VertexLocal.m7v_frameD_nested_eq_dir β (.θ a) (.s i) hUat hy]
  rw [orthHess_θs]
  rw [pd_pd_eq_dir_dir β hy hUat (.θ a) (.s i)]
  simp only [vfOfVar, frameField_m5, polarOf]
  rw [dir_R_eq_mul_dir_Y β a hy]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  field_simp [hb, hr]

lemma classicalHess_sθ (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hUat : ContDiffAt ℝ 2 U y)
    (hy : y ∈ regularModel κ ι) (i : ι) (a : κ) :
    classicalHess β U (.s i) (.θ a) y = modelOrthHess β U (.s i) (.θ a) y := by
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [M7VertexLocal.m7v_frameD_nested_eq_dir β (.s i) (.θ a) hUat hy]
  rw [orthHess_sθ]
  rw [pd_pd_eq_dir_dir β hy hUat (.s i) (.θ a)]
  simp only [vfOfVar, frameField_m5, polarOf]
  have hloc : dir (vfR a) U =ᶠ[𝓝 y]
      fun z => ((β a).beta * ‖z.cone a‖) * dir (vfY β a) U z := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    exact dir_R_eq_mul_dir_Y β a hz
  rw [dir_congr_eventually hloc]
  have hr : DifferentiableAt ℝ (fun z => (β a).beta * ‖z.cone a‖) y :=
    (differentiableAt_r a hy).const_mul (β a).beta
  have hq : DifferentiableAt ℝ (dir (vfY β a) U) y :=
    differentiableAt_dir_Y β a hUat hy
  rw [dir_mul hr hq, dir_const_mul (β a).beta (differentiableAt_r a hy),
    dir_r_S β a hy i]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr0 : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  field_simp [hb, hr0]
  ring

lemma classicalHess_rθ_same (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hUat : ContDiffAt ℝ 2 U y)
    (hy : y ∈ regularModel κ ι) (a : κ) :
    classicalHess β U (.r a) (.θ a) y = modelOrthHess β U (.r a) (.θ a) y := by
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [M7VertexLocal.m7v_frameD_nested_eq_dir β (.r a) (.θ a) hUat hy]
  rw [orthHess_rθ]
  rw [pd_pd_eq_dir_dir β hy hUat (.r a) (.θ a)]
  rw [pd_model_eq_dir β hy (hUat.differentiableAt (by norm_num)) (.θ a)]
  simp only [vfOfVar, frameField_m5, polarOf]
  rw [dir_X_dir_R β a hUat hy]
  rw [dir_R_eq_mul_dir_Y β a hy]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  field_simp [hb, hr]
  ring

lemma classicalHess_rθ_of_ne (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hUat : ContDiffAt ℝ 2 U y)
    (hy : y ∈ regularModel κ ι) {a b : κ} (hab : a ≠ b) :
    classicalHess β U (.r a) (.θ b) y = modelOrthHess β U (.r a) (.θ b) y := by
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [M7VertexLocal.m7v_frameD_nested_eq_dir β (.r a) (.θ b) hUat hy]
  rw [orthHess_rθ_of_ne β a b hab]
  rw [pd_pd_eq_dir_dir β hy hUat (.r a) (.θ b)]
  simp only [vfOfVar, frameField_m5, polarOf]
  rw [dir_X_dir_R_eq β hab hy hUat]
  have hb : (β b).beta ≠ 0 := (β b).pos.ne'
  have hr : ‖y.cone b‖ ≠ 0 := (norm_pos_iff.mpr (hy b)).ne'
  field_simp [hb, hr]

lemma classicalHess_θr_same (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hUat : ContDiffAt ℝ 2 U y)
    (hy : y ∈ regularModel κ ι) (a : κ) :
    classicalHess β U (.θ a) (.r a) y = modelOrthHess β U (.θ a) (.r a) y := by
  unfold classicalHess modelOrthHess
  simp only [connAction, ite_eq_left, classicalGrad]
  rw [M7VertexLocal.m7v_frameD_nested_eq_dir β (.θ a) (.r a) hUat hy]
  rw [frameD_eq_dirField_m5 β (.θ a) hy (hUat.differentiableAt (by norm_num))]
  rw [orthHess_θr]
  rw [pd_pd_eq_dir_dir β hy hUat (.θ a) (.r a)]
  rw [pd_model_eq_dir β hy (hUat.differentiableAt (by norm_num)) (.θ a)]
  simp only [vfOfVar, frameField_m5, polarOf]
  simp only [dir_R_eq_mul_dir_Y β a hy]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  field_simp [hb, hr]

lemma classicalHess_θr_of_ne (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hUat : ContDiffAt ℝ 2 U y)
    (hy : y ∈ regularModel κ ι) {a b : κ} (hab : a ≠ b) :
    classicalHess β U (.θ a) (.r b) y = modelOrthHess β U (.θ a) (.r b) y := by
  unfold classicalHess modelOrthHess
  simp only [connAction, hab, ite_false, sub_zero]
  rw [M7VertexLocal.m7v_frameD_nested_eq_dir β (.θ a) (.r b) hUat hy]
  rw [orthHess_θr_of_ne β a b hab]
  rw [pd_pd_eq_dir_dir β hy hUat (.θ a) (.r b)]
  simp only [vfOfVar, frameField_m5, polarOf]
  rw [dir_R_eq_mul_dir_Y β a hy]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  field_simp [hb, hr]

lemma classicalHess_θθ_same (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hUat : ContDiffAt ℝ 2 U y)
    (hy : y ∈ regularModel κ ι) (a : κ) :
    classicalHess β U (.θ a) (.θ a) y = modelOrthHess β U (.θ a) (.θ a) y := by
  unfold classicalHess modelOrthHess
  simp only [connAction, ite_eq_left, classicalGrad]
  rw [M7VertexLocal.m7v_frameD_nested_eq_dir β (.θ a) (.θ a) hUat hy]
  rw [frameD_eq_dirField_m5 β (.r a) hy (hUat.differentiableAt (by norm_num))]
  rw [orthHess_tt]
  rw [pd_pd_eq_dir_dir β hy hUat (.θ a) (.θ a)]
  rw [pd_model_eq_dir β hy (hUat.differentiableAt (by norm_num)) (.r a)]
  simp only [vfOfVar, frameField_m5, polarOf]
  rw [dir_R_dir_R β a hUat hy]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  field_simp [hb, hr]
  ring

lemma classicalHess_θθ_of_ne (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hUat : ContDiffAt ℝ 2 U y)
    (hy : y ∈ regularModel κ ι) {a b : κ} (hab : a ≠ b) :
    classicalHess β U (.θ a) (.θ b) y = modelOrthHess β U (.θ a) (.θ b) y := by
  unfold classicalHess modelOrthHess
  simp only [connAction, hab, ite_false, sub_zero]
  rw [M7VertexLocal.m7v_frameD_nested_eq_dir β (.θ a) (.θ b) hUat hy]
  rw [orthHess_θθ_of_ne β a b hab]
  rw [pd_pd_eq_dir_dir β hy hUat (.θ a) (.θ b)]
  simp only [vfOfVar, frameField_m5, polarOf]
  rw [dir_R_dir_R_cross β hab hy hUat]
  have hba : (β a).beta ≠ 0 := (β a).pos.ne'
  have hbb : (β b).beta ≠ 0 := (β b).pos.ne'
  have hra : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  have hrb : ‖y.cone b‖ ≠ 0 := (norm_pos_iff.mpr (hy b)).ne'
  field_simp [hba, hbb, hra, hrb]

/-- For a classical `C²` representative on the regular locus, the frame-connection
expression is exactly the existing intrinsic `orthHess`, for every pair of frame directions. -/
lemma classicalHess_eq_modelOrthHess (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hUat : ContDiffAt ℝ 2 U y)
    (hy : y ∈ regularModel κ ι) (i j : ConeVar κ ι) :
    classicalHess β U i j y = modelOrthHess β U i j y := by
  cases i with
  | r a =>
      cases j with
      | r b => exact classicalHess_rr β hUat hy a b
      | θ b =>
          by_cases h : a = b
          · subst b
            exact classicalHess_rθ_same β hUat hy a
          · exact classicalHess_rθ_of_ne β hUat hy h
      | s k => exact classicalHess_rs β hUat hy a k
  | θ a =>
      cases j with
      | r b =>
          by_cases h : a = b
          · subst b
            exact classicalHess_θr_same β hUat hy a
          · exact classicalHess_θr_of_ne β hUat hy h
      | θ b =>
          by_cases h : a = b
          · subst b
            exact classicalHess_θθ_same β hUat hy a
          · exact classicalHess_θθ_of_ne β hUat hy h
      | s k => exact classicalHess_θs β hUat hy a k
  | s k =>
      cases j with
      | r a => exact classicalHess_sr β hUat hy k a
      | θ a => exact classicalHess_sθ β hUat hy k a
      | s l => exact classicalHess_ss β hUat hy k l


lemma classicalHess_rr_factor (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (hUat : ContDiffAt ℝ 2 U y) (a : κ) :
    classicalHess β U (.r a) (.r a) y = factorA β a U y := by
  have hU1 : DifferentiableAt ℝ U y := hUat.differentiableAt (by norm_num)
  have hconn : connAction β (.r a) (.r a) (classicalGrad β U) y = 0 := by
    simp [connAction]
  have hcd : classicalHess β U (.r a) (.r a) y =
      frameD β (.r a) (frameD β (.r a) U) y := by
    simp [classicalHess, hconn]
  rw [hcd, M7VertexLocal.m7v_frameD_nested_eq_dir β (.r a) (.r a) hUat hy]
  simp [factorA, frameField_m5]

lemma classicalHess_rθ_factor (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (hUat : ContDiffAt ℝ 2 U y) (a : κ) :
    classicalHess β U (.r a) (.θ a) y = factorB β a U y := by
  have hconn : connAction β (.r a) (.θ a) (classicalGrad β U) y = 0 := by
    simp [connAction]
  have hcd : classicalHess β U (.r a) (.θ a) y =
      frameD β (.r a) (frameD β (.θ a) U) y := by
    simp [classicalHess, hconn]
  rw [hcd, M7VertexLocal.m7v_frameD_nested_eq_dir β (.r a) (.θ a) hUat hy]
  simp [factorB, frameField_m5]

lemma classicalHess_θθ_factor (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (hUat : ContDiffAt ℝ 2 U y) (a : κ) :
    classicalHess β U (.θ a) (.θ a) y = factorC β a U y := by
  have hU1 : DifferentiableAt ℝ U y := hUat.differentiableAt (by norm_num)
  have hXU : classicalGrad β U (.r a) y = dir (vfX a) U y := by
    simp only [classicalGrad]
    rw [frameD_eq_dirField_m5 β (.r a) hy hU1]
    rfl
  have hconn : connAction β (.θ a) (.θ a) (classicalGrad β U) y =
      -(‖y.cone a‖)⁻¹ * dir (vfX a) U y := by
    simp [connAction, hXU]
  have hcd : classicalHess β U (.θ a) (.θ a) y =
      frameD β (.θ a) (frameD β (.θ a) U) y -
        (-(‖y.cone a‖)⁻¹ * dir (vfX a) U y) := by
    simp [classicalHess, hconn]
  rw [hcd, M7VertexLocal.m7v_frameD_nested_eq_dir β (.θ a) (.θ a) hUat hy]
  simp [factorC, frameField_m5]


lemma m4Cutoff_mem_Icc {ψ : ℝ → ℝ} (hψ0 : ∀ u, 0 ≤ ψ u) (hψ1 : ∀ u, ψ u ≤ 1)
    (p : RealConeModel κ ι) (S : ℝ) (y : RealConeModel κ ι) :
    0 ≤ m4Cutoff ψ p S y ∧ m4Cutoff ψ p S y ≤ 1 := by
  unfold m4Cutoff
  exact ⟨hψ0 _, hψ1 _⟩

lemma continuousOn_factorGradSq_of_contDiffOn_ball (β : κ → ConeAngle) (a : κ)
    {U : RealConeModel κ ι → ℝ} {p : RealConeModel κ ι} {R : ℝ}
    (hUinf : ContDiffOn ℝ ∞ U (ball p R ∩ regularModel κ ι)) :
    ContinuousOn (factorGradSq β a U) (ball p R ∩ regularModel κ ι) := by
  have hSopen : IsOpen (ball p R ∩ regularModel κ ι) :=
    Metric.isOpen_ball.inter isOpen_regularModel
  have hU1 : ContDiffOn ℝ 1 U (ball p R ∩ regularModel κ ι) := hUinf.of_le (by simp)
  have hfd : ContinuousOn (fderiv ℝ U) (ball p R ∩ regularModel κ ι) :=
    hU1.continuousOn_fderiv_of_isOpen hSopen le_rfl
  have hfieldX : ContinuousOn (fun y : RealConeModel κ ι => vfX a y)
      (ball p R ∩ regularModel κ ι) :=
    (contDiffOn_vfX (ι := ι) a).continuousOn.mono inter_subset_right
  have hfieldY : ContinuousOn (fun y : RealConeModel κ ι => vfY β a y)
      (ball p R ∩ regularModel κ ι) :=
    (contDiffOn_vfY β a).continuousOn.mono inter_subset_right
  have hP : ContinuousOn (factorP β a U) (ball p R ∩ regularModel κ ι) := by
    change ContinuousOn (fun y => (fderiv ℝ U y) (vfX a y)) _
    exact hfd.clm_apply hfieldX
  have hQ : ContinuousOn (factorQ β a U) (ball p R ∩ regularModel κ ι) := by
    change ContinuousOn (fun y => (fderiv ℝ U y) (vfY β a y)) _
    exact hfd.clm_apply hfieldY
  change ContinuousOn (fun y => factorP β a U y ^ 2 + factorQ β a U y ^ 2) _
  exact (hP.pow 2).add (hQ.pow 2)

lemma continuousOn_factorLap_of_contDiffOn_ball (β : κ → ConeAngle) (a : κ)
    {U : RealConeModel κ ι → ℝ} {p : RealConeModel κ ι} {R : ℝ}
    (hUinf : ContDiffOn ℝ ∞ U (ball p R ∩ regularModel κ ι)) :
    ContinuousOn (factorLap β a U) (ball p R ∩ regularModel κ ι) := by
  have hU2 : ContDiffOn ℝ 2 U (ball p R ∩ regularModel κ ι) := hUinf.of_le (by simp)
  have hD : ContinuousOn (fun y => (D2Op.lap a : D2Op β ι).eval U y)
      (ball p R ∩ regularModel κ ι) :=
    continuousOn_eval (β := β) (D2Op.lap a) (O := ball p R) Metric.isOpen_ball hU2
  refine hD.congr fun y hy => ?_
  have hy2 : ContDiffAt ℝ 2 U y :=
    hU2.contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds hy)
  exact factorLap_eq_D2Op_lap β a hy2 hy.2

lemma continuousOn_theta_mul_factorLap_sq {β : κ → ConeAngle} {θ : RealConeModel κ ι → ℝ}
    (hθ : Continuous θ) {U : RealConeModel κ ι → ℝ} {p : RealConeModel κ ι} {R : ℝ}
    (hθsupp : tsupport θ ⊆ ball p R)
    (hUinf : ContDiffOn ℝ ∞ U (ball p R ∩ regularModel κ ι)) (a : κ) :
    ContinuousOn (fun y => θ y * factorLap β a U y ^ 2) (regularModel κ ι) := by
  have hLap_cont := continuousOn_factorLap_of_contDiffOn_ball β a (R := R) hUinf
  intro y hyreg
  by_cases hyR : y ∈ ball p R
  · have hyopen : y ∈ ball p R ∩ regularModel κ ι := ⟨hyR, hyreg⟩
    have h1 : ContinuousAt (fun y => θ y * factorLap β a U y ^ 2) y :=
      (hθ.continuousAt).mul ((hLap_cont.continuousAt
        ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds hyopen)).pow 2)
    exact h1.continuousWithinAt
  · have hnot : y ∉ tsupport θ := fun hmem => hyR (hθsupp hmem)
    have hopen : IsOpen (tsupport θ)ᶜ := (isClosed_tsupport θ).isOpen_compl
    have hev : (fun z => θ z * factorLap β a U z ^ 2) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with z hz
      have hθz := image_eq_zero_of_notMem_tsupport hz
      simp [hθz]
    exact (continuousAt_const.congr_of_eventuallyEq hev).continuousWithinAt

lemma m4_fderiv_sq_integrable_ball (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)}
    (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    IntegrableOn (fun y => ‖fderiv ℝ U y‖ ^ 2) (ball p (R / 2)) volume := by
  let q : 𝔼 := coordIso e p
  let u : 𝔼 → ℝ := fun x => U ((coordIso e).symm x)
  have hgrad := m9_isRep_gradient_ae (β := β) e (Ω := ball q R) (isOpen_ball) hv hU
  have hsub : Metric.ball q (R / 2) ⊆ Metric.ball q R :=
    Metric.ball_subset_ball (by linarith)
  have hgrad' := ae_restrict_of_ae_restrict_of_subset hsub hgrad
  -- MemLp of `‖v.snd‖²` on the smaller Euclidean ball
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball q (R / 2))) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hvsnd := (Lp.memLp v.snd).mono_measure
    (Measure.restrict_mono hsub le_rfl)
  have hIntEuc : IntegrableOn (fun x => ‖gradient u x‖ ^ 2) (Metric.ball q (R / 2)) volume := by
    have hEq : (fun x => ‖gradient u x‖ ^ 2) =ᵐ[volume.restrict (Metric.ball q (R / 2))]
        fun x => ‖v.snd x‖ ^ 2 := by
      filter_upwards [hgrad'] with x hx
      rw [hx]
    exact (hvsnd.norm.integrable_sq).congr hEq.symm
  -- change variables to the model ball
  have hIntModel : IntegrableOn (fun y => ‖gradient u (coordIso e y)‖ ^ 2)
      (ball p (R / 2)) volume :=
    (M6.m6_integrableOn_coordIso (e := e) p (R / 2) (g := fun x => ‖gradient u x‖ ^ 2)).mpr hIntEuc
  refine hIntModel.congr ?_
  filter_upwards with y
  have h := m9_gradient_comp_coordIso_norm e U (coordIso e y)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  rw [h]



/-- **Factorwise intrinsic Hessian bound for smooth representatives.** -/
lemma m4_factor_hessian_bound (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ c ≤ 1 / 4 ∧
      ∀ (p : RealConeModel κ ι) (R : ℝ)
        (f : RealConeModel κ ι → ℝ)
        (hfzero : ∃ ε : ℝ, 0 < ε ∧ ∀ y, (∃ a, ‖y.cone a‖ < ε) → f y = 0)
        (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
        (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) R)]
          fun x => f ((coordIso e).symm x))
        (v : L2Pair volume (ball (coordIso e p) R))
        (hv : (coneCoeff β e).IsWeakSolution F v)
        (U : RealConeModel κ ι → ℝ) (hU : IsRep e v U)
        (hUinf : ContDiffOn ℝ ∞ U (ball p R ∩ regularModel κ ι))
        (hR : 0 < R) (a : κ),
        IntegrableOn (fun y => factorHessNormSq β a U y) (ball p (c * R)) ∧
        ∫ y in ball p (c * R), factorHessNormSq β a U y ≤
          C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
  classical
  obtain ⟨C_H0, c_H, hcH, hH⟩ := hessian_bound hd β hβ e
  let C_H : ℝ := max C_H0 0
  have hCH0 : 0 ≤ C_H := le_max_right _ _
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1, hψone, hψzero, hψsupp⟩ := m4_exists_psi
  obtain ⟨B1, B2, hB10, hB20, hψder⟩ := m4_psi_deriv_bounds hψ hψc
  obtain ⟨Γ, hΓ0, hcac⟩ := exists_caccioppoli_ball_scaled (d := d)
  let α : ℝ := min c_H (1 / 2)
  have hα0 : 0 < α := lt_min hcH (by norm_num)
  have hαhalf : α ≤ 1 / 2 := min_le_right _ _
  have hαcH : α ≤ c_H := min_le_left _ _
  let c : ℝ := α / 4
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hcle : c ≤ 1 / 4 := by dsimp [c]; nlinarith
  let cA : CoeffField 𝔼 volume := coneCoeff β e
  let CB : ℝ := ∑ b, (1 + ((β b).beta)⁻¹ ^ 2)
  have hCB0 : 0 ≤ CB := by
    dsimp [CB]; exact Finset.sum_nonneg fun b _ => by positivity
  let Kcac : ℝ := 1 + 4 * cA.Λ * Γ ^ 2
  have hKcac0 : 0 ≤ Kcac := by
    dsimp [Kcac]
    have hΛ : 0 ≤ cA.Λ := cA.Λ_pos.le
    positivity
  let Ccac : ℝ := (1 / cA.lam) * max (1 / (4 * α ^ 2)) (4 * Kcac / α ^ 2)
  have hCcac0 : 0 ≤ Ccac := by
    dsimp [Ccac]
    have h1 : 0 ≤ 1 / (4 * α ^ 2) := by positivity
    have hmax : 0 ≤ max (1 / (4 * α ^ 2)) (4 * Kcac / α ^ 2) :=
      le_trans h1 (le_max_left _ _)
    have h3 : 0 ≤ 1 / cA.lam := div_nonneg zero_le_one cA.lam_pos.le
    exact mul_nonneg h3 hmax
  let Cgrad : ℝ := CB * B1 ^ 2 * CB * Ccac
  have hCgrad0 : 0 ≤ Cgrad := by dsimp [Cgrad]; positivity
  let C : ℝ := max (2 * C_H + 8 * Cgrad) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨C, c, hC0, hc0, hcle, ?_⟩
  intro p R f hfzero F hF v hv U hU hUinf hR a
  let Base : ℝ := ‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2
  have hBase0 : 0 ≤ Base := by dsimp [Base]; positivity
  let S : ℝ := α * R
  have hSpos : 0 < S := mul_pos hα0 hR
  let η : RealConeModel κ ι → ℝ := m4Cutoff ψ p S
  have hηcont : ContDiff ℝ ∞ η := m4Cutoff_contDiff hψ p S
  have hηs : HasCompactSupport η := m4Cutoff_hasCompactSupport hψzero hSpos
  have hηball : tsupport η ⊆ closedBall p (S / 2) := by
    have hsub : Function.support η ⊆ closedBall p (S / 2) :=
      m4Cutoff_support_subset_closedBall hψzero hSpos
    exact closure_minimal hsub isClosed_closedBall
  have hr0 : 0 < S / 2 := by positivity
  have h2rR : 2 * (S / 2) < R := by dsimp [S]; nlinarith [hαhalf, hR]
  have hηone : ∀ y ∈ ball p (S / 4), η y = 1 := fun y hy =>
    m4Cutoff_eq_one hψone hSpos hy
  have hηunit : ∀ y, 0 ≤ η y ∧ η y ≤ 1 := fun y =>
    m4Cutoff_mem_Icc hψ0 hψ1 p S y
  have hSRlt : S < R := by dsimp [S]; nlinarith [hαhalf, hR]
  obtain ⟨hInt_eta, hIneq_eta⟩ :=
    m4_integrated_cutoff_local hd β hβ e (p := p) (R := R) hR (f := f) hfzero hF hv hU
      hUinf (r := S / 2) hr0 h2rR (η := η) hηcont hηs hηball a
  obtain ⟨MG, ML, hMG0, hML0, hBounds⟩ :=
    m4_tsupport_bounds hd β hβ e hR (r := S / 2)
      (by dsimp [S]; nlinarith [hαhalf, hR]) (by positivity) hfzero hF hv hU hUinf hηs
      hηball a
  have hInt_target : IntegrableOn (fun y => factorHessNormSq β a U y) (ball p (S / 4)) volume := by
    refine (hInt_eta.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hηy : η y = 1 := hηone y hy
    simp [hηy]
  have hTarget_le : (∫ y in ball p (S / 4), factorHessNormSq β a U y) ≤
      ∫ y, η y ^ 2 * factorHessNormSq β a U y := by
    calc ∫ y in ball p (S / 4), factorHessNormSq β a U y
        = ∫ y in ball p (S / 4), η y ^ 2 * factorHessNormSq β a U y := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
            have hηy : η y = 1 := hηone y hy
            simp [hηy]
      _ ≤ ∫ y, η y ^ 2 * factorHessNormSq β a U y := by
            refine setIntegral_le_integral hInt_eta ?_
            exact Eventually.of_forall fun y =>
              mul_nonneg (sq_nonneg _) (factorHessNormSq_nonneg β a U y)
  have hLapInt : Integrable (fun y => η y ^ 2 * factorLap β a U y ^ 2) := by
    have hcont : ContinuousOn (fun y => η y ^ 2 * factorLap β a U y ^ 2)
        (regularModel κ ι) := by
      have hθ : Continuous (fun y : RealConeModel κ ι => η y ^ 2) :=
        hηcont.continuous.pow 2
      have hθsupp : tsupport (fun y : RealConeModel κ ι => η y ^ 2) ⊆ ball p R := by
        have hsub : Function.support (fun y : RealConeModel κ ι => η y ^ 2) ⊆ tsupport η := by
          intro y hy
          by_contra hnot
          exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot])
        have h1 : tsupport (fun y : RealConeModel κ ι => η y ^ 2) ⊆ tsupport η :=
          closure_minimal hsub (isClosed_tsupport η)
        exact h1.trans (hηball.trans (Metric.closedBall_subset_ball (by dsimp [S]; nlinarith [hαhalf, hR])))
      exact continuousOn_theta_mul_factorLap_sq hθ hθsupp hUinf a
    have hmeas : AEStronglyMeasurable (fun y => η y ^ 2 * factorLap β a U y ^ 2) volume :=
      SwarmM6.aestronglyMeasurable_of_continuousOn_regular hcont
    have hηsq_int : Integrable (fun y => η y ^ 2) :=
      integrable_sq_of_contDiff_compact hηcont hηs
    refine (hηsq_int.const_mul (ML ^ 2)).mono' hmeas ?_
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hyreg
    by_cases hys : y ∈ tsupport η
    · have hLap := (hBounds y hyreg hys).2
      have hLap2 : factorLap β a U y ^ 2 ≤ ML ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hLap 2
      have hnonneg : 0 ≤ η y ^ 2 * factorLap β a U y ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      calc η y ^ 2 * factorLap β a U y ^ 2 ≤ η y ^ 2 * ML ^ 2 := by gcongr
        _ = ML ^ 2 * η y ^ 2 := by ring
    · have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hys
      simp [hη0]
  have hLapTerm_le : (∫ y, η y ^ 2 * factorLap β a U y ^ 2) ≤ C_H * Base := by
    have hpair := hH p R F v U hR hv hU (D2Op.lap a : D2Op β ι)
    have hDInt : IntegrableOn (fun y => ((D2Op.lap a : D2Op β ι).eval U y) ^ 2)
        (ball p (c_H * R)) volume := hpair.1
    have hDBound : (∫ y in ball p (c_H * R),
        ((D2Op.lap a : D2Op β ι).eval U y) ^ 2) ≤ C_H * Base := by
      have h := hpair.2
      have hle := mul_le_mul_of_nonneg_right (le_max_left C_H0 0) hBase0
      dsimp [Base] at hle ⊢
      exact h.trans hle
    have hzero_out : ∀ y, y ∉ ball p S → η y ^ 2 * factorLap β a U y ^ 2 = 0 := by
      intro y hy
      have hyn : y ∉ tsupport η := fun hmem =>
        hy (Metric.closedBall_subset_ball (by linarith [hSpos]) (hηball hmem))
      have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hyn
      simp [hη0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
      (s := ball p S) (f := fun y => η y ^ 2 * factorLap β a U y ^ 2) hzero_out]
    have hS_cH : ball p S ⊆ ball p (c_H * R) := by
      apply Metric.ball_subset_ball
      dsimp [S]; nlinarith [hαcH, hR]
    have hS_R : S ≤ R := le_of_lt hSRlt
    have hEq : ∀ᵐ y ∂volume.restrict (ball p S),
        η y ^ 2 * factorLap β a U y ^ 2 ≤
          ((D2Op.lap a : D2Op β ι).eval U y) ^ 2 := by
      filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι)),
        ae_restrict_mem measurableSet_ball] with y hyreg hyball
      have hyR : y ∈ ball p R := Metric.ball_subset_ball hS_R hyball
      have hy2 : ContDiffAt ℝ 2 U y :=
        (hUinf.contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds
          ⟨hyR, hyreg⟩)).of_le (by simp)
      have hlap : factorLap β a U y = (D2Op.lap a : D2Op β ι).eval U y :=
        factorLap_eq_D2Op_lap β a hy2 hyreg
      rw [hlap]
      have hη01 := hηunit y
      have hη2le : η y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (η y)]
      have hX2 : 0 ≤ ((D2Op.lap a : D2Op β ι).eval U y) ^ 2 := sq_nonneg _
      calc η y ^ 2 * ((D2Op.lap a : D2Op β ι).eval U y) ^ 2
          ≤ 1 * ((D2Op.lap a : D2Op β ι).eval U y) ^ 2 := by gcongr
        _ = ((D2Op.lap a : D2Op β ι).eval U y) ^ 2 := one_mul _
    have hIntS : IntegrableOn (fun y => η y ^ 2 * factorLap β a U y ^ 2)
        (ball p S) volume :=
      hLapInt.mono_measure Measure.restrict_le_self
    calc ∫ y in ball p S, η y ^ 2 * factorLap β a U y ^ 2
        ≤ ∫ y in ball p S, ((D2Op.lap a : D2Op β ι).eval U y) ^ 2 :=
          integral_mono_ae hIntS (hDInt.mono_set hS_cH) hEq
      _ ≤ ∫ y in ball p (c_H * R),
            ((D2Op.lap a : D2Op β ι).eval U y) ^ 2 :=
          setIntegral_mono_set hDInt (Eventually.of_forall fun y => sq_nonneg _)
            (Eventually.of_forall hS_cH)
      _ ≤ C_H * Base := hDBound
  have hFDBd : (∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2) ≤
      (1 / cA.lam) * ((R / 2) ^ 2 * ‖F‖ ^ 2 + Kcac / (R / 2) ^ 2 * ‖v.fst‖ ^ 2) := by
    have hCac : cA.lam * (∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2) ≤
        (R / 2) ^ 2 * ‖F‖ ^ 2 + Kcac / (R / 2) ^ 2 * ‖v.fst‖ ^ 2 := by
      let q : 𝔼 := coordIso e p
      let u : 𝔼 → ℝ := fun x => U ((coordIso e).symm x)
      have hR2 : 0 < R / 2 := by positivity
      have hsub : Metric.ball q (2 * (R / 2)) ⊆ Metric.ball q R := by
        rw [show 2 * (R / 2) = R by ring]
      have h := hcac (coneCoeff β e) (fun t ht x => coneCoeffA_smul β e ht.ne' x)
        (Ω := Metric.ball q R) Metric.isOpen_ball q hR2 hsub hv
      rw [show 2 * (R / 2) = R by ring] at h
      rw [← norm_sq_eq_integral_real F, ← norm_sq_eq_integral_real v.fst] at h
      have hgrad := m9_isRep_gradient_ae (β := β) e (Ω := Metric.ball q R)
        Metric.isOpen_ball hv hU
      have hgrad' := ae_restrict_of_ae_restrict_of_subset
        (Metric.ball_subset_ball (show R / 2 ≤ R by linarith)) hgrad
      have hleft : (∫ x in Metric.ball q (R / 2), ‖v.snd x‖ ^ 2) =
          ∫ x in Metric.ball q (R / 2), ‖gradient u x‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hgrad'] with x hx
        rw [hx]
      rw [hleft] at h
      have hEuclid : (∫ x in Metric.ball q (R / 2), ‖gradient u x‖ ^ 2) =
          ∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2 := by
        rw [m9_setIntegral_coordIso e p (R / 2) (fun y => ‖fderiv ℝ U y‖ ^ 2)]
        apply integral_congr_ae
        filter_upwards with x
        have hg := m9_gradient_comp_coordIso_norm e U x
        exact congrArg (fun t : ℝ => t ^ 2) hg
      rw [hEuclid] at h
      simpa [Kcac] using h
    have hlam := cA.lam_pos
    calc ∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2
        ≤ ((R / 2) ^ 2 * ‖F‖ ^ 2 + Kcac / (R / 2) ^ 2 * ‖v.fst‖ ^ 2) / cA.lam := by
          rw [le_div_iff₀ hlam]
          simpa [mul_comm] using hCac
      _ = (1 / cA.lam) * ((R / 2) ^ 2 * ‖F‖ ^ 2 +
            Kcac / (R / 2) ^ 2 * ‖v.fst‖ ^ 2) := by ring
  have hGη_le : ∀ᵐ y ∂volume, factorGradSq β a η y ≤ CB * (B1 / S) ^ 2 := by
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hyreg
    by_cases hys : y ∈ tsupport η
    · have hdist : ‖y - p‖ ≤ S / 2 := by
        have hmem := Metric.mem_closedBall.mp (hηball hys)
        simpa [dist_eq_norm] using hmem
      have hfd_norm : ‖fderiv ℝ η y‖ ≤ B1 / S := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        have hform := m4Cutoff_fderiv (hψ.differentiable (by simp)) p S y v
        rw [hform]
        have hψabs : |deriv ψ (‖y - p‖ ^ 2 / S ^ 2)| ≤ B1 := (hψder _).1
        have hinner : |⟪y - p, v⟫_ℝ| ≤ ‖y - p‖ * ‖v‖ := abs_real_inner_le_norm _ _
        have hcoef : |2 * deriv ψ (‖y - p‖ ^ 2 / S ^ 2) / S ^ 2| ≤
            2 * B1 / S ^ 2 := by
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
            abs_of_pos (by positivity : (0 : ℝ) < S ^ 2)]
          gcongr
        calc ‖(2 * deriv ψ (‖y - p‖ ^ 2 / S ^ 2) / S ^ 2) * ⟪y - p, v⟫_ℝ‖
            = |(2 * deriv ψ (‖y - p‖ ^ 2 / S ^ 2) / S ^ 2) * ⟪y - p, v⟫_ℝ| :=
              Real.norm_eq_abs _
          _ = |2 * deriv ψ (‖y - p‖ ^ 2 / S ^ 2) / S ^ 2| * |⟪y - p, v⟫_ℝ| :=
              abs_mul _ _
          _ ≤ (2 * B1 / S ^ 2) * (‖y - p‖ * ‖v‖) := by gcongr
          _ ≤ (2 * B1 / S ^ 2) * ((S / 2) * ‖v‖) := by gcongr
          _ = (B1 / S) * ‖v‖ := by field_simp [hSpos.ne']
      have hsum := sum_factorGradSq_le_fderiv (β := β) (f := η) hyreg
      have hsingle : factorGradSq β a η y ≤ ∑ b, factorGradSq β b η y :=
        Finset.single_le_sum (f := fun b => factorGradSq β b η y)
          (fun b _ => factorGradSq_nonneg β b η y) (Finset.mem_univ a)
      have hle : factorGradSq β a η y ≤ CB * ‖fderiv ℝ η y‖ ^ 2 :=
        hsingle.trans (by simpa [CB] using hsum)
      have hsq : ‖fderiv ℝ η y‖ ^ 2 ≤ (B1 / S) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hfd_norm 2
      exact hle.trans (mul_le_mul_of_nonneg_left hsq hCB0)
    · have h0 := factorGradSq_eq_zero_of_notMem_tsupport (β := β) (a := a) (f := η) hys
      rw [h0]
      exact mul_nonneg hCB0 (sq_nonneg _)
  have hFDInt : IntegrableOn (fun y => ‖fderiv ℝ U y‖ ^ 2) (ball p (R / 2)) volume :=
    m4_fderiv_sq_integrable_ball β e hR hv hU
  have hGη_cont : ContinuousOn (factorGradSq β a η) (regularModel κ ι) := by
    have hv3 : ContDiffOn ℝ 3 η (regularModel κ ι) := hηcont.contDiffOn.of_le (by simp)
    have hp := (contDiffOn_factorP β a hv3).continuousOn
    have hq := (contDiffOn_factorQ β a hv3).continuousOn
    change ContinuousOn (fun y => factorP β a η y ^ 2 + factorQ β a η y ^ 2) _
    exact (hp.pow 2).add (hq.pow 2)
  have hGU_cont : ContinuousOn (factorGradSq β a U) (ball p (R / 2) ∩ regularModel κ ι) := by
    have h := continuousOn_factorGradSq_of_contDiffOn_ball (β := β) (a := a) (R := R) hUinf
    refine h.mono ?_
    intro y hy
    exact ⟨Metric.ball_subset_ball (by linarith) hy.1, hy.2⟩
  have hProd_meas : AEStronglyMeasurable
      (fun y => factorGradSq β a η y * factorGradSq β a U y)
      (volume.restrict (ball p (R / 2))) := by
    have hcont : ContinuousOn (fun y => factorGradSq β a η y * factorGradSq β a U y)
        (ball p (R / 2) ∩ regularModel κ ι) :=
      hGη_cont.mono inter_subset_right |>.mul hGU_cont
    exact M2VertexLimit.m2_aestronglyMeasurable_of_continuousOn_inter_reg
      isOpen_ball.measurableSet hcont
  have hProd_bound : ∀ᵐ y ∂volume.restrict (ball p (R / 2)),
      factorGradSq β a η y * factorGradSq β a U y ≤
        (CB * (B1 / S) ^ 2 * CB) * ‖fderiv ℝ U y‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι)),
      ae_restrict_of_ae hGη_le] with y hyreg hGη
    by_cases hys : y ∈ tsupport η
    · have hsum := sum_factorGradSq_le_fderiv (β := β) (f := U) hyreg
      have hsingle : factorGradSq β a U y ≤ ∑ b, factorGradSq β b U y :=
        Finset.single_le_sum (f := fun b => factorGradSq β b U y)
          (fun b _ => factorGradSq_nonneg β b U y) (Finset.mem_univ a)
      have hGU : factorGradSq β a U y ≤ CB * ‖fderiv ℝ U y‖ ^ 2 :=
        hsingle.trans (by simpa [CB] using hsum)
      calc factorGradSq β a η y * factorGradSq β a U y
          ≤ (CB * (B1 / S) ^ 2) * (CB * ‖fderiv ℝ U y‖ ^ 2) :=
            mul_le_mul hGη hGU (factorGradSq_nonneg β a U y)
              (mul_nonneg hCB0 (sq_nonneg _))
        _ = (CB * (B1 / S) ^ 2 * CB) * ‖fderiv ℝ U y‖ ^ 2 := by ring
    · have hη0 := factorGradSq_eq_zero_of_notMem_tsupport (β := β) (a := a) (f := η) hys
      have hprod0 : factorGradSq β a η y * factorGradSq β a U y = 0 := by simp [hη0]
      rw [hprod0]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCB0 (sq_nonneg _)) hCB0) (sq_nonneg _)
  have hProd_bdd_norm : ∀ᵐ y ∂volume.restrict (ball p (R / 2)),
      ‖factorGradSq β a η y * factorGradSq β a U y‖ ≤
        (CB * (B1 / S) ^ 2 * CB) * ‖fderiv ℝ U y‖ ^ 2 := by
    filter_upwards [hProd_bound] with y hy
    have hnn : 0 ≤ factorGradSq β a η y * factorGradSq β a U y :=
      mul_nonneg (factorGradSq_nonneg β a η y) (factorGradSq_nonneg β a U y)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hy
  have hProd_int_ball : IntegrableOn
      (fun y => factorGradSq β a η y * factorGradSq β a U y) (ball p (R / 2)) volume :=
    (hFDInt.const_mul (CB * (B1 / S) ^ 2 * CB)).mono' hProd_meas hProd_bdd_norm
  have hProd_zero : ∀ y, y ∉ ball p (R / 2) →
      factorGradSq β a η y * factorGradSq β a U y = 0 := by
    intro y hy
    have hsub_ball : closedBall p (S / 2) ⊆ ball p (R / 2) := by
      apply Metric.closedBall_subset_ball
      dsimp [S]; nlinarith [hαhalf, hR]
    have hyn : y ∉ tsupport η := fun hmem => hy (hsub_ball (hηball hmem))
    have hη0 := factorGradSq_eq_zero_of_notMem_tsupport (β := β) (a := a) (f := η) hyn
    simp [hη0]
  have hGradTerm_le : (∫ y, factorGradSq β a η y * factorGradSq β a U y) ≤
      Cgrad * Base := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
      (s := ball p (R / 2))
      (f := fun y => factorGradSq β a η y * factorGradSq β a U y) hProd_zero]
    have hInt1 : (∫ y in ball p (R / 2), factorGradSq β a η y * factorGradSq β a U y) ≤
        ∫ y in ball p (R / 2), (CB * (B1 / S) ^ 2 * CB) * ‖fderiv ℝ U y‖ ^ 2 :=
      integral_mono_ae hProd_int_ball (hFDInt.const_mul _) hProd_bound
    have hInt2 : (∫ y in ball p (R / 2), (CB * (B1 / S) ^ 2 * CB) * ‖fderiv ℝ U y‖ ^ 2) =
        (CB * (B1 / S) ^ 2 * CB) * ∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2 := by
      rw [integral_const_mul]
    calc ∫ y in ball p (R / 2), factorGradSq β a η y * factorGradSq β a U y
        ≤ (CB * (B1 / S) ^ 2 * CB) * ∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2 := by
          rw [← hInt2]; exact hInt1
      _ ≤ (CB * (B1 / S) ^ 2 * CB) *
            ((1 / cA.lam) * ((R / 2) ^ 2 * ‖F‖ ^ 2 +
              Kcac / (R / 2) ^ 2 * ‖v.fst‖ ^ 2)) := by
          gcongr
      _ ≤ Cgrad * Base := by
          have hαne : α ≠ 0 := hα0.ne'
          have hRne : R ≠ 0 := hR.ne'
          have hlamne : cA.lam ≠ 0 := cA.lam_pos.ne'
          have hEqExpr : (CB * (B1 / S) ^ 2 * CB) *
              ((1 / cA.lam) * ((R / 2) ^ 2 * ‖F‖ ^ 2 +
                Kcac / (R / 2) ^ 2 * ‖v.fst‖ ^ 2)) =
              (CB * B1 ^ 2 * CB / cA.lam) *
                ((1 / (4 * α ^ 2)) * ‖F‖ ^ 2 +
                  (4 * Kcac / α ^ 2) * R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
            dsimp [S]
            field_simp [hαne, hRne, hlamne]
            ring
          rw [hEqExpr]
          have hpref0 : 0 ≤ CB * B1 ^ 2 * CB / cA.lam :=
            div_nonneg (mul_nonneg (mul_nonneg hCB0 (sq_nonneg B1)) hCB0) cA.lam_pos.le
          have hmaxF : 1 / (4 * α ^ 2) ≤
              max (1 / (4 * α ^ 2)) (4 * Kcac / α ^ 2) := le_max_left _ _
          have hmaxV : 4 * Kcac / α ^ 2 ≤
              max (1 / (4 * α ^ 2)) (4 * Kcac / α ^ 2) := le_max_right _ _
          have hRinv_nn : 0 ≤ R⁻¹ ^ 4 := by positivity
          have hbracket :
              (1 / (4 * α ^ 2)) * ‖F‖ ^ 2 + (4 * Kcac / α ^ 2) * R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 ≤
                max (1 / (4 * α ^ 2)) (4 * Kcac / α ^ 2) *
                  (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_right hmaxF (sq_nonneg ‖F‖)
            have h2 := mul_le_mul_of_nonneg_right hmaxV
              (mul_nonneg hRinv_nn (sq_nonneg ‖v.fst‖))
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left hbracket hpref0
          calc (CB * B1 ^ 2 * CB / cA.lam) *
                ((1 / (4 * α ^ 2)) * ‖F‖ ^ 2 +
                  (4 * Kcac / α ^ 2) * R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)
              ≤ (CB * B1 ^ 2 * CB / cA.lam) *
                  (max (1 / (4 * α ^ 2)) (4 * Kcac / α ^ 2) * Base) := by
                simpa [Base] using hmul
            _ = Cgrad * Base := by
                dsimp [Cgrad, Ccac]
                field_simp [hlamne]
  -- assemble
  have hTarget_ineq : (∫ y in ball p (S / 4), factorHessNormSq β a U y) ≤
      2 * (∫ y, η y ^ 2 * factorLap β a U y ^ 2) +
        8 * (∫ y, factorGradSq β a η y * factorGradSq β a U y) :=
    hTarget_le.trans hIneq_eta
  have hFinal : (∫ y in ball p (S / 4), factorHessNormSq β a U y) ≤ C * Base := by
    calc ∫ y in ball p (S / 4), factorHessNormSq β a U y
        ≤ 2 * (∫ y, η y ^ 2 * factorLap β a U y ^ 2) +
            8 * (∫ y, factorGradSq β a η y * factorGradSq β a U y) := hTarget_ineq
      _ ≤ 2 * (C_H * Base) + 8 * (Cgrad * Base) := by gcongr
      _ ≤ C * Base := by
          dsimp [C]
          have h1 : 2 * C_H + 8 * Cgrad ≤ max (2 * C_H + 8 * Cgrad) 0 := le_max_left _ _
          nlinarith [hBase0]
  have hcR : c * R = S / 4 := by dsimp [c, S]; ring
  rw [hcR]
  refine ⟨hInt_target, ?_⟩
  simpa [Base] using hFinal


lemma classicalHess_symm_local (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (hUat : ContDiffAt ℝ 2 U y)
    (i j : ConeVar κ ι) :
    classicalHess β U i j y = classicalHess β U j i y := by
  have hUat' : ContDiffAt ℝ 2 U (polarOf y).toModel := by
    rwa [polarOf_toModel]
  have hU2 : ContDiffAt ℝ 2 (fun c : PolarPoint κ ι => U c.toModel) (polarOf y) :=
    hUat'.comp (polarOf y)
      (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffAt
  rw [classicalHess_eq_modelOrthHess β hUat hy i j,
    classicalHess_eq_modelOrthHess β hUat hy j i]
  exact orthHess_symm β hU2 i j

noncomputable def Kbeta (β : κ → ConeAngle) : ℝ :=
  (1 + ∑ a : κ, ((β a).beta)⁻¹) ^ 2

lemma Kbeta_pos (β : κ → ConeAngle) (hβ : ∀ a, 0 < (β a).beta) :
    0 < Kbeta β := by
  unfold Kbeta
  have hsum : 0 ≤ ∑ a : κ, ((β a).beta)⁻¹ :=
    Finset.sum_nonneg fun a _ => inv_nonneg.mpr (hβ a).le
  positivity

lemma Kbeta_ge_one (β : κ → ConeAngle) (hβ : ∀ a, 0 < (β a).beta) :
    1 ≤ Kbeta β := by
  unfold Kbeta
  have hsum : 0 ≤ ∑ a : κ, ((β a).beta)⁻¹ :=
    Finset.sum_nonneg fun a _ => inv_nonneg.mpr (hβ a).le
  nlinarith

lemma inv_le_Kbeta (β : κ → ConeAngle) (hβ : ∀ a, 0 < (β a).beta) (a : κ) :
    ((β a).beta)⁻¹ ≤ Kbeta β := by
  unfold Kbeta
  have hsum : 0 ≤ ∑ b : κ, ((β b).beta)⁻¹ :=
    Finset.sum_nonneg fun b _ => inv_nonneg.mpr (hβ b).le
  have hsingle : ((β a).beta)⁻¹ ≤ ∑ b : κ, ((β b).beta)⁻¹ :=
    Finset.single_le_sum (f := fun b => ((β b).beta)⁻¹)
      (fun b _ => inv_nonneg.mpr (hβ b).le) (Finset.mem_univ a)
  nlinarith [sq_nonneg (1 + ∑ b : κ, ((β b).beta)⁻¹ - 1)]

lemma inv_mul_inv_le_Kbeta (β : κ → ConeAngle) (hβ : ∀ a, 0 < (β a).beta) (a b : κ) :
    ((β a).beta)⁻¹ * ((β b).beta)⁻¹ ≤ Kbeta β := by
  unfold Kbeta
  set T : ℝ := ∑ c : κ, ((β c).beta)⁻¹
  have hT : 0 ≤ T := Finset.sum_nonneg fun c _ => inv_nonneg.mpr (hβ c).le
  have ha : ((β a).beta)⁻¹ ≤ T :=
    Finset.single_le_sum (f := fun c => ((β c).beta)⁻¹)
      (fun c _ => inv_nonneg.mpr (hβ c).le) (Finset.mem_univ a)
  have hb : ((β b).beta)⁻¹ ≤ T :=
    Finset.single_le_sum (f := fun c => ((β c).beta)⁻¹)
      (fun c _ => inv_nonneg.mpr (hβ c).le) (Finset.mem_univ b)
  have ha0 : 0 ≤ ((β a).beta)⁻¹ := inv_nonneg.mpr (hβ a).le
  have hb0 : 0 ≤ ((β b).beta)⁻¹ := inv_nonneg.mpr (hβ b).le
  have hprod : ((β a).beta)⁻¹ * ((β b).beta)⁻¹ ≤ T * T :=
    mul_le_mul ha hb hb0 hT
  nlinarith

/-- Off-block frame Hessian components are scalar multiples of explicit `D₂` operators. -/
lemma classicalHess_offblock_repr (β : κ → ConeAngle) (hβpos : ∀ a, 0 < (β a).beta)
    (i j : ConeVar κ ι)
    (hnot : ¬ ∃ a : κ, (i = .r a ∨ i = .θ a) ∧ (j = .r a ∨ j = .θ a)) :
    ∃ (D : D2Op β ι) (c : ℝ), 0 ≤ c ∧ c ≤ Kbeta β ∧
      ∀ {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι},
        y ∈ regularModel κ ι → ContDiffAt ℝ 2 U y →
          classicalHess β U i j y = c * D.eval U y := by
  classical
  have hK1 : (1 : ℝ) ≤ Kbeta β := Kbeta_ge_one β hβpos
  have hK0 : (0 : ℝ) ≤ Kbeta β := le_trans zero_le_one hK1
  cases i with
  | s p =>
      cases j with
      | s q =>
          refine ⟨D2Op.ss p q, 1, zero_le_one, hK1, ?_⟩
          intro U y hy hUat
          rw [classicalHess_eq_modelOrthHess β hUat hy (.s p) (.s q)]
          unfold modelOrthHess D2Op.eval
          rw [D2Op.apply_ss (β := β) p q (fun c => U c.toModel) (polarOf y)]
          ring
      | r a =>
          refine ⟨D2Op.rs a p, 1, zero_le_one, hK1, ?_⟩
          intro U y hy hUat
          rw [classicalHess_symm_local β hy hUat (.s p) (.r a)]
          rw [classicalHess_eq_modelOrthHess β hUat hy (.r a) (.s p)]
          unfold modelOrthHess D2Op.eval
          rw [D2Op.apply_rs (β := β) a p (fun c => U c.toModel) (polarOf y)]
          ring
      | θ a =>
          refine ⟨D2Op.θs a p, ((β a).beta)⁻¹, inv_nonneg.mpr (hβpos a).le,
            inv_le_Kbeta β hβpos a, ?_⟩
          intro U y hy hUat
          rw [classicalHess_symm_local β hy hUat (.s p) (.θ a)]
          rw [classicalHess_eq_modelOrthHess β hUat hy (.θ a) (.s p)]
          unfold modelOrthHess D2Op.eval
          have h := D2Op.apply_θs (β := β) a p (fun c => U c.toModel) (c := polarOf y)
            (polarOf_r_pos hy a).ne'
          rw [h]
          have hb : (β a).beta ≠ 0 := (β a).pos.ne'
          field_simp [hb]
  | r a =>
      cases j with
      | r b =>
          have hab : a ≠ b := by
            intro h; subst h
            exact hnot ⟨a, Or.inl rfl, Or.inl rfl⟩
          refine ⟨D2Op.rr a b hab, 1, zero_le_one, hK1, ?_⟩
          intro U y hy hUat
          rw [classicalHess_eq_modelOrthHess β hUat hy (.r a) (.r b)]
          unfold modelOrthHess D2Op.eval
          rw [D2Op.apply_rr (β := β) a b hab (fun c => U c.toModel) (polarOf y)]
          ring
      | θ b =>
          have hab : a ≠ b := by
            intro h; subst h
            exact hnot ⟨a, Or.inl rfl, Or.inr rfl⟩
          refine ⟨D2Op.rθ a b hab, ((β b).beta)⁻¹, inv_nonneg.mpr (hβpos b).le,
            inv_le_Kbeta β hβpos b, ?_⟩
          intro U y hy hUat
          rw [classicalHess_eq_modelOrthHess β hUat hy (.r a) (.θ b)]
          unfold modelOrthHess D2Op.eval
          have h := D2Op.apply_rθ (β := β) a b hab (fun c => U c.toModel) (c := polarOf y)
            (polarOf_r_pos hy b).ne'
          rw [h]
          have hb : (β b).beta ≠ 0 := (β b).pos.ne'
          field_simp [hb]
      | s q =>
          refine ⟨D2Op.rs a q, 1, zero_le_one, hK1, ?_⟩
          intro U y hy hUat
          rw [classicalHess_eq_modelOrthHess β hUat hy (.r a) (.s q)]
          unfold modelOrthHess D2Op.eval
          rw [D2Op.apply_rs (β := β) a q (fun c => U c.toModel) (polarOf y)]
          ring
  | θ a =>
      cases j with
      | r b =>
          have hab : a ≠ b := by
            intro h; subst h
            exact hnot ⟨a, Or.inr rfl, Or.inl rfl⟩
          refine ⟨D2Op.rθ b a hab.symm, ((β a).beta)⁻¹,
            inv_nonneg.mpr (hβpos a).le, inv_le_Kbeta β hβpos a, ?_⟩
          intro U y hy hUat
          rw [classicalHess_symm_local β hy hUat (.θ a) (.r b)]
          rw [classicalHess_eq_modelOrthHess β hUat hy (.r b) (.θ a)]
          unfold modelOrthHess D2Op.eval
          have h := D2Op.apply_rθ (β := β) b a hab.symm (fun c => U c.toModel)
            (c := polarOf y) (polarOf_r_pos hy a).ne'
          rw [h]
          have hb : (β a).beta ≠ 0 := (β a).pos.ne'
          field_simp [hb]
      | θ b =>
          have hab : a ≠ b := by
            intro h; subst h
            exact hnot ⟨a, Or.inr rfl, Or.inr rfl⟩
          refine ⟨D2Op.θθ a b hab,
            ((β a).beta)⁻¹ * ((β b).beta)⁻¹,
            mul_nonneg (inv_nonneg.mpr (hβpos a).le) (inv_nonneg.mpr (hβpos b).le),
            inv_mul_inv_le_Kbeta β hβpos a b, ?_⟩
          intro U y hy hUat
          rw [classicalHess_eq_modelOrthHess β hUat hy (.θ a) (.θ b)]
          unfold modelOrthHess D2Op.eval
          have h := D2Op.apply_θθ (β := β) a b hab (fun c => U c.toModel) (c := polarOf y)
            (polarOf_r_pos hy a).ne' (polarOf_r_pos hy b).ne'
          rw [h]
          have hba : (β a).beta ≠ 0 := (β a).pos.ne'
          have hbb : (β b).beta ≠ 0 := (β b).pos.ne'
          field_simp [hba, hbb]
      | s q =>
          refine ⟨D2Op.θs a q, ((β a).beta)⁻¹, inv_nonneg.mpr (hβpos a).le,
            inv_le_Kbeta β hβpos a, ?_⟩
          intro U y hy hUat
          rw [classicalHess_eq_modelOrthHess β hUat hy (.θ a) (.s q)]
          unfold modelOrthHess D2Op.eval
          have h := D2Op.apply_θs (β := β) a q (fun c => U c.toModel) (c := polarOf y)
            (polarOf_r_pos hy a).ne'
          rw [h]
          have hb : (β a).beta ≠ 0 := (β a).pos.ne'
          field_simp [hb]


/-- **Per-component intrinsic Hessian `L²` bound for smooth representatives.** -/
lemma m4_smooth_pair_hessian_bound (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ c ≤ 1 / 4 ∧
      ∀ (p : RealConeModel κ ι) (R : ℝ)
        (f : RealConeModel κ ι → ℝ)
        (hfzero : ∃ ε : ℝ, 0 < ε ∧ ∀ y, (∃ a, ‖y.cone a‖ < ε) → f y = 0)
        (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
        (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) R)]
          fun x => f ((coordIso e).symm x))
        (v : L2Pair volume (ball (coordIso e p) R))
        (hv : (coneCoeff β e).IsWeakSolution F v)
        (U : RealConeModel κ ι → ℝ) (hU : IsRep e v U)
        (hUinf : ContDiffOn ℝ ∞ U (ball p R ∩ regularModel κ ι))
        (hR : 0 < R) (i j : ConeVar κ ι),
        IntegrableOn (fun y => classicalHess β U i j y ^ 2) (ball p (c * R)) ∧
        ∫ y in ball p (c * R), classicalHess β U i j y ^ 2 ≤
          C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
  classical
  obtain ⟨CF, cF, hCF0, hcF0, hcFle, hFac⟩ := m4_factor_hessian_bound hd β hβ e
  obtain ⟨CH0, cH, hcHpos, hH⟩ := hessian_bound hd β hβ e
  let CH : ℝ := max CH0 0
  have hCH0 : 0 ≤ CH := le_max_right _ _
  have hKpos : 0 < Kbeta β := Kbeta_pos β (fun a => (β a).pos)
  let C : ℝ := max (max CF (Kbeta β ^ 2 * CH)) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hCFleC : CF ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCHleC : Kbeta β ^ 2 * CH ≤ C :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  let c : ℝ := min cF cH
  have hc0 : 0 < c := lt_min hcF0 hcHpos
  have hcle : c ≤ 1 / 4 := le_trans (min_le_left _ _) hcFle
  refine ⟨C, c, hC0, hc0, hcle, ?_⟩
  intro p R f hfzero F hF v hv U hU hUinf hR i j
  let Base : ℝ := ‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2
  have hBase0 : 0 ≤ Base := by dsimp [Base]; positivity
  have hcRleR : c * R ≤ R := by
    have hc1 : c ≤ 1 := by linarith [hcle]
    nlinarith [hR]
  have hsubF : ball p (c * R) ⊆ ball p (cF * R) :=
    Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
  have hsubH : ball p (c * R) ⊆ ball p (cH * R) :=
    Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
  have hD_bound : ∀ D : D2Op β ι,
      IntegrableOn (fun y => (D.eval U y) ^ 2) (ball p (c * R)) volume ∧
      (∫ y in ball p (c * R), (D.eval U y) ^ 2) ≤ CH * Base := by
    intro D
    have hpair := hH p R F v U hR hv hU D
    have hInt := hpair.1.mono_set hsubH
    refine ⟨hInt, ?_⟩
    have hmono := setIntegral_mono_set hpair.1 (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hsubH)
    have hCHle : CH0 ≤ CH := le_max_left _ _
    have hb : (∫ y in ball p (cH * R), (D.eval U y) ^ 2) ≤ CH * Base := by
      have hle := mul_le_mul_of_nonneg_right hCHle hBase0
      dsimp [Base] at hle ⊢
      exact hpair.2.trans hle
    exact hmono.trans hb
  -- smooth extension `V` of `U` used only for measurability on the target ball
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1, hψone, hψzero, hψsupp⟩ := m4_exists_psi
  let V : RealConeModel κ ι → ℝ := fun y => m4Cutoff ψ p R y * U y
  have hρsupp : tsupport (m4Cutoff ψ p R) ⊆ closedBall p (R / 2) := by
    have hsub : Function.support (m4Cutoff ψ p R) ⊆ closedBall p (R / 2) :=
      m4Cutoff_support_subset_closedBall hψzero hR
    exact closure_minimal hsub isClosed_closedBall
  have hVcd : ContDiffOn ℝ ∞ V (regularModel κ ι) :=
    contDiffOn_infty_mul_of_tsupport_subset_ball (m4Cutoff ψ p R) U
      (m4Cutoff_contDiff hψ p R) hρsupp (by linarith) hUinf
  have hV3 : ContDiffOn ℝ 3 V (regularModel κ ι) := hVcd.of_le (by simp)
  have hVat : ∀ y ∈ regularModel κ ι, ContDiffAt ℝ 2 V y := fun y hy =>
    (hV3.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
  have hVU_ev : ∀ y ∈ ball p (R / 4), V =ᶠ[𝓝 y] U := by
    intro y hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    simp [V, m4Cutoff_eq_one hψone hR hz]
  have hVrr_cont : ∀ a : κ,
      ContinuousOn (fun y => classicalHess β V (.r a) (.r a) y) (regularModel κ ι) := by
    intro a
    refine (contDiffOn_factorA β a hV3).continuousOn.congr ?_
    intro y hy
    exact classicalHess_rr_factor β hy (hVat y hy) a
  have hVrθ_cont : ∀ a : κ,
      ContinuousOn (fun y => classicalHess β V (.r a) (.θ a) y) (regularModel κ ι) := by
    intro a
    refine (contDiffOn_factorB β a hV3).continuousOn.congr ?_
    intro y hy
    exact classicalHess_rθ_factor β hy (hVat y hy) a
  have hVθθ_cont : ∀ a : κ,
      ContinuousOn (fun y => classicalHess β V (.θ a) (.θ a) y) (regularModel κ ι) := by
    intro a
    refine (contDiffOn_factorC β a hV3).continuousOn.congr ?_
    intro y hy
    exact classicalHess_θθ_factor β hy (hVat y hy) a
  have htarget_in_R4 : ball p (c * R) ⊆ ball p (R / 4) := by
    apply Metric.ball_subset_ball
    nlinarith [hR, hcle]
  have hUat_at : ∀ y ∈ regularModel κ ι, y ∈ ball p (R / 4) → ContDiffAt ℝ 2 U y := by
    intro y hyreg hy4
    have hyR : y ∈ ball p R := Metric.ball_subset_ball (by linarith [hR]) hy4
    exact (hUinf.contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds
      ⟨hyR, hyreg⟩)).of_le (by simp)
  have same_component_bound : ∀ (a : κ) (i j : ConeVar κ ι) (g : RealConeModel κ ι → ℝ),
      ContinuousOn (fun y => classicalHess β V i j y) (regularModel κ ι) →
      (∀ y ∈ regularModel κ ι, y ∈ ball p (R / 4) → classicalHess β U i j y = g y) →
      (∀ y ∈ regularModel κ ι, y ∈ ball p (R / 4) → classicalHess β V i j y = g y) →
      (∀ y ∈ regularModel κ ι, y ∈ ball p (R / 4) → g y ^ 2 ≤ factorHessNormSq β a U y) →
      IntegrableOn (fun y => classicalHess β U i j y ^ 2) (ball p (c * R)) volume ∧
      (∫ y in ball p (c * R), classicalHess β U i j y ^ 2) ≤ CF * Base := by
    intro a i j g hContV hEqU hEqV hLe
    have hFacPP := hFac p R f hfzero F hF v hv U hU hUinf hR a
    have hFacInt := hFacPP.1
    have hFacBd := hFacPP.2
    have hFacIntT : IntegrableOn (fun y => factorHessNormSq β a U y) (ball p (c * R)) volume :=
      hFacInt.mono_set hsubF
    have hmeas : AEStronglyMeasurable (fun y => classicalHess β U i j y ^ 2)
        (volume.restrict (ball p (c * R))) := by
      have hcontV : ContinuousOn (fun y => classicalHess β V i j y ^ 2)
          (regularModel κ ι) := hContV.pow 2
      have hmeasV : AEStronglyMeasurable (fun y => classicalHess β V i j y ^ 2) volume :=
        SwarmM6.aestronglyMeasurable_of_continuousOn_regular hcontV
      refine (hmeasV.mono_measure Measure.restrict_le_self).congr ?_
      filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι)),
        ae_restrict_mem measurableSet_ball] with y hyreg hyball
      have hy4 : y ∈ ball p (R / 4) := htarget_in_R4 hyball
      rw [hEqV y hyreg hy4, hEqU y hyreg hy4]
    have hcomp_le : ∀ᵐ y ∂volume.restrict (ball p (c * R)),
        classicalHess β U i j y ^ 2 ≤ factorHessNormSq β a U y := by
      filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι)),
        ae_restrict_mem measurableSet_ball] with y hyreg hyball
      have hy4 : y ∈ ball p (R / 4) := htarget_in_R4 hyball
      rw [hEqU y hyreg hy4]
      exact hLe y hyreg hy4
    have hint : IntegrableOn (fun y => classicalHess β U i j y ^ 2)
        (ball p (c * R)) volume := by
      refine hFacIntT.mono' hmeas ?_
      filter_upwards [hcomp_le] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hy
    refine ⟨hint, ?_⟩
    have hmono : (∫ y in ball p (c * R), classicalHess β U i j y ^ 2) ≤
        ∫ y in ball p (c * R), factorHessNormSq β a U y :=
      integral_mono_ae hint hFacIntT hcomp_le
    have hfac_le : (∫ y in ball p (c * R), factorHessNormSq β a U y) ≤ CF * Base := by
      have h1 := setIntegral_mono_set hFacInt (Eventually.of_forall fun y =>
        factorHessNormSq_nonneg β a U y) (Eventually.of_forall hsubF)
      have h2 : (∫ y in ball p (cF * R), factorHessNormSq β a U y) ≤ CF * Base := by
        simpa [Base] using hFacBd
      exact h1.trans h2
    exact hmono.trans hfac_le
  -- four same-factor components
  have hSameRR : ∀ a : κ,
      IntegrableOn (fun y => classicalHess β U (.r a) (.r a) y ^ 2) (ball p (c * R)) volume ∧
      (∫ y in ball p (c * R), classicalHess β U (.r a) (.r a) y ^ 2) ≤ CF * Base := by
    intro a
    refine same_component_bound a (.r a) (.r a) (factorA β a U) (hVrr_cont a) ?_ ?_ ?_
    · intro y hyreg hy4
      exact classicalHess_rr_factor β hyreg (hUat_at y hyreg hy4) a
    · intro y hyreg hy4
      have hVU : V =ᶠ[𝓝 y] U := hVU_ev y hy4
      have hfv : factorA β a V y = factorA β a U y :=
        (factor_data_congr_of_eventuallyEq β a hVU).2.2.1
      rw [classicalHess_rr_factor β hyreg (hVat y hyreg) a]
      exact hfv
    · intro y hyreg hy4
      unfold factorHessNormSq
      nlinarith [sq_nonneg (factorB β a U y), sq_nonneg (factorC β a U y)]
  have hSameRθ : ∀ a : κ,
      IntegrableOn (fun y => classicalHess β U (.r a) (.θ a) y ^ 2) (ball p (c * R)) volume ∧
      (∫ y in ball p (c * R), classicalHess β U (.r a) (.θ a) y ^ 2) ≤ CF * Base := by
    intro a
    refine same_component_bound a (.r a) (.θ a) (factorB β a U) (hVrθ_cont a) ?_ ?_ ?_
    · intro y hyreg hy4
      exact classicalHess_rθ_factor β hyreg (hUat_at y hyreg hy4) a
    · intro y hyreg hy4
      have hVU : V =ᶠ[𝓝 y] U := hVU_ev y hy4
      have hfv : factorB β a V y = factorB β a U y :=
        (factor_data_congr_of_eventuallyEq β a hVU).2.2.2.1
      rw [classicalHess_rθ_factor β hyreg (hVat y hyreg) a]
      exact hfv
    · intro y hyreg hy4
      unfold factorHessNormSq
      nlinarith [sq_nonneg (factorA β a U y), sq_nonneg (factorC β a U y)]
  have hSameθR : ∀ a : κ,
      IntegrableOn (fun y => classicalHess β U (.θ a) (.r a) y ^ 2) (ball p (c * R)) volume ∧
      (∫ y in ball p (c * R), classicalHess β U (.θ a) (.r a) y ^ 2) ≤ CF * Base := by
    intro a
    have hcont := (hVrθ_cont a).congr (fun y hy =>
      classicalHess_symm_local β hy (hVat y hy) (.θ a) (.r a))
    refine same_component_bound a (.θ a) (.r a) (factorB β a U) hcont ?_ ?_ ?_
    · intro y hyreg hy4
      rw [classicalHess_symm_local β hyreg (hUat_at y hyreg hy4) (.θ a) (.r a)]
      exact classicalHess_rθ_factor β hyreg (hUat_at y hyreg hy4) a
    · intro y hyreg hy4
      have hVU : V =ᶠ[𝓝 y] U := hVU_ev y hy4
      have hfv : factorB β a V y = factorB β a U y :=
        (factor_data_congr_of_eventuallyEq β a hVU).2.2.2.1
      rw [classicalHess_symm_local β hyreg (hVat y hyreg) (.θ a) (.r a)]
      rw [classicalHess_rθ_factor β hyreg (hVat y hyreg) a]
      exact hfv
    · intro y hyreg hy4
      unfold factorHessNormSq
      nlinarith [sq_nonneg (factorA β a U y), sq_nonneg (factorC β a U y)]
  have hSameθθ : ∀ a : κ,
      IntegrableOn (fun y => classicalHess β U (.θ a) (.θ a) y ^ 2) (ball p (c * R)) volume ∧
      (∫ y in ball p (c * R), classicalHess β U (.θ a) (.θ a) y ^ 2) ≤ CF * Base := by
    intro a
    refine same_component_bound a (.θ a) (.θ a) (factorC β a U) (hVθθ_cont a) ?_ ?_ ?_
    · intro y hyreg hy4
      exact classicalHess_θθ_factor β hyreg (hUat_at y hyreg hy4) a
    · intro y hyreg hy4
      have hVU : V =ᶠ[𝓝 y] U := hVU_ev y hy4
      have hfv : factorC β a V y = factorC β a U y :=
        (factor_data_congr_of_eventuallyEq β a hVU).2.2.2.2.1
      rw [classicalHess_θθ_factor β hyreg (hVat y hyreg) a]
      exact hfv
    · intro y hyreg hy4
      unfold factorHessNormSq
      nlinarith [sq_nonneg (factorA β a U y), sq_nonneg (factorB β a U y)]
  -- off-block components
  have off_component_bound : ∀ (i j : ConeVar κ ι),
      (¬ ∃ a : κ, (i = .r a ∨ i = .θ a) ∧ (j = .r a ∨ j = .θ a)) →
      IntegrableOn (fun y => classicalHess β U i j y ^ 2) (ball p (c * R)) volume ∧
      (∫ y in ball p (c * R), classicalHess β U i j y ^ 2) ≤ C * Base := by
    intro i j hnot
    obtain ⟨D, coeff, hcoeff0, hcoeffle, hrepr⟩ :=
      classicalHess_offblock_repr β (fun a => (β a).pos) i j hnot
    have hD := hD_bound D
    have hEq_fun : (fun y => classicalHess β U i j y ^ 2) =ᵐ[volume.restrict (ball p (c * R))]
        fun y => coeff ^ 2 * (D.eval U y) ^ 2 := by
      filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι)),
        ae_restrict_mem measurableSet_ball] with y hyreg hyball
      have hyR : y ∈ ball p R := Metric.ball_subset_ball hcRleR hyball
      have hUat : ContDiffAt ℝ 2 U y :=
        (hUinf.contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds
          ⟨hyR, hyreg⟩)).of_le (by simp)
      rw [hrepr hyreg hUat]
      ring
    have hint : IntegrableOn (fun y => classicalHess β U i j y ^ 2) (ball p (c * R)) volume :=
      (hD.1.const_mul (coeff ^ 2)).congr hEq_fun.symm
    refine ⟨hint, ?_⟩
    calc ∫ y in ball p (c * R), classicalHess β U i j y ^ 2
        = ∫ y in ball p (c * R), coeff ^ 2 * (D.eval U y) ^ 2 :=
          integral_congr_ae hEq_fun
      _ = coeff ^ 2 * ∫ y in ball p (c * R), (D.eval U y) ^ 2 := by
          rw [integral_const_mul]
      _ ≤ Kbeta β ^ 2 * (CH * Base) := by
          have hcoeff2 : coeff ^ 2 ≤ Kbeta β ^ 2 :=
            pow_le_pow_left₀ hcoeff0 hcoeffle 2
          have hDint_nonneg : 0 ≤ ∫ y in ball p (c * R), (D.eval U y) ^ 2 :=
            integral_nonneg fun y => sq_nonneg _
          gcongr
          exact hD.2
      _ = (Kbeta β ^ 2 * CH) * Base := by ring
      _ ≤ C * Base := by
          exact mul_le_mul_of_nonneg_right hCHleC hBase0
  -- final case split
  by_cases hsame : ∃ a : κ, (i = .r a ∨ i = .θ a) ∧ (j = .r a ∨ j = .θ a)
  · rcases hsame with ⟨a, hi, hj⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · refine ⟨(hSameRR a).1, ?_⟩
      calc ∫ y in ball p (c * R), classicalHess β U (.r a) (.r a) y ^ 2
          ≤ CF * Base := (hSameRR a).2
        _ ≤ C * Base := mul_le_mul_of_nonneg_right hCFleC hBase0
    · refine ⟨(hSameRθ a).1, ?_⟩
      calc ∫ y in ball p (c * R), classicalHess β U (.r a) (.θ a) y ^ 2
          ≤ CF * Base := (hSameRθ a).2
        _ ≤ C * Base := mul_le_mul_of_nonneg_right hCFleC hBase0
    · refine ⟨(hSameθR a).1, ?_⟩
      calc ∫ y in ball p (c * R), classicalHess β U (.θ a) (.r a) y ^ 2
          ≤ CF * Base := (hSameθR a).2
        _ ≤ C * Base := mul_le_mul_of_nonneg_right hCFleC hBase0
    · refine ⟨(hSameθθ a).1, ?_⟩
      calc ∫ y in ball p (c * R), classicalHess β U (.θ a) (.θ a) y ^ 2
          ≤ CF * Base := (hSameθθ a).2
        _ ≤ C * Base := mul_le_mul_of_nonneg_right hCFleC hBase0
  · exact off_component_bound i j hsame

end ConicalKahler.Sobolev.Prop25


@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.Prop25

open RealConeModel ConicalKahler.Sobolev.SwarmM2 ConicalKahler.Sobolev.SwarmM6
open ConicalKahler.Sobolev.SwarmM6Factor
open ConicalKahler.Sobolev.WeakCovariant
open ConicalKahler.IntrinsicHessian ConicalKahler.IntrinsicHessianOps

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Linearity of `classicalHess` for differences at a regular point. -/
lemma classicalHess_sub_local (β : κ → ConeAngle) {U V : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hU : ContDiffAt ℝ 2 U y) (hV : ContDiffAt ℝ 2 V y)
    (i j : ConeVar κ ι) :
    classicalHess β (fun z => U z - V z) i j y =
      classicalHess β U i j y - classicalHess β V i j y := by
  have hU1 : DifferentiableAt ℝ U y := hU.differentiableAt (by norm_num)
  have hV1 : DifferentiableAt ℝ V y := hV.differentiableAt (by norm_num)
  have hW : ContDiffAt ℝ 2 (fun z => U z - V z) y := hU.sub hV
  have hfield_diff : ∀ k : ConeVar κ ι,
      DifferentiableAt ℝ (frameField_m5 β k) y := by
    intro k
    cases k with
    | r a => exact differentiableAt_vfX a hy
    | θ a => exact differentiableAt_vfY β a hy
    | s i => exact differentiableAt_const _
  -- inner frame derivatives are differentiable at `y`
  have hdirW : DifferentiableAt ℝ
      (fun z => dir (frameField_m5 β j) (fun w => U w - V w) z) y :=
    differentiableAt_dir β hW (hfield_diff j)
  have hdirU : DifferentiableAt ℝ
      (fun z => dir (frameField_m5 β j) U z) y :=
    differentiableAt_dir β hU (hfield_diff j)
  have hdirV : DifferentiableAt ℝ
      (fun z => dir (frameField_m5 β j) V z) y :=
    differentiableAt_dir β hV (hfield_diff j)
  -- eventual equality `dir_j (U - V) = dir_j U - dir_j V`
  have hev_inner :
      (fun z => dir (frameField_m5 β j) (fun w => U w - V w) z) =ᶠ[𝓝 y]
        fun z => dir (frameField_m5 β j) U z - dir (frameField_m5 β j) V z := by
    filter_upwards [isOpen_regularModel.mem_nhds hy, hU.eventually (by norm_num),
      hV.eventually (by norm_num)] with z hz hUz hVz
    exact dir_sub (hUz.differentiableAt (by norm_num)) (hVz.differentiableAt (by norm_num))
  -- eventual equality of `frameD` and `dir` for each of the three functions
  have hframeD_ev : ∀ (g : RealConeModel κ ι → ℝ), ContDiffAt ℝ 2 g y →
      (fun z => frameD β j g z) =ᶠ[𝓝 y] fun z => dir (frameField_m5 β j) g z := by
    intro g hg
    filter_upwards [M7VertexLocal.m7v_frameD_eventuallyEq_dir β j hg hy] with z hz
    simpa [frameDirFun_eq_dir_m5] using hz
  have hWU_dir : frameD β i (fun z => frameD β j (fun w => U w - V w) z) y =
      dir (frameField_m5 β i)
        (fun z => dir (frameField_m5 β j) (fun w => U w - V w) z) y := by
    rw [frameD_eq_dirField_m5 β i hy
      (M7VertexLocal.m7v_differentiableAt_frameD β j hW hy)]
    exact dir_congr_eventually (hframeD_ev _ hW)
  have hUU_dir : frameD β i (fun z => frameD β j U z) y =
      dir (frameField_m5 β i) (fun z => dir (frameField_m5 β j) U z) y := by
    rw [frameD_eq_dirField_m5 β i hy
      (M7VertexLocal.m7v_differentiableAt_frameD β j hU hy)]
    exact dir_congr_eventually (hframeD_ev _ hU)
  have hVU_dir : frameD β i (fun z => frameD β j V z) y =
      dir (frameField_m5 β i) (fun z => dir (frameField_m5 β j) V z) y := by
    rw [frameD_eq_dirField_m5 β i hy
      (M7VertexLocal.m7v_differentiableAt_frameD β j hV hy)]
    exact dir_congr_eventually (hframeD_ev _ hV)
  have houter : frameD β i (fun z => frameD β j (fun w => U w - V w) z) y =
      frameD β i (fun z => frameD β j U z) y -
        frameD β i (fun z => frameD β j V z) y := by
    calc frameD β i (fun z => frameD β j (fun w => U w - V w) z) y
        = dir (frameField_m5 β i)
            (fun z => dir (frameField_m5 β j) (fun w => U w - V w) z) y := hWU_dir
      _ = dir (frameField_m5 β i)
            (fun z => dir (frameField_m5 β j) U z - dir (frameField_m5 β j) V z) y :=
            dir_congr_eventually hev_inner
      _ = dir (frameField_m5 β i) (fun z => dir (frameField_m5 β j) U z) y -
            dir (frameField_m5 β i) (fun z => dir (frameField_m5 β j) V z) y :=
            dir_sub hdirU hdirV
      _ = frameD β i (fun z => frameD β j U z) y -
            frameD β i (fun z => frameD β j V z) y := by rw [hUU_dir, hVU_dir]
  have hconn : connAction β i j (classicalGrad β (fun z => U z - V z)) y =
      connAction β i j (classicalGrad β U) y -
        connAction β i j (classicalGrad β V) y := by
    rw [connAction_eq_sum_connCoeff, connAction_eq_sum_connCoeff,
      connAction_eq_sum_connCoeff, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    have hsubm : classicalGrad β (fun z => U z - V z) m y =
        classicalGrad β U m y - classicalGrad β V m y := by
      unfold classicalGrad
      have hsubdiff : DifferentiableAt ℝ (fun z => U z - V z) y := hU1.sub hV1
      calc frameD β m (fun z => U z - V z) y
          = dir (frameField_m5 β m) (fun z => U z - V z) y :=
              frameD_eq_dirField_m5 β m hy hsubdiff
        _ = dir (frameField_m5 β m) U y - dir (frameField_m5 β m) V y :=
              dir_sub hU1 hV1
        _ = frameD β m U y - frameD β m V y := by
              rw [frameD_eq_dirField_m5 β m hy hU1,
                frameD_eq_dirField_m5 β m hy hV1]
    change connCoeff β i j m y * classicalGrad β (fun z => U z - V z) m y =
      connCoeff β i j m y * classicalGrad β U m y -
        connCoeff β i j m y * classicalGrad β V m y
    rw [hsubm]
    ring
  unfold classicalHess
  rw [houter, hconn]
  ring

/-- `IsRep` representatives are square integrable in model coordinates. -/
lemma memLp_model_of_isRep (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {p : RealConeModel κ ι} {R : ℝ}
    {v : L2Pair volume (ball (coordIso e p) R)}
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    MemLp U 2 (volume.restrict (ball p R)) := by
  have h := m9_isRep_memLp β e hU
  let L := coordIso e
  have hpre : L ⁻¹' ball (L p) R = ball p R := L.isometry.preimage_ball p R
  have hmp : MeasurePreserving L (volume.restrict (ball p R))
      (volume.restrict (ball (L p) R)) := by
    rw [← hpre]
    exact L.measurePreserving.restrict_preimage measurableSet_ball
  have hcomp := h.comp_measurePreserving hmp
  simpa [L, Function.comp_def] using hcomp

/-- Continuity of a frame derivative for a function smooth on the regular locus. -/
lemma continuousOn_frameD_of_contDiffOn (β : κ → ConeAngle)
    {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (k : ConeVar κ ι) :
    ContinuousOn (fun y => frameD β k U y) (regularModel κ ι) := by
  intro y hy
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hdiff := M7VertexLocal.m7v_differentiableAt_frameDirFun β k hUat hy
  have hev := M7VertexLocal.m7v_frameD_eventuallyEq_dir β k hUat hy
  exact (hdiff.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt

lemma continuousOn_classicalGrad_of_contDiffOn (β : κ → ConeAngle)
    {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ ∞ U (regularModel κ ι))
    (k : ConeVar κ ι) :
    ContinuousOn (fun y => classicalGrad β U k y) (regularModel κ ι) := by
  have hU2 : ContDiffOn ℝ 2 U (regularModel κ ι) := hU.of_le (by simp)
  simpa [classicalGrad] using continuousOn_frameD_of_contDiffOn β hU2 k

lemma continuousOn_classicalHess_of_contDiffOn (β : κ → ConeAngle)
    {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ ∞ U (regularModel κ ι))
    (i j : ConeVar κ ι) :
    ContinuousOn (fun y => classicalHess β U i j y) (regularModel κ ι) := by
  have hU3 : ContDiffOn ℝ 3 U (regularModel κ ι) := hU.of_le (by simp)
  have hinner2 : ContDiffOn ℝ 2 (fun y => frameD β j U y) (regularModel κ ι) := by
    have h := contDiffOn_frameD_m5 β j (n := 2) hU3
    simpa using h
  have hnested : ContinuousOn (fun y => frameD β i (fun z => frameD β j U z) y)
      (regularModel κ ι) :=
    continuousOn_frameD_of_contDiffOn β hinner2 i
  have hgrad_cont : ∀ m, ContinuousOn (classicalGrad β U m) (regularModel κ ι) :=
    fun m => continuousOn_classicalGrad_of_contDiffOn β hU m
  have hconn : ContinuousOn (connAction β i j (classicalGrad β U)) (regularModel κ ι) :=
    continuousOn_connAction β i j (classicalGrad β U) hgrad_cont
  unfold classicalHess
  exact hnested.sub hconn

/-- On a ball where a smooth cutoff is equal to one, multiplying by it does not change
the frame gradient or the covariant Hessian on the regular locus. -/
lemma classicalGrad_mul_eq_on_ball (β : κ → ConeAngle)
    {ρ U : RealConeModel κ ι → ℝ} {p : RealConeModel κ ι} {R : ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ1 : ∀ z ∈ ball p (R / 4), ρ z = 1)
    (hU : ContDiffOn ℝ ∞ U (ball p R ∩ regularModel κ ι)) (hR : 0 < R)
    {y : RealConeModel κ ι} (hyreg : y ∈ regularModel κ ι)
    (hy4 : y ∈ ball p (R / 4)) (k : ConeVar κ ι) :
    classicalGrad β (fun z => ρ z * U z) k y = classicalGrad β U k y := by
  have hyR : y ∈ ball p R := Metric.ball_subset_ball (by linarith) hy4
  have hUat_inf : ContDiffAt ℝ ∞ U y :=
    hU.contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds ⟨hyR, hyreg⟩)
  have hUat1 : ContDiffAt ℝ 1 U y := hUat_inf.of_le (by simp)
  have hUdiff : DifferentiableAt ℝ U y := hUat1.differentiableAt (by norm_num)
  have hW_at : ContDiffAt ℝ ∞ (fun z => ρ z * U z) y :=
    hρ.contDiffAt.mul hUat_inf
  have hWat1 : ContDiffAt ℝ 1 (fun z => ρ z * U z) y := hW_at.of_le (by simp)
  have hWdiff : DifferentiableAt ℝ (fun z => ρ z * U z) y :=
    hWat1.differentiableAt (by norm_num)
  have hev : (fun z => ρ z * U z) =ᶠ[𝓝 y] U := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy4] with z hz
    simp [hρ1 z hz]
  unfold classicalGrad
  rw [frameD_eq_dirField_m5 β k hyreg hWdiff, frameD_eq_dirField_m5 β k hyreg hUdiff]
  exact dir_congr_eventually hev

lemma classicalHess_mul_eq_on_ball (β : κ → ConeAngle)
    {ρ U : RealConeModel κ ι → ℝ} {p : RealConeModel κ ι} {R : ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ1 : ∀ z ∈ ball p (R / 4), ρ z = 1)
    (hU : ContDiffOn ℝ ∞ U (ball p R ∩ regularModel κ ι)) (hR : 0 < R)
    {y : RealConeModel κ ι} (hyreg : y ∈ regularModel κ ι)
    (hy4 : y ∈ ball p (R / 4)) (i j : ConeVar κ ι) :
    classicalHess β (fun z => ρ z * U z) i j y = classicalHess β U i j y := by
  have hyR : y ∈ ball p R := Metric.ball_subset_ball (by linarith) hy4
  have hUat_inf : ContDiffAt ℝ ∞ U y :=
    hU.contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds ⟨hyR, hyreg⟩)
  have hW_at : ContDiffAt ℝ ∞ (fun z => ρ z * U z) y :=
    hρ.contDiffAt.mul hUat_inf
  have hUat2 : ContDiffAt ℝ 2 U y := hUat_inf.of_le (by simp)
  have hWat2 : ContDiffAt ℝ 2 (fun z => ρ z * U z) y := hW_at.of_le (by simp)
  have hgrad_eq : ∀ m : ConeVar κ ι,
      classicalGrad β (fun z => ρ z * U z) m y = classicalGrad β U m y :=
    fun m => classicalGrad_mul_eq_on_ball β hρ hρ1 hU hR hyreg hy4 m
  have hWU : (fun z => frameD β j (fun w => ρ w * U w) z) =ᶠ[𝓝 y]
      fun z => frameD β j U z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy4,
      isOpen_regularModel.mem_nhds hyreg] with z hz4 hzreg
    have hzR : z ∈ ball p R := Metric.ball_subset_ball (by linarith) hz4
    have hUz_inf : ContDiffAt ℝ ∞ U z :=
      hU.contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds ⟨hzR, hzreg⟩)
    have hUz2 : ContDiffAt ℝ 2 U z := hUz_inf.of_le (by simp)
    have hWz2 : ContDiffAt ℝ 2 (fun w => ρ w * U w) z :=
      (hρ.contDiffAt.mul hUz_inf).of_le (by simp)
    have hevz : (fun w => ρ w * U w) =ᶠ[𝓝 z] U := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz4] with w hw
      simp [hρ1 w hw]
    rw [frameD_eq_dirField_m5 β j hzreg (hWz2.differentiableAt (by norm_num)),
      frameD_eq_dirField_m5 β j hzreg (hUz2.differentiableAt (by norm_num))]
    exact dir_congr_eventually hevz
  have houter : frameD β i (fun z => frameD β j (fun w => ρ w * U w) z) y =
      frameD β i (fun z => frameD β j U z) y := by
    rw [frameD_eq_dirField_m5 β i hyreg
        (M7VertexLocal.m7v_differentiableAt_frameD β j hWat2 hyreg),
      frameD_eq_dirField_m5 β i hyreg
        (M7VertexLocal.m7v_differentiableAt_frameD β j hUat2 hyreg)]
    exact dir_congr_eventually hWU
  have hconn_eq : connAction β i j
        (classicalGrad β (fun z => ρ z * U z)) y =
      connAction β i j (classicalGrad β U) y := by
    rw [connAction_eq_sum_connCoeff, connAction_eq_sum_connCoeff]
    exact Finset.sum_congr rfl (fun m _ => by rw [hgrad_eq m])
  unfold classicalHess
  rw [houter, hconn_eq]


lemma continuousOn_frameD_of_contDiffOn_ball (β : κ → ConeAngle)
    {U : RealConeModel κ ι → ℝ} {p : RealConeModel κ ι} {R : ℝ}
    (hU : ContDiffOn ℝ 2 U (ball p R ∩ regularModel κ ι))
    (k : ConeVar κ ι) :
    ContinuousOn (fun y => frameD β k U y) (ball p R ∩ regularModel κ ι) := by
  intro y hy
  have hUat : ContDiffAt ℝ 2 U y :=
    hU.contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds hy)
  have hdiff := M7VertexLocal.m7v_differentiableAt_frameDirFun β k hUat hy.2
  have hev := M7VertexLocal.m7v_frameD_eventuallyEq_dir β k hUat hy.2
  exact (hdiff.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt

/-- The classical frame gradient of an `IsRep` weak solution is `L²` on any ball
contained in half the original ball. -/
lemma memLp_classicalGrad_of_isRep (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)}
    (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U)
    {B : Set (RealConeModel κ ι)} (hB : B ⊆ ball p (R / 2)) (hBmeas : MeasurableSet B)
    (k : ConeVar κ ι) :
    MemLp (classicalGrad β U k) 2 (volume.restrict B) := by
  have hFDint : IntegrableOn (fun y => ‖fderiv ℝ U y‖ ^ 2) B volume :=
    (m4_fderiv_sq_integrable_ball β e hR hv hU).mono_set hB
  have hU2 : ContDiffOn ℝ 2 U (ball p R ∩ regularModel κ ι) := by
    have hpre : (coordIso e) ⁻¹' ball ((coordIso e) p) R = ball p R :=
      (coordIso e).isometry.preimage_ball p R
    simpa [hpre] using hU.contDiffOn
  have hU1 : ContDiffOn ℝ 1 U (ball p R ∩ regularModel κ ι) := hU2.of_le (by norm_num)
  have hdu : ContinuousOn (fderiv ℝ U) (ball p R ∩ regularModel κ ι) :=
    hU1.continuousOn_fderiv_of_isOpen (Metric.isOpen_ball.inter isOpen_regularModel) le_rfl
  have hnorm_cont : ContinuousOn (fun y => ‖fderiv ℝ U y‖)
      (ball p R ∩ regularModel κ ι) := hdu.norm
  have hcontNormB : ContinuousOn (fun y => ‖fderiv ℝ U y‖)
      (B ∩ regularModel κ ι) := by
    refine hnorm_cont.mono ?_
    intro y hy
    exact ⟨Metric.ball_subset_ball (by linarith) (hB hy.1), hy.2⟩
  have hmeasNorm : AEStronglyMeasurable (fun y => ‖fderiv ℝ U y‖)
      (volume.restrict B) :=
    M2VertexLimit.m2_aestronglyMeasurable_of_continuousOn_inter_reg hBmeas hcontNormB
  have hMemNorm : MemLp (fun y => ‖fderiv ℝ U y‖) 2 (volume.restrict B) :=
    (memLp_two_iff_integrable_sq hmeasNorm).mpr hFDint
  have hcontGradB : ContinuousOn (fun y => classicalGrad β U k y)
      (B ∩ regularModel κ ι) := by
    have hsub : B ∩ regularModel κ ι ⊆ ball p R ∩ regularModel κ ι := by
      intro y hy
      exact ⟨Metric.ball_subset_ball (by linarith) (hB hy.1), hy.2⟩
    have h := (continuousOn_frameD_of_contDiffOn_ball β hU2 k).mono hsub
    simpa [classicalGrad] using h
  have hmeasG : AEStronglyMeasurable (fun y => classicalGrad β U k y)
      (volume.restrict B) :=
    M2VertexLimit.m2_aestronglyMeasurable_of_continuousOn_inter_reg hBmeas hcontGradB
  have hKpos : 0 < m4Kβ β := m4Kβ_pos β
  have hle : ∀ᵐ y ∂volume.restrict B,
      ‖classicalGrad β U k y‖ ≤ ‖m4Kβ β * ‖fderiv ℝ U y‖‖ := by
    filter_upwards [ae_restrict_mem hBmeas,
      ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hyB hyreg
    have hyR2 : y ∈ ball p (R / 2) := hB hyB
    have hyR : y ∈ ball p R := Metric.ball_subset_ball (by linarith) hyR2
    have hUdiff : DifferentiableAt ℝ U y :=
      (hU2.contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds
        ⟨hyR, hyreg⟩)).differentiableAt (by norm_num)
    have hG_eq : classicalGrad β U k y =
        ⟪gradient U y, frameField_m5 β k y⟫_ℝ := by
      unfold classicalGrad
      rw [frameD_eq_dirField_m5 β k hyreg hUdiff]
      unfold dir
      rw [inner_gradient]
    rw [hG_eq]
    have hinner : |⟪gradient U y, frameField_m5 β k y⟫_ℝ| ≤
        ‖fderiv ℝ U y‖ * m4Kβ β := by
      have h1 : |⟪gradient U y, frameField_m5 β k y⟫_ℝ| ≤
          ‖gradient U y‖ * ‖frameField_m5 β k y‖ :=
        abs_real_inner_le_norm _ _
      have h2 : ‖gradient U y‖ = ‖fderiv ℝ U y‖ :=
        M7VertexBochner.norm_gradient_model U y
      have h3 : ‖frameField_m5 β k y‖ ≤ m4Kβ β := m4_norm_frameField_le β k hyreg
      nlinarith [norm_nonneg (fderiv ℝ U y), norm_nonneg (frameField_m5 β k y)]
    have hnorm_inner : ‖⟪gradient U y, frameField_m5 β k y⟫_ℝ‖ =
        |⟪gradient U y, frameField_m5 β k y⟫_ℝ| := Real.norm_eq_abs _
    rw [hnorm_inner]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hKpos, abs_of_nonneg (norm_nonneg _)]
    nlinarith
  exact MemLp.of_le (hMemNorm.const_mul (m4Kβ β)) hmeasG hle

end ConicalKahler.Sobolev.Prop25


@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.Prop25

open RealConeModel ConicalKahler.Sobolev.SwarmM2 ConicalKahler.Sobolev.SwarmM6
open ConicalKahler.Sobolev.M4Approx
open ConicalKahler.Sobolev.SwarmM6Factor
open ConicalKahler.Sobolev.WeakCovariant
open ConicalKahler.IntrinsicHessian ConicalKahler.IntrinsicHessianOps

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- **Weak covariant Hessian limit via approximation.** For a weak solution
`-Δ_g v = F` on a cone ball, the intrinsic covariant Hessian exists in `L²` on a smaller
ball: it is the `L²` limit of `classicalHess β (U_j) i j` for the smooth approximation
`U_j` of `v`, satisfies the uniform `L²` bound, and obeys the distributional adjoint
identity with `adjHess`. -/
theorem m4_exists_weak_covariant_hessian [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ c ≤ 1 / 4 ∧
      ∀ (p : RealConeModel κ ι) (R : ℝ)
        (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
        (v : L2Pair volume (ball (coordIso e p) R)),
        0 < R → (coneCoeff β e).IsWeakSolution F v →
        ∃ H : ConeVar κ ι → ConeVar κ ι → Lp ℝ 2 (volume.restrict (ball p (c * R))),
          (∀ i j, (∫ y in ball p (c * R),
              ((H i j : RealConeModel κ ι → ℝ) y) ^ 2) ≤
            C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)) ∧
          (∀ i j (φ : RealConeModel κ ι → ℝ), RegularTest (ball p (c * R)) φ →
            (∫ y in ball p (c * R),
                ((H i j : RealConeModel κ ι → ℝ) y) * φ y) =
              ∫ y in ball p (c * R),
                v.fst (coordIso e y) * adjHess β i j φ y) := by
  classical
  obtain ⟨C, c, hC0, hc0, hcle, hH⟩ := m4_smooth_pair_hessian_bound hd β hβ e
  refine ⟨C, c, hC0, hc0, hcle, ?_⟩
  intro p R F v hR hv
  let Ω : Set 𝔼 := ball (coordIso e p) R
  let B : Set (RealConeModel κ ι) := ball p (c * R)
  have hc_le_one : c ≤ 1 := by linarith
  have hcR_le_R : c * R ≤ R := by nlinarith [hR]
  have hB_R : B ⊆ ball p R := Metric.ball_subset_ball hcR_le_R
  have hB_R2 : B ⊆ ball p (R / 2) := by
    apply Metric.ball_subset_ball
    nlinarith [hR, hcle]
  have hB_R4 : B ⊆ ball p (R / 4) := by
    apply Metric.ball_subset_ball
    nlinarith [hR, hcle]
  have hBmeas : MeasurableSet B := measurableSet_ball
  haveI hBfin : IsFiniteMeasure (volume.restrict B) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  obtain ⟨fseq, Fseq, vj, Uj, hfsm, hfzero, hFae, hFtend, hvjeq, hvsol, hRep,
    hvj_tend, hUjInf⟩ := m4_exists_approx_data hd β hβ e hR hv
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1, hψone, hψzero, hψsupp⟩ := m4_exists_psi
  let ρ : RealConeModel κ ι → ℝ := m4Cutoff ψ p R
  have hρcont : ContDiff ℝ ∞ ρ := m4Cutoff_contDiff hψ p R
  have hρsupp : tsupport ρ ⊆ closedBall p (R / 2) := by
    have hsub : Function.support ρ ⊆ closedBall p (R / 2) :=
      m4Cutoff_support_subset_closedBall hψzero hR
    exact closure_minimal hsub isClosed_closedBall
  have hρ1 : ∀ z ∈ ball p (R / 4), ρ z = 1 := fun z hz =>
    m4Cutoff_eq_one hψone hR hz
  let Uext : ℕ → RealConeModel κ ι → ℝ := fun j y => ρ y * Uj j y
  have hUextInf : ∀ j, ContDiffOn ℝ ∞ (Uext j) (regularModel κ ι) := by
    intro j
    exact contDiffOn_infty_mul_of_tsupport_subset_ball ρ (Uj j) hρcont hρsupp
      (by linarith) (hUjInf j)
  have hUext_eq : ∀ j {y : RealConeModel κ ι}, y ∈ B → Uext j y = Uj j y := by
    intro j y hy
    simp [Uext, hρ1 y (hB_R4 hy)]
  have hUextGrad_eq : ∀ j (k : ConeVar κ ι) {y : RealConeModel κ ι},
      y ∈ B → y ∈ regularModel κ ι →
      classicalGrad β (Uext j) k y = classicalGrad β (Uj j) k y := by
    intro j k y hyB hyreg
    simpa [Uext] using classicalGrad_mul_eq_on_ball β hρcont hρ1 (hUjInf j) hR
      hyreg (hB_R4 hyB) k
  have hUextHess_eq : ∀ j (i l : ConeVar κ ι) {y : RealConeModel κ ι},
      y ∈ B → y ∈ regularModel κ ι →
      classicalHess β (Uext j) i l y = classicalHess β (Uj j) i l y := by
    intro j i l y hyB hyreg
    simpa [Uext] using classicalHess_mul_eq_on_ball β hρcont hρ1 (hUjInf j) hR
      hyreg (hB_R4 hyB) i l
  have hUj_mem_R : ∀ j, MemLp (Uj j) 2 (volume.restrict (ball p R)) :=
    fun j => memLp_model_of_isRep β e (hRep j)
  have hUj_mem_B : ∀ j, MemLp (Uj j) 2 (volume.restrict B) := fun j =>
    (hUj_mem_R j).mono_measure (Measure.restrict_mono hB_R le_rfl)
  have hUext_mem_B : ∀ j, MemLp (Uext j) 2 (volume.restrict B) := by
    intro j
    have heq : Uext j =ᵐ[volume.restrict B] Uj j := by
      filter_upwards [ae_restrict_mem hBmeas] with y hy
      exact hUext_eq j hy
    exact (memLp_congr_ae heq).mpr (hUj_mem_B j)
  have hGj_mem_B : ∀ j (k : ConeVar κ ι),
      MemLp (classicalGrad β (Uj j) k) 2 (volume.restrict B) :=
    fun j k => memLp_classicalGrad_of_isRep β e hR (hvsol j) (hRep j) hB_R2 hBmeas k
  have hGext_mem_B : ∀ j (k : ConeVar κ ι),
      MemLp (classicalGrad β (Uext j) k) 2 (volume.restrict B) := by
    intro j k
    have heq : (fun y => classicalGrad β (Uext j) k y) =ᵐ[volume.restrict B]
        fun y => classicalGrad β (Uj j) k y := by
      filter_upwards [ae_restrict_mem hBmeas,
        ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hyB hyreg
      exact hUextGrad_eq j k hyB hyreg
    exact (memLp_congr_ae heq).mpr (hGj_mem_B j k)
  have hHbound : ∀ j (i l : ConeVar κ ι),
      IntegrableOn (fun y => classicalHess β (Uj j) i l y ^ 2) B volume ∧
      (∫ y in B, classicalHess β (Uj j) i l y ^ 2) ≤
        C * (‖Fseq j‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j).fst‖ ^ 2) :=
    fun j i l => hH p R (fseq j) (hfzero j) (Fseq j) (hFae j) (vj j) (hvsol j)
      (Uj j) (hRep j) (hUjInf j) hR i l
  have hHj_mem_B : ∀ j (i l : ConeVar κ ι),
      MemLp (fun y => classicalHess β (Uj j) i l y) 2 (volume.restrict B) := by
    intro j i l
    have hcontExt := continuousOn_classicalHess_of_contDiffOn β (hUextInf j) i l
    have hcontB : ContinuousOn (fun y => classicalHess β (Uj j) i l y)
        (B ∩ regularModel κ ι) := by
      have hUextCont : ContinuousOn (fun y => classicalHess β (Uext j) i l y)
          (B ∩ regularModel κ ι) := hcontExt.mono inter_subset_right
      refine hUextCont.congr ?_
      intro y hy
      exact (hUextHess_eq j i l hy.1 hy.2).symm
    have hmeas : AEStronglyMeasurable (fun y => classicalHess β (Uj j) i l y)
        (volume.restrict B) :=
      M2VertexLimit.m2_aestronglyMeasurable_of_continuousOn_inter_reg hBmeas hcontB
    exact (memLp_two_iff_integrable_sq hmeas).mpr (hHbound j i l).1
  have hHext_mem_B : ∀ j (i l : ConeVar κ ι),
      MemLp (fun y => classicalHess β (Uext j) i l y) 2 (volume.restrict B) := by
    intro j i l
    have heq : (fun y => classicalHess β (Uext j) i l y) =ᵐ[volume.restrict B]
        fun y => classicalHess β (Uj j) i l y := by
      filter_upwards [ae_restrict_mem hBmeas,
        ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hyB hyreg
      exact hUextHess_eq j i l hyB hyreg
    exact (memLp_congr_ae heq).mpr (hHj_mem_B j i l)
  let Hseq : ℕ → ConeVar κ ι → ConeVar κ ι → Lp ℝ 2 (volume.restrict B) :=
    fun j i l => (hHj_mem_B j i l).toLp (fun y => classicalHess β (Uj j) i l y)
  have hHseq_coe : ∀ j i l,
      ((Hseq j i l : RealConeModel κ ι → ℝ)) =ᵐ[volume.restrict B]
        fun y => classicalHess β (Uj j) i l y :=
    fun j i l => (hHj_mem_B j i l).coeFn_toLp
  -- transport of `vj.fst` from Euclidean coordinates to the model ball
  let L : RealConeModel κ ι ≃ₗᵢ[ℝ] 𝔼 := coordIso e
  have hpre_Ω : L ⁻¹' Ω = ball p R := by
    simpa [L, Ω] using L.isometry.preimage_ball p R
  have hmp_L : MeasurePreserving L (volume.restrict (ball p R)) (volume.restrict Ω) := by
    have := L.measurePreserving.restrict_preimage (s := Ω) measurableSet_ball
    simpa [hpre_Ω] using this
  let T : Lp ℝ 2 (volume.restrict Ω) →ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (ball p R)) :=
    Lp.compMeasurePreservingₗᵢ ℝ L hmp_L
  have hT_coe : ∀ f : Lp ℝ 2 (volume.restrict Ω),
      ((T f : RealConeModel κ ι → ℝ)) =ᵐ[volume.restrict (ball p R)]
        fun y => f (L y) := by
    intro f
    simpa [T, Function.comp_def] using Lp.coeFn_compMeasurePreserving f hmp_L
  let uLp : Lp ℝ 2 (volume.restrict B) := restrictLp hB_R (T v.fst)
  let Wj : ℕ → Lp ℝ 2 (volume.restrict B) :=
    fun j => restrictLp hB_R (T ((vj j).fst))
  have hWj_coe_L : ∀ j,
      ((Wj j : RealConeModel κ ι → ℝ)) =ᵐ[volume.restrict B]
        fun y => (vj j).fst (L y) := by
    intro j
    have h1 := restrictLp_ae hB_R (T ((vj j).fst))
    have h2 := ae_restrict_of_ae_restrict_of_subset hB_R (hT_coe ((vj j).fst))
    filter_upwards [h1, h2] with y hy1 hy2
    exact hy1.trans hy2
  have hWj_coe_Uj : ∀ j,
      ((Wj j : RealConeModel κ ι → ℝ)) =ᵐ[volume.restrict B] Uj j := by
    intro j
    have hmpre : ∀ᵐ y ∂volume.restrict (ball p R),
        (vj j).fst (L y) = Uj j y := by
      filter_upwards [hmp_L.quasiMeasurePreserving.ae (hRep j).ae_eq] with y hy
      simpa [L] using hy
    have hmB := ae_restrict_of_ae_restrict_of_subset hB_R hmpre
    filter_upwards [hWj_coe_L j, hmB] with y hy1 hy2
    rw [hy1, hy2]
  have huLp_coe : ((uLp : RealConeModel κ ι → ℝ)) =ᵐ[volume.restrict B]
      fun y => v.fst (L y) := by
    have h1 := restrictLp_ae hB_R (T v.fst)
    have h2 := ae_restrict_of_ae_restrict_of_subset hB_R (hT_coe v.fst)
    filter_upwards [h1, h2] with y hy1 hy2
    exact hy1.trans hy2
  have hfst_tend : Tendsto (fun j => (vj j).fst) atTop (𝓝 v.fst) := by
    have hcont : Continuous (fun x : L2Pair volume Ω => x.fst) :=
      continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
    have h := (hcont.tendsto v).comp hvj_tend
    simpa [Function.comp_def] using h
  have hWj_tend : Tendsto Wj atTop (𝓝 uLp) := by
    have hT_tend : Tendsto (fun j => T ((vj j).fst)) atTop (𝓝 (T v.fst)) :=
      T.continuous.tendsto v.fst |>.comp hfst_tend
    exact (restrictLp hB_R).continuous.tendsto (T v.fst) |>.comp hT_tend
  -- Cauchy estimate for the Hessian components
  have hFc : CauchySeq Fseq := hFtend.cauchySeq
  have hvc : CauchySeq (fun j => (vj j).fst) := hfst_tend.cauchySeq
  have hCauchy_aux : ∀ (W : ℕ → Lp ℝ 2 (volume.restrict B)),
      (∀ j k, ‖W j - W k‖ ^ 2 ≤
        C * (‖Fseq j - Fseq k‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j - vj k).fst‖ ^ 2)) →
      CauchySeq W := by
    intro W hW
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    let δF : ℝ := ε / (2 * (C + 1))
    let δv : ℝ := ε / (2 * (C + 1) * (R⁻¹ ^ 4 + 1))
    have hδF : 0 < δF := by dsimp [δF]; positivity
    have hδv : 0 < δv := by dsimp [δv]; positivity
    obtain ⟨NF, hNF⟩ := Metric.cauchySeq_iff.mp hFc δF hδF
    obtain ⟨Nv, hNv⟩ := Metric.cauchySeq_iff.mp hvc δv hδv
    refine ⟨max NF Nv, fun j hj k hk => ?_⟩
    have hjF : NF ≤ j := le_of_max_le_left hj
    have hkF : NF ≤ k := le_of_max_le_left hk
    have hjv : Nv ≤ j := le_of_max_le_right hj
    have hkv : Nv ≤ k := le_of_max_le_right hk
    have hFdist : ‖Fseq j - Fseq k‖ < δF := by
      simpa [dist_eq_norm] using hNF j hjF k hkF
    have hvdiff : ‖(vj j - vj k).fst‖ < δv := by
      have h := hNv j hjv k hkv
      rw [dist_eq_norm] at h
      have hsub : (vj j - vj k).fst = (vj j).fst - (vj k).fst := by
        simp [WithLp.sub_fst]
      rw [hsub]
      exact h
    have hsquares : C * (‖Fseq j - Fseq k‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j - vj k).fst‖ ^ 2)
        < ε ^ 2 := by
      have h1 : ‖Fseq j - Fseq k‖ ^ 2 < δF ^ 2 := by
        nlinarith [norm_nonneg (Fseq j - Fseq k)]
      have h2 : ‖(vj j - vj k).fst‖ ^ 2 < δv ^ 2 := by
        nlinarith [norm_nonneg ((vj j - vj k).fst)]
      have hR4 : 0 ≤ R⁻¹ ^ 4 := by positivity
      have hbig : C * (δF ^ 2 + R⁻¹ ^ 4 * δv ^ 2) ≤ ε ^ 2 / 2 := by
        dsimp [δF, δv]
        have hC1 : 0 < C + 1 := by linarith
        have hR1 : 0 < R⁻¹ ^ 4 + 1 := by linarith
        have hfrac : R⁻¹ ^ 4 / (R⁻¹ ^ 4 + 1) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith [sq_nonneg (R⁻¹ ^ 4)]
        have hcalc : C * ((ε / (2 * (C + 1))) ^ 2 +
            R⁻¹ ^ 4 * (ε / (2 * (C + 1) * (R⁻¹ ^ 4 + 1))) ^ 2) =
            (C / (C + 1)) * (ε ^ 2 / 4) * (1 / (C + 1)) +
              (C / (C + 1)) * (ε ^ 2 / 4) * (R⁻¹ ^ 4 / ((R⁻¹ ^ 4 + 1) ^ 2 * (C + 1))) := by
          field_simp [hC1.ne', hR1.ne']
          ring
        have hle1 : C / (C + 1) ≤ 1 := by
          rw [div_le_one hC1]
          linarith
        have hle2 : 1 / (C + 1) ≤ 1 := by
          rw [div_le_one hC1]; linarith
        have hfrac2 : R⁻¹ ^ 4 / ((R⁻¹ ^ 4 + 1) ^ 2 * (C + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : R⁻¹ ^ 4 ≤ (R⁻¹ ^ 4 + 1) ^ 2 := by nlinarith [sq_nonneg (R⁻¹ ^ 4)]
          nlinarith [hC1]
        have hCratio0 : 0 ≤ C / (C + 1) := by positivity
        calc C * ((ε / (2 * (C + 1))) ^ 2 +
              R⁻¹ ^ 4 * (ε / (2 * (C + 1) * (R⁻¹ ^ 4 + 1))) ^ 2)
            = (C / (C + 1)) * (ε ^ 2 / 4) * (1 / (C + 1)) +
                (C / (C + 1)) * (ε ^ 2 / 4) * (R⁻¹ ^ 4 / ((R⁻¹ ^ 4 + 1) ^ 2 * (C + 1))) := hcalc
          _ ≤ ε ^ 2 / 4 + ε ^ 2 / 4 := by
              have hA : (C / (C + 1)) * (ε ^ 2 / 4) * (1 / (C + 1)) ≤ ε ^ 2 / 4 := by
                have h1 : (C / (C + 1)) * (1 / (C + 1)) ≤ 1 := by
                  have := mul_le_mul hle1 hle2 (by positivity) (by norm_num)
                  nlinarith
                nlinarith [sq_nonneg ε]
              have hB : (C / (C + 1)) * (ε ^ 2 / 4) *
                  (R⁻¹ ^ 4 / ((R⁻¹ ^ 4 + 1) ^ 2 * (C + 1))) ≤ ε ^ 2 / 4 := by
                have h1 : (C / (C + 1)) *
                    (R⁻¹ ^ 4 / ((R⁻¹ ^ 4 + 1) ^ 2 * (C + 1))) ≤ 1 := by
                  have := mul_le_mul hle1 hfrac2 (by positivity) (by norm_num)
                  nlinarith
                nlinarith [sq_nonneg ε]
              nlinarith
          _ = ε ^ 2 / 2 := by ring
      have h3 : ‖Fseq j - Fseq k‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j - vj k).fst‖ ^ 2 <
          δF ^ 2 + R⁻¹ ^ 4 * δv ^ 2 := by
        have hR4pos : 0 < R⁻¹ ^ 4 := by positivity
        have := mul_lt_mul_of_pos_left h2 hR4pos
        linarith
      calc C * (‖Fseq j - Fseq k‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j - vj k).fst‖ ^ 2)
          ≤ C * (δF ^ 2 + R⁻¹ ^ 4 * δv ^ 2) :=
            mul_le_mul_of_nonneg_left h3.le hC0
        _ ≤ ε ^ 2 / 2 := hbig
        _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
    have hsq : ‖W j - W k‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt (hW j k) hsquares
    have hnonneg : 0 ≤ ‖W j - W k‖ := norm_nonneg _
    have hlt : ‖W j - W k‖ < Real.sqrt (ε ^ 2) := by
      rw [← Real.sqrt_sq hnonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    simpa [dist_eq_norm, Real.sqrt_sq hε.le] using hlt
  have hdiff_bound : ∀ (i l : ConeVar κ ι) (j k : ℕ),
      ‖Hseq j i l - Hseq k i l‖ ^ 2 ≤
        C * (‖Fseq j - Fseq k‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j - vj k).fst‖ ^ 2) := by
    intro i l j k
    have hfzero_diff : ∃ ε : ℝ, 0 < ε ∧ ∀ y,
        (∃ a, ‖y.cone a‖ < ε) → (fseq j - fseq k) y = 0 := by
      obtain ⟨εj, hεj0, hεj⟩ := hfzero j
      obtain ⟨εk, hεk0, hεk⟩ := hfzero k
      refine ⟨min εj εk, lt_min hεj0 hεk0, ?_⟩
      intro y hy
      obtain ⟨a, ha⟩ := hy
      have h1 : fseq j y = 0 := hεj y ⟨a, lt_of_lt_of_le ha (min_le_left _ _)⟩
      have h2 : fseq k y = 0 := hεk y ⟨a, lt_of_lt_of_le ha (min_le_right _ _)⟩
      show fseq j y - fseq k y = 0
      simp [h1, h2]
    have hFdiff : (((Fseq j - Fseq k : Lp ℝ 2 (volume.restrict Ω))) : 𝔼 → ℝ)
        =ᵐ[volume.restrict Ω] fun x => (fseq j - fseq k) ((coordIso e).symm x) := by
      filter_upwards [Lp.coeFn_sub (Fseq j) (Fseq k), hFae j, hFae k] with x hx hj hk
      rw [hx, Pi.sub_apply, hj, hk]
      rfl
    have hUdiffInf : ContDiffOn ℝ ∞ (fun y => Uj j y - Uj k y)
        (ball p R ∩ regularModel κ ι) := (hUjInf j).sub (hUjInf k)
    have hRepDiff : IsRep e (vj j - vj k) (fun y => Uj j y - Uj k y) :=
      M9Assembly.m9_isRep_sub (hRep j) (hRep k)
    have hdiff := hH p R (fseq j - fseq k) hfzero_diff (Fseq j - Fseq k) hFdiff
      (vj j - vj k) ((hvsol j).sub (hvsol k)) (fun y => Uj j y - Uj k y)
      hRepDiff hUdiffInf hR i l
    have hae : (fun y => ((Hseq j i l - Hseq k i l : Lp ℝ 2 (volume.restrict B)) :
          RealConeModel κ ι → ℝ) y ^ 2)
        =ᵐ[volume.restrict B]
        fun y => classicalHess β (fun y => Uj j y - Uj k y) i l y ^ 2 := by
      filter_upwards [Lp.coeFn_sub (Hseq j i l) (Hseq k i l), hHseq_coe j i l,
        hHseq_coe k i l, ae_restrict_mem hBmeas,
        ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hySub hyj hyk hyB hyreg
      rw [hySub, Pi.sub_apply, hyj, hyk]
      have hyR : y ∈ ball p R := hB_R hyB
      have hUatj : ContDiffAt ℝ 2 (Uj j) y :=
        ((hUjInf j).contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds
          ⟨hyR, hyreg⟩)).of_le (by simp)
      have hUatk : ContDiffAt ℝ 2 (Uj k) y :=
        ((hUjInf k).contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds
          ⟨hyR, hyreg⟩)).of_le (by simp)
      rw [classicalHess_sub_local β hyreg hUatj hUatk i l]
    calc ‖Hseq j i l - Hseq k i l‖ ^ 2
        = ∫ y, ‖((Hseq j i l - Hseq k i l : Lp ℝ 2 (volume.restrict B)) :
            RealConeModel κ ι → ℝ) y‖ ^ 2 ∂volume.restrict B := by
            rw [norm_sq_eq_integral_L2]
      _ = ∫ y, (((Hseq j i l - Hseq k i l : Lp ℝ 2 (volume.restrict B)) :
            RealConeModel κ ι → ℝ) y) ^ 2 ∂volume.restrict B := by
            simp_rw [Real.norm_eq_abs, sq_abs]
      _ = ∫ y, classicalHess β (fun y => Uj j y - Uj k y) i l y ^ 2
            ∂volume.restrict B := integral_congr_ae hae
      _ ≤ C * (‖Fseq j - Fseq k‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j - vj k).fst‖ ^ 2) :=
            hdiff.2
  have hHcauchy : ∀ i l, CauchySeq (fun j => Hseq j i l) :=
    fun i l => hCauchy_aux (fun j => Hseq j i l) (hdiff_bound i l)
  have hHlim_exists : ∀ i l, ∃ H : Lp ℝ 2 (volume.restrict B),
      Tendsto (fun j => Hseq j i l) atTop (𝓝 H) :=
    fun i l => cauchySeq_tendsto_of_complete (hHcauchy i l)
  choose Hlp hHlp_tend using hHlim_exists
  have hHlp_bound : ∀ i l,
      ‖Hlp i l‖ ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
    intro i l
    have hnorm_tend : Tendsto (fun j => ‖Hseq j i l‖ ^ 2) atTop (𝓝 (‖Hlp i l‖ ^ 2)) := by
      have h := (hHlp_tend i l).norm
      have hm := h.mul h
      simpa [sq] using hm
    have hFnorm : Tendsto (fun j => ‖Fseq j‖ ^ 2) atTop (𝓝 (‖F‖ ^ 2)) := by
      have h := hFtend.norm
      have hm := h.mul h
      simpa [sq] using hm
    have hfnorm : Tendsto (fun j => ‖(vj j).fst‖ ^ 2) atTop (𝓝 (‖v.fst‖ ^ 2)) := by
      have h := hfst_tend.norm
      have hm := h.mul h
      simpa [sq] using hm
    have hg_tend : Tendsto (fun j => C * (‖Fseq j‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j).fst‖ ^ 2))
        atTop (𝓝 (C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2))) :=
      (hFnorm.add (hfnorm.const_mul (R⁻¹ ^ 4))).const_mul C
    refine le_of_tendsto_of_tendsto hnorm_tend hg_tend (Eventually.of_forall fun j => ?_)
    change ‖Hseq j i l‖ ^ 2 ≤
      C * (‖Fseq j‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j).fst‖ ^ 2)
    have hHseq_norm : ‖Hseq j i l‖ ^ 2 =
        ∫ y in B, classicalHess β (Uj j) i l y ^ 2 := by
      rw [norm_sq_eq_integral_L2]
      rw [show (∫ y, ‖(Hseq j i l : RealConeModel κ ι → ℝ) y‖ ^ 2 ∂volume.restrict B) =
          ∫ y, (classicalHess β (Uj j) i l y) ^ 2 ∂volume.restrict B from by
        refine integral_congr_ae ?_
        filter_upwards [hHseq_coe j i l] with y hy
        rw [hy, Real.norm_eq_abs, sq_abs]]
    rw [hHseq_norm]
    exact (hHbound j i l).2
  -- distributional adjoint identity for the limit
  have hHpair : ∀ (i l : ConeVar κ ι) (φ : RealConeModel κ ι → ℝ),
      RegularTest B φ →
      (∫ y in B, (Hlp i l : RealConeModel κ ι → ℝ) y * φ y) =
        ∫ y in B, v.fst (L y) * adjHess β i l φ y := by
    intro i l φ hφ
    have hpair_j : ∀ j,
        (∫ y in B, (Hseq j i l : RealConeModel κ ι → ℝ) y * φ y) =
          ∫ y in B, Uj j y * adjHess β i l φ y := by
      intro j
      have hUext2 : ContDiffOn ℝ 2 (Uext j) (regularModel κ ι) :=
        (hUextInf j).of_le (by simp)
      let Aj : WeakCovariantHessian β B (Uext j) (classicalGrad β (Uext j)) :=
        classicalWeakHessian β B (Uext j) hUext2 (hUext_mem_B j)
          (fun k => hGext_mem_B j k) (fun i' l' => hHext_mem_B j i' l')
      have hAjH : Aj.H = classicalHess β (Uext j) := rfl
      have hAdj := Aj.hess_pairing_eq_adjoint hBmeas i l φ hφ
      rw [hAjH] at hAdj
      have hφzero : ∀ y ∉ B, φ y = 0 := by
        intro y hy
        exact image_eq_zero_of_notMem_tsupport (fun hmem => hy (hφ.2.2 hmem).1)
      have hAdj_zero : ∀ y ∉ B, adjHess β i l φ y = 0 := by
        intro y hy
        have hreg := regularTest_adjHess hφ β i l
        exact image_eq_zero_of_notMem_tsupport (fun hmem => hy (hreg.2.2 hmem).1)
      have hL_whole : (∫ y, classicalHess β (Uext j) i l y * φ y) =
          ∫ y in B, (Hseq j i l : RealConeModel κ ι → ℝ) y * φ y := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := B)
          (f := fun y => classicalHess β (Uext j) i l y * φ y)
          (fun y hy => by rw [hφzero y hy, mul_zero])]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hBmeas,
          ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι)),
          hHseq_coe j i l] with y hyB hyreg hyj
        have hval : classicalHess β (Uext j) i l y =
            (Hseq j i l : RealConeModel κ ι → ℝ) y := by
          rw [hyj]
          exact hUextHess_eq j i l hyB hyreg
        rw [hval]
      have hR_whole : (∫ y, Uext j y * adjHess β i l φ y) =
          ∫ y in B, Uj j y * adjHess β i l φ y := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := B)
          (f := fun y => Uext j y * adjHess β i l φ y)
          (fun y hy => by rw [hAdj_zero y hy, mul_zero])]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hBmeas] with y hyB
        rw [hUext_eq j hyB]
      rw [← hL_whole, hAdj, hR_whole]
    have hφ_mem : MemLp φ 2 (volume.restrict B) := hφ.memLp
    have hη_mem : MemLp (adjHess β i l φ) 2 (volume.restrict B) :=
      (regularTest_adjHess hφ β i l).memLp
    have hHLim_tend : Tendsto
          (fun j => ∫ y in B, (Hseq j i l : RealConeModel κ ι → ℝ) y * φ y)
          atTop (𝓝 (∫ y in B, (Hlp i l : RealConeModel κ ι → ℝ) y * φ y)) := by
      have hconv := M2VertexLimit.m2_integral_mul_tendsto (μ := volume.restrict B)
        (hHlp_tend i l) hφ_mem
      simpa using hconv
    have hULim_tend : Tendsto
          (fun j => ∫ y in B, Uj j y * adjHess β i l φ y)
          atTop (𝓝 (∫ y in B, v.fst (L y) * adjHess β i l φ y)) := by
      have hconv := M2VertexLimit.m2_integral_mul_tendsto (μ := volume.restrict B)
        hWj_tend hη_mem
      have hfun : (fun j => ∫ y, (Wj j : RealConeModel κ ι → ℝ) y *
            adjHess β i l φ y ∂volume.restrict B) =
          fun j => ∫ y in B, Uj j y * adjHess β i l φ y := by
        funext j
        refine integral_congr_ae ?_
        filter_upwards [hWj_coe_Uj j] with y hy
        rw [hy]
      have hlim : (∫ y, (uLp : RealConeModel κ ι → ℝ) y *
            adjHess β i l φ y ∂volume.restrict B) =
          ∫ y in B, v.fst (L y) * adjHess β i l φ y := by
        refine integral_congr_ae ?_
        filter_upwards [huLp_coe] with y hy
        rw [hy]
      rw [← hfun, ← hlim]
      exact hconv
    have hEq_tend : (fun j => ∫ y in B, (Hseq j i l : RealConeModel κ ι → ℝ) y * φ y) =
        fun j => ∫ y in B, Uj j y * adjHess β i l φ y := by
      funext j
      exact hpair_j j
    rw [hEq_tend] at hHLim_tend
    exact tendsto_nhds_unique hHLim_tend hULim_tend
  refine ⟨Hlp, ?_, ?_⟩
  · intro i l
    have hsq : (∫ y in B, ((Hlp i l : RealConeModel κ ι → ℝ) y) ^ 2) = ‖Hlp i l‖ ^ 2 := by
      rw [norm_sq_eq_integral_L2]
      refine integral_congr_ae ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, sq_abs]
    rw [hsq]
    exact hHlp_bound i l
  · intro i j φ hφ
    simpa [L, B] using hHpair i j φ hφ

end ConicalKahler.Sobolev.Prop25


@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.Prop25

open RealConeModel ConicalKahler.Sobolev.SwarmM2 ConicalKahler.Sobolev.SwarmM6
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.Sobolev.M4Approx
open ConicalKahler.Sobolev.SwarmM6Factor
open ConicalKahler.Sobolev.WeakCovariant
open ConicalKahler.IntrinsicHessian ConicalKahler.IntrinsicHessianOps

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The connection term in the adjoint identity, paired against the weak gradient. -/
lemma integral_mul_adjConn_of_grad {Ω : Set (RealConeModel κ ι)}
    (hΩ : MeasurableSet Ω) {β : κ → ConeAngle}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hG : WeakFrameGradient β Ω u G) (i j : ConeVar κ ι)
    (φ : RealConeModel κ ι → ℝ) (hφ : RegularTest Ω φ) :
    (∫ y, u y * adjConn β i j φ y) =
      -∫ y, φ y * connAction β i j G y := by
  cases i with
  | r a =>
      cases j <;> simp [adjConn, connAction]
  | s q =>
      cases j <;> simp [adjConn, connAction]
  | θ a =>
      cases j with
      | s q => simp [adjConn, connAction]
      | r b =>
          by_cases hab : a = b
          · subst b
            let c : RealConeModel κ ι → ℝ := fun y => ‖y.cone a‖⁻¹
            have hAdjForm : adjConn β (.θ a) (.r a) φ =
                adjFrame β (.θ a) (fun z => c z * φ z) := by
              funext y
              simp [adjConn, c]
            have hConnForm : connAction β (.θ a) (.r a) G =
                fun y => c y * G (.θ a) y := by
              funext y
              simp [connAction, c]
            have hcφ : RegularTest Ω (fun z => c z * φ z) := by
              have h := regularTest_connCoeff hφ β (.θ a) (.r a) (.θ a)
              simpa [c, connCoeff] using h
            rw [hAdjForm, hConnForm]
            have hgp := hG.grad_pairing (.θ a) (fun z => c z * φ z) hcφ
            have hcomm : (∫ y, G (.θ a) y * (c y * φ y)) =
                ∫ y, φ y * (c y * G (.θ a) y) := by
              apply integral_congr_ae
              filter_upwards with y
              ring
            rw [hgp, hcomm]
          · simp [adjConn, connAction, hab]
      | θ b =>
          by_cases hab : a = b
          · subst b
            let c : RealConeModel κ ι → ℝ := fun y => -‖y.cone a‖⁻¹
            have hAdjForm : adjConn β (.θ a) (.θ a) φ =
                adjFrame β (.r a) (fun z => c z * φ z) := by
              funext y
              simp [adjConn, c]
            have hConnForm : connAction β (.θ a) (.θ a) G =
                fun y => c y * G (.r a) y := by
              funext y
              simp [connAction, c]
            have hcφ : RegularTest Ω (fun z => c z * φ z) := by
              have h := regularTest_connCoeff hφ β (.θ a) (.θ a) (.r a)
              simpa [c, connCoeff] using h
            rw [hAdjForm, hConnForm]
            have hgp := hG.grad_pairing (.r a) (fun z => c z * φ z) hcφ
            have hcomm : (∫ y, G (.r a) y * (c y * φ y)) =
                ∫ y, φ y * (c y * G (.r a) y) := by
              apply integral_congr_ae
              filter_upwards with y
              ring
            rw [hgp, hcomm]
          · simp [adjConn, connAction, hab]

/-- Linearity of the classical frame gradient for differences. -/
lemma classicalGrad_sub_local (β : κ → ConeAngle) {U V : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hU : DifferentiableAt ℝ U y) (hV : DifferentiableAt ℝ V y)
    (k : ConeVar κ ι) :
    classicalGrad β (fun z => U z - V z) k y =
      classicalGrad β U k y - classicalGrad β V k y := by
  unfold classicalGrad
  have hsubdiff : DifferentiableAt ℝ (fun z => U z - V z) y := hU.sub hV
  calc frameD β k (fun z => U z - V z) y
      = dir (frameField_m5 β k) (fun z => U z - V z) y :=
          frameD_eq_dirField_m5 β k hy hsubdiff
    _ = dir (frameField_m5 β k) U y - dir (frameField_m5 β k) V y :=
          dir_sub hU hV
    _ = frameD β k U y - frameD β k V y := by
          rw [frameD_eq_dirField_m5 β k hy hU, frameD_eq_dirField_m5 β k hy hV]

/-- Pointwise bound of the frame gradient by the Fréchet derivative with the uniform
frame-vector-field constant `m4Kβ`. -/
lemma norm_classicalGrad_le (β : κ → ConeAngle)
    {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hU : DifferentiableAt ℝ U y)
    (k : ConeVar κ ι) :
    ‖classicalGrad β U k y‖ ≤ m4Kβ β * ‖fderiv ℝ U y‖ := by
  have hG_eq : classicalGrad β U k y = ⟪gradient U y, frameField_m5 β k y⟫_ℝ := by
    unfold classicalGrad
    rw [frameD_eq_dirField_m5 β k hy hU]
    unfold dir
    rw [inner_gradient]
  rw [hG_eq, Real.norm_eq_abs]
  have h1 : |⟪gradient U y, frameField_m5 β k y⟫_ℝ| ≤
      ‖gradient U y‖ * ‖frameField_m5 β k y‖ :=
    abs_real_inner_le_norm _ _
  have h2 : ‖gradient U y‖ = ‖fderiv ℝ U y‖ :=
    M7VertexBochner.norm_gradient_model U y
  have h3 : ‖frameField_m5 β k y‖ ≤ m4Kβ β := m4_norm_frameField_le β k hy
  nlinarith [norm_nonneg (fderiv ℝ U y), norm_nonneg (frameField_m5 β k y)]

/-- A Cauchy sequence criterion from a quadratic comparison with two Cauchy sequences. -/
lemma cauchySeq_of_norm_sq_bound {α β γ : Type*}
    [NormedAddCommGroup α] [NormedAddCommGroup β] [NormedAddCommGroup γ]
    {F : ℕ → α} {V : ℕ → β} {W : ℕ → γ} {K R : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hF : CauchySeq F) (hV : CauchySeq V)
    (hW : ∀ j k, ‖W j - W k‖ ^ 2 ≤
      K * (‖F j - F k‖ ^ 2 + R⁻¹ ^ 4 * ‖V j - V k‖ ^ 2)) :
    CauchySeq W := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  let δF : ℝ := ε / (2 * (K + 1))
  let δv : ℝ := ε / (2 * (K + 1) * (R⁻¹ ^ 4 + 1))
  have hδF : 0 < δF := by dsimp [δF]; positivity
  have hδv : 0 < δv := by dsimp [δv]; positivity
  obtain ⟨NF, hNF⟩ := Metric.cauchySeq_iff.mp hF δF hδF
  obtain ⟨Nv, hNv⟩ := Metric.cauchySeq_iff.mp hV δv hδv
  refine ⟨max NF Nv, fun j hj k hk => ?_⟩
  have hjF : NF ≤ j := le_of_max_le_left hj
  have hkF : NF ≤ k := le_of_max_le_left hk
  have hjv : Nv ≤ j := le_of_max_le_right hj
  have hkv : Nv ≤ k := le_of_max_le_right hk
  have hFdist : ‖F j - F k‖ < δF := by
    simpa [dist_eq_norm] using hNF j hjF k hkF
  have hVdist : ‖V j - V k‖ < δv := by
    simpa [dist_eq_norm] using hNv j hjv k hkv
  have hsquares : K * (‖F j - F k‖ ^ 2 + R⁻¹ ^ 4 * ‖V j - V k‖ ^ 2) < ε ^ 2 := by
    have h1 : ‖F j - F k‖ ^ 2 < δF ^ 2 := by
      nlinarith [norm_nonneg (F j - F k)]
    have h2 : ‖V j - V k‖ ^ 2 < δv ^ 2 := by
      nlinarith [norm_nonneg (V j - V k)]
    have hR4 : 0 ≤ R⁻¹ ^ 4 := by positivity
    have hbig : K * (δF ^ 2 + R⁻¹ ^ 4 * δv ^ 2) ≤ ε ^ 2 / 2 := by
      dsimp [δF, δv]
      have hK1 : 0 < K + 1 := by linarith
      have hR1 : 0 < R⁻¹ ^ 4 + 1 := by linarith
      have hfrac : R⁻¹ ^ 4 / (R⁻¹ ^ 4 + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg (R⁻¹ ^ 4)]
      have hcalc : K * ((ε / (2 * (K + 1))) ^ 2 +
          R⁻¹ ^ 4 * (ε / (2 * (K + 1) * (R⁻¹ ^ 4 + 1))) ^ 2) =
          (K / (K + 1)) * (ε ^ 2 / 4) * (1 / (K + 1)) +
            (K / (K + 1)) * (ε ^ 2 / 4) *
              (R⁻¹ ^ 4 / ((R⁻¹ ^ 4 + 1) ^ 2 * (K + 1))) := by
        field_simp [hK1.ne', hR1.ne']
        ring
      have hle1 : K / (K + 1) ≤ 1 := by
        rw [div_le_one hK1]; linarith
      have hle2 : 1 / (K + 1) ≤ 1 := by
        rw [div_le_one hK1]; linarith
      have hfrac2 : R⁻¹ ^ 4 / ((R⁻¹ ^ 4 + 1) ^ 2 * (K + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : R⁻¹ ^ 4 ≤ (R⁻¹ ^ 4 + 1) ^ 2 := by nlinarith [sq_nonneg (R⁻¹ ^ 4)]
        nlinarith [hK1]
      have hKratio0 : 0 ≤ K / (K + 1) := by positivity
      calc K * ((ε / (2 * (K + 1))) ^ 2 +
            R⁻¹ ^ 4 * (ε / (2 * (K + 1) * (R⁻¹ ^ 4 + 1))) ^ 2)
          = (K / (K + 1)) * (ε ^ 2 / 4) * (1 / (K + 1)) +
              (K / (K + 1)) * (ε ^ 2 / 4) *
                (R⁻¹ ^ 4 / ((R⁻¹ ^ 4 + 1) ^ 2 * (K + 1))) := hcalc
        _ ≤ ε ^ 2 / 4 + ε ^ 2 / 4 := by
            have hA : (K / (K + 1)) * (ε ^ 2 / 4) * (1 / (K + 1)) ≤ ε ^ 2 / 4 := by
              have h1 : (K / (K + 1)) * (1 / (K + 1)) ≤ 1 := by
                have := mul_le_mul hle1 hle2 (by positivity) (by norm_num)
                nlinarith
              nlinarith [sq_nonneg ε]
            have hB : (K / (K + 1)) * (ε ^ 2 / 4) *
                (R⁻¹ ^ 4 / ((R⁻¹ ^ 4 + 1) ^ 2 * (K + 1))) ≤ ε ^ 2 / 4 := by
              have h1 : (K / (K + 1)) *
                  (R⁻¹ ^ 4 / ((R⁻¹ ^ 4 + 1) ^ 2 * (K + 1))) ≤ 1 := by
                have := mul_le_mul hle1 hfrac2 (by positivity) (by norm_num)
                nlinarith
              nlinarith [sq_nonneg ε]
            nlinarith
        _ = ε ^ 2 / 2 := by ring
    have h3 : ‖F j - F k‖ ^ 2 + R⁻¹ ^ 4 * ‖V j - V k‖ ^ 2 <
        δF ^ 2 + R⁻¹ ^ 4 * δv ^ 2 := by
      have hR4pos : 0 < R⁻¹ ^ 4 := by positivity
      have := mul_lt_mul_of_pos_left h2 hR4pos
      linarith
    calc K * (‖F j - F k‖ ^ 2 + R⁻¹ ^ 4 * ‖V j - V k‖ ^ 2)
        ≤ K * (δF ^ 2 + R⁻¹ ^ 4 * δv ^ 2) :=
          mul_le_mul_of_nonneg_left h3.le hK
      _ ≤ ε ^ 2 / 2 := hbig
      _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
  have hsq : ‖W j - W k‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt (hW j k) hsquares
  have hnonneg : 0 ≤ ‖W j - W k‖ := norm_nonneg _
  have hlt : ‖W j - W k‖ < Real.sqrt (ε ^ 2) := by
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  simpa [dist_eq_norm, Real.sqrt_sq hε.le] using hlt

/-- If `(u, G)` is a weak frame gradient and `H` satisfies the adjoint pairing
`∫ H_ij φ = ∫ u * adjHess_ij φ`, then `H` is the intrinsic weak covariant Hessian. -/
noncomputable def weakCovariantHessian_of_adjoint {Ω : Set (RealConeModel κ ι)}
    (hΩ : MeasurableSet Ω) {β : κ → ConeAngle}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hG : WeakFrameGradient β Ω u G)
    {H : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hHmem : ∀ i j, MemLp (H i j) 2 (volume.restrict Ω))
    (hadj : ∀ i j φ, RegularTest Ω φ →
      (∫ y, H i j y * φ y) = ∫ y, u y * adjHess β i j φ y) :
    WeakCovariantHessian β Ω u G where
  toWeakFrameGradient := hG
  H := H
  H_mem := hHmem
  hess_pairing := by
    intro i j φ hφ
    have hA : RegularTest Ω (adjFrame β j (adjFrame β i φ)) :=
      regularTest_adjFrame (regularTest_adjFrame hφ β i) β j
    have hB : RegularTest Ω (adjConn β i j φ) :=
      regularTest_adjConn hφ β i j
    have hintA : Integrable (fun y => u y * adjFrame β j (adjFrame β i φ) y) :=
      integrable_mul_regularTest hΩ hG.u_mem hA
    have hintB : Integrable (fun y => u y * adjConn β i j φ y) :=
      integrable_mul_regularTest hΩ hG.u_mem hB
    have hsplit : (∫ y, u y * adjHess β i j φ y) =
        (∫ y, u y * adjFrame β j (adjFrame β i φ) y) +
          ∫ y, u y * adjConn β i j φ y := by
      unfold adjHess
      rw [← integral_add hintA hintB]
      apply integral_congr_ae
      filter_upwards with y
      rw [Pi.add_apply, mul_add]
    have hgrad := hG.grad_pairing j (adjFrame β i φ) (regularTest_adjFrame hφ β i)
    have hconn := integral_mul_adjConn_of_grad hΩ hG i j φ hφ
    rw [hadj i j φ hφ, hsplit, hgrad, hconn]
    ring


/-- **Existence of the weak frame gradient on a quarter ball.** The weak gradient of a weak
solution induces, on the real cone model, the intrinsic frame weak gradient of the model
representative `u(y) = v.fst (coordIso e y)`. -/
theorem m4_exists_weak_frame_gradient_quarter [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∀ (p : RealConeModel κ ι) (R : ℝ)
      (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
      (v : L2Pair volume (ball (coordIso e p) R)),
      0 < R → (coneCoeff β e).IsWeakSolution F v →
      ∃ G : ConeVar κ ι → RealConeModel κ ι → ℝ,
        WeakFrameGradient β (ball p (R / 4)) (fun y => v.fst (coordIso e y)) G := by
  classical
  intro p R F v hR hv
  let Ω : Set 𝔼 := ball (coordIso e p) R
  let B0 : Set (RealConeModel κ ι) := ball p (R / 4)
  have hB0_R : B0 ⊆ ball p R := Metric.ball_subset_ball (by linarith)
  have hB0_R2 : B0 ⊆ ball p (R / 2) := Metric.ball_subset_ball (by linarith)
  have hB0meas : MeasurableSet B0 := measurableSet_ball
  haveI hB0fin : IsFiniteMeasure (volume.restrict B0) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  obtain ⟨fseq, Fseq, vj, Uj, hfsm, hfzero, hFae, hFtend, hvjeq, hvsol, hRep,
    hvj_tend, hUjInf⟩ := m4_exists_approx_data hd β hβ e hR hv
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1, hψone, hψzero, hψsupp⟩ := m4_exists_psi
  let ρ : RealConeModel κ ι → ℝ := m4Cutoff ψ p R
  have hρcont : ContDiff ℝ ∞ ρ := m4Cutoff_contDiff hψ p R
  have hρsupp : tsupport ρ ⊆ closedBall p (R / 2) := by
    have hsub : Function.support ρ ⊆ closedBall p (R / 2) :=
      m4Cutoff_support_subset_closedBall hψzero hR
    exact closure_minimal hsub isClosed_closedBall
  have hρ1 : ∀ z ∈ ball p (R / 4), ρ z = 1 := fun z hz =>
    m4Cutoff_eq_one hψone hR hz
  let Uext : ℕ → RealConeModel κ ι → ℝ := fun j y => ρ y * Uj j y
  have hUextInf : ∀ j, ContDiffOn ℝ ∞ (Uext j) (regularModel κ ι) := by
    intro j
    exact contDiffOn_infty_mul_of_tsupport_subset_ball ρ (Uj j) hρcont hρsupp
      (by linarith) (hUjInf j)
  have hUext_eq : ∀ j {y : RealConeModel κ ι}, y ∈ B0 → Uext j y = Uj j y := by
    intro j y hy
    simp [Uext, hρ1 y hy]
  have hUextGrad_eq : ∀ j (k : ConeVar κ ι) {y : RealConeModel κ ι},
      y ∈ B0 → y ∈ regularModel κ ι →
      classicalGrad β (Uext j) k y = classicalGrad β (Uj j) k y := by
    intro j k y hyB hyreg
    simpa [Uext] using classicalGrad_mul_eq_on_ball β hρcont hρ1 (hUjInf j) hR
      hyreg hyB k
  -- `L²` transport of `v` to the model ball
  let L : RealConeModel κ ι ≃ₗᵢ[ℝ] 𝔼 := coordIso e
  have hpre_Ω : L ⁻¹' Ω = ball p R := by
    simpa [L, Ω] using L.isometry.preimage_ball p R
  have hmp_L : MeasurePreserving L (volume.restrict (ball p R)) (volume.restrict Ω) := by
    have := L.measurePreserving.restrict_preimage (s := Ω) measurableSet_ball
    simpa [hpre_Ω] using this
  have hu_mem : MemLp (fun y => v.fst (coordIso e y)) 2 (volume.restrict B0) := by
    have hmem := (Lp.memLp v.fst).comp_measurePreserving hmp_L
    have hmem' : MemLp (fun y => v.fst (L y)) 2 (volume.restrict (ball p R)) := by
      simpa [L, Function.comp_def] using hmem
    exact hmem'.mono_measure (Measure.restrict_mono hB0_R le_rfl)
  let T : Lp ℝ 2 (volume.restrict Ω) →ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (ball p R)) :=
    Lp.compMeasurePreservingₗᵢ ℝ L hmp_L
  have hT_coe : ∀ f : Lp ℝ 2 (volume.restrict Ω),
      ((T f : RealConeModel κ ι → ℝ)) =ᵐ[volume.restrict (ball p R)]
        fun y => f (L y) := by
    intro f
    simpa [T, Function.comp_def] using Lp.coeFn_compMeasurePreserving f hmp_L
  let uLp : Lp ℝ 2 (volume.restrict B0) := restrictLp hB0_R (T v.fst)
  let Wj : ℕ → Lp ℝ 2 (volume.restrict B0) :=
    fun j => restrictLp hB0_R (T ((vj j).fst))
  have hWj_coe_L : ∀ j,
      ((Wj j : RealConeModel κ ι → ℝ)) =ᵐ[volume.restrict B0]
        fun y => (vj j).fst (L y) := by
    intro j
    have h1 := restrictLp_ae hB0_R (T ((vj j).fst))
    have h2 := ae_restrict_of_ae_restrict_of_subset hB0_R (hT_coe ((vj j).fst))
    filter_upwards [h1, h2] with y hy1 hy2
    exact hy1.trans hy2
  have hWj_coe_Uj : ∀ j,
      ((Wj j : RealConeModel κ ι → ℝ)) =ᵐ[volume.restrict B0] Uj j := by
    intro j
    have hmpre : ∀ᵐ y ∂volume.restrict (ball p R),
        (vj j).fst (L y) = Uj j y := by
      filter_upwards [hmp_L.quasiMeasurePreserving.ae (hRep j).ae_eq] with y hy
      simpa [L] using hy
    have hmB := ae_restrict_of_ae_restrict_of_subset hB0_R hmpre
    filter_upwards [hWj_coe_L j, hmB] with y hy1 hy2
    rw [hy1, hy2]
  have huLp_coe : ((uLp : RealConeModel κ ι → ℝ)) =ᵐ[volume.restrict B0]
      fun y => v.fst (L y) := by
    have h1 := restrictLp_ae hB0_R (T v.fst)
    have h2 := ae_restrict_of_ae_restrict_of_subset hB0_R (hT_coe v.fst)
    filter_upwards [h1, h2] with y hy1 hy2
    exact hy1.trans hy2
  have hfst_tend : Tendsto (fun j => (vj j).fst) atTop (𝓝 v.fst) := by
    have hcont : Continuous (fun x : L2Pair volume Ω => x.fst) :=
      continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
    have h := (hcont.tendsto v).comp hvj_tend
    simpa [Function.comp_def] using h
  have hWj_tend : Tendsto Wj atTop (𝓝 uLp) := by
    have hT_tend : Tendsto (fun j => T ((vj j).fst)) atTop (𝓝 (T v.fst)) :=
      T.continuous.tendsto v.fst |>.comp hfst_tend
    exact (restrictLp hB0_R).continuous.tendsto (T v.fst) |>.comp hT_tend
  have hFc : CauchySeq Fseq := hFtend.cauchySeq
  have hvc : CauchySeq (fun j => (vj j).fst) := hfst_tend.cauchySeq
  -- fixed scaled Caccioppoli estimate and the resulting gradient Cauchy bound
  obtain ⟨Γ0, hΓ00, hcac0⟩ := exists_caccioppoli_ball_scaled (d := d)
  let Kcac : ℝ := 1 + 4 * (coneCoeff β e).Λ * Γ0 ^ 2
  have hKcac0 : 0 ≤ Kcac := by
    dsimp [Kcac]
    have hΛ : 0 ≤ (coneCoeff β e).Λ := (coneCoeff β e).Λ_pos.le
    positivity
  have hlam_pos : 0 < (coneCoeff β e).lam := (coneCoeff β e).lam_pos
  let Cg : ℝ := (m4Kβ β) ^ 2 *
    (1 / (4 * (coneCoeff β e).lam) + 4 * Kcac / (coneCoeff β e).lam) * R ^ 2
  have hCg0 : 0 ≤ Cg := by
    dsimp [Cg]
    have hsum0 : 0 ≤ 1 / (4 * (coneCoeff β e).lam) + 4 * Kcac / (coneCoeff β e).lam := by
      positivity
    positivity
  have hfderiv_diff_bound : ∀ j1 j2 : ℕ,
      (coneCoeff β e).lam *
          ∫ y in ball p (R / 2),
            ‖fderiv ℝ (fun z => Uj j1 z - Uj j2 z) y‖ ^ 2 ≤
        (R / 2) ^ 2 * ‖Fseq j1 - Fseq j2‖ ^ 2 +
          Kcac / (R / 2) ^ 2 * ‖(vj j1 - vj j2).fst‖ ^ 2 := by
    intro j1 j2
    let q : 𝔼 := coordIso e p
    let Ud : RealConeModel κ ι → ℝ := fun z => Uj j1 z - Uj j2 z
    have hR2 : 0 < R / 2 := by positivity
    have hsub : ball q (2 * (R / 2)) ⊆ ball q R := by
      rw [show 2 * (R / 2) = R by ring]
    have hcac := hcac0 (coneCoeff β e) (fun t ht x => coneCoeffA_smul β e ht.ne' x)
      (Ω := ball q R) isOpen_ball q hR2 hsub ((hvsol j1).sub (hvsol j2))
    rw [show 2 * (R / 2) = R by ring] at hcac
    rw [← norm_sq_eq_integral_real (Fseq j1 - Fseq j2),
      ← norm_sq_eq_integral_real (vj j1 - vj j2).fst] at hcac
    have hgrad := m9_isRep_gradient_ae β e (Ω := ball q R) isOpen_ball
      ((hvsol j1).sub (hvsol j2)) (M9Assembly.m9_isRep_sub (hRep j1) (hRep j2))
    have hgrad' := ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_ball (show R / 2 ≤ R by linarith)) hgrad
    have hleft : (∫ x in ball q (R / 2), ‖(vj j1 - vj j2).snd x‖ ^ 2) =
        ∫ x in ball q (R / 2),
          ‖gradient (fun y => Ud ((coordIso e).symm y)) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hgrad'] with x hx
      rw [hx]
    rw [hleft] at hcac
    have hEucl : (∫ x in ball q (R / 2),
          ‖gradient (fun y => Ud ((coordIso e).symm y)) x‖ ^ 2) =
        ∫ y in ball p (R / 2), ‖fderiv ℝ Ud y‖ ^ 2 := by
      dsimp only [q]
      rw [m9_setIntegral_coordIso e p (R / 2) (fun y => ‖fderiv ℝ Ud y‖ ^ 2)]
      apply integral_congr_ae
      filter_upwards with x
      rw [m9_gradient_comp_coordIso_norm]
    rw [hEucl] at hcac
    simpa [q, Ud, WithLp.sub_fst] using hcac
  have hGj_mem_B0 : ∀ j (k : ConeVar κ ι),
      MemLp (classicalGrad β (Uj j) k) 2 (volume.restrict B0) :=
    fun j k => memLp_classicalGrad_of_isRep β e hR (hvsol j) (hRep j) hB0_R2 hB0meas k
  let GjLp : ℕ → ConeVar κ ι → Lp ℝ 2 (volume.restrict B0) :=
    fun j k => (hGj_mem_B0 j k).toLp (fun y => classicalGrad β (Uj j) k y)
  have hGj_coe : ∀ j k,
      ((GjLp j k : RealConeModel κ ι → ℝ)) =ᵐ[volume.restrict B0]
        fun y => classicalGrad β (Uj j) k y :=
    fun j k => (hGj_mem_B0 j k).coeFn_toLp
  have hGdiff_bound : ∀ (k : ConeVar κ ι) (j1 j2 : ℕ),
      ‖GjLp j1 k - GjLp j2 k‖ ^ 2 ≤
        Cg * (‖Fseq j1 - Fseq j2‖ ^ 2 +
          R⁻¹ ^ 4 * ‖(vj j1).fst - (vj j2).fst‖ ^ 2) := by
    intro k j1 j2
    let Ud : RealConeModel κ ι → ℝ := fun z => Uj j1 z - Uj j2 z
    have hGae_fun : (fun y => ((GjLp j1 k - GjLp j2 k : Lp ℝ 2 (volume.restrict B0)) :
          RealConeModel κ ι → ℝ) y) =ᵐ[volume.restrict B0]
        fun y => classicalGrad β Ud k y := by
      filter_upwards [Lp.coeFn_sub (GjLp j1 k) (GjLp j2 k), hGj_coe j1 k, hGj_coe j2 k,
        ae_restrict_mem hB0meas,
        ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hySub hy1 hy2 hyB hyreg
      rw [hySub, Pi.sub_apply, hy1, hy2]
      have hyR : y ∈ ball p R := hB0_R hyB
      have hUat1 : ContDiffAt ℝ 2 (Uj j1) y :=
        ((hUjInf j1).contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds
          ⟨hyR, hyreg⟩)).of_le (by simp)
      have hUat2 : ContDiffAt ℝ 2 (Uj j2) y :=
        ((hUjInf j2).contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds
          ⟨hyR, hyreg⟩)).of_le (by simp)
      have hU1 : DifferentiableAt ℝ (Uj j1) y := hUat1.differentiableAt (by norm_num)
      have hU2 : DifferentiableAt ℝ (Uj j2) y := hUat2.differentiableAt (by norm_num)
      rw [classicalGrad_sub_local β hyreg hU1 hU2 k]
    have hGdMem : MemLp (fun y => classicalGrad β Ud k y) 2 (volume.restrict B0) :=
      (memLp_congr_ae hGae_fun).mp (Lp.memLp (GjLp j1 k - GjLp j2 k))
    have hGd_int : IntegrableOn (fun y => classicalGrad β Ud k y ^ 2) B0 volume :=
      hGdMem.integrable_sq
    have hFD_ball := m4_fderiv_sq_integrable_ball β e hR ((hvsol j1).sub (hvsol j2))
      (M9Assembly.m9_isRep_sub (hRep j1) (hRep j2))
    have hFD_B0 : IntegrableOn (fun y => ‖fderiv ℝ Ud y‖ ^ 2) B0 volume :=
      hFD_ball.mono_set hB0_R2
    have hUdInf : ContDiffOn ℝ ∞ Ud (ball p R ∩ regularModel κ ι) :=
      (hUjInf j1).sub (hUjInf j2)
    have hpoint : ∀ᵐ y ∂volume.restrict B0,
        classicalGrad β Ud k y ^ 2 ≤ (m4Kβ β) ^ 2 * ‖fderiv ℝ Ud y‖ ^ 2 := by
      filter_upwards [ae_restrict_mem hB0meas,
        ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hyB hyreg
      have hyR : y ∈ ball p R := hB0_R hyB
      have hUdiffAt : ContDiffAt ℝ 2 Ud y :=
        ((hUdInf.contDiffAt ((Metric.isOpen_ball.inter isOpen_regularModel).mem_nhds
          ⟨hyR, hyreg⟩)).of_le (by simp))
      have hUdiff : DifferentiableAt ℝ Ud y := hUdiffAt.differentiableAt (by norm_num)
      have hn := norm_classicalGrad_le β hyreg hUdiff k
      have h1 : ‖classicalGrad β Ud k y‖ ^ 2 ≤
          (m4Kβ β * ‖fderiv ℝ Ud y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      rw [Real.norm_eq_abs, sq_abs] at h1
      simpa [mul_pow] using h1
    have hIntStep1 : (∫ y in B0, classicalGrad β Ud k y ^ 2) ≤
        (m4Kβ β) ^ 2 * ∫ y in B0, ‖fderiv ℝ Ud y‖ ^ 2 := by
      calc (∫ y in B0, classicalGrad β Ud k y ^ 2)
          ≤ ∫ y in B0, (m4Kβ β) ^ 2 * ‖fderiv ℝ Ud y‖ ^ 2 :=
              integral_mono_ae hGd_int (hFD_B0.const_mul ((m4Kβ β) ^ 2)) hpoint
        _ = (m4Kβ β) ^ 2 * ∫ y in B0, ‖fderiv ℝ Ud y‖ ^ 2 := by
              rw [integral_const_mul]
    have hIntStep2 : (∫ y in B0, ‖fderiv ℝ Ud y‖ ^ 2) ≤
        ((R / 2) ^ 2 * ‖Fseq j1 - Fseq j2‖ ^ 2 +
          Kcac / (R / 2) ^ 2 * ‖(vj j1 - vj j2).fst‖ ^ 2) / (coneCoeff β e).lam := by
      rw [le_div_iff₀ hlam_pos]
      have h1 := hfderiv_diff_bound j1 j2
      have h2 : (coneCoeff β e).lam * ∫ y in B0, ‖fderiv ℝ Ud y‖ ^ 2 ≤
          (coneCoeff β e).lam *
            ∫ y in ball p (R / 2), ‖fderiv ℝ Ud y‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left ?_ hlam_pos.le
        exact setIntegral_mono_set hFD_ball (Eventually.of_forall fun y => sq_nonneg _)
          (Eventually.of_forall hB0_R2)
      have h3 : (coneCoeff β e).lam * ∫ y in B0, ‖fderiv ℝ Ud y‖ ^ 2 ≤
          (R / 2) ^ 2 * ‖Fseq j1 - Fseq j2‖ ^ 2 +
            Kcac / (R / 2) ^ 2 * ‖(vj j1 - vj j2).fst‖ ^ 2 :=
        h2.trans (by simpa [Ud] using h1)
      calc (∫ y in B0, ‖fderiv ℝ Ud y‖ ^ 2) * (coneCoeff β e).lam
          = (coneCoeff β e).lam * ∫ y in B0, ‖fderiv ℝ Ud y‖ ^ 2 := by ring
        _ ≤ _ := h3
    have hFd_norm : ‖(vj j1 - vj j2).fst‖ = ‖(vj j1).fst - (vj j2).fst‖ := by
      simp [WithLp.sub_fst]
    have hFd_int := hfderiv_diff_bound j1 j2
    have hIntStep3 : (∫ y in B0, classicalGrad β Ud k y ^ 2) ≤
        Cg * (‖Fseq j1 - Fseq j2‖ ^ 2 +
          R⁻¹ ^ 4 * ‖(vj j1).fst - (vj j2).fst‖ ^ 2) := by
      have hsum1 : 1 / (4 * (coneCoeff β e).lam) ≤
          1 / (4 * (coneCoeff β e).lam) + 4 * Kcac / (coneCoeff β e).lam :=
        le_add_of_nonneg_right (by positivity)
      have hsum2 : 4 * Kcac / (coneCoeff β e).lam ≤
          1 / (4 * (coneCoeff β e).lam) + 4 * Kcac / (coneCoeff β e).lam :=
        le_add_of_nonneg_left (by positivity)
      have hle1 : (m4Kβ β) ^ 2 * ∫ y in B0, ‖fderiv ℝ Ud y‖ ^ 2 ≤
          (m4Kβ β) ^ 2 * (((R / 2) ^ 2 * ‖Fseq j1 - Fseq j2‖ ^ 2 +
            Kcac / (R / 2) ^ 2 * ‖(vj j1 - vj j2).fst‖ ^ 2) / (coneCoeff β e).lam) :=
        mul_le_mul_of_nonneg_left hIntStep2 (sq_nonneg _)
      have hKsq : 0 ≤ (m4Kβ β) ^ 2 := sq_nonneg _
      have hRpos : 0 < R := hR
      have hexpand : (m4Kβ β) ^ 2 * (((R / 2) ^ 2 * ‖Fseq j1 - Fseq j2‖ ^ 2 +
            Kcac / (R / 2) ^ 2 * ‖(vj j1 - vj j2).fst‖ ^ 2) / (coneCoeff β e).lam) =
          (m4Kβ β) ^ 2 * (R ^ 2 / (4 * (coneCoeff β e).lam)) * ‖Fseq j1 - Fseq j2‖ ^ 2 +
          (m4Kβ β) ^ 2 * (4 * Kcac / ((coneCoeff β e).lam * R ^ 2)) *
            ‖(vj j1 - vj j2).fst‖ ^ 2 := by
        field_simp [hlam_pos.ne', hR.ne']
        ring
      have hcoefF : R ^ 2 / (4 * (coneCoeff β e).lam) ≤
          (1 / (4 * (coneCoeff β e).lam) + 4 * Kcac / (coneCoeff β e).lam) * R ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hsum1 (sq_nonneg R)
        have hR2eq : R ^ 2 / (4 * (coneCoeff β e).lam) =
            (1 / (4 * (coneCoeff β e).lam)) * R ^ 2 := by ring
        rw [hR2eq]
        exact h1
      have hcoefV : 4 * Kcac / ((coneCoeff β e).lam * R ^ 2) ≤
          (1 / (4 * (coneCoeff β e).lam) + 4 * Kcac / (coneCoeff β e).lam) * R ^ 2 * R⁻¹ ^ 4 := by
        have hVcore : 4 * Kcac ≤
            (1 / (4 * (coneCoeff β e).lam) + 4 * Kcac / (coneCoeff β e).lam) *
              (coneCoeff β e).lam := by
          have h1 := mul_le_mul_of_nonneg_right hsum2 hlam_pos.le
          have hleft : 4 * Kcac / (coneCoeff β e).lam * (coneCoeff β e).lam =
              4 * Kcac := by field_simp [hlam_pos.ne']
          nlinarith [h1, hleft]
        have hpos : 0 < (coneCoeff β e).lam * R ^ 2 := by positivity
        rw [div_le_iff₀ hpos]
        have hR : (1 / (4 * (coneCoeff β e).lam) + 4 * Kcac / (coneCoeff β e).lam) *
              R ^ 2 * R⁻¹ ^ 4 * ((coneCoeff β e).lam * R ^ 2) =
            (1 / (4 * (coneCoeff β e).lam) + 4 * Kcac / (coneCoeff β e).lam) *
              (coneCoeff β e).lam := by
          field_simp [hR.ne', hlam_pos.ne']
        rw [hR]
        exact hVcore
      have hCg_eq : Cg = (m4Kβ β) ^ 2 *
          (1 / (4 * (coneCoeff β e).lam) + 4 * Kcac / (coneCoeff β e).lam) * R ^ 2 := rfl
      have htF : (m4Kβ β) ^ 2 * (R ^ 2 / (4 * (coneCoeff β e).lam)) *
            ‖Fseq j1 - Fseq j2‖ ^ 2 ≤
          Cg * ‖Fseq j1 - Fseq j2‖ ^ 2 := by
        have h1 : (m4Kβ β) ^ 2 * (R ^ 2 / (4 * (coneCoeff β e).lam)) ≤
            (m4Kβ β) ^ 2 * ((1 / (4 * (coneCoeff β e).lam) +
              4 * Kcac / (coneCoeff β e).lam) * R ^ 2) :=
          mul_le_mul_of_nonneg_left hcoefF hKsq
        calc (m4Kβ β) ^ 2 * (R ^ 2 / (4 * (coneCoeff β e).lam)) *
              ‖Fseq j1 - Fseq j2‖ ^ 2
            ≤ ((m4Kβ β) ^ 2 * ((1 / (4 * (coneCoeff β e).lam) +
                4 * Kcac / (coneCoeff β e).lam) * R ^ 2)) *
                ‖Fseq j1 - Fseq j2‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = Cg * ‖Fseq j1 - Fseq j2‖ ^ 2 := by
              rw [hCg_eq]
              ring
      have htV : (m4Kβ β) ^ 2 * (4 * Kcac / ((coneCoeff β e).lam * R ^ 2)) *
            ‖(vj j1 - vj j2).fst‖ ^ 2 ≤
          Cg * (R⁻¹ ^ 4 * ‖(vj j1 - vj j2).fst‖ ^ 2) := by
        have h1 : (m4Kβ β) ^ 2 * (4 * Kcac / ((coneCoeff β e).lam * R ^ 2)) ≤
            (m4Kβ β) ^ 2 * ((1 / (4 * (coneCoeff β e).lam) +
              4 * Kcac / (coneCoeff β e).lam) * R ^ 2 * R⁻¹ ^ 4) :=
          mul_le_mul_of_nonneg_left hcoefV hKsq
        calc (m4Kβ β) ^ 2 * (4 * Kcac / ((coneCoeff β e).lam * R ^ 2)) *
              ‖(vj j1 - vj j2).fst‖ ^ 2
            ≤ ((m4Kβ β) ^ 2 * ((1 / (4 * (coneCoeff β e).lam) +
                4 * Kcac / (coneCoeff β e).lam) * R ^ 2 * R⁻¹ ^ 4)) *
                ‖(vj j1 - vj j2).fst‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = Cg * (R⁻¹ ^ 4 * ‖(vj j1 - vj j2).fst‖ ^ 2) := by
              rw [hCg_eq]
              ring
      have hTotal := hIntStep1.trans hle1
      rw [hexpand] at hTotal
      have hFinal : (∫ y in B0, classicalGrad β Ud k y ^ 2) ≤
          Cg * (‖Fseq j1 - Fseq j2‖ ^ 2 +
            R⁻¹ ^ 4 * ‖(vj j1 - vj j2).fst‖ ^ 2) := by
        calc (∫ y in B0, classicalGrad β Ud k y ^ 2)
            ≤ (m4Kβ β) ^ 2 * (R ^ 2 / (4 * (coneCoeff β e).lam)) *
                ‖Fseq j1 - Fseq j2‖ ^ 2 +
              (m4Kβ β) ^ 2 * (4 * Kcac / ((coneCoeff β e).lam * R ^ 2)) *
                ‖(vj j1 - vj j2).fst‖ ^ 2 := hTotal
          _ ≤ Cg * ‖Fseq j1 - Fseq j2‖ ^ 2 +
              Cg * (R⁻¹ ^ 4 * ‖(vj j1 - vj j2).fst‖ ^ 2) :=
                add_le_add htF htV
          _ = Cg * (‖Fseq j1 - Fseq j2‖ ^ 2 +
              R⁻¹ ^ 4 * ‖(vj j1 - vj j2).fst‖ ^ 2) := by ring
      simpa [hFd_norm] using hFinal
    calc ‖GjLp j1 k - GjLp j2 k‖ ^ 2
        = ∫ y, ‖((GjLp j1 k - GjLp j2 k : Lp ℝ 2 (volume.restrict B0)) :
            RealConeModel κ ι → ℝ) y‖ ^ 2 ∂volume.restrict B0 := by
            rw [norm_sq_eq_integral_L2]
      _ = ∫ y, (((GjLp j1 k - GjLp j2 k : Lp ℝ 2 (volume.restrict B0)) :
            RealConeModel κ ι → ℝ) y) ^ 2 ∂volume.restrict B0 := by
            simp_rw [Real.norm_eq_abs, sq_abs]
      _ = ∫ y in B0, classicalGrad β Ud k y ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [hGae_fun] with y hy
            rw [hy]
      _ ≤ Cg * (‖Fseq j1 - Fseq j2‖ ^ 2 +
            R⁻¹ ^ 4 * ‖(vj j1).fst - (vj j2).fst‖ ^ 2) := hIntStep3
  have hGcauchy : ∀ k, CauchySeq (fun j => GjLp j k) :=
    fun k => cauchySeq_of_norm_sq_bound hCg0 hR hFc hvc (hGdiff_bound k)
  have hGlim_exists : ∀ k, ∃ G : Lp ℝ 2 (volume.restrict B0),
      Tendsto (fun j => GjLp j k) atTop (𝓝 G) :=
    fun k => cauchySeq_tendsto_of_complete (hGcauchy k)
  choose Glim hGlim_tend using hGlim_exists
  let G : ConeVar κ ι → RealConeModel κ ι → ℝ :=
    fun k y => (Glim k : RealConeModel κ ι → ℝ) y
  have hG_mem : ∀ k, MemLp (G k) 2 (volume.restrict B0) := by
    intro k
    simpa [G] using Lp.memLp (Glim k)
  have hG_coe : ∀ k, ((Glim k : RealConeModel κ ι → ℝ) =ᵐ[volume.restrict B0] G k) := by
    intro k
    filter_upwards with y
    rfl
  -- weak frame gradient pairing by passing the classical IBP identity to the limit
  have hgrad_pair_B0 : ∀ (k : ConeVar κ ι) (φ : RealConeModel κ ι → ℝ),
      RegularTest B0 φ →
      (∫ y in B0, (fun z => v.fst (coordIso e z)) y * adjFrame β k φ y) =
        -∫ y in B0, G k y * φ y := by
    intro k φ hφ
    have hpair_j : ∀ j,
        (∫ y in B0, Uj j y * adjFrame β k φ y) =
          -∫ y in B0, classicalGrad β (Uj j) k y * φ y := by
      intro j
      have hUext1 : ContDiffOn ℝ 1 (Uext j) (regularModel κ ι) :=
        (hUextInf j).of_le (by simp)
      have hframecont : ContinuousOn (frameD β k (Uext j)) (regularModel κ ι) := by
        have h := continuousOn_classicalGrad_of_contDiffOn β (hUextInf j) k
        simpa [classicalGrad] using h
      have hIBP := integral_frameD_mul_eq_neg β k hUext1 hframecont
        (hφ.1.of_le (by simp)) hφ.2.1 (hφ.2.2.trans inter_subset_right)
      have hIBP' : (∫ y, Uext j y * adjFrame β k φ y) =
          -∫ y, frameD β k (Uext j) y * φ y := by
        linarith [hIBP]
      have hAdj_zero : ∀ y ∉ B0, adjFrame β k φ y = 0 := by
        intro y hy
        exact image_eq_zero_of_notMem_tsupport
          (fun hmem => hy ((tsupport_adjFrame_subset β k φ) hmem |> fun h => hφ.2.2 h |> fun h' => h'.1))
      have hφ_zero : ∀ y ∉ B0, φ y = 0 := by
        intro y hy
        exact image_eq_zero_of_notMem_tsupport (fun hmem => hy (hφ.2.2 hmem).1)
      have hLeft : (∫ y, Uext j y * adjFrame β k φ y) =
          ∫ y in B0, Uj j y * adjFrame β k φ y := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := B0)
          (f := fun y => Uext j y * adjFrame β k φ y)
          (fun y hy => by rw [hAdj_zero y hy, mul_zero])]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hB0meas] with y hyB
        rw [hUext_eq j hyB]
      have hRight : (∫ y, frameD β k (Uext j) y * φ y) =
          ∫ y in B0, classicalGrad β (Uj j) k y * φ y := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := B0)
          (f := fun y => frameD β k (Uext j) y * φ y)
          (fun y hy => by rw [hφ_zero y hy, mul_zero])]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hB0meas,
          ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))] with y hyB hyreg
        rw [show classicalGrad β (Uj j) k y = classicalGrad β (Uext j) k y from
          (hUextGrad_eq j k hyB hyreg).symm]
        rfl
      rw [hLeft, hRight] at hIBP'
      exact hIBP'
    have hφ_mem : MemLp φ 2 (volume.restrict B0) := hφ.memLp
    have hη_mem : MemLp (adjFrame β k φ) 2 (volume.restrict B0) :=
      (regularTest_adjFrame hφ β k).memLp
    have hLHS_tend : Tendsto
        (fun j => ∫ y in B0, Uj j y * adjFrame β k φ y)
        atTop (𝓝 (∫ y in B0, (fun z => v.fst (coordIso e z)) y * adjFrame β k φ y)) := by
      have hconv := M2VertexLimit.m2_integral_mul_tendsto (μ := volume.restrict B0)
        hWj_tend hη_mem
      have hfun : (fun j => ∫ y, (Wj j : RealConeModel κ ι → ℝ) y *
            adjFrame β k φ y ∂volume.restrict B0) =
          fun j => ∫ y in B0, Uj j y * adjFrame β k φ y := by
        funext j
        refine integral_congr_ae ?_
        filter_upwards [hWj_coe_Uj j] with y hy
        rw [hy]
      have hlim : (∫ y, (uLp : RealConeModel κ ι → ℝ) y *
            adjFrame β k φ y ∂volume.restrict B0) =
          ∫ y in B0, (fun z => v.fst (coordIso e z)) y * adjFrame β k φ y := by
        refine integral_congr_ae ?_
        filter_upwards [huLp_coe] with y hy
        rw [hy]
      rw [← hfun, ← hlim]
      exact hconv
    have hRHS_tend : Tendsto
        (fun j => ∫ y in B0, classicalGrad β (Uj j) k y * φ y)
        atTop (𝓝 (∫ y in B0, G k y * φ y)) := by
      have hconv := M2VertexLimit.m2_integral_mul_tendsto (μ := volume.restrict B0)
        (hGlim_tend k) hφ_mem
      have hfun : (fun j => ∫ y, (GjLp j k : RealConeModel κ ι → ℝ) y * φ y
            ∂volume.restrict B0) =
          fun j => ∫ y in B0, classicalGrad β (Uj j) k y * φ y := by
        funext j
        refine integral_congr_ae ?_
        filter_upwards [hGj_coe j k] with y hy
        rw [hy]
      have hlim : (∫ y, (Glim k : RealConeModel κ ι → ℝ) y * φ y
            ∂volume.restrict B0) = ∫ y in B0, G k y * φ y := by
        rfl
      rw [← hfun, ← hlim]
      exact hconv
    have hneg_tend : Tendsto
        (fun j => -∫ y in B0, classicalGrad β (Uj j) k y * φ y)
        atTop (𝓝 (-∫ y in B0, G k y * φ y)) := hRHS_tend.neg
    have heq : (fun j => ∫ y in B0, Uj j y * adjFrame β k φ y) =
        fun j => -∫ y in B0, classicalGrad β (Uj j) k y * φ y := by
      funext j
      exact hpair_j j
    rw [heq] at hLHS_tend
    exact tendsto_nhds_unique hLHS_tend hneg_tend
  refine ⟨G, ?_⟩
  refine ⟨hu_mem, hG_mem, ?_⟩
  intro k φ hφ
  have hB0int := hgrad_pair_B0 k φ hφ
  have hAdj_zero : ∀ y ∉ B0, adjFrame β k φ y = 0 := by
    intro y hy
    exact image_eq_zero_of_notMem_tsupport
      (fun hmem => hy (hφ.2.2 ((tsupport_adjFrame_subset β k φ) hmem)).1)
  have hφ_zero : ∀ y ∉ B0, φ y = 0 := by
    intro y hy
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hy (hφ.2.2 hmem).1)
  have hL : (∫ y in B0, (fun z => v.fst (coordIso e z)) y * adjFrame β k φ y) =
      ∫ y, (fun z => v.fst (coordIso e z)) y * adjFrame β k φ y := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := B0)
      (f := fun y => (fun z => v.fst (coordIso e z)) y * adjFrame β k φ y)
      (fun y hy => by rw [hAdj_zero y hy, mul_zero])
  have hR : (∫ y in B0, G k y * φ y) = ∫ y, G k y * φ y := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := B0)
      (f := fun y => G k y * φ y)
      (fun y hy => by rw [hφ_zero y hy, mul_zero])
  rw [← hL, ← hR]
  exact hB0int


/-- **Intrinsic weak covariant Hessian of a weak solution, with its bound.** The
approximation/limit theorem packaged as a genuine `WeakCovariantHessian` on the smaller
cone ball, together with the `L²` estimate on the Hessian components. -/
theorem m4_exists_weak_covariant_hessian_structure [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ c ≤ 1 / 4 ∧
      ∀ (p : RealConeModel κ ι) (R : ℝ)
        (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
        (v : L2Pair volume (ball (coordIso e p) R)),
        0 < R → (coneCoeff β e).IsWeakSolution F v →
        ∃ (G : ConeVar κ ι → RealConeModel κ ι → ℝ)
          (A : WeakCovariantHessian β (ball p (c * R))
            (fun y => v.fst (coordIso e y)) G),
          (∀ i j, (∫ y in ball p (c * R), A.H i j y ^ 2) ≤
            C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)) ∧
          (∀ i j (φ : RealConeModel κ ι → ℝ),
            RegularTest (ball p (c * R)) φ →
            (∫ y in ball p (c * R), A.H i j y * φ y) =
              ∫ y in ball p (c * R),
                v.fst (coordIso e y) * adjHess β i j φ y) := by
  classical
  obtain ⟨C, c, hC0, hc0, hcle, hmain⟩ := m4_exists_weak_covariant_hessian hd β hβ e
  refine ⟨C, c, hC0, hc0, hcle, ?_⟩
  intro p R F v hR hv
  obtain ⟨Hlp, hHbound, hHadj⟩ := hmain p R F v hR hv
  obtain ⟨G, hWFGq⟩ := m4_exists_weak_frame_gradient_quarter hd β hβ e p R F v hR hv
  let B : Set (RealConeModel κ ι) := ball p (c * R)
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hB_sub : B ⊆ ball p (R / 4) := by
    apply Metric.ball_subset_ball
    nlinarith [hR, hcle]
  let hWFG : WeakFrameGradient β B (fun y => v.fst (coordIso e y)) G :=
    { u_mem := hWFGq.u_mem.mono_measure (Measure.restrict_mono hB_sub le_rfl)
      G_mem := fun k => (hWFGq.G_mem k).mono_measure (Measure.restrict_mono hB_sub le_rfl)
      grad_pairing := by
        intro k φ hφ
        refine hWFGq.grad_pairing k φ ?_
        refine ⟨hφ.1, hφ.2.1, ?_⟩
        intro y hy
        exact ⟨hB_sub (hφ.2.2 hy).1, (hφ.2.2 hy).2⟩ }
  let Hfun : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ :=
    fun i j y => (Hlp i j : RealConeModel κ ι → ℝ) y
  have hHmem : ∀ i j, MemLp (Hfun i j) 2 (volume.restrict B) := by
    intro i j
    simpa [Hfun] using Lp.memLp (Hlp i j)
  have hadj : ∀ i j φ, RegularTest B φ →
      (∫ y, Hfun i j y * φ y) =
        ∫ y, (fun z => v.fst (coordIso e z)) y * adjHess β i j φ y := by
    intro i j φ hφ
    have hφzero : ∀ y ∉ B, φ y = 0 := by
      intro y hy
      exact image_eq_zero_of_notMem_tsupport (fun hmem => hy (hφ.2.2 hmem).1)
    have hAdj_zero : ∀ y ∉ B, adjHess β i j φ y = 0 := by
      intro y hy
      have hreg := regularTest_adjHess hφ β i j
      exact image_eq_zero_of_notMem_tsupport (fun hmem => hy (hreg.2.2 hmem).1)
    calc (∫ y, Hfun i j y * φ y)
        = ∫ y in B, Hfun i j y * φ y :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := B)
              (f := fun y => Hfun i j y * φ y)
              (fun y hy => by rw [hφzero y hy, mul_zero])).symm
      _ = ∫ y in B, (Hlp i j : RealConeModel κ ι → ℝ) y * φ y := rfl
      _ = ∫ y in B, (fun z => v.fst (coordIso e z)) y * adjHess β i j φ y :=
            hHadj i j φ hφ
      _ = ∫ y, (fun z => v.fst (coordIso e z)) y * adjHess β i j φ y :=
            setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := B)
              (f := fun y => (fun z => v.fst (coordIso e z)) y * adjHess β i j φ y)
              (fun y hy => by rw [hAdj_zero y hy, mul_zero])
  let A : WeakCovariantHessian β B (fun y => v.fst (coordIso e y)) G :=
    weakCovariantHessian_of_adjoint hBmeas hWFG hHmem hadj
  refine ⟨G, A, ?_, ?_⟩
  · intro i j
    have hAH : ∀ y, A.H i j y = (Hlp i j : RealConeModel κ ι → ℝ) y := by
      intro y
      rfl
    simp_rw [hAH]
    exact hHbound i j
  · intro i j φ hφ
    have hAH : ∀ y, A.H i j y = (Hlp i j : RealConeModel κ ι → ℝ) y := by
      intro y
      rfl
    simp_rw [hAH]
    exact hHadj i j φ hφ

end ConicalKahler.Sobolev.Prop25
