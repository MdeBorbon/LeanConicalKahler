module

public import ConicalKahler.Schauder.InteriorSmooth
public import ConicalKahler.Schauder.Main
public import ConicalKahler.Schauder.SmallRadiiAssembly

/-!
# Approximation of L² weak solutions by smooth-right-hand-side solutions

For a weak solution `v` of `-Δ_g v = F` on a cone ball,
we construct the approximation sequence used for the intrinsic Hessian estimate:
smooth model functions `f_j` vanishing near the singular strata, their L² analogues
`F_j → F`, the H¹₀ residual corrections `z_j = G(F - F_j)`, and representatives `U_j`
of `v_j = v - z_j` which are `C^∞` off the singular set.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M4Approx

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- **Approximation data for a weak solution on a ball.** -/
theorem m4_exists_approx_data [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)}
    (hv : (coneCoeff β e).IsWeakSolution F v) :
    ∃ (fseq : ℕ → RealConeModel κ ι → ℝ)
      (Fseq : ℕ → Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
      (vj : ℕ → L2Pair volume (ball (coordIso e p) R))
      (Uj : ℕ → RealConeModel κ ι → ℝ),
      (∀ j, ContDiff ℝ ∞ (fseq j)) ∧
      (∀ j, ∃ ε : ℝ, 0 < ε ∧ ∀ y, (∃ a, ‖y.cone a‖ < ε) → fseq j y = 0) ∧
      (∀ j, (Fseq j : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) R)]
        (fun x => fseq j ((coordIso e).symm x))) ∧
      Tendsto Fseq atTop (𝓝 F) ∧
      (∀ j, vj j = v - ((M10VertexApprox.m10ConeSolutionL β e
        (p := coordIso e p) (R := R) hR.le (F - Fseq j) :
          H01 volume (ball (coordIso e p) R)) : L2Pair volume (ball (coordIso e p) R))) ∧
      (∀ j, (coneCoeff β e).IsWeakSolution (Fseq j) (vj j)) ∧
      (∀ j, IsRep e (vj j) (Uj j)) ∧
      Tendsto vj atTop (𝓝 v) ∧
      (∀ j, ContDiffOn ℝ ∞ (Uj j) (ball p R ∩ regularModel κ ι)) := by
  classical
  let Ω : Set 𝔼 := ball (coordIso e p) R
  have hΩopen : IsOpen Ω := Metric.isOpen_ball
  have hΩpre : coordIso e ⁻¹' Ω = ball p R := by
    ext y
    simp [Ω, Metric.mem_ball, (coordIso e).dist_map]
  obtain ⟨fseq, Fseq, hfsm, hfzero, hFae, hFtend⟩ :=
    M10VertexApprox.m10_exists_modelSmooth_approx_seq e Ω F
  let z : ℕ → H01 volume Ω := fun j =>
    M10VertexApprox.m10ConeSolutionL β e (p := coordIso e p) (R := R) hR.le (F - Fseq j)
  let vj : ℕ → L2Pair volume Ω := fun j => v - (z j : L2Pair volume Ω)
  have hvj : ∀ j, (coneCoeff β e).IsWeakSolution (Fseq j) (vj j) := fun j =>
    M10VertexApprox.m10_isWeakSolution_sub_coneSolutionL_residual β e hR.le hv Fseq j
  have hztend : Tendsto (fun j => (z j : L2Pair volume Ω)) atTop (𝓝 0) := by
    have h := M10VertexApprox.m10_tendsto_coneSolutionL_residual β e hR.le hFtend
    have h2 := (continuous_subtype_val (p := fun x => x ∈ H01 volume Ω)).tendsto
      (0 : H01 volume Ω) |>.comp h
    simpa [Function.comp_def, z] using h2
  have hvj_tend : Tendsto vj atTop (𝓝 v) := by
    have h := (tendsto_const_nhds (x := v) (f := atTop)).sub hztend
    simpa [vj] using h
  have hRepEx : ∀ j, ∃ U : RealConeModel κ ι → ℝ,
      IsRep e (vj j) U ∧ ContDiffOn ℝ ∞ U (ball p R ∩ regularModel κ ι) := by
    intro j
    obtain ⟨U, hU, hUinf⟩ := InteriorSmooth.exists_isRep_contDiffOn_infty hd β (fun a => (hβ a).le) e
      (Ω := Ω) hΩopen (f := fseq j) ((hfsm j).contDiffOn) (F := Fseq j) (hFae j) (hvj j)
    refine ⟨U, hU, ?_⟩
    rwa [hΩpre] at hUinf
  choose Uj hUj hUjInf using hRepEx
  refine ⟨fseq, Fseq, vj, Uj, hfsm, hfzero, hFae, hFtend, ?_, hvj, hUj, hvj_tend, hUjInf⟩
  intro j
  rfl


/-! ### Integration by parts on an arbitrary ball -/

/-- Integration by parts for `D ∈ 𝒟₂` against a test function supported in `ball p (R/4)`,
for a representative only known to be `C²` on `ball p R ∩ regularModel`. -/
lemma m4_integral_D2Op_eval_mul_eq_ball (β : κ → ConeAngle) (D : D2Op β ι)
    {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R)
    {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (ball p R ∩ regularModel κ ι))
    {φ : RealConeModel κ ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ regularModel κ ι)
    (hφball : tsupport φ ⊆ ball p (R / 4)) :
    ∫ y, D.eval U y * φ y = ∫ y, U y * M2VertexLimit.adjD β D φ y := by
  classical
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1, hψone, hψzero, hψsupp⟩ := m4_exists_psi
  let η : RealConeModel κ ι → ℝ := m4Cutoff ψ p R
  have hη_cont : ContDiff ℝ ∞ η := m4Cutoff_contDiff hψ p R
  have hη_one : ∀ y ∈ ball p (R / 4), η y = 1 := fun y hy =>
    m4Cutoff_eq_one hψone hR hy
  have hη_zero : ∀ y, y ∉ ball p (R / 2) → η y = 0 := fun y hy =>
    m4Cutoff_zero_of_notMem hψzero hR hy
  let V : RealConeModel κ ι → ℝ := fun y => η y * U y
  have hVcd : ContDiffOn ℝ 2 V (regularModel κ ι) := by
    intro y hy
    have hregopen : IsOpen (regularModel κ ι) := isOpen_regularModel
    have hballopen : IsOpen (ball p R ∩ regularModel κ ι) :=
      Metric.isOpen_ball.inter hregopen
    by_cases hyR : y ∈ ball p R
    · have hUat : ContDiffAt ℝ 2 U y :=
        hU.contDiffAt (hballopen.mem_nhds ⟨hyR, hy⟩)
      have hηat : ContDiffAt ℝ 2 η y :=
        (hη_cont.contDiffAt (x := y)).of_le (by simp)
      exact (hηat.mul hUat).contDiffWithinAt
    · have hyRge : R ≤ ‖y - p‖ := by
        have h1 : ¬ ‖y - p‖ < R := by
          intro hlt
          apply hyR
          rw [Metric.mem_ball, dist_eq_norm]
          exact hlt
        linarith
      have hev : V =ᶠ[𝓝 y] 0 := by
        have hpos : (0 : ℝ) < R / 2 := by linarith
        filter_upwards [Metric.ball_mem_nhds y hpos] with z hz
        have hzout : z ∉ ball p (R / 2) := by
          intro hzp
          have hd1 : dist y z < R / 2 := by
            simpa [Metric.mem_ball, dist_comm] using hz
          have hd2 : dist z p < R / 2 := by
            simpa [Metric.mem_ball] using hzp
          have htri : dist y p ≤ dist y z + dist z p := dist_triangle y z p
          have hdp : dist y p = ‖y - p‖ := dist_eq_norm y p
          linarith
        have hηz : η z = 0 := hη_zero z hzout
        simp [V, hηz]
      exact (contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hLeft : (fun y => D.eval V y * φ y) = fun y => D.eval U y * φ y := by
    funext y
    by_cases hφy : φ y = 0
    · simp [hφy]
    · have hmem_supp : y ∈ tsupport φ :=
        subset_tsupport φ (show y ∈ Function.support φ from hφy)
      have hball : y ∈ ball p (R / 4) := hφball hmem_supp
      have hev : V =ᶠ[𝓝 y] U := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball] with z hz
        simp [V, hη_one z hz]
      rw [M2VertexLimit.eval_congr_eventuallyEq D hev]
  have hRight : (fun y => V y * M2VertexLimit.adjD β D φ y) =
      fun y => U y * M2VertexLimit.adjD β D φ y := by
    funext y
    by_cases hadj : M2VertexLimit.adjD β D φ y = 0
    · simp [hadj]
    · have hmem : y ∈ tsupport (M2VertexLimit.adjD β D φ) :=
        subset_tsupport _ (show y ∈ Function.support _ from hadj)
      have hball : y ∈ ball p (R / 4) :=
        hφball (M2VertexLimit.tsupport_adjD_subset β D φ hmem)
      simp [V, hη_one y hball]
  have hIBP := M2VertexLimit.integral_D2Op_eval_mul_eq (β := β) D hVcd hφ hφs hφreg
  rw [hLeft, hRight] at hIBP
  exact hIBP



/-- The `hessian_bound` estimate with a nonnegative constant and an explicit small radius
factor `c ≤ 1/4` (so that the conclusion ball lies in `ball p (R/4)`). -/
lemma m4_hessian_small [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ c ≤ 1 / 4 ∧
      ∀ (p : RealConeModel κ ι) (R : ℝ)
        (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
        (v : L2Pair volume (ball (coordIso e p) R))
        (U : RealConeModel κ ι → ℝ), 0 < R →
        (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
        IntegrableOn (fun y => D.eval U y ^ 2) (ball p (c * R)) ∧
        ∫ y in ball p (c * R), D.eval U y ^ 2 ≤
          C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
  obtain ⟨C₀, c₀, hc₀, hH⟩ := hessian_bound hd β hβ e
  refine ⟨max C₀ 0, min c₀ (1 / 4), le_max_right _ _, lt_min hc₀ (by norm_num),
    min_le_right _ _, ?_⟩
  intro p R F v U hR hv hU D
  obtain ⟨hi, hb⟩ := hH p R F v U hR hv hU D
  have hle : min c₀ (1 / 4) ≤ c₀ := min_le_left _ _
  have hsub : ball p (min c₀ (1 / 4) * R) ⊆ ball p (c₀ * R) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right hle hR.le)
  refine ⟨hi.mono_set hsub, (setIntegral_mono_set hi (Eventually.of_forall fun y => sq_nonneg _)
    (Eventually.of_forall hsub)).trans (hb.trans ?_)⟩
  have hnn : 0 ≤ ‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn



/-- Smooth compactly supported functions are square integrable for every measure. -/
lemma m4_memLp_of_contDiff_compact {μ : Measure (RealConeModel κ ι)}
    [IsFiniteMeasure μ]
    {φ : RealConeModel κ ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ) :
    MemLp φ 2 μ := by
  obtain ⟨M, hM⟩ := hφs.isCompact.exists_bound_of_continuousOn
    (hφ.continuous.continuousOn.mono (subset_univ _))
  refine MemLp.of_bound hφ.continuous.aestronglyMeasurable (max M 0)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ tsupport φ
  · have h := hM x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_right _ _

/-- **Weak `𝒟₂` derivatives exist in `L²` without an `IsRep` hypothesis.** For a weak
solution `-Δ_g v = F` on a cone ball, every operator `D ∈ 𝒟₂` has an `L²` representative
`H` on a smaller ball, with the `hessian_bound` estimate and the distributional pairing
identity against smooth test functions supported in the regular part. -/
theorem m4_exists_weak_D2Op [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ c ≤ 1 / 4 ∧
      ∀ (p : RealConeModel κ ι) (R : ℝ)
        (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
        (v : L2Pair volume (ball (coordIso e p) R)),
        0 < R → (coneCoeff β e).IsWeakSolution F v → ∀ D : D2Op β ι,
        ∃ H : Lp ℝ 2 (volume.restrict (ball p (c * R))),
          (∫ y in ball p (c * R), (H : RealConeModel κ ι → ℝ) y ^ 2 ≤
            C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)) ∧
          (∀ φ : RealConeModel κ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ regularModel κ ι →
            tsupport φ ⊆ ball p (c * R) →
            ∫ y in ball p (c * R), (H : RealConeModel κ ι → ℝ) y * φ y =
              ∫ x in ball (coordIso e p) (c * R),
                (v.fst : 𝔼 → ℝ) x *
                  (M2VertexLimit.adjD β D φ) ((coordIso e).symm x)) := by
  classical
  obtain ⟨C, c, hC0, hc0, hcle, hH⟩ := m4_hessian_small hd β hβ e
  refine ⟨C, c, hC0, hc0, hcle, ?_⟩
  intro p R F v hR hv D
  let Ω : Set 𝔼 := ball (coordIso e p) R
  let B : Set (RealConeModel κ ι) := ball p (c * R)
  haveI hBfin : IsFiniteMeasure (volume.restrict B) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hcR_lt_R : c * R < R := by nlinarith [hR, hcle]
  have hBR : B ⊆ ball p R := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    nlinarith [Metric.mem_ball.mp hy]
  have hBΩ : B ⊆ coordIso e ⁻¹' Ω := by
    intro y hy
    have hyR : y ∈ ball p R := hBR hy
    rw [Metric.mem_ball] at hyR
    simp only [Ω, Set.mem_preimage, Metric.mem_ball]
    rwa [(coordIso e).dist_map y p]
  obtain ⟨fseq, Fseq, vj, Uj, hfsm, hfzero, hFae, hFtend, hvjeq, hvj, hUj,
    hvj_tend, hUjInf⟩ := m4_exists_approx_data hd β hβ e hR hv
  let W : ℕ → RealConeModel κ ι → ℝ := fun j y => D.eval (Uj j) y
  have hpair : ∀ j, IntegrableOn (fun y => W j y ^ 2) B ∧
      ∫ y in B, W j y ^ 2 ≤ C * (‖Fseq j‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j).fst‖ ^ 2) := by
    intro j
    exact hH p R (Fseq j) (vj j) (Uj j) hR (hvj j) (hUj j) D
  have hWmeas : ∀ j, AEStronglyMeasurable (W j) (volume.restrict B) := by
    intro j
    exact M9Assembly.m9_aestronglyMeasurable_eval (β := β) (e := e) (Ω := Ω)
      Metric.isOpen_ball (hUj j) D hBΩ
  have hWmem : ∀ j, MemLp (W j) 2 (volume.restrict B) := fun j =>
    (memLp_two_iff_integrable_sq (hWmeas j)).mpr (hpair j).1
  let Wlp : ℕ → Lp ℝ 2 (volume.restrict B) := fun j => (hWmem j).toLp (W j)
  have hWlp_coe : ∀ j, (Wlp j : RealConeModel κ ι → ℝ) =ᵐ[volume.restrict B] W j :=
    fun j => (hWmem j).coeFn_toLp
  have hWnorm_eq : ∀ j, ‖Wlp j‖ ^ 2 = ∫ y in B, W j y ^ 2 := by
    intro j
    rw [norm_sq_eq_integral_L2]
    rw [show (∫ y, ‖(Wlp j : RealConeModel κ ι → ℝ) y‖ ^ 2 ∂volume.restrict B) =
        ∫ y, (W j y) ^ 2 ∂volume.restrict B from by
      refine integral_congr_ae ?_
      filter_upwards [hWlp_coe j] with y hy
      rw [hy, Real.norm_eq_abs, sq_abs]]
  have hdiff_bound : ∀ j k, ‖Wlp j - Wlp k‖ ^ 2 ≤
      C * (‖Fseq j - Fseq k‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j - vj k).fst‖ ^ 2) := by
    intro j k
    have hdiff := hH p R (Fseq j - Fseq k) (vj j - vj k)
      (fun y => Uj j y - Uj k y) hR ((hvj j).sub (hvj k))
      (M9Assembly.m9_isRep_sub (hUj j) (hUj k)) D
    have hae : (fun y => ((Wlp j - Wlp k : Lp ℝ 2 (volume.restrict B)) :
          RealConeModel κ ι → ℝ) y ^ 2)
        =ᵐ[volume.restrict B]
        (fun y => D.eval (fun y => Uj j y - Uj k y) y ^ 2) := by
      filter_upwards [Lp.coeFn_sub (Wlp j) (Wlp k), hWlp_coe j, hWlp_coe k,
        ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))]
        with y hySub hyj hyk hyB hyreg
      rw [hySub, Pi.sub_apply, hyj, hyk]
      have hsub := M9Assembly.m9_eval_sub (e := e) (Ω := Ω) (β := β)
        Metric.isOpen_ball (hUj j) (hUj k) ⟨hBΩ hyB, hyreg⟩ D
      change (W j y - W k y) ^ 2 = (D.eval (fun y => Uj j y - Uj k y) y) ^ 2
      rw [hsub]
    calc ‖Wlp j - Wlp k‖ ^ 2
        = ∫ y, ‖((Wlp j - Wlp k : Lp ℝ 2 (volume.restrict B)) :
            RealConeModel κ ι → ℝ) y‖ ^ 2 ∂volume.restrict B := by
            rw [norm_sq_eq_integral_L2]
      _ = ∫ y, (((Wlp j - Wlp k : Lp ℝ 2 (volume.restrict B)) :
            RealConeModel κ ι → ℝ) y) ^ 2 ∂volume.restrict B := by
            simp_rw [Real.norm_eq_abs, sq_abs]
      _ = ∫ y, D.eval (fun y => Uj j y - Uj k y) y ^ 2 ∂volume.restrict B :=
            integral_congr_ae hae
      _ ≤ C * (‖Fseq j - Fseq k‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j - vj k).fst‖ ^ 2) :=
            hdiff.2
  -- Cauchy in `L²` on `B`
  have hfst_tend : Tendsto (fun j => (vj j).fst) atTop (𝓝 v.fst) := by
    have hcont : Continuous (fun x : L2Pair volume Ω => x.fst) :=
      continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
    have h := (hcont.tendsto v).comp hvj_tend
    simpa [Function.comp_def] using h
  have hFc : CauchySeq Fseq := hFtend.cauchySeq
  have hvc : CauchySeq (fun j => (vj j).fst) := hfst_tend.cauchySeq
  have hWcauchy : CauchySeq Wlp := by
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
          ≤ C * (δF ^ 2 + R⁻¹ ^ 4 * δv ^ 2) := by
            exact mul_le_mul_of_nonneg_left h3.le hC0
        _ ≤ ε ^ 2 / 2 := hbig
        _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
    have hsq : ‖Wlp j - Wlp k‖ ^ 2 < ε ^ 2 :=
      lt_of_le_of_lt (hdiff_bound j k) hsquares
    have hnonneg : 0 ≤ ‖Wlp j - Wlp k‖ := norm_nonneg _
    have hlt : ‖Wlp j - Wlp k‖ < Real.sqrt (ε ^ 2) := by
      rw [← Real.sqrt_sq hnonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    simpa [dist_eq_norm, Real.sqrt_sq hε.le] using hlt
  obtain ⟨Hlp, hHlp_tend⟩ := cauchySeq_tendsto_of_complete hWcauchy
  -- norm bound for the limit
  have hHnorm_le : ‖Hlp‖ ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
    have hnorm_tend : Tendsto (fun j => ‖Wlp j‖ ^ 2) atTop (𝓝 (‖Hlp‖ ^ 2)) := by
      have h := hHlp_tend.norm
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
        atTop (𝓝 (C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2))) := by
      exact (hFnorm.add (hfnorm.const_mul (R⁻¹ ^ 4))).const_mul C
    refine le_of_tendsto_of_tendsto hnorm_tend hg_tend (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [hWnorm_eq j]
    exact (hpair j).2
  -- distributional identification
  have hDist : ∀ φ : RealConeModel κ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ regularModel κ ι → tsupport φ ⊆ ball p (c * R) →
      ∫ y in ball p (c * R), (Hlp : RealConeModel κ ι → ℝ) y * φ y =
        ∫ x in ball (coordIso e p) (c * R),
          (v.fst : 𝔼 → ℝ) x *
            (M2VertexLimit.adjD β D φ) ((coordIso e).symm x) := by
    intro φ hφ hφs hφreg hφball
    have hφ_mem : MemLp φ 2 (volume.restrict B) :=
      m4_memLp_of_contDiff_compact hφ hφs
    have hWconv : Tendsto (fun j => ∫ y in B, W j y * φ y) atTop
        (𝓝 (∫ y in B, (Hlp : RealConeModel κ ι → ℝ) y * φ y)) := by
      have hconv := M2VertexLimit.m2_integral_mul_tendsto (μ := volume.restrict B)
        hHlp_tend hφ_mem
      -- replace Wlp by W a.e.
      have heq : (fun j => ∫ y in B, W j y * φ y) =
          (fun j => ∫ y, (Wlp j : RealConeModel κ ι → ℝ) y * φ y
            ∂volume.restrict B) := by
        funext j
        refine integral_congr_ae ?_
        filter_upwards [hWlp_coe j] with y hy
        rw [hy]
      rw [heq]
      exact hconv
    let ηfun : 𝔼 → ℝ := fun x => M2VertexLimit.adjD β D φ ((coordIso e).symm x)
    have hη_cont : Continuous ηfun :=
      (M2VertexLimit.continuous_adjD β D hφ hφs hφreg).comp (coordIso e).symm.continuous
    obtain ⟨Mη, hMη0, hMη⟩ := M2VertexLimit.adjD_bounded β D hφ hφs hφreg
    haveI hEucFin : IsFiniteMeasure (volume.restrict (ball (coordIso e p) R)) := by
      rw [isFiniteMeasure_restrict]
      exact measure_ball_lt_top.ne
    have hη_mem : MemLp ηfun 2 (volume.restrict (ball (coordIso e p) R)) := by
      refine MemLp.of_bound hη_cont.aestronglyMeasurable Mη (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact hMη _
    have hRHSconv : Tendsto (fun j => ∫ x in ball (coordIso e p) R,
          (vj j).fst x * ηfun x) atTop
        (𝓝 (∫ x in ball (coordIso e p) R, (v.fst : 𝔼 → ℝ) x * ηfun x)) := by
      have h := M2VertexLimit.m2_integral_mul_tendsto
        (μ := volume.restrict (ball (coordIso e p) R)) hfst_tend hη_mem
      simpa using h
    have hIdentify : ∀ j, ∫ y in B, W j y * φ y =
        ∫ x in ball (coordIso e p) R, (vj j).fst x * ηfun x := by
      intro j
      -- put the whole model integral and the integration by parts together
      have h1 : ∫ y in B, W j y * φ y = ∫ y, D.eval (Uj j) y * φ y := by
        exact setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
          (s := B) (f := fun y => D.eval (Uj j) y * φ y) (fun y hy => by
            have hyφ : y ∉ tsupport φ := fun hmem => hy (hφball hmem)
            rw [image_eq_zero_of_notMem_tsupport hyφ, mul_zero])
      have hφball4 : tsupport φ ⊆ ball p (R / 4) := by
        intro y hy
        have h1 := hφball hy
        have hle : c * R ≤ R / 4 := by nlinarith [hR, hcle]
        exact Metric.ball_subset_ball hle h1
      have hUcd : ContDiffOn ℝ 2 (Uj j) (ball p R ∩ regularModel κ ι) := by
        have h := (hUj j).contDiffOn
        have hballpre : (coordIso e) ⁻¹' ball (coordIso e p) R = ball p R :=
          swarm_preimage_ball_coordIso e p R
        simpa only [Ω, hballpre] using h
      have h2 : ∫ y, D.eval (Uj j) y * φ y =
          ∫ y, Uj j y * M2VertexLimit.adjD β D φ y :=
        m4_integral_D2Op_eval_mul_eq_ball β D hR hUcd hφ hφs hφreg hφball4
      have h3 : ∫ y, Uj j y * M2VertexLimit.adjD β D φ y =
          ∫ y in B, Uj j y * M2VertexLimit.adjD β D φ y := by
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := B)
          (f := fun y => Uj j y * M2VertexLimit.adjD β D φ y) (fun y hy => by
            have hyadj : y ∉ tsupport (M2VertexLimit.adjD β D φ) := fun hmem =>
              hy (hφball (M2VertexLimit.tsupport_adjD_subset β D φ hmem))
            rw [image_eq_zero_of_notMem_tsupport hyadj, mul_zero])).symm
      have h4 : ∫ y in B, Uj j y * M2VertexLimit.adjD β D φ y =
          ∫ x in ball (coordIso e p) (c * R),
            Uj j ((coordIso e).symm x) * ηfun x := by
        simpa [ηfun, B] using m9_setIntegral_coordIso e p (c * R)
          (fun y => Uj j y * M2VertexLimit.adjD β D φ y)
      have h5 : ∫ x in ball (coordIso e p) (c * R),
            Uj j ((coordIso e).symm x) * ηfun x =
          ∫ x in ball (coordIso e p) (c * R), (vj j).fst x * ηfun x := by
        refine integral_congr_ae ?_
        have hsub : ball (coordIso e p) (c * R) ⊆ ball (coordIso e p) R := by
          apply Metric.ball_subset_ball
          nlinarith [hR, hcle]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hUj j).ae_eq] with x hx
        rw [← hx]
      have hηzero : ∀ x, x ∉ ball (coordIso e p) (c * R) → ηfun x = 0 := by
        intro x hx
        have hnot : (coordIso e).symm x ∉ tsupport (M2VertexLimit.adjD β D φ) := by
          intro hmem
          have hmemφ : (coordIso e).symm x ∈ tsupport φ :=
            M2VertexLimit.tsupport_adjD_subset β D φ hmem
          have hmemB : (coordIso e).symm x ∈ B := hφball hmemφ
          apply hx
          rw [Metric.mem_ball] at hmemB ⊢
          have hdist := (coordIso e).dist_map ((coordIso e).symm x) p
          rw [LinearIsometryEquiv.apply_symm_apply] at hdist
          rw [hdist]
          exact hmemB
        simp [ηfun, image_eq_zero_of_notMem_tsupport hnot]
      have h6 : ∫ x in ball (coordIso e p) (c * R), (vj j).fst x * ηfun x =
          ∫ x in ball (coordIso e p) R, (vj j).fst x * ηfun x := by
        have hsmall : ∫ x in ball (coordIso e p) (c * R), (vj j).fst x * ηfun x =
            ∫ x, (vj j).fst x * ηfun x := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
            (s := ball (coordIso e p) (c * R))
            (f := fun x => (vj j).fst x * ηfun x)
          intro x hx
          rw [hηzero x hx, mul_zero]
        have hbig : ∫ x in ball (coordIso e p) R, (vj j).fst x * ηfun x =
            ∫ x, (vj j).fst x * ηfun x := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
            (s := ball (coordIso e p) R)
            (f := fun x => (vj j).fst x * ηfun x)
          intro x hx
          have hxsmall : x ∉ ball (coordIso e p) (c * R) := by
            intro hmem
            apply hx
            exact Metric.ball_subset_ball (by nlinarith [hR, hcle]) hmem
          rw [hηzero x hxsmall, mul_zero]
        rw [hsmall, hbig]
      calc ∫ y in B, W j y * φ y = ∫ y, D.eval (Uj j) y * φ y := h1
        _ = ∫ y, Uj j y * M2VertexLimit.adjD β D φ y := h2
        _ = ∫ y in B, Uj j y * M2VertexLimit.adjD β D φ y := h3
        _ = ∫ x in ball (coordIso e p) (c * R),
              Uj j ((coordIso e).symm x) * ηfun x := h4
        _ = ∫ x in ball (coordIso e p) (c * R), (vj j).fst x * ηfun x := h5
        _ = ∫ x in ball (coordIso e p) R, (vj j).fst x * ηfun x := h6
    have hRHSconv' : Tendsto (fun j => ∫ y in B, W j y * φ y) atTop
        (𝓝 (∫ x in ball (coordIso e p) R, (v.fst : 𝔼 → ℝ) x * ηfun x)) := by
      refine hRHSconv.congr fun j => (hIdentify j).symm
    have hlimit := tendsto_nhds_unique hWconv hRHSconv'
    -- replace the big-ball integral by the small-ball one
    have hηzero : ∀ x, x ∉ ball (coordIso e p) (c * R) → ηfun x = 0 := by
      intro x hx
      have hnot : (coordIso e).symm x ∉ tsupport (M2VertexLimit.adjD β D φ) := by
        intro hmem
        have hmemφ : (coordIso e).symm x ∈ tsupport φ :=
          M2VertexLimit.tsupport_adjD_subset β D φ hmem
        have hmemB : (coordIso e).symm x ∈ B := hφball hmemφ
        apply hx
        rw [Metric.mem_ball] at hmemB ⊢
        have hdist := (coordIso e).dist_map ((coordIso e).symm x) p
        rw [LinearIsometryEquiv.apply_symm_apply] at hdist
        rw [hdist]
        exact hmemB
      simp [ηfun, image_eq_zero_of_notMem_tsupport hnot]
    have hbigsmall : ∫ x in ball (coordIso e p) R, (v.fst : 𝔼 → ℝ) x * ηfun x =
        ∫ x in ball (coordIso e p) (c * R), (v.fst : 𝔼 → ℝ) x * ηfun x := by
      have hbig : ∫ x in ball (coordIso e p) R, (v.fst : 𝔼 → ℝ) x * ηfun x =
          ∫ x, (v.fst : 𝔼 → ℝ) x * ηfun x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
          (s := ball (coordIso e p) R) (f := fun x => (v.fst : 𝔼 → ℝ) x * ηfun x)
        intro x hx
        have hxsmall : x ∉ ball (coordIso e p) (c * R) := by
          intro hmem
          exact hx (Metric.ball_subset_ball (by nlinarith [hR, hcle]) hmem)
        rw [hηzero x hxsmall, mul_zero]
      have hsmall : ∫ x in ball (coordIso e p) (c * R), (v.fst : 𝔼 → ℝ) x * ηfun x =
          ∫ x, (v.fst : 𝔼 → ℝ) x * ηfun x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
          (s := ball (coordIso e p) (c * R))
          (f := fun x => (v.fst : 𝔼 → ℝ) x * ηfun x)
        intro x hx
        rw [hηzero x hx, mul_zero]
      rw [hbig, hsmall]
    rw [hlimit, hbigsmall]
  refine ⟨Hlp, ?_, hDist⟩
  calc ∫ y in B, (Hlp : RealConeModel κ ι → ℝ) y ^ 2
      = ‖Hlp‖ ^ 2 := by
        rw [norm_sq_eq_integral_L2]
        rw [show (∫ y, ‖(Hlp : RealConeModel κ ι → ℝ) y‖ ^ 2 ∂volume.restrict B) =
            ∫ y, (Hlp : RealConeModel κ ι → ℝ) y ^ 2 ∂volume.restrict B from by
          simp_rw [Real.norm_eq_abs, sq_abs]]
    _ ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := hHnorm_le


end ConicalKahler.Sobolev.M4Approx
