module

public import ConicalKahler.Schauder.ProductBochner
public import ConicalKahler.Sobolev.Spectral
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

@[expose] public section

-- ===== M2Approx =====

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M10VertexApprox

open RealConeModel
open ConicalKahler.Sobolev.SwarmM10

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- A smooth function multiplied by the product of the logarithmic cone cutoffs. -/
def m10CutMul (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (g : 𝔼 → ℝ) : 𝔼 → ℝ :=
  fun x => cutProd e n Finset.univ x * g x

lemma m10CutMul_contDiff (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) {g : 𝔼 → ℝ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (m10CutMul e n g) := by
  exact (contDiff_cutProd e n Finset.univ).mul hg

lemma m10CutMul_hasCompactSupport (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) {g : 𝔼 → ℝ}
    (hgc : HasCompactSupport g) : HasCompactSupport (m10CutMul e n g) := by
  apply HasCompactSupport.of_support_subset_isCompact hgc
  intro x hx
  have hgx : g x ≠ 0 := by
    intro hg0
    apply hx
    simp [m10CutMul, hg0]
  exact subset_tsupport g hgx

lemma m10CutMul_tsupport_avoid (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (g : 𝔼 → ℝ) :
    tsupport (m10CutMul e n g) ⊆ (coneSingular e)ᶜ := by
  intro x hx
  change x ∈ tsupport (fun y => cutProd e n Finset.univ y * g y) at hx
  have hxcut : x ∈ tsupport (cutProd e n Finset.univ) := tsupport_mul_subset_left hx
  rw [Set.mem_compl_iff]
  intro hxS
  rw [coneSingular, Set.mem_iUnion] at hxS
  obtain ⟨a, ha⟩ := hxS
  exact cutProd_support_avoid e n Finset.univ hxcut (Finset.mem_univ a) ha

/-- The squared error removed by the cone cutoffs tends to zero in `L¹`. -/
lemma m10_tendsto_integral_cutMul_sub_sq (e : RealConeIndex κ ι ≃ Fin d) (Ω : Set 𝔼)
    {g : 𝔼 → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Tendsto (fun n => ∫ x in Ω, (m10CutMul e n g x - g x) ^ 2) atTop (𝓝 0) := by
  let μ : Measure 𝔼 := volume.restrict Ω
  have hgmem : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hgc
  have hbound : Integrable (fun x => g x ^ 2) μ := hgmem.integrable_sq
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x => g x ^ 2 * (1 - cutProd e n Finset.univ x) ^ 2) μ := by
    intro n
    exact ((hg.continuous.pow 2).mul
      ((continuous_const.sub (contDiff_cutProd e n Finset.univ).continuous).pow 2)).aestronglyMeasurable
  have hpoint : ∀ n : ℕ, ∀ᵐ x : 𝔼 ∂μ,
      ‖g x ^ 2 * (1 - cutProd e n Finset.univ x) ^ 2‖ ≤ g x ^ 2 := by
    intro n
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply mul_le_of_le_one_right (sq_nonneg _)
    have h0 := cutProd_nonneg e n Finset.univ x
    have h1 := cutProd_le_one e n Finset.univ x
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hlim : ∀ᵐ x : 𝔼 ∂μ, Tendsto
      (fun n => g x ^ 2 * (1 - cutProd e n Finset.univ x) ^ 2) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (ae_notMem_coneSingular e)] with x hx
    have hχ := tendsto_cutProd_univ e hx
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hsub : Tendsto (fun n => 1 - cutProd e n Finset.univ x) atTop (𝓝 0) := by
      simpa using hconst.sub hχ
    simpa using (hsub.pow 2).const_mul (g x ^ 2)
  have hdom := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun n x => g x ^ 2 * (1 - cutProd e n Finset.univ x) ^ 2)
    (f := fun _ => (0 : ℝ)) (fun x => g x ^ 2) hmeas hbound hpoint hlim
  have heq : (fun n => ∫ x in Ω, (m10CutMul e n g x - g x) ^ 2) =
      (fun n => ∫ x, g x ^ 2 * (1 - cutProd e n Finset.univ x) ^ 2 ∂μ) := by
    funext n
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [m10CutMul]
    ring
  rw [heq]
  simpa using hdom

/-- Multiplication by the cone cutoffs converges in `L²` on every restricted measure. -/
lemma m10_tendsto_toLp_cutMul (e : RealConeIndex κ ι ≃ Fin d) (Ω : Set 𝔼)
    {g : 𝔼 → ℝ} (hgmem : MemLp g 2 (volume.restrict Ω))
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Tendsto
      (fun n => ((m10CutMul_contDiff e n hg).continuous.memLp_of_hasCompactSupport
        (m10CutMul_hasCompactSupport e n hgc)).toLp (m10CutMul e n g))
      atTop (𝓝 (hgmem.toLp g)) := by
  let μ : Measure 𝔼 := volume.restrict Ω
  let G : Lp ℝ 2 μ := hgmem.toLp g
  let Gs : ℕ → Lp ℝ 2 μ := fun n =>
    ((m10CutMul_contDiff e n hg).continuous.memLp_of_hasCompactSupport
      (m10CutMul_hasCompactSupport e n hgc)).toLp (m10CutMul e n g)
  have hsq : Tendsto (fun n => ‖Gs n - G‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun n => ‖Gs n - G‖ ^ 2) =
        (fun n => ∫ x in Ω, (m10CutMul e n g x - g x) ^ 2) := by
      funext n
      rw [norm_sq_eq_integral_L2]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (Gs n) G,
        (m10CutMul_contDiff e n hg).continuous.memLp_of_hasCompactSupport
          (m10CutMul_hasCompactSupport e n hgc) |>.coeFn_toLp,
        hgmem.coeFn_toLp] with x hsub hn hg0
      rw [hsub]
      simp only [Pi.sub_apply]
      rw [hn, hg0]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact m10_tendsto_integral_cutMul_sub_sq e Ω hg hgc
  have hnorm : Tendsto (fun n => ‖Gs n - G‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    change Tendsto (fun n => Real.sqrt (‖Gs n - G‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hsqrt
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm] using hnorm

lemma m10_planeSq_coordIso (e : RealConeIndex κ ι ≃ Fin d) (a : κ)
    (y : RealConeModel κ ι) :
    planeSq (coneCoords e a).1 (coneCoords e a).2 (coordIso e y) = ‖y.cone a‖ ^ 2 := by
  simp [planeSq, coneCoords, coordIso_apply, RealConeModel.cone]
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

lemma m10CutMul_coordIso_eq_zero (e : RealConeIndex κ ι ≃ Fin d) (n : ℕ) (g : 𝔼 → ℝ)
    {y : RealConeModel κ ι} {a : κ}
    (hy : ‖y.cone a‖ < Real.exp (-((n + 1 : ℕ) : ℝ))) :
    m10CutMul e n g (coordIso e y) = 0 := by
  have hsquare : planeSq (coneCoords e a).1 (coneCoords e a).2 (coordIso e y) <
      Real.exp (-2 * ((n + 1 : ℕ) : ℝ)) := by
    rw [m10_planeSq_coordIso]
    calc
      ‖y.cone a‖ ^ 2 < (Real.exp (-((n + 1 : ℕ) : ℝ))) ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr hy)
          (add_pos_of_pos_of_nonneg (Real.exp_pos (-((n + 1 : ℕ) : ℝ)))
            (norm_nonneg (y.cone a)))]
      _ = Real.exp (-2 * ((n + 1 : ℕ) : ℝ)) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  have hcut : planeCut (n + 1) (coneCoords e a).1 (coneCoords e a).2 (coordIso e y) = 0 :=
    logCut_eq_zero n.succ_pos hsquare
  rw [m10CutMul, cutProd, Finset.prod_eq_zero (Finset.mem_univ a) hcut, zero_mul]

/-- Smooth compactly supported functions whose supports avoid the cone singular set. -/
def m10RegularSmoothLp (e : RealConeIndex κ ι ≃ Fin d) (Ω : Set 𝔼) :
    Set (Lp ℝ 2 (volume.restrict Ω)) :=
  {F | ∃ g : 𝔼 → ℝ, (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] g ∧
    HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ (coneSingular e)ᶜ}

/-- Smooth functions supported away from the singular set are dense in `L²`. -/
theorem dense_m10RegularSmoothLp (e : RealConeIndex κ ι ≃ Fin d) (Ω : Set 𝔼) :
    Dense (m10RegularSmoothLp e Ω) := by
  intro F
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
  have hglobal : F ∈ closure {f : Lp ℝ 2 (volume.restrict Ω) |
      ∃ g : 𝔼 → ℝ, (f : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] g ∧
        HasCompactSupport g ∧ ContDiff ℝ ∞ g} :=
    Lp.dense_hasCompactSupport_contDiff (μ := volume.restrict Ω) (p := 2) (by norm_num) F
  obtain ⟨G, ⟨g, hGg, hgc, hg⟩, hGF⟩ :=
    (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).1 hglobal (ε / 2) (by positivity)
  have hgmem : MemLp g 2 (volume.restrict Ω) :=
    hg.continuous.memLp_of_hasCompactSupport hgc
  have hGdef : G = hgmem.toLp g := by
    apply Lp.ext
    filter_upwards [hGg, hgmem.coeFn_toLp] with x hx hx'
    exact hx.trans hx'.symm
  have hlim := m10_tendsto_toLp_cutMul e Ω hgmem hg hgc
  rw [← hGdef] at hlim
  have hevent : ∀ᶠ n : ℕ in atTop,
      ((m10CutMul_contDiff e n hg).continuous.memLp_of_hasCompactSupport
        (m10CutMul_hasCompactSupport e n hgc)).toLp (m10CutMul e n g) ∈
        Metric.ball G (ε / 2) :=
    hlim.eventually (Metric.ball_mem_nhds G (by positivity))
  obtain ⟨n, hn⟩ := hevent.exists
  let H : Lp ℝ 2 (volume.restrict Ω) :=
    ((m10CutMul_contDiff e n hg).continuous.memLp_of_hasCompactSupport
      (m10CutMul_hasCompactSupport e n hgc)).toLp (m10CutMul e n g)
  refine ⟨H, ?_, ?_⟩
  · refine ⟨m10CutMul e n g, ?_, m10CutMul_hasCompactSupport e n hgc,
      m10CutMul_contDiff e n hg, m10CutMul_tsupport_avoid e n g⟩
    exact ((m10CutMul_contDiff e n hg).continuous.memLp_of_hasCompactSupport
      (m10CutMul_hasCompactSupport e n hgc)).coeFn_toLp
  · rw [Metric.mem_closedBall] at hGF ⊢
    have hn' : dist H G < ε / 2 := by
      simpa only [H, Metric.mem_ball] using hn
    calc
      dist H F ≤ dist H G + dist G F := dist_triangle _ _ _
      _ ≤ ε := by linarith

/-- Model-space smooth right-hand sides vanishing on a uniform neighborhood of the singular set. -/
def m10ModelSmoothLp (e : RealConeIndex κ ι ≃ Fin d) (Ω : Set 𝔼) :
    Set (Lp ℝ 2 (volume.restrict Ω)) :=
  {F | ∃ f : RealConeModel κ ι → ℝ, ContDiff ℝ ∞ f ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ y, (∃ a, ‖y.cone a‖ < ε) → f y = 0) ∧
    (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] (fun x => f ((coordIso e).symm x))}

/-- The smooth right-hand sides required at a vertex are dense in `L²`. -/
theorem dense_m10ModelSmoothLp (e : RealConeIndex κ ι ≃ Fin d) (Ω : Set 𝔼) :
    Dense (m10ModelSmoothLp e Ω) := by
  intro F
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
  have hglobal : F ∈ closure {f : Lp ℝ 2 (volume.restrict Ω) |
      ∃ g : 𝔼 → ℝ, (f : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] g ∧
        HasCompactSupport g ∧ ContDiff ℝ ∞ g} :=
    Lp.dense_hasCompactSupport_contDiff (μ := volume.restrict Ω) (p := 2) (by norm_num) F
  obtain ⟨G, ⟨g, hGg, hgc, hg⟩, hGF⟩ :=
    (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).1 hglobal (ε / 2) (by positivity)
  have hgmem : MemLp g 2 (volume.restrict Ω) :=
    hg.continuous.memLp_of_hasCompactSupport hgc
  have hGdef : G = hgmem.toLp g := by
    apply Lp.ext
    filter_upwards [hGg, hgmem.coeFn_toLp] with x hx hx'
    exact hx.trans hx'.symm
  have hlim := m10_tendsto_toLp_cutMul e Ω hgmem hg hgc
  rw [← hGdef] at hlim
  have hevent : ∀ᶠ n : ℕ in atTop,
      ((m10CutMul_contDiff e n hg).continuous.memLp_of_hasCompactSupport
        (m10CutMul_hasCompactSupport e n hgc)).toLp (m10CutMul e n g) ∈
        Metric.ball G (ε / 2) :=
    hlim.eventually (Metric.ball_mem_nhds G (by positivity))
  obtain ⟨n, hn⟩ := hevent.exists
  let H : Lp ℝ 2 (volume.restrict Ω) :=
    ((m10CutMul_contDiff e n hg).continuous.memLp_of_hasCompactSupport
      (m10CutMul_hasCompactSupport e n hgc)).toLp (m10CutMul e n g)
  let f : RealConeModel κ ι → ℝ := fun y => m10CutMul e n g (coordIso e y)
  have hf : ContDiff ℝ ∞ f := (m10CutMul_contDiff e n hg).comp (coordIso e).contDiff
  have hfzero : ∃ ε' : ℝ, 0 < ε' ∧
      ∀ y, (∃ a, ‖y.cone a‖ < ε') → f y = 0 := by
    refine ⟨Real.exp (-((n + 1 : ℕ) : ℝ)), Real.exp_pos _, fun y hy => ?_⟩
    obtain ⟨a, ha⟩ := hy
    exact m10CutMul_coordIso_eq_zero e n g ha
  refine ⟨H, ⟨f, hf, hfzero, ?_⟩, ?_⟩
  · filter_upwards [((m10CutMul_contDiff e n hg).continuous.memLp_of_hasCompactSupport
      (m10CutMul_hasCompactSupport e n hgc)).coeFn_toLp] with x hx
    rw [hx]
    simp [f]
  · rw [Metric.mem_closedBall] at hGF ⊢
    have hn' : dist H G < ε / 2 := by
      simpa only [H, Metric.mem_ball] using hn
    calc
      dist H F ≤ dist H G + dist G F := dist_triangle _ _ _
      _ ≤ ε := by linarith

/-- The cone Dirichlet problem on a ball has a unique `H¹₀` solution. -/
theorem m10_cone_existsUnique_H01_ball [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : 𝔼} {R : ℝ} (hR : 0 ≤ R)
    (F : Lp ℝ 2 (volume.restrict (ball p R))) :
    ∃! z : H01 volume (ball p R), (coneCoeff β e).IsWeakSolution F z :=
  cone_existsUnique_H01 β e hR Metric.ball_subset_closedBall F

/-- The bounded linear cone Dirichlet solver on a ball. -/
noncomputable def m10ConeSolutionL [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : 𝔼} {R : ℝ} (hR : 0 ≤ R) :
    Lp ℝ 2 (volume.restrict (ball p R)) →L[ℝ] H01 volume (ball p R) :=
  (coneCoeff β e).solutionL hR Metric.ball_subset_closedBall

/-- The packaged cone solver returns a weak solution. -/
theorem m10ConeSolutionL_isWeakSolution [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : 𝔼} {R : ℝ} (hR : 0 ≤ R)
    (F : Lp ℝ 2 (volume.restrict (ball p R))) :
    (coneCoeff β e).IsWeakSolution F (m10ConeSolutionL β e hR F) :=
  (coneCoeff β e).solution_spec hR Metric.ball_subset_closedBall F

/-- Operator-norm bound for the packaged cone solver. -/
theorem m10ConeSolutionL_norm_le [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : 𝔼} {R : ℝ} (hR : 0 ≤ R)
    (F : Lp ℝ 2 (volume.restrict (ball p R))) :
    ‖m10ConeSolutionL β e hR F‖ ≤ ((4 * R ^ 2 + 2 * R) / coneLam β) * ‖F‖ := by
  have hC : 0 ≤ (4 * R ^ 2 + 2 * R) / coneLam β :=
    div_nonneg (by nlinarith [sq_nonneg R]) (coneLam_pos β).le
  have hL : ‖m10ConeSolutionL β e (p := p) (R := R) hR‖ ≤
      (4 * R ^ 2 + 2 * R) / coneLam β := by
    unfold m10ConeSolutionL CoeffField.solutionL
    exact LinearMap.mkContinuous_norm_le _ hC _
  exact (m10ConeSolutionL β e (p := p) (R := R) hR).le_of_opNorm_le hL F

/-- Friedrichs–Poincaré on a ball, with the subset argument already discharged. -/
theorem m10_norm_fst_le_of_mem_H01_ball [NeZero d] {p : 𝔼} {R : ℝ} (hR : 0 ≤ R)
    {v : L2Pair volume (ball p R)} (hv : v ∈ H01 volume (ball p R)) :
    ‖v.fst‖ ≤ 2 * R * ‖v.snd‖ :=
  norm_fst_le_of_mem_H01 hR Metric.ball_subset_closedBall hv

/-- The squared-norm form of Friedrichs–Poincaré on a ball. -/
theorem m10_norm_sq_le_of_mem_H01_ball [NeZero d] {p : 𝔼} {R : ℝ} (hR : 0 ≤ R)
    {v : L2Pair volume (ball p R)} (hv : v ∈ H01 volume (ball p R)) :
    ‖v‖ ^ 2 ≤ (1 + 4 * R ^ 2) * ‖v.snd‖ ^ 2 :=
  norm_sq_le_of_mem_H01 hR Metric.ball_subset_closedBall hv

/-- A sequence of model-space smooth regular-part right-hand sides converging in `L²`. -/
theorem m10_exists_modelSmooth_approx_seq (e : RealConeIndex κ ι ≃ Fin d) (Ω : Set 𝔼)
    (F : Lp ℝ 2 (volume.restrict Ω)) :
    ∃ (f : ℕ → RealConeModel κ ι → ℝ) (Fs : ℕ → Lp ℝ 2 (volume.restrict Ω)),
      (∀ n, ContDiff ℝ ∞ (f n)) ∧
      (∀ n, ∃ ε : ℝ, 0 < ε ∧ ∀ y, (∃ a, ‖y.cone a‖ < ε) → f n y = 0) ∧
      (∀ n, (Fs n : 𝔼 → ℝ) =ᵐ[volume.restrict Ω]
        (fun x => f n ((coordIso e).symm x))) ∧
      Tendsto Fs atTop (𝓝 F) := by
  have hpick : ∀ n : ℕ, ∃ H ∈ m10ModelSmoothLp e Ω,
      dist H F ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by
    intro n
    have hcl : F ∈ closure (m10ModelSmoothLp e Ω) := dense_m10ModelSmoothLp e Ω F
    obtain ⟨H, hH, hHF⟩ := (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).1 hcl
      (((n + 1 : ℕ) : ℝ))⁻¹ (by positivity)
    exact ⟨H, hH, Metric.mem_closedBall.mp hHF⟩
  choose Fs hFs hdist using hpick
  simp only [m10ModelSmoothLp, Set.mem_ofPred_eq] at hFs
  choose f hfcont hfzero hfae using hFs
  refine ⟨f, Fs, hfcont, hfzero, hfae, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) hdist ?_
  exact tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- The `H¹₀` solutions of the residuals tend to zero with the approximating sequence. -/
theorem m10_tendsto_coneSolutionL_residual [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : 𝔼} {R : ℝ} (hR : 0 ≤ R)
    {F : Lp ℝ 2 (volume.restrict (ball p R))}
    {Fs : ℕ → Lp ℝ 2 (volume.restrict (ball p R))} (hFs : Tendsto Fs atTop (𝓝 F)) :
    Tendsto (fun n => m10ConeSolutionL β e (p := p) (R := R) hR (F - Fs n))
      atTop (𝓝 0) := by
  have hres : Tendsto (fun n => F - Fs n) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => F) atTop (𝓝 F) := tendsto_const_nhds
    simpa only [sub_self] using hconst.sub hFs
  have hmap := ((m10ConeSolutionL β e (p := p) (R := R) hR).continuous.tendsto 0).comp hres
  simpa only [Function.comp_def, map_zero] using hmap

/-- Subtracting the residual Dirichlet solution leaves the approximating right-hand side. -/
theorem m10_isWeakSolution_sub_coneSolutionL_residual [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : 𝔼} {R : ℝ} (hR : 0 ≤ R)
    {F : Lp ℝ 2 (volume.restrict (ball p R))} {v : L2Pair volume (ball p R)}
    (hv : (coneCoeff β e).IsWeakSolution F v)
    (Fs : ℕ → Lp ℝ 2 (volume.restrict (ball p R))) (n : ℕ) :
    (coneCoeff β e).IsWeakSolution (Fs n)
      (v - m10ConeSolutionL β e (p := p) (R := R) hR (F - Fs n)) := by
  have h := hv.sub (m10ConeSolutionL_isWeakSolution β e hR (F - Fs n))
  simpa only [sub_sub_cancel] using h

end ConicalKahler.Sobolev.M10VertexApprox

#print axioms ConicalKahler.Sobolev.M10VertexApprox.m10_tendsto_integral_cutMul_sub_sq
#print axioms ConicalKahler.Sobolev.M10VertexApprox.m10_tendsto_toLp_cutMul
#print axioms ConicalKahler.Sobolev.M10VertexApprox.m10CutMul_coordIso_eq_zero
#print axioms ConicalKahler.Sobolev.M10VertexApprox.dense_m10RegularSmoothLp
#print axioms ConicalKahler.Sobolev.M10VertexApprox.dense_m10ModelSmoothLp
#print axioms ConicalKahler.Sobolev.M10VertexApprox.m10_cone_existsUnique_H01_ball
#print axioms ConicalKahler.Sobolev.M10VertexApprox.m10ConeSolutionL_isWeakSolution
#print axioms ConicalKahler.Sobolev.M10VertexApprox.m10ConeSolutionL_norm_le
#print axioms ConicalKahler.Sobolev.M10VertexApprox.m10_norm_fst_le_of_mem_H01_ball
#print axioms ConicalKahler.Sobolev.M10VertexApprox.m10_norm_sq_le_of_mem_H01_ball
#print axioms ConicalKahler.Sobolev.M10VertexApprox.m10_exists_modelSmooth_approx_seq
#print axioms ConicalKahler.Sobolev.M10VertexApprox.m10_tendsto_coneSolutionL_residual
#print axioms ConicalKahler.Sobolev.M10VertexApprox.m10_isWeakSolution_sub_coneSolutionL_residual

-- ===== M2Cutoff =====

set_option autoImplicit false

/-!
# Radial cutoffs at a vertex point (member m4)

Self-contained helpers for the vertex case of `hessianBound_vertex_smooth`.
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev

open RealConeModel
open SwarmM2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- A one-variable smooth cutoff, equal to one on `[0, 1/16]` and supported in `(-1, 1/4)`. -/
lemma m4_exists_psi :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ u, 0 ≤ ψ u) ∧ (∀ u, ψ u ≤ 1) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (1 / 16), ψ u = 1) ∧
      (∀ u, u ∉ Set.Ioo (-1 : ℝ) (1 / 4) → ψ u = 0) ∧
      tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4) := by
  have hK : IsCompact (Set.Icc (0 : ℝ) (1 / 16)) := isCompact_Icc
  have hΩ : IsOpen (Set.Ioo (-1 : ℝ) (1 / 4)) := isOpen_Ioo
  have hKΩ : Set.Icc (0 : ℝ) (1 / 16) ⊆ Set.Ioo (-1 : ℝ) (1 / 4) := by
    intro u hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨ψ, hψ, hrange, hone⟩ := exists_cutoff hK hΩ hKΩ
  refine ⟨ψ, hψ.contDiff, hψ.hasCompactSupport, fun u => (hrange u).1, fun u => (hrange u).2, hone, ?_, hψ.tsupport_subset⟩
  intro u hu
  have hnot : u ∉ tsupport ψ := fun h => hu (hψ.tsupport_subset h)
  exact image_eq_zero_of_notMem_tsupport hnot

/-- The radial cutoff at a vertex point `p` of radius `R`. -/
def m4Cutoff (ψ : ℝ → ℝ) (p : RealConeModel κ ι) (R : ℝ) : RealConeModel κ ι → ℝ :=
  fun y => ψ (‖y - p‖ ^ 2 / R ^ 2)

lemma m4Cutoff_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (p : RealConeModel κ ι) (R : ℝ) :
    ContDiff ℝ ∞ (m4Cutoff ψ p R) := by
  unfold m4Cutoff
  have hq : ContDiff ℝ ∞ (fun y : RealConeModel κ ι => ‖y - p‖ ^ 2) :=
    ((contDiff_id (E := RealConeModel κ ι)).sub contDiff_const).norm_sq ℝ
  have hu : ContDiff ℝ ∞ (fun y : RealConeModel κ ι => ‖y - p‖ ^ 2 / R ^ 2) := by
    simpa [div_eq_mul_inv] using hq.mul (contDiff_const (c := (R ^ 2)⁻¹))
  exact hψ.comp hu

lemma m4Cutoff_eq_one {ψ : ℝ → ℝ}
    (hone : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 16), ψ u = 1)
    {p y : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) (hy : y ∈ ball p (R / 4)) :
    m4Cutoff ψ p R y = 1 := by
  apply hone
  constructor
  · exact div_nonneg (sq_nonneg _) (sq_nonneg R)
  · have hd : ‖y - p‖ < R / 4 := by
      have := Metric.mem_ball.mp hy
      simpa [dist_eq_norm] using this
    have hR2pos : 0 < R ^ 2 := by positivity
    rw [div_le_iff₀ hR2pos]
    have hsq : ‖y - p‖ ^ 2 ≤ (R / 4) ^ 2 := by
      nlinarith [norm_nonneg (y - p), hd, hR]
    have h16 : (R / 4) ^ 2 = R ^ 2 / 16 := by ring
    nlinarith

lemma m4Cutoff_zero_of_notMem {ψ : ℝ → ℝ}
    (hzero : ∀ u, u ∉ Set.Ioo (-1 : ℝ) (1 / 4) → ψ u = 0)
    {p y : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) (hy : y ∉ ball p (R / 2)) :
    m4Cutoff ψ p R y = 0 := by
  apply hzero
  intro hu
  apply hy
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : 0 ≤ ‖y - p‖ ^ 2 / R ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg R)
  have h2 : ‖y - p‖ ^ 2 / R ^ 2 < 1 / 4 := hu.2
  have hR2pos : 0 < R ^ 2 := by positivity
  have hlt : ‖y - p‖ ^ 2 < R ^ 2 / 4 := by
    rw [div_lt_iff₀ hR2pos] at h2
    nlinarith
  have hsq : ‖y - p‖ ^ 2 < (R / 2) ^ 2 := by
    have : (R / 2) ^ 2 = R ^ 2 / 4 := by ring
    nlinarith
  nlinarith [norm_nonneg (y - p), hR]

lemma m4Cutoff_support_subset_closedBall {ψ : ℝ → ℝ}
    (hzero : ∀ u, u ∉ Set.Ioo (-1 : ℝ) (1 / 4) → ψ u = 0)
    {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) :
    Function.support (m4Cutoff ψ p R) ⊆ closedBall p (R / 2) := by
  intro y hy
  by_contra hnot
  have hgt : R / 2 < dist y p := by
    rw [Metric.mem_closedBall] at hnot
    exact lt_of_not_ge hnot
  have hnotball : y ∉ ball p (R / 2) := by
    rw [Metric.mem_ball]; exact not_lt.mpr hgt.le
  exact hy (m4Cutoff_zero_of_notMem hzero hR hnotball)

lemma m4Cutoff_hasCompactSupport {ψ : ℝ → ℝ}
    (hzero : ∀ u, u ∉ Set.Ioo (-1 : ℝ) (1 / 4) → ψ u = 0)
    {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (m4Cutoff ψ p R) := by
  exact HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall p (R / 2)) (m4Cutoff_support_subset_closedBall hzero hR)

/-- Uniform bounds for the first two derivatives of a compactly supported smooth cutoff. -/
lemma m4_psi_deriv_bounds {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ B1 B2 : ℝ, 0 ≤ B1 ∧ 0 ≤ B2 ∧
      ∀ u : ℝ, |deriv ψ u| ≤ B1 ∧ |deriv (deriv ψ) u| ≤ B2 := by
  have h1c : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have h1s : HasCompactSupport (deriv ψ) := hc.deriv
  obtain ⟨B1, hB1⟩ := h1c.bounded_above_of_compact_support h1s
  have hderiv : ContDiff ℝ ∞ (deriv ψ) := by
    simpa using (contDiff_infty_iff_deriv.mp hψ).2
  have h2c : Continuous (deriv (deriv ψ)) := hderiv.continuous_deriv (by simp)
  have h2s : HasCompactSupport (deriv (deriv ψ)) := h1s.deriv
  obtain ⟨B2, hB2⟩ := h2c.bounded_above_of_compact_support h2s
  refine ⟨max B1 0, max B2 0, le_max_right _ _, le_max_right _ _, fun u => ?_⟩
  constructor
  · have h1 : |deriv ψ u| ≤ B1 := by simpa [Real.norm_eq_abs] using hB1 u
    exact h1.trans (le_max_left _ _)
  · have h2 : |deriv (deriv ψ) u| ≤ B2 := by simpa [Real.norm_eq_abs] using hB2 u
    exact h2.trans (le_max_left _ _)

/-- The derivative of the radial cutoff. -/
lemma m4Cutoff_fderiv {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (p : RealConeModel κ ι) (R : ℝ)
    (y v : RealConeModel κ ι) :
    fderiv ℝ (m4Cutoff ψ p R) y v =
      (2 * deriv ψ (‖y - p‖ ^ 2 / R ^ 2) / R ^ 2) * ⟪y - p, v⟫_ℝ := by
  have hsub : HasFDerivAt (fun z : RealConeModel κ ι => z - p)
      (ContinuousLinearMap.id ℝ (RealConeModel κ ι)) y :=
    (hasFDerivAt_id y).sub_const p
  have hq := hsub.norm_sq
  have hq' := hq.const_smul (R ^ 2)⁻¹
  rw [show (R ^ 2)⁻¹ • (fun z : RealConeModel κ ι => ‖z - p‖ ^ 2) =
      (fun z : RealConeModel κ ι => ‖z - p‖ ^ 2 / R ^ 2) by
    funext z; rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]] at hq'
  have hd : HasDerivAt ψ (deriv ψ (‖y - p‖ ^ 2 / R ^ 2)) (‖y - p‖ ^ 2 / R ^ 2) :=
    (hψ (‖y - p‖ ^ 2 / R ^ 2)).hasDerivAt
  have hcomp := hd.comp_hasFDerivAt y hq'
  have hfun : (ψ ∘ fun z : RealConeModel κ ι => ‖z - p‖ ^ 2 / R ^ 2) = m4Cutoff ψ p R := rfl
  rw [hfun] at hcomp
  have hv := congrArg (fun L : RealConeModel κ ι →L[ℝ] ℝ => L v) hcomp.fderiv
  rw [inner_sub_left]
  simpa [innerSL_apply_apply, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hv

/-- Inner products of `y - p` with the frame fields at a vertex `p`. -/
lemma m4_inner_sub_vfX {p y : RealConeModel κ ι} (hp : ∀ a, p.cone a = 0) (a : κ)
    (hy : y ∈ regularModel κ ι) :
    ⟪y - p, vfX a y⟫_ℝ = ‖y.cone a‖ := by
  rw [inner_eq_cone_eucl]
  have hsum2 : (∑ x : ι, (y - p).eucl x * (vfX a y).eucl x) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [eucl_vfX]
  rw [hsum2, add_zero]
  rw [Finset.sum_eq_single a]
  · rw [cone_sub, hp a, sub_zero, cone_vfX_self, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr (hy a)
    field_simp [hr.ne']
  · intro b _ hb
    rw [cone_sub, cone_vfX_of_ne hb, inner_zero_right]
  · intro h
    simp at h

lemma m4_inner_sub_vfY (β : κ → ConeAngle) {p y : RealConeModel κ ι}
    (hp : ∀ a, p.cone a = 0) (a : κ) (hy : y ∈ regularModel κ ι) :
    ⟪y - p, vfY β a y⟫_ℝ = 0 := by
  rw [inner_eq_cone_eucl]
  have hsum2 : (∑ x : ι, (y - p).eucl x * (vfY β a y).eucl x) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [eucl_vfY]
  rw [hsum2, add_zero]
  rw [Finset.sum_eq_single a]
  · rw [cone_sub, hp a, sub_zero, cone_vfY_self, real_inner_smul_right]
    have hin : ⟪y.cone a, Complex.I * y.cone a⟫_ℝ = 0 := by
      simpa [vfR] using inner_cone_rotJ_self a y
    rw [hin, mul_zero]
  · intro b _ hb
    rw [cone_sub, cone_vfY_of_ne β hb, inner_zero_right]
  · intro h
    simp at h

lemma m4_inner_sub_vfS {p y : RealConeModel κ ι} (i : ι) :
    ⟪y - p, vfS (κ := κ) i⟫_ℝ = y.eucl i - p.eucl i := by
  rw [inner_eq_cone_eucl]
  have hsum1 : (∑ a : κ, ⟪(y - p).cone a, (vfS (κ := κ) i).cone a⟫_ℝ) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [cone_vfS]
  rw [hsum1, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [eucl_vfS]
    simp
  · intro j _ hj
    rw [eucl_vfS]
    simp [hj]
  · intro h
    simp at h

/-- First frame derivatives of the radial cutoff. -/
lemma m4Cutoff_frameD_r (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (a : κ) :
    frameD β (.r a) (m4Cutoff ψ p R) y =
      (2 * deriv ψ (‖y - p‖ ^ 2 / R ^ 2) / R ^ 2) * ‖y.cone a‖ := by
  have hdiff : DifferentiableAt ℝ (m4Cutoff ψ p R) y :=
    (m4Cutoff_contDiff hψ p R).differentiable (by simp) y
  rw [frameD_eq_dirField_m5 β (.r a) hy hdiff]
  change fderiv ℝ (m4Cutoff ψ p R) y (vfX a y) = _
  rw [m4Cutoff_fderiv (hψ.differentiable (by simp)) p R y (vfX a y), m4_inner_sub_vfX hp a hy]

lemma m4Cutoff_frameD_theta (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (a : κ) :
    frameD β (.θ a) (m4Cutoff ψ p R) y = 0 := by
  have hdiff : DifferentiableAt ℝ (m4Cutoff ψ p R) y :=
    (m4Cutoff_contDiff hψ p R).differentiable (by simp) y
  rw [frameD_eq_dirField_m5 β (.θ a) hy hdiff]
  change fderiv ℝ (m4Cutoff ψ p R) y (vfY β a y) = 0
  rw [m4Cutoff_fderiv (hψ.differentiable (by simp)) p R y (vfY β a y), m4_inner_sub_vfY β hp a hy, mul_zero]

lemma m4Cutoff_frameD_s (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (i : ι) :
    frameD β (.s i) (m4Cutoff ψ p R) y =
      (2 * deriv ψ (‖y - p‖ ^ 2 / R ^ 2) / R ^ 2) * (y.eucl i - p.eucl i) := by
  have hdiff : DifferentiableAt ℝ (m4Cutoff ψ p R) y :=
    (m4Cutoff_contDiff hψ p R).differentiable (by simp) y
  rw [frameD_eq_dirField_m5 β (.s i) hy hdiff]
  change fderiv ℝ (m4Cutoff ψ p R) y (vfS (κ := κ) i) = _
  rw [m4Cutoff_fderiv (hψ.differentiable (by simp)) p R y (vfS i), m4_inner_sub_vfS i]

/-- The first-derivative coefficient `2 ψ'(‖y-p‖²/R²)/R²` of the radial cutoff. -/
noncomputable def m4Alpha (ψ : ℝ → ℝ) (p : RealConeModel κ ι) (R : ℝ)
    (y : RealConeModel κ ι) : ℝ :=
  2 * deriv ψ (‖y - p‖ ^ 2 / R ^ 2) / R ^ 2

lemma m4Alpha_eq_cutoff_deriv (ψ : ℝ → ℝ) (p : RealConeModel κ ι) (R : ℝ)
    (y : RealConeModel κ ι) :
    m4Alpha ψ p R y = (2 / R ^ 2) * m4Cutoff (deriv ψ) p R y := by
  unfold m4Alpha m4Cutoff
  ring

lemma m4Cutoff_frameD_r_eq_alpha (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (a : κ) :
    frameD β (.r a) (m4Cutoff ψ p R) y = m4Alpha ψ p R y * ‖y.cone a‖ := by
  simpa [m4Alpha] using m4Cutoff_frameD_r β hψ p R hp hy a

lemma m4Cutoff_frameD_s_eq_alpha (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (i : ι) :
    frameD β (.s i) (m4Cutoff ψ p R) y = m4Alpha ψ p R y * (y.eucl i - p.eucl i) := by
  simpa [m4Alpha] using m4Cutoff_frameD_s β hψ p R hp hy i

lemma m4Alpha_fderiv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (p : RealConeModel κ ι)
    (R : ℝ) (y v : RealConeModel κ ι) :
    fderiv ℝ (m4Alpha ψ p R) y v =
      (4 * deriv (deriv ψ) (‖y - p‖ ^ 2 / R ^ 2) / R ^ 4) * ⟪y - p, v⟫_ℝ := by
  have hderiv : ContDiff ℝ ∞ (deriv ψ) := by
    simpa using (contDiff_infty_iff_deriv.mp hψ).2
  have hfun : m4Alpha ψ p R = fun y => (2 / R ^ 2) * m4Cutoff (deriv ψ) p R y := by
    funext y
    exact m4Alpha_eq_cutoff_deriv ψ p R y
  rw [hfun]
  have hdiff : DifferentiableAt ℝ (m4Cutoff (deriv ψ) p R) y :=
    (m4Cutoff_contDiff hderiv p R).differentiable (by simp) y
  rw [fderiv_const_mul hdiff]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [m4Cutoff_fderiv (hderiv.differentiable (by simp)) p R y v]
  field_simp
  ring

lemma m4Alpha_abs_le {ψ : ℝ → ℝ} {B1 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1)
    (hR : 0 < R) (p : RealConeModel κ ι) (y : RealConeModel κ ι) :
    |m4Alpha ψ p R y| ≤ 2 * B1 / R ^ 2 := by
  unfold m4Alpha
  have hR2 : 0 < R ^ 2 := by positivity
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2), abs_of_pos hR2]
  have hd := hB1 (‖y - p‖ ^ 2 / R ^ 2)
  calc 2 * |deriv ψ (‖y - p‖ ^ 2 / R ^ 2)| / R ^ 2
      ≤ 2 * B1 / R ^ 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hR2.le

lemma m4Alpha_dir_norm_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B2 R : ℝ} (hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2) (hB2nn : 0 ≤ B2) (hR : 0 < R)
    (p : RealConeModel κ ι) (y : RealConeModel κ ι)
    (V : RealConeModel κ ι → RealConeModel κ ι) :
    |dir V (m4Alpha ψ p R) y| ≤ (4 * B2 / R ^ 4) * ‖y - p‖ * ‖V y‖ := by
  unfold dir
  rw [m4Alpha_fderiv hψ p R y (V y)]
  have hinner : |⟪y - p, V y⟫_ℝ| ≤ ‖y - p‖ * ‖V y‖ := abs_real_inner_le_norm _ _
  have hcoef : |4 * deriv (deriv ψ) (‖y - p‖ ^ 2 / R ^ 2) / R ^ 4| ≤ 4 * B2 / R ^ 4 := by
    have hR4 : 0 < R ^ 4 := by positivity
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), abs_of_pos hR4]
    have hd := hB2 (‖y - p‖ ^ 2 / R ^ 2)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hR4.le
  rw [abs_mul]
  calc |4 * deriv (deriv ψ) (‖y - p‖ ^ 2 / R ^ 2) / R ^ 4| * |⟪y - p, V y⟫_ℝ|
      ≤ (4 * B2 / R ^ 4) * (‖y - p‖ * ‖V y‖) := by
        have hcoefnn : 0 ≤ 4 * B2 / R ^ 4 := by
          exact div_nonneg (mul_nonneg (by norm_num) hB2nn) (by positivity)
        exact mul_le_mul hcoef hinner (abs_nonneg _) hcoefnn
    _ = (4 * B2 / R ^ 4) * ‖y - p‖ * ‖V y‖ := by ring

lemma m4Alpha_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (p : RealConeModel κ ι) (R : ℝ) :
    ContDiff ℝ ∞ (m4Alpha ψ p R) := by
  have hderiv : ContDiff ℝ ∞ (deriv ψ) := by
    simpa using (contDiff_infty_iff_deriv.mp hψ).2
  have hfun : m4Alpha ψ p R = fun y => (2 / R ^ 2) * m4Cutoff (deriv ψ) p R y := by
    funext y
    exact m4Alpha_eq_cutoff_deriv ψ p R y
  rw [hfun]
  exact contDiff_const.mul (m4Cutoff_contDiff hderiv p R)

lemma m4_deriv_zero_of_ge_quarter {ψ : ℝ → ℝ}
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4)) {u : ℝ} (hu : 1 / 4 ≤ u) :
    deriv ψ u = 0 := by
  apply deriv_of_notMem_tsupport
  intro hmem
  have := hsupp hmem
  linarith [this.2]

lemma m4Alpha_eventually_zero_of_gt {ψ : ℝ → ℝ}
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) {y : RealConeModel κ ι}
    (hy : R / 2 < ‖y - p‖) :
    m4Alpha ψ p R =ᶠ[𝓝 y] 0 := by
  have hu_gt : 1 / 4 < ‖y - p‖ ^ 2 / R ^ 2 := by
    have hR2pos : 0 < R ^ 2 := by positivity
    rw [lt_div_iff₀ hR2pos]
    have hsq : (R / 2) ^ 2 < ‖y - p‖ ^ 2 := by
      nlinarith [norm_nonneg (y - p), hy, hR]
    nlinarith
  have hcontu : ContinuousAt (fun z : RealConeModel κ ι => ‖z - p‖ ^ 2 / R ^ 2) y := by
    fun_prop
  filter_upwards [hcontu.eventually (Ioi_mem_nhds hu_gt)] with z hz
  unfold m4Alpha
  rw [m4_deriv_zero_of_ge_quarter hsupp hz.le]
  simp

/-- Uniform bound for the frame vector fields. -/
noncomputable def m4Kβ (β : κ → ConeAngle) : ℝ :=
  1 + ∑ a : κ, ((β a).beta)⁻¹

lemma m4Kβ_pos (β : κ → ConeAngle) : 0 < m4Kβ β := by
  unfold m4Kβ
  have hnonneg : 0 ≤ ∑ a : κ, ((β a).beta)⁻¹ :=
    Finset.sum_nonneg fun a _ => inv_nonneg.mpr (β a).pos.le
  linarith

lemma m4Kβ_ge_one (β : κ → ConeAngle) : 1 ≤ m4Kβ β := by
  unfold m4Kβ
  have hnonneg : 0 ≤ ∑ a : κ, ((β a).beta)⁻¹ :=
    Finset.sum_nonneg fun a _ => inv_nonneg.mpr (β a).pos.le
  linarith

lemma m4_norm_frameField_le (β : κ → ConeAngle) (k : ConeVar κ ι)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    ‖frameField_m5 β k y‖ ≤ m4Kβ β := by
  have hK1 : (1 : ℝ) ≤ m4Kβ β := m4Kβ_ge_one β
  have hKpos : 0 < m4Kβ β := m4Kβ_pos β
  cases k with
  | r a =>
      simp only [frameField_m5]
      rw [SwarmM2.norm_vfX (hy a)]
      exact hK1
  | θ a =>
      simp only [frameField_m5]
      rw [SwarmM2.norm_vfY β (hy a)]
      unfold m4Kβ
      have hterm : ((β a).beta)⁻¹ ≤ ∑ b : κ, ((β b).beta)⁻¹ :=
        Finset.single_le_sum (f := fun b : κ => ((β b).beta)⁻¹)
          (fun b _ => inv_nonneg.mpr (β b).pos.le) (Finset.mem_univ a)
      linarith
  | s i =>
      simp only [frameField_m5]
      rw [SwarmM2.norm_vfS]
      exact hK1

lemma m4_dir_norm_cone_le (β : κ → ConeAngle) (k : ConeVar κ ι) (b : κ)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |dir (frameField_m5 β k) (fun z : RealConeModel κ ι => ‖z.cone b‖) y| ≤ 1 := by
  cases k with
  | r a =>
      simp only [frameField_m5]
      by_cases hab : a = b
      · subst hab
        rw [dir_r_X a hy, abs_one]
      · have h0 : dir (vfX a) (fun z : RealConeModel κ ι => ‖z.cone b‖) y = 0 := by
          rw [dir_r_eq b hy, SwarmM2.cone_vfX_of_ne (a := a) (b := b) (Ne.symm hab)]
          simp
        rw [h0, abs_zero]
        norm_num
  | θ a =>
      simp only [frameField_m5]
      by_cases hab : a = b
      · subst hab
        rw [dir_r_Y β a hy, abs_zero]
        norm_num
      · have h0 : dir (vfY β a) (fun z : RealConeModel κ ι => ‖z.cone b‖) y = 0 := by
          rw [dir_r_eq b hy, SwarmM2.cone_vfY_of_ne β (a := a) (b := b) (Ne.symm hab)]
          simp
        rw [h0, abs_zero]
        norm_num
  | s i =>
      simp only [frameField_m5]
      rw [dir_r_S β b hy i, abs_zero]
      norm_num

lemma m4_abs_eucl_diff_le_norm (p y : RealConeModel κ ι) (i : ι) :
    |y.eucl i - p.eucl i| ≤ ‖y - p‖ := by
  have hsq := RealConeModel.norm_sq_eq (y - p)
  have hterm : (y - p).eucl i ^ 2 ≤ ‖y - p‖ ^ 2 := by
    rw [hsq]
    have hmem := Finset.mem_univ i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ (y - p).eucl j ^ 2 :=
      fun j _ => sq_nonneg _
    have hsum := Finset.single_le_sum (f := fun j : ι => (y - p).eucl j ^ 2) hnonneg hmem
    have hcone_nonneg : 0 ≤ ∑ a : κ, ‖(y - p).cone a‖ ^ 2 :=
      Finset.sum_nonneg fun a _ => sq_nonneg _
    linarith
  have h := abs_le_of_sq_le_sq hterm (norm_nonneg (y - p))
  rwa [eucl_sub] at h

lemma m4_dir_cone_norm_le_norm_sub (p y : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0)
    (b : κ) : ‖y.cone b‖ ≤ ‖y - p‖ := by
  have h := norm_cone_le (y - p) b
  simpa [cone_sub, hp b, sub_zero] using h

lemma m4_dir_alpha_mul_le (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B1 B2 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1) (hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2)
    (hB1nn : 0 ≤ B1) (hB2nn : 0 ≤ B2) (hR : 0 < R)
    (p : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hdist : ‖y - p‖ ≤ R / 2) (k : ConeVar κ ι)
    {g : RealConeModel κ ι → ℝ} (hgdiff : DifferentiableAt ℝ g y)
    (hgval : |g y| ≤ R / 2) (hdirg : |dir (frameField_m5 β k) g y| ≤ m4Kβ β) :
    |dir (frameField_m5 β k) (fun z => m4Alpha ψ p R z * g z) y| ≤
      (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
  have hαdiff : DifferentiableAt ℝ (m4Alpha ψ p R) y :=
    (m4Alpha_contDiff hψ p R).differentiable (by simp) y
  rw [SwarmM2.dir_mul hαdiff hgdiff]
  have hR2 : 0 < R ^ 2 := by positivity
  have hR4 : 0 < R ^ 4 := by positivity
  have hR0 : 0 ≤ R / 2 := by positivity
  have hα := m4Alpha_abs_le hB1 hR p y
  have hd1 := m4Alpha_dir_norm_bound hψ hB2 hB2nn hR p y (frameField_m5 β k)
  have hfield := m4_norm_frameField_le β k hy
  have hcoefnn : 0 ≤ 4 * B2 / R ^ 4 :=
    div_nonneg (mul_nonneg (by norm_num) hB2nn) hR4.le
  have hαnn : 0 ≤ 2 * B1 / R ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hB1nn) hR2.le
  have hinner : ‖y - p‖ * ‖frameField_m5 β k y‖ ≤ (R / 2) * m4Kβ β :=
    mul_le_mul hdist hfield (norm_nonneg _) hR0
  have hα1 : |m4Alpha ψ p R y| * |dir (frameField_m5 β k) g y| ≤
      (2 * B1 / R ^ 2) * m4Kβ β :=
    mul_le_mul hα hdirg (abs_nonneg _) hαnn
  have h2' : |g y| * |dir (frameField_m5 β k) (m4Alpha ψ p R) y| ≤
      (R / 2) * ((4 * B2 / R ^ 4) * ‖y - p‖ * ‖frameField_m5 β k y‖) :=
    mul_le_mul hgval hd1 (abs_nonneg _) hR0
  have hmid : (R / 2) * ((4 * B2 / R ^ 4) * ‖y - p‖ * ‖frameField_m5 β k y‖) ≤
      B2 * m4Kβ β / R ^ 2 := by
    have hstep : (R / 2) * ((4 * B2 / R ^ 4) * ‖y - p‖ * ‖frameField_m5 β k y‖) =
        ((R / 2) * (4 * B2 / R ^ 4)) * (‖y - p‖ * ‖frameField_m5 β k y‖) := by ring
    rw [hstep]
    have hle : ((R / 2) * (4 * B2 / R ^ 4)) * (‖y - p‖ * ‖frameField_m5 β k y‖) ≤
        ((R / 2) * (4 * B2 / R ^ 4)) * ((R / 2) * m4Kβ β) :=
      mul_le_mul_of_nonneg_left hinner (mul_nonneg hR0 hcoefnn)
    have heq : ((R / 2) * (4 * B2 / R ^ 4)) * ((R / 2) * m4Kβ β) =
        B2 * m4Kβ β / R ^ 2 := by
      field_simp
      ring
    exact hle.trans_eq heq
  calc |m4Alpha ψ p R y * dir (frameField_m5 β k) g y +
        g y * dir (frameField_m5 β k) (m4Alpha ψ p R) y|
      ≤ |m4Alpha ψ p R y * dir (frameField_m5 β k) g y| +
          |g y * dir (frameField_m5 β k) (m4Alpha ψ p R) y| := abs_add_le _ _
    _ = |m4Alpha ψ p R y| * |dir (frameField_m5 β k) g y| +
          |g y| * |dir (frameField_m5 β k) (m4Alpha ψ p R) y| := by
        rw [abs_mul, abs_mul]
    _ ≤ (2 * B1 / R ^ 2) * m4Kβ β +
          (R / 2) * ((4 * B2 / R ^ 4) * ‖y - p‖ * ‖frameField_m5 β k y‖) :=
        add_le_add hα1 h2'
    _ ≤ (2 * B1 / R ^ 2) * m4Kβ β + B2 * m4Kβ β / R ^ 2 := by
        linarith [hmid]
    _ = (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
        field_simp

lemma m4Cutoff_frameDir_theta_eventually_zero (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (a : κ) :
    (fun z => dir (frameField_m5 β (.θ a)) (m4Cutoff ψ p R) z) =ᶠ[𝓝 y] 0 := by
  filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
  have hdiff : DifferentiableAt ℝ (m4Cutoff ψ p R) z :=
    (m4Cutoff_contDiff hψ p R).differentiable (by simp) z
  rw [← frameD_eq_dirField_m5 β (.θ a) hz hdiff]
  exact m4Cutoff_frameD_theta β hψ p R hp hz a

lemma m4Cutoff_frameDir_r_eventually_eq (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (b : κ) :
    (fun z => dir (frameField_m5 β (.r b)) (m4Cutoff ψ p R) z) =ᶠ[𝓝 y]
      fun z => m4Alpha ψ p R z * ‖z.cone b‖ := by
  filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
  have hdiff : DifferentiableAt ℝ (m4Cutoff ψ p R) z :=
    (m4Cutoff_contDiff hψ p R).differentiable (by simp) z
  rw [← frameD_eq_dirField_m5 β (.r b) hz hdiff]
  exact m4Cutoff_frameD_r_eq_alpha β hψ p R hp hz b

lemma m4Cutoff_frameDir_s_eventually_eq (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (i : ι) :
    (fun z => dir (frameField_m5 β (.s i)) (m4Cutoff ψ p R) z) =ᶠ[𝓝 y]
      fun z => m4Alpha ψ p R z * (z.eucl i - p.eucl i) := by
  filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
  have hdiff : DifferentiableAt ℝ (m4Cutoff ψ p R) z :=
    (m4Cutoff_contDiff hψ p R).differentiable (by simp) z
  rw [← frameD_eq_dirField_m5 β (.s i) hz hdiff]
  exact m4Cutoff_frameD_s_eq_alpha β hψ p R hp hz i

lemma m4_differentiableAt_eucl (i : ι) (y : RealConeModel κ ι) :
    DifferentiableAt ℝ (fun z : RealConeModel κ ι => z.eucl i) y := by
  change DifferentiableAt ℝ (fun z : RealConeModel κ ι =>
    EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i) z) y
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i)).differentiableAt

lemma m4_dir_eucl_sub_const (β : κ → ConeAngle) (k : ConeVar κ ι) (p y : RealConeModel κ ι)
    (i : ι) :
    dir (frameField_m5 β k) (fun z : RealConeModel κ ι => z.eucl i - p.eucl i) y =
      (frameField_m5 β k y).eucl i := by
  unfold dir
  have hL : (fun z : RealConeModel κ ι => z.eucl i - p.eucl i) =
      fun z => (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i) z) - p.eucl i := rfl
  rw [hL]
  have hlin : HasFDerivAt
      (fun z : RealConeModel κ ι => EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i) z)
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i)).hasFDerivAt
  rw [(hlin.sub_const (p.eucl i)).fderiv]
  rfl

lemma m4_abs_eucl_field_le (β : κ → ConeAngle) (k : ConeVar κ ι)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (i : ι) :
    |(frameField_m5 β k y).eucl i| ≤ m4Kβ β := by
  have hcoord : |(frameField_m5 β k y).eucl i| ≤ ‖frameField_m5 β k y‖ := by
    have hsq := RealConeModel.norm_sq_eq (frameField_m5 β k y)
    have hterm : (frameField_m5 β k y).eucl i ^ 2 ≤ ‖frameField_m5 β k y‖ ^ 2 := by
      rw [hsq]
      have hsum := Finset.single_le_sum (f := fun j : ι => (frameField_m5 β k y).eucl j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hcone_nonneg : 0 ≤ ∑ a : κ, ‖(frameField_m5 β k y).cone a‖ ^ 2 :=
        Finset.sum_nonneg fun a _ => sq_nonneg _
      linarith
    exact abs_le_of_sq_le_sq hterm (norm_nonneg _)
  exact hcoord.trans (m4_norm_frameField_le β k hy)

lemma m4Cutoff_frameD_nested_r_le (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B1 B2 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1) (hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2)
    (hB1nn : 0 ≤ B1) (hB2nn : 0 ≤ B2) (hR : 0 < R)
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    (p : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (b : κ) (k : ConeVar κ ι) :
    |frameD β k (frameD β (.r b) (m4Cutoff ψ p R)) y| ≤
      (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
  have hη2 : ContDiffOn ℝ 2 (m4Cutoff ψ p R) (regularModel κ ι) :=
    (m4Cutoff_contDiff hψ p R).contDiffOn.of_le (by simp)
  rw [frameD_nested_eq_dir_m5 β k (.r b) hη2 hy]
  have hev := m4Cutoff_frameDir_r_eventually_eq β hψ p R hp hy b
  rw [SwarmM2.dir_congr_eventually (V := frameField_m5 β k) hev]
  by_cases hdist : ‖y - p‖ ≤ R / 2
  · have hgd : DifferentiableAt ℝ (fun z : RealConeModel κ ι => ‖z.cone b‖) y :=
      differentiableAt_r b hy
    have hgval : |‖y.cone b‖| ≤ R / 2 := by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact (m4_dir_cone_norm_le_norm_sub p y hp b).trans hdist
    have hdirg : |dir (frameField_m5 β k) (fun z : RealConeModel κ ι => ‖z.cone b‖) y| ≤
        m4Kβ β := (m4_dir_norm_cone_le β k b hy).trans (m4Kβ_ge_one β)
    exact m4_dir_alpha_mul_le β hψ hB1 hB2 hB1nn hB2nn hR p hp hy hdist k hgd hgval hdirg
  · have hgt : R / 2 < ‖y - p‖ := lt_of_not_ge hdist
    have hz := m4Alpha_eventually_zero_of_gt hsupp hR hgt
    have hevz : (fun z : RealConeModel κ ι => m4Alpha ψ p R z * ‖z.cone b‖) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hz] with z hz
      simp [hz]
    rw [SwarmM2.dir_congr_eventually (V := frameField_m5 β k) hevz, SwarmM2.dir_zero]
    have hCnn : 0 ≤ (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
      have hK : 0 ≤ m4Kβ β := (m4Kβ_pos β).le
      have hnum : 0 ≤ 2 * B1 + B2 := by linarith
      exact div_nonneg (mul_nonneg hnum hK) (by positivity)
    simpa using hCnn

lemma m4Cutoff_frameD_nested_s_le (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B1 B2 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1) (hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2)
    (hB1nn : 0 ≤ B1) (hB2nn : 0 ≤ B2) (hR : 0 < R)
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    (p : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (i : ι) (k : ConeVar κ ι) :
    |frameD β k (frameD β (.s i) (m4Cutoff ψ p R)) y| ≤
      (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
  have hη2 : ContDiffOn ℝ 2 (m4Cutoff ψ p R) (regularModel κ ι) :=
    (m4Cutoff_contDiff hψ p R).contDiffOn.of_le (by simp)
  rw [frameD_nested_eq_dir_m5 β k (.s i) hη2 hy]
  have hev := m4Cutoff_frameDir_s_eventually_eq β hψ p R hp hy i
  rw [SwarmM2.dir_congr_eventually (V := frameField_m5 β k) hev]
  by_cases hdist : ‖y - p‖ ≤ R / 2
  · have hgd : DifferentiableAt ℝ (fun z : RealConeModel κ ι => z.eucl i - p.eucl i) y :=
      (m4_differentiableAt_eucl i y).sub_const (p.eucl i)
    have hgval : |y.eucl i - p.eucl i| ≤ R / 2 :=
      (m4_abs_eucl_diff_le_norm p y i).trans hdist
    have hdirg : |dir (frameField_m5 β k) (fun z : RealConeModel κ ι => z.eucl i - p.eucl i) y| ≤
        m4Kβ β := by
      rw [m4_dir_eucl_sub_const β k p y i]
      exact m4_abs_eucl_field_le β k hy i
    exact m4_dir_alpha_mul_le β hψ hB1 hB2 hB1nn hB2nn hR p hp hy hdist k hgd hgval hdirg
  · have hgt : R / 2 < ‖y - p‖ := lt_of_not_ge hdist
    have hz := m4Alpha_eventually_zero_of_gt hsupp hR hgt
    have hevz : (fun z : RealConeModel κ ι => m4Alpha ψ p R z * (z.eucl i - p.eucl i)) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hz] with z hz
      simp [hz]
    rw [SwarmM2.dir_congr_eventually (V := frameField_m5 β k) hevz, SwarmM2.dir_zero]
    have hCnn : 0 ≤ (2 * B1 + B2) * m4Kβ β / R ^ 2 := by
      have hK : 0 ≤ m4Kβ β := (m4Kβ_pos β).le
      have hnum : 0 ≤ 2 * B1 + B2 := by linarith
      exact div_nonneg (mul_nonneg hnum hK) (by positivity)
    simpa using hCnn

lemma m4Cutoff_frameD_nested_theta_eq_zero (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : RealConeModel κ ι) (R : ℝ) (hp : ∀ a, p.cone a = 0)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (a : κ) (k : ConeVar κ ι) :
    frameD β k (frameD β (.θ a) (m4Cutoff ψ p R)) y = 0 := by
  have hη2 : ContDiffOn ℝ 2 (m4Cutoff ψ p R) (regularModel κ ι) :=
    (m4Cutoff_contDiff hψ p R).contDiffOn.of_le (by simp)
  rw [frameD_nested_eq_dir_m5 β k (.θ a) hη2 hy]
  have hev := m4Cutoff_frameDir_theta_eventually_zero β hψ p R hp hy a
  rw [SwarmM2.dir_congr_eventually (V := frameField_m5 β k) hev, SwarmM2.dir_zero]

lemma m4Cutoff_eval_le (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B1 B2 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1) (hB2 : ∀ u, |deriv (deriv ψ) u| ≤ B2)
    (hB1nn : 0 ≤ B1) (hB2nn : 0 ≤ B2) (hR : 0 < R)
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    (p : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (D : D2Op β ι) :
    |D.eval (m4Cutoff ψ p R) y| ≤ 2 * ((2 * B1 + B2) * m4Kβ β / R ^ 2) := by
  set C0 : ℝ := (2 * B1 + B2) * m4Kβ β / R ^ 2 with hC0
  have hK : 0 ≤ m4Kβ β := (m4Kβ_pos β).le
  have hnum : 0 ≤ 2 * B1 + B2 := by linarith
  have hC0nn : 0 ≤ C0 := by
    rw [hC0]; exact div_nonneg (mul_nonneg hnum hK) (by positivity)
  have hη2 : ContDiffOn ℝ 2 (m4Cutoff ψ p R) (regularModel κ ι) :=
    (m4Cutoff_contDiff hψ p R).contDiffOn.of_le (by simp)
  have hbase : ∀ k l : ConeVar κ ι,
      |frameD β k (frameD β l (m4Cutoff ψ p R)) y| ≤ C0 := by
    intro k l
    cases l with
    | r b => exact m4Cutoff_frameD_nested_r_le β hψ hB1 hB2 hB1nn hB2nn hR hsupp p hp hy b k
    | s i => exact m4Cutoff_frameD_nested_s_le β hψ hB1 hB2 hB1nn hB2nn hR hsupp p hp hy i k
    | θ a =>
        rw [m4Cutoff_frameD_nested_theta_eq_zero β hψ p R hp hy a k, abs_zero]
        exact hC0nn
  have hαle : |m4Alpha ψ p R y| ≤ C0 := by
    have hα := m4Alpha_abs_le hB1 hR p y
    have hK1 := m4Kβ_ge_one β
    have hR2 : 0 < R ^ 2 := by positivity
    have hnum2 : 2 * B1 ≤ (2 * B1 + B2) * m4Kβ β := by
      have := mul_le_mul_of_nonneg_left hK1 (by linarith : 0 ≤ 2 * B1 + B2)
      linarith
    calc |m4Alpha ψ p R y| ≤ 2 * B1 / R ^ 2 := hα
      _ ≤ ((2 * B1 + B2) * m4Kβ β) / R ^ 2 := div_le_div_of_nonneg_right hnum2 hR2.le
      _ = C0 := by rw [hC0]
  have hβle : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  cases D with
  | ss i j =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.1 i j]
    exact (hbase (.s i) (.s j)).trans (by linarith)
  | rs a i =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.1 a i]
    exact (hbase (.r a) (.s i)).trans (by linarith)
  | θs a i =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.1 a i]
    have hβ1 : (β a).beta ≤ 1 := hβle a
    calc |(β a).beta * frameD β (.θ a) (frameD β (.s i) (m4Cutoff ψ p R)) y|
        = |(β a).beta| * |frameD β (.θ a) (frameD β (.s i) (m4Cutoff ψ p R)) y| := by
          rw [abs_mul]
      _ ≤ 1 * C0 := by
          exact mul_le_mul (by rw [abs_of_pos (β a).pos]; exact hβ1) (hbase (.θ a) (.s i))
            (abs_nonneg _) (by norm_num)
      _ = C0 := one_mul _
      _ ≤ 2 * C0 := by linarith
  | rr a b hab =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.1 a b hab]
    exact (hbase (.r a) (.r b)).trans (by linarith)
  | θθ a b hab =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.2.1 a b hab]
    have hβa := hβle a
    have hβb := hβle b
    have hprod : |(β a).beta * (β b).beta| ≤ 1 := by
      rw [abs_of_pos (mul_pos (β a).pos (β b).pos)]
      exact mul_le_one₀ hβa (β b).pos.le hβb
    calc |(β a).beta * (β b).beta *
          frameD β (.θ a) (frameD β (.θ b) (m4Cutoff ψ p R)) y|
        = |(β a).beta * (β b).beta| *
          |frameD β (.θ a) (frameD β (.θ b) (m4Cutoff ψ p R)) y| := by rw [abs_mul]
      _ ≤ 1 * C0 := by
          exact mul_le_mul hprod (hbase (.θ a) (.θ b)) (abs_nonneg _) (by norm_num)
      _ = C0 := one_mul _
      _ ≤ 2 * C0 := by linarith
  | rθ a b hab =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.2.2.1 a b hab]
    have hβ1 : (β b).beta ≤ 1 := hβle b
    calc |(β b).beta * frameD β (.r a) (frameD β (.θ b) (m4Cutoff ψ p R)) y|
        = |(β b).beta| * |frameD β (.r a) (frameD β (.θ b) (m4Cutoff ψ p R)) y| := by
          rw [abs_mul]
      _ ≤ 1 * C0 := by
          exact mul_le_mul (by rw [abs_of_pos (β b).pos]; exact hβ1) (hbase (.r a) (.θ b))
            (abs_nonneg _) (by norm_num)
      _ = C0 := one_mul _
      _ ≤ 2 * C0 := by linarith
  | lap a =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.2.2.2.1 a]
    have h1 := hbase (.r a) (.r a)
    have h2 := m4Cutoff_frameD_r_eq_alpha β hψ p R hp hy a
    have h3zero : frameD β (.θ a) (frameD β (.θ a) (m4Cutoff ψ p R)) y = 0 :=
      m4Cutoff_frameD_nested_theta_eq_zero β hψ p R hp hy a (.θ a)
    have hr : 0 < ‖y.cone a‖ := norm_pos_iff.mpr (hy a)
    have hmid : ‖y.cone a‖⁻¹ * frameD β (.r a) (m4Cutoff ψ p R) y = m4Alpha ψ p R y := by
      rw [h2]; field_simp [hr.ne']
    have hsum : |frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y +
          ‖y.cone a‖⁻¹ * frameD β (.r a) (m4Cutoff ψ p R) y +
          frameD β (.θ a) (frameD β (.θ a) (m4Cutoff ψ p R)) y| ≤
        |frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y| +
        |m4Alpha ψ p R y| := by
      have ht1 := abs_add_le
        (frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y +
          ‖y.cone a‖⁻¹ * frameD β (.r a) (m4Cutoff ψ p R) y)
        (frameD β (.θ a) (frameD β (.θ a) (m4Cutoff ψ p R)) y)
      have ht2 := abs_add_le
        (frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y)
        (‖y.cone a‖⁻¹ * frameD β (.r a) (m4Cutoff ψ p R) y)
      rw [h3zero, add_zero]
      calc |frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y +
            ‖y.cone a‖⁻¹ * frameD β (.r a) (m4Cutoff ψ p R) y|
          ≤ |frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y| +
              |‖y.cone a‖⁻¹ * frameD β (.r a) (m4Cutoff ψ p R) y| := ht2
        _ = |frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y| +
              |m4Alpha ψ p R y| := by rw [hmid]
    have hlap : |frameD β (.r a) (frameD β (.r a) (m4Cutoff ψ p R)) y| +
        |m4Alpha ψ p R y| ≤ 2 * C0 := by
      linarith [h1, hαle]
    exact hsum.trans hlap
  | rrPure a ha =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.2.2.2.2.1 a ha]
    exact (hbase (.r a) (.r a)).trans (by linarith)
  | θθPure a ha =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.2.2.2.2.2.1 a ha]
    have hβ1 := hβle a
    have hβsq : |(β a).beta ^ 2| ≤ 1 := by
      rw [abs_of_pos (sq_pos_of_pos (β a).pos)]
      exact pow_le_one₀ (β a).pos.le hβ1
    calc |(β a).beta ^ 2 *
          frameD β (.θ a) (frameD β (.θ a) (m4Cutoff ψ p R)) y|
        = |(β a).beta ^ 2| *
          |frameD β (.θ a) (frameD β (.θ a) (m4Cutoff ψ p R)) y| := by rw [abs_mul]
      _ ≤ 1 * C0 := by
          exact mul_le_mul hβsq (hbase (.θ a) (.θ a)) (abs_nonneg _) (by norm_num)
      _ = C0 := one_mul _
      _ ≤ 2 * C0 := by linarith
  | rθPure a ha =>
    rw [eval_eq_frameD_m5 β hη2 hy |>.2.2.2.2.2.2.2.2.2 a ha]
    have h1 : frameD β (.r a) (frameD β (.θ a) (m4Cutoff ψ p R)) y = 0 :=
      m4Cutoff_frameD_nested_theta_eq_zero β hψ p R hp hy a (.r a)
    have h2 : frameD β (.θ a) (m4Cutoff ψ p R) y = 0 :=
      m4Cutoff_frameD_theta β hψ p R hp hy a
    rw [h1, h2, mul_zero, add_zero, mul_zero, abs_zero]
    linarith

lemma m4Cutoff_abs_le_one {ψ : ℝ → ℝ} (h0 : ∀ u, 0 ≤ ψ u) (h1 : ∀ u, ψ u ≤ 1)
    (p : RealConeModel κ ι) (R : ℝ) (y : RealConeModel κ ι) :
    |m4Cutoff ψ p R y| ≤ 1 := by
  unfold m4Cutoff
  rw [abs_of_nonneg (h0 _)]
  exact h1 _

lemma m4Cutoff_frameD_first_le (β : κ → ConeAngle) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B1 R : ℝ} (hB1 : ∀ u, |deriv ψ u| ≤ B1) (hB1nn : 0 ≤ B1) (hR : 0 < R)
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1 : ℝ) (1 / 4))
    (p : RealConeModel κ ι) (hp : ∀ a, p.cone a = 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (k : ConeVar κ ι) :
    |frameD β k (m4Cutoff ψ p R) y| ≤ B1 / R := by
  have hα := m4Alpha_abs_le hB1 hR p y
  have hαnn : 0 ≤ 2 * B1 / R ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hB1nn) (by positivity)
  have hval : B1 / R * 1 = B1 / R := mul_one _
  have hr_le : ∀ b : κ, |‖y.cone b‖| ≤ R / 2 ∨ frameD β (.r b) (m4Cutoff ψ p R) y = 0 := by
    intro b
    by_cases hdist : ‖y - p‖ ≤ R / 2
    · left
      rw [abs_of_nonneg (norm_nonneg _)]
      exact (m4_dir_cone_norm_le_norm_sub p y hp b).trans hdist
    · right
      have hgt : R / 2 < ‖y - p‖ := lt_of_not_ge hdist
      have hu_gt : 1 / 4 < ‖y - p‖ ^ 2 / R ^ 2 := by
        have hR2pos : 0 < R ^ 2 := by positivity
        rw [lt_div_iff₀ hR2pos]
        have hsq : (R / 2) ^ 2 < ‖y - p‖ ^ 2 := by
          nlinarith [norm_nonneg (y - p), hgt, hR]
        nlinarith
      rw [m4Cutoff_frameD_r_eq_alpha β hψ p R hp hy b]
      have hz : m4Alpha ψ p R y = 0 := by
        unfold m4Alpha
        rw [m4_deriv_zero_of_ge_quarter hsupp hu_gt.le]
        simp
      rw [hz, zero_mul]
  have hs_le : ∀ i : ι, |(y.eucl i - p.eucl i)| ≤ R / 2 ∨
      frameD β (.s i) (m4Cutoff ψ p R) y = 0 := by
    intro i
    by_cases hdist : ‖y - p‖ ≤ R / 2
    · left
      exact (m4_abs_eucl_diff_le_norm p y i).trans hdist
    · right
      have hgt : R / 2 < ‖y - p‖ := lt_of_not_ge hdist
      have hu_gt : 1 / 4 < ‖y - p‖ ^ 2 / R ^ 2 := by
        have hR2pos : 0 < R ^ 2 := by positivity
        rw [lt_div_iff₀ hR2pos]
        have hsq : (R / 2) ^ 2 < ‖y - p‖ ^ 2 := by
          nlinarith [norm_nonneg (y - p), hgt, hR]
        nlinarith
      rw [m4Cutoff_frameD_s_eq_alpha β hψ p R hp hy i]
      have hz : m4Alpha ψ p R y = 0 := by
        unfold m4Alpha
        rw [m4_deriv_zero_of_ge_quarter hsupp hu_gt.le]
        simp
      rw [hz, zero_mul]
  cases k with
  | r b =>
      rw [m4Cutoff_frameD_r_eq_alpha β hψ p R hp hy b]
      rcases hr_le b with hv | hv
      · rw [abs_mul]
        calc |m4Alpha ψ p R y| * |‖y.cone b‖|
            ≤ (2 * B1 / R ^ 2) * (R / 2) :=
              mul_le_mul hα hv (abs_nonneg _) hαnn
          _ = B1 / R := by field_simp
      · rw [← m4Cutoff_frameD_r_eq_alpha β hψ p R hp hy b, hv, abs_zero]
        exact div_nonneg hB1nn hR.le
  | θ a =>
      rw [m4Cutoff_frameD_theta β hψ p R hp hy a, abs_zero]
      exact div_nonneg hB1nn hR.le
  | s i =>
      rw [m4Cutoff_frameD_s_eq_alpha β hψ p R hp hy i]
      rcases hs_le i with hv | hv
      · rw [abs_mul]
        calc |m4Alpha ψ p R y| * |y.eucl i - p.eucl i|
            ≤ (2 * B1 / R ^ 2) * (R / 2) :=
              mul_le_mul hα hv (abs_nonneg _) hαnn
          _ = B1 / R := by field_simp
      · rw [← m4Cutoff_frameD_s_eq_alpha β hψ p R hp hy i, hv, abs_zero]
        exact div_nonneg hB1nn hR.le

lemma m4_frameD_first_le (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU2 : ContDiffOn ℝ 2 U (regularModel κ ι)) {M1 : ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hU1 : ‖fderiv ℝ U y‖ ≤ M1) (k : ConeVar κ ι) :
    |frameD β k U y| ≤ m4Kβ β * M1 := by
  have hdiff : DifferentiableAt ℝ U y :=
    (hU2.contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
  rw [frameD_eq_dirField_m5 β k hy hdiff]
  change |fderiv ℝ U y (frameField_m5 β k y)| ≤ m4Kβ β * M1
  have h1 : |fderiv ℝ U y (frameField_m5 β k y)| ≤
      ‖fderiv ℝ U y‖ * ‖frameField_m5 β k y‖ := by
    simpa [Real.norm_eq_abs] using (fderiv ℝ U y).le_opNorm (frameField_m5 β k y)
  have hfield := m4_norm_frameField_le β k hy
  have hM1nn : 0 ≤ M1 := (norm_nonneg _).trans hU1
  have h2 := mul_le_mul hU1 hfield (norm_nonneg _) hM1nn
  calc |fderiv ℝ U y (frameField_m5 β k y)|
      ≤ ‖fderiv ℝ U y‖ * ‖frameField_m5 β k y‖ := h1
    _ ≤ M1 * m4Kβ β := h2
    _ = m4Kβ β * M1 := by ring

lemma m4_frameD_mul (β : κ → ConeAngle) {η U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hη : DifferentiableAt ℝ η y)
    (hU : DifferentiableAt ℝ U y) (k : ConeVar κ ι) :
    frameD β k (fun z => η z * U z) y =
      η y * frameD β k U y + U y * frameD β k η y := by
  have hdiff : DifferentiableAt ℝ (fun z => η z * U z) y := hη.mul hU
  rw [frameD_eq_dirField_m5 β k hy hdiff]
  change dir (frameField_m5 β k) (fun z => η z * U z) y = _
  rw [SwarmM2.dir_mul hη hU]
  have hη' : frameD β k η y = dir (frameField_m5 β k) η y := by
    rw [frameD_eq_dirField_m5 β k hy hη]
  have hU' : frameD β k U y = dir (frameField_m5 β k) U y := by
    rw [frameD_eq_dirField_m5 β k hy hU]
  rw [hη', hU']

lemma m4_frameD_frameD_mul (β : κ → ConeAngle) {η U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hη : ContDiffOn ℝ 2 η (regularModel κ ι)) (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (k l : ConeVar κ ι) :
    frameD β k (frameD β l (fun z => η z * U z)) y =
      η y * frameD β k (frameD β l U) y +
      frameD β l U y * frameD β k η y +
      U y * frameD β k (frameD β l η) y +
      frameD β l η y * frameD β k U y := by
  have hηU : ContDiffOn ℝ 2 (fun z => η z * U z) (regularModel κ ι) := hη.mul hU
  rw [frameD_nested_eq_dir_m5 β k l hηU hy]
  have hηd : ∀ z ∈ regularModel κ ι, DifferentiableAt ℝ η z := fun z hz =>
    (hη.contDiffAt (isOpen_regularModel.mem_nhds hz)).differentiableAt (by norm_num)
  have hUd : ∀ z ∈ regularModel κ ι, DifferentiableAt ℝ U z := fun z hz =>
    (hU.contDiffAt (isOpen_regularModel.mem_nhds hz)).differentiableAt (by norm_num)
  have hev : (fun z => dir (frameField_m5 β l) (fun z => η z * U z) z) =ᶠ[𝓝 y]
      fun z => η z * dir (frameField_m5 β l) U z +
        U z * dir (frameField_m5 β l) η z := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    exact SwarmM2.dir_mul (hηd z hz) (hUd z hz)
  rw [SwarmM2.dir_congr_eventually (V := frameField_m5 β k) hev]
  have hηy := hηd y hy
  have hUy := hUd y hy
  have hdirlU : DifferentiableAt ℝ (fun z => dir (frameField_m5 β l) U z) y := by
    have h := differentiableAt_frameDirFun_m5 β l hU hy
    have hfun : frameDirFun_m5 β l U = fun z => dir (frameField_m5 β l) U z := by
      funext z; exact frameDirFun_eq_dir_m5 β l U z
    rwa [hfun] at h
  have hdirlη : DifferentiableAt ℝ (fun z => dir (frameField_m5 β l) η z) y := by
    have h := differentiableAt_frameDirFun_m5 β l hη hy
    have hfun : frameDirFun_m5 β l η = fun z => dir (frameField_m5 β l) η z := by
      funext z; exact frameDirFun_eq_dir_m5 β l η z
    rwa [hfun] at h
  rw [SwarmM2.dir_add (V := frameField_m5 β k)
    (f := fun z => η z * dir (frameField_m5 β l) U z)
    (g := fun z => U z * dir (frameField_m5 β l) η z)
    (hηy.mul hdirlU) (hUy.mul hdirlη)]
  rw [SwarmM2.dir_mul (V := frameField_m5 β k) (f := η)
    (g := fun z => dir (frameField_m5 β l) U z) hηy hdirlU]
  rw [SwarmM2.dir_mul (V := frameField_m5 β k) (f := U)
    (g := fun z => dir (frameField_m5 β l) η z) hUy hdirlη]
  have hUU : dir (frameField_m5 β k) (dir (frameField_m5 β l) U) y =
      frameD β k (frameD β l U) y := (frameD_nested_eq_dir_m5 β k l hU hy).symm
  have hηη : dir (frameField_m5 β k) (dir (frameField_m5 β l) η) y =
      frameD β k (frameD β l η) y := (frameD_nested_eq_dir_m5 β k l hη hy).symm
  have hUl : dir (frameField_m5 β l) U y = frameD β l U y :=
    (frameD_eq_dirField_m5 β l hy hUy).symm
  have hηl : dir (frameField_m5 β l) η y = frameD β l η y :=
    (frameD_eq_dirField_m5 β l hy hηy).symm
  have hUk : dir (frameField_m5 β k) U y = frameD β k U y :=
    (frameD_eq_dirField_m5 β k hy hUy).symm
  have hηk : dir (frameField_m5 β k) η y = frameD β k η y :=
    (frameD_eq_dirField_m5 β k hy hηy).symm
  rw [hUU, hηη, hUl, hηl, hUk, hηk]
  ring

lemma m4_four_abs_le {A B C D M2 X Y : ℝ}
    (hA : |A| ≤ M2) (hB : |B| ≤ X) (hC : |C| ≤ Y) (hD : |D| ≤ X)
    (hM2nn : 0 ≤ M2) (hXnn : 0 ≤ X) (hYnn : 0 ≤ Y) :
    |A + B + C + D| ≤ M2 + Y + 2 * X := by
  have hABC := abs_add_le (A + B + C) D
  have hAB := abs_add_le (A + B) C
  have hA' := abs_add_le A B
  linarith [hABC, hAB, hA', hA, hB, hC, hD]

lemma m4_nested_coeff_bound (β : κ → ConeAngle) {E U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hE2 : ContDiffOn ℝ 2 E (regularModel κ ι))
    (hU2 : ContDiffOn ℝ 2 U (regularModel κ ι))
    (k l : ConeVar κ ι) (c : ℝ) (hc : |c| ≤ 1)
    {M0 M1 M2 C0 D1 : ℝ} (hM0nn : 0 ≤ M0) (hM1nn : 0 ≤ M1) (hM2nn : 0 ≤ M2)
    (hC0nn : 0 ≤ C0) (hD1nn : 0 ≤ D1)
    (hE0 : |E y| ≤ 1) (hU0 : |U y| ≤ M0) (hU1 : ‖fderiv ℝ U y‖ ≤ M1)
    (hE1 : ∀ k : ConeVar κ ι, |frameD β k E y| ≤ D1)
    (hHU : |c * frameD β k (frameD β l U) y| ≤ M2)
    (hHE : |frameD β k (frameD β l E) y| ≤ C0) :
    |c * frameD β k (frameD β l (fun z => E z * U z)) y| ≤
      M2 + C0 * M0 + 2 * D1 * (m4Kβ β * M1) := by
  have hmul := m4_frameD_frameD_mul β hy hE2 hU2 k l
  have hEq : c * frameD β k (frameD β l (fun z => E z * U z)) y =
      E y * (c * frameD β k (frameD β l U) y) +
      (c * frameD β l U y) * frameD β k E y +
      (c * U y) * frameD β k (frameD β l E) y +
      (c * frameD β l E y) * frameD β k U y := by
    rw [hmul]
    ring
  rw [hEq]
  have hU1b := m4_frameD_first_le β hU2 hy hU1 l
  have hUk := m4_frameD_first_le β hU2 hy hU1 k
  have h1 : |E y * (c * frameD β k (frameD β l U) y)| ≤ M2 := by
    rw [abs_mul]
    have := mul_le_mul hE0 hHU (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simpa using this
  have h2 : |(c * frameD β l U y) * frameD β k E y| ≤ D1 * (m4Kβ β * M1) := by
    rw [abs_mul, abs_mul]
    have hcU : |c| * |frameD β l U y| ≤ m4Kβ β * M1 := by
      have := mul_le_mul hc hU1b (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      simpa using this
    have hE1k := hE1 k
    rw [mul_comm D1 (m4Kβ β * M1)]
    exact mul_le_mul hcU hE1k (abs_nonneg _) (mul_nonneg (m4Kβ_pos β).le hM1nn)
  have h3 : |(c * U y) * frameD β k (frameD β l E) y| ≤ C0 * M0 := by
    rw [abs_mul, abs_mul]
    have hcU : |c| * |U y| ≤ M0 := by
      have := mul_le_mul hc hU0 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      simpa using this
    rw [mul_comm C0 M0]
    exact mul_le_mul hcU hHE (abs_nonneg _) hM0nn
  have h4 : |(c * frameD β l E y) * frameD β k U y| ≤ D1 * (m4Kβ β * M1) := by
    rw [abs_mul, abs_mul]
    have hcE : |c| * |frameD β l E y| ≤ D1 := by
      have := mul_le_mul hc (hE1 l) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      simpa using this
    exact mul_le_mul hcE hUk (abs_nonneg _) hD1nn
  have hfin := m4_four_abs_le h1 h2 h3 h4 hM2nn
    (mul_nonneg hD1nn (mul_nonneg (m4Kβ_pos β).le hM1nn))
    (mul_nonneg hC0nn hM0nn)
  simpa [mul_assoc] using hfin

end ConicalKahler.Sobolev

-- ===== M2IBP =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M2VertexLimit

open RealConeModel
open ConicalKahler.Sobolev

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The divergence coefficient of the frame field `E_k`. -/
noncomputable def divFrame (β : κ → ConeAngle) (k : ConeVar κ ι)
    (y : RealConeModel κ ι) : ℝ :=
  match k with
  | .r a => ‖y.cone a‖⁻¹
  | .θ _ => 0
  | .s _ => 0

/-- Formal adjoint of a single frame derivative with respect to Lebesgue measure:
`frameD k ψ + div(E_k) ψ`. -/
noncomputable def adjFrame (β : κ → ConeAngle) (k : ConeVar κ ι)
    (ψ : RealConeModel κ ι → ℝ) : RealConeModel κ ι → ℝ :=
  fun y => frameD β k ψ y + divFrame β k y * ψ y

lemma frameD_zero (β : κ → ConeAngle) (k : ConeVar κ ι) :
    frameD β k (0 : RealConeModel κ ι → ℝ) = 0 := by
  funext y
  cases k <;> simp [frameD, pd]

@[simp] lemma frameD_zero_apply (β : κ → ConeAngle) (k : ConeVar κ ι)
    (y : RealConeModel κ ι) :
    frameD β k (0 : RealConeModel κ ι → ℝ) y = 0 :=
  congrFun (frameD_zero β k) y

lemma frameD_ite (β : κ → ConeAngle) (k : ConeVar κ ι) (P : Prop) [Decidable P]
    (ψ : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    frameD β k (if P then ψ else (0 : RealConeModel κ ι → ℝ)) y =
      if P then frameD β k ψ y else 0 := by
  split_ifs with h
  · rfl
  · exact congrFun (frameD_zero β k) y

@[simp] lemma coneVar_r_ne_theta (a b : κ) : (ConeVar.r a : ConeVar κ ι) ≠ .θ b := by
  intro h; cases h
@[simp] lemma coneVar_theta_ne_r (a b : κ) : (ConeVar.θ a : ConeVar κ ι) ≠ .r b := by
  intro h; cases h
@[simp] lemma coneVar_r_ne_s (a : κ) (i : ι) : (ConeVar.r a : ConeVar κ ι) ≠ .s i := by
  intro h; cases h
@[simp] lemma coneVar_s_ne_r (a : κ) (i : ι) : (ConeVar.s i : ConeVar κ ι) ≠ .r a := by
  intro h; cases h
@[simp] lemma coneVar_theta_ne_s (a : κ) (i : ι) : (ConeVar.θ a : ConeVar κ ι) ≠ .s i := by
  intro h; cases h
@[simp] lemma coneVar_s_ne_theta (a : κ) (i : ι) : (ConeVar.s i : ConeVar κ ι) ≠ .θ a := by
  intro h; cases h

lemma frameDiv_single (β : κ → ConeAngle) (k : ConeVar κ ι)
    (ψ : RealConeModel κ ι → ℝ) :
    frameDiv β (fun j => if j = k then ψ else 0) = adjFrame β k ψ := by
  funext y
  cases k <;> simp [frameDiv, adjFrame, divFrame, frameD_ite, Finset.sum_ite_eq', ite_apply, Finset.sum_add_distrib]


lemma contDiffOn_divFrame (β : κ → ConeAngle) (k : ConeVar κ ι) :
    ContDiffOn ℝ ∞ (divFrame β k) (regularModel κ ι) := by
  cases k with
  | r a =>
      change ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => (‖y.cone a‖)⁻¹) (regularModel κ ι)
      have h1 : ContDiff ℝ ∞ (fun y : RealConeModel κ ι => (coneProj (ι := ι) a) y) :=
        (coneProj (ι := ι) a).contDiff
      have hnorm : ContDiffOn ℝ ∞ (fun y : RealConeModel κ ι => ‖y.cone a‖)
          (regularModel κ ι) :=
        ContDiffOn.norm ℝ h1.contDiffOn (fun y hy => by simpa using hy a)
      simpa [Pi.inv_def] using
        hnorm.inv (fun y hy => norm_ne_zero_iff.mpr (hy a))
  | θ a =>
      change ContDiffOn ℝ ∞ (fun _ : RealConeModel κ ι => (0 : ℝ)) (regularModel κ ι)
      exact contDiffOn_const
  | s i =>
      change ContDiffOn ℝ ∞ (fun _ : RealConeModel κ ι => (0 : ℝ)) (regularModel κ ι)
      exact contDiffOn_const

lemma frameD_eq_zero_of_notMem_tsupport (β : κ → ConeAngle) (k : ConeVar κ ι)
    {ψ : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∉ tsupport ψ) : frameD β k ψ y = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hy
  exact BochnerFn.frameD_eq_zero_of_eventuallyEq (β := β) (v := ψ) hy k

lemma adjFrame_eq_zero_of_notMem_tsupport (β : κ → ConeAngle) (k : ConeVar κ ι)
    {ψ : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∉ tsupport ψ) : adjFrame β k ψ y = 0 := by
  have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
  simp [adjFrame, frameD_eq_zero_of_notMem_tsupport β k hy, hψy]

lemma frameD_mul_comm (β : κ → ConeAngle) {η U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hη : DifferentiableAt ℝ η y) (hU : DifferentiableAt ℝ U y)
    (k : ConeVar κ ι) :
    frameD β k (fun z => η z * U z) y =
      η y * frameD β k U y + U y * frameD β k η y :=
  m4_frameD_mul β hy hη hU k

/-- Integration by parts for a single frame derivative, against a smooth compactly supported
test function supported in the regular part. -/
lemma integral_frameD_mul_eq_neg (β : κ → ConeAngle) (k : ConeVar κ ι)
    {U ψ : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 1 U (regularModel κ ι))
    (hUframe : ContinuousOn (frameD β k U) (regularModel κ ι))
    (hψ : ContDiffOn ℝ 1 ψ (regularModel κ ι))
    (hψs : HasCompactSupport ψ)
    (hψreg : tsupport ψ ⊆ regularModel κ ι) :
    ∫ y, frameD β k U y * ψ y = - ∫ y, U y * adjFrame β k ψ y := by
  classical
  have hU_diff : ∀ y ∈ regularModel κ ι, DifferentiableAt ℝ U y := fun y hy =>
    (hU.contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
  have hψ_diff : ∀ y ∈ regularModel κ ι, DifferentiableAt ℝ ψ y := fun y hy =>
    (hψ.contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
  let F1 : RealConeModel κ ι → ℝ := fun y => ψ y * frameD β k U y
  let F2 : RealConeModel κ ι → ℝ := fun y => U y * adjFrame β k ψ y
  -- continuity on the regular part
  have hframe_cont : ContinuousOn (frameD β k U) (regularModel κ ι) := hUframe
  have hadj_cont : ContinuousOn (adjFrame β k ψ) (regularModel κ ι) := by
    have h1 : ContinuousOn (frameD β k ψ) (regularModel κ ι) := by
      have h := contDiffOn_frameD (β := β) (k := k) (n := 0) (v := ψ) hψ
      simpa using h.continuousOn
    have h2 : ContinuousOn (fun y => divFrame β k y * ψ y) (regularModel κ ι) :=
      ((contDiffOn_divFrame β k).continuousOn).mul hψ.continuousOn
    exact h1.add h2
  have hF1_cont : ContinuousOn F1 (regularModel κ ι) :=
    hψ.continuousOn.mul hframe_cont
  have hF2_cont : ContinuousOn F2 (regularModel κ ι) :=
    hU.continuousOn.mul hadj_cont
  -- compact support of the auxiliary functions
  have hF1_zero : ∀ y, y ∉ tsupport ψ → F1 y = 0 := by
    intro y hy
    have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [F1, hψy]
  have hF2_zero : ∀ y, y ∉ tsupport ψ → F2 y = 0 := by
    intro y hy
    simp [F2, adjFrame_eq_zero_of_notMem_tsupport β k hy]
  -- bounds
  obtain ⟨B1, hB1⟩ := hψs.isCompact.exists_bound_of_continuousOn (hF1_cont.mono hψreg)
  obtain ⟨B2, hB2⟩ := hψs.isCompact.exists_bound_of_continuousOn (hF2_cont.mono hψreg)
  have hF1_bound : ∃ M : ℝ, ∀ y ∈ regularModel κ ι, |F1 y| ≤ M := by
    refine ⟨max B1 0, fun y hy => ?_⟩
    by_cases hyt : y ∈ tsupport ψ
    · have h := hB1 y hyt
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    · rw [hF1_zero y hyt, abs_zero]
      exact le_max_right _ _
  have hF2_bound : ∃ M : ℝ, ∀ y ∈ regularModel κ ι, |F2 y| ≤ M := by
    refine ⟨max B2 0, fun y hy => ?_⟩
    by_cases hyt : y ∈ tsupport ψ
    · have h := hB2 y hyt
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    · rw [hF2_zero y hyt, abs_zero]
      exact le_max_right _ _
  -- decay at infinity
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : RealConeModel κ ι)).1
    hψs.isCompact.isBounded
  have hout : ∀ y : RealConeModel κ ι, r < ‖y‖ → y ∉ tsupport ψ := by
    intro y hy hyt
    have h1 : ‖y‖ ≤ r := by
      have := hr hyt
      simpa [Metric.mem_closedBall, dist_eq_norm] using this
    linarith
  have hF1_decay : ∃ R : ℝ, ∀ y ∈ regularModel κ ι, R < ‖y‖ → F1 y = 0 :=
    ⟨r, fun y _ hy => hF1_zero y (hout y hy)⟩
  have hF2_decay : ∃ R : ℝ, ∀ y ∈ regularModel κ ι, R < ‖y‖ → F2 y = 0 :=
    ⟨r, fun y _ hy => hF2_zero y (hout y hy)⟩
  have hF1_int : Integrable F1 := integrable_of_regular hF1_cont hF1_bound hF1_decay
  have hF2_int : Integrable F2 := integrable_of_regular hF2_cont hF2_bound hF2_decay
  -- decompose frameDiv of the single-component function
  let g : ConeVar κ ι → RealConeModel κ ι → ℝ :=
    fun j => if j = k then fun z => ψ z * U z else 0
  have hframeDiv_g_ae : frameDiv β g =ᵐ[volume] fun y => F1 y + F2 y := by
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    rw [show frameDiv β g = adjFrame β k (fun z => ψ z * U z) by
      simpa [g] using frameDiv_single β k (fun z => ψ z * U z)]
    simp only [adjFrame]
    have hprod := m4_frameD_mul β hy (hψ_diff y hy) (hU_diff y hy) k
    rw [hprod]
    simp only [F1, F2, adjFrame]
    ring
  have hframeDiv_int : Integrable (frameDiv β g) :=
    (hF1_int.add hF2_int).congr hframeDiv_g_ae.symm
  -- hypotheses of integral_frameDiv_eq_zero
  have hg_smooth : ∀ j, ContDiffOn ℝ 1 (g j) (regularModel κ ι) := by
    intro j
    by_cases hj : j = k
    · subst hj
      simpa [g] using hψ.mul hU
    · have hzero : g j = 0 := by funext z; simp [g, hj]
      rw [hzero]
      exact contDiffOn_const
  have hg_bound : ∃ M : ℝ, ∀ j, ∀ y ∈ regularModel κ ι, |g j y| ≤ M := by
    have hcont : ContinuousOn (fun y => ψ y * U y) (regularModel κ ι) :=
      hψ.continuousOn.mul hU.continuousOn
    obtain ⟨C, hC⟩ := hψs.isCompact.exists_bound_of_continuousOn (hcont.mono hψreg)
    refine ⟨max C 0, fun j y hy => ?_⟩
    by_cases hj : j = k
    · subst hj
      dsimp only [g]
      rw [if_pos rfl]
      by_cases hyt : y ∈ tsupport ψ
      · have h := hC y hyt
        rw [Real.norm_eq_abs] at h
        exact h.trans (le_max_left _ _)
      · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hyt
        simp [hψy]
    · have : g j y = 0 := by simp [g, hj]
      rw [this, abs_zero]
      exact le_max_right _ _
  have hg_decay : ∃ R : ℝ, ∀ j y, R < ‖y‖ → g j y = 0 := by
    refine ⟨r, fun j y hy => ?_⟩
    have hyt : y ∉ tsupport ψ := hout y hy
    have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hyt
    by_cases hj : j = k
    · subst hj
      simp [g, hψy]
    · simp [g, hj]
  have h0 := integral_frameDiv_eq_zero β hg_smooth hg_bound hg_decay hframeDiv_int
  rw [integral_congr_ae hframeDiv_g_ae, integral_add hF1_int hF2_int] at h0
  have hF1_eq : (∫ y, frameD β k U y * ψ y) = ∫ y, F1 y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [F1, mul_comm]
  rw [hF1_eq]
  linarith


lemma tsupport_adjFrame_subset (β : κ → ConeAngle) (k : ConeVar κ ι)
    (ψ : RealConeModel κ ι → ℝ) :
    tsupport (adjFrame β k ψ) ⊆ tsupport ψ := by
  have hsub : Function.support (adjFrame β k ψ) ⊆ tsupport ψ := by
    intro y hy
    by_contra hy'
    exact hy (adjFrame_eq_zero_of_notMem_tsupport β k hy')
  exact closure_minimal hsub (isClosed_tsupport ψ)

lemma adjFrame_test (β : κ → ConeAngle) (k : ConeVar κ ι)
    {φ : RealConeModel κ ι → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (regularModel κ ι))
    (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ regularModel κ ι) :
    ContDiffOn ℝ 1 (adjFrame β k φ) (regularModel κ ι) ∧
      HasCompactSupport (adjFrame β k φ) ∧
      tsupport (adjFrame β k φ) ⊆ regularModel κ ι := by
  have hframe : ContDiffOn ℝ 1 (frameD β k φ) (regularModel κ ι) := by
    have h := contDiffOn_frameD (β := β) (k := k) (n := 1) (v := φ) hφ
    simpa using h
  have hdiv : ContDiffOn ℝ 1 (fun y => divFrame β k y * φ y) (regularModel κ ι) :=
    (contDiffOn_divFrame β k).of_le (by simp) |>.mul (hφ.of_le (by norm_num))
  have hsmooth : ContDiffOn ℝ 1 (adjFrame β k φ) (regularModel κ ι) := by
    have h : (fun y => frameD β k φ y + divFrame β k y * φ y) =
        adjFrame β k φ := rfl
    rw [← h]
    exact hframe.add hdiv
  have hcomp : HasCompactSupport (adjFrame β k φ) :=
    IsCompact.of_isClosed_subset hφs.isCompact (isClosed_tsupport (adjFrame β k φ))
      (tsupport_adjFrame_subset β k φ)
  exact ⟨hsmooth, hcomp, (tsupport_adjFrame_subset β k φ).trans hφreg⟩

lemma integral_frameD_frameD_mul_eq (β : κ → ConeAngle) (k l : ConeVar κ ι)
    {U φ : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ regularModel κ ι) :
    ∫ y, frameD β k (frameD β l U) y * φ y =
      ∫ y, U y * adjFrame β l (adjFrame β k φ) y := by
  classical
  have hUl : ContDiffOn ℝ 1 (frameD β l U) (regularModel κ ι) := by
    have h := contDiffOn_frameD (β := β) (k := l) (n := 1) (v := U) hU
    simpa using h
  have hUl_frame : ContinuousOn (frameD β k (frameD β l U)) (regularModel κ ι) := by
    have h := contDiffOn_frameD (β := β) (k := k) (n := 0)
      (v := frameD β l U) hUl
    simpa using h.continuousOn
  have hφ1 : ContDiffOn ℝ 1 φ (regularModel κ ι) := hφ.contDiffOn.of_le (by simp)
  have hφ2 : ContDiffOn ℝ 2 φ (regularModel κ ι) := hφ.contDiffOn.of_le (by simp)
  have hstep1 := integral_frameD_mul_eq_neg β k hUl hUl_frame hφ1 hφs hφreg
  obtain ⟨hAdjSmooth, hAdjComp, hAdjReg⟩ := adjFrame_test β k hφ2 hφs hφreg
  have hU1 : ContDiffOn ℝ 1 U (regularModel κ ι) := hU.of_le (by norm_num)
  have hstep2 := integral_frameD_mul_eq_neg β l hU1 hUl.continuousOn
    hAdjSmooth hAdjComp hAdjReg
  rw [hstep1, hstep2]
  ring


lemma integrable_of_continuousOn_hasCompactSupport
    {f : RealConeModel κ ι → ℝ}
    (hf : ContinuousOn f (regularModel κ ι))
    (hs : HasCompactSupport f) (hsub : tsupport f ⊆ regularModel κ ι) :
    Integrable f := by
  have hbound : ∃ M : ℝ, ∀ y ∈ regularModel κ ι, |f y| ≤ M := by
    obtain ⟨B, hB⟩ := hs.isCompact.exists_bound_of_continuousOn (hf.mono hsub)
    refine ⟨max B 0, fun y hy => ?_⟩
    by_cases hyt : y ∈ tsupport f
    · have h := hB y hyt
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    · have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hyt
      rw [hfy, abs_zero]
      exact le_max_right _ _
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : RealConeModel κ ι)).1
    hs.isCompact.isBounded
  have hdecay : ∃ R : ℝ, ∀ y ∈ regularModel κ ι, R < ‖y‖ → f y = 0 := by
    refine ⟨r, fun y _ hy => ?_⟩
    have hyt : y ∉ tsupport f := by
      intro hmem
      have h1 : ‖y‖ ≤ r := by
        have := hr hmem
        simpa [Metric.mem_closedBall, dist_eq_norm] using this
      linarith
    exact image_eq_zero_of_notMem_tsupport hyt
  exact integrable_of_regular hf hbound hdecay

lemma divFrame_mul_test (β : κ → ConeAngle) (k : ConeVar κ ι)
    {φ : RealConeModel κ ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ regularModel κ ι) :
    ContDiffOn ℝ 1 (fun y => divFrame β k y * φ y) (regularModel κ ι) ∧
      HasCompactSupport (fun y => divFrame β k y * φ y) ∧
      tsupport (fun y => divFrame β k y * φ y) ⊆ regularModel κ ι := by
  have hcd : ContDiffOn ℝ 1 (fun y => divFrame β k y * φ y) (regularModel κ ι) :=
    (contDiffOn_divFrame β k).of_le (by simp) |>.mul (hφ.contDiffOn.of_le (by simp))
  have hsub : tsupport (fun y => divFrame β k y * φ y) ⊆ tsupport φ :=
    tsupport_mul_subset_right
  have hcomp : HasCompactSupport (fun y => divFrame β k y * φ y) :=
    IsCompact.of_isClosed_subset hφs.isCompact
      (isClosed_tsupport (fun y => divFrame β k y * φ y)) hsub
  exact ⟨hcd, hcomp, hsub.trans hφreg⟩

/-- Formal adjoint of `D ∈ 𝒟₂` on test functions supported in the regular part. -/
noncomputable def adjD (β : κ → ConeAngle) : D2Op β ι → (RealConeModel κ ι → ℝ) →
    RealConeModel κ ι → ℝ
  | .ss i j, φ => adjFrame β (.s j) (adjFrame β (.s i) φ)
  | .rs a i, φ => adjFrame β (.s i) (adjFrame β (.r a) φ)
  | .θs a i, φ => fun y => (β a).beta * adjFrame β (.s i) (adjFrame β (.θ a) φ) y
  | .rr a b _, φ => adjFrame β (.r b) (adjFrame β (.r a) φ)
  | .θθ a b _, φ => fun y => (β a).beta * (β b).beta *
      adjFrame β (.θ b) (adjFrame β (.θ a) φ) y
  | .rθ a b _, φ => fun y => (β b).beta * adjFrame β (.θ b) (adjFrame β (.r a) φ) y
  | .lap a, φ => fun y =>
      adjFrame β (.r a) (adjFrame β (.r a) φ) y
      - adjFrame β (.r a) (fun z => divFrame β (.r a) z * φ z) y
      + adjFrame β (.θ a) (adjFrame β (.θ a) φ) y
  | .rrPure a _, φ => adjFrame β (.r a) (adjFrame β (.r a) φ)
  | .θθPure a _, φ => fun y => (β a).beta ^ 2 *
      adjFrame β (.θ a) (adjFrame β (.θ a) φ) y
  | .rθPure a _, φ => fun y => (β a).beta *
      (adjFrame β (.θ a) (adjFrame β (.r a) φ) y
        - adjFrame β (.θ a) (fun z => divFrame β (.r a) z * φ z) y)


lemma integrable_eval_mul_test (β : κ → ConeAngle) (D : D2Op β ι)
    {U φ : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ regularModel κ ι) :
    Integrable (fun y => D.eval U y * φ y) := by
  have heval_cont : ContinuousOn (D.eval U) (regularModel κ ι) := by
    have h := continuousOn_eval (β := β) D (O := Set.univ) isOpen_univ
      (U := U) (by simpa using hU)
    simpa using h
  have hcont : ContinuousOn (fun y => D.eval U y * φ y) (regularModel κ ι) :=
    heval_cont.mul hφ.continuous.continuousOn
  have hsub : tsupport (fun y => D.eval U y * φ y) ⊆ tsupport φ :=
    tsupport_mul_subset_right
  have hcomp : HasCompactSupport (fun y => D.eval U y * φ y) :=
    IsCompact.of_isClosed_subset hφs.isCompact
      (isClosed_tsupport (fun y => D.eval U y * φ y)) hsub
  exact integrable_of_continuousOn_hasCompactSupport hcont hcomp (hsub.trans hφreg)

lemma integrable_frameD_mul_test (β : κ → ConeAngle) (k : ConeVar κ ι)
    {U φ : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ regularModel κ ι) :
    Integrable (fun y => frameD β k U y * φ y) := by
  have hframe : ContDiffOn ℝ 1 (frameD β k U) (regularModel κ ι) := by
    have h := contDiffOn_frameD (β := β) (k := k) (n := 1) (v := U) hU
    simpa using h
  have hcont : ContinuousOn (fun y => frameD β k U y * φ y) (regularModel κ ι) :=
    hframe.continuousOn.mul hφ.continuous.continuousOn
  have hsub : tsupport (fun y => frameD β k U y * φ y) ⊆ tsupport φ :=
    tsupport_mul_subset_right
  have hcomp : HasCompactSupport (fun y => frameD β k U y * φ y) :=
    IsCompact.of_isClosed_subset hφs.isCompact
      (isClosed_tsupport (fun y => frameD β k U y * φ y)) hsub
  exact integrable_of_continuousOn_hasCompactSupport hcont hcomp (hsub.trans hφreg)

lemma integrable_div_mul_frameD_mul_test (β : κ → ConeAngle) (k : ConeVar κ ι)
    {U φ : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ regularModel κ ι) :
    Integrable (fun y => divFrame β k y * frameD β k U y * φ y) := by
  have hframe : ContDiffOn ℝ 1 (frameD β k U) (regularModel κ ι) := by
    have h := contDiffOn_frameD (β := β) (k := k) (n := 1) (v := U) hU
    simpa using h
  have hcont : ContinuousOn (fun y => divFrame β k y * frameD β k U y * φ y)
      (regularModel κ ι) :=
    (((contDiffOn_divFrame β k).continuousOn).mul hframe.continuousOn).mul
      hφ.continuous.continuousOn
  have hsub : tsupport (fun y => divFrame β k y * frameD β k U y * φ y) ⊆ tsupport φ := by
    have h1 : (fun y => divFrame β k y * frameD β k U y * φ y) =
        (fun y => (divFrame β k y * frameD β k U y) * φ y) := rfl
    rw [h1]
    exact tsupport_mul_subset_right
  have hcomp : HasCompactSupport (fun y => divFrame β k y * frameD β k U y * φ y) :=
    IsCompact.of_isClosed_subset hφs.isCompact
      (isClosed_tsupport (fun y => divFrame β k y * frameD β k U y * φ y)) hsub
  exact integrable_of_continuousOn_hasCompactSupport hcont hcomp (hsub.trans hφreg)

lemma integrable_frameD_frameD_mul_test (β : κ → ConeAngle) (k l : ConeVar κ ι)
    {U φ : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ regularModel κ ι) :
    Integrable (fun y => frameD β k (frameD β l U) y * φ y) := by
  have hUl : ContDiffOn ℝ 1 (frameD β l U) (regularModel κ ι) := by
    have h := contDiffOn_frameD (β := β) (k := l) (n := 1) (v := U) hU
    simpa using h
  have hframe : ContinuousOn (frameD β k (frameD β l U)) (regularModel κ ι) := by
    have h := contDiffOn_frameD (β := β) (k := k) (n := 0)
      (v := frameD β l U) hUl
    simpa using h.continuousOn
  have hcont : ContinuousOn (fun y => frameD β k (frameD β l U) y * φ y)
      (regularModel κ ι) := hframe.mul hφ.continuous.continuousOn
  have hsub : tsupport (fun y => frameD β k (frameD β l U) y * φ y) ⊆ tsupport φ :=
    tsupport_mul_subset_right
  have hcomp : HasCompactSupport (fun y => frameD β k (frameD β l U) y * φ y) :=
    IsCompact.of_isClosed_subset hφs.isCompact
      (isClosed_tsupport (fun y => frameD β k (frameD β l U) y * φ y)) hsub
  exact integrable_of_continuousOn_hasCompactSupport hcont hcomp (hsub.trans hφreg)

lemma continuousOn_adjFrame_of_contDiffOn_one (β : κ → ConeAngle) (k : ConeVar κ ι)
    {ψ : RealConeModel κ ι → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (regularModel κ ι)) :
    ContinuousOn (adjFrame β k ψ) (regularModel κ ι) := by
  have h1 : ContinuousOn (frameD β k ψ) (regularModel κ ι) := by
    have h := contDiffOn_frameD (β := β) (k := k) (n := 0) (v := ψ) hψ
    simpa using h.continuousOn
  have h2 : ContinuousOn (fun y => divFrame β k y * ψ y) (regularModel κ ι) :=
    ((contDiffOn_divFrame β k).continuousOn).mul hψ.continuousOn
  exact h1.add h2

lemma integrable_mul_adjFrame_test (β : κ → ConeAngle) (k : ConeVar κ ι)
    {U ψ : RealConeModel κ ι → ℝ}
    (hU : ContinuousOn U (regularModel κ ι))
    (hψ : ContDiffOn ℝ 1 ψ (regularModel κ ι))
    (hψs : HasCompactSupport ψ)
    (hψreg : tsupport ψ ⊆ regularModel κ ι) :
    Integrable (fun y => U y * adjFrame β k ψ y) := by
  have hadj : ContinuousOn (adjFrame β k ψ) (regularModel κ ι) :=
    continuousOn_adjFrame_of_contDiffOn_one β k hψ
  have hcont : ContinuousOn (fun y => U y * adjFrame β k ψ y) (regularModel κ ι) :=
    hU.mul hadj
  have hsub : tsupport (fun y => U y * adjFrame β k ψ y) ⊆ tsupport ψ := by
    have h1 : tsupport (fun y => U y * adjFrame β k ψ y) ⊆ tsupport (adjFrame β k ψ) :=
      tsupport_mul_subset_right
    exact h1.trans (tsupport_adjFrame_subset β k ψ)
  have hcomp : HasCompactSupport (fun y => U y * adjFrame β k ψ y) :=
    IsCompact.of_isClosed_subset hψs.isCompact
      (isClosed_tsupport (fun y => U y * adjFrame β k ψ y)) hsub
  exact integrable_of_continuousOn_hasCompactSupport hcont hcomp (hsub.trans hψreg)

/-- Integration by parts for every `D ∈ 𝒟₂`. -/
theorem integral_D2Op_eval_mul_eq (β : κ → ConeAngle) (D : D2Op β ι)
    {U φ : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ regularModel κ ι) :
    ∫ y, D.eval U y * φ y = ∫ y, U y * adjD β D φ y := by
  classical
  have hφ1 : ContDiffOn ℝ 1 φ (regularModel κ ι) := hφ.contDiffOn.of_le (by simp)
  have hφ2 : ContDiffOn ℝ 2 φ (regularModel κ ι) := hφ.contDiffOn.of_le (by simp)
  have hU1 : ContDiffOn ℝ 1 U (regularModel κ ι) := hU.of_le (by norm_num)
  cases D with
  | ss i j =>
      have hform : (fun y => (D2Op.ss i j : D2Op β ι).eval U y * φ y) =ᵐ[volume]
          fun y => frameD β (.s i) (frameD β (.s j) U) y * φ y := by
        filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
        rw [(eval_eq_frameD β hU hy).1 i j]
      rw [integral_congr_ae hform]
      exact integral_frameD_frameD_mul_eq β (.s i) (.s j) hU hφ hφs hφreg
  | rs a i =>
      have hform : (fun y => (D2Op.rs a i : D2Op β ι).eval U y * φ y) =ᵐ[volume]
          fun y => frameD β (.r a) (frameD β (.s i) U) y * φ y := by
        filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
        rw [(eval_eq_frameD β hU hy).2.1 a i]
      rw [integral_congr_ae hform]
      exact integral_frameD_frameD_mul_eq β (.r a) (.s i) hU hφ hφs hφreg
  | θs a i =>
      have hform : (fun y => (D2Op.θs a i : D2Op β ι).eval U y * φ y) =ᵐ[volume]
          fun y => (β a).beta *
            (frameD β (.θ a) (frameD β (.s i) U) y * φ y) := by
        filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
        rw [(eval_eq_frameD β hU hy).2.2.1 a i]
        ring
      rw [integral_congr_ae hform, integral_const_mul]
      rw [integral_frameD_frameD_mul_eq β (.θ a) (.s i) hU hφ hφs hφreg]
      rw [show (∫ y, U y * adjD β (D2Op.θs a i) φ y) =
          ∫ y, (β a).beta * (U y * adjFrame β (.s i) (adjFrame β (.θ a) φ) y) by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [adjD]
        ring]
      rw [integral_const_mul]
  | rr a b hab =>
      have hform : (fun y => (D2Op.rr a b hab : D2Op β ι).eval U y * φ y) =ᵐ[volume]
          fun y => frameD β (.r a) (frameD β (.r b) U) y * φ y := by
        filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
        rw [(eval_eq_frameD β hU hy).2.2.2.1 a b hab]
      rw [integral_congr_ae hform]
      exact integral_frameD_frameD_mul_eq β (.r a) (.r b) hU hφ hφs hφreg
  | θθ a b hab =>
      have hform : (fun y => (D2Op.θθ a b hab : D2Op β ι).eval U y * φ y) =ᵐ[volume]
          fun y => ((β a).beta * (β b).beta) *
            (frameD β (.θ a) (frameD β (.θ b) U) y * φ y) := by
        filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
        rw [(eval_eq_frameD β hU hy).2.2.2.2.1 a b hab]
        ring
      rw [integral_congr_ae hform, integral_const_mul]
      rw [integral_frameD_frameD_mul_eq β (.θ a) (.θ b) hU hφ hφs hφreg]
      rw [show (∫ y, U y * adjD β (D2Op.θθ a b hab) φ y) =
          ∫ y, ((β a).beta * (β b).beta) *
            (U y * adjFrame β (.θ b) (adjFrame β (.θ a) φ) y) by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [adjD]
        ring]
      rw [integral_const_mul]
  | rθ a b hab =>
      have hform : (fun y => (D2Op.rθ a b hab : D2Op β ι).eval U y * φ y) =ᵐ[volume]
          fun y => (β b).beta *
            (frameD β (.r a) (frameD β (.θ b) U) y * φ y) := by
        filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
        rw [(eval_eq_frameD β hU hy).2.2.2.2.2.1 a b hab]
        ring
      rw [integral_congr_ae hform, integral_const_mul]
      rw [integral_frameD_frameD_mul_eq β (.r a) (.θ b) hU hφ hφs hφreg]
      rw [show (∫ y, U y * adjD β (D2Op.rθ a b hab) φ y) =
          ∫ y, (β b).beta *
            (U y * adjFrame β (.θ b) (adjFrame β (.r a) φ) y) by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [adjD]
        ring]
      rw [integral_const_mul]
  | lap a =>
      have hform : (fun y => (D2Op.lap a : D2Op β ι).eval U y * φ y) =ᵐ[volume]
          fun y => frameD β (.r a) (frameD β (.r a) U) y * φ y +
            divFrame β (.r a) y * frameD β (.r a) U y * φ y +
            frameD β (.θ a) (frameD β (.θ a) U) y * φ y := by
        filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
        rw [(eval_eq_frameD β hU hy).2.2.2.2.2.2.1 a]
        simp only [divFrame]
        ring
      have hi1 := integrable_frameD_frameD_mul_test β (.r a) (.r a) hU hφ hφs hφreg
      have hi2 := integrable_div_mul_frameD_mul_test β (.r a) hU hφ hφs hφreg
      have hi3 := integrable_frameD_frameD_mul_test β (.θ a) (.θ a) hU hφ hφs hφreg
      rw [integral_congr_ae hform]
      have h12 : Integrable (fun y => frameD β (.r a) (frameD β (.r a) U) y * φ y +
            divFrame β (.r a) y * frameD β (.r a) U y * φ y) := hi1.add hi2
      rw [integral_add h12 hi3, integral_add hi1 hi2]
      rw [integral_frameD_frameD_mul_eq β (.r a) (.r a) hU hφ hφs hφreg]
      rw [integral_frameD_frameD_mul_eq β (.θ a) (.θ a) hU hφ hφs hφreg]
      -- middle term
      have hdivtest := divFrame_mul_test β (.r a) hφ hφs hφreg
      have hstep2 := integral_frameD_mul_eq_neg β (.r a) hU1
        (show ContinuousOn (frameD β (.r a) U) (regularModel κ ι) from by
          have h := contDiffOn_frameD (β := β) (k := (.r a)) (n := 1) (v := U) hU
          simpa using h.continuousOn)
        hdivtest.1 hdivtest.2.1 hdivtest.2.2
      have hmid : (∫ y, divFrame β (.r a) y * frameD β (.r a) U y * φ y) =
          - ∫ y, U y * adjFrame β (.r a)
              (fun z => divFrame β (.r a) z * φ z) y := by
        have hcomm : (fun y => divFrame β (.r a) y * frameD β (.r a) U y * φ y) =
            fun y => frameD β (.r a) U y * (divFrame β (.r a) y * φ y) := by
          funext y; ring
        rw [hcomm]
        exact hstep2
      -- right-hand side: split into three terms
      have hψr : ContDiffOn ℝ 1 (adjFrame β (.r a) φ) (regularModel κ ι) :=
        (adjFrame_test β (.r a) hφ2 hφs hφreg).1
      have hψrs : HasCompactSupport (adjFrame β (.r a) φ) :=
        (adjFrame_test β (.r a) hφ2 hφs hφreg).2.1
      have hψrr : tsupport (adjFrame β (.r a) φ) ⊆ regularModel κ ι :=
        (adjFrame_test β (.r a) hφ2 hφs hφreg).2.2
      have hψθ : ContDiffOn ℝ 1 (adjFrame β (.θ a) φ) (regularModel κ ι) :=
        (adjFrame_test β (.θ a) hφ2 hφs hφreg).1
      have hψθs : HasCompactSupport (adjFrame β (.θ a) φ) :=
        (adjFrame_test β (.θ a) hφ2 hφs hφreg).2.1
      have hψθr : tsupport (adjFrame β (.θ a) φ) ⊆ regularModel κ ι :=
        (adjFrame_test β (.θ a) hφ2 hφs hφreg).2.2
      have hR1 : Integrable (fun y => U y * adjFrame β (.r a) (adjFrame β (.r a) φ) y) :=
        integrable_mul_adjFrame_test β (.r a) hU.continuousOn hψr hψrs hψrr
      have hR2 : Integrable (fun y => U y * adjFrame β (.r a)
          (fun z => divFrame β (.r a) z * φ z) y) :=
        integrable_mul_adjFrame_test β (.r a) hU.continuousOn hdivtest.1
          hdivtest.2.1 hdivtest.2.2
      have hR3 : Integrable (fun y => U y * adjFrame β (.θ a) (adjFrame β (.θ a) φ) y) :=
        integrable_mul_adjFrame_test β (.θ a) hU.continuousOn hψθ hψθs hψθr
      rw [hmid]
      rw [show (∫ y, U y * adjD β (D2Op.lap a) φ y) =
          ∫ y, ((fun y => U y * adjFrame β (.r a) (adjFrame β (.r a) φ) y) y
            - (fun y => U y * adjFrame β (.r a)
                (fun z => divFrame β (.r a) z * φ z) y) y
            + (fun y => U y * adjFrame β (.θ a) (adjFrame β (.θ a) φ) y) y) by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [adjD]
        ring]
      have hR12 : Integrable (fun y => U y * adjFrame β (.r a) (adjFrame β (.r a) φ) y
            - U y * adjFrame β (.r a) (fun z => divFrame β (.r a) z * φ z) y) := hR1.sub hR2
      rw [integral_add hR12 hR3, integral_sub hR1 hR2]
      -- identify R1 and R3 integrals with the frame integrals
      have hI1 : (∫ y, U y * adjFrame β (.r a) (adjFrame β (.r a) φ) y) =
          ∫ y, frameD β (.r a) (frameD β (.r a) U) y * φ y :=
        (integral_frameD_frameD_mul_eq β (.r a) (.r a) hU hφ hφs hφreg).symm
      have hI3 : (∫ y, U y * adjFrame β (.θ a) (adjFrame β (.θ a) φ) y) =
          ∫ y, frameD β (.θ a) (frameD β (.θ a) U) y * φ y :=
        (integral_frameD_frameD_mul_eq β (.θ a) (.θ a) hU hφ hφs hφreg).symm
      rw [hI1, hI3]
      -- now both sides are the same linear combination
      rw [sub_eq_add_neg]
      try ring_nf
  | rrPure a ha =>
      have hform : (fun y => (D2Op.rrPure a ha : D2Op β ι).eval U y * φ y) =ᵐ[volume]
          fun y => frameD β (.r a) (frameD β (.r a) U) y * φ y := by
        filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
        rw [(eval_eq_frameD β hU hy).2.2.2.2.2.2.2.1 a ha]
      rw [integral_congr_ae hform]
      exact integral_frameD_frameD_mul_eq β (.r a) (.r a) hU hφ hφs hφreg
  | θθPure a ha =>
      have hform : (fun y => (D2Op.θθPure a ha : D2Op β ι).eval U y * φ y) =ᵐ[volume]
          fun y => (β a).beta ^ 2 *
            (frameD β (.θ a) (frameD β (.θ a) U) y * φ y) := by
        filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
        rw [(eval_eq_frameD β hU hy).2.2.2.2.2.2.2.2.1 a ha]
        ring
      rw [integral_congr_ae hform, integral_const_mul]
      rw [integral_frameD_frameD_mul_eq β (.θ a) (.θ a) hU hφ hφs hφreg]
      rw [show (∫ y, U y * adjD β (D2Op.θθPure a ha) φ y) =
          ∫ y, (β a).beta ^ 2 *
            (U y * adjFrame β (.θ a) (adjFrame β (.θ a) φ) y) by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [adjD]
        ring]
      rw [integral_const_mul]
  | rθPure a ha =>
      have hform : (fun y => (D2Op.rθPure a ha : D2Op β ι).eval U y * φ y) =ᵐ[volume]
          fun y => (β a).beta *
            (frameD β (.r a) (frameD β (.θ a) U) y * φ y +
              divFrame β (.r a) y * frameD β (.θ a) U y * φ y) := by
        filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
        rw [(eval_eq_frameD β hU hy).2.2.2.2.2.2.2.2.2 a ha]
        simp only [divFrame]
        ring
      have hi1 := integrable_frameD_frameD_mul_test β (.r a) (.θ a) hU hφ hφs hφreg
      have hi2' : Integrable (fun y => divFrame β (.r a) y * frameD β (.θ a) U y * φ y) := by
        have hframe : ContDiffOn ℝ 1 (frameD β (.θ a) U) (regularModel κ ι) := by
          have h := contDiffOn_frameD (β := β) (k := (.θ a)) (n := 1) (v := U) hU
          simpa using h
        have hcont : ContinuousOn (fun y => divFrame β (.r a) y * frameD β (.θ a) U y * φ y)
            (regularModel κ ι) :=
          (((contDiffOn_divFrame β (.r a)).continuousOn).mul hframe.continuousOn).mul
            hφ.continuous.continuousOn
        have hsub : tsupport (fun y => divFrame β (.r a) y * frameD β (.θ a) U y * φ y) ⊆
            tsupport φ := by
          have h1 : (fun y => divFrame β (.r a) y * frameD β (.θ a) U y * φ y) =
              fun y => (divFrame β (.r a) y * frameD β (.θ a) U y) * φ y := rfl
          rw [h1]; exact tsupport_mul_subset_right
        have hcomp : HasCompactSupport
            (fun y => divFrame β (.r a) y * frameD β (.θ a) U y * φ y) :=
          IsCompact.of_isClosed_subset hφs.isCompact
            (isClosed_tsupport (fun y => divFrame β (.r a) y * frameD β (.θ a) U y * φ y)) hsub
        exact integrable_of_continuousOn_hasCompactSupport hcont hcomp (hsub.trans hφreg)
      rw [integral_congr_ae hform, integral_const_mul]
      rw [integral_add hi1 hi2']
      rw [integral_frameD_frameD_mul_eq β (.r a) (.θ a) hU hφ hφs hφreg]
      have hdivtest := divFrame_mul_test β (.r a) hφ hφs hφreg
      have hstep2 := integral_frameD_mul_eq_neg β (.θ a) hU1
        (show ContinuousOn (frameD β (.θ a) U) (regularModel κ ι) from by
          have h := contDiffOn_frameD (β := β) (k := (.θ a)) (n := 1) (v := U) hU
          simpa using h.continuousOn)
        hdivtest.1 hdivtest.2.1 hdivtest.2.2
      have hmid : (∫ y, divFrame β (.r a) y * frameD β (.θ a) U y * φ y) =
          - ∫ y, U y * adjFrame β (.θ a)
              (fun z => divFrame β (.r a) z * φ z) y := by
        have hcomm : (fun y => divFrame β (.r a) y * frameD β (.θ a) U y * φ y) =
            fun y => frameD β (.θ a) U y * (divFrame β (.r a) y * φ y) := by
          funext y; ring
        rw [hcomm]
        exact hstep2
      -- integrability of the two right-hand side terms
      have hψr : ContDiffOn ℝ 1 (adjFrame β (.r a) φ) (regularModel κ ι) :=
        (adjFrame_test β (.r a) hφ2 hφs hφreg).1
      have hψrs : HasCompactSupport (adjFrame β (.r a) φ) :=
        (adjFrame_test β (.r a) hφ2 hφs hφreg).2.1
      have hψrr : tsupport (adjFrame β (.r a) φ) ⊆ regularModel κ ι :=
        (adjFrame_test β (.r a) hφ2 hφs hφreg).2.2
      have hA : Integrable (fun y => U y * adjFrame β (.θ a) (adjFrame β (.r a) φ) y) :=
        integrable_mul_adjFrame_test β (.θ a) hU.continuousOn hψr hψrs hψrr
      have hB : Integrable (fun y => U y * adjFrame β (.θ a)
          (fun z => divFrame β (.r a) z * φ z) y) :=
        integrable_mul_adjFrame_test β (.θ a) hU.continuousOn hdivtest.1
          hdivtest.2.1 hdivtest.2.2
      rw [hmid]
      rw [show (∫ y, U y * adjD β (D2Op.rθPure a ha) φ y) =
          ∫ y, (β a).beta * (U y * adjFrame β (.θ a) (adjFrame β (.r a) φ) y
            - U y * adjFrame β (.θ a)
                (fun z => divFrame β (.r a) z * φ z) y) by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [adjD]
        ring]
      rw [integral_const_mul, integral_sub hA hB]
      have hI1 : (∫ y, U y * adjFrame β (.θ a) (adjFrame β (.r a) φ) y) =
          ∫ y, frameD β (.r a) (frameD β (.θ a) U) y * φ y :=
        (integral_frameD_frameD_mul_eq β (.r a) (.θ a) hU hφ hφs hφreg).symm
      rw [hI1]
      ring

end ConicalKahler.Sobolev.M2VertexLimit

-- ===== M2Local =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M2VertexLimit

open RealConeModel
open ConicalKahler.Sobolev

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma eval_congr_eventuallyEq {β : κ → ConeAngle} (D : D2Op β ι)
    {U V : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (h : V =ᶠ[𝓝 y] U) : D.eval V y = D.eval U y := by
  have hcont : Tendsto (fun c : PolarPoint κ ι => c.toModel) (𝓝 (polarOf y)) (𝓝 y) := by
    have h3 := (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 0)).continuous.tendsto (polarOf y)
    rwa [polarOf_toModel] at h3
  have h1 : (fun c : PolarPoint κ ι => V c.toModel) =ᶠ[𝓝 (polarOf y)]
      (fun c : PolarPoint κ ι => U c.toModel) := hcont.eventually h
  exact D2Op.apply_congr h1 D

lemma adjD_eq_zero_of_notMem_tsupport (β : κ → ConeAngle) (D : D2Op β ι)
    {φ : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∉ tsupport φ) : adjD β D φ y = 0 := by
  have hadj : ∀ k : ConeVar κ ι, adjFrame β k φ y = 0 := fun k =>
    adjFrame_eq_zero_of_notMem_tsupport β k hy
  cases D with
  | ss i j =>
      simp only [adjD]
      rw [adjFrame_eq_zero_of_notMem_tsupport β (.s j)]
      intro hmem
      exact hy ((tsupport_adjFrame_subset β (.s i) φ) hmem)
  | rs a i =>
      simp only [adjD]
      rw [adjFrame_eq_zero_of_notMem_tsupport β (.s i)]
      intro hmem
      exact hy ((tsupport_adjFrame_subset β (.r a) φ) hmem)
  | θs a i =>
      simp only [adjD]
      rw [adjFrame_eq_zero_of_notMem_tsupport β (.s i)]
      · simp
      · intro hmem
        exact hy ((tsupport_adjFrame_subset β (.θ a) φ) hmem)
  | rr a b hab =>
      simp only [adjD]
      rw [adjFrame_eq_zero_of_notMem_tsupport β (.r b)]
      intro hmem
      exact hy ((tsupport_adjFrame_subset β (.r a) φ) hmem)
  | θθ a b hab =>
      simp only [adjD]
      rw [adjFrame_eq_zero_of_notMem_tsupport β (.θ b)]
      · simp
      · intro hmem
        exact hy ((tsupport_adjFrame_subset β (.θ a) φ) hmem)
  | rθ a b hab =>
      simp only [adjD]
      rw [adjFrame_eq_zero_of_notMem_tsupport β (.θ b)]
      · simp
      · intro hmem
        exact hy ((tsupport_adjFrame_subset β (.r a) φ) hmem)
  | lap a =>
      simp only [adjD]
      have h1 : adjFrame β (.r a) (adjFrame β (.r a) φ) y = 0 := by
        rw [adjFrame_eq_zero_of_notMem_tsupport β (.r a)]
        intro hmem; exact hy ((tsupport_adjFrame_subset β (.r a) φ) hmem)
      have h2 : adjFrame β (.r a) (fun z => divFrame β (.r a) z * φ z) y = 0 := by
        rw [adjFrame_eq_zero_of_notMem_tsupport β (.r a)]
        intro hmem
        have hsub : tsupport (fun z => divFrame β (.r a) z * φ z) ⊆ tsupport φ :=
          tsupport_mul_subset_right
        exact hy (hsub hmem)
      have h3 : adjFrame β (.θ a) (adjFrame β (.θ a) φ) y = 0 := by
        rw [adjFrame_eq_zero_of_notMem_tsupport β (.θ a)]
        intro hmem; exact hy ((tsupport_adjFrame_subset β (.θ a) φ) hmem)
      rw [h1, h2, h3]; ring
  | rrPure a ha =>
      simp only [adjD]
      rw [adjFrame_eq_zero_of_notMem_tsupport β (.r a)]
      intro hmem; exact hy ((tsupport_adjFrame_subset β (.r a) φ) hmem)
  | θθPure a ha =>
      simp only [adjD]
      rw [adjFrame_eq_zero_of_notMem_tsupport β (.θ a)]
      · simp
      · intro hmem; exact hy ((tsupport_adjFrame_subset β (.θ a) φ) hmem)
  | rθPure a ha =>
      simp only [adjD]
      have h1 : adjFrame β (.θ a) (adjFrame β (.r a) φ) y = 0 := by
        rw [adjFrame_eq_zero_of_notMem_tsupport β (.θ a)]
        intro hmem; exact hy ((tsupport_adjFrame_subset β (.r a) φ) hmem)
      have h2 : adjFrame β (.θ a) (fun z => divFrame β (.r a) z * φ z) y = 0 := by
        rw [adjFrame_eq_zero_of_notMem_tsupport β (.θ a)]
        intro hmem
        have hsub : tsupport (fun z => divFrame β (.r a) z * φ z) ⊆ tsupport φ :=
          tsupport_mul_subset_right
        exact hy (hsub hmem)
      rw [h1, h2]; ring

lemma tsupport_adjD_subset (β : κ → ConeAngle) (D : D2Op β ι)
    (φ : RealConeModel κ ι → ℝ) : tsupport (adjD β D φ) ⊆ tsupport φ := by
  have hsub : Function.support (adjD β D φ) ⊆ tsupport φ := by
    intro y hy
    by_contra hy'
    exact hy (adjD_eq_zero_of_notMem_tsupport β D hy')
  exact closure_minimal hsub (isClosed_tsupport φ)

/-- Integration by parts for `D ∈ 𝒟₂`, localised to a ball at a vertex point. -/
lemma integral_D2Op_eval_mul_eq_local [NeZero d] (β : κ → ConeAngle) (D : D2Op β ι)
    {p : RealConeModel κ ι} {R : ℝ} (hp : ∀ a, p.cone a = 0) (hR : 0 < R)
    {U φ : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (ball p R ∩ regularModel κ ι))
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ regularModel κ ι)
    (hφball : tsupport φ ⊆ ball p (R / 4)) :
    ∫ y, D.eval U y * φ y = ∫ y, U y * adjD β D φ y := by
  classical
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1, hψone, hψzero, hψsupp⟩ := m4_exists_psi
  let η : RealConeModel κ ι → ℝ := m4Cutoff ψ p R
  have hη_cont : ContDiff ℝ ∞ η := m4Cutoff_contDiff hψ p R
  have hη_one : ∀ y ∈ ball p (R / 4), η y = 1 := fun y hy => m4Cutoff_eq_one hψone hR hy
  have hη_zero : ∀ y, y ∉ ball p (R / 2) → η y = 0 := fun y hy =>
    m4Cutoff_zero_of_notMem hψzero hR hy
  let V : RealConeModel κ ι → ℝ := fun y => η y * U y
  have hη_support : tsupport η ⊆ closedBall p (R / 2) := by
    have hsub : Function.support η ⊆ closedBall p (R / 2) :=
      m4Cutoff_support_subset_closedBall hψzero hR
    exact closure_minimal hsub isClosed_closedBall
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
  -- equality of the left-hand integrands
  have hLeft : (fun y => D.eval V y * φ y) = fun y => D.eval U y * φ y := by
    funext y
    by_cases hφy : φ y = 0
    · simp [hφy]
    · have hmem_supp : y ∈ tsupport φ := by
        have : y ∈ Function.support φ := hφy
        exact subset_tsupport φ this
      have hball : y ∈ ball p (R / 4) := hφball hmem_supp
      have hev : V =ᶠ[𝓝 y] U := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball] with z hz
        simp [V, hη_one z hz]
      rw [eval_congr_eventuallyEq D hev]
  -- equality of the right-hand integrands
  have hRight : (fun y => V y * adjD β D φ y) = fun y => U y * adjD β D φ y := by
    funext y
    by_cases hadj : adjD β D φ y = 0
    · simp [hadj]
    · have hmem : y ∈ tsupport (adjD β D φ) := by
        have : y ∈ Function.support (adjD β D φ) := hadj
        exact subset_tsupport (adjD β D φ) this
      have hball : y ∈ ball p (R / 4) := hφball (tsupport_adjD_subset β D φ hmem)
      have hηy : η y = 1 := hη_one y hball
      simp [V, hηy]
  have hIBP := integral_D2Op_eval_mul_eq (β := β) D hVcd hφ hφs hφreg
  rw [hLeft, hRight] at hIBP
  exact hIBP

end ConicalKahler.Sobolev.M2VertexLimit

-- ===== M2Cutoffs =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M2VertexLimit

open RealConeModel
open ConicalKahler.Sobolev

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- A smooth cutoff around a point `p`, equal to one on `closedBall p rIn` when all cone
coordinates are at least `cOut`, and with support in `closedBall p rOut` where all cone
coordinates are at least `cIn`. -/
lemma m2_exists_smooth_cutoff (p : RealConeModel κ ι)
    {rIn rOut cIn cOut : ℝ}
    (hr0 : 0 < rIn) (hr : rIn < rOut) (hc0 : 0 < cIn) (hc : cIn < cOut) :
    ∃ χ : RealConeModel κ ι → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      tsupport χ ⊆ closedBall p rOut ∩ ⋂ a : κ, {y : RealConeModel κ ι | cIn ≤ ‖y.cone a‖} ∧
      (∀ y ∈ closedBall p rIn ∩ ⋂ a : κ, {y : RealConeModel κ ι | cOut ≤ ‖y.cone a‖},
        χ y = 1) := by
  classical
  let bR : ContDiffBump p :=
    { rIn := rIn, rOut := rOut, rIn_pos := hr0, rIn_lt_rOut := hr }
  let bC : κ → ContDiffBump (0 : ℂ) := fun _ =>
    { rIn := cIn, rOut := cOut, rIn_pos := hc0, rIn_lt_rOut := hc }
  let χ : RealConeModel κ ι → ℝ :=
    fun y => (bR : RealConeModel κ ι → ℝ) y *
      ∏ a : κ, (1 - (bC a : ℂ → ℝ) (y.cone a))
  have hχ_cont : ContDiff ℝ ∞ χ := by
    refine bR.contDiff.mul ?_
    refine contDiff_prod (fun a _ => ?_)
    exact contDiff_const.sub ((bC a).contDiff.comp ((coneProj (ι := ι) a).contDiff))
  have hnonneg : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := by
    intro y
    have hb0 : 0 ≤ (bR : RealConeModel κ ι → ℝ) y := bR.nonneg
    have hb1 : (bR : RealConeModel κ ι → ℝ) y ≤ 1 := bR.le_one
    have hprod0 : 0 ≤ ∏ a : κ, (1 - (bC a : ℂ → ℝ) (y.cone a)) := by
      refine Finset.prod_nonneg fun a _ => ?_
      have h0 : 0 ≤ (bC a : ℂ → ℝ) (y.cone a) := (bC a).nonneg
      have h1 : (bC a : ℂ → ℝ) (y.cone a) ≤ 1 := (bC a).le_one
      linarith
    have hle1 : ∀ a : κ, 1 - (bC a : ℂ → ℝ) (y.cone a) ≤ 1 := by
      intro a
      have h0 : 0 ≤ (bC a : ℂ → ℝ) (y.cone a) := (bC a).nonneg
      linarith
    have hprod1 : ∏ a : κ, (1 - (bC a : ℂ → ℝ) (y.cone a)) ≤ 1 := by
      have hall : ∀ s : Finset κ, ∏ a ∈ s, (1 - (bC a : ℂ → ℝ) (y.cone a)) ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have hf0 : 0 ≤ 1 - (bC a : ℂ → ℝ) (y.cone a) := by
              have h0 : 0 ≤ (bC a : ℂ → ℝ) (y.cone a) := (bC a).nonneg
              have h1 : (bC a : ℂ → ℝ) (y.cone a) ≤ 1 := (bC a).le_one
              linarith
            have hs0 : 0 ≤ ∏ x ∈ s, (1 - (bC x : ℂ → ℝ) (y.cone x)) :=
              Finset.prod_nonneg fun x _ => by
                have h0 : 0 ≤ (bC x : ℂ → ℝ) (y.cone x) := (bC x).nonneg
                have h1 : (bC x : ℂ → ℝ) (y.cone x) ≤ 1 := (bC x).le_one
                linarith
            calc (1 - (bC a : ℂ → ℝ) (y.cone a)) *
                  ∏ x ∈ s, (1 - (bC x : ℂ → ℝ) (y.cone x))
                ≤ 1 * 1 := mul_le_mul (hle1 a) ih hs0 (by norm_num)
              _ = 1 := by ring
      simpa using hall Finset.univ
    constructor
    · exact mul_nonneg hb0 hprod0
    · exact mul_le_one₀ hb1 hprod0 hprod1
  have hsupport_radial : tsupport χ ⊆ closedBall p rOut := by
    have hsub : tsupport χ ⊆ tsupport (bR : RealConeModel κ ι → ℝ) := by
      refine closure_minimal ?_ (isClosed_tsupport _)
      intro y hy
      have hbR_ne : (bR : RealConeModel κ ι → ℝ) y ≠ 0 := by
        intro hzero
        apply hy
        simp [χ, hzero]
      exact subset_tsupport _ hbR_ne
    simpa [ContDiffBump.tsupport_eq] using hsub
  have hsupport_cone : tsupport χ ⊆ ⋂ a : κ, {y : RealConeModel κ ι | cIn ≤ ‖y.cone a‖} := by
    refine subset_iInter fun a => ?_
    have hsub : Function.support χ ⊆ {y : RealConeModel κ ι | cIn < ‖y.cone a‖} := by
      intro y hy
      by_contra hlt
      have hle : ‖y.cone a‖ ≤ cIn := le_of_not_gt hlt
      have hbump1 : (bC a : ℂ → ℝ) (y.cone a) = 1 :=
        (bC a).one_of_mem_closedBall (by simpa using hle)
      have hprod0 : ∏ b : κ, (1 - (bC b : ℂ → ℝ) (y.cone b)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
        simp [hbump1]
      exact hy (by simp [χ, hprod0])
    have hclosed : IsClosed {y : RealConeModel κ ι | cIn ≤ ‖y.cone a‖} :=
      isClosed_le continuous_const (continuous_norm.comp (coneProj (ι := ι) a).continuous)
    have hsub2 : Function.support χ ⊆ {y : RealConeModel κ ι | cIn ≤ ‖y.cone a‖} := by
      intro y hy
      have hmem : cIn < ‖y.cone a‖ := hsub hy
      exact le_of_lt hmem
    exact closure_minimal hsub2 hclosed
  refine ⟨χ, hχ_cont, ?_, hnonneg, ?_, ?_⟩
  · have hcomp : IsCompact (closedBall p rOut) := isCompact_closedBall p rOut
    exact IsCompact.of_isClosed_subset hcomp (isClosed_tsupport χ) hsupport_radial
  · exact subset_inter hsupport_radial hsupport_cone
  ·
    intro y hy
    have hyR : y ∈ closedBall p rIn := hy.1
    have hyC : ∀ a : κ, cOut ≤ ‖y.cone a‖ := fun a => (mem_iInter.mp hy.2) a
    have hbR1 : (bR : RealConeModel κ ι → ℝ) y = 1 := bR.one_of_mem_closedBall hyR
    have hprod1 : ∏ a : κ, (1 - (bC a : ℂ → ℝ) (y.cone a)) = 1 := by
      refine Finset.prod_eq_one fun a _ => ?_
      have hle : cOut ≤ dist (y.cone a) (0 : ℂ) := by simpa [dist_eq_norm] using hyC a
      have hb0 : (bC a : ℂ → ℝ) (y.cone a) = 0 := (bC a).zero_of_le_dist hle
      simp [hb0]
    simp [χ, hbR1, hprod1]

end ConicalKahler.Sobolev.M2VertexLimit

-- ===== M2Adj =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M2VertexLimit

open RealConeModel
open ConicalKahler.Sobolev

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma adjFrame_contDiffOn_one (β : κ → ConeAngle) (k : ConeVar κ ι)
    {φ : RealConeModel κ ι → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (regularModel κ ι)) :
    ContDiffOn ℝ 1 (adjFrame β k φ) (regularModel κ ι) := by
  have hframe : ContDiffOn ℝ 1 (frameD β k φ) (regularModel κ ι) := by
    have h := contDiffOn_frameD (β := β) (k := k) (n := 1) (v := φ) hφ
    simpa using h
  have hdiv : ContDiffOn ℝ 1 (fun y => divFrame β k y * φ y) (regularModel κ ι) :=
    (contDiffOn_divFrame β k).of_le (by simp) |>.mul (hφ.of_le (by norm_num))
  exact hframe.add hdiv

lemma continuousOn_adjD (β : κ → ConeAngle) (D : D2Op β ι)
    {φ : RealConeModel κ ι → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContinuousOn (adjD β D φ) (regularModel κ ι) := by
  have hφ2 : ContDiffOn ℝ 2 φ (regularModel κ ι) := hφ.contDiffOn.of_le (by simp)
  have h1 : ∀ k, ContDiffOn ℝ 1 (adjFrame β k φ) (regularModel κ ι) :=
    fun k => adjFrame_contDiffOn_one β k hφ2
  cases D with
  | ss i j =>
      exact continuousOn_adjFrame_of_contDiffOn_one β (.s j) (h1 (.s i))
  | rs a i =>
      exact continuousOn_adjFrame_of_contDiffOn_one β (.s i) (h1 (.r a))
  | θs a i =>
      exact continuousOn_const.mul
        (continuousOn_adjFrame_of_contDiffOn_one β (.s i) (h1 (.θ a)))
  | rr a b hab =>
      exact continuousOn_adjFrame_of_contDiffOn_one β (.r b) (h1 (.r a))
  | θθ a b hab =>
      exact continuousOn_const.mul
        (continuousOn_adjFrame_of_contDiffOn_one β (.θ b) (h1 (.θ a)))
  | rθ a b hab =>
      exact continuousOn_const.mul
        (continuousOn_adjFrame_of_contDiffOn_one β (.θ b) (h1 (.r a)))
  | lap a =>
      have hd : ∀ a, ContDiffOn ℝ 1 (fun y => divFrame β (.r a) y * φ y)
          (regularModel κ ι) := by
        intro a
        exact (contDiffOn_divFrame β (.r a)).of_le (by simp) |>.mul
          (hφ.contDiffOn.of_le (by simp))
      have hA := continuousOn_adjFrame_of_contDiffOn_one β (.r a) (h1 (.r a))
      have hB := continuousOn_adjFrame_of_contDiffOn_one β (.r a) (hd a)
      have hC := continuousOn_adjFrame_of_contDiffOn_one β (.θ a) (h1 (.θ a))
      exact (hA.sub hB).add hC
  | rrPure a ha =>
      exact continuousOn_adjFrame_of_contDiffOn_one β (.r a) (h1 (.r a))
  | θθPure a ha =>
      exact continuousOn_const.mul
        (continuousOn_adjFrame_of_contDiffOn_one β (.θ a) (h1 (.θ a)))
  | rθPure a ha =>
      have hd : ContDiffOn ℝ 1 (fun y => divFrame β (.r a) y * φ y)
          (regularModel κ ι) :=
        (contDiffOn_divFrame β (.r a)).of_le (by simp) |>.mul
          (hφ.contDiffOn.of_le (by simp))
      have hA := continuousOn_adjFrame_of_contDiffOn_one β (.θ a) (h1 (.r a))
      have hB := continuousOn_adjFrame_of_contDiffOn_one β (.θ a) hd
      exact continuousOn_const.mul (hA.sub hB)

lemma continuous_adjD (β : κ → ConeAngle) (D : D2Op β ι)
    {φ : RealConeModel κ ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ regularModel κ ι) :
    Continuous (adjD β D φ) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ regularModel κ ι
  · exact (continuousOn_adjD β D hφ).continuousAt (isOpen_regularModel.mem_nhds hy)
  · have hyφ : y ∉ tsupport φ := fun h => hy (hφreg h)
    have hyadj : y ∉ tsupport (adjD β D φ) := fun h =>
      hyφ ((tsupport_adjD_subset β D φ) h)
    have hopen : IsOpen (tsupport (adjD β D φ))ᶜ :=
      (isClosed_tsupport (adjD β D φ)).isOpen_compl
    have hev : adjD β D φ =ᶠ[𝓝 y] 0 := by
      filter_upwards [hopen.mem_nhds hyadj] with z hz
      have hz' : z ∉ tsupport (adjD β D φ) := hz
      exact image_eq_zero_of_notMem_tsupport hz'
    exact continuousAt_const.congr_of_eventuallyEq hev

lemma adjD_bounded (β : κ → ConeAngle) (D : D2Op β ι)
    {φ : RealConeModel κ ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ regularModel κ ι) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |adjD β D φ y| ≤ M := by
  have hcont : Continuous (adjD β D φ) := continuous_adjD β D hφ hφs hφreg
  have hsub : tsupport (adjD β D φ) ⊆ tsupport φ := tsupport_adjD_subset β D φ
  have hcomp : HasCompactSupport (adjD β D φ) :=
    IsCompact.of_isClosed_subset hφs.isCompact
      (isClosed_tsupport (adjD β D φ)) hsub
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcomp
  refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
  have h := hC y
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- Model-space integral of an `IsRep` representative against a compactly supported function
confined to the preimage of the domain equals the Euclidean integral against the pair. -/
lemma m2_integral_isRep_mul_eq [NeZero d]
    {e : RealConeIndex κ ι ≃ Fin d} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {v : L2Pair volume Ω} {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U)
    {ψ : RealConeModel κ ι → ℝ}
    (hψsupp : tsupport ψ ⊆ coordIso e ⁻¹' Ω) :
    ∫ y, U y * ψ y = ∫ x in Ω, v.fst x * ψ ((coordIso e).symm x) := by
  have hzero : ∀ y ∉ coordIso e ⁻¹' Ω, U y * ψ y = 0 := by
    intro y hy
    have hy' : y ∉ tsupport ψ := fun h => hy (hψsupp h)
    simp [image_eq_zero_of_notMem_tsupport hy']
  have h1 : ∫ y, U y * ψ y = ∫ y in coordIso e ⁻¹' Ω, U y * ψ y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  have hmp : MeasurePreserving (coordIso e)
      (volume.restrict (coordIso e ⁻¹' Ω)) (volume.restrict Ω) :=
    (coordIso e).measurePreserving.restrict_preimage hΩ.measurableSet
  have h2 : ∫ y in coordIso e ⁻¹' Ω, U y * ψ y =
      ∫ x in Ω, U ((coordIso e).symm x) * ψ ((coordIso e).symm x) := by
    have h := hmp.integral_comp (coordIso e).toHomeomorph.measurableEmbedding
      (fun x => U ((coordIso e).symm x) * ψ ((coordIso e).symm x))
    simpa [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using h
  have h3 : ∫ x in Ω, U ((coordIso e).symm x) * ψ ((coordIso e).symm x) =
      ∫ x in Ω, v.fst x * ψ ((coordIso e).symm x) := by
    refine integral_congr_ae ?_
    filter_upwards [hU.ae_eq] with x hx
    rw [hx]
  exact h1.trans (h2.trans h3)

end ConicalKahler.Sobolev.M2VertexLimit

-- ===== M2Limit =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M2VertexLimit

open RealConeModel
open ConicalKahler.Sobolev

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Cauchy–Schwarz for real `L²` functions. -/
lemma m2_cauchy_schwarz {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hg_meas : AEStronglyMeasurable g μ)
    (hf_int : Integrable (fun a => f a ^ 2) μ)
    (hg_int : Integrable (fun a => g a ^ 2) μ) :
    |∫ a, f a * g a ∂μ| ≤
      Real.sqrt (∫ a, f a ^ 2 ∂μ) * Real.sqrt (∫ a, g a ^ 2 ∂μ) := by
  have hfm : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf_meas).mpr hf_int
  have hgm : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg_meas).mpr hg_int
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hfm' : MemLp f (ENNReal.ofReal 2) μ := by simpa using hfm
  have hgm' : MemLp g (ENNReal.ofReal 2) μ := by simpa using hgm
  have hcs := integral_mul_norm_le_Lp_mul_Lq hpq hfm' hgm'
  have hf_sq : (∫ a, ‖f a‖ ^ (2 : ℝ) ∂μ) = ∫ a, f a ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    rw [Real.rpow_two]
    simp
  have hg_sq : (∫ a, ‖g a‖ ^ (2 : ℝ) ∂μ) = ∫ a, g a ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    rw [Real.rpow_two]
    simp
  rw [hf_sq, hg_sq] at hcs
  have h1 : |∫ a, f a * g a ∂μ| ≤ ∫ a, |f a * g a| ∂μ := abs_integral_le_integral_abs
  have h2 : (∫ a, |f a * g a| ∂μ) = ∫ a, ‖f a‖ * ‖g a‖ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp [Real.norm_eq_abs, abs_mul]
  rw [h2] at h1
  have h3 : (∫ a, ‖f a‖ * ‖g a‖ ∂μ) ≤
      (∫ a, f a ^ 2 ∂μ) ^ (1 / (2 : ℝ)) * (∫ a, g a ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := hcs
  have hs1 : (∫ a, f a ^ 2 ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ a, f a ^ 2 ∂μ) := by
    rw [Real.sqrt_eq_rpow]
  have hs2 : (∫ a, g a ^ 2 ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ a, g a ^ 2 ∂μ) := by
    rw [Real.sqrt_eq_rpow]
  rw [hs1, hs2] at h3
  exact h1.trans h3

/-- A distributional bound on smooth tests supported in `ball p (R/4) ∩ reg` yields a bound on
the `L²` norm on the ball. -/
lemma m2_distribution_bound_of_sequence
    {p : RealConeModel κ ι} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {f : RealConeModel κ ι → ℝ} {W : ℕ → RealConeModel κ ι → ℝ}
    {B : ℕ → ℝ}
    (hWmeas : ∀ j, AEStronglyMeasurable (W j) (volume.restrict (ball p (R / 4))))
    (hWint : ∀ j, IntegrableOn (fun y => W j y ^ 2) (ball p (R / 4)))
    (hWb : ∀ j, ∫ y in ball p (R / 4), W j y ^ 2 ≤ B j)
    (hBlim : Tendsto B atTop (𝓝 (M ^ 2)))
    (hWconv : ∀ φ : RealConeModel κ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ regularModel κ ι → tsupport φ ⊆ ball p (R / 4) →
      Tendsto (fun j => ∫ y, W j y * φ y) atTop (𝓝 (∫ y, f y * φ y))) :
    ∀ φ : RealConeModel κ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ regularModel κ ι → tsupport φ ⊆ ball p (R / 4) →
      |∫ y, f y * φ y| ≤ M * Real.sqrt (∫ y, φ y ^ 2) := by
  intro φ hφ hφs hφreg hφball
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (ball p (R / 4))) :=
    hφ.continuous.aestronglyMeasurable.restrict
  have hφ_int : Integrable (fun y => φ y ^ 2) (volume.restrict (ball p (R / 4))) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφs).integrable_sq
  have hpoint : ∀ j, |∫ y, W j y * φ y| ≤
      Real.sqrt (B j) * Real.sqrt (∫ y in ball p (R / 4), φ y ^ 2) := by
    intro j
    have hEq : (∫ y, W j y * φ y) = ∫ y in ball p (R / 4), W j y * φ y := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
      intro y hy
      have hy' : y ∉ tsupport φ := by
        intro hmem
        exact hy (hφball hmem)
      have hφy : φ y = 0 := image_eq_zero_of_notMem_tsupport hy'
      simp [hφy]
    rw [hEq]
    have hcs := m2_cauchy_schwarz (μ := volume.restrict (ball p (R / 4)))
      (hWmeas j) hφ_meas (hWint j) hφ_int
    have hBnn : 0 ≤ B j := le_trans (integral_nonneg fun y => sq_nonneg (W j y)) (hWb j)
    have hb_sqrt : Real.sqrt (∫ y in ball p (R / 4), W j y ^ 2) ≤ Real.sqrt (B j) :=
      Real.sqrt_le_sqrt (hWb j)
    have hφ_nn : 0 ≤ Real.sqrt (∫ y in ball p (R / 4), φ y ^ 2) := Real.sqrt_nonneg _
    exact hcs.trans (mul_le_mul_of_nonneg_right hb_sqrt hφ_nn)
  have hlim_abs : Tendsto (fun j => |∫ y, W j y * φ y|) atTop
      (𝓝 |∫ y, f y * φ y|) := (hWconv φ hφ hφs hφreg hφball).abs
  have hsqrt_lim : Tendsto (fun j => Real.sqrt (B j)) atTop (𝓝 M) := by
    have h1 : Tendsto (fun j => Real.sqrt (B j)) atTop (𝓝 (Real.sqrt (M ^ 2))) :=
      Real.continuous_sqrt.tendsto (M ^ 2) |>.comp hBlim
    simpa [Real.sqrt_sq hM] using h1
  have hrhs_lim : Tendsto (fun j => Real.sqrt (B j) *
      Real.sqrt (∫ y in ball p (R / 4), φ y ^ 2)) atTop
      (𝓝 (M * Real.sqrt (∫ y in ball p (R / 4), φ y ^ 2))) :=
    hsqrt_lim.mul tendsto_const_nhds
  have hle := le_of_tendsto_of_tendsto hlim_abs hrhs_lim
    (Eventually.of_forall fun j => hpoint j)
  have hφball_eq : (∫ y, φ y ^ 2) = ∫ y in ball p (R / 4), φ y ^ 2 := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro y hy
    have hy' : y ∉ tsupport φ := by
      intro hmem; exact hy (hφball hmem)
    simp [image_eq_zero_of_notMem_tsupport hy']
  rwa [hφball_eq]


lemma m2_L2_inner_toLp {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ a, f a * g a ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a ha hb
  rw [ha, hb]
  simp
  ring

lemma m2_L2_norm_toLp_sq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ a, f a ^ 2 ∂μ := by
  have h := real_inner_self_eq_norm_sq (hf.toLp f)
  rw [← h, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with a ha
  rw [ha]
  simp [RCLike.inner_apply, sq]

lemma m2_le_of_forall_pos_le_add {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < (a - b) / 2 := by linarith
  have := h ((a - b) / 2) hpos
  linarith

/-- If `f` satisfies the distributional `L²` bound on all smooth tests supported in
`ball p (R/4) ∩ reg`, then its square integral on any relatively compact open subset `V` of
that set is bounded by `M ^ 2`. -/
lemma m2_open_set_integral_bound [NeZero d]
    {p : RealConeModel κ ι} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {V : Set (RealConeModel κ ι)} (hVopen : IsOpen V)
    (hVcl_compact : IsCompact (closure V))
    (hVcl_sub : closure V ⊆ ball p (R / 4) ∩ regularModel κ ι)
    {f : RealConeModel κ ι → ℝ} (hf_cont : ContinuousOn f (closure V))
    (hDist : ∀ φ : RealConeModel κ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ regularModel κ ι → tsupport φ ⊆ ball p (R / 4) →
      |∫ y, f y * φ y| ≤ M * Real.sqrt (∫ y, φ y ^ 2))
    {K : ℕ → Set (RealConeModel κ ι)}
    (hKmeas : ∀ k, MeasurableSet (K k))
    (hKsub : ∀ k, K k ⊆ V)
    (hKmono : Monotone K) (hKunion : ∀ y ∈ V, ∃ k, y ∈ K k)
    (χ : ℕ → RealConeModel κ ι → ℝ)
    (hχ_smooth : ∀ k, ContDiff ℝ ∞ (χ k))
    (hχ_comp : ∀ k, HasCompactSupport (χ k))
    (hχ_supp : ∀ k, tsupport (χ k) ⊆ V)
    (hχ_01 : ∀ k y, 0 ≤ χ k y ∧ χ k y ≤ 1)
    (hχ_one : ∀ k y, y ∈ K k → χ k y = 1) :
    ∫ y in V, f y ^ 2 ≤ M ^ 2 := by
  classical
  -- integrability of f² on V
  have hVmeas : MeasurableSet V := hVopen.measurableSet
  have hsq_cont : ContinuousOn (fun y => f y ^ 2) (closure V) := hf_cont.pow 2
  have hIntCl : IntegrableOn (fun y => f y ^ 2) (closure V) :=
    hsq_cont.integrableOn_compact hVcl_compact
  have hIntV : IntegrableOn (fun y => f y ^ 2) V := hIntCl.mono_set subset_closure
  let X : ℝ := ∫ y in V, f y ^ 2
  have hX0 : 0 ≤ X := by
    dsimp [X]
    exact integral_nonneg fun y => sq_nonneg (f y)
  -- pointwise continuity of `χ k * f`
  have hFk_cont : ∀ k, Continuous (fun y => χ k y * f y) := by
    intro k
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ tsupport (χ k)
    · have hyV : y ∈ V := hχ_supp k hy
      have hclnhds : closure V ∈ 𝓝 y :=
        Filter.mem_of_superset (hVopen.mem_nhds hyV) subset_closure
      have hfy : ContinuousAt f y := hf_cont.continuousAt hclnhds
      exact (hχ_smooth k).continuous.continuousAt.mul hfy
    · have hopen : IsOpen (tsupport (χ k))ᶜ := (isClosed_tsupport (χ k)).isOpen_compl
      have hev : (fun z => χ k z * f z) =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen.mem_nhds hy] with z hz
        have hχz : χ k z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [hχz]
      exact continuousAt_const.congr_of_eventuallyEq hev
  have hFk_comp : ∀ k, HasCompactSupport (fun y => χ k y * f y) := by
    intro k
    have hsub : tsupport (fun y => χ k y * f y) ⊆ tsupport (χ k) :=
      tsupport_mul_subset_left
    exact IsCompact.of_isClosed_subset (hχ_comp k).isCompact
      (isClosed_tsupport (fun y => χ k y * f y)) hsub
  have hFk_mem : ∀ k, MemLp (fun y => χ k y * f y) 2 volume := fun k =>
    ((hFk_cont k).memLp_of_hasCompactSupport (hFk_comp k))
  -- the key bound for each k
  have hkey : ∀ k, (∫ y, (χ k y * f y) ^ 2) ≤ M * Real.sqrt X := by
    intro k
    have hmem := hFk_mem k
    let FkLp : Lp ℝ 2 volume := hmem.toLp (fun y => χ k y * f y)
    have hnorm_sq : ‖FkLp‖ ^ 2 = ∫ y, (χ k y * f y) ^ 2 := m2_L2_norm_toLp_sq hmem
    have hbound_eps : ∀ ε : ℝ, 0 < ε →
        ‖FkLp‖ ^ 2 ≤ M * Real.sqrt X + ε := by
      intro ε hε
      let δ : ℝ := ε / (‖FkLp‖ + M + 1)
      have hden : 0 < ‖FkLp‖ + M + 1 := by positivity
      have hδpos : 0 < δ := div_pos hε hden
      -- choose a smooth compactly supported approximation of Fk
      have hdense := Lp.dense_hasCompactSupport_contDiff (μ := volume) (p := 2)
        (by norm_num) FkLp
      obtain ⟨G, hGmem, hGdist⟩ :=
        (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).1 hdense δ hδpos
      obtain ⟨g, hGg, hgc, hgsm⟩ := hGmem
      have hgmem : MemLp g 2 volume := hgsm.continuous.memLp_of_hasCompactSupport hgc
      have hG_eq : G = hgmem.toLp g := by
        apply Lp.ext
        filter_upwards [hGg, hgmem.coeFn_toLp] with y hy1 hy2
        exact hy1.trans hy2.symm
      -- smooth test φ = χ k * g
      let φ : RealConeModel κ ι → ℝ := fun y => χ k y * g y
      have hφ_sm : ContDiff ℝ ∞ φ := (hχ_smooth k).mul hgsm
      have hφ_comp : HasCompactSupport φ := by
        have hsub : tsupport φ ⊆ tsupport (χ k) := tsupport_mul_subset_left
        exact IsCompact.of_isClosed_subset (hχ_comp k).isCompact
          (isClosed_tsupport φ) hsub
      have hφ_reg : tsupport φ ⊆ regularModel κ ι :=
        (tsupport_mul_subset_left.trans (hχ_supp k)).trans (fun y hy => (hVcl_sub (subset_closure hy)).2)
      have hφ_ball : tsupport φ ⊆ ball p (R / 4) :=
        (tsupport_mul_subset_left.trans (hχ_supp k)).trans (fun y hy => (hVcl_sub (subset_closure hy)).1)
      have hφ_mem : MemLp φ 2 volume := hφ_sm.continuous.memLp_of_hasCompactSupport hφ_comp
      -- apply the distribution bound
      have hD := hDist φ hφ_sm hφ_comp hφ_reg hφ_ball
      -- identify ∫ f φ with the L2 pairing
      have hprod_eq : (∫ y, f y * φ y) = ⟪FkLp, hgmem.toLp g⟫_ℝ := by
        have h1 : (fun y => f y * φ y) = fun y => (χ k y * f y) * g y := by
          funext y; simp [φ]; ring
        rw [h1]
        exact (m2_L2_inner_toLp hmem hgmem).symm
      -- norm bound for the test φ
      have hφ_norm_bound : Real.sqrt (∫ y, φ y ^ 2) ≤ Real.sqrt X + δ := by
        have hnormφ_sq : ‖hφ_mem.toLp φ‖ ^ 2 = ∫ y, φ y ^ 2 := m2_L2_norm_toLp_sq hφ_mem
        have hnormφ_nn : 0 ≤ ‖hφ_mem.toLp φ‖ := norm_nonneg _
        have hsqrt_eq : Real.sqrt (∫ y, φ y ^ 2) = ‖hφ_mem.toLp φ‖ := by
          rw [← hnormφ_sq, Real.sqrt_sq hnormφ_nn]
        rw [hsqrt_eq]
        -- χ (g - Fk) norm
        let diffFn : RealConeModel κ ι → ℝ := fun y => χ k y * (g y - χ k y * f y)
        have hdiff_cont : Continuous diffFn :=
          (hχ_smooth k).continuous.mul (hgsm.continuous.sub (hFk_cont k))
        have hdiff_comp : HasCompactSupport diffFn := by
          have hsub : tsupport diffFn ⊆ tsupport (χ k) := tsupport_mul_subset_left
          exact IsCompact.of_isClosed_subset (hχ_comp k).isCompact
            (isClosed_tsupport diffFn) hsub
        have hdiff_mem : MemLp diffFn 2 volume :=
          hdiff_cont.memLp_of_hasCompactSupport hdiff_comp
        have hdiff_bound : ‖hdiff_mem.toLp diffFn‖ ≤ δ := by
          have hRnorm : ‖hgmem.toLp g - FkLp‖ ^ 2 =
              ∫ y, (g y - χ k y * f y) ^ 2 := by
            have h1 : hgmem.toLp g - FkLp =
                (hgmem.sub hmem).toLp (g - fun y => χ k y * f y) := by
              dsimp only [FkLp]
              rw [← MemLp.toLp_sub hgmem hmem]
            rw [h1]
            simpa [Pi.sub_apply] using m2_L2_norm_toLp_sq (hgmem.sub hmem)
          have hsq_le : ‖hdiff_mem.toLp diffFn‖ ^ 2 ≤ ‖hgmem.toLp g - FkLp‖ ^ 2 := by
            rw [m2_L2_norm_toLp_sq hdiff_mem, hRnorm]
            refine integral_mono_ae ?_ ?_ ?_
            · exact (memLp_two_iff_integrable_sq hdiff_mem.aestronglyMeasurable).mp hdiff_mem
            · exact (memLp_two_iff_integrable_sq (hgmem.sub hmem).aestronglyMeasurable).mp (hgmem.sub hmem)
            · refine Eventually.of_forall fun y => ?_
              dsimp only
              have hχle : χ k y ^ 2 ≤ 1 := by
                have h1 := (hχ_01 k y).1
                have h2 := (hχ_01 k y).2
                nlinarith
              have : (χ k y * (g y - χ k y * f y)) ^ 2 =
                  χ k y ^ 2 * (g y - χ k y * f y) ^ 2 := by ring
              rw [this]
              nlinarith [sq_nonneg (g y - χ k y * f y)]
          have hdist_norm : ‖hgmem.toLp g - FkLp‖ ≤ δ := by
            have h1 : dist G FkLp ≤ δ := by simpa [Metric.mem_closedBall] using hGdist
            rw [hG_eq] at h1
            simpa [dist_eq_norm] using h1
          have hsq_le' : ‖hdiff_mem.toLp diffFn‖ ^ 2 ≤ δ ^ 2 :=
            hsq_le.trans (pow_le_pow_left₀ (norm_nonneg _) hdist_norm 2)
          have hdiff_nn : 0 ≤ ‖hdiff_mem.toLp diffFn‖ := norm_nonneg _
          nlinarith
        -- χ Fk = χ^2 f norm squared ≤ X
        let G2 : RealConeModel κ ι → ℝ := fun y => χ k y * (χ k y * f y)
        have hG2_cont : Continuous G2 := (hχ_smooth k).continuous.mul (hFk_cont k)
        have hG2_comp : HasCompactSupport G2 := by
          have hsub : tsupport G2 ⊆ tsupport (χ k) := tsupport_mul_subset_left
          exact IsCompact.of_isClosed_subset (hχ_comp k).isCompact
            (isClosed_tsupport G2) hsub
        have hG2_mem : MemLp G2 2 volume := hG2_cont.memLp_of_hasCompactSupport hG2_comp
        have hG2_bound : ‖hG2_mem.toLp G2‖ ≤ Real.sqrt X := by
          have hsq : ‖hG2_mem.toLp G2‖ ^ 2 = ∫ y, G2 y ^ 2 := m2_L2_norm_toLp_sq hG2_mem
          have hle : (∫ y, G2 y ^ 2) ≤ X := by
            have hsupp : (∫ y, G2 y ^ 2) = ∫ y in V, G2 y ^ 2 := by
              symm
              refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
              intro y hy
              have hy' : y ∉ tsupport (χ k) := fun h => hy (hχ_supp k h)
              have hχy : χ k y = 0 := image_eq_zero_of_notMem_tsupport hy'
              simp [G2, hχy]
            rw [hsupp]
            dsimp only [X]
            refine integral_mono_ae ?_ ?_ ?_
            · exact (hG2_mem.integrable_sq).integrableOn
            · exact hIntCl.mono_set subset_closure
            · refine Eventually.of_forall fun y => ?_
              dsimp only
              have hχle : χ k y ^ 2 ≤ 1 := by
                have h1 := (hχ_01 k y).1
                have h2 := (hχ_01 k y).2
                nlinarith
              have hG2eq : G2 y ^ 2 = χ k y ^ 4 * f y ^ 2 := by
                simp [G2]; ring
              have hχ4 : χ k y ^ 4 ≤ 1 := by
                have h2 := (hχ_01 k y).2
                have h1 := (hχ_01 k y).1
                nlinarith [sq_nonneg (χ k y)]
              rw [hG2eq]
              have hf2 : 0 ≤ f y ^ 2 := sq_nonneg _
              nlinarith
          have hsq' : ‖hG2_mem.toLp G2‖ ^ 2 ≤ X := by rw [hsq]; exact hle
          exact (Real.le_sqrt (norm_nonneg _) hX0).mpr hsq'
        -- triangle inequality: φ = diffFn + G2
        have hdecomp : hφ_mem.toLp φ = hdiff_mem.toLp diffFn + hG2_mem.toLp G2 := by
          apply Lp.ext
          filter_upwards [hφ_mem.coeFn_toLp, hdiff_mem.coeFn_toLp,
            hG2_mem.coeFn_toLp, Lp.coeFn_add (hdiff_mem.toLp diffFn) (hG2_mem.toLp G2)] with y h1 h2 h3 h4
          rw [h4, Pi.add_apply, h1, h2, h3]
          simp only [φ, diffFn, G2]
          ring
        calc ‖hφ_mem.toLp φ‖
            = ‖hdiff_mem.toLp diffFn + hG2_mem.toLp G2‖ := by rw [hdecomp]
          _ ≤ ‖hdiff_mem.toLp diffFn‖ + ‖hG2_mem.toLp G2‖ := norm_add_le _ _
          _ ≤ δ + Real.sqrt X := add_le_add hdiff_bound hG2_bound
          _ = Real.sqrt X + δ := by ring
      -- lower bound on the L2 pairing
      have hpair_lower : ‖FkLp‖ ^ 2 - δ * ‖FkLp‖ ≤ ⟪FkLp, hgmem.toLp g⟫_ℝ := by
        have hdiff := norm_inner_le_norm (𝕜 := ℝ) FkLp (hgmem.toLp g - FkLp)
        have hnorm_diff : ‖hgmem.toLp g - FkLp‖ ≤ δ := by
          have h1 : dist G FkLp ≤ δ := by simpa [Metric.mem_closedBall] using hGdist
          rw [hG_eq] at h1
          simpa [dist_eq_norm] using h1
        have hinner_eq : ⟪FkLp, hgmem.toLp g⟫_ℝ =
            ⟪FkLp, FkLp⟫_ℝ + ⟪FkLp, hgmem.toLp g - FkLp⟫_ℝ := by
          rw [← inner_add_right]
          congr 1
          abel
        have hself : ⟪FkLp, FkLp⟫_ℝ = ‖FkLp‖ ^ 2 := real_inner_self_eq_norm_sq FkLp
        have hlow : - (δ * ‖FkLp‖) ≤ ⟪FkLp, hgmem.toLp g - FkLp⟫_ℝ := by
          have h1 : |⟪FkLp, hgmem.toLp g - FkLp⟫_ℝ| ≤ δ * ‖FkLp‖ := by
            calc |⟪FkLp, hgmem.toLp g - FkLp⟫_ℝ|
                ≤ ‖FkLp‖ * ‖hgmem.toLp g - FkLp‖ := by
                  simpa [Real.norm_eq_abs] using hdiff
              _ ≤ ‖FkLp‖ * δ := by
                  exact mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg _)
              _ = δ * ‖FkLp‖ := by ring
          exact (abs_le.mp h1).1
        rw [hinner_eq, hself]
        linarith
      -- upper bound
      have hupper : ⟪FkLp, hgmem.toLp g⟫_ℝ ≤ M * (Real.sqrt X + δ) := by
        have h1 : ⟪FkLp, hgmem.toLp g⟫_ℝ ≤ |⟪FkLp, hgmem.toLp g⟫_ℝ| := le_abs_self _
        have h2 : |⟪FkLp, hgmem.toLp g⟫_ℝ| = |∫ y, f y * φ y| := by
          rw [← hprod_eq]
        rw [h2] at h1
        exact h1.trans (hD.trans (mul_le_mul_of_nonneg_left hφ_norm_bound hM))
      have hcomb : ‖FkLp‖ ^ 2 ≤ M * Real.sqrt X + δ * (‖FkLp‖ + M) := by
        have h3 := hpair_lower.trans hupper
        nlinarith
      have hdelta_le : δ * (‖FkLp‖ + M) ≤ ε := by
        dsimp [δ]
        have hnonneg1 : 0 ≤ ‖FkLp‖ + M := by positivity
        have hle1 : ‖FkLp‖ + M ≤ ‖FkLp‖ + M + 1 := by linarith
        calc ε / (‖FkLp‖ + M + 1) * (‖FkLp‖ + M)
            ≤ ε / (‖FkLp‖ + M + 1) * (‖FkLp‖ + M + 1) := by
              gcongr
          _ = ε := by field_simp [hden.ne']
      linarith
    have hmain : ‖FkLp‖ ^ 2 ≤ M * Real.sqrt X := m2_le_of_forall_pos_le_add hbound_eps
    rwa [hnorm_sq] at hmain
  -- integrate on K k using χ = 1
  have hK_bound : ∀ k, (∫ y in K k, f y ^ 2) ≤ M * Real.sqrt X := by
    intro k
    have hmem := hFk_mem k
    have hsq_int : Integrable (fun y => (χ k y * f y) ^ 2) volume := hmem.integrable_sq
    have h1 : (∫ y in K k, f y ^ 2) = ∫ y in K k, (χ k y * f y) ^ 2 := by
      refine setIntegral_congr_fun (hKmeas k) ?_
      intro y hy
      have := hχ_one k y hy
      simp [this]
    have h2 : (∫ y in K k, (χ k y * f y) ^ 2) ≤ ∫ y in V, (χ k y * f y) ^ 2 := by
      refine setIntegral_mono_set (hsq_int.integrableOn) (Eventually.of_forall fun y => sq_nonneg _)
        (Eventually.of_forall (hKsub k))
    have h3 : (∫ y in V, (χ k y * f y) ^ 2) = ∫ y, (χ k y * f y) ^ 2 := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
      intro y hy
      have hy' : y ∉ tsupport (χ k) := fun h => hy (hχ_supp k h)
      have hχy : χ k y = 0 := image_eq_zero_of_notMem_tsupport hy'
      simp [hχy]
    calc (∫ y in K k, f y ^ 2)
        = ∫ y in K k, (χ k y * f y) ^ 2 := h1
      _ ≤ ∫ y in V, (χ k y * f y) ^ 2 := h2
      _ = ∫ y, (χ k y * f y) ^ 2 := h3
      _ ≤ M * Real.sqrt X := hkey k
  -- monotone convergence on `K k`
  have hunion : (⋃ k, K k) = V := by
    ext y
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
      exact hKsub k hk
    · intro hy
      obtain ⟨k, hk⟩ := hKunion y hy
      exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hmono_int : Tendsto (fun k => ∫ y in K k, f y ^ 2) atTop (𝓝 X) := by
    dsimp only [X]
    rw [← hunion]
    refine tendsto_setIntegral_of_monotone hKmeas hKmono ?_
    rw [hunion]
    exact hIntV
  have hconst : Tendsto (fun _ : ℕ => M * Real.sqrt X) atTop (𝓝 (M * Real.sqrt X)) :=
    tendsto_const_nhds
  have hXle : X ≤ M * Real.sqrt X :=
    le_of_tendsto_of_tendsto hmono_int hconst (Eventually.of_forall hK_bound)
  -- conclude X ≤ M²
  change X ≤ M ^ 2
  have hsqX : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt hX0
  have hXle' : Real.sqrt X * Real.sqrt X ≤ M * Real.sqrt X := by
    calc Real.sqrt X * Real.sqrt X = X := by rw [← sq, hsqX]
      _ ≤ M * Real.sqrt X := hXle
  by_cases hs : Real.sqrt X = 0
  · have hXz : X = 0 := by
      rw [← hsqX, hs]; ring
    rw [hXz]
    exact sq_nonneg M
  · have hspos : 0 < Real.sqrt X := lt_of_le_of_ne (Real.sqrt_nonneg X) (Ne.symm hs)
    have hle' : Real.sqrt X ≤ M := by
      have hh : Real.sqrt X * Real.sqrt X ≤ Real.sqrt X * M := by
        calc Real.sqrt X * Real.sqrt X ≤ M * Real.sqrt X := hXle'
          _ = Real.sqrt X * M := mul_comm _ _
      exact le_of_mul_le_mul_left hh hspos
    calc X = (Real.sqrt X) ^ 2 := hsqX.symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg X) hle' 2

end ConicalKahler.Sobolev.M2VertexLimit

-- ===== M2Cover =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M2VertexLimit

open RealConeModel
open ConicalKahler.Sobolev

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

noncomputable def m2rO (R : ℝ) (n : ℕ) : ℝ :=
  R / 4 * (((n : ℝ) + 1) / ((n : ℝ) + 2))

noncomputable def m2cO (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

noncomputable def m2rI (R : ℝ) (n k : ℕ) : ℝ :=
  m2rO R n * (((k : ℝ) + 1) / ((k : ℝ) + 2))

noncomputable def m2rM (R : ℝ) (n k : ℕ) : ℝ :=
  m2rO R n * ((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 4))

noncomputable def m2cIn (n k : ℕ) : ℝ := m2cO n + 1 / ((k : ℝ) + 2)

noncomputable def m2cK (n k : ℕ) : ℝ := m2cO n + 1 / ((k : ℝ) + 1)

noncomputable def m2V (p : RealConeModel κ ι) (R : ℝ) (n : ℕ) : Set (RealConeModel κ ι) :=
  ball p (m2rO R n) ∩ ⋂ a : κ, {y : RealConeModel κ ι | m2cO n < ‖y.cone a‖}

noncomputable def m2K (p : RealConeModel κ ι) (R : ℝ) (n k : ℕ) : Set (RealConeModel κ ι) :=
  closedBall p (m2rI R n k) ∩ ⋂ a : κ, {y : RealConeModel κ ι | m2cK n k ≤ ‖y.cone a‖}

lemma m2rO_pos {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < m2rO R n := by
  dsimp only [m2rO]
  positivity

lemma m2rO_lt_quarter {R : ℝ} (hR : 0 < R) (n : ℕ) : m2rO R n < R / 4 := by
  dsimp only [m2rO]
  have hratio : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    norm_num
  have hpos : 0 < R / 4 := by positivity
  calc R / 4 * (((n : ℝ) + 1) / ((n : ℝ) + 2)) < R / 4 * 1 := by
        exact mul_lt_mul_of_pos_left hratio hpos
    _ = R / 4 := by ring

lemma m2cO_pos (n : ℕ) : 0 < m2cO n := by
  dsimp only [m2cO]
  positivity

lemma m2rI_pos {R : ℝ} (hR : 0 < R) (n k : ℕ) : 0 < m2rI R n k := by
  dsimp only [m2rI]
  have h1 := m2rO_pos hR n
  positivity

lemma m2rI_lt_rM {R : ℝ} (hR : 0 < R) (n k : ℕ) : m2rI R n k < m2rM R n k := by
  dsimp only [m2rI, m2rM]
  apply mul_lt_mul_of_pos_left _ (m2rO_pos hR n)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma m2rM_lt_rO {R : ℝ} (hR : 0 < R) (n k : ℕ) : m2rM R n k < m2rO R n := by
  dsimp only [m2rM]
  have hratio : (2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 4) < 1 := by
    rw [div_lt_one (by positivity)]
    norm_num
  have hpos := m2rO_pos hR n
  calc m2rO R n * ((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 4))
      < m2rO R n * 1 := mul_lt_mul_of_pos_left hratio hpos
    _ = m2rO R n := by ring

lemma m2cIn_pos (n k : ℕ) : 0 < m2cIn n k := by
  dsimp only [m2cIn]
  have := m2cO_pos n
  positivity

lemma m2cIn_lt_cK (n k : ℕ) : m2cIn n k < m2cK n k := by
  dsimp only [m2cIn, m2cK]
  have h : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

lemma m2cO_lt_cIn (n k : ℕ) : m2cO n < m2cIn n k := by
  dsimp only [m2cIn]
  have : 0 < 1 / ((k : ℝ) + 2) := by positivity
  linarith

lemma m2cO_lt_cK (n k : ℕ) : m2cO n < m2cK n k := by
  dsimp only [m2cK]
  have : 0 < 1 / ((k : ℝ) + 1) := by positivity
  linarith

lemma m2V_open (p : RealConeModel κ ι) (R : ℝ) (n : ℕ) : IsOpen (m2V p R n) := by
  dsimp only [m2V]
  refine Metric.isOpen_ball.inter ?_
  refine isOpen_iInter_of_finite fun a => ?_
  exact isOpen_lt continuous_const (continuous_norm.comp (coneProj (ι := ι) a).continuous)

lemma m2V_subset (p : RealConeModel κ ι) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    m2V p R n ⊆ ball p (R / 4) ∩ regularModel κ ι := by
  intro y hy
  refine ⟨?_, ?_⟩
  · have hyball : y ∈ ball p (m2rO R n) := hy.1
    have hlt : m2rO R n < R / 4 := m2rO_lt_quarter hR n
    exact Metric.ball_subset_ball hlt.le hyball
  · intro a
    have hmem : y ∈ {z : RealConeModel κ ι | m2cO n < ‖z.cone a‖} :=
      mem_iInter.mp hy.2 a
    have hpos : 0 < m2cO n := m2cO_pos n
    exact norm_ne_zero_iff.mp (ne_of_gt (lt_trans hpos hmem))

lemma m2V_mono (p : RealConeModel κ ι) {R : ℝ} (hR : 0 < R) :
    Monotone (m2V p R) := by
  intro n m hnm y hy
  refine ⟨?_, ?_⟩
  · have hyball : y ∈ ball p (m2rO R n) := hy.1
    have hrle : m2rO R n ≤ m2rO R m := by
      dsimp only [m2rO]
      have hpos : 0 < R / 4 := by positivity
      apply mul_le_mul_of_nonneg_left _ hpos.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      nlinarith
    exact Metric.ball_subset_ball hrle hyball
  · refine mem_iInter.mpr fun a => ?_
    have hmem : y ∈ {z : RealConeModel κ ι | m2cO n < ‖z.cone a‖} :=
      mem_iInter.mp hy.2 a
    have hcle : m2cO m ≤ m2cO n := by
      dsimp only [m2cO]
      have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact lt_of_le_of_lt hcle hmem

lemma m2V_closure_subset (p : RealConeModel κ ι) (R : ℝ) (n : ℕ) :
    closure (m2V p R n) ⊆ closedBall p (m2rO R n) ∩
      ⋂ a : κ, {y : RealConeModel κ ι | m2cO n ≤ ‖y.cone a‖} := by
  refine closure_minimal ?_ ?_
  · intro y hy
    refine ⟨Metric.ball_subset_closedBall hy.1, ?_⟩
    refine mem_iInter.mpr fun a => ?_
    have hmem : y ∈ {z : RealConeModel κ ι | m2cO n < ‖z.cone a‖} := mem_iInter.mp hy.2 a
    change m2cO n < ‖y.cone a‖ at hmem
    exact le_of_lt hmem
  · refine IsClosed.inter isClosed_closedBall ?_
    refine isClosed_iInter fun a => ?_
    exact isClosed_le continuous_const (continuous_norm.comp (coneProj (ι := ι) a).continuous)

lemma m2V_closure_compact (p : RealConeModel κ ι) (R : ℝ) (n : ℕ) :
    IsCompact (closure (m2V p R n)) := by
  have hsub : closure (m2V p R n) ⊆ closedBall p (m2rO R n) :=
    (m2V_closure_subset p R n).trans inter_subset_left
  exact IsCompact.of_isClosed_subset (isCompact_closedBall p (m2rO R n))
    _root_.isClosed_closure hsub

lemma m2V_closure_subset_ball (p : RealConeModel κ ι) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    closure (m2V p R n) ⊆ ball p (R / 4) ∩ regularModel κ ι := by
  intro y hy
  have hsub := m2V_closure_subset p R n hy
  refine ⟨?_, ?_⟩
  · have hcl : y ∈ closedBall p (m2rO R n) := hsub.1
    have hlt : m2rO R n < R / 4 := m2rO_lt_quarter hR n
    have hd : dist y p ≤ m2rO R n := by simpa [Metric.mem_closedBall] using hcl
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt hd hlt
  · intro a
    have hmem : y ∈ {z : RealConeModel κ ι | m2cO n ≤ ‖z.cone a‖} :=
      mem_iInter.mp hsub.2 a
    have hpos : 0 < m2cO n := m2cO_pos n
    exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hpos hmem))

lemma m2_exists_min_cone_pos {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    ∃ m0 : ℝ, 0 < m0 ∧ ∀ a : κ, m0 ≤ ‖y.cone a‖ := by
  classical
  by_cases hne : Nonempty κ
  · obtain ⟨a0, -, ha0⟩ :=
      Finset.exists_min_image (Finset.univ : Finset κ) (fun a => ‖y.cone a‖)
        Finset.univ_nonempty
    refine ⟨‖y.cone a0‖, ?_, fun a => ha0 a (Finset.mem_univ a)⟩
    exact norm_pos_iff.mpr (hy a0)
  · have hempty : IsEmpty κ := not_nonempty_iff.mp hne
    refine ⟨1, by norm_num, fun a => isEmptyElim a⟩

lemma m2V_cover_ball (p : RealConeModel κ ι) {R : ℝ} (hR : 0 < R) :
    ∀ y ∈ ball p (R / 4) ∩ regularModel κ ι, ∃ n : ℕ, y ∈ m2V p R n := by
  intro y hy
  obtain ⟨m0, hm0pos, hm0le⟩ := m2_exists_min_cone_pos hy.2
  have hd : ‖y - p‖ < R / 4 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy.1
  have hR4 : 0 < R / 4 := by positivity
  have heps1 : 0 < (R / 4 - ‖y - p‖) / (R / 4) := div_pos (by linarith) hR4
  have heps : 0 < min ((R / 4 - ‖y - p‖) / (R / 4)) m0 := lt_min heps1 hm0pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) heps
  have hn1 : 1 / ((n : ℝ) + 1) < (R / 4 - ‖y - p‖) / (R / 4) :=
    lt_of_lt_of_le hn (min_le_left _ _)
  have hn2 : 1 / ((n : ℝ) + 1) < m0 :=
    lt_of_lt_of_le hn (min_le_right _ _)
  have hδ : 1 / ((n : ℝ) + 2) < (R / 4 - ‖y - p‖) / (R / 4) := by
    have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact lt_trans hlt hn1
  refine ⟨n, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hr : m2rO R n = R / 4 * (1 - 1 / ((n : ℝ) + 2)) := by
      dsimp only [m2rO]
      field_simp
      ring
    rw [hr]
    have h1 : R / 4 * (1 / ((n : ℝ) + 2)) < R / 4 * ((R / 4 - ‖y - p‖) / (R / 4)) :=
      mul_lt_mul_of_pos_left hδ hR4
    have h2 : R / 4 * ((R / 4 - ‖y - p‖) / (R / 4)) = R / 4 - ‖y - p‖ := by
      field_simp [hR4.ne']
    rw [h2] at h1
    nlinarith
  · refine mem_iInter.mpr fun a => ?_
    change m2cO n < ‖y.cone a‖
    dsimp only [m2cO]
    exact lt_of_lt_of_le hn2 (hm0le a)


lemma m2K_closed (p : RealConeModel κ ι) (R : ℝ) (n k : ℕ) :
    IsClosed (m2K p R n k) := by
  refine IsClosed.inter isClosed_closedBall ?_
  exact isClosed_iInter fun a =>
    isClosed_le continuous_const (continuous_norm.comp (coneProj (ι := ι) a).continuous)

lemma m2K_compact (p : RealConeModel κ ι) (R : ℝ) (n k : ℕ) :
    IsCompact (m2K p R n k) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall p (m2rI R n k))
    (m2K_closed p R n k) inter_subset_left

lemma m2K_measurable (p : RealConeModel κ ι) (R : ℝ) (n k : ℕ) :
    MeasurableSet (m2K p R n k) := (m2K_closed p R n k).measurableSet

lemma m2K_subset_V (p : RealConeModel κ ι) {R : ℝ} (hR : 0 < R) (n k : ℕ) :
    m2K p R n k ⊆ m2V p R n := by
  intro y hy
  refine ⟨?_, ?_⟩
  · have hyb : y ∈ closedBall p (m2rI R n k) := hy.1
    have hlt : m2rI R n k < m2rO R n := lt_trans (m2rI_lt_rM hR n k) (m2rM_lt_rO hR n k)
    have hd : dist y p ≤ m2rI R n k := by simpa [Metric.mem_closedBall] using hyb
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hd hlt)
  · refine mem_iInter.mpr fun a => ?_
    change m2cO n < ‖y.cone a‖
    have hmem : y ∈ {z : RealConeModel κ ι | m2cK n k ≤ ‖z.cone a‖} :=
      mem_iInter.mp hy.2 a
    change m2cK n k ≤ ‖y.cone a‖ at hmem
    exact lt_of_lt_of_le (m2cO_lt_cK n k) hmem

lemma m2K_mono (p : RealConeModel κ ι) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    Monotone (m2K p R n) := by
  intro k l hkl y hy
  refine ⟨?_, ?_⟩
  · have hyb : y ∈ closedBall p (m2rI R n k) := hy.1
    have hrle : m2rI R n k ≤ m2rI R n l := by
      dsimp only [m2rI]
      apply mul_le_mul_of_nonneg_left _ (m2rO_pos hR n).le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hkl' : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
      nlinarith
    exact Metric.closedBall_subset_closedBall hrle hyb
  · refine mem_iInter.mpr fun a => ?_
    change m2cK n l ≤ ‖y.cone a‖
    have hmem : y ∈ {z : RealConeModel κ ι | m2cK n k ≤ ‖z.cone a‖} :=
      mem_iInter.mp hy.2 a
    change m2cK n k ≤ ‖y.cone a‖ at hmem
    have hcle : m2cK n l ≤ m2cK n k := by
      dsimp only [m2cK]
      have hkl' : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
      have hden : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by linarith
      have hdiv : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hden
      linarith
    exact le_trans hcle hmem

lemma m2K_cover_V (p : RealConeModel κ ι) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∀ y ∈ m2V p R n, ∃ k : ℕ, y ∈ m2K p R n k := by
  intro y hy
  have hd : ‖y - p‖ < m2rO R n := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy.1
  have hrpos : 0 < m2rO R n := m2rO_pos hR n
  have hepsR : 0 < (m2rO R n - ‖y - p‖) / m2rO R n := div_pos (by linarith) hrpos
  by_cases hne : Nonempty κ
  · obtain ⟨a0, -, ha0⟩ :=
      Finset.exists_min_image (Finset.univ : Finset κ) (fun a => ‖y.cone a‖)
        Finset.univ_nonempty
    let m0 : ℝ := ‖y.cone a0‖
    have hm0pos : 0 < m0 := norm_pos_iff.mpr (by
      have hmem : y ∈ {z : RealConeModel κ ι | m2cO n < ‖z.cone a0‖} :=
        mem_iInter.mp hy.2 a0
      change m2cO n < ‖y.cone a0‖ at hmem
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_trans (m2cO_pos n) hmem)))
    have hcm : 0 < m0 - m2cO n := by
      have hmem : y ∈ {z : RealConeModel κ ι | m2cO n < ‖z.cone a0‖} :=
        mem_iInter.mp hy.2 a0
      change m2cO n < ‖y.cone a0‖ at hmem
      dsimp only [m0]; linarith
    have heps : 0 < min ((m2rO R n - ‖y - p‖) / m2rO R n) (m0 - m2cO n) := lt_min_iff.mpr ⟨hepsR, hcm⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) heps
    have hk1 : 1 / ((k : ℝ) + 1) < (m2rO R n - ‖y - p‖) / m2rO R n :=
      lt_of_lt_of_le hk (min_le_left ((m2rO R n - ‖y - p‖) / m2rO R n) (m0 - m2cO n))
    have hk2 : 1 / ((k : ℝ) + 1) < m0 - m2cO n :=
      lt_of_lt_of_le hk (min_le_right ((m2rO R n - ‖y - p‖) / m2rO R n) (m0 - m2cO n))
    refine ⟨k, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hr : m2rI R n k = m2rO R n * (1 - 1 / ((k : ℝ) + 2)) := by
        dsimp only [m2rI]
        field_simp
        ring
      rw [hr]
      have hlt1 : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hlt2 : 1 / ((k : ℝ) + 2) < (m2rO R n - ‖y - p‖) / m2rO R n := by
        calc 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) := hlt1
          _ < (m2rO R n - ‖y - p‖) / m2rO R n := hk1
      have h1 : m2rO R n * (1 / ((k : ℝ) + 2)) <
          m2rO R n * ((m2rO R n - ‖y - p‖) / m2rO R n) :=
        mul_lt_mul_of_pos_left hlt2 hrpos
      have h2 : m2rO R n * ((m2rO R n - ‖y - p‖) / m2rO R n) =
          m2rO R n - ‖y - p‖ := by field_simp [hrpos.ne']
      rw [h2] at h1
      nlinarith
    · refine mem_iInter.mpr fun a => ?_
      change m2cK n k ≤ ‖y.cone a‖
      have hnorm : m0 ≤ ‖y.cone a‖ := ha0 a (Finset.mem_univ a)
      have hck : m2cK n k ≤ m0 := by
        dsimp only [m2cK]
        have : 1 / ((k : ℝ) + 1) < m0 - m2cO n := hk2
        linarith
      exact le_trans hck hnorm
  · have hempty : IsEmpty κ := not_nonempty_iff.mp hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) hepsR
    refine ⟨k, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hr : m2rI R n k = m2rO R n * (1 - 1 / ((k : ℝ) + 2)) := by
        dsimp only [m2rI]
        field_simp
        ring
      rw [hr]
      have hlt1 : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hlt2 : 1 / ((k : ℝ) + 2) < (m2rO R n - ‖y - p‖) / m2rO R n := by
        calc 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) := hlt1
          _ < (m2rO R n - ‖y - p‖) / m2rO R n := hk
      have h1 : m2rO R n * (1 / ((k : ℝ) + 2)) <
          m2rO R n * ((m2rO R n - ‖y - p‖) / m2rO R n) :=
        mul_lt_mul_of_pos_left hlt2 hrpos
      have h2 : m2rO R n * ((m2rO R n - ‖y - p‖) / m2rO R n) =
          m2rO R n - ‖y - p‖ := by field_simp [hrpos.ne']
      rw [h2] at h1
      nlinarith
    · refine mem_iInter.mpr fun a => isEmptyElim a

lemma m2_exists_chi (p : RealConeModel κ ι) {R : ℝ} (hR : 0 < R) (n k : ℕ) :
    ∃ χ : RealConeModel κ ι → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      tsupport χ ⊆ m2V p R n ∧
      (∀ y ∈ m2K p R n k, χ y = 1) := by
  have hr0 : 0 < m2rI R n k := m2rI_pos hR n k
  have hr : m2rI R n k < m2rM R n k := m2rI_lt_rM hR n k
  have hc0 : 0 < m2cIn n k := m2cIn_pos n k
  have hc : m2cIn n k < m2cK n k := m2cIn_lt_cK n k
  obtain ⟨χ, hχsm, hχcomp, hχ01, hχsupp, hχone⟩ :=
    m2_exists_smooth_cutoff p hr0 hr hc0 hc
  refine ⟨χ, hχsm, hχcomp, hχ01, ?_, ?_⟩
  · intro y hy
    have hy' := hχsupp hy
    refine ⟨?_, ?_⟩
    · have hcl : y ∈ closedBall p (m2rM R n k) := hy'.1
      have hlt : m2rM R n k < m2rO R n := m2rM_lt_rO hR n k
      have hd : dist y p ≤ m2rM R n k := by simpa [Metric.mem_closedBall] using hcl
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt hd hlt
    · refine mem_iInter.mpr fun a => ?_
      have hmem : y ∈ {z : RealConeModel κ ι | m2cIn n k ≤ ‖z.cone a‖} :=
        mem_iInter.mp hy'.2 a
      change m2cIn n k ≤ ‖y.cone a‖ at hmem
      change m2cO n < ‖y.cone a‖
      exact lt_of_lt_of_le (m2cO_lt_cIn n k) hmem
  · intro y hy
    have hyK : y ∈ closedBall p (m2rI R n k) ∩
        ⋂ a : κ, {z : RealConeModel κ ι | m2cK n k ≤ ‖z.cone a‖} := by
      simpa only [m2K] using hy
    exact hχone y hyK

end ConicalKahler.Sobolev.M2VertexLimit

-- ===== M2OpenCover =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M2VertexLimit

open RealConeModel
open ConicalKahler.Sobolev

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma m2_integral_sq_le_of_open_cover [NeZero d]
    {p : RealConeModel κ ι} {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    {f : RealConeModel κ ι → ℝ}
    (hf : ContinuousOn f (ball p (R / 4) ∩ regularModel κ ι))
    {V : ℕ → Set (RealConeModel κ ι)}
    (hVopen : ∀ n, IsOpen (V n))
    (hVmono : Monotone V)
    (hVsub : ∀ n, V n ⊆ ball p (R / 4) ∩ regularModel κ ι)
    (hVcov : ∀ y ∈ ball p (R / 4) ∩ regularModel κ ι, ∃ n, y ∈ V n)
    (hVcl : ∀ n, closure (V n) ⊆ ball p (R / 4) ∩ regularModel κ ι ∧
      IsCompact (closure (V n)))
    (hbound : ∀ n, ∫ y in V n, f y ^ 2 ≤ B) :
    IntegrableOn (fun y => f y ^ 2) (ball p (R / 4)) ∧
      ∫ y in ball p (R / 4), f y ^ 2 ≤ B := by
  classical
  let S : Set (RealConeModel κ ι) := ball p (R / 4)
  let g : RealConeModel κ ι → ℝ := fun y => f y ^ 2
  have hSopen : IsOpen S := Metric.isOpen_ball
  have hSmeas : MeasurableSet S := hSopen.measurableSet
  have hregS : MeasurableSet (S ∩ regularModel κ ι) :=
    hSmeas.inter isOpen_regularModel.measurableSet
  -- measurability of g on S
  have hg_meas_S : AEStronglyMeasurable g (volume.restrict S) := by
    have h1 : ContinuousOn g (S ∩ regularModel κ ι) := by
      have h := hf.mul hf
      change ContinuousOn (fun y => f y * f y) (ball p (R / 4) ∩ regularModel κ ι) at h
      simpa [g, S, sq] using h
    have h2 : AEStronglyMeasurable g (volume.restrict (S ∩ regularModel κ ι)) :=
      h1.aestronglyMeasurable hregS
    have hae : ∀ᵐ y ∂(volume.restrict S), y ∈ regularModel κ ι :=
      ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))
    have hEq : (volume.restrict S).restrict (regularModel κ ι) = volume.restrict S :=
      Measure.restrict_eq_self_of_ae_mem hae
    have hEq2 : volume.restrict (S ∩ regularModel κ ι) =
        (volume.restrict S).restrict (regularModel κ ι) := by
      rw [Measure.restrict_restrict (μ := volume) (s := regularModel κ ι) (t := S)
        isOpen_regularModel.measurableSet]
      rw [Set.inter_comm]
    rw [hEq2, hEq] at h2
    exact h2
  -- integrability on each V n
  have hIntVn : ∀ n, IntegrableOn g (V n) := by
    intro n
    obtain ⟨hclsub, hclcomp⟩ := hVcl n
    have hcont : ContinuousOn g (closure (V n)) := by
      have h := (hf.mono hclsub).mul (hf.mono hclsub)
      change ContinuousOn (fun y => f y * f y) (closure (V n)) at h
      simpa [g, sq] using h
    have hcl : IntegrableOn g (closure (V n)) := hcont.integrableOn_compact hclcomp
    exact hcl.mono_set subset_closure
  -- lintegral bound on V n
  have hLinVn : ∀ n, (∫⁻ y in V n, ENNReal.ofReal (g y)) ≤ ENNReal.ofReal B := by
    intro n
    have hint := hIntVn n
    have hnonneg : 0 ≤ᵐ[volume.restrict (V n)] g :=
      Eventually.of_forall fun y => sq_nonneg (f y)
    have hEq := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    rw [← hEq]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  -- the indicator functions
  let F : ℕ → RealConeModel κ ι → ℝ≥0∞ :=
    fun n => (V n).indicator (fun y => ENNReal.ofReal (g y))
  have hFmeas : ∀ n, AEMeasurable (F n) volume := by
    intro n
    have hgAE : AEMeasurable g (volume.restrict (V n)) :=
      aestronglyMeasurable_iff_aemeasurable.mp (hIntVn n).1
    have hof : AEMeasurable (fun y => ENNReal.ofReal (g y)) (volume.restrict (V n)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hgAE
    have hFn : F n = (V n).indicator (fun y => ENNReal.ofReal (g y)) := rfl
    rw [hFn]
    exact (aemeasurable_indicator_iff (hVopen n).measurableSet).mpr hof
  -- monotonicity
  have hFmono : Monotone F := by
    intro n m hnm
    intro y
    by_cases hy : y ∈ V n
    · have hy' : y ∈ V m := hVmono hnm hy
      simp [F, hy, hy']
    · simp [F, hy]
  -- relation of the sup with the indicator of S
  have hsup_ae : (fun y => ⨆ n, F n y) =ᵐ[volume]
      (S.indicator fun y => ENNReal.ofReal (g y)) := by
    filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hyreg
    by_cases hyS : y ∈ S
    · have hcov := hVcov y ⟨hyS, hyreg⟩
      obtain ⟨N, hN⟩ := hcov
      have hle : ∀ n, F n y ≤ ENNReal.ofReal (g y) := by
        intro n
        by_cases hyn : y ∈ V n
        · simp [F, hyn]
        · simp [F, hyn]
      have hge : ∀ n ≥ N, F n y = ENNReal.ofReal (g y) := by
        intro n hn
        have hyV : y ∈ V n := hVmono hn hN
        simp [F, hyV]
      have hsup : (⨆ n, F n y) = ENNReal.ofReal (g y) := by
        refine le_antisymm (iSup_le hle) ?_
        exact le_iSup_of_le N (le_of_eq (hge N le_rfl).symm)
      simpa [Set.indicator_of_mem, hyS] using hsup
    · have hall : ∀ n, F n y = 0 := by
        intro n
        have hyV : y ∉ V n := fun h => hyS (hVsub n h).1
        simp [F, hyV]
      simp [Set.indicator_of_notMem, hyS, hall]
  -- lintegral computation
  have hLintegral_bound : (∫⁻ y in S, ENNReal.ofReal (g y)) ≤ ENNReal.ofReal B := by
    have h1 : (∫⁻ y in S, ENNReal.ofReal (g y)) =
        ∫⁻ y, S.indicator (fun y => ENNReal.ofReal (g y)) y := by
      rw [← lintegral_indicator hSmeas]
    have h2 : (∫⁻ y, S.indicator (fun y => ENNReal.ofReal (g y)) y) =
        ∫⁻ y, ⨆ n, F n y := by
      refine lintegral_congr_ae ?_
      filter_upwards [hsup_ae] with y hy
      exact hy.symm
    rw [h1, h2]
    have hsup_meas : ∀ n, AEMeasurable (F n) volume := hFmeas
    have hmono_ae : Monotone F := hFmono
    rw [lintegral_iSup' hFmeas
      (Eventually.of_forall fun y n m hnm => hFmono hnm y)]
    refine iSup_le fun n => ?_
    have hFn_eq : (∫⁻ y, F n y) = ∫⁻ y in V n, ENNReal.ofReal (g y) := by
      dsimp only [F]
      exact lintegral_indicator (hVopen n).measurableSet (fun y => ENNReal.ofReal (g y))
    rw [hFn_eq]
    exact hLinVn n
  -- finite integral and integrability
  have hfinite : HasFiniteIntegral g (volume.restrict S) := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => sq_nonneg (f y))]
    exact hLintegral_bound.trans_lt ENNReal.ofReal_lt_top
  have hIntS : IntegrableOn g S := ⟨hg_meas_S, hfinite⟩
  refine ⟨?_, ?_⟩
  · -- integrability on S (definitional)
    simpa [S, g, IntegrableOn, Measure.restrict_restrict] using hIntS
  · have hreal : ENNReal.ofReal (∫ y in S, g y) = ∫⁻ y in S, ENNReal.ofReal (g y) :=
      ofReal_integral_eq_lintegral_ofReal hIntS (Eventually.of_forall fun y => sq_nonneg (f y))
    have hreal_le : ENNReal.ofReal (∫ y in S, g y) ≤ ENNReal.ofReal B := by
      rw [hreal]; exact hLintegral_bound
    have hle : ∫ y in S, g y ≤ B := by
      have h1 := hreal_le
      rwa [ENNReal.ofReal_le_ofReal_iff hB] at h1
    simpa [S, g] using hle

end ConicalKahler.Sobolev.M2VertexLimit

