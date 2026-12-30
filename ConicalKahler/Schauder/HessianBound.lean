module

public import ConicalKahler.Schauder.Regularity
public import ConicalKahler.Schauder.HarmonicBound
public import ConicalKahler.Schauder.ProductBochner
public import ConicalKahler.Sobolev.Classical
public import ConicalKahler.Schauder.HessianVertexSmooth
public import ConicalKahler.Schauder.HessianVertexGeneralAux

/-!
# The `L²` bound for the second derivatives

`hessian_bound`, uniform in the centre of the ball. It replaces Prop. 2.5 of the paper. The induction
on the number of cone factors, and the case near the singular set (`hessianBound_near`), are proved.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### `hessian_bound` -/

/-- The estimate of `hessian_bound` at the centre `p` of a ball of radius `R`. -/
def HessianBoundAt (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (C c : ℝ)
    (p : RealConeModel κ ι) (R : ℝ) : Prop :=
  ∀ (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
    (v : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
    (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
    IntegrableOn (fun y => D.eval U y ^ 2) (ball p (c * R)) ∧
    ∫ y in ball p (c * R), D.eval U y ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)

/-- Vertex points, right-hand side smooth and zero near the singular set.

Let `η` be a smooth function of `‖y - p‖ ^ 2 / R ^ 2`, equal to `1` on `ball p (R / 4)` and supported
in `ball p (R / 2)`. Apply `product_bochner` to `η U`: it is `C³` by `IsRep.contDiffOn_three`, and its
derivatives are bounded near the singular set by `harmonic_bound` on balls of a fixed radius.
`exists_caccioppoli_ball_scaled` bounds the gradient term of `Δ (η U)`. -/
theorem hessianBound_vertex_smooth [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, ∀ (p : RealConeModel κ ι) (R ε : ℝ) (f : RealConeModel κ ι → ℝ)
      (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
      (v : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
      (∀ a, p.cone a = 0) → 0 < R → 0 < ε → ContDiff ℝ ∞ f →
      (∀ y, (∃ a, ‖y.cone a‖ < ε) → f y = 0) →
      (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) R)] (fun x => f ((coordIso e).symm x)) →
      (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) (ball p (R / 4)) ∧
      ∫ y in ball p (R / 4), D.eval U y ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
  exact M7VertexSmooth.m7v_hessianBound_vertex_smooth hd β hβ e

set_option maxHeartbeats 4000000

namespace M2VertexLimit

lemma m2_aestronglyMeasurable_of_continuousOn_inter_reg
    {S : Set (RealConeModel κ ι)} (hS : MeasurableSet S)
    {f : RealConeModel κ ι → ℝ}
    (hf : ContinuousOn f (S ∩ regularModel κ ι)) :
    AEStronglyMeasurable f (volume.restrict S) := by
  have h1 := hf.aestronglyMeasurable (μ := volume) (hS.inter isOpen_regularModel.measurableSet)
  have hae : ∀ᵐ y ∂(volume.restrict S), y ∈ regularModel κ ι :=
    ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))
  have hEq : (volume.restrict S).restrict (regularModel κ ι) = volume.restrict S :=
    Measure.restrict_eq_self_of_ae_mem hae
  have hEq2 : volume.restrict (S ∩ regularModel κ ι) =
      (volume.restrict S).restrict (regularModel κ ι) := by
    rw [Measure.restrict_restrict (μ := volume) (s := regularModel κ ι) (t := S)
      isOpen_regularModel.measurableSet]
    rw [Set.inter_comm]
  rwa [hEq2, hEq] at h1

lemma m2_integral_mul_tendsto {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {F : ℕ → Lp ℝ 2 μ} {Flim : Lp ℝ 2 μ}
    (hF : Tendsto F atTop (𝓝 Flim))
    {η : α → ℝ} (hη : MemLp η 2 μ) :
    Tendsto (fun j => ∫ x, (F j : α → ℝ) x * η x ∂μ) atTop
      (𝓝 (∫ x, (Flim : α → ℝ) x * η x ∂μ)) := by
  let Eta : Lp ℝ 2 μ := hη.toLp η
  have hInnerEq : ∀ G : Lp ℝ 2 μ,
      ⟪G, Eta⟫_ℝ = ∫ x, (G : α → ℝ) x * η x ∂μ := by
    intro G
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hη.coeFn_toLp] with x hx
    rw [hx]
    simp
    ring
  have hcont : Continuous (fun z : Lp ℝ 2 μ => ⟪z, Eta⟫_ℝ) := by
    have h := (continuous_inner (𝕜 := ℝ) (E := Lp ℝ 2 μ))
    exact h.comp (continuous_id.prodMk continuous_const)
  have htend : Tendsto (fun j => ⟪F j, Eta⟫_ℝ) atTop (𝓝 ⟪Flim, Eta⟫_ℝ) :=
    (hcont.tendsto Flim).comp hF
  simpa only [hInnerEq] using htend

theorem m2_hessianBound_vertex [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, ∀ (p : RealConeModel κ ι) (R : ℝ), (∀ a, p.cone a = 0) → 0 < R →
      HessianBoundAt β e C (1 / 4) p R := by
  classical
  obtain ⟨Cs, hCs⟩ := hessianBound_vertex_smooth hd β hβ e
  let C : ℝ := max Cs 0
  have hCnonneg : 0 ≤ C := le_max_right _ _
  have hCbound : ∀ (p : RealConeModel κ ι) (R ε : ℝ) (f : RealConeModel κ ι → ℝ)
      (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
      (v : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
      (∀ a, p.cone a = 0) → 0 < R → 0 < ε → ContDiff ℝ ∞ f →
      (∀ y, (∃ a, ‖y.cone a‖ < ε) → f y = 0) →
      (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) R)] (fun x => f ((coordIso e).symm x)) →
      (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) (ball p (R / 4)) ∧
      ∫ y in ball p (R / 4), D.eval U y ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
    intro p R ε f F v U hp hR hε hf hfz hF hv hU D
    obtain ⟨hi, hle⟩ := hCs p R ε f F v U hp hR hε hf hfz hF hv hU D
    refine ⟨hi, hle.trans ?_⟩
    have hnn : 0 ≤ ‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
  refine ⟨C, ?_⟩
  intro p R hp hR
  intro F v U hv hU D
  let Ω : Set 𝔼 := ball (coordIso e p) R
  have hΩpre : coordIso e ⁻¹' Ω = ball p R := by
    ext y
    simp [Ω, Metric.mem_ball, (coordIso e).dist_map]
  have hΩopen : IsOpen Ω := Metric.isOpen_ball
  obtain ⟨fseq, Fseq, hfsm, hfzero, hFae, hFtend⟩ :=
    ConicalKahler.Sobolev.M10VertexApprox.m10_exists_modelSmooth_approx_seq e Ω F
  let z : ℕ → H01 volume Ω := fun j =>
    ConicalKahler.Sobolev.M10VertexApprox.m10ConeSolutionL β e
      (p := coordIso e p) (R := R) hR.le (F - Fseq j)
  let vj : ℕ → L2Pair volume Ω := fun j => v - (z j : L2Pair volume Ω)
  have hvj : ∀ j, (coneCoeff β e).IsWeakSolution (Fseq j) (vj j) := by
    intro j
    exact ConicalKahler.Sobolev.M10VertexApprox.m10_isWeakSolution_sub_coneSolutionL_residual
      β e hR.le hv Fseq j
  have hRepEx : ∀ j, ∃ Uj : RealConeModel κ ι → ℝ, IsRep e (vj j) Uj := by
    intro j
    obtain ⟨α, hα0, hα1, hholder⟩ :=
      swarmLocalHolder_of_contDiff (d := d) e Metric.isOpen_ball (Ω := Ω)
        (f := fseq j) ((hfsm j).contDiffOn)
    exact exists_isRep hd β hβ e Metric.isOpen_ball hα0 hα1 hholder (hFae j) (hvj j)
  choose Uj hUj using hRepEx
  -- the sequence of derivatives and its bound
  let W : ℕ → RealConeModel κ ι → ℝ := fun j y => D.eval (Uj j) y
  let B : ℕ → ℝ := fun j => C * (‖Fseq j‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j).fst‖ ^ 2)
  have hWpair : ∀ j, IntegrableOn (fun y => W j y ^ 2) (ball p (R / 4)) ∧
      ∫ y in ball p (R / 4), W j y ^ 2 ≤ B j := by
    intro j
    obtain ⟨εj, hεj, hfzj⟩ := hfzero j
    have h := hCbound p R εj (fseq j) (Fseq j) (vj j) (Uj j) hp hR hεj
      (hfsm j) hfzj (hFae j) (hvj j) (hUj j) D
    simpa [W, B] using h
  have hWmeas : ∀ j, AEStronglyMeasurable (W j)
      (volume.restrict (ball p (R / 4))) := by
    intro j
    have hcd : ContDiffOn ℝ 2 (Uj j) (ball p R ∩ regularModel κ ι) := by
      have h := (hUj j).contDiffOn
      simpa [hΩpre] using h
    have heval : ContinuousOn (W j) (ball p R ∩ regularModel κ ι) :=
      continuousOn_eval (β := β) D (O := ball p R) Metric.isOpen_ball hcd
    have hsmall : ContinuousOn (W j) (ball p (R / 4) ∩ regularModel κ ι) := by
      refine heval.mono ?_
      rintro y ⟨hy, hyr⟩
      exact ⟨Metric.ball_subset_ball (by linarith : R / 4 ≤ R) hy, hyr⟩
    exact m2_aestronglyMeasurable_of_continuousOn_inter_reg Metric.isOpen_ball.measurableSet hsmall
  -- convergence of the right-hand bounds
  have hfst_cont : Continuous (fun x : L2Pair volume Ω => x.fst) :=
    continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
  have hBlim : Tendsto B atTop
      (𝓝 (C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2))) := by
    have hFnorm : Tendsto (fun j => ‖Fseq j‖ ^ 2) atTop (𝓝 (‖F‖ ^ 2)) := by
      have h := hFtend.norm
      have hm := h.mul h
      simpa [sq] using hm
    have hz_tend : Tendsto (fun j => (z j : L2Pair volume Ω)) atTop (𝓝 0) := by
      have h := ConicalKahler.Sobolev.M10VertexApprox.m10_tendsto_coneSolutionL_residual
        β e hR.le hFtend
      have h2 := (continuous_subtype_val (p := fun x => x ∈ H01 volume Ω)).tendsto
        (0 : H01 volume Ω) |>.comp h
      simpa [Function.comp_def, z] using h2
    have hvn : Tendsto (fun j => vj j) atTop (𝓝 v) := by
      have h := (tendsto_const_nhds (x := v) (f := atTop)).sub hz_tend
      simpa [vj] using h
    have hfst_tend : Tendsto (fun j => (vj j).fst) atTop (𝓝 v.fst) := by
      have h := (hfst_cont.tendsto v).comp hvn
      simpa [Function.comp_def] using h
    have hfnorm : Tendsto (fun j => ‖(vj j).fst‖ ^ 2) atTop (𝓝 (‖v.fst‖ ^ 2)) := by
      have h := hfst_tend.norm
      have hm := h.mul h
      simpa [sq] using hm
    have hsum : Tendsto (fun j => ‖Fseq j‖ ^ 2 + R⁻¹ ^ 4 * ‖(vj j).fst‖ ^ 2)
        atTop (𝓝 (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)) := by
      have hmul := (hfnorm.const_mul (R⁻¹ ^ 4))
      exact hFnorm.add hmul
    exact hsum.const_mul C
  -- distributional convergence
  have hWconv : ∀ φ : RealConeModel κ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ regularModel κ ι → tsupport φ ⊆ ball p (R / 4) →
      Tendsto (fun j => ∫ y, W j y * φ y) atTop (𝓝 (∫ y, D.eval U y * φ y)) := by
    intro φ hφ hφs hφreg hφball
    let ψ : RealConeModel κ ι → ℝ := adjD β D φ
    have hψsupp : tsupport ψ ⊆ coordIso e ⁻¹' Ω := by
      intro y hy
      have hyφ : y ∈ tsupport φ := tsupport_adjD_subset β D φ hy
      have hyball : y ∈ ball p (R / 4) := hφball hyφ
      have hd : dist y p < R := by
        have hd4 : dist y p < R / 4 := Metric.mem_ball.mp hyball
        linarith
      have hyΩ : coordIso e y ∈ Ω := by
        simp only [Ω, Metric.mem_ball]
        rw [(coordIso e).dist_map]
        exact hd
      exact hyΩ
    have hIBPj : ∀ j, ∫ y, D.eval (Uj j) y * φ y = ∫ y, Uj j y * ψ y := by
      intro j
      have hcd : ContDiffOn ℝ 2 (Uj j) (ball p R ∩ regularModel κ ι) := by
        have h := (hUj j).contDiffOn
        simpa [hΩpre] using h
      exact integral_D2Op_eval_mul_eq_local (d := d) (β := β) D hp hR hcd hφ hφs hφreg hφball
    have hIBPu : ∫ y, D.eval U y * φ y = ∫ y, U y * ψ y := by
      have hcd : ContDiffOn ℝ 2 U (ball p R ∩ regularModel κ ι) := by
        have h := hU.contDiffOn
        simpa [hΩpre] using h
      exact integral_D2Op_eval_mul_eq_local (d := d) (β := β) D hp hR hcd hφ hφs hφreg hφball
    let η : 𝔼 → ℝ := fun x => ψ ((coordIso e).symm x)
    have hψcont : Continuous ψ := continuous_adjD β D hφ hφs hφreg
    have hη_cont : Continuous η := hψcont.comp (coordIso e).symm.continuous
    obtain ⟨Mη, hMη0, hMη⟩ := adjD_bounded β D hφ hφs hφreg
    haveI hfin : IsFiniteMeasure (volume.restrict Ω) := by
      rw [isFiniteMeasure_restrict]
      exact measure_ball_lt_top.ne
    have hη_mem : MemLp η 2 (volume.restrict Ω) := by
      refine MemLp.of_bound hη_cont.aestronglyMeasurable Mη (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact hMη ((coordIso e).symm x)
    have hEqj : ∀ j, ∫ y, Uj j y * ψ y = ∫ x in Ω, (vj j).fst x * η x := fun j =>
      m2_integral_isRep_mul_eq (e := e) (Ω := Ω) Metric.isOpen_ball (hUj j) hψsupp
    have hEqu : ∫ y, U y * ψ y = ∫ x in Ω, v.fst x * η x :=
      m2_integral_isRep_mul_eq (e := e) (Ω := Ω) Metric.isOpen_ball hU hψsupp
    have hfst_tend : Tendsto (fun j => (vj j).fst) atTop (𝓝 v.fst) := by
      have hz_tend : Tendsto (fun j => (z j : L2Pair volume Ω)) atTop (𝓝 0) := by
        have h := ConicalKahler.Sobolev.M10VertexApprox.m10_tendsto_coneSolutionL_residual
          β e hR.le hFtend
        have h2 := (continuous_subtype_val (p := fun x => x ∈ H01 volume Ω)).tendsto
          (0 : H01 volume Ω) |>.comp h
        simpa [Function.comp_def, z] using h2
      have hvn : Tendsto (fun j => vj j) atTop (𝓝 v) := by
        have h := (tendsto_const_nhds (x := v) (f := atTop)).sub hz_tend
        simpa [vj] using h
      have h := (hfst_cont.tendsto v).comp hvn
      simpa [Function.comp_def] using h
    have hconvE : Tendsto (fun j => ∫ x in Ω, (vj j).fst x * η x) atTop
        (𝓝 (∫ x in Ω, v.fst x * η x)) := by
      have h := m2_integral_mul_tendsto (μ := volume.restrict Ω) hfst_tend hη_mem
      simpa using h
    have hconvJ : (fun j => ∫ y, D.eval (Uj j) y * φ y) =
        (fun j => ∫ x in Ω, (vj j).fst x * η x) := by
      funext j
      rw [hIBPj j, hEqj j]
    have hlimE : (∫ y, D.eval U y * φ y) = ∫ x in Ω, v.fst x * η x := by
      rw [hIBPu, hEqu]
    rw [hconvJ, hlimE]
    exact hconvE
  -- distributional bound
  let targetRHS : ℝ := C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)
  have htarget_nn : 0 ≤ targetRHS := by
    dsimp only [targetRHS]
    positivity
  let M : ℝ := Real.sqrt targetRHS
  have hMnn : 0 ≤ M := Real.sqrt_nonneg _
  have hMsq : M ^ 2 = targetRHS := Real.sq_sqrt htarget_nn
  have hDist := m2_distribution_bound_of_sequence (p := p) (R := R) (M := M)
    hR hMnn hWmeas (fun j => (hWpair j).1) (fun j => (hWpair j).2)
    (by simpa [hMsq, targetRHS] using hBlim) hWconv
  -- continuity of D U on the ball
  have hfD_cont : ContinuousOn (fun y => D.eval U y)
      (ball p (R / 4) ∩ regularModel κ ι) := by
    have hcd : ContDiffOn ℝ 2 U (ball p R ∩ regularModel κ ι) := by
      have h := hU.contDiffOn
      simpa [hΩpre] using h
    have heval := continuousOn_eval (β := β) D (O := ball p R) Metric.isOpen_ball hcd
    refine heval.mono ?_
    rintro y ⟨hy, hyr⟩
    exact ⟨Metric.ball_subset_ball (by linarith : R / 4 ≤ R) hy, hyr⟩
  -- bound on each `V n`
  have hVbound : ∀ n : ℕ, ∫ y in m2V p R n, (D.eval U y) ^ 2 ≤ targetRHS := by
    intro n
    let χ : ℕ → RealConeModel κ ι → ℝ :=
      fun k => Classical.choose (m2_exists_chi p hR n k)
    have hχ : ∀ k, ContDiff ℝ ∞ (χ k) ∧ HasCompactSupport (χ k) ∧
        (∀ y, 0 ≤ χ k y ∧ χ k y ≤ 1) ∧
        tsupport (χ k) ⊆ m2V p R n ∧
        (∀ y ∈ m2K p R n k, χ k y = 1) := fun k =>
      Classical.choose_spec (m2_exists_chi p hR n k)
    have h := m2_open_set_integral_bound (d := d) (p := p) (R := R) (M := M)
      hR hMnn (m2V_open p R n) (m2V_closure_compact p R n)
      (m2V_closure_subset_ball p hR n)
      (hfD_cont.mono (m2V_closure_subset_ball p hR n))
      hDist
      (fun k => m2K_measurable p R n k)
      (fun k => m2K_subset_V p hR n k)
      (m2K_mono p hR n) (m2K_cover_V p hR n)
      χ (fun k => (hχ k).1) (fun k => (hχ k).2.1)
      (fun k => (hχ k).2.2.2.1) (fun k => (hχ k).2.2.1)
      (fun k y hy => (hχ k).2.2.2.2 y hy)
    simpa [hMsq] using h
  have hres := m2_integral_sq_le_of_open_cover (d := d) (p := p) (R := R)
    (B := targetRHS) hR htarget_nn hfD_cont
    (fun n => m2V_open p R n) (m2V_mono p hR)
    (fun n => m2V_subset p hR n) (m2V_cover_ball p hR)
    (fun n => ⟨m2V_closure_subset_ball p hR n, m2V_closure_compact p R n⟩)
    hVbound
  have hball_eq : (R / 4 : ℝ) = 1 / 4 * R := by ring
  simpa only [targetRHS, hball_eq] using hres

end M2VertexLimit

set_option maxHeartbeats 200000

/-- Vertex points, any `F ∈ L²`. Take test functions `f_j` on the regular part of the ball
with `f_j → F` in `L²`, solve `-Δ z_j = F - f_j` with `z_j ∈ H01`, and apply
`hessianBound_vertex_smooth` to `v - z_j`. Pass to the limit in `∫ (D U) φ = ∫ U (D* φ)` for test
functions `φ` on the regular part; `D U` is continuous there (`continuousOn_eval`). -/
theorem hessianBound_vertex [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, ∀ (p : RealConeModel κ ι) (R : ℝ), (∀ a, p.cone a = 0) → 0 < R →
      HessianBoundAt β e C (1 / 4) p R := by
  exact M2VertexLimit.m2_hessianBound_vertex hd β hβ e

set_option maxHeartbeats 2000000


namespace M6

open Classical

lemma m6_hasWeakPartialDeriv_congr_function_ae {Ω : Set 𝔼} {k : Fin d}
    {f g : 𝔼 → ℝ} (hfg : f =ᵐ[volume.restrict Ω] g) {Deriv : 𝔼 → ℝ}
    (h : Sobolev.Euclidean.HasWeakPartialDeriv k Deriv f Ω) :
    Sobolev.Euclidean.HasWeakPartialDeriv k Deriv g Ω := by
  intro φ hφ hφc hφΩ
  have h' := h φ hφ hφc hφΩ
  have heq : (fun x => f x * fderiv ℝ φ x (EuclideanSpace.single k 1)) =ᵐ[volume.restrict Ω]
      (fun x => g x * fderiv ℝ φ x (EuclideanSpace.single k 1)) := by
    filter_upwards [hfg] with x hx
    rw [hx]
  rwa [integral_congr_ae heq] at h'

lemma m6_hasWeakPartialDeriv_of_contDiffOn {Ω : Set 𝔼} (hΩ : IsOpen Ω) {u : 𝔼 → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) (k : Fin d) :
    Sobolev.Euclidean.HasWeakPartialDeriv k
      (fun x => fderiv ℝ u x (EuclideanSpace.single k 1)) u Ω := by
  intro φ hφ hφc hφΩ
  let hφ' : IsTestFn Ω φ := ⟨hφ, hφc, hφΩ⟩
  have h := setIntegral_mul_fderiv_eq_neg_of_contDiffOn (Ω := Ω) (U := Ω) (μ := volume)
    hΩ (Subset.rfl) hu hφ' (EuclideanSpace.single k 1)
  simpa only [mul_comm] using h

/-! ### Affine composition helpers (copied from wip/HarmonicBoundProof.lean) -/

section Affine
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma hasFDerivAt_comp_affine (V : F → ℝ) (A : E →L[ℝ] F) (q : F) {x : E}
    (hV : DifferentiableAt ℝ V (A x + q)) :
    HasFDerivAt (fun z => V (A z + q)) ((fderiv ℝ V (A x + q)).comp A) x :=
  hV.hasFDerivAt.comp x (A.hasFDerivAt.add_const q)

lemma fderiv_comp_affine_apply (V : F → ℝ) (A : E →L[ℝ] F) (q : F) {x : E}
    (hV : DifferentiableAt ℝ V (A x + q)) :
    fderiv ℝ (fun z => V (A z + q)) x = (fderiv ℝ V (A x + q)).comp A :=
  (hasFDerivAt_comp_affine V A q hV).fderiv

lemma second_fderiv_comp_affine_apply (V : F → ℝ) (A : E →L[ℝ] F) (q : F) {x : E}
    (hev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ V (A z + q))
    (hd : DifferentiableAt ℝ (fderiv ℝ V) (A x + q)) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun z => V (A z + q))) x v w =
      fderiv ℝ (fderiv ℝ V) (A x + q) (A v) (A w) := by
  have hH : HasFDerivAt (fun z => fderiv ℝ V (A z + q))
      ((fderiv ℝ (fderiv ℝ V) (A x + q)).comp A) x :=
    hd.hasFDerivAt.comp x (A.hasFDerivAt.add_const q)
  let mk := m5_compRightCLM A
  have hmk : HasFDerivAt (fun T : F →L[ℝ] ℝ => T.comp A) mk (fderiv ℝ V (A x + q)) :=
    mk.hasFDerivAt
  have hcomp : HasFDerivAt (fun z => (fderiv ℝ V (A z + q)).comp A)
      (mk.comp ((fderiv ℝ (fderiv ℝ V) (A x + q)).comp A)) x := by
    have h := hmk.comp x hH
    simpa [Function.comp_def, m5_compRightCLM_apply] using h
  have hev' : (fderiv ℝ (fun z => V (A z + q))) =ᶠ[𝓝 x]
      fun z => (fderiv ℝ V (A z + q)).comp A := by
    filter_upwards [hev] with z hz
    exact fderiv_comp_affine_apply V A q hz
  rw [hev'.fderiv_eq, hcomp.fderiv]
  simp [mk, m5_compRightCLM_apply]

end Affine

/-! ### Rotation of a cone factor (copied/adapted from wip/HarmonicBoundProof.lean) -/

/-- Addition of a constant to one polar angle. -/
def rotatePolar (b : κ) (t : ℝ) (c : PolarPoint κ ι) : PolarPoint κ ι :=
  c + Pi.single (.θ b) t

@[simp] lemma rotatePolar_r (b : κ) (t : ℝ) (c : PolarPoint κ ι) (a : κ) :
    rotatePolar b t c (.r a) = c (.r a) := by
  simp [rotatePolar, Pi.single_apply]

@[simp] lemma rotatePolar_s (b : κ) (t : ℝ) (c : PolarPoint κ ι) (i : ι) :
    rotatePolar b t c (.s i) = c (.s i) := by
  simp [rotatePolar, Pi.single_apply]

@[simp] lemma rotatePolar_θ_self (b : κ) (t : ℝ) (c : PolarPoint κ ι) :
    rotatePolar b t c (.θ b) = c (.θ b) + t := by
  simp [rotatePolar, Pi.single_apply]

@[simp] lemma rotatePolar_θ_ne {a b : κ} (h : a ≠ b) (t : ℝ) (c : PolarPoint κ ι) :
    rotatePolar b t c (.θ a) = c (.θ a) := by
  simp [rotatePolar, Pi.single_apply, ConeVar.θ.injEq, h]

lemma hasFDerivAt_rotatePolar (b : κ) (t : ℝ) (c : PolarPoint κ ι) :
    HasFDerivAt (rotatePolar b t) (ContinuousLinearMap.id ℝ (PolarPoint κ ι)) c := by
  simpa [rotatePolar] using
    (hasFDerivAt_id (𝕜 := ℝ) c).add_const (Pi.single (.θ b) t : PolarPoint κ ι)

lemma contDiff_rotatePolar (b : κ) (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (rotatePolar (ι := ι) b t) := by
  unfold rotatePolar
  fun_prop

lemma toModel_rotatePolar (b : κ) (t : ℝ) (c : PolarPoint κ ι) :
    (rotatePolar b t c).toModel = coneRot b t c.toModel := by
  apply RealConeModel.ext_cone_eucl
  · intro a
    by_cases h : a = b
    · subst a
      simp only [PolarPoint.cone_toModel, rotatePolar_r, rotatePolar_θ_self,
        polarMap, coneRot_apply, cone_coneRotₗ, if_pos]
      push_cast
      rw [show (c (.θ b) + t) * Complex.I =
        c (.θ b) * Complex.I + t * Complex.I by ring, Complex.exp_add]
      ring
    · simp only [PolarPoint.cone_toModel, rotatePolar_r, rotatePolar_θ_ne h,
        coneRot_apply, cone_coneRotₗ, if_neg h]
  · intro i
    simp only [PolarPoint.eucl_toModel, rotatePolar_s, coneRot_apply, eucl_coneRotₗ]

lemma pd_comp_rotatePolar {V : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (b : κ) (t : ℝ) (hV : DifferentiableAt ℝ V (rotatePolar b t c)) (k : ConeVar κ ι) :
    pd k (fun c' => V (rotatePolar b t c')) c = pd k V (rotatePolar b t c) := by
  have hAff := hasFDerivAt_comp_affine V (ContinuousLinearMap.id ℝ (PolarPoint κ ι))
    (Pi.single (.θ b) t) hV
  have hcompDiff : DifferentiableAt ℝ (fun c' => V (rotatePolar b t c')) c :=
    hV.comp c (hasFDerivAt_rotatePolar b t c).differentiableAt
  rw [pd_eq_fderiv hcompDiff k, pd_eq_fderiv hV k]
  have h := congrArg (fun L : PolarPoint κ ι →L[ℝ] ℝ => L (Pi.single k 1)) hAff.fderiv
  simpa [rotatePolar] using h

lemma pd_pd_comp_rotatePolar {V : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (b : κ) (t : ℝ) (hV : ContDiffAt ℝ 2 V (rotatePolar b t c)) (k l : ConeVar κ ι) :
    pd k (pd l (fun c' => V (rotatePolar b t c'))) c =
      pd k (pd l V) (rotatePolar b t c) := by
  have hCont : ContDiffAt ℝ 2 (fun c' => V (rotatePolar b t c')) c :=
    hV.comp c (contDiff_rotatePolar (n := 2) b t).contDiffAt
  rw [pd_pd_eq_fderiv hCont k l, pd_pd_eq_fderiv hV k l]
  have ht : Tendsto (rotatePolar b t) (𝓝 c) (𝓝 (rotatePolar b t c)) :=
    (contDiff_rotatePolar (n := 0) b t).continuous.continuousAt.tendsto
  have hev : ∀ᶠ z in 𝓝 c, DifferentiableAt ℝ V (rotatePolar b t z) := by
    filter_upwards [ht.eventually (hV.eventually (by simp))] with z hz
    exact hz.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ V) (rotatePolar b t c) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simpa [rotatePolar] using
    (second_fderiv_comp_affine_apply V (ContinuousLinearMap.id ℝ (PolarPoint κ ι))
      (Pi.single (.θ b) t) hev hd (Pi.single k 1) (Pi.single l 1))

lemma D2Op_apply_comp_rotatePolar {β : κ → ConeAngle} {V : PolarPoint κ ι → ℝ}
    {c : PolarPoint κ ι} (b₀ : κ) (t : ℝ)
    (hV : ContDiffAt ℝ 2 V (rotatePolar b₀ t c)) (D : D2Op β ι) :
    D.apply (fun c' => V (rotatePolar b₀ t c')) c = D.apply V (rotatePolar b₀ t c) := by
  have hVd : DifferentiableAt ℝ V (rotatePolar b₀ t c) := hV.differentiableAt (by norm_num)
  cases D with
  | ss i j =>
      simp only [D2Op.apply]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.s i) (.s j)]
  | rs a i =>
      simp only [D2Op.apply]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.s i)]
  | θs a i =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.θ a) (.s i)]
  | rr a a' hab =>
      simp only [D2Op.apply]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.r a')]
  | θθ a a' hab =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.θ a) (.θ a')]
  | rθ a a' hab =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.θ a')]
  | lap a =>
      simp only [D2Op.apply, coneLaplacian, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.r a),
        pd_pd_comp_rotatePolar b₀ t hV (.θ a) (.θ a),
        pd_comp_rotatePolar b₀ t hVd (.r a)]
  | rrPure a h =>
      simp only [D2Op.apply]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.r a)]
  | θθPure a h =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.θ a) (.θ a)]
  | rθPure a h =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.θ a)]

lemma toModel_rotatePolar_period (b : κ) (k : ℤ) (c : PolarPoint κ ι) :
    (rotatePolar b (k * (2 * Real.pi)) c).toModel = c.toModel := by
  rw [toModel_rotatePolar]
  apply RealConeModel.ext_cone_eucl
  · intro a
    by_cases h : a = b
    · subst a
      simp only [coneRot_apply, cone_coneRotₗ, if_pos]
      have hexp : Complex.exp (((k * (2 * Real.pi) : ℝ) * Complex.I)) = 1 := by
        rw [show ((k * (2 * Real.pi) : ℝ) * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I]
        simp
      rw [hexp, one_mul]
    · simp [coneRot_apply, cone_coneRotₗ, h]
  · intro i
    simp [coneRot_apply]

lemma D2Op_apply_rotatePolar_period {β : κ → ConeAngle} (b : κ) (k : ℤ)
    (U : RealConeModel κ ι → ℝ) (c : PolarPoint κ ι)
    (hU : ContDiffAt ℝ 2 (fun c' => U c'.toModel)
      (rotatePolar b (k * (2 * Real.pi)) c)) (D : D2Op β ι) :
    D.apply (fun c' => U c'.toModel) (rotatePolar b (k * (2 * Real.pi)) c) =
      D.apply (fun c' => U c'.toModel) c := by
  have h := D2Op_apply_comp_rotatePolar (β := β) b (k * (2 * Real.pi)) hU D
  simp only [Function.comp_apply, toModel_rotatePolar_period] at h
  exact h.symm

lemma polarOf_coneRot_eq_rotatePolar (b : κ) (t : ℝ) (y : RealConeModel κ ι)
    (hy : y.cone b ≠ 0) :
    ∃ k : ℤ, polarOf (coneRot b t y) =
      rotatePolar b (t + k * (2 * Real.pi)) (polarOf y) := by
  have hRotNe : (coneRot b t y).cone b ≠ 0 := by
    simp only [coneRot_apply, cone_coneRotₗ, ↓reduceIte]
    exact mul_ne_zero (Complex.exp_ne_zero _) hy
  have hdir (z : ℂ) (hz : z ≠ 0) :
      Complex.exp (Complex.arg z * Complex.I) = z / (‖z‖ : ℂ) := by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).2
    rw [mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hexp : Complex.exp (Complex.arg ((coneRot b t y).cone b) * Complex.I) =
      Complex.exp ((t + Complex.arg (y.cone b) : ℝ) * Complex.I) := by
    rw [show (t + Complex.arg (y.cone b) : ℝ) * Complex.I =
      t * Complex.I + Complex.arg (y.cone b) * Complex.I by push_cast; ring, Complex.exp_add,
      hdir _ hRotNe, hdir _ hy]
    simp only [coneRot_apply, cone_coneRotₗ, if_pos, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    push_cast
    field_simp [norm_ne_zero_iff.mpr hy]
    <;> ring_nf
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hθmul : Complex.arg ((coneRot b t y).cone b) * Complex.I =
      (t + Complex.arg (y.cone b) + k * (2 * Real.pi) : ℝ) * Complex.I := by
    calc
      Complex.arg ((coneRot b t y).cone b) * Complex.I =
          (t + Complex.arg (y.cone b) : ℝ) * Complex.I +
            (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (t + Complex.arg (y.cone b) + k * (2 * Real.pi) : ℝ) * Complex.I := by
        push_cast
        ring
  have hθC : (Complex.arg ((coneRot b t y).cone b) : ℂ) =
      ((t + Complex.arg (y.cone b) + k * (2 * Real.pi) : ℝ) : ℂ) :=
    mul_right_cancel₀ (M₀ := ℂ) Complex.I_ne_zero hθmul
  have hθ : Complex.arg ((coneRot b t y).cone b) =
      t + Complex.arg (y.cone b) + k * (2 * Real.pi) :=
    Complex.ofReal_injective hθC
  refine ⟨k, ?_⟩
  ext x
  cases x with
  | r a =>
      simp only [polarOf, rotatePolar_r]
      by_cases h : a = b
      · subst a
        simp [coneRot_apply, cone_coneRotₗ, norm_mul, Complex.norm_exp_ofReal_mul_I]
      · simp [coneRot_apply, cone_coneRotₗ, h]
  | θ a =>
      by_cases h : a = b
      · subst a
        simpa only [polarOf, rotatePolar_θ_self, add_comm, add_left_comm, add_assoc] using hθ
      · simp [polarOf, rotatePolar_θ_ne h, coneRot_apply, cone_coneRotₗ, h]
  | s i =>
      simp [polarOf, rotatePolar_s, coneRot_apply]

lemma D2Op_eval_coneRot {β : κ → ConeAngle} (b : κ) (t : ℝ)
    (U : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι)
    (hy : y ∈ regularModel κ ι) (hU : ContDiffAt ℝ 2 U (coneRot b t y)) (D : D2Op β ι) :
    D.eval (fun z => U (coneRot b t z)) y = D.eval U (coneRot b t y) := by
  obtain ⟨k, hk⟩ := polarOf_coneRot_eq_rotatePolar b t y (hy b)
  let c : PolarPoint κ ι := polarOf y
  let c₁ : PolarPoint κ ι := rotatePolar b t c
  have hc₁model : c₁.toModel = coneRot b t y := by
    dsimp [c₁, c]
    rw [toModel_rotatePolar, polarOf_toModel]
  have hUcomp (c' : PolarPoint κ ι) (hc' : c'.toModel = coneRot b t y) :
      ContDiffAt ℝ 2 (fun z => U z.toModel) c' := by
    have hU' : ContDiffAt ℝ 2 U c'.toModel := by rwa [hc']
    exact hU'.comp c' (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffAt
  have hUc₁ : ContDiffAt ℝ 2 (fun z => U z.toModel) c₁ := hUcomp c₁ hc₁model
  have hcomp := D2Op_apply_comp_rotatePolar (β := β) b t hUc₁ D
  have hsplit : polarOf (coneRot b t y) = rotatePolar b (k * (2 * Real.pi)) c₁ := by
    rw [hk]
    dsimp [c₁, c]
    ext x
    cases x with
    | r a => simp
    | θ a =>
        by_cases h : a = b
        · subst a
          simp [rotatePolar, add_assoc]
        · simp [rotatePolar_θ_ne h]
    | s i => simp
  have hperiod : D.apply (fun z => U z.toModel) (polarOf (coneRot b t y)) =
      D.apply (fun z => U z.toModel) c₁ := by
    rw [hsplit]
    apply D2Op_apply_rotatePolar_period (β := β) b k U c₁ ?_ D
    apply hUcomp
    rw [toModel_rotatePolar_period]
    exact hc₁model
  change D.apply (fun z => U (coneRot b t z.toModel)) c =
    D.apply (fun z => U z.toModel) (polarOf (coneRot b t y))
  rw [hperiod]
  simpa only [Function.comp_apply, toModel_rotatePolar] using hcomp

lemma rotE_preimage_ball_center (e : RealConeIndex κ ι ≃ Fin d) (b : κ) (t : ℝ)
    (p : RealConeModel κ ι) (R : ℝ) :
    rotE e b t ⁻¹' ball (coordIso e p) R =
      ball (coordIso e (coneRot b (-t) p)) R := by
  have hcenter : rotE e b t (coordIso e (coneRot b (-t) p)) = coordIso e p := by
    rw [rotE_apply, LinearIsometryEquiv.symm_apply_apply]
    congr 1
    rw [coneRot_add]
    simp [coneRot_apply, coneRotₗ_zero]
  rw [← hcenter]
  simpa using (rotE e b t).preimage_ball (coordIso e p) R


/-- Rotation invariance of `HessianBoundAt` (for `0 ≤ c ≤ 1`, `0 < R`). -/
theorem hessianBoundAt_of_coneRot [NeZero d] {β : κ → ConeAngle} {e : RealConeIndex κ ι ≃ Fin d}
    (b : κ) (t : ℝ) (p : RealConeModel κ ι) (R : ℝ) {C c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 1) (hR : 0 < R)
    (h : HessianBoundAt β e C c (coneRot b (-t) p) R) :
    HessianBoundAt β e C c p R := by
  intro F v U hv hU D
  have hΩ : MeasurableSet (ball (coordIso e p) R) := Metric.isOpen_ball.measurableSet
  have hpre : rotE e b t ⁻¹' ball (coordIso e p) R =
      ball (coordIso e (coneRot b (-t) p)) R :=
    rotE_preimage_ball_center e b t p R
  let F0 : Lp ℝ 2 (volume.restrict (ball (coordIso e (coneRot b (-t) p)) R)) :=
    isoLp (rotE e b t) ℝ hΩ hpre F
  let v0 : L2Pair volume (ball (coordIso e (coneRot b (-t) p)) R) :=
    isoPair (rotE e b t) hΩ hpre v
  let U0 : RealConeModel κ ι → ℝ := fun z => U (coneRot b t z)
  have hv0 : (coneCoeff β e).IsWeakSolution F0 v0 :=
    cone_isWeakSolution_rot β e b t hΩ hpre hv
  have hU0 : IsRep e v0 U0 := by
    constructor
    · have hmp := measurePreserving_restrict_preimage (rotE e b t) hΩ hpre
      have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hU.ae_eq
      filter_upwards [isoLp_ae (rotE e b t) hΩ hpre v.fst, hcomp] with x hx hx2
      show v0.fst x = U0 ((coordIso e).symm x)
      have hx' : v0.fst x = v.fst (rotE e b t x) := hx
      have hx2' : v.fst (rotE e b t x) = U ((coordIso e).symm (rotE e b t x)) := hx2
      rw [hx', hx2']
      show U ((coordIso e).symm (rotE e b t x)) = U (coneRot b t ((coordIso e).symm x))
      rw [swarm_coordIso_symm_rotE]
    · have hmaps : Set.MapsTo (coneRot b t)
          (coordIso e ⁻¹' ball (coordIso e (coneRot b (-t) p)) R ∩ regularModel κ ι)
          (coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι) := by
        intro y hy
        refine ⟨?_, swarm_regularModel_coneRot (a := b) t hy.2⟩
        have hy0 : coordIso e y ∈ ball (coordIso e (coneRot b (-t) p)) R := hy.1
        have hyΩ : rotE e b t (coordIso e y) ∈ ball (coordIso e p) R := by
          have : coordIso e y ∈ rotE e b t ⁻¹' ball (coordIso e p) R := by
            rw [hpre]; exact hy0
          exact this
        have hcoord : rotE e b t (coordIso e y) = coordIso e (coneRot b t y) := by
          rw [rotE_apply, LinearIsometryEquiv.symm_apply_apply]
        change coordIso e (coneRot b t y) ∈ ball (coordIso e p) R
        rw [← hcoord]
        exact hyΩ
      have hcontRm : ContDiffOn ℝ 2 (fun y : RealConeModel κ ι => coneRot b t y)
          (coordIso e ⁻¹' ball (coordIso e (coneRot b (-t) p)) R ∩ regularModel κ ι) :=
        (LinearIsometryEquiv.contDiff (coneRot (κ := κ) (ι := ι) b t)).contDiffOn
      exact ContDiffOn.comp (n := 2) hU.contDiffOn hcontRm hmaps
  obtain ⟨hi0, hb0⟩ := h F0 v0 U0 hv0 hU0 D
  have hpreModel : (coneRot b t) ⁻¹' ball p (c * R) =
      ball (coneRot b (-t) p) (c * R) := by
    have hc' := (coneRot b t).preimage_ball p (c * R)
    have hsymm : (coneRot b t).symm p = coneRot b (-t) p := by
      apply (coneRot b t).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      change p = coneRot b t (coneRot b (-t) p)
      rw [coneRot_add]
      have hzero : coneRot b (t + -t) p = coneRot b 0 p := by ring_nf
      rw [hzero]
      simp [coneRot_apply, coneRotₗ_zero]
    rw [hsymm] at hc'
    exact hc'
  have hpt : ∀ᵐ z ∂volume.restrict (ball (coneRot b (-t) p) (c * R)),
      D.eval U (coneRot b t z) = D.eval U0 z := by
    filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι)),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzball
    have hz_in : coneRot b t z ∈ ball p (c * R) := by
      have : z ∈ (coneRot b t) ⁻¹' ball p (c * R) := by rwa [hpreModel]
      exact this
    have hzR : coneRot b t z ∈ ball p R := by
      have hle : c * R ≤ R := by nlinarith
      exact Metric.ball_subset_ball hle hz_in
    have hmem : coneRot b t z ∈
        coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι := by
      refine ⟨?_, swarm_regularModel_coneRot (a := b) t hz⟩
      change coordIso e (coneRot b t z) ∈ ball (coordIso e p) R
      rw [← (coordIso e).image_ball]
      exact ⟨coneRot b t z, hzR, rfl⟩
    have hopen : IsOpen (coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι) :=
      (Metric.isOpen_ball.preimage (coordIso e).continuous).inter isOpen_regularModel
    have hcontAt : ContDiffAt ℝ 2 U (coneRot b t z) :=
      hU.contDiffOn.contDiffAt (hopen.mem_nhds hmem)
    have hD := M6.D2Op_eval_coneRot (β := β) b t U z hz hcontAt D
    show D.eval U (coneRot b t z) = D.eval U0 z
    rw [show D.eval U0 z = D.eval (fun w => U (coneRot b t w)) z from rfl]
    exact hD.symm
  have hIntComp : IntegrableOn (fun z => D.eval U (coneRot b t z) ^ 2)
      (ball (coneRot b (-t) p) (c * R)) :=
    hi0.congr (by filter_upwards [hpt] with z hz; rw [hz])
  have hmpm : MeasurePreserving (coneRot (κ := κ) (ι := ι) b t)
      (volume : Measure (RealConeModel κ ι)) (volume : Measure (RealConeModel κ ι)) :=
    (LinearIsometryEquiv.measurePreserving (coneRot (κ := κ) (ι := ι) b t))
  have hInt : IntegrableOn (fun y => D.eval U y ^ 2) (ball p (c * R)) := by
    have h2 := (hmpm.integrableOn_comp_preimage
      (coneRot b t).toHomeomorph.measurableEmbedding
      (f := fun y => D.eval U y ^ 2) (s := ball p (c * R))).mp ?_
    · exact h2
    · rw [hpreModel]
      exact hIntComp
  refine ⟨hInt, ?_⟩
  have hIntEq : (∫ z in ball (coneRot b (-t) p) (c * R), D.eval U (coneRot b t z) ^ 2) =
      ∫ y in ball p (c * R), D.eval U y ^ 2 := by
    have h2 := hmpm.setIntegral_preimage_emb (coneRot b t).toHomeomorph.measurableEmbedding
      (fun y => D.eval U y ^ 2) (ball p (c * R))
    rw [hpreModel] at h2
    exact h2
  have hInt0Eq : (∫ z in ball (coneRot b (-t) p) (c * R), D.eval U0 z ^ 2) =
      ∫ z in ball (coneRot b (-t) p) (c * R), D.eval U (coneRot b t z) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hpt] with z hz
    rw [hz]
  have hF0norm : ‖F0‖ = ‖F‖ := (isoLp (rotE e b t) ℝ hΩ hpre).norm_map F
  have hv0norm : ‖v0.fst‖ = ‖v.fst‖ := by
    change ‖isoLp (rotE e b t) ℝ hΩ hpre v.fst‖ = ‖v.fst‖
    exact (isoLp (rotE e b t) ℝ hΩ hpre).norm_map v.fst
  calc ∫ y in ball p (c * R), D.eval U y ^ 2
      = ∫ z in ball (coneRot b (-t) p) (c * R), D.eval U0 z ^ 2 := by
        rw [← hIntEq, ← hInt0Eq]
    _ ≤ C * (‖F0‖ ^ 2 + R⁻¹ ^ 4 * ‖v0.fst‖ ^ 2) := hb0
    _ = C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by rw [hF0norm, hv0norm]


/-! ### Uniqueness of weak derivatives on an open set with local integrability on the set -/

lemma m6_weak_deriv_ae_eq_open {Ω : Set 𝔼} (hΩ : IsOpen Ω) {i : Fin d}
    {g₁ g₂ f : 𝔼 → ℝ}
    (h₁ : Sobolev.Euclidean.HasWeakPartialDeriv i g₁ f Ω)
    (h₂ : Sobolev.Euclidean.HasWeakPartialDeriv i g₂ f Ω)
    (hg₁ : LocallyIntegrableOn g₁ Ω volume)
    (hg₂ : LocallyIntegrableOn g₂ Ω volume) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  have hzero : ∀ᵐ x ∂volume, x ∈ Ω → (g₁ x - g₂ x) = 0 := by
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun x => g₁ x - g₂ x)
      (hg₁.sub hg₂) ?_
    intro φ hφ hφc hφsupp
    -- integrability of φ • g₁ and φ • g₂
    have hbound : ∃ M : ℝ, ∀ x, |φ x| ≤ M := by
      obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
      exact ⟨max M 0, fun x => (hM x).trans (le_max_left _ _)⟩
    obtain ⟨M, hM⟩ := hbound
    have hint_smul : ∀ g : 𝔼 → ℝ, LocallyIntegrableOn g Ω volume →
        Integrable (fun x => φ x • g x) volume := by
      intro g hg
      have hK : IsCompact (tsupport φ) := hφc
      have hgK : IntegrableOn g (tsupport φ) volume :=
        hg.integrableOn_compact_subset hφsupp hK
      have hbdd : ∀ᵐ x ∂(volume.restrict (tsupport φ)), ‖φ x‖ ≤ M := by
        filter_upwards with x
        simpa [Real.norm_eq_abs] using hM x
      have hprodK : Integrable (fun x => φ x • g x) (volume.restrict (tsupport φ)) := by
        simpa [smul_eq_mul] using
          (hgK.bdd_mul (c := M) hφ.continuous.aestronglyMeasurable hbdd)
      refine (integrableOn_iff_integrable_of_support_subset ?_).mp hprodK
      intro x hx
      by_contra hx'
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hx'])
    have hi1 := hint_smul g₁ hg₁
    have hi2 := hint_smul g₂ hg₂
    have h1' := h₁ φ hφ hφc hφsupp
    have h2' := h₂ φ hφ hφc hφsupp
    -- rewrite the weak derivative identities
    have hR1 : (∫ x in Ω, g₁ x * φ x) = ∫ x in Ω, φ x • g₁ x := by
      refine integral_congr_ae ?_
      filter_upwards with x
      simp [mul_comm]
    have hR2 : (∫ x in Ω, g₂ x * φ x) = ∫ x in Ω, φ x • g₂ x := by
      refine integral_congr_ae ?_
      filter_upwards with x
      simp [mul_comm]
    rw [hR1] at h1'
    rw [hR2] at h2'
    -- convert set integrals to integrals over all space
    have hzero1 : ∀ x ∉ Ω, φ x • g₁ x = 0 := fun x hx => by
      have hφ0 : φ x = 0 := by
        by_contra h
        exact hx (hφsupp (subset_tsupport _ h))
      simp [hφ0]
    have hzero2 : ∀ x ∉ Ω, φ x • g₂ x = 0 := fun x hx => by
      have hφ0 : φ x = 0 := by
        by_contra h
        exact hx (hφsupp (subset_tsupport _ h))
      simp [hφ0]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero1] at h1'
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero2] at h2'
    have hintdiff : Integrable (fun x => (g₁ x - g₂ x) * φ x) volume := by
      have h := hi1.sub hi2
      refine h.congr (Eventually.of_forall fun x => ?_)
      simp [smul_eq_mul, mul_sub, sub_mul, mul_comm]
    have hsplit : (∫ x, φ x • (g₁ x - g₂ x)) =
        (∫ x, φ x • g₁ x) - ∫ x, φ x • g₂ x := by
      have h1sub : (∫ x, φ x • (g₁ x - g₂ x)) =
          ∫ x, (φ x • g₁ x - φ x • g₂ x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change φ x • (g₁ x - g₂ x) = φ x • g₁ x - φ x • g₂ x
        rw [smul_sub]
      rw [h1sub, integral_sub hi1 hi2]
    rw [hsplit]
    have hL : (∫ x, φ x • g₁ x) = - ∫ x in Ω, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      linarith [h1']
    have hR : (∫ x, φ x • g₂ x) = - ∫ x in Ω, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      linarith [h2']
    rw [hL, hR]; ring
  change ∀ᵐ x ∂volume.restrict Ω, g₁ x = g₂ x
  rw [ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [hzero] with x hx hxΩ
  exact sub_eq_zero.mp (hx hxΩ)


/-! ### The weak gradient of a representative equals its classical gradient -/

lemma m6_ae_eq_gradient_of_IsRep [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {F : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω}
    {U : RealConeModel κ ι → ℝ}
    (hv : (coneCoeff β e).IsWeakSolution F v) (hU : IsRep e v U) :
    (fun x : 𝔼 => (v.snd : 𝔼 → 𝔼) x) =ᵐ[volume.restrict Ω]
      gradient (fun x : 𝔼 => U ((coordIso e).symm x)) := by
  let R : Set 𝔼 := Ω \ coneSingular e
  have hRopen : IsOpen R := isOpen_regularPart e hΩ
  let fE : 𝔼 → ℝ := fun x => U ((coordIso e).symm x)
  have hmap : Set.MapsTo (coordIso e).symm R
      (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
    intro x hx
    exact ⟨by simpa using hx.1, regular_of_mem_regularPart e hx⟩
  have hlin : ContDiffOn ℝ 2 (fun x : 𝔼 => (coordIso e).symm x) R :=
    (LinearIsometryEquiv.contDiff (coordIso e).symm).contDiffOn
  have hfE : ContDiffOn ℝ 2 fE R :=
    ContDiffOn.comp (n := 2) hU.contDiffOn hlin hmap
  let vR : L2Pair volume R := L2Pair.restrict sdiff_subset v
  have hvRW : vR ∈ W12 volume R :=
    restrict_mem_W12 sdiff_subset hv.1
  have hUaeR : (v.fst : 𝔼 → ℝ) =ᵐ[volume.restrict R] fE :=
    ae_restrict_of_ae_restrict_of_subset sdiff_subset hU.ae_eq
  have hvRae : (vR.fst : 𝔼 → ℝ) =ᵐ[volume.restrict R] (v.fst : 𝔼 → ℝ) := by
    change ((restrictLp sdiff_subset v.fst : Lp ℝ 2 (volume.restrict R)) : 𝔼 → ℝ)
      =ᵐ[volume.restrict R] (v.fst : 𝔼 → ℝ)
    exact restrictLp_ae sdiff_subset v.fst
  have hvRsnd_ae : (vR.snd : 𝔼 → 𝔼) =ᵐ[volume.restrict R] (v.snd : 𝔼 → 𝔼) := by
    change ((restrictLp sdiff_subset v.snd : Lp 𝔼 2 (volume.restrict R)) : 𝔼 → 𝔼)
      =ᵐ[volume.restrict R] (v.snd : 𝔼 → 𝔼)
    exact restrictLp_ae sdiff_subset v.snd
  have hfg : fE =ᵐ[volume.restrict R] (vR.fst : 𝔼 → ℝ) :=
    (hvRae.trans hUaeR).symm
  -- componentwise weak/classical equality
  have hcomp : ∀ k : Fin d,
      (fun x => (v.snd x).ofLp k) =ᵐ[volume.restrict R]
        (fun x => (gradient fE x).ofLp k) := by
    intro k
    have hclass : Sobolev.Euclidean.HasWeakPartialDeriv k
        (fun x => fderiv ℝ fE x (EuclideanSpace.single k 1)) fE R :=
      m6_hasWeakPartialDeriv_of_contDiffOn hRopen
        (hfE.of_le (by norm_num)) k
    have hclass' : Sobolev.Euclidean.HasWeakPartialDeriv k
        (fun x => fderiv ℝ fE x (EuclideanSpace.single k 1)) (vR.fst : 𝔼 → ℝ) R :=
      m6_hasWeakPartialDeriv_congr_function_ae hfg hclass
    have hweak : Sobolev.Euclidean.HasWeakPartialDeriv k
        (fun x => (vR.snd x).ofLp k) (vR.fst : 𝔼 → ℝ) R :=
      hasWeakPartialDeriv_of_mem_W12 hvRW k
    have hfdE : ContDiffOn ℝ 1 (fderiv ℝ fE) R :=
      hfE.fderiv_of_isOpen hRopen (by norm_num)
    have hgclass : LocallyIntegrableOn
        (fun x => fderiv ℝ fE x (EuclideanSpace.single k 1)) R volume := by
      have hcont : ContinuousOn
          (fun x => fderiv ℝ fE x (EuclideanSpace.single k 1)) R :=
        (hfdE.clm_apply contDiffOn_const).continuousOn
      exact hcont.locallyIntegrableOn hRopen.measurableSet
    have hgweak : LocallyIntegrableOn (fun x => (vR.snd x).ofLp k) R volume := by
      have hmem : MemLp (fun x => (vR.snd x).ofLp k) 2 (volume.restrict R) :=
        memLp_snd_apply vR k
      exact locallyIntegrableOn_of_locallyIntegrable_restrict
        (hmem.locallyIntegrable (by norm_num))
    have hae := m6_weak_deriv_ae_eq_open hRopen hclass' hweak hgclass hgweak
    have hsnd : (fun x => (v.snd x).ofLp k) =ᵐ[volume.restrict R]
        (fun x => (vR.snd x).ofLp k) := by
      filter_upwards [hvRsnd_ae] with x hx
      rw [hx]
    have hgrad : (fun x => (gradient fE x).ofLp k) =
        fun x => fderiv ℝ fE x (EuclideanSpace.single k 1) := by
      funext x
      exact gradient_apply_single fE x k
    refine hsnd.trans (hae.symm.trans ?_)
    rw [hgrad]
  have hae_vec : ∀ᵐ x ∂volume.restrict R,
      (v.snd : 𝔼 → 𝔼) x = gradient fE x := by
    have hall : ∀ᵐ x ∂volume.restrict R, ∀ k : Fin d,
        (v.snd x).ofLp k = (gradient fE x).ofLp k :=
      Filter.eventually_all.mpr hcomp
    filter_upwards [hall] with x hx
    ext k
    exact hx k
  have hRvol : ∀ᵐ x ∂volume, x ∈ R → (v.snd : 𝔼 → 𝔼) x = gradient fE x :=
    (ae_restrict_iff' hRopen.measurableSet).mp hae_vec
  change ∀ᵐ x ∂volume.restrict Ω, (v.snd : 𝔼 → 𝔼) x = gradient fE x
  rw [ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [hRvol, ae_notMem_coneSingular e] with x hx hxS hxΩ
  exact hx ⟨hxΩ, hxS⟩


/-! ### Change of variables under `swarmPhi` -/

lemma m6_lintegral_swarmPhi_image [NeZero d] {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    (g : 𝔼 → ℝ≥0∞) :
    ∫⁻ z in swarmPhi e β b e' '' Ω, g z =
      ∫⁻ x in Ω, ENNReal.ofReal (β b).beta * g (swarmPhi e β b e' x) := by
  have hderiv : ∀ x ∈ Ω,
      HasFDerivWithinAt (swarmPhi e β b e') (fderiv ℝ (swarmPhi e β b e') x) Ω x := by
    intro x hx
    have hcd : ContDiffAt ℝ ∞ (swarmPhi e β b e') x :=
      swarm_contDiffAt_swarmPhi (e := e) (e' := e') (β := β) (b := b) (hs x hx)
    exact ((hcd.differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt
  have hinj : InjOn (swarmPhi e β b e') Ω := by
    intro x hx y hy hxy
    have hx' := swarmPsi_swarmPhi (e := e) (e' := e') (β := β) (b := b) hb (hs x hx)
    have hy' := swarmPsi_swarmPhi (e := e) (e' := e') (β := β) (b := b) hb (hs y hy)
    calc x = swarmPsi e β b e' (swarmPhi e β b e' x) := hx'.symm
      _ = swarmPsi e β b e' (swarmPhi e β b e' y) := by rw [hxy]
      _ = y := hy'
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hΩ.measurableSet
    hderiv hinj g]
  refine setLIntegral_congr_fun hΩ.measurableSet (fun x hx => ?_)
  rw [(fderiv_swarmPhi_facts (e := e) (e' := e') (β := β) (b := b) hb (hs x hx)).1]

lemma m6_measurePreserving_swarmPhi [NeZero d] {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    MeasurePreserving (swarmPhi e β b e')
      (ENNReal.ofReal (β b).beta • volume.restrict Ω)
      (volume.restrict (swarmPhi e β b e' '' Ω)) := by
  have hΦmeas : Measurable (swarmPhi e β b e') := swarm_measurable_swarmPhi β b e'
  refine MeasurePreserving.mk hΦmeas ?_
  ext t ht
  have hpre : MeasurableSet ((swarmPhi e β b e') ⁻¹' t) := ht.preimage hΦmeas
  have h := m6_lintegral_swarmPhi_image (e := e) (β := β) (b := b) (e' := e') hb hΩ hs
    (t.indicator (fun _ => (1 : ℝ≥0∞)))
  change ∫⁻ y in swarmPhi e β b e' '' Ω, t.indicator (fun _ => (1 : ℝ≥0∞)) y =
    ∫⁻ x in Ω, ENNReal.ofReal (β b).beta *
      t.indicator (fun _ => (1 : ℝ≥0∞)) (swarmPhi e β b e' x) at h
  rw [setLIntegral_indicator ht] at h
  have hind : (fun x => ENNReal.ofReal (β b).beta *
      t.indicator (fun _ => (1 : ℝ≥0∞)) (swarmPhi e β b e' x)) =
      ((swarmPhi e β b e') ⁻¹' t).indicator (fun _ => ENNReal.ofReal (β b).beta) := by
    funext x
    by_cases hx : swarmPhi e β b e' x ∈ t
    · have hx' : x ∈ (swarmPhi e β b e') ⁻¹' t := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, mul_one]
    · have hx' : x ∉ (swarmPhi e β b e') ⁻¹' t := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx, mul_zero]
  rw [hind, setLIntegral_indicator hpre] at h
  rw [setLIntegral_const, setLIntegral_const] at h
  rw [Measure.map_apply hΦmeas ht, Measure.smul_apply,
    Measure.restrict_apply hpre, Measure.restrict_apply ht]
  simpa [smul_eq_mul] using h.symm

lemma m6_integral_swarmPhi_image [NeZero d] {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {G : 𝔼 → ℝ}
    (hGmeas : AEStronglyMeasurable G (volume.restrict (swarmPhi e β b e' '' Ω)))
    (hGint : IntegrableOn G (swarmPhi e β b e' '' Ω))
    (hGnonneg : 0 ≤ᵐ[volume.restrict (swarmPhi e β b e' '' Ω)] G) :
    IntegrableOn (fun x => G (swarmPhi e β b e' x)) Ω ∧
      (∫ x in Ω, G (swarmPhi e β b e' x)) =
        (β b).beta⁻¹ * ∫ z in swarmPhi e β b e' '' Ω, G z := by
  set Φ := swarmPhi e β b e'
  set c : ℝ := (β b).beta
  have hcpos : 0 < c := (β b).pos
  have hc0 : c ≠ 0 := hcpos.ne'
  have hJ0 : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hcpos
  have hJtop : ENNReal.ofReal c ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hmp := m6_measurePreserving_swarmPhi (e := e) (β := β) (b := b) (e' := e') hb hΩ hs
  have hq : Measure.QuasiMeasurePreserving Φ (volume.restrict Ω)
      (volume.restrict (Φ '' Ω)) := by
    refine hmp.quasiMeasurePreserving.mono_left ?_
    exact Measure.absolutelyContinuous_smul hJ0
  have hcomp_nonneg : 0 ≤ᵐ[volume.restrict Ω] fun x => G (Φ x) := hq.ae hGnonneg
  have hcomp_meas : AEStronglyMeasurable (fun x => G (Φ x)) (volume.restrict Ω) := by
    have hmeas_map : AEStronglyMeasurable G (Measure.map Φ (volume.restrict Ω)) :=
      AEStronglyMeasurable.mono_ac hq.absolutelyContinuous hGmeas
    exact AEStronglyMeasurable.comp_measurable hmeas_map
      (swarm_measurable_swarmPhi β b e')
  -- finiteness of the lintegral
  have hnorm_eq := m6_lintegral_swarmPhi_image (e := e) (β := β) (b := b) (e' := e')
    hb hΩ hs (fun z => ENNReal.ofReal ‖G z‖)
  have hfin_target : ∫⁻ z in Φ '' Ω, ENNReal.ofReal ‖G z‖ < (∞ : ℝ≥0∞) :=
    (hasFiniteIntegral_iff_norm G).mp hGint.hasFiniteIntegral
  rw [hnorm_eq, lintegral_const_mul' (ENNReal.ofReal c)
    (fun x => ENNReal.ofReal ‖G (Φ x)‖) hJtop] at hfin_target
  have hfin_source : ∫⁻ x in Ω, ENNReal.ofReal ‖G (Φ x)‖ < (∞ : ℝ≥0∞) := by
    rcases (ENNReal.mul_lt_top_iff.mp hfin_target) with ⟨-, h⟩ | h | h
    · exact h
    · exact absurd h hJ0
    · rw [h]; simp
  have hcomp_int : IntegrableOn (fun x => G (Φ x)) Ω :=
    ⟨hcomp_meas, (hasFiniteIntegral_iff_norm _).mpr hfin_source⟩
  refine ⟨hcomp_int, ?_⟩
  -- identify the real integrals via lintegrals
  have himg_real : ENNReal.ofReal (∫ z in Φ '' Ω, G z) =
      ∫⁻ z in Φ '' Ω, ENNReal.ofReal (G z) :=
    ofReal_integral_eq_lintegral_ofReal hGint hGnonneg
  have hsrc_real : ENNReal.ofReal (∫ x in Ω, G (Φ x)) =
      ∫⁻ x in Ω, ENNReal.ofReal (G (Φ x)) :=
    ofReal_integral_eq_lintegral_ofReal hcomp_int hcomp_nonneg
  have hG_eq := m6_lintegral_swarmPhi_image (e := e) (β := β) (b := b) (e' := e')
    hb hΩ hs (fun z => ENNReal.ofReal (G z))
  have hlin : (∫⁻ z in Φ '' Ω, ENNReal.ofReal (G z)) =
      ENNReal.ofReal c * ∫⁻ x in Ω, ENNReal.ofReal (G (Φ x)) := by
    rw [hG_eq, lintegral_const_mul' (ENNReal.ofReal c)
      (fun x => ENNReal.ofReal (G (Φ x))) hJtop]
  have hint_nonneg : 0 ≤ ∫ z in Φ '' Ω, G z := integral_nonneg_of_ae hGnonneg
  have hsrc_nonneg : 0 ≤ ∫ x in Ω, G (Φ x) := integral_nonneg_of_ae hcomp_nonneg
  have heq : ENNReal.ofReal (∫ z in Φ '' Ω, G z) =
      ENNReal.ofReal c * ENNReal.ofReal (∫ x in Ω, G (Φ x)) := by
    rw [himg_real, hlin, ← hsrc_real]
  have h1 : (∫ z in Φ '' Ω, G z) = c * ∫ x in Ω, G (Φ x) := by
    have h := congrArg ENNReal.toReal heq
    simpa [ENNReal.toReal_ofReal hint_nonneg, ENNReal.toReal_ofReal hsrc_nonneg,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hcpos.le] using h
  rw [h1]
  field_simp [hc0]


/-! ### Pushing a representative forward through the flattening map -/

lemma m6_isRep_flatten_pushforward [NeZero d] {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    (hΩ'open : IsOpen (swarmPhi e β b e' '' Ω))
    {v : L2Pair volume Ω} {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U)
    {v' : L2Pair volume (swarmPhi e β b e' '' Ω)}
    (hv'ae : ∀ᵐ x ∂volume.restrict Ω,
      v'.fst (swarmPhi e β b e' x) = v.fst x) :
    IsRep e' v' (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      U (swarmFlattenInv β b z)) := by
  let Φ := swarmPhi e β b e'
  let Ψ := swarmPsi e β b e'
  let Ω' := Φ '' Ω
  have hΨ_mem : ∀ z ∈ Ω', Ψ z ∈ Ω := by
    rintro z ⟨x, hx, rfl⟩
    rw [show Ψ (Φ x) = x from swarmPsi_swarmPhi hb (hs x hx)]
    exact hx
  have hΦΨ : ∀ z ∈ Ω', Φ (Ψ z) = z := by
    intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    rw [show Ψ (Φ x) = x from swarmPsi_swarmPhi hb (hs x hx)]
  constructor
  · -- a.e. equality
    have hqΨ : Measure.QuasiMeasurePreserving Ψ (volume.restrict Ω') (volume.restrict Ω) :=
      swarm_quasiMeasurePreserving_swarmPsi (e := e) (e' := e') (β := β) (b := b)
        hb hΩ hs hΩ'open
    have hae1 : ∀ᵐ z ∂volume.restrict Ω', v'.fst (Φ (Ψ z)) = v.fst (Ψ z) :=
      hqΨ.ae (by simpa [Φ, Ω'] using hv'ae)
    have hae2 : ∀ᵐ z ∂volume.restrict Ω',
        (v.fst : 𝔼 → ℝ) (Ψ z) = U ((coordIso e).symm (Ψ z)) :=
      hqΨ.ae hU.ae_eq
    filter_upwards [hae1, hae2, ae_restrict_mem hΩ'open.measurableSet]
      with z h1 h2 hz
    show v'.fst z = U (swarmFlattenInv β b ((coordIso e').symm z))
    rw [← hΦΨ z hz, h1, h2]
    have hx := hΨ_mem z hz
    have hcoord : (coordIso e').symm (Φ (Ψ z)) =
        flatten β b ((coordIso e).symm (Ψ z)) :=
      swarm_coord_symm_swarmPhi (Ψ z)
    rw [hcoord, swarm_flattenInv_flatten hb (hs (Ψ z) hx)]
  · -- smoothness on the regular part
    let S' : Set (RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :=
      (coordIso e') ⁻¹' Ω' ∩ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)
    have hSopen : IsOpen S' :=
      (hΩ'open.preimage (coordIso e').continuous).inter isOpen_regularModel
    rw [hSopen.contDiffOn_iff]
    intro z hz
    have hzΩ' : coordIso e' z ∈ Ω' := hz.1
    rcases hzΩ' with ⟨x0, hx0Ω, hx0eq⟩
    set y0 : RealConeModel κ ι := (coordIso e).symm x0
    have hflat : flatten β b y0 = z := by
      apply (coordIso e').injective
      rw [← hx0eq]
      rfl
    have hslit : y0.cone b ∈ Complex.slitPlane := hs x0 hx0Ω
    have hη : swarmPlaneComplex b z ∈ Complex.slitPlane := by
      rw [← hflat]
      exact (swarm_planeComplex_flatten_inv_conditions hb hslit).1
    have hy0Ω : y0 ∈ coordIso e ⁻¹' Ω := by
      change coordIso e y0 ∈ Ω
      simpa [y0] using hx0Ω
    have hy0reg : y0 ∈ regularModel κ ι := by
      intro a
      by_cases ha : a = b
      · subst ha
        exact Complex.slitPlane_ne_zero hslit
      · have hcone : y0.cone a = z.cone ⟨a, ha⟩ := by
          rw [← hflat, flatten_cone]
        rw [hcone]
        exact hz.2 ⟨a, ha⟩
    have hopenModel : IsOpen (coordIso e ⁻¹' Ω ∩ regularModel κ ι) :=
      (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel
    have hUat : ContDiffAt ℝ 2 U y0 :=
      hU.contDiffOn.contDiffAt (hopenModel.mem_nhds ⟨hy0Ω, hy0reg⟩)
    have hinv_z : swarmFlattenInv β b z = y0 := by
      rw [← hflat]
      exact swarm_flattenInv_flatten hb hslit
    have hinvAt : ContDiffAt ℝ 2 (swarmFlattenInv β b) z :=
      swarm_contDiffAt_flattenInv (β := β) (b := b) hη
    have hUat' : ContDiffAt ℝ 2 U (swarmFlattenInv β b z) := by rwa [hinv_z]
    exact hUat'.comp z hinvAt


/-! ### Eventual equality of a representative and its flattened pushforward -/

lemma m6_eventuallyEq_flat_rep [NeZero d] {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    (hΩ'open : IsOpen (swarmPhi e β b e' '' Ω))
    {F : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω}
    {U : RealConeModel κ ι → ℝ}
    (hv : (coneCoeff β e).IsWeakSolution F v) (hU : IsRep e v U)
    {v' : L2Pair volume (swarmPhi e β b e' '' Ω)}
    (hU' : IsRep e' v' (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      U (swarmFlattenInv β b z)))
    (hv'ae : ∀ᵐ x ∂volume.restrict Ω,
      v'.fst (swarmPhi e β b e' x) = v.fst x)
    {V : Set (RealConeModel κ ι)} (hVopen : IsOpen V) {y : RealConeModel κ ι}
    (hyV : y ∈ V) (hVΩ : ∀ z ∈ V, coordIso e z ∈ Ω)
    (hVslit : ∀ z ∈ V, z.cone b ∈ Complex.slitPlane)
    (hVreg : ∀ z ∈ V, z ∈ regularModel κ ι) :
    U =ᶠ[𝓝 y] fun z => U (swarmFlattenInv β b (flatten β b z)) := by
  let Φ := swarmPhi e β b e'
  let Ω' := Φ '' Ω
  let f1 : 𝔼 → ℝ := fun x => U ((coordIso e).symm x)
  let g1 : 𝔼 → ℝ := fun x => U (swarmFlattenInv β b ((coordIso e').symm (Φ x)))
  have hqΦ : Measure.QuasiMeasurePreserving Φ (volume.restrict Ω) (volume.restrict Ω') :=
    swarm_quasiMeasurePreserving_swarmPhi (e := e) (e' := e') (β := β) (b := b)
      hb hΩ hs hΩ'open
  have hU'_ae : (v'.fst : 𝔼 → ℝ) =ᵐ[volume.restrict Ω']
      fun x => U (swarmFlattenInv β b ((coordIso e').symm x)) := hU'.ae_eq
  have h3 : ∀ᵐ x ∂volume.restrict Ω,
      v'.fst (Φ x) = U (swarmFlattenInv β b ((coordIso e').symm (Φ x))) :=
    hqΦ.ae hU'_ae
  have haeΩ : ∀ᵐ x ∂volume.restrict Ω,
      f1 x = U (swarmFlattenInv β b (flatten β b ((coordIso e).symm x))) := by
    filter_upwards [hU.ae_eq, hv'ae, h3] with x hx1 hx2 hx3
    show U ((coordIso e).symm x) = U (swarmFlattenInv β b (flatten β b ((coordIso e).symm x)))
    rw [← hx1, ← hx2, hx3, swarm_coord_symm_swarmPhi x]
  let W : Set 𝔼 := coordIso e '' V
  have hWopen : IsOpen W := (LinearIsometryEquiv.toHomeomorph (coordIso e)).isOpenMap V hVopen
  have hWsub : W ⊆ Ω := by
    rintro x ⟨z, hzV, rfl⟩
    exact hVΩ z hzV
  have haeW : f1 =ᵐ[volume.restrict W]
      fun x => U (swarmFlattenInv β b (flatten β b ((coordIso e).symm x))) :=
    ae_restrict_of_ae_restrict_of_subset hWsub haeΩ
  have hf1_cont : ContinuousOn f1 W := by
    have hdiff : ContDiffOn ℝ 2 f1 W := by
      rw [hWopen.contDiffOn_iff]
      rintro x ⟨z, hzV, rfl⟩
      have hzΩ : coordIso e z ∈ Ω := hVΩ z hzV
      have hzreg : z ∈ regularModel κ ι := hVreg z hzV
      have hopenModel : IsOpen (coordIso e ⁻¹' Ω ∩ regularModel κ ι) :=
        (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel
      have hUat : ContDiffAt ℝ 2 U z :=
        hU.contDiffOn.contDiffAt (hopenModel.mem_nhds ⟨by simpa using hzΩ, hzreg⟩)
      have hz_eq : (coordIso e).symm ((coordIso e) z) = z :=
        (coordIso e).symm_apply_apply z
      have hUat' : ContDiffAt ℝ 2 U ((coordIso e).symm ((coordIso e) z)) := by
        rwa [hz_eq]
      have hlin : ContDiffAt ℝ 2 (fun x : 𝔼 => (coordIso e).symm x) (coordIso e z) :=
        (LinearIsometryEquiv.contDiff (coordIso e).symm).contDiffAt
      have hcomp := ContDiffAt.comp (x := coordIso e z) hUat' hlin
      simpa [f1, Function.comp_def] using hcomp
    exact hdiff.continuousOn
  have hg1_cont : ContinuousOn g1 W := by
    have hdiff : ContDiffOn ℝ 2 g1 W := by
      rw [hWopen.contDiffOn_iff]
      rintro x ⟨z, hzV, rfl⟩
      have hzΩ : coordIso e z ∈ Ω := hVΩ z hzV
      have hzslit : z.cone b ∈ Complex.slitPlane := hVslit z hzV
      have hzreg : z ∈ regularModel κ ι := hVreg z hzV
      have hflatAt : ContDiffAt ℝ 2 (flatten β b) z :=
        swarm_contDiffAt_flatten (β := β) (b := b) hzslit
      have hzflatreg : flatten β b z ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) :=
        swarm_flatten_mem_regularModel hzreg
      have hzflatΩ : coordIso e' (flatten β b z) ∈ Ω' := by
        have hmem : swarmPhi e β b e' (coordIso e z) ∈ Ω' := ⟨coordIso e z, hzΩ, rfl⟩
        simpa [swarmPhi] using hmem
      have hopen' : IsOpen (coordIso e' ⁻¹' Ω' ∩
          regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :=
        (hΩ'open.preimage (coordIso e').continuous).inter isOpen_regularModel
      have hU'at : ContDiffAt ℝ 2
          (fun z => U (swarmFlattenInv β b z))
          (flatten β b z) :=
        hU'.contDiffOn.contDiffAt (hopen'.mem_nhds ⟨by simpa using hzflatΩ, hzflatreg⟩)
      have hcomp := hU'at.comp z hflatAt
      -- rewrite codomain function to g1 at coordIso e z
      have hfun : (fun x : 𝔼 => U (swarmFlattenInv β b (flatten β b ((coordIso e).symm x)))) =
          g1 := by
        funext x
        simp only [g1, Φ]
        rw [swarm_coord_symm_swarmPhi]
      have hz_eq : (coordIso e).symm ((coordIso e) z) = z :=
        (coordIso e).symm_apply_apply z
      have hcomp_z : ContDiffAt ℝ 2
          (fun z => U (swarmFlattenInv β b (flatten β b z))) z := hcomp
      have hcomp_sub : ContDiffAt ℝ 2
          (fun z => U (swarmFlattenInv β b (flatten β b z)))
          ((coordIso e).symm ((coordIso e) z)) := by rwa [hz_eq]
      have hlin : ContDiffAt ℝ 2 (fun x : 𝔼 => (coordIso e).symm x) (coordIso e z) :=
        (LinearIsometryEquiv.contDiff (coordIso e).symm).contDiffAt
      have hc := ContDiffAt.comp (x := coordIso e z) hcomp_sub hlin
      have hcomp' : ContDiffAt ℝ 2
          (fun x : 𝔼 => U (swarmFlattenInv β b (flatten β b ((coordIso e).symm x))))
          (coordIso e z) := by
        simpa [Function.comp_def] using hc
      rwa [hfun] at hcomp'
    exact hdiff.continuousOn
  have haeW' : f1 =ᵐ[volume.restrict W] g1 := by
    refine haeW.congr (Eventually.of_forall fun x => ?_)
    simp only [g1, Φ]
    rw [swarm_coord_symm_swarmPhi]
  have hEqOn : Set.EqOn f1 g1 W :=
    Measure.eqOn_open_of_ae_eq haeW' hWopen hf1_cont hg1_cont
  have hcont_coord : ContinuousAt (coordIso e) y := (coordIso e).continuous.continuousAt
  have hyW : coordIso e y ∈ W := ⟨y, hyV, rfl⟩
  have hev : ∀ᶠ z in 𝓝 y, coordIso e z ∈ W :=
    hcont_coord.eventually (hWopen.mem_nhds hyW)
  filter_upwards [hev] with z hz
  have h := hEqOn hz
  -- f1 (coordIso e z) = U z
  have hf1z : f1 (coordIso e z) = U z := by
    simp [f1]
  have hg1z : g1 (coordIso e z) = U (swarmFlattenInv β b (flatten β b z)) := by
    simp only [g1, Φ]
    rw [swarm_coord_symm_swarmPhi, LinearIsometryEquiv.symm_apply_apply]
  show U z = U (swarmFlattenInv β b (flatten β b z))
  rw [← hf1z, ← hg1z]
  exact h


/-! ### Transfer between the real model and Euclidean coordinates -/

lemma m6_setIntegral_coordIso {e : RealConeIndex κ ι ≃ Fin d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : RealConeModel κ ι) (r : ℝ) (g : 𝔼 → E) :
    (∫ y in ball p r, g (coordIso e y)) = ∫ x in ball (coordIso e p) r, g x := by
  have hmp : MeasurePreserving (coordIso e) (volume : Measure (RealConeModel κ ι))
      (volume : Measure 𝔼) :=
    LinearIsometryEquiv.measurePreserving (coordIso e)
  have hemb : MeasurableEmbedding (coordIso e) :=
    (LinearIsometryEquiv.toHomeomorph (coordIso e)).measurableEmbedding
  have h := hmp.setIntegral_image_emb hemb g (ball p r)
  rw [LinearIsometryEquiv.image_ball] at h
  exact h.symm

lemma m6_integrableOn_coordIso {e : RealConeIndex κ ι ≃ Fin d}
    (p : RealConeModel κ ι) (r : ℝ) {g : 𝔼 → ℝ} :
    IntegrableOn (fun y : RealConeModel κ ι => g (coordIso e y)) (ball p r) ↔
      IntegrableOn g (ball (coordIso e p) r) := by
  have hmp : MeasurePreserving (coordIso e) (volume : Measure (RealConeModel κ ι))
      (volume : Measure 𝔼) :=
    LinearIsometryEquiv.measurePreserving (coordIso e)
  have hemb : MeasurableEmbedding (coordIso e) :=
    (LinearIsometryEquiv.toHomeomorph (coordIso e)).measurableEmbedding
  have h := hmp.integrableOn_comp_preimage hemb (f := g) (s := ball (coordIso e p) r)
  rw [swarm_preimage_ball_coordIso] at h
  exact h


/-! ### Finiteness of `D2Op` and uniform flattening witnesses -/

abbrev M6D2Ne (κ : Type) [DecidableEq κ] := {p : κ × κ // p.1 ≠ p.2}
abbrev M6D2Pure (β : κ → ConeAngle) [DecidableEq κ] := {a : κ // (β a).beta < 1 / 2}

abbrev M6D2OpCode (β : κ → ConeAngle) (ι : Type) [DecidableEq κ] [DecidableEq ι] :=
  (ι × ι) ⊕ (κ × ι) ⊕ (κ × ι) ⊕ M6D2Ne κ ⊕ M6D2Ne κ ⊕ M6D2Ne κ ⊕ κ ⊕
    M6D2Pure β ⊕ M6D2Pure β ⊕ M6D2Pure β

namespace M6D2OpCode

def codeSS {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : ι × ι) : M6D2OpCode β ι :=
  .inl p
def codeRS {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : κ × ι) : M6D2OpCode β ι :=
  .inr (.inl p)
def codeΘS {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : κ × ι) : M6D2OpCode β ι :=
  .inr (.inr (.inl p))
def codeRR {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : M6D2Ne κ) : M6D2OpCode β ι :=
  .inr (.inr (.inr (.inl p)))
def codeΘΘ {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : M6D2Ne κ) : M6D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inl p))))
def codeRΘ {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : M6D2Ne κ) : M6D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inl p)))))
def codeLap {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : κ) : M6D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))
def codeRRPure {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : M6D2Pure β) :
    M6D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
def codeΘΘPure {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : M6D2Pure β) :
    M6D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))
def codeRΘPure {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : M6D2Pure β) :
    M6D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr a))))))))

def decode (β : κ → ConeAngle) [DecidableEq κ] [DecidableEq ι] :
    M6D2OpCode β ι → D2Op β ι
  | .inl p => .ss p.1 p.2
  | .inr (.inl p) => .rs p.1 p.2
  | .inr (.inr (.inl p)) => .θs p.1 p.2
  | .inr (.inr (.inr (.inl p))) => .rr p.1.1 p.1.2 p.2
  | .inr (.inr (.inr (.inr (.inl p)))) => .θθ p.1.1 p.1.2 p.2
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) => .rθ p.1.1 p.1.2 p.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))) => .lap a
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))) => .rrPure a.1 a.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))) => .θθPure a.1 a.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr a)))))))) => .rθPure a.1 a.2

lemma decode_surjective (β : κ → ConeAngle) [DecidableEq κ] [DecidableEq ι] :
    Function.Surjective (decode β (ι := ι)) := by
  intro D
  cases D with
  | ss i j => exact ⟨codeSS (i, j), rfl⟩
  | rs a i => exact ⟨codeRS (a, i), rfl⟩
  | θs a i => exact ⟨codeΘS (a, i), rfl⟩
  | rr a b hab => exact ⟨codeRR ⟨(a, b), hab⟩, rfl⟩
  | θθ a b hab => exact ⟨codeΘΘ ⟨(a, b), hab⟩, rfl⟩
  | rθ a b hab => exact ⟨codeRΘ ⟨(a, b), hab⟩, rfl⟩
  | lap a => exact ⟨codeLap a, rfl⟩
  | rrPure a h => exact ⟨codeRRPure ⟨a, h⟩, rfl⟩
  | θθPure a h => exact ⟨codeΘΘPure ⟨a, h⟩, rfl⟩
  | rθPure a h => exact ⟨codeRΘPure ⟨a, h⟩, rfl⟩

end M6D2OpCode

instance m6_finite_D2Op (β : κ → ConeAngle) : Finite (D2Op β ι) :=
  Finite.of_surjective (M6D2OpCode.decode β) (M6D2OpCode.decode_surjective β)

instance m6_fintype_D2Op (β : κ → ConeAngle) : Fintype (D2Op β ι) :=
  Fintype.ofFinite _

/-- Data provided by `eval_flatten` for a single operator. -/
structure M6FlattenData (κ ι : Type) [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] (β : κ → ConeAngle) (b : κ) (D : D2Op β ι) where
  m : Fin 3 → ℝ → ℝ
  D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2)
  m₁ : Fin 2 → ℝ → ℝ
  M : ℝ
  hm : ∀ j, Differentiable ℝ (m j) ∧ ∀ t, |m j t| ≤ M ∧ |deriv (m j) t| ≤ M
  hm₁ : ∀ j, Differentiable ℝ (m₁ j) ∧ ∀ t, |m₁ j t| ≤ M ∧ |deriv (m₁ j) t| ≤ M
  heval : ∀ (U : RealConeModel κ ι → ℝ)
    (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
    (y : RealConeModel κ ι), y ∈ regularModel κ ι → y.cone b ∈ Complex.slitPlane →
    ContDiffAt ℝ 2 U' (flatten β b y) → U =ᶠ[𝓝 y] (fun z => U' (flatten β b z)) →
    D.eval U y = ∑ j, m j (y.cone b).arg * (D' j).eval U' (flatten β b y) +
      ‖y.cone b‖⁻¹ * ∑ i, m₁ i (y.cone b).arg *
        fderiv ℝ U' (flatten β b y) (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)

lemma m6FlattenData_nonempty {β : κ → ConeAngle} {b : κ} {D : D2Op β ι} :
    Nonempty (M6FlattenData κ ι β b D) := by
  obtain ⟨m, D', m₁, M, hm, hm₁, heval⟩ := eval_flatten β b D
  exact ⟨⟨m, D', m₁, M, hm, hm₁, heval⟩⟩

noncomputable def m6FlattenData {β : κ → ConeAngle} {b : κ} {D : D2Op β ι} :
    M6FlattenData κ ι β b D :=
  Classical.choice m6FlattenData_nonempty


lemma m6_eval_flatten_sq_bound {β : κ → ConeAngle} {b : κ} {D : D2Op β ι}
    (hdata : M6FlattenData κ ι β b D) {Mmax : ℝ} (hMmax0 : 0 ≤ Mmax)
    (hMle : hdata.M ≤ Mmax)
    {U : RealConeModel κ ι → ℝ}
    {U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    {y : RealConeModel κ ι} (hyreg : y ∈ regularModel κ ι)
    (hyslit : y.cone b ∈ Complex.slitPlane)
    (hU'at : ContDiffAt ℝ 2 U' (flatten β b y))
    (hUeq : U =ᶠ[𝓝 y] fun z => U' (flatten β b z)) {R : ℝ} (hR : 0 < R)
    (hrR : R ≤ ‖y.cone b‖) :
    (D.eval U y) ^ 2 ≤ 6 * Mmax ^ 2 *
      ((∑ j : Fin 3, ((hdata.D' j).eval U' (flatten β b y)) ^ 2) +
        (R⁻¹) ^ 2 * (∑ i : Fin 2,
          (fderiv ℝ U' (flatten β b y)
            (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) ^ 2)) := by
  have hM0 : 0 ≤ hdata.M := by
    have h := (hdata.hm 0).2 0
    exact le_trans (abs_nonneg _) h.1
  have hval := hdata.heval U U' y hyreg hyslit hU'at hUeq
  let a : Fin 3 → ℝ := fun j => |(hdata.D' j).eval U' (flatten β b y)|
  let bb : Fin 2 → ℝ := fun i =>
    |fderiv ℝ U' (flatten β b y) (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)|
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j => abs_nonneg _
  have hb_nonneg : ∀ i, 0 ≤ bb i := fun i => abs_nonneg _
  have hterm1 : |∑ j : Fin 3, hdata.m j (y.cone b).arg *
        (hdata.D' j).eval U' (flatten β b y)| ≤
      Mmax * ∑ j : Fin 3, a j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        |hdata.m j (y.cone b).arg * (hdata.D' j).eval U' (flatten β b y)|
          ≤ Mmax * a j := by
      intro j _
      rw [show a j = |(hdata.D' j).eval U' (flatten β b y)| from rfl, abs_mul]
      have hmj : |hdata.m j (y.cone b).arg| ≤ Mmax :=
        ((hdata.hm j).2 (y.cone b).arg).1.trans hMle
      exact mul_le_mul hmj le_rfl (abs_nonneg _) hMmax0
    calc ∑ j : Fin 3, |hdata.m j (y.cone b).arg *
          (hdata.D' j).eval U' (flatten β b y)|
        ≤ ∑ j : Fin 3, Mmax * a j := Finset.sum_le_sum hle
      _ = Mmax * ∑ j : Fin 3, a j := (Finset.mul_sum _ _ _).symm
  have hterm2 : |(‖y.cone b‖⁻¹) * ∑ i : Fin 2, hdata.m₁ i (y.cone b).arg *
        fderiv ℝ U' (flatten β b y) (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)| ≤
      ‖y.cone b‖⁻¹ * Mmax * ∑ i : Fin 2, bb i := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr (Complex.slitPlane_ne_zero hyslit |> norm_pos_iff.mpr))]
    have hinner : |∑ i : Fin 2, hdata.m₁ i (y.cone b).arg *
        fderiv ℝ U' (flatten β b y)
          (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)| ≤
        Mmax * ∑ i : Fin 2, bb i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
          |hdata.m₁ i (y.cone b).arg *
            fderiv ℝ U' (flatten β b y)
              (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)| ≤ Mmax * bb i := by
        intro i _
        rw [show bb i = |fderiv ℝ U' (flatten β b y)
          (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)| from rfl, abs_mul]
        have hmi : |hdata.m₁ i (y.cone b).arg| ≤ Mmax :=
          ((hdata.hm₁ i).2 (y.cone b).arg).1.trans hMle
        exact mul_le_mul hmi le_rfl (abs_nonneg _) hMmax0
      calc ∑ i : Fin 2, |hdata.m₁ i (y.cone b).arg *
            fderiv ℝ U' (flatten β b y)
              (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)|
          ≤ ∑ i : Fin 2, Mmax * bb i := Finset.sum_le_sum hle
        _ = Mmax * ∑ i : Fin 2, bb i := (Finset.mul_sum _ _ _).symm
    calc ‖y.cone b‖⁻¹ *
          |∑ i : Fin 2, hdata.m₁ i (y.cone b).arg *
            fderiv ℝ U' (flatten β b y)
              (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)|
        ≤ ‖y.cone b‖⁻¹ * (Mmax * ∑ i : Fin 2, bb i) :=
          mul_le_mul_of_nonneg_left hinner (by positivity : (0:ℝ) ≤ ‖y.cone b‖⁻¹)
      _ = ‖y.cone b‖⁻¹ * Mmax * ∑ i : Fin 2, bb i := by ring
  have hDbound : |D.eval U y| ≤
      Mmax * ∑ j : Fin 3, a j + ‖y.cone b‖⁻¹ * Mmax * ∑ i : Fin 2, bb i := by
    rw [hval]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hDnonneg : 0 ≤ |D.eval U y| := abs_nonneg _
  have hsq : (D.eval U y) ^ 2 = |D.eval U y| ^ 2 := (sq_abs _).symm
  have hm1 : (‖y.cone b‖⁻¹ * Mmax * ∑ i : Fin 2, bb i) =
      ‖y.cone b‖⁻¹ * (Mmax * ∑ i : Fin 2, bb i) := by ring
  have hsum1_nonneg : 0 ≤ ∑ j : Fin 3, a j :=
    Finset.sum_nonneg fun j _ => ha_nonneg j
  have hsum2_nonneg : 0 ≤ ∑ i : Fin 2, bb i :=
    Finset.sum_nonneg fun i _ => hb_nonneg i
  have hrpos : 0 < ‖y.cone b‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hyslit)
  have hsq1 : (∑ j : Fin 3, a j) ^ 2 ≤ 3 * ∑ j : Fin 3, (a j) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := a))
  have hsq2 : (∑ i : Fin 2, bb i) ^ 2 ≤ 2 * ∑ i : Fin 2, (bb i) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 2))) (f := bb))
  have hrinv_le : ‖y.cone b‖⁻¹ ≤ R⁻¹ := by
    exact inv_anti₀ hR hrR
  have hrinv_nonneg : 0 ≤ ‖y.cone b‖⁻¹ := (inv_pos.mpr hrpos).le
  have hRinv_nonneg : 0 ≤ R⁻¹ := (inv_pos.mpr hR).le
  have hA : (Mmax * ∑ j : Fin 3, a j) ^ 2 ≤
      Mmax ^ 2 * (3 * ∑ j : Fin 3, (a j) ^ 2) := by
    calc (Mmax * ∑ j : Fin 3, a j) ^ 2 = Mmax ^ 2 * (∑ j : Fin 3, a j) ^ 2 := by ring
      _ ≤ Mmax ^ 2 * (3 * ∑ j : Fin 3, (a j) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
  have hB : (‖y.cone b‖⁻¹ * Mmax * ∑ i : Fin 2, bb i) ^ 2 ≤
      Mmax ^ 2 * (R⁻¹ ^ 2 * (2 * ∑ i : Fin 2, (bb i) ^ 2)) := by
    have h1 : (‖y.cone b‖⁻¹ * Mmax * ∑ i : Fin 2, bb i) ^ 2 =
        Mmax ^ 2 * ‖y.cone b‖⁻¹ ^ 2 * (∑ i : Fin 2, bb i) ^ 2 := by ring
    rw [h1]
    have hinv_sq : ‖y.cone b‖⁻¹ ^ 2 ≤ R⁻¹ ^ 2 := by
      gcongr
    have hM2 : 0 ≤ Mmax ^ 2 := sq_nonneg _
    have hsq2' : (∑ i : Fin 2, bb i) ^ 2 ≤ 2 * ∑ i : Fin 2, (bb i) ^ 2 := hsq2
    have hprod := mul_le_mul_of_nonneg_left hsq2' hM2
    calc Mmax ^ 2 * ‖y.cone b‖⁻¹ ^ 2 * (∑ i : Fin 2, bb i) ^ 2
        = Mmax ^ 2 * (∑ i : Fin 2, bb i) ^ 2 * ‖y.cone b‖⁻¹ ^ 2 := by ring
      _ ≤ Mmax ^ 2 * (∑ i : Fin 2, bb i) ^ 2 * R⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left hinv_sq (mul_nonneg hM2 (sq_nonneg _))
      _ = Mmax ^ 2 * ((∑ i : Fin 2, bb i) ^ 2 * R⁻¹ ^ 2) := by ring
      _ ≤ Mmax ^ 2 * ((2 * ∑ i : Fin 2, (bb i) ^ 2) * R⁻¹ ^ 2) := by gcongr
      _ = Mmax ^ 2 * (R⁻¹ ^ 2 * (2 * ∑ i : Fin 2, (bb i) ^ 2)) := by ring
  have hAB : |D.eval U y| ^ 2 ≤
      2 * (Mmax * ∑ j : Fin 3, a j) ^ 2 +
        2 * (‖y.cone b‖⁻¹ * Mmax * ∑ i : Fin 2, bb i) ^ 2 := by
    set A : ℝ := Mmax * ∑ j : Fin 3, a j
    set B : ℝ := ‖y.cone b‖⁻¹ * Mmax * ∑ i : Fin 2, bb i
    have h1 : |D.eval U y| ≤ A + B := hDbound
    have h2 : |D.eval U y| ^ 2 ≤ (A + B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (A - B)]
  have hsum_nonneg1 : 0 ≤ ∑ j : Fin 3, ((hdata.D' j).eval U' (flatten β b y)) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsum_nonneg2 : 0 ≤ ∑ i : Fin 2,
      (fderiv ℝ U' (flatten β b y)
        (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsum_a : (∑ j : Fin 3, (a j) ^ 2) =
      ∑ j : Fin 3, ((hdata.D' j).eval U' (flatten β b y)) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact sq_abs _
  have hsum_b : (∑ i : Fin 2, (bb i) ^ 2) =
      ∑ i : Fin 2, (fderiv ℝ U' (flatten β b y)
        (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact sq_abs _
  rw [hsum_a] at hsq1 hA
  rw [hsum_b] at hsq2 hB
  rw [hsq]
  nlinarith [hAB, hA, hB, hsq1, hsq2, sq_nonneg Mmax, sq_nonneg (R⁻¹),
    mul_nonneg (sq_nonneg Mmax) hsum_nonneg1,
    mul_nonneg (mul_nonneg (sq_nonneg Mmax) (sq_nonneg R⁻¹)) hsum_nonneg2]


lemma m6_aestronglyMeasurable_comp_swarmPhi [NeZero d]
    {e : RealConeIndex κ ι ≃ Fin d} {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    (hΩ'open : IsOpen (swarmPhi e β b e' '' Ω))
    {E : Type*} [NormedAddCommGroup E] {g : 𝔼 → E}
    (hg : AEStronglyMeasurable g (volume.restrict (swarmPhi e β b e' '' Ω))) :
    AEStronglyMeasurable (fun x => g (swarmPhi e β b e' x)) (volume.restrict Ω) := by
  have hq : Measure.QuasiMeasurePreserving (swarmPhi e β b e')
      (volume.restrict Ω) (volume.restrict (swarmPhi e β b e' '' Ω)) :=
    swarm_quasiMeasurePreserving_swarmPhi (e := e) (e' := e') (β := β) (b := b)
      hb hΩ hs hΩ'open
  have hmap : AEStronglyMeasurable g
      (Measure.map (swarmPhi e β b e') (volume.restrict Ω)) :=
    AEStronglyMeasurable.mono_ac hq.absolutelyContinuous hg
  exact AEStronglyMeasurable.comp_measurable hmap (swarm_measurable_swarmPhi β b e')

lemma m6_aestronglyMeasurable_of_continuousOn_regular [NeZero d]
    {g : RealConeModel κ ι → ℝ} (hg : ContinuousOn g (regularModel κ ι))
    (s : Set (RealConeModel κ ι)) :
    AEStronglyMeasurable g (volume.restrict s) := by
  have hm : AEStronglyMeasurable g volume := by
    have h := hg.aestronglyMeasurable (μ := volume) isOpen_regularModel.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_regularModel] at h
  exact hm.restrict


lemma m6_measurable_ite_continuousOn {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {O : Set α} (hO : IsOpen O) {g : α → ℝ} (hg : ContinuousOn g O) :
    Measurable (fun x => if x ∈ O then g x else (0 : ℝ)) := by
  classical
  apply measurable_of_Iio
  intro a
  change MeasurableSet {x : α | (if x ∈ O then g x else (0 : ℝ)) < a}
  by_cases ha : (0 : ℝ) < a
  · have hset : {x | (if x ∈ O then g x else (0 : ℝ)) < a} =
        Oᶜ ∪ {x | x ∈ O ∧ g x < a} := by
      ext x
      by_cases hx : x ∈ O
      · simp [hx]
      · simp [hx, ha]
    rw [hset]
    exact hO.measurableSet.compl.union
      (hg.isOpen_inter_preimage hO isOpen_Iio).measurableSet
  · have hset : {x | (if x ∈ O then g x else (0 : ℝ)) < a} =
        {x | x ∈ O ∧ g x < a} := by
      ext x
      by_cases hx : x ∈ O <;> simp [hx, ha]
    rw [hset]
    exact (hg.isOpen_inter_preimage hO isOpen_Iio).measurableSet

lemma m6_fderiv_comp_coordIso_symm {e : RealConeIndex κ ι ≃ Fin d}
    (U : RealConeModel κ ι → ℝ) (z : RealConeModel κ ι) (w : RealConeModel κ ι) :
    fderiv ℝ (fun x : 𝔼 => U ((coordIso e).symm x)) (coordIso e z) (coordIso e w) =
      fderiv ℝ U z w := by
  have hfd := (coordIso e).symm.toContinuousLinearEquiv.comp_right_fderiv
    (𝕜 := ℝ) (f := U) (x := coordIso e z)
  have hfd' : fderiv ℝ (fun x : 𝔼 => U ((coordIso e).symm x)) (coordIso e z) =
      (fderiv ℝ U ((coordIso e).symm (coordIso e z))).comp
        ((coordIso e).symm.toContinuousLinearEquiv : 𝔼 →L[ℝ] RealConeModel κ ι) := by
    simpa [Function.comp_def] using hfd
  rw [hfd']
  simp


lemma m6_pullback_D2Op_integral [NeZero d] {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    (hΩ'open : IsOpen (swarmPhi e β b e' '' Ω))
    (p : RealConeModel κ ι) {s : ℝ}
    (hΩcsub : Metric.ball (coordIso e p) s ⊆ Ω)
    (p' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) {ρ : ℝ}
    (hΦsub : swarmPhi e β b e' '' Metric.ball (coordIso e p) s ⊆
      Metric.ball (coordIso e' p') ρ)
    (D' : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
    (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
    (hGint : IntegrableOn (fun y : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      (D'.eval U' y) ^ 2) (Metric.ball p' ρ)) :
    IntegrableOn (fun y : RealConeModel κ ι => (D'.eval U' (flatten β b y)) ^ 2)
        (Metric.ball p s) ∧
      (∫ y in Metric.ball p s, (D'.eval U' (flatten β b y)) ^ 2) ≤
        (β b).beta⁻¹ * ∫ y in Metric.ball p' ρ, (D'.eval U' y) ^ 2 := by
  set Ωc : Set 𝔼 := Metric.ball (coordIso e p) s with hΩcdef
  have hΩcopen : IsOpen Ωc := Metric.isOpen_ball
  have hs_c : ∀ x ∈ Ωc, ((coordIso e).symm x).cone b ∈ Complex.slitPlane :=
    fun x hx => hs x (hΩcsub hx)
  let Gj : 𝔼 → ℝ := fun z => (D'.eval U' ((coordIso e').symm z)) ^ 2
  -- integrability on the Euclidean ball
  have hcomp_model : IntegrableOn (fun y : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      Gj (coordIso e' y)) (Metric.ball p' ρ) := by
    refine hGint.congr ?_
    filter_upwards with y
    simp [Gj]
  have hi_eucl : IntegrableOn Gj (Metric.ball (coordIso e' p') ρ) :=
    (m6_integrableOn_coordIso (e := e') p' ρ).mp hcomp_model
  have hi_phi : IntegrableOn Gj (swarmPhi e β b e' '' Ωc) :=
    hi_eucl.mono_set hΦsub
  have hnn : 0 ≤ᵐ[volume.restrict (swarmPhi e β b e' '' Ωc)] Gj :=
    Eventually.of_forall fun z => sq_nonneg _
  obtain ⟨hi_comp, hint_eq⟩ := m6_integral_swarmPhi_image (e := e) (β := β) (b := b)
    (e' := e') hb hΩcopen hs_c (G := Gj) hi_phi.aestronglyMeasurable hi_phi hnn
  -- bound the flattened integral by the model-ball integral
  have hi_eucl_le : (∫ z in swarmPhi e β b e' '' Ωc, Gj z) ≤
      ∫ x in Metric.ball (coordIso e' p') ρ, Gj x := by
    refine setIntegral_mono_set hi_eucl (Eventually.of_forall fun z => sq_nonneg _)
      (Eventually.of_forall hΦsub)
  have heucl_model : (∫ x in Metric.ball (coordIso e' p') ρ, Gj x) =
      ∫ y in Metric.ball p' ρ, (D'.eval U' y) ^ 2 := by
    rw [← m6_setIntegral_coordIso (e := e') p' ρ Gj]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [Gj]
  have hcomp_le : (∫ x in Ωc, Gj (swarmPhi e β b e' x)) ≤
      (β b).beta⁻¹ * ∫ y in Metric.ball p' ρ, (D'.eval U' y) ^ 2 := by
    rw [hint_eq, ← heucl_model]
    exact mul_le_mul_of_nonneg_left hi_eucl_le (inv_pos.mpr (β b).pos).le
  -- convert back to the model ball
  have hi_model_int : IntegrableOn (fun y : RealConeModel κ ι =>
      (fun x : 𝔼 => Gj (swarmPhi e β b e' x)) (coordIso e y)) (Metric.ball p s) :=
    (m6_integrableOn_coordIso (e := e) p s).mpr (by simpa [Ωc] using hi_comp)
  have hpt_model : ∀ y : RealConeModel κ ι,
      (fun x : 𝔼 => Gj (swarmPhi e β b e' x)) (coordIso e y) =
        (D'.eval U' (flatten β b y)) ^ 2 := by
    intro y
    show (D'.eval U' ((coordIso e').symm (swarmPhi e β b e' (coordIso e y)))) ^ 2 = _
    rw [swarm_coord_symm_swarmPhi]
    simp
  have htarget_int : IntegrableOn (fun y : RealConeModel κ ι =>
      (D'.eval U' (flatten β b y)) ^ 2) (Metric.ball p s) :=
    hi_model_int.congr (Eventually.of_forall fun y => hpt_model y)
  refine ⟨htarget_int, ?_⟩
  have hint_model_eq : (∫ y in Metric.ball p s, (D'.eval U' (flatten β b y)) ^ 2) =
      ∫ x in Ωc, Gj (swarmPhi e β b e' x) := by
    rw [← m6_setIntegral_coordIso (e := e) p s (fun x : 𝔼 => Gj (swarmPhi e β b e' x))]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact (hpt_model y).symm
  calc ∫ y in Metric.ball p s, (D'.eval U' (flatten β b y)) ^ 2
      = ∫ x in Ωc, Gj (swarmPhi e β b e' x) := hint_model_eq
    _ ≤ (β b).beta⁻¹ * ∫ y in Metric.ball p' ρ, (D'.eval U' y) ^ 2 := hcomp_le


lemma m6_pullback_gradient_integral_le [NeZero d] {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    (hΩ'open : IsOpen (swarmPhi e β b e' '' Ω))
    {F' : Lp ℝ 2 (volume.restrict (swarmPhi e β b e' '' Ω))}
    {v' : L2Pair volume (swarmPhi e β b e' '' Ω)}
    {U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    (hv' : (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution F' v')
    (hU' : IsRep e' v' U')
    (p : RealConeModel κ ι) {s : ℝ}
    (hΩcsub : Metric.ball (coordIso e p) s ⊆ Ω)
    (p' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) {ρ : ℝ}
    (hΦsub : swarmPhi e β b e' '' Metric.ball (coordIso e p) s ⊆
      Metric.ball (coordIso e' p') ρ)
    (hGflux_int : IntegrableOn (fun z : 𝔼 => ‖v'.snd z‖ ^ 2)
      (Metric.ball (coordIso e' p') ρ)) :
    IntegrableOn (fun y : RealConeModel κ ι => ∑ i : Fin 2,
        (fderiv ℝ U' (flatten β b y)
          (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) ^ 2) (Metric.ball p s) ∧
      (∫ y in Metric.ball p s, ∑ i : Fin 2,
        (fderiv ℝ U' (flatten β b y)
          (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) ^ 2) ≤
        2 * (β b).beta⁻¹ *
          ∫ z in Metric.ball (coordIso e' p') ρ, ‖v'.snd z‖ ^ 2 := by
  set Ωc : Set 𝔼 := Metric.ball (coordIso e p) s with hΩcdef
  have hΩcopen : IsOpen Ωc := Metric.isOpen_ball
  have hs_c : ∀ x ∈ Ωc, ((coordIso e).symm x).cone b ∈ Complex.slitPlane :=
    fun x hx => hs x (hΩcsub hx)
  -- flux composite integrability and integral bound
  let Gflux : 𝔼 → ℝ := fun z => ‖v'.snd z‖ ^ 2
  have hGflux_nn : 0 ≤ᵐ[volume.restrict (swarmPhi e β b e' '' Ωc)] Gflux :=
    Eventually.of_forall fun z => sq_nonneg _
  have hGflux_phi : IntegrableOn Gflux (swarmPhi e β b e' '' Ωc) :=
    hGflux_int.mono_set hΦsub
  obtain ⟨hflux_comp_int, hflux_comp_eq⟩ :=
    m6_integral_swarmPhi_image (e := e) (β := β) (b := b) (e' := e')
      hb hΩcopen hs_c (G := Gflux) hGflux_phi.aestronglyMeasurable hGflux_phi hGflux_nn
  have hflux_comp_le : (∫ x in Ωc, Gflux (swarmPhi e β b e' x)) ≤
      (β b).beta⁻¹ * ∫ z in Metric.ball (coordIso e' p') ρ, ‖v'.snd z‖ ^ 2 := by
    rw [hflux_comp_eq]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (β b).pos).le
    refine setIntegral_mono_set hGflux_int (Eventually.of_forall fun z => sq_nonneg _)
      (Eventually.of_forall hΦsub)
  -- gradient a.e. equality pulled back to Ωc
  have hqΦ : Measure.QuasiMeasurePreserving (swarmPhi e β b e')
      (volume.restrict Ω) (volume.restrict (swarmPhi e β b e' '' Ω)) :=
    swarm_quasiMeasurePreserving_swarmPhi (e := e) (e' := e') (β := β) (b := b)
      hb hΩ hs hΩ'open
  have hgrad_aeΩ' := m6_ae_eq_gradient_of_IsRep hΩ'open hv' hU'
  have hgrad_aeΩ : ∀ᵐ x ∂volume.restrict Ω,
      gradient (fun x : 𝔼 => U' ((coordIso e').symm x)) (swarmPhi e β b e' x) =
        v'.snd (swarmPhi e β b e' x) := by
    filter_upwards [hqΦ.ae hgrad_aeΩ'] with x hx
    exact hx.symm
  have hgrad_aeΩc : ∀ᵐ x ∂volume.restrict Ωc,
      gradient (fun x : 𝔼 => U' ((coordIso e').symm x)) (swarmPhi e β b e' x) =
        v'.snd (swarmPhi e β b e' x) :=
    ae_restrict_of_ae_restrict_of_subset hΩcsub hgrad_aeΩ
  -- the Euclidean gradient expression is a.e. equal to the inner products with the flux
  let w : Fin 2 → RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) :=
    fun i => EuclideanSpace.single (Sum.inr (Sum.inr i)) 1
  let Hsmall : 𝔼 → ℝ := fun x =>
    ∑ i : Fin 2,
      (⟪v'.snd (swarmPhi e β b e' x), coordIso e' (w i)⟫_ℝ) ^ 2
  have hHsmall_meas : AEStronglyMeasurable Hsmall (volume.restrict Ωc) := by
    have hvcomp0 : AEStronglyMeasurable
        (fun x : 𝔼 => v'.snd (swarmPhi e β b e' x)) (volume.restrict Ω) :=
      m6_aestronglyMeasurable_comp_swarmPhi (e := e) (β := β) (b := b) (e' := e')
        hb hΩ hs hΩ'open (g := fun z : 𝔼 => (v'.snd : 𝔼 → 𝔼) z)
        (by simpa using (Lp.aestronglyMeasurable v'.snd))
    have hvcomp : AEStronglyMeasurable
        (fun x : 𝔼 => v'.snd (swarmPhi e β b e' x)) (volume.restrict Ωc) := by
      have hmeas_eq : (volume.restrict Ω).restrict Ωc = volume.restrict Ωc := by
        rw [Measure.restrict_restrict hΩcopen.measurableSet, Set.inter_eq_left.mpr hΩcsub]
      exact hmeas_eq ▸ hvcomp0.restrict
    have hterm : ∀ i : Fin 2, AEStronglyMeasurable
        (fun x : 𝔼 => (⟪v'.snd (swarmPhi e β b e' x), coordIso e' (w i)⟫_ℝ) ^ 2)
        (volume.restrict Ωc) := by
      intro i
      have hinner : AEStronglyMeasurable
          (fun x : 𝔼 => ⟪v'.snd (swarmPhi e β b e' x), coordIso e' (w i)⟫_ℝ)
          (volume.restrict Ωc) :=
        (continuous_inner.comp_aestronglyMeasurable₂ hvcomp
          aestronglyMeasurable_const)
      exact hinner.pow 2
    have hHsmall_eq : Hsmall = fun x : 𝔼 =>
        (⟪v'.snd (swarmPhi e β b e' x), coordIso e' (w 0)⟫_ℝ) ^ 2 +
        (⟪v'.snd (swarmPhi e β b e' x), coordIso e' (w 1)⟫_ℝ) ^ 2 := by
      funext x
      simp [Hsmall, Fin.sum_univ_two]
    rw [hHsmall_eq]
    exact (hterm 0).add (hterm 1)
  have hHsmall_le : ∀ x, Hsmall x ≤ 2 * Gflux (swarmPhi e β b e' x) := by
    intro x
    have hcoord : ∀ i : Fin 2, ‖coordIso e' (w i)‖ = 1 := by
      intro i
      rw [(coordIso e').norm_map]
      simp [w]
    have hterm : ∀ i : Fin 2,
        (⟪v'.snd (swarmPhi e β b e' x), coordIso e' (w i)⟫_ℝ) ^ 2 ≤
          ‖v'.snd (swarmPhi e β b e' x)‖ ^ 2 := by
      intro i
      have hcs := abs_real_inner_le_norm (v'.snd (swarmPhi e β b e' x))
        (coordIso e' (w i))
      rw [hcoord i, mul_one] at hcs
      calc (⟪v'.snd (swarmPhi e β b e' x), coordIso e' (w i)⟫_ℝ) ^ 2
          = |⟪v'.snd (swarmPhi e β b e' x), coordIso e' (w i)⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v'.snd (swarmPhi e β b e' x)‖ ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcs 2
    calc Hsmall x = ∑ i : Fin 2,
          (⟪v'.snd (swarmPhi e β b e' x), coordIso e' (w i)⟫_ℝ) ^ 2 := rfl
      _ ≤ ∑ _i : Fin 2, ‖v'.snd (swarmPhi e β b e' x)‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = 2 * Gflux (swarmPhi e β b e' x) := by
          simp [Gflux]
  have hHsmall_int : IntegrableOn Hsmall Ωc := by
    refine Integrable.mono' (hflux_comp_int.const_mul 2) hHsmall_meas ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact hHsmall_le x
  have hHsmall_eq_grad : ∀ᵐ x ∂volume.restrict Ωc,
      Hsmall x = ∑ i : Fin 2,
        (fderiv ℝ U' (flatten β b ((coordIso e).symm x)) (w i)) ^ 2 := by
    filter_upwards [hgrad_aeΩc] with x hx
    -- inner product identity and chain rule
    have hyx : (coordIso e).symm (coordIso e ((coordIso e).symm x)) = (coordIso e).symm x := by
      simp
    have hterm : ∀ i : Fin 2,
        ⟪v'.snd (swarmPhi e β b e' x), coordIso e' (w i)⟫_ℝ =
          fderiv ℝ U' (flatten β b ((coordIso e).symm x)) (w i) := by
      intro i
      rw [← hx]
      have hgr := inner_gradient (fun x' : 𝔼 => U' ((coordIso e').symm x'))
        (swarmPhi e β b e' x) (coordIso e' (w i))
      rw [hgr]
      have hΦx : swarmPhi e β b e' x =
          coordIso e' (flatten β b ((coordIso e).symm x)) := rfl
      rw [hΦx]
      rw [m6_fderiv_comp_coordIso_symm (e := e') U'
        (flatten β b ((coordIso e).symm x)) (w i)]
    simp only [Hsmall, hterm]
  have hgrad_int_Ωc : IntegrableOn (fun x : 𝔼 => ∑ i : Fin 2,
      (fderiv ℝ U' (flatten β b ((coordIso e).symm x)) (w i)) ^ 2) Ωc :=
    hHsmall_int.congr hHsmall_eq_grad
  have hgrad_le_Ωc : (∫ x in Ωc, ∑ i : Fin 2,
      (fderiv ℝ U' (flatten β b ((coordIso e).symm x)) (w i)) ^ 2) ≤
      2 * ∫ x in Ωc, Gflux (swarmPhi e β b e' x) := by
    rw [← integral_congr_ae hHsmall_eq_grad]
    calc ∫ x in Ωc, Hsmall x
        ≤ ∫ x in Ωc, 2 * Gflux (swarmPhi e β b e' x) := by
          refine integral_mono_ae hHsmall_int (hflux_comp_int.const_mul 2) ?_
          filter_upwards with x
          exact hHsmall_le x
      _ = 2 * ∫ x in Ωc, Gflux (swarmPhi e β b e' x) := integral_const_mul _ _
  -- convert to the model ball
  have hgrad_pt : ∀ y : RealConeModel κ ι,
      (fun x : 𝔼 => ∑ i : Fin 2,
        (fderiv ℝ U' (flatten β b ((coordIso e).symm x)) (w i)) ^ 2) (coordIso e y) =
        ∑ i : Fin 2, (fderiv ℝ U' (flatten β b y)
          (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) ^ 2 := by
    intro y
    simp [w]
  have hgrad_int_model' : IntegrableOn (fun y : RealConeModel κ ι => ∑ i : Fin 2,
      (fderiv ℝ U' (flatten β b y)
        (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) ^ 2) (Metric.ball p s) := by
    refine ((m6_integrableOn_coordIso (e := e) p s
      (g := fun x : 𝔼 => ∑ i : Fin 2,
        (fderiv ℝ U' (flatten β b ((coordIso e).symm x)) (w i)) ^ 2)).mpr ?_).congr
      (Eventually.of_forall fun y => (hgrad_pt y))
    simpa [Ωc] using hgrad_int_Ωc
  refine ⟨hgrad_int_model', ?_⟩
  have hgrad_int_eq : (∫ y in Metric.ball p s, ∑ i : Fin 2,
      (fderiv ℝ U' (flatten β b y)
        (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) ^ 2) =
      ∫ x in Ωc, ∑ i : Fin 2,
        (fderiv ℝ U' (flatten β b ((coordIso e).symm x)) (w i)) ^ 2 := by
    rw [← m6_setIntegral_coordIso (e := e) p s (fun x : 𝔼 => ∑ i : Fin 2,
      (fderiv ℝ U' (flatten β b ((coordIso e).symm x)) (w i)) ^ 2)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact (hgrad_pt y).symm
  calc ∫ y in Metric.ball p s, ∑ i : Fin 2,
        (fderiv ℝ U' (flatten β b y)
          (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) ^ 2
      = ∫ x in Ωc, ∑ i : Fin 2,
          (fderiv ℝ U' (flatten β b ((coordIso e).symm x)) (w i)) ^ 2 := hgrad_int_eq
    _ ≤ 2 * ∫ x in Ωc, Gflux (swarmPhi e β b e' x) := hgrad_le_Ωc
    _ ≤ 2 * ((β b).beta⁻¹ * ∫ z in Metric.ball (coordIso e' p') ρ, ‖v'.snd z‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left hflux_comp_le (by norm_num)
    _ = 2 * (β b).beta⁻¹ * ∫ z in Metric.ball (coordIso e' p') ρ, ‖v'.snd z‖ ^ 2 := by
        ring


set_option maxHeartbeats 4000000 in
/-- The aligned far-from-singular-set Hessian bound (before removing the rotation). -/
theorem m6_hessianBound_far_aligned [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) (b : κ)
    (IH : ∀ e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d, ∃ C c : ℝ, 0 < c ∧
      ∀ (p : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) (R : ℝ), 0 < R →
        HessianBoundAt (fun a : {a : κ // a ≠ b} => β a.1) e' C c p R) :
    ∃ C c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R →
      p.cone b = (‖p.cone b‖ : ℂ) → R ≤ ‖p.cone b‖ / 2 →
      HessianBoundAt β e C c p R := by
  classical
  let β' : {a : κ // a ≠ b} → ConeAngle := fun a => β a.1
  let e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d :=
    Classical.choice (swarm_flattenIndexEquiv b e)
  obtain ⟨C0, c0, hc0pos, hC0⟩ := IH e'
  let C1 : ℝ := max C0 0
  let c1 : ℝ := min c0 (1 / 8)
  have hC10 : 0 ≤ C1 := le_max_right _ _
  have hc1pos : 0 < c1 := lt_min hc0pos (by norm_num)
  have hc1le_c0 : c1 ≤ c0 := min_le_left _ _
  have hc1le : c1 ≤ 1 / 8 := min_le_right _ _
  have hIH : ∀ (p' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) (R' : ℝ),
      0 < R' → HessianBoundAt β' e' C1 c1 p' R' := by
    intro p' R' hR'
    have h := hC0 p' R' hR'
    intro F' v' U' hv' hU' D'
    obtain ⟨hi, hb⟩ := h F' v' U' hv' hU' D'
    refine ⟨hi.mono_set (Metric.ball_subset_ball ?_), ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right hc1le_c0 hR'.le]
    · have hnonneg : 0 ≤ ‖F'‖ ^ 2 + R'⁻¹ ^ 4 * ‖v'.fst‖ ^ 2 := by positivity
      calc ∫ y in ball p' (c1 * R'), D'.eval U' y ^ 2
          ≤ ∫ y in ball p' (c0 * R'), D'.eval U' y ^ 2 := by
            refine setIntegral_mono_set hi (Eventually.of_forall fun y => sq_nonneg _)
              (Eventually.of_forall (Metric.ball_subset_ball ?_))
            nlinarith [mul_le_mul_of_nonneg_right hc1le_c0 hR'.le]
        _ ≤ C0 * (‖F'‖ ^ 2 + R'⁻¹ ^ 4 * ‖v'.fst‖ ^ 2) := hb
        _ ≤ C1 * (‖F'‖ ^ 2 + R'⁻¹ ^ 4 * ‖v'.fst‖ ^ 2) := by
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg
  obtain ⟨cflat, hcflatpos, hflattenball_raw⟩ :=
    flatten_ball (κ := κ) (ι := ι) β b (hβ b).le
  let cball : ℝ := min cflat (1 / 8)
  have hcballpos : 0 < cball := lt_min hcflatpos (by norm_num)
  have hcball_le : cball ≤ cflat := min_le_left _ _
  have hcball_le_eight : cball ≤ 1 / 8 := min_le_right _ _
  have hcβpos : 0 < (β b).beta := (β b).pos
  obtain ⟨Γ, hΓ0, hcac⟩ := @exists_caccioppoli_ball_scaled d _
  let c' : CoeffField 𝔼 volume := coneCoeff β' e'
  let lam' : ℝ := c'.lam
  let Lam' : ℝ := c'.Λ
  have hlam'pos : 0 < lam' := c'.lam_pos
  have hLam'pos : 0 < Lam' := c'.Λ_pos
  let A : ℝ := c1 * cball
  have hApos : 0 < A := mul_pos hc1pos hcballpos
  let c : ℝ := A / 2
  have hcpos : 0 < c := by positivity
  have hc_le_A : c ≤ A := by
    change A / 2 ≤ A
    nlinarith [hApos]
  have hc_le_quarter : c ≤ 1 / 4 := by
    have h1 : A ≤ 1 / 64 := by
      have h2 : c1 * cball ≤ (1 / 8 : ℝ) * (1 / 8) :=
        mul_le_mul hc1le hcball_le_eight (le_of_lt hcballpos) (by norm_num)
      have h3 : (1 / 8 : ℝ) * (1 / 8) = 1 / 64 := by norm_num
      rw [h3] at h2
      exact h2
    change A / 2 ≤ 1 / 4
    nlinarith
  have hc_le_one : c ≤ 1 := by linarith
  let Mmax : ℝ :=
    ∑ D : D2Op β ι, max (m6FlattenData (κ := κ) (ι := ι) (β := β) (b := b) (D := D)).M 0
  have hMmax0 : 0 ≤ Mmax := by
    refine Finset.sum_nonneg fun D _ => le_max_right _ _
  let Cpt : ℝ := 6 * Mmax ^ 2
  have hCpt0 : 0 ≤ Cpt := by positivity
  let Ccoef : ℝ := 3 * C1 * max 1 (cball⁻¹ ^ 4) +
    max (2 * A ^ 2 / lam') (2 * (1 + 4 * Lam' * Γ ^ 2) / (lam' * A ^ 2))
  have hCcoef0 : 0 ≤ Ccoef := by
    have hK0 : (0 : ℝ) ≤ max 1 (cball⁻¹ ^ 4) := le_trans zero_le_one (le_max_left _ _)
    have hYZ0 : (0 : ℝ) ≤ max (2 * A ^ 2 / lam')
        (2 * (1 + 4 * Lam' * Γ ^ 2) / (lam' * A ^ 2)) := by
      refine le_trans ?_ (le_max_left _ _)
      positivity
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC10) hK0) hYZ0
  let C : ℝ := Cpt * Ccoef
  refine ⟨C, c, hcpos, hc_le_one, ?_⟩
  intro p R hR hp_real hRb
  intro F v U hv hU D
  -- geometry of the aligned point p
  set t : ℝ := ‖p.cone b‖ with ht
  have htpos : 0 < t := by
    have h0 : 0 ≤ t := norm_nonneg _
    nlinarith
  have hp : p.cone b = (t : ℂ) := by simpa [t] using hp_real
  obtain ⟨hslitLip, himage⟩ := hflattenball_raw p t R htpos hp hR hRb
  have hRle : R ≤ t / 2 := hRb
  -- the Euclidean ball Ω and slit condition
  let Ω : Set 𝔼 := Metric.ball (coordIso e p) R
  have hΩopen : IsOpen Ω := Metric.isOpen_ball
  have hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane := by
    intro x hx
    have hxmem : x ∈ (coordIso e) '' Metric.ball p R := by
      rw [LinearIsometryEquiv.image_ball]
      exact hx
    rcases hxmem with ⟨y, hy, rfl⟩
    have hy_eq : (coordIso e).symm (coordIso e y) = y := (coordIso e).symm_apply_apply y
    rw [hy_eq]
    exact (hslitLip y hy).1
  have hslit_flat_lip : ∀ y ∈ Metric.ball p R,
      ‖flatten β b y - flatten β b p‖ ≤ ‖y - p‖ := by
    intro y hy
    exact (hslitLip y hy).2
  -- flatten the whole ball
  let Φ := swarmPhi e β b e'
  let Ω' : Set 𝔼 := Φ '' Ω
  obtain ⟨hΩ'open, hΦinj, F', v', hv', hF'ae, hv'ae, hF'norm, hv'norm⟩ :=
    flatten_transport (Ω := Ω) β b (hβ b).le e e' hΩopen hs hv
      (swarmPhi e β b e') (fun x => rfl)
  -- representative on the flattened side
  let U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ :=
    fun z => U (swarmFlattenInv β b z)
  have hU'Ω : IsRep e' v' U' :=
    m6_isRep_flatten_pushforward (e := e) (β := β) (b := b) (e' := e')
      (hβ b).le hΩopen hs hΩ'open hU hv'ae
  -- geometry of the flattened ball
  let p' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := flatten β b p
  let R' : ℝ := cball * R
  have hR'pos : 0 < R' := mul_pos hcballpos hR
  let ρ : ℝ := c1 * R'
  have hρpos : 0 < ρ := mul_pos hc1pos hR'pos
  have hρ_eq : ρ = A * R := by
    simp only [ρ, R', A]; ring
  have hmodel_sub : Metric.ball p' R' ⊆ flatten β b '' Metric.ball p R := by
    refine (Metric.ball_subset_ball ?_).trans himage
    exact mul_le_mul_of_nonneg_right hcball_le hR.le
  have hball_sub' : Metric.ball (coordIso e' p') R' ⊆ Ω' := by
    intro z hz
    have hz' : z ∈ (coordIso e') '' Metric.ball p' R' := by
      rw [LinearIsometryEquiv.image_ball]
      exact hz
    rcases hz' with ⟨w, hw, rfl⟩
    rcases hmodel_sub hw with ⟨y, hy, rfl⟩
    have hyΩ : coordIso e y ∈ Ω := by
      change coordIso e y ∈ Metric.ball (coordIso e p) R
      rw [← LinearIsometryEquiv.image_ball]
      exact ⟨y, hy, rfl⟩
    refine ⟨coordIso e y, hyΩ, ?_⟩
    simp [Φ, swarmPhi]
  have hball_2ρ_sub' : Metric.ball (coordIso e' p') (2 * ρ) ⊆ Ω' := by
    refine (Metric.ball_subset_ball ?_).trans hball_sub'
    nlinarith [hρ_eq, mul_pos hApos hR, hc1le]
  -- restricted pair and representative for IH
  let F'R : Lp ℝ 2 (volume.restrict (Metric.ball (coordIso e' p') R')) :=
    restrictLp hball_sub' F'
  let v'R : L2Pair volume (Metric.ball (coordIso e' p') R') :=
    L2Pair.restrict hball_sub' v'
  have hv'R : (coneCoeff β' e').IsWeakSolution F'R v'R :=
    CoeffField.IsWeakSolution.restrict hball_sub' hv'
  have hU'R : IsRep e' v'R U' := swarm_IsRep_restrict hball_sub' hU'Ω
  have hF'R_le : ‖F'R‖ ^ 2 ≤ ‖F'‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_restrictLp_le hball_sub' F') 2
  have hv'R_le : ‖v'R.fst‖ ^ 2 ≤ ‖v'.fst‖ ^ 2 := by
    rw [L2Pair.restrict_fst]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_restrictLp_le hball_sub' v'.fst) 2
  -- inner ball for the pullback
  let Ωc : Set 𝔼 := Metric.ball (coordIso e p) (c * R)
  have hΩc_open : IsOpen Ωc := Metric.isOpen_ball
  have hcR_le_R : c * R ≤ R := by nlinarith [hc_le_one, hR]
  have hΩc_sub_Ω : Ωc ⊆ Ω := Metric.ball_subset_ball hcR_le_R
  have hcR_le_ρ : c * R ≤ ρ := by
    rw [hρ_eq]
    exact mul_le_mul_of_nonneg_right hc_le_A hR.le
  have hΦΩc_sub_ball_ρ : swarmPhi e β b e' '' Ωc ⊆
      Metric.ball (coordIso e' p') ρ := by
    rintro z ⟨x, hx, rfl⟩
    have hxmem : x ∈ (coordIso e) '' Metric.ball p (c * R) := by
      rw [LinearIsometryEquiv.image_ball]
      exact hx
    rcases hxmem with ⟨y, hy, rfl⟩
    have hyR : y ∈ Metric.ball p R := Metric.ball_subset_ball hcR_le_R hy
    have hlip := (hslitLip y hyR).2
    have hdist_model : dist (flatten β b y) p' < c * R := by
      have h1 : ‖flatten β b y - flatten β b p‖ < c * R := by
        have h2 : ‖y - p‖ < c * R := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        exact lt_of_le_of_lt hlip h2
      simpa [dist_eq_norm, p'] using h1
    have hdist_iso : dist (coordIso e' (flatten β b y)) (coordIso e' p') =
        dist (flatten β b y) p' := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (coordIso e').norm_map _
    have hmem : dist (swarmPhi e β b e' (coordIso e y)) (coordIso e' p') < ρ := by
      have hΦx : swarmPhi e β b e' (coordIso e y) =
          coordIso e' (flatten β b ((coordIso e).symm (coordIso e y))) := rfl
      rw [show (coordIso e).symm (coordIso e y) = y from (coordIso e).symm_apply_apply y] at hΦx
      rw [hΦx, hdist_iso]
      exact lt_of_lt_of_le hdist_model hcR_le_ρ
    exact Metric.mem_ball.mpr hmem
  -- Caccioppoli inequality for the reduced weak solution
  have hF'_sq_int : Integrable (fun x : 𝔼 => (F' : 𝔼 → ℝ) x ^ 2) (volume.restrict Ω') :=
    (Lp.memLp F').integrable_sq
  have hv'_fst_sq_int : Integrable (fun x : 𝔼 => (v'.fst : 𝔼 → ℝ) x ^ 2)
      (volume.restrict Ω') :=
    (Lp.memLp v'.fst).integrable_sq
  have hF'_norm_sq : ‖F'‖ ^ 2 = ∫ x in Ω', (F' : 𝔼 → ℝ) x ^ 2 := by
    rw [norm_sq_eq_integral_L2 F']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [Real.norm_eq_abs, sq_abs]
  have hv'_fst_norm_sq : ‖v'.fst‖ ^ 2 = ∫ x in Ω', (v'.fst : 𝔼 → ℝ) x ^ 2 := by
    rw [norm_sq_eq_integral_L2 v'.fst]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [Real.norm_eq_abs, sq_abs]
  have hball_ρ_sub' : Metric.ball (coordIso e' p') ρ ⊆ Ω' :=
    (Metric.ball_subset_ball (by nlinarith [hρ_eq, mul_pos hApos hR, hc1le])).trans hball_sub'
  have houter_F : (∫ x in Metric.ball (coordIso e' p') (2 * ρ),
      (F' : 𝔼 → ℝ) x ^ 2) ≤ ‖F'‖ ^ 2 := by
    rw [hF'_norm_sq]
    refine setIntegral_mono_set hF'_sq_int (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall fun x hx => hball_2ρ_sub' hx)
  have houter_v : (∫ x in Metric.ball (coordIso e' p') (2 * ρ),
      (v'.fst : 𝔼 → ℝ) x ^ 2) ≤ ‖v'.fst‖ ^ 2 := by
    rw [hv'_fst_norm_sq]
    refine setIntegral_mono_set hv'_fst_sq_int (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall fun x hx => hball_2ρ_sub' hx)
  have hflux_ball_int : IntegrableOn (fun z : 𝔼 => ‖v'.snd z‖ ^ 2)
      (Metric.ball (coordIso e' p') ρ) := by
    have hint : Integrable (fun z : 𝔼 => ‖v'.snd z‖ ^ 2) (volume.restrict Ω') :=
      (Lp.memLp v'.snd).norm.integrable_sq
    have hintOn : IntegrableOn (fun z : 𝔼 => ‖v'.snd z‖ ^ 2) Ω' volume := hint
    exact IntegrableOn.mono_set hintOn hball_ρ_sub'
  have hCac_raw := hcac c' (fun t ht x => coneCoeffA_smul β' e' ht.ne' x)
    hΩ'open (coordIso e' p') hρpos hball_2ρ_sub' hv'
  change lam' * (∫ x in Metric.ball (coordIso e' p') ρ, ‖v'.snd x‖ ^ 2) ≤
      ρ ^ 2 * (∫ x in Metric.ball (coordIso e' p') (2 * ρ), (F' : 𝔼 → ℝ) x ^ 2) +
        (1 + 4 * Lam' * Γ ^ 2) / ρ ^ 2 *
          (∫ x in Metric.ball (coordIso e' p') (2 * ρ), (v'.fst : 𝔼 → ℝ) x ^ 2) at hCac_raw
  have hflux_ball_le : (∫ x in Metric.ball (coordIso e' p') ρ, ‖v'.snd x‖ ^ 2) ≤
      (ρ ^ 2 / lam') * ((β b).beta * ‖F‖ ^ 2) +
        ((1 + 4 * Lam' * Γ ^ 2) / (lam' * ρ ^ 2)) * ((β b).beta * ‖v.fst‖ ^ 2) := by
    have h1 : lam' * (∫ x in Metric.ball (coordIso e' p') ρ, ‖v'.snd x‖ ^ 2) ≤
        ρ ^ 2 * ‖F'‖ ^ 2 + (1 + 4 * Lam' * Γ ^ 2) / ρ ^ 2 * ‖v'.fst‖ ^ 2 := by
      calc lam' * (∫ x in Metric.ball (coordIso e' p') ρ, ‖v'.snd x‖ ^ 2)
          ≤ ρ ^ 2 * (∫ x in Metric.ball (coordIso e' p') (2 * ρ), (F' : 𝔼 → ℝ) x ^ 2) +
              (1 + 4 * Lam' * Γ ^ 2) / ρ ^ 2 *
                (∫ x in Metric.ball (coordIso e' p') (2 * ρ), (v'.fst : 𝔼 → ℝ) x ^ 2) :=
            hCac_raw
        _ ≤ ρ ^ 2 * ‖F'‖ ^ 2 + (1 + 4 * Lam' * Γ ^ 2) / ρ ^ 2 * ‖v'.fst‖ ^ 2 := by
            gcongr
    rw [hF'norm, hv'norm] at h1
    have hdiv : (∫ x in Metric.ball (coordIso e' p') ρ, ‖v'.snd x‖ ^ 2) ≤
        (ρ ^ 2 * ((β b).beta * ‖F‖ ^ 2) +
            (1 + 4 * Lam' * Γ ^ 2) / ρ ^ 2 * ((β b).beta * ‖v.fst‖ ^ 2)) / lam' := by
      rw [le_div_iff₀ hlam'pos]
      calc (∫ x in Metric.ball (coordIso e' p') ρ, ‖v'.snd x‖ ^ 2) * lam'
          = lam' * (∫ x in Metric.ball (coordIso e' p') ρ, ‖v'.snd x‖ ^ 2) := by ring
        _ ≤ ρ ^ 2 * ((β b).beta * ‖F‖ ^ 2) +
              (1 + 4 * Lam' * Γ ^ 2) / ρ ^ 2 * ((β b).beta * ‖v.fst‖ ^ 2) := h1
    calc (∫ x in Metric.ball (coordIso e' p') ρ, ‖v'.snd x‖ ^ 2)
        ≤ (ρ ^ 2 * ((β b).beta * ‖F‖ ^ 2) +
            (1 + 4 * Lam' * Γ ^ 2) / ρ ^ 2 * ((β b).beta * ‖v.fst‖ ^ 2)) / lam' := hdiv
      _ = (ρ ^ 2 / lam') * ((β b).beta * ‖F‖ ^ 2) +
            ((1 + 4 * Lam' * Γ ^ 2) / (lam' * ρ ^ 2)) * ((β b).beta * ‖v.fst‖ ^ 2) := by
          field_simp [hlam'pos.ne']
  -- bounds for each flattened operator applied to the representative
  have hExtract : ∀ j : Fin 3,
      IntegrableOn (fun y : RealConeModel κ ι =>
          (((m6FlattenData (κ := κ) (ι := ι) (β := β) (b := b) (D := D)).D' j).eval U')
            (flatten β b y) ^ 2) (Metric.ball p (c * R)) ∧
        (∫ y in Metric.ball p (c * R),
          (((m6FlattenData (κ := κ) (ι := ι) (β := β) (b := b) (D := D)).D' j).eval U')
            (flatten β b y) ^ 2) ≤
          C1 * (‖F‖ ^ 2 + R'⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
    intro j
    let Dj := (m6FlattenData (κ := κ) (ι := ι) (β := β) (b := b) (D := D)).D' j
    have hmodel := hIH p' R' hR'pos F'R v'R U' hv'R hU'R Dj
    have hmodel_int : IntegrableOn (fun y : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
        (Dj.eval U' y) ^ 2) (Metric.ball p' ρ) := by
      simpa [ρ, Dj] using hmodel.1
    have hmodel_le : (∫ y in Metric.ball p' ρ, (Dj.eval U' y) ^ 2) ≤
        C1 * (‖F'R‖ ^ 2 + R'⁻¹ ^ 4 * ‖v'R.fst‖ ^ 2) := by
      simpa [ρ, Dj] using hmodel.2
    obtain ⟨hpi_int, hpi_le⟩ := m6_pullback_D2Op_integral (e := e) (β := β) (b := b)
      (e' := e') (hβ b).le hΩopen hs hΩ'open p (s := c * R) hΩc_sub_Ω p' (ρ := ρ)
      hΦΩc_sub_ball_ρ Dj U' hmodel_int
    have hpi_le' : (∫ y in Metric.ball p (c * R), (Dj.eval U' (flatten β b y)) ^ 2) ≤
        (β b).beta⁻¹ * (C1 * (‖F'R‖ ^ 2 + R'⁻¹ ^ 4 * ‖v'R.fst‖ ^ 2)) :=
      hpi_le.trans (mul_le_mul_of_nonneg_left hmodel_le (inv_pos.mpr (β b).pos).le)
    have hnorm_bound : ‖F'R‖ ^ 2 + R'⁻¹ ^ 4 * ‖v'R.fst‖ ^ 2 ≤
        ‖F'‖ ^ 2 + R'⁻¹ ^ 4 * ‖v'.fst‖ ^ 2 := by
      gcongr
    have hpi_le'' : (∫ y in Metric.ball p (c * R), (Dj.eval U' (flatten β b y)) ^ 2) ≤
        (β b).beta⁻¹ * (C1 * (‖F'‖ ^ 2 + R'⁻¹ ^ 4 * ‖v'.fst‖ ^ 2)) := by
      refine hpi_le'.trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (β b).pos).le)
      exact mul_le_mul_of_nonneg_left hnorm_bound hC10
    have htrans : (β b).beta⁻¹ * (C1 * (‖F'‖ ^ 2 + R'⁻¹ ^ 4 * ‖v'.fst‖ ^ 2)) =
        C1 * (‖F‖ ^ 2 + R'⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
      rw [hF'norm, hv'norm]
      field_simp [(β b).pos.ne']
    refine ⟨hpi_int, ?_⟩
    rw [htrans] at hpi_le''
    exact hpi_le''
  -- gradient pullback bound
  obtain ⟨hGradInt_model, hGradLe_model⟩ :=
    m6_pullback_gradient_integral_le (e := e) (β := β) (b := b) (e' := e')
      (hβ b).le hΩopen hs hΩ'open hv' hU'Ω p (s := c * R) hΩc_sub_Ω p' (ρ := ρ)
      hΦΩc_sub_ball_ρ hflux_ball_int
  have hGradLe_bound : (∫ y in Metric.ball p (c * R), ∑ i : Fin 2,
      (fderiv ℝ U' (flatten β b y)
        (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) ^ 2) ≤
      2 * (β b).beta⁻¹ * ((ρ ^ 2 / lam') * ((β b).beta * ‖F‖ ^ 2) +
        ((1 + 4 * Lam' * Γ ^ 2) / (lam' * ρ ^ 2)) * ((β b).beta * ‖v.fst‖ ^ 2)) := by
    refine hGradLe_model.trans (mul_le_mul_of_nonneg_left hflux_ball_le ?_)
    positivity
  -- pointwise bound through the flattening formula
  let hadata := m6FlattenData (κ := κ) (ι := ι) (β := β) (b := b) (D := D)
  have hMle : hadata.M ≤ Mmax := by
    have hsummand : max hadata.M 0 ≤ Mmax :=
      Finset.single_le_sum (f := fun D' : D2Op β ι =>
        max (m6FlattenData (κ := κ) (ι := ι) (β := β) (b := b) (D := D')).M 0)
        (fun D' _ => le_max_right _ _) (Finset.mem_univ D)
    exact (le_max_left hadata.M 0).trans hsummand
  have hpt : ∀ᵐ y ∂volume.restrict (Metric.ball p (c * R)),
      (D.eval U y) ^ 2 ≤ Cpt *
        ((∑ j : Fin 3, ((hadata.D' j).eval U' (flatten β b y)) ^ 2) +
          (R⁻¹) ^ 2 * (∑ i : Fin 2,
            (fderiv ℝ U' (flatten β b y)
              (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) ^ 2)) := by
    filter_upwards [ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι)),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hyreg hyball
    have hyballR : y ∈ Metric.ball p R := Metric.ball_subset_ball hcR_le_R hyball
    have hyslit : y.cone b ∈ Complex.slitPlane := (hslitLip y hyballR).1
    -- lower bound for ‖y.cone b‖
    have hy_norm_lt : ‖y - p‖ < c * R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hyball
    have hcone_diff : ‖y.cone b - p.cone b‖ ≤ ‖y - p‖ := by
      have hsq := cone_norm_sq_le (y - p) b
      rw [RealConeModel.cone_sub] at hsq
      have hroot := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hroot
    have htri : t ≤ ‖y.cone b‖ + ‖y - p‖ := by
      have hpnorm : ‖p.cone b‖ = t := by
        rw [hp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
      have hsplit : p.cone b = y.cone b + (p.cone b - y.cone b) := by ring
      calc t = ‖p.cone b‖ := hpnorm.symm
        _ = ‖y.cone b + (p.cone b - y.cone b)‖ := by rw [← hsplit]
        _ ≤ ‖y.cone b‖ + ‖p.cone b - y.cone b‖ := norm_add_le _ _
        _ ≤ ‖y.cone b‖ + ‖y - p‖ := by
            have h2 : ‖p.cone b - y.cone b‖ ≤ ‖y - p‖ := by
              simpa [norm_sub_rev] using hcone_diff
            linarith [norm_nonneg (y.cone b)]
    have hRle_t : 2 * R ≤ t := by linarith
    have hycone : R ≤ ‖y.cone b‖ := by
      nlinarith [htri, hy_norm_lt, hc_le_quarter, hRle_t, hR]
    -- y is in the domain of Ω and flatten y in Ω'
    have hyΩ : coordIso e y ∈ Ω := by
      change coordIso e y ∈ Metric.ball (coordIso e p) R
      rw [← LinearIsometryEquiv.image_ball]
      exact ⟨y, hyballR, rfl⟩
    have hzflatΩ : coordIso e' (flatten β b y) ∈ Ω' := by
      have hmem : swarmPhi e β b e' (coordIso e y) ∈ Ω' := ⟨coordIso e y, hyΩ, rfl⟩
      simpa [swarmPhi] using hmem
    have hzflatreg : flatten β b y ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) :=
      swarm_flatten_mem_regularModel hyreg
    have hopen' : IsOpen ((coordIso e') ⁻¹' Ω' ∩
        regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :=
      (hΩ'open.preimage (coordIso e').continuous).inter isOpen_regularModel
    have hU'at : ContDiffAt ℝ 2 U' (flatten β b y) :=
      hU'Ω.contDiffOn.contDiffAt (hopen'.mem_nhds ⟨hzflatΩ, hzflatreg⟩)
    -- eventual equality of representatives
    let V : Set (RealConeModel κ ι) := Metric.ball p R ∩ regularModel κ ι
    have hVopen : IsOpen V := Metric.isOpen_ball.inter isOpen_regularModel
    have hyV : y ∈ V := ⟨hyballR, hyreg⟩
    have hVΩ : ∀ z ∈ V, coordIso e z ∈ Ω := by
      intro z hz
      change coordIso e z ∈ Metric.ball (coordIso e p) R
      rw [← LinearIsometryEquiv.image_ball]
      exact ⟨z, hz.1, rfl⟩
    have hVslit : ∀ z ∈ V, z.cone b ∈ Complex.slitPlane :=
      fun z hz => (hslitLip z hz.1).1
    have hVreg : ∀ z ∈ V, z ∈ regularModel κ ι := fun z hz => hz.2
    have hUeq := m6_eventuallyEq_flat_rep (e := e) (β := β) (b := b) (e' := e')
      (hβ b).le hΩopen hs hΩ'open hv hU hU'Ω hv'ae hVopen hyV hVΩ hVslit hVreg
    have hUeq' : U =ᶠ[𝓝 y] fun z => U' (flatten β b z) := by
      simpa [U'] using hUeq
    have hsq_bound := m6_eval_flatten_sq_bound (β := β) (b := b) (D := D)
      hadata hMmax0 hMle hyreg hyslit hU'at hUeq' hR hycone
    simpa [Cpt] using hsq_bound
  -- assemble the integral estimate
  let S1 : RealConeModel κ ι → ℝ := fun y =>
    ∑ j : Fin 3, ((hadata.D' j).eval U' (flatten β b y)) ^ 2
  let S2 : RealConeModel κ ι → ℝ := fun y =>
    ∑ i : Fin 2, (fderiv ℝ U' (flatten β b y)
      (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) ^ 2
  have hS1_int : IntegrableOn S1 (Metric.ball p (c * R)) := by
    have h := integrable_finsetSum (Finset.univ : Finset (Fin 3))
      (fun j _ => (hExtract j).1)
    simpa only [S1, hadata, IntegrableOn] using h
  have hS2_int : IntegrableOn S2 (Metric.ball p (c * R)) := by
    simpa [S2] using hGradInt_model
  have hS2c_int : IntegrableOn (fun y => (R⁻¹) ^ 2 * S2 y) (Metric.ball p (c * R)) :=
    hS2_int.const_mul ((R⁻¹) ^ 2)
  have hGfun_int : IntegrableOn (fun y => S1 y + (R⁻¹) ^ 2 * S2 y)
      (Metric.ball p (c * R)) :=
    hS1_int.add hS2c_int
  have hI1 : (∫ y in Metric.ball p (c * R), S1 y) ≤
      3 * C1 * max 1 (cball⁻¹ ^ 4) * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
    have hsum : (∫ y in Metric.ball p (c * R), S1 y) =
        ∑ j : Fin 3, ∫ y in Metric.ball p (c * R),
          ((hadata.D' j).eval U' (flatten β b y)) ^ 2 := by
      simp only [S1]
      exact integral_finsetSum (Finset.univ : Finset (Fin 3)) (fun j _ => (hExtract j).1)
    rw [hsum]
    calc ∑ j : Fin 3, (∫ y in Metric.ball p (c * R),
            ((hadata.D' j).eval U' (flatten β b y)) ^ 2)
        ≤ ∑ _j : Fin 3, C1 * (‖F‖ ^ 2 + R'⁻¹ ^ 4 * ‖v.fst‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => (hExtract j).2
      _ = 3 * C1 * (‖F‖ ^ 2 + R'⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num
          ring
      _ ≤ 3 * C1 * max 1 (cball⁻¹ ^ 4) * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
          have hK : (1 : ℝ) ≤ max 1 (cball⁻¹ ^ 4) := le_max_left _ _
          have hKin : cball⁻¹ ^ 4 ≤ max 1 (cball⁻¹ ^ 4) := le_max_right _ _
          have hRi : R'⁻¹ ^ 4 = cball⁻¹ ^ 4 * R⁻¹ ^ 4 := by
            have hR'eq : R' = cball * R := rfl
            rw [hR'eq, mul_inv, mul_pow]
          have hF0 : 0 ≤ ‖F‖ ^ 2 := sq_nonneg _
          have hv0 : 0 ≤ R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 := by positivity
          have hinner : ‖F‖ ^ 2 + R'⁻¹ ^ 4 * ‖v.fst‖ ^ 2 ≤
              max 1 (cball⁻¹ ^ 4) * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
            rw [hRi]
            have h1 : ‖F‖ ^ 2 ≤ max 1 (cball⁻¹ ^ 4) * ‖F‖ ^ 2 := by
              nlinarith [hK, hF0]
            have h2 : cball⁻¹ ^ 4 * R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 ≤
                max 1 (cball⁻¹ ^ 4) * (R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
              have hle := mul_le_mul_of_nonneg_right hKin
                (by positivity : 0 ≤ R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)
              linarith [hle]
            have hsplit : max 1 (cball⁻¹ ^ 4) * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) =
                max 1 (cball⁻¹ ^ 4) * ‖F‖ ^ 2 +
                  max 1 (cball⁻¹ ^ 4) * (R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by ring
            linarith
          have h3 : 0 ≤ 3 * C1 := by linarith [hC10]
          calc 3 * C1 * (‖F‖ ^ 2 + R'⁻¹ ^ 4 * ‖v.fst‖ ^ 2)
              ≤ 3 * C1 * (max 1 (cball⁻¹ ^ 4) *
                  (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hinner h3
            _ = 3 * C1 * max 1 (cball⁻¹ ^ 4) *
                  (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by ring
  have hI2 : (∫ y in Metric.ball p (c * R), (R⁻¹) ^ 2 * S2 y) ≤
      max (2 * A ^ 2 / lam') (2 * (1 + 4 * Lam' * Γ ^ 2) / (lam' * A ^ 2)) *
        (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
    have h2c : (∫ y in Metric.ball p (c * R), (R⁻¹) ^ 2 * S2 y) =
        (R⁻¹) ^ 2 * ∫ y in Metric.ball p (c * R), S2 y := by
      rw [integral_const_mul]
    rw [h2c]
    have hstep : (R⁻¹) ^ 2 * (∫ y in Metric.ball p (c * R), S2 y) ≤
        (R⁻¹) ^ 2 * (2 * (β b).beta⁻¹ * ((ρ ^ 2 / lam') * ((β b).beta * ‖F‖ ^ 2) +
          ((1 + 4 * Lam' * Γ ^ 2) / (lam' * ρ ^ 2)) * ((β b).beta * ‖v.fst‖ ^ 2))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa [S2] using hGradLe_bound
    have hsimp : (R⁻¹) ^ 2 * (2 * (β b).beta⁻¹ *
        ((ρ ^ 2 / lam') * ((β b).beta * ‖F‖ ^ 2) +
          ((1 + 4 * Lam' * Γ ^ 2) / (lam' * ρ ^ 2)) * ((β b).beta * ‖v.fst‖ ^ 2))) =
        2 * A ^ 2 / lam' * ‖F‖ ^ 2 +
          2 * (1 + 4 * Lam' * Γ ^ 2) / (lam' * A ^ 2) * (R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
      rw [hρ_eq]
      have hβne : (β b).beta ≠ 0 := (β b).pos.ne'
      have hlamne : lam' ≠ 0 := hlam'pos.ne'
      have hAne : A ≠ 0 := hApos.ne'
      have hRne : R ≠ 0 := hR.ne'
      field_simp
    have hmax : 2 * A ^ 2 / lam' * ‖F‖ ^ 2 +
          2 * (1 + 4 * Lam' * Γ ^ 2) / (lam' * A ^ 2) * (R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) ≤
        max (2 * A ^ 2 / lam') (2 * (1 + 4 * Lam' * Γ ^ 2) / (lam' * A ^ 2)) *
          (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
      set M : ℝ := max (2 * A ^ 2 / lam')
        (2 * (1 + 4 * Lam' * Γ ^ 2) / (lam' * A ^ 2)) with hM
      have hYle : 2 * A ^ 2 / lam' ≤ M := le_max_left _ _
      have hZle : 2 * (1 + 4 * Lam' * Γ ^ 2) / (lam' * A ^ 2) ≤ M := le_max_right _ _
      have hF0 : 0 ≤ ‖F‖ ^ 2 := sq_nonneg _
      have hv0 : 0 ≤ R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 := by positivity
      have h1' := mul_le_mul_of_nonneg_right hYle hF0
      have h2' := mul_le_mul_of_nonneg_right hZle hv0
      calc 2 * A ^ 2 / lam' * ‖F‖ ^ 2 +
            2 * (1 + 4 * Lam' * Γ ^ 2) / (lam' * A ^ 2) * (R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)
          ≤ M * ‖F‖ ^ 2 + M * (R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by linarith
        _ = M * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by ring
    exact hstep.trans (by rw [hsimp]; exact hmax)
  have hG_le : (∫ y in Metric.ball p (c * R), (S1 y + (R⁻¹) ^ 2 * S2 y)) ≤
      Ccoef * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
    rw [integral_add hS1_int hS2c_int]
    have hCcoef_eq : Ccoef = 3 * C1 * max 1 (cball⁻¹ ^ 4) +
        max (2 * A ^ 2 / lam') (2 * (1 + 4 * Lam' * Γ ^ 2) / (lam' * A ^ 2)) := rfl
    rw [hCcoef_eq]
    calc (∫ y in Metric.ball p (c * R), S1 y) +
          (∫ y in Metric.ball p (c * R), (R⁻¹) ^ 2 * S2 y)
        ≤ 3 * C1 * max 1 (cball⁻¹ ^ 4) * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) +
          max (2 * A ^ 2 / lam') (2 * (1 + 4 * Lam' * Γ ^ 2) / (lam' * A ^ 2)) *
            (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := add_le_add hI1 hI2
      _ = (3 * C1 * max 1 (cball⁻¹ ^ 4) +
          max (2 * A ^ 2 / lam') (2 * (1 + 4 * Lam' * Γ ^ 2) / (lam' * A ^ 2))) *
            (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by ring
  -- measurability of D.eval U on the small ball
  have hD_aesm : AEStronglyMeasurable (fun y : RealConeModel κ ι => (D.eval U y) ^ 2)
      (volume.restrict (Metric.ball p (c * R))) := by
    let O : Set (RealConeModel κ ι) := (coordIso e) ⁻¹' Ω ∩ regularModel κ ι
    have hOopen : IsOpen O :=
      (hΩopen.preimage (coordIso e).continuous).inter isOpen_regularModel
    have hDcont : ContinuousOn (D.eval U) O := by
      have h := continuousOn_eval (β := β) D
        (O := (coordIso e) ⁻¹' Ω) (U := U) (hΩopen.preimage (coordIso e).continuous)
        hU.contDiffOn
      simpa [O] using h
    have hD_as_O : AEStronglyMeasurable (D.eval U) (volume.restrict O) :=
      hDcont.aestronglyMeasurable hOopen.measurableSet
    have hle : volume.restrict (Metric.ball p (c * R)) ≤ volume.restrict O := by
      refine Measure.restrict_mono_ae ?_
      filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hyreg hyball
      refine ⟨?_, hyreg⟩
      have hyballR : y ∈ Metric.ball p R := Metric.ball_subset_ball hcR_le_R hyball
      show coordIso e y ∈ Metric.ball (coordIso e p) R
      rw [← LinearIsometryEquiv.image_ball]
      exact ⟨y, hyballR, rfl⟩
    have hDreal : AEStronglyMeasurable (D.eval U)
        (volume.restrict (Metric.ball p (c * R))) :=
      hD_as_O.mono_measure hle
    refine (hDreal.mul hDreal).congr ?_
    filter_upwards with y
    show D.eval U y * D.eval U y = (D.eval U y) ^ 2
    rw [pow_two]
  have hDint : IntegrableOn (fun y : RealConeModel κ ι => (D.eval U y) ^ 2)
      (Metric.ball p (c * R)) := by
    refine Integrable.mono' (hGfun_int.const_mul Cpt) hD_aesm ?_
    filter_upwards [hpt] with y hy
    have hy' : (D.eval U y) ^ 2 ≤ Cpt * (S1 y + (R⁻¹) ^ 2 * S2 y) := by
      simpa [S1, S2] using hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (D.eval U y))]
    exact hy'
  refine ⟨hDint, ?_⟩
  calc ∫ y in Metric.ball p (c * R), (D.eval U y) ^ 2
      ≤ ∫ y in Metric.ball p (c * R), Cpt * (S1 y + (R⁻¹) ^ 2 * S2 y) := by
        refine integral_mono_ae hDint (hGfun_int.const_mul Cpt) ?_
        filter_upwards [hpt] with y hy
        simpa [S1, S2] using hy
    _ = Cpt * ∫ y in Metric.ball p (c * R), (S1 y + (R⁻¹) ^ 2 * S2 y) := by
        rw [integral_const_mul]
    _ ≤ Cpt * (Ccoef * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hG_le hCpt0
    _ = C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
        simp only [C]; ring


end M6

lemma m6_aligned_coneRot_neg_arg (b : κ) (p : RealConeModel κ ι) :
    (coneRot (ι := ι) b (-Complex.arg (p.cone b)) p).cone b = (‖p.cone b‖ : ℂ) := by
  rw [coneRot_apply, cone_coneRotₗ]
  simp only
  rw [swarm_exp_neg_arg_mul]
  simp

/-- The far-field Hessian bound for arbitrary points, obtained from the aligned version by
rotation. -/
theorem hessianBound_far_m2 [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) (b : κ)
    (IH : ∀ e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d, ∃ C c : ℝ, 0 < c ∧
      ∀ (p : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) (R : ℝ), 0 < R →
        HessianBoundAt (fun a : {a : κ // a ≠ b} => β a.1) e' C c p R) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HessianBoundAt β e C c p R := by
  classical
  obtain ⟨C, c, hcpos, hcle1, hC⟩ := M6.m6_hessianBound_far_aligned hd β hβ e b IH
  refine ⟨C, c, hcpos, fun p R hR hRb => ?_⟩
  have hnormpos : 0 < ‖p.cone b‖ := by nlinarith [hR, hRb]
  let p₀ : RealConeModel κ ι := coneRot (ι := ι) b (-Complex.arg (p.cone b)) p
  have hp₀_raw : p₀.cone b = (‖p.cone b‖ : ℂ) := m6_aligned_coneRot_neg_arg b p
  have hnorm₀ : ‖p₀.cone b‖ = ‖p.cone b‖ := by
    rw [hp₀_raw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnormpos]
  have hp₀ : p₀.cone b = (‖p₀.cone b‖ : ℂ) := by
    rw [hnorm₀]; exact hp₀_raw
  have h₀ : HessianBoundAt β e C c p₀ R :=
    hC p₀ R hR hp₀ (by rwa [hnorm₀])
  have hrot := M6.hessianBoundAt_of_coneRot (β := β) (e := e) b (Complex.arg (p.cone b)) p R
    hcpos.le hcle1 hR h₀
  simpa [p₀] using hrot


/-- Far from the singular set of the factor `b`: flatten as in `harmonicBound_far`. The
first-order terms of `eval_flatten` are bounded by `exists_caccioppoli_ball_scaled`. -/
theorem hessianBound_far [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) (b : κ)
    (IH : ∀ e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d, ∃ C c : ℝ, 0 < c ∧
      ∀ (p : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) (R : ℝ), 0 < R →
        HessianBoundAt (fun a : {a : κ // a ≠ b} => β a.1) e' C c p R) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HessianBoundAt β e C c p R := by
  exact hessianBound_far_m2 hd β hβ e b IH

set_option maxHeartbeats 200000

/-- The estimate passes to larger balls of comparable size. -/
theorem HessianBoundAt.of_subball {β : κ → ConeAngle} {e : RealConeIndex κ ι ≃ Fin d}
    {C C' c c' M : ℝ} {p q : RealConeModel κ ι} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hC : 0 ≤ C) (hM : 1 ≤ M) (hrR : R ≤ M * r) (hsub : ball q r ⊆ ball p R)
    (hsub' : ball p (c' * R) ⊆ ball q (c * r)) (hC' : C * M ^ 4 ≤ C')
    (h : HessianBoundAt β e C c q r) : HessianBoundAt β e C' c' p R := by
  intro F v U hv hU D
  have hsubE : ball (coordIso e q) r ⊆ ball (coordIso e p) R := by
    rw [← (coordIso e).image_ball, ← (coordIso e).image_ball]
    exact image_mono hsub
  obtain ⟨hi, hb⟩ := h _ _ U (hv.restrict hsubE) (swarm_IsRep_restrict hsubE hU) D
  refine ⟨hi.mono_set hsub', ?_⟩
  have h1 : ∫ y in ball p (c' * R), D.eval U y ^ 2 ≤ ∫ y in ball q (c * r), D.eval U y ^ 2 :=
    setIntegral_mono_set hi (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hsub')
  have hF : ‖restrictLp hsubE F‖ ^ 2 ≤ ‖F‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_restrictLp_le hsubE F) 2
  have hv' : ‖(L2Pair.restrict hsubE v).fst‖ ^ 2 ≤ ‖v.fst‖ ^ 2 := by
    rw [L2Pair.restrict_fst]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_restrictLp_le hsubE v.fst) 2
  have hrinv : r⁻¹ ^ 4 ≤ M ^ 4 * R⁻¹ ^ 4 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (inv_pos.mpr hr).le ?_ 4
    rw [← div_eq_mul_inv, le_div_iff₀ hR, inv_mul_le_iff₀ hr]
    linarith
  have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  have hFn : 0 ≤ ‖F‖ ^ 2 := sq_nonneg _
  have hvn : 0 ≤ ‖v.fst‖ ^ 2 := sq_nonneg _
  have hRn : 0 ≤ R⁻¹ ^ 4 := by positivity
  calc ∫ y in ball p (c' * R), D.eval U y ^ 2
      ≤ C * (‖restrictLp hsubE F‖ ^ 2 + r⁻¹ ^ 4 * ‖(L2Pair.restrict hsubE v).fst‖ ^ 2) :=
        h1.trans hb
    _ ≤ C * (‖F‖ ^ 2 + (M ^ 4 * R⁻¹ ^ 4) * ‖v.fst‖ ^ 2) := by gcongr
    _ ≤ C * (M ^ 4 * ‖F‖ ^ 2 + (M ^ 4 * R⁻¹ ^ 4) * ‖v.fst‖ ^ 2) := by
        gcongr
        nlinarith
    _ = C * M ^ 4 * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by ring
    _ ≤ C' * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by gcongr

/-- Near the singular set: use the vertex point `p₀`. -/
theorem hessianBound_near [NeZero d] (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {Cv C₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hv : ∀ (p : RealConeModel κ ι) (R : ℝ), (∀ a, p.cone a = 0) → 0 < R →
      HessianBoundAt β e Cv (1 / 4) p R)
    (hfar : ∀ (b : κ) (p : RealConeModel κ ι) (R : ℝ), 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HessianBoundAt β e C₀ c₀ p R) [Nonempty κ] :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R →
      HessianBoundAt β e C c p R := by
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hmono : ∀ {C C' c c' : ℝ} {p : RealConeModel κ ι} {R : ℝ}, 0 < R → C ≤ C' → c' ≤ c →
      HessianBoundAt β e C c p R → HessianBoundAt β e C' c' p R := by
    intro C C' c c' p R hR hC hc h F v U hv hU D
    obtain ⟨hi, hb⟩ := h F v U hv hU D
    have hs : ball p (c' * R) ⊆ ball p (c * R) := ball_subset_ball (by gcongr)
    refine ⟨hi.mono_set hs, (setIntegral_mono_set hi (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hs)).trans (hb.trans ?_)⟩
    have : 0 ≤ ‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 := by positivity
    gcongr
  -- constants
  set A : ℝ := |Cv| + |C₀| with hA
  have hA0 : 0 ≤ A := by positivity
  set M : ℝ := 32 * n with hM
  have hM1 : 1 ≤ M := by linarith
  refine ⟨A * M ^ 4, min (1 / 32) (c₀ / M), by positivity, fun p R hR => ?_⟩
  set c : ℝ := min (1 / 32) (c₀ / M) with hc
  have hc1 : c ≤ 1 / 32 := min_le_left _ _
  have hc2 : c * M ≤ c₀ := by
    have := min_le_right (1 / 32) (c₀ / M)
    rwa [← hc, le_div_iff₀ (by linarith)] at this
  have hcpos : 0 < c := by positivity
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun a => ‖p.cone a‖)
    Finset.univ_nonempty
  have hb' : ∀ a, ‖p.cone a‖ ≤ ‖p.cone b‖ := fun a => hb a (Finset.mem_univ a)
  set ϱ : ℝ := ‖p.cone b‖ with hϱ
  have hϱ0 : 0 ≤ ϱ := norm_nonneg _
  by_cases h1 : R ≤ ϱ / 2
  · -- far
    refine HessianBoundAt.of_subball (q := p) (r := R) hR hR (by positivity : 0 ≤ |C₀|) hM1
      (by nlinarith) Subset.rfl (ball_subset_ball ?_ : ball p (c * R) ⊆ ball p (c₀ * R)) ?_
      (hmono hR (le_abs_self _) le_rfl (hfar b p R hR h1))
    · have : c ≤ c₀ := by nlinarith
      gcongr
    · gcongr
      rw [hA]
      linarith [abs_nonneg Cv]
  · rw [not_le] at h1
    by_cases h2 : R ≤ 16 * n * ϱ
    · -- intermediate
      have hϱpos : 0 < ϱ := by
        rcases hϱ0.eq_or_lt with h | h
        · rw [← h] at h2
          linarith
        · exact h
      refine HessianBoundAt.of_subball (q := p) (r := ϱ / 2) (by linarith) hR
        (by positivity : 0 ≤ |C₀|) hM1 (by rw [hM]; linarith) (ball_subset_ball h1.le)
        (ball_subset_ball ?_ : ball p (c * R) ⊆ ball p (c₀ * (ϱ / 2))) ?_
        (hmono (by linarith) (le_abs_self _) le_rfl (hfar b p (ϱ / 2) (by linarith) le_rfl))
      · calc c * R ≤ c * (16 * n * ϱ) := by gcongr
          _ = c * M * (ϱ / 2) := by rw [hM]; ring
          _ ≤ c₀ * (ϱ / 2) := by gcongr
      · gcongr
        rw [hA]
        linarith [abs_nonneg Cv]
    · -- near
      rw [not_le] at h2
      have hd0 : ‖p - vertexOf p‖ ≤ R / 16 := by
        have := norm_sub_vertexOf_le hϱ0 hb'
        rw [← hn] at this
        linarith
      refine HessianBoundAt.of_subball (q := vertexOf p) (r := R / 2) (by linarith) hR
        (by positivity : 0 ≤ |Cv|) hM1 (by nlinarith) ?_ ?_ ?_
        (hmono (by linarith) (le_abs_self _) le_rfl
          (hv (vertexOf p) (R / 2) (fun a => by simp [vertexOf]) (by linarith)))
      · refine ball_subset_ball' ?_
        rw [dist_comm, dist_eq_norm]
        linarith
      · refine ball_subset_ball' ?_
        rw [dist_eq_norm]
        nlinarith
      · gcongr
        rw [hA]
        linarith [abs_nonneg C₀]

theorem hessianBound_all [NeZero d] (hd : 2 ≤ d) (n : ℕ) :
    ∀ {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι],
      Fintype.card κ = n → ∀ (β : κ → ConeAngle), (∀ a, (β a).beta < 1) →
      ∀ (e : RealConeIndex κ ι ≃ Fin d), ∃ C c : ℝ, 0 < c ∧
        ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R → HessianBoundAt β e C c p R := by
  induction n with
  | zero =>
    intro κ ι _ _ _ _ hn β hβ e
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hn
    obtain ⟨C, hC⟩ := hessianBound_vertex hd β hβ e
    exact ⟨C, 1 / 4, by norm_num, fun p R hR => hC p R (fun a => isEmptyElim a) hR⟩
  | succ n ih =>
    intro κ ι _ _ _ _ hn β hβ e
    have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    have hfar : ∀ b : κ, ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R →
        R ≤ ‖p.cone b‖ / 2 → HessianBoundAt β e C c p R := by
      intro b
      have hc : Fintype.card {a : κ // a ≠ b} = n := by
        rw [swarm_card_cone_ne, hn, Nat.add_sub_cancel]
      exact hessianBound_far hd β hβ e b fun e' =>
        ih (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2) hc (fun a => β a.1) (fun a => hβ a.1) e'
    choose C c hc hC using hfar
    obtain ⟨b₀, -, hb₀⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
    obtain ⟨Cv, hCv⟩ := hessianBound_vertex hd β hβ e
    refine hessianBound_near β e (C₀ := ∑ b, |C b|) (hc b₀) hCv fun b p R hR hRb => ?_
    intro F v U hv hU D
    obtain ⟨hi, hbd⟩ := hC b p R hR hRb F v U hv hU D
    have hs : ball p (c b₀ * R) ⊆ ball p (c b * R) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right (hb₀ b (Finset.mem_univ b)) hR.le)
    refine ⟨hi.mono_set hs, (setIntegral_mono_set hi (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hs)).trans (hbd.trans ?_)⟩
    have h0 : 0 ≤ ‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun b => |C b|) (fun b _ => abs_nonneg _) (Finset.mem_univ b))) h0

theorem hessian_bound [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ)
      (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
      (v : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ), 0 < R →
      (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) (ball p (c * R)) ∧
      ∫ y in ball p (c * R), D.eval U y ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
  obtain ⟨C, c, hc, hC⟩ := hessianBound_all hd _ rfl β hβ e
  exact ⟨C, c, hc, fun p R F v U hR hv hU => hC p R hR F v U hv hU⟩

end ConicalKahler.Sobolev
