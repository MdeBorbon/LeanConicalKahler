module

public import ConicalKahler.Schauder.HessianVertexBase


@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M7VertexBochner

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- A function vanishes on a neighbourhood of every point outside its topological support. -/
lemma eventuallyEq_zero_of_notMem_tsupport {f : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∉ tsupport f) : f =ᶠ[𝓝 y] 0 := by
  have hopen : IsOpen ((tsupport f)ᶜ) := (isClosed_tsupport f).isOpen_compl
  have hmem : y ∈ (tsupport f)ᶜ := hy
  change ∀ᶠ z in 𝓝 y, f z = 0
  filter_upwards [hopen.mem_nhds hmem] with z hz
  have hz' : z ∉ Function.support f := fun hzs => hz (subset_tsupport f hzs)
  simpa only [Function.mem_support, not_not] using hz'

/-- A second operator vanishes outside the topological support of its input. -/
lemma d2Op_eval_eq_zero_of_notMem_tsupport {β : κ → ConeAngle} (D : D2Op β ι)
    {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∉ tsupport U) :
    D.eval U y = 0 := by
  have hU : U =ᶠ[𝓝 y] 0 := eventuallyEq_zero_of_notMem_tsupport hy
  unfold D2Op.eval
  have hcont : ContinuousAt (fun c : PolarPoint κ ι => c.toModel) (polarOf y) :=
    (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 0)).continuous.continuousAt
  have h' : (fun c : PolarPoint κ ι => U c.toModel) =ᶠ[𝓝 (polarOf y)]
      (fun _ => 0) := by
    have h2 : U =ᶠ[𝓝 ((fun c : PolarPoint κ ι => c.toModel) (polarOf y))] 0 := by
      have hcent : ((fun c : PolarPoint κ ι => c.toModel) (polarOf y)) = y :=
        polarOf_toModel y
      rw [hcent]
      exact hU
    exact h2.comp_tendsto hcont.tendsto
  rw [D2Op.apply_congr h' D]
  have hzero : (fun _ : PolarPoint κ ι => (0 : ℝ)) = (0 : PolarPoint κ ι → ℝ) := by
    funext c
    rfl
  rw [hzero]
  exact D2Op.apply_zero D (polarOf y)

/-- A function that is almost everywhere bounded and almost everywhere zero outside a ball
is integrable. -/
lemma integrable_of_ae_bound_of_ae_zero_outside
    {f : RealConeModel κ ι → ℝ} {M R : ℝ}
    (hmeas : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ y : RealConeModel κ ι, |f y| ≤ M)
    (hz : ∀ᵐ y : RealConeModel κ ι, R < ‖y‖ → f y = 0) :
    Integrable f volume := by
  have hsfin : volume (Metric.closedBall (0 : RealConeModel κ ι) R) < (⊤ : ℝ≥0∞) :=
    (isCompact_closedBall (0 : RealConeModel κ ι) R).measure_lt_top
  have hOn : IntegrableOn f (Metric.closedBall (0 : RealConeModel κ ι) R) volume := by
    refine Measure.integrableOn_of_bounded (M := max M 0) hsfin.ne hmeas ?_
    filter_upwards [ae_restrict_of_ae hb] with y hy
    rw [Real.norm_eq_abs]
    exact le_max_of_le_left hy
  refine hOn.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [hz] with y hy hynot
  apply hy
  have hle : ¬ ‖y‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hynot
  linarith

/-- Square integrability from an a.e. bound and vanishing outside a ball. -/
lemma integrable_sq_of_ae_bound_of_ae_zero_outside
    {f : RealConeModel κ ι → ℝ} {M R : ℝ}
    (hmeas : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ y : RealConeModel κ ι, |f y| ≤ M)
    (hz : ∀ᵐ y : RealConeModel κ ι, R < ‖y‖ → f y = 0) :
    Integrable (fun y => f y ^ 2) volume := by
  refine integrable_of_ae_bound_of_ae_zero_outside (M := M ^ 2) (R := R)
    (hmeas.pow 2) ?_ ?_
  · filter_upwards [hb] with y hy
    rw [abs_of_nonneg (sq_nonneg _)]
    have h2 := pow_le_pow_left₀ (abs_nonneg (f y)) hy 2
    rwa [sq_abs] at h2
  · filter_upwards [hz] with y hy hR
    rw [hy hR]
    simp

/-- The second operators vanish outside a sufficiently large ball when `U` has compact support. -/
lemma exists_ball_d2Op_eval_eq_zero {β : κ → ConeAngle} (D : D2Op β ι)
    {U : RealConeModel κ ι → ℝ} (hU : HasCompactSupport U) :
    ∃ R : ℝ, ∀ y, R < ‖y‖ → D.eval U y = 0 := by
  obtain ⟨R, hR⟩ := hU.isCompact.isBounded.subset_closedBall (0 : RealConeModel κ ι)
  refine ⟨R, fun y hy => d2Op_eval_eq_zero_of_notMem_tsupport D ?_⟩
  intro hmem
  have hyR : y ∈ Metric.closedBall (0 : RealConeModel κ ι) R := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hyR
  linarith

/-- Measurability from continuity on a full-measure set. -/
lemma aestronglyMeasurable_of_continuousOn_of_ae
    {X E : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [SecondCountableTopologyEither X E]
    [TopologicalSpace.PseudoMetrizableSpace E]
    {μ : Measure X} {S : Set X} (hS : MeasurableSet S)
    (hae : ∀ᵐ x ∂μ, x ∈ S) {f : X → E} (hf : ContinuousOn f S) :
    AEStronglyMeasurable f μ := by
  classical
  have hpiece : AEStronglyMeasurable (S.piecewise f (fun _ => 0)) μ :=
    AEStronglyMeasurable.piecewise hS (hf.aestronglyMeasurable hS)
      aestronglyMeasurable_const
  refine hpiece.congr ?_
  filter_upwards [hae] with x hx
  exact Set.piecewise_eq_of_mem _ _ _ hx

/-- Package a compactly supported regular `C²` function as a global `IsRep`. -/
lemma exists_isRep_classicalPair_of_compact [NeZero d]
    (e : RealConeIndex κ ι ≃ Fin d) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) (hUs : HasCompactSupport U)
    {M : ℝ} (hM : ∀ y ∈ regularModel κ ι, |U y| ≤ M ∧ ‖fderiv ℝ U y‖ ≤ M) :
    ∃ v : L2Pair volume (univ : Set 𝔼), IsRep e v U := by
  let L := coordIso e
  let u : 𝔼 → ℝ := fun x => U (L.symm x)
  let S : Set 𝔼 := univ \ coneSingular e
  have hSopen : IsOpen S := isOpen_regularPart e isOpen_univ
  have hSaes : ∀ᵐ x ∂volume, x ∈ S := by
    filter_upwards [ae_notMem_coneSingular e] with x hx
    exact ⟨mem_univ _, hx⟩
  have hu : ContDiffOn ℝ 2 u S := by
    refine hU.comp L.symm.contDiff.contDiffOn ?_
    intro x hx
    have hx' : x ∈ univ \ coneSingular e := by simpa [S] using hx
    intro a
    exact regular_of_mem_regularPart e hx' a
  have hus : HasCompactSupport u := by
    simpa [u, Function.comp_def] using hUs.comp_homeomorph L.symm.toHomeomorph
  have hgs : HasCompactSupport (gradient u) := by
    refine hus.mono' ?_
    intro x hx
    by_contra hxt
    exact hx (gradient_eq_zero_of_notMem_tsupport hxt)
  have huAesm : AEStronglyMeasurable u volume :=
    aestronglyMeasurable_of_continuousOn_of_ae hSopen.measurableSet hSaes hu.continuousOn
  have hfdCont : ContinuousOn (fderiv ℝ u) S :=
    hu.continuousOn_fderiv_of_isOpen hSopen (by norm_num)
  have hgradCont : ContinuousOn (gradient u) S := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ 𝔼).symm.continuous.comp_continuousOn hfdCont
  have hgradAesm : AEStronglyMeasurable (gradient u) volume :=
    aestronglyMeasurable_of_continuousOn_of_ae hSopen.measurableSet hSaes hgradCont
  have hub : ∀ᵐ x ∂volume, ‖u x‖ ≤ M := by
    filter_upwards [hSaes] with x hx
    have hx' : x ∈ univ \ coneSingular e := by simpa [S] using hx
    have hyreg : L.symm x ∈ regularModel κ ι :=
      fun a => regular_of_mem_regularPart e hx' a
    have h := (hM (L.symm x) hyreg).1
    simpa [u, Real.norm_eq_abs] using h
  have hgb : ∀ᵐ x ∂volume, ‖gradient u x‖ ≤ M := by
    filter_upwards [hSaes] with x hx
    have hx' : x ∈ univ \ coneSingular e := by simpa [S] using hx
    have hyreg : L.symm x ∈ regularModel κ ι :=
      fun a => regular_of_mem_regularPart e hx' a
    have h := (hM (L.symm x) hyreg).2
    rw [show ‖gradient u x‖ = ‖fderiv ℝ U (L.symm x)‖ by
      simpa [u, L] using m9_gradient_comp_coordIso_norm e U x]
    exact h
  have huMem : MemLp u 2 volume := hus.memLp_of_bound huAesm M hub
  have hgMem : MemLp (gradient u) 2 volume := hgs.memLp_of_bound hgradAesm M hgb
  have huMem' : MemLp u 2 (volume.restrict (univ : Set 𝔼)) := by
    simpa only [Measure.restrict_univ] using huMem
  have hgMem' : MemLp (gradient u) 2 (volume.restrict (univ : Set 𝔼)) := by
    simpa only [Measure.restrict_univ] using hgMem
  refine ⟨classicalPair huMem' hgMem', ?_⟩
  constructor
  · rw [classicalPair_fst]
    simpa [u, L] using huMem'.coeFn_toLp
  · simpa using hU

/-- Global strong measurability of a second operator on a compactly supported representative. -/
lemma aestronglyMeasurable_d2Op_eval_of_compact [NeZero d]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hUs : HasCompactSupport U) {M : ℝ}
    (hM : ∀ y ∈ regularModel κ ι, |U y| ≤ M ∧ ‖fderiv ℝ U y‖ ≤ M)
    (D : D2Op β ι) : AEStronglyMeasurable (fun y => D.eval U y) volume := by
  obtain ⟨v, hv⟩ := exists_isRep_classicalPair_of_compact e hU hUs hM
  have h := HessPartial.aestronglyMeasurable_d2Op_eval β e (Ω := univ) isOpen_univ hv D
  simpa using h

/-- Square integrability of a second operator under the `product_bochner` bounds. -/
lemma integrable_d2Op_eval_sq_of_compact [NeZero d]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hUs : HasCompactSupport U) {M : ℝ}
    (hM : ∀ y ∈ regularModel κ ι, |U y| ≤ M ∧ ‖fderiv ℝ U y‖ ≤ M)
    (D : D2Op β ι) (hD : ∀ y ∈ regularModel κ ι, |D.eval U y| ≤ M) :
    Integrable (fun y => D.eval U y ^ 2) volume := by
  obtain ⟨R, hR⟩ := exists_ball_d2Op_eval_eq_zero D hUs
  refine integrable_sq_of_ae_bound_of_ae_zero_outside (M := M) (R := R)
    (aestronglyMeasurable_d2Op_eval_of_compact β e hU hUs hM D) ?_
    (Filter.Eventually.of_forall hR)
  filter_upwards [ae_regular_model e] with y hy
  exact hD y hy

/-- The factor Laplacians, written as members of `𝒟₂`. -/
noncomputable def m7_factorLapVal (β : κ → ConeAngle) (f : κ ⊕ ι)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  match f with
  | .inl a => (D2Op.lap (β := β) (ι := ι) a).eval v y
  | .inr i => (D2Op.ss (β := β) (ι := ι) i i).eval v y

lemma m7_paperLaplacian_eq_sum_factorLap (β : κ → ConeAngle)
    (v : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    paperLaplacian β (fun c => v c.toModel) (polarOf y) =
      ∑ f : κ ⊕ ι, m7_factorLapVal β f v y := by
  unfold paperLaplacian
  rw [Fintype.sum_sum_type]
  rfl

lemma abs_m7_factorLapVal_le (β : κ → ConeAngle) (f : κ ⊕ ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) {M : ℝ} (hD : ∀ D : D2Op β ι, |D.eval v y| ≤ M) :
    |m7_factorLapVal β f v y| ≤ M := by
  cases f with
  | inl a => simpa [m7_factorLapVal] using hD (D2Op.lap (β := β) (ι := ι) a)
  | inr i => simpa [m7_factorLapVal] using hD (D2Op.ss (β := β) (ι := ι) i i)

lemma m7_factorLapVal_eq_zero_of_notMem_tsupport (β : κ → ConeAngle) (f : κ ⊕ ι)
    {v : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hy : y ∉ tsupport v) :
    m7_factorLapVal β f v y = 0 := by
  cases f with
  | inl a => exact d2Op_eval_eq_zero_of_notMem_tsupport (D2Op.lap (β := β) (ι := ι) a) hy
  | inr i => exact d2Op_eval_eq_zero_of_notMem_tsupport (D2Op.ss (β := β) (ι := ι) i i) hy

/-- Square integrability of the paper Laplacian under the `product_bochner` bounds. -/
lemma integrable_paperLaplacian_sq_of_compact [NeZero d]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hUs : HasCompactSupport U) {M : ℝ}
    (hM : ∀ y ∈ regularModel κ ι,
      |U y| ≤ M ∧ ‖fderiv ℝ U y‖ ≤ M ∧ ∀ D : D2Op β ι, |D.eval U y| ≤ M) :
    Integrable (fun y => paperLaplacian β (fun c => U c.toModel) (polarOf y) ^ 2) volume := by
  let hM0 : ∀ y ∈ regularModel κ ι, |U y| ≤ M ∧ ‖fderiv ℝ U y‖ ≤ M :=
    fun y hy => ⟨(hM y hy).1, (hM y hy).2.1⟩
  have hmeasFactor (f : κ ⊕ ι) :
      AEStronglyMeasurable (fun y => m7_factorLapVal β f U y) volume := by
    cases f with
    | inl a =>
        simpa [m7_factorLapVal] using
          (aestronglyMeasurable_d2Op_eval_of_compact β e hU hUs hM0
            (D2Op.lap (β := β) (ι := ι) a))
    | inr i =>
        simpa [m7_factorLapVal] using
          (aestronglyMeasurable_d2Op_eval_of_compact β e hU hUs hM0
            (D2Op.ss (β := β) (ι := ι) i i))
  have hmeasSum : AEStronglyMeasurable
      (fun y => ∑ f : κ ⊕ ι, m7_factorLapVal β f U y) volume :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ (fun f _ => hmeasFactor f)
  have hmeas : AEStronglyMeasurable
      (fun y => paperLaplacian β (fun c => U c.toModel) (polarOf y)) volume := by
    refine hmeasSum.congr ?_
    filter_upwards with y
    exact (m7_paperLaplacian_eq_sum_factorLap β U y).symm
  have hb : ∀ᵐ y : RealConeModel κ ι,
      |paperLaplacian β (fun c => U c.toModel) (polarOf y)| ≤
        (Fintype.card (κ ⊕ ι) : ℝ) * |M| := by
    filter_upwards [ae_regular_model e] with y hy
    rw [m7_paperLaplacian_eq_sum_factorLap]
    calc
      |∑ f : κ ⊕ ι, m7_factorLapVal β f U y| ≤
          ∑ f : κ ⊕ ι, |m7_factorLapVal β f U y| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _f : κ ⊕ ι, |M| := by
        refine Finset.sum_le_sum fun f _ => ?_
        exact (abs_m7_factorLapVal_le β f hy (fun D => (hM y hy).2.2 D)).trans
          (le_abs_self M)
      _ = (Fintype.card (κ ⊕ ι) : ℝ) * |M| := by simp
  obtain ⟨R, hR⟩ := hUs.isCompact.isBounded.subset_closedBall (0 : RealConeModel κ ι)
  have hz : ∀ᵐ y : RealConeModel κ ι, R < ‖y‖ →
      paperLaplacian β (fun c => U c.toModel) (polarOf y) = 0 := by
    filter_upwards with y
    intro hy
    have hyt : y ∉ tsupport U := by
      intro hmem
      have hyR : y ∈ Metric.closedBall (0 : RealConeModel κ ι) R := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hyR
      linarith
    rw [m7_paperLaplacian_eq_sum_factorLap]
    exact Finset.sum_eq_zero fun f _ => m7_factorLapVal_eq_zero_of_notMem_tsupport β f hyt
  exact integrable_sq_of_ae_bound_of_ae_zero_outside
    (M := (Fintype.card (κ ⊕ ι) : ℝ) * |M|) (R := R) hmeas hb hz

/-- The Bochner integral estimate with its non-vacuity hypotheses discharged. -/
lemma bochner_integrals_of_compact [NeZero d]
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 3 U (regularModel κ ι)) (hUs : HasCompactSupport U)
    {M : ℝ} (hM : ∀ y ∈ regularModel κ ι,
      |U y| ≤ M ∧ ‖fderiv ℝ U y‖ ≤ M ∧ ∀ D : D2Op β ι, |D.eval U y| ≤ M) :
    ∃ C : ℝ, ∀ D : D2Op β ι,
      Integrable (fun y => D.eval U y ^ 2) volume ∧
      Integrable (fun y => paperLaplacian β (fun c => U c.toModel) (polarOf y) ^ 2) volume ∧
      ∫ y, D.eval U y ^ 2 ≤
        C * ∫ y, paperLaplacian β (fun c => U c.toModel) (polarOf y) ^ 2 := by
  obtain ⟨C, hC⟩ := product_bochner (κ := κ) (ι := ι) β hβ
  have hU2 : ContDiffOn ℝ 2 U (regularModel κ ι) := hU.of_le (by norm_num)
  let hM0 : ∀ y ∈ regularModel κ ι, |U y| ≤ M ∧ ‖fderiv ℝ U y‖ ≤ M :=
    fun y hy => ⟨(hM y hy).1, (hM y hy).2.1⟩
  refine ⟨C, fun D => ⟨?_, integrable_paperLaplacian_sq_of_compact β e hU2 hUs hM, ?_⟩⟩
  · exact integrable_d2Op_eval_sq_of_compact β e hU2 hUs hM0 D
      (fun y hy => (hM y hy).2.2 D)
  · exact hC U hU hUs ⟨M, hM⟩ D

/-- Second operators depend only on the germ of their input. -/
lemma d2Op_eval_congr_nhds {β : κ → ConeAngle} (D : D2Op β ι)
    {U V : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (h : U =ᶠ[𝓝 y] V) : D.eval U y = D.eval V y := by
  unfold D2Op.eval
  refine D2Op.apply_congr ?_ D
  have hcont : ContinuousAt (fun c : PolarPoint κ ι => c.toModel) (polarOf y) :=
    (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 0)).continuous.continuousAt
  have h' : (fun c : PolarPoint κ ι => U c.toModel) =ᶠ[𝓝 (polarOf y)]
      (fun c => V c.toModel) := by
    have h2 : U =ᶠ[𝓝 ((fun c : PolarPoint κ ι => c.toModel) (polarOf y))] V := by
      have hcent : ((fun c : PolarPoint κ ι => c.toModel) (polarOf y)) = y :=
        polarOf_toModel y
      rw [hcent]
      exact h
    exact h2.comp_tendsto hcont.tendsto
  exact h'

/-- Restrict the non-vacuous Bochner estimate to a set on whose points two functions
have the same germ. -/
lemma bochner_setIntegral_of_compact [NeZero d]
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {U V : RealConeModel κ ι → ℝ}
    {S : Set (RealConeModel κ ι)} (hS : MeasurableSet S)
    (hV : ContDiffOn ℝ 3 V (regularModel κ ι)) (hVs : HasCompactSupport V)
    {M : ℝ} (hM : ∀ y ∈ regularModel κ ι,
      |V y| ≤ M ∧ ‖fderiv ℝ V y‖ ≤ M ∧ ∀ D : D2Op β ι, |D.eval V y| ≤ M)
    (hUV : ∀ y ∈ S, U =ᶠ[𝓝 y] V) :
    ∃ C : ℝ, ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) S ∧
      ∫ y in S, D.eval U y ^ 2 ≤
        C * ∫ y, paperLaplacian β (fun c => V c.toModel) (polarOf y) ^ 2 := by
  obtain ⟨C, hC⟩ := bochner_integrals_of_compact β hβ e hV hVs hM
  refine ⟨C, fun D => ?_⟩
  obtain ⟨hIntV, hIntLap, hIneq⟩ := hC D
  have hEq : Set.EqOn (fun y => D.eval U y ^ 2) (fun y => D.eval V y ^ 2) S := by
    intro y hy
    change D.eval U y ^ 2 = D.eval V y ^ 2
    rw [d2Op_eval_congr_nhds D (hUV y hy)]
  have hIntU : IntegrableOn (fun y => D.eval U y ^ 2) S :=
    hIntV.integrableOn.congr_fun (fun y hy => (hEq hy).symm) hS
  refine ⟨hIntU, ?_⟩
  calc
    ∫ y in S, D.eval U y ^ 2 = ∫ y in S, D.eval V y ^ 2 :=
      setIntegral_congr_fun hS hEq
    _ ≤ ∫ y, D.eval V y ^ 2 :=
      integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun y => sq_nonneg (D.eval V y)) hIntV
    _ ≤ C * ∫ y, paperLaplacian β (fun c => V c.toModel) (polarOf y) ^ 2 := hIneq

/-- The gradient and Fréchet derivative have the same norm on the real model. -/
lemma norm_gradient_model (U : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    ‖gradient U y‖ = ‖fderiv ℝ U y‖ := by
  rw [gradient]
  exact (InnerProductSpace.toDual ℝ (RealConeModel κ ι)).symm.norm_map _

/-- The inverse cone metric has uniformly bounded operator norm almost everywhere. -/
lemma ae_norm_coneInvOp_le [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∀ᵐ y : RealConeModel κ ι, ∀ v, ‖coneInvOp β y v‖ ≤ coneΛ β * ‖v‖ := by
  have h := (coordIso e).measurePreserving.quasiMeasurePreserving.ae
    (coneCoeff β e).ae_norm_apply_le
  filter_upwards [h] with y hy
  intro v
  have hv := hy (coordIso e v)
  change ‖coneCoeffA β e (coordIso e y) (coordIso e v)‖ ≤
    coneΛ β * ‖coordIso e v‖ at hv
  have heq : coneCoeffA β e (coordIso e y) (coordIso e v) =
      coordIso e (coneInvOp β y v) := by
    simp [coneCoeffA]
  rw [heq, (coordIso e).norm_map, (coordIso e).norm_map] at hv
  exact hv

/-- The paper Laplacian is continuous on the regular set for a `C²` function. -/
lemma continuousOn_paperLaplacian {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) (β : κ → ConeAngle) :
    ContinuousOn (fun y => paperLaplacian β (fun c => U c.toModel) (polarOf y))
      (regularModel κ ι) := by
  let V : RealConeModel κ ι → RealConeModel κ ι :=
    fun y => coneInvOp β y (gradient U y)
  have hV : ∀ k, ContDiffOn ℝ 1 (fun y => V y k) (regularModel κ ι) := by
    intro k
    exact contDiffOn_coneInvOp_gradient_apply β isOpen_regularModel
      (fun y hy => hy) hU k
  have hdiv : ContinuousOn (divergence V) (regularModel κ ι) := by
    unfold divergence
    apply continuousOn_finsetSum
    intro k _
    exact ((hV k).continuousOn_fderiv_of_isOpen isOpen_regularModel le_rfl).clm_apply
      continuousOn_const
  refine hdiv.congr ?_
  intro y hy
  have hy' : (polarOf y).toModel ∈ regularModel κ ι := by rwa [polarOf_toModel]
  have h := (divergence_coneInvOp_gradient β (polarOf_r_pos hy)
    (hU.contDiffAt (isOpen_regularModel.mem_nhds hy'))).symm
  rw [polarOf_toModel y] at h
  simpa [V] using h

/-- The paper Laplacian of a `C²` function is globally strongly measurable. -/
lemma aestronglyMeasurable_paperLaplacian [NeZero d]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) :
    AEStronglyMeasurable (fun y => paperLaplacian β (fun c => U c.toModel) (polarOf y))
      volume := by
  apply aestronglyMeasurable_of_continuousOn_of_ae isOpen_regularModel.measurableSet
    (ae_regular_model e) (continuousOn_paperLaplacian hU β)

/-- Pointwise product-rule estimate for the paper Laplacian. -/
lemma abs_paperLaplacian_mul_le [NeZero d] (β : κ → ConeAngle)
    {U η f : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (hU : ContDiffAt ℝ 2 U y) (hη : ContDiffAt ℝ 2 η y)
    (hΔU : paperLaplacian β (fun c => U c.toModel) (polarOf y) = -f y)
    {R K₁ K₂ : ℝ} (hR : 0 < R) (hK₁ : 0 ≤ K₁)
    (hη0 : 0 ≤ η y) (hη1 : η y ≤ 1)
    (hηgrad : ‖fderiv ℝ η y‖ ≤ K₁ * R⁻¹)
    (hηlap : |paperLaplacian β (fun c => η c.toModel) (polarOf y)| ≤ K₂ * R⁻¹ ^ 2)
    (hInv : ‖coneInvOp β y (gradient U y)‖ ≤ coneΛ β * ‖gradient U y‖) :
    |paperLaplacian β (fun c => (η * U) c.toModel) (polarOf y)| ≤
      |f y| + 2 * (coneΛ β * ‖fderiv ℝ U y‖) * (K₁ * R⁻¹) +
        |U y| * (K₂ * R⁻¹ ^ 2) := by
  have hUc : ContDiffAt ℝ 2 U (polarOf y).toModel := by rwa [polarOf_toModel]
  have hηc : ContDiffAt ℝ 2 η (polarOf y).toModel := by rwa [polarOf_toModel]
  rw [paperLaplacian_mul (d := d) (β := β) (u := U) (η := η)
    (polarOf_r_pos hy) hUc hηc, hΔU]
  simp only [polarOf_toModel]
  have hηabs : |η y| ≤ 1 := by rwa [abs_of_nonneg hη0]
  have hfirst : |η y * -f y| ≤ |f y| := by
    calc
      |η y * -f y| = |η y| * |f y| := by rw [abs_mul, abs_neg]
      _ ≤ 1 * |f y| := mul_le_mul_of_nonneg_right hηabs (abs_nonneg _)
      _ = |f y| := one_mul _
  have hinner : |⟪coneInvOp β y (gradient U y), gradient η y⟫_ℝ| ≤
      (coneΛ β * ‖fderiv ℝ U y‖) * (K₁ * R⁻¹) := by
    calc
      |⟪coneInvOp β y (gradient U y), gradient η y⟫_ℝ| ≤
          ‖coneInvOp β y (gradient U y)‖ * ‖gradient η y‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (coneΛ β * ‖gradient U y‖) * ‖gradient η y‖ :=
        mul_le_mul_of_nonneg_right hInv (norm_nonneg _)
      _ ≤ (coneΛ β * ‖fderiv ℝ U y‖) * (K₁ * R⁻¹) := by
        simp only [norm_gradient_model]
        exact mul_le_mul le_rfl hηgrad (norm_nonneg _)
          (mul_nonneg (zero_le_one.trans (one_le_coneΛ β)) (norm_nonneg _))
  have hsecond : |2 * ⟪coneInvOp β y (gradient U y), gradient η y⟫_ℝ| ≤
      2 * ((coneΛ β * ‖fderiv ℝ U y‖) * (K₁ * R⁻¹)) := by
    calc
      |2 * ⟪coneInvOp β y (gradient U y), gradient η y⟫_ℝ| =
          2 * |⟪coneInvOp β y (gradient U y), gradient η y⟫_ℝ| := by
        rw [abs_mul]
        norm_num
      _ ≤ 2 * ((coneΛ β * ‖fderiv ℝ U y‖) * (K₁ * R⁻¹)) :=
        mul_le_mul_of_nonneg_left hinner (by norm_num)
  have hthird : |U y * paperLaplacian β (fun c => η c.toModel) (polarOf y)| ≤
      |U y| * (K₂ * R⁻¹ ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hηlap (abs_nonneg _)
  calc
    |η y * -f y + 2 * ⟪coneInvOp β y (gradient U y), gradient η y⟫_ℝ +
        U y * paperLaplacian β (fun c => η c.toModel) (polarOf y)| ≤
      |η y * -f y| + |2 * ⟪coneInvOp β y (gradient U y), gradient η y⟫_ℝ| +
        |U y * paperLaplacian β (fun c => η c.toModel) (polarOf y)| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ |f y| + 2 * ((coneΛ β * ‖fderiv ℝ U y‖) * (K₁ * R⁻¹)) +
        |U y| * (K₂ * R⁻¹ ^ 2) := add_le_add (add_le_add hfirst hsecond) hthird
    _ = |f y| + 2 * (coneΛ β * ‖fderiv ℝ U y‖) * (K₁ * R⁻¹) +
        |U y| * (K₂ * R⁻¹ ^ 2) := by ring

/-- Extend local regularity to the whole regular set when the support is contained in the
local domain. -/
lemma contDiffOn_of_local_of_tsupport_subset {O : Set (RealConeModel κ ι)}
    (hO : IsOpen O) {V : RealConeModel κ ι → ℝ} {n : WithTop ℕ∞}
    (hV : ContDiffOn ℝ n V O) (hs : tsupport V ⊆ O) :
    ContDiffOn ℝ n V (regularModel κ ι) := by
  intro y hy
  by_cases hyO : y ∈ O
  · exact (hV.contDiffAt (hO.mem_nhds hyO)).contDiffWithinAt
  · have hyT : y ∉ tsupport V := fun hmem => hyO (hs hmem)
    have hzero : V =ᶠ[𝓝 y] 0 := eventuallyEq_zero_of_notMem_tsupport hyT
    exact (contDiffAt_const.congr_of_eventuallyEq hzero).contDiffWithinAt

/-- Extend local value/derivative bounds to the whole regular set when the support is contained
in the local domain. -/
lemma bochnerBounds_of_local_of_tsupport_subset {β : κ → ConeAngle}
    {O : Set (RealConeModel κ ι)} {V : RealConeModel κ ι → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ O, |V y| ≤ M ∧ ‖fderiv ℝ V y‖ ≤ M ∧
      ∀ D : D2Op β ι, |D.eval V y| ≤ M)
    (hs : tsupport V ⊆ O) :
    ∀ y ∈ regularModel κ ι, |V y| ≤ M ∧ ‖fderiv ℝ V y‖ ≤ M ∧
      ∀ D : D2Op β ι, |D.eval V y| ≤ M := by
  intro y hy
  by_cases hyO : y ∈ O
  · exact hM y hyO
  · have hyT : y ∉ tsupport V := fun hmem => hyO (hs hmem)
    have hV0 : V y = 0 := image_eq_zero_of_notMem_tsupport hyT
    have hD0 : fderiv ℝ V y = 0 := fderiv_eq_zero_of_notMem_tsupport hyT
    constructor
    · simp [hV0, hM0]
    constructor
    · simp [hD0, hM0]
    · intro D
      rw [d2Op_eval_eq_zero_of_notMem_tsupport D hyT]
      simpa using hM0


/-- Integrated product-rule estimate with explicit `L²` dominating terms. -/
lemma integrable_paperLaplacian_mul_sq_and_le [NeZero d]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {U η f : RealConeModel κ ι → ℝ} {p : RealConeModel κ ι} {R K₁ K₂ : ℝ}
    {O : Set (RealConeModel κ ι)}
    (hR : 0 < R) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hO : IsOpen O) (hBO : ∀ y ∈ ball p (R / 2), y ∈ regularModel κ ι → y ∈ O)
    (hOsupp : ∀ y ∈ regularModel κ ι, y ∉ O → y ∉ tsupport (η * U))
    (hU : ContDiffOn ℝ 2 U O) (hη : ContDiff ℝ ∞ η)
    (hη0 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) (hηsupp : tsupport η ⊆ ball p (R / 2))
    (hΔU : ∀ᵐ y ∂volume, y ∈ O →
      paperLaplacian β (fun c => U c.toModel) (polarOf y) = -f y)
    (hηgrad : ∀ y, ‖fderiv ℝ η y‖ ≤ K₁ * R⁻¹)
    (hηlap : ∀ y ∈ regularModel κ ι,
      |paperLaplacian β (fun c => η c.toModel) (polarOf y)| ≤ K₂ * R⁻¹ ^ 2)
    (hfint : IntegrableOn (fun y => f y ^ 2) (ball p (R / 2)))
    (hUint : IntegrableOn (fun y => U y ^ 2) (ball p (R / 2)))
    (hGradint : IntegrableOn (fun y => ‖fderiv ℝ U y‖ ^ 2) (ball p (R / 2))) :
    Integrable (fun y => paperLaplacian β (fun c => (η * U) c.toModel) (polarOf y) ^ 2) volume ∧
      ∫ y, paperLaplacian β (fun c => (η * U) c.toModel) (polarOf y) ^ 2 ≤
        3 * (∫ y in ball p (R / 2), f y ^ 2) +
          3 * (2 * coneΛ β * K₁ * R⁻¹) ^ 2 *
            (∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2) +
          3 * (K₂ * R⁻¹ ^ 2) ^ 2 * (∫ y in ball p (R / 2), U y ^ 2) := by
  let B : Set (RealConeModel κ ι) := ball p (R / 2)
  let A : ℝ := 2 * coneΛ β * K₁ * R⁻¹
  let D : ℝ := K₂ * R⁻¹ ^ 2
  let G : RealConeModel κ ι → ℝ := fun y =>
    3 * f y ^ 2 + 3 * A ^ 2 * ‖fderiv ℝ U y‖ ^ 2 + 3 * D ^ 2 * U y ^ 2
  let L : RealConeModel κ ι → ℝ := fun y =>
    paperLaplacian β (fun c => (η * U) c.toModel) (polarOf y)
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_num)
  have hProdLocal : ContDiffOn ℝ 2 (η * U) O := hη2.contDiffOn.mul hU
  have hProd : ContDiffOn ℝ 2 (η * U) (regularModel κ ι) := by
    intro y hy
    by_cases hyO : y ∈ O
    · exact (hProdLocal.contDiffAt (hO.mem_nhds hyO)).contDiffWithinAt
    · have hyT : y ∉ tsupport (η * U) := hOsupp y hy hyO
      have hzero : (η * U) =ᶠ[𝓝 y] 0 := eventuallyEq_zero_of_notMem_tsupport hyT
      exact (contDiffAt_const.congr_of_eventuallyEq hzero).contDiffWithinAt
  have hmeas : AEStronglyMeasurable (fun y => L y ^ 2) volume := by
    have hbase := aestronglyMeasurable_paperLaplacian β e hProd
    refine (hbase.mul hbase).congr ?_
    filter_upwards with y
    simp [L, pow_two, Pi.mul_apply]
  have hgOn : IntegrableOn G B := by
    exact ((hfint.const_mul 3).add (hGradint.const_mul (3 * A ^ 2))).add
      (hUint.const_mul (3 * D ^ 2))
  have hg : Integrable (B.indicator G) volume := (integrable_indicator_iff hBmeas).2 hgOn
  have hzero_out : ∀ y, y ∉ B → L y = 0 := by
    intro y hy
    have hyt : y ∉ tsupport (η * U) := by
      intro hmem
      exact hy (hηsupp (tsupport_mul_subset_left hmem))
    rw [show L y = ∑ f : κ ⊕ ι, m7_factorLapVal β f (η * U) y from
      m7_paperLaplacian_eq_sum_factorLap β (η * U) y]
    exact Finset.sum_eq_zero fun f _ => m7_factorLapVal_eq_zero_of_notMem_tsupport β f hyt
  have hbound : ∀ᵐ y, ‖L y ^ 2‖ ≤ B.indicator G y := by
    filter_upwards [ae_regular_model e, ae_norm_coneInvOp_le β e, hΔU] with y hy hInv hΔ
    by_cases hyB : y ∈ B
    · have hyO : y ∈ O := hBO y hyB hy
      have hpoint := abs_paperLaplacian_mul_le (d := d) β hy
        (hU.contDiffAt (hO.mem_nhds hyO)) hη2.contDiffAt (hΔ hyO)
        hR hK₁ (hη0 y).1 (hη0 y).2 (hηgrad y) (hηlap y hy) (hInv (gradient U y))
      have h2 := pow_le_pow_left₀ (abs_nonneg (L y)) hpoint 2
      rw [sq_abs] at h2
      have hsquare : L y ^ 2 ≤ G y := by
        refine h2.trans ?_
        have hquad : (|f y| + 2 * (coneΛ β * ‖fderiv ℝ U y‖) * (K₁ * R⁻¹) +
            |U y| * (K₂ * R⁻¹ ^ 2)) ^ 2 ≤
            3 * (|f y| ^ 2 + (2 * (coneΛ β * ‖fderiv ℝ U y‖) * (K₁ * R⁻¹)) ^ 2 +
              (|U y| * (K₂ * R⁻¹ ^ 2)) ^ 2) := by
          nlinarith [sq_nonneg (|f y| - 2 * (coneΛ β * ‖fderiv ℝ U y‖) * (K₁ * R⁻¹)),
            sq_nonneg (|f y| - |U y| * (K₂ * R⁻¹ ^ 2)),
            sq_nonneg (2 * (coneΛ β * ‖fderiv ℝ U y‖) * (K₁ * R⁻¹) -
              |U y| * (K₂ * R⁻¹ ^ 2))]
        refine hquad.trans_eq ?_
        dsimp [G, A, D]
        simp only [sq_abs]
        ring_nf
        simp only [sq_abs]
        ring
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa [hyB] using hsquare
    · rw [hzero_out y hyB]
      simp [hyB]
  have hInt : Integrable (fun y => L y ^ 2) volume := Integrable.mono' hg hmeas hbound
  have hIntEq : (∫ y, L y ^ 2) = ∫ y in B, L y ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun y => L y ^ 2)
      (fun y hy => by rw [hzero_out y hy]; simp)).symm
  refine ⟨hInt, ?_⟩
  rw [hIntEq]
  calc
    (∫ y in B, L y ^ 2) ≤ ∫ y in B, G y := by
      apply integral_mono_ae hInt.integrableOn hgOn
      filter_upwards [ae_restrict_of_ae hbound, ae_restrict_mem hBmeas] with y hy hyB
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hy
      simpa [hyB] using hy
    _ = 3 * (∫ y in B, f y ^ 2) + 3 * A ^ 2 * (∫ y in B, ‖fderiv ℝ U y‖ ^ 2) +
        3 * D ^ 2 * (∫ y in B, U y ^ 2) := by
      have h1 : IntegrableOn (fun y => 3 * f y ^ 2) B := hfint.const_mul 3
      have h2 : IntegrableOn (fun y => 3 * A ^ 2 * ‖fderiv ℝ U y‖ ^ 2) B :=
        hGradint.const_mul (3 * A ^ 2)
      have h3 : IntegrableOn (fun y => 3 * D ^ 2 * U y ^ 2) B :=
        hUint.const_mul (3 * D ^ 2)
      have h12 : IntegrableOn (fun y => 3 * f y ^ 2 + 3 * A ^ 2 * ‖fderiv ℝ U y‖ ^ 2) B :=
        h1.add h2
      dsimp [G, B]
      rw [integral_add (f := fun y => 3 * f y ^ 2 + 3 * A ^ 2 * ‖fderiv ℝ U y‖ ^ 2)
        (g := fun y => 3 * D ^ 2 * U y ^ 2) h12 h3,
        integral_add (f := fun y => 3 * f y ^ 2)
        (g := fun y => 3 * A ^ 2 * ‖fderiv ℝ U y‖ ^ 2) h1 h2]
      simp only [integral_const_mul]
      rfl
    _ = 3 * (∫ y in ball p (R / 2), f y ^ 2) +
          3 * (2 * coneΛ β * K₁ * R⁻¹) ^ 2 *
            (∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2) +
          3 * (K₂ * R⁻¹ ^ 2) ^ 2 * (∫ y in ball p (R / 2), U y ^ 2) := by
      rfl

/-- Hessian integral estimate for a cutoff satisfying the Bochner and product-rule hypotheses. -/
lemma hessian_integral_of_cutoff [NeZero d]
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {U η f : RealConeModel κ ι → ℝ}
    {p : RealConeModel κ ι} {R K₁ K₂ M : ℝ} {S : Set (RealConeModel κ ι)}
    {O : Set (RealConeModel κ ι)}
    (hS : MeasurableSet S) (hV : ContDiffOn ℝ 3 (η * U) (regularModel κ ι))
    (hVs : HasCompactSupport (η * U))
    (hM : ∀ y ∈ regularModel κ ι, |(η * U) y| ≤ M ∧ ‖fderiv ℝ (η * U) y‖ ≤ M ∧
      ∀ D : D2Op β ι, |D.eval (η * U) y| ≤ M)
    (hUV : ∀ y ∈ S, U =ᶠ[𝓝 y] (η * U))
    (hR : 0 < R) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hO : IsOpen O) (hBO : ∀ y ∈ ball p (R / 2), y ∈ regularModel κ ι → y ∈ O)
    (hOsupp : ∀ y ∈ regularModel κ ι, y ∉ O → y ∉ tsupport (η * U))
    (hU : ContDiffOn ℝ 2 U O) (hη : ContDiff ℝ ∞ η)
    (hη0 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) (hηsupp : tsupport η ⊆ ball p (R / 2))
    (hΔU : ∀ᵐ y ∂volume, y ∈ O →
      paperLaplacian β (fun c => U c.toModel) (polarOf y) = -f y)
    (hηgrad : ∀ y, ‖fderiv ℝ η y‖ ≤ K₁ * R⁻¹)
    (hηlap : ∀ y ∈ regularModel κ ι,
      |paperLaplacian β (fun c => η c.toModel) (polarOf y)| ≤ K₂ * R⁻¹ ^ 2)
    (hfint : IntegrableOn (fun y => f y ^ 2) (ball p (R / 2)))
    (hUint : IntegrableOn (fun y => U y ^ 2) (ball p (R / 2)))
    (hGradint : IntegrableOn (fun y => ‖fderiv ℝ U y‖ ^ 2) (ball p (R / 2))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) S ∧
      ∫ y in S, D.eval U y ^ 2 ≤
        C * (3 * (∫ y in ball p (R / 2), f y ^ 2) +
          3 * (2 * coneΛ β * K₁ * R⁻¹) ^ 2 *
            (∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2) +
          3 * (K₂ * R⁻¹ ^ 2) ^ 2 * (∫ y in ball p (R / 2), U y ^ 2)) := by
  obtain ⟨C₀, hC₀⟩ := bochner_setIntegral_of_compact β hβ e hS hV hVs hM hUV
  obtain ⟨hIntLap, hLap⟩ := integrable_paperLaplacian_mul_sq_and_le β e
    hR hK₁ hK₂ hO hBO hOsupp hU hη hη0 hηsupp hΔU hηgrad hηlap hfint hUint hGradint
  let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC₀C : C₀ ≤ C := le_max_left _ _
  refine ⟨C, hC0, fun D => ?_⟩
  obtain ⟨hInt, hIneq⟩ := hC₀ D
  refine ⟨hInt, hIneq.trans ?_⟩
  calc
    C₀ * ∫ y, paperLaplacian β (fun c => (η * U) c.toModel) (polarOf y) ^ 2 ≤
        C * ∫ y, paperLaplacian β (fun c => (η * U) c.toModel) (polarOf y) ^ 2 := by
      exact mul_le_mul_of_nonneg_right hC₀C
        (integral_nonneg fun y => sq_nonneg _)
    _ ≤ C * (3 * (∫ y in ball p (R / 2), f y ^ 2) +
          3 * (2 * coneΛ β * K₁ * R⁻¹) ^ 2 *
            (∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2) +
          3 * (K₂ * R⁻¹ ^ 2) ^ 2 * (∫ y in ball p (R / 2), U y ^ 2)) :=
      mul_le_mul_of_nonneg_left hLap hC0

/-- Scaling algebra for the cutoff right-hand side. -/
lemma normalize_product_rhs_algebra {R lam Λ K₁ K₂ Γ F G U I J : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hΓ : 0 ≤ Γ) (hF : 0 ≤ F) (hG : 0 ≤ G) (hU : 0 ≤ U)
    (hI : 0 ≤ I) (hJ : 0 ≤ J) (hIF : I ≤ F) (hJU : J ≤ U)
    (hCacc : lam * G ≤ (R / 2) ^ 2 * F + (1 + 4 * Λ * Γ ^ 2) / (R / 2) ^ 2 * U) :
    ∃ C : ℝ, 0 ≤ C ∧
      3 * I + 3 * (2 * Λ * K₁ * R⁻¹) ^ 2 * G + 3 * (K₂ * R⁻¹ ^ 2) ^ 2 * J ≤
        C * (F + R⁻¹ ^ 4 * U) := by
  let A : ℝ := 2 * Λ * K₁
  let C : ℝ := 3 + 3 * A ^ 2 / (4 * lam) +
    12 * A ^ 2 * (1 + 4 * Λ * Γ ^ 2) / lam + 3 * K₂ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hG' : G ≤ ((R / 2) ^ 2 * F + (1 + 4 * Λ * Γ ^ 2) / (R / 2) ^ 2 * U) / lam := by
    apply (le_div_iff₀ hlam).2
    simpa [mul_comm] using hCacc
  have hstep : 3 * I + 3 * (2 * Λ * K₁ * R⁻¹) ^ 2 * G +
      3 * (K₂ * R⁻¹ ^ 2) ^ 2 * J ≤
      3 * F + 3 * (A * R⁻¹) ^ 2 *
        (((R / 2) ^ 2 * F + (1 + 4 * Λ * Γ ^ 2) / (R / 2) ^ 2 * U) / lam) +
      3 * (K₂ * R⁻¹ ^ 2) ^ 2 * U := by
    have h1 : 3 * I ≤ 3 * F := mul_le_mul_of_nonneg_left hIF (by norm_num)
    have h2 : 3 * (2 * Λ * K₁ * R⁻¹) ^ 2 * G ≤
        3 * (A * R⁻¹) ^ 2 *
          (((R / 2) ^ 2 * F + (1 + 4 * Λ * Γ ^ 2) / (R / 2) ^ 2 * U) / lam) := by
      have h2a : 3 * (2 * Λ * K₁ * R⁻¹) ^ 2 * G ≤
          3 * (A * R⁻¹) ^ 2 * G := by
        dsimp [A]
        ring_nf
        rfl
      have h2b : 3 * (A * R⁻¹) ^ 2 * G ≤
          3 * (A * R⁻¹) ^ 2 *
            (((R / 2) ^ 2 * F + (1 + 4 * Λ * Γ ^ 2) / (R / 2) ^ 2 * U) / lam) := by
        exact mul_le_mul_of_nonneg_left hG' (by positivity)
      exact h2a.trans h2b
    have h3 : 3 * (K₂ * R⁻¹ ^ 2) ^ 2 * J ≤ 3 * (K₂ * R⁻¹ ^ 2) ^ 2 * U :=
      mul_le_mul_of_nonneg_left hJU (by positivity)
    exact add_le_add (add_le_add h1 h2) h3
  refine ⟨C, hC0, hstep.trans ?_⟩
  have halg : 3 * F + 3 * (A * R⁻¹) ^ 2 *
        (((R / 2) ^ 2 * F + (1 + 4 * Λ * Γ ^ 2) / (R / 2) ^ 2 * U) / lam) +
      3 * (K₂ * R⁻¹ ^ 2) ^ 2 * U =
      (3 + 3 * A ^ 2 / (4 * lam)) * F +
        (12 * A ^ 2 * (1 + 4 * Λ * Γ ^ 2) / lam + 3 * K₂ ^ 2) * (R⁻¹ ^ 4 * U) := by
    field_simp [hR.ne', hlam.ne']
    ring
  rw [halg]
  have hCF : 3 + 3 * A ^ 2 / (4 * lam) ≤ C := by
    dsimp [C]
    have : 0 ≤ 12 * A ^ 2 * (1 + 4 * Λ * Γ ^ 2) / lam + 3 * K₂ ^ 2 := by positivity
    linarith
  have hCU : 12 * A ^ 2 * (1 + 4 * Λ * Γ ^ 2) / lam + 3 * K₂ ^ 2 ≤ C := by
    dsimp [C]
    have : 0 ≤ 3 + 3 * A ^ 2 / (4 * lam) := by positivity
    linarith
  calc
    (3 + 3 * A ^ 2 / (4 * lam)) * F +
        (12 * A ^ 2 * (1 + 4 * Λ * Γ ^ 2) / lam + 3 * K₂ ^ 2) * (R⁻¹ ^ 4 * U) ≤
      C * F + C * (R⁻¹ ^ 4 * U) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hCF hF
        · exact mul_le_mul_of_nonneg_right hCU (by positivity)
    _ = C * (F + R⁻¹ ^ 4 * U) := by ring

/-- A model-ball integral of an `Lp` forcing is bounded by its coordinate `L²` norm. -/
lemma setIntegral_comp_coordIso_lp_le [NeZero d]
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R r : ℝ} (hrR : r ≤ R)
    (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))) :
    ∫ y in ball p r, F (coordIso e y) ^ 2 ≤ ‖F‖ ^ 2 := by
  have hid : (∫ y in ball p r, F (coordIso e y) ^ 2) =
      ∫ x in ball (coordIso e p) r, F x ^ 2 := by
    simpa using m9_setIntegral_coordIso e p r (fun y => F (coordIso e y) ^ 2)
  rw [hid, norm_sq_eq_integral_real F]
  have hsub : ball (coordIso e p) r ⊆ ball (coordIso e p) R := ball_subset_ball hrR
  refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun x => sq_nonneg (F x))
    hsub.eventuallyLE
  exact (Lp.memLp F).integrable_sq

/-- A model-ball integral of an `IsRep` representative is bounded by the pair's `L²` norm. -/
lemma setIntegral_isRep_le [NeZero d]
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R r : ℝ} (hrR : r ≤ R)
    {v : L2Pair volume (ball (coordIso e p) R)} {U : RealConeModel κ ι → ℝ}
    (hU : IsRep e v U) :
    ∫ y in ball p r, U y ^ 2 ≤ ‖v.fst‖ ^ 2 := by
  have hsub : ball (coordIso e p) r ⊆ ball (coordIso e p) R := ball_subset_ball hrR
  have hid : (∫ y in ball p r, U y ^ 2) =
      ∫ x in ball (coordIso e p) r, U ((coordIso e).symm x) ^ 2 := by
    simpa using m9_setIntegral_coordIso e p r (fun y => U y ^ 2)
  have hae : (fun x => U ((coordIso e).symm x) ^ 2) =ᵐ[volume.restrict (ball (coordIso e p) r)]
      (fun x => v.fst x ^ 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hU.ae_eq] with x hx
    rw [hx]
  calc
    (∫ y in ball p r, U y ^ 2) = ∫ x in ball (coordIso e p) r, U ((coordIso e).symm x) ^ 2 := hid
    _ = ∫ x in ball (coordIso e p) r, v.fst x ^ 2 := integral_congr_ae hae
    _ ≤ ‖v.fst‖ ^ 2 := by
      rw [norm_sq_fst_eq v]
      refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun x => sq_nonneg (v.fst x))
        hsub.eventuallyLE
      exact (Lp.memLp v.fst).integrable_sq

/-- Normalize a cutoff Hessian estimate to the `hessian_bound` right-hand side. -/
lemma normalize_hessian_integral [NeZero d]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {U f : RealConeModel κ ι → ℝ} {p : RealConeModel κ ι} {R K₁ K₂ : ℝ}
    {S : Set (RealConeModel κ ι)}
    (hR : 0 < R) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)}
    (hCacc : ∃ Γ : ℝ, 0 ≤ Γ ∧
      (coneCoeff β e).lam * ∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2 ≤
        (R / 2) ^ 2 * ‖F‖ ^ 2 +
          (1 + 4 * (coneCoeff β e).Λ * Γ ^ 2) / (R / 2) ^ 2 * ‖v.fst‖ ^ 2)
    (hIf : (∫ y in ball p (R / 2), f y ^ 2) ≤ ‖F‖ ^ 2)
    (hIu : (∫ y in ball p (R / 2), U y ^ 2) ≤ ‖v.fst‖ ^ 2)
    (hEst : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) S ∧
      ∫ y in S, D.eval U y ^ 2 ≤
        C₀ * (3 * (∫ y in ball p (R / 2), f y ^ 2) +
          3 * (2 * coneΛ β * K₁ * R⁻¹) ^ 2 *
            (∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2) +
          3 * (K₂ * R⁻¹ ^ 2) ^ 2 * (∫ y in ball p (R / 2), U y ^ 2))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) S ∧
      ∫ y in S, D.eval U y ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hEst⟩ := hEst
  obtain ⟨Γ, hΓ, hCacc⟩ := hCacc
  let I : ℝ := ∫ y in ball p (R / 2), f y ^ 2
  let G : ℝ := ∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2
  let J : ℝ := ∫ y in ball p (R / 2), U y ^ 2
  have hI0 : 0 ≤ I := by dsimp [I]; positivity
  have hG0 : 0 ≤ G := by dsimp [G]; positivity
  have hJ0 : 0 ≤ J := by dsimp [J]; positivity
  have hIF : I ≤ ‖F‖ ^ 2 := hIf
  have hJU : J ≤ ‖v.fst‖ ^ 2 := hIu
  obtain ⟨C, hC, hAlg⟩ := normalize_product_rhs_algebra
    (R := R) (lam := (coneCoeff β e).lam) (Λ := (coneCoeff β e).Λ)
    (K₁ := K₁) (K₂ := K₂) (Γ := Γ) (F := ‖F‖ ^ 2) (G := G) (U := ‖v.fst‖ ^ 2)
    (I := I) (J := J) hR (coneCoeff β e).lam_pos (coneCoeff β e).Λ_pos.le
    hK₁ hK₂ hΓ (sq_nonneg ‖F‖) hG0 (sq_nonneg ‖v.fst‖) hI0 hJ0 hIF hJU hCacc
  refine ⟨C₀ * C, mul_nonneg hC₀ hC, fun D => ?_⟩
  obtain ⟨hInt, hbound⟩ := hEst D
  refine ⟨hInt, hbound.trans ?_⟩
  simpa only [I, G, J, mul_assoc, coneCoeff] using mul_le_mul_of_nonneg_left hAlg hC₀

/-- End-to-end normalized Hessian estimate for a cutoff satisfying the explicit hypotheses. -/
lemma hessian_integral_of_cutoff_normalized [NeZero d]
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {U η : RealConeModel κ ι → ℝ}
    {p : RealConeModel κ ι} {R K₁ K₂ M : ℝ} {S : Set (RealConeModel κ ι)}
    (hS : MeasurableSet S) (hV : ContDiffOn ℝ 3 (η * U) (regularModel κ ι))
    (hVs : HasCompactSupport (η * U))
    (hM : ∀ y ∈ regularModel κ ι, |(η * U) y| ≤ M ∧ ‖fderiv ℝ (η * U) y‖ ≤ M ∧
      ∀ D : D2Op β ι, |D.eval (η * U) y| ≤ M)
    (hUV : ∀ y ∈ S, U =ᶠ[𝓝 y] (η * U))
    (hR : 0 < R) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) (hη : ContDiff ℝ ∞ η)
    (hη0 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) (hηsupp : tsupport η ⊆ ball p (R / 2))
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)}
    (hv : (coneCoeff β e).IsWeakSolution F v) (hRep : IsRep e v U)
    (hΔU : ∀ᵐ y ∂volume, y ∈ regularModel κ ι →
      paperLaplacian β (fun c => U c.toModel) (polarOf y) = -F (coordIso e y))
    (hηgrad : ∀ y, ‖fderiv ℝ η y‖ ≤ K₁ * R⁻¹)
    (hηlap : ∀ y ∈ regularModel κ ι,
      |paperLaplacian β (fun c => η c.toModel) (polarOf y)| ≤ K₂ * R⁻¹ ^ 2)
    (hfint : IntegrableOn (fun y => F (coordIso e y) ^ 2) (ball p (R / 2)))
    (hUint : IntegrableOn (fun y => U y ^ 2) (ball p (R / 2)))
    (hGradint : IntegrableOn (fun y => ‖fderiv ℝ U y‖ ^ 2) (ball p (R / 2))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) S ∧
      ∫ y in S, D.eval U y ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
  have hEst := hessian_integral_of_cutoff β hβ e (O := regularModel κ ι) hS hV hVs hM hUV
    hR hK₁ hK₂ isOpen_regularModel (fun y _ hy => hy) (fun y hy hyO => (hyO hy).elim)
    hU hη hη0 hηsupp hΔU hηgrad hηlap hfint hUint hGradint
  have hIf : (∫ y in ball p (R / 2), F (coordIso e y) ^ 2) ≤ ‖F‖ ^ 2 :=
    setIntegral_comp_coordIso_lp_le e (p := p) (R := R) (r := R / 2) (by linarith) F
  have hIu : (∫ y in ball p (R / 2), U y ^ 2) ≤ ‖v.fst‖ ^ 2 :=
    setIntegral_isRep_le e (p := p) (R := R) (r := R / 2) (by linarith) hRep
  have hCacc := m9_caccioppoli_model β e hR hv hRep
  exact normalize_hessian_integral β e hR hK₁ hK₂ hCacc hIf hIu hEst


/-- Local-domain version of the normalized cutoff estimate. -/
lemma hessian_integral_of_cutoff_normalized_local [NeZero d]
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {U η : RealConeModel κ ι → ℝ}
    {p : RealConeModel κ ι} {R K₁ K₂ M : ℝ} {S O : Set (RealConeModel κ ι)}
    (hS : MeasurableSet S) (hO : IsOpen O)
    (hBO : ∀ y ∈ ball p (R / 2), y ∈ regularModel κ ι → y ∈ O)
    (hOsupp : ∀ y ∈ regularModel κ ι, y ∉ O → y ∉ tsupport (η * U))
    (hV : ContDiffOn ℝ 3 (η * U) O) (hVs : HasCompactSupport (η * U))
    (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ O, |(η * U) y| ≤ M ∧ ‖fderiv ℝ (η * U) y‖ ≤ M ∧
      ∀ D : D2Op β ι, |D.eval (η * U) y| ≤ M)
    (hUV : ∀ y ∈ S, U =ᶠ[𝓝 y] (η * U))
    (hR : 0 < R) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hU : ContDiffOn ℝ 2 U O) (hη : ContDiff ℝ ∞ η)
    (hη0 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) (hηsupp : tsupport η ⊆ ball p (R / 2))
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)}
    (hv : (coneCoeff β e).IsWeakSolution F v) (hRep : IsRep e v U)
    (hΔU : ∀ᵐ y ∂volume, y ∈ O →
      paperLaplacian β (fun c => U c.toModel) (polarOf y) = -F (coordIso e y))
    (hηgrad : ∀ y, ‖fderiv ℝ η y‖ ≤ K₁ * R⁻¹)
    (hηlap : ∀ y ∈ regularModel κ ι,
      |paperLaplacian β (fun c => η c.toModel) (polarOf y)| ≤ K₂ * R⁻¹ ^ 2)
    (hfint : IntegrableOn (fun y => F (coordIso e y) ^ 2) (ball p (R / 2)))
    (hUint : IntegrableOn (fun y => U y ^ 2) (ball p (R / 2)))
    (hGradint : IntegrableOn (fun y => ‖fderiv ℝ U y‖ ^ 2) (ball p (R / 2))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) S ∧
      ∫ y in S, D.eval U y ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
  have hVglobal : ContDiffOn ℝ 3 (η * U) (regularModel κ ι) := by
    intro y hy
    by_cases hyO : y ∈ O
    · exact (hV.contDiffAt (hO.mem_nhds hyO)).contDiffWithinAt
    · have hyT : y ∉ tsupport (η * U) := hOsupp y hy hyO
      have hzero : (η * U) =ᶠ[𝓝 y] 0 := eventuallyEq_zero_of_notMem_tsupport hyT
      exact (contDiffAt_const.congr_of_eventuallyEq hzero).contDiffWithinAt
  have hMglobal : ∀ y ∈ regularModel κ ι, |(η * U) y| ≤ M ∧
      ‖fderiv ℝ (η * U) y‖ ≤ M ∧ ∀ D : D2Op β ι, |D.eval (η * U) y| ≤ M := by
    intro y hy
    by_cases hyO : y ∈ O
    · exact hM y hyO
    · have hyT : y ∉ tsupport (η * U) := hOsupp y hy hyO
      have hV0 : (η * U) y = 0 := image_eq_zero_of_notMem_tsupport hyT
      have hD0 : fderiv ℝ (η * U) y = 0 := fderiv_eq_zero_of_notMem_tsupport hyT
      constructor
      · simp [hV0, hM0]
      constructor
      · simp [hD0, hM0]
      · intro D
        rw [d2Op_eval_eq_zero_of_notMem_tsupport D hyT]
        simpa only [abs_zero] using hM0
  have hEst := hessian_integral_of_cutoff β hβ e hS hVglobal hVs hMglobal hUV
    hR hK₁ hK₂ hO hBO hOsupp hU hη hη0 hηsupp hΔU hηgrad hηlap hfint hUint hGradint
  have hIf : (∫ y in ball p (R / 2), F (coordIso e y) ^ 2) ≤ ‖F‖ ^ 2 :=
    setIntegral_comp_coordIso_lp_le e (p := p) (R := R) (r := R / 2) (by linarith) F
  have hIu : (∫ y in ball p (R / 2), U y ^ 2) ≤ ‖v.fst‖ ^ 2 :=
    setIntegral_isRep_le e (p := p) (R := R) (r := R / 2) (by linarith) hRep
  have hCacc := m9_caccioppoli_model β e hR hv hRep
  exact normalize_hessian_integral β e hR hK₁ hK₂ hCacc hIf hIu hEst


end ConicalKahler.Sobolev.M7VertexBochner
