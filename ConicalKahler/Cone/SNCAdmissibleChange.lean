module

public import ConicalKahler.Cone.SNCChartInvariance
public import ConicalKahler.Cone.AdmissibleChange
public import ConicalKahler.Cone.Restriction

/-!
# SNC cone-admissible changes of SNC charts and SNC restriction

This module extends `ConicalKahler.Cone.AdmissibleChange` and
`ConicalKahler.Cone.Restriction` from smooth divisors to simple normal crossing divisors
(`SNCDivisor`).

For an SNC divisor `Δ` with labels `ι` and cone angles `angle : ι → ConeAngle`, two SNC charts
`χ₁, χ₂` at the same point `p` have the transition `χ₂.coord ∘ χ₁.coord.symm` and local weights
`χᵢ.localWeights angle`.  The one-direction bound `WeightedSNCBound angle χ₁ χ₂ K` says that near
`χ₁.coord p`, the model cone form of `χ₁` is comparable to the pullback of the model cone form of
`χ₂` under the transition, with constant `K`.  `SNCAdmissibleChange Δ angle χ₁ χ₂` requires both
directions.  No smallness of `angle` is assumed in these definitions; in particular angles `> 1`
are allowed, exactly as in the smooth case.

Proved here:

* `SNCAdmissibleChange` is an equivalence relation (`sncAdmissibleChange_refl`,
  `sncAdmissibleChange_symm`, `sncAdmissibleChange_trans`), via composition of one-direction
  bounds (`WeightedSNCBound.comp`).
* restriction closure under shrinking either chart (`WeightedSNCBound.restrOpen`,
  `sncAdmissibleChange_restrOpen`).
* transport of the SNC cone condition along an admissible change:
  `SNCConeComparableIn.exists_restrOpen_of_sncAdmissibleChange`.
* for `0 < angle i ≤ 1`, every two SNC charts at `p` are SNC-admissibly related
  (`sncAdmissibleChange_of_le_one`), using `SNCChart.weightsMatch` and
  `exists_weighted_model_comparison`; this recovers Milestone 6 at the chart level
  (`SNCConeComparableIn.exists_restrOpen_of_le_one_via_admissible`) and globally
  (`IsQuasiIsometricSNCCone.forall_chart_of_le_one_via_admissible`).
* reduction to the smooth case: for a smooth divisor `D` and charts with `k = 1`,
  `SNCAdmissibleChange D.toSNC (fun _ => β)` coincides with
  `ConeAdmissibleChange D β` (`sncAdmissibleChange_toSNC_iff`), and the shear is not
  SNC-admissible for `β > 1` (`not_sncAdmissibleChange_shear`).
* SNC open-subset cone condition and restriction: `metricQuadraticInOpenSNCChart`,
  `SNCConeComparableInOn`, `IsSNCConeAlongOn`, `SNCConeComparableIn.restrictOpenOn`,
  `IsSNCConeAlong.restrictOpenOn`, `SNCConeKahlerFormOn`, restriction of Kähler–Einstein
  conical Kähler forms along SNC divisors, and the open-subset cone condition and
  Kähler–Einstein restriction for the coordinate SNC model
  (`modelOnCoordSNC_isSNCConeAlongOn`, `standardSNCConeKahlerForm_restrictOpen_isKahlerEinstein`).

Scope: arbitrary finite or infinite label type `ι` (all arguments are pointwise in `i`), arbitrary
cone angles `angle i > 0` for the interface and relation; the comparison theorem reducing to
Milestone 6 requires all `angle i ≤ 1`.  Nothing is claimed about whole-atlas assembly or about
angles `> 1` beyond the existence-of-admissible-chart interface.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexOrder
open Set Filter

namespace ConicalKahler.ConeSNCAdmissibleChange

open ConicalKahler

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (E n) X]
  {ι : Type*} {components : ι → Set X}

/-! ### Transitions between SNC charts -/

/-- The transition `χ₂ ∘ χ₁⁻¹` between the coordinates of two SNC charts at `p`. -/
noncomputable def sncChartTrans {p : X} (χ₁ χ₂ : SNCChart n X ι components p) : E n → E n :=
  fun z => χ₂.coord (χ₁.coord.symm z)

theorem sncChartTrans_eq_comp {p : X} (χ₁ χ₂ : SNCChart n X ι components p) :
    sncChartTrans χ₁ χ₂ = χ₂.coord ∘ χ₁.coord.symm :=
  rfl

theorem sncChart_restrOpen_coord_apply {p : X} (χ : SNCChart n X ι components p)
    (s : Set X) (hs : IsOpen s) (hp : p ∈ s) (x : X) :
    (χ.restrOpen s hs hp).coord x = χ.coord x :=
  rfl

theorem sncChart_restrOpen_symm_apply {p : X} (χ : SNCChart n X ι components p)
    (s : Set X) (hs : IsOpen s) (hp : p ∈ s) (z : E n) :
    (χ.restrOpen s hs hp).coord.symm z = χ.coord.symm z :=
  rfl

theorem sncChart_restrOpen_source {p : X} (χ : SNCChart n X ι components p)
    (s : Set X) (hs : IsOpen s) (hp : p ∈ s) :
    (χ.restrOpen s hs hp).coord.source = χ.coord.source ∩ s :=
  rfl

theorem sncChart_restrOpen_target_subset {p : X} (χ : SNCChart n X ι components p)
    (s : Set X) (hs : IsOpen s) (hp : p ∈ s) :
    (χ.restrOpen s hs hp).coord.target ⊆ χ.coord.target :=
  χ.restrOpen_target_subset s hs hp

/-- `Away` is invariant under the transition between two SNC charts. -/
theorem away_coord_iff {p : X} (χ : SNCChart n X ι components p) {x : X}
    (hx : x ∈ χ.coord.source) : χ.Away (χ.coord x) ↔ x ∉ ⋃ i, components i := by
  rw [χ.mem_iUnion_iff hx]
  constructor
  · intro h ⟨j, hj⟩; exact h j hj
  · intro h j hj; exact h ⟨j, hj⟩

theorem away_sncChartTrans {p : X} {χ₁ χ₂ : SNCChart n X ι components p} {z : E n}
    (hz : z ∈ χ₁.coord.target) (hsrc : χ₁.coord.symm z ∈ χ₂.coord.source) :
    χ₂.Away (sncChartTrans χ₁ χ₂ z) ↔ χ₁.Away z := by
  have h1 : χ₂.Away (sncChartTrans χ₁ χ₂ z) ↔ χ₁.coord.symm z ∉ ⋃ i, components i :=
    away_coord_iff χ₂ hsrc
  have h2 : χ₁.coord.symm z ∉ ⋃ i, components i ↔ χ₁.Away z := by
    have hxy : χ₁.coord (χ₁.coord.symm z) = z := χ₁.coord.right_inv hz
    rw [χ₁.mem_iUnion_iff (χ₁.coord.map_target hz), hxy]
    constructor
    · intro h j; exact fun hj => h ⟨j, hj⟩
    · intro h ⟨j, hj⟩; exact h j hj
  exact h1.trans h2

/-- One-direction weighted bound between two SNC charts: near `χ₁.coord p`, the model cone form
of `χ₁` is comparable to the pullback of the model cone form of `χ₂` along the transition
`χ₂ ∘ χ₁⁻¹`, with constant `K`. -/
def WeightedSNCBound {p : X} (angle : ι → ConeAngle)
    (χ₁ χ₂ : SNCChart n X ι components p) (K : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (χ₁.coord p),
    z ∈ χ₁.coord.target → χ₁.coord.symm z ∈ χ₂.coord.source → χ₁.Away z → ∀ v : E n,
      K⁻¹ * modelConeQuadratic (χ₁.localWeights angle) z v ≤
          modelConeQuadratic (χ₂.localWeights angle) (sncChartTrans χ₁ χ₂ z)
            (fderiv ℂ (sncChartTrans χ₁ χ₂) z v) ∧
        modelConeQuadratic (χ₂.localWeights angle) (sncChartTrans χ₁ χ₂ z)
            (fderiv ℂ (sncChartTrans χ₁ χ₂) z v) ≤
          K * modelConeQuadratic (χ₁.localWeights angle) z v

/-- **SNC cone-admissible change of charts at `p`**: the transition `χ₂ ∘ χ₁⁻¹` and its inverse
both have locally bounded weighted derivative for the respective local SNC model cone forms,
with a common constant `K ≥ 1`. Arbitrary angles are allowed. -/
def SNCAdmissibleChange (Δ : SNCDivisor n X ι) (angle : ι → ConeAngle) {p : X}
    (χ₁ χ₂ : SNCChart n X ι Δ.components p) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ WeightedSNCBound angle χ₁ χ₂ K ∧ WeightedSNCBound angle χ₂ χ₁ K

theorem sncAdmissibleChange_iff {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle} {p : X}
    (χ₁ χ₂ : SNCChart n X ι Δ.components p) :
    SNCAdmissibleChange Δ angle χ₁ χ₂ ↔
      ∃ K : ℝ, 1 ≤ K ∧ WeightedSNCBound angle χ₁ χ₂ K ∧ WeightedSNCBound angle χ₂ χ₁ K :=
  Iff.rfl

theorem WeightedSNCBound.mono {p : X} {angle : ι → ConeAngle}
    {χ₁ χ₂ : SNCChart n X ι components p} {K K' : ℝ}
    (h : WeightedSNCBound angle χ₁ χ₂ K) (hK : 0 < K) (hKK' : K ≤ K') :
    WeightedSNCBound angle χ₁ χ₂ K' := by
  unfold WeightedSNCBound at h ⊢
  filter_upwards [h] with z hz hzt hsrc hz0 v
  obtain ⟨h1, h2⟩ := hz hzt hsrc hz0 v
  have hq := modelConeQuadratic_nonneg (χ₁.localWeights angle) z v
  have hinv : K'⁻¹ ≤ K⁻¹ := inv_anti₀ hK hKK'
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hinv hq) h1,
    le_trans h2 (mul_le_mul_of_nonneg_right hKK' hq)⟩

/-- The transition of an SNC chart with itself is the identity near the centre. -/
theorem sncChartTrans_self_eventually {p : X} (χ : SNCChart n X ι components p) :
    sncChartTrans χ χ =ᶠ[𝓝 (χ.coord p)] id := by
  filter_upwards [χ.coord.open_target.mem_nhds (χ.coord.map_source χ.center_mem)] with z hz
  exact χ.coord.right_inv hz

theorem weightedSNCBound_refl {p : X} (angle : ι → ConeAngle)
    (χ : SNCChart n X ι components p) :
    WeightedSNCBound angle χ χ 1 := by
  unfold WeightedSNCBound
  filter_upwards [χ.coord.open_target.mem_nhds (χ.coord.map_source χ.center_mem)]
    with z hz hzt _ _ v
  have hfun : sncChartTrans χ χ =ᶠ[𝓝 z] id := by
    filter_upwards [χ.coord.open_target.mem_nhds hz] with w hw
    exact χ.coord.right_inv hw
  have hfd : fderiv ℂ (sncChartTrans χ χ) z = ContinuousLinearMap.id ℂ (E n) := by
    rw [hfun.fderiv_eq, fderiv_id]
  have hval : sncChartTrans χ χ z = z := χ.coord.right_inv hz
  rw [hval, hfd, ContinuousLinearMap.id_apply]
  simp

/-! ### Composition of SNC transitions -/

theorem sncChartTrans_eventually_comp {p : X} (χ₁ χ₂ χ₃ : SNCChart n X ι components p)
    {z : E n} (hz₁ : z ∈ χ₁.coord.target) (h₂ : χ₁.coord.symm z ∈ χ₂.coord.source) :
    sncChartTrans χ₁ χ₃ =ᶠ[𝓝 z] sncChartTrans χ₂ χ₃ ∘ sncChartTrans χ₁ χ₂ := by
  filter_upwards [χ₁.coord.open_target.mem_nhds hz₁,
    (χ₁.coord.continuousAt_symm hz₁).preimage_mem_nhds (χ₂.coord.open_source.mem_nhds h₂)]
    with w hwt hsrc
  simp only [Function.comp_apply, sncChartTrans]
  rw [χ₂.coord.left_inv hsrc]

theorem fderiv_sncChartTrans_comp {p : X} (χ₁ χ₂ χ₃ : SNCChart n X ι components p)
    {z : E n} (hz₁ : z ∈ χ₁.coord.target) (h₂ : χ₁.coord.symm z ∈ χ₂.coord.source)
    (h₃ : χ₁.coord.symm z ∈ χ₃.coord.source) :
    fderiv ℂ (sncChartTrans χ₁ χ₃) z =
      (fderiv ℂ (sncChartTrans χ₂ χ₃) (sncChartTrans χ₁ χ₂ z)).comp
        (fderiv ℂ (sncChartTrans χ₁ χ₂) z) := by
  have heq := sncChartTrans_eventually_comp χ₁ χ₂ χ₃ hz₁ h₂
  have hdiff₁ : DifferentiableAt ℂ (sncChartTrans χ₁ χ₂) z :=
    ((HolChart.contDiffAt_transition χ₁.toHolChart χ₂.toHolChart hz₁ h₂).differentiableAt
      (by simp))
  have hw₂ : sncChartTrans χ₁ χ₂ z ∈ χ₂.coord.target := χ₂.coord.map_source h₂
  have hsrc' : χ₂.coord.symm (sncChartTrans χ₁ χ₂ z) ∈ χ₃.coord.source := by
    simp only [sncChartTrans]
    rw [χ₂.coord.left_inv h₂]
    exact h₃
  have hdiff₂ : DifferentiableAt ℂ (sncChartTrans χ₂ χ₃) (sncChartTrans χ₁ χ₂ z) :=
    ((HolChart.contDiffAt_transition χ₂.toHolChart χ₃.toHolChart hw₂ hsrc').differentiableAt
      (by simp))
  calc fderiv ℂ (sncChartTrans χ₁ χ₃) z
      = fderiv ℂ (sncChartTrans χ₂ χ₃ ∘ sncChartTrans χ₁ χ₂) z := heq.fderiv_eq
    _ = (fderiv ℂ (sncChartTrans χ₂ χ₃) (sncChartTrans χ₁ χ₂ z)).comp
          (fderiv ℂ (sncChartTrans χ₁ χ₂) z) := fderiv_comp z hdiff₂ hdiff₁

/-- **Composition of one-direction SNC bounds.** -/
theorem WeightedSNCBound.comp {p : X} {angle : ι → ConeAngle}
    {χ₁ χ₂ χ₃ : SNCChart n X ι components p} {K₁ K₂ : ℝ}
    (h₁ : WeightedSNCBound angle χ₁ χ₂ K₁) (h₂ : WeightedSNCBound angle χ₂ χ₃ K₂)
    (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) :
    WeightedSNCBound angle χ₁ χ₃ (K₁ * K₂) := by
  unfold WeightedSNCBound at h₁ h₂ ⊢
  have hcont : ContinuousAt (sncChartTrans χ₁ χ₂) (χ₁.coord p) :=
    (HolChart.contDiffAt_transition_center χ₁.toHolChart χ₂.toHolChart χ₁.center_mem
      χ₂.center_mem).continuousAt
  have hcenter : sncChartTrans χ₁ χ₂ (χ₁.coord p) = χ₂.coord p :=
    HolChart.transition_apply_center χ₁.toHolChart χ₂.toHolChart χ₁.center_mem
  have h₂' : ∀ᶠ w in 𝓝 (sncChartTrans χ₁ χ₂ (χ₁.coord p)),
      w ∈ χ₂.coord.target → χ₂.coord.symm w ∈ χ₃.coord.source → χ₂.Away w → ∀ u : E n,
        K₂⁻¹ * modelConeQuadratic (χ₂.localWeights angle) w u ≤
            modelConeQuadratic (χ₃.localWeights angle) (sncChartTrans χ₂ χ₃ w)
              (fderiv ℂ (sncChartTrans χ₂ χ₃) w u) ∧
          modelConeQuadratic (χ₃.localWeights angle) (sncChartTrans χ₂ χ₃ w)
              (fderiv ℂ (sncChartTrans χ₂ χ₃) w u) ≤
            K₂ * modelConeQuadratic (χ₂.localWeights angle) w u := by
    rwa [hcenter]
  have h₂pull := hcont.preimage_mem_nhds h₂'
  have hev12 : ∀ᶠ z in 𝓝 (χ₁.coord p),
      z ∈ χ₁.coord.target ∧ χ₁.coord.symm z ∈ χ₂.coord.source :=
    HolChart.eventually_transition χ₁.toHolChart χ₂.toHolChart χ₁.center_mem χ₂.center_mem
  have hK₁pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁
  have hK₂pos : 0 < K₂ := lt_of_lt_of_le zero_lt_one hK₂
  filter_upwards [h₁, h₂pull, hev12] with z hz₁ hz₂ hz12 hzt hsrc₃ hzA v
  have hsrc₂ : χ₁.coord.symm z ∈ χ₂.coord.source := hz12.2
  have hw_t : sncChartTrans χ₁ χ₂ z ∈ χ₂.coord.target := χ₂.coord.map_source hsrc₂
  have hw_src : χ₂.coord.symm (sncChartTrans χ₁ χ₂ z) ∈ χ₃.coord.source := by
    simp only [sncChartTrans]
    rw [χ₂.coord.left_inv hsrc₂]
    exact hsrc₃
  have hwA : χ₂.Away (sncChartTrans χ₁ χ₂ z) :=
    (away_sncChartTrans hzt hsrc₂).mpr hzA
  obtain ⟨h1lo, h1hi⟩ := hz₁ hzt hsrc₂ hzA v
  obtain ⟨h2lo, h2hi⟩ := hz₂ hw_t hw_src hwA (fderiv ℂ (sncChartTrans χ₁ χ₂) z v)
  have hderiv := fderiv_sncChartTrans_comp χ₁ χ₂ χ₃ hzt hsrc₂ hsrc₃
  have hcomp_eq : sncChartTrans χ₁ χ₃ z = sncChartTrans χ₂ χ₃ (sncChartTrans χ₁ χ₂ z) :=
    (sncChartTrans_eventually_comp χ₁ χ₂ χ₃ hzt hsrc₂).self_of_nhds
  have hderiv_v : fderiv ℂ (sncChartTrans χ₁ χ₃) z v =
      fderiv ℂ (sncChartTrans χ₂ χ₃) (sncChartTrans χ₁ χ₂ z)
        (fderiv ℂ (sncChartTrans χ₁ χ₂) z v) := by
    rw [hderiv, ContinuousLinearMap.comp_apply]
  have h2lo' : K₂⁻¹ * modelConeQuadratic (χ₂.localWeights angle) (sncChartTrans χ₁ χ₂ z)
      (fderiv ℂ (sncChartTrans χ₁ χ₂) z v) ≤
        modelConeQuadratic (χ₃.localWeights angle) (sncChartTrans χ₁ χ₃ z)
          (fderiv ℂ (sncChartTrans χ₁ χ₃) z v) := by
    rw [hcomp_eq, hderiv_v]
    exact h2lo
  have h2hi' : modelConeQuadratic (χ₃.localWeights angle) (sncChartTrans χ₁ χ₃ z)
      (fderiv ℂ (sncChartTrans χ₁ χ₃) z v) ≤
        K₂ * modelConeQuadratic (χ₂.localWeights angle) (sncChartTrans χ₁ χ₂ z)
          (fderiv ℂ (sncChartTrans χ₁ χ₂) z v) := by
    rw [hcomp_eq, hderiv_v]
    exact h2hi
  constructor
  · calc (K₁ * K₂)⁻¹ * modelConeQuadratic (χ₁.localWeights angle) z v
        = K₂⁻¹ * (K₁⁻¹ * modelConeQuadratic (χ₁.localWeights angle) z v) := by
          rw [mul_inv]; ring
      _ ≤ K₂⁻¹ * modelConeQuadratic (χ₂.localWeights angle) (sncChartTrans χ₁ χ₂ z)
            (fderiv ℂ (sncChartTrans χ₁ χ₂) z v) :=
          mul_le_mul_of_nonneg_left h1lo (inv_nonneg.mpr hK₂pos.le)
      _ ≤ _ := h2lo'
  · calc modelConeQuadratic (χ₃.localWeights angle) (sncChartTrans χ₁ χ₃ z)
          (fderiv ℂ (sncChartTrans χ₁ χ₃) z v)
        ≤ K₂ * modelConeQuadratic (χ₂.localWeights angle) (sncChartTrans χ₁ χ₂ z)
            (fderiv ℂ (sncChartTrans χ₁ χ₂) z v) := h2hi'
      _ ≤ K₂ * (K₁ * modelConeQuadratic (χ₁.localWeights angle) z v) :=
          mul_le_mul_of_nonneg_left h1hi hK₂pos.le
      _ = K₁ * K₂ * modelConeQuadratic (χ₁.localWeights angle) z v := by ring

/-! ### The SNC cone-admissible change relation -/

theorem sncAdmissibleChange_refl {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle} {p : X}
    (χ : SNCChart n X ι Δ.components p) :
    SNCAdmissibleChange Δ angle χ χ :=
  ⟨1, le_rfl, weightedSNCBound_refl angle χ, weightedSNCBound_refl angle χ⟩

theorem sncAdmissibleChange_symm {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle} {p : X}
    {χ₁ χ₂ : SNCChart n X ι Δ.components p}
    (h : SNCAdmissibleChange Δ angle χ₁ χ₂) :
    SNCAdmissibleChange Δ angle χ₂ χ₁ := by
  obtain ⟨K, hK, hf, hb⟩ := h
  exact ⟨K, hK, hb, hf⟩

theorem sncAdmissibleChange_trans {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle} {p : X}
    {χ₁ χ₂ χ₃ : SNCChart n X ι Δ.components p}
    (h₁ : SNCAdmissibleChange Δ angle χ₁ χ₂)
    (h₂ : SNCAdmissibleChange Δ angle χ₂ χ₃) :
    SNCAdmissibleChange Δ angle χ₁ χ₃ := by
  obtain ⟨K₁, hK₁, h₁f, h₁b⟩ := h₁
  obtain ⟨K₂, hK₂, h₂f, h₂b⟩ := h₂
  refine ⟨K₁ * K₂, one_le_mul_of_one_le_of_one_le hK₁ hK₂, ?_, ?_⟩
  · exact WeightedSNCBound.comp h₁f h₂f hK₁ hK₂
  · have h := WeightedSNCBound.comp h₂b h₁b hK₂ hK₁
    simpa only [mul_comm] using h


/-! ### Restriction closure for SNC transitions -/

theorem sncChartTrans_restrOpen {p : X} (χ₁ χ₂ : SNCChart n X ι components p)
    (s t : Set X) (hs : IsOpen s) (ht : IsOpen t) (hps : p ∈ s) (hpt : p ∈ t) :
    sncChartTrans (χ₁.restrOpen s hs hps) (χ₂.restrOpen t ht hpt) = sncChartTrans χ₁ χ₂ := by
  funext z
  rfl

theorem sncChartTrans_restrOpen_left {p : X} (χ₁ χ₂ : SNCChart n X ι components p)
    (s : Set X) (hs : IsOpen s) (hps : p ∈ s) :
    sncChartTrans (χ₁.restrOpen s hs hps) χ₂ = sncChartTrans χ₁ χ₂ := by
  funext z
  rfl

theorem sncChartTrans_restrOpen_right {p : X} (χ₁ χ₂ : SNCChart n X ι components p)
    (t : Set X) (ht : IsOpen t) (hpt : p ∈ t) :
    sncChartTrans χ₁ (χ₂.restrOpen t ht hpt) = sncChartTrans χ₁ χ₂ := by
  funext z
  rfl

theorem WeightedSNCBound.restrOpen {p : X} {angle : ι → ConeAngle}
    {χ₁ χ₂ : SNCChart n X ι components p} {K : ℝ}
    (h : WeightedSNCBound angle χ₁ χ₂ K) (s t : Set X) (hs : IsOpen s) (ht : IsOpen t)
    (hps : p ∈ s) (hpt : p ∈ t) :
    WeightedSNCBound angle (χ₁.restrOpen s hs hps) (χ₂.restrOpen t ht hpt) K := by
  unfold WeightedSNCBound at h ⊢
  filter_upwards [h] with z hz hzt hsrc hzA v
  have hzt' : z ∈ χ₁.coord.target := χ₁.restrOpen_target_subset s hs hps hzt
  have hsrc' : χ₁.coord.symm z ∈ χ₂.coord.source := by
    have hmem : (χ₁.restrOpen s hs hps).coord.symm z ∈
        (χ₂.restrOpen t ht hpt).coord.source := hsrc
    rw [sncChart_restrOpen_source] at hmem
    exact hmem.1
  have hb := hz hzt' hsrc' hzA v
  rw [sncChartTrans_restrOpen]
  exact hb

theorem WeightedSNCBound.restrOpen_left {p : X} {angle : ι → ConeAngle}
    {χ₁ χ₂ : SNCChart n X ι components p} {K : ℝ}
    (h : WeightedSNCBound angle χ₁ χ₂ K) (s : Set X) (hs : IsOpen s) (hps : p ∈ s) :
    WeightedSNCBound angle (χ₁.restrOpen s hs hps) χ₂ K := by
  unfold WeightedSNCBound at h ⊢
  filter_upwards [h] with z hz hzt hsrc hzA v
  have hzt' : z ∈ χ₁.coord.target := χ₁.restrOpen_target_subset s hs hps hzt
  have hsrc' : χ₁.coord.symm z ∈ χ₂.coord.source := by
    have hmem : (χ₁.restrOpen s hs hps).coord.symm z ∈ χ₂.coord.source := hsrc
    rw [sncChart_restrOpen_symm_apply] at hmem
    exact hmem
  have hb := hz hzt' hsrc' hzA v
  rw [sncChartTrans_restrOpen_left]
  exact hb

theorem WeightedSNCBound.restrOpen_right {p : X} {angle : ι → ConeAngle}
    {χ₁ χ₂ : SNCChart n X ι components p} {K : ℝ}
    (h : WeightedSNCBound angle χ₁ χ₂ K) (t : Set X) (ht : IsOpen t) (hpt : p ∈ t) :
    WeightedSNCBound angle χ₁ (χ₂.restrOpen t ht hpt) K := by
  unfold WeightedSNCBound at h ⊢
  filter_upwards [h] with z hz hzt hsrc hzA v
  have hsrc' : χ₁.coord.symm z ∈ χ₂.coord.source := by
    have hmem : χ₁.coord.symm z ∈ (χ₂.restrOpen t ht hpt).coord.source := hsrc
    rw [sncChart_restrOpen_source] at hmem
    exact hmem.1
  have hb := hz hzt hsrc' hzA v
  rw [sncChartTrans_restrOpen_right]
  exact hb

theorem sncAdmissibleChange_restrOpen_left {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle}
    {p : X} {χ₁ χ₂ : SNCChart n X ι Δ.components p}
    (h : SNCAdmissibleChange Δ angle χ₁ χ₂) (s : Set X) (hs : IsOpen s) (hps : p ∈ s) :
    SNCAdmissibleChange Δ angle (χ₁.restrOpen s hs hps) χ₂ := by
  obtain ⟨K, hK, hf, hb⟩ := h
  exact ⟨K, hK, hf.restrOpen_left s hs hps, hb.restrOpen_right s hs hps⟩

theorem sncAdmissibleChange_restrOpen_right {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle}
    {p : X} {χ₁ χ₂ : SNCChart n X ι Δ.components p}
    (h : SNCAdmissibleChange Δ angle χ₁ χ₂) (t : Set X) (ht : IsOpen t) (hpt : p ∈ t) :
    SNCAdmissibleChange Δ angle χ₁ (χ₂.restrOpen t ht hpt) := by
  obtain ⟨K, hK, hf, hb⟩ := h
  exact ⟨K, hK, hf.restrOpen_right t ht hpt, hb.restrOpen_left t ht hpt⟩

theorem sncAdmissibleChange_restrOpen {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle}
    {p : X} {χ₁ χ₂ : SNCChart n X ι Δ.components p}
    (h : SNCAdmissibleChange Δ angle χ₁ χ₂) (s t : Set X) (hs : IsOpen s) (ht : IsOpen t)
    (hps : p ∈ s) (hpt : p ∈ t) :
    SNCAdmissibleChange Δ angle (χ₁.restrOpen s hs hps) (χ₂.restrOpen t ht hpt) := by
  exact sncAdmissibleChange_restrOpen_right
    (sncAdmissibleChange_restrOpen_left h s hs hps) t ht hpt

/-! ### Invariance of the SNC cone condition along an admissible change -/

/-- **Explicit-constant transport of `SNCConeComparableIn` given a one-direction weighted SNC
bound.** -/
theorem SNCConeComparableIn.exists_restrOpen_of_weightedSNCBound
    [IsManifold 𝓘(ℂ, E n) ω X]
    {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle} {ω₀ : KahlerForm n Δ.complement}
    {p : X} {χ₁ χ₂ : SNCChart n X ι Δ.components p} {C : ℝ}
    (hC : 1 ≤ C) (hcomp : SNCConeComparableIn Δ angle ω₀ χ₁ C)
    {K : ℝ} (_hK : 1 ≤ K) (hbwd : WeightedSNCBound angle χ₂ χ₁ K) :
    ∃ (s : Set X) (hs : IsOpen s) (hps : p ∈ s),
      SNCConeComparableIn Δ angle ω₀ (χ₂.restrOpen s hs hps) (C * K) := by
  set Φ : E n → E n := sncChartTrans χ₂ χ₁ with hΦ_def
  have htrans : ∀ᶠ ζ in 𝓝 (χ₂.coord p),
      ζ ∈ χ₂.coord.target ∧ χ₂.coord.symm ζ ∈ χ₁.coord.source :=
    HolChart.eventually_transition χ₂.toHolChart χ₁.toHolChart χ₂.center_mem χ₁.center_mem
  have hbwd' : ∀ᶠ ζ in 𝓝 (χ₂.coord p),
      ζ ∈ χ₂.coord.target → χ₂.coord.symm ζ ∈ χ₁.coord.source → χ₂.Away ζ → ∀ v : E n,
        K⁻¹ * modelConeQuadratic (χ₂.localWeights angle) ζ v ≤
            modelConeQuadratic (χ₁.localWeights angle) (Φ ζ) (fderiv ℂ Φ ζ v) ∧
          modelConeQuadratic (χ₁.localWeights angle) (Φ ζ) (fderiv ℂ Φ ζ v) ≤
            K * modelConeQuadratic (χ₂.localWeights angle) ζ v := by
    simpa only [WeightedSNCBound, hΦ_def] using hbwd
  obtain ⟨V, hVsub, hVopen, hζ₀V⟩ := mem_nhds_iff.mp (htrans.and hbwd')
  refine ⟨χ₂.coord.source ∩ χ₂.coord ⁻¹' V,
    χ₂.coord.continuousOn.isOpen_inter_preimage χ₂.coord.open_source hVopen,
    ⟨χ₂.center_mem, hζ₀V⟩, ?_⟩
  intro ζ hζ haway v
  have hζV : ζ ∈ V := by
    have h := hζ.2.2
    rwa [Set.mem_preimage, χ₂.coord.right_inv hζ.1] at h
  obtain ⟨⟨hζt, hsrc⟩, hgood⟩ := hVsub hζV
  have hgood' := hgood hζt hsrc haway
  set z : E n := χ₁.coord (χ₂.coord.symm ζ) with hz_def
  have hzt : z ∈ χ₁.coord.target := χ₁.coord.map_source hsrc
  have haway₁ : χ₁.Away z := (away_sncChartTrans hζt hsrc).mpr haway
  have hsame : χ₂.coord.symm ζ = χ₁.coord.symm z := by
    simp only [hz_def]
    exact (χ₁.coord.left_inv hsrc).symm
  have hrestr : metricQuadraticInSNCChart Δ ω₀ (χ₂.restrOpen
        (χ₂.coord.source ∩ χ₂.coord ⁻¹' V)
        (χ₂.coord.continuousOn.isOpen_inter_preimage χ₂.coord.open_source hVopen)
        ⟨χ₂.center_mem, hζ₀V⟩) ζ hζ haway v =
      metricQuadraticInSNCChart Δ ω₀ χ₂ ζ hζt haway v :=
    metricQuadraticInSNCChart_restrOpen (χ := χ₂) _ _ _ hζ haway v
  have hchange := metricQuadraticInSNCChart_change (Δ := Δ) (ω₀ := ω₀)
    (χ₁ := χ₂) (χ₂ := χ₁) hζt haway hzt haway₁ hsame v
  obtain ⟨hlo, hhi⟩ := hcomp z hzt haway₁ (fderiv ℂ (sncChartTrans χ₂ χ₁) ζ v)
  obtain ⟨hKlo, hKhi⟩ := hgood' v
  have hKlo' : K⁻¹ * modelConeQuadratic (χ₂.localWeights angle) ζ v ≤
      modelConeQuadratic (χ₁.localWeights angle) z
        (fderiv ℂ (sncChartTrans χ₂ χ₁) ζ v) := by
    simpa only [hΦ_def, hz_def, sncChartTrans] using hKlo
  have hKhi' : modelConeQuadratic (χ₁.localWeights angle) z
        (fderiv ℂ (sncChartTrans χ₂ χ₁) ζ v) ≤
      K * modelConeQuadratic (χ₂.localWeights angle) ζ v := by
    simpa only [hΦ_def, hz_def, sncChartTrans] using hKhi
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  rw [hrestr]
  rw [show metricQuadraticInSNCChart Δ ω₀ χ₂ ζ hζt haway v =
      metricQuadraticInSNCChart Δ ω₀ χ₁ z hzt haway₁
        (fderiv ℂ (sncChartTrans χ₂ χ₁) ζ v) from hchange]
  constructor
  · calc (C * K)⁻¹ * modelConeQuadratic (χ₂.localWeights angle) ζ v
        = C⁻¹ * (K⁻¹ * modelConeQuadratic (χ₂.localWeights angle) ζ v) := by
          rw [mul_inv]; ring
      _ ≤ C⁻¹ * modelConeQuadratic (χ₁.localWeights angle) z
            (fderiv ℂ (sncChartTrans χ₂ χ₁) ζ v) :=
          mul_le_mul_of_nonneg_left hKlo' (inv_nonneg.mpr hC0.le)
      _ ≤ metricQuadraticInSNCChart Δ ω₀ χ₁ z hzt haway₁
            (fderiv ℂ (sncChartTrans χ₂ χ₁) ζ v) := hlo
  · calc metricQuadraticInSNCChart Δ ω₀ χ₁ z hzt haway₁
          (fderiv ℂ (sncChartTrans χ₂ χ₁) ζ v)
        ≤ C * modelConeQuadratic (χ₁.localWeights angle) z
            (fderiv ℂ (sncChartTrans χ₂ χ₁) ζ v) := hhi
      _ ≤ C * (K * modelConeQuadratic (χ₂.localWeights angle) ζ v) :=
          mul_le_mul_of_nonneg_left hKhi' hC0.le
      _ = C * K * modelConeQuadratic (χ₂.localWeights angle) ζ v := by ring

/-- **Transport of `SNCConeComparableIn` along an SNC cone-admissible change.** -/
theorem SNCConeComparableIn.exists_restrOpen_of_sncAdmissibleChange
    [IsManifold 𝓘(ℂ, E n) ω X]
    {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle} {ω₀ : KahlerForm n Δ.complement}
    {p : X} {χ₁ χ₂ : SNCChart n X ι Δ.components p} {C : ℝ}
    (hC : 1 ≤ C) (hcomp : SNCConeComparableIn Δ angle ω₀ χ₁ C)
    (hAdm : SNCAdmissibleChange Δ angle χ₁ χ₂) :
    ∃ (s : Set X) (hs : IsOpen s) (hps : p ∈ s) (C' : ℝ), 1 ≤ C' ∧
      SNCConeComparableIn Δ angle ω₀ (χ₂.restrOpen s hs hps) C' := by
  obtain ⟨K, hK, -, hbwd⟩ := hAdm
  obtain ⟨s, hs, hps, hcomp'⟩ :=
    SNCConeComparableIn.exists_restrOpen_of_weightedSNCBound (Δ := Δ) (angle := angle)
      (ω₀ := ω₀) (p := p) hC hcomp hK hbwd
  exact ⟨s, hs, hps, C * K, one_le_mul_of_one_le_of_one_le hC hK, hcomp'⟩


/-! ### All SNC chart changes are admissible when all angles are `≤ 1` -/

theorem weightedSNCBound_of_le_one [IsManifold 𝓘(ℂ, E n) ω X]
    {angle : ι → ConeAngle} (hangle : ∀ i, (angle i).beta ≤ 1) {p : X}
    (χ₁ χ₂ : SNCChart n X ι components p) :
    ∃ K : ℝ, 1 ≤ K ∧ WeightedSNCBound angle χ₁ χ₂ K := by
  set ζ₀ : E n := χ₁.coord p with hζ₀_def
  set Φ : E n → E n := sncChartTrans χ₁ χ₂ with hΦ_def
  set Φ' : E n → E n := sncChartTrans χ₂ χ₁ with hΦ'_def
  have hΦζ₀ : Φ ζ₀ = χ₂.coord p :=
    HolChart.transition_apply_center χ₁.toHolChart χ₂.toHolChart χ₁.center_mem
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hΦ : ContDiffAt ℂ 2 Φ ζ₀ :=
    (HolChart.contDiffAt_transition_center χ₁.toHolChart χ₂.toHolChart χ₁.center_mem
      χ₂.center_mem).of_le h2
  have hΦ' : ContDiffAt ℂ 2 Φ' (Φ ζ₀) := by
    rw [hΦζ₀]
    exact (HolChart.contDiffAt_transition_center χ₂.toHolChart χ₁.toHolChart
      χ₂.center_mem χ₁.center_mem).of_le h2
  have hinv : ∀ᶠ ζ in 𝓝 ζ₀, Φ' (Φ ζ) = ζ :=
    HolChart.eventually_transition_left_inv χ₁.toHolChart χ₂.toHolChart
      χ₁.center_mem χ₂.center_mem
  have hinv' : ∀ᶠ z in 𝓝 (Φ ζ₀), Φ (Φ' z) = z := by
    rw [hΦζ₀]
    exact HolChart.eventually_transition_left_inv χ₂.toHolChart χ₁.toHolChart
      χ₂.center_mem χ₁.center_mem
  have hmatch : WeightsMatch (χ₂.localWeights angle) (χ₁.localWeights angle) Φ Φ' ζ₀ :=
    SNCChart.weightsMatch χ₁ χ₂ angle
  have hmatch' : WeightsMatch (χ₁.localWeights angle) (χ₂.localWeights angle) Φ' Φ (Φ ζ₀) := by
    rw [hΦζ₀]
    exact SNCChart.weightsMatch χ₂ χ₁ angle
  obtain ⟨K, hK1, hcmp⟩ := exists_weighted_model_comparison
    (χ₂.localWeights_le_one hangle) (χ₁.localWeights_le_one hangle)
    hΦ hΦ' hinv hinv' hmatch hmatch'
  refine ⟨K, hK1, ?_⟩
  unfold WeightedSNCBound
  filter_upwards [hcmp] with ζ hgood hzt hsrc hzA v
  have hdom : ζ ∈ modelDomain (χ₁.localWeights angle) :=
    (χ₁.mem_modelDomain_localWeights angle).mpr hzA
  obtain ⟨-, hK⟩ := hgood hdom
  exact hK v

theorem sncAdmissibleChange_of_le_one [IsManifold 𝓘(ℂ, E n) ω X]
    {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle}
    (hangle : ∀ i, (angle i).beta ≤ 1) {p : X}
    (χ₁ χ₂ : SNCChart n X ι Δ.components p) :
    SNCAdmissibleChange Δ angle χ₁ χ₂ := by
  obtain ⟨K₁, hK₁, hfwd⟩ :=
    weightedSNCBound_of_le_one (components := Δ.components) hangle χ₁ χ₂
  obtain ⟨K₂, hK₂, hbwd⟩ :=
    weightedSNCBound_of_le_one (components := Δ.components) hangle χ₂ χ₁
  refine ⟨max K₁ K₂, le_trans hK₁ (le_max_left _ _), ?_, ?_⟩
  · exact hfwd.mono (lt_of_lt_of_le zero_lt_one hK₁) (le_max_left _ _)
  · exact hbwd.mono (lt_of_lt_of_le zero_lt_one hK₂) (le_max_right _ _)

/-- **Milestone 6 at the chart level through admissible changes.** -/
theorem SNCConeComparableIn.exists_restrOpen_of_le_one_via_admissible
    [IsManifold 𝓘(ℂ, E n) ω X]
    {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle} {ω₀ : KahlerForm n Δ.complement}
    {p : X} {χ₁ χ₂ : SNCChart n X ι Δ.components p} {C : ℝ}
    (hangle : ∀ i, (angle i).beta ≤ 1) (hC : 1 ≤ C)
    (hcomp : SNCConeComparableIn Δ angle ω₀ χ₁ C) :
    ∃ (s : Set X) (hs : IsOpen s) (hps : p ∈ s) (C' : ℝ), 1 ≤ C' ∧
      SNCConeComparableIn Δ angle ω₀ (χ₂.restrOpen s hs hps) C' :=
  SNCConeComparableIn.exists_restrOpen_of_sncAdmissibleChange hC hcomp
    (sncAdmissibleChange_of_le_one hangle χ₁ χ₂)

/-- **Milestone 6 recovered through SNC-admissible chart changes.** For angles `0 < β_i ≤ 1`, the
SNC quasi-isometric cone condition holds in every SNC chart at `p` (after shrinking), as a
consequence of `sncAdmissibleChange_of_le_one` and
`SNCConeComparableIn.exists_restrOpen_of_sncAdmissibleChange`. -/
theorem IsQuasiIsometricSNCCone.forall_chart_of_le_one_via_admissible
    [IsManifold 𝓘(ℂ, E n) ω X]
    {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle} {ω₀ : KahlerForm n Δ.complement}
    (hangle : ∀ i, (angle i).beta ≤ 1) (h : IsQuasiIsometricSNCCone Δ angle ω₀)
    {p : X} (hp : p ∈ Δ.support) (χ : SNCChart n X ι Δ.components p) :
    ∃ (s : Set X) (hs : IsOpen s) (hps : p ∈ s) (C : ℝ), 1 ≤ C ∧
      SNCConeComparableIn Δ angle ω₀ (χ.restrOpen s hs hps) C := by
  obtain ⟨χ₁, C, hC, hcomp⟩ := h p hp
  exact SNCConeComparableIn.exists_restrOpen_of_sncAdmissibleChange hC hcomp
    (sncAdmissibleChange_of_le_one hangle χ₁ χ)

/-! ### Reduction to the smooth-divisor case -/

section SmoothReduction

variable [NeZero n] {D : SmoothDivisor n X}

theorem weightedSNCBound_toSNC_iff {β : ConeAngle} {p : X}
    (χ₁ χ₂ : SNCChart n X Unit D.toSNC.components p) (hk₁ : χ₁.k = 1) (hk₂ : χ₂.k = 1)
    (K : ℝ) :
    WeightedSNCBound (components := D.toSNC.components) (fun _ : Unit => β) χ₁ χ₂ K ↔
      WeightedConeBound β (χ₁.toDivisorChartOfSmooth hk₁)
        (χ₂.toDivisorChartOfSmooth hk₂) K := by
  unfold WeightedSNCBound WeightedConeBound
  constructor
  · intro h
    filter_upwards [h] with z hz hzt hsrc hz0 v
    have hA : χ₁.Away z := (away_iff_of_k_eq_one χ₁ hk₁).mpr hz0
    have hb := hz hzt hsrc hA v
    rw [localWeights_eq_singleConeWeights χ₁ hk₁ β,
      localWeights_eq_singleConeWeights χ₂ hk₂ β] at hb
    exact hb
  · intro h
    filter_upwards [h] with z hz hzt hsrc hA v
    have hz0 : z 0 ≠ 0 := (away_iff_of_k_eq_one χ₁ hk₁).mp hA
    have hb := hz hzt hsrc hz0 v
    rw [localWeights_eq_singleConeWeights χ₁ hk₁ β,
      localWeights_eq_singleConeWeights χ₂ hk₂ β]
    exact hb

/-- **Reduction to the smooth case:** for a smooth divisor `D`, the SNC cone-admissible change
relation for the one-label SNC divisor `D.toSNC` and charts with a single active component
coincides with the smooth `ConeAdmissibleChange` relation. -/
theorem sncAdmissibleChange_toSNC_iff {β : ConeAngle} {p : X}
    (χ₁ χ₂ : SNCChart n X Unit D.toSNC.components p) (hk₁ : χ₁.k = 1) (hk₂ : χ₂.k = 1) :
    SNCAdmissibleChange D.toSNC (fun _ : Unit => β) χ₁ χ₂ ↔
      ConeAdmissibleChange D β (χ₁.toDivisorChartOfSmooth hk₁)
        (χ₂.toDivisorChartOfSmooth hk₂) := by
  unfold SNCAdmissibleChange ConeAdmissibleChange
  constructor
  · rintro ⟨K, hK, hf, hb⟩
    exact ⟨K, hK, (weightedSNCBound_toSNC_iff χ₁ χ₂ hk₁ hk₂ K).mp hf,
      (weightedSNCBound_toSNC_iff χ₂ χ₁ hk₂ hk₁ K).mp hb⟩
  · rintro ⟨K, hK, hf, hb⟩
    exact ⟨K, hK, (weightedSNCBound_toSNC_iff χ₁ χ₂ hk₁ hk₂ K).mpr hf,
      (weightedSNCBound_toSNC_iff χ₂ χ₁ hk₂ hk₁ K).mpr hb⟩


/-- **The shear is not an SNC-admissible change for `β > 1`.** This is the SNC counterpart of
`ConicalKahler.not_coneAdmissibleChange_shear`, obtained through `sncAdmissibleChange_toSNC_iff`;
the two SNC charts are the one-label SNC charts of the adapted charts of `coordHyperplane 2`. -/
theorem not_sncAdmissibleChange_shear {β : ConeAngle} (hβ : 1 < β.beta) {p : E 2}
    (hp : p 0 = 0) :
    ¬ SNCAdmissibleChange (coordHyperplane 2).toSNC (fun _ : Unit => β)
        (coordHyperplaneChart 2 p).toSNCChart (shearChart p).toSNCChart := by
  intro h
  have hk₁ : ((coordHyperplaneChart 2 p).toSNCChart).k = 1 := rfl
  have hk₂ : ((shearChart p).toSNCChart).k = 1 := rfl
  have h' := (sncAdmissibleChange_toSNC_iff (p := p) _ _ hk₁ hk₂).mp h
  exact not_coneAdmissibleChange_shear hβ hp h'

end SmoothReduction


/-! ### SNC cone condition on open subsets and restriction -/

section RestrictionOnOpen

variable [IsManifold 𝓘(ℂ, E n) ω X]
variable {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle}

/-- The Hermitian quadratic form of a Kähler form `ω₀` on an open subset `U ⊆ Δ.complement` in
an SNC chart `χ` at `p`, evaluated at a chart point `z` off the active hyperplanes and lying over
a point of `U`. -/
noncomputable def metricQuadraticInOpenSNCChart
    (U : TopologicalSpace.Opens Δ.complement) (ω₀ : KahlerForm n U) {p : X}
    (χ : SNCChart n X ι Δ.components p) (z : E n) (hz : z ∈ χ.coord.target)
    (haway : χ.Away z) (hmem : (χ.symmComplement hz haway : Δ.complement) ∈ U)
    (v : E n) : ℝ :=
  ((ω₀ ⟨χ.symmComplement hz haway, hmem⟩).compContinuousLinearMap
      (fderiv ℝ (χ.toHolChart.toChartAt (χ.coord.symm z)) z)) ![v, Complex.I • v] / 2

/-- The SNC cone comparison `C⁻¹ q_model ≤ q^χ ≤ C q_model` for a Kähler form on an open subset
`U ⊆ Δ.complement`, only at chart points that actually lie in `U`. -/
def SNCConeComparableInOn (Δ : SNCDivisor n X ι) (angle : ι → ConeAngle)
    (U : TopologicalSpace.Opens Δ.complement) (ω₀ : KahlerForm n U) {p : X}
    (χ : SNCChart n X ι Δ.components p) (C : ℝ) : Prop :=
  ∀ (z : E n) (hz : z ∈ χ.coord.target) (haway : χ.Away z)
    (hmem : (χ.symmComplement hz haway : Δ.complement) ∈ U) (v : E n),
    C⁻¹ * modelConeQuadratic (χ.localWeights angle) z v ≤
        metricQuadraticInOpenSNCChart U ω₀ χ z hz haway hmem v ∧
      metricQuadraticInOpenSNCChart U ω₀ χ z hz haway hmem v ≤
        C * modelConeQuadratic (χ.localWeights angle) z v

/-- The quasi-isometric SNC cone condition for a Kähler form on an open subset of
`Δ.complement`. -/
def IsSNCConeAlongOn (Δ : SNCDivisor n X ι) (angle : ι → ConeAngle)
    (U : TopologicalSpace.Opens Δ.complement) (ω₀ : KahlerForm n U) : Prop :=
  ∀ p : X, p ∈ Δ.support →
    ∃ (χ : SNCChart n X ι Δ.components p) (C : ℝ), 1 ≤ C ∧
      SNCConeComparableInOn Δ angle U ω₀ χ C

/-- `IsSNCConeAlongOn` is an alias for `IsQuasiIsometricSNCConeOn`. -/
abbrev IsQuasiIsometricSNCConeOn (Δ : SNCDivisor n X ι) (angle : ι → ConeAngle)
    (U : TopologicalSpace.Opens Δ.complement) (ω₀ : KahlerForm n U) : Prop :=
  IsSNCConeAlongOn Δ angle U ω₀

theorem SNCConeComparableInOn.mono {U : TopologicalSpace.Opens Δ.complement}
    {ω₀ : KahlerForm n U} {p : X} {χ : SNCChart n X ι Δ.components p} {C : ℝ}
    (h : SNCConeComparableInOn Δ angle U ω₀ χ C) (hC : 0 < C) {C' : ℝ} (hCC' : C ≤ C') :
    SNCConeComparableInOn Δ angle U ω₀ χ C' := by
  intro z hz haway hmem v
  obtain ⟨h1, h2⟩ := h z hz haway hmem v
  have hq := modelConeQuadratic_nonneg (χ.localWeights angle) z v
  have hinv : C'⁻¹ ≤ C⁻¹ := inv_anti₀ hC hCC'
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hinv hq) h1,
    le_trans h2 (mul_le_mul_of_nonneg_right hCC' hq)⟩

theorem SNCConeComparableInOn.restrOpen {U : TopologicalSpace.Opens Δ.complement}
    {ω₀ : KahlerForm n U} {p : X} {χ : SNCChart n X ι Δ.components p} {C : ℝ}
    (h : SNCConeComparableInOn Δ angle U ω₀ χ C) (s : Set X) (hs : IsOpen s) (hp : p ∈ s) :
    SNCConeComparableInOn Δ angle U ω₀ (χ.restrOpen s hs hp) C := by
  intro z hz haway hmem v
  have hz0 : z ∈ χ.coord.target := χ.restrOpen_target_subset s hs hp hz
  have hmem' : (χ.symmComplement hz0 haway : Δ.complement) ∈ U := by
    exact hmem
  have hq : metricQuadraticInOpenSNCChart U ω₀ (χ.restrOpen s hs hp) z hz haway hmem v =
      metricQuadraticInOpenSNCChart U ω₀ χ z hz0 haway hmem' v := rfl
  rw [hq]
  exact h z hz0 haway hmem' v

/-- Charts witnessing `IsSNCConeAlongOn` can be chosen inside any prescribed open neighbourhood. -/
theorem IsSNCConeAlongOn.exists_chart_subset
    {U : TopologicalSpace.Opens Δ.complement} {ω₀ : KahlerForm n U}
    (h : IsSNCConeAlongOn Δ angle U ω₀) {p : X} (hp : p ∈ Δ.support)
    (s : Set X) (hs : IsOpen s) (hps : p ∈ s) :
    ∃ (χ : SNCChart n X ι Δ.components p) (C : ℝ), 1 ≤ C ∧ χ.coord.source ⊆ s ∧
      SNCConeComparableInOn Δ angle U ω₀ χ C := by
  obtain ⟨χ, C, hC, hcomp⟩ := h p hp
  exact ⟨χ.restrOpen s hs hps, C, hC,
    by rw [sncChart_restrOpen_source]; exact Set.inter_subset_right,
    SNCConeComparableInOn.restrOpen hcomp s hs hps⟩

section FormRestriction

/-- For the restricted form, the open-SNC-chart quadratic form is the original SNC-chart
quadratic form. -/
theorem metricQuadraticInOpenSNCChart_restrictOpen
    (U : TopologicalSpace.Opens Δ.complement) (ω₀ : KahlerForm n Δ.complement) {p : X}
    (χ : SNCChart n X ι Δ.components p) (z : E n) (hz : z ∈ χ.coord.target)
    (haway : χ.Away z) (hmem : (χ.symmComplement hz haway : Δ.complement) ∈ U) (v : E n) :
    metricQuadraticInOpenSNCChart U (ConeRestriction.kahlerRestrictOpen ω₀ U)
        χ z hz haway hmem v =
      metricQuadraticInSNCChart Δ ω₀ χ z hz haway v :=
  rfl

/-- Restriction of an SNC cone comparison in a fixed SNC chart. -/
theorem SNCConeComparableIn.restrictOpenOn
    {ω₀ : KahlerForm n Δ.complement} {p : X} {χ : SNCChart n X ι Δ.components p} {C : ℝ}
    (h : SNCConeComparableIn Δ angle ω₀ χ C) (U : TopologicalSpace.Opens Δ.complement) :
    SNCConeComparableInOn Δ angle U (ConeRestriction.kahlerRestrictOpen ω₀ U) χ C := by
  intro z hz haway hmem v
  rw [metricQuadraticInOpenSNCChart_restrictOpen]
  exact h z hz haway v

/-- **Restriction of the SNC cone condition:** if `ω₀` is quasi-isometrically SNC-conical along
`Δ`, then its restriction to any open subset of `Δ.complement` satisfies the open-subset SNC cone
condition. -/
theorem IsSNCConeAlong.restrictOpenOn
    {ω₀ : KahlerForm n Δ.complement} (h : IsSNCConeAlong Δ angle ω₀)
    (U : TopologicalSpace.Opens Δ.complement) :
    IsSNCConeAlongOn Δ angle U (ConeRestriction.kahlerRestrictOpen ω₀ U) := by
  intro p hp
  obtain ⟨χ, C, hC, hcomp⟩ := h p hp
  exact ⟨χ, C, hC, SNCConeComparableIn.restrictOpenOn hcomp U⟩

/-- An SNC-conical Kähler form on an open subset of `Δ.complement`. -/
structure SNCConeKahlerFormOn (Δ : SNCDivisor n X ι) (angle : ι → ConeAngle)
    (U : TopologicalSpace.Opens Δ.complement) where
  form : KahlerForm n U
  cone_condition : IsSNCConeAlongOn Δ angle U form

namespace SNCConeKahlerFormOn

/-- `Ric(ω) = λ ω` on an open part of `Δ.complement`. -/
def IsKahlerEinstein {Δ : SNCDivisor n X ι} {angle : ι → ConeAngle}
    {U : TopologicalSpace.Opens Δ.complement} (g : SNCConeKahlerFormOn Δ angle U) (lam : ℝ) :
    Prop :=
  ConeRestriction.IsKahlerEinsteinForm g.form lam

end SNCConeKahlerFormOn

/-- Restriction of an SNC-conical Kähler form to an open subset of `Δ.complement`. -/
noncomputable def sncConeKahlerFormRestrictOpen (g : SNCConeKahlerForm Δ angle)
    (U : TopologicalSpace.Opens Δ.complement) : SNCConeKahlerFormOn Δ angle U where
  form := ConeRestriction.kahlerRestrictOpen g.form U
  cone_condition := IsSNCConeAlong.restrictOpenOn g.cone_condition U

/-- **Kähler–Einstein restriction for SNC conical forms:** if an SNC-conical Kähler form
satisfies `Ric(ω) = λ ω` on `Δ.complement`, then its restriction to every open subset satisfies
the same equation. -/
theorem sncConeKahlerFormRestrictOpen_isKahlerEinstein
    {g : SNCConeKahlerForm Δ angle} {lam : ℝ} (h : g.IsKahlerEinstein lam)
    (U : TopologicalSpace.Opens Δ.complement) :
    (sncConeKahlerFormRestrictOpen g U).IsKahlerEinstein lam := by
  unfold SNCConeKahlerForm.IsKahlerEinstein at h
  unfold SNCConeKahlerFormOn.IsKahlerEinstein sncConeKahlerFormRestrictOpen
    ConeRestriction.IsKahlerEinsteinForm
  dsimp only
  rw [ConeRestriction.ricciForm_restrictOpen_sw6, h]
  rfl

/-- The standard coordinate SNC conical Kähler form restricts to a Kähler–Einstein form with
`λ = 0` on every open subset of its complement. -/
theorem standardSNCConeKahlerForm_restrictOpen_isKahlerEinstein {k : ℕ} (hk : k ≤ n)
    (angle : Fin k → ConeAngle) (U : TopologicalSpace.Opens (coordSNC n k hk).complement) :
    (sncConeKahlerFormRestrictOpen (standardSNCConeKahlerForm hk angle) U).IsKahlerEinstein 0 :=
  sncConeKahlerFormRestrictOpen_isKahlerEinstein
    (standardSNCConeKahlerForm_isKahlerEinstein hk angle) U

/-- The coordinate SNC model satisfies the open-subset SNC cone condition on every open subset
of its complement. -/
theorem modelOnCoordSNC_isSNCConeAlongOn {k : ℕ} (hk : k ≤ n)
    (angle : Fin k → ConeAngle) (U : TopologicalSpace.Opens (coordSNC n k hk).complement) :
    IsSNCConeAlongOn (coordSNC n k hk) angle U
      (ConeRestriction.kahlerRestrictOpen (modelOnCoordSNC hk angle) U) :=
  IsSNCConeAlong.restrictOpenOn (modelOnCoordSNC_isSNCConeAlong hk angle) U

end FormRestriction

end RestrictionOnOpen

end ConicalKahler.ConeSNCAdmissibleChange
