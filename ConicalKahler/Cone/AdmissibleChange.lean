module

public import ConicalKahler.Cone.ChartInvariance
public import ConicalKahler.Cone.AngleRestriction

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Cone-admissible changes of adapted charts for cone angles `β > 1`

For a smooth divisor `D` in a complex manifold `X` and a single cone angle `β > 0`, an adapted
chart at `p ∈ D` gives coordinates `χ : X ⇢ ℂⁿ` with `D = {χ₀ = 0}`.  The quasi-isometric cone
condition `ConeComparableIn D β ω₀ χ C` compares the metric quadratic form `q^χ_{ω₀}` with the
model quadratic form `q_model` of the cone angle `β` in the coordinates of `χ`.

Two adapted charts `χ₁, χ₂` at the same point `p` are related by the holomorphic transition
`Φ = χ₂ ∘ χ₁⁻¹`.  Calling the change **cone-admissible** means that the transition has locally
bounded weighted derivative and bounded weighted inverse derivative for the model cone quadratic
form: near the centre `χ₁ p` there is `K ≥ 1` with

  `K⁻¹ q_model(z; v) ≤ q_model(Φ z; DΦ(z) v) ≤ K q_model(z; v)`

for all `z` off `{z₀ = 0}` and all vectors `v`, and the same condition for `Φ⁻¹` near `χ₂ p`.
This is the interface anticipated by the specification §4.1 for the range `β > 1`, where
arbitrary adapted chart changes fail to preserve the cone condition
(`ConicalKahler.not_coneComparableIn_shear`).

The file proves:

* `ConeAdmissibleChange`: the symmetric interface (bounded weighted Jacobian and inverse).
* `coneAdmissibleChange_refl`, `coneAdmissibleChange_symm`, `coneAdmissibleChange_trans`:
  it is an equivalence relation on adapted charts at `p`.
* `coneAdmissibleChange_restrOpen_left`, `coneAdmissibleChange_restrOpen_right`: restriction
  closure under shrinking either chart.
* `ConeComparableIn.exists_restrOpen_of_coneAdmissibleChange`: invariance of
  `ConeComparableIn` along an admissible change (after shrinking the target chart).
* `coneAdmissibleChange_of_le_one`: for `β ≤ 1` every two adapted charts at `p ∈ D` are
  cone-admissibly related (using `exists_model_comparison`), hence the invariance theorem of
  Milestone 6 is recovered (`IsQuasiIsometricCone.forall_chart_of_le_one_via_admissible`).
* `not_coneAdmissibleChange_shear`: for `β > 1` the shear `(z₀,z₁) ↦ (z₀,z₁+z₀)` is not an
  admissible change, complementing `ConicalKahler.not_coneComparableIn_shear`.

This module treats the smooth-divisor case; SNC chart changes are not developed here.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open Set Filter

namespace ConicalKahler

open ConicalKahler

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [ChartedSpace (E n) X]
  [IsManifold 𝓘(ℂ, E n) ω X]
  {D : SmoothDivisor n X} {β : ConeAngle} {p : X}

/-! ### Transition maps between adapted charts -/

/-- The transition `χ₂ ∘ χ₁⁻¹` between the coordinates of two adapted charts. -/
noncomputable def chartTrans (χ₁ χ₂ : DivisorChart n X D.carrier p) : E n → E n :=
  fun z => χ₂.coord (χ₁.coord.symm z)

/-- One-direction weighted bound: the transition `chartTrans χ₁ χ₂` has bounded weighted
derivative near `χ₁.coord p`, with respect to the model cone quadratic form of angle `β`. -/
def WeightedConeBound (β : ConeAngle) {p : X} (χ₁ χ₂ : DivisorChart n X D.carrier p) (K : ℝ) :
    Prop :=
  ∀ᶠ z in 𝓝 (χ₁.coord p),
    z ∈ χ₁.coord.target → χ₁.coord.symm z ∈ χ₂.coord.source → z 0 ≠ 0 →
      ∀ v : E n,
        K⁻¹ * modelConeQuadratic (singleConeWeights β) z v ≤
            modelConeQuadratic (singleConeWeights β) (chartTrans χ₁ χ₂ z)
              (fderiv ℂ (chartTrans χ₁ χ₂) z v) ∧
          modelConeQuadratic (singleConeWeights β) (chartTrans χ₁ χ₂ z)
              (fderiv ℂ (chartTrans χ₁ χ₂) z v) ≤
            K * modelConeQuadratic (singleConeWeights β) z v

/-- **Cone-admissible change of adapted charts at `p`**: the transition `χ₂ ∘ χ₁⁻¹` and its
inverse `χ₁ ∘ χ₂⁻¹` both have locally bounded weighted derivative for the model cone quadratic
form of angle `β`, with a common constant `K ≥ 1`. -/
def ConeAdmissibleChange (D : SmoothDivisor n X) (β : ConeAngle) {p : X}
    (χ₁ χ₂ : DivisorChart n X D.carrier p) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ WeightedConeBound β χ₁ χ₂ K ∧ WeightedConeBound β χ₂ χ₁ K

theorem coneAdmissibleChange_iff {p : X} (χ₁ χ₂ : DivisorChart n X D.carrier p) :
    ConeAdmissibleChange D β χ₁ χ₂ ↔
      ∃ K : ℝ, 1 ≤ K ∧ WeightedConeBound β χ₁ χ₂ K ∧ WeightedConeBound β χ₂ χ₁ K :=
  Iff.rfl

/-! ### Basic properties of the one-direction bound -/

theorem WeightedConeBound.mono {p : X} {χ₁ χ₂ : DivisorChart n X D.carrier p} {K K' : ℝ}
    (h : WeightedConeBound β χ₁ χ₂ K) (hK : 0 < K) (hKK' : K ≤ K') :
    WeightedConeBound β χ₁ χ₂ K' := by
  unfold WeightedConeBound at h ⊢
  filter_upwards [h] with z hz hzt hsrc hz0 v
  obtain ⟨h1, h2⟩ := hz hzt hsrc hz0 v
  have hq := modelConeQuadratic_nonneg (singleConeWeights β) z v
  have hinv : K'⁻¹ ≤ K⁻¹ := inv_anti₀ hK hKK'
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hinv hq) h1,
    le_trans h2 (mul_le_mul_of_nonneg_right hKK' hq)⟩

/-- The transition of a chart with itself is the identity near the centre. -/
theorem chartTrans_self_eventually {p : X} (χ : DivisorChart n X D.carrier p) :
    chartTrans χ χ =ᶠ[𝓝 (χ.coord p)] id := by
  filter_upwards [χ.coord.open_target.mem_nhds (χ.coord.map_source χ.center_mem)] with z hz
  exact χ.coord.right_inv hz

theorem weightedConeBound_refl {p : X} (χ : DivisorChart n X D.carrier p) :
    WeightedConeBound β χ χ 1 := by
  unfold WeightedConeBound
  filter_upwards [χ.coord.open_target.mem_nhds (χ.coord.map_source χ.center_mem)] with z hz hzt _ _ v
  have hfun : chartTrans χ χ =ᶠ[𝓝 z] id := by
    filter_upwards [χ.coord.open_target.mem_nhds hz] with w hw
    exact χ.coord.right_inv hw
  have hfd : fderiv ℂ (chartTrans χ χ) z = ContinuousLinearMap.id ℂ (E n) := by
    rw [hfun.fderiv_eq, fderiv_id]
  have hval : chartTrans χ χ z = z := χ.coord.right_inv hz
  rw [hval, hfd, ContinuousLinearMap.id_apply]
  simp

/-! ### Composition of transitions -/

/-- The transition composition identity near a point where the two intermediate chart domains
overlap. -/
theorem chartTrans_eventually_comp {p : X} (χ₁ χ₂ χ₃ : DivisorChart n X D.carrier p)
    {z : E n} (hz₁ : z ∈ χ₁.coord.target) (h₂ : χ₁.coord.symm z ∈ χ₂.coord.source) :
    chartTrans χ₁ χ₃ =ᶠ[𝓝 z] chartTrans χ₂ χ₃ ∘ chartTrans χ₁ χ₂ := by
  filter_upwards [χ₁.coord.open_target.mem_nhds hz₁,
    (χ₁.coord.continuousAt_symm hz₁).preimage_mem_nhds (χ₂.coord.open_source.mem_nhds h₂)]
    with w hwt hsrc
  simp only [Function.comp_apply, chartTrans]
  rw [χ₂.coord.left_inv hsrc]

theorem fderiv_chartTrans_comp {p : X} (χ₁ χ₂ χ₃ : DivisorChart n X D.carrier p)
    {z : E n} (hz₁ : z ∈ χ₁.coord.target) (h₂ : χ₁.coord.symm z ∈ χ₂.coord.source)
    (h₃ : χ₁.coord.symm z ∈ χ₃.coord.source) :
    fderiv ℂ (chartTrans χ₁ χ₃) z =
      (fderiv ℂ (chartTrans χ₂ χ₃) (chartTrans χ₁ χ₂ z)).comp
        (fderiv ℂ (chartTrans χ₁ χ₂) z) := by
  have heq := chartTrans_eventually_comp χ₁ χ₂ χ₃ hz₁ h₂
  have hdiff₁ : DifferentiableAt ℂ (chartTrans χ₁ χ₂) z :=
    ((HolChart.contDiffAt_transition χ₁.toHolChart χ₂.toHolChart hz₁ h₂).differentiableAt
      (by simp))
  have hw₂ : chartTrans χ₁ χ₂ z ∈ χ₂.coord.target := χ₂.coord.map_source h₂
  have hsrc' : χ₂.coord.symm (chartTrans χ₁ χ₂ z) ∈ χ₃.coord.source := by
    simp only [chartTrans]
    rw [χ₂.coord.left_inv h₂]
    exact h₃
  have hdiff₂ : DifferentiableAt ℂ (chartTrans χ₂ χ₃) (chartTrans χ₁ χ₂ z) :=
    ((HolChart.contDiffAt_transition χ₂.toHolChart χ₃.toHolChart hw₂ hsrc').differentiableAt
      (by simp))
  calc fderiv ℂ (chartTrans χ₁ χ₃) z
      = fderiv ℂ (chartTrans χ₂ χ₃ ∘ chartTrans χ₁ χ₂) z := heq.fderiv_eq
    _ = (fderiv ℂ (chartTrans χ₂ χ₃) (chartTrans χ₁ χ₂ z)).comp
          (fderiv ℂ (chartTrans χ₁ χ₂) z) := fderiv_comp z hdiff₂ hdiff₁

/-- **Composition of one-direction weighted bounds.** If `χ₁ → χ₂` is bounded with constant
`K₁` and `χ₂ → χ₃` with constant `K₂`, then `χ₁ → χ₃` is bounded with constant `K₁ K₂`. -/
theorem WeightedConeBound.comp {p : X} {χ₁ χ₂ χ₃ : DivisorChart n X D.carrier p} {K₁ K₂ : ℝ}
    (h₁ : WeightedConeBound β χ₁ χ₂ K₁) (h₂ : WeightedConeBound β χ₂ χ₃ K₂)
    (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) :
    WeightedConeBound β χ₁ χ₃ (K₁ * K₂) := by
  unfold WeightedConeBound at h₁ h₂ ⊢
  have hcont : ContinuousAt (chartTrans χ₁ χ₂) (χ₁.coord p) :=
    (HolChart.contDiffAt_transition_center χ₁.toHolChart χ₂.toHolChart χ₁.center_mem
      χ₂.center_mem).continuousAt
  have hcenter : chartTrans χ₁ χ₂ (χ₁.coord p) = χ₂.coord p :=
    HolChart.transition_apply_center χ₁.toHolChart χ₂.toHolChart χ₁.center_mem
  have h₂' : ∀ᶠ w in 𝓝 (chartTrans χ₁ χ₂ (χ₁.coord p)),
      w ∈ χ₂.coord.target → χ₂.coord.symm w ∈ χ₃.coord.source → w 0 ≠ 0 →
        ∀ u : E n,
          K₂⁻¹ * modelConeQuadratic (singleConeWeights β) w u ≤
              modelConeQuadratic (singleConeWeights β) (chartTrans χ₂ χ₃ w)
                (fderiv ℂ (chartTrans χ₂ χ₃) w u) ∧
            modelConeQuadratic (singleConeWeights β) (chartTrans χ₂ χ₃ w)
                (fderiv ℂ (chartTrans χ₂ χ₃) w u) ≤
              K₂ * modelConeQuadratic (singleConeWeights β) w u := by
    rwa [hcenter]
  have h₂pull := hcont.preimage_mem_nhds h₂'
  have hev12 : ∀ᶠ z in 𝓝 (χ₁.coord p),
      z ∈ χ₁.coord.target ∧ χ₁.coord.symm z ∈ χ₂.coord.source :=
    HolChart.eventually_transition χ₁.toHolChart χ₂.toHolChart χ₁.center_mem χ₂.center_mem
  have hK₁pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁
  have hK₂pos : 0 < K₂ := lt_of_lt_of_le zero_lt_one hK₂
  filter_upwards [h₁, h₂pull, hev12] with z hz₁ hz₂ hz12 hzt hsrc₃ hz0 v
  have hsrc₂ : χ₁.coord.symm z ∈ χ₂.coord.source := hz12.2
  have hw_t : chartTrans χ₁ χ₂ z ∈ χ₂.coord.target := χ₂.coord.map_source hsrc₂
  have hw_src : χ₂.coord.symm (chartTrans χ₁ χ₂ z) ∈ χ₃.coord.source := by
    simp only [chartTrans]
    rw [χ₂.coord.left_inv hsrc₂]
    exact hsrc₃
  have hw0 : chartTrans χ₁ χ₂ z 0 ≠ 0 := by
    have hxD : χ₁.coord.symm z ∉ D.carrier := χ₁.symm_notMem hzt hz0
    have := χ₂.coord_ne_zero hsrc₂ hxD
    simpa [chartTrans] using this
  obtain ⟨h1lo, h1hi⟩ := hz₁ hzt hsrc₂ hz0 v
  obtain ⟨h2lo, h2hi⟩ := hz₂ hw_t hw_src hw0 (fderiv ℂ (chartTrans χ₁ χ₂) z v)
  have hderiv := fderiv_chartTrans_comp χ₁ χ₂ χ₃ hzt hsrc₂ hsrc₃
  have hcomp_eq : chartTrans χ₁ χ₃ z = chartTrans χ₂ χ₃ (chartTrans χ₁ χ₂ z) :=
    (chartTrans_eventually_comp χ₁ χ₂ χ₃ hzt hsrc₂).self_of_nhds
  have hderiv_v : fderiv ℂ (chartTrans χ₁ χ₃) z v =
      fderiv ℂ (chartTrans χ₂ χ₃) (chartTrans χ₁ χ₂ z)
        (fderiv ℂ (chartTrans χ₁ χ₂) z v) := by
    rw [hderiv, ContinuousLinearMap.comp_apply]
  have h2lo' : K₂⁻¹ * modelConeQuadratic (singleConeWeights β) (chartTrans χ₁ χ₂ z)
      (fderiv ℂ (chartTrans χ₁ χ₂) z v) ≤
        modelConeQuadratic (singleConeWeights β) (chartTrans χ₁ χ₃ z)
          (fderiv ℂ (chartTrans χ₁ χ₃) z v) := by
    rw [hcomp_eq, hderiv_v]
    exact h2lo
  have h2hi' : modelConeQuadratic (singleConeWeights β) (chartTrans χ₁ χ₃ z)
      (fderiv ℂ (chartTrans χ₁ χ₃) z v) ≤
        K₂ * modelConeQuadratic (singleConeWeights β) (chartTrans χ₁ χ₂ z)
          (fderiv ℂ (chartTrans χ₁ χ₂) z v) := by
    rw [hcomp_eq, hderiv_v]
    exact h2hi
  constructor
  · calc (K₁ * K₂)⁻¹ * modelConeQuadratic (singleConeWeights β) z v
        = K₂⁻¹ * (K₁⁻¹ * modelConeQuadratic (singleConeWeights β) z v) := by
          rw [mul_inv]; ring
      _ ≤ K₂⁻¹ * modelConeQuadratic (singleConeWeights β) (chartTrans χ₁ χ₂ z)
            (fderiv ℂ (chartTrans χ₁ χ₂) z v) :=
          mul_le_mul_of_nonneg_left h1lo (inv_nonneg.mpr hK₂pos.le)
      _ ≤ _ := h2lo'
  · calc modelConeQuadratic (singleConeWeights β) (chartTrans χ₁ χ₃ z)
          (fderiv ℂ (chartTrans χ₁ χ₃) z v)
        ≤ K₂ * modelConeQuadratic (singleConeWeights β) (chartTrans χ₁ χ₂ z)
            (fderiv ℂ (chartTrans χ₁ χ₂) z v) := h2hi'
      _ ≤ K₂ * (K₁ * modelConeQuadratic (singleConeWeights β) z v) :=
          mul_le_mul_of_nonneg_left h1hi hK₂pos.le
      _ = K₁ * K₂ * modelConeQuadratic (singleConeWeights β) z v := by ring

/-! ### The cone-admissible change relation -/

theorem coneAdmissibleChange_refl {p : X} (χ : DivisorChart n X D.carrier p) :
    ConeAdmissibleChange D β χ χ :=
  ⟨1, le_rfl, weightedConeBound_refl χ, weightedConeBound_refl χ⟩

theorem coneAdmissibleChange_symm {p : X} {χ₁ χ₂ : DivisorChart n X D.carrier p}
    (h : ConeAdmissibleChange D β χ₁ χ₂) : ConeAdmissibleChange D β χ₂ χ₁ := by
  obtain ⟨K, hK, hf, hb⟩ := h
  exact ⟨K, hK, hb, hf⟩

theorem coneAdmissibleChange_trans {p : X} {χ₁ χ₂ χ₃ : DivisorChart n X D.carrier p}
    (h₁ : ConeAdmissibleChange D β χ₁ χ₂) (h₂ : ConeAdmissibleChange D β χ₂ χ₃) :
    ConeAdmissibleChange D β χ₁ χ₃ := by
  obtain ⟨K₁, hK₁, h₁f, h₁b⟩ := h₁
  obtain ⟨K₂, hK₂, h₂f, h₂b⟩ := h₂
  refine ⟨K₁ * K₂, one_le_mul_of_one_le_of_one_le hK₁ hK₂, ?_, ?_⟩
  · exact WeightedConeBound.comp h₁f h₂f hK₁ hK₂
  · have h := WeightedConeBound.comp h₂b h₁b hK₂ hK₁
    simpa only [mul_comm] using h

/-! ### Restriction closure -/

theorem chartTrans_restrOpen {p : X} (χ₁ χ₂ : DivisorChart n X D.carrier p)
    (s t : Set X) (hs : IsOpen s) (ht : IsOpen t) (hps : p ∈ s) (hpt : p ∈ t) :
    chartTrans (χ₁.restrOpen s hs hps) (χ₂.restrOpen t ht hpt) = chartTrans χ₁ χ₂ := by
  funext z
  rfl

theorem chartTrans_restrOpen_left {p : X} (χ₁ χ₂ : DivisorChart n X D.carrier p)
    (s : Set X) (hs : IsOpen s) (hps : p ∈ s) :
    chartTrans (χ₁.restrOpen s hs hps) χ₂ = chartTrans χ₁ χ₂ := by
  funext z
  rfl

theorem chartTrans_restrOpen_right {p : X} (χ₁ χ₂ : DivisorChart n X D.carrier p)
    (t : Set X) (ht : IsOpen t) (hpt : p ∈ t) :
    chartTrans χ₁ (χ₂.restrOpen t ht hpt) = chartTrans χ₁ χ₂ := by
  funext z
  rfl

theorem WeightedConeBound.restrOpen {p : X} {χ₁ χ₂ : DivisorChart n X D.carrier p} {K : ℝ}
    (h : WeightedConeBound β χ₁ χ₂ K) (s t : Set X) (hs : IsOpen s) (ht : IsOpen t)
    (hps : p ∈ s) (hpt : p ∈ t) :
    WeightedConeBound β (χ₁.restrOpen s hs hps) (χ₂.restrOpen t ht hpt) K := by
  unfold WeightedConeBound at h ⊢
  filter_upwards [h] with z hz hzt hsrc hz0 v
  have hzt' : z ∈ χ₁.coord.target := χ₁.restrOpen_target_subset s hs hps hzt
  have hsrc' : χ₁.coord.symm z ∈ χ₂.coord.source := by
    have hmem : (χ₁.restrOpen s hs hps).coord.symm z ∈
        (χ₂.restrOpen t ht hpt).coord.source := hsrc
    rw [DivisorChart.restrOpen_source] at hmem
    simpa [DivisorChart.restrOpen] using hmem.1
  have hb := hz hzt' hsrc' hz0 v
  rw [chartTrans_restrOpen]
  exact hb

theorem WeightedConeBound.restrOpen_left {p : X} {χ₁ χ₂ : DivisorChart n X D.carrier p} {K : ℝ}
    (h : WeightedConeBound β χ₁ χ₂ K) (s : Set X) (hs : IsOpen s) (hps : p ∈ s) :
    WeightedConeBound β (χ₁.restrOpen s hs hps) χ₂ K := by
  unfold WeightedConeBound at h ⊢
  filter_upwards [h] with z hz hzt hsrc hz0 v
  have hzt' : z ∈ χ₁.coord.target := χ₁.restrOpen_target_subset s hs hps hzt
  have hsrc' : χ₁.coord.symm z ∈ χ₂.coord.source := by
    have hmem : (χ₁.restrOpen s hs hps).coord.symm z ∈ χ₂.coord.source := hsrc
    simpa [DivisorChart.restrOpen] using hmem
  have hb := hz hzt' hsrc' hz0 v
  rw [chartTrans_restrOpen_left]
  exact hb

theorem WeightedConeBound.restrOpen_right {p : X} {χ₁ χ₂ : DivisorChart n X D.carrier p} {K : ℝ}
    (h : WeightedConeBound β χ₁ χ₂ K) (t : Set X) (ht : IsOpen t) (hpt : p ∈ t) :
    WeightedConeBound β χ₁ (χ₂.restrOpen t ht hpt) K := by
  unfold WeightedConeBound at h ⊢
  filter_upwards [h] with z hz hzt hsrc hz0 v
  have hsrc' : χ₁.coord.symm z ∈ χ₂.coord.source := by
    have hmem : χ₁.coord.symm z ∈ (χ₂.restrOpen t ht hpt).coord.source := hsrc
    rw [DivisorChart.restrOpen_source] at hmem
    exact hmem.1
  have hb := hz hzt hsrc' hz0 v
  rw [chartTrans_restrOpen_right]
  exact hb

theorem coneAdmissibleChange_restrOpen_left {p : X} {χ₁ χ₂ : DivisorChart n X D.carrier p}
    (h : ConeAdmissibleChange D β χ₁ χ₂) (s : Set X) (hs : IsOpen s) (hps : p ∈ s) :
    ConeAdmissibleChange D β (χ₁.restrOpen s hs hps) χ₂ := by
  obtain ⟨K, hK, hf, hb⟩ := h
  exact ⟨K, hK, hf.restrOpen_left s hs hps, hb.restrOpen_right s hs hps⟩

theorem coneAdmissibleChange_restrOpen_right {p : X} {χ₁ χ₂ : DivisorChart n X D.carrier p}
    (h : ConeAdmissibleChange D β χ₁ χ₂) (t : Set X) (ht : IsOpen t) (hpt : p ∈ t) :
    ConeAdmissibleChange D β χ₁ (χ₂.restrOpen t ht hpt) := by
  obtain ⟨K, hK, hf, hb⟩ := h
  exact ⟨K, hK, hf.restrOpen_right t ht hpt, hb.restrOpen_left t ht hpt⟩

theorem coneAdmissibleChange_restrOpen {p : X} {χ₁ χ₂ : DivisorChart n X D.carrier p}
    (h : ConeAdmissibleChange D β χ₁ χ₂) (s t : Set X) (hs : IsOpen s) (ht : IsOpen t)
    (hps : p ∈ s) (hpt : p ∈ t) :
    ConeAdmissibleChange D β (χ₁.restrOpen s hs hps) (χ₂.restrOpen t ht hpt) := by
  exact coneAdmissibleChange_restrOpen_right
    (coneAdmissibleChange_restrOpen_left h s hs hps) t ht hpt


/-! ### Invariance of the cone condition along an admissible change -/

/-- **Explicit-constant transport of `ConeComparableIn` given a one-direction weighted bound.**
If the transition from `χ₂`-coordinates to `χ₁`-coordinates has weighted bound `K ≥ 1` near
`χ₂.coord p`, then comparability to the model with constant `C ≥ 1` in `χ₁` transfers to a
smaller chart `χ₂.restrOpen s hs hps` with the explicit constant `C K`. -/
theorem ConeComparableIn.exists_restrOpen_of_weightedConeBound
    {ω₀ : KahlerForm n D.complement} {χ₁ χ₂ : DivisorChart n X D.carrier p} {C : ℝ}
    (hC : 1 ≤ C) (hcomp : ConeComparableIn D β ω₀ χ₁ C)
    {K : ℝ} (_hK : 1 ≤ K) (hbwd : WeightedConeBound β χ₂ χ₁ K) :
    ∃ (s : Set X) (hs : IsOpen s) (hps : p ∈ s),
      ConeComparableIn D β ω₀ (χ₂.restrOpen s hs hps) (C * K) := by
  set Φ : E n → E n := chartTrans χ₂ χ₁ with hΦ_def
  have htrans : ∀ᶠ ζ in 𝓝 (χ₂.coord p),
      ζ ∈ χ₂.coord.target ∧ χ₂.coord.symm ζ ∈ χ₁.coord.source :=
    HolChart.eventually_transition χ₂.toHolChart χ₁.toHolChart χ₂.center_mem χ₁.center_mem
  have hbwd' : ∀ᶠ ζ in 𝓝 (χ₂.coord p),
      ζ ∈ χ₂.coord.target → χ₂.coord.symm ζ ∈ χ₁.coord.source → ζ 0 ≠ 0 →
        ∀ v : E n,
          K⁻¹ * modelConeQuadratic (singleConeWeights β) ζ v ≤
              modelConeQuadratic (singleConeWeights β) (Φ ζ) (fderiv ℂ Φ ζ v) ∧
            modelConeQuadratic (singleConeWeights β) (Φ ζ) (fderiv ℂ Φ ζ v) ≤
              K * modelConeQuadratic (singleConeWeights β) ζ v := by
    simpa only [WeightedConeBound, hΦ_def] using hbwd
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
  have haway₁ : z 0 ≠ 0 := by
    have hD : χ₂.coord.symm ζ ∉ D.carrier := χ₂.symm_notMem hζt haway
    have := χ₁.coord_ne_zero hsrc hD
    simpa [z] using this
  have hsame : χ₂.coord.symm ζ = χ₁.coord.symm z := by
    simp only [hz_def]
    exact (χ₁.coord.left_inv hsrc).symm
  have hrestr : metricQuadraticInAdaptedChart D ω₀ (χ₂.restrOpen
        (χ₂.coord.source ∩ χ₂.coord ⁻¹' V)
        (χ₂.coord.continuousOn.isOpen_inter_preimage χ₂.coord.open_source hVopen)
        ⟨χ₂.center_mem, hζ₀V⟩) ζ hζ haway v =
      metricQuadraticInAdaptedChart D ω₀ χ₂ ζ hζt haway v :=
    metricQuadraticInAdaptedChart_restrOpen (χ := χ₂) _ _ _ hζ haway v
  have hchange := metricQuadraticInAdaptedChart_change (D := D) (ω₀ := ω₀)
    (χ₁ := χ₂) (χ₂ := χ₁) hζt haway hzt haway₁ hsame v
  obtain ⟨hlo, hhi⟩ := hcomp z hzt haway₁
    (fderiv ℂ (chartTrans χ₂ χ₁) ζ v)
  obtain ⟨hKlo, hKhi⟩ := hgood' v
  have hKlo' : K⁻¹ * modelConeQuadratic (singleConeWeights β) ζ v ≤
      modelConeQuadratic (singleConeWeights β) z
        (fderiv ℂ (chartTrans χ₂ χ₁) ζ v) := by
    simpa only [hΦ_def, hz_def, chartTrans] using hKlo
  have hKhi' : modelConeQuadratic (singleConeWeights β) z
        (fderiv ℂ (chartTrans χ₂ χ₁) ζ v) ≤
      K * modelConeQuadratic (singleConeWeights β) ζ v := by
    simpa only [hΦ_def, hz_def, chartTrans] using hKhi
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  rw [hrestr, hchange]
  constructor
  · calc (C * K)⁻¹ * modelConeQuadratic (singleConeWeights β) ζ v
        = C⁻¹ * (K⁻¹ * modelConeQuadratic (singleConeWeights β) ζ v) := by
          rw [mul_inv]; ring
      _ ≤ C⁻¹ * modelConeQuadratic (singleConeWeights β) z
            (fderiv ℂ (chartTrans χ₂ χ₁) ζ v) :=
          mul_le_mul_of_nonneg_left hKlo' (inv_nonneg.mpr hC0.le)
      _ ≤ metricQuadraticInAdaptedChart D ω₀ χ₁ z hzt haway₁
            (fderiv ℂ (chartTrans χ₂ χ₁) ζ v) := hlo
  · calc metricQuadraticInAdaptedChart D ω₀ χ₁ z hzt haway₁
          (fderiv ℂ (chartTrans χ₂ χ₁) ζ v)
        ≤ C * modelConeQuadratic (singleConeWeights β) z
            (fderiv ℂ (chartTrans χ₂ χ₁) ζ v) := hhi
      _ ≤ C * (K * modelConeQuadratic (singleConeWeights β) ζ v) :=
          mul_le_mul_of_nonneg_left hKhi' hC0.le
      _ = C * K * modelConeQuadratic (singleConeWeights β) ζ v := by ring


/-- **Transport of `ConeComparableIn` along a cone-admissible change.** If `ω₀` is comparable
to the model in the adapted chart `χ₁` with constant `C ≥ 1`, and `χ₁, χ₂` are related by a
cone-admissible change with constant `K ≥ 1`, then after shrinking `χ₂` to a neighbourhood of `p`
it is comparable to the model with constant `C K`. -/
theorem ConeComparableIn.exists_restrOpen_of_coneAdmissibleChange
    {ω₀ : KahlerForm n D.complement} {χ₁ χ₂ : DivisorChart n X D.carrier p} {C : ℝ}
    (hC : 1 ≤ C) (hcomp : ConeComparableIn D β ω₀ χ₁ C)
    (hAdm : ConeAdmissibleChange D β χ₁ χ₂) :
    ∃ (s : Set X) (hs : IsOpen s) (hps : p ∈ s) (C' : ℝ), 1 ≤ C' ∧
      ConeComparableIn D β ω₀ (χ₂.restrOpen s hs hps) C' := by
  obtain ⟨K, hK, -, hbwd⟩ := hAdm
  obtain ⟨s, hs, hps, hcomp'⟩ :=
    ConeComparableIn.exists_restrOpen_of_weightedConeBound (D := D) (β := β) (p := p)
      hC hcomp hK hbwd
  exact ⟨s, hs, hps, C * K, one_le_mul_of_one_le_of_one_le hC hK, hcomp'⟩

/-! ### Every adapted chart change is admissible for `β ≤ 1` -/

/-- For `β ≤ 1`, the transition between any two adapted charts at `p ∈ D` has a bounded
weighted derivative near `χ₁.coord p`, with respect to the model cone form of angle `β`. This is
the one-direction form of `exists_model_comparison` adapted to `WeightedConeBound`. -/
theorem weightedConeBound_of_le_one (hβ : β.beta ≤ 1) (hp : p ∈ D.carrier)
    (χ₁ χ₂ : DivisorChart n X D.carrier p) :
    ∃ K : ℝ, 1 ≤ K ∧ WeightedConeBound β χ₁ χ₂ K := by
  set Ψ : E n → E n := chartTrans χ₁ χ₂ with hΨ_def
  set Ψ' : E n → E n := chartTrans χ₂ χ₁ with hΨ'_def
  set ζ₀ : E n := χ₁.coord p with hζ₀_def
  have hΨζ₀ : Ψ ζ₀ = χ₂.coord p :=
    HolChart.transition_apply_center χ₁.toHolChart χ₂.toHolChart χ₁.center_mem
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hΨ : ContDiffAt ℂ 2 Ψ ζ₀ :=
    (HolChart.contDiffAt_transition_center χ₁.toHolChart χ₂.toHolChart χ₁.center_mem
      χ₂.center_mem).of_le h2
  have hΨ' : ContDiffAt ℂ 2 Ψ' (Ψ ζ₀) := by
    rw [hΨζ₀]
    exact (HolChart.contDiffAt_transition_center χ₂.toHolChart χ₁.toHolChart
      χ₂.center_mem χ₁.center_mem).of_le h2
  have hinv : ∀ᶠ ζ in 𝓝 ζ₀, Ψ' (Ψ ζ) = ζ :=
    HolChart.eventually_transition_left_inv χ₁.toHolChart χ₂.toHolChart
      χ₁.center_mem χ₂.center_mem
  have hinv' : ∀ᶠ z in 𝓝 (Ψ ζ₀), Ψ (Ψ' z) = z := by
    rw [hΨζ₀]
    exact HolChart.eventually_transition_left_inv χ₂.toHolChart χ₁.toHolChart
      χ₂.center_mem χ₁.center_mem
  have hpres : ∀ᶠ ζ in 𝓝 ζ₀, ζ 0 = 0 → Ψ ζ 0 = 0 := by
    filter_upwards [HolChart.eventually_transition χ₁.toHolChart χ₂.toHolChart
      χ₁.center_mem χ₂.center_mem] with ζ hζ hζ0
    have hxD : χ₁.coord.symm ζ ∈ D.carrier := by
      refine (χ₁.cutsOut (χ₁.coord.symm ζ) (χ₁.coord.map_target hζ.1)).mpr ?_
      rw [χ₁.coord.right_inv hζ.1]
      exact hζ0
    have hz := (χ₂.cutsOut (χ₁.coord.symm ζ) hζ.2).mp hxD
    simpa [Ψ, chartTrans] using hz
  have hpres' : ∀ᶠ z in 𝓝 (Ψ ζ₀), z 0 = 0 → Ψ' z 0 = 0 := by
    rw [hΨζ₀]
    filter_upwards [HolChart.eventually_transition χ₂.toHolChart χ₁.toHolChart
      χ₂.center_mem χ₁.center_mem] with z hz hz0
    have hxD : χ₂.coord.symm z ∈ D.carrier := by
      refine (χ₂.cutsOut (χ₂.coord.symm z) (χ₂.coord.map_target hz.1)).mpr ?_
      rw [χ₂.coord.right_inv hz.1]
      exact hz0
    have hz' := (χ₁.cutsOut (χ₂.coord.symm z) hz.2).mp hxD
    simpa [Ψ', chartTrans] using hz'
  have hζ₀0 : ζ₀ 0 = 0 := χ₁.coord_center_zero hp
  obtain ⟨K, hK, hev⟩ := exists_model_comparison hβ hζ₀0 hΨ hΨ' hinv hinv' hpres hpres'
  refine ⟨K, hK, ?_⟩
  unfold WeightedConeBound
  filter_upwards [hev] with ζ hgood hzt hsrc hz0 v
  have hb := (hgood hz0).2 v
  simpa only [← hΨ_def] using hb

/-- **For `β ≤ 1`, every change of adapted chart at `p ∈ D` is cone-admissible.** -/
theorem coneAdmissibleChange_of_le_one (hβ : β.beta ≤ 1) (hp : p ∈ D.carrier)
    (χ₁ χ₂ : DivisorChart n X D.carrier p) :
    ConeAdmissibleChange D β χ₁ χ₂ := by
  obtain ⟨K₁, hK₁, hfwd⟩ := weightedConeBound_of_le_one hβ hp χ₁ χ₂
  obtain ⟨K₂, hK₂, hbwd⟩ := weightedConeBound_of_le_one hβ hp χ₂ χ₁
  refine ⟨max K₁ K₂, le_trans hK₁ (le_max_left _ _), ?_, ?_⟩
  · exact hfwd.mono (lt_of_lt_of_le zero_lt_one hK₁) (le_max_left _ _)
  · exact hbwd.mono (lt_of_lt_of_le zero_lt_one hK₂) (le_max_right _ _)

/-- **Milestone 6 recovered through admissible chart changes.** For `0 < β ≤ 1`, the
quasi-isometric cone condition holds in every adapted chart at `p` (after shrinking), as an
immediate consequence of `coneAdmissibleChange_of_le_one` and
`ConeComparableIn.exists_restrOpen_of_coneAdmissibleChange`. It has the same conclusion as
`IsQuasiIsometricCone.forall_chart_of_le_one`. -/
theorem IsQuasiIsometricCone.forall_chart_of_le_one_via_admissible
    {ω₀ : KahlerForm n D.complement} (hβ : β.beta ≤ 1) (h : IsQuasiIsometricCone D β ω₀)
    (hp : p ∈ D.carrier) (χ : DivisorChart n X D.carrier p) :
    ∃ (s : Set X) (hs : IsOpen s) (hps : p ∈ s) (C : ℝ), 1 ≤ C ∧
      ConeComparableIn D β ω₀ (χ.restrOpen s hs hps) C := by
  obtain ⟨χ₁, C, hC, hcomp⟩ := h p hp
  exact ConeComparableIn.exists_restrOpen_of_coneAdmissibleChange hC hcomp
    (coneAdmissibleChange_of_le_one hβ hp χ₁ χ)


/-! ### The shear is not admissible for `β > 1` -/

/-- **The shear `(z₀,z₁) ↦ (z₀,z₁+z₀)` is not a cone-admissible change for `β > 1`.**
This is the chart-change version of `ConicalKahler.not_coneComparableIn_shear`: the transition
`shearCLM` has unbounded weighted derivative on the test direction `e₀` near the divisor. -/
theorem not_coneAdmissibleChange_shear (hβ : 1 < β.beta) {p : E 2} (hp : p 0 = 0) :
    ¬ ConeAdmissibleChange (coordHyperplane 2) β
        (coordHyperplaneChart 2 p) (shearChart p) := by
  intro hAdm
  obtain ⟨K, hK, hfwd, -⟩ := hAdm
  unfold WeightedConeBound at hfwd
  have htr : chartTrans (coordHyperplaneChart 2 p) (shearChart p) = shearCLM := by
    funext z
    simp [chartTrans, shearChart_coord_apply, coordHyperplaneChart_coord]
  simp only [htr, ContinuousLinearMap.fderiv] at hfwd
  set e0 : E 2 := EuclideanSpace.single 0 1
  set a : ℝ := 2 * β.beta - 2 with ha_def
  have ha : 0 < a := by simp only [a]; linarith
  let P : E 2 → Prop := fun z =>
    z ∈ (coordHyperplaneChart 2 p).coord.target →
      (coordHyperplaneChart 2 p).coord.symm z ∈ (shearChart p).coord.source →
        z 0 ≠ 0 →
          ∀ v : E 2,
            K⁻¹ * modelConeQuadratic (singleConeWeights β) z v ≤
                modelConeQuadratic (singleConeWeights β) (shearCLM z)
                  (shearCLM v) ∧
              modelConeQuadratic (singleConeWeights β) (shearCLM z) (shearCLM v) ≤
                K * modelConeQuadratic (singleConeWeights β) z v
  -- eventuality along the test ray `t ↦ p + t e₀`
  have hcont : Continuous fun t : ℝ => p + (t : ℂ) • e0 := by fun_prop
  have hfwd_p : ∀ᶠ z in 𝓝 p, P z := by
    simpa [P, coordHyperplaneChart_coord] using hfwd
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, P (p + (t : ℂ) • e0) := by
    rw [Filter.eventually_iff]
    have hf : {z : E 2 | P z} ∈ 𝓝 ((fun t : ℝ => p + (t : ℂ) • e0) 0) := by
      simpa using (Filter.eventually_iff.mp hfwd_p)
    simpa using hcont.continuousAt.preimage_mem_nhds hf
  have hcont2 : ContinuousAt (fun t : ℝ => K * β.beta ^ 2 * |t| ^ a) 0 :=
    continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inr ha.le)).comp
      continuous_abs.continuousAt)
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, K * β.beta ^ 2 * |t| ^ a < 1 :=
    hcont2.eventually_lt continuousAt_const (by simp [Real.zero_rpow ha.ne'])
  obtain ⟨t, ht1, ht2, ht0⟩ :=
    ((h1.filter_mono nhdsWithin_le_nhds).and ((h2.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t))).exists
  let z : E 2 := p + (t : ℂ) • e0
  have hzt : z ∈ (coordHyperplaneChart 2 p).coord.target := by
    simp [z, coordHyperplaneChart]
  have hsrc : (coordHyperplaneChart 2 p).coord.symm z ∈ (shearChart p).coord.source := by
    simp [z, shearChart]
  have hz0 : z 0 = t := by simp [z, e0, hp]
  have haway : z 0 ≠ 0 := by rw [hz0]; exact Complex.ofReal_ne_zero.mpr ht0.ne'
  have hnorm : ‖z 0‖ = |t| := by rw [hz0, Complex.norm_real, Real.norm_eq_abs]
  have ht1z : P z := ht1
  obtain ⟨-, hupper⟩ := ht1z hzt hsrc haway e0
  have h1val : modelConeQuadratic (singleConeWeights β) z e0 =
      β.beta ^ 2 * |t| ^ (2 * β.beta - 2) := by
    rw [modelConeQuadratic_single_two, hnorm]
    simp [e0]
  have h2val : modelConeQuadratic (singleConeWeights β) (shearCLM z) (shearCLM e0) =
      β.beta ^ 2 * |t| ^ (2 * β.beta - 2) + 1 := by
    rw [modelConeQuadratic_single_two]
    simp [shearCLM, e0, hnorm]
  rw [h1val, h2val] at hupper
  have ht2' : K * (β.beta ^ 2 * |t| ^ (2 * β.beta - 2)) < 1 := by
    rw [← mul_assoc]; exact ht2
  have hnonneg : 0 ≤ β.beta ^ 2 * |t| ^ (2 * β.beta - 2) := by positivity
  linarith

end ConicalKahler
