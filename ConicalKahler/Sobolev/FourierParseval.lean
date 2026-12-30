module

public import ConicalKahler.Sobolev.FourierModes

/-!
# Fourier Parseval and L² convergence in the angle `θ_a`
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology InnerProductSpace Set
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.FourierParseval

open RealConeModel

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The interval measure on `(0, 2π]`. -/
abbrev angMeasure : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))

private lemma isFiniteMeasure_angMeasure : IsFiniteMeasure angMeasure := by
  rw [isFiniteMeasure_restrict, Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {d : ℕ} [NeZero d]

variable (e : RealConeIndex κ ι ≃ Fin d) (a : κ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable (hΩ : MeasurableSet Ω) (hinv : ∀ t, rotE e a t ⁻¹' Ω = Ω)

/-- The slice `(x, t) ↦ f (R_t x)` of an `L²` function. -/
def rotSliceProd (e : RealConeIndex κ ι ≃ Fin d) (a : κ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict Ω)) : E d × ℝ → ℝ :=
  fun p => f (rotE e a p.2 p.1)

lemma stronglyMeasurable_rotSliceProd (f : Lp ℝ 2 (volume.restrict Ω)) :
    StronglyMeasurable (rotSliceProd e a f) := by
  have hf : StronglyMeasurable (f : E d → ℝ) := Lp.stronglyMeasurable f
  have hR : Continuous fun p : E d × ℝ => rotE e a p.2 p.1 := by
    have hclm : Continuous fun t : ℝ =>
        ((rotE e a t).toContinuousLinearEquiv : E d →L[ℝ] E d) := continuous_rotE_clm e a
    have h1 : Continuous fun p : E d × ℝ =>
        ((rotE e a p.2).toContinuousLinearEquiv : E d →L[ℝ] E d) :=
      hclm.comp continuous_snd
    exact h1.clm_apply continuous_fst
  exact hf.comp_measurable hR.measurable

include hΩ hinv in
lemma measurePreserving_skewRot :
    MeasurePreserving (fun p : ℝ × E d => (p.1, rotE e a p.1 p.2))
      (angMeasure.prod (volume.restrict Ω)) (angMeasure.prod (volume.restrict Ω)) := by
  have : IsFiniteMeasure angMeasure := isFiniteMeasure_angMeasure
  refine MeasurePreserving.skew_product (MeasurePreserving.id angMeasure)
    (show Measurable (Function.uncurry fun t x => rotE e a t x) from
      (continuous_rotE_uncurry e a).measurable) ?_
  filter_upwards with t
  exact (measurePreserving_rotE e a hΩ hinv t).map_eq

include hΩ hinv in
lemma memLp_rotSliceProd (f : Lp ℝ 2 (volume.restrict Ω)) :
    MemLp (rotSliceProd e a f) 2
      ((volume.restrict Ω).prod angMeasure) := by
  have : IsFiniteMeasure angMeasure := isFiniteMeasure_angMeasure
  have hf : MemLp (f : E d → ℝ) 2 (volume.restrict Ω) := Lp.memLp f
  have hbase : MemLp (fun p : ℝ × E d => f p.2) 2
      (angMeasure.prod (volume.restrict Ω)) :=
    hf.comp_snd angMeasure
  have hT : MemLp (fun p : ℝ × E d => f (rotE e a p.1 p.2)) 2
      (angMeasure.prod (volume.restrict Ω)) := by
    have h := MemLp.comp_measurePreserving
      (f := fun q : ℝ × E d => (q.1, rotE e a q.1 q.2))
      (g := fun q : ℝ × E d => f q.2) hbase (measurePreserving_skewRot e a hΩ hinv)
    simpa [Function.comp_def] using h
  have hswap := MemLp.comp_measurePreserving hT (Measure.measurePreserving_swap (μ := volume.restrict Ω) (ν := angMeasure))
  have hswap' : MemLp (fun x : E d × ℝ => f (rotE e a x.2 x.1)) 2
      ((volume.restrict Ω).prod angMeasure) := by
    simpa [Function.comp_def] using hswap
  exact hswap' 

section Fibers

include hΩ hinv in
lemma ae_memLp_rotSlice (f : Lp ℝ 2 (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      MemLp (fun t : ℝ => f (rotE e a t x)) 2 angMeasure := by
  have hF := memLp_rotSliceProd e a hΩ hinv f
  have hF2 : Integrable (fun p : E d × ℝ => (rotSliceProd e a f p) ^ 2)
      ((volume.restrict Ω).prod angMeasure) :=
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  filter_upwards [hF.aestronglyMeasurable.prodMk_left, hF2.prod_right_ae] with x hmeas hint
  exact (memLp_two_iff_integrable_sq hmeas).mpr hint

include hΩ hinv in
lemma integrable_integral_rotSlice_sq (f : Lp ℝ 2 (volume.restrict Ω)) :
    Integrable (fun x : E d => ∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure)
      (volume.restrict Ω) := by
  have hF := memLp_rotSliceProd e a hΩ hinv f
  have hF2 : Integrable (fun p : E d × ℝ => (rotSliceProd e a f p) ^ 2)
      ((volume.restrict Ω).prod angMeasure) :=
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have h := hF2.integral_norm_prod_left
  have hfun : (fun x : E d => ∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure)
      = fun x : E d => ∫ t : ℝ, ‖(rotSliceProd e a f (x, t)) ^ 2‖ ∂angMeasure := by
    funext x
    apply integral_congr_ae
    filter_upwards with t
    simp only [rotSliceProd]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f (rotE e a t x)))]
  rw [hfun]
  exact h

include hΩ hinv in
lemma integral_rotSlice_sq_eq (f : Lp ℝ 2 (volume.restrict Ω)) (t : ℝ) :
    ∫ x : E d, (f (rotE e a t x)) ^ 2 ∂(volume.restrict Ω) =
      ∫ x : E d, (f x) ^ 2 ∂(volume.restrict Ω) := by
  have hmp := measurePreserving_rotE e a hΩ hinv t
  exact hmp.integral_comp (rotE e a t).toHomeomorph.measurableEmbedding (fun x => (f x) ^ 2)

lemma integral_sq_eq_norm_sq (f : Lp ℝ 2 (volume.restrict Ω)) :
    ∫ x : E d, (f x) ^ 2 ∂(volume.restrict Ω) = ‖f‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ), MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  simp [sq]

include hΩ hinv in
lemma integral_integral_rotSlice_sq (f : Lp ℝ 2 (volume.restrict Ω)) :
    ∫ x : E d, (∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure) ∂(volume.restrict Ω) =
      2 * Real.pi * ‖f‖ ^ 2 := by
  have hF := memLp_rotSliceProd e a hΩ hinv f
  have hF2 : Integrable (fun p : E d × ℝ => (rotSliceProd e a f p) ^ 2)
      ((volume.restrict Ω).prod angMeasure) :=
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hprod : ∫ p : E d × ℝ, (rotSliceProd e a f p) ^ 2
        ∂((volume.restrict Ω).prod angMeasure) =
      ∫ x : E d, (∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure) ∂(volume.restrict Ω) := by
    simpa [rotSliceProd] using (integral_prod
      (fun p : E d × ℝ => (rotSliceProd e a f p) ^ 2) hF2)
  rw [← hprod]
  rw [integral_prod_symm _ hF2]
  trans ∫ t : ℝ, (∫ x : E d, (f x) ^ 2 ∂(volume.restrict Ω)) ∂angMeasure
  · congr with t
    simpa [rotSliceProd] using integral_rotSlice_sq_eq e a hΩ hinv f t
  · have hconst : (∫ x : E d, (f x) ^ 2 ∂(volume.restrict Ω)) = ‖f‖ ^ 2 :=
      integral_sq_eq_norm_sq f
    have hνreal : angMeasure.real Set.univ = 2 * Real.pi := by
      rw [Measure.real, angMeasure, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by have hpi := Real.pi_pos; linarith)]
      ring
    rw [hconst, integral_const, hνreal, smul_eq_mul]

end Fibers

section SliceCoeffs

/-- Generic identity `‖f‖² = ∫ f²` in `L²` for a real-valued `Lp` function. -/
private lemma norm_sq_eq_integral_sq_generic {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x : α, (f x) ^ 2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ), MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  simp [sq]

private lemma norm_abs_Lp {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖|f|‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  have h : (fun x : α => (|f| : Lp ℝ 2 μ) x) =ᵐ[μ] fun x : α => ‖(f : α → ℝ) x‖ := by
    filter_upwards [Lp.coeFn_abs f] with x hx
    rw [hx, Real.norm_eq_abs]
  rw [eLpNorm_congr_ae h, eLpNorm_norm (f := (f : α → ℝ)) (Lp.aestronglyMeasurable f)]

private lemma integral_abs_mul_le_norm_mul_norm {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} (f g : Lp ℝ 2 μ) :
    ∫ x : α, |f x| * |g x| ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hinner : inner ℝ (|f| : Lp ℝ 2 μ) (|g| : Lp ℝ 2 μ) =
      ∫ x : α, |f x| * |g x| ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_abs f, Lp.coeFn_abs g] with x hf hg
    rw [hf, hg]
    simp [mul_comm]
  have hnonneg : 0 ≤ ∫ x : α, |f x| * |g x| ∂μ :=
    integral_nonneg fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [← hinner]
  calc inner ℝ (|f| : Lp ℝ 2 μ) (|g| : Lp ℝ 2 μ)
      ≤ |inner ℝ (|f| : Lp ℝ 2 μ) (|g| : Lp ℝ 2 μ)| := le_abs_self _
    _ ≤ ‖(|f| : Lp ℝ 2 μ)‖ * ‖(|g| : Lp ℝ 2 μ)‖ := abs_real_inner_le_norm _ _
    _ = ‖f‖ * ‖g‖ := by rw [norm_abs_Lp, norm_abs_Lp]

include hΩ hinv in
private lemma integrable_weight_mul_slice (f φ : Lp ℝ 2 (volume.restrict Ω))
    {w : ℝ → ℝ} (hw : Continuous w) :
    Integrable (fun p : E d × ℝ =>
      w p.2 * (φ p.1 * f (rotE e a p.2 p.1)))
      ((volume.restrict Ω).prod angMeasure) := by
  obtain ⟨Cw, hCw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hw.continuousOn
  have hCw_nonneg : 0 ≤ Cw := le_trans (norm_nonneg _) (hCw 0 (by simp [Real.two_pi_pos.le]))
  have hw_strong : StronglyMeasurable (fun p : E d × ℝ => w p.2) :=
    (hw.comp continuous_snd).stronglyMeasurable
  have hφ_strong : StronglyMeasurable (fun p : E d × ℝ => φ p.1) :=
    (Lp.stronglyMeasurable φ).comp_measurable continuous_fst.measurable
  have hF_strong : StronglyMeasurable (fun p : E d × ℝ => f (rotE e a p.2 p.1)) := by
    change StronglyMeasurable (rotSliceProd e a f)
    exact stronglyMeasurable_rotSliceProd e a f
  have hH_strong : StronglyMeasurable (fun p : E d × ℝ =>
      w p.2 * (φ p.1 * f (rotE e a p.2 p.1))) :=
    hw_strong.mul (hφ_strong.mul hF_strong)
  have hH_meas : AEStronglyMeasurable (fun p : E d × ℝ =>
      w p.2 * (φ p.1 * f (rotE e a p.2 p.1)))
      ((volume.restrict Ω).prod angMeasure) := hH_strong.aestronglyMeasurable
  have hInt_t : ∀ᵐ t ∂angMeasure,
      Integrable (fun x : E d => w t * (φ x * f (rotE e a t x)))
        (volume.restrict Ω) := by
    filter_upwards with t
    let gt : Lp ℝ 2 (volume.restrict Ω) := rotLp e a hΩ hinv ℝ t f
    have hprod : Integrable (fun x : E d => φ x * f (rotE e a t x))
        (volume.restrict Ω) := by
      have h1 : Integrable (fun x : E d => inner ℝ (φ x) (gt x))
          (volume.restrict Ω) := L2.integrable_inner φ gt
      have h1' : Integrable (fun x : E d => φ x * gt x) (volume.restrict Ω) := by
        refine h1.congr ?_
        filter_upwards with x
        simp [mul_comm]
      have hae : (gt : E d → ℝ) =ᵐ[volume.restrict Ω]
          fun x : E d => f (rotE e a t x) := by
        simpa [gt, rotLp] using isoLp_ae (rotE e a t) hΩ (hinv t) f
      refine h1'.congr ?_
      filter_upwards [hae] with x hx
      rw [hx]
    exact hprod.const_mul (w t)
  have hBound_meas : StronglyMeasurable (fun t : ℝ =>
      ∫ x : E d, ‖w t * (φ x * f (rotE e a t x))‖ ∂(volume.restrict Ω)) :=
    hH_strong.norm.integral_prod_left'
  have hBound_bound : ∀ᵐ t ∂angMeasure,
      ‖(fun t : ℝ => ∫ x : E d, ‖w t * (φ x * f (rotE e a t x))‖ ∂(volume.restrict Ω)) t‖ ≤
        Cw * (‖φ‖ * ‖f‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htw : ‖w t‖ ≤ Cw := hCw t (Set.Ioc_subset_Icc_self ht)
    have hbound_t : (∫ x : E d, ‖w t * (φ x * f (rotE e a t x))‖
          ∂(volume.restrict Ω)) ≤ ‖w t‖ * (‖φ‖ * ‖f‖) := by
      let gt : Lp ℝ 2 (volume.restrict Ω) := rotLp e a hΩ hinv ℝ t f
      have hae : (gt : E d → ℝ) =ᵐ[volume.restrict Ω]
          fun x : E d => f (rotE e a t x) := by
        simpa [gt, rotLp] using isoLp_ae (rotE e a t) hΩ (hinv t) f
      have hEq : (∫ x : E d, ‖w t * (φ x * f (rotE e a t x))‖
            ∂(volume.restrict Ω)) =
          ‖w t‖ * ∫ x : E d, |φ x| * |gt x| ∂(volume.restrict Ω) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hae] with x hx
        simp only [Real.norm_eq_abs, abs_mul, hx]
      rw [hEq]
      have hcs := integral_abs_mul_le_norm_mul_norm φ gt
      have hgtnorm : ‖gt‖ = ‖f‖ := (rotLp e a hΩ hinv ℝ t).norm_map f
      calc ‖w t‖ * ∫ x : E d, |φ x| * |gt x| ∂(volume.restrict Ω)
          ≤ ‖w t‖ * (‖φ‖ * ‖gt‖) := mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
        _ = ‖w t‖ * (‖φ‖ * ‖f‖) := by rw [hgtnorm]
    calc ‖(∫ x : E d, ‖w t * (φ x * f (rotE e a t x))‖ ∂(volume.restrict Ω))‖
        = (∫ x : E d, ‖w t * (φ x * f (rotE e a t x))‖ ∂(volume.restrict Ω)) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
      _ ≤ ‖w t‖ * (‖φ‖ * ‖f‖) := hbound_t
      _ ≤ Cw * (‖φ‖ * ‖f‖) := mul_le_mul_of_nonneg_right htw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hBound_int : Integrable (fun t : ℝ =>
      ∫ x : E d, ‖w t * (φ x * f (rotE e a t x))‖ ∂(volume.restrict Ω)) angMeasure := by
    have : IsFiniteMeasure angMeasure := isFiniteMeasure_angMeasure
    refine Integrable.of_bound hBound_meas.aestronglyMeasurable
      (Cw * (‖φ‖ * ‖f‖)) ?_
    exact hBound_bound
  exact (integrable_prod_iff' hH_meas).mpr ⟨hInt_t, hBound_int⟩


private lemma integral_sq_eq_norm_toLp {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {g : α → ℝ} (hg : MemLp g 2 μ) :
    (∫ x : α, g x ^ 2 ∂μ) = ‖hg.toLp g‖ ^ 2 := by
  rw [norm_sq_eq_integral_sq_generic (hg.toLp g)]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

/-- A continuous weight is `L²` for the finite angular measure. -/
private lemma memLp_of_continuous_angMeasure {w : ℝ → ℝ} (hw : Continuous w) :
    MemLp w 2 angMeasure := by
  have hfin : IsFiniteMeasure angMeasure := isFiniteMeasure_angMeasure
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hw.continuousOn
  refine MemLp.of_bound hw.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC t (Set.Ioc_subset_Icc_self ht)

/-- The pointwise angular coefficient `x ↦ ∫ w(t) f(R_t x) dt` (integrated against `angMeasure`). -/
def angSlice (e : RealConeIndex κ ι ≃ Fin d) (a : κ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (f : Lp ℝ 2 (volume.restrict Ω))
    (w : ℝ → ℝ) : E d → ℝ :=
  fun x => ∫ t : ℝ, w t * f (rotE e a t x) ∂angMeasure

include hΩ hinv in
private lemma integral_weight_mul_inner_eq_angSlice (f φ : Lp ℝ 2 (volume.restrict Ω))
    {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      w t * (∫ x : E d, φ x * f (rotE e a t x) ∂(volume.restrict Ω))) =
      ∫ x : E d, φ x * angSlice e a f w x ∂(volume.restrict Ω) := by
  let h : E d → ℝ → ℝ := fun x t => w t * (φ x * f (rotE e a t x))
  have hH_int : Integrable (Function.uncurry h)
      ((volume.restrict Ω).prod angMeasure) := by
    simpa [h, Function.uncurry_def] using integrable_weight_mul_slice e a hΩ hinv f φ hw
  have hstep1 : ∀ t : ℝ,
      w t * (∫ x : E d, φ x * f (rotE e a t x) ∂(volume.restrict Ω)) =
        ∫ x : E d, h x t ∂(volume.restrict Ω) := by
    intro t
    rw [← integral_const_mul]
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change (∫ t : ℝ,
    w t * (∫ x : E d, φ x * f (rotE e a t x) ∂(volume.restrict Ω)) ∂angMeasure) =
      ∫ x : E d, φ x * angSlice e a f w x ∂(volume.restrict Ω)
  simp_rw [hstep1]
  rw [← integral_integral_swap hH_int]
  apply integral_congr_ae
  filter_upwards with x
  have hh : (fun t : ℝ => h x t) =
      fun t : ℝ => φ x * (w t * f (rotE e a t x)) := by
    funext t
    simp [h]
    ring
  rw [hh, integral_const_mul]
  rfl

lemma stronglyMeasurable_angSlice (e : RealConeIndex κ ι ≃ Fin d) (a : κ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (f : Lp ℝ 2 (volume.restrict Ω))
    {w : ℝ → ℝ} (hw : Continuous w) :
    StronglyMeasurable (angSlice e a f w) := by
  have hw' : StronglyMeasurable (fun p : E d × ℝ => w p.2) :=
    (hw.comp continuous_snd).stronglyMeasurable
  have hjoint : StronglyMeasurable (fun p : E d × ℝ => w p.2 * rotSliceProd e a f p) :=
    hw'.mul (stronglyMeasurable_rotSliceProd e a f)
  have h := hjoint.integral_prod_right' (ν := angMeasure)
  change StronglyMeasurable (fun x : E d =>
    ∫ t : ℝ, w t * f (rotE e a t x) ∂angMeasure)
  simpa [rotSliceProd] using h

include hΩ hinv in
lemma memLp_angSlice (f : Lp ℝ 2 (volume.restrict Ω)) {w : ℝ → ℝ} (hw : Continuous w) :
    MemLp (angSlice e a f w) 2 (volume.restrict Ω) := by
  have hw_mem : MemLp w 2 angMeasure := memLp_of_continuous_angMeasure hw
  let wLp : Lp ℝ 2 angMeasure := hw_mem.toLp w
  have hslice_ae := ae_memLp_rotSlice e a hΩ hinv f
  have hmeas_slice : StronglyMeasurable (angSlice e a f w) :=
    stronglyMeasurable_angSlice e a f hw
  have hmeas_sq : AEStronglyMeasurable (fun x : E d => (angSlice e a f w x) ^ 2)
      (volume.restrict Ω) := (hmeas_slice.pow 2).aestronglyMeasurable
  have hbound_ae : ∀ᵐ x ∂(volume.restrict Ω),
      ‖(fun x : E d => (angSlice e a f w x) ^ 2) x‖ ≤
        ‖wLp‖ ^ 2 * (∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure) := by
    filter_upwards [hslice_ae] with x hx
    let gx : Lp ℝ 2 angMeasure := hx.toLp (fun t : ℝ => f (rotE e a t x))
    have hinner_eq : angSlice e a f w x = inner ℝ wLp gx := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hw_mem.coeFn_toLp, hx.coeFn_toLp] with t ht1 ht2
      simp [wLp, gx, ht1, ht2]
      rw [mul_comm]
    have habs : |angSlice e a f w x| ≤ ‖wLp‖ * ‖gx‖ := by
      rw [hinner_eq]
      exact abs_real_inner_le_norm wLp gx
    have hprod_nonneg : 0 ≤ ‖wLp‖ * ‖gx‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq : (angSlice e a f w x) ^ 2 ≤ (‖wLp‖ * ‖gx‖) ^ 2 := by
      have := (sq_le_sq₀ (abs_nonneg _) hprod_nonneg).mpr habs
      simpa [sq_abs] using this
    have hnorm_eq : ‖gx‖ ^ 2 = ∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure := by
      rw [norm_sq_eq_integral_sq_generic gx]
      apply integral_congr_ae
      filter_upwards [hx.coeFn_toLp] with t ht
      simp [gx, ht]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (angSlice e a f w x) ^ 2 ≤ (‖wLp‖ * ‖gx‖) ^ 2 := hsq
      _ = ‖wLp‖ ^ 2 * ‖gx‖ ^ 2 := by ring
      _ = ‖wLp‖ ^ 2 * (∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure) := by rw [hnorm_eq]
  have hIntBase : Integrable (fun x : E d =>
      ∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure) (volume.restrict Ω) :=
    integrable_integral_rotSlice_sq e a hΩ hinv f
  have hIntBound : Integrable (fun x : E d =>
      ‖wLp‖ ^ 2 * (∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure)) (volume.restrict Ω) :=
    hIntBase.const_mul (‖wLp‖ ^ 2)
  have hIntSq : Integrable (fun x : E d => (angSlice e a f w x) ^ 2) (volume.restrict Ω) :=
    Integrable.mono' hIntBound hmeas_sq hbound_ae
  exact (memLp_two_iff_integrable_sq hmeas_slice.aestronglyMeasurable).mpr hIntSq

include hΩ hinv in
lemma angCoeff_ae_eq_angSlice (f : Lp ℝ 2 (volume.restrict Ω)) {w : ℝ → ℝ}
    (hw : Continuous w) :
    (angCoeff w (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) : Lp ℝ 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω]
      angSlice e a f w := by
  have hslice_mem : MemLp (angSlice e a f w) 2 (volume.restrict Ω) :=
    memLp_angSlice e a hΩ hinv f hw
  let S : Lp ℝ 2 (volume.restrict Ω) := hslice_mem.toLp (angSlice e a f w)
  let C : Lp ℝ 2 (volume.restrict Ω) :=
    angCoeff w (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)
  have hinner_rot : ∀ (φ : Lp ℝ 2 (volume.restrict Ω)) (t : ℝ),
      inner ℝ φ (rotLp e a hΩ hinv ℝ t f) =
        ∫ x : E d, φ x * f (rotE e a t x) ∂(volume.restrict Ω) := by
    intro φ t
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    have hae : (rotLp e a hΩ hinv ℝ t f : E d → ℝ) =ᵐ[volume.restrict Ω]
        fun x : E d => f (rotE e a t x) := by
      simpa [rotLp] using isoLp_ae (rotE e a t) hΩ (hinv t) f
    filter_upwards [hae] with x hx
    rw [hx]
    simp [mul_comm]
  have hCS : C = S := by
    apply ext_inner_right ℝ
    intro φ
    have hγ : Continuous (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) :=
      continuous_rotLp e a hΩ hinv ℝ f
    have hclm := clm_angCoeff (innerSL ℝ φ) hw hγ
    simp only [innerSL_apply_apply] at hclm
    have hC_inner : inner ℝ C φ =
        ∫ t in (0 : ℝ)..2 * Real.pi,
          w t * (∫ x : E d, φ x * f (rotE e a t x) ∂(volume.restrict Ω)) := by
      rw [real_inner_comm]
      rw [hclm]
      simp only [angCoeff, smul_eq_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hinner_rot φ t]
    have hS_inner : inner ℝ S φ =
        ∫ x : E d, φ x * angSlice e a f w x ∂(volume.restrict Ω) := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hslice_mem.coeFn_toLp] with x hx
      rw [show (S : E d → ℝ) x = angSlice e a f w x by simpa [S] using hx]
      simp [mul_comm]
    rw [hC_inner, hS_inner]
    exact integral_weight_mul_inner_eq_angSlice e a hΩ hinv f φ hw
  change (C : E d → ℝ) =ᵐ[volume.restrict Ω] angSlice e a f w
  rw [hCS]
  exact hslice_mem.coeFn_toLp

private lemma intervalIntegral_eq_angMeasure (f : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, f t) = ∫ t : ℝ, f t ∂angMeasure := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]

include hΩ hinv in
lemma cosCoeff_eq_angSlice_ae (f : Lp ℝ 2 (volume.restrict Ω)) (k : ℕ) :
    (cosCoeff k (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) : Lp ℝ 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω]
      angSlice e a f (fun t : ℝ => Real.cos ((k : ℝ) * t)) := by
  simpa [cosCoeff] using
    angCoeff_ae_eq_angSlice e a hΩ hinv f (continuous_cos_mul k)

include hΩ hinv in
lemma sinCoeff_eq_angSlice_ae (f : Lp ℝ 2 (volume.restrict Ω)) (k : ℕ) :
    (sinCoeff k (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) : Lp ℝ 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω]
      angSlice e a f (fun t : ℝ => Real.sin ((k : ℝ) * t)) := by
  simpa [sinCoeff] using
    angCoeff_ae_eq_angSlice e a hΩ hinv f (continuous_sin_mul k)


end SliceCoeffs

section ScalarParseval

/-- Real-valued angular cosine coefficient against an arbitrary frequency `n : ℤ`. -/
def angCosCoeffZ (g : ℝ → ℝ) (n : ℤ) : ℝ :=
  ∫ t in (0 : ℝ)..2 * Real.pi, Real.cos ((n : ℝ) * t) * g t

/-- Real-valued angular sine coefficient against an arbitrary frequency `n : ℤ`. -/
def angSinCoeffZ (g : ℝ → ℝ) (n : ℤ) : ℝ :=
  ∫ t in (0 : ℝ)..2 * Real.pi, Real.sin ((n : ℝ) * t) * g t

lemma angCosCoeffZ_rotSlice (f : Lp ℝ 2 (volume.restrict Ω)) (x : E d) (n : ℤ) :
    angCosCoeffZ (fun t : ℝ => f (rotE e a t x)) n =
      angSlice e a f (fun t : ℝ => Real.cos ((n : ℝ) * t)) x := by
  unfold angCosCoeffZ angSlice
  rw [intervalIntegral_eq_angMeasure]

lemma angSinCoeffZ_rotSlice (f : Lp ℝ 2 (volume.restrict Ω)) (x : E d) (n : ℤ) :
    angSinCoeffZ (fun t : ℝ => f (rotE e a t x)) n =
      angSlice e a f (fun t : ℝ => Real.sin ((n : ℝ) * t)) x := by
  unfold angSinCoeffZ angSlice
  rw [intervalIntegral_eq_angMeasure]

private lemma intervalIntegrable_cos_mul_of_memLp {g : ℝ → ℝ}
    (hg : MemLp g 2 angMeasure) (c : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.cos (c * t) * g t) volume (0 : ℝ) (2 * Real.pi) := by
  have : IsFiniteMeasure angMeasure := isFiniteMeasure_angMeasure
  have hI : Integrable g angMeasure := hg.integrable (by norm_num)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.cos (c * t)) angMeasure :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hbd : ∀ᵐ t ∂angMeasure, ‖Real.cos (c * t)‖ ≤ 1 :=
    ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one (c * t)
  have hprod : Integrable (fun t : ℝ => Real.cos (c * t) * g t) angMeasure :=
    hI.bdd_mul hmeas hbd
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  exact hprod

private lemma intervalIntegrable_sin_mul_of_memLp {g : ℝ → ℝ}
    (hg : MemLp g 2 angMeasure) (c : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.sin (c * t) * g t) volume (0 : ℝ) (2 * Real.pi) := by
  have : IsFiniteMeasure angMeasure := isFiniteMeasure_angMeasure
  have hI : Integrable g angMeasure := hg.integrable (by norm_num)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.sin (c * t)) angMeasure :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hbd : ∀ᵐ t ∂angMeasure, ‖Real.sin (c * t)‖ ≤ 1 :=
    ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one (c * t)
  have hprod : Integrable (fun t : ℝ => Real.sin (c * t) * g t) angMeasure :=
    hI.bdd_mul hmeas hbd
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  exact hprod

private lemma integrable_cos_mul_of_memLp {g : ℝ → ℝ}
    (hg : MemLp g 2 angMeasure) (c : ℝ) :
    Integrable (fun t : ℝ => Real.cos (c * t) * g t) angMeasure := by
  have : IsFiniteMeasure angMeasure := isFiniteMeasure_angMeasure
  have hI : Integrable g angMeasure := hg.integrable (by norm_num)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.cos (c * t)) angMeasure :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hbd : ∀ᵐ t ∂angMeasure, ‖Real.cos (c * t)‖ ≤ 1 :=
    ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one (c * t)
  exact hI.bdd_mul hmeas hbd

private lemma integrable_sin_mul_of_memLp {g : ℝ → ℝ}
    (hg : MemLp g 2 angMeasure) (c : ℝ) :
    Integrable (fun t : ℝ => Real.sin (c * t) * g t) angMeasure := by
  have : IsFiniteMeasure angMeasure := isFiniteMeasure_angMeasure
  have hI : Integrable g angMeasure := hg.integrable (by norm_num)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.sin (c * t)) angMeasure :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hbd : ∀ᵐ t ∂angMeasure, ‖Real.sin (c * t)‖ ≤ 1 :=
    ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one (c * t)
  exact hI.bdd_mul hmeas hbd

private lemma fourierCoeffOn_ofReal_formula {g : ℝ → ℝ}
    (hg : MemLp g 2 angMeasure) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun t : ℝ => (g t : ℂ)) n =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (((angCosCoeffZ g n : ℝ) : ℂ) - ((angSinCoeffZ g n : ℝ) : ℂ) * Complex.I) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hπc : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [fourierCoeffOn_eq_integral (a := 0) (b := 2 * Real.pi) (f := fun t : ℝ => (g t : ℂ)) n hπ]
  have hint : (fun t : ℝ =>
      (fourier (-n) (t : AddCircle (2 * Real.pi - 0))) • (g t : ℂ)) =
      fun t : ℝ =>
        (((Real.cos ((n : ℝ) * t) * g t : ℝ) : ℂ) -
          ((Real.sin ((n : ℝ) * t) * g t : ℝ) : ℂ) * Complex.I) := by
    funext t
    rw [fourier_coe_apply, smul_eq_mul]
    have harg : 2 * (π : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ) /
        ((2 * Real.pi - 0 : ℝ) : ℂ) = ((-((n : ℝ) * t) : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  have hi_cos : IntervalIntegrable
      (fun t : ℝ => ((Real.cos ((n : ℝ) * t) * g t : ℝ) : ℂ)) volume (0 : ℝ) (2 * Real.pi) := by
    have h2 : Integrable (fun t : ℝ => ((Real.cos ((n : ℝ) * t) * g t : ℝ) : ℂ)) angMeasure :=
      (integrable_cos_mul_of_memLp hg (n : ℝ)).ofReal
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr h2
  have hi_sin : IntervalIntegrable
      (fun t : ℝ => ((Real.sin ((n : ℝ) * t) * g t : ℝ) : ℂ) * Complex.I) volume
      (0 : ℝ) (2 * Real.pi) := by
    have h2 : Integrable (fun t : ℝ => ((Real.sin ((n : ℝ) * t) * g t : ℝ) : ℂ)) angMeasure :=
      (integrable_sin_mul_of_memLp hg (n : ℝ)).ofReal
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr h2).mul_const Complex.I
  rw [show (fun t : ℝ => (fourier (-n) (t : AddCircle (2 * Real.pi - 0))) • (g t : ℂ)) =
      fun t : ℝ => (((Real.cos ((n : ℝ) * t) * g t : ℝ) : ℂ) -
        ((Real.sin ((n : ℝ) * t) * g t : ℝ) : ℂ) * Complex.I) from hint]
  rw [intervalIntegral.integral_sub hi_cos hi_sin,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  simp only [angCosCoeffZ, angSinCoeffZ]
  rw [sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv]

private lemma norm_sq_fourierCoeffOn_ofReal {g : ℝ → ℝ}
    (hg : MemLp g 2 angMeasure) (n : ℤ) :
    ‖fourierCoeffOn Real.two_pi_pos (fun t : ℝ => (g t : ℂ)) n‖ ^ 2 =
      (1 / (2 * Real.pi)) ^ 2 *
        ((angCosCoeffZ g n) ^ 2 + (angSinCoeffZ g n) ^ 2) := by
  rw [fourierCoeffOn_ofReal_formula hg n, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  congr 1
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma angCosCoeffZ_neg (g : ℝ → ℝ) (n : ℤ) :
    angCosCoeffZ g (-n) = angCosCoeffZ g n := by
  unfold angCosCoeffZ
  apply intervalIntegral.integral_congr
  intro t ht
  simp [Int.cast_neg, neg_mul, Real.cos_neg]

private lemma angSinCoeffZ_neg (g : ℝ → ℝ) (n : ℤ) :
    angSinCoeffZ g (-n) = -angSinCoeffZ g n := by
  unfold angSinCoeffZ
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  simp [Int.cast_neg, neg_mul, Real.sin_neg]

private lemma angSinCoeffZ_zero (g : ℝ → ℝ) : angSinCoeffZ g 0 = 0 := by
  simp [angSinCoeffZ]

private lemma angCosCoeffZ_zero (g : ℝ → ℝ) :
    angCosCoeffZ g 0 = ∫ t in (0 : ℝ)..2 * Real.pi, g t := by
  simp [angCosCoeffZ]

private lemma realAngCoeff_summand_neg (g : ℝ → ℝ) (n : ℤ) :
    (angCosCoeffZ g (-n)) ^ 2 + (angSinCoeffZ g (-n)) ^ 2 =
      (angCosCoeffZ g n) ^ 2 + (angSinCoeffZ g n) ^ 2 := by
  rw [angCosCoeffZ_neg, angSinCoeffZ_neg]
  ring

private lemma summable_realAngTerm_of_memLp {g : ℝ → ℝ} (hg : MemLp g 2 angMeasure) :
    Summable (fun k : ℕ =>
      (angCosCoeffZ g ((k + 1 : ℕ) : ℤ)) ^ 2 +
        (angSinCoeffZ g ((k + 1 : ℕ) : ℤ)) ^ 2) := by
  have hG : MemLp (fun t : ℝ => (g t : ℂ)) 2 angMeasure := hg.ofReal
  have hP := hasSum_sq_fourierCoeffOn (a := 0) (b := 2 * Real.pi) Real.two_pi_pos hG
  have hterm : ∀ n : ℤ,
      ‖fourierCoeffOn Real.two_pi_pos (fun t : ℝ => (g t : ℂ)) n‖ ^ 2 =
        (1 / (2 * Real.pi)) ^ 2 *
          ((angCosCoeffZ g n) ^ 2 + (angSinCoeffZ g n) ^ 2) := fun n =>
    norm_sq_fourierCoeffOn_ofReal hg n
  have hfun : (fun n : ℤ =>
      ‖fourierCoeffOn Real.two_pi_pos (fun t : ℝ => (g t : ℂ)) n‖ ^ 2) =
    fun n : ℤ => (1 / (2 * Real.pi)) ^ 2 *
      ((angCosCoeffZ g n) ^ 2 + (angSinCoeffZ g n) ^ 2) := funext hterm
  rw [hfun] at hP
  let F : ℤ → ℝ := fun n => (angCosCoeffZ g n) ^ 2 + (angSinCoeffZ g n) ^ 2
  have hc : (1 / (2 * Real.pi)) ^ 2 ≠ 0 := by
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  have hsum_cF : Summable (fun n : ℤ => (1 / (2 * Real.pi)) ^ 2 * F n) := by
    simpa [F] using hP.summable
  have hFsumm : Summable F := by
    have h := hsum_cF.mul_left ((1 / (2 * Real.pi)) ^ 2)⁻¹
    have hfun : (fun n : ℤ => ((1 / (2 * Real.pi)) ^ 2)⁻¹ *
        ((1 / (2 * Real.pi)) ^ 2 * F n)) = F := by
      funext n
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rwa [hfun] at h
  have hij : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) :=
    Nat.cast_injective.comp Nat.succ_injective
  have hcomp := hFsumm.comp_injective (f := F)
    (i := fun n : ℕ => ((n + 1 : ℕ) : ℤ)) hij
  simpa [F, Function.comp_def] using hcomp

private lemma scalar_parseval_of_memLp {g : ℝ → ℝ} (hg : MemLp g 2 angMeasure) :
    (∫ t in (0 : ℝ)..2 * Real.pi, g t ^ 2) =
      (1 / (2 * Real.pi)) * (angCosCoeffZ g 0) ^ 2 +
        (1 / Real.pi) * ∑' k : ℕ,
          ((angCosCoeffZ g ((k + 1 : ℕ) : ℤ)) ^ 2 +
           (angSinCoeffZ g ((k + 1 : ℕ) : ℤ)) ^ 2) := by
  have hG : MemLp (fun t : ℝ => (g t : ℂ)) 2 angMeasure := hg.ofReal
  have hP := hasSum_sq_fourierCoeffOn (a := 0) (b := 2 * Real.pi) Real.two_pi_pos hG
  have hterm : ∀ n : ℤ,
      ‖fourierCoeffOn Real.two_pi_pos (fun t : ℝ => (g t : ℂ)) n‖ ^ 2 =
        (1 / (2 * Real.pi)) ^ 2 *
          ((angCosCoeffZ g n) ^ 2 + (angSinCoeffZ g n) ^ 2) := fun n =>
    norm_sq_fourierCoeffOn_ofReal hg n
  have hint_norm : ∫ x in (0 : ℝ)..2 * Real.pi, ‖(g x : ℂ)‖ ^ 2 =
      ∫ x in (0 : ℝ)..2 * Real.pi, g x ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    change ‖((g x : ℝ) : ℂ)‖ ^ 2 = g x ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hR : ((2 * Real.pi - 0)⁻¹ •
        ∫ x in (0 : ℝ)..2 * Real.pi, ‖(g x : ℂ)‖ ^ 2) =
      (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..2 * Real.pi, g x ^ 2 := by
    rw [hint_norm, sub_zero, one_div, smul_eq_mul]
  have hP' : HasSum
      (fun n : ℤ => (1 / (2 * Real.pi)) ^ 2 *
        ((angCosCoeffZ g n) ^ 2 + (angSinCoeffZ g n) ^ 2))
      ((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..2 * Real.pi, g x ^ 2) := by
    have hfun : (fun n : ℤ =>
        ‖fourierCoeffOn Real.two_pi_pos (fun t : ℝ => (g t : ℂ)) n‖ ^ 2) =
      fun n : ℤ => (1 / (2 * Real.pi)) ^ 2 *
        ((angCosCoeffZ g n) ^ 2 + (angSinCoeffZ g n) ^ 2) := funext hterm
    rw [hfun, hR] at hP
    exact hP
  let F : ℤ → ℝ := fun n => (angCosCoeffZ g n) ^ 2 + (angSinCoeffZ g n) ^ 2
  have hc : (1 / (2 * Real.pi)) ^ 2 ≠ 0 := by
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  have hsum_cF : Summable (fun n : ℤ => (1 / (2 * Real.pi)) ^ 2 * F n) := by
    simpa [F] using hP'.summable
  have hFsumm : Summable F := by
    have h := hsum_cF.mul_left ((1 / (2 * Real.pi)) ^ 2)⁻¹
    have hfun : (fun n : ℤ => ((1 / (2 * Real.pi)) ^ 2)⁻¹ *
        ((1 / (2 * Real.pi)) ^ 2 * F n)) = F := by
      funext n
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rwa [hfun] at h
  have hfsymm : ∀ n : ℤ, F (-n) = F n := fun n => realAngCoeff_summand_neg g n
  have hsum_pos : Summable (fun n : ℕ => F ((n : ℤ) + 1)) := by
    have hij : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) :=
      Nat.cast_injective.comp Nat.succ_injective
    have hcomp := hFsumm.comp_injective (f := F)
      (i := fun n : ℕ => ((n + 1 : ℕ) : ℤ)) hij
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hcomp
  have hsum_neg : Summable (fun n : ℕ => F (-((n : ℤ) + 1))) := by
    have hfun : (fun n : ℕ => F (-((n : ℤ) + 1))) =
        fun n : ℕ => F ((n : ℤ) + 1) := by
      funext n
      exact hfsymm ((n : ℤ) + 1)
    rw [hfun]
    exact hsum_pos
  have hneg_eq : (∑' n : ℕ, F (-((n : ℤ) + 1))) =
      ∑' n : ℕ, F ((n : ℤ) + 1) := by
    apply tsum_congr
    intro n
    exact hfsymm ((n : ℤ) + 1)
  have hsplit := tsum_of_add_one_of_neg_add_one (f := F) hsum_pos hsum_neg
  have hFtsum : (∑' n : ℤ, F n) =
      2 * (∑' n : ℕ, F ((n : ℤ) + 1)) + F 0 := by
    rw [hsplit, hneg_eq]
    ring
  have hF0 : F 0 = (angCosCoeffZ g 0) ^ 2 := by
    simp [F, angSinCoeffZ_zero]
  have hshift_eq : (∑' n : ℕ, F ((n : ℤ) + 1)) =
      ∑' k : ℕ, ((angCosCoeffZ g ((k + 1 : ℕ) : ℤ)) ^ 2 +
        (angSinCoeffZ g ((k + 1 : ℕ) : ℤ)) ^ 2) := by
    apply tsum_congr
    intro n
    simp [F, Nat.cast_add, Nat.cast_one]
  have htsumP : (1 / (2 * Real.pi)) ^ 2 * (∑' n : ℤ, F n) =
      (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..2 * Real.pi, g t ^ 2 := by
    have h1 := hP'.tsum_eq
    rw [tsum_mul_left (f := F)] at h1
    exact h1
  rw [hFtsum, hF0, hshift_eq] at htsumP
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hI : (∫ t in (0 : ℝ)..2 * Real.pi, g t ^ 2) =
      (2 * Real.pi) * ((1 / (2 * Real.pi)) ^ 2 *
        (2 * (∑' k : ℕ, ((angCosCoeffZ g ((k + 1 : ℕ) : ℤ)) ^ 2 +
          (angSinCoeffZ g ((k + 1 : ℕ) : ℤ)) ^ 2)) + (angCosCoeffZ g 0) ^ 2)) := by
    rw [htsumP]
    field_simp [hpi]
  rw [hI]
  field_simp [hpi]
  ring

end ScalarParseval

section TrigIntegrals

private lemma integral_cos_int_mul (k : ℤ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos ((k : ℝ) * t)) =
      if k = 0 then 2 * Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hkc : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.cos x) hkc]
    have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      have h : (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) := by ring
      rw [h, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    simp [integral_cos, hsin, hk]

private lemma integral_sin_int_mul (k : ℤ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.sin ((k : ℝ) * t)) = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hkc : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x) hkc]
    have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
      have h : (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) := by ring
      rw [h, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    simp [integral_sin, hcos]

private lemma integral_cos_nat_mul_mul_cos_nat_mul (m n : ℕ) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      Real.cos ((m : ℝ) * t) * Real.cos ((n : ℝ) * t)) =
      if m = 0 ∧ n = 0 then 2 * Real.pi else if m = n then Real.pi else 0 := by
  have hpt : ∀ t : ℝ, Real.cos ((m : ℝ) * t) * Real.cos ((n : ℝ) * t) =
      (1 / 2 : ℝ) * (Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * t) +
        Real.cos (((m : ℤ) + (n : ℤ) : ℤ) * t)) := by
    intro t
    have h := Real.two_mul_cos_mul_cos ((m : ℝ) * t) ((n : ℝ) * t)
    have hsub : (m : ℝ) * t - (n : ℝ) * t = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t := by
      push_cast; ring
    have hadd : (m : ℝ) * t + (n : ℝ) * t = (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t := by
      push_cast; ring
    rw [hsub, hadd] at h
    linarith [h]
  have hci : IntervalIntegrable
      (fun t : ℝ => Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) volume (0 : ℝ) (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hcj : IntervalIntegrable
      (fun t : ℝ => Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t)) volume (0 : ℝ) (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [show (fun t : ℝ => Real.cos ((m : ℝ) * t) * Real.cos ((n : ℝ) * t)) =
      fun t : ℝ => (1 / 2 : ℝ) * (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) +
        Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t)) from funext hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hci hcj,
    integral_cos_int_mul, integral_cos_int_mul]
  have hsub_iff : (((m : ℤ) - (n : ℤ)) = 0) ↔ m = n := by
    constructor
    · intro h; exact_mod_cast (sub_eq_zero.mp h)
    · intro h; subst h; simp
  have hadd_iff : (((m : ℤ) + (n : ℤ)) = 0) ↔ m = 0 ∧ n = 0 := by
    constructor
    · intro h
      have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      have hn_nonneg : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      have hm0 : (m : ℤ) = 0 := by omega
      have hn0 : (n : ℤ) = 0 := by omega
      exact ⟨by exact_mod_cast hm0, by exact_mod_cast hn0⟩
    · rintro ⟨rfl, rfl⟩; simp
  by_cases hmn : m = n
  · subst hmn
    by_cases hm : m = 0
    · subst hm
      simp [hsub_iff, hadd_iff]
      ring
    · have h2m_ne : ((m : ℤ) + (m : ℤ)) ≠ 0 := by
        intro h; exact hm (hadd_iff.mp h).1
      simp [hm, hsub_iff, hadd_iff, h2m_ne]
  · have hsub_ne : (m : ℤ) - (n : ℤ) ≠ 0 := by
      intro h; exact hmn (hsub_iff.mp h)
    have hadd_ne : (m : ℤ) + (n : ℤ) ≠ 0 := by
      intro h; have h' := hadd_iff.mp h; omega
    have hnot : ¬ (m = 0 ∧ n = 0) := by
      rintro ⟨rfl, rfl⟩; exact hmn rfl
    simp [hmn, hsub_ne, hadd_ne, hnot]

private lemma integral_sin_nat_mul_mul_sin_nat_mul (m n : ℕ) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      Real.sin ((m : ℝ) * t) * Real.sin ((n : ℝ) * t)) =
      if m = n ∧ m ≠ 0 then Real.pi else 0 := by
  have hpt : ∀ t : ℝ, Real.sin ((m : ℝ) * t) * Real.sin ((n : ℝ) * t) =
      (1 / 2 : ℝ) * (Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * t) -
        Real.cos (((m : ℤ) + (n : ℤ) : ℤ) * t)) := by
    intro t
    have h := Real.two_mul_sin_mul_sin ((m : ℝ) * t) ((n : ℝ) * t)
    have hsub : (m : ℝ) * t - (n : ℝ) * t = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t := by
      push_cast; ring
    have hadd : (m : ℝ) * t + (n : ℝ) * t = (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t := by
      push_cast; ring
    rw [hsub, hadd] at h
    linarith [h]
  have hci : IntervalIntegrable
      (fun t : ℝ => Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) volume (0 : ℝ) (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hcj : IntervalIntegrable
      (fun t : ℝ => Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t)) volume (0 : ℝ) (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [show (fun t : ℝ => Real.sin ((m : ℝ) * t) * Real.sin ((n : ℝ) * t)) =
      fun t : ℝ => (1 / 2 : ℝ) * (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) -
        Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t)) from funext hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hci hcj,
    integral_cos_int_mul, integral_cos_int_mul]
  have hsub_iff : (((m : ℤ) - (n : ℤ)) = 0) ↔ m = n := by
    constructor
    · intro h; exact_mod_cast (sub_eq_zero.mp h)
    · intro h; subst h; simp
  have hadd_iff : (((m : ℤ) + (n : ℤ)) = 0) ↔ m = 0 ∧ n = 0 := by
    constructor
    · intro h
      have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      have hn_nonneg : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      have hm0 : (m : ℤ) = 0 := by omega
      have hn0 : (n : ℤ) = 0 := by omega
      exact ⟨by exact_mod_cast hm0, by exact_mod_cast hn0⟩
    · rintro ⟨rfl, rfl⟩; simp
  by_cases hmn : m = n
  · subst hmn
    by_cases hm : m = 0
    · subst hm
      simp [hsub_iff, hadd_iff]
    · have h2m_ne : ((m : ℤ) + (m : ℤ)) ≠ 0 := by
        intro h; exact hm (hadd_iff.mp h).1
      simp [hm, hsub_iff, hadd_iff, h2m_ne]
  · have hsub_ne : (m : ℤ) - (n : ℤ) ≠ 0 := by
      intro h; exact hmn (hsub_iff.mp h)
    have hadd_ne : (m : ℤ) + (n : ℤ) ≠ 0 := by
      intro h; have h' := hadd_iff.mp h; omega
    have hnot : ¬ (m = 0 ∧ n = 0) := by
      rintro ⟨rfl, rfl⟩; exact hmn rfl
    simp [hmn, hsub_ne, hadd_ne, hnot]

private lemma integral_cos_nat_mul_mul_sin_nat_mul (m n : ℕ) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      Real.cos ((m : ℝ) * t) * Real.sin ((n : ℝ) * t)) = 0 := by
  have hpt : ∀ t : ℝ, Real.cos ((m : ℝ) * t) * Real.sin ((n : ℝ) * t) =
      (1 / 2 : ℝ) * (Real.sin (((n : ℤ) - (m : ℤ) : ℤ) * t) +
        Real.sin (((n : ℤ) + (m : ℤ) : ℤ) * t)) := by
    intro t
    have h := Real.two_mul_sin_mul_cos ((n : ℝ) * t) ((m : ℝ) * t)
    have hsub : (n : ℝ) * t - (m : ℝ) * t = (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t := by
      push_cast; ring
    have hadd : (n : ℝ) * t + (m : ℝ) * t = (((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * t := by
      push_cast; ring
    rw [hsub, hadd] at h
    have hcomm : Real.sin ((n : ℝ) * t) * Real.cos ((m : ℝ) * t) =
        Real.cos ((m : ℝ) * t) * Real.sin ((n : ℝ) * t) := by ring
    linarith [h]
  have hci : IntervalIntegrable
      (fun t : ℝ => Real.sin ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) volume (0 : ℝ) (2 * Real.pi) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hcj : IntervalIntegrable
      (fun t : ℝ => Real.sin ((((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * t)) volume (0 : ℝ) (2 * Real.pi) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [show (fun t : ℝ => Real.cos ((m : ℝ) * t) * Real.sin ((n : ℝ) * t)) =
      fun t : ℝ => (1 / 2 : ℝ) * (Real.sin ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) +
        Real.sin ((((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * t)) from funext hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hci hcj,
    integral_sin_int_mul, integral_sin_int_mul]
  ring

end TrigIntegrals

section VectorParseval

/-- Angular cosine slice with frequency `n : ℤ`. -/
def angCosSlice (e : RealConeIndex κ ι ≃ Fin d) (a : κ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (f : Lp ℝ 2 (volume.restrict Ω))
    (n : ℤ) : E d → ℝ :=
  angSlice e a f (fun t : ℝ => Real.cos ((n : ℝ) * t))

/-- Angular sine slice with frequency `n : ℤ`. -/
def angSinSlice (e : RealConeIndex κ ι ≃ Fin d) (a : κ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (f : Lp ℝ 2 (volume.restrict Ω))
    (n : ℤ) : E d → ℝ :=
  angSlice e a f (fun t : ℝ => Real.sin ((n : ℝ) * t))

private lemma continuous_cos_freq (n : ℤ) :
    Continuous fun t : ℝ => Real.cos ((n : ℝ) * t) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

private lemma continuous_sin_freq (n : ℤ) :
    Continuous fun t : ℝ => Real.sin ((n : ℝ) * t) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

include hΩ hinv in
lemma memLp_angCosSlice (f : Lp ℝ 2 (volume.restrict Ω)) (n : ℤ) :
    MemLp (angCosSlice e a f n) 2 (volume.restrict Ω) :=
  memLp_angSlice e a hΩ hinv f (continuous_cos_freq n)

include hΩ hinv in
lemma memLp_angSinSlice (f : Lp ℝ 2 (volume.restrict Ω)) (n : ℤ) :
    MemLp (angSinSlice e a f n) 2 (volume.restrict Ω) :=
  memLp_angSlice e a hΩ hinv f (continuous_sin_freq n)

include hΩ hinv in
lemma integrable_angCosSlice_sq (f : Lp ℝ 2 (volume.restrict Ω)) (n : ℤ) :
    Integrable (fun x : E d => (angCosSlice e a f n x) ^ 2) (volume.restrict Ω) := by
  have hmem := memLp_angCosSlice e a hΩ hinv f n
  exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem

include hΩ hinv in
lemma integrable_angSinSlice_sq (f : Lp ℝ 2 (volume.restrict Ω)) (n : ℤ) :
    Integrable (fun x : E d => (angSinSlice e a f n x) ^ 2) (volume.restrict Ω) := by
  have hmem := memLp_angSinSlice e a hΩ hinv f n
  exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem

include hΩ hinv in
lemma integral_angCosSlice_sq_eq_norm_toLp (f : Lp ℝ 2 (volume.restrict Ω)) (n : ℤ) :
    (∫ x : E d, (angCosSlice e a f n x) ^ 2 ∂(volume.restrict Ω)) =
      ‖(memLp_angCosSlice e a hΩ hinv f n).toLp (angCosSlice e a f n)‖ ^ 2 :=
  integral_sq_eq_norm_toLp (memLp_angCosSlice e a hΩ hinv f n)

include hΩ hinv in
lemma integral_angSinSlice_sq_eq_norm_toLp (f : Lp ℝ 2 (volume.restrict Ω)) (n : ℤ) :
    (∫ x : E d, (angSinSlice e a f n x) ^ 2 ∂(volume.restrict Ω)) =
      ‖(memLp_angSinSlice e a hΩ hinv f n).toLp (angSinSlice e a f n)‖ ^ 2 :=
  integral_sq_eq_norm_toLp (memLp_angSinSlice e a hΩ hinv f n)

include hΩ hinv in
lemma cosCoeff_eq_angCosSlice_ae (f : Lp ℝ 2 (volume.restrict Ω)) (k : ℕ) :
    (cosCoeff k (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) : Lp ℝ 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω]
      angCosSlice e a f (k : ℤ) := by
  simpa [angCosSlice, Int.cast_natCast] using cosCoeff_eq_angSlice_ae e a hΩ hinv f k

include hΩ hinv in
lemma sinCoeff_eq_angSinSlice_ae (f : Lp ℝ 2 (volume.restrict Ω)) (k : ℕ) :
    (sinCoeff k (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) : Lp ℝ 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω]
      angSinSlice e a f (k : ℤ) := by
  simpa [angSinSlice, Int.cast_natCast] using sinCoeff_eq_angSlice_ae e a hΩ hinv f k

include hΩ hinv in
lemma scalar_parseval_angSlice_ae (f : Lp ℝ 2 (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      (∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure) =
        (1 / (2 * Real.pi)) * (angCosSlice e a f 0 x) ^ 2 +
          (1 / Real.pi) * ∑' k : ℕ,
            ((angCosSlice e a f ((k + 1 : ℕ) : ℤ) x) ^ 2 +
              (angSinSlice e a f ((k + 1 : ℕ) : ℤ) x) ^ 2) := by
  filter_upwards [ae_memLp_rotSlice e a hΩ hinv f] with x hx
  have h := scalar_parseval_of_memLp hx
  have hptc : ∀ n : ℤ,
      angCosCoeffZ (fun t : ℝ => f (rotE e a t x)) n = angCosSlice e a f n x := by
    intro n
    simpa [angCosSlice] using angCosCoeffZ_rotSlice e a f x n
  have hpts : ∀ n : ℤ,
      angSinCoeffZ (fun t : ℝ => f (rotE e a t x)) n = angSinSlice e a f n x := by
    intro n
    simpa [angSinSlice] using angSinCoeffZ_rotSlice e a f x n
  simp_rw [hptc, hpts] at h
  rw [← intervalIntegral_eq_angMeasure (fun t : ℝ => (f (rotE e a t x)) ^ 2)]
  exact h

/-- One summand in the Parseval series: `|c_{k+1}|² + |s_{k+1}|²`. -/
def angModeTerm (e : RealConeIndex κ ι ≃ Fin d) (a : κ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (f : Lp ℝ 2 (volume.restrict Ω))
    (k : ℕ) : E d → ℝ :=
  fun x => (angCosSlice e a f ((k + 1 : ℕ) : ℤ) x) ^ 2 +
    (angSinSlice e a f ((k + 1 : ℕ) : ℤ) x) ^ 2

include hΩ hinv in
lemma aestronglyMeasurable_angModeTerm (f : Lp ℝ 2 (volume.restrict Ω)) (k : ℕ) :
    AEStronglyMeasurable (angModeTerm e a f k) (volume.restrict Ω) := by
  have hc : AEStronglyMeasurable
      (fun x : E d => (angCosSlice e a f ((k + 1 : ℕ) : ℤ) x) ^ 2)
      (volume.restrict Ω) :=
    (memLp_angCosSlice e a hΩ hinv f ((k + 1 : ℕ) : ℤ)).aestronglyMeasurable.pow 2
  have hs : AEStronglyMeasurable
      (fun x : E d => (angSinSlice e a f ((k + 1 : ℕ) : ℤ) x) ^ 2)
      (volume.restrict Ω) :=
    (memLp_angSinSlice e a hΩ hinv f ((k + 1 : ℕ) : ℤ)).aestronglyMeasurable.pow 2
  have h := hc.add hs
  convert h using 1
  funext x
  simp [angModeTerm]

include hΩ hinv in
lemma integrable_angModeTerm (f : Lp ℝ 2 (volume.restrict Ω)) (k : ℕ) :
    Integrable (angModeTerm e a f k) (volume.restrict Ω) := by
  have hc := integrable_angCosSlice_sq e a hΩ hinv f ((k + 1 : ℕ) : ℤ)
  have hs := integrable_angSinSlice_sq e a hΩ hinv f ((k + 1 : ℕ) : ℤ)
  have h := hc.add hs
  convert h using 1
  funext x
  simp [angModeTerm]

include hΩ hinv in
lemma summable_angModeTerm_ae (f : Lp ℝ 2 (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω), Summable (fun k : ℕ => angModeTerm e a f k x) := by
  filter_upwards [ae_memLp_rotSlice e a hΩ hinv f] with x hx
  have hs := summable_realAngTerm_of_memLp hx
  have hptc : ∀ n : ℤ,
      angCosCoeffZ (fun t : ℝ => f (rotE e a t x)) n = angCosSlice e a f n x := by
    intro n
    simpa [angCosSlice] using angCosCoeffZ_rotSlice e a f x n
  have hpts : ∀ n : ℤ,
      angSinCoeffZ (fun t : ℝ => f (rotE e a t x)) n = angSinSlice e a f n x := by
    intro n
    simpa [angSinSlice] using angSinCoeffZ_rotSlice e a f x n
  simp_rw [hptc, hpts] at hs
  simpa [angModeTerm] using hs

include hΩ hinv in
lemma angModeTerm_tsum_ae (f : Lp ℝ 2 (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      (∑' k : ℕ, angModeTerm e a f k x) =
        Real.pi * (∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure) -
          (1 / 2) * (angCosSlice e a f 0 x) ^ 2 := by
  filter_upwards [scalar_parseval_angSlice_ae e a hΩ hinv f] with x hx
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let I : ℝ := ∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure
  let c0 : ℝ := angCosSlice e a f 0 x
  let S : ℝ := ∑' k : ℕ, angModeTerm e a f k x
  have hx' : I = (1 / (2 * Real.pi)) * c0 ^ 2 + (1 / Real.pi) * S := by
    simpa [I, c0, S, angModeTerm, Nat.cast_add, Nat.cast_one] using hx
  have hmul : 2 * Real.pi * I = c0 ^ 2 + 2 * S := by
    rw [hx']
    field_simp [hpi]
  have hcalc : S = Real.pi * I - (1 / 2) * c0 ^ 2 := by
    calc S = (1 / 2) * (c0 ^ 2 + 2 * S) - (1 / 2) * c0 ^ 2 := by ring
      _ = (1 / 2) * (2 * Real.pi * I) - (1 / 2) * c0 ^ 2 := by rw [hmul]
      _ = Real.pi * I - (1 / 2) * c0 ^ 2 := by ring
  simpa [I, c0, S] using hcalc

include hΩ hinv in
lemma integrable_angModeTerm_tsum (f : Lp ℝ 2 (volume.restrict Ω)) :
    Integrable (fun x : E d => ∑' k : ℕ, angModeTerm e a f k x) (volume.restrict Ω) := by
  have hI : Integrable (fun x : E d =>
      Real.pi * (∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure) -
        (1 / 2) * (angCosSlice e a f 0 x) ^ 2) (volume.restrict Ω) :=
    ((integrable_integral_rotSlice_sq e a hΩ hinv f).const_mul Real.pi).sub
      ((integrable_angCosSlice_sq e a hΩ hinv f 0).const_mul (1 / 2))
  refine hI.congr ?_
  filter_upwards [angModeTerm_tsum_ae e a hΩ hinv f] with x hx
  exact hx.symm

include hΩ hinv in
lemma hasSum_integral_angModeTerm (f : Lp ℝ 2 (volume.restrict Ω)) :
    HasSum (fun k : ℕ => ∫ x : E d, angModeTerm e a f k x ∂(volume.restrict Ω))
      (∫ x : E d, (∑' k : ℕ, angModeTerm e a f k x) ∂(volume.restrict Ω)) := by
  have hF_meas : ∀ k : ℕ,
      AEStronglyMeasurable (fun x : E d => angModeTerm e a f k x)
        (volume.restrict Ω) := fun k => aestronglyMeasurable_angModeTerm e a hΩ hinv f k
  have h_bound : ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict Ω),
      ‖angModeTerm e a f k x‖ ≤ angModeTerm e a f k x := by
    intro k
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum := summable_angModeTerm_ae e a hΩ hinv f
  refine hasSum_integral_of_dominated_convergence
    (μ := volume.restrict Ω)
    (F := fun k : ℕ => fun x : E d => angModeTerm e a f k x)
    (f := fun x : E d => ∑' k : ℕ, angModeTerm e a f k x)
    (bound := fun k : ℕ => fun x : E d => angModeTerm e a f k x)
    hF_meas h_bound ?_ (integrable_angModeTerm_tsum e a hΩ hinv f) ?_
  · exact hsum
  · filter_upwards [hsum] with x hx
    exact hx.hasSum

include hΩ hinv in
lemma scalar_parseval_angModeTerm_ae (f : Lp ℝ 2 (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      (∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure) =
        (1 / (2 * Real.pi)) * (angCosSlice e a f 0 x) ^ 2 +
          (1 / Real.pi) * (∑' k : ℕ, angModeTerm e a f k x) := by
  filter_upwards [scalar_parseval_angSlice_ae e a hΩ hinv f] with x hx
  simpa [angModeTerm] using hx

include hΩ hinv in
lemma integral_angModeTerm_eq_norm_modes (f : Lp ℝ 2 (volume.restrict Ω)) (k : ℕ) :
    (∫ x : E d, angModeTerm e a f k x ∂(volume.restrict Ω)) =
      ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 +
        ‖sinCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 := by
  have hCosMem := memLp_angCosSlice e a hΩ hinv f (((k + 1 : ℕ) : ℤ))
  have hSinMem := memLp_angSinSlice e a hΩ hinv f (((k + 1 : ℕ) : ℤ))
  have hCosInt := integrable_angCosSlice_sq e a hΩ hinv f (((k + 1 : ℕ) : ℤ))
  have hSinInt := integrable_angSinSlice_sq e a hΩ hinv f (((k + 1 : ℕ) : ℤ))
  have hsplit : (fun x : E d => angModeTerm e a f k x) =
      fun x : E d => (angCosSlice e a f (((k + 1 : ℕ) : ℤ)) x) ^ 2 +
        (angSinSlice e a f (((k + 1 : ℕ) : ℤ)) x) ^ 2 := rfl
  rw [hsplit, integral_add hCosInt hSinInt]
  have hcos_norm := integral_angCosSlice_sq_eq_norm_toLp e a hΩ hinv f (((k + 1 : ℕ) : ℤ))
  have hsin_norm := integral_angSinSlice_sq_eq_norm_toLp e a hΩ hinv f (((k + 1 : ℕ) : ℤ))
  rw [hcos_norm, hsin_norm]
  have hcos_ae := cosCoeff_eq_angCosSlice_ae e a hΩ hinv f (k + 1)
  have hsin_ae := sinCoeff_eq_angSinSlice_ae e a hΩ hinv f (k + 1)
  have hcos_eq : (cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) :
      Lp ℝ 2 (volume.restrict Ω)) = hCosMem.toLp (angCosSlice e a f (((k + 1 : ℕ) : ℤ))) := by
    apply Lp.ext
    filter_upwards [hcos_ae, hCosMem.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  have hsin_eq : (sinCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) :
      Lp ℝ 2 (volume.restrict Ω)) = hSinMem.toLp (angSinSlice e a f (((k + 1 : ℕ) : ℤ))) := by
    apply Lp.ext
    filter_upwards [hsin_ae, hSinMem.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  rw [hcos_eq, hsin_eq]

include hΩ hinv in
lemma integral_angCosSlice_zero_eq_norm_cosCoeff_zero
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    (∫ x : E d, (angCosSlice e a f 0 x) ^ 2 ∂(volume.restrict Ω)) =
      ‖cosCoeff 0 (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 := by
  rw [integral_angCosSlice_sq_eq_norm_toLp e a hΩ hinv f 0]
  have hMem := memLp_angCosSlice e a hΩ hinv f 0
  have hcos_ae := cosCoeff_eq_angCosSlice_ae e a hΩ hinv f 0
  have hcos_eq : (cosCoeff 0 (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) :
      Lp ℝ 2 (volume.restrict Ω)) = hMem.toLp (angCosSlice e a f 0) := by
    apply Lp.ext
    filter_upwards [hcos_ae, hMem.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    simp
  rw [hcos_eq]

include hΩ hinv in
theorem fourierMode_parseval (f : Lp ℝ 2 (volume.restrict Ω)) :
    ‖f‖ ^ 2 =
      (1 / (4 * Real.pi ^ 2)) *
        ‖cosCoeff 0 (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 +
      (1 / (2 * Real.pi ^ 2)) *
        ∑' k : ℕ,
          (‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 +
            ‖sinCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2) := by
  let γ : ℝ → Lp ℝ 2 (volume.restrict Ω) := fun t : ℝ => rotLp e a hΩ hinv ℝ t f
  change ‖f‖ ^ 2 =
      (1 / (4 * Real.pi ^ 2)) * ‖cosCoeff 0 γ‖ ^ 2 +
      (1 / (2 * Real.pi ^ 2)) *
        ∑' k : ℕ, (‖cosCoeff (k + 1) γ‖ ^ 2 + ‖sinCoeff (k + 1) γ‖ ^ 2)
  have hI_int : Integrable (fun x : E d =>
      ∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure) (volume.restrict Ω) :=
    integrable_integral_rotSlice_sq e a hΩ hinv f
  have hA0_int : Integrable (fun x : E d => (angCosSlice e a f 0 x) ^ 2)
      (volume.restrict Ω) :=
    integrable_angCosSlice_sq e a hΩ hinv f 0
  have hTsum_int : Integrable (fun x : E d => ∑' k : ℕ, angModeTerm e a f k x)
      (volume.restrict Ω) :=
    integrable_angModeTerm_tsum e a hΩ hinv f
  have hEqIntegral : (∫ x : E d,
        (∫ t : ℝ, (f (rotE e a t x)) ^ 2 ∂angMeasure) ∂(volume.restrict Ω)) =
      ∫ x : E d, ((1 / (2 * Real.pi)) * (angCosSlice e a f 0 x) ^ 2 +
        (1 / Real.pi) * (∑' k : ℕ, angModeTerm e a f k x)) ∂(volume.restrict Ω) :=
    integral_congr_ae (scalar_parseval_angModeTerm_ae e a hΩ hinv f)
  have h1 : (∫ x : E d, (angCosSlice e a f 0 x) ^ 2 ∂(volume.restrict Ω)) =
      ‖cosCoeff 0 γ‖ ^ 2 := by
    simpa [γ] using integral_angCosSlice_zero_eq_norm_cosCoeff_zero e a hΩ hinv f
  have h2 : (∫ x : E d, (∑' k : ℕ, angModeTerm e a f k x) ∂(volume.restrict Ω)) =
      ∑' k : ℕ, (‖cosCoeff (k + 1) γ‖ ^ 2 + ‖sinCoeff (k + 1) γ‖ ^ 2) := by
    rw [← (hasSum_integral_angModeTerm e a hΩ hinv f).tsum_eq]
    apply tsum_congr
    intro k
    simpa [γ] using integral_angModeTerm_eq_norm_modes e a hΩ hinv f k
  have hmain : 2 * Real.pi * ‖f‖ ^ 2 =
      (1 / (2 * Real.pi)) * ‖cosCoeff 0 γ‖ ^ 2 +
        (1 / Real.pi) * ∑' k : ℕ,
          (‖cosCoeff (k + 1) γ‖ ^ 2 + ‖sinCoeff (k + 1) γ‖ ^ 2) := by
    rw [← integral_integral_rotSlice_sq e a hΩ hinv f]
    rw [hEqIntegral]
    rw [integral_add (hA0_int.const_mul (1 / (2 * Real.pi)))
      (hTsum_int.const_mul (1 / Real.pi))]
    rw [integral_const_mul, integral_const_mul, h1, h2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc ‖f‖ ^ 2 = (2 * Real.pi)⁻¹ * (2 * Real.pi * ‖f‖ ^ 2) := by
        field_simp [hpi]
    _ = (2 * Real.pi)⁻¹ * ((1 / (2 * Real.pi)) * ‖cosCoeff 0 γ‖ ^ 2 +
          (1 / Real.pi) * ∑' k : ℕ,
            (‖cosCoeff (k + 1) γ‖ ^ 2 + ‖sinCoeff (k + 1) γ‖ ^ 2)) := by
        rw [hmain]
    _ = (1 / (4 * Real.pi ^ 2)) * ‖cosCoeff 0 γ‖ ^ 2 +
          (1 / (2 * Real.pi ^ 2)) *
            ∑' k : ℕ, (‖cosCoeff (k + 1) γ‖ ^ 2 + ‖sinCoeff (k + 1) γ‖ ^ 2) := by
        field_simp [hpi]
        ring

include hΩ hinv in
lemma hasSum_mode_norm_sq (f : Lp ℝ 2 (volume.restrict Ω)) :
    HasSum (fun k : ℕ =>
      ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 +
        ‖sinCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2)
      (∫ x : E d, (∑' k : ℕ, angModeTerm e a f k x) ∂(volume.restrict Ω)) := by
  have h := hasSum_integral_angModeTerm e a hΩ hinv f
  simpa only [integral_angModeTerm_eq_norm_modes e a hΩ hinv f] using h

include hΩ hinv in
lemma summable_mode_norm_sq (f : Lp ℝ 2 (volume.restrict Ω)) :
    Summable (fun k : ℕ =>
      ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 +
        ‖sinCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2) :=
  (hasSum_mode_norm_sq e a hΩ hinv f).summable

end VectorParseval

section Orthogonality

private lemma inner_rotLp_self_even (f : Lp ℝ 2 (volume.restrict Ω)) (t : ℝ) :
    inner ℝ f (rotLp e a hΩ hinv ℝ (-t) f) =
      inner ℝ f (rotLp e a hΩ hinv ℝ t f) := by
  have hcomp : rotLp e a hΩ hinv ℝ t (rotLp e a hΩ hinv ℝ (-t) f) = f := by
    rw [rotLp_rotLp, neg_add_cancel, rotLp_zero]
  have hmap := (rotLp e a hΩ hinv ℝ t).inner_map_map f (rotLp e a hΩ hinv ℝ (-t) f)
  rw [hcomp, real_inner_comm] at hmap
  exact hmap.symm

private lemma sin_nat_mul_two_pi_sub (k : ℕ) (t : ℝ) :
    Real.sin ((k : ℝ) * (2 * Real.pi - t)) = - Real.sin ((k : ℝ) * t) := by
  have harg : (k : ℝ) * (2 * Real.pi - t) =
      (k : ℝ) * (2 * Real.pi) - (k : ℝ) * t := by ring
  have hsin2pi : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    have h := Real.sin_add_nat_mul_two_pi 0 k
    simpa [zero_add] using h
  have hcos2pi : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
    have h := Real.cos_add_nat_mul_two_pi 0 k
    simpa [zero_add] using h
  rw [harg, Real.sin_sub, hsin2pi, hcos2pi]
  ring

include hΩ hinv in
lemma inner_sinCoeff_self_zero (f : Lp ℝ 2 (volume.restrict Ω)) (k : ℕ) :
    inner ℝ f (sinCoeff k (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)) = 0 := by
  have hγ : Continuous (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) :=
    continuous_rotLp e a hΩ hinv ℝ f
  have hclm := clm_angCoeff (innerSL ℝ f) (continuous_sin_mul k) hγ
  simp only [innerSL_apply_apply] at hclm
  rw [hclm]
  simp only [angCoeff, smul_eq_mul]
  let g : ℝ → ℝ := fun t : ℝ =>
    Real.sin ((k : ℝ) * t) * inner ℝ f (rotLp e a hΩ hinv ℝ t f)
  have hg_symm : ∀ t : ℝ, g (2 * Real.pi - t) = -g t := by
    intro t
    have hper : rotLp e a hΩ hinv ℝ (2 * Real.pi - t) f =
        rotLp e a hΩ hinv ℝ (-t) f := by
      rw [show 2 * Real.pi - t = (-t) + 2 * Real.pi by ring, rotLp_add_two_pi]
    have hinner : inner ℝ f (rotLp e a hΩ hinv ℝ (2 * Real.pi - t) f) =
        inner ℝ f (rotLp e a hΩ hinv ℝ t f) := by
      rw [hper]
      exact inner_rotLp_self_even e a hΩ hinv f t
    simp only [g, sin_nat_mul_two_pi_sub, hinner, neg_mul]
  have hsymm : (∫ t in (0 : ℝ)..2 * Real.pi, g (2 * Real.pi - t)) =
      ∫ t in (0 : ℝ)..2 * Real.pi, g t := by
    rw [intervalIntegral.integral_comp_sub_left g (2 * Real.pi)]
    have h1 : (2 * Real.pi - 2 * Real.pi) = (0 : ℝ) := by ring
    have h2 : (2 * Real.pi - 0) = 2 * Real.pi := by ring
    rw [h1, h2]
  have hneg : (∫ t in (0 : ℝ)..2 * Real.pi, g (2 * Real.pi - t)) =
      - ∫ t in (0 : ℝ)..2 * Real.pi, g t := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    exact hg_symm t
  have hzero : (∫ t in (0 : ℝ)..2 * Real.pi, g t) = 0 := by
    have h := hsymm.symm.trans hneg
    linarith
  exact hzero

private lemma inner_rotLp_eq_inner_neg (f g : Lp ℝ 2 (volume.restrict Ω)) (t : ℝ) :
    inner ℝ g (rotLp e a hΩ hinv ℝ t f) =
      inner ℝ (rotLp e a hΩ hinv ℝ (-t) g) f := by
  have hcomp : rotLp e a hΩ hinv ℝ t (rotLp e a hΩ hinv ℝ (-t) g) = g := by
    rw [rotLp_rotLp, neg_add_cancel, rotLp_zero]
  calc inner ℝ g (rotLp e a hΩ hinv ℝ t f)
      = inner ℝ (rotLp e a hΩ hinv ℝ t (rotLp e a hΩ hinv ℝ (-t) g))
          (rotLp e a hΩ hinv ℝ t f) := by rw [hcomp]
    _ = inner ℝ (rotLp e a hΩ hinv ℝ (-t) g) f :=
        (rotLp e a hΩ hinv ℝ t).inner_map_map _ _

include hΩ hinv in
lemma inner_cosCoeff_rotLp (f : Lp ℝ 2 (volume.restrict Ω)) (l : ℕ) (t : ℝ) :
    inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f))
        (rotLp e a hΩ hinv ℝ t f) =
      Real.cos ((l : ℝ) * t) *
        inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) f := by
  have h := inner_rotLp_eq_inner_neg e a hΩ hinv f
    (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) t
  rw [h, rotLp_cosCoeff e a hΩ hinv l (-t) f]
  have hcos : Real.cos ((l : ℝ) * (-t)) = Real.cos ((l : ℝ) * t) := by
    rw [mul_neg, Real.cos_neg]
  have hsin : Real.sin ((l : ℝ) * (-t)) = -Real.sin ((l : ℝ) * t) := by
    rw [mul_neg, Real.sin_neg]
  have hB : inner ℝ (sinCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) f = 0 := by
    rw [real_inner_comm]
    exact inner_sinCoeff_self_zero e a hΩ hinv f l
  rw [hcos, hsin]
  simp only [inner_add_left, real_inner_smul_left]
  rw [hB]
  ring

include hΩ hinv in
lemma inner_sinCoeff_rotLp (f : Lp ℝ 2 (volume.restrict Ω)) (l : ℕ) (t : ℝ) :
    inner ℝ (sinCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f))
        (rotLp e a hΩ hinv ℝ t f) =
      Real.sin ((l : ℝ) * t) *
        inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) f := by
  have h := inner_rotLp_eq_inner_neg e a hΩ hinv f
    (sinCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) t
  rw [h, rotLp_sinCoeff e a hΩ hinv l (-t) f]
  have hcos : Real.cos ((l : ℝ) * (-t)) = Real.cos ((l : ℝ) * t) := by
    rw [mul_neg, Real.cos_neg]
  have hsin : Real.sin ((l : ℝ) * (-t)) = -Real.sin ((l : ℝ) * t) := by
    rw [mul_neg, Real.sin_neg]
  have hB : inner ℝ (sinCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) f = 0 := by
    rw [real_inner_comm]
    exact inner_sinCoeff_self_zero e a hΩ hinv f l
  rw [hcos, hsin]
  simp only [inner_sub_left, real_inner_smul_left]
  rw [hB]
  ring

include hΩ hinv in
lemma inner_cosCoeff_cosCoeff (f : Lp ℝ 2 (volume.restrict Ω)) (k l : ℕ) :
    inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f))
        (cosCoeff k (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) =
      (if k = 0 ∧ l = 0 then 2 * Real.pi else if k = l then Real.pi else 0) *
        inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) f := by
  have hγ : Continuous (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) :=
    continuous_rotLp e a hΩ hinv ℝ f
  have hclm := clm_angCoeff (innerSL ℝ
    (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)))
    (continuous_cos_mul k) hγ
  simp only [innerSL_apply_apply] at hclm
  rw [hclm]
  change (∫ t in (0 : ℝ)..2 * Real.pi,
      Real.cos ((k : ℝ) * t) *
        inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f))
          (rotLp e a hΩ hinv ℝ t f)) =
    (if k = 0 ∧ l = 0 then 2 * Real.pi else if k = l then Real.pi else 0) *
      inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) f
  have hpt : ∀ t : ℝ,
      Real.cos ((k : ℝ) * t) *
        inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f))
          (rotLp e a hΩ hinv ℝ t f) =
      (inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) f) *
        (Real.cos ((k : ℝ) * t) * Real.cos ((l : ℝ) * t)) := by
    intro t
    rw [inner_cosCoeff_rotLp e a hΩ hinv f l t]
    ring
  rw [intervalIntegral.integral_congr (fun t ht => hpt t)]
  rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul_mul_cos_nat_mul k l, mul_comm]

include hΩ hinv in
lemma inner_cosCoeff_sinCoeff (f : Lp ℝ 2 (volume.restrict Ω)) (k l : ℕ) :
    inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f))
        (sinCoeff k (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) = 0 := by
  have hγ : Continuous (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) :=
    continuous_rotLp e a hΩ hinv ℝ f
  have hclm := clm_angCoeff (innerSL ℝ
    (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)))
    (continuous_sin_mul k) hγ
  simp only [innerSL_apply_apply] at hclm
  rw [hclm]
  change (∫ t in (0 : ℝ)..2 * Real.pi,
      Real.sin ((k : ℝ) * t) *
        inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f))
          (rotLp e a hΩ hinv ℝ t f)) = 0
  have hpt : ∀ t : ℝ,
      Real.sin ((k : ℝ) * t) *
        inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f))
          (rotLp e a hΩ hinv ℝ t f) =
      (inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) f) *
        (Real.cos ((l : ℝ) * t) * Real.sin ((k : ℝ) * t)) := by
    intro t
    rw [inner_cosCoeff_rotLp e a hΩ hinv f l t]
    ring
  rw [intervalIntegral.integral_congr (fun t ht => hpt t)]
  rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul_mul_sin_nat_mul l k]
  ring


include hΩ hinv in
lemma norm_sinCoeff_eq_norm_cosCoeff (f : Lp ℝ 2 (volume.restrict Ω)) {k : ℕ} (hk : k ≠ 0) :
    ‖sinCoeff k (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ =
      ‖cosCoeff k (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  let s : ℝ := Real.pi / (2 * (k : ℝ))
  have hs : (k : ℝ) * s = Real.pi / 2 := by
    dsimp [s]
    field_simp [hkR]
  have h := rotLp_cosCoeff e a hΩ hinv k s f
  have hcos : Real.cos ((k : ℝ) * s) = 0 := by rw [hs, Real.cos_pi_div_two]
  have hsin : Real.sin ((k : ℝ) * s) = 1 := by rw [hs, Real.sin_pi_div_two]
  rw [hcos, hsin, zero_smul, one_smul, zero_add] at h
  have hnorm := (rotLp e a hΩ hinv ℝ s).norm_map
    (cosCoeff k (fun t : ℝ => rotLp e a hΩ hinv ℝ t f))
  rw [h] at hnorm
  exact hnorm

include hΩ hinv in
lemma fourierMode_parseval_cos (f : Lp ℝ 2 (volume.restrict Ω)) :
    ‖f‖ ^ 2 =
      (1 / (4 * Real.pi ^ 2)) *
        ‖cosCoeff 0 (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 +
      (1 / Real.pi ^ 2) *
        ∑' k : ℕ,
          ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 := by
  have h := fourierMode_parseval e a hΩ hinv f
  have hsumm_total := summable_mode_norm_sq e a hΩ hinv f
  have hsumm_cos : Summable (fun k : ℕ =>
      ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_ hsumm_total
    intro k
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsumm_sin : Summable (fun k : ℕ =>
      ‖sinCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_ hsumm_total
    intro k
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hsin_eq : (fun k : ℕ =>
      ‖sinCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2) =
      fun k : ℕ =>
        ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 := by
    funext k
    rw [norm_sinCoeff_eq_norm_cosCoeff e a hΩ hinv f (Nat.succ_ne_zero k)]
  have hsum_eq : (∑' k : ℕ,
      (‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 +
        ‖sinCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2)) =
      2 * ∑' k : ℕ,
        ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 := by
    calc (∑' k : ℕ,
        (‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 +
          ‖sinCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2))
        = (∑' k : ℕ,
            ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2) +
          (∑' k : ℕ,
            ‖sinCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2) :=
          hsumm_cos.tsum_add hsumm_sin
      _ = (∑' k : ℕ,
            ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2) +
          (∑' k : ℕ,
            ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2) := by
          rw [hsin_eq]
      _ = 2 * ∑' k : ℕ,
            ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 := by
          ring
  rw [h, hsum_eq]
  field_simp [Real.pi_ne_zero]

include hΩ hinv in
lemma norm_sq_cosCoeff_eq (f : Lp ℝ 2 (volume.restrict Ω)) (k : ℕ) :
    ‖cosCoeff k (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)‖ ^ 2 =
      (if k = 0 then 2 * Real.pi else Real.pi) *
        inner ℝ (cosCoeff k (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) f := by
  have h := inner_cosCoeff_cosCoeff e a hΩ hinv f k k
  rw [← real_inner_self_eq_norm_sq (cosCoeff k (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)), h]
  by_cases hk : k = 0 <;> simp [hk]

include hΩ hinv in
lemma inner_cosCoeff_cosCoeff_of_ne (f : Lp ℝ 2 (volume.restrict Ω)) {k l : ℕ} (hkl : k ≠ l) :
    inner ℝ (cosCoeff l (fun s : ℝ => rotLp e a hΩ hinv ℝ s f))
      (cosCoeff k (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) = 0 := by
  rw [inner_cosCoeff_cosCoeff e a hΩ hinv f k l]
  have hnot : ¬ (k = 0 ∧ l = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hkl rfl
  simp [hkl, hnot]

include hΩ hinv in
lemma inner_f_cosCoeff_eq (f : Lp ℝ 2 (volume.restrict Ω)) (k : ℕ) :
    inner ℝ f (cosCoeff k (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)) =
      if k = 0 then (1 / (2 * Real.pi)) *
          ‖cosCoeff 0 (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)‖ ^ 2
        else (1 / Real.pi) *
          ‖cosCoeff k (fun s : ℝ => rotLp e a hΩ hinv ℝ s f)‖ ^ 2 := by
  have hnorm := norm_sq_cosCoeff_eq e a hΩ hinv f k
  rw [real_inner_comm]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hk : k = 0
  · subst hk
    simp only [if_true] at hnorm ⊢
    rw [hnorm]
    field_simp [hpi]
  · simp only [if_neg hk] at hnorm ⊢
    rw [hnorm]
    field_simp [hpi]

end Orthogonality

section Expansion

/-- The partial sum of the cosine Fourier series of `f`, at angle `0`. -/
noncomputable def fourierPartialSum (e : RealConeIndex κ ι ≃ Fin d) (a : κ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hinv : ∀ t, rotE e a t ⁻¹' Ω = Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) (N : ℕ) : Lp ℝ 2 (volume.restrict Ω) :=
  (1 / (2 * Real.pi)) •
      cosCoeff 0 (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) +
    (1 / Real.pi) •
      ∑ k ∈ Finset.range N,
        cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)

include hΩ hinv in
lemma inner_partialSum_C_next (f : Lp ℝ 2 (volume.restrict Ω)) (N : ℕ) :
    inner ℝ (fourierPartialSum e a hΩ hinv f N)
      (cosCoeff (N + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)) = 0 := by
  unfold fourierPartialSum
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hC0 : inner ℝ
      (cosCoeff 0 (fun t : ℝ => rotLp e a hΩ hinv ℝ t f))
      (cosCoeff (N + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)) = 0 := by
    exact inner_cosCoeff_cosCoeff_of_ne e a hΩ hinv f (k := N + 1) (l := 0) (by omega)
  have hSum : inner ℝ
      (∑ k ∈ Finset.range N,
        cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f))
      (cosCoeff (N + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)) = 0 := by
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro k hk
    have hklt : k < N := Finset.mem_range.mp hk
    exact inner_cosCoeff_cosCoeff_of_ne e a hΩ hinv f (k := N + 1) (l := k + 1) (by omega)
  rw [hC0, hSum]
  ring

include hΩ hinv in
lemma norm_sq_fourierPartialSum (f : Lp ℝ 2 (volume.restrict Ω)) (N : ℕ) :
    ‖fourierPartialSum e a hΩ hinv f N‖ ^ 2 =
      (1 / (4 * Real.pi ^ 2)) *
        ‖cosCoeff 0 (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 +
      (1 / Real.pi ^ 2) *
        ∑ k ∈ Finset.range N,
          ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 := by
  induction N with
  | zero =>
      unfold fourierPartialSum
      simp only [Finset.range_zero, Finset.sum_empty, smul_zero, add_zero]
      rw [norm_smul, mul_pow]
      have hcoef : ‖(1 / (2 * Real.pi) : ℝ)‖ ^ 2 = 1 / (4 * Real.pi ^ 2) := by
        rw [Real.norm_eq_abs, sq_abs]
        field_simp [Real.pi_ne_zero]
        ring
      rw [hcoef]
      simp
  | succ N ih =>
      have hsplit : fourierPartialSum e a hΩ hinv f (N + 1) =
          fourierPartialSum e a hΩ hinv f N +
            (1 / Real.pi) • cosCoeff (N + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f) := by
        unfold fourierPartialSum
        rw [Finset.sum_range_succ, smul_add]
        abel
      rw [hsplit]
      have horth : inner ℝ (fourierPartialSum e a hΩ hinv f N)
          ((1 / Real.pi) • cosCoeff (N + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)) = 0 := by
        rw [real_inner_smul_right, inner_partialSum_C_next e a hΩ hinv f N, mul_zero]
      rw [norm_add_sq_real, horth, norm_smul, mul_pow]
      have hcoef : ‖(1 / Real.pi : ℝ)‖ ^ 2 = 1 / Real.pi ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        field_simp [Real.pi_ne_zero]
      rw [hcoef, ih, Finset.sum_range_succ, mul_add]
      ring

include hΩ hinv in
lemma inner_f_fourierPartialSum (f : Lp ℝ 2 (volume.restrict Ω)) (N : ℕ) :
    inner ℝ f (fourierPartialSum e a hΩ hinv f N) =
      ‖fourierPartialSum e a hΩ hinv f N‖ ^ 2 := by
  rw [norm_sq_fourierPartialSum]
  unfold fourierPartialSum
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sum]
  have h0 : inner ℝ f
      (cosCoeff 0 (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)) =
      (1 / (2 * Real.pi)) *
        ‖cosCoeff 0 (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 := by
    simpa using inner_f_cosCoeff_eq e a hΩ hinv f 0
  have hsum : (∑ k ∈ Finset.range N,
      inner ℝ f (cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f))) =
      (1 / Real.pi) *
        ∑ k ∈ Finset.range N,
          ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simpa [hkne] using inner_f_cosCoeff_eq e a hΩ hinv f (k + 1)
  rw [h0, hsum]
  field_simp [Real.pi_ne_zero]
  ring

include hΩ hinv in
lemma norm_sq_sub_fourierPartialSum (f : Lp ℝ 2 (volume.restrict Ω)) (N : ℕ) :
    ‖f - fourierPartialSum e a hΩ hinv f N‖ ^ 2 =
      ‖f‖ ^ 2 - ‖fourierPartialSum e a hΩ hinv f N‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_f_fourierPartialSum]
  ring

include hΩ hinv in
lemma summable_cosCoeff_norm_sq (f : Lp ℝ 2 (volume.restrict Ω)) :
    Summable (fun k : ℕ =>
      ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2) := by
  have hsumm_total := summable_mode_norm_sq e a hΩ hinv f
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_ hsumm_total
  intro k
  exact le_add_of_nonneg_right (sq_nonneg _)

include hΩ hinv in
theorem fourierMode_expansion (f : Lp ℝ 2 (volume.restrict Ω)) :
    Tendsto (fun N : ℕ => fourierPartialSum e a hΩ hinv f N) atTop (𝓝 f) := by
  have hsumm := summable_cosCoeff_norm_sq e a hΩ hinv f
  have hsum_tendsto : Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range N,
        ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2)
      atTop (𝓝 (∑' k : ℕ,
        ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2)) :=
    (hsumm.hasSum).tendsto_sum_nat
  have hPnorm : Tendsto (fun N : ℕ => ‖fourierPartialSum e a hΩ hinv f N‖ ^ 2)
      atTop (𝓝 (‖f‖ ^ 2)) := by
    have hA : Tendsto (fun N : ℕ =>
        (1 / (4 * Real.pi ^ 2)) *
          ‖cosCoeff 0 (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 +
        (1 / Real.pi ^ 2) *
          ∑ k ∈ Finset.range N,
            ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2)
        atTop (𝓝 ((1 / (4 * Real.pi ^ 2)) *
          ‖cosCoeff 0 (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 +
        (1 / Real.pi ^ 2) * ∑' k : ℕ,
          ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2)) :=
      tendsto_const_nhds.add (hsum_tendsto.const_mul (1 / Real.pi ^ 2))
    have hEq : (fun N : ℕ => ‖fourierPartialSum e a hΩ hinv f N‖ ^ 2) =
        fun N : ℕ =>
          (1 / (4 * Real.pi ^ 2)) *
            ‖cosCoeff 0 (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 +
          (1 / Real.pi ^ 2) *
            ∑ k ∈ Finset.range N,
              ‖cosCoeff (k + 1) (fun t : ℝ => rotLp e a hΩ hinv ℝ t f)‖ ^ 2 := by
      funext N
      exact norm_sq_fourierPartialSum e a hΩ hinv f N
    rw [hEq, fourierMode_parseval_cos e a hΩ hinv f]
    exact hA
  have hdist_sq : Tendsto (fun N : ℕ =>
      ‖f - fourierPartialSum e a hΩ hinv f N‖ ^ 2) atTop (𝓝 0) := by
    have hEq : (fun N : ℕ => ‖f - fourierPartialSum e a hΩ hinv f N‖ ^ 2) =
        fun N : ℕ => ‖f‖ ^ 2 - ‖fourierPartialSum e a hΩ hinv f N‖ ^ 2 := by
      funext N
      exact norm_sq_sub_fourierPartialSum e a hΩ hinv f N
    rw [hEq]
    have hsub := (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub hPnorm
    simpa using hsub
  have hnorm : Tendsto (fun N : ℕ =>
      ‖f - fourierPartialSum e a hΩ hinv f N‖) atTop (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hdist_sq
    have hfun : (fun N : ℕ => Real.sqrt (‖f - fourierPartialSum e a hΩ hinv f N‖ ^ 2)) =
        fun N : ℕ => ‖f - fourierPartialSum e a hΩ hinv f N‖ := by
      funext N
      exact Real.sqrt_sq (norm_nonneg _)
    simpa [Function.comp_def, hfun] using hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [norm_sub_rev] using hnorm

end Expansion

end ConicalKahler.Sobolev.FourierParseval
