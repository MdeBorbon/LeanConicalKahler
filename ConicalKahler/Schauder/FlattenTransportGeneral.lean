module

public import ConicalKahler.Schauder.FlattenMap

/-!
# Transport of weak solutions under a diffeomorphism

Fresh member proof of `transport_isWeakSolution` from `ConicalKahler/Schauder/FlattenTransport.lean`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

variable {d : ℕ}

section General

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

variable {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}

/-- Measurable extension of a `C^∞` map on an open set. -/
lemma m3_measurable_indicator (hΩ : IsOpen Ω) {Φ : 𝔼 → 𝔼}
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) :
    Measurable (Ω.indicator Φ) := by
  classical
  change Measurable (Ω.piecewise Φ 0)
  exact ContinuousOn.measurable_piecewise hΦ.continuousOn continuousOn_const hΩ.measurableSet

lemma m3_indicator_eq_of_mem {Φ : 𝔼 → 𝔼} {x : 𝔼} (hx : x ∈ Ω) :
    (Ω.indicator Φ) x = Φ x :=
  Set.indicator_of_mem hx _

lemma m3_indicator_eq_of_notMem {Φ : 𝔼 → 𝔼} {x : 𝔼} (hx : x ∉ Ω) :
    (Ω.indicator Φ) x = 0 :=
  Set.indicator_of_notMem hx _

lemma m3_hasFDerivWithinAt_of_contDiffOn (hΩ : IsOpen Ω) {Φ : 𝔼 → 𝔼}
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) {x : 𝔼} (hx : x ∈ Ω) :
    HasFDerivWithinAt Φ (fderiv ℝ Φ x) Ω x :=
  (((hΦ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt

lemma m3_image_eq {Φ Ψ : 𝔼 → 𝔼} (hΦm : MapsTo Φ Ω Ω') (hΨm : MapsTo Ψ Ω' Ω)
    (hr : ∀ z ∈ Ω', Φ (Ψ z) = z) : Φ '' Ω = Ω' := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hΦm hx
  · intro hz
    exact ⟨Ψ z, hΨm hz, hr z hz⟩

/-- Change of variables for a diffeomorphism with constant Jacobian `J`. -/
lemma m3_measurePreserving_Phi (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    {Φ Ψ : 𝔼 → 𝔼} {J : ℝ} (hJ : 0 < J)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hΨ : ContDiffOn ℝ ∞ Ψ Ω')
    (hΦm : MapsTo Φ Ω Ω') (hΨm : MapsTo Ψ Ω' Ω)
    (hl : ∀ x ∈ Ω, Ψ (Φ x) = x) (hr : ∀ z ∈ Ω', Φ (Ψ z) = z)
    (hdet : ∀ x ∈ Ω, |(fderiv ℝ Φ x).det| = J) :
    MeasurePreserving (Ω.indicator Φ)
      (ENNReal.ofReal J • volume.restrict Ω) (volume.restrict Ω') := by
  classical
  let Φhat : 𝔼 → 𝔼 := Ω.indicator Φ
  have hΦmeas : Measurable Φhat := m3_measurable_indicator hΩ hΦ
  have hinj : InjOn Φ Ω := by
    intro x hx y hy hxy
    rw [← hl x hx, ← hl y hy, hxy]
  have hder : ∀ x ∈ Ω, HasFDerivWithinAt Φ (fderiv ℝ Φ x) Ω x := fun x hx =>
    m3_hasFDerivWithinAt_of_contDiffOn hΩ hΦ hx
  have himg : Φ '' Ω = Ω' := m3_image_eq hΦm hΨm hr
  refine MeasurePreserving.mk hΦmeas ?_
  ext t ht
  have hpre : MeasurableSet (Φhat ⁻¹' t) := ht.preimage hΦmeas
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
    hΩ.measurableSet hder hinj (t.indicator (fun _ => (1 : ℝ≥0∞)))
  rw [himg] at h
  have hleft : ∫⁻ y in Ω', t.indicator (fun _ => (1 : ℝ≥0∞)) y = volume.restrict Ω' t := by
    rw [setLIntegral_indicator ht]
    simp [Measure.restrict_apply ht]
  have hright : ∫⁻ x in Ω, ENNReal.ofReal J *
      t.indicator (fun _ => (1 : ℝ≥0∞)) (Φ x) =
      ENNReal.ofReal J * volume.restrict Ω (Φhat ⁻¹' t) := by
    have hind : ∀ x ∈ Ω, t.indicator (fun _ => (1 : ℝ≥0∞)) (Φ x) =
        (Φhat ⁻¹' t).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      intro x hx
      have hxeq : Φhat x = Φ x := m3_indicator_eq_of_mem hx
      simp [Set.indicator, hxeq]
    calc ∫⁻ x in Ω, ENNReal.ofReal J * t.indicator (fun _ => (1 : ℝ≥0∞)) (Φ x)
        = ∫⁻ x in Ω, ENNReal.ofReal J *
          (Φhat ⁻¹' t).indicator (fun _ => (1 : ℝ≥0∞)) x := by
          exact setLIntegral_congr_fun hΩ.measurableSet fun x hx => by rw [hind x hx]
      _ = ENNReal.ofReal J * ∫⁻ x in Ω,
          (Φhat ⁻¹' t).indicator (fun _ => (1 : ℝ≥0∞)) x := by
          rw [lintegral_const_mul _ (by
            exact (measurable_const : Measurable fun _ : 𝔼 => (1 : ℝ≥0∞)).indicator hpre)]
      _ = ENNReal.ofReal J * volume.restrict Ω (Φhat ⁻¹' t) := by
          congr 1
          rw [setLIntegral_indicator hpre]
          simp [Measure.restrict_apply hpre]
  have h' : ∫⁻ y in Ω', t.indicator (fun _ => (1 : ℝ≥0∞)) y =
      ∫⁻ x in Ω, ENNReal.ofReal J * t.indicator (fun _ => (1 : ℝ≥0∞)) (Φ x) := by
    calc ∫⁻ y in Ω', t.indicator (fun _ => (1 : ℝ≥0∞)) y
        = ∫⁻ x in Ω, ENNReal.ofReal |(fderiv ℝ Φ x).det| *
            t.indicator (fun _ => (1 : ℝ≥0∞)) (Φ x) := h
      _ = ∫⁻ x in Ω, ENNReal.ofReal J *
            t.indicator (fun _ => (1 : ℝ≥0∞)) (Φ x) := by
        refine setLIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
        rw [hdet x hx]
  rw [← hleft, h', hright]
  rw [Measure.map_apply hΦmeas ht, Measure.smul_apply]
  simp [smul_eq_mul]

end General


section General2

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)
variable {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}

lemma m3_measurePreserving_Psi (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    {Φ Ψ : 𝔼 → 𝔼} {J : ℝ} (hJ : 0 < J)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hΨ : ContDiffOn ℝ ∞ Ψ Ω')
    (hΦm : MapsTo Φ Ω Ω') (hΨm : MapsTo Ψ Ω' Ω)
    (hl : ∀ x ∈ Ω, Ψ (Φ x) = x) (hr : ∀ z ∈ Ω', Φ (Ψ z) = z)
    (hdet : ∀ x ∈ Ω, |(fderiv ℝ Φ x).det| = J) :
    MeasurePreserving (Ω'.indicator Ψ)
      (volume.restrict Ω') (ENNReal.ofReal J • volume.restrict Ω) := by
  classical
  let Φhat : 𝔼 → 𝔼 := Ω.indicator Φ
  let Ψhat : 𝔼 → 𝔼 := Ω'.indicator Ψ
  have hΦmp : MeasurePreserving Φhat
      (ENNReal.ofReal J • volume.restrict Ω) (volume.restrict Ω') :=
    m3_measurePreserving_Phi hΩ hΩ' hJ hΦ hΨ hΦm hΨm hl hr hdet
  have hΦmeas : Measurable Φhat := m3_measurable_indicator hΩ hΦ
  have hΨmeas : Measurable Ψhat := m3_measurable_indicator hΩ' hΨ
  refine MeasurePreserving.mk hΨmeas ?_
  rw [← hΦmp.map_eq, Measure.map_map hΨmeas hΦmeas]
  have hleft : (Ψhat ∘ Φhat) =ᵐ[ENNReal.ofReal J • volume.restrict Ω] id := by
    filter_upwards [Measure.ae_smul_measure (ae_restrict_mem hΩ.measurableSet)
      (ENNReal.ofReal J)] with x hx
    have hx' : Φhat x = Φ x := m3_indicator_eq_of_mem hx
    have hmem' : Φ x ∈ Ω' := hΦm hx
    have hΨeq : Ψhat (Φ x) = Ψ (Φ x) := m3_indicator_eq_of_mem hmem'
    change Ψhat (Φhat x) = x
    rw [hx', hΨeq, hl x hx]
  rw [Measure.map_congr hleft, Measure.map_id]

end General2


section PushLp

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)
variable {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} {J : ℝ}
variable {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Pushforward of an `L²` function under a measure-preserving map `ψ` from the target
measure to the scaled source measure. -/
noncomputable def m3_pushLp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω Ω' : Set 𝔼) (J : ℝ) (ψ : 𝔼 → 𝔼)
    (hψmp : MeasurePreserving ψ (volume.restrict Ω') (ENNReal.ofReal J • volume.restrict Ω))
    (f : Lp E 2 (volume.restrict Ω)) : Lp E 2 (volume.restrict Ω') := by
  let g : 𝔼 → E := fun x => f x
  let hg : MemLp g 2 (volume.restrict Ω) := Lp.memLp f
  let hscaled : MemLp g 2 (ENNReal.ofReal J • volume.restrict Ω) :=
    hg.smul_measure ENNReal.ofReal_ne_top
  exact Lp.compMeasurePreserving ψ hψmp (MemLp.toLp g hscaled)

lemma m3_pushLp_ae (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω Ω' : Set 𝔼) (J : ℝ) (ψ : 𝔼 → 𝔼)
    (hψmp : MeasurePreserving ψ (volume.restrict Ω') (ENNReal.ofReal J • volume.restrict Ω))
    (f : Lp E 2 (volume.restrict Ω)) :
    ((m3_pushLp E Ω Ω' J ψ hψmp f : Lp E 2 (volume.restrict Ω')) : 𝔼 → E)
      =ᵐ[volume.restrict Ω'] fun y => f (ψ y) := by
  classical
  let g : 𝔼 → E := fun x => f x
  let hg : MemLp g 2 (volume.restrict Ω) := Lp.memLp f
  let μ := ENNReal.ofReal J • volume.restrict Ω
  let hscaled : MemLp g 2 μ := hg.smul_measure (c := ENNReal.ofReal J) ENNReal.ofReal_ne_top
  have h1 := Lp.coeFn_compMeasurePreserving (hscaled.toLp g) hψmp
  have h2 : (hscaled.toLp g : 𝔼 → E) =ᵐ[μ] g := hscaled.coeFn_toLp
  have h3 := hψmp.quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards [h1, h3] with y h1y h3y
  have h1y' : (m3_pushLp E Ω Ω' J ψ hψmp f : 𝔼 → E) y = (hscaled.toLp g) (ψ y) := h1y
  have h3y' : (hscaled.toLp g) (ψ y) = g (ψ y) := h3y
  rw [h1y', h3y']

lemma m3_pushLp_norm_sq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω Ω' : Set 𝔼) (J : ℝ) (hJ : 0 ≤ J) (ψ : 𝔼 → 𝔼)
    (hψmp : MeasurePreserving ψ (volume.restrict Ω') (ENNReal.ofReal J • volume.restrict Ω))
    (f : Lp E 2 (volume.restrict Ω)) :
    ‖m3_pushLp E Ω Ω' J ψ hψmp f‖ ^ 2 = J * ‖f‖ ^ 2 := by
  classical
  let g : 𝔼 → E := fun x => f x
  let hg : MemLp g 2 (volume.restrict Ω) := Lp.memLp f
  let μ := ENNReal.ofReal J • volume.restrict Ω
  let hscaled : MemLp g 2 μ := hg.smul_measure (c := ENNReal.ofReal J) ENNReal.ofReal_ne_top
  have h1 : ‖m3_pushLp E Ω Ω' J ψ hψmp f‖ = ‖hscaled.toLp g‖ := by
    have h := Lp.norm_compMeasurePreserving (hscaled.toLp g) hψmp
    simpa [m3_pushLp, g, hg, μ, hscaled] using h
  calc ‖m3_pushLp E Ω Ω' J ψ hψmp f‖ ^ 2
      = ‖hscaled.toLp g‖ ^ 2 := by rw [h1]
    _ = ∫ x, ‖g x‖ ^ 2 ∂μ := norm_toLp_sq hscaled
    _ = (ENNReal.ofReal J).toReal • ∫ x, ‖g x‖ ^ 2 ∂(volume.restrict Ω) :=
        integral_smul_measure _ _
    _ = J * ‖f‖ ^ 2 := by
        rw [ENNReal.toReal_ofReal hJ]
        have hfg : ‖f‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂(volume.restrict Ω) := by
          rw [norm_sq_eq_integral_L2 f]
        rw [hfg]
        simp [smul_eq_mul]


lemma m3_pushLp_sub (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω Ω' : Set 𝔼) (J : ℝ) (hJ : 0 < J) (ψ : 𝔼 → 𝔼)
    (hψmp : MeasurePreserving ψ (volume.restrict Ω') (ENNReal.ofReal J • volume.restrict Ω))
    (f g : Lp E 2 (volume.restrict Ω)) :
    m3_pushLp E Ω Ω' J ψ hψmp f - m3_pushLp E Ω Ω' J ψ hψmp g =
      m3_pushLp E Ω Ω' J ψ hψmp (f - g) := by
  apply Lp.ext
  have hμ : ENNReal.ofReal J ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hJ]
  have hsubsrc : (f - g : Lp E 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω]
      fun x => f x - g x := Lp.coeFn_sub f g
  have hsubμ : (f - g : Lp E 2 (volume.restrict Ω)) =ᵐ[
      ENNReal.ofReal J • volume.restrict Ω] fun x => f x - g x :=
    Measure.ae_smul_measure hsubsrc (ENNReal.ofReal J)
  have hsubψ0 := hψmp.quasiMeasurePreserving.ae_eq_comp hsubμ
  have hsubψ : ∀ᵐ y ∂volume.restrict Ω',
      (f - g : Lp E 2 (volume.restrict Ω)) (ψ y) = f (ψ y) - g (ψ y) := by
    filter_upwards [hsubψ0] with y hy
    simpa [Function.comp_apply] using hy
  filter_upwards [Lp.coeFn_sub (m3_pushLp E Ω Ω' J ψ hψmp f)
      (m3_pushLp E Ω Ω' J ψ hψmp g),
    m3_pushLp_ae E Ω Ω' J ψ hψmp f,
    m3_pushLp_ae E Ω Ω' J ψ hψmp g,
    m3_pushLp_ae E Ω Ω' J ψ hψmp (f - g), hsubψ]
    with y hsub hf hg hfg hfg'
  rw [hsub, Pi.sub_apply]
  have hf' : (m3_pushLp E Ω Ω' J ψ hψmp f : 𝔼 → E) y = f (ψ y) := hf
  have hg' : (m3_pushLp E Ω Ω' J ψ hψmp g : 𝔼 → E) y = g (ψ y) := hg
  have hfg'' : (m3_pushLp E Ω Ω' J ψ hψmp (f - g) : 𝔼 → E) y =
      (f - g : Lp E 2 (volume.restrict Ω)) (ψ y) := hfg
  rw [hf', hg', hfg'', hfg']

end PushLp


section SndPush

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)
variable {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
variable {Φ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

lemma m3_one_le_infty : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by decide

/-- The measurable coefficient `DΨ† ∘ Φ`, extended by zero outside `Ω`. -/
noncomputable def m3_coeff (Ω Ω' : Set 𝔼) (Φ Ψ : 𝔼 → 𝔼) : 𝔼 → (𝔼 →L[ℝ] 𝔼) :=
  Ω.indicator fun x => (fderiv ℝ Ψ (Φ x)).adjoint

lemma m3_measurable_coeff (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hΨ : ContDiffOn ℝ ∞ Ψ Ω')
    (hΦm : MapsTo Φ Ω Ω') :
    Measurable (m3_coeff Ω Ω' Φ Ψ) := by
  classical
  have hder : ContinuousOn (fun x => fderiv ℝ Ψ (Φ x)) Ω :=
    (hΨ.continuousOn_fderiv_of_isOpen hΩ' m3_one_le_infty).comp
      hΦ.continuousOn hΦm
  have hadj : Continuous (fun L : 𝔼 →L[ℝ] 𝔼 => L.adjoint) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := 𝔼) (F := 𝔼)).continuous
  have hcont : ContinuousOn (fun x => (fderiv ℝ Ψ (Φ x)).adjoint) Ω :=
    hadj.comp_continuousOn hder
  change Measurable (Ω.piecewise (fun x => (fderiv ℝ Ψ (Φ x)).adjoint) 0)
  exact ContinuousOn.measurable_piecewise hcont continuousOn_const hΩ.measurableSet

lemma m3_coeff_apply_mem (Ω Ω' : Set 𝔼) (Φ Ψ : 𝔼 → 𝔼) {x : 𝔼} (hx : x ∈ Ω) :
    m3_coeff Ω Ω' Φ Ψ x = (fderiv ℝ Ψ (Φ x)).adjoint :=
  Set.indicator_of_mem hx _

lemma m3_sndFun_memLp (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hΨ : ContDiffOn ℝ ∞ Ψ Ω')
    (hΦm : MapsTo Φ Ω Ω') {M : ℝ} (hM : ∀ z ∈ Ω', ‖fderiv ℝ Ψ z‖ ≤ M)
    (v : L2Pair volume Ω) :
    MemLp (fun x => m3_coeff Ω Ω' Φ Ψ x (v.snd x)) 2 (volume.restrict Ω) := by
  classical
  let C : ℝ := max M 0
  let H : 𝔼 → 𝔼 := fun x => m3_coeff Ω Ω' Φ Ψ x (v.snd x)
  have hC0 : 0 ≤ C := le_max_right _ _
  have hmeasC : Measurable (m3_coeff Ω Ω' Φ Ψ) :=
    m3_measurable_coeff hΩ hΩ' hΦ hΨ hΦm
  have hmeas : AEStronglyMeasurable H (volume.restrict Ω) := by
    simpa [H] using ContinuousLinearMap.aestronglyMeasurable_comp₂
      (ContinuousLinearMap.apply ℝ 𝔼)
      (Lp.aestronglyMeasurable v.snd) hmeasC.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume.restrict Ω, ‖H x‖ ≤ C * ‖v.snd x‖ := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    have hcx : m3_coeff Ω Ω' Φ Ψ x = (fderiv ℝ Ψ (Φ x)).adjoint :=
      m3_coeff_apply_mem Ω Ω' Φ Ψ hx
    have hx' : Φ x ∈ Ω' := hΦm hx
    have hHx : H x = (fderiv ℝ Ψ (Φ x)).adjoint (v.snd x) := by
      change (m3_coeff Ω Ω' Φ Ψ x) (v.snd x) = (fderiv ℝ Ψ (Φ x)).adjoint (v.snd x)
      rw [hcx]
    calc
      ‖H x‖ = ‖(fderiv ℝ Ψ (Φ x)).adjoint (v.snd x)‖ := by rw [hHx]
      _ ≤ ‖(fderiv ℝ Ψ (Φ x)).adjoint‖ * ‖v.snd x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ Ψ (Φ x)‖ * ‖v.snd x‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ C * ‖v.snd x‖ := by
          gcongr
          exact (hM (Φ x) hx').trans (le_max_left _ _)
  exact MemLp.of_le_mul (Lp.memLp v.snd) hmeas hbound

/-- `H(x) = DΨ(Φ x)† (v.snd x)` as an `L²` vector field on `Ω`. -/
noncomputable def m3_sndFun (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hΨ : ContDiffOn ℝ ∞ Ψ Ω')
    (hΦm : MapsTo Φ Ω Ω') {M : ℝ} (hM : ∀ z ∈ Ω', ‖fderiv ℝ Ψ z‖ ≤ M)
    (v : L2Pair volume Ω) : Lp 𝔼 2 (volume.restrict Ω) :=
  (m3_sndFun_memLp hΩ hΩ' hΦ hΨ hΦm hM v).toLp
    (fun x => m3_coeff Ω Ω' Φ Ψ x (v.snd x))

lemma m3_sndFun_coeFn (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hΨ : ContDiffOn ℝ ∞ Ψ Ω')
    (hΦm : MapsTo Φ Ω Ω') {M : ℝ} (hM : ∀ z ∈ Ω', ‖fderiv ℝ Ψ z‖ ≤ M)
    (v : L2Pair volume Ω) :
    ((m3_sndFun hΩ hΩ' hΦ hΨ hΦm hM v : Lp 𝔼 2 (volume.restrict Ω)) : 𝔼 → 𝔼)
      =ᵐ[volume.restrict Ω] fun x => (fderiv ℝ Ψ (Φ x)).adjoint (v.snd x) := by
  have h := MemLp.coeFn_toLp (f := fun x => m3_coeff Ω Ω' Φ Ψ x (v.snd x))
    (m3_sndFun_memLp hΩ hΩ' hΦ hΨ hΦm hM v)
  filter_upwards [h, ae_restrict_mem hΩ.measurableSet] with x hx hxmem
  have hx' : ((m3_sndFun hΩ hΩ' hΦ hΨ hΦm hM v : Lp 𝔼 2 (volume.restrict Ω)) : 𝔼 → 𝔼) x =
      m3_coeff Ω Ω' Φ Ψ x (v.snd x) := hx
  rw [hx', m3_coeff_apply_mem Ω Ω' Φ Ψ hxmem]

end SndPush


section Data

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Bundled diffeomorphism data with constant Jacobian. -/
structure M3Data (d : ℕ) where
  Ω : Set (EuclideanSpace ℝ (Fin d))
  Ω' : Set (EuclideanSpace ℝ (Fin d))
  Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  J : ℝ
  M : ℝ
  hΩ : IsOpen Ω
  hΩ' : IsOpen Ω'
  hJ : 0 < J
  hΦ : ContDiffOn ℝ ∞ Φ Ω
  hΨ : ContDiffOn ℝ ∞ Ψ Ω'
  hΦm : MapsTo Φ Ω Ω'
  hΨm : MapsTo Ψ Ω' Ω
  hl : ∀ x ∈ Ω, Ψ (Φ x) = x
  hr : ∀ z ∈ Ω', Φ (Ψ z) = z
  hdet : ∀ x ∈ Ω, |(fderiv ℝ Φ x).det| = J
  hM : ∀ z ∈ Ω', ‖fderiv ℝ Ψ z‖ ≤ M

namespace M3Data

variable {D : M3Data d}

def Φhat (D : M3Data d) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  D.Ω.indicator D.Φ

def Ψhat (D : M3Data d) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  D.Ω'.indicator D.Ψ

def C (D : M3Data d) : ℝ := max D.M 0

lemma C_nonneg (D : M3Data d) : 0 ≤ D.C := le_max_right _ _

lemma measurePreservingΦ (D : M3Data d) :
    MeasurePreserving D.Φhat
      (ENNReal.ofReal D.J • volume.restrict D.Ω) (volume.restrict D.Ω') :=
  m3_measurePreserving_Phi D.hΩ D.hΩ' D.hJ D.hΦ D.hΨ D.hΦm D.hΨm
    D.hl D.hr D.hdet

lemma measurePreservingΨ (D : M3Data d) :
    MeasurePreserving D.Ψhat
      (volume.restrict D.Ω') (ENNReal.ofReal D.J • volume.restrict D.Ω) :=
  m3_measurePreserving_Psi D.hΩ D.hΩ' D.hJ D.hΦ D.hΨ D.hΦm D.hΨm
    D.hl D.hr D.hdet

end M3Data

end Data


lemma trafoFst_ae (D : M3Data d) (v : L2Pair volume D.Ω) :
    ((m3_pushLp ℝ D.Ω D.Ω' D.J D.Ψhat D.measurePreservingΨ v.fst :
        Lp ℝ 2 (volume.restrict D.Ω')) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict D.Ω'] fun y => v.fst (D.Ψ y) := by
  have h := m3_pushLp_ae ℝ D.Ω D.Ω' D.J D.Ψhat D.measurePreservingΨ v.fst
  filter_upwards [h, ae_restrict_mem D.hΩ'.measurableSet] with y hy hy'
  have h1 : ((m3_pushLp ℝ D.Ω D.Ω' D.J D.Ψhat D.measurePreservingΨ v.fst :
      Lp ℝ 2 (volume.restrict D.Ω')) : EuclideanSpace ℝ (Fin d) → ℝ) y =
      v.fst (D.Ψhat y) := hy
  rw [h1]
  congr 1
  exact Set.indicator_of_mem hy' _

lemma sndFun_norm_le (D : M3Data d) (v : L2Pair volume D.Ω) :
    ‖m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v‖ ≤ D.C * ‖v.snd‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [m3_sndFun_coeFn D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v,
    ae_restrict_mem D.hΩ.measurableSet] with x hx hxmem
  rw [hx]
  have hx' : D.Φ x ∈ D.Ω' := D.hΦm hxmem
  calc
    ‖(fderiv ℝ D.Ψ (D.Φ x)).adjoint (v.snd x)‖
        ≤ ‖(fderiv ℝ D.Ψ (D.Φ x)).adjoint‖ * ‖v.snd x‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ D.Ψ (D.Φ x)‖ * ‖v.snd x‖ := by
        rw [LinearIsometryEquiv.norm_map]
    _ ≤ D.C * ‖v.snd x‖ := by
        gcongr
        exact (D.hM (D.Φ x) hx').trans (le_max_left _ _)

lemma trafoSnd_ae (D : M3Data d) (v : L2Pair volume D.Ω) :
    ((m3_pushLp (EuclideanSpace ℝ (Fin d)) D.Ω D.Ω' D.J D.Ψhat
        D.measurePreservingΨ (m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v) :
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D.Ω')) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict D.Ω'] fun y =>
        (fderiv ℝ D.Ψ y).adjoint (v.snd (D.Ψ y)) := by
  have hpush := m3_pushLp_ae (EuclideanSpace ℝ (Fin d)) D.Ω D.Ω' D.J D.Ψhat
    D.measurePreservingΨ (m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v)
  have hsrc := m3_sndFun_coeFn D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v
  have hscale := Measure.ae_smul_measure hsrc (ENNReal.ofReal D.J)
  have hcomp0 := D.measurePreservingΨ.quasiMeasurePreserving.ae_eq_comp hscale
  have hcomp : ∀ᵐ y ∂volume.restrict D.Ω',
      m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v (D.Ψhat y) =
        (fderiv ℝ D.Ψ (D.Φ (D.Ψhat y))).adjoint
          (v.snd (D.Ψhat y)) := by
    filter_upwards [hcomp0] with y hy
    simpa [Function.comp_apply] using hy
  filter_upwards [hpush, hcomp, ae_restrict_mem D.hΩ'.measurableSet] with y hp hc hy
  have hp' : (m3_pushLp (EuclideanSpace ℝ (Fin d)) D.Ω D.Ω' D.J D.Ψhat
      D.measurePreservingΨ (m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v) :
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D.Ω')) y =
      m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v (D.Ψhat y) := hp
  rw [hp', hc]
  have hΨeq : D.Ψhat y = D.Ψ y := Set.indicator_of_mem hy _
  rw [hΨeq]
  rw [D.hr y hy]

lemma trafoSnd_norm_sq_le (D : M3Data d) (v : L2Pair volume D.Ω) :
    ‖m3_pushLp (EuclideanSpace ℝ (Fin d)) D.Ω D.Ω' D.J D.Ψhat
        D.measurePreservingΨ (m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v)‖ ^ 2 ≤
      D.J * D.C ^ 2 * ‖v.snd‖ ^ 2 := by
  rw [m3_pushLp_norm_sq (EuclideanSpace ℝ (Fin d)) D.Ω D.Ω' D.J D.hJ.le
    D.Ψhat D.measurePreservingΨ]
  have hle := sndFun_norm_le D v
  have hC := D.C_nonneg
  have hsquare : ‖m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v‖ ^ 2 ≤
      (D.C * ‖v.snd‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hJ0 := D.hJ.le
  nlinarith [hsquare, sq_nonneg ‖v.snd‖, mul_nonneg hJ0 (sq_nonneg D.C)]


namespace M3Data

lemma sndFun_sub (D : M3Data d) (v w : L2Pair volume D.Ω) :
    m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM (v - w) =
      m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v -
        m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM w := by
  apply Lp.ext
  have hv := m3_sndFun_coeFn D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v
  have hw := m3_sndFun_coeFn D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM w
  have hvw := m3_sndFun_coeFn D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM (v - w)
  have hsub := Lp.coeFn_sub
    (m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v)
    (m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM w)
  have hcoesub := Lp.coeFn_sub v.snd w.snd
  filter_upwards [hv, hw, hvw, hsub, hcoesub, ae_restrict_mem D.hΩ.measurableSet]
    with x hvx hwx hvwx hsubx hsndx hmem
  have hL : (m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM (v - w) :
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D.Ω)) x =
      m3_coeff D.Ω D.Ω' D.Φ D.Ψ x ((v - w).snd x) := by
    rw [hvwx, m3_coeff_apply_mem D.Ω D.Ω' D.Φ D.Ψ hmem]
  have hR1 : (m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v :
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D.Ω)) x =
      m3_coeff D.Ω D.Ω' D.Φ D.Ψ x (v.snd x) := by
    rw [hvx, m3_coeff_apply_mem D.Ω D.Ω' D.Φ D.Ψ hmem]
  have hR2 : (m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM w :
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D.Ω)) x =
      m3_coeff D.Ω D.Ω' D.Φ D.Ψ x (w.snd x) := by
    rw [hwx, m3_coeff_apply_mem D.Ω D.Ω' D.Φ D.Ψ hmem]
  have hsndx' : ((v - w).snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x =
      v.snd x - w.snd x := by
    rw [WithLp.sub_snd]
    exact hsndx
  rw [hL, hsubx, Pi.sub_apply, hR1, hR2, hsndx']
  rw [map_sub]

noncomputable def trafoFst (D : M3Data d) (v : L2Pair volume D.Ω) :
    Lp ℝ 2 (volume.restrict D.Ω') :=
  m3_pushLp ℝ D.Ω D.Ω' D.J D.Ψhat D.measurePreservingΨ v.fst

noncomputable def trafoSnd (D : M3Data d) (v : L2Pair volume D.Ω) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D.Ω') :=
  m3_pushLp (EuclideanSpace ℝ (Fin d)) D.Ω D.Ω' D.J D.Ψhat D.measurePreservingΨ
    (m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v)

noncomputable def trafoPair (D : M3Data d) (v : L2Pair volume D.Ω) :
    L2Pair volume D.Ω' :=
  WithLp.toLp 2 (D.trafoFst v, D.trafoSnd v)

lemma trafoFst_ae' (D : M3Data d) (v : L2Pair volume D.Ω) :
    ((D.trafoFst v : Lp ℝ 2 (volume.restrict D.Ω')) :
        EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict D.Ω'] fun y => v.fst (D.Ψ y) :=
  trafoFst_ae D v

lemma trafoSnd_ae' (D : M3Data d) (v : L2Pair volume D.Ω) :
    ((D.trafoSnd v : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D.Ω')) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict D.Ω'] fun y =>
        (fderiv ℝ D.Ψ y).adjoint (v.snd (D.Ψ y)) :=
  trafoSnd_ae D v

lemma trafoSnd_sub (D : M3Data d) (v w : L2Pair volume D.Ω) :
    D.trafoSnd v - D.trafoSnd w = D.trafoSnd (v - w) := by
  have h := m3_pushLp_sub (EuclideanSpace ℝ (Fin d)) D.Ω D.Ω' D.J D.hJ
    D.Ψhat D.measurePreservingΨ
    (m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM v)
    (m3_sndFun D.hΩ D.hΩ' D.hΦ D.hΨ D.hΦm D.hM w)
  rw [trafoSnd, trafoSnd, trafoSnd]
  rw [h]
  congr 1
  exact (sndFun_sub D v w).symm

lemma trafoFst_sub (D : M3Data d) (v w : L2Pair volume D.Ω) :
    D.trafoFst v - D.trafoFst w = D.trafoFst (v - w) := by
  simpa [trafoFst] using m3_pushLp_sub ℝ D.Ω D.Ω' D.J D.hJ
    D.Ψhat D.measurePreservingΨ v.fst w.fst

lemma trafoPair_fst (D : M3Data d) (v : L2Pair volume D.Ω) :
    (D.trafoPair v).fst = D.trafoFst v := rfl

lemma trafoPair_snd (D : M3Data d) (v : L2Pair volume D.Ω) :
    (D.trafoPair v).snd = D.trafoSnd v := rfl

lemma trafoPair_lipschitz (D : M3Data d) (v w : L2Pair volume D.Ω) :
    ‖D.trafoPair (v - w)‖ ^ 2 ≤
      D.J * (1 + D.C ^ 2) * ‖v - w‖ ^ 2 := by
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (D.trafoPair (v - w))
  rw [hsq, trafoPair_fst, trafoPair_snd]
  have hsub := WithLp.prod_norm_sq_eq_of_L2 (v - w)
  have hf' : ‖D.trafoFst (v - w)‖ ^ 2 = D.J * ‖(v - w).fst‖ ^ 2 := by
    simpa [trafoFst] using m3_pushLp_norm_sq ℝ D.Ω D.Ω' D.J D.hJ.le
      D.Ψhat D.measurePreservingΨ (v - w).fst
  have hs : ‖D.trafoSnd (v - w)‖ ^ 2 ≤
      D.J * D.C ^ 2 * ‖(v - w).snd‖ ^ 2 := by
    simpa [trafoSnd] using trafoSnd_norm_sq_le D (v - w)
  rw [hf', hsub]
  have hJ0 := D.hJ.le
  have hC2 : 0 ≤ D.C ^ 2 := sq_nonneg _
  nlinarith [hs, sq_nonneg ‖(v - w).fst‖, sq_nonneg ‖(v - w).snd‖,
    mul_nonneg hJ0 hC2]


end M3Data


section PullTest

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Pullback of a scalar function by `Ψ`, extended by zero outside `Ω'`. -/
noncomputable def m3_pullTest (D : M3Data d) (ψ : 𝔼 → ℝ) : 𝔼 → ℝ :=
  D.Ω'.indicator fun y => ψ (D.Ψ y)

lemma m3_ae_comp_Psi (D : M3Data d) {E : Type*} {f g : 𝔼 → E}
    (h : f =ᵐ[volume.restrict D.Ω] g) :
    (fun y => f (D.Ψ y)) =ᵐ[volume.restrict D.Ω'] fun y => g (D.Ψ y) := by
  have hscale := Measure.ae_smul_measure h (ENNReal.ofReal D.J)
  have hcomp := D.measurePreservingΨ.quasiMeasurePreserving.ae_eq_comp hscale
  filter_upwards [hcomp, ae_restrict_mem D.hΩ'.measurableSet] with y hy hy'
  have hΨeq : D.Ψhat y = D.Ψ y := Set.indicator_of_mem hy' _
  simpa [Function.comp_apply, hΨeq] using hy

lemma m3_pullTest_tsupport_subset (D : M3Data d) {ψ : 𝔼 → ℝ} (hψ : IsTestFn D.Ω ψ) :
    tsupport (m3_pullTest D ψ) ⊆ D.Φ '' tsupport ψ := by
  have hK : IsCompact (tsupport ψ) := hψ.hasCompactSupport
  have hKsub : D.Φ '' tsupport ψ ⊆ D.Ω' := by
    rintro _ ⟨x, hx, rfl⟩
    exact D.hΦm (hψ.tsupport_subset hx)
  have hKimg : IsCompact (D.Φ '' tsupport ψ) :=
    hK.image_of_continuousOn (D.hΦ.continuousOn.mono hψ.tsupport_subset)
  have hsupp : Function.support (m3_pullTest D ψ) ⊆ D.Φ '' tsupport ψ := by
    intro y hy
    have hyne : m3_pullTest D ψ y ≠ 0 := hy
    have hymem : y ∈ D.Ω' := by
      by_contra hnot
      apply hyne
      exact Set.indicator_of_notMem hnot _
    have hψy : ψ (D.Ψ y) ≠ 0 := by
      simpa [m3_pullTest, Set.indicator_of_mem hymem] using hyne
    have hmemK : D.Ψ y ∈ tsupport ψ :=
      subset_tsupport ψ hψy
    refine ⟨D.Ψ y, hmemK, ?_⟩
    exact D.hr y hymem
  exact closure_minimal hsupp hKimg.isClosed

lemma m3_isTestFn_pullTest (D : M3Data d) {ψ : 𝔼 → ℝ} (hψ : IsTestFn D.Ω ψ) :
    IsTestFn D.Ω' (m3_pullTest D ψ) := by
  have hK : IsCompact (tsupport ψ) := hψ.hasCompactSupport
  have hKsub : D.Φ '' tsupport ψ ⊆ D.Ω' := by
    rintro _ ⟨x, hx, rfl⟩
    exact D.hΦm (hψ.tsupport_subset hx)
  have hKimg : IsCompact (D.Φ '' tsupport ψ) :=
    hK.image_of_continuousOn (D.hΦ.continuousOn.mono hψ.tsupport_subset)
  have hts : tsupport (m3_pullTest D ψ) ⊆ D.Φ '' tsupport ψ :=
    m3_pullTest_tsupport_subset D hψ
  refine ⟨?_, ?_, hts.trans hKsub⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ D.Ω'
    · have heq : (fun z => ψ (D.Ψ z)) =ᶠ[𝓝 y] m3_pullTest D ψ := by
        filter_upwards [D.hΩ'.mem_nhds hy] with z hz
        exact (Set.indicator_of_mem hz (fun z => ψ (D.Ψ z))).symm
      have hcomp : ContDiffAt ℝ ∞ (fun z => ψ (D.Ψ z)) y :=
        (hψ.contDiff.contDiffAt).comp y
          (D.hΨ.contDiffAt (D.hΩ'.mem_nhds hy))
      exact hcomp.congr_of_eventuallyEq heq.symm
    · have hnot : y ∉ tsupport (m3_pullTest D ψ) := by
        intro hyts
        exact hy (hKsub (hts hyts))
      have hzero : m3_pullTest D ψ =ᶠ[𝓝 y] (0 : 𝔼 → ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : 𝔼 => (0 : ℝ)) y).congr_of_eventuallyEq hzero
  · exact IsCompact.of_isClosed_subset hKimg (isClosed_tsupport _) hts

lemma m3_gradient_pullTest (D : M3Data d) {ψ : 𝔼 → ℝ} (hψ : IsTestFn D.Ω ψ)
    {y : 𝔼} (hy : y ∈ D.Ω') :
    gradient (m3_pullTest D ψ) y =
      (fderiv ℝ D.Ψ y).adjoint (gradient ψ (D.Ψ y)) := by
  have heq : (fun z => ψ (D.Ψ z)) =ᶠ[𝓝 y] m3_pullTest D ψ := by
    filter_upwards [D.hΩ'.mem_nhds hy] with z hz
    exact (Set.indicator_of_mem hz (fun z => ψ (D.Ψ z))).symm
  rw [heq.symm.gradient_eq]
  have hΨdiff : DifferentiableAt ℝ D.Ψ y :=
    (D.hΨ.contDiffAt (D.hΩ'.mem_nhds hy)).differentiableAt (by simp)
  have hψdiff : DifferentiableAt ℝ ψ (D.Ψ y) :=
    (hψ.contDiff.contDiffAt (x := D.Ψ y)).differentiableAt (by simp)
  have hchain : fderiv ℝ (fun z => ψ (D.Ψ z)) y =
      (fderiv ℝ ψ (D.Ψ y)).comp (fderiv ℝ D.Ψ y) := by
    simpa [Function.comp_def] using fderiv_comp y hψdiff hΨdiff
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient]
  change fderiv ℝ (fun z => ψ (D.Ψ z)) y w = _
  rw [hchain, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_left]
  rw [← inner_gradient]

end PullTest


namespace M3Data

lemma trafoFst_graph (D : M3Data d) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsTestFn D.Ω ψ) :
    D.trafoFst (graph volume D.Ω hψ) =
      (graph volume D.Ω' (m3_isTestFn_pullTest D hψ)).fst := by
  let hpull := m3_isTestFn_pullTest D hψ
  apply Lp.ext
  have hf_src : ((graph volume D.Ω hψ).fst : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict D.Ω] ψ := by
    rw [graph_fst]
    exact (hψ.memLp (μ := volume) 2 D.Ω).coeFn_toLp
  have hf_tar := m3_ae_comp_Psi D hf_src
  have htrafo := trafoFst_ae D (graph volume D.Ω hψ)
  have hrhs : ((graph volume D.Ω' hpull).fst : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict D.Ω'] m3_pullTest D ψ := by
    rw [graph_fst]
    exact (hpull.memLp (μ := volume) 2 D.Ω').coeFn_toLp
  filter_upwards [htrafo, hf_tar, hrhs, ae_restrict_mem D.hΩ'.measurableSet]
    with y h1 h2 h3 hy
  have h1' : ((D.trafoFst (graph volume D.Ω hψ) :
      Lp ℝ 2 (volume.restrict D.Ω')) : EuclideanSpace ℝ (Fin d) → ℝ) y =
      (graph volume D.Ω hψ).fst (D.Ψ y) := h1
  have h2' : ((graph volume D.Ω hψ).fst : EuclideanSpace ℝ (Fin d) → ℝ) (D.Ψ y) =
      ψ (D.Ψ y) := h2
  have h3' : (((graph volume D.Ω' hpull).fst :
      Lp ℝ 2 (volume.restrict D.Ω')) : EuclideanSpace ℝ (Fin d) → ℝ) y =
      m3_pullTest D ψ y := h3
  rw [h1', h2', h3']
  exact (Set.indicator_of_mem hy (fun z => ψ (D.Ψ z))).symm

lemma trafoSnd_graph (D : M3Data d) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsTestFn D.Ω ψ) :
    D.trafoSnd (graph volume D.Ω hψ) =
      (graph volume D.Ω' (m3_isTestFn_pullTest D hψ)).snd := by
  let hpull := m3_isTestFn_pullTest D hψ
  apply Lp.ext
  have hs_src : ((graph volume D.Ω hψ).snd :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict D.Ω] gradient ψ := by
    rw [graph_snd]
    exact (hψ.memLp_gradient (μ := volume) 2 D.Ω).coeFn_toLp
  have hs_tar := m3_ae_comp_Psi D hs_src
  have htrafo := trafoSnd_ae D (graph volume D.Ω hψ)
  have hrhs : ((graph volume D.Ω' hpull).snd :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict D.Ω'] gradient (m3_pullTest D ψ) := by
    rw [graph_snd]
    exact (hpull.memLp_gradient (μ := volume) 2 D.Ω').coeFn_toLp
  filter_upwards [htrafo, hs_tar, hrhs, ae_restrict_mem D.hΩ'.measurableSet]
    with y h1 h2 h3 hy
  have h1' : ((D.trafoSnd (graph volume D.Ω hψ) :
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D.Ω')) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y =
      (fderiv ℝ D.Ψ y).adjoint ((graph volume D.Ω hψ).snd (D.Ψ y)) := h1
  have h2' : ((graph volume D.Ω hψ).snd :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (D.Ψ y) =
      gradient ψ (D.Ψ y) := h2
  have h3' : (((graph volume D.Ω' hpull).snd :
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D.Ω')) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y =
      gradient (m3_pullTest D ψ) y := h3
  rw [h1', h2', h3']
  exact (m3_gradient_pullTest D hψ hy).symm

lemma trafoPair_graph (D : M3Data d) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsTestFn D.Ω ψ) :
    D.trafoPair (graph volume D.Ω hψ) =
      graph volume D.Ω' (m3_isTestFn_pullTest D hψ) := by
  apply L2Pair.ext volume
  · simpa [trafoPair_fst] using trafoFst_graph D hψ
  · simpa [trafoPair_snd] using trafoSnd_graph D hψ

end M3Data


namespace M3Data

lemma trafoPair_sub (D : M3Data d) (v w : L2Pair volume D.Ω) :
    D.trafoPair v - D.trafoPair w = D.trafoPair (v - w) := by
  apply L2Pair.ext volume
  · simp only [WithLp.sub_fst, trafoPair_fst]
    exact trafoFst_sub D v w
  · simp only [WithLp.sub_snd, trafoPair_snd]
    exact trafoSnd_sub D v w

lemma trafoPair_norm_le (D : M3Data d) (v : L2Pair volume D.Ω) :
    ‖D.trafoPair v‖ ≤ Real.sqrt (D.J * (1 + D.C ^ 2)) * ‖v‖ := by
  have h := trafoPair_lipschitz D v 0
  have hv : v - 0 = v := sub_zero v
  rw [hv] at h
  have hK0 : 0 ≤ D.J * (1 + D.C ^ 2) := by
    have := D.hJ.le
    have := D.C_nonneg
    positivity
  have hsq : ‖D.trafoPair v‖ ^ 2 ≤
      (Real.sqrt (D.J * (1 + D.C ^ 2)) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK0]
    exact h
  have hR0 : 0 ≤ Real.sqrt (D.J * (1 + D.C ^ 2)) * ‖v‖ := by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR0 two_ne_zero).mp hsq

lemma continuous_trafoPair (D : M3Data d) : Continuous D.trafoPair := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let s := Real.sqrt (D.J * (1 + D.C ^ 2))
  have hbound : ∀ w, ‖D.trafoPair w - D.trafoPair v‖ ≤ s * ‖w - v‖ := by
    intro w
    rw [trafoPair_sub D w v]
    simpa [s] using trafoPair_norm_le D (w - v)
  refine squeeze_zero (fun w => norm_nonneg _) hbound ?_
  have hcont : Continuous (fun w : L2Pair volume D.Ω => ‖w - v‖) :=
    (continuous_id.sub continuous_const).norm
  have h := (hcont.tendsto v).const_mul s
  simpa using h

lemma trafoPair_mem_W12_of_mem_H01 (D : M3Data d) {v : L2Pair volume D.Ω}
    (hv : v ∈ H01 volume D.Ω) :
    D.trafoPair v ∈ W12 volume D.Ω' := by
  have hv' : v ∈ closure (testSubmodule volume D.Ω D.Ω : Set (L2Pair volume D.Ω)) := by
    rwa [H01, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hv
  have hsub : D.trafoPair '' (testSubmodule volume D.Ω D.Ω : Set (L2Pair volume D.Ω)) ⊆
      (W12 volume D.Ω' : Set (L2Pair volume D.Ω')) := by
    rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    rw [trafoPair_graph D hφ]
    exact graph_mem_W12 D.Ω' (m3_isTestFn_pullTest D hφ)
  exact closure_minimal hsub (isClosed_W12 D.Ω')
    (image_closure_subset_closure_image (continuous_trafoPair D) ⟨v, hv', rfl⟩)

end M3Data


section CutoffAndPullBack

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma m3_exists_cutoff_open (D : M3Data d) {K : Set 𝔼} (hK : IsCompact K)
    (hKΩ : K ⊆ D.Ω) :
    ∃ η : 𝔼 → ℝ, ∃ U : Set 𝔼, IsTestFn D.Ω η ∧ IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, η x = 1 ∧ fderiv ℝ η x = 0 ∧ gradient η x = 0 := by
  obtain ⟨V, hVo, hKV, hclVΩ, hclVc⟩ :=
    exists_open_between_and_isCompact_closure hK D.hΩ hKΩ
  obtain ⟨η, hη, hη01, hη1⟩ := exists_cutoff hclVc D.hΩ hclVΩ
  refine ⟨η, V, hη, hVo, hKV, fun x hx => ?_⟩
  have hxcl : x ∈ closure V := subset_closure hx
  refine ⟨hη1 x hxcl, ?_, ?_⟩
  · have heq : η =ᶠ[𝓝 x] (fun _ : 𝔼 => (1 : ℝ)) := by
      filter_upwards [hVo.mem_nhds hx] with z hz
      exact hη1 z (subset_closure hz)
    rw [heq.fderiv_eq]
    simp
  · have heq : η =ᶠ[𝓝 x] (fun _ : 𝔼 => (1 : ℝ)) := by
      filter_upwards [hVo.mem_nhds hx] with z hz
      exact hη1 z (subset_closure hz)
    have hf : fderiv ℝ η x = 0 := by rw [heq.fderiv_eq]; simp
    simp [gradient, hf]

lemma m3_fderiv_apply_eq_zero_of_notMem_tsupport {φ : 𝔼 → ℝ} {y : 𝔼}
    (hy : y ∉ tsupport φ) (w : 𝔼) : fderiv ℝ φ y w = 0 := by
  have hzero : φ =ᶠ[𝓝 y] (0 : 𝔼 → ℝ) := notMem_tsupport_iff_eventuallyEq.mp hy
  rw [hzero.fderiv_eq]
  simp

/-- Pullback of a test function on `Ω'` to a test function on `Ω`, extended by zero. -/
noncomputable def m3_pullBackTest (D : M3Data d) (φ : 𝔼 → ℝ) : 𝔼 → ℝ :=
  D.Ω.indicator fun x => φ (D.Φ x)

lemma m3_pullBackTest_tsupport_subset (D : M3Data d) {φ : 𝔼 → ℝ}
    (hφ : IsTestFn D.Ω' φ) :
    tsupport (m3_pullBackTest D φ) ⊆ D.Ψ '' tsupport φ := by
  have hK : IsCompact (tsupport φ) := hφ.hasCompactSupport
  have hKsub : D.Ψ '' tsupport φ ⊆ D.Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact D.hΨm (hφ.tsupport_subset hz)
  have hKimg : IsCompact (D.Ψ '' tsupport φ) :=
    hK.image_of_continuousOn (D.hΨ.continuousOn.mono hφ.tsupport_subset)
  have hsupp : Function.support (m3_pullBackTest D φ) ⊆ D.Ψ '' tsupport φ := by
    intro x hx
    have hxne : m3_pullBackTest D φ x ≠ 0 := hx
    have hxmem : x ∈ D.Ω := by
      by_contra hnot
      exact hxne (Set.indicator_of_notMem hnot _)
    have hφx : φ (D.Φ x) ≠ 0 := by
      simpa [m3_pullBackTest, Set.indicator_of_mem hxmem] using hxne
    have hmemK : D.Φ x ∈ tsupport φ := subset_tsupport φ hφx
    refine ⟨D.Φ x, hmemK, ?_⟩
    exact D.hl x hxmem
  exact closure_minimal hsupp hKimg.isClosed

lemma m3_isTestFn_pullBackTest (D : M3Data d) {φ : 𝔼 → ℝ}
    (hφ : IsTestFn D.Ω' φ) :
    IsTestFn D.Ω (m3_pullBackTest D φ) := by
  have hK : IsCompact (tsupport φ) := hφ.hasCompactSupport
  have hKsub : D.Ψ '' tsupport φ ⊆ D.Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact D.hΨm (hφ.tsupport_subset hz)
  have hKimg : IsCompact (D.Ψ '' tsupport φ) :=
    hK.image_of_continuousOn (D.hΨ.continuousOn.mono hφ.tsupport_subset)
  have hts : tsupport (m3_pullBackTest D φ) ⊆ D.Ψ '' tsupport φ :=
    m3_pullBackTest_tsupport_subset D hφ
  refine ⟨?_, ?_, hts.trans hKsub⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ D.Ω
    · have heq : (fun z => φ (D.Φ z)) =ᶠ[𝓝 x] m3_pullBackTest D φ := by
        filter_upwards [D.hΩ.mem_nhds hx] with z hz
        exact (Set.indicator_of_mem hz (fun z => φ (D.Φ z))).symm
      have hcomp : ContDiffAt ℝ ∞ (fun z => φ (D.Φ z)) x :=
        (hφ.contDiff.contDiffAt).comp x
          (D.hΦ.contDiffAt (D.hΩ.mem_nhds hx))
      exact hcomp.congr_of_eventuallyEq heq.symm
    · have hnot : x ∉ tsupport (m3_pullBackTest D φ) := by
        intro hxts
        exact hx (hKsub (hts hxts))
      have hzero : m3_pullBackTest D φ =ᶠ[𝓝 x] (0 : 𝔼 → ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : 𝔼 => (0 : ℝ)) x).congr_of_eventuallyEq hzero
  · exact IsCompact.of_isClosed_subset hKimg (isClosed_tsupport _) hts

lemma m3_gradient_pullBackTest (D : M3Data d) {φ : 𝔼 → ℝ} (hφ : IsTestFn D.Ω' φ)
    {x : 𝔼} (hx : x ∈ D.Ω) :
    gradient (m3_pullBackTest D φ) x =
      (fderiv ℝ D.Φ x).adjoint (gradient φ (D.Φ x)) := by
  have heq : (fun z => φ (D.Φ z)) =ᶠ[𝓝 x] m3_pullBackTest D φ := by
    filter_upwards [D.hΩ.mem_nhds hx] with z hz
    exact (Set.indicator_of_mem hz (fun z => φ (D.Φ z))).symm
  rw [heq.symm.gradient_eq]
  have hΦdiff : DifferentiableAt ℝ D.Φ x :=
    (D.hΦ.contDiffAt (D.hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hφdiff : DifferentiableAt ℝ φ (D.Φ x) :=
    (hφ.contDiff.contDiffAt (x := D.Φ x)).differentiableAt (by simp)
  have hchain : fderiv ℝ (fun z => φ (D.Φ z)) x =
      (fderiv ℝ φ (D.Φ x)).comp (fderiv ℝ D.Φ x) := by
    simpa [Function.comp_def] using fderiv_comp x hφdiff hΦdiff
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient]
  change fderiv ℝ (fun z => φ (D.Φ z)) x w = _
  rw [hchain, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_left]
  rw [← inner_gradient]

end CutoffAndPullBack


namespace M3Data

lemma trafoPair_mem_W12 [NeZero d] (D : M3Data d) {v : L2Pair volume D.Ω}
    (hv : v ∈ W12 volume D.Ω) :
    D.trafoPair v ∈ W12 volume D.Ω' := by
  classical
  refine mem_W12_of_integral fun φ hφ w => ?_
  let K : Set (EuclideanSpace ℝ (Fin d)) := D.Ψ '' tsupport φ
  have hKc : IsCompact K :=
    hφ.hasCompactSupport.image_of_continuousOn
      (D.hΨ.continuousOn.mono hφ.tsupport_subset)
  have hKsub : K ⊆ D.Ω := by
    rintro _ ⟨y, hy, rfl⟩
    exact D.hΨm (hφ.tsupport_subset hy)
  obtain ⟨η, U, hηtest, hUo, hKU, hηeq⟩ := m3_exists_cutoff_open D hKc hKsub
  let vc : L2Pair volume D.Ω := cutPair hηtest v
  have hvcH : vc ∈ H01 volume D.Ω := cutPair_mem_H01 D.hΩ hv hηtest
  have hWc : D.trafoPair vc ∈ W12 volume D.Ω' :=
    D.trafoPair_mem_W12_of_mem_H01 hvcH
  have hWc_int := integral_fst_mul_fderiv hWc hφ w
  have hcutfst_src : ((vc.fst : EuclideanSpace ℝ (Fin d) → ℝ))
      =ᵐ[volume.restrict D.Ω] fun x => η x ^ 2 * v.fst x := by
    have h := (memLp_cutFst (v := v) hηtest).coeFn_toLp
    have hvc : ((vc.fst : EuclideanSpace ℝ (Fin d) → ℝ))
        =ᵐ[volume.restrict D.Ω] cutFst v η := by
      simpa [vc, cutPair] using h
    filter_upwards [hvc] with x hx
    simpa [cutFst] using hx
  have hcutsnd_src : ((vc.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
      =ᵐ[volume.restrict D.Ω] cutSnd v η := by
    have h := (memLp_cutSnd (v := v) hηtest).coeFn_toLp
    simpa [vc, cutPair] using h
  have hcutfst_tar := m3_ae_comp_Psi D hcutfst_src
  have hcutsnd_tar := m3_ae_comp_Psi D hcutsnd_src
  have hfst_eq : ∫ y in D.Ω', (D.trafoPair v).fst y * fderiv ℝ φ y w =
      ∫ y in D.Ω', (D.trafoPair vc).fst y * fderiv ℝ φ y w := by
    refine integral_congr_ae ?_
    have htv := M3Data.trafoFst_ae' D v
    have htc := M3Data.trafoFst_ae' D vc
    filter_upwards [htv, htc, hcutfst_tar, ae_restrict_mem D.hΩ'.measurableSet]
      with y hyv hyc hycut hyΩ
    by_cases hyt : y ∈ tsupport φ
    · have hyU : D.Ψ y ∈ U := hKU ⟨y, hyt, rfl⟩
      have hηv := hηeq (D.Ψ y) hyU
      have hpair_v : ((D.trafoPair v).fst : EuclideanSpace ℝ (Fin d) → ℝ) y =
          v.fst (D.Ψ y) := by
        change ((D.trafoFst v : Lp ℝ 2 (volume.restrict D.Ω')) :
          EuclideanSpace ℝ (Fin d) → ℝ) y = _
        exact hyv
      have hpair_vc : ((D.trafoPair vc).fst : EuclideanSpace ℝ (Fin d) → ℝ) y =
          vc.fst (D.Ψ y) := by
        change ((D.trafoFst vc : Lp ℝ 2 (volume.restrict D.Ω')) :
          EuclideanSpace ℝ (Fin d) → ℝ) y = _
        exact hyc
      have hcutval : vc.fst (D.Ψ y) = η (D.Ψ y) ^ 2 * v.fst (D.Ψ y) := hycut
      rw [hpair_v, hpair_vc, hcutval, hηv.1]
      simp
    · have hzero : fderiv ℝ φ y w = 0 :=
        m3_fderiv_apply_eq_zero_of_notMem_tsupport hyt w
      rw [hzero]
      simp
  have hsnd_eq : ∫ y in D.Ω', φ y * ⟪(D.trafoPair v).snd y, w⟫_ℝ =
      ∫ y in D.Ω', φ y * ⟪(D.trafoPair vc).snd y, w⟫_ℝ := by
    refine integral_congr_ae ?_
    have htv := M3Data.trafoSnd_ae' D v
    have htc := M3Data.trafoSnd_ae' D vc
    filter_upwards [htv, htc, hcutsnd_tar, ae_restrict_mem D.hΩ'.measurableSet]
      with y hyv hyc hycut hyΩ
    by_cases hyt : y ∈ tsupport φ
    · have hyU : D.Ψ y ∈ U := hKU ⟨y, hyt, rfl⟩
      have hηv := hηeq (D.Ψ y) hyU
      have hcutval : cutSnd v η (D.Ψ y) = v.snd (D.Ψ y) := by
        simp [cutSnd, hηv.1, hηv.2.2]
      have hpair_v : ((D.trafoPair v).snd :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y =
          (fderiv ℝ D.Ψ y).adjoint (v.snd (D.Ψ y)) := by
        change ((D.trafoSnd v : Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict D.Ω')) : EuclideanSpace ℝ (Fin d) → _) y = _
        exact hyv
      have hpair_vc : ((D.trafoPair vc).snd :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y =
          (fderiv ℝ D.Ψ y).adjoint (cutSnd v η (D.Ψ y)) := by
        change ((D.trafoSnd vc : Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict D.Ω')) : EuclideanSpace ℝ (Fin d) → _) y = _
        rw [hyc, hycut]
      rw [hpair_v, hpair_vc, hcutval]
    · have hφzero : φ y = 0 := image_eq_zero_of_notMem_tsupport hyt
      rw [hφzero]
      simp
  calc
    ∫ y in D.Ω', (D.trafoPair v).fst y * fderiv ℝ φ y w
        = ∫ y in D.Ω', (D.trafoPair vc).fst y * fderiv ℝ φ y w := hfst_eq
    _ = -∫ y in D.Ω', φ y * ⟪(D.trafoPair vc).snd y, w⟫_ℝ := hWc_int
    _ = -∫ y in D.Ω', φ y * ⟪(D.trafoPair v).snd y, w⟫_ℝ := by
        rw [← hsnd_eq]

end M3Data


section ChangeAndInverse

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma m3_integral_comp_Phi (D : M3Data d) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : 𝔼 → E) :
    ∫ y in D.Ω', g y = D.J • ∫ x in D.Ω, g (D.Φ x) := by
  have hinj : InjOn D.Φ D.Ω := by
    intro x hx y hy hxy
    rw [← D.hl x hx, ← D.hl y hy, hxy]
  have hder : ∀ x ∈ D.Ω, HasFDerivWithinAt D.Φ (fderiv ℝ D.Φ x) D.Ω x := fun x hx =>
    m3_hasFDerivWithinAt_of_contDiffOn D.hΩ D.hΦ hx
  have himg : D.Φ '' D.Ω = D.Ω' := m3_image_eq D.hΦm D.hΨm D.hr
  have h := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
    D.hΩ.measurableSet hder hinj g
  rw [himg] at h
  calc
    ∫ y in D.Ω', g y
        = ∫ x in D.Ω, |(fderiv ℝ D.Φ x).det| • g (D.Φ x) := h
    _ = ∫ x in D.Ω, D.J • g (D.Φ x) := by
        refine setIntegral_congr_fun D.hΩ.measurableSet fun x hx => ?_
        rw [D.hdet x hx]
    _ = D.J • ∫ x in D.Ω, g (D.Φ x) := by
        simpa using integral_smul D.J (fun x : 𝔼 => g (D.Φ x))

lemma m3_ae_comp_Phi (D : M3Data d) {E : Type*} {f g : 𝔼 → E}
    (h : f =ᵐ[volume.restrict D.Ω'] g) :
    (fun x => f (D.Φ x)) =ᵐ[volume.restrict D.Ω] fun x => g (D.Φ x) := by
  have hne : ENNReal.ofReal D.J ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr D.hJ]
  have hpull := D.measurePreservingΦ.quasiMeasurePreserving.ae h
  have hscale := (Measure.ae_ennreal_smul_measure_iff hne).mp hpull
  filter_upwards [hscale, ae_restrict_mem D.hΩ.measurableSet] with x hx hxΩ
  have hΦeq : D.Φhat x = D.Φ x := Set.indicator_of_mem hxΩ _
  simpa [hΦeq] using hx

lemma m3_fderiv_comp_left_inverse (D : M3Data d) {x : 𝔼} (hx : x ∈ D.Ω) :
    (fderiv ℝ D.Ψ (D.Φ x)).comp (fderiv ℝ D.Φ x) =
      ContinuousLinearMap.id ℝ 𝔼 := by
  have hΦdiff : DifferentiableAt ℝ D.Φ x :=
    (D.hΦ.contDiffAt (D.hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hΨdiff : DifferentiableAt ℝ D.Ψ (D.Φ x) :=
    (D.hΨ.contDiffAt (D.hΩ'.mem_nhds (D.hΦm hx))).differentiableAt (by simp)
  have heq : (D.Ψ ∘ D.Φ) =ᶠ[𝓝 x] id := by
    filter_upwards [D.hΩ.mem_nhds hx] with z hz
    simp [Function.comp_apply, D.hl z hz]
  have hcomp := fderiv_comp x hΨdiff hΦdiff
  have hid := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) heq
  rw [hcomp] at hid
  simpa using hid

lemma m3_fderiv_adjoint_comp_left_inverse (D : M3Data d) {x : 𝔼} (hx : x ∈ D.Ω) :
    (fderiv ℝ D.Φ x).adjoint.comp (fderiv ℝ D.Ψ (D.Φ x)).adjoint =
      ContinuousLinearMap.id ℝ 𝔼 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [ContinuousLinearMap.adjoint_inner_left]
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hcomp := congrArg (fun L : 𝔼 →L[ℝ] 𝔼 => L w)
    (m3_fderiv_comp_left_inverse D hx)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
  rw [hcomp]

lemma m3_adjoint_comp_apply (D : M3Data d) {x : 𝔼} (hx : x ∈ D.Ω) (v : 𝔼) :
    (fderiv ℝ D.Φ x).adjoint ((fderiv ℝ D.Ψ (D.Φ x)).adjoint v) = v := by
  have h := congrArg (fun L : 𝔼 →L[ℝ] 𝔼 => L v)
    (m3_fderiv_adjoint_comp_left_inverse D hx)
  simpa using h

end ChangeAndInverse


section SourceAe

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma m3_pushLp_ae_Phi (D : M3Data d) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : Lp E 2 (volume.restrict D.Ω)) :
    ∀ᵐ x ∂volume.restrict D.Ω,
      ((m3_pushLp E D.Ω D.Ω' D.J D.Ψhat D.measurePreservingΨ f :
        Lp E 2 (volume.restrict D.Ω')) : 𝔼 → E) (D.Φ x) = f x := by
  have htar := m3_pushLp_ae E D.Ω D.Ω' D.J D.Ψhat D.measurePreservingΨ f
  have hpull := m3_ae_comp_Phi D htar
  filter_upwards [hpull, ae_restrict_mem D.hΩ.measurableSet] with x hx hxΩ
  have hΨhat : D.Ψhat (D.Φ x) = D.Ψ (D.Φ x) :=
    Set.indicator_of_mem (D.hΦm hxΩ) _
  have hx' : ((m3_pushLp E D.Ω D.Ω' D.J D.Ψhat D.measurePreservingΨ f :
      Lp E 2 (volume.restrict D.Ω')) : 𝔼 → E) (D.Φ x) =
      f (D.Ψhat (D.Φ x)) := hx
  rw [hx', hΨhat, D.hl x hxΩ]

lemma trafoFst_ae_Phi (D : M3Data d) (v : L2Pair volume D.Ω) :
    ∀ᵐ x ∂volume.restrict D.Ω,
      ((D.trafoPair v).fst : 𝔼 → ℝ) (D.Φ x) = v.fst x := by
  have htar : ((D.trafoFst v : Lp ℝ 2 (volume.restrict D.Ω')) : 𝔼 → ℝ)
      =ᵐ[volume.restrict D.Ω'] fun y => v.fst (D.Ψ y) := M3Data.trafoFst_ae' D v
  have hpull := m3_ae_comp_Phi D htar
  filter_upwards [hpull, ae_restrict_mem D.hΩ.measurableSet] with x hx hxΩ
  have hx' : ((D.trafoFst v : Lp ℝ 2 (volume.restrict D.Ω')) : 𝔼 → ℝ) (D.Φ x) =
      v.fst (D.Ψ (D.Φ x)) := hx
  have hx'' : ((D.trafoPair v).fst : 𝔼 → ℝ) (D.Φ x) =
      ((D.trafoFst v : Lp ℝ 2 (volume.restrict D.Ω')) : 𝔼 → ℝ) (D.Φ x) := rfl
  rw [hx'', hx', D.hl x hxΩ]

lemma trafoSnd_ae_Phi (D : M3Data d) (v : L2Pair volume D.Ω) :
    ∀ᵐ x ∂volume.restrict D.Ω,
      ((D.trafoPair v).snd : 𝔼 → 𝔼) (D.Φ x) =
        (fderiv ℝ D.Ψ (D.Φ x)).adjoint (v.snd x) := by
  have htar : ((D.trafoSnd v : Lp 𝔼 2 (volume.restrict D.Ω')) : 𝔼 → 𝔼)
      =ᵐ[volume.restrict D.Ω'] fun y =>
        (fderiv ℝ D.Ψ y).adjoint (v.snd (D.Ψ y)) := M3Data.trafoSnd_ae' D v
  have hpull := m3_ae_comp_Phi D htar
  filter_upwards [hpull, ae_restrict_mem D.hΩ.measurableSet] with x hx hxΩ
  have hx' : ((D.trafoSnd v : Lp 𝔼 2 (volume.restrict D.Ω')) : 𝔼 → 𝔼) (D.Φ x) =
      (fderiv ℝ D.Ψ (D.Φ x)).adjoint (v.snd (D.Ψ (D.Φ x))) := hx
  have hx'' : ((D.trafoPair v).snd : 𝔼 → 𝔼) (D.Φ x) =
      ((D.trafoSnd v : Lp 𝔼 2 (volume.restrict D.Ω')) : 𝔼 → 𝔼) (D.Φ x) := rfl
  rw [hx'', hx', D.hl x hxΩ]

end SourceAe


section TransportTheorem

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma m3_trafo_isWeakSolution [NeZero d]
    {c c' : CoeffField 𝔼 volume} (D : M3Data d)
    (hA : ∀ x ∈ D.Ω, ∀ ξ η : 𝔼,
      ⟪c'.A (D.Φ x) ξ, η⟫_ℝ =
        ⟪c.A x ((fderiv ℝ D.Φ x).adjoint ξ),
          (fderiv ℝ D.Φ x).adjoint η⟫_ℝ)
    {F : Lp ℝ 2 (volume.restrict D.Ω)} {v : L2Pair volume D.Ω}
    (hv : c.IsWeakSolution F v) :
    c'.IsWeakSolution
      (m3_pushLp ℝ D.Ω D.Ω' D.J D.Ψhat D.measurePreservingΨ F)
      (D.trafoPair v) := by
  rw [CoeffField.isWeakSolution_iff] at hv ⊢
  obtain ⟨hvW, hvEq⟩ := hv
  refine ⟨D.trafoPair_mem_W12 hvW, fun φ hφ => ?_⟩
  let F' : Lp ℝ 2 (volume.restrict D.Ω') :=
    m3_pushLp ℝ D.Ω D.Ω' D.J D.Ψhat D.measurePreservingΨ F
  let v' : L2Pair volume D.Ω' := D.trafoPair v
  let ψ : 𝔼 → ℝ := m3_pullBackTest D φ
  have hψ : IsTestFn D.Ω ψ := m3_isTestFn_pullBackTest D hφ
  calc
    ∫ y in D.Ω', ⟪c'.A y (v'.snd y), gradient φ y⟫_ℝ
        = D.J • ∫ x in D.Ω,
            ⟪c'.A (D.Φ x) (v'.snd (D.Φ x)), gradient φ (D.Φ x)⟫_ℝ :=
          m3_integral_comp_Phi D
            (fun y => ⟪c'.A y (v'.snd y), gradient φ y⟫_ℝ)
    _ = D.J • ∫ x in D.Ω, ⟪c.A x (v.snd x), gradient ψ x⟫_ℝ := by
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [trafoSnd_ae_Phi D v, ae_restrict_mem D.hΩ.measurableSet]
            with x hvs hx
          have hgrad := m3_gradient_pullBackTest D hφ hx
          rw [hvs, hA x hx]
          rw [m3_adjoint_comp_apply D hx (v.snd x), hgrad]
    _ = D.J • ∫ x in D.Ω, F x * ψ x := by rw [hvEq ψ hψ]
    _ = ∫ y in D.Ω', F' y * φ y := by
          symm
          calc
            ∫ y in D.Ω', F' y * φ y
                = D.J • ∫ x in D.Ω, F' (D.Φ x) * φ (D.Φ x) :=
                  m3_integral_comp_Phi D (fun y => F' y * φ y)
            _ = D.J • ∫ x in D.Ω, F x * ψ x := by
                  congr 1
                  refine integral_congr_ae ?_
                  filter_upwards [m3_pushLp_ae_Phi D F,
                    ae_restrict_mem D.hΩ.measurableSet] with x hxF hx
                  have hψx : ψ x = φ (D.Φ x) := by
                    simp [ψ, m3_pullBackTest, Set.indicator_of_mem hx]
                  rw [hxF, hψx]

end TransportTheorem


section Final

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- **`transport_isWeakSolution`, proved in member file.** Weak solutions under a
diffeomorphism with constant Jacobian. -/
theorem transport_isWeakSolution_m3 [NeZero d] {c c' : CoeffField 𝔼 volume} {Ω Ω' : Set 𝔼}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') {Φ Ψ : 𝔼 → 𝔼} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hΨ : ContDiffOn ℝ ∞ Ψ Ω') (hΦm : MapsTo Φ Ω Ω') (hΨm : MapsTo Ψ Ω' Ω)
    (hl : ∀ x ∈ Ω, Ψ (Φ x) = x) (hr : ∀ z ∈ Ω', Φ (Ψ z) = z) {J M : ℝ} (hJ : 0 < J)
    (hdet : ∀ x ∈ Ω, |(fderiv ℝ Φ x).det| = J) (hM : ∀ x ∈ Ω, ‖fderiv ℝ Φ x‖ ≤ M)
    (hM' : ∀ z ∈ Ω', ‖fderiv ℝ Ψ z‖ ≤ M)
    (hA : ∀ x ∈ Ω, ∀ ξ η : 𝔼, ⟪c'.A (Φ x) ξ, η⟫_ℝ =
      ⟪c.A x (ContinuousLinearMap.adjoint (fderiv ℝ Φ x) ξ),
        ContinuousLinearMap.adjoint (fderiv ℝ Φ x) η⟫_ℝ)
    {F : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω} (hv : c.IsWeakSolution F v) :
    ∃ (F' : Lp ℝ 2 (volume.restrict Ω')) (v' : L2Pair volume Ω'), c'.IsWeakSolution F' v' ∧
      (∀ᵐ x ∂volume.restrict Ω, F' (Φ x) = F x) ∧
      (∀ᵐ x ∂volume.restrict Ω, v'.fst (Φ x) = v.fst x) ∧
      ‖F'‖ ^ 2 = J * ‖F‖ ^ 2 ∧ ‖v'.fst‖ ^ 2 = J * ‖v.fst‖ ^ 2 := by
  classical
  let D : M3Data d :=
    { Ω := Ω, Ω' := Ω', Φ := Φ, Ψ := Ψ, J := J, M := M,
      hΩ := hΩ, hΩ' := hΩ', hJ := hJ, hΦ := hΦ, hΨ := hΨ,
      hΦm := hΦm, hΨm := hΨm, hl := hl, hr := hr, hdet := hdet, hM := hM' }
  let F' : Lp ℝ 2 (volume.restrict Ω') :=
    m3_pushLp ℝ D.Ω D.Ω' D.J D.Ψhat D.measurePreservingΨ F
  let v' : L2Pair volume Ω' := D.trafoPair v
  have hweak : c'.IsWeakSolution F' v' := by
    have hA' : ∀ x ∈ D.Ω, ∀ ξ η : 𝔼,
        ⟪c'.A (D.Φ x) ξ, η⟫_ℝ =
          ⟪c.A x ((fderiv ℝ D.Φ x).adjoint ξ),
            (fderiv ℝ D.Φ x).adjoint η⟫_ℝ := by
      intro x hx
      exact hA x hx
    simpa [F', v', D] using m3_trafo_isWeakSolution D hA' hv
  refine ⟨F', v', hweak, ?_, ?_, ?_, ?_⟩
  · simpa [F', D] using m3_pushLp_ae_Phi D F
  · simpa [v', D] using trafoFst_ae_Phi D v
  · simpa [F', D] using m3_pushLp_norm_sq ℝ D.Ω D.Ω' D.J D.hJ.le
      D.Ψhat D.measurePreservingΨ F
  · have hvnorm : ‖v'.fst‖ ^ 2 = D.J * ‖v.fst‖ ^ 2 := by
      change ‖m3_pushLp ℝ D.Ω D.Ω' D.J D.Ψhat D.measurePreservingΨ v.fst‖ ^ 2 =
        D.J * ‖v.fst‖ ^ 2
      exact m3_pushLp_norm_sq ℝ D.Ω D.Ω' D.J D.hJ.le
        D.Ψhat D.measurePreservingΨ v.fst
    simpa [v', D] using hvnorm

end Final

end ConicalKahler.Sobolev
