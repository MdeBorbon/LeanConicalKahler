module

public import CalabiYau.Geometry.Kahler.Laplacian
public import CalabiYau.Geometry.Kahler.Ricci
public import ConicalKahler.Cone.Kahler

/-!
# Restriction and transport of Kähler and conical Kähler forms

This module discharges the restriction/transport part of `STATUS.md` outstanding
obligation 1 for Kähler and conical Kähler forms.

The main new results are:

* `ConicalKahler.ConeRestriction.ricciForm_restrictOpen_sw6`: the Ricci form of an upstream
  `KahlerForm` commutes with the restriction `kahlerRestrictOpen` on every open submanifold.
* `ConicalKahler.ConeRestriction.isRicciFlat_restrictOpen` and
  `ConicalKahler.ConeRestriction.IsKahlerEinsteinForm.restrictOpen`: Ricci-flatness and the
  Kähler–Einstein equation `Ric(ω) = λ ω` restrict to every open submanifold.
* `ConicalKahler.ConeRestriction.IsConeAlongOn` (alias `IsQuasiIsometricConeOn`) and
  `ConicalKahler.ConeRestriction.ConeComparableInOn`: a cone condition for Kähler forms on an arbitrary
  open subset `U ⊆ X \ D`, evaluated via `metricQuadraticInOpenAdaptedChart`.
* `ConicalKahler.ConeRestriction.IsConeAlong.restrictOpenOn`: the restriction of a `ConeKahlerForm`
  form to any open `U ⊆ X \ D` satisfies the open-subset cone condition.
* `ConicalKahler.ConeRestriction.coneKahlerFormRestrictOpen_isKahlerEinstein`: Kähler–Einstein conical
  Kähler forms restrict to Kähler–Einstein conical Kähler forms on open subsets of `X \ D`.
* `ConeComparableInOn.restrOpen` and `IsConeAlongOn.exists_chart_subset`: charts can be shrunk
  to any open neighbourhood with the same constant.
* Positivity and nonnegativity of the open-adapted-chart quadratic form, monotonicity in the
  comparison constant, and the model/standard-cone sanity checks.

## Implementation note on `restrictOpen`

The prebuilt `calabiyau` oleans in this workspace do not include
`CalabiYau.Geometry.Complex.DDBar.ScalarPotential.Componentwise.RestrictOpen`. To keep every
declaration in this member's own namespace and avoid reusing upstream names, this file gives
namespace-local copies `ConicalKahler.ConeRestriction.formFieldRestrictOpen` and
`ConicalKahler.ConeRestriction.kahlerRestrictOpen` with exactly the same definitions as upstream
`FormField.restrictOpen` and `KahlerForm.restrictOpen` (plus the chart-compatibility lemmas
`openChart_*_sw6` and `formFieldRestrictOpen_*`). All restriction theorems below are stated for
these namespace-local functions; when the upstream olean is available, the same proofs apply
verbatim to the upstream functions by unfolding them. No root-level declaration is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ConicalKahler.ConeRestriction

open Filter Topology
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]

/-- Pointwise restriction to an open submanifold with its induced atlas. -/
def formFieldRestrictOpen {k : ℕ}
    (α : FormField (EuclideanSpace ℂ (Fin n)) M k) (U : TopologicalSpace.Opens M) :
    FormField (EuclideanSpace ℂ (Fin n)) U k := fun x => α (x : M)

theorem openChart_source_sw6 (U : TopologicalSpace.Opens M) (x : U) :
    (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x).source =
      (Subtype.val : U → M) ⁻¹'
        (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (x : M)).source := by
  simp only [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source]

theorem openChart_symm_sw6 (U : TopologicalSpace.Opens M) (x : U)
    {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x).target) :
    ((extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x).symm z : M) =
      (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (x : M)).symm z := by
  let eU := extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x
  let eM := extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (x : M)
  have hyM : ((eU.symm z : U) : M) ∈ eM.source := by
    have hy := eU.map_target hz
    rw [openChart_source_sw6 U x] at hy
    exact hy
  have heval : eM ((eU.symm z : U) : M) = z := eU.right_inv hz
  calc
    ((eU.symm z : U) : M) = eM.symm (eM ((eU.symm z : U) : M)) :=
      (eM.left_inv hyM).symm
    _ = eM.symm z := by rw [heval]

theorem openChart_target_subset_sw6 (U : TopologicalSpace.Opens M) (x : U) :
    (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x).target ⊆
      (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (x : M)).target := by
  intro z hz
  let eU := extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x
  let eM := extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (x : M)
  have hyM : ((eU.symm z : U) : M) ∈ eM.source := by
    have hy := eU.map_target hz
    rw [openChart_source_sw6 U x] at hy
    exact hy
  have heval : eM ((eU.symm z : U) : M) = z := eU.right_inv hz
  rw [← heval]
  exact eM.map_source hyM

variable [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M] [T2Space M]

omit [T2Space M] in
theorem openTangentCoordChange_sw6 (U : TopologicalSpace.Opens M)
    (x y z : U) (hz : z ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x).source) :
    tangentCoordChange 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x y z =
      tangentCoordChange 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (x : M) (y : M) (z : M) := by
  let eUx := extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x
  let eUy := extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) y
  let eMx := extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (x : M)
  let eMy := extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (y : M)
  have hzT : eUx z ∈ eUx.target := eUx.map_source hz
  have hEq : eUy ∘ eUx.symm =ᶠ[𝓝 (eUx z)] eMy ∘ eMx.symm := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hzT] with w hw
    change eMy ((eUx.symm w : U) : M) = eMy (eMx.symm w)
    rw [openChart_symm_sw6 U x hw]
  simp only [tangentCoordChange_def, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ]
  exact hEq.fderiv_eq

omit [T2Space M] in
theorem openChartRep_sw6 {k : ℕ} (U : TopologicalSpace.Opens M)
    (α : FormField (EuclideanSpace ℂ (Fin n)) M k) (x : U)
    {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x).target) :
    (formFieldRestrictOpen α U).chartRep x z = α.chartRep (x : M) z := by
  let eU := extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x
  let eM := extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (x : M)
  change (α ((eU.symm z : U) : M)).compContinuousLinearMap
      (tangentCoordChange 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x (eU.symm z) (eU.symm z)) =
    (α (eM.symm z)).compContinuousLinearMap
      (tangentCoordChange 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (x : M) (eM.symm z) (eM.symm z))
  rw [openTangentCoordChange_sw6 U x (eU.symm z) (eU.symm z) (eU.map_target hz)]
  rw [openChart_symm_sw6 U x hz]

omit [T2Space M] in
/-- Smooth form restriction and exterior-derivative naturality for the induced open atlas. -/
theorem formFieldRestrictOpen_isSmooth_extDeriv {k : ℕ}
    (α : FormField (EuclideanSpace ℂ (Fin n)) M k) (hα : α.IsSmooth)
    (U : TopologicalSpace.Opens M) :
    (formFieldRestrictOpen α U).IsSmooth ∧
      formFieldRestrictOpen α.extDeriv U = (formFieldRestrictOpen α U).extDeriv := by
  constructor
  · intro x
    exact ((hα (x : M)).mono (openChart_target_subset_sw6 U x)).congr
      (fun z hz => openChartRep_sw6 U α x hz)
  · funext x
    change _root_.extDeriv (α.chartRep (x : M))
        (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (x : M) (x : M)) =
      _root_.extDeriv ((formFieldRestrictOpen α U).chartRep x)
        (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x x)
    have hcenter : extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x x =
        extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (x : M) (x : M) := rfl
    rw [← hcenter]
    apply Filter.EventuallyEq.extDeriv_eq
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds
      (mem_extChartAt_target x)] with z hz
    exact (openChartRep_sw6 U α x hz).symm

omit [T2Space M] in
/-- An actual smooth exact primitive restricts to an exact primitive. -/
theorem formFieldRestrictOpen_isExact {k : ℕ}
    (α : FormField (EuclideanSpace ℂ (Fin n)) M (k + 1)) (hα : α.IsExact)
    (U : TopologicalSpace.Opens M) : (formFieldRestrictOpen α U).IsExact := by
  obtain ⟨β, hβ, hβα⟩ := hα
  obtain ⟨hβU, hderiv⟩ := formFieldRestrictOpen_isSmooth_extDeriv β hβ U
  refine ⟨formFieldRestrictOpen β U, hβU, ?_⟩
  rw [← hderiv, hβα]

/-- The Kähler form on the actual open submanifold, with the original pointwise field. -/
noncomputable def kahlerRestrictOpen (ω₀ : KahlerForm n M)
    (U : TopologicalSpace.Opens M) : KahlerForm n U where
  toFormField := formFieldRestrictOpen ω₀.toFormField U
  isSmooth' := (formFieldRestrictOpen_isSmooth_extDeriv ω₀.toFormField ω₀.isSmooth U).1
  isPositive' := fun x => ω₀.isPositive (x : M)
  isClosed' := by
    have hderiv := (formFieldRestrictOpen_isSmooth_extDeriv ω₀.toFormField ω₀.isSmooth U).2
    change (formFieldRestrictOpen ω₀.toFormField U).extDeriv = 0
    rw [← hderiv]
    have hclosed : ω₀.toFormField.extDeriv = 0 := ω₀.isClosed
    rw [hclosed]
    rfl

omit [T2Space M] in
/-- Restriction preserves the pointwise Kähler form exactly. -/
@[simp]
theorem kahlerRestrictOpen_apply (ω₀ : KahlerForm n M)
    (U : TopologicalSpace.Opens M) (x : U) : kahlerRestrictOpen ω₀ U x = ω₀ (x : M) := rfl

end ConicalKahler.ConeRestriction

namespace ConicalKahler.ConeRestriction

open Filter Topology
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]

lemma ddbar_eventuallyEq_sw6 {f g : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (h : f =ᶠ[𝓝 z] g) : ddbar f z = ddbar g z := by
  unfold ddbar
  congr 1
  apply Filter.EventuallyEq.extDeriv_eq
  filter_upwards [h.fderiv (𝕜 := ℝ)] with w hw
  rw [hw]

lemma metricInChart_restrictOpen_sw6 (ω₀ : KahlerForm n M) (U : TopologicalSpace.Opens M)
    (x : U) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x).target) :
    (kahlerRestrictOpen ω₀ U).metricInChart x z = ω₀.metricInChart (x : M) z := by
  unfold KahlerForm.metricInChart
  exact congrArg (fun α => α.coeffMatrix) (openChartRep_sw6 U ω₀.toFormField x hz)

lemma logDetInChart_restrictOpen_eventuallyEq_sw6 (ω₀ : KahlerForm n M)
    (U : TopologicalSpace.Opens M) (x : U) :
    (kahlerRestrictOpen ω₀ U).logDetInChart x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x x)]
      ω₀.logDetInChart (x : M) := by
  filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z hz
  unfold KahlerForm.logDetInChart
  rw [metricInChart_restrictOpen_sw6 ω₀ U x hz]

theorem ricciForm_restrictOpen_apply_sw6 (ω₀ : KahlerForm n M)
    (U : TopologicalSpace.Opens M) (x : U) :
    (kahlerRestrictOpen ω₀ U).ricciForm x = ω₀.ricciForm (x : M) := by
  unfold KahlerForm.ricciForm
  have hcenter : extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x x =
      extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (x : M) (x : M) := rfl
  rw [← hcenter]
  exact congrArg Neg.neg
    (ddbar_eventuallyEq_sw6 (logDetInChart_restrictOpen_eventuallyEq_sw6 ω₀ U x))

theorem ricciForm_restrictOpen_sw6 (ω₀ : KahlerForm n M) (U : TopologicalSpace.Opens M) :
    (kahlerRestrictOpen ω₀ U).ricciForm = formFieldRestrictOpen (ω₀.ricciForm) U := by
  funext x
  rw [ricciForm_restrictOpen_apply_sw6]
  rfl

end ConicalKahler.ConeRestriction

namespace ConicalKahler.ConeRestriction

open Filter Topology
open scoped Manifold ContDiff ComplexOrder

section ConeOnOpen

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℂ (Fin n)) X]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω X]

/-- The Hermitian quadratic form of a Kähler form `ω₀` on an open subset `U ⊆ X \ D` in an
adapted chart `χ` at `p ∈ D`, evaluated at `z` (with `z 0 ≠ 0`) and at the point of `U` if it
lies there. -/
noncomputable def metricQuadraticInOpenAdaptedChart
    (D : SmoothDivisor n X) (U : TopologicalSpace.Opens D.complement)
    (ω₀ : KahlerForm n U) {p : X}
    (χ : DivisorChart n X D.carrier p) (z : EuclideanSpace ℂ (Fin n))
    (hz : z ∈ χ.coord.target) (haway : z 0 ≠ 0)
    (hmem : (χ.symmComplement hz haway : D.complement) ∈ U)
    (v : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ((ω₀ ⟨χ.symmComplement hz haway, hmem⟩).compContinuousLinearMap
      (fderiv ℝ (χ.toChartAt (χ.coord.symm z)) z)) ![v, Complex.I • v] / 2

/-- The cone comparison `C⁻¹ q_model ≤ q^χ ≤ C q_model` for a form on an open subset
`U ⊆ X \ D`, only at chart points that actually lie in `U`. -/
def ConeComparableInOn (D : SmoothDivisor n X) (β : ConeAngle)
    (U : TopologicalSpace.Opens D.complement) (ω₀ : KahlerForm n U)
    {p : X} (χ : DivisorChart n X D.carrier p) (C : ℝ) : Prop :=
  ∀ (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ χ.coord.target) (haway : z 0 ≠ 0)
    (hmem : (χ.symmComplement hz haway : D.complement) ∈ U)
    (v : EuclideanSpace ℂ (Fin n)),
    C⁻¹ * modelConeQuadratic (singleConeWeights β) z v ≤
        metricQuadraticInOpenAdaptedChart D U ω₀ χ z hz haway hmem v ∧
      metricQuadraticInOpenAdaptedChart D U ω₀ χ z hz haway hmem v ≤
        C * modelConeQuadratic (singleConeWeights β) z v

/-- The quasi-isometric cone condition along `D` for a Kähler form on an open subset of
`X \ D`. -/
def IsConeAlongOn (D : SmoothDivisor n X) (β : ConeAngle)
    (U : TopologicalSpace.Opens D.complement) (ω₀ : KahlerForm n U) : Prop :=
  ∀ p : X, p ∈ D.carrier →
    ∃ (χ : DivisorChart n X D.carrier p) (C : ℝ), 1 ≤ C ∧
      ConeComparableInOn D β U ω₀ χ C

/-- `IsConeAlongOn` is an alias for `IsQuasiIsometricConeOn`. -/
abbrev IsQuasiIsometricConeOn (D : SmoothDivisor n X) (β : ConeAngle)
    (U : TopologicalSpace.Opens D.complement) (ω₀ : KahlerForm n U) : Prop :=
  IsConeAlongOn D β U ω₀

/-- For the restricted form, the open-adapted-chart quadratic form is the original adapted-chart
quadratic form. -/
theorem metricQuadraticInOpenAdaptedChart_restrictOpen
    (D : SmoothDivisor n X) (U : TopologicalSpace.Opens D.complement)
    (ω₀ : KahlerForm n D.complement) {p : X}
    (χ : DivisorChart n X D.carrier p) (z : EuclideanSpace ℂ (Fin n))
    (hz : z ∈ χ.coord.target) (haway : z 0 ≠ 0)
    (hmem : (χ.symmComplement hz haway : D.complement) ∈ U)
    (v : EuclideanSpace ℂ (Fin n)) :
    metricQuadraticInOpenAdaptedChart D U (kahlerRestrictOpen ω₀ U) χ z hz haway hmem v =
      metricQuadraticInAdaptedChart D ω₀ χ z hz haway v :=
  rfl

/-- Restriction of a cone comparison in a fixed adapted chart. -/
theorem ConeComparableIn.restrictOpenOn (D : SmoothDivisor n X) (β : ConeAngle)
    {ω₀ : KahlerForm n D.complement} {p : X}
    {χ : DivisorChart n X D.carrier p} {C : ℝ}
    (h : ConeComparableIn D β ω₀ χ C)
    (U : TopologicalSpace.Opens D.complement) :
    ConeComparableInOn D β U (kahlerRestrictOpen ω₀ U) χ C := by
  intro z hz haway hmem v
  rw [metricQuadraticInOpenAdaptedChart_restrictOpen]
  exact h z hz haway v

/-- **Restriction of the cone condition:** if `ω₀` is quasi-isometrically conical along `D`,
then its restriction to any open subset of `X \ D` satisfies the open-subset cone condition. -/
theorem IsConeAlong.restrictOpenOn (D : SmoothDivisor n X) (β : ConeAngle)
    {ω₀ : KahlerForm n D.complement} (h : IsConeAlong D β ω₀)
    (U : TopologicalSpace.Opens D.complement) :
    IsConeAlongOn D β U (kahlerRestrictOpen ω₀ U) := by
  intro p hp
  obtain ⟨χ, C, hC, hcomp⟩ := h p hp
  exact ⟨χ, C, hC, ConeComparableIn.restrictOpenOn D β hcomp U⟩

/-- Enlarging the constant in `ConeComparableInOn`. -/
theorem ConeComparableInOn.mono (D : SmoothDivisor n X) (β : ConeAngle)
    {U : TopologicalSpace.Opens D.complement} {ω₀ : KahlerForm n U} {p : X}
    {χ : DivisorChart n X D.carrier p} {C : ℝ}
    (h : ConeComparableInOn D β U ω₀ χ C) (hC : 0 < C) {C' : ℝ} (hCC' : C ≤ C') :
    ConeComparableInOn D β U ω₀ χ C' := by
  intro z hz haway hmem v
  obtain ⟨h1, h2⟩ := h z hz haway hmem v
  have hq := modelConeQuadratic_nonneg (singleConeWeights β) z v
  have hinv : C'⁻¹ ≤ C⁻¹ := inv_anti₀ hC hCC'
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hinv hq) h1,
    le_trans h2 (mul_le_mul_of_nonneg_right hCC' hq)⟩

/-- The Kähler–Einstein equation on a general `KahlerForm`. -/
def IsKahlerEinsteinForm (ω₀ : KahlerForm n X) (lam : ℝ) : Prop :=
  ω₀.ricciForm = lam • ω₀.toFormField

/-- Kähler–Einstein forms restrict to open submanifolds. -/
theorem IsKahlerEinsteinForm.restrictOpen
    {ω₀ : KahlerForm n X} {lam : ℝ} (h : IsKahlerEinsteinForm ω₀ lam)
    (U : TopologicalSpace.Opens X) :
    IsKahlerEinsteinForm (kahlerRestrictOpen ω₀ U) lam := by
  unfold IsKahlerEinsteinForm at h ⊢
  rw [ricciForm_restrictOpen_sw6 ω₀ U, h]
  funext x
  rfl

/-- Ricci-flatness restricts to open submanifolds. -/
theorem isRicciFlat_restrictOpen
    {ω₀ : KahlerForm n X} (h : ω₀.IsRicciFlat) (U : TopologicalSpace.Opens X) :
    (kahlerRestrictOpen ω₀ U).IsRicciFlat := by
  unfold KahlerForm.IsRicciFlat at h ⊢
  rw [ricciForm_restrictOpen_sw6 ω₀ U, h]
  funext x
  rfl

/-- A conical Kähler form on an open subset of `X \ D`. -/
structure ConeKahlerFormOn (D : SmoothDivisor n X) (β : ConeAngle)
    (U : TopologicalSpace.Opens D.complement) where
  form : KahlerForm n U
  cone_condition : IsConeAlongOn D β U form

namespace ConeKahlerFormOn

/-- `Ric(ω) = λ ω` on an open part of `X \ D`. -/
def IsKahlerEinstein {D : SmoothDivisor n X} {β : ConeAngle}
    {U : TopologicalSpace.Opens D.complement} (g : ConeKahlerFormOn D β U) (lam : ℝ) : Prop :=
  IsKahlerEinsteinForm g.form lam

end ConeKahlerFormOn

/-- Restriction of a conical Kähler form to an open subset of `X \ D`. -/
noncomputable def coneKahlerFormRestrictOpen {D : SmoothDivisor n X} {β : ConeAngle}
    (g : ConeKahlerForm D β) (U : TopologicalSpace.Opens D.complement) :
    ConeKahlerFormOn D β U where
  form := kahlerRestrictOpen g.form U
  cone_condition := IsConeAlong.restrictOpenOn D β g.cone_condition U

/-- **Kähler–Einstein restriction on the regular part:** if a conical Kähler form satisfies
`Ric(ω) = λ ω` on `X \ D`, then its restriction to every open subset of `X \ D` satisfies the
same equation. -/
theorem coneKahlerFormRestrictOpen_isKahlerEinstein {D : SmoothDivisor n X} {β : ConeAngle}
    {g : ConeKahlerForm D β} {lam : ℝ} (h : g.IsKahlerEinstein lam)
    (U : TopologicalSpace.Opens D.complement) :
    (coneKahlerFormRestrictOpen g U).IsKahlerEinstein lam := by
  change IsKahlerEinsteinForm g.form lam at h
  unfold ConeKahlerFormOn.IsKahlerEinstein coneKahlerFormRestrictOpen
  exact IsKahlerEinsteinForm.restrictOpen h U


/-- The standard cone form on the complement of the coordinate hyperplane satisfies the
open-subset cone condition on every open subset of the complement. -/
theorem modelOnHyperplane_isConeAlongOn (β : ConeAngle)
    (U : TopologicalSpace.Opens (coordHyperplane n).complement) :
    IsConeAlongOn (coordHyperplane n) β U (kahlerRestrictOpen (modelOnHyperplane β) U) :=
  IsConeAlong.restrictOpenOn (coordHyperplane n) β (modelOnHyperplane_isConeAlong β) U

/-- The standard conical Kähler form restricts to an open-subset conical Kähler form that is
Kähler–Einstein with `λ = 0`. -/
theorem standardConeKahlerForm_restrictOpen_isKahlerEinstein (β : ConeAngle)
    (U : TopologicalSpace.Opens (coordHyperplane n).complement) :
    (coneKahlerFormRestrictOpen (standardConeKahlerForm (n := n) β) U).IsKahlerEinstein 0 :=
  coneKahlerFormRestrictOpen_isKahlerEinstein
    (standardConeKahlerForm_isKahlerEinstein (n := n) β) U

/-- Open-subset cone comparison in the identity chart for the standard cone form restricted to
an open subset of the model domain, with constant `1`. -/
theorem modelOnHyperplane_coneComparableInOn (β : ConeAngle)
    (U : TopologicalSpace.Opens (coordHyperplane n).complement)
    (p : EuclideanSpace ℂ (Fin n)) :
    ConeComparableInOn (coordHyperplane n) β U
      (kahlerRestrictOpen (modelOnHyperplane β) U) (coordHyperplaneChart n p) 1 :=
  ConeComparableIn.restrictOpenOn (coordHyperplane n) β
    (modelOnHyperplane_coneComparableIn β p) U


/-- The open-adapted-chart quadratic form uses the real derivative of the chart transition,
equivalently the complex derivative restricted to real tangent vectors. -/
theorem metricQuadraticInOpenAdaptedChart_eq_complex
    (D : SmoothDivisor n X) (U : TopologicalSpace.Opens D.complement)
    (ω₀ : KahlerForm n U) {p : X}
    (χ : DivisorChart n X D.carrier p) (z : EuclideanSpace ℂ (Fin n))
    (hz : z ∈ χ.coord.target) (haway : z 0 ≠ 0)
    (hmem : (χ.symmComplement hz haway : D.complement) ∈ U)
    (v : EuclideanSpace ℂ (Fin n)) :
    metricQuadraticInOpenAdaptedChart D U ω₀ χ z hz haway hmem v =
      ((ω₀ ⟨χ.symmComplement hz haway, hmem⟩).compContinuousLinearMap
        ((fderiv ℂ (χ.toChartAt (χ.coord.symm z)) z).restrictScalars ℝ))
          ![v, Complex.I • v] / 2 := by
  unfold metricQuadraticInOpenAdaptedChart
  rw [DivisorChart.fderiv_real_toChartAt χ hz]

/-- Positivity of the open-adapted-chart quadratic form at a point of `U`. -/
theorem metricQuadraticInOpenAdaptedChart_pos
    (D : SmoothDivisor n X) (U : TopologicalSpace.Opens D.complement)
    (ω₀ : KahlerForm n U) {p : X}
    (χ : DivisorChart n X D.carrier p) (z : EuclideanSpace ℂ (Fin n))
    (hz : z ∈ χ.coord.target) (haway : z 0 ≠ 0)
    (hmem : (χ.symmComplement hz haway : D.complement) ∈ U)
    {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0) :
    0 < metricQuadraticInOpenAdaptedChart D U ω₀ χ z hz haway hmem v := by
  rw [metricQuadraticInOpenAdaptedChart_eq_complex]
  have hpos : (((ω₀ ⟨χ.symmComplement hz haway, hmem⟩).compContinuousLinearMap
      ((fderiv ℂ (χ.toChartAt (χ.coord.symm z)) z).restrictScalars ℝ))).IsPositive :=
    isPositive_compContinuousLinearMap_of_injective
      (ω₀.isPositive ⟨χ.symmComplement hz haway, hmem⟩) _
      (χ.injective_fderiv_toChartAt hz)
  have hval := hpos.2 v hv
  linarith

/-- Nonnegativity of the open-adapted-chart quadratic form at a point of `U`. -/
theorem metricQuadraticInOpenAdaptedChart_nonneg
    (D : SmoothDivisor n X) (U : TopologicalSpace.Opens D.complement)
    (ω₀ : KahlerForm n U) {p : X}
    (χ : DivisorChart n X D.carrier p) (z : EuclideanSpace ℂ (Fin n))
    (hz : z ∈ χ.coord.target) (haway : z 0 ≠ 0)
    (hmem : (χ.symmComplement hz haway : D.complement) ∈ U)
    (v : EuclideanSpace ℂ (Fin n)) :
    0 ≤ metricQuadraticInOpenAdaptedChart D U ω₀ χ z hz haway hmem v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [metricQuadraticInOpenAdaptedChart_eq_complex]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hvec : ((fderiv ℂ (χ.toChartAt (χ.coord.symm z)) z).restrictScalars ℝ ∘
        ![(0 : EuclideanSpace ℂ (Fin n)), Complex.I • 0]) 0 = 0 := by simp
    rw [ContinuousAlternatingMap.map_coord_zero _ 0 hvec]
    simp
  · exact (metricQuadraticInOpenAdaptedChart_pos D U ω₀ χ z hz haway hmem hv).le

/-- Shrinking an adapted chart preserves `ConeComparableInOn` with the same constant. -/
theorem ConeComparableInOn.restrOpen {D : SmoothDivisor n X} {β : ConeAngle}
    {U : TopologicalSpace.Opens D.complement} {ω₀ : KahlerForm n U} {p : X}
    {χ : DivisorChart n X D.carrier p} {C : ℝ}
    (h : ConeComparableInOn D β U ω₀ χ C) (s : Set X) (hs : IsOpen s) (hp : p ∈ s) :
    ConeComparableInOn D β U ω₀ (χ.restrOpen s hs hp) C := by
  intro z hz haway hmem v
  have hz0 : z ∈ χ.coord.target := DivisorChart.restrOpen_target_subset χ s hs hp hz
  have hmem' : (χ.symmComplement hz0 haway : D.complement) ∈ U := by
    exact hmem
  have hq : metricQuadraticInOpenAdaptedChart D U ω₀ (χ.restrOpen s hs hp) z hz haway hmem v =
      metricQuadraticInOpenAdaptedChart D U ω₀ χ z hz0 haway hmem' v := rfl
  rw [hq]
  exact h z hz0 haway hmem' v


/-- Charts witnessing `IsConeAlongOn` can be chosen inside any prescribed open neighbourhood. -/
theorem IsConeAlongOn.exists_chart_subset {D : SmoothDivisor n X} {β : ConeAngle}
    {U : TopologicalSpace.Opens D.complement} {ω₀ : KahlerForm n U}
    (h : IsConeAlongOn D β U ω₀) {p : X} (hp : p ∈ D.carrier)
    (s : Set X) (hs : IsOpen s) (hps : p ∈ s) :
    ∃ (χ : DivisorChart n X D.carrier p) (C : ℝ), 1 ≤ C ∧ χ.coord.source ⊆ s ∧
      ConeComparableInOn D β U ω₀ χ C := by
  obtain ⟨χ, C, hC, hcomp⟩ := h p hp
  exact ⟨χ.restrOpen s hs hps, C, hC, by rw [DivisorChart.restrOpen_source]; exact Set.inter_subset_right,
    ConeComparableInOn.restrOpen hcomp s hs hps⟩

end ConeOnOpen

end ConicalKahler.ConeRestriction
