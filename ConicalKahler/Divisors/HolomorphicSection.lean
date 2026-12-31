module

public import ConicalKahler.Divisors.AdaptedChart
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Regular holomorphic sections and smooth divisors (local normal form bridge)

This file proves the holomorphic implicit-function-theorem bridge suggested in
`CONICAL_KAHLER_LEAN_API.md` (around the definition of `SmoothDivisor`): a regular holomorphic
section of the trivial complex line bundle over `ℂⁿ = E n` defines a smooth divisor.

## Main results

* `ConicalKahler.HolomorphicSection.IsRegularHolomorphicSection`,
  `IsRegularHolomorphicSectionAt`, `IsRegularHolomorphicSectionOn`: regularity predicates for a
  complex smooth function `F : E n → ℂ` (vanishing, with nonzero complex derivative at its zeros).
* `ConicalKahler.HolomorphicSection.exists_regularSection_chart`: **local holomorphic normal form**. If `F`
  is holomorphic on an open set `U`, `F p = 0`, and `fderiv ℂ F p ≠ 0`, then there is a holomorphic
  chart `χ : OpenPartialHomeomorph (E n) (E n)` with `p ∈ χ.source`, `χ.source ⊆ U`, `χ p = 0`,
  holomorphic `χ` and `χ.symm`, such that `χ x 0 = F x` for all `x ∈ χ.source`. Thus `F` is the
  first coordinate in the chart.
* `ConicalKahler.HolomorphicSection.regularSection_local_normalForm`: same statement with the explicit
  cutting-out equivalence `F x = 0 ↔ χ x 0 = 0`.
* `ConicalKahler.HolomorphicSection.exists_regularSection_chart_at` and
  `ConicalKahler.HolomorphicSection.exists_divisorChart_of_isRegularHolomorphicSectionAt`: pointwise version
  producing a `DivisorChart` of `{F = 0}` at `p`.
* `ConicalKahler.HolomorphicSection.smoothDivisor_of_regularHolomorphicSection`: **global bridge**. A globally
  regular holomorphic section `F : E n → ℂ` produces a `SmoothDivisor n (E n)` with carrier
  `{z | F z = 0}`, whose adapted chart at every zero is the normal-form chart above.
* `ConicalKahler.HolomorphicSection.isRegularHolomorphicSection_coord_zero` and
  `isRegularHolomorphicSection_clm`: non-vacuity examples (coordinate functions and nonzero complex
  linear functionals; their zero loci are complex hyperplanes, agreeing with `coordHyperplane` for
  `z ↦ z 0`).

## Scope and limitations

* This treats the **trivial** line bundle over an open subset of `ℂⁿ` (or all of `ℂⁿ`), not a
  general holomorphic line bundle over a complex manifold. A section is simply a function
  `F : E n → ℂ`.
* The chart `χ` is constructed by Mathlib's complex inverse function theorem
  (`ContDiffAt.toOpenPartialHomeomorph` with scalar field `ℂ`, plus
  `OpenPartialHomeomorph.contDiffAt_symm` for the inverse); the proof is complete and holomorphic,
  not only real `C^∞`.
* Nothing is claimed about global topology, divisor class, or line-bundle transition functions.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Filter

namespace ConicalKahler.HolomorphicSection

variable {n : ℕ} [NeZero n]

/-! ### Coordinate permutation and the elementary chart map -/

section Perm

variable (i : Fin n)

/-- The coordinate permutation `τ = Equiv.swap 0 i` on `E n = EuclideanSpace ℂ (Fin n)`. -/
noncomputable def permEquiv : E n ≃L[ℂ] E n :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin n) i)).toContinuousLinearEquiv

lemma permEquiv_apply_coord (x : E n) (j : Fin n) :
    permEquiv i x j = x (Equiv.swap (0 : Fin n) i j) := by
  simp [permEquiv, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.symm_swap]

lemma permEquiv_single_self :
    permEquiv i (EuclideanSpace.single i (1 : ℂ)) = EuclideanSpace.single 0 (1 : ℂ) := by
  simp [permEquiv]

lemma permEquiv_single_zero :
    permEquiv i (EuclideanSpace.single 0 (1 : ℂ)) = EuclideanSpace.single i (1 : ℂ) := by
  simp [permEquiv]

end Perm

/-- A nonzero complex-linear functional on `E n` is nonzero on some standard basis vector. -/
lemma exists_single_apply_ne_zero (L : E n →L[ℂ] ℂ) (hL : L ≠ 0) :
    ∃ i : Fin n, L (EuclideanSpace.single i (1 : ℂ)) ≠ 0 := by
  by_contra h
  push Not at h
  apply hL
  ext v
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℂ) := by
    ext j
    simp
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [hbj]
    · intro hj
      simp at hj
  rw [hv]
  simp [h]

/-- Projection onto the coordinates other than `0`. -/
noncomputable def residualProj : E n →L[ℂ] E n :=
  ContinuousLinearMap.id ℂ (E n) -
    (EuclideanSpace.proj (0 : Fin n) : E n →L[ℂ] ℂ).smulRight
      (EuclideanSpace.single (0 : Fin n) (1 : ℂ))

lemma residualProj_apply (y : E n) :
    residualProj y = y - (y 0) • EuclideanSpace.single (0 : Fin n) (1 : ℂ) := by
  simp [residualProj]

lemma residualProj_apply_coord_zero (y : E n) : residualProj y 0 = 0 := by
  simp [residualProj]

lemma residualProj_apply_coord_of_ne (y : E n) {j : Fin n} (hj : j ≠ 0) :
    residualProj y j = y j := by
  simp [residualProj, hj]

/-- The centered elementary chart map: replace the first coordinate of `permEquiv i (x - p)`
by `F x`. It sends `p` to `0` and has first coordinate `F`. -/
noncomputable def sectionChartMap (i : Fin n) (F : E n → ℂ) (p : E n) : E n → E n :=
  fun x => (F x) • EuclideanSpace.single (0 : Fin n) (1 : ℂ) +
    (residualProj (permEquiv i x) - residualProj (permEquiv i p))

lemma sectionChartMap_coord_zero (i : Fin n) (F : E n → ℂ) (p x : E n) :
    sectionChartMap i F p x 0 = F x := by
  simp [sectionChartMap, residualProj]

lemma sectionChartMap_self (i : Fin n) (F : E n → ℂ) {p : E n} (hp : F p = 0) :
    sectionChartMap i F p p = 0 := by
  simp [sectionChartMap, hp]

/-- The derivative of `sectionChartMap i F p` at `x`: replace the first coordinate of
`fderiv ℂ F x` by `permEquiv i`. -/
noncomputable def sectionChartDeriv (i : Fin n) (F : E n → ℂ) (x : E n) : E n →L[ℂ] E n :=
  (fderiv ℂ F x).smulRight (EuclideanSpace.single (0 : Fin n) (1 : ℂ)) +
    residualProj.comp (permEquiv i : E n →L[ℂ] E n)

lemma hasFDerivAt_sectionChartMap (i : Fin n) (F : E n → ℂ) (p : E n) {x : E n}
    (hF : DifferentiableAt ℂ F x) :
    HasFDerivAt (sectionChartMap i F p) (sectionChartDeriv i F x) x := by
  have h1 : HasFDerivAt (fun y : E n => F y • EuclideanSpace.single (0 : Fin n) (1 : ℂ))
      ((fderiv ℂ F x).smulRight (EuclideanSpace.single (0 : Fin n) (1 : ℂ))) x :=
    hF.hasFDerivAt.smul_const _
  have h2 : HasFDerivAt
      (fun y : E n => residualProj (permEquiv i y) - residualProj (permEquiv i p))
      (residualProj.comp (permEquiv i : E n →L[ℂ] E n)) x := by
    have hlin : HasFDerivAt (fun y : E n => residualProj (permEquiv i y))
        (residualProj.comp (permEquiv i : E n →L[ℂ] E n)) x :=
      (residualProj.comp (permEquiv i : E n →L[ℂ] E n)).hasFDerivAt
    exact hlin.sub_const _
  have hsum := h1.add h2
  convert hsum using 1
  · ext y; rfl
  · unfold sectionChartDeriv; rfl

lemma contDiffAt_sectionChartMap (i : Fin n) (F : E n → ℂ) (p : E n) {x : E n}
    (hF : ContDiffAt ℂ ∞ F x) :
    ContDiffAt ℂ ∞ (sectionChartMap i F p) x := by
  have h1 : ContDiffAt ℂ ∞
      (fun y : E n => F y • EuclideanSpace.single (0 : Fin n) (1 : ℂ)) x :=
    hF.smul_const _
  have hlin : ContDiffAt ℂ ∞ (fun y : E n => residualProj (permEquiv i y)) x :=
    (residualProj.comp (permEquiv i : E n →L[ℂ] E n)).contDiff.contDiffAt
  have h2 : ContDiffAt ℂ ∞
      (fun y : E n => residualProj (permEquiv i y) - residualProj (permEquiv i p)) x :=
    hlin.sub contDiffAt_const
  have hsum := h1.add h2
  convert hsum using 1
  ext y; rfl

lemma sectionChartDeriv_apply_coord_zero (i : Fin n) (F : E n → ℂ) (x h : E n) :
    sectionChartDeriv i F x h 0 = fderiv ℂ F x h := by
  simp [sectionChartDeriv, residualProj]

/-- At any `x` where the `i`-th partial derivative of `F` is nonzero, the derivative of
`sectionChartMap i F p` is injective (and hence invertible in finite dimension). -/
lemma sectionChartDeriv_injective (i : Fin n) (F : E n → ℂ) (x : E n)
    (hFx : fderiv ℂ F x (EuclideanSpace.single i (1 : ℂ)) ≠ 0) :
    Function.Injective (sectionChartDeriv i F x) := by
  intro h h' hh
  apply sub_eq_zero.mp
  have hzero : sectionChartDeriv i F x (h - h') = 0 := by
    rw [map_sub, hh, sub_self]
  have hL : fderiv ℂ F x (h - h') = 0 := by
    have := congrArg (fun z : E n => z 0) hzero
    simpa [sectionChartDeriv_apply_coord_zero] using this
  have hR : residualProj (permEquiv i (h - h')) = 0 := by
    have hadd := hzero
    simp only [sectionChartDeriv, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply] at hadd
    rw [hL, zero_smul, zero_add] at hadd
    exact hadd
  have hP : permEquiv i (h - h') =
      (permEquiv i (h - h') 0) • EuclideanSpace.single (0 : Fin n) (1 : ℂ) := by
    have h := residualProj_apply (permEquiv i (h - h'))
    rw [hR] at h
    exact sub_eq_zero.mp h.symm
  have hsymm : (permEquiv i).symm (EuclideanSpace.single (0 : Fin n) (1 : ℂ)) =
      EuclideanSpace.single i (1 : ℂ) := by
    rw [← permEquiv_single_self i]
    exact (permEquiv i).symm_apply_apply _
  have hsub : h - h' = (permEquiv i (h - h') 0) • EuclideanSpace.single i (1 : ℂ) := by
    calc
      h - h' = (permEquiv i).symm (permEquiv i (h - h')) :=
        ((permEquiv i).symm_apply_apply _).symm
      _ = (permEquiv i).symm
          ((permEquiv i (h - h') 0) • EuclideanSpace.single (0 : Fin n) (1 : ℂ)) := by
        exact congrArg (permEquiv i).symm hP
      _ = (permEquiv i (h - h') 0) •
          (permEquiv i).symm (EuclideanSpace.single (0 : Fin n) (1 : ℂ)) := by rw [map_smul]
      _ = (permEquiv i (h - h') 0) • EuclideanSpace.single i (1 : ℂ) := by rw [hsymm]
  rw [hsub] at hL
  simp only [map_smul, smul_eq_mul, mul_eq_zero] at hL
  rcases hL with hc | ha
  · rw [hc, zero_smul] at hsub
    exact hsub
  · exact absurd ha hFx

/-- Every injective complex-linear endomorphism of `E n` is a continuous linear equivalence. -/
lemma exists_equiv_of_injective (D : E n →L[ℂ] E n) (hD : Function.Injective D) :
    ∃ e : E n ≃L[ℂ] E n, (e : E n →L[ℂ] E n) = D := by
  have hsurj : Function.Surjective (D : E n →ₗ[ℂ] E n) :=
    (LinearMap.injective_iff_surjective).mp hD
  let e₀ : E n ≃ₗ[ℂ] E n := LinearEquiv.ofBijective (D : E n →ₗ[ℂ] E n) ⟨hD, hsurj⟩
  refine ⟨e₀.toContinuousLinearEquiv, ?_⟩
  ext x
  rfl

/-! ### Local holomorphic normal form -/

/-- **Holomorphic normal form.** Let `F : E n → ℂ` be holomorphic on an open set `U`, vanish at
`p ∈ U`, and have nonzero complex derivative at `p`. Then there is a holomorphic chart `χ` of
`E n` with `p ∈ χ.source`, `χ.source ⊆ U`, `χ p = 0`, holomorphic `χ` and `χ.symm`, in which `F`
is the first coordinate: `χ x 0 = F x` for all `x ∈ χ.source`. -/
theorem exists_regularSection_chart (F : E n → ℂ) {U : Set (E n)}
    (hU : IsOpen U) {p : E n} (hpU : p ∈ U) (hF : ContDiffOn ℂ ∞ F U)
    (hp0 : F p = 0) (hL : fderiv ℂ F p ≠ 0) :
    ∃ χ : OpenPartialHomeomorph (E n) (E n),
      p ∈ χ.source ∧ χ.source ⊆ U ∧ χ p = 0 ∧
      ContMDiffOn 𝓘(ℂ, E n) 𝓘(ℂ, E n) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℂ, E n) 𝓘(ℂ, E n) ∞ χ.symm χ.target ∧
      ∀ x ∈ χ.source, χ x 0 = F x := by
  classical
  obtain ⟨i, hi⟩ := exists_single_apply_ne_zero (fderiv ℂ F p) hL
  let Ψ : E n → E n := sectionChartMap i F p
  have hFp : ContDiffAt ℂ ∞ F p := hF.contDiffAt (hU.mem_nhds hpU)
  have hFp_diff : DifferentiableAt ℂ F p := hFp.differentiableAt (by simp)
  have hΨp : ContDiffAt ℂ ∞ Ψ p := contDiffAt_sectionChartMap i F p hFp
  have hΨp_deriv : HasFDerivAt Ψ (sectionChartDeriv i F p) p :=
    hasFDerivAt_sectionChartMap i F p hFp_diff
  have hinjp : Function.Injective (sectionChartDeriv i F p) :=
    sectionChartDeriv_injective i F p hi
  obtain ⟨ep, hep⟩ := exists_equiv_of_injective (sectionChartDeriv i F p) hinjp
  have hΨp_deriv' : HasFDerivAt Ψ (ep : E n →L[ℂ] E n) p := by
    rw [hep]; exact hΨp_deriv
  let Φ : OpenPartialHomeomorph (E n) (E n) :=
    hΨp.toOpenPartialHomeomorph Ψ hΨp_deriv' (by simp)
  have hpΦ : p ∈ Φ.source := by
    have h := hΨp.mem_toOpenPartialHomeomorph_source hΨp_deriv' (by simp)
    simpa [Φ] using h
  have hΦ_coe : (Φ : E n → E n) = Ψ := rfl
  -- open neighbourhood where the `i`-th partial derivative stays nonzero
  have hcont_eval : ContinuousAt
      (fun x : E n => fderiv ℂ F x (EuclideanSpace.single i (1 : ℂ))) p := by
    have hc : ContinuousAt (fderiv ℂ F) p := hFp.continuousAt_fderiv (by simp)
    exact hc.clm_apply continuousAt_const
  have hev : {x : E n | fderiv ℂ F x (EuclideanSpace.single i (1 : ℂ)) ≠ 0} ∈ 𝓝 p :=
    hcont_eval.preimage_mem_nhds (isOpen_ne.mem_nhds hi)
  obtain ⟨V, hVsub, hVopen, hpV⟩ := mem_nhds_iff.mp hev
  let S : Set (E n) := Φ.source ∩ (V ∩ U)
  have hSopen : IsOpen S := Φ.open_source.inter (hVopen.inter hU)
  have hSsubU : S ⊆ U := fun x hx => hx.2.2
  have hSsubV : S ⊆ V := fun x hx => hx.2.1
  let χ : OpenPartialHomeomorph (E n) (E n) := Φ.restrOpen S hSopen
  have hχ_src : χ.source = S := by
    rw [show χ.source = Φ.source ∩ S from OpenPartialHomeomorph.restrOpen_source Φ S hSopen]
    exact Set.inter_eq_self_of_subset_right (fun x hx => hx.1)
  have hpχ : p ∈ χ.source := by
    rw [hχ_src]
    exact ⟨hpΦ, hpV, hpU⟩
  have hχ_sub_U : χ.source ⊆ U := by
    rw [hχ_src]; exact hSsubU
  have hχ_coe : (χ : E n → E n) = Ψ := by
    rw [show (χ : E n → E n) = (Φ : E n → E n) from rfl, hΦ_coe]
  have hχ_bound : ∀ x ∈ χ.source, χ x 0 = F x := by
    intro x hx
    rw [hχ_coe]
    exact sectionChartMap_coord_zero i F p x
  have hχ_zero : χ p = 0 := by
    rw [hχ_coe]
    exact sectionChartMap_self i F hp0
  have hχ_holo : ContMDiffOn 𝓘(ℂ, E n) 𝓘(ℂ, E n) ∞ χ χ.source := by
    rw [contMDiffOn_iff_contDiffOn]
    rw [χ.open_source.contDiffOn_iff]
    intro x hx
    have hxS : x ∈ S := by rwa [hχ_src] at hx
    have hFx : ContDiffAt ℂ ∞ F x := hF.contDiffAt (hU.mem_nhds hxS.2.2)
    have hΨx : ContDiffAt ℂ ∞ Ψ x := contDiffAt_sectionChartMap i F p hFx
    rw [hχ_coe]
    exact hΨx
  have hχ_inv_holo : ContMDiffOn 𝓘(ℂ, E n) 𝓘(ℂ, E n) ∞ χ.symm χ.target := by
    rw [contMDiffOn_iff_contDiffOn]
    rw [χ.open_target.contDiffOn_iff]
    intro y hy
    have hx_src : χ.symm y ∈ χ.source := χ.map_target hy
    have hxS : χ.symm y ∈ S := by rwa [hχ_src] at hx_src
    have hxV : fderiv ℂ F (χ.symm y)
        (EuclideanSpace.single i (1 : ℂ)) ≠ 0 := hVsub hxS.2.1
    have hxU : χ.symm y ∈ U := hxS.2.2
    have hFx : ContDiffAt ℂ ∞ F (χ.symm y) := hF.contDiffAt (hU.mem_nhds hxU)
    have hFx_diff : DifferentiableAt ℂ F (χ.symm y) := hFx.differentiableAt (by simp)
    have hinj_x : Function.Injective (sectionChartDeriv i F (χ.symm y)) :=
      sectionChartDeriv_injective i F (χ.symm y) hxV
    obtain ⟨ex, hex⟩ := exists_equiv_of_injective (sectionChartDeriv i F (χ.symm y)) hinj_x
    have hderiv_Ψ : HasFDerivAt Ψ (ex : E n →L[ℂ] E n) (χ.symm y) := by
      rw [hex]
      exact hasFDerivAt_sectionChartMap i F p hFx_diff
    have hderiv_χ : HasFDerivAt (χ : E n → E n) (ex : E n →L[ℂ] E n) (χ.symm y) := by
      rw [hχ_coe]
      exact hderiv_Ψ
    have hχ_at : ContDiffAt ℂ ∞ (χ : E n → E n) (χ.symm y) := by
      have hΨy : ContDiffAt ℂ ∞ Ψ (χ.symm y) := contDiffAt_sectionChartMap i F p hFx
      rw [hχ_coe]
      exact hΨy
    exact χ.contDiffAt_symm hy hderiv_χ hχ_at
  exact ⟨χ, hpχ, hχ_sub_U, hχ_zero, hχ_holo, hχ_inv_holo, hχ_bound⟩

/-! ### Regular holomorphic sections and the smooth-divisor bridge -/

/-- A function `F : E n → ℂ` is **regular holomorphic at `p`** if it is holomorphic on some open
neighbourhood of `p`, vanishes at `p`, and its complex derivative at `p` is nonzero. -/
def IsRegularHolomorphicSectionAt (F : E n → ℂ) (p : E n) : Prop :=
  ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℂ ∞ F U ∧ F p = 0 ∧ fderiv ℂ F p ≠ 0

/-- A **regular holomorphic section** (of the trivial complex line bundle over `ℂⁿ`): a globally
complex smooth function whose complex derivative is nonzero at every zero. -/
def IsRegularHolomorphicSection (F : E n → ℂ) : Prop :=
  ContDiff ℂ ∞ F ∧ ∀ p, F p = 0 → fderiv ℂ F p ≠ 0

/-- A **regular holomorphic section on an open set `U`**. -/
def IsRegularHolomorphicSectionOn (F : E n → ℂ) (U : Set (E n)) : Prop :=
  IsOpen U ∧ ContDiffOn ℂ ∞ F U ∧ ∀ p ∈ U, F p = 0 → fderiv ℂ F p ≠ 0

theorem IsRegularHolomorphicSectionOn.isRegularAt {F : E n → ℂ} {U : Set (E n)}
    (hF : IsRegularHolomorphicSectionOn F U) {p : E n} (hp : p ∈ U) (hp0 : F p = 0) :
    IsRegularHolomorphicSectionAt F p :=
  ⟨U, hF.1, hp, hF.2.1, hp0, hF.2.2 p hp hp0⟩

theorem IsRegularHolomorphicSection.isOn {F : E n → ℂ}
    (hF : IsRegularHolomorphicSection F) :
    IsRegularHolomorphicSectionOn F Set.univ :=
  ⟨isOpen_univ, hF.1.contDiffOn, fun p _ hp => hF.2 p hp⟩

theorem IsRegularHolomorphicSection.isAt {F : E n → ℂ}
    (hF : IsRegularHolomorphicSection F) {p : E n} (hp : F p = 0) :
    IsRegularHolomorphicSectionAt F p :=
  hF.isOn.isRegularAt (mem_univ p) hp

/-- Local normal form of a regular holomorphic section at a zero: there is a centered holomorphic
chart `χ` near `p`, with `χ p = 0`, whose first coordinate is `F`. -/
theorem exists_regularSection_chart_at (F : E n → ℂ) {p : E n}
    (hF : IsRegularHolomorphicSectionAt F p) :
    ∃ χ : OpenPartialHomeomorph (E n) (E n),
      p ∈ χ.source ∧ χ p = 0 ∧
      ContMDiffOn 𝓘(ℂ, E n) 𝓘(ℂ, E n) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℂ, E n) 𝓘(ℂ, E n) ∞ χ.symm χ.target ∧
      ∀ x ∈ χ.source, χ x 0 = F x := by
  obtain ⟨U, hU, hpU, hFU, hp0, hL⟩ := hF
  obtain ⟨χ, h1, -, h3, h4, h5, h6⟩ :=
    exists_regularSection_chart F hU hpU hFU hp0 hL
  exact ⟨χ, h1, h3, h4, h5, h6⟩

/-- A regular holomorphic section at `p` gives an adapted holomorphic chart
(`DivisorChart`) of the zero set `{F = 0}` at `p`. -/
theorem exists_divisorChart_of_isRegularHolomorphicSectionAt (F : E n → ℂ) {p : E n}
    (hF : IsRegularHolomorphicSectionAt F p) :
    Nonempty (DivisorChart n (E n) {z | F z = 0} p) := by
  obtain ⟨χ, hpχ, hzero, hholo, hinv, hbound⟩ := exists_regularSection_chart_at F hF
  exact ⟨{
    coord := χ
    center_mem := hpχ
    holomorphic := hholo
    inverse_holomorphic := hinv
    cutsOut := fun x hx => by
      rw [hbound x hx]
      exact Iff.rfl }⟩

/-- **Bridge: a globally regular holomorphic section defines a smooth divisor** with carrier
`{z | F z = 0}`. At every zero `p`, the adapted chart is the local normal-form chart of
`exists_regularSection_chart`, whose first coordinate is `F`. -/
noncomputable def smoothDivisor_of_regularHolomorphicSection (F : E n → ℂ)
    (hF : IsRegularHolomorphicSection F) : SmoothDivisor n (E n) where
  carrier := {z | F z = 0}
  isClosed := isClosed_eq hF.1.continuous continuous_const
  exists_chart := fun p hp => by
    obtain ⟨χ, hpχ, -, hzero, hholo, hinv, hcoord⟩ :=
      exists_regularSection_chart F isOpen_univ (mem_univ p) hF.1.contDiffOn hp (hF.2 p hp)
    exact ⟨{
      coord := χ
      center_mem := hpχ
      holomorphic := hholo
      inverse_holomorphic := hinv
      cutsOut := fun x hx => by
        rw [hcoord x hx]
        exact Iff.rfl }⟩

theorem smoothDivisor_of_regularHolomorphicSection_carrier (F : E n → ℂ)
    (hF : IsRegularHolomorphicSection F) :
    (smoothDivisor_of_regularHolomorphicSection F hF).carrier = {z | F z = 0} := rfl

/-- **Local normal form theorem** (unqualified form on an open set): if `F` is holomorphic on an
open set `U`, vanishes at `p ∈ U`, and has nonzero complex derivative at `p`, then on an open
neighbourhood of `p` contained in `U` there is a holomorphic chart in which `F` is the first
coordinate and `p` is sent to `0`. -/
theorem regularSection_local_normalForm {F : E n → ℂ} {U : Set (E n)} (hU : IsOpen U)
    {p : E n} (hpU : p ∈ U) (hF : ContDiffOn ℂ ∞ F U) (hp0 : F p = 0)
    (hL : fderiv ℂ F p ≠ 0) :
    ∃ χ : OpenPartialHomeomorph (E n) (E n),
      p ∈ χ.source ∧ χ.source ⊆ U ∧ χ p = 0 ∧
      ContMDiffOn 𝓘(ℂ, E n) 𝓘(ℂ, E n) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℂ, E n) 𝓘(ℂ, E n) ∞ χ.symm χ.target ∧
      (∀ x ∈ χ.source, χ x 0 = F x) ∧
      (∀ x ∈ χ.source, F x = 0 ↔ χ x 0 = 0) := by
  obtain ⟨χ, h1, h2, h3, h4, h5, h6⟩ :=
    exists_regularSection_chart F hU hpU hF hp0 hL
  exact ⟨χ, h1, h2, h3, h4, h5, h6, fun x hx => by rw [h6 x hx]⟩

/-! ### Non-vacuity examples -/

/-- Every nonzero complex-linear functional is a regular holomorphic section. -/
theorem isRegularHolomorphicSection_clm (L : E n →L[ℂ] ℂ) (hL : L ≠ 0) :
    IsRegularHolomorphicSection (fun z : E n => L z) := by
  constructor
  · exact L.contDiff
  · intro p _
    have hderiv : fderiv ℂ (fun z : E n => L z) p = L := by
      simp [(ContinuousLinearMap.hasFDerivAt L (x := p)).fderiv]
    rw [hderiv]
    exact hL

/-- The first coordinate function is a regular holomorphic section, so its zero locus `{z_0 = 0}`
is an example of a smooth divisor produced by the bridge. -/
theorem isRegularHolomorphicSection_coord_zero :
    IsRegularHolomorphicSection (fun z : E n => z 0) :=
  isRegularHolomorphicSection_clm (EuclideanSpace.proj (0 : Fin n) : E n →L[ℂ] ℂ) (by
    intro h
    have := congrArg (fun T : E n →L[ℂ] ℂ => T (EuclideanSpace.single (0 : Fin n) (1 : ℂ))) h
    simp at this)

theorem smoothDivisor_coord_zero_carrier :
    (smoothDivisor_of_regularHolomorphicSection (fun z : E n => z 0)
      isRegularHolomorphicSection_coord_zero).carrier = (coordHyperplane n).carrier := rfl

theorem smoothDivisor_coord_zero_complement (β : ConeAngle) :
    (smoothDivisor_of_regularHolomorphicSection (fun z : E n => z 0)
      isRegularHolomorphicSection_coord_zero).complement =
        modelDomain (singleConeWeights (n := n) β) := by
  apply TopologicalSpace.Opens.ext
  change ({z : E n | z 0 = 0}ᶜ : Set (E n)) =
    (modelDomain (singleConeWeights (n := n) β) : Set (E n))
  ext z
  change z ∉ {z : E n | z 0 = 0} ↔ z ∈ modelDomain (singleConeWeights (n := n) β)
  rw [mem_modelDomain_single]
  simp

end ConicalKahler.HolomorphicSection
