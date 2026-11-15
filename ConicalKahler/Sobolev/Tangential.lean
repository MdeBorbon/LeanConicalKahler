module

public import ConicalKahler.Sobolev.Translation
public import ConicalKahler.Sobolev.Restrict
public import CalabiYau.Analysis.Sobolev.Tools.DifferenceQuotient.WeakDerivativeBound
public import CalabiYau.Analysis.Sobolev.Tools.DifferenceQuotient.LocalWeakLimit

/-!
# Tangential regularity of weak solutions (Proposition 2.5, the Euclidean directions)

Let `A` be a coefficient field invariant under the translations `x ↦ x + t e_k` of one coordinate
direction (for the cone Laplacian: any Euclidean direction `s_i`, `coneCoeffA_add_eucl`). If
`u ∈ W^{1,2}(B(x₀, 1))` solves `-div(A ∇u) = f ∈ L²` weakly, then `∂_k u ∈ W^{1,2}(B(x₀, 1/2))`, with

  `‖∇ ∂_k u‖_{L²(B(x₀,1/2))} ≤ C (‖f‖_{L²(B(x₀,1))} + ‖∇u‖_{L²(B(x₀,1))} + ‖u‖_{L²(B(x₀,1))})`,

`C = C(d, λ, Λ)`. This is Nirenberg's method of difference quotients. The difference quotients
`D_h u` are weak solutions with right-hand side `D_h f` (`dqPair_isWeakSolution`). That right-hand
side is uniformly bounded in `H^{-1}` (`abs_inner_dqLp_le`). A Caccioppoli inequality for such
right-hand sides (`caccioppoli_functional`) bounds `∇ D_h u` uniformly in `h`. A uniform bound on
difference quotients gives a weak derivative (upstream `hasWeakPartialDeriv_of_diffQuot_uniform_bound_local`).

This file contains the difference-quotient part.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

variable {d : ℕ} [NeZero d]

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The coordinate vector `e_k`. -/
abbrev ek (k : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1

theorem norm_ek (k : Fin d) : ‖ek k‖ = 1 := by simp [ek]

/-! ### Difference quotients of `L²` functions and of pairs -/

section DQ

variable {Ω U : Set (EuclideanSpace ℝ (Fin d))} (k : Fin d) (h : ℝ)

/-- **The difference quotient** `g ↦ h⁻¹ (g(· + h e_k) − g)`, from `L²(Ω)` to `L²(U)`. -/
def dqLp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (hΩ : MeasurableSet Ω)
    (hU : U ⊆ Ω) (hUv : U ⊆ (· + h • ek k) ⁻¹' Ω) :
    Lp E 2 (volume.restrict Ω) →L[ℝ] Lp E 2 (volume.restrict U) :=
  h⁻¹ • ((restrictLp hUv).comp (transLp (h • ek k) E hΩ rfl).toContinuousLinearMap -
    restrictLp hU)

theorem dqLp_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hΩ : MeasurableSet Ω)
    (hU : U ⊆ Ω) (hUv : U ⊆ (· + h • ek k) ⁻¹' Ω) (g : Lp E 2 (volume.restrict Ω)) :
    dqLp k h E hΩ hU hUv g =ᵐ[volume.restrict U] fun x => h⁻¹ • (g (x + h • ek k) - g x) := by
  have h1 := Lp.coeFn_smul h⁻¹ ((restrictLp hUv) (transLp (h • ek k) E hΩ rfl g) - restrictLp hU g)
  have h2 := Lp.coeFn_sub ((restrictLp hUv) (transLp (h • ek k) E hΩ rfl g)) (restrictLp hU g)
  have h3 := restrictLp_ae hUv (transLp (h • ek k) E hΩ rfl g)
  have h4 := ae_restrict_of_ae_restrict_of_subset hUv (transLp_ae (h • ek k) hΩ rfl g)
  have h5 := restrictLp_ae hU g
  have e : dqLp k h E hΩ hU hUv g =
      h⁻¹ • ((restrictLp hUv) (transLp (h • ek k) E hΩ rfl g) - restrictLp hU g) := rfl
  rw [e]
  filter_upwards [h1, h2, h3, h4, h5] with x x1 x2 x3 x4 x5
  rw [x1, Pi.smul_apply, x2, Pi.sub_apply, x3, x4, x5]

theorem dqLp_ae_diffQuot (hh : h ≠ 0) (hΩ : MeasurableSet Ω) (hU : U ⊆ Ω)
    (hUv : U ⊆ (· + h • ek k) ⁻¹' Ω) (g : Lp ℝ 2 (volume.restrict Ω)) :
    dqLp k h ℝ hΩ hU hUv g =ᵐ[volume.restrict U] _root_.Sobolev.diffQuot k h (g : 𝔼 → ℝ) := by
  filter_upwards [dqLp_ae k h hΩ hU hUv g] with x hx
  rw [hx, _root_.Sobolev.diffQuot_apply_of_ne k hh, smul_eq_mul, div_eq_inv_mul]

/-- The difference quotient of a pair, `(D_h u, D_h ∇u)` on `U`. -/
def dqPair (hΩ : MeasurableSet Ω) (hU : U ⊆ Ω) (hUv : U ⊆ (· + h • ek k) ⁻¹' Ω)
    (u : L2Pair volume Ω) : L2Pair volume U :=
  h⁻¹ • (L2Pair.restrict hUv (transPair (h • ek k) hΩ rfl u) - L2Pair.restrict hU u)

theorem dqPair_fst (hΩ : MeasurableSet Ω) (hU : U ⊆ Ω) (hUv : U ⊆ (· + h • ek k) ⁻¹' Ω)
    (u : L2Pair volume Ω) : (dqPair k h hΩ hU hUv u).fst = dqLp k h ℝ hΩ hU hUv u.fst := by
  simp [dqPair, dqLp]

theorem dqPair_snd (hΩ : MeasurableSet Ω) (hU : U ⊆ Ω) (hUv : U ⊆ (· + h • ek k) ⁻¹' Ω)
    (u : L2Pair volume Ω) : (dqPair k h hΩ hU hUv u).snd = dqLp k h 𝔼 hΩ hU hUv u.snd := by
  simp [dqPair, dqLp]

theorem dqPair_mem_W12 (hΩ : MeasurableSet Ω) (hU : U ⊆ Ω) (hUv : U ⊆ (· + h • ek k) ⁻¹' Ω)
    {u : L2Pair volume Ω} (hu : u ∈ W12 volume Ω) : dqPair k h hΩ hU hUv u ∈ W12 volume U :=
  (W12 volume U).smul_mem _ ((W12 volume U).sub_mem
    (restrict_mem_W12 hUv (transPair_mem_W12 _ hΩ rfl hu)) (restrict_mem_W12 hU hu))

/-- **Difference quotients of weak solutions are weak solutions**, with right-hand side `D_h f`,
for fields invariant under the translations along `e_k`. -/
theorem dqPair_isWeakSolution {c : CoeffField 𝔼 volume}
    (hA : ∀ (t : ℝ) x, c.A (x + t • ek k) = c.A x) (hΩ : MeasurableSet Ω) (hU : U ⊆ Ω)
    (hUv : U ⊆ (· + h • ek k) ⁻¹' Ω) {f : Lp ℝ 2 (volume.restrict Ω)} {u : L2Pair volume Ω}
    (hu : c.IsWeakSolution f u) :
    c.IsWeakSolution (dqLp k h ℝ hΩ hU hUv f) (dqPair k h hΩ hU hUv u) := by
  have h1 := (hu.transPair (h • ek k) (fun x => hA h x) hΩ rfl).restrict hUv
  have h2 := hu.restrict hU
  have h3 := CoeffField.IsWeakSolution.smul c (h1.sub h2) h⁻¹
  convert h3 using 1
  · simp [dqLp]
  · rfl

end DQ

/-! ### Difference quotients of test functions -/

section Smooth

theorem isTestFn_memLp_univ {U : Set 𝔼} {φ : 𝔼 → ℝ} (hφ : IsTestFn U φ) :
    MemLp φ 2 (volume : Measure 𝔼) := by
  have := hφ.memLp (μ := volume) 2 univ
  rwa [Measure.restrict_univ] at this

/-- `∫_{Ω''} (D_h φ)² ≤ ∫ (∂_k φ)²` for a test function `φ` and bounded measurable `Ω''`. -/
theorem integral_sq_diffQuot_le_of_isTestFn {U : Set 𝔼} {φ : 𝔼 → ℝ} (hφ : IsTestFn U φ)
    (k : Fin d) {h : ℝ} (hh : h ≠ 0) {S : Set 𝔼} (hS : MeasurableSet S)
    (hSb : Bornology.IsBounded S) :
    ∫ x in S, (_root_.Sobolev.diffQuot k h φ x) ^ 2 ≤
      ∫ x, (fderiv ℝ φ x (ek k)) ^ 2 := by
  have hwp : _root_.Sobolev.Euclidean.HasWeakPartialDeriv k
      (fun x => fderiv ℝ φ x (EuclideanSpace.single k 1)) φ univ :=
    _root_.Sobolev.Euclidean.HasWeakPartialDeriv.of_contDiff (hφ.contDiff.of_le (by simp))
  have hg := hφ.memLp_fderiv_apply (μ := volume) (ek k) 2 univ
  rw [Measure.restrict_univ] at hg
  have := _root_.Sobolev.integral_sq_diffQuot_le_integral_sq_weakPartial_meas
    (isTestFn_memLp_univ hφ) hg k hwp MeasurableSet.univ hS hSb.isCompact_closure
    (abs_pos.mpr hh) (subset_univ _) hh le_rfl
  rwa [Measure.restrict_univ] at this

/-- `∫ (∂_k φ)² ≤ ∫_U |∇φ|²` for a test function on `U`. -/
theorem integral_sq_partial_le {U : Set 𝔼} {φ : 𝔼 → ℝ}
    (hφ : IsTestFn U φ) (k : Fin d) :
    ∫ x, (fderiv ℝ φ x (ek k)) ^ 2 ≤ ∫ x in U, ‖gradient φ x‖ ^ 2 := by
  have hzero : ∀ x ∉ U, (fderiv ℝ φ x (ek k)) ^ 2 = 0 := fun x hx => by
    have : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (hφ.tsupport_subset
      (tsupport_fderiv_subset ℝ h))
    rw [image_eq_zero_of_notMem_tsupport this]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hint : Integrable (fun x => ‖gradient φ x‖ ^ 2) (volume.restrict U) :=
    MemLp.integrable_sq (MemLp.norm (hφ.memLp_gradient (μ := volume) 2 U))
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hint
    (Eventually.of_forall fun x => ?_)
  show (fderiv ℝ φ x (ek k)) ^ 2 ≤ ‖gradient φ x‖ ^ 2
  rw [← inner_gradient]
  have := abs_real_inner_le_norm (gradient φ x) (ek k)
  rw [norm_ek, mul_one] at this
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2

end Smooth

/-! ### Bounds for difference quotients -/

section Bounds

variable {Ω U : Set (EuclideanSpace ℝ (Fin d))} (k : Fin d) {h : ℝ}

theorem norm_sq_eq_integral_L2' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : Lp E 2 μ) :
    ‖G‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq (G x))

theorem continuous_L2Pair_fst (Ω : Set 𝔼) : Continuous fun v : L2Pair volume Ω => v.fst :=
  continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous

theorem continuous_L2Pair_snd (Ω : Set 𝔼) : Continuous fun v : L2Pair volume Ω => v.snd :=
  continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous

theorem dqLp_toLp_ae (hΩ : MeasurableSet Ω) (hU : U ⊆ Ω) (hUv : U ⊆ (· + h • ek k) ⁻¹' Ω)
    {φ : 𝔼 → ℝ} (hφ : MemLp φ 2 (volume.restrict Ω)) :
    dqLp k h ℝ hΩ hU hUv (hφ.toLp φ) =ᵐ[volume.restrict U]
      fun x => h⁻¹ * (φ (x + h • ek k) - φ x) := by
  have hq := (measurePreserving_add_restrict (h • ek k) hΩ rfl).quasiMeasurePreserving
  filter_upwards [dqLp_ae k h hΩ hU hUv (hφ.toLp φ),
    ae_restrict_of_ae_restrict_of_subset hUv (hq.ae_eq_comp hφ.coeFn_toLp),
    ae_restrict_of_ae_restrict_of_subset hU hφ.coeFn_toLp] with x h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [h1, smul_eq_mul, h2, h3]

theorem diffQuot_eq (hh : h ≠ 0) (φ : 𝔼 → ℝ) (x : 𝔼) :
    _root_.Sobolev.diffQuot k h φ x = h⁻¹ * (φ (x + h • ek k) - φ x) := by
  rw [_root_.Sobolev.diffQuot_apply_of_ne k hh, div_eq_inv_mul]

/-- **Difference quotients of `W^{1,2}_0` functions** are bounded by the gradient:
`‖D_h ψ‖_{L²(U)} ≤ ‖∇ψ‖_{L²(Ω)}`. -/
theorem norm_dqLp_le_of_mem_H01 (hΩo : IsOpen Ω) (hU : U ⊆ Ω) (hUv : U ⊆ (· + h • ek k) ⁻¹' Ω)
    (hUm : MeasurableSet U) (hUb : Bornology.IsBounded U) (hh : h ≠ 0) {ψ : L2Pair volume Ω}
    (hψ : ψ ∈ H01 volume Ω) :
    ‖dqLp k h ℝ hΩo.measurableSet hU hUv ψ.fst‖ ≤ ‖ψ.snd‖ := by
  set P : Set (L2Pair volume Ω) :=
    {ψ | ‖dqLp k h ℝ hΩo.measurableSet hU hUv ψ.fst‖ ≤ ‖ψ.snd‖}
  have hclosed : IsClosed P := isClosed_le
    ((dqLp k h ℝ hΩo.measurableSet hU hUv).continuous.comp (continuous_L2Pair_fst Ω)).norm
    (continuous_L2Pair_snd Ω).norm
  have hsub : (testSubmodule volume Ω Ω : Set (L2Pair volume Ω)) ⊆ P := by
    rintro _ ⟨φ, hφ, rfl⟩
    show ‖dqLp k h ℝ hΩo.measurableSet hU hUv (graph volume Ω hφ).fst‖ ≤
      ‖(graph volume Ω hφ).snd‖
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [norm_sq_eq_integral_L2', norm_sq_eq_integral_L2']
    calc ∫ x in U, ‖(dqLp k h ℝ hΩo.measurableSet hU hUv (graph volume Ω hφ).fst) x‖ ^ 2
        = ∫ x in U, (_root_.Sobolev.diffQuot k h φ x) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [dqLp_toLp_ae k hΩo.measurableSet hU hUv
            (hφ.memLp (μ := volume) 2 Ω)] with x hx
          rw [graph_fst, hx, Real.norm_eq_abs, sq_abs, diffQuot_eq k hh]
      _ ≤ ∫ x, (fderiv ℝ φ x (ek k)) ^ 2 :=
          integral_sq_diffQuot_le_of_isTestFn hφ k hh hUm hUb
      _ ≤ ∫ x in Ω, ‖gradient φ x‖ ^ 2 := integral_sq_partial_le hφ k
      _ = ∫ x in Ω, ‖(graph volume Ω hφ).snd x‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [(hφ.memLp_gradient (μ := volume) 2 Ω).coeFn_toLp] with x hx
          rw [graph_snd, hx]
  have hcl : ψ ∈ closure (testSubmodule volume Ω Ω : Set (L2Pair volume Ω)) := by
    rwa [H01, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hψ
  exact closure_minimal hsub hclosed hcl

/-- **The right-hand side `D_h f` is bounded in `H^{-1}`**, uniformly in `h`:
`|⟨D_h f, ψ⟩_{L²(U)}| ≤ ‖f‖_{L²(Ω)} ‖∇ψ‖_{L²(U)}` for `ψ ∈ W^{1,2}_0(U)` (discrete integration by
parts, `⟨D_h f, φ⟩ = −⟨f, D_{−h} φ⟩`). -/
theorem abs_inner_dqLp_le (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hU : U ⊆ Ω)
    (hUv : U ⊆ (· + h • ek k) ⁻¹' Ω) (hh : h ≠ 0) (f : Lp ℝ 2 (volume.restrict Ω))
    {ψ : L2Pair volume U} (hψ : ψ ∈ H01 volume U) :
    |⟪dqLp k h ℝ hΩo.measurableSet hU hUv f, ψ.fst⟫_ℝ| ≤ ‖f‖ * ‖ψ.snd‖ := by
  have hΩ := hΩo.measurableSet
  set P : Set (L2Pair volume U) :=
    {ψ | |⟪dqLp k h ℝ hΩ hU hUv f, ψ.fst⟫_ℝ| ≤ ‖f‖ * ‖ψ.snd‖}
  have hclosed : IsClosed P := isClosed_le
    (continuous_const.inner (continuous_L2Pair_fst U)).abs
    (continuous_const.mul (continuous_L2Pair_snd U).norm)
  have hsub : (testSubmodule volume U U : Set (L2Pair volume U)) ⊆ P := by
    rintro _ ⟨φ, hφ, rfl⟩
    show |⟪dqLp k h ℝ hΩ hU hUv f, (graph volume U hφ).fst⟫_ℝ| ≤
      ‖f‖ * ‖(graph volume U hφ).snd‖
    set v : 𝔼 := h • ek k
    have hφu : IsTestFn univ φ := hφ.mono (subset_univ U)
    have hφv : IsTestFn univ fun y => φ (y - v) := hφu.comp_sub v (preimage_univ)
    set D : 𝔼 → ℝ := fun y => (-h)⁻¹ * (φ (y - v) - φ y)
    have hD : MemLp D 2 (volume.restrict Ω) :=
      ((hφv.memLp (μ := volume) 2 Ω).sub (hφu.memLp (μ := volume) 2 Ω)).const_mul _
    have hDq : ∀ y, _root_.Sobolev.diffQuot k (-h) φ y = D y := fun y => by
      rw [diffQuot_eq k (neg_ne_zero.mpr hh), neg_smul, ← sub_eq_add_neg]
    -- the discrete integration by parts
    have hfv : MemLp (fun x => f (x + v)) 2 (volume.restrict U) :=
      (Lp.memLp (restrictLp hUv (transLp v ℝ hΩ rfl f))).ae_eq (by
        filter_upwards [restrictLp_ae hUv (transLp v ℝ hΩ rfl f),
          ae_restrict_of_ae_restrict_of_subset hUv (transLp_ae v hΩ rfl f)] with x h1 h2
        rw [h1, h2])
    have hfU : MemLp (f : 𝔼 → ℝ) 2 (volume.restrict U) :=
      (Lp.memLp f).mono_measure (Measure.restrict_mono hU le_rfl)
    have hφU := hφ.memLp (μ := volume) 2 U
    have hφnot : ∀ x, x ∉ U → φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h' => hx (hφ.tsupport_subset h')
    have hΩ' : MeasurableSet ((· + v) ⁻¹' Ω) := measurable_add_const v hΩ
    have e1 : ∫ x in U, f (x + v) * φ x = ∫ y in Ω, f y * φ (y - v) := by
      rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ' hUv fun x hx => by
        rw [hφnot x hx.2, mul_zero], ← setIntegral_comp_add v hΩ rfl]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [add_sub_cancel_right]
    have e2 : ∫ x in U, f x * φ x = ∫ y in Ω, f y * φ y :=
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hU fun x hx => by
        rw [hφnot x hx.2, mul_zero]).symm
    have hint1 : Integrable (fun y => f y * φ (y - v)) (volume.restrict Ω) :=
      integrable_mul_of_memLp_two (Lp.memLp f) (hφv.memLp (μ := volume) 2 Ω)
    have hint2 : Integrable (fun y => f y * φ y) (volume.restrict Ω) :=
      integrable_mul_of_memLp_two (Lp.memLp f) (hφu.memLp (μ := volume) 2 Ω)
    have hkey : ⟪dqLp k h ℝ hΩ hU hUv f, (graph volume U hφ).fst⟫_ℝ =
        -∫ y in Ω, f y * D y := by
      rw [L2.inner_def]
      calc ∫ x in U, ⟪(dqLp k h ℝ hΩ hU hUv f) x, (graph volume U hφ).fst x⟫_ℝ
          = ∫ x in U, h⁻¹ * (f (x + v) * φ x - f x * φ x) := by
            refine integral_congr_ae ?_
            filter_upwards [dqLp_ae k h hΩ hU hUv f, hφU.coeFn_toLp] with x h1 h2
            rw [h1, graph_fst, h2, smul_eq_mul, RCLike.inner_apply, conj_trivial]
            ring
        _ = h⁻¹ * ((∫ x in U, f (x + v) * φ x) - ∫ x in U, f x * φ x) := by
            rw [integral_const_mul, integral_sub (integrable_mul_of_memLp_two hfv hφU)
              (integrable_mul_of_memLp_two hfU hφU)]
        _ = h⁻¹ * ((∫ y in Ω, f y * φ (y - v)) - ∫ y in Ω, f y * φ y) := by rw [e1, e2]
        _ = -∫ y in Ω, f y * D y := by
            rw [← integral_sub hint1 hint2, ← integral_const_mul, ← integral_neg]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            simp only [D]
            field_simp
    -- Cauchy–Schwarz
    have hCS : |∫ y in Ω, f y * D y| ≤ ‖f‖ * ‖hD.toLp D‖ := by
      have hin : ⟪f, hD.toLp D⟫_ℝ = ∫ y in Ω, f y * D y := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hD.coeFn_toLp] with y hy
        rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [← hin]
      exact abs_real_inner_le_norm _ _
    have hDn : ‖hD.toLp D‖ ≤ ‖(graph volume U hφ).snd‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
      rw [norm_sq_eq_integral_L2', norm_sq_eq_integral_L2']
      calc ∫ y in Ω, ‖(hD.toLp D) y‖ ^ 2 = ∫ y in Ω, (_root_.Sobolev.diffQuot k (-h) φ y) ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [hD.coeFn_toLp] with y hy
            rw [hy, Real.norm_eq_abs, sq_abs, hDq]
        _ ≤ ∫ x, (fderiv ℝ φ x (ek k)) ^ 2 :=
            integral_sq_diffQuot_le_of_isTestFn hφ k (neg_ne_zero.mpr hh) hΩ hΩb
        _ ≤ ∫ x in U, ‖gradient φ x‖ ^ 2 := integral_sq_partial_le hφ k
        _ = ∫ x in U, ‖(graph volume U hφ).snd x‖ ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [(hφ.memLp_gradient (μ := volume) 2 U).coeFn_toLp] with x hx
            rw [graph_snd, hx]
    rw [hkey, abs_neg]
    exact hCS.trans (mul_le_mul_of_nonneg_left hDn (norm_nonneg _))
  have hcl : ψ ∈ closure (testSubmodule volume U U : Set (L2Pair volume U)) := by
    rwa [H01, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hψ
  exact closure_minimal hsub hclosed hcl

/-! ### A Caccioppoli inequality for right-hand sides in `H^{-1}` -/

theorem two_mul_le_eps {ε : ℝ} (hε : 0 < ε) (p q : ℝ) : 2 * p * q ≤ ε * p ^ 2 + q ^ 2 / ε := by
  rw [← sub_nonneg]
  have : ε * p ^ 2 + q ^ 2 / ε - 2 * p * q = (ε * p - q) ^ 2 / ε := by
    field_simp
    ring
  rw [this]
  positivity

/-- The pointwise bound for the cross term of the Caccioppoli inequality:
`-2 e u s ≤ (λ/4) e² g² + (4Λ²/λ) n² u²` when `|s| ≤ Λ g n`. -/
theorem neg_cross_le {lam Λ e u g n s : ℝ} (hlam : 0 < lam) (hs : |s| ≤ Λ * g * n) :
    -(2 * e * u * s) ≤ lam / 4 * (e ^ 2 * g ^ 2) + 4 * Λ ^ 2 / lam * (n ^ 2 * u ^ 2) := by
  have h1 : -(2 * e * u * s) ≤ 2 * (|e| * g) * (Λ * |u| * n) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    calc 2 * |e| * |u| * |s| ≤ 2 * |e| * |u| * (Λ * g * n) := by gcongr
      _ = 2 * (|e| * g) * (Λ * |u| * n) := by ring
  have h2 := two_mul_le_eps (by positivity : 0 < lam / 4) (|e| * g) (Λ * |u| * n)
  have e1 : (|e| * g) ^ 2 = e ^ 2 * g ^ 2 := by rw [mul_pow, sq_abs]
  have e2 : (Λ * |u| * n) ^ 2 / (lam / 4) = 4 * Λ ^ 2 / lam * (n ^ 2 * u ^ 2) := by
    rw [mul_pow, mul_pow, sq_abs]
    field_simp
  rw [e1, e2] at h2
  linarith

/-- The pointwise bound for the gradient of the cut-off function `η² u`:
`|e² G + 2 e u g|² ≤ 2 e² |G|² + 8 |g|² u²` for `0 ≤ e ≤ 1`. -/
theorem norm_sq_cut_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e u : ℝ} (G g : E)
    (he : 0 ≤ e) (he1 : e ≤ 1) :
    ‖e ^ 2 • G + (2 * e * u) • g‖ ^ 2 ≤ 2 * (e ^ 2 * ‖G‖ ^ 2) + 8 * (‖g‖ ^ 2 * u ^ 2) := by
  have hn : ‖e ^ 2 • G + (2 * e * u) • g‖ ≤ e * ‖G‖ + 2 * (|u| * ‖g‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_mul, abs_mul,
      abs_two, abs_of_nonneg he]
    have h1 : e ^ 2 * ‖G‖ ≤ e * ‖G‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    have h2 : 2 * e * |u| * ‖g‖ ≤ 2 * (|u| * ‖g‖) := by
      have := mul_nonneg (abs_nonneg u) (norm_nonneg g)
      nlinarith
    linarith
  have hp : 0 ≤ e * ‖G‖ := mul_nonneg he (norm_nonneg _)
  have hq : 0 ≤ |u| * ‖g‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  calc ‖e ^ 2 • G + (2 * e * u) • g‖ ^ 2 ≤ (e * ‖G‖ + 2 * (|u| * ‖g‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ 2 * (e * ‖G‖) ^ 2 + 8 * (|u| * ‖g‖) ^ 2 := by
        nlinarith [sq_nonneg (e * ‖G‖ - 2 * (|u| * ‖g‖))]
    _ = 2 * (e ^ 2 * ‖G‖ ^ 2) + 8 * (‖g‖ ^ 2 * u ^ 2) := by
        rw [mul_pow, mul_pow, sq_abs]
        ring

/-- The final algebra of the Caccioppoli inequality with an `H^{-1}` right-hand side. -/
theorem caccioppoli_combine {lam Λ K X Y S a b : ℝ} (hlam : 0 < lam) (h1 : lam * X ≤ a)
    (h2 : -b ≤ lam / 4 * X + 4 * Λ ^ 2 / lam * Y) (h3 : S ^ 2 ≤ 2 * X + 8 * Y)
    (hD : a + b ≤ K * S) :
    X ≤ 4 / lam ^ 2 * K ^ 2 + (8 * Λ ^ 2 / lam ^ 2 + 2) * Y := by
  -- clear the denominators `lam` first: `linarith` treats `c / lam` as an atom
  have h1' : lam * (lam * X) ≤ lam * a := mul_le_mul_of_nonneg_left h1 hlam.le
  have hD' : lam * (a + b) ≤ lam * (K * S) := mul_le_mul_of_nonneg_left hD hlam.le
  have h2' : lam * -b ≤ lam ^ 2 / 4 * X + 4 * Λ ^ 2 * Y := by
    have e : lam * (lam / 4 * X + 4 * Λ ^ 2 / lam * Y) = lam ^ 2 / 4 * X + 4 * Λ ^ 2 * Y := by
      field_simp
    exact e ▸ mul_le_mul_of_nonneg_left h2 hlam.le
  have h3' : lam ^ 2 * S ^ 2 ≤ lam ^ 2 * (2 * X + 8 * Y) :=
    mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have hKS : 8 * lam * (K * S) ≤ lam ^ 2 * S ^ 2 + 16 * K ^ 2 := by
    nlinarith [sq_nonneg (lam * S - 4 * K)]
  have key : X * lam ^ 2 ≤ 4 * K ^ 2 + (2 * lam ^ 2 + 8 * Λ ^ 2) * Y := by
    linarith
  calc X ≤ (4 * K ^ 2 + (2 * lam ^ 2 + 8 * Λ ^ 2) * Y) / lam ^ 2 :=
        (le_div_iff₀ (by positivity)).mpr key
    _ = 4 / lam ^ 2 * K ^ 2 + (8 * Λ ^ 2 / lam ^ 2 + 2) * Y := by
        field_simp
        ring

/-- `|⟨A G, H⟩| ≤ Λ |G| |H|` wherever `|A G| ≤ Λ |G|`. -/
theorem abs_inner_le_of_norm_le {T : 𝔼 →L[ℝ] 𝔼} {Λ : ℝ} (hT : ∀ w, ‖T w‖ ≤ Λ * ‖w‖)
    (G H : 𝔼) : |⟪T G, H⟫_ℝ| ≤ Λ * ‖G‖ * ‖H‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hT G) (norm_nonneg _))

/-- **Caccioppoli inequality with an `H^{-1}` right-hand side.** If `v ∈ W^{1,2}(U)` satisfies
`|∫_U ⟨A ∇v, ∇ψ⟩| ≤ K ‖∇ψ‖_{L²(U)}` for all `ψ ∈ W^{1,2}_0(U)`, and `η` is a test function on `U`
with `0 ≤ η ≤ 1`, then
`∫_U η² |∇v|² ≤ 4K²/λ² + (8Λ²/λ² + 2) ∫_U |∇η|² v²`. -/
theorem caccioppoli_functional (c : CoeffField 𝔼 volume) {U : Set 𝔼} (hU : IsOpen U)
    {v : L2Pair volume U} (hv : v ∈ W12 volume U) {K : ℝ}
    (hK : ∀ ψ ∈ H01 volume U, |c.dirichletForm U v ψ| ≤ K * ‖ψ.snd‖) {η : 𝔼 → ℝ}
    (hη : IsTestFn U η) (h01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) :
    ∫ x in U, η x ^ 2 * ‖v.snd x‖ ^ 2 ≤
      4 / c.lam ^ 2 * K ^ 2 + (8 * c.Λ ^ 2 / c.lam ^ 2 + 2) *
        ∫ x in U, ‖gradient η x‖ ^ 2 * v.fst x ^ 2 := by
  obtain ⟨M, hM0, hMη, hMg⟩ := exists_bound_testFn hη
  have hlam := c.lam_pos
  have hΛ := c.Λ_pos
  have hu := Lp.memLp v.fst
  have hG := Lp.memLp v.snd
  have hGm := Lp.aestronglyMeasurable v.snd
  have hAGm := c.aestronglyMeasurable_apply (ν := volume.restrict U) hGm
  have hηc := hη.continuous
  have hgc := hη.continuous_gradient
  have hnorm := ae_restrict_of_ae (μ := volume) (s := U) c.ae_norm_apply_le
  have hη2 : ∀ x, η x ^ 2 ≤ 1 := fun x => by nlinarith [h01 x]
  -- the tested equation, split into the main term and the cross term
  let a : 𝔼 → ℝ := fun x => η x ^ 2 * ⟪c.A x (v.snd x), v.snd x⟫_ℝ
  let b : 𝔼 → ℝ := fun x => 2 * η x * v.fst x * ⟪c.A x (v.snd x), gradient η x⟫_ℝ
  have hDab : c.dirichletForm U v (cutPair hη v) = ∫ x in U, (a x + b x) := by
    rw [CoeffField.dirichletForm_apply, CoeffField.inner_mulOp, cutPair_snd]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_cutSnd (v := v) hη).coeFn_toLp] with x hx
    rw [hx]
    simp only [a, b, cutSnd, inner_add_right, real_inner_smul_right]
  -- integrability
  have hG2 : Integrable (fun x => ‖v.snd x‖ ^ 2) (volume.restrict U) := hG.norm.integrable_sq
  have Ia : Integrable a (volume.restrict U) := by
    refine Integrable.mono' (hG2.const_mul c.Λ) ((hηc.pow 2).aestronglyMeasurable.mul
      (hAGm.inner hGm)) ?_
    filter_upwards [hnorm] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
    calc η x ^ 2 * |⟪c.A x (v.snd x), v.snd x⟫_ℝ| ≤ 1 * (c.Λ * ‖v.snd x‖ * ‖v.snd x‖) :=
          mul_le_mul (hη2 x) (abs_inner_le_of_norm_le hx _ _) (abs_nonneg _) zero_le_one
      _ = c.Λ * ‖v.snd x‖ ^ 2 := by ring
  have Iuy : Integrable (fun x => |v.fst x| * ‖v.snd x‖) (volume.restrict U) :=
    integrable_mul_of_memLp_two hu.abs hG.norm
  have Ib : Integrable b (volume.restrict U) := by
    refine Integrable.mono' (Iuy.const_mul (2 * M * c.Λ * M))
      ((((continuous_const.mul hηc).aestronglyMeasurable.mul hu.aestronglyMeasurable)).mul
        (hAGm.inner hgc.aestronglyMeasurable)) ?_
    filter_upwards [hnorm] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_two]
    have h1 : |⟪c.A x (v.snd x), gradient η x⟫_ℝ| ≤ c.Λ * ‖v.snd x‖ * M :=
      (abs_inner_le_of_norm_le hx _ _).trans (mul_le_mul_of_nonneg_left (hMg x) (by positivity))
    calc 2 * |η x| * |v.fst x| * |⟪c.A x (v.snd x), gradient η x⟫_ℝ|
        ≤ 2 * M * |v.fst x| * (c.Λ * ‖v.snd x‖ * M) := by
          gcongr
          exact hMη x
      _ = 2 * M * c.Λ * M * (|v.fst x| * ‖v.snd x‖) := by ring
  have IX : Integrable (fun x => η x ^ 2 * ‖v.snd x‖ ^ 2) (volume.restrict U) := by
    refine Integrable.mono' hG2 ((hηc.pow 2).aestronglyMeasurable.mul
      (hGm.norm.pow 2)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) (hη2 x)
  have IY : Integrable (fun x => ‖gradient η x‖ ^ 2 * v.fst x ^ 2) (volume.restrict U) := by
    refine Integrable.mono' (hu.integrable_sq.const_mul (M ^ 2))
      ((hgc.norm.pow 2).aestronglyMeasurable.mul (hu.aestronglyMeasurable.pow 2))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hMg x) 2) (sq_nonneg _)
  -- (i) coercivity
  have h1 : c.lam * ∫ x in U, η x ^ 2 * ‖v.snd x‖ ^ 2 ≤ ∫ x in U, a x := by
    rw [← integral_const_mul]
    refine integral_mono_ae (IX.const_mul _) Ia ?_
    filter_upwards [ae_restrict_of_ae c.coercive] with x hx
    calc c.lam * (η x ^ 2 * ‖v.snd x‖ ^ 2) = η x ^ 2 * (c.lam * ‖v.snd x‖ ^ 2) := by ring
      _ ≤ η x ^ 2 * ⟪c.A x (v.snd x), v.snd x⟫_ℝ :=
          mul_le_mul_of_nonneg_left (hx _) (sq_nonneg _)
  -- (ii) the cross term
  have h2 : ∫ x in U, -b x ≤ ∫ x in U, (c.lam / 4 * (η x ^ 2 * ‖v.snd x‖ ^ 2) +
      4 * c.Λ ^ 2 / c.lam * (‖gradient η x‖ ^ 2 * v.fst x ^ 2)) := by
    refine integral_mono_ae Ib.neg ((IX.const_mul _).add (IY.const_mul _)) ?_
    filter_upwards [hnorm] with x hx
    exact neg_cross_le hlam (abs_inner_le_of_norm_le hx _ _)
  rw [integral_neg, integral_add (IX.const_mul _) (IY.const_mul _), integral_const_mul,
    integral_const_mul] at h2
  -- (iii) the norm of the test pair
  have h3 : ∫ x in U, ‖(cutPair hη v).snd x‖ ^ 2 ≤ ∫ x in U, (2 * (η x ^ 2 * ‖v.snd x‖ ^ 2) +
      8 * (‖gradient η x‖ ^ 2 * v.fst x ^ 2)) := by
    refine integral_mono_ae (Lp.memLp _).norm.integrable_sq
      ((IX.const_mul _).add (IY.const_mul _)) ?_
    filter_upwards [(memLp_cutSnd (v := v) hη).coeFn_toLp] with x hx
    rw [cutPair_snd, hx]
    exact norm_sq_cut_le _ _ (h01 x).1 (h01 x).2
  rw [← norm_sq_eq_integral_L2', integral_add (IX.const_mul _) (IY.const_mul _),
    integral_const_mul, integral_const_mul] at h3
  -- (iv) the tested equation
  have hD : (∫ x in U, a x) + ∫ x in U, b x ≤ K * ‖(cutPair hη v).snd‖ := by
    rw [← integral_add Ia Ib, ← hDab]
    exact (le_abs_self _).trans (hK _ (cutPair_mem_H01 hU hv hη))
  exact caccioppoli_combine hlam h1 h2 h3 hD

end Bounds

end ConicalKahler.Sobolev
