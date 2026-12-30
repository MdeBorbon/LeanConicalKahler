module

public import ConicalKahler.Schauder.VertexAt
public import ConicalKahler.Schauder.Glue
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import ConicalKahler.Schauder.ExpansionC2
public import ConicalKahler.Schauder.Telescope
public import ConicalKahler.Sobolev.Rellich
public import ConicalKahler.Sobolev.Homogeneous
public import ConicalKahler.Sobolev.Tangential

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### Basic simplifications when `κ` is empty -/

lemma m5_coneInvOp_empty [IsEmpty κ] (β : κ → ConeAngle) (p v : RealConeModel κ ι) :
    coneInvOp β p v = v := by
  apply ext_cone_eucl
  · intro a
    exact (IsEmpty.false a).elim
  · intro i
    simp [coneInvOp, coneInvOpₗ]

lemma m5_coneCoeffA_empty [IsEmpty κ] (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (x : 𝔼) : coneCoeffA β e x = ContinuousLinearMap.id ℝ 𝔼 := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [coneCoeffA, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    m5_coneInvOp_empty, ContinuousLinearMap.id_apply]
  exact (coordIso e).apply_symm_apply v

lemma m5_coneCoeff_A_empty [IsEmpty κ] (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (x : 𝔼) : (coneCoeff β e).A x = ContinuousLinearMap.id ℝ 𝔼 :=
  m5_coneCoeffA_empty β e x

lemma m5_regularModel_empty [IsEmpty κ] :
    regularModel κ ι = Set.univ := by
  ext y
  simp [regularModel]

lemma m5_coneSingular_empty [IsEmpty κ] (e : RealConeIndex κ ι ≃ Fin d) :
    coneSingular e = (∅ : Set 𝔼) := by
  simp [coneSingular]

lemma m5_coneBall_empty [IsEmpty κ] (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (ρ : ℝ) :
    coneBall β e p ρ = Metric.ball (coordIso e p) ρ := by
  ext x
  have hp : ∀ a, p.cone a = 0 := fun a => isEmptyElim a
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [Set.mem_preimage, Metric.mem_ball] at hq
    rw [Metric.mem_ball]
    have hd1 : dist (ConeProduct.mk q : ConeProduct β ι) (ConeProduct.mk p) = dist q p := by
      rw [dist_comm, ConeProduct.dist_of_cone_eq_zero hp q, norm_sub_rev, ← dist_eq_norm q p]
    have hmap : dist ((coordIso e) q) ((coordIso e) p) = dist q p :=
      (coordIso e).dist_map q p
    rw [hmap, ← hd1]
    exact hq
  · intro hx
    refine ⟨(coordIso e).symm x, ?_, (coordIso e).apply_symm_apply x⟩
    rw [Set.mem_preimage, Metric.mem_ball]
    have hmap := (coordIso e).dist_map ((coordIso e).symm x) p
    rw [(coordIso e).apply_symm_apply x] at hmap
    have hd1 : dist (ConeProduct.mk ((coordIso e).symm x) : ConeProduct β ι)
        (ConeProduct.mk p) = dist ((coordIso e).symm x) p := by
      rw [dist_comm, ConeProduct.dist_of_cone_eq_zero hp _, norm_sub_rev, ← dist_eq_norm]
    rw [hd1, ← hmap]
    exact hx

lemma m5_nonempty_iota [NeZero d] [IsEmpty κ] (hd : 2 ≤ d)
    (e : RealConeIndex κ ι ≃ Fin d) : Nonempty ι := by
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  have hcard := Fintype.card_congr e
  simp [RealConeIndex] at hcard
  omega

/-! ### A quadratic with Laplacian `1` -/

/-- The quadratic `½ s_{i₀}²` of the Euclidean factor. -/
def m5_quad (i0 : ι) : RealConeModel κ ι → ℝ := fun y => (1 / 2 : ℝ) * y.eucl i0 ^ 2

lemma m5_quad_eq_quadFn [IsEmpty κ] (i0 : ι) :
    m5_quad (κ := κ) (ι := ι) i0 =
      quadFn (fun _ : κ => (0 : ℝ))
        (fun i j : ι => if i = i0 ∧ j = i0 then (1 / 2 : ℝ) else 0) := by
  funext y
  simp only [m5_quad, quadFn]
  have hκ : (∑ a : κ, (0 : ℝ) * ‖y.cone a‖ ^ 2) = 0 := by simp
  rw [hκ, zero_add]
  rw [Finset.sum_eq_single i0]
  · rw [Finset.sum_eq_single i0]
    · simp
      ring
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ i0) h

lemma m5_paperLaplacian_quad [IsEmpty κ] (β : κ → ConeAngle) (i0 : ι)
    {c : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι) :
    paperLaplacian β (fun c' : PolarPoint κ ι => m5_quad (κ := κ) (ι := ι) i0 c'.toModel) c = 1 := by
  rw [m5_quad_eq_quadFn]
  have h := paperLaplacian_quadFn (κ := κ) (ι := ι) β (fun _ : κ => (0 : ℝ))
    (fun i j : ι => if i = i0 ∧ j = i0 then (1 / 2 : ℝ) else 0) hc
  have hsum : (∑ i : ι, (if i = i0 ∧ i = i0 then (1 / 2 : ℝ) else 0)) = 1 / 2 := by
    simp
  simp only [Finset.sum_const_zero, mul_zero, zero_add] at h
  rw [hsum] at h
  norm_num at h
  exact h

/-! ### `L²` estimates on balls -/

lemma m5_memLp_ball_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : 𝔼 → E} {x : 𝔼} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Metric.closedBall x R)) :
    MemLp f 2 (volume.restrict (Metric.ball x R)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball x R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f (volume.restrict (Metric.ball x R)) :=
    (hf.mono Metric.ball_subset_closedBall).aestronglyMeasurable Metric.isOpen_ball.measurableSet
  refine MemLp.of_bound hmeas C ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  exact hC z (Metric.ball_subset_closedBall hz)

lemma m5_scaledNormSq_ball_subset {f : 𝔼 → ℝ} {x y : 𝔼} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hsub : Metric.ball x r ⊆ Metric.ball y R)
    (hf : MemLp f 2 (volume.restrict (Metric.ball y R))) :
    scaledNormSq f (Metric.ball x r) r ≤ (R / r) ^ d * scaledNormSq f (Metric.ball y R) R := by
  unfold scaledNormSq
  have hint : IntegrableOn (fun z => f z ^ 2) (Metric.ball y R) volume :=
    (hf.integrable_sq)
  have hmono : ∫ z in Metric.ball x r, f z ^ 2 ≤ ∫ z in Metric.ball y R, f z ^ 2 :=
    setIntegral_mono_set hint (Eventually.of_forall fun z => sq_nonneg (f z))
      hsub.eventuallyLE
  have hrpos : 0 < r ^ d := pow_pos hr d
  have hRpos : 0 < R ^ d := pow_pos hR d
  have h1 : (r ^ d)⁻¹ * ∫ z in Metric.ball x r, f z ^ 2 ≤
      (r ^ d)⁻¹ * ∫ z in Metric.ball y R, f z ^ 2 :=
    mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hrpos.le)
  calc (r ^ d)⁻¹ * ∫ z in Metric.ball x r, f z ^ 2
      ≤ (r ^ d)⁻¹ * ∫ z in Metric.ball y R, f z ^ 2 := h1
    _ = (R / r) ^ d * ((R ^ d)⁻¹ * ∫ z in Metric.ball y R, f z ^ 2) := by
        rw [div_pow, div_eq_mul_inv]
        field_simp

/-! ### The quadratic `m5_quad` as a weak solution with constant right-hand side -/

/-- The quadratic `½ s_{i₀}²` of the Euclidean factor in the `ℝ^d` coordinates. -/
def m5_quadE (i0 : ι) (e : RealConeIndex κ ι ≃ Fin d) : 𝔼 → ℝ :=
  fun x => m5_quad (κ := κ) (ι := ι) i0 ((coordIso e).symm x)

lemma m5_contDiff_quadE [IsEmpty κ] (i0 : ι) (e : RealConeIndex κ ι ≃ Fin d) :
    ContDiff ℝ ∞ (m5_quadE (κ := κ) (ι := ι) i0 e) := by
  have h : ContDiff ℝ ∞ (m5_quad (κ := κ) (ι := ι) i0) := by
    rw [m5_quad_eq_quadFn]
    exact contDiff_quadFn _ _
  exact h.comp ((coordIso e).symm.contDiff)

lemma m5_continuous_gradient_quadE [IsEmpty κ] (i0 : ι) (e : RealConeIndex κ ι ≃ Fin d) :
    Continuous (gradient (m5_quadE (κ := κ) (ι := ι) i0 e)) := by
  have hf := (m5_contDiff_quadE (κ := κ) (ι := ι) i0 e).continuous_fderiv (by simp)
  exact (toDual ℝ 𝔼).symm.continuous.comp hf

lemma m5_memLp_quadE_ball [IsEmpty κ] (i0 : ι) (e : RealConeIndex κ ι ≃ Fin d)
    {x : 𝔼} {R : ℝ} (hR : 0 < R) :
    MemLp (m5_quadE (κ := κ) (ι := ι) i0 e) 2 (volume.restrict (Metric.ball x R)) ∧
      MemLp (gradient (m5_quadE (κ := κ) (ι := ι) i0 e)) 2
        (volume.restrict (Metric.ball x R)) := by
  constructor
  · exact m5_memLp_ball_of_continuousOn hR
      (m5_contDiff_quadE (κ := κ) (ι := ι) i0 e).continuous.continuousOn
  · exact m5_memLp_ball_of_continuousOn hR
      (m5_continuous_gradient_quadE (κ := κ) (ι := ι) i0 e).continuousOn

lemma m5_quad_isWeakSolution_ball [NeZero d] [IsEmpty κ] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (i0 : ι) {x : 𝔼} {R : ℝ} (hR : 0 < R) :
    ∃ (rhs : Lp ℝ 2 (volume.restrict (Metric.ball x R)))
      (hq : MemLp (m5_quadE (κ := κ) (ι := ι) i0 e) 2
        (volume.restrict (Metric.ball x R)))
      (hgq : MemLp (gradient (m5_quadE (κ := κ) (ι := ι) i0 e)) 2
        (volume.restrict (Metric.ball x R))),
      rhs =ᵐ[volume.restrict (Metric.ball x R)] (fun _ => (-1 : ℝ)) ∧
      (coneCoeff β e).IsWeakSolution rhs (classicalPair hq hgq) := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball x R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨hq, hgq⟩ := m5_memLp_quadE_ball (κ := κ) (ι := ι) i0 e hR
  let f : 𝔼 → ℝ := fun _ => (-1 : ℝ)
  have hf : MemLp f 2 (volume.restrict (Metric.ball x R)) := memLp_const (-1)
  refine ⟨hf.toLp f, hq, hgq, hf.coeFn_toLp, ?_⟩
  refine cone_isWeakSolution_of_classical (β := β) e Metric.isOpen_ball
    (u := m5_quadE (κ := κ) (ι := ι) i0 e) ?_ hq hgq hf ?_
  · rw [m5_coneSingular_empty, Set.diff_empty]
    exact ((m5_contDiff_quadE (κ := κ) (ι := ι) i0 e).contDiffOn).of_le (by norm_num)
  · intro c hc hcΩ
    have hfun : (fun c' : PolarPoint κ ι =>
        m5_quadE (κ := κ) (ι := ι) i0 e (coordIso e c'.toModel)) =
        (fun c' : PolarPoint κ ι => m5_quad (κ := κ) (ι := ι) i0 c'.toModel) := by
      funext c'
      simp [m5_quadE]
    rw [hfun, m5_paperLaplacian_quad β i0 hc]

lemma m5_volume_ball_real [NeZero d] (x : 𝔼) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball x r)).toReal = r ^ d * (volume (Metric.ball (0 : 𝔼) 1)).toReal := by
  rw [Measure.addHaar_ball volume x hr.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le d)]

lemma m5_scaledNormSq_le_of_rpow_bound [NeZero d] {g : 𝔼 → ℝ} {x : 𝔼} {r H α : ℝ}
    (hr : 0 < r) (hH : 0 ≤ H) (hα : 0 < α)
    (hg : MemLp g 2 (volume.restrict (Metric.ball x r)))
    (hbound : ∀ᵐ z ∂volume.restrict (Metric.ball x r), |g z| ≤ H * ‖z - x‖ ^ α) :
    Real.sqrt (scaledNormSq g (Metric.ball x r) r) ≤
      H * r ^ α * Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  set C : ℝ := (H * r ^ α) ^ 2 with hC
  have hC0 : 0 ≤ C := sq_nonneg _
  have hbound' : ∀ᵐ z ∂volume.restrict (Metric.ball x r), g z ^ 2 ≤ C := by
    filter_upwards [hbound, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hmem
    have hzx : ‖z - x‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hmem
    have h1 : ‖z - x‖ ^ α ≤ r ^ α := Real.rpow_le_rpow (norm_nonneg _) hzx.le hα.le
    have h2 : H * ‖z - x‖ ^ α ≤ H * r ^ α :=
      mul_le_mul_of_nonneg_left h1 hH
    have h3 : |g z| ≤ H * r ^ α := hz.trans h2
    have h4 : |g z| ^ 2 ≤ (H * r ^ α) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h4
    exact h4
  have hconst_int : IntegrableOn (fun _ : 𝔼 => C) (Metric.ball x r) volume := by
    rw [IntegrableOn]
    exact integrable_const (μ := volume.restrict (Metric.ball x r)) C
  have hint_le : ∫ z in Metric.ball x r, g z ^ 2 ≤ ∫ z in Metric.ball x r, C :=
    integral_mono_ae hg.integrable_sq hconst_int hbound'
  have hconst_val : ∫ z in Metric.ball x r, C = (volume (Metric.ball x r)).toReal * C := by
    rw [setIntegral_const, smul_eq_mul]
    rfl
  have hint_bound : ∫ z in Metric.ball x r, g z ^ 2 ≤
      (volume (Metric.ball x r)).toReal * C := by
    rw [← hconst_val]
    exact hint_le
  have hvol := m5_volume_ball_real x hr
  have hvol1 : (volume (Metric.ball (0 : 𝔼) 1)).toReal = 0 ∨
      (volume (Metric.ball (0 : 𝔼) 1)).toReal ≠ 0 := by
    by_cases h : (volume (Metric.ball (0 : 𝔼) 1)).toReal = 0
    · exact Or.inl h
    · exact Or.inr h
  have hscaled : scaledNormSq g (Metric.ball x r) r ≤
      C * (volume (Metric.ball (0 : 𝔼) 1)).toReal := by
    unfold scaledNormSq
    have hrd : 0 ≤ (r ^ d)⁻¹ := inv_nonneg.mpr (pow_pos hr d).le
    calc (r ^ d)⁻¹ * ∫ z in Metric.ball x r, g z ^ 2
        ≤ (r ^ d)⁻¹ * ((volume (Metric.ball x r)).toReal * C) :=
          mul_le_mul_of_nonneg_left hint_bound hrd
      _ = (r ^ d)⁻¹ * (r ^ d * (volume (Metric.ball (0 : 𝔼) 1)).toReal * C) := by
          rw [hvol]
      _ = C * (volume (Metric.ball (0 : 𝔼) 1)).toReal := by
          have hrd_ne : r ^ d ≠ 0 := pow_ne_zero _ hr.ne'
          field_simp [hrd_ne]
  have hsqrt := Real.sqrt_le_sqrt hscaled
  have hrhs_nonneg : 0 ≤ H * r ^ α := mul_nonneg hH (Real.rpow_nonneg hr.le _)
  have hvol_nonneg : 0 ≤ (volume (Metric.ball (0 : 𝔼) 1)).toReal := ENNReal.toReal_nonneg
  calc Real.sqrt (scaledNormSq g (Metric.ball x r) r)
      ≤ Real.sqrt (C * (volume (Metric.ball (0 : 𝔼) 1)).toReal) := hsqrt
    _ = Real.sqrt C * Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) :=
        Real.sqrt_mul hC0 _
    _ = H * r ^ α * Real.sqrt ((volume (Metric.ball (0 : 𝔼) 1)).toReal) := by
        rw [hC, Real.sqrt_sq hrhs_nonneg]

/-! ### Quadratic polynomials on `ℝ^d` -/

/-- A function on `𝔼` is a quadratic polynomial if it has the form
`c + l x + ½ B(x,x)` with `l` linear and `B` bilinear. -/
def m5_IsQuadPoly (f : 𝔼 → ℝ) : Prop :=
  ∃ (c : ℝ) (l : 𝔼 →L[ℝ] ℝ) (B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ),
    ∀ x, f x = c + l x + (1 / 2 : ℝ) * B x x

lemma m5_hasFDerivAt_of_quad {f : 𝔼 → ℝ} {c : ℝ} {l : 𝔼 →L[ℝ] ℝ}
    {B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} (hf : ∀ x, f x = c + l x + (1 / 2 : ℝ) * B x x)
    (x : 𝔼) : HasFDerivAt f (l + (1 / 2 : ℝ) • ((B x) + B.flip x)) x := by
  have hfun : f = fun y => c + l y + (1 / 2 : ℝ) * B y y := funext hf
  rw [hfun]
  have hB : HasFDerivAt (fun y => B y y) ((B x) + B.flip x) x := by
    have hderiv : ((ContinuousLinearMap.precompR 𝔼 B) x) (ContinuousLinearMap.id ℝ 𝔼) +
        ((ContinuousLinearMap.precompL 𝔼 B) (ContinuousLinearMap.id ℝ 𝔼)) x =
        B x + B.flip x := by
      apply ContinuousLinearMap.ext
      intro y
      simp only [ContinuousLinearMap.add_apply]
      rw [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply]
      simp [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL]
    have h := B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
    simpa only [id_eq, hderiv] using h
  have hconst : HasFDerivAt (fun _ : 𝔼 => c) (0 : 𝔼 →L[ℝ] ℝ) x := hasFDerivAt_const c x
  have hlin : HasFDerivAt (fun y : 𝔼 => l y) l x := l.hasFDerivAt
  have hquad : HasFDerivAt (fun y : 𝔼 => (1 / 2 : ℝ) * B y y)
      ((1 / 2 : ℝ) • ((B x) + B.flip x)) x := hB.const_mul (1 / 2 : ℝ)
  have hsum := (hconst.add hlin).add hquad
  convert hsum using 1
  simp

lemma m5_fderiv_of_quad {f : 𝔼 → ℝ} {c : ℝ} {l : 𝔼 →L[ℝ] ℝ}
    {B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} (hf : ∀ x, f x = c + l x + (1 / 2 : ℝ) * B x x) (x : 𝔼) :
    fderiv ℝ f x = l + (1 / 2 : ℝ) • ((B x) + B.flip x) :=
  (m5_hasFDerivAt_of_quad hf x).fderiv

lemma m5_differentiable_of_quad {f : 𝔼 → ℝ} {c : ℝ} {l : 𝔼 →L[ℝ] ℝ}
    {B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} (hf : ∀ x, f x = c + l x + (1 / 2 : ℝ) * B x x) :
    Differentiable ℝ f := fun x => (m5_hasFDerivAt_of_quad hf x).differentiableAt

lemma m5_second_fderiv_of_quad {f : 𝔼 → ℝ} {c : ℝ} {l : 𝔼 →L[ℝ] ℝ}
    {B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} (hf : ∀ x, f x = c + l x + (1 / 2 : ℝ) * B x x) :
    fderiv ℝ (fderiv ℝ f) 0 =
      (1 / 2 : ℝ) • (B + (B.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)) := by
  have hform : fderiv ℝ f = fun x => l + (1 / 2 : ℝ) • ((B x) + B.flip x) := by
    funext x
    exact m5_fderiv_of_quad hf x
  rw [hform]
  let Bf : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := B.flip
  have hform2 : (fun x : 𝔼 => l + (1 / 2 : ℝ) • ((B x) + B.flip x)) =
      fun x : 𝔼 => l + (1 / 2 : ℝ) • (B x + Bf x) := rfl
  rw [hform2]
  have hB : HasFDerivAt (fun x : 𝔼 => B x) B 0 := B.hasFDerivAt
  have hBf : HasFDerivAt (fun x : 𝔼 => Bf x) Bf 0 := Bf.hasFDerivAt
  have hsum : HasFDerivAt (fun x : 𝔼 => B x + Bf x) (B + Bf) 0 := hB.add hBf
  have hsm : HasFDerivAt (fun x : 𝔼 => (1 / 2 : ℝ) • (B x + Bf x))
      ((1 / 2 : ℝ) • (B + Bf)) 0 := hsum.const_smul (1 / 2 : ℝ)
  have hfinal := (hsm.const_add l).fderiv
  have hBf_eq : Bf = (B.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) := rfl
  rw [hBf_eq] at hfinal
  exact hfinal

lemma m5_taylor_of_quad {f : 𝔼 → ℝ} {c : ℝ} {l : 𝔼 →L[ℝ] ℝ}
    {B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} (hf : ∀ x, f x = c + l x + (1 / 2 : ℝ) * B x x)
    (x : 𝔼) :
    f x = f 0 + fderiv ℝ f 0 x + (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ f) 0) x x := by
  have h0 : f 0 = c := by rw [hf 0]; simp
  rw [hf x, h0, m5_fderiv_of_quad hf 0, m5_second_fderiv_of_quad hf]
  have hlin0 : (l + (1 / 2 : ℝ) •
      ((B 0) + (B.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) 0)) x = l x := by
    simp [B.map_zero, B.flip.map_zero]
  have hsecond : ((1 / 2 : ℝ) •
      (B + (B.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ))) x x = B x x := by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
    rw [ContinuousLinearMap.flip_apply B x x]
    ring
  rw [hlin0, hsecond]

/-! ### `explicitH2` functions on `ℝ^d` when `κ` is empty are quadratic polynomials -/

lemma m5_eucl_coordIso_symm (e : RealConeIndex κ ι ≃ Fin d) (x : 𝔼) (i : ι) :
    ((coordIso e).symm x).eucl i = x (e (Sum.inr i)) := by
  simp [RealConeModel.eucl, coordIso]

lemma m5_isQuadPoly_of_mem_explicitH2 [IsEmpty κ] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {P : RealConeModel κ ι → ℝ}
    (hP : P ∈ explicitH2 β) :
    m5_IsQuadPoly (fun x : 𝔼 => P ((coordIso e).symm x)) := by
  refine Submodule.span_induction
    (p := fun f _ => m5_IsQuadPoly (fun x : 𝔼 => f ((coordIso e).symm x)))
    ?_ ?_ ?_ ?_ hP
  · rintro f (((rfl | ⟨i, rfl⟩) | ⟨a, -, rfl | rfl⟩) | ⟨cc, Q, hQ, rfl⟩)
    · exact ⟨1, 0, 0, by intro x; simp⟩
    · refine ⟨0, EuclideanSpace.proj (𝕜 := ℝ) (e (Sum.inr i)), 0, ?_⟩
      intro x
      simp [m5_eucl_coordIso_symm]
    · exact False.elim (IsEmpty.false a)
    · exact False.elim (IsEmpty.false a)
    · let l : ι → 𝔼 →L[ℝ] ℝ := fun i => EuclideanSpace.proj (𝕜 := ℝ) (e (Sum.inr i))
      let B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ :=
        ∑ i : ι, ∑ j : ι, (2 * Q i j) • ((l i).smulRight (l j))
      refine ⟨0, 0, B, ?_⟩
      intro x
      have hq : quadFn cc Q ((coordIso e).symm x) =
          ∑ i : ι, ∑ j : ι, Q i j * (l i x * l j x) := by
        simp [quadFn, l, m5_eucl_coordIso_symm]
      have hBxx : B x x = ∑ i : ι, ∑ j : ι, (2 * Q i j) * (l i x * l j x) := by
        simp [B, l]
      change quadFn cc Q ((coordIso e).symm x) =
        (0 : ℝ) + (0 : 𝔼 →L[ℝ] ℝ) x + (1 / 2 : ℝ) * B x x
      rw [hq, hBxx]
      simp only [zero_add, ContinuousLinearMap.zero_apply, zero_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  · exact ⟨0, 0, 0, by intro x; simp⟩
  · rintro f g _ _ ⟨cf, lf, Bf, hf⟩ ⟨cg, lg, Bg, hg⟩
    refine ⟨cf + cg, lf + lg, Bf + Bg, ?_⟩
    intro x
    change f ((coordIso e).symm x) + g ((coordIso e).symm x) =
      cf + cg + (lf + lg) x + (1 / 2 : ℝ) * (Bf + Bg) x x
    have hfx := hf x
    have hgx := hg x
    dsimp only at hfx hgx
    rw [hfx, hgx]
    simp only [ContinuousLinearMap.add_apply]
    ring
  · rintro r f _ ⟨cf, lf, Bf, hf⟩
    refine ⟨r * cf, r • lf, r • Bf, ?_⟩
    intro x
    change r * f ((coordIso e).symm x) =
      r * cf + (r • lf) x + (1 / 2 : ℝ) * (r • Bf) x x
    have hfx := hf x
    dsimp only at hfx
    rw [hfx]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

/-! ### Change of variables on balls -/

lemma m5_dilDom_ball {R : ℝ} (hR : 0 < R) :
    dilDom R (Metric.ball (0 : 𝔼) R) = Metric.ball (0 : 𝔼) 1 := by
  ext x
  simp only [dilDom, Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos hR]
  constructor <;> intro h
  · nlinarith
  · nlinarith [norm_nonneg x]

lemma m5_integral_ball_comp_smul {f : 𝔼 → ℝ} {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.ball (0 : 𝔼) 1, f (R • x) =
      (R ^ d)⁻¹ * ∫ y in Metric.ball (0 : 𝔼) R, f y := by
  rw [← m5_dilDom_ball (d := d) hR,
    setIntegral_comp_smul_dilDom hR Metric.isOpen_ball.measurableSet f, smul_eq_mul]

lemma m5_preimage_ball_coordIso (e : RealConeIndex κ ι ≃ Fin d) :
    (coordIso e) ⁻¹' Metric.ball (0 : 𝔼) 1 =
      Metric.ball (0 : RealConeModel κ ι) 1 := by
  ext y
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
  rw [← (coordIso e).norm_map]

lemma m5_integral_ball_coordIso (e : RealConeIndex κ ι ≃ Fin d)
    (f : RealConeModel κ ι → ℝ) :
    ∫ x in Metric.ball (0 : 𝔼) 1, f ((coordIso e).symm x) =
      ∫ y in Metric.ball (0 : RealConeModel κ ι) 1, f y := by
  have h := (coordIso e).measurePreserving.setIntegral_preimage_emb
    ((coordIso e).toHomeomorph).measurableEmbedding
    (fun x : 𝔼 => f ((coordIso e).symm x)) (Metric.ball (0 : 𝔼) 1)
  rw [m5_preimage_ball_coordIso] at h
  simpa using h.symm

/-! ### Zeros and injectivity on the unit ball -/

lemma m5_fderiv_const_zero (x : 𝔼) :
    fderiv ℝ (fun _ : 𝔼 => (0 : ℝ)) x = 0 := by
  simp

lemma m5_quad_eq_zero_of_ae_zero_ball {f : 𝔼 → ℝ} {c : ℝ} {l : 𝔼 →L[ℝ] ℝ}
    {B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} (hf : ∀ x, f x = c + l x + (1 / 2 : ℝ) * B x x)
    (hae : f =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) 1)] 0) :
    ∀ x, f x = 0 := by
  have hcont : Continuous f := (m5_differentiable_of_quad hf).continuous
  have heq : EqOn f 0 (Metric.ball (0 : 𝔼) 1) :=
    Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball hcont.continuousOn continuousOn_const
  have hzero_ball : ∀ x ∈ Metric.ball (0 : 𝔼) 1, f x = 0 := fun x hx => heq hx
  have hderiv_ball : ∀ x ∈ Metric.ball (0 : 𝔼) 1, fderiv ℝ f x = 0 := by
    intro x hx
    have hmem : Metric.ball (0 : 𝔼) 1 ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
    have hev : f =ᶠ[𝓝 x] (fun _ : 𝔼 => (0 : ℝ)) := by
      filter_upwards [hmem] with y hy
      exact hzero_ball y hy
    rw [hev.fderiv_eq, m5_fderiv_const_zero]
  have hderiv0 : fderiv ℝ f 0 = 0 :=
    hderiv_ball 0 (Metric.mem_ball_self zero_lt_one)
  have hc : c = 0 := by
    have h := hf 0
    rw [hzero_ball 0 (Metric.mem_ball_self zero_lt_one)] at h
    simp only [ContinuousLinearMap.map_zero, ContinuousLinearMap.zero_apply, mul_zero,
      add_zero] at h
    exact h.symm
  have hl : l = 0 := by
    have h0 := hderiv0
    rw [m5_fderiv_of_quad hf 0] at h0
    have hB0 : B 0 = 0 := B.map_zero
    have hflip0 : (B.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) 0 = 0 := B.flip.map_zero
    rw [hB0, hflip0] at h0
    simpa using h0
  have hS : (1 / 2 : ℝ) • (B + (B.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)) = 0 := by
    have hmem : Metric.ball (0 : 𝔼) 1 ∈ 𝓝 (0 : 𝔼) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)
    have hev : (fderiv ℝ f) =ᶠ[𝓝 0] (fun _ : 𝔼 => (0 : 𝔼 →L[ℝ] ℝ)) := by
      filter_upwards [hmem] with x hx
      exact hderiv_ball x hx
    have hsec : fderiv ℝ (fderiv ℝ f) 0 = 0 := by
      rw [hev.fderiv_eq]
      simp [m5_fderiv_const_zero]
    rw [m5_second_fderiv_of_quad hf] at hsec
    exact hsec
  have hBxx : ∀ x, B x x = 0 := by
    intro x
    have hSx := congrArg (fun T : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ => T x x) hS
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.zero_apply, Pi.zero_apply, smul_eq_mul] at hSx
    rw [ContinuousLinearMap.flip_apply B x x] at hSx
    linarith
  intro x
  rw [hf x, hc, hl, hBxx x]
  simp

lemma m5_toBallLp_injective_empty [IsEmpty κ] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) :
    Function.Injective (toBallLp (ι := ι) (κ := κ) (β := β)
      (fun a => le_of_lt (isEmptyElim a))) := by
  refine (injective_iff_map_eq_zero _).2 fun P hP => ?_
  apply Subtype.ext
  funext y
  have hq := m5_isQuadPoly_of_mem_explicitH2 (κ := κ) (ι := ι) β e P.2
  rcases hq with ⟨c, l, B, hf⟩
  have hae : (P : RealConeModel κ ι → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1)] 0 := by
    have h1 := Lp.eq_zero_iff_ae_eq_zero.mp hP
    have hβ : ∀ a : κ, (β a).beta ≤ 1 := fun a => le_of_lt (isEmptyElim a)
    filter_upwards [h1, (memLp_ball_of_mem_explicitH2 (κ := κ) (ι := ι) hβ P.2).coeFn_toLp] with y hy1 hy2
    rw [← hy2]
    exact hy1
  have haeE : (fun x : 𝔼 => (P : RealConeModel κ ι → ℝ) ((coordIso e).symm x)) =ᵐ[
      volume.restrict (Metric.ball (0 : 𝔼) 1)] (fun _ : 𝔼 => (0 : ℝ)) := by
    have hpre : ((coordIso e).symm) ⁻¹' Metric.ball (0 : RealConeModel κ ι) 1 =
        Metric.ball (0 : 𝔼) 1 := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      rw [← (coordIso e).symm.norm_map]
    have hmp := ((coordIso e).symm.measurePreserving).restrict_preimage
      (s := Metric.ball (0 : RealConeModel κ ι) 1) Metric.isOpen_ball.measurableSet
    rw [hpre] at hmp
    have hh := hmp.quasiMeasurePreserving.ae_eq_comp
      (g₁ := (P : RealConeModel κ ι → ℝ)) (g₂ := fun _ : RealConeModel κ ι => (0 : ℝ)) hae
    simpa [Function.comp_def] using hh
  have hqzero := m5_quad_eq_zero_of_ae_zero_ball hf haeE
  have := hqzero (coordIso e y)
  simpa using this

/-! ### Unit-scale coefficient bounds for `explicitH2` when `κ` is empty -/

lemma m5_norm_sum_smul_le {ι' : Type*} [Fintype ι'] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ι' → ℝ) (v : ι' → E →L[ℝ] F) :
    ‖∑ i, a i • v i‖ ≤ ∑ i, |a i| * ‖v i‖ := by
  calc ‖∑ i, a i • v i‖ ≤ ∑ i, ‖a i • v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a i‖ * ‖v i‖ := Finset.sum_le_sum fun i _ =>
        ContinuousLinearMap.opNorm_smul_le (a i) (v i)
    _ = ∑ i, |a i| * ‖v i‖ := by simp [Real.norm_eq_abs]

lemma m5_norm_toBallLp (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta ≤ 1)
    (P : explicitH2 (ι := ι) β) :
    ‖toBallLp (ι := ι) (κ := κ) (β := β) hβ P‖ =
      Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1,
        (P : RealConeModel κ ι → ℝ) y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  change ‖(memLp_ball_of_mem_explicitH2 (κ := κ) (ι := ι) hβ P.2).toLp
    (P : RealConeModel κ ι → ℝ)‖ ^ 2 = _
  rw [norm_toLp_sq]
  simp only [Real.norm_eq_abs, sq_abs]

lemma m5_explicitH2_unit_bounds_empty [IsEmpty κ] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ explicitH2 (ι := ι) β,
      |P 0| ≤ C * Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2) ∧
      ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖ ≤
        C * Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2) ∧
      ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ ≤
        C * Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by
  classical
  have hβ : ∀ a : κ, (β a).beta ≤ 1 := fun a => le_of_lt (isEmptyElim a)
  let V := explicitH2 (ι := ι) β
  haveI : FiniteDimensional ℝ V := finiteDimensional_explicitH2
  let b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := Module.finBasis ℝ V
  choose c l B hrep using fun i : Fin (Module.finrank ℝ V) =>
    m5_isQuadPoly_of_mem_explicitH2 (κ := κ) (ι := ι) (β := β) e (b i).2
  let T : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1)) :=
    (toBallLp (ι := ι) (κ := κ) (β := β) hβ).comp b.equivFun.symm.toLinearMap
  have hTinj : Function.Injective T := by
    intro a a' h
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    have h' := m5_toBallLp_injective_empty (κ := κ) (ι := ι) (β := β) (e := e) h
    exact b.equivFun.symm.injective h'
  obtain ⟨K, hKpos, hK⟩ := LinearMap.exists_antilipschitzWith T (LinearMap.ker_eq_bot.mpr hTinj)
  have hbound_a : ∀ a : Fin (Module.finrank ℝ V) → ℝ, ‖a‖ ≤ (K : ℝ) * ‖T a‖ := by
    intro a
    have h := hK.le_mul_dist a 0
    simpa [dist_eq_norm] using h
  let c0 : ℝ := ∑ i, |c i|
  let l0 : ℝ := ∑ i, ‖l i‖
  let B0 : ℝ := ∑ i, ‖B i‖
  have hc0_nonneg : 0 ≤ c0 := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hl0_nonneg : 0 ≤ l0 := Finset.sum_nonneg fun i _ => norm_nonneg (l i)
  have hB0_nonneg : 0 ≤ B0 := Finset.sum_nonneg fun i _ => norm_nonneg (B i)
  let M : ℝ := max (max c0 l0) B0 + 1
  have hM_nonneg : 0 ≤ M := by
    have h1 : 0 ≤ max c0 l0 := le_trans hc0_nonneg (le_max_left _ _)
    have h2 : 0 ≤ max (max c0 l0) B0 := le_trans h1 (le_max_left _ _)
    dsimp [M]
    linarith
  have hc0_le_M : c0 ≤ M := by
    have h1 : c0 ≤ max c0 l0 := le_max_left _ _
    have h2 : max c0 l0 ≤ max (max c0 l0) B0 := le_max_left _ _
    dsimp [M]; linarith
  have hl0_le_M : l0 ≤ M := by
    have h1 : l0 ≤ max c0 l0 := le_max_right _ _
    have h2 : max c0 l0 ≤ max (max c0 l0) B0 := le_max_left _ _
    dsimp [M]; linarith
  have hB0_le_M : B0 ≤ M := by
    have h1 : B0 ≤ max (max c0 l0) B0 := le_max_right _ _
    dsimp [M]; linarith
  let C : ℝ := (K : ℝ) * M
  have hC_nonneg : 0 ≤ C := mul_nonneg K.coe_nonneg hM_nonneg
  refine ⟨C, hC_nonneg, fun P hP => ?_⟩
  let u : V := ⟨P, hP⟩
  let a : Fin (Module.finrank ℝ V) → ℝ := b.equivFun u
  have hsumV : ∑ i, a i • b i = u := by
    rw [← b.equivFun_symm_apply a]
    change b.equivFun.symm (b.equivFun u) = u
    exact b.equivFun.symm_apply_apply u
  have hsumFun : (∑ i, a i • ((b i : V) : RealConeModel κ ι → ℝ)) = P := by
    have := congrArg Subtype.val hsumV
    simpa [Submodule.coe_sum, Submodule.coe_smul, u] using this
  let ctot : ℝ := ∑ i, a i * c i
  let ltot : 𝔼 →L[ℝ] ℝ := ∑ i, a i • l i
  let Btot : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := ∑ i, a i • B i
  have hrepi : ∀ (i : Fin (Module.finrank ℝ V)) (x : 𝔼),
      ((b i : V) : RealConeModel κ ι → ℝ) ((coordIso e).symm x) =
        c i + l i x + (1 / 2 : ℝ) * B i x x := by
    intro i x
    have h := hrep i x
    dsimp only at h
    exact h
  have hPquad : ∀ x : 𝔼,
      (fun x : 𝔼 => P ((coordIso e).symm x)) x =
        ctot + ltot x + (1 / 2 : ℝ) * Btot x x := by
    intro x
    change P ((coordIso e).symm x) =
      ctot + ltot x + (1 / 2 : ℝ) * Btot x x
    have hval : P ((coordIso e).symm x) =
        ∑ i, a i * ((b i : V) : RealConeModel κ ι → ℝ) ((coordIso e).symm x) := by
      conv_lhs => rw [← hsumFun]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hval]
    have hsum_congr : (∑ i, a i * ((b i : V) : RealConeModel κ ι → ℝ) ((coordIso e).symm x)) =
        ∑ i, a i * (c i + l i x + (1 / 2 : ℝ) * B i x x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrepi i x]
    rw [hsum_congr]
    have hltsum : ltot x = ∑ i, a i * l i x := by
      simp [ltot, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hBsum : Btot x x = ∑ i, a i * B i x x := by
      simp [Btot, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    dsimp only [ctot]
    rw [hltsum, hBsum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hnorm_a : ‖a‖ ≤ (K : ℝ) * Real.sqrt
      (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by
    have h := hbound_a a
    have hTa : T a = toBallLp (ι := ι) (κ := κ) (β := β) hβ u := by
      simp [T, a]
    rw [hTa, m5_norm_toBallLp (κ := κ) (ι := ι) β hβ u] at h
    simpa [u] using h
  have ha_le : ∀ i, |a i| ≤ ‖a‖ := by
    intro i
    have h := norm_le_pi_norm a i
    rwa [Real.norm_eq_abs] at h
  have hc_bound : |ctot| ≤ c0 * ‖a‖ := by
    calc |ctot| = |∑ i, a i * c i| := rfl
      _ ≤ ∑ i, |a i * c i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |a i| * |c i| := by simp [abs_mul]
      _ ≤ ∑ i, ‖a‖ * |c i| := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (ha_le i) (abs_nonneg _)
      _ = c0 * ‖a‖ := by
          dsimp only [c0]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  have hl_bound : ‖ltot‖ ≤ l0 * ‖a‖ := by
    have hsum : ltot = ∑ i, a i • l i := rfl
    rw [hsum]
    calc ‖∑ i, a i • l i‖ ≤ ∑ i, |a i| * ‖l i‖ := m5_norm_sum_smul_le a l
      _ ≤ ∑ i, ‖a‖ * ‖l i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (ha_le i) (norm_nonneg _)
      _ = l0 * ‖a‖ := by
          dsimp only [l0]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  have hB_bound : ‖Btot‖ ≤ B0 * ‖a‖ := by
    have hsum : Btot = ∑ i, a i • B i := rfl
    rw [hsum]
    calc ‖∑ i, a i • B i‖ ≤ ∑ i, |a i| * ‖B i‖ := m5_norm_sum_smul_le a B
      _ ≤ ∑ i, ‖a‖ * ‖B i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (ha_le i)
            (show 0 ≤ ‖B i‖ from norm_nonneg (B i))
      _ = B0 * ‖a‖ := by
          dsimp only [B0]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  have hsecond_bound : ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ ≤
      B0 * ‖a‖ := by
    rw [m5_second_fderiv_of_quad hPquad]
    have h1 : ‖(1 / 2 : ℝ) • (Btot + (Btot.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ))‖ ≤
        (1 / 2 : ℝ) * ‖Btot + (Btot.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)‖ := by
      calc ‖(1 / 2 : ℝ) • (Btot + (Btot.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ))‖
          ≤ ‖(1 / 2 : ℝ)‖ * ‖Btot + (Btot.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)‖ :=
            ContinuousLinearMap.opNorm_smul_le (1 / 2 : ℝ) _
        _ = (1 / 2 : ℝ) * ‖Btot + (Btot.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)‖ := by norm_num
    have h2 : ‖Btot + (Btot.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)‖ ≤
        ‖Btot‖ + ‖(Btot.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)‖ :=
      ContinuousLinearMap.opNorm_add_le Btot _
    have h3 : ‖(Btot.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)‖ = ‖Btot‖ :=
      ContinuousLinearMap.opNorm_flip Btot
    nlinarith [hB_bound, h1, h2, h3]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2) :=
    Real.sqrt_nonneg _
  have hval0 : |P 0| = |ctot| := by
    have h := hPquad 0
    simp only [ContinuousLinearMap.map_zero, ContinuousLinearMap.zero_apply, mul_zero,
      add_zero] at h
    -- h : (fun x => P ((coordIso e).symm x)) 0 = ctot
    have h0 : (coordIso e).symm 0 = 0 := map_zero _
    have : P 0 = ctot := by simpa [h0] using h
    rw [this]
  have hderiv0 : fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0 = ltot := by
    rw [m5_fderiv_of_quad hPquad 0]
    have h1 : Btot 0 = 0 := Btot.map_zero
    have h2 : (Btot.flip : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) 0 = 0 := Btot.flip.map_zero
    simp [h1, h2]
  constructor
  · rw [hval0]
    calc |ctot| ≤ c0 * ‖a‖ := hc_bound
      _ ≤ c0 * ((K : ℝ) * Real.sqrt
          (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2)) := by
          exact mul_le_mul_of_nonneg_left hnorm_a hc0_nonneg
      _ ≤ M * ((K : ℝ) * Real.sqrt
          (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2)) := by
          exact mul_le_mul_of_nonneg_right hc0_le_M (mul_nonneg K.coe_nonneg hsqrt_nonneg)
      _ = C * Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by
          simp only [C]; ring
  constructor
  · rw [hderiv0]
    calc ‖ltot‖ ≤ l0 * ‖a‖ := hl_bound
      _ ≤ l0 * ((K : ℝ) * Real.sqrt
          (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2)) := by
          exact mul_le_mul_of_nonneg_left hnorm_a hl0_nonneg
      _ ≤ M * ((K : ℝ) * Real.sqrt
          (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2)) := by
          exact mul_le_mul_of_nonneg_right hl0_le_M (mul_nonneg K.coe_nonneg hsqrt_nonneg)
      _ = C * Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by
          simp only [C]; ring
  · calc ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖
        ≤ B0 * ‖a‖ := hsecond_bound
      _ ≤ B0 * ((K : ℝ) * Real.sqrt
          (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2)) := by
          exact mul_le_mul_of_nonneg_left hnorm_a hB0_nonneg
      _ ≤ M * ((K : ℝ) * Real.sqrt
          (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2)) := by
          exact mul_le_mul_of_nonneg_right hB0_le_M (mul_nonneg K.coe_nonneg hsqrt_nonneg)
      _ = C * Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by
          simp only [C]; ring

end ConicalKahler.Sobolev

namespace ConicalKahler.Sobolev

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal
open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### Scaled coefficient bounds for `explicitH2` when `κ` is empty -/

lemma m5_fderiv_comp_smul_of_quad_zero {f : 𝔼 → ℝ} {c : ℝ} {l : 𝔼 →L[ℝ] ℝ}
    {B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} (hf : ∀ x, f x = c + l x + (1 / 2 : ℝ) * B x x)
    (R : ℝ) :
    fderiv ℝ (fun y => f (R • y)) 0 = R • fderiv ℝ f 0 := by
  have hg : ∀ y, f (R • y) = c + (R • l) y + (1 / 2 : ℝ) * (R ^ 2 • B) y y := by
    intro y
    rw [hf (R • y)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, map_smul,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.add_apply]
    ring
  rw [m5_fderiv_of_quad hg 0, m5_fderiv_of_quad hf 0]
  simp [B.map_zero, B.flip.map_zero]

lemma m5_second_fderiv_comp_smul_of_quad_zero {f : 𝔼 → ℝ} {c : ℝ} {l : 𝔼 →L[ℝ] ℝ}
    {B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} (hf : ∀ x, f x = c + l x + (1 / 2 : ℝ) * B x x)
    (R : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y => f (R • y))) 0 =
      (R ^ 2) • fderiv ℝ (fderiv ℝ f) 0 := by
  have hg : ∀ y, f (R • y) = c + (R • l) y + (1 / 2 : ℝ) * (R ^ 2 • B) y y := by
    intro y
    rw [hf (R • y)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, map_smul,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.add_apply]
    ring
  rw [m5_second_fderiv_of_quad hg, m5_second_fderiv_of_quad hf]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, map_smul]
  ring

lemma m5_integral_comp_smul_ball_sq {q : 𝔼 → ℝ} {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.ball (0 : 𝔼) 1, q (R • x) ^ 2 =
      (R ^ d)⁻¹ * ∫ y in Metric.ball (0 : 𝔼) R, q y ^ 2 :=
  m5_integral_ball_comp_smul (d := d) hR (f := fun y => q y ^ 2)


lemma m5_norm_smul_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (R : ℝ) (T : E →L[ℝ] F) :
    ‖R • T‖ = |R| * ‖T‖ := by
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  · have hle : ‖R • T‖ ≤ |R| * ‖T‖ := by
      have h := ContinuousLinearMap.opNorm_smul_le R T
      simpa [Real.norm_eq_abs] using h
    have hle' : ‖T‖ ≤ |R⁻¹| * ‖R • T‖ := by
      have h := ContinuousLinearMap.opNorm_smul_le R⁻¹ (R • T)
      have hsm : R⁻¹ • (R • T) = T := by
        rw [smul_smul, inv_mul_cancel₀ hR, one_smul]
      rw [hsm] at h
      simpa [Real.norm_eq_abs] using h
    rw [abs_inv] at hle'
    have hpos : 0 < |R| := abs_pos.mpr hR
    have hge : |R| * ‖T‖ ≤ ‖R • T‖ := by
      calc |R| * ‖T‖ ≤ |R| * (|R|⁻¹ * ‖R • T‖) :=
            mul_le_mul_of_nonneg_left hle' (abs_nonneg R)
        _ = ‖R • T‖ := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    exact le_antisymm hle hge

lemma m5_scaled_bounds_of_unit [IsEmpty κ] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d}
    (C : ℝ) (hC : 0 ≤ C)
    (hunit : ∀ P ∈ explicitH2 (ι := ι) (β := β),
      |P 0| ≤ C * Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2) ∧
      ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖ ≤
        C * Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2) ∧
      ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ ≤
        C * Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2)) :
    ∀ P ∈ explicitH2 (ι := ι) β, ∀ R : ℝ, 0 < R →
      |P 0| ≤ C * Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R) ∧
      ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖ ≤
        C * R⁻¹ * Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R) ∧
      ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ ≤
        C * R⁻¹ ^ 2 * Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R) := by
  intro P hP R hR
  let PR : RealConeModel κ ι → ℝ := fun y => P (R • y)
  have hPR : PR ∈ explicitH2 (ι := ι) β := comp_smul_mem_explicitH2 hR hP
  have hqP : ∀ x : 𝔼, PR ((coordIso e).symm x) = P ((coordIso e).symm (R • x)) := by
    intro x
    simp [PR, map_smul]
  obtain ⟨h0, h1, h2⟩ := hunit PR hPR
  have hint_eq : ∫ y in Metric.ball (0 : RealConeModel κ ι) 1, PR y ^ 2 =
      ∫ x in Metric.ball (0 : 𝔼) 1, PR ((coordIso e).symm x) ^ 2 := by
    have h := m5_integral_ball_coordIso (κ := κ) (ι := ι) e (fun y => PR y ^ 2)
    simpa using h.symm
  have hscale : ∫ x in Metric.ball (0 : 𝔼) 1, PR ((coordIso e).symm x) ^ 2 =
      scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x)) (Metric.ball (0 : 𝔼) R) R := by
    calc ∫ x in Metric.ball (0 : 𝔼) 1, PR ((coordIso e).symm x) ^ 2
        = ∫ x in Metric.ball (0 : 𝔼) 1,
            (fun z : 𝔼 => P ((coordIso e).symm z)) (R • x) ^ 2 := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          show PR ((coordIso e).symm x) ^ 2 =
            (fun z : 𝔼 => P ((coordIso e).symm z)) (R • x) ^ 2
          rw [hqP x]
      _ = scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x)) (Metric.ball (0 : 𝔼) R) R := by
          unfold scaledNormSq
          exact m5_integral_comp_smul_ball_sq (d := d) hR
            (q := fun z : 𝔼 => P ((coordIso e).symm z))
  rw [hint_eq, hscale] at h0 h1 h2
  obtain ⟨c, l, B, hquad⟩ := m5_isQuadPoly_of_mem_explicitH2 (κ := κ) (ι := ι) β e hP
  have hfR0 : fderiv ℝ (fun x : 𝔼 => PR ((coordIso e).symm x)) 0 =
      R • fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0 := by
    have hfun : (fun x : 𝔼 => PR ((coordIso e).symm x)) =
        fun x => (fun z : 𝔼 => P ((coordIso e).symm z)) (R • x) := by
      funext y; rw [hqP y]
    rw [hfun]
    exact m5_fderiv_comp_smul_of_quad_zero hquad R
  have hsR : fderiv ℝ (fderiv ℝ (fun x : 𝔼 => PR ((coordIso e).symm x))) 0 =
      (R ^ 2) • fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0 := by
    have hfun : (fun x : 𝔼 => PR ((coordIso e).symm x)) =
        fun x => (fun z : 𝔼 => P ((coordIso e).symm z)) (R • x) := by
      funext y; rw [hqP y]
    rw [hfun]
    exact m5_second_fderiv_comp_smul_of_quad_zero hquad R
  refine ⟨?_, ?_, ?_⟩
  · simpa [PR] using h0
  · have h1' : R * ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖ ≤
        C * Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R) := by
      have hRle : R * ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖ =
          ‖R • fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖ := by
        rw [m5_norm_smul_clm, abs_of_pos hR]
      rw [hRle]
      simpa [hfR0] using h1
    have hpos : (0 : ℝ) < R := hR
    calc ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖
        = R⁻¹ * (R * ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖) := by
          field_simp
      _ ≤ R⁻¹ * (C * Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
            (Metric.ball (0 : 𝔼) R) R)) := mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr hR.le)
      _ = C * R⁻¹ * Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
            (Metric.ball (0 : 𝔼) R) R) := by ring
  · have h2' : R ^ 2 * ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ ≤
        C * Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R) := by
      have hRle : R ^ 2 * ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ =
          ‖(R ^ 2) • fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ := by
        rw [m5_norm_smul_clm, abs_of_pos (pow_pos hR 2)]
      rw [hRle]
      simpa [hsR] using h2
    have hpos : (0 : ℝ) < R := hR
    calc ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖
        = R⁻¹ ^ 2 * (R ^ 2 * ‖fderiv ℝ (fderiv ℝ
            (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖) := by
          field_simp
      _ ≤ R⁻¹ ^ 2 * (C * Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
            (Metric.ball (0 : 𝔼) R) R)) := mul_le_mul_of_nonneg_left h2' (sq_nonneg _)
      _ = C * R⁻¹ ^ 2 * Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
            (Metric.ball (0 : 𝔼) R) R) := by ring

/-! ### Auxiliary lemmas for the empty-cone case -/

lemma m5_explicitH2_scaled_bounds_empty [IsEmpty κ] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ explicitH2 (ι := ι) β, ∀ R : ℝ, 0 < R →
      |P 0| ≤ C * Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R) ∧
      ‖fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x)) 0‖ ≤
        C * R⁻¹ * Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R) ∧
      ‖fderiv ℝ (fderiv ℝ (fun x : 𝔼 => P ((coordIso e).symm x))) 0‖ ≤
        C * R⁻¹ ^ 2 * Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) R) R) := by
  obtain ⟨C, hC, hunit⟩ := m5_explicitH2_unit_bounds_empty (κ := κ) (ι := ι) β e
  exact ⟨C, hC, m5_scaled_bounds_of_unit C hC hunit⟩

lemma m5_scaledNormSq_restrict_fst {U Ω : Set 𝔼} (hUΩ : U ⊆ Ω) (v : L2Pair volume Ω) (ρ : ℝ) :
    scaledNormSq (L2Pair.restrict hUΩ v).fst U ρ = scaledNormSq v.fst U ρ := by
  unfold scaledNormSq
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [restrictLp_ae hUΩ v.fst] with x hx
  simp only [L2Pair.restrict_fst]
  rw [hx]

lemma m5_scaledNormSq_congr_ae {f g : 𝔼 → ℝ} {B : Set 𝔼} {ρ : ℝ}
    (h : f =ᵐ[volume.restrict B] g) :
    scaledNormSq f B ρ = scaledNormSq g B ρ := by
  unfold scaledNormSq
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

lemma m5_second_fderiv_quad_symm {f : 𝔼 → ℝ} {c : ℝ} {l : 𝔼 →L[ℝ] ℝ}
    {B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} (hf : ∀ x, f x = c + l x + (1 / 2 : ℝ) * B x x) (v w : 𝔼) :
    fderiv ℝ (fderiv ℝ f) 0 v w = fderiv ℝ (fderiv ℝ f) 0 w v := by
  rw [m5_second_fderiv_of_quad hf]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

noncomputable def m5_toModelLinear [IsEmpty κ] : PolarPoint κ ι →ₗ[ℝ] RealConeModel κ ι where
  toFun := PolarPoint.toModel
  map_add' := by
    intro c d
    refine RealConeModel.ext_cone_eucl ?_ ?_
    · intro a; exact (IsEmpty.false a).elim
    · intro i
      simp [PolarPoint.toModel]
  map_smul' := by
    intro r c
    refine RealConeModel.ext_cone_eucl ?_ ?_
    · intro a; exact (IsEmpty.false a).elim
    · intro i
      simp [PolarPoint.toModel]

noncomputable def m5_toModelCLM [IsEmpty κ] : PolarPoint κ ι →L[ℝ] RealConeModel κ ι :=
  m5_toModelLinear.toContinuousLinearMap

lemma m5_toModelCLM_apply [IsEmpty κ] (c : PolarPoint κ ι) :
    m5_toModelCLM c = PolarPoint.toModel c := rfl

lemma m5_toModelCLM_single [IsEmpty κ] (i : ι) :
    m5_toModelCLM (κ := κ) (ι := ι) (Pi.single (.s i) (1 : ℝ)) =
      EuclideanSpace.single (Sum.inr i) (1 : ℝ) := by
  refine RealConeModel.ext_cone_eucl ?_ ?_
  · intro a; exact (IsEmpty.false a).elim
  · intro j
    rw [RealConeModel.eucl_single_inr]
    have h1 : (m5_toModelCLM (κ := κ) (ι := ι) (Pi.single (.s i) (1 : ℝ))).eucl j =
        (Pi.single (.s i) (1 : ℝ) : ConeVar κ ι → ℝ) (.s j) := by
      simp [m5_toModelCLM, m5_toModelLinear, PolarPoint.toModel]
    rw [h1]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ConeVar.s i ≠ (ConeVar.s j : ConeVar κ ι) := by
        intro h; exact hij (ConeVar.s.inj h)
      simp [hij, hne]

noncomputable def m5_compRightCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) :
    (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E F ℝ).flip A

lemma m5_compRightCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (T : F →L[ℝ] ℝ) :
    m5_compRightCLM A T = T.comp A := by
  simp [m5_compRightCLM]

lemma m5_hasFDerivAt_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : F → ℝ) (A : E →L[ℝ] F) {x : E}
    (ha : DifferentiableAt ℝ a (A x)) :
    HasFDerivAt (fun z : E => a (A z)) ((fderiv ℝ a (A x)).comp A) x := by
  exact ha.hasFDerivAt.comp x A.hasFDerivAt

lemma m5_fderiv_comp_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : F → ℝ) (A : E →L[ℝ] F) {x : E}
    (ha : DifferentiableAt ℝ a (A x)) :
    fderiv ℝ (fun z : E => a (A z)) x = (fderiv ℝ a (A x)).comp A :=
  (m5_hasFDerivAt_comp_clm a A ha).fderiv

lemma m5_second_fderiv_comp_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : F → ℝ) (A : E →L[ℝ] F) {x : E}
    (hev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ a (A z))
    (hd : DifferentiableAt ℝ (fderiv ℝ a) (A x)) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun z : E => a (A z))) x v w =
      fderiv ℝ (fderiv ℝ a) (A x) (A v) (A w) := by
  have hH : HasFDerivAt (fun z : E => fderiv ℝ a (A z))
      ((fderiv ℝ (fderiv ℝ a) (A x)).comp A) x :=
    hd.hasFDerivAt.comp x A.hasFDerivAt
  let mk := m5_compRightCLM A
  have hmk : HasFDerivAt (fun T : F →L[ℝ] ℝ => T.comp A) mk (fderiv ℝ a (A x)) :=
    mk.hasFDerivAt
  have hcomp : HasFDerivAt (fun z : E => (fderiv ℝ a (A z)).comp A)
      (mk.comp ((fderiv ℝ (fderiv ℝ a) (A x)).comp A)) x := by
    have h := hmk.comp x hH
    simpa [Function.comp_def, m5_compRightCLM_apply] using h
  have hev' : (fderiv ℝ (fun z : E => a (A z))) =ᶠ[𝓝 x]
      fun z : E => (fderiv ℝ a (A z)).comp A := by
    filter_upwards [hev] with z hz
    exact m5_fderiv_comp_clm_apply a A hz
  rw [hev'.fderiv_eq, hcomp.fderiv]
  simp [mk, m5_compRightCLM_apply]

lemma m5_D2Op_ss_eval_empty [IsEmpty κ] (β : κ → ConeAngle) (U : RealConeModel κ ι → ℝ)
    (y : RealConeModel κ ι) (hU : ContDiffAt ℝ 2 U y) (i j : ι) :
    (D2Op.ss i j : D2Op β ι).eval U y =
      fderiv ℝ (fderiv ℝ U) y (EuclideanSpace.single (Sum.inr i) 1)
        (EuclideanSpace.single (Sum.inr j) 1) := by
  change pd (.s i) (pd (.s j) (fun c' : PolarPoint κ ι => U c'.toModel)) (polarOf y) = _
  set c : PolarPoint κ ι := polarOf y
  have hc : m5_toModelCLM c = y := by
    have h := polarOf_toModel (κ := κ) (ι := ι) y
    simpa [c, m5_toModelCLM, m5_toModelLinear] using h
  have hc' : c.toModel = y := hc
  have hU' : ContDiffAt ℝ 2 U c.toModel := by
    rwa [hc']
  have hto : ContDiffAt ℝ 2 (PolarPoint.toModel (κ := κ) (ι := ι)) c :=
    (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffAt
  have hF : ContDiffAt ℝ 2 (fun c' : PolarPoint κ ι => U c'.toModel) c := by
    have h := hU'.comp c hto
    simpa [Function.comp_def, m5_toModelCLM] using h
  rw [pd_pd_eq_fderiv hF (.s i) (.s j)]
  have hev_y : ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ U w :=
    (hU.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num)
  have hev : ∀ᶠ z in 𝓝 c, DifferentiableAt ℝ U (m5_toModelCLM z) := by
    have ht := (m5_toModelCLM (κ := κ) (ι := ι)).continuous.continuousAt (x := c)
    have ht' : Tendsto (fun z => m5_toModelCLM (κ := κ) (ι := ι) z) (𝓝 c) (𝓝 y) := by
      simpa [hc] using ht.tendsto
    exact ht'.eventually hev_y
  have hd : DifferentiableAt ℝ (fderiv ℝ U) (m5_toModelCLM c) := by
    have hd0 : DifferentiableAt ℝ (fderiv ℝ U) y :=
      (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    simpa [hc] using hd0
  have h2 := m5_second_fderiv_comp_clm_apply U (m5_toModelCLM (κ := κ) (ι := ι)) hev hd
    (Pi.single (.s i) (1 : ℝ)) (Pi.single (.s j) (1 : ℝ))
  rw [show (fun c' : PolarPoint κ ι => U c'.toModel) =
      fun z => U (m5_toModelCLM (κ := κ) (ι := ι) z) by
    funext z; rw [m5_toModelCLM_apply]]
  rw [h2]
  simp [hc, m5_toModelCLM_single]

lemma m5_vertex_expansion_restrict [IsEmpty κ] [NeZero d]
    {β : κ → ConeAngle} {e : RealConeIndex κ ι ≃ Fin d}
    (hd : 2 ≤ d) (hβ : ∀ a, (β a).beta < 1) {μ : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R)
    {h : L2Pair volume (Metric.ball (coordIso e p) R)}
    (hh : (coneCoeff β e).IsWeakSolution 0 h)
    {yE : 𝔼} (hy : yE ∈ Metric.ball (coordIso e p) (R / 2)) :
    ∃ P ∈ explicitH2 (ι := ι) β,
      scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) (R / 2)) (R / 2) ≤
        scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball yE (R / 2)) (R / 2) ∧
      ∀ r : ℝ, 0 < r → r ≤ R / 2 →
        scaledNormSq (fun x : 𝔼 => (h.fst : 𝔼 → ℝ) x -
            P ((coordIso e).symm x - (coordIso e).symm yE))
          (Metric.ball yE r) r ≤
          (r / (R / 2)) ^ (2 * (2 + μ)) *
            scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball yE (R / 2)) (R / 2) := by
  set p_y : RealConeModel κ ι := (coordIso e).symm yE with hp_y_def
  have hcoord : coordIso e p_y = yE := (coordIso e).apply_symm_apply yE
  have hmem : dist yE (coordIso e p) < R / 2 := by
    simpa [Metric.mem_ball] using hy
  have hsub : Metric.ball (coordIso e p_y) (R / 2) ⊆ Metric.ball (coordIso e p) R := by
    rw [hcoord]
    intro x hx
    rw [Metric.mem_ball] at hx ⊢
    calc dist x (coordIso e p) ≤ dist x yE + dist yE (coordIso e p) := dist_triangle _ _ _
      _ < R / 2 + R / 2 := add_lt_add hx hmem
      _ = R := by ring
  let hyPair : L2Pair volume (Metric.ball (coordIso e p_y) (R / 2)) :=
    L2Pair.restrict hsub h
  have hh_y : (coneCoeff β e).IsWeakSolution 0 hyPair := by
    have h := hh.restrict hsub
    simpa [hyPair, map_zero] using h
  have hp : ∀ a : κ, p_y.cone a = 0 := fun a => isEmptyElim a
  obtain ⟨P, hP, hbound, hdecay⟩ :=
    vertex_expansion hd β hβ e hμ1 hμ hp (by positivity : 0 < R / 2) hh_y
  refine ⟨P, hP, ?_, ?_⟩
  · have hrest_coord : scaledNormSq hyPair.fst
        (Metric.ball (coordIso e p_y) (R / 2)) (R / 2) =
        scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p_y) (R / 2)) (R / 2) := by
      have h0 := m5_scaledNormSq_restrict_fst hsub h (R / 2)
      simpa [hyPair] using h0
    have hb := hbound
    rw [hrest_coord] at hb
    simpa [hcoord] using hb
  · intro r hr hrle
    have hdec := hdecay r hr hrle
    have hrest_coord : scaledNormSq hyPair.fst
        (Metric.ball (coordIso e p_y) (R / 2)) (R / 2) =
        scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p_y) (R / 2)) (R / 2) := by
      have h0 := m5_scaledNormSq_restrict_fst hsub h (R / 2)
      simpa [hyPair] using h0
    rw [hrest_coord] at hdec
    have hsubr : Metric.ball (coordIso e p_y) r ⊆ Metric.ball (coordIso e p_y) (R / 2) :=
      Metric.ball_subset_ball hrle
    have hae : (hyPair.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (coordIso e p_y) r)]
        (h.fst : 𝔼 → ℝ) := by
      have h0 := restrictLp_ae hsub h.fst
      have h1 := ae_restrict_of_ae_restrict_of_subset hsubr h0
      filter_upwards [h1] with x hx
      simpa [hyPair] using hx
    have hae_fun : (fun x : 𝔼 => (hyPair.fst : 𝔼 → ℝ) x -
          P ((coordIso e).symm x - p_y)) =ᵐ[volume.restrict (Metric.ball (coordIso e p_y) r)]
        (fun x : 𝔼 => (h.fst : 𝔼 → ℝ) x - P ((coordIso e).symm x - p_y)) := by
      filter_upwards [hae] with x hx
      rw [hx]
    rw [m5_scaledNormSq_congr_ae hae_fun] at hdec
    simpa [hcoord] using hdec

lemma m5_scaledNormSq_nonneg {f : 𝔼 → ℝ} {B : Set 𝔼} {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ scaledNormSq f B ρ := by
  unfold scaledNormSq
  exact mul_nonneg (inv_nonneg.mpr (pow_pos hρ d).le)
    (integral_nonneg fun x => sq_nonneg (f x))

lemma m5_sqrt_rpow_even {x : ℝ} (hx : 0 ≤ x) (μ : ℝ) :
    Real.sqrt (x ^ (2 * (2 + μ))) = x ^ (2 + μ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring

lemma m5_holder_rpow_algebra {x R μ Ce Csq N : ℝ} (hR : 0 < R) (hx : 0 ≤ x) :
    Ce * (Csq * (2 / R) ^ (2 + μ) * N) * x ^ μ =
      (Ce * Csq * (2 : ℝ) ^ (2 + μ)) * (x / R) ^ μ * R⁻¹ ^ 2 * N := by
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hR
  have h2 : (2 / R : ℝ) = 2 * R⁻¹ := by ring
  rw [h2, Real.mul_rpow (by norm_num) (le_of_lt hRinv)]
  rw [Real.rpow_add hRinv]
  have hsq : (R⁻¹ : ℝ) ^ (2 : ℝ) = R⁻¹ ^ 2 := by
    rw [Real.rpow_two]
  rw [hsq, Real.div_rpow hx hR.le, Real.inv_rpow hR.le]
  field_simp [hR.ne']

lemma m5_norm_single_inr {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (i : ι) :
    ‖(EuclideanSpace.single (Sum.inr i : RealConeIndex κ ι) (1 : ℝ) :
        RealConeModel κ ι)‖ = 1 := by
  simpa using PiLp.norm_single (p := 2) (β := fun _ : RealConeIndex κ ι => ℝ)
    (Sum.inr i : RealConeIndex κ ι) (1 : ℝ)

set_option maxHeartbeats 2000000 in
lemma m5_harmonic_core_empty [IsEmpty κ] [NeZero d]
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) :
    ∃ C c : ℝ, 0 < c ∧
      ∀ (p : RealConeModel κ ι) (R : ℝ)
        (h : L2Pair volume (Metric.ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
        0 < R → (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
        |U p| ≤ C * Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ)
            (Metric.ball (coordIso e p) R) R) ∧
        ‖fderiv ℝ U p‖ ≤ C * R⁻¹ * Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ)
            (Metric.ball (coordIso e p) R) R) ∧
        (∀ D : D2Op β ι, |D.eval U p| ≤ C * R⁻¹ ^ 2 * Real.sqrt
            (scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R)) ∧
        (∀ D : D2Op β ι, ∃ τ : ℝ,
          |τ| ≤ C * R⁻¹ ^ 2 * Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ)
            (Metric.ball (coordIso e p) R) R) ∧
          ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R →
            |D.eval U y - τ| ≤ C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
              Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ)
                (Metric.ball (coordIso e p) R) R)) ∧
        ∀ i : ι, ∃ τ : ℝ,
          |τ| ≤ C * R⁻¹ * Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ)
            (Metric.ball (coordIso e p) R) R) ∧
          ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R →
            |fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
              C * (‖y - p‖ / R) ^ μ * R⁻¹ *
                Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ)
                  (Metric.ball (coordIso e p) R) R) := by
  classical
  obtain ⟨Cpoly, hCpoly, hpoly⟩ :=
    m5_explicitH2_scaled_bounds_empty (κ := κ) (ι := ι) (d := d) β e
  let Cexp : ℝ := Classical.choose (contDiffOn_of_expansion (d := d) hμ0)
  have hCexp : ∀ (Ω : Set 𝔼) (u a : 𝔼 → ℝ) (L : 𝔼 → 𝔼 →L[ℝ] ℝ)
      (Q : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) (A r₀ : ℝ), IsOpen Ω → 0 < r₀ → 0 ≤ A →
      (∀ y v w, Q y v w = Q y w v) →
      (∀ y ∈ Ω, MemLp u 2 (volume.restrict (Metric.ball y r₀))) →
      (∀ y ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        Real.sqrt (scaledNormSq (fun x => u x - (a y + L y (x - y) + Q y (x - y) (x - y) / 2))
          (Metric.ball y r) r) ≤ A * r ^ (2 + μ)) →
      u =ᵐ[volume.restrict Ω] a ∧
        (∀ y ∈ Ω, HasFDerivAt a (L y) y ∧ HasFDerivAt L (Q y) y) ∧
        ∀ y ∈ Ω, ∀ y' ∈ Ω, ‖y - y'‖ ≤ r₀ / 2 → ‖Q y - Q y'‖ ≤ Cexp * A * ‖y - y'‖ ^ μ :=
    Classical.choose_spec (contDiffOn_of_expansion (d := d) hμ0)
  let Csq : ℝ := Real.sqrt ((2 : ℝ) ^ d)
  have hCsq_nonneg : 0 ≤ Csq := Real.sqrt_nonneg _
  let C1 : ℝ := Cpoly * Csq
  have hC1_nonneg : 0 ≤ C1 := mul_nonneg hCpoly hCsq_nonneg
  let CL : ℝ := 2 * C1
  have hCL_nonneg : 0 ≤ CL := by dsimp [CL]; positivity
  let CQ : ℝ := 4 * C1
  have hCQ_nonneg : 0 ≤ CQ := by dsimp [CQ]; positivity
  let Ce : ℝ := max Cexp 0
  have hCe_nonneg : 0 ≤ Ce := le_max_right _ _
  have hCexp_le : Cexp ≤ Ce := le_max_left _ _
  let CH : ℝ := Ce * Csq * (2 : ℝ) ^ (2 + μ)
  have hCH_nonneg : 0 ≤ CH := by
    dsimp [CH]
    exact mul_nonneg (mul_nonneg hCe_nonneg hCsq_nonneg) (Real.rpow_nonneg (by norm_num) _)
  let C : ℝ := C1 + CL + CQ + CH
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]; linarith
  have hC1_le_C : C1 ≤ C := by dsimp [C]; linarith
  have hCL_le_C : CL ≤ C := by dsimp [C]; linarith
  have hCQ_le_C : CQ ≤ C := by dsimp [C]; linarith
  have hCH_le_C : CH ≤ C := by dsimp [C]; linarith
  refine ⟨C, 1 / 8, by norm_num, ?_⟩
  intro p R h U hR hh hUrep
  let z0 : 𝔼 := coordIso e p
  let r0 : ℝ := R / 2
  let Ω : Set 𝔼 := Metric.ball z0 r0
  let N_R : ℝ := Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball z0 R) R)
  have hNR_nonneg : 0 ≤ N_R := Real.sqrt_nonneg _
  have hr0_pos : 0 < r0 := by dsimp [r0]; positivity
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hz0_mem_Ω : z0 ∈ Ω := by
    dsimp [Ω, r0]
    rw [Metric.mem_ball, dist_self]
    exact half_pos hR
  have hS0_nonneg : 0 ≤ scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball z0 R) R :=
    m5_scaledNormSq_nonneg hR
  have hNR_sq : N_R ^ 2 = scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball z0 R) R := by
    dsimp [N_R]
    exact Real.sq_sqrt hS0_nonneg
  have hΩsub : Ω ⊆ Metric.ball z0 R := by
    intro x hx
    dsimp [Ω, r0] at hx
    exact Metric.ball_subset_ball (by linarith) hx
  have hball_subset : ∀ yE ∈ Ω, Metric.ball yE r0 ⊆ Metric.ball z0 R := by
    intro yE hy x hx
    rw [Metric.mem_ball] at hx hy ⊢
    dsimp [Ω, r0] at hy
    dsimp [r0] at hx
    calc dist x z0 ≤ dist x yE + dist yE z0 := dist_triangle _ _ _
      _ < R / 2 + R / 2 := add_lt_add hx hy
      _ = R := by ring
  have hball_subset_R2 : ∀ yE ∈ Ω, Metric.ball yE r0 ⊆ Metric.ball z0 R := hball_subset
  let Psel : 𝔼 → RealConeModel κ ι → ℝ := fun yE =>
    if hy : yE ∈ Ω then
      Classical.choose (m5_vertex_expansion_restrict (κ := κ) (ι := ι) (d := d) (β := β)
        (e := e) (μ := μ) hd hβ hμ1 hμ hR hh hy)
    else fun _ => 0
  have hPsel_mem : ∀ yE (hy : yE ∈ Ω), Psel yE ∈ explicitH2 (ι := ι) β := by
    intro yE hy
    have h := Classical.choose_spec (m5_vertex_expansion_restrict (κ := κ) (ι := ι) (d := d)
      (β := β) (e := e) (μ := μ) hd hβ hμ1 hμ hR hh hy)
    simpa [Psel, dif_pos hy] using h.1
  have hPsel_bound : ∀ yE (hy : yE ∈ Ω),
      scaledNormSq (fun x : 𝔼 => Psel yE ((coordIso e).symm x))
          (Metric.ball (0 : 𝔼) r0) r0 ≤
        scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball yE r0) r0 := by
    intro yE hy
    have h := Classical.choose_spec (m5_vertex_expansion_restrict (κ := κ) (ι := ι) (d := d)
      (β := β) (e := e) (μ := μ) hd hβ hμ1 hμ hR hh hy)
    simpa [Psel, dif_pos hy, r0] using h.2.1
  have hPsel_decay : ∀ yE (hy : yE ∈ Ω), ∀ r : ℝ, 0 < r → r ≤ r0 →
      scaledNormSq (fun x : 𝔼 => (h.fst : 𝔼 → ℝ) x -
          Psel yE ((coordIso e).symm x - (coordIso e).symm yE))
        (Metric.ball yE r) r ≤
        (r / r0) ^ (2 * (2 + μ)) *
          scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball yE r0) r0 := by
    intro yE hy r hr hrle
    have h := Classical.choose_spec (m5_vertex_expansion_restrict (κ := κ) (ι := ι) (d := d)
      (β := β) (e := e) (μ := μ) hd hβ hμ1 hμ hR hh hy)
    simpa [Psel, dif_pos hy, r0] using h.2.2 r hr hrle
  let q : 𝔼 → 𝔼 → ℝ := fun yE x => Psel yE ((coordIso e).symm x)
  let aFun : 𝔼 → ℝ := fun yE => q yE 0
  let LFun : 𝔼 → 𝔼 →L[ℝ] ℝ := fun yE => fderiv ℝ (q yE) 0
  let QFun : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := fun yE => fderiv ℝ (fderiv ℝ (q yE)) 0
  have hq_taylor : ∀ yE (hy : yE ∈ Ω), ∀ z : 𝔼,
      q yE z = aFun yE + LFun yE z + (1 / 2 : ℝ) * QFun yE z z := by
    intro yE hy z
    obtain ⟨c, l, B, hq⟩ :=
      m5_isQuadPoly_of_mem_explicitH2 (κ := κ) (ι := ι) β e (hPsel_mem yE hy)
    have h := m5_taylor_of_quad hq z
    simpa [q, aFun, LFun, QFun] using h
  have hQ_symm : ∀ yE v w, QFun yE v w = QFun yE w v := by
    intro yE v w
    by_cases hy : yE ∈ Ω
    · obtain ⟨c, l, B, hq⟩ :=
        m5_isQuadPoly_of_mem_explicitH2 (κ := κ) (ι := ι) β e (hPsel_mem yE hy)
      have h := m5_second_fderiv_quad_symm hq v w
      simpa [QFun, q] using h
    · have hq0 : q yE = (fun _ : 𝔼 => (0 : ℝ)) := by
        funext x
        simp [q, Psel, dif_neg hy]
      have h0 : QFun yE = 0 := by
        simp [QFun, hq0]
      rw [h0]
      simp
  let A : ℝ := Csq * (2 / R) ^ (2 + μ) * N_R
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg hCsq_nonneg (Real.rpow_nonneg (div_nonneg (by norm_num) hR.le) _))
      hNR_nonneg
  have hSy_le : ∀ yE ∈ Ω, scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball yE r0) r0 ≤
      (2 : ℝ) ^ d * scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball z0 R) R := by
    intro yE hy
    have hsub := hball_subset yE hy
    have hsc := m5_scaledNormSq_ball_subset (d := d) hr0_pos hR hsub (Lp.memLp h.fst)
    have hratio : R / r0 = 2 := by
      dsimp [r0]
      field_simp [hR.ne']
    simpa [hratio] using hsc
  have hSy_sqrt_le : ∀ yE ∈ Ω,
      Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball yE r0) r0) ≤ Csq * N_R := by
    intro yE hy
    have h1 := Real.sqrt_le_sqrt (hSy_le yE hy)
    have h2 : Real.sqrt ((2 : ℝ) ^ d * scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball z0 R) R) =
        Csq * N_R := by
      rw [Real.sqrt_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d)]
    simpa [h2] using h1
  have hExp : ∀ yE ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ r0 →
      Real.sqrt (scaledNormSq (fun x : 𝔼 => (h.fst : 𝔼 → ℝ) x -
          (aFun yE + LFun yE (x - yE) + ((QFun yE) (x - yE)) (x - yE) / 2))
        (Metric.ball yE r) r) ≤ A * r ^ (2 + μ) := by
    intro yE hy r hr hrle
    have hpt : ∀ x : 𝔼,
        Psel yE ((coordIso e).symm x - (coordIso e).symm yE) =
          aFun yE + LFun yE (x - yE) + ((QFun yE) (x - yE)) (x - yE) / 2 := by
      intro x
      have hz : (coordIso e).symm (x - yE) =
          (coordIso e).symm x - (coordIso e).symm yE := by
        rw [map_sub]
      have ht := hq_taylor yE hy (x - yE)
      rw [← hz]
      have ht' : q yE (x - yE) =
          aFun yE + LFun yE (x - yE) + ((QFun yE) (x - yE)) (x - yE) / 2 := by
        rw [show (1 / 2 : ℝ) * QFun yE (x - yE) (x - yE) =
            ((QFun yE) (x - yE)) (x - yE) / 2 by ring] at ht
        exact ht
      exact ht'
    have hdec := hPsel_decay yE hy r hr hrle
    have hfun_eq : (fun x : 𝔼 => (h.fst : 𝔼 → ℝ) x -
        Psel yE ((coordIso e).symm x - (coordIso e).symm yE)) =
        fun x : 𝔼 => (h.fst : 𝔼 → ℝ) x -
          (aFun yE + LFun yE (x - yE) + ((QFun yE) (x - yE)) (x - yE) / 2) := by
      funext x
      rw [hpt x]
    rw [hfun_eq] at hdec
    have hsqrt_S : Real.sqrt ((r / r0) ^ (2 * (2 + μ)) *
        scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball yE r0) r0) =
        (r / r0) ^ (2 + μ) *
          Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball yE r0) r0) := by
      rw [Real.sqrt_mul (Real.rpow_nonneg (div_nonneg hr.le hr0_pos.le) _)]
      congr 1
      exact m5_sqrt_rpow_even (div_nonneg hr.le hr0_pos.le) μ
    calc Real.sqrt (scaledNormSq (fun x : 𝔼 => (h.fst : 𝔼 → ℝ) x -
          (aFun yE + LFun yE (x - yE) + ((QFun yE) (x - yE)) (x - yE) / 2))
          (Metric.ball yE r) r)
        ≤ Real.sqrt ((r / r0) ^ (2 * (2 + μ)) *
            scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball yE r0) r0) := Real.sqrt_le_sqrt hdec
      _ = (r / r0) ^ (2 + μ) *
            Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball yE r0) r0) := hsqrt_S
      _ ≤ (r / r0) ^ (2 + μ) * (Csq * N_R) := by
          exact mul_le_mul_of_nonneg_left (hSy_sqrt_le yE hy)
            (Real.rpow_nonneg (div_nonneg hr.le hr0_pos.le) _)
      _ = A * r ^ (2 + μ) := by
          have hratio : r / r0 = r * (2 / R) := by
            dsimp [r0]
            field_simp [hR.ne']
          rw [hratio, Real.mul_rpow hr.le (div_nonneg (by norm_num) hR.le)]
          dsimp [A]
          ring
  have hMemLp : ∀ yE ∈ Ω, MemLp (h.fst : 𝔼 → ℝ) 2
      (volume.restrict (Metric.ball yE r0)) := by
    intro yE hy
    exact memLp_restrict_of_subset (hball_subset yE hy) h.fst
  obtain ⟨hae_exp, hder_exp, hholder_exp⟩ :=
    hCexp Ω (h.fst : 𝔼 → ℝ) aFun LFun QFun A r0 hΩ_open hr0_pos hA_nonneg
      (fun y v w => hQ_symm y v w) hMemLp hExp
  have hUcd : ContDiffOn ℝ 2 U ((coordIso e) ⁻¹' Metric.ball z0 R) := by
    have h := hUrep.contDiffOn
    simpa [m5_regularModel_empty, z0] using h
  have hUat : ∀ y : RealConeModel κ ι, (coordIso e) y ∈ Metric.ball z0 R →
      ContDiffAt ℝ 2 U y := by
    intro y hy
    have hs : (coordIso e) ⁻¹' Metric.ball z0 R ∈ 𝓝 y :=
      (coordIso e).continuous.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hy)
    exact hUcd.contDiffAt hs
  have hUE_cont : ContinuousOn (fun x : 𝔼 => U ((coordIso e).symm x)) Ω := by
    have hmaps : MapsTo ((coordIso e).symm) Ω ((coordIso e) ⁻¹' Metric.ball z0 R) := by
      intro x hx
      rw [Set.mem_preimage]
      have hxR : x ∈ Metric.ball z0 R := hΩsub hx
      simpa [z0] using hxR
    exact hUcd.continuousOn.comp ((coordIso e).symm.continuous.continuousOn) hmaps
  have ha_cont : ContinuousOn aFun Ω := by
    intro x hx
    exact (hder_exp x hx).1.differentiableAt.continuousAt.continuousWithinAt
  have hae_Ω : (fun x : 𝔼 => U ((coordIso e).symm x)) =ᵐ[volume.restrict Ω] aFun := by
    have h1 : (fun x : 𝔼 => U ((coordIso e).symm x)) =ᵐ[volume.restrict Ω]
        (h.fst : 𝔼 → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset hΩsub hUrep.ae_eq.symm
    filter_upwards [h1, hae_exp] with x hx1 hx2
    exact hx1.trans hx2
  have haeq_on : EqOn (fun x : 𝔼 => U ((coordIso e).symm x)) aFun Ω :=
    Measure.eqOn_open_of_ae_eq hae_Ω hΩ_open hUE_cont ha_cont
  have hU_event : ∀ yE (hy : yE ∈ Ω),
      U =ᶠ[𝓝 ((coordIso e).symm yE)]
        (fun z : RealConeModel κ ι => aFun ((coordIso e) z)) := by
    intro yE hy
    have hmem : (coordIso e).symm yE ∈ (coordIso e) ⁻¹' Ω := by
      rw [Set.mem_preimage]
      simpa using hy
    have hopen_pre : IsOpen ((coordIso e) ⁻¹' Ω) :=
      hΩ_open.preimage (coordIso e).continuous
    filter_upwards [hopen_pre.mem_nhds hmem] with z hz
    have hzΩ : (coordIso e) z ∈ Ω := by simpa using hz
    have h := haeq_on hzΩ
    simpa using h
  have hderU_clm : ∀ yE (hy : yE ∈ Ω),
      fderiv ℝ U ((coordIso e).symm yE) =
        (LFun yE).comp
          (((coordIso e).toContinuousLinearEquiv : RealConeModel κ ι →L[ℝ] 𝔼)) := by
    intro yE hy
    have hdiff : DifferentiableAt ℝ aFun ((coordIso e) ((coordIso e).symm yE)) := by
      simpa using (hder_exp yE hy).1.differentiableAt
    have hcomp := m5_fderiv_comp_clm_apply aFun
      (((coordIso e).toContinuousLinearEquiv : RealConeModel κ ι →L[ℝ] 𝔼))
      (x := (coordIso e).symm yE) hdiff
    have hcomp' : fderiv ℝ (fun z : RealConeModel κ ι => aFun ((coordIso e) z))
        ((coordIso e).symm yE) =
        (fderiv ℝ aFun ((coordIso e) ((coordIso e).symm yE))).comp
          (((coordIso e).toContinuousLinearEquiv : RealConeModel κ ι →L[ℝ] 𝔼)) := by
      simpa [LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hcomp
    have hev : fderiv ℝ U ((coordIso e).symm yE) =
        fderiv ℝ (fun z : RealConeModel κ ι => aFun ((coordIso e) z))
          ((coordIso e).symm yE) :=
      Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hU_event yE hy)
    rw [hev, hcomp']
    simp [(hder_exp yE hy).1.fderiv]
  have hderU : ∀ yE (hy : yE ∈ Ω), ∀ v : RealConeModel κ ι,
      fderiv ℝ U ((coordIso e).symm yE) v = LFun yE ((coordIso e) v) := by
    intro yE hy v
    have h := congrArg (fun T : RealConeModel κ ι →L[ℝ] ℝ => T v) (hderU_clm yE hy)
    simpa [ContinuousLinearMap.comp_apply] using h
  have h2U : ∀ yE (hy : yE ∈ Ω), ∀ v w : RealConeModel κ ι,
      fderiv ℝ (fderiv ℝ U) ((coordIso e).symm yE) v w =
        QFun yE ((coordIso e) v) ((coordIso e) w) := by
    intro yE hy v w
    let Aiso : RealConeModel κ ι →L[ℝ] 𝔼 :=
      ((coordIso e).toContinuousLinearEquiv : RealConeModel κ ι →L[ℝ] 𝔼)
    have hA_apply : Aiso ((coordIso e).symm yE) = yE := by simp [Aiso]
    have hev : ∀ᶠ z in 𝓝 ((coordIso e).symm yE),
        DifferentiableAt ℝ aFun (Aiso z) := by
      have hopen_pre : IsOpen ((coordIso e) ⁻¹' Ω) :=
        hΩ_open.preimage (coordIso e).continuous
      have hmem : (coordIso e).symm yE ∈ (coordIso e) ⁻¹' Ω := by
        rw [Set.mem_preimage]
        simpa using hy
      filter_upwards [hopen_pre.mem_nhds hmem] with z hz
      have hzΩ : (coordIso e) z ∈ Ω := by simpa using hz
      exact (hder_exp ((coordIso e) z) hzΩ).1.differentiableAt
    have hLeq : LFun =ᶠ[𝓝 yE] fderiv ℝ aFun := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact (hder_exp z hz).1.fderiv.symm
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ aFun) yE :=
      (hder_exp yE hy).2.differentiableAt.congr_of_eventuallyEq hLeq.symm
    have hQeq : fderiv ℝ (fderiv ℝ aFun) yE = QFun yE := by
      rw [← hLeq.fderiv_eq]
      exact (hder_exp yE hy).2.fderiv
    have hfd_diffA : DifferentiableAt ℝ (fderiv ℝ aFun) (Aiso ((coordIso e).symm yE)) := by
      rwa [hA_apply]
    have h2 := m5_second_fderiv_comp_clm_apply aFun Aiso
      (x := (coordIso e).symm yE) hev hfd_diffA v w
    have h2' : fderiv ℝ (fderiv ℝ (fun z : RealConeModel κ ι => aFun ((coordIso e) z)))
        ((coordIso e).symm yE) v w =
        fderiv ℝ (fderiv ℝ aFun) yE ((coordIso e) v) ((coordIso e) w) := by
      simpa [Aiso, hA_apply] using h2
    have hU2 : fderiv ℝ (fderiv ℝ U) ((coordIso e).symm yE) =
        fderiv ℝ (fderiv ℝ (fun z : RealConeModel κ ι => aFun ((coordIso e) z)))
          ((coordIso e).symm yE) :=
      Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) ((hU_event yE hy).fderiv)
    rw [hU2, h2', hQeq]
  have hr0inv : r0⁻¹ = 2 * R⁻¹ := by
    dsimp [r0]
    field_simp [hR.ne']
  have hr0inv_sq : r0⁻¹ ^ 2 = 4 * R⁻¹ ^ 2 := by
    rw [hr0inv]
    ring
  have hcoef_bounds : ∀ yE (hy : yE ∈ Ω),
      |aFun yE| ≤ C1 * N_R ∧
      ‖LFun yE‖ ≤ CL * R⁻¹ * N_R ∧
      ‖QFun yE‖ ≤ CQ * R⁻¹ ^ 2 * N_R := by
    intro yE hy
    obtain ⟨hb0, hb1, hb2⟩ := hpoly (Psel yE) (hPsel_mem yE hy) r0 hr0_pos
    have hSP_le : scaledNormSq (fun x : 𝔼 => Psel yE ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) r0) r0 ≤
        (2 : ℝ) ^ d * scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball z0 R) R :=
      le_trans (hPsel_bound yE hy) (hSy_le yE hy)
    have hSP_sqrt_le : Real.sqrt (scaledNormSq (fun x : 𝔼 => Psel yE ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) r0) r0) ≤ Csq * N_R := by
      have h1 := Real.sqrt_le_sqrt hSP_le
      have h2 : Real.sqrt ((2 : ℝ) ^ d * scaledNormSq (h.fst : 𝔼 → ℝ)
          (Metric.ball z0 R) R) = Csq * N_R := by
        rw [Real.sqrt_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d)]
      simpa [h2] using h1
    have ha0 : aFun yE = Psel yE 0 := by
      simp [aFun, q]
    refine ⟨?_, ?_, ?_⟩
    · rw [ha0]
      calc |Psel yE 0| ≤ Cpoly * Real.sqrt (scaledNormSq
            (fun x : 𝔼 => Psel yE ((coordIso e).symm x)) (Metric.ball (0 : 𝔼) r0) r0) := hb0
        _ ≤ Cpoly * (Csq * N_R) := mul_le_mul_of_nonneg_left hSP_sqrt_le hCpoly
        _ = C1 * N_R := by dsimp [C1]; ring
    · calc ‖LFun yE‖ ≤ Cpoly * r0⁻¹ * Real.sqrt (scaledNormSq
            (fun x : 𝔼 => Psel yE ((coordIso e).symm x)) (Metric.ball (0 : 𝔼) r0) r0) := hb1
        _ ≤ Cpoly * r0⁻¹ * (Csq * N_R) := by
            exact mul_le_mul_of_nonneg_left hSP_sqrt_le (mul_nonneg hCpoly (inv_nonneg.mpr hr0_pos.le))
        _ = C1 * r0⁻¹ * N_R := by dsimp [C1]; ring
        _ = CL * R⁻¹ * N_R := by
            rw [hr0inv]
            dsimp [CL, C1]
            ring
    · calc ‖QFun yE‖ ≤ Cpoly * r0⁻¹ ^ 2 * Real.sqrt (scaledNormSq
            (fun x : 𝔼 => Psel yE ((coordIso e).symm x)) (Metric.ball (0 : 𝔼) r0) r0) := hb2
        _ ≤ Cpoly * r0⁻¹ ^ 2 * (Csq * N_R) := by
            exact mul_le_mul_of_nonneg_left hSP_sqrt_le
              (mul_nonneg hCpoly (sq_nonneg _))
        _ = C1 * r0⁻¹ ^ 2 * N_R := by dsimp [C1]; ring
        _ = CQ * R⁻¹ ^ 2 * N_R := by
            rw [hr0inv_sq]
            dsimp [CQ, C1]
            ring
  have hUp_eq : U p = aFun z0 := by
    have h := haeq_on hz0_mem_Ω
    have hps : (coordIso e).symm z0 = p := by simp [z0]
    simpa [hps] using h
  have hLiso_le : ‖((coordIso e).toContinuousLinearEquiv : RealConeModel κ ι →L[ℝ] 𝔼)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    exact le_of_eq ((coordIso e).norm_map v)
  have hfderiv_op_bound : ‖fderiv ℝ U p‖ ≤ CL * R⁻¹ * N_R := by
    have hps : (coordIso e).symm z0 = p := by simp [z0]
    have hclm := hderU_clm z0 hz0_mem_Ω
    rw [hps] at hclm
    rw [hclm]
    have hcomp_le := ContinuousLinearMap.opNorm_comp_le
      (f := (((coordIso e).toContinuousLinearEquiv : RealConeModel κ ι →L[ℝ] 𝔼)))
      (h := LFun z0)
    calc ‖(LFun z0).comp (((coordIso e).toContinuousLinearEquiv : RealConeModel κ ι →L[ℝ] 𝔼))‖
        ≤ ‖LFun z0‖ * ‖(((coordIso e).toContinuousLinearEquiv : RealConeModel κ ι →L[ℝ] 𝔼))‖ := hcomp_le
      _ ≤ ‖LFun z0‖ * 1 := mul_le_mul_of_nonneg_left hLiso_le (norm_nonneg _)
      _ = ‖LFun z0‖ := mul_one _
      _ ≤ CL * R⁻¹ * N_R := (hcoef_bounds z0 hz0_mem_Ω).2.1
  have hUatp : ContDiffAt ℝ 2 U p := by
    apply hUat p
    rw [Metric.mem_ball, dist_self]
    exact hR
  have hDp_bound : ∀ D : D2Op β ι, |D.eval U p| ≤ CQ * R⁻¹ ^ 2 * N_R := by
    intro D
    cases D with
    | ss i j =>
        have hval : (D2Op.ss i j : D2Op β ι).eval U p =
            QFun z0 ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1))
              ((coordIso e) (EuclideanSpace.single (Sum.inr j) 1)) := by
          rw [m5_D2Op_ss_eval_empty (β := β) U p hUatp i j]
          have h2 := h2U z0 hz0_mem_Ω (EuclideanSpace.single (Sum.inr i) 1)
            (EuclideanSpace.single (Sum.inr j) 1)
          have hps : (coordIso e).symm z0 = p := by simp [z0]
          rw [hps] at h2
          exact h2
        rw [hval]
        have hvi : ‖((coordIso e) (EuclideanSpace.single (Sum.inr i) 1) : 𝔼)‖ = 1 := by
          rw [(coordIso e).norm_map]
          exact m5_norm_single_inr i
        have hvj : ‖((coordIso e) (EuclideanSpace.single (Sum.inr j) 1) : 𝔼)‖ = 1 := by
          rw [(coordIso e).norm_map]
          exact m5_norm_single_inr j
        calc |QFun z0 ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1))
              ((coordIso e) (EuclideanSpace.single (Sum.inr j) 1))|
            ≤ ‖(QFun z0) ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1))‖ *
                ‖((coordIso e) (EuclideanSpace.single (Sum.inr j) 1) : 𝔼)‖ :=
              (QFun z0 ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1))).le_opNorm _
          _ ≤ ‖QFun z0‖ *
                ‖((coordIso e) (EuclideanSpace.single (Sum.inr i) 1) : 𝔼)‖ *
                ‖((coordIso e) (EuclideanSpace.single (Sum.inr j) 1) : 𝔼)‖ := by
              have hle := (QFun z0).le_opNorm
                ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1))
              exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ = ‖QFun z0‖ := by rw [hvi, hvj]; ring
          _ ≤ CQ * R⁻¹ ^ 2 * N_R := (hcoef_bounds z0 hz0_mem_Ω).2.2
    | rs a i => exact (IsEmpty.false a).elim
    | θs a i => exact (IsEmpty.false a).elim
    | rr a b hab => exact (IsEmpty.false a).elim
    | θθ a b hab => exact (IsEmpty.false a).elim
    | rθ a b hab => exact (IsEmpty.false a).elim
    | lap a => exact (IsEmpty.false a).elim
    | rrPure a hlt => exact (IsEmpty.false a).elim
    | θθPure a hlt => exact (IsEmpty.false a).elim
    | rθPure a hlt => exact (IsEmpty.false a).elim
  have hQ_bound_onΩ : ∀ z ∈ Ω, ‖QFun z‖ ≤ CQ * R⁻¹ ^ 2 * N_R := by
    intro z hz
    exact (hcoef_bounds z hz).2.2
  have hD_holder : ∀ D : D2Op β ι, ∃ τ : ℝ,
      |τ| ≤ C * R⁻¹ ^ 2 * N_R ∧
      ∀ y ∈ regularModel κ ι, ‖y - p‖ < (1 / 8 : ℝ) * R →
        |D.eval U y - τ| ≤ C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N_R := by
    intro D
    cases D with
    | ss i j =>
        refine ⟨(D2Op.ss i j : D2Op β ι).eval U p, ?_, ?_⟩
        · have h := hDp_bound (D2Op.ss i j)
          have hfac : 0 ≤ R⁻¹ ^ 2 * N_R := mul_nonneg (sq_nonneg _) hNR_nonneg
          calc |(D2Op.ss i j : D2Op β ι).eval U p| ≤ CQ * R⁻¹ ^ 2 * N_R := h
            _ ≤ C * R⁻¹ ^ 2 * N_R := by
                have := mul_le_mul_of_nonneg_right hCQ_le_C hfac
                simpa [mul_assoc] using this
        · intro y hyreg hdist
          let yE : 𝔼 := (coordIso e) y
          have hdist_x : ‖y - p‖ < R / 8 := by
            calc ‖y - p‖ < (1 / 8 : ℝ) * R := hdist
              _ = R / 8 := by ring
          have hyE_Ω : yE ∈ Ω := by
            dsimp [Ω]
            rw [Metric.mem_ball]
            have hdistE0 : dist yE z0 = ‖y - p‖ := by
              dsimp [yE, z0]
              rw [dist_eq_norm, ← map_sub]
              exact (coordIso e).norm_map (y - p)
            rw [hdistE0]
            dsimp [r0]
            linarith
          have hdistE : ‖yE - z0‖ = ‖y - p‖ := by
            dsimp [yE, z0]
            rw [← map_sub]
            exact (coordIso e).norm_map (y - p)
          have hdist_le_r02 : ‖yE - z0‖ ≤ r0 / 2 := by
            rw [hdistE]
            dsimp [r0]
            linarith
          have hUaty : ContDiffAt ℝ 2 U y := by
            apply hUat y
            have hymem : yE ∈ Metric.ball z0 (R / 2) := by
              dsimp [Ω, r0] at hyE_Ω
              exact hyE_Ω
            exact Metric.ball_subset_ball (by dsimp [r0]; linarith) hyE_Ω
          have hval_y : (D2Op.ss i j : D2Op β ι).eval U y =
              QFun yE ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1))
                ((coordIso e) (EuclideanSpace.single (Sum.inr j) 1)) := by
            rw [m5_D2Op_ss_eval_empty (β := β) U y hUaty i j]
            have h2 := h2U yE hyE_Ω (EuclideanSpace.single (Sum.inr i) 1)
              (EuclideanSpace.single (Sum.inr j) 1)
            have hys : (coordIso e).symm yE = y := by simp [yE]
            rw [hys] at h2
            exact h2
          have hval_p : (D2Op.ss i j : D2Op β ι).eval U p =
              QFun z0 ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1))
                ((coordIso e) (EuclideanSpace.single (Sum.inr j) 1)) := by
            rw [m5_D2Op_ss_eval_empty (β := β) U p hUatp i j]
            have h2 := h2U z0 hz0_mem_Ω (EuclideanSpace.single (Sum.inr i) 1)
              (EuclideanSpace.single (Sum.inr j) 1)
            have hps : (coordIso e).symm z0 = p := by simp [z0]
            rw [hps] at h2
            exact h2
          have hvi : ‖((coordIso e) (EuclideanSpace.single (Sum.inr i) 1) : 𝔼)‖ = 1 := by
            rw [(coordIso e).norm_map]; exact m5_norm_single_inr i
          have hvj : ‖((coordIso e) (EuclideanSpace.single (Sum.inr j) 1) : 𝔼)‖ = 1 := by
            rw [(coordIso e).norm_map]; exact m5_norm_single_inr j
          have hQdiff_eval : |(D2Op.ss i j : D2Op β ι).eval U y -
              (D2Op.ss i j : D2Op β ι).eval U p| ≤ ‖QFun yE - QFun z0‖ := by
            rw [hval_y, hval_p]
            have hsub : ((QFun yE - QFun z0)
                ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1)))
                ((coordIso e) (EuclideanSpace.single (Sum.inr j) 1)) =
                QFun yE ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1))
                  ((coordIso e) (EuclideanSpace.single (Sum.inr j) 1)) -
                QFun z0 ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1))
                  ((coordIso e) (EuclideanSpace.single (Sum.inr j) 1)) := by
              simp [ContinuousLinearMap.sub_apply]
            rw [← hsub]
            calc |((QFun yE - QFun z0)
                  ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1)))
                  ((coordIso e) (EuclideanSpace.single (Sum.inr j) 1))|
                ≤ ‖((QFun yE - QFun z0)
                    ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1)))‖ *
                    ‖((coordIso e) (EuclideanSpace.single (Sum.inr j) 1) : 𝔼)‖ :=
                  (((QFun yE - QFun z0)
                    ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1)))).le_opNorm _
              _ ≤ ‖QFun yE - QFun z0‖ *
                    ‖((coordIso e) (EuclideanSpace.single (Sum.inr i) 1) : 𝔼)‖ *
                    ‖((coordIso e) (EuclideanSpace.single (Sum.inr j) 1) : 𝔼)‖ := by
                  exact mul_le_mul_of_nonneg_right
                    ((QFun yE - QFun z0).le_opNorm
                      ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1)))
                    (norm_nonneg _)
              _ = ‖QFun yE - QFun z0‖ := by rw [hvi, hvj]; ring
          have hholder := hholder_exp yE hyE_Ω z0 hz0_mem_Ω hdist_le_r02
          have h1 : ‖QFun yE - QFun z0‖ ≤ Ce * A * ‖y - p‖ ^ μ := by
            have hpow : 0 ≤ ‖yE - z0‖ ^ μ := Real.rpow_nonneg (norm_nonneg _) _
            calc ‖QFun yE - QFun z0‖ ≤ Cexp * A * ‖yE - z0‖ ^ μ := hholder
              _ ≤ Ce * A * ‖yE - z0‖ ^ μ := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hCexp_le hA_nonneg) hpow
              _ = Ce * A * ‖y - p‖ ^ μ := by rw [hdistE]
          have halg := m5_holder_rpow_algebra (μ := μ) (Ce := Ce) (Csq := Csq) (N := N_R)
            (x := ‖y - p‖) hR (norm_nonneg _)
          have h2 : Ce * A * ‖y - p‖ ^ μ ≤
              CH * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N_R := by
            dsimp [A, CH]
            exact le_of_eq halg
          have hfac : 0 ≤ (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N_R := by
            refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hR.le) _)
              (sq_nonneg _)) hNR_nonneg
          have h3 : CH * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N_R ≤
              C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N_R := by
            have hle := mul_le_mul_of_nonneg_right hCH_le_C hfac
            simpa [mul_assoc] using hle
          calc |(D2Op.ss i j : D2Op β ι).eval U y -
                (D2Op.ss i j : D2Op β ι).eval U p|
              ≤ ‖QFun yE - QFun z0‖ := hQdiff_eval
            _ ≤ Ce * A * ‖y - p‖ ^ μ := h1
            _ ≤ CH * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N_R := h2
            _ ≤ C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * N_R := h3
    | rs a i => exact (IsEmpty.false a).elim
    | θs a i => exact (IsEmpty.false a).elim
    | rr a b hab => exact (IsEmpty.false a).elim
    | θθ a b hab => exact (IsEmpty.false a).elim
    | rθ a b hab => exact (IsEmpty.false a).elim
    | lap a => exact (IsEmpty.false a).elim
    | rrPure a hlt => exact (IsEmpty.false a).elim
    | θθPure a hlt => exact (IsEmpty.false a).elim
    | rθPure a hlt => exact (IsEmpty.false a).elim
  have hholder_i : ∀ i : ι, ∃ τ : ℝ,
      |τ| ≤ C * R⁻¹ * N_R ∧
      ∀ y ∈ regularModel κ ι, ‖y - p‖ < (1 / 8 : ℝ) * R →
        |fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
          C * (‖y - p‖ / R) ^ μ * R⁻¹ * N_R := by
    intro i
    refine ⟨fderiv ℝ U p (EuclideanSpace.single (Sum.inr i) 1), ?_, ?_⟩
    · have hle := (fderiv ℝ U p).le_opNorm (EuclideanSpace.single (Sum.inr i) 1)
      have hvi : ‖(EuclideanSpace.single (Sum.inr i) (1 : ℝ) : RealConeModel κ ι)‖ = 1 :=
        m5_norm_single_inr i
      calc |fderiv ℝ U p (EuclideanSpace.single (Sum.inr i) 1)|
          ≤ ‖fderiv ℝ U p‖ * ‖(EuclideanSpace.single (Sum.inr i) (1 : ℝ) :
              RealConeModel κ ι)‖ := hle
        _ = ‖fderiv ℝ U p‖ := by rw [hvi, mul_one]
        _ ≤ CL * R⁻¹ * N_R := hfderiv_op_bound
        _ ≤ C * R⁻¹ * N_R := by
            have hfac : 0 ≤ R⁻¹ * N_R := mul_nonneg (inv_nonneg.mpr hR.le) hNR_nonneg
            have := mul_le_mul_of_nonneg_right hCL_le_C hfac
            simpa [mul_assoc] using this
    · intro y hyreg hdist
      let yE : 𝔼 := (coordIso e) y
      have hdist_x : ‖y - p‖ < R / 8 := by
        calc ‖y - p‖ < (1 / 8 : ℝ) * R := hdist
          _ = R / 8 := by ring
      have hyE_Ω : yE ∈ Ω := by
        dsimp [Ω]
        rw [Metric.mem_ball]
        have hdistE0 : dist yE z0 = ‖y - p‖ := by
          dsimp [yE, z0]
          rw [dist_eq_norm, ← map_sub]
          exact (coordIso e).norm_map (y - p)
        rw [hdistE0]
        dsimp [r0]
        linarith
      have hdistE : ‖yE - z0‖ = ‖y - p‖ := by
        dsimp [yE, z0]
        rw [← map_sub]
        exact (coordIso e).norm_map (y - p)
      have hys : (coordIso e).symm yE = y := by simp [yE]
      have hps : (coordIso e).symm z0 = p := by simp [z0]
      have hdiff_expr : fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) -
          fderiv ℝ U p (EuclideanSpace.single (Sum.inr i) 1) =
          (LFun yE - LFun z0) ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1)) := by
        rw [← hys] at *
        have h1 := hderU yE hyE_Ω (EuclideanSpace.single (Sum.inr i) 1)
        have h0 := hderU z0 hz0_mem_Ω (EuclideanSpace.single (Sum.inr i) 1)
        rw [hps] at h0
        rw [h1, h0]
        simp [ContinuousLinearMap.sub_apply]
      have hL_lip : ‖LFun yE - LFun z0‖ ≤
          (CQ * R⁻¹ ^ 2 * N_R) * ‖yE - z0‖ := by
        have hconv : Convex ℝ Ω := convex_ball z0 r0
        have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (s := Ω) (f := LFun) (f' := QFun)
          (C := CQ * R⁻¹ ^ 2 * N_R)
          (fun z hz => (hder_exp z hz).2.hasFDerivWithinAt)
          (fun z hz => hQ_bound_onΩ z hz) hconv hz0_mem_Ω hyE_Ω
        simpa [sub_eq_add_neg] using h
      have hvi' : ‖((coordIso e) (EuclideanSpace.single (Sum.inr i) 1) : 𝔼)‖ = 1 := by
        rw [(coordIso e).norm_map]; exact m5_norm_single_inr i
      have hx_le : ‖y - p‖ ≤ R * (‖y - p‖ / R) ^ μ := by
        have hxdiv_nonneg : 0 ≤ ‖y - p‖ / R := div_nonneg (norm_nonneg _) hR.le
        have hxdiv_le1 : ‖y - p‖ / R ≤ 1 := by
          rw [div_le_one hR]
          calc ‖y - p‖ ≤ R / 8 := le_of_lt hdist_x
            _ ≤ R := by linarith
        have hpow := Real.rpow_le_rpow_of_exponent_ge' hxdiv_nonneg hxdiv_le1 hμ0.le hμ1
        have hxeq : ‖y - p‖ = R * (‖y - p‖ / R) := by
          field_simp [hR.ne']
        calc ‖y - p‖ = R * (‖y - p‖ / R) := hxeq
          _ = R * (‖y - p‖ / R) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ ≤ R * (‖y - p‖ / R) ^ μ := mul_le_mul_of_nonneg_left hpow hR.le
      have hM_nonneg : 0 ≤ CQ * R⁻¹ ^ 2 * N_R :=
        mul_nonneg (mul_nonneg hCQ_nonneg (sq_nonneg _)) hNR_nonneg
      rw [hdiff_expr]
      calc |(LFun yE - LFun z0) ((coordIso e) (EuclideanSpace.single (Sum.inr i) 1))|
          ≤ ‖LFun yE - LFun z0‖ *
              ‖((coordIso e) (EuclideanSpace.single (Sum.inr i) 1) : 𝔼)‖ :=
            (LFun yE - LFun z0).le_opNorm _
        _ = ‖LFun yE - LFun z0‖ := by rw [hvi', mul_one]
        _ ≤ (CQ * R⁻¹ ^ 2 * N_R) * ‖yE - z0‖ := hL_lip
        _ = (CQ * R⁻¹ ^ 2 * N_R) * ‖y - p‖ := by rw [hdistE]
        _ ≤ (CQ * R⁻¹ ^ 2 * N_R) * (R * (‖y - p‖ / R) ^ μ) :=
            mul_le_mul_of_nonneg_left hx_le hM_nonneg
        _ = (CQ * R⁻¹) * N_R * (‖y - p‖ / R) ^ μ := by
            field_simp [hR.ne']
        _ = CQ * (‖y - p‖ / R) ^ μ * R⁻¹ * N_R := by ring
        _ ≤ C * (‖y - p‖ / R) ^ μ * R⁻¹ * N_R := by
            have hfac : 0 ≤ (‖y - p‖ / R) ^ μ * R⁻¹ * N_R := by
              refine mul_nonneg (mul_nonneg
                (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hR.le) _)
                (inv_nonneg.mpr hR.le)) hNR_nonneg
            have := mul_le_mul_of_nonneg_right hCQ_le_C hfac
            simpa [mul_assoc] using this
  refine ⟨?_, ?_, ?_, hD_holder, hholder_i⟩
  · rw [hUp_eq]
    calc |aFun z0| ≤ C1 * N_R := (hcoef_bounds z0 hz0_mem_Ω).1
      _ ≤ C * N_R := mul_le_mul_of_nonneg_right hC1_le_C hNR_nonneg
  · calc ‖fderiv ℝ U p‖ ≤ CL * R⁻¹ * N_R := hfderiv_op_bound
      _ ≤ C * R⁻¹ * N_R := by
          have hfac : 0 ≤ R⁻¹ * N_R :=
            mul_nonneg (inv_nonneg.mpr hR.le) hNR_nonneg
          have := mul_le_mul_of_nonneg_right hCL_le_C hfac
          simpa [mul_assoc] using this
  · intro D
    calc |D.eval U p| ≤ CQ * R⁻¹ ^ 2 * N_R := hDp_bound D
      _ ≤ C * R⁻¹ ^ 2 * N_R := by
          have hfac : 0 ≤ R⁻¹ ^ 2 * N_R := mul_nonneg (sq_nonneg _) hNR_nonneg
          have := mul_le_mul_of_nonneg_right hCQ_le_C hfac
          simpa [mul_assoc] using this

theorem swarm_harmonic_bound_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] :
    ∃ C : ℝ, ∀ (p : RealConeModel κ ι) (R : ℝ) (h : L2Pair volume (Metric.ball (coordIso e p) R))
      (U : RealConeModel κ ι → ℝ), p ∈ regularModel κ ι → 0 < R →
      (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
      |U p| ≤ C * Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R) ∧
      ‖fderiv ℝ U p‖ ≤ C * R⁻¹ *
        Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R) ∧
      ∀ D : D2Op β ι, |D.eval U p| ≤ C * R⁻¹ ^ 2 *
        Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R) := by
  have hμ : ∀ a : κ, (1 : ℝ) ≤ holderExponentBound (β a).beta := fun a => isEmptyElim a
  obtain ⟨C, c, hc, hcore⟩ :=
    m5_harmonic_core_empty (κ := κ) (ι := ι) (d := d) hd β hβ e (μ := 1) zero_lt_one le_rfl hμ
  refine ⟨C, ?_⟩
  intro p R h U hp hR hh hUrep
  obtain ⟨h1, h2, h3, -, -⟩ := hcore p R h U hR hh hUrep
  exact ⟨h1, h2, h3⟩

theorem swarm_harmonic_holder_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ)
      (h : L2Pair volume (Metric.ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ), 0 < R →
      (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
      (∀ D : D2Op β ι, ∃ τ : ℝ,
        |τ| ≤ C * R⁻¹ ^ 2 * Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ)
          (Metric.ball (coordIso e p) R) R) ∧
        ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R → |D.eval U y - τ| ≤
          C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ)
            (Metric.ball (coordIso e p) R) R)) ∧
      ∀ i : ι, ∃ τ : ℝ,
        |τ| ≤ C * R⁻¹ * Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ)
          (Metric.ball (coordIso e p) R) R) ∧
        ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R →
          |fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
            C * (‖y - p‖ / R) ^ μ * R⁻¹ * Real.sqrt (scaledNormSq (h.fst : 𝔼 → ℝ)
              (Metric.ball (coordIso e p) R) R) := by
  obtain ⟨C, c, hc, hcore⟩ :=
    m5_harmonic_core_empty (κ := κ) (ι := ι) (d := d) hd β hβ e hμ0 hμ1 hμ
  refine ⟨C, c, hc, ?_⟩
  intro p R h U hR hh hUrep
  obtain ⟨-, -, -, h4, h5⟩ := hcore p R h U hR hh hUrep
  exact ⟨h4, h5⟩


/-! ### `exists_isRep_empty` -/

/-- **Open.** A solution on `ℝ^d` has an expansion of order `2 + α` at the centre of the ball.

Apply `telescope` on `ball y r`, then `vertex_expansion` with `μ = 1` to `h₀` and to every `G k`. By
`m5_explicitH2_scaled_bounds_empty` the coefficients of the quadratic polynomial `P_k` of `G k` are
at most `C H r_k ^ α` (second order), `r_k = r / 2 ^ k`, so `∑ P_k` converges. For
`r / 2 ^ (m + 1) < s ≤ r / 2 ^ m` split the sum at `m`. -/
theorem expansion_at_centre_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : 𝔼) (r H : ℝ) (g : Lp ℝ 2 (volume.restrict (ball y r)))
      (u : L2Pair volume (ball y r)), 0 < r → 0 ≤ H → (coneCoeff β e).IsWeakSolution g u →
      (∀ s : ℝ, 0 < s → s ≤ r → √(scaledNormSq g (ball y s) s) ≤ H * s ^ α) →
      ∃ (a : ℝ) (l : 𝔼 →L[ℝ] ℝ) (B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ), (∀ v w, B v w = B w v) ∧
        ∀ s : ℝ, 0 < s → s ≤ r →
          √(scaledNormSq (fun x => u.fst x - (a + l (x - y) + B (x - y) (x - y) / 2)) (ball y s) s) ≤
            C * (H + r ^ (-(2 + α)) * √(scaledNormSq u.fst (ball y r) r)) * s ^ (2 + α) := by
  sorry

/-- **Open.** A `C²` representative near `y₀`.

Take `r` with `ball y₀ (2 * r) ⊆ Ω ∩ ball y₀ r₀`. For `y ∈ ball y₀ r` apply
`expansion_at_centre_empty` on `ball y r` to `v + f(y) q` with `Δ q = 1`
(`m5_quad_isWeakSolution_ball`, `m5_scaledNormSq_le_of_rpow_bound`) and subtract `f(y) q`. The
constant is uniform in `y`, so `contDiffOn_of_expansion` applies on `ball y₀ r`. -/
theorem exists_local_rep_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {f : 𝔼 → ℝ} {y₀ : 𝔼} (hy₀ : y₀ ∈ Ω)
    {r₀ H : ℝ} (hr₀ : 0 < r₀)
    (hf : ∀ z ∈ ball y₀ r₀, ∀ z' ∈ ball y₀ r₀, |f z - f z'| ≤ H * ‖z - z'‖ ^ α)
    {F : Lp ℝ 2 (volume.restrict Ω)} (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] f)
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) :
    ∃ r : ℝ, 0 < r ∧ ball y₀ r ⊆ Ω ∧ ∃ U : 𝔼 → ℝ, ContDiffOn ℝ 2 U (ball y₀ r) ∧
      U =ᵐ[volume.restrict (ball y₀ r)] v.fst := by
  sorry

theorem exists_isRep_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {Ω : Set 𝔼} (hΩ : IsOpen Ω) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {f : RealConeModel κ ι → ℝ}
    (hf : ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α)
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) : ∃ U, IsRep e v U := by
  obtain ⟨U, hU, -⟩ : ∃ U : RealConeModel κ ι → ℝ, IsRep e v U ∧
      ContDiffOn ℝ 2 U (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
    refine swarm_glue_local hΩ le_rfl ?_
    rintro ⟨y, hy⟩
    obtain ⟨r₀, hr₀, H, hH⟩ := hf y hy
    obtain ⟨r, hr, hrΩ, U, hU, hUv⟩ := exists_local_rep_empty hd β hβ e hΩ hα0 hα1
      (y₀ := coordIso e y) hy.1 hr₀ (fun z hz z' hz' => by
        have h := hH ((coordIso e).symm z) (by
            rwa [← swarm_preimage_ball_coordIso e, mem_preimage,
              LinearIsometryEquiv.apply_symm_apply])
          ((coordIso e).symm z') (by
            rwa [← swarm_preimage_ball_coordIso e, mem_preimage,
              LinearIsometryEquiv.apply_symm_apply])
        rwa [← map_sub, LinearIsometryEquiv.norm_map] at h) hF hv
    refine ⟨r, hr, fun z => U (coordIso e z), ?_, ?_, ?_⟩
    · rw [← swarm_preimage_ball_coordIso e y r]
      exact preimage_mono hrΩ
    · refine hU.comp (coordIso e).contDiff.contDiffOn fun z hz => ?_
      have : z ∈ coordIso e ⁻¹' ball (coordIso e y) r := by
        rw [swarm_preimage_ball_coordIso]
        exact hz.1
      exact this
    · filter_upwards [hUv] with x hx
      simpa using hx
  exact ⟨U, hU⟩

theorem harmonic_bound_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] :
    ∃ C : ℝ, ∀ (p : RealConeModel κ ι) (R : ℝ) (h : L2Pair volume (ball (coordIso e p) R))
      (U : RealConeModel κ ι → ℝ), p ∈ regularModel κ ι → 0 < R →
      (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
      |U p| ≤ C * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
      ‖fderiv ℝ U p‖ ≤ C * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
      ∀ D : D2Op β ι, |D.eval U p| ≤ C * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R) :=
  swarm_harmonic_bound_empty hd β hβ e

theorem harmonic_holder_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ)
      (h : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ), 0 < R →
      (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
      (∀ D : D2Op β ι, ∃ τ : ℝ,
        |τ| ≤ C * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
        ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R → |D.eval U y - τ| ≤
          C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R)) ∧
      ∀ i : ι, ∃ τ : ℝ,
        |τ| ≤ C * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
        ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R →
          |fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
            C * (‖y - p‖ / R) ^ μ * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) :=
  swarm_harmonic_holder_empty hd β hβ e hμ0 hμ1 hμ

end ConicalKahler.Sobolev

set_option maxHeartbeats 4000000

/-!
# Tangential regularity of weak solutions (Milestone 15A)

Interior `W^{1,2}` regularity of the Euclidean derivatives `∂_k u` of a weak solution of
`-div(A ∇u) = f`, for coefficient fields invariant under translations along `e_k`.

Main theorem `ConicalKahler.Sobolev.tangential_regularity`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

variable {d : ℕ} [NeZero d]

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- A point of `s` translated by `h • e_k` (`|h| ≤ δ`) lies in the closed `δ`-thickening. -/
theorem mem_cthickening_add {s : Set 𝔼} {δ : ℝ} {x : 𝔼} {h : ℝ} (k : Fin d)
    (hx : x ∈ s) (hle : |h| ≤ δ) : x + h • ek k ∈ cthickening δ s := by
  refine mem_cthickening_of_dist_le _ _ δ s hx ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_ek, Real.norm_eq_abs, mul_one]
  exact hle

theorem tangential_regularity
    {Ω U V : Set 𝔼}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hV : IsOpen V) (hVc : IsCompact (closure V))
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hroomU : cthickening h₀ (closure U) ⊆ Ω)
    (hroomV : cthickening h₀ (closure V) ⊆ U)
    {k : Fin d} {c : CoeffField 𝔼 volume}
    (hA : ∀ (t : ℝ) x, c.A (x + t • ek k) = c.A x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Lp ℝ 2 (volume.restrict Ω)) (u : L2Pair volume Ω),
      c.IsWeakSolution f u →
      ∃ v' : L2Pair volume V, v' ∈ W12 volume V ∧
        Sobolev.Euclidean.HasWeakPartialDeriv k (v'.fst : 𝔼 → ℝ) (u.fst : 𝔼 → ℝ) V ∧
        ‖v'.fst‖ ≤ C * (‖f‖ + ‖u‖ + ‖u.snd‖) ∧
        ‖v'.snd‖ ≤ C * (‖f‖ + ‖u‖ + ‖u.snd‖) := by
  have hUΩ : U ⊆ Ω := (subset_closure.trans (self_subset_cthickening (closure U))).trans hroomU
  have hVU : V ⊆ U := (subset_closure.trans (self_subset_cthickening (closure V))).trans hroomV
  have hVΩ : V ⊆ Ω := hVU.trans hUΩ
  -- cut-off η, equal to 1 near closure V, supported in U
  obtain ⟨η, hη, hη01, hη1⟩ := exists_cutoff hVc.cthickening hU hroomV
  have hgradc : IsCompact (tsupport (gradient η)) := hη.hasCompactSupport_gradient
  have hgsub : tsupport (gradient η) ⊆ tsupport η := by
    rw [tsupport]
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport η)
    by_contra hx'
    exact hx (gradient_eq_zero_of_notMem_tsupport hx')
  -- a compact set containing closure V and the support of gradient η
  set K₀ : Set 𝔼 := closure V ∪ tsupport (gradient η) with hK₀
  have hK₀c : IsCompact K₀ := hVc.union hgradc
  have hK₀Ω : K₀ ⊆ Ω := by
    rintro x (hx | hx)
    · exact hroomU (self_subset_cthickening _ (closure_mono hVU hx))
    · exact hroomU (self_subset_cthickening _ (subset_closure (hη.tsupport_subset (hgsub hx))))
  have hK₀cl : K₀ ⊆ closure U := by
    rintro x (hx | hx)
    · exact closure_mono hVU hx
    · exact subset_closure (hη.tsupport_subset (hgsub hx))
  have hKζc : IsCompact (cthickening h₀ K₀) := hK₀c.cthickening
  have hKζΩ : cthickening h₀ K₀ ⊆ Ω := (cthickening_subset_of_subset h₀ hK₀cl).trans hroomU
  -- cut-off ζ, equal to 1 on cthickening h₀ K₀
  obtain ⟨ζ, hζ, hζ01, hζ1⟩ := exists_cutoff hKζc hΩ hKζΩ
  obtain ⟨Aζ, hAζ0, hAζ, hAζg⟩ := exists_bound_testFn hζ
  obtain ⟨Mη, hMη0, hMη, hMηg⟩ := exists_bound_testFn hη
  -- constants
  let Bζ : ℝ := 2 * (1 + 2 * Aζ)
  let c2 : ℝ := 8 * c.Λ ^ 2 / c.lam ^ 2 + 2
  let C₀ : ℝ := 2 / c.lam + c2 * Mη * Bζ + Bζ + 1
  let C : ℝ := ((d : ℝ) + 1) * C₀
  have hBζ0 : 0 ≤ Bζ := by positivity
  have hc2pos : 0 < c2 := by have := c.Λ_pos; positivity
  have hC₀pos : 0 < C₀ := by
    have := c.lam_pos
    have h1 : 0 < 2 / c.lam := by positivity
    have h2 : 0 ≤ c2 * Mη * Bζ := by positivity
    have h3 : 0 ≤ Bζ := hBζ0
    positivity
  have hCpos : 0 < C := by
    have h1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro f u hu
  -- properties of the cut-off pair ψ = (ζ² u, ζ² ∇u + 2 ζ u ∇ζ)
  set ψ : L2Pair volume Ω := cutPair hζ u with hψdef
  have hψH01 : ψ ∈ H01 volume Ω := hψdef ▸ cutPair_mem_H01 hΩ hu.1 hζ
  have hcutSnd_ae : (ψ.snd : 𝔼 → 𝔼) =ᵐ[volume.restrict Ω] cutSnd u ζ := by
    rw [hψdef, cutPair_snd]
    exact (memLp_cutSnd (v := u) hζ).coeFn_toLp
  have hcutFst_ae : (ψ.fst : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => ζ x ^ 2 * u.fst x := by
    rw [hψdef, cutPair_fst]
    exact (memLp_cutFst (v := u) hζ).coeFn_toLp
  have hpt_cut : ∀ x, ‖cutSnd u ζ x‖ ≤ ‖u.snd x‖ + 2 * Aζ * |u.fst x| := by
    intro x
    have h1 : |ζ x| ≤ 1 := by
      have h := hζ01 x; rw [abs_le]; constructor <;> linarith [h.1, h.2]
    rw [cutSnd]
    refine (norm_add_le (ζ x ^ 2 • u.snd x) ((2 * ζ x * u.fst x) • gradient ζ x)).trans ?_
    have e1 : ‖ζ x ^ 2 • u.snd x‖ = |ζ x| ^ 2 * ‖u.snd x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have e2 : ‖(2 * ζ x * u.fst x) • gradient ζ x‖
        = |2 * ζ x * u.fst x| * ‖gradient ζ x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    rw [e1, e2]
    have h3 : |2 * ζ x * u.fst x| = 2 * |ζ x| * |u.fst x| := by
      rw [abs_mul, abs_mul, abs_two]
    rw [h3]
    have h4 : |ζ x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (ζ x)]
    have h5 : 2 * |ζ x| * |u.fst x| * ‖gradient ζ x‖ ≤ 2 * Aζ * |u.fst x| := by
      have hnn : 0 ≤ |u.fst x| := abs_nonneg _
      have hg : ‖gradient ζ x‖ ≤ Aζ := hAζg x
      have h6 : 2 * |ζ x| * ‖gradient ζ x‖ ≤ 2 * Aζ := by
        have := h1; have := hg; nlinarith [abs_nonneg (ζ x)]
      calc 2 * |ζ x| * |u.fst x| * ‖gradient ζ x‖
          = (2 * |ζ x| * ‖gradient ζ x‖) * |u.fst x| := by ring
        _ ≤ (2 * Aζ) * |u.fst x| := by gcongr
        _ = 2 * Aζ * |u.fst x| := by ring
    calc |ζ x| ^ 2 * ‖u.snd x‖ + 2 * |ζ x| * |u.fst x| * ‖gradient ζ x‖
        ≤ 1 * ‖u.snd x‖ + 2 * Aζ * |u.fst x| := by gcongr
      _ = ‖u.snd x‖ + 2 * Aζ * |u.fst x| := by ring
  have hdom_int : Integrable (fun x => 2 * ‖u.snd x‖ ^ 2 + 8 * Aζ ^ 2 * (u.fst x) ^ 2)
      (volume.restrict Ω) :=
    (((Lp.memLp u.snd).norm.integrable_sq.const_mul 2).add
      ((Lp.memLp u.fst).integrable_sq.const_mul (8 * Aζ ^ 2)))
  have hAE : AEStronglyMeasurable (fun x => (‖u.snd x‖ + 2 * Aζ * |u.fst x|) ^ 2)
      (volume.restrict Ω) := by
    have h1 : (fun x => (‖u.snd x‖ + 2 * Aζ * |u.fst x|) ^ 2)
        = fun x => (‖u.snd x‖ + 2 * Aζ * ‖u.fst x‖) ^ 2 := by
      funext x; rw [Real.norm_eq_abs]
    rw [h1]
    exact (((Lp.aestronglyMeasurable u.snd).norm.add
      ((Lp.aestronglyMeasurable u.fst).norm.const_mul (2 * Aζ))).pow 2)
  have hsq_pt : ∀ x, (‖u.snd x‖ + 2 * Aζ * |u.fst x|) ^ 2
      ≤ 2 * ‖u.snd x‖ ^ 2 + 8 * Aζ ^ 2 * (u.fst x) ^ 2 := by
    intro x
    have e1 : (2 * Aζ * |u.fst x|) ^ 2 = 4 * Aζ ^ 2 * (u.fst x) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    nlinarith [sq_nonneg (‖u.snd x‖ - 2 * Aζ * |u.fst x|), abs_nonneg (u.fst x), hAζ0]
  have hψsnd_sq : ‖ψ.snd‖ ^ 2 ≤ 2 * (‖u.snd‖ + 2 * Aζ * ‖u.fst‖) ^ 2 := by
    rw [norm_sq_eq_integral_L2']
    have h1 : ∫ x in Ω, ‖ψ.snd x‖ ^ 2 ≤ ∫ x in Ω, (‖u.snd x‖ + 2 * Aζ * |u.fst x|) ^ 2 := by
      refine integral_mono_ae ((Lp.memLp ψ.snd).norm.integrable_sq) ?_ ?_
      · refine Integrable.mono' hdom_int hAE ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hsq_pt x
      · filter_upwards [hcutSnd_ae] with x hx
        rw [hx]
        exact pow_le_pow_left₀ (norm_nonneg _) (hpt_cut x) 2
    have h2 : ∫ x in Ω, (‖u.snd x‖ + 2 * Aζ * |u.fst x|) ^ 2
        ≤ ∫ x in Ω, (2 * ‖u.snd x‖ ^ 2 + 8 * Aζ ^ 2 * (u.fst x) ^ 2) := by
      refine integral_mono_ae ?_ hdom_int ?_
      · refine Integrable.mono' hdom_int hAE ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hsq_pt x
      · filter_upwards with x
        exact hsq_pt x
    have h4 : ∫ x in Ω, (2 * ‖u.snd x‖ ^ 2 + 8 * Aζ ^ 2 * (u.fst x) ^ 2)
        = 2 * ‖u.snd‖ ^ 2 + 8 * Aζ ^ 2 * ‖u.fst‖ ^ 2 := by
      have e_snd : ∫ x in Ω, ‖u.snd x‖ ^ 2 = ‖u.snd‖ ^ 2 :=
        (norm_sq_eq_integral_L2' u.snd).symm
      have e_fst : ∫ x in Ω, (u.fst x) ^ 2 = ‖u.fst‖ ^ 2 := by
        rw [← (norm_sq_eq_integral_L2' u.fst).symm]
        exact integral_congr_ae (Eventually.of_forall fun x => by
          show (u.fst x) ^ 2 = ‖u.fst x‖ ^ 2
          rw [Real.norm_eq_abs, sq_abs])
      rw [integral_add ((Lp.memLp u.snd).norm.integrable_sq.const_mul 2)
          ((Lp.memLp u.fst).integrable_sq.const_mul (8 * Aζ ^ 2)),
        integral_const_mul, integral_const_mul, e_snd, e_fst]
    have h3 : 2 * ‖u.snd‖ ^ 2 + 8 * Aζ ^ 2 * ‖u.fst‖ ^ 2
        ≤ 2 * (‖u.snd‖ + 2 * Aζ * ‖u.fst‖) ^ 2 := by
      have hx := norm_nonneg u.fst; have hy := norm_nonneg u.snd
      nlinarith [mul_nonneg hAζ0 hx, mul_nonneg hx hy, mul_nonneg hAζ0 hy]
    calc ∫ x in Ω, ‖ψ.snd x‖ ^ 2
        ≤ ∫ x in Ω, (‖u.snd x‖ + 2 * Aζ * |u.fst x|) ^ 2 := h1
      _ ≤ ∫ x in Ω, (2 * ‖u.snd x‖ ^ 2 + 8 * Aζ ^ 2 * (u.fst x) ^ 2) := h2
      _ = 2 * ‖u.snd‖ ^ 2 + 8 * Aζ ^ 2 * ‖u.fst‖ ^ 2 := h4
      _ ≤ 2 * (‖u.snd‖ + 2 * Aζ * ‖u.fst‖) ^ 2 := h3
  have hψsnd_le : ‖ψ.snd‖ ≤ Bζ * (‖u‖ + ‖u.snd‖) := by
    have h1 : ‖u.fst‖ ≤ ‖u‖ := by
      have h := WithLp.prod_norm_sq_eq_of_L2 u
      have h0 := sq_nonneg ‖u.snd‖
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)
    have hle : ‖u.snd‖ + 2 * Aζ * ‖u.fst‖ ≤ (1 + 2 * Aζ) * (‖u‖ + ‖u.snd‖) := by
      rw [add_mul, mul_add, one_mul]
      have h2 : 2 * Aζ * ‖u.fst‖ ≤ 2 * Aζ * ‖u‖ := by gcongr
      have h3 : 0 ≤ 2 * Aζ * ‖u.snd‖ := by positivity
      have h4 : 0 ≤ ‖u‖ := norm_nonneg u
      linarith
    have hsq : ‖ψ.snd‖ ^ 2 ≤ (Bζ * (‖u‖ + ‖u.snd‖)) ^ 2 := by
      refine hψsnd_sq.trans ?_
      set Y : ℝ := (1 + 2 * Aζ) * (‖u‖ + ‖u.snd‖) with hY
      have hY0 : 0 ≤ Y := by
        have := norm_nonneg u; have := norm_nonneg u.snd; have := hAζ0
        rw [hY]; positivity
      calc 2 * (‖u.snd‖ + 2 * Aζ * ‖u.fst‖) ^ 2
          ≤ 2 * Y ^ 2 := by gcongr
        _ ≤ 4 * Y ^ 2 := by nlinarith [sq_nonneg Y]
        _ = (2 * Y) ^ 2 := by ring
        _ = (Bζ * (‖u‖ + ‖u.snd‖)) ^ 2 := by
            rw [hY, show Bζ = 2 * (1 + 2 * Aζ) from rfl]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  have hUv : ∀ (h : ℝ), |h| ≤ h₀ → U ⊆ (· + h • ek k) ⁻¹' Ω := fun h hle x hx =>
    hroomU (mem_cthickening_add k (subset_closure hx) hle)
  have hUb : Bornology.IsBounded U := hΩb.subset hUΩ
  have hζK : ∀ x ∈ K₀, ζ x = 1 := fun x hx => hζ1 x (self_subset_cthickening _ hx)
  have hζK' : ∀ (h : ℝ), |h| ≤ h₀ → ∀ x ∈ K₀, ζ (x + h • ek k) = 1 := fun h hle x hx =>
    hζ1 _ (mem_cthickening_add k hx hle)
  -- **the difference-quotient estimate at a fixed step `h`**
  have hMain : ∀ (h : ℝ) (hh : h ≠ 0) (hle : |h| ≤ h₀),
      (‖restrictLp hVU (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) u.fst)‖ ≤
        C₀ * (‖f‖ + ‖u‖ + ‖u.snd‖)) ∧
      (‖restrictLp hVU (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd)‖ ≤
        C₀ * (‖f‖ + ‖u‖ + ‖u.snd‖)) := by
    intro h hh hle
    set v : L2Pair volume U := dqPair k h hΩ.measurableSet hUΩ (hUv h hle) u with hvdef
    have hv_fst : v.fst = dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) u.fst := dqPair_fst ..
    have hv_snd : v.snd = dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd := dqPair_snd ..
    have hv_sol : c.IsWeakSolution (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) f) v := by
      rw [hvdef]; exact dqPair_isWeakSolution k h hA hΩ.measurableSet hUΩ (hUv h hle) hu
    have hvW : v ∈ W12 volume U := by
      rw [hvdef]; exact dqPair_mem_W12 k h hΩ.measurableSet hUΩ (hUv h hle) hu.1
    have hK : ∀ ψ' ∈ H01 volume U, |c.dirichletForm U v ψ'| ≤ ‖f‖ * ‖ψ'.snd‖ := by
      intro ψ' hψ'
      rw [hv_sol.forall_H01 hψ']
      exact abs_inner_dqLp_le k hΩ hΩb hUΩ (hUv h hle) hh f hψ'
    have hcacc := caccioppoli_functional c hU hvW (K := ‖f‖) hK hη hη01
    -- a.e. formulas
    have h_ae_vfst : ∀ᵐ x ∂(volume.restrict U),
        v.fst x = h⁻¹ * (u.fst (x + h • ek k) - u.fst x) := by
      filter_upwards [dqLp_ae k h hΩ.measurableSet hUΩ (hUv h hle) u.fst] with x hx
      rw [hv_fst, hx, smul_eq_mul]
    have hψ_fst_U : ∀ᵐ x ∂(volume.restrict U), (ψ.fst : 𝔼 → ℝ) x = ζ x ^ 2 * u.fst x :=
      ae_restrict_of_ae_restrict_of_subset hUΩ hcutFst_ae
    have hψfst_shift : ∀ᵐ x ∂(volume.restrict U),
        (ψ.fst : 𝔼 → ℝ) (x + h • ek k) = ζ (x + h • ek k) ^ 2 * u.fst (x + h • ek k) := by
      have hq := (measurePreserving_add_restrict (h • ek k) hΩ.measurableSet rfl).quasiMeasurePreserving
      refine ae_restrict_of_ae_restrict_of_subset (hUv h hle) ?_
      filter_upwards [hq.ae_eq_comp hcutFst_ae] with x hx
      simpa [Function.comp_def] using hx
    have h_ae_dqψ : ∀ᵐ x ∂(volume.restrict U),
        dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst x =
          h⁻¹ * (ζ (x + h • ek k) ^ 2 * u.fst (x + h • ek k) - ζ x ^ 2 * u.fst x) := by
      filter_upwards [dqLp_ae k h hΩ.measurableSet hUΩ (hUv h hle) ψ.fst,
        hψ_fst_U, hψfst_shift] with x h1 h2 h3
      rw [h1, smul_eq_mul, h3, h2]
    have h_ae_eq : ∀ᵐ x ∂(volume.restrict U), x ∈ K₀ →
        v.fst x = dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst x := by
      filter_upwards [h_ae_vfst, h_ae_dqψ] with x h1 h2 hx
      rw [h1, h2, hζK x hx, hζK' h hle x hx]
      ring
    -- `∫_U (D_h(ζ² u))² ≤ ‖gradient (ζ² u)‖² ≤ ‖ψ.snd‖²`
    have hInt_dqψ : ∫ x in U, (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst x) ^ 2
        = ‖dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst‖ ^ 2 := by
      rw [norm_sq_eq_integral_L2']
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst x ^ 2
        = ‖(dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst) x‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    have hn_dq : ‖dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst‖ ≤ ‖ψ.snd‖ :=
      norm_dqLp_le_of_mem_H01 k hΩ hUΩ (hUv h hle) hU.measurableSet hUb hh hψH01
    -- the cross term of Caccioppoli
    have hT_le : ∫ x in U, ‖gradient η x‖ ^ 2 * (v.fst x) ^ 2
        ≤ Mη ^ 2 * ∫ x in U, (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst x) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_ae ?_ ?_ ?_
      · refine Integrable.mono' ((Lp.memLp v.fst).integrable_sq.const_mul (Mη ^ 2)) ?_ ?_
        · exact ((hη.continuous_gradient.norm.pow 2).aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable v.fst).pow 2))
        · filter_upwards with x
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hMηg x) 2) (sq_nonneg _)
      · have h := (Lp.memLp (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst)).integrable_sq
        simpa [Real.norm_eq_abs] using h.const_mul (Mη ^ 2)
      · filter_upwards [h_ae_eq] with x hx
        by_cases hxt : x ∈ tsupport (gradient η)
        · rw [hx (Or.inr hxt)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hMηg x) 2) (sq_nonneg _)
        · have h0 : gradient η x = 0 := image_eq_zero_of_notMem_tsupport hxt
          rw [h0, norm_zero]
          have hz : (0 : ℝ) ^ 2 * (v.fst x) ^ 2 = 0 := by ring
          rw [hz]
          positivity
    have hT_bound : ∫ x in U, ‖gradient η x‖ ^ 2 * (v.fst x) ^ 2 ≤ Mη ^ 2 * ‖ψ.snd‖ ^ 2 := by
      calc ∫ x in U, ‖gradient η x‖ ^ 2 * (v.fst x) ^ 2
          ≤ Mη ^ 2 * ∫ x in U, (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst x) ^ 2 :=
            hT_le
        _ = Mη ^ 2 * ‖dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst‖ ^ 2 := by
            rw [hInt_dqψ]
        _ ≤ Mη ^ 2 * ‖ψ.snd‖ ^ 2 := by
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn_dq 2) (sq_nonneg Mη)
    -- squeeze the Caccioppoli left-hand side down to `V`
    have hV_le : ∫ x in V, ‖v.snd x‖ ^ 2 ≤ ∫ x in U, η x ^ 2 * ‖v.snd x‖ ^ 2 := by
      calc ∫ x in V, ‖v.snd x‖ ^ 2
          = ∫ x in V, η x ^ 2 * ‖v.snd x‖ ^ 2 := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
              have h1 : η x = 1 := hη1 x (self_subset_cthickening _ (subset_closure hx))
              rw [h1, one_pow, one_mul]
        _ ≤ ∫ x in U, η x ^ 2 * ‖v.snd x‖ ^ 2 := by
              refine setIntegral_mono_set ?_ ?_ ?_
              · refine Integrable.mono' ((Lp.memLp v.snd).norm.integrable_sq) ?_ ?_
                · exact ((hη.continuous.pow 2).aestronglyMeasurable.mul
                    ((Lp.aestronglyMeasurable v.snd).norm.pow 2))
                · filter_upwards with x
                  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                  have h1 := hη01 x
                  have hle1 : η x ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
                  have hprod : 0 ≤ ‖v.snd x‖ ^ 2 * (1 - η x ^ 2) :=
                    mul_nonneg (sq_nonneg _) (by linarith)
                  nlinarith
              · exact Eventually.of_forall fun x => by positivity
              · exact Eventually.of_forall fun x hx => hVU hx
    have hVsnd : ∫ x in V, ‖v.snd x‖ ^ 2
        ≤ 4 / c.lam ^ 2 * ‖f‖ ^ 2 + c2 * Mη ^ 2 * ‖ψ.snd‖ ^ 2 := by
      calc ∫ x in V, ‖v.snd x‖ ^ 2
          ≤ ∫ x in U, η x ^ 2 * ‖v.snd x‖ ^ 2 := hV_le
        _ ≤ 4 / c.lam ^ 2 * ‖f‖ ^ 2 + c2 * ∫ x in U, ‖gradient η x‖ ^ 2 * (v.fst x) ^ 2 := hcacc
        _ ≤ 4 / c.lam ^ 2 * ‖f‖ ^ 2 + c2 * (Mη ^ 2 * ‖ψ.snd‖ ^ 2) := by
            have hc2 : 0 ≤ c2 := le_of_lt hc2pos
            have := hT_bound
            nlinarith
        _ = 4 / c.lam ^ 2 * ‖f‖ ^ 2 + c2 * Mη ^ 2 * ‖ψ.snd‖ ^ 2 := by ring
    -- bound `∫_V (D_h u)²` by `‖gradient (ζ² u)‖²`
    have hV_fst : ∫ x in V, (v.fst x) ^ 2 ≤ ‖ψ.snd‖ ^ 2 := by
      have h1 : ∫ x in V, (v.fst x) ^ 2
          ≤ ∫ x in U, (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst x) ^ 2 := by
        calc ∫ x in V, (v.fst x) ^ 2
            = ∫ x in V, (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst x) ^ 2 := by
                refine integral_congr_ae ?_
                filter_upwards [ae_restrict_of_ae_restrict_of_subset hVU h_ae_eq,
                  ae_restrict_mem hV.measurableSet] with x hx hxV
                rw [hx (by rw [hK₀]; exact Or.inl (subset_closure hxV))]
          _ ≤ ∫ x in U, (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst x) ^ 2 := by
                refine setIntegral_mono_set ?_ ?_ ?_
                · show Integrable (fun x => (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst x) ^ 2)
                    (volume.restrict U)
                  have h := (Lp.memLp (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst)).integrable_sq
                  simpa [Real.norm_eq_abs] using h
                · exact Eventually.of_forall fun x => sq_nonneg _
                · exact Eventually.of_forall fun x hx => hVU hx
      calc ∫ x in V, (v.fst x) ^ 2
          ≤ ∫ x in U, (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst x) ^ 2 := h1
        _ = ‖dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) ψ.fst‖ ^ 2 := hInt_dqψ
        _ ≤ ‖ψ.snd‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn_dq 2
    -- identify the two `restrictLp` norms
    have hnorm_fst : ‖restrictLp hVU (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) u.fst)‖ ^ 2
        = ∫ x in V, (v.fst x) ^ 2 := by
      rw [norm_sq_eq_integral_L2']
      refine integral_congr_ae ?_
      filter_upwards [restrictLp_ae hVU (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) u.fst)]
        with x hx
      show ‖(restrictLp hVU (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) u.fst)) x‖ ^ 2
        = (v.fst x) ^ 2
      rw [hx, ← hv_fst, Real.norm_eq_abs, sq_abs]
    have hnorm_snd : ‖restrictLp hVU (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd)‖ ^ 2
        = ∫ x in V, ‖v.snd x‖ ^ 2 := by
      rw [norm_sq_eq_integral_L2']
      refine integral_congr_ae ?_
      filter_upwards [restrictLp_ae hVU (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd)]
        with x hx
      show ‖(restrictLp hVU (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd)) x‖ ^ 2
        = ‖v.snd x‖ ^ 2
      rw [hx, ← hv_snd]
    -- final algebra for the two norms
    set D : ℝ := ‖f‖ + ‖u‖ + ‖u.snd‖ with hD
    have hD0 : 0 ≤ D := by rw [hD]; have := norm_nonneg f; have := norm_nonneg u; have := norm_nonneg u.snd; linarith
    have hfD : ‖f‖ ≤ D := by rw [hD]; have := norm_nonneg u; have := norm_nonneg u.snd; linarith
    have huD : ‖u‖ + ‖u.snd‖ ≤ D := by rw [hD]; have := norm_nonneg f; linarith
    have hψD : ‖ψ.snd‖ ≤ Bζ * D := by
      calc ‖ψ.snd‖ ≤ Bζ * (‖u‖ + ‖u.snd‖) := hψsnd_le
        _ ≤ Bζ * D := mul_le_mul_of_nonneg_left huD hBζ0
    have hC₀_ge_B : Bζ ≤ C₀ := by
      have h1 : 0 ≤ 2 / c.lam := by have := c.lam_pos; positivity
      have h2 : 0 ≤ c2 * Mη * Bζ := by positivity
      simp only [C₀]; linarith
    have hfst_norm : ‖restrictLp hVU (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) u.fst)‖
        ≤ C₀ * D := by
      have hsq : ‖restrictLp hVU (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) u.fst)‖ ^ 2
          ≤ (C₀ * D) ^ 2 := by
        rw [hnorm_fst]
        refine hV_fst.trans ?_
        calc ‖ψ.snd‖ ^ 2 ≤ (Bζ * D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hψD 2
          _ ≤ (C₀ * D) ^ 2 := by
              have := mul_le_mul hC₀_ge_B (le_refl D) hD0 (le_trans hBζ0 hC₀_ge_B)
              exact pow_le_pow_left₀ (by positivity) this 2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
    have hsnd_norm : ‖restrictLp hVU (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd)‖
        ≤ C₀ * D := by
      have hsq : ‖restrictLp hVU (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd)‖ ^ 2
          ≤ (C₀ * D) ^ 2 := by
        rw [hnorm_snd]
        refine hVsnd.trans ?_
        have hc2ge1 : 1 ≤ c2 := by
          have hΛ := c.Λ_pos; have hlam := c.lam_pos
          show 1 ≤ 8 * c.Λ ^ 2 / c.lam ^ 2 + 2
          have h8 : 0 ≤ 8 * c.Λ ^ 2 / c.lam ^ 2 := by positivity
          linarith
        have hA0 : 0 ≤ 2 / c.lam := by have := c.lam_pos; positivity
        have hY0 : 0 ≤ c2 * Mη * Bζ := by positivity
        have hAineq : 4 / c.lam ^ 2 + c2 * (Mη * Bζ) ^ 2
            ≤ (2 / c.lam + c2 * Mη * Bζ) ^ 2 := by
          set a : ℝ := 2 / c.lam with ha
          set b : ℝ := c2 * Mη * Bζ with hb
          have ha0 : 0 ≤ a := by rw [ha]; have := c.lam_pos; positivity
          have hb0 : 0 ≤ b := by rw [hb]; positivity
          have ha2 : a ^ 2 = 4 / c.lam ^ 2 := by rw [ha]; ring
          have hb2 : b ^ 2 = c2 ^ 2 * (Mη * Bζ) ^ 2 := by rw [hb]; ring
          have hc2le : c2 * (Mη * Bζ) ^ 2 ≤ b ^ 2 := by
            rw [hb2]
            exact mul_le_mul_of_nonneg_right (by nlinarith [hc2ge1]) (sq_nonneg _)
          have hcross : 0 ≤ 2 * a * b := by positivity
          calc 4 / c.lam ^ 2 + c2 * (Mη * Bζ) ^ 2
              = a ^ 2 + c2 * (Mη * Bζ) ^ 2 := by rw [← ha2]
            _ ≤ a ^ 2 + b ^ 2 := by linarith
            _ ≤ a ^ 2 + 2 * a * b + b ^ 2 := by linarith
            _ = (a + b) ^ 2 := by ring
            _ = (2 / c.lam + c2 * Mη * Bζ) ^ 2 := by rw [ha, hb]
        have hAle : 2 / c.lam + c2 * Mη * Bζ ≤ C₀ := by
          simp only [C₀]; linarith [hBζ0]
        have hAle' : (2 / c.lam + c2 * Mη * Bζ) ^ 2 ≤ C₀ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hAle 2
        have hψD2 : ‖ψ.snd‖ ^ 2 ≤ (Bζ * D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hψD 2
        have h1 : 4 / c.lam ^ 2 * ‖f‖ ^ 2 ≤ 4 / c.lam ^ 2 * D ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg f) hfD 2) (by positivity)
        have h2 : c2 * Mη ^ 2 * ‖ψ.snd‖ ^ 2 ≤ c2 * (Mη * Bζ) ^ 2 * D ^ 2 := by
          have hb : ‖ψ.snd‖ ^ 2 ≤ Bζ ^ 2 * D ^ 2 := by
            have h := hψD2
            rw [mul_pow] at h
            exact h
          calc c2 * Mη ^ 2 * ‖ψ.snd‖ ^ 2 ≤ c2 * Mη ^ 2 * (Bζ ^ 2 * D ^ 2) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ = c2 * (Mη * Bζ) ^ 2 * D ^ 2 := by ring
        calc 4 / c.lam ^ 2 * ‖f‖ ^ 2 + c2 * Mη ^ 2 * ‖ψ.snd‖ ^ 2
            ≤ 4 / c.lam ^ 2 * D ^ 2 + c2 * (Mη * Bζ) ^ 2 * D ^ 2 := by linarith
          _ = (4 / c.lam ^ 2 + c2 * (Mη * Bζ) ^ 2) * D ^ 2 := by ring
          _ ≤ (2 / c.lam + c2 * Mη * Bζ) ^ 2 * D ^ 2 :=
              mul_le_mul_of_nonneg_right hAineq (sq_nonneg D)
          _ ≤ C₀ ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_right hAle' (sq_nonneg D)
          _ = (C₀ * D) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
    exact ⟨hfst_norm, hsnd_norm⟩
  -- ### Step 2: the scalar weak derivative `g = ∂_k u` via the upstream lemma
  set D : ℝ := ‖f‖ + ‖u‖ + ‖u.snd‖ with hD
  have hD0 : 0 ≤ D := by
    rw [hD]; have := norm_nonneg f; have := norm_nonneg u; have := norm_nonneg u.snd; linarith
  have hw_l2 : MemLp (u.fst : 𝔼 → ℝ) 2 (volume.restrict U) :=
    (Lp.memLp u.fst).mono_measure (Measure.restrict_mono hUΩ le_rfl)
  have hbdd_fst : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (_root_.Sobolev.diffQuot k h (u.fst : 𝔼 → ℝ)) 2 (volume.restrict V)
        ≤ ENNReal.ofReal (C₀ * D) := by
    intro h hhpos hle
    have hh : h ≠ 0 := abs_pos.mp hhpos
    have haeq : (_root_.Sobolev.diffQuot k h (u.fst : 𝔼 → ℝ)) =ᵐ[volume.restrict V]
        (restrictLp hVU (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) u.fst)) := by
      have h1 : dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) u.fst
          =ᵐ[volume.restrict V] _root_.Sobolev.diffQuot k h (u.fst : 𝔼 → ℝ) :=
        ae_restrict_of_ae_restrict_of_subset hVU
          (dqLp_ae_diffQuot k h hh hΩ.measurableSet hUΩ (hUv h hle) u.fst)
      have h2 := restrictLp_ae hVU (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) u.fst)
      exact h1.symm.trans h2.symm
    calc eLpNorm (_root_.Sobolev.diffQuot k h (u.fst : 𝔼 → ℝ)) 2 (volume.restrict V)
        = eLpNorm (restrictLp hVU (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) u.fst)) 2
            (volume.restrict V) := eLpNorm_congr_ae haeq
      _ = ENNReal.ofReal ‖restrictLp hVU (dqLp k h ℝ hΩ.measurableSet hUΩ (hUv h hle) u.fst)‖ :=
            eLpNorm_eq_ofReal_norm _
      _ ≤ ENNReal.ofReal (C₀ * D) := ENNReal.ofReal_le_ofReal (hMain h hh hle).1
  obtain ⟨g, hg_memLp, hg_weak, hg_enorm⟩ :=
    CalabiYau.Analysis.Sobolev.hasWeakPartialDeriv_of_diffQuot_uniform_bound_local
      (d := d) (Ω := U) (Ω'' := V) hU hV hVc hh₀ hroomV hw_l2 k
      (by positivity : (0 : ℝ) ≤ C₀ * D) hbdd_fst
  -- ### Step 3: the weak `k`-derivatives of the components of `∇u`
  have hbdd_snd : ∀ (j : Fin d) (h : ℝ), 0 < |h| → |h| ≤ h₀ →
      eLpNorm (_root_.Sobolev.diffQuot k h (fun x => u.snd x j)) 2 (volume.restrict V)
        ≤ ENNReal.ofReal (C₀ * D) := by
    intro j h hhpos hle
    have hh : h ≠ 0 := abs_pos.mp hhpos
    have hae1 : (_root_.Sobolev.diffQuot k h (fun x => u.snd x j)) =ᵐ[volume.restrict U]
        fun x => (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd : 𝔼 → 𝔼) x j := by
      have h := dqLp_ae k h hΩ.measurableSet hUΩ (hUv h hle) u.snd
      filter_upwards [h] with x hx
      rw [diffQuot_eq k hh (fun x => u.snd x j) x, hx]
      simp [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have haeV : (_root_.Sobolev.diffQuot k h (fun x => u.snd x j)) =ᵐ[volume.restrict V]
        fun x => (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd : 𝔼 → 𝔼) x j :=
      ae_restrict_of_ae_restrict_of_subset hVU hae1
    calc eLpNorm (_root_.Sobolev.diffQuot k h (fun x => u.snd x j)) 2 (volume.restrict V)
        = eLpNorm (fun x => (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd : 𝔼 → 𝔼) x j)
            2 (volume.restrict V) := eLpNorm_congr_ae haeV
      _ = eLpNorm (fun x => (restrictLp hVU (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd)
            : 𝔼 → 𝔼) x j) 2 (volume.restrict V) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [restrictLp_ae hVU (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd)]
            with x hx
          rw [hx]
      _ ≤ eLpNorm (restrictLp hVU (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd) : 𝔼 → 𝔼)
            2 (volume.restrict V) := by
          refine eLpNorm_mono ?_ ?_
          · exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable (restrictLp hVU (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd)))
          · intro x
            exact PiLp.norm_apply_le _ j
      _ = ENNReal.ofReal ‖restrictLp hVU (dqLp k h 𝔼 hΩ.measurableSet hUΩ (hUv h hle) u.snd)‖ :=
            eLpNorm_eq_ofReal_norm _
      _ ≤ ENNReal.ofReal (C₀ * D) := ENNReal.ofReal_le_ofReal (hMain h hh hle).2
  have hcomp : ∀ j : Fin d, ∃ gj : 𝔼 → ℝ,
      MemLp gj 2 (volume.restrict V) ∧
      Sobolev.Euclidean.HasWeakPartialDeriv k gj (fun x => u.snd x j) V ∧
      eLpNorm gj 2 (volume.restrict V) ≤ ENNReal.ofReal (C₀ * D) := by
    intro j
    exact CalabiYau.Analysis.Sobolev.hasWeakPartialDeriv_of_diffQuot_uniform_bound_local
      (d := d) (Ω := U) (Ω'' := V) hU hV hVc hh₀ hroomV
      ((memLp_snd_apply u j).mono_measure (Measure.restrict_mono hUΩ le_rfl)) k
      (by positivity : (0 : ℝ) ≤ C₀ * D) (hbdd_snd j)
  choose gj hgj_memLp hgj_weak hgj_enorm using hcomp
  -- ### Step 4: the pair `(g, G)` and the norm bounds
  let glp : Lp ℝ 2 (volume.restrict V) := hg_memLp.toLp g
  have hglp_ae : (glp : 𝔼 → ℝ) =ᵐ[volume.restrict V] g := hg_memLp.coeFn_toLp
  have hglp_norm : ‖glp‖ ≤ C₀ * D := by
    rw [show glp = hg_memLp.toLp g from rfl, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hg_enorm
  let Gfun : 𝔼 → 𝔼 := fun x => ∑ j : Fin d, gj j x • EuclideanSpace.single j (1 : ℝ)
  have hGsummand : ∀ j : Fin d,
      MemLp (fun x => gj j x • EuclideanSpace.single j (1 : ℝ)) 2 (volume.restrict V) := by
    intro j
    refine MemLp.of_le (hgj_memLp j) ?_ ?_
    · exact (hgj_memLp j).aestronglyMeasurable.smul_const _
    · filter_upwards with x
      rw [norm_smul, EuclideanSpace.norm_single, Real.norm_eq_abs, Real.norm_eq_abs]
      simp
  have hG_memLp : MemLp Gfun 2 (volume.restrict V) := by
    have h := memLp_finsetSum (μ := volume.restrict V) (p := 2) Finset.univ
      (fun j _ => hGsummand j)
    simpa [Gfun] using h
  let Glp : Lp 𝔼 2 (volume.restrict V) := hG_memLp.toLp Gfun
  have hG_ae : (Glp : 𝔼 → 𝔼) =ᵐ[volume.restrict V] Gfun := hG_memLp.coeFn_toLp
  have hG_apply : ∀ (x : 𝔼) (i : Fin d), Gfun x i = gj i x := by
    intro x i
    have h : (∑ j : Fin d, gj j x • EuclideanSpace.single j (1 : ℝ)).ofLp
        = ∑ j : Fin d, gj j x • (EuclideanSpace.single j (1 : ℝ)).ofLp := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
    show (∑ j : Fin d, gj j x • EuclideanSpace.single j (1 : ℝ)).ofLp i = gj i x
    rw [h, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [PiLp.single_apply]
    · intro b _ hb
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [PiLp.single_apply, if_neg (Ne.symm hb)]
      simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hGlp_norm : ‖Glp‖ ≤ (d : ℝ) * (C₀ * D) := by
    rw [show Glp = hG_memLp.toLp Gfun from rfl, Lp.norm_toLp]
    have h1 : eLpNorm Gfun 2 (volume.restrict V) ≤
        ∑ j : Fin d, eLpNorm (fun x => gj j x • EuclideanSpace.single j (1 : ℝ)) 2
          (volume.restrict V) := by
      have h := eLpNorm_sum_le (μ := volume.restrict V) (p := 2)
        (f := fun j : Fin d => fun x => gj j x • EuclideanSpace.single j (1 : ℝ))
        (s := Finset.univ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have hfun : (∑ i : Fin d, fun x => gj i x • EuclideanSpace.single i (1 : ℝ)) = Gfun := by
        funext x
        rw [Finset.sum_apply]
      rwa [hfun] at h
    have h2 : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        eLpNorm (fun x => gj j x • EuclideanSpace.single j (1 : ℝ)) 2 (volume.restrict V)
          ≤ ENNReal.ofReal (C₀ * D) := by
      intro j _
      have he : eLpNorm (fun x => gj j x • EuclideanSpace.single j (1 : ℝ)) 2
          (volume.restrict V) = eLpNorm (gj j) 2 (volume.restrict V) := by
        refine le_antisymm ?_ ?_
        · exact eLpNorm_mono (hGsummand j).aestronglyMeasurable (fun x => by
            rw [norm_smul, EuclideanSpace.norm_single, Real.norm_eq_abs, Real.norm_eq_abs]
            simp)
        · exact eLpNorm_mono (hgj_memLp j).aestronglyMeasurable (fun x => by
            rw [norm_smul, EuclideanSpace.norm_single, Real.norm_eq_abs, Real.norm_eq_abs]
            simp)
      rw [he]
      exact hgj_enorm j
    have h3 : eLpNorm Gfun 2 (volume.restrict V) ≤ ENNReal.ofReal ((d : ℝ) * (C₀ * D)) := by
      refine h1.trans ?_
      calc ∑ j : Fin d, eLpNorm (fun x => gj j x • EuclideanSpace.single j (1 : ℝ)) 2
            (volume.restrict V)
          ≤ ∑ _j : Fin d, ENNReal.ofReal (C₀ * D) := Finset.sum_le_sum h2
        _ = ENNReal.ofReal ((d : ℝ) * (C₀ * D)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  -- ### Step 5: commutation of weak derivatives: `∂_j g = g_j`
  have hcomm : ∀ j : Fin d, Sobolev.Euclidean.HasWeakPartialDeriv j (gj j) g V := by
    intro j φ hφs hφc hφV
    have hφj_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
      have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hφs.fderiv_right (by simp)
      exact hfd.clm_apply contDiff_const
    have hφj_c : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
      hφc.fderiv_apply ℝ (EuclideanSpace.single j 1)
    have hφj_V : tsupport (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) ⊆ V :=
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans hφV
    have hφk_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ φ x (EuclideanSpace.single k 1)) := by
      have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hφs.fderiv_right (by simp)
      exact hfd.clm_apply contDiff_const
    have hφk_c : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single k 1)) :=
      hφc.fderiv_apply ℝ (EuclideanSpace.single k 1)
    have hφk_V : tsupport (fun x => fderiv ℝ φ x (EuclideanSpace.single k 1)) ⊆ V :=
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single k 1)).trans hφV
    have hA := hg_weak (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1))
      hφj_smooth hφj_c hφj_V
    have hB := (hasWeakPartialDeriv_of_mem_W12 hu.1 j).restrict hVΩ
      (fun x => fderiv ℝ φ x (EuclideanSpace.single k 1)) hφk_smooth hφk_c hφk_V
    have hC := hgj_weak j φ hφs hφc hφV
    have hmixed : ∀ x : 𝔼,
        (fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x)
          (EuclideanSpace.single k 1)
        = (fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x)
          (EuclideanSpace.single j 1) := by
      intro x
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hφs.fderiv_right (by simp)
      have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x := hcd.differentiable (by simp) x
      have hsymm : IsSymmSndFDerivAt ℝ φ x :=
        (hφs.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
      have h1 : fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x
          = (fderiv ℝ (fderiv ℝ φ) x).flip (EuclideanSpace.single j 1) := by
        have := fderiv_clm_apply (c := fderiv ℝ φ)
          (u := fun _ : 𝔼 => EuclideanSpace.single j (1 : ℝ)) hdiff (differentiableAt_const _)
        simpa using this
      have h2 : fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x
          = (fderiv ℝ (fderiv ℝ φ) x).flip (EuclideanSpace.single k 1) := by
        have := fderiv_clm_apply (c := fderiv ℝ φ)
          (u := fun _ : 𝔼 => EuclideanSpace.single k (1 : ℝ)) hdiff (differentiableAt_const _)
        simpa using this
      rw [h1, h2, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
      exact hsymm.eq (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)
    have hInt_eq : ∫ x in V,
          u.fst x * (fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x)
            (EuclideanSpace.single k 1)
        = ∫ x in V,
          u.fst x * (fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x)
            (EuclideanSpace.single j 1) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hmixed x]
    have hAg : ∫ x in V, g x * (fderiv ℝ φ x) (EuclideanSpace.single j 1)
        = - ∫ x in V, u.fst x *
            (fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x)
            (EuclideanSpace.single k 1) := by
      rw [hA]; ring
    have hBg : ∫ x in V, u.fst x *
            (fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x)
            (EuclideanSpace.single j 1)
        = - ∫ x in V, (fun x => u.snd x j) x * (fderiv ℝ φ x) (EuclideanSpace.single k 1) := by
      rw [hB]
    -- note `hB : A = - W`; we need `-A = W`
    calc ∫ x in V, g x * (fderiv ℝ φ x) (EuclideanSpace.single j 1)
        = - ∫ x in V, u.fst x *
            (fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x)
            (EuclideanSpace.single k 1) := hAg
      _ = - ∫ x in V, u.fst x *
            (fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x)
            (EuclideanSpace.single j 1) := by rw [hInt_eq]
      _ = ∫ x in V, (fun x => u.snd x j) x * (fderiv ℝ φ x) (EuclideanSpace.single k 1) := by
          rw [hBg, neg_neg]
      _ = - ∫ x in V, gj j x * φ x := hC
  -- ### Step 6: assemble the `W^{1,2}` pair
  let v' : L2Pair volume V := WithLp.toLp 2 (glp, Glp)
  have hv'_fst : v'.fst = glp := rfl
  have hv'_snd : v'.snd = Glp := rfl
  have hdecomp : ∀ (ψ : 𝔼 → ℝ) (x : 𝔼) (w : 𝔼),
      fderiv ℝ ψ x w = ∑ j : Fin d, w j * fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ)) := by
    intro ψ x w
    have hw : w = ∑ j : Fin d, w j • EuclideanSpace.single j (1 : ℝ) := by
      apply PiLp.ext
      intro i
      show w.ofLp i = (∑ j : Fin d, w j • EuclideanSpace.single j (1 : ℝ)).ofLp i
      have h : (∑ j : Fin d, w j • EuclideanSpace.single j (1 : ℝ)).ofLp
          = ∑ j : Fin d, w j • (EuclideanSpace.single j (1 : ℝ)).ofLp := by
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
      rw [h, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · simp [PiLp.single_apply]
      · intro b _ hb
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [PiLp.single_apply, if_neg (Ne.symm hb)]
        simp
      · intro hi; exact absurd (Finset.mem_univ i) hi
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  have hmv : ∀ (φ : 𝔼 → ℝ) (_ : IsTestFn V φ) (w : 𝔼),
      ∫ x in V, v'.fst x * fderiv ℝ φ x w = -∫ x in V, φ x * ⟪v'.snd x, w⟫_ℝ := by
    intro φ hφ w
    have h1 : ∫ x in V, v'.fst x * fderiv ℝ φ x w = ∫ x in V, g x * fderiv ℝ φ x w := by
      refine integral_congr_ae ?_
      filter_upwards [hglp_ae] with x hx
      rw [hv'_fst, hx]
    have h2 : ∫ x in V, φ x * ⟪v'.snd x, w⟫_ℝ = ∫ x in V, φ x * ⟪Gfun x, w⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hG_ae] with x hx
      rw [hv'_snd, hx]
    rw [h1, h2]
    have hstep0 : ∫ x in V, g x * fderiv ℝ φ x w
        = ∫ x in V, g x * ∑ j : Fin d, w j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hdecomp φ x w]
    rw [hstep0]
    -- integrability of each summand
    have hint : ∀ j : Fin d, Integrable (fun x => g x *
        (w j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)))) (volume.restrict V) := by
      intro j
      have hprod := integrable_mul_of_memLp_two hg_memLp
        (hφ.memLp_fderiv_apply (μ := volume) (EuclideanSpace.single j (1 : ℝ)) 2 V)
      exact (hprod.const_mul (w j)).congr (Eventually.of_forall fun x => by ring)
    have hstep : ∫ x in V, g x * ∑ j : Fin d, w j *
          fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))
        = ∑ j : Fin d, ∫ x in V, g x * (w j *
            fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) := by
      have h := integral_finset_sum (s := (Finset.univ : Finset (Fin d)))
        (f := fun j x => g x * (w j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))))
        (fun j _ => hint j)
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Finset.mul_sum]
    rw [hstep]
    have hsum : ∀ j : Fin d, ∫ x in V, g x * (w j *
          fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)))
        = - w j * ∫ x in V, gj j x * φ x := by
      intro j
      have e : ∫ x in V, g x * (w j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)))
          = w j * ∫ x in V, g x * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [e, hcomm j φ hφ.contDiff hφ.hasCompactSupport hφ.tsupport_subset]
      ring
    simp_rw [hsum]
    -- now: `∑ j, -w j * ∫ gj j φ = - ∫ φ * ⟪Gfun, w⟫`
    have hGinner : ∀ x : 𝔼, ⟪Gfun x, w⟫_ℝ = ∑ j : Fin d, w j * gj j x := by
      intro x
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hG_apply x j]
      simp [mul_comm]
    have hint2 : ∀ j : Fin d, Integrable (fun x => w j * (φ x * gj j x))
        (volume.restrict V) := by
      intro j
      have hprod := integrable_mul_of_memLp_two (hφ.memLp (μ := volume) 2 V) (hgj_memLp j)
      exact hprod.const_mul (w j)
    have hfin : ∫ x in V, φ x * ⟪Gfun x, w⟫_ℝ
        = ∑ j : Fin d, (w j * ∫ x in V, φ x * gj j x) := by
      have h : ∫ x in V, φ x * ⟪Gfun x, w⟫_ℝ
          = ∫ x in V, ∑ j : Fin d, w j * (φ x * gj j x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hGinner x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h]
      have h' := integral_finset_sum (s := (Finset.univ : Finset (Fin d)))
        (f := fun j x => w j * (φ x * gj j x)) (fun j _ => hint2 j)
      rw [h']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
    rw [hfin, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hswap : ∫ x in V, gj j x * φ x = ∫ x in V, φ x * gj j x :=
      integral_congr_ae (μ := volume.restrict V) (Eventually.of_forall fun x => by ring)
    rw [hswap]; ring
  have hv'W12 : v' ∈ W12 volume V := mem_W12_of_integral hmv
  have hv'_weak : Sobolev.Euclidean.HasWeakPartialDeriv k (v'.fst : 𝔼 → ℝ)
      (u.fst : 𝔼 → ℝ) V := by
    intro φ hφs hφc hφV
    have hcongr : ∫ x in V, (v'.fst : 𝔼 → ℝ) x * φ x = ∫ x in V, g x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hglp_ae] with x hx
      rw [hv'_fst, hx]
    rw [hcongr]
    exact hg_weak φ hφs hφc hφV
  have hC_ge_C₀ : C₀ ≤ C := by
    show C₀ ≤ ((d : ℝ) + 1) * C₀
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [hC₀pos]
  have hC_ge_dC₀ : (d : ℝ) * C₀ ≤ C := by
    show (d : ℝ) * C₀ ≤ ((d : ℝ) + 1) * C₀
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [hC₀pos]
  refine ⟨v', hv'W12, hv'_weak, ?_, ?_⟩
  · rw [hv'_fst]
    calc ‖glp‖ ≤ C₀ * D := hglp_norm
      _ ≤ C * D := mul_le_mul_of_nonneg_right hC_ge_C₀ hD0
  · rw [hv'_snd]
    calc ‖Glp‖ ≤ (d : ℝ) * (C₀ * D) := hGlp_norm
      _ = ((d : ℝ) * C₀) * D := by ring
      _ ≤ C * D := mul_le_mul_of_nonneg_right hC_ge_dC₀ hD0

/-- **Tangential regularity for the cone Laplacian in a Euclidean direction `s_i`.**

If `u` is a weak solution of `-div((coneCoeff β e) ∇u) = f` on `Ω`, then for every Euclidean
direction `s_i = e (Sum.inr i)` the derivative `∂_{s_i} u` is in `W^{1,2}(V)` with the
quantitative bound of `tangential_regularity`. -/
theorem tangential_regularity_coneCoeff
    {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (i : ι)
    {Ω U V : Set 𝔼} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hV : IsOpen V) (hVc : IsCompact (closure V))
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hroomU : cthickening h₀ (closure U) ⊆ Ω)
    (hroomV : cthickening h₀ (closure V) ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Lp ℝ 2 (volume.restrict Ω)) (u : L2Pair volume Ω),
      (coneCoeff β e).IsWeakSolution f u →
      ∃ v' : L2Pair volume V, v' ∈ W12 volume V ∧
        Sobolev.Euclidean.HasWeakPartialDeriv (e (Sum.inr i)) (v'.fst : 𝔼 → ℝ)
          (u.fst : 𝔼 → ℝ) V ∧
        ‖v'.fst‖ ≤ C * (‖f‖ + ‖u‖ + ‖u.snd‖) ∧
        ‖v'.snd‖ ≤ C * (‖f‖ + ‖u‖ + ‖u.snd‖) := by
  refine tangential_regularity hΩ hΩb hU hV hVc hh₀ hroomU hroomV (k := e (Sum.inr i)) ?_
  intro t x
  exact coneCoeffA_add_eucl β e i t x

end ConicalKahler.Sobolev



@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal NNReal

namespace ConicalKahler.Sobolev
namespace M9

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma isTestFn_fderiv_apply {Ω : Set 𝔼} {φ : 𝔼 → ℝ} (hφ : IsTestFn Ω φ) (w : 𝔼) :
    IsTestFn Ω (fun x => fderiv ℝ φ x w) where
  contDiff := (hφ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  hasCompactSupport := hφ.hasCompactSupport_fderiv_apply w
  tsupport_subset := (tsupport_fderiv_apply_subset ℝ w).trans hφ.tsupport_subset

lemma integral_inner_gradient_eq_sum [NeZero d] {Ω : Set 𝔼} (v : L2Pair volume Ω)
    {φ : 𝔼 → ℝ} (hφ : IsTestFn Ω φ) :
    (∫ x in Ω, ⟪v.snd x, gradient φ x⟫_ℝ) =
      ∑ j : Fin d, ∫ x in Ω, v.snd x j * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
  have hint : ∀ j : Fin d, Integrable
      (fun x => v.snd x j * fderiv ℝ φ x (EuclideanSpace.single j 1))
      (volume.restrict Ω) := by
    intro j
    exact integrable_mul_of_memLp_two (memLp_snd_apply v j)
      (hφ.memLp_fderiv_apply (μ := volume) _ 2 Ω)
  rw [← integral_finsetSum _ fun j _ => hint j]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradient_apply_single_eq,
    mul_comm]

lemma hasWeakPartialDeriv_congr_function_ae {Ω : Set 𝔼} {k : Fin d}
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

lemma hasWeakPartialDeriv_of_contDiffOn {Ω : Set 𝔼} (hΩ : IsOpen Ω) {u : 𝔼 → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) (k : Fin d) :
    Sobolev.Euclidean.HasWeakPartialDeriv k
      (fun x => fderiv ℝ u x (EuclideanSpace.single k 1)) u Ω := by
  intro φ hφ hφc hφΩ
  let hφ' : IsTestFn Ω φ := ⟨hφ, hφc, hφΩ⟩
  have h := setIntegral_mul_fderiv_eq_neg_of_contDiffOn (Ω := Ω) (U := Ω) (μ := volume)
    hΩ (Subset.rfl) hu hφ' (EuclideanSpace.single k 1)
  simpa only [mul_comm] using h

lemma fderiv_directional_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 3 u z) (b c : E) :
    fderiv ℝ (fun x => fderiv ℝ u x c) z b = fderiv ℝ (fderiv ℝ u) z b c := by
  have hD1 : ContDiffAt ℝ 2 (fderiv ℝ u) z := hu.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) z := hD1.differentiableAt (by norm_num)
  rw [fderiv_clm_apply hdiff (differentiableAt_const c)]
  simp

lemma fderiv_directional_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 3 u z) (b c : E) :
    fderiv ℝ (fun x => fderiv ℝ u x c) z b =
      fderiv ℝ (fun x => fderiv ℝ u x b) z c := by
  rw [fderiv_directional_apply hu, fderiv_directional_apply hu]
  exact (hu.isSymmSndFDerivAt (by norm_num)).eq b c

lemma hasWeakPartialDeriv_snd_of_directional [NeZero d] {Ω : Set 𝔼}
    {v w : L2Pair volume Ω} (hv : v ∈ W12 volume Ω) (hw : w ∈ W12 volume Ω)
    {k : Fin d} (hdir : Sobolev.Euclidean.HasWeakPartialDeriv k
      (w.fst : 𝔼 → ℝ) (v.fst : 𝔼 → ℝ) Ω) (j : Fin d) :
    Sobolev.Euclidean.HasWeakPartialDeriv k (fun x => w.snd x j) (fun x => v.snd x j) Ω := by
  intro φ hφ hφc hφΩ
  let hφ' : IsTestFn Ω φ := ⟨hφ, hφc, hφΩ⟩
  let ek : 𝔼 := EuclideanSpace.single k 1
  let ej : 𝔼 := EuclideanSpace.single j 1
  have hA := integral_fst_mul_fderiv hv (isTestFn_fderiv_apply hφ' ek) ej
  have hB := hdir (fun x => fderiv ℝ φ x ej)
    (isTestFn_fderiv_apply hφ' ej).contDiff
    (isTestFn_fderiv_apply hφ' ej).hasCompactSupport
    (isTestFn_fderiv_apply hφ' ej).tsupport_subset
  have hC := integral_fst_mul_fderiv hw hφ' ej
  have hleft : (∫ x in Ω, v.fst x * fderiv ℝ (fun y => fderiv ℝ φ y ek) x ej) =
      ∫ x in Ω, v.fst x * fderiv ℝ (fun y => fderiv ℝ φ y ej) x ek := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change v.fst x * fderiv ℝ (fun y => fderiv ℝ φ y ek) x ej =
      v.fst x * fderiv ℝ (fun y => fderiv ℝ φ y ej) x ek
    rw [fderiv_directional_comm (u := φ) (z := x) (hφ.contDiffAt.of_le (by norm_num))]
  rw [hleft] at hA
  simp only [ek, ej, ← snd_apply_eq_inner] at hA hC
  rw [hC] at hB
  simp only [neg_neg] at hB
  have h := hA.symm.trans hB
  simp only [mul_comm] at h ⊢
  linarith

lemma isWeakSolution_directional_empty [NeZero d] [IsEmpty κ]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {v w : L2Pair volume Ω} (hvW : v ∈ W12 volume Ω) (hwW : w ∈ W12 volume Ω)
    {k : Fin d} (hdir : Sobolev.Euclidean.HasWeakPartialDeriv k
      (w.fst : 𝔼 → ℝ) (v.fst : 𝔼 → ℝ) Ω)
    {F Df : Lp ℝ 2 (volume.restrict Ω)} {f : 𝔼 → ℝ}
    (hv : (coneCoeff β e).IsWeakSolution F v)
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] f)
    (hDf : (Df : 𝔼 → ℝ) =ᵐ[volume.restrict Ω]
      fun x => fderiv ℝ f x (EuclideanSpace.single k 1))
    (hf : ContDiffOn ℝ 1 f Ω) :
    (coneCoeff β e).IsWeakSolution Df w := by
  rw [CoeffField.isWeakSolution_iff] at hv ⊢
  refine ⟨hwW, ?_⟩
  intro φ hφ
  have horig := hv.2 _ (isTestFn_fderiv_apply hφ (EuclideanSpace.single k 1))
  simp only [m5_coneCoeff_A_empty, ContinuousLinearMap.id_apply] at horig ⊢
  rw [integral_inner_gradient_eq_sum v
    (isTestFn_fderiv_apply hφ (EuclideanSpace.single k 1))] at horig
  rw [integral_inner_gradient_eq_sum w hφ]
  have hterm (j : Fin d) :
      (∫ x in Ω, v.snd x j * fderiv ℝ
        (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x (EuclideanSpace.single j 1)) =
      -∫ x in Ω, w.snd x j * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
    have hs := hasWeakPartialDeriv_snd_of_directional hvW hwW hdir j
      (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1))
      (isTestFn_fderiv_apply hφ (EuclideanSpace.single j 1)).contDiff
      (isTestFn_fderiv_apply hφ (EuclideanSpace.single j 1)).hasCompactSupport
      (isTestFn_fderiv_apply hφ (EuclideanSpace.single j 1)).tsupport_subset
    have hcomm : (fun x => v.snd x j * fderiv ℝ
        (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x (EuclideanSpace.single j 1)) =ᵐ[volume.restrict Ω]
        (fun x => v.snd x j * fderiv ℝ
        (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single k 1)) := by
      refine Eventually.of_forall fun x => ?_
      change v.snd x j * fderiv ℝ
        (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x (EuclideanSpace.single j 1) = _
      rw [fderiv_directional_comm (u := φ) (z := x) (hφ.contDiff.contDiffAt.of_le (by norm_num))]
    rw [integral_congr_ae hcomm]
    exact hs
  have hsum : (∑ j : Fin d, ∫ x in Ω, v.snd x j * fderiv ℝ
        (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x (EuclideanSpace.single j 1)) =
      -∑ j : Fin d, ∫ x in Ω, w.snd x j * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
    calc
      _ = ∑ j : Fin d, -∫ x in Ω, w.snd x j * fderiv ℝ φ x (EuclideanSpace.single j 1) :=
        Finset.sum_congr rfl fun j _ => hterm j
      _ = _ := by rw [Finset.sum_neg_distrib]
  have hFint : (∫ x in Ω, F x * fderiv ℝ φ x (EuclideanSpace.single k 1)) =
      ∫ x in Ω, f x * fderiv ℝ φ x (EuclideanSpace.single k 1) := by
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    rw [hx]
  have hbp := setIntegral_mul_fderiv_eq_neg_of_contDiffOn (Ω := Ω) (U := Ω) (μ := volume)
    hΩ (Subset.rfl) hf hφ (EuclideanSpace.single k 1)
  have hDfint : (∫ x in Ω, fderiv ℝ f x (EuclideanSpace.single k 1) * φ x) =
      ∫ x in Ω, Df x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hDf] with x hx
    rw [hx]
  rw [hsum, hFint, hbp, hDfint] at horig
  exact neg_injective horig

lemma exists_local_holder_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsOpen s) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f s)
    {α : ℝ} (hα1 : α ≤ 1) (x : E) (hx : x ∈ s) :
    ∃ r > 0, ∃ H : ℝ, ∀ z ∈ ball x r, ∀ z' ∈ ball x r,
      |f z - f z'| ≤ H * ‖z - z'‖ ^ α := by
  have hf1 : ContDiffAt ℝ 1 f x :=
    (hf.contDiffAt (hs.mem_nhds hx)).of_le (by norm_num)
  obtain ⟨L, t, ht, hLip⟩ := hf1.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
  let r' : ℝ := min r 1 / 2
  have hr' : 0 < r' := by dsimp [r']; positivity
  have hr'r : r' ≤ r := by dsimp [r']; linarith [min_le_left r 1]
  have hr'half : r' ≤ 1 / 2 := by dsimp [r']; linarith [min_le_right r 1]
  refine ⟨r', hr', (L : ℝ), ?_⟩
  intro z hz z' hz'
  have hzt : z ∈ t := hball (Metric.ball_subset_ball hr'r hz)
  have hz't : z' ∈ t := hball (Metric.ball_subset_ball hr'r hz')
  have hzdist : dist z x < r' := by simpa only [mem_ball] using hz
  have hz'dist : dist z' x < r' := by simpa only [mem_ball] using hz'
  have hδ : dist z z' ≤ 1 := by
    calc
      dist z z' ≤ dist z x + dist x z' := dist_triangle _ _ _
      _ = dist z x + dist z' x := by rw [dist_comm x z']
      _ ≤ 1 := by linarith
  calc
    |f z - f z'| = dist (f z) (f z') := (Real.dist_eq _ _).symm
    _ ≤ (L : ℝ) * dist z z' := hLip.dist_le_mul z hzt z' hz't
    _ ≤ (L : ℝ) * dist z z' ^ α :=
      mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one dist_nonneg hδ hα1) L.coe_nonneg
    _ = (L : ℝ) * ‖z - z'‖ ^ α := by rw [dist_eq_norm]

lemma contDiffOn_two_directional_of_tangential [NeZero d] [IsEmpty κ]
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω U : Set 𝔼} {x : 𝔼} {r h₀ : ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hr : 0 < r) (hh₀ : 0 < h₀)
    (hroomU : cthickening h₀ (closure U) ⊆ Ω)
    (hroomV : cthickening h₀ (closure (ball x r)) ⊆ U)
    (hVΩ : closedBall x r ⊆ Ω)
    {u f : 𝔼 → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    {F : Lp ℝ 2 (volume.restrict Ω)} (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] f)
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    (huv : (v.fst : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] u) (k : Fin d) :
    ContDiffOn ℝ 2 (fun y => fderiv ℝ u y (EuclideanSpace.single k 1)) (ball x r) := by
  have hVball : ball x r ⊆ Ω := Metric.ball_subset_closedBall.trans hVΩ
  have hVc : IsCompact (closure (ball x r)) :=
    (isCompact_closedBall x r).of_isClosed_subset _root_.isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hA : ∀ (t : ℝ) (y : 𝔼), (coneCoeff β e).A (y + t • ek k) = (coneCoeff β e).A y := by
    intro t y
    rw [m5_coneCoeff_A_empty, m5_coneCoeff_A_empty]
  obtain ⟨C, hCpos, hC⟩ := tangential_regularity (c := coneCoeff β e)
    hΩ hΩb hU Metric.isOpen_ball hVc hh₀ hroomU hroomV hA
  obtain ⟨w, hwW, hdir, hb₁, hb₂⟩ := hC F v hv
  let vV : L2Pair volume (ball x r) := L2Pair.restrict hVball v
  let FV : Lp ℝ 2 (volume.restrict (ball x r)) := restrictLp hVball F
  have huvV : (vV.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x r)] u := by
    have h0 := restrictLp_ae hVball v.fst
    have h1 := ae_restrict_of_ae_restrict_of_subset hVball huv
    filter_upwards [h0, h1] with y hy0 hy1
    simpa [vV] using hy0.trans hy1
  have hFV : (FV : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x r)] f := by
    have h0 := restrictLp_ae hVball F
    have h1 := ae_restrict_of_ae_restrict_of_subset hVball hF
    filter_upwards [h0, h1] with y hy0 hy1
    simpa [FV] using hy0.trans hy1
  have hdirV : Sobolev.Euclidean.HasWeakPartialDeriv k
      (w.fst : 𝔼 → ℝ) (vV.fst : 𝔼 → ℝ) (ball x r) := by
    apply hasWeakPartialDeriv_congr_function_ae (g := (vV.fst : 𝔼 → ℝ)) ?_ hdir
    have h0 := restrictLp_ae hVball v.fst
    filter_upwards [h0] with y hy
    simpa [vV] using hy.symm
  have hvV : (coneCoeff β e).IsWeakSolution FV vV := by
    simpa [vV, FV] using hv.restrict hVball
  have hdf_smooth : ContDiffOn ℝ ∞
      (fun y => fderiv ℝ f y (EuclideanSpace.single k 1)) Ω :=
    (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hdf_mem : MemLp (fun y => fderiv ℝ f y (EuclideanSpace.single k 1)) 2
      (volume.restrict (ball x r)) :=
    m5_memLp_ball_of_continuousOn hr (hdf_smooth.continuousOn.mono hVΩ)
  let Df : Lp ℝ 2 (volume.restrict (ball x r)) := hdf_mem.toLp _
  have hDf : (Df : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x r)]
      fun y => fderiv ℝ f y (EuclideanSpace.single k 1) := by
    simpa [Df] using hdf_mem.coeFn_toLp
  have hfV1 : ContDiffOn ℝ 1 f (ball x r) := (hf.mono hVball).of_le (by norm_num)
  have hwSol : (coneCoeff β e).IsWeakSolution Df w :=
    isWeakSolution_directional_empty β e Metric.isOpen_ball hvV.1 hwW hdirV hvV hFV hDf hfV1
  let gmodel : RealConeModel κ ι → ℝ :=
    fun y => fderiv ℝ f (coordIso e y) (EuclideanSpace.single k 1)
  have hFsol : (Df : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x r)]
      fun y => gmodel ((coordIso e).symm y) := by
    simpa [gmodel] using hDf
  have hgmodel : ContDiffOn ℝ ∞ gmodel
      (coordIso e ⁻¹' ball x r ∩ regularModel κ ι) := by
    have hcomp := hdf_smooth.comp (coordIso e).contDiff.contDiffOn
      (show MapsTo (coordIso e) (coordIso e ⁻¹' ball x r ∩ regularModel κ ι) Ω from
        fun y hy => hVball hy.1)
    simpa [gmodel, Function.comp_def] using hcomp
  have hSopen : IsOpen (coordIso e ⁻¹' ball x r ∩ regularModel κ ι) :=
    (Metric.isOpen_ball.preimage (coordIso e).continuous).inter isOpen_regularModel
  obtain ⟨W, hWrep⟩ := exists_isRep_empty (κ := κ) (ι := ι) (d := d) hd β hβ e
    (Ω := ball x r) Metric.isOpen_ball (α := (1 : ℝ) / 2) (by norm_num) (by norm_num)
    (f := gmodel) (fun y hy => exists_local_holder_of_contDiffOn hSopen hgmodel
      (by norm_num : (1 : ℝ) / 2 ≤ 1) y hy)
    (F := Df) hFsol hwSol
  let Wcoord : 𝔼 → ℝ := fun y => W ((coordIso e).symm y)
  have hWae : (w.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x r)] Wcoord := by
    simpa [Wcoord] using hWrep.ae_eq
  have hWC2 : ContDiffOn ℝ 2 Wcoord (ball x r) := by
    have hmaps : MapsTo (coordIso e).symm (ball x r)
        (coordIso e ⁻¹' ball x r ∩ regularModel κ ι) := by
      intro y hy
      refine ⟨?_, ?_⟩
      · simpa using hy
      · rw [m5_regularModel_empty]
        exact mem_univ _
    have hcomp := hWrep.contDiffOn.comp (coordIso e).symm.contDiff.contDiffOn hmaps
    simpa [Wcoord, Function.comp_def] using hcomp
  have hdirU : Sobolev.Euclidean.HasWeakPartialDeriv k
      (w.fst : 𝔼 → ℝ) u (ball x r) :=
    hasWeakPartialDeriv_congr_function_ae huvV hdirV
  have huV1 : ContDiffOn ℝ 1 u (ball x r) := (hu.mono hVball).of_le (by norm_num)
  have hclassical := hasWeakPartialDeriv_of_contDiffOn Metric.isOpen_ball huV1 k
  have huD : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hducontClosed : ContinuousOn (fun y => fderiv ℝ u y (EuclideanSpace.single k 1))
      (closedBall x r) := (huD.continuousOn.clm_apply continuousOn_const).mono hVΩ
  have hducont : ContinuousOn (fun y => fderiv ℝ u y (EuclideanSpace.single k 1)) (ball x r) :=
    hducontClosed.mono Metric.ball_subset_closedBall
  have hdu_mem : MemLp (fun y => fderiv ℝ u y (EuclideanSpace.single k 1)) 2
      (volume.restrict (ball x r)) := m5_memLp_ball_of_continuousOn hr hducontClosed
  have hae : (w.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x r)]
      fun y => fderiv ℝ u y (EuclideanSpace.single k 1) :=
    Sobolev.Euclidean.HasWeakPartialDeriv.ae_eq Metric.isOpen_ball hdirU hclassical
      ((Lp.memLp w.fst).locallyIntegrable (by norm_num))
      (hdu_mem.locallyIntegrable (by norm_num))
  have hAe : Wcoord =ᵐ[volume.restrict (ball x r)]
      fun y => fderiv ℝ u y (EuclideanSpace.single k 1) := hWae.symm.trans hae
  have heq : EqOn Wcoord (fun y => fderiv ℝ u y (EuclideanSpace.single k 1)) (ball x r) :=
    Measure.eqOn_open_of_ae_eq hAe Metric.isOpen_ball hWC2.continuousOn hducont
  exact hWC2.congr fun y hy => (heq hy).symm

lemma contDiffOn_three_coord_empty [NeZero d] [IsEmpty κ]
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {u f : 𝔼 → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    {F : Lp ℝ 2 (volume.restrict Ω)} (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] f)
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    (huv : (v.fst : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] u) :
    ContDiffOn ℝ 3 u Ω := by
  have hdir : ∀ k : Fin d, ContDiffOn ℝ 2
      (fun y => fderiv ℝ u y (EuclideanSpace.single k 1)) Ω := by
    intro k
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hΩ x hx
    let U : Set 𝔼 := ball x (R / 2)
    let V : Set 𝔼 := ball x (R / 4)
    have hR2 : 0 < R / 2 := by positivity
    have hR4 : 0 < R / 4 := by positivity
    have hUsub : closure U ⊆ ball x R := by
      refine Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball ?_)
      linarith
    have hVsubU : closure V ⊆ U := by
      refine Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball ?_)
      linarith
    have hUc : IsCompact (closure U) :=
      (isCompact_closedBall x (R / 2)).of_isClosed_subset _root_.isClosed_closure
        Metric.closure_ball_subset_closedBall
    have hVc : IsCompact (closure V) :=
      (isCompact_closedBall x (R / 4)).of_isClosed_subset _root_.isClosed_closure
        Metric.closure_ball_subset_closedBall
    obtain ⟨hU0, hU0pos, hUroom⟩ :=
      hUc.exists_cthickening_subset_open Metric.isOpen_ball hUsub
    obtain ⟨hV0, hV0pos, hVroom⟩ :=
      hVc.exists_cthickening_subset_open Metric.isOpen_ball hVsubU
    let h₀ : ℝ := min hU0 hV0
    have hh₀ : 0 < h₀ := lt_min hU0pos hV0pos
    have hroomU : cthickening h₀ (closure U) ⊆ ball x R :=
      (cthickening_mono (min_le_left _ _) _).trans hUroom
    have hroomV : cthickening h₀ (closure V) ⊆ U :=
      (cthickening_mono (min_le_right _ _) _).trans hVroom
    have hVΩ : closedBall x (R / 4) ⊆ ball x R :=
      Metric.closedBall_subset_ball (by linarith)
    let vR : L2Pair volume (ball x R) := L2Pair.restrict hRsub v
    let FR : Lp ℝ 2 (volume.restrict (ball x R)) := restrictLp hRsub F
    have hFR : (FR : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x R)] f := by
      have h0 := restrictLp_ae hRsub F
      have h1 := ae_restrict_of_ae_restrict_of_subset hRsub hF
      filter_upwards [h0, h1] with y hy0 hy1
      simpa [FR] using hy0.trans hy1
    have huvR : (vR.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x R)] u := by
      have h0 := restrictLp_ae hRsub v.fst
      have h1 := ae_restrict_of_ae_restrict_of_subset hRsub huv
      filter_upwards [h0, h1] with y hy0 hy1
      simpa [vR] using hy0.trans hy1
    have hvR : (coneCoeff β e).IsWeakSolution FR vR := by
      simpa [vR, FR] using hv.restrict hRsub
    have hlocal := contDiffOn_two_directional_of_tangential hd β hβ e
      (Ω := ball x R) (U := U) (x := x) (r := R / 4) (h₀ := h₀)
      Metric.isOpen_ball Metric.isBounded_ball Metric.isOpen_ball hR4 hh₀
      hroomU hroomV hVΩ (hu.mono hRsub) (hf.mono hRsub) hFR hvR huvR k
    refine ⟨V, Metric.isOpen_ball, Metric.mem_ball_self hR4, ?_⟩
    exact hlocal.mono inter_subset_right
  have hD : ContDiffOn ℝ 2 (fderiv ℝ u) Ω := by
    rw [contDiffOn_clm_apply]
    intro y
    have heq : (fun x => fderiv ℝ u x y) =
        (fun x => ∑ k : Fin d, y k * fderiv ℝ u x (EuclideanSpace.single k 1)) := by
      funext x
      exact fderiv_eq_sum_coord x y
    rw [heq]
    exact ContDiffOn.sum fun k _ => contDiffOn_const.mul (hdir k)
  change ContDiffOn ℝ (2 + 1) u Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨hu.differentiableOn (by norm_num), by simp, hD⟩

theorem m9_contDiffOn_three_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) {f : RealConeModel κ ι → ℝ}
    (hf : ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι))
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    ContDiffOn ℝ 3 U (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
  let u : 𝔼 → ℝ := fun x => U ((coordIso e).symm x)
  let fc : 𝔼 → ℝ := fun x => f ((coordIso e).symm x)
  have hmaps : MapsTo (coordIso e).symm Ω (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · simpa using hx
    · rw [m5_regularModel_empty]
      exact mem_univ _
  have hu : ContDiffOn ℝ 2 u Ω := by
    have hcomp := hU.contDiffOn.comp (coordIso e).symm.contDiff.contDiffOn hmaps
    simpa [u, Function.comp_def] using hcomp
  have huv : (v.fst : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] u := by
    simpa [u] using hU.ae_eq
  have hfcoord : ContDiffOn ℝ ∞ fc Ω := by
    have hcomp := hf.comp (coordIso e).symm.contDiff.contDiffOn hmaps
    simpa [fc, Function.comp_def] using hcomp
  have hFcoord : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fc := by
    simpa [fc] using hF
  have hu3 : ContDiffOn ℝ 3 u Ω :=
    contDiffOn_three_coord_empty hd β hβ e hΩ hu hfcoord hFcoord hv huv
  have hmaps' : MapsTo (coordIso e) (coordIso e ⁻¹' Ω ∩ regularModel κ ι) Ω :=
    fun y hy => hy.1
  have hcomp := hu3.comp (coordIso e).contDiff.contDiffOn hmaps'
  simpa [u, Function.comp_def] using hcomp

end M9
end ConicalKahler.Sobolev

namespace ConicalKahler.Sobolev

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem IsRep.contDiffOn_three_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ} (hf : ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι))
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    ContDiffOn ℝ 3 U (coordIso e ⁻¹' Ω ∩ regularModel κ ι) :=
  M9.m9_contDiffOn_three_empty hd β hβ e hΩ hf hF hv hU

end ConicalKahler.Sobolev
