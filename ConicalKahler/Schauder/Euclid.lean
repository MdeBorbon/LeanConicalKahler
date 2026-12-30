module

public import ConicalKahler.Schauder.VertexAt
public import ConicalKahler.Schauder.ExpansionC2
public import ConicalKahler.Schauder.Telescope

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


theorem exists_isRep_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {Ω : Set 𝔼} (hΩ : IsOpen Ω) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {f : RealConeModel κ ι → ℝ}
    (hf : ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α)
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) : ∃ U, IsRep e v U := by sorry

theorem IsRep.contDiffOn_three_empty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) [IsEmpty κ] {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ} (hf : ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι))
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    ContDiffOn ℝ 3 U (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by sorry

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
