module

public import ConicalKahler.Schauder.VertexAt
public import ConicalKahler.Schauder.FlattenTransport
public import ConicalKahler.Schauder.Regularity
public import ConicalKahler.Schauder.ExplicitH2Bounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pointwise bounds for harmonic functions

`harmonic_bound` is proved by induction on the number of cone factors: far from the singular set
one factor is flattened (`harmonicBound_far`), near it the expansion at the vertex point is
subtracted (`harmonicBound_near`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### `harmonic_bound` -/

/-- The bounds of `harmonic_bound` at the centre `p` of a ball of radius `R`. -/
def HarmonicBoundAt (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (C : ℝ)
    (p : RealConeModel κ ι) (R : ℝ) : Prop :=
  ∀ (h : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
    (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
    |U p| ≤ C * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
    ‖fderiv ℝ U p‖ ≤ C * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
    ∀ D : D2Op β ι, |D.eval U p| ≤ C * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R)

/-- The vertex point `p₀` below `p`: all cone components are set to `0`. -/
def vertexOf (p : RealConeModel κ ι) : RealConeModel κ ι := ofCones (fun _ => 0) p.eucl

theorem norm_sub_vertexOf_le {p : RealConeModel κ ι} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (h : ∀ a, ‖p.cone a‖ ≤ ϱ) : ‖p - vertexOf p‖ ≤ Fintype.card κ * ϱ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [RealConeModel.norm_sub_sq_eq]
  simp only [vertexOf, cone_ofCones, eucl_ofCones, sub_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
  calc ∑ a, ‖p.cone a‖ ^ 2 ≤ ∑ _a : κ, ϱ ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2
    _ = Fintype.card κ * ϱ ^ 2 := by simp
    _ ≤ (Fintype.card κ * ϱ) ^ 2 := by
        rw [mul_pow]
        gcongr
        rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
        · simp [h0]
        · have : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
          nlinarith

/-- Bounds for the explicit harmonic functions of degree `≤ 2`, item (1b) of the plan.
The space is finite-dimensional, so the bounds hold on the unit ball (as in `corollary_3_5`; for `κ`
empty see `m5_explicitH2_scaled_bounds_empty`); then use dilations (`comp_smul_mem_explicitH2`). -/
theorem explicitH2_bounds [NeZero d] (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ explicitH2 (ι := ι) β, ∀ R : ℝ, 0 < R →
      (∀ y ∈ ball (0 : RealConeModel κ ι) R ∩ regularModel κ ι,
        ContDiffAt ℝ 2 P y ∧
        |P y| ≤ C * √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R) R) ∧
        ‖fderiv ℝ P y‖ ≤
          C * R⁻¹ * √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R) R)) ∧
      (∀ D : D2Op β ι, ∃ τ : ℝ,
        |τ| ≤ C * R⁻¹ ^ 2 * √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R) R) ∧
        ∀ y ∈ regularModel κ ι, D.eval P y = τ) ∧
      (∀ i : ι, ∀ y ∈ regularModel κ ι, ∀ y' ∈ regularModel κ ι,
        |fderiv ℝ P y (EuclideanSpace.single (Sum.inr i) 1) -
            fderiv ℝ P y' (EuclideanSpace.single (Sum.inr i) 1)| ≤
          C * R⁻¹ ^ 2 * ‖y - y'‖ *
            √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R) R)) :=
  M10.explicitH2_bounds_m10 β hβ e

namespace M7

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma hasFDerivAt_comp_affine (V : F → ℝ) (A : E →L[ℝ] F) (q : F) {x : E}
    (hV : DifferentiableAt ℝ V (A x + q)) :
    HasFDerivAt (fun z => V (A z + q)) ((fderiv ℝ V (A x + q)).comp A) x :=
  hV.hasFDerivAt.comp x (A.hasFDerivAt.add_const q)

lemma fderiv_comp_affine_apply (V : F → ℝ) (A : E →L[ℝ] F) (q : F) {x : E}
    (hV : DifferentiableAt ℝ V (A x + q)) :
    fderiv ℝ (fun z => V (A z + q)) x = (fderiv ℝ V (A x + q)).comp A :=
  (hasFDerivAt_comp_affine V A q hV).fderiv

lemma second_fderiv_comp_affine_apply (V : F → ℝ) (A : E →L[ℝ] F) (q : F) {x : E}
    (hev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ V (A z + q))
    (hd : DifferentiableAt ℝ (fderiv ℝ V) (A x + q)) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun z => V (A z + q))) x v w =
      fderiv ℝ (fderiv ℝ V) (A x + q) (A v) (A w) := by
  have hH : HasFDerivAt (fun z => fderiv ℝ V (A z + q))
      ((fderiv ℝ (fderiv ℝ V) (A x + q)).comp A) x :=
    hd.hasFDerivAt.comp x (A.hasFDerivAt.add_const q)
  let mk := m5_compRightCLM A
  have hmk : HasFDerivAt (fun T : F →L[ℝ] ℝ => T.comp A) mk (fderiv ℝ V (A x + q)) :=
    mk.hasFDerivAt
  have hcomp : HasFDerivAt (fun z => (fderiv ℝ V (A z + q)).comp A)
      (mk.comp ((fderiv ℝ (fderiv ℝ V) (A x + q)).comp A)) x := by
    have h := hmk.comp x hH
    simpa [Function.comp_def, m5_compRightCLM_apply] using h
  have hev' : (fderiv ℝ (fun z => V (A z + q))) =ᶠ[𝓝 x]
      fun z => (fderiv ℝ V (A z + q)).comp A := by
    filter_upwards [hev] with z hz
    exact fderiv_comp_affine_apply V A q hz
  rw [hev'.fderiv_eq, hcomp.fderiv]
  simp [mk, m5_compRightCLM_apply]

/-- Addition of a constant to one polar angle. -/
def rotatePolar (b : κ) (t : ℝ) (c : PolarPoint κ ι) : PolarPoint κ ι :=
  c + Pi.single (.θ b) t

@[simp] lemma rotatePolar_r (b : κ) (t : ℝ) (c : PolarPoint κ ι) (a : κ) :
    rotatePolar b t c (.r a) = c (.r a) := by
  simp [rotatePolar, Pi.single_apply]

@[simp] lemma rotatePolar_s (b : κ) (t : ℝ) (c : PolarPoint κ ι) (i : ι) :
    rotatePolar b t c (.s i) = c (.s i) := by
  simp [rotatePolar, Pi.single_apply]

@[simp] lemma rotatePolar_θ_self (b : κ) (t : ℝ) (c : PolarPoint κ ι) :
    rotatePolar b t c (.θ b) = c (.θ b) + t := by
  simp [rotatePolar, Pi.single_apply]

@[simp] lemma rotatePolar_θ_ne {a b : κ} (h : a ≠ b) (t : ℝ) (c : PolarPoint κ ι) :
    rotatePolar b t c (.θ a) = c (.θ a) := by
  simp [rotatePolar, Pi.single_apply, ConeVar.θ.injEq, h]

lemma hasFDerivAt_rotatePolar (b : κ) (t : ℝ) (c : PolarPoint κ ι) :
    HasFDerivAt (rotatePolar b t) (ContinuousLinearMap.id ℝ (PolarPoint κ ι)) c := by
  simpa [rotatePolar] using
    (hasFDerivAt_id (𝕜 := ℝ) c).add_const (Pi.single (.θ b) t : PolarPoint κ ι)

lemma contDiff_rotatePolar (b : κ) (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (rotatePolar (ι := ι) b t) := by
  unfold rotatePolar
  fun_prop

lemma toModel_rotatePolar (b : κ) (t : ℝ) (c : PolarPoint κ ι) :
    (rotatePolar b t c).toModel = coneRot b t c.toModel := by
  apply RealConeModel.ext_cone_eucl
  · intro a
    by_cases h : a = b
    · subst a
      simp only [PolarPoint.cone_toModel, rotatePolar_r, rotatePolar_θ_self,
        polarMap, coneRot_apply, cone_coneRotₗ, if_pos]
      push_cast
      rw [show (c (.θ b) + t) * Complex.I =
        c (.θ b) * Complex.I + t * Complex.I by ring, Complex.exp_add]
      ring
    · simp only [PolarPoint.cone_toModel, rotatePolar_r, rotatePolar_θ_ne h,
        coneRot_apply, cone_coneRotₗ, if_neg h]
  · intro i
    simp only [PolarPoint.eucl_toModel, rotatePolar_s, coneRot_apply, eucl_coneRotₗ]

lemma pd_comp_rotatePolar {V : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (b : κ) (t : ℝ) (hV : DifferentiableAt ℝ V (rotatePolar b t c)) (k : ConeVar κ ι) :
    pd k (fun c' => V (rotatePolar b t c')) c = pd k V (rotatePolar b t c) := by
  have hAff := hasFDerivAt_comp_affine V (ContinuousLinearMap.id ℝ (PolarPoint κ ι))
    (Pi.single (.θ b) t) hV
  have hcompDiff : DifferentiableAt ℝ (fun c' => V (rotatePolar b t c')) c :=
    hV.comp c (hasFDerivAt_rotatePolar b t c).differentiableAt
  rw [pd_eq_fderiv hcompDiff k, pd_eq_fderiv hV k]
  have h := congrArg (fun L : PolarPoint κ ι →L[ℝ] ℝ => L (Pi.single k 1)) hAff.fderiv
  simpa [rotatePolar] using h

lemma pd_pd_comp_rotatePolar {V : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (b : κ) (t : ℝ) (hV : ContDiffAt ℝ 2 V (rotatePolar b t c)) (k l : ConeVar κ ι) :
    pd k (pd l (fun c' => V (rotatePolar b t c'))) c =
      pd k (pd l V) (rotatePolar b t c) := by
  have hCont : ContDiffAt ℝ 2 (fun c' => V (rotatePolar b t c')) c :=
    hV.comp c (contDiff_rotatePolar (n := 2) b t).contDiffAt
  rw [pd_pd_eq_fderiv hCont k l, pd_pd_eq_fderiv hV k l]
  have ht : Tendsto (rotatePolar b t) (𝓝 c) (𝓝 (rotatePolar b t c)) :=
    (contDiff_rotatePolar (n := 0) b t).continuous.continuousAt.tendsto
  have hev : ∀ᶠ z in 𝓝 c, DifferentiableAt ℝ V (rotatePolar b t z) := by
    filter_upwards [ht.eventually (hV.eventually (by simp))] with z hz
    exact hz.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ V) (rotatePolar b t c) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simpa [rotatePolar] using
    (second_fderiv_comp_affine_apply V (ContinuousLinearMap.id ℝ (PolarPoint κ ι))
      (Pi.single (.θ b) t) hev hd (Pi.single k 1) (Pi.single l 1))

lemma D2Op_apply_comp_rotatePolar {β : κ → ConeAngle} {V : PolarPoint κ ι → ℝ}
    {c : PolarPoint κ ι} (b₀ : κ) (t : ℝ)
    (hV : ContDiffAt ℝ 2 V (rotatePolar b₀ t c)) (D : D2Op β ι) :
    D.apply (fun c' => V (rotatePolar b₀ t c')) c = D.apply V (rotatePolar b₀ t c) := by
  have hVd : DifferentiableAt ℝ V (rotatePolar b₀ t c) := hV.differentiableAt (by norm_num)
  cases D with
  | ss i j =>
      simp only [D2Op.apply]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.s i) (.s j)]
  | rs a i =>
      simp only [D2Op.apply]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.s i)]
  | θs a i =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.θ a) (.s i)]
  | rr a a' hab =>
      simp only [D2Op.apply]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.r a')]
  | θθ a a' hab =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.θ a) (.θ a')]
  | rθ a a' hab =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.θ a')]
  | lap a =>
      simp only [D2Op.apply, coneLaplacian, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.r a),
        pd_pd_comp_rotatePolar b₀ t hV (.θ a) (.θ a),
        pd_comp_rotatePolar b₀ t hVd (.r a)]
  | rrPure a h =>
      simp only [D2Op.apply]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.r a)]
  | θθPure a h =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.θ a) (.θ a)]
  | rθPure a h =>
      simp only [D2Op.apply, rotatePolar_r]
      rw [pd_pd_comp_rotatePolar b₀ t hV (.r a) (.θ a)]


lemma toModel_rotatePolar_period (b : κ) (k : ℤ) (c : PolarPoint κ ι) :
    (rotatePolar b (k * (2 * Real.pi)) c).toModel = c.toModel := by
  rw [toModel_rotatePolar]
  apply RealConeModel.ext_cone_eucl
  · intro a
    by_cases h : a = b
    · subst a
      simp only [coneRot_apply, cone_coneRotₗ, if_pos]
      have hexp : Complex.exp (((k * (2 * Real.pi) : ℝ) * Complex.I)) = 1 := by
        rw [show ((k * (2 * Real.pi) : ℝ) * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I]
        simp
      rw [hexp, one_mul]
    · simp [coneRot_apply, cone_coneRotₗ, h]
  · intro i
    simp [coneRot_apply]

lemma D2Op_apply_rotatePolar_period {β : κ → ConeAngle} (b : κ) (k : ℤ)
    (U : RealConeModel κ ι → ℝ) (c : PolarPoint κ ι)
    (hU : ContDiffAt ℝ 2 (fun c' => U c'.toModel)
      (rotatePolar b (k * (2 * Real.pi)) c)) (D : D2Op β ι) :
    D.apply (fun c' => U c'.toModel) (rotatePolar b (k * (2 * Real.pi)) c) =
      D.apply (fun c' => U c'.toModel) c := by
  have h := D2Op_apply_comp_rotatePolar (β := β) b (k * (2 * Real.pi)) hU D
  simp only [Function.comp_apply, toModel_rotatePolar_period] at h
  exact h.symm

lemma polarOf_coneRot_eq_rotatePolar (b : κ) (t : ℝ) (y : RealConeModel κ ι)
    (hy : y.cone b ≠ 0) :
    ∃ k : ℤ, polarOf (coneRot b t y) =
      rotatePolar b (t + k * (2 * Real.pi)) (polarOf y) := by
  have hRotNe : (coneRot b t y).cone b ≠ 0 := by
    simp only [coneRot_apply, cone_coneRotₗ, ↓reduceIte]
    exact mul_ne_zero (Complex.exp_ne_zero _) hy
  have hdir (z : ℂ) (hz : z ≠ 0) :
      Complex.exp (Complex.arg z * Complex.I) = z / (‖z‖ : ℂ) := by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).2
    rw [mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hexp : Complex.exp (Complex.arg ((coneRot b t y).cone b) * Complex.I) =
      Complex.exp ((t + Complex.arg (y.cone b) : ℝ) * Complex.I) := by
    rw [show (t + Complex.arg (y.cone b) : ℝ) * Complex.I =
      t * Complex.I + Complex.arg (y.cone b) * Complex.I by push_cast; ring, Complex.exp_add,
      hdir _ hRotNe, hdir _ hy]
    simp only [coneRot_apply, cone_coneRotₗ, if_pos, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    push_cast
    field_simp [norm_ne_zero_iff.mpr hy]
    <;> ring_nf
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hθmul : Complex.arg ((coneRot b t y).cone b) * Complex.I =
      (t + Complex.arg (y.cone b) + k * (2 * Real.pi) : ℝ) * Complex.I := by
    calc
      Complex.arg ((coneRot b t y).cone b) * Complex.I =
          (t + Complex.arg (y.cone b) : ℝ) * Complex.I +
            (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (t + Complex.arg (y.cone b) + k * (2 * Real.pi) : ℝ) * Complex.I := by
        push_cast
        ring
  have hθC : (Complex.arg ((coneRot b t y).cone b) : ℂ) =
      ((t + Complex.arg (y.cone b) + k * (2 * Real.pi) : ℝ) : ℂ) :=
    mul_right_cancel₀ (M₀ := ℂ) Complex.I_ne_zero hθmul
  have hθ : Complex.arg ((coneRot b t y).cone b) =
      t + Complex.arg (y.cone b) + k * (2 * Real.pi) :=
    Complex.ofReal_injective hθC
  refine ⟨k, ?_⟩
  ext x
  cases x with
  | r a =>
      simp only [polarOf, rotatePolar_r]
      by_cases h : a = b
      · subst a
        simp [coneRot_apply, cone_coneRotₗ, norm_mul, Complex.norm_exp_ofReal_mul_I]
      · simp [coneRot_apply, cone_coneRotₗ, h]
  | θ a =>
      by_cases h : a = b
      · subst a
        simpa only [polarOf, rotatePolar_θ_self, add_comm, add_left_comm, add_assoc] using hθ
      · simp [polarOf, rotatePolar_θ_ne h, coneRot_apply, cone_coneRotₗ, h]
  | s i =>
      simp [polarOf, rotatePolar_s, coneRot_apply]

lemma D2Op_eval_coneRot {β : κ → ConeAngle} (b : κ) (t : ℝ)
    (U : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι)
    (hy : y ∈ regularModel κ ι) (hU : ContDiffAt ℝ 2 U (coneRot b t y)) (D : D2Op β ι) :
    D.eval (fun z => U (coneRot b t z)) y = D.eval U (coneRot b t y) := by
  obtain ⟨k, hk⟩ := polarOf_coneRot_eq_rotatePolar b t y (hy b)
  let c : PolarPoint κ ι := polarOf y
  let c₁ : PolarPoint κ ι := rotatePolar b t c
  have hc₁model : c₁.toModel = coneRot b t y := by
    dsimp [c₁, c]
    rw [toModel_rotatePolar, polarOf_toModel]
  have hUcomp (c' : PolarPoint κ ι) (hc' : c'.toModel = coneRot b t y) :
      ContDiffAt ℝ 2 (fun z => U z.toModel) c' := by
    have hU' : ContDiffAt ℝ 2 U c'.toModel := by rwa [hc']
    exact hU'.comp c' (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffAt
  have hUc₁ : ContDiffAt ℝ 2 (fun z => U z.toModel) c₁ := hUcomp c₁ hc₁model
  have hcomp := D2Op_apply_comp_rotatePolar (β := β) b t hUc₁ D
  have hsplit : polarOf (coneRot b t y) = rotatePolar b (k * (2 * Real.pi)) c₁ := by
    rw [hk]
    dsimp [c₁, c]
    ext x
    cases x with
    | r a => simp
    | θ a =>
        by_cases h : a = b
        · subst a
          simp [rotatePolar, add_assoc]
        · simp [rotatePolar_θ_ne h]
    | s i => simp
  have hperiod : D.apply (fun z => U z.toModel) (polarOf (coneRot b t y)) =
      D.apply (fun z => U z.toModel) c₁ := by
    rw [hsplit]
    apply D2Op_apply_rotatePolar_period (β := β) b k U c₁ ?_ D
    apply hUcomp
    rw [toModel_rotatePolar_period]
    exact hc₁model
  change D.apply (fun z => U (coneRot b t z.toModel)) c =
    D.apply (fun z => U z.toModel) (polarOf (coneRot b t y))
  rw [hperiod]
  simpa only [Function.comp_apply, toModel_rotatePolar] using hcomp

lemma scaledNormSq_isoPair [NeZero d] (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼) {Ω Ω' : Set 𝔼}
    (hΩ : MeasurableSet Ω) (hΩ' : L ⁻¹' Ω = Ω') (v : L2Pair volume Ω) (R : ℝ) :
    scaledNormSq (isoPair L hΩ hΩ' v).fst Ω' R = scaledNormSq v.fst Ω R := by
  unfold scaledNormSq
  congr 1
  calc
    (∫ x in Ω', (isoPair L hΩ hΩ' v).fst x ^ 2) =
        ∫ x in Ω', v.fst (L x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [isoLp_ae L hΩ hΩ' v.fst] with x hx
      change (isoLp L ℝ hΩ hΩ' v.fst : 𝔼 → ℝ) x ^ 2 = _
      rw [hx]
    _ = ∫ y in Ω, v.fst y ^ 2 := setIntegral_comp_iso L hΩ hΩ' (fun y => v.fst y ^ 2)

lemma rotE_preimage_ball_center (e : RealConeIndex κ ι ≃ Fin d) (b : κ) (t : ℝ)
    (p : RealConeModel κ ι) (R : ℝ) :
    rotE e b t ⁻¹' ball (coordIso e p) R =
      ball (coordIso e (coneRot b (-t) p)) R := by
  have hforward : rotE e b t (coordIso e (coneRot b (-t) p)) = coordIso e p := by
    rw [rotE_apply]
    simp only [LinearIsometryEquiv.symm_apply_apply]
    rw [coneRot_add]
    simp [coneRot_apply, coneRotₗ_zero]
  have hcenter : (rotE e b t).symm (coordIso e p) = coordIso e (coneRot b (-t) p) := by
    have h := congrArg (rotE e b t).symm hforward
    simp only [LinearIsometryEquiv.symm_apply_apply] at h
    exact h.symm
  rw [← hcenter]
  exact (rotE e b t).preimage_ball (coordIso e p) R




/-- A rotation of a cone factor preserves `IsRep`. -/
theorem isRep_isoPair_rotE [NeZero d] {e : RealConeIndex κ ι ≃ Fin d} {b : κ} {t : ℝ}
    {p : RealConeModel κ ι} {R : ℝ}
    {h : L2Pair volume (ball (coordIso e p) R)} {U : RealConeModel κ ι → ℝ}
    (hU : IsRep e h U) :
    IsRep e (isoPair (rotE e b t) Metric.isOpen_ball.measurableSet
        (rotE_preimage_ball_center e b t p R) h)
      (fun z => U (coneRot b t z)) := by
  let L := rotE e b t
  set p' : RealConeModel κ ι := coneRot b (-t) p with hp'
  set Ω : Set 𝔼 := ball (coordIso e p) R with hΩdef
  set Ω' : Set 𝔼 := ball (coordIso e p') R with hΩ'def
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hΩ'eq : rotE e b t ⁻¹' Ω = Ω' := by
    simpa [L, Ω, Ω', p'] using rotE_preimage_ball_center e b t p R
  refine ⟨?_, ?_⟩
  · have hae := swarm_isoLp_ae_rotE e hΩ hΩ'eq hU.ae_eq
    simpa [isoPair_fst, Ω', p'] using hae
  · refine ContDiffOn.comp (n := 2)
      (s := coordIso e ⁻¹' Ω' ∩ regularModel κ ι)
      (t := coordIso e ⁻¹' Ω ∩ regularModel κ ι)
      (g := U) (f := fun z => coneRot b t z) hU.contDiffOn ?_ ?_
    · exact (LinearIsometryEquiv.contDiff (n := 2) (coneRot (ι := ι) b t)).contDiffOn
    · intro y hy
      have hyΩ' : coordIso e y ∈ Ω' := hy.1
      have hLy : L (coordIso e y) = coordIso e (coneRot b t y) := by
        simp [L, rotE_apply]
      have hmem : L (coordIso e y) ∈ Ω := by
        have : coordIso e y ∈ L ⁻¹' Ω := by
          rw [show L ⁻¹' Ω = Ω' from hΩ'eq]
          exact hyΩ'
        exact this
      refine ⟨?_, (swarm_regularModel_coneRot_iff b t y).mpr hy.2⟩
      change coordIso e (coneRot b t y) ∈ Ω
      rwa [← hLy]

lemma coneRot_neg_arg_cone_m7 (b : κ) (p : RealConeModel κ ι) :
    (coneRot (ι := ι) b (-Complex.arg (p.cone b)) p).cone b = (‖p.cone b‖ : ℂ) := by
  rw [coneRot_apply, cone_coneRotₗ]
  simp only
  rw [swarm_exp_neg_arg_mul]
  simp

lemma coneRot_norm_cone_m7 (b : κ) (t : ℝ) (p : RealConeModel κ ι) :
    ‖(coneRot (ι := ι) b t p).cone b‖ = ‖p.cone b‖ := by
  rw [coneRot_apply, cone_coneRotₗ]
  simp [norm_mul, Complex.norm_exp_ofReal_mul_I]

/-- A harmonic bound at a rotated centre pulls back to the original centre. -/
theorem harmonicBoundAt_pullback_coneRot_m7 [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {C : ℝ} {b : κ} {t : ℝ}
    {p : RealConeModel κ ι} {R : ℝ} (hp : p ∈ regularModel κ ι) (hR : 0 < R)
    (hrot : HarmonicBoundAt β e C (coneRot (ι := ι) b (-t) p) R) :
    HarmonicBoundAt β e C p R := by
  intro h U hh hU
  let p' : RealConeModel κ ι := coneRot (ι := ι) b (-t) p
  let L := rotE e b t
  let h' : L2Pair volume (ball (coordIso e p') R) :=
    isoPair L Metric.isOpen_ball.measurableSet (rotE_preimage_ball_center e b t p R) h
  let U' : RealConeModel κ ι → ℝ := fun z => U (coneRot (ι := ι) b t z)
  have hh' : (coneCoeff β e).IsWeakSolution 0 h' := by
    have h0 := cone_isWeakSolution_rot β e b t (Ω := ball (coordIso e p) R)
      (Ω' := ball (coordIso e p') R) Metric.isOpen_ball.measurableSet
      (rotE_preimage_ball_center e b t p R) hh
    simpa [h', L] using h0
  have hU' : IsRep e h' U' := by
    simpa [h', U', L, p'] using isRep_isoPair_rotE (b := b) (t := t) hU
  obtain ⟨hval, hder, hD⟩ := hrot h' U' hh' hU'
  set NR : ℝ := √(scaledNormSq h.fst (ball (coordIso e p) R) R) with hNR
  set Nr : ℝ := √(scaledNormSq h'.fst (ball (coordIso e p') R) R) with hNr
  have hNr_eq : Nr = NR := by
    rw [hNr, hNR]
    congr 1
    have h := scaledNormSq_isoPair L Metric.isOpen_ball.measurableSet
      (rotE_preimage_ball_center e b t p R) h R
    simpa [h', L, p', NR, Nr] using h
  let Rrot := coneRot (ι := ι) b t
  have hmodel : Rrot p' = p := by
    dsimp [Rrot, p']
    rw [coneRot_add]
    simp [coneRot_apply, coneRotₗ_zero]
  have hvalU : U' p' = U p := by
    simp only [U']
    change U (Rrot p') = U p
    rw [hmodel]
  have hfd : fderiv ℝ U' p' =
      (fderiv ℝ U p).comp (Rrot.toContinuousLinearEquiv : RealConeModel κ ι →L[ℝ] RealConeModel κ ι) := by
    have hfd' := Rrot.toContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ) (f := U) (x := p')
    change fderiv ℝ (fun z => U (Rrot z)) p' =
      (fderiv ℝ U (Rrot p')).comp
        (Rrot.toContinuousLinearEquiv : RealConeModel κ ι →L[ℝ] RealConeModel κ ι) at hfd'
    rw [hmodel] at hfd'
    simpa only [U', Function.comp_apply] using hfd'
  have hnormderiv : ‖fderiv ℝ U' p'‖ = ‖fderiv ℝ U p‖ := by
    rw [hfd]
    simp
  have hp'reg : p' ∈ regularModel κ ι :=
    (swarm_regularModel_coneRot_iff b (-t) p).mpr hp
  have hopen : IsOpen (coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι) :=
    (Metric.isOpen_ball.preimage (coordIso e).continuous).inter isOpen_regularModel
  have hpmem : p ∈ coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι := by
    refine ⟨?_, hp⟩
    exact Metric.mem_ball_self hR
  have hUp : ContDiffAt ℝ 2 U p := hU.contDiffOn.contDiffAt (hopen.mem_nhds hpmem)
  have hUpRot : ContDiffAt ℝ 2 U (coneRot (ι := ι) b t p') := by
    rw [show coneRot (ι := ι) b t p' = p from hmodel]
    exact hUp
  refine ⟨?_, ?_, ?_⟩
  · rw [← hvalU, ← hNr_eq]
    exact hval
  · rw [← hnormderiv, ← hNr_eq]
    exact hder
  · intro D
    have heval := D2Op_eval_coneRot (β := β) b t U p' hp'reg hUpRot D
    rw [hmodel] at heval
    change D.eval U' p' = D.eval U p at heval
    rw [← heval, ← hNr_eq]
    exact hD D
/-- The `IsRep` statement for a pair obtained by flattening transport, restricted to a ball
contained in the image of the flattening map. -/
theorem isRep_flatten_restrict [NeZero d] {β : κ → ConeAngle}
    {e : RealConeIndex κ ι ≃ Fin d} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {h : L2Pair volume Ω}
    {h' : L2Pair volume (flatMapE β b e e' '' Ω)}
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e h U)
    (hae : ∀ᵐ x ∂volume.restrict Ω, h'.fst (flatMapE β b e e' x) = h.fst x)
    {p' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)} {R0 : ℝ}
    (hTmeas : MeasurableSet (flatMapE β b e e' '' Ω))
    (hsub : ball (coordIso e' p') R0 ⊆ flatMapE β b e e' '' Ω) :
    IsRep e' (L2Pair.restrict hsub h') (fun z => U (unflatten β b z)) := by
  let Φ := flatMapE β b e e'
  let Ψ := flatMapEInv β b e e'
  let U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ :=
    fun z => U (unflatten β b z)
  have hJ0 : ENNReal.ofReal (β b).beta ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (β b).pos
  have hΨmp := m9measurePreserving_flatMapEInv β b hb e e' hΩ hs
  have hT : Φ '' Ω = flatMapE β b e e' '' Ω := rfl
  refine ⟨?_, ?_⟩
  · -- almost everywhere equality on the ball
    have hPsrc : ∀ᵐ x ∂volume.restrict Ω,
        h'.fst (Φ x) = U ((coordIso e).symm x) := by
      filter_upwards [hae, hU.ae_eq] with x h1 h2
      rw [h1, h2]
    have hPsrc_scaled : ∀ᵐ x ∂(ENNReal.ofReal (β b).beta • volume.restrict Ω),
        h'.fst (Φ x) = U ((coordIso e).symm x) :=
      (Measure.ae_ennreal_smul_measure_iff hJ0).mpr hPsrc
    have hQT : ∀ᵐ y ∂volume.restrict (Φ '' Ω),
        h'.fst y = U ((coordIso e).symm (Ψ y)) := by
      have htmp := hΨmp.quasiMeasurePreserving.ae hPsrc_scaled
      filter_upwards [htmp, ae_restrict_mem hTmeas] with y hy hmem
      have hΦΨ : Φ (flatMapEInv β b e e' y) = y :=
        flatMapE_apply_flatMapEInv_of_mem_image β b hb e e' hs hmem
      rw [hΦΨ] at hy
      simpa [Ψ] using hy
    have hQball : ∀ᵐ y ∂volume.restrict (ball (coordIso e' p') R0),
        h'.fst y = U ((coordIso e).symm (Ψ y)) :=
      ae_restrict_of_ae_restrict_of_subset hsub hQT
    have hUball : (L2Pair.restrict hsub h').fst =ᵐ[volume.restrict (ball (coordIso e' p') R0)]
        fun z => U' ((coordIso e').symm z) := by
      filter_upwards [hQball, restrictLp_ae hsub h'.fst] with z hz hzres
      rw [L2Pair.restrict_fst, hzres, hz]
      simp [U', Ψ, flatMapEInv, unflatten]
    simpa [L2Pair.restrict_fst, U'] using hUball
  · -- smoothness on the ball
    have hSopen : IsOpen (coordIso e' ⁻¹' ball (coordIso e' p') R0 ∩
        regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :=
      (isOpen_ball.preimage (coordIso e').continuous).inter isOpen_regularModel
    intro zE hzE
    rw [contDiffWithinAt_iff_contDiffAt (hSopen.mem_nhds hzE)]
    have hzE_ball : coordIso e' zE ∈ ball (coordIso e' p') R0 := hzE.1
    have hzE_reg : zE ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := hzE.2
    have hzE_T : coordIso e' zE ∈ Φ '' Ω := hsub hzE_ball
    obtain ⟨x, hxΩ, hxeq⟩ := hzE_T
    let y : RealConeModel κ ι := (coordIso e).symm x
    let z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := (coordIso e').symm (Φ x)
    have hzE_eq : zE = z := by
      have h := congrArg (coordIso e').symm hxeq
      simp only [LinearIsometryEquiv.symm_apply_apply] at h
      exact h.symm
    have hz_eq : z = flatten β b y := by
      simp [z, y, Φ, flatMapE]
    have hz_reg : z ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := by
      rwa [hzE_eq] at hzE_reg
    have hy_slit : y.cone b ∈ Complex.slitPlane := hs x hxΩ
    have hy_reg : y ∈ regularModel κ ι := by
      intro a
      by_cases hab : a = b
      · subst hab
        exact Complex.slitPlane_ne_zero hy_slit
      · have hzcone : z.cone ⟨a, hab⟩ ≠ 0 := fun h0 => hz_reg ⟨a, hab⟩ h0
        simpa [hz_eq, flatten_cone] using hzcone
    have hy_x : y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι := by
      refine ⟨?_, hy_reg⟩
      simpa [y] using hxΩ
    have hcontU : ContDiffAt ℝ 2 U y :=
      hU.contDiffOn.contDiffAt
        (((hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel).mem_nhds hy_x)
    have htarget_slit : targetPlane (κ := κ) (ι := ι) b z ∈ Complex.slitPlane := by
      rw [hz_eq]
      exact targetPlane_flatten_mem_slitPlane β b hb hy_slit
    have hcont_unflat : ContDiffAt ℝ 2 (fun w => unflatten β b w) z :=
      (contDiffAt_unflatten β b htarget_slit).of_le (by norm_num)
    have hunf_z : unflatten β b z = y := by
      rw [hz_eq]
      exact unflatten_flatten β b hb hy_slit
    have hcontU' : ContDiffAt ℝ 2 U (unflatten β b z) := by
      rwa [hunf_z]
    have hcomp : ContDiffAt ℝ 2 U' z := hcontU'.comp z hcont_unflat
    rw [hzE_eq]
    exact hcomp


/-- `scaledNormSq` is the `L²` norm squared divided by `ρ ^ d`. -/
theorem scaledNormSq_eq_norm_sq [NeZero d] {B : Set 𝔼} {ρ : ℝ}
    (f : Lp ℝ 2 (volume.restrict B)) :
    scaledNormSq (f : 𝔼 → ℝ) B ρ = (ρ ^ d)⁻¹ * ‖f‖ ^ 2 := by
  rw [scaledNormSq, norm_sq_eq_integral_L2 f]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs, sq_abs]


/-- Uniform version of `eval_flatten_aux` over all second-order operators. -/
theorem eval_flatten_uniform (β : κ → ConeAngle) (b : κ) :
    ∃ (m : D2Op β ι → Fin 3 → ℝ → ℝ)
      (Dsm : D2Op β ι → Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (m1 : D2Op β ι → Fin 2 → ℝ → ℝ) (M0 : ℝ), 0 ≤ M0 ∧
      (∀ D j, Differentiable ℝ (m D j) ∧
        ∀ t, |m D j t| ≤ M0 ∧ |deriv (m D j) t| ≤ M0) ∧
      (∀ D j, Differentiable ℝ (m1 D j) ∧
        ∀ t, |m1 D j t| ≤ M0 ∧ |deriv (m1 D j) t| ≤ M0) ∧
      ∀ (U : RealConeModel κ ι → ℝ)
        (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
        (y : RealConeModel κ ι), y ∈ regularModel κ ι → y.cone b ∈ Complex.slitPlane →
        ContDiffAt ℝ 2 U' (flatten β b y) → U =ᶠ[𝓝 y] (fun z => U' (flatten β b z)) →
        ∀ D : D2Op β ι, D.eval U y =
          ∑ j, m D j (y.cone b).arg * (Dsm D j).eval U' (flatten β b y) +
            ‖y.cone b‖⁻¹ * ∑ i, m1 D i (y.cone b).arg *
              fderiv ℝ U' (flatten β b y)
                (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1) := by
  classical
  letI : Fintype (D2Op β ι) := Fintype.ofFinite (D2Op β ι)
  choose m Dsm m1 M hprops using
    fun D : D2Op β ι => eval_flatten_aux (β := β) b D
  let M0 : ℝ := ∑ D : D2Op β ι, max (M D) 0
  have hM0 : 0 ≤ M0 := Finset.sum_nonneg fun D _ => le_max_right _ _
  have hMle : ∀ D, M D ≤ M0 := by
    intro D
    have h1 : M D ≤ max (M D) 0 := le_max_left _ _
    have h2 : max (M D) 0 ≤ M0 := by
      refine Finset.single_le_sum (f := fun D => max (M D) 0)
        (fun D _ => le_max_right _ _) (Finset.mem_univ D)
    exact h1.trans h2
  refine ⟨m, Dsm, m1, M0, hM0, ?_, ?_, ?_⟩
  · intro D j
    obtain ⟨hP1, hP2, hP3⟩ := hprops D
    obtain ⟨hdiff, hbd⟩ := hP1 j
    exact ⟨hdiff, fun t => ⟨(hbd t).1.trans (hMle D), (hbd t).2.trans (hMle D)⟩⟩
  · intro D j
    obtain ⟨hP1, hP2, hP3⟩ := hprops D
    obtain ⟨hdiff, hbd⟩ := hP2 j
    exact ⟨hdiff, fun t => ⟨(hbd t).1.trans (hMle D), (hbd t).2.trans (hMle D)⟩⟩
  · intro U U' y hy hslit hU' hUeq D
    exact (hprops D).2.2 U U' y hy hslit hU' hUeq


theorem div_mul_inv_eq (a b c : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
    a / (c * b) = (a / b) * c⁻¹ := by
  field_simp [hb, hc]

theorem inv_mul_sq (a b : ℝ) : (b * a)⁻¹ ^ 2 = b⁻¹ ^ 2 * a⁻¹ ^ 2 := by
  rw [mul_inv, mul_pow]

set_option maxHeartbeats 1000000 in
/-- Far-field harmonic bound at a centre whose selected cone coordinate is positive real. -/
theorem harmonicBound_far_pos_m7 [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) (b : κ)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) {C0 : ℝ}
    (hIH : ∀ p' ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2), ∀ R' : ℝ, 0 < R' →
      HarmonicBoundAt (fun a : {a : κ // a ≠ b} => β a.1) e' C0 p' R') :
    ∃ C : ℝ, ∀ p ∈ regularModel κ ι, ∀ R : ℝ, 0 < R → R ≤ ‖p.cone b‖ / 2 →
      (∃ t0 : ℝ, 0 < t0 ∧ p.cone b = (t0 : ℂ)) → HarmonicBoundAt β e C p R := by
  classical
  obtain ⟨cfl, hcfl, hflat⟩ := flatten_ball (ι := ι) β b (hβ b).le
  obtain ⟨m, Dsm, m1, M0, hM0, hm_bd, hm1_bd, hformula⟩ :=
    eval_flatten_uniform (ι := ι) β b
  set Q : ℝ := cfl⁻¹ with hQ
  set KN : ℝ := √((β b).beta * Q ^ d) with hKN
  have hQ0 : 0 ≤ Q := by positivity
  have hQpos : 0 < Q := by rw [hQ]; positivity
  have hKN0 : 0 ≤ KN := Real.sqrt_nonneg _
  have hIH0 : ∀ p' ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2), ∀ R' : ℝ, 0 < R' →
      HarmonicBoundAt (fun a : {a : κ // a ≠ b} => β a.1) e' |C0| p' R' := by
    intro p' hp' R' hR' h U hh hU
    obtain ⟨h1, h2, h3⟩ := hIH p' hp' R' hR' h U hh hU
    have hN : 0 ≤ √(scaledNormSq h.fst (ball (coordIso e' p') R') R') :=
      Real.sqrt_nonneg _
    have hRi : 0 ≤ R'⁻¹ := (inv_pos.mpr hR').le
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C0) hN), ?_, ?_⟩
    · apply h2.trans
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_right (le_abs_self C0) (mul_nonneg hRi hN))
    · intro D
      apply (h3 D).trans
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_right (le_abs_self C0)
          (mul_nonneg (sq_nonneg R'⁻¹) hN))
  set Cval : ℝ := |C0| * KN with hCvaldef
  set Cder : ℝ := |C0| * KN * Q with hCderdef
  set Csecond : ℝ := M0 * |C0| * KN * (3 * Q ^ 2 + Q) with hCseconddef
  set C : ℝ := Cval + Cder + Csecond with hCdef
  have hCder0 : 0 ≤ Cder := by rw [hCderdef]; positivity
  have hCsecond0 : 0 ≤ Csecond := by rw [hCseconddef]; positivity
  have hCval0 : 0 ≤ Cval := by rw [hCvaldef]; positivity
  have hCval_le : Cval ≤ C := by rw [hCdef]; linarith
  have hCder_le : Cder ≤ C := by rw [hCdef]; linarith
  have hCsecond_le : Csecond ≤ C := by rw [hCdef]; linarith
  refine ⟨C, ?_⟩
  intro p hp R hR hRt0 hp_pos
  obtain ⟨t0, ht0, hpcone⟩ := hp_pos
  have hRt : R ≤ t0 / 2 := by
    have : ‖p.cone b‖ = t0 := by rw [hpcone]; simp [abs_of_pos ht0]
    linarith
  set p' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := flatten β b p with hp'
  set R0 : ℝ := cfl * R with hR0def
  have hR0 : 0 < R0 := mul_pos hcfl hR
  have hflatp := hflat p t0 R ht0 hpcone hR hRt
  obtain ⟨hflat_slit, hflat_lip⟩ := hflatp
  have hflat_sub : ball (coordIso e' p') R0 ⊆
      flatMapE β b e e' '' ball (coordIso e p) R := by
    intro z hz
    have hz' : ‖(coordIso e').symm z - p'‖ < R0 := by
      have hdist : ‖(coordIso e').symm z - p'‖ = ‖z - coordIso e' p'‖ := by
        rw [show (coordIso e').symm z - p' = (coordIso e').symm (z - coordIso e' p') by
          simp [map_sub]]
        exact (coordIso e').symm.norm_map (z - coordIso e' p')
      rw [hdist]
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzball : (coordIso e').symm z ∈ Metric.ball (flatten β b p) (cfl * R) := by
      simpa [p', R0, Metric.mem_ball, dist_eq_norm] using hz'
    obtain ⟨y, hy, hyz⟩ := hflat_lip hzball
    refine ⟨coordIso e y, ?_, ?_⟩
    · have hynorm : ‖y - p‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      rw [Metric.mem_ball, dist_eq_norm]
      have h := (coordIso e).norm_map (y - p)
      rw [map_sub] at h
      rw [h]
      exact hynorm
    · simp only [flatMapE]
      rw [LinearIsometryEquiv.symm_apply_apply, hyz]
      exact (coordIso e').apply_symm_apply z
  intro h U hh hU
  have hΩ : IsOpen (ball (coordIso e p) R) := isOpen_ball
  have hs : ∀ x ∈ ball (coordIso e p) R,
      ((coordIso e).symm x).cone b ∈ Complex.slitPlane := by
    intro x hx
    have hxball : (coordIso e).symm x ∈ Metric.ball p R := by
      rw [← swarm_preimage_ball_coordIso e p R, mem_preimage,
        LinearIsometryEquiv.apply_symm_apply]
      exact hx
    exact (hflat_slit _ hxball).1
  obtain ⟨hTopen, hTinj, F', h', hweakF', haeF, haev, hnormF, hnormv⟩ :=
    flatten_transport β b (hβ b).le e e' hΩ hs hh (flatMapE β b e e') (fun x => rfl)
  have hTmeas : MeasurableSet (flatMapE β b e e' '' ball (coordIso e p) R) :=
    hTopen.measurableSet
  have hF'0 : F' = 0 := by
    have h0 : ‖F'‖ = 0 := by
      have hsq : ‖F'‖ ^ 2 = 0 := by simpa using hnormF
      nlinarith [norm_nonneg F']
    exact norm_eq_zero.mp h0
  have hweak0 : (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution 0 h' := by
    simpa [hF'0] using hweakF'
  let hball : L2Pair volume (ball (coordIso e' p') R0) :=
    L2Pair.restrict hflat_sub h'
  have hballWeak : (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution 0 hball := by
    have hres := hweak0.restrict hflat_sub
    rw [map_zero] at hres
    simpa [hball] using hres
  let U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ :=
    fun z => U (unflatten β b z)
  have hballRep : IsRep e' hball U' :=
    isRep_flatten_restrict (β := β) (e := e) (b := b) (e' := e') (hβ b).le hΩ hs hU
      haev hTmeas hflat_sub
  have hp'reg : p' ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := by
    dsimp [p']
    exact swarm_flatten_mem_regularModel hp
  obtain ⟨hval0, hder0, hD0⟩ :=
    hIH0 p' hp'reg R0 hR0 hball U' hballWeak hballRep
  set NR : ℝ := √(scaledNormSq h.fst (ball (coordIso e p) R) R) with hNRdef
  set N0 : ℝ := √(scaledNormSq hball.fst (ball (coordIso e' p') R0) R0) with hN0def
  have hNR0 : 0 ≤ NR := Real.sqrt_nonneg _
  have hN00 : 0 ≤ N0 := Real.sqrt_nonneg _
  have hscR0 : 0 ≤ scaledNormSq h.fst (ball (coordIso e p) R) R := by
    rw [scaledNormSq]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hR.le _))
      (integral_nonneg fun x => sq_nonneg _)
  have hN0_le : N0 ≤ KN * NR := by
    have hsc0 : 0 ≤ scaledNormSq hball.fst (ball (coordIso e' p') R0) R0 := by
      rw [scaledNormSq]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hR0.le _))
        (integral_nonneg fun x => sq_nonneg _)
    have hNRsq : NR ^ 2 = scaledNormSq h.fst (ball (coordIso e p) R) R := by
      rw [hNRdef, Real.sq_sqrt hscR0]
    have hN0sq : N0 ^ 2 = scaledNormSq hball.fst (ball (coordIso e' p') R0) R0 := by
      rw [hN0def, Real.sq_sqrt hsc0]
    have hKNsq : KN ^ 2 = (β b).beta * Q ^ d := by
      rw [hKN, Real.sq_sqrt]
      exact mul_nonneg (β b).pos.le (pow_nonneg hQ0 d)
    have hmain : scaledNormSq hball.fst (ball (coordIso e' p') R0) R0 ≤
        (β b).beta * Q ^ d * scaledNormSq h.fst (ball (coordIso e p) R) R := by
      have h1 : scaledNormSq hball.fst (ball (coordIso e' p') R0) R0 =
          (R0 ^ d)⁻¹ * ‖hball.fst‖ ^ 2 := by
        rw [scaledNormSq_eq_norm_sq]
      have h2 : ‖hball.fst‖ ^ 2 ≤ ‖h'.fst‖ ^ 2 := by
        rw [show hball.fst = restrictLp hflat_sub h'.fst from L2Pair.restrict_fst hflat_sub h']
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_restrictLp_le hflat_sub h'.fst) 2
      have h3 : ‖h.fst‖ ^ 2 = R ^ d * scaledNormSq h.fst (ball (coordIso e p) R) R := by
        have hsh := scaledNormSq_eq_norm_sq (d := d) (B := ball (coordIso e p) R) (ρ := R) h.fst
        rw [hsh]
        field_simp [pow_ne_zero d hR.ne']
      calc scaledNormSq hball.fst (ball (coordIso e' p') R0) R0
          = (R0 ^ d)⁻¹ * ‖hball.fst‖ ^ 2 := h1
        _ ≤ (R0 ^ d)⁻¹ * ‖h'.fst‖ ^ 2 := by gcongr
        _ = (R0 ^ d)⁻¹ * ((β b).beta * ‖h.fst‖ ^ 2) := by rw [hnormv]
        _ = (β b).beta * ((R0 ^ d)⁻¹ * (R ^ d * scaledNormSq h.fst (ball (coordIso e p) R) R)) := by
            rw [h3]; ring
        _ = (β b).beta * Q ^ d * scaledNormSq h.fst (ball (coordIso e p) R) R := by
            have hratio : R / R0 = Q := by
              rw [hQ, hR0def]
              field_simp [hcfl.ne', hR.ne']
            have hpowratio : (R0 ^ d)⁻¹ * R ^ d = Q ^ d := by
              rw [← hratio, div_pow, div_eq_mul_inv]
              ring
            rw [← hpowratio]; ring
    have hsqle : N0 ^ 2 ≤ (KN * NR) ^ 2 := by
      rw [hN0sq, mul_pow, hKNsq, hNRsq]
      exact hmain
    exact (pow_le_pow_iff_left₀ hN00 (mul_nonneg hKN0 hNR0) two_ne_zero).mp (by
      simpa [mul_pow] using hsqle)
  have hR0_inv : R0⁻¹ = Q * R⁻¹ := by
    rw [hQ, hR0def]
    field_simp [hcfl.ne', hR.ne']
  have hR0_inv_sq : R0⁻¹ ^ 2 = Q ^ 2 * R⁻¹ ^ 2 := by
    rw [hR0_inv]
    ring
  have hpslit : p.cone b ∈ Complex.slitPlane :=
    (hflat_slit p (Metric.mem_ball_self hR)).1
  have hopen' : IsOpen (coordIso e' ⁻¹' ball (coordIso e' p') R0 ∩
      regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :=
    (Metric.isOpen_ball.preimage (coordIso e').continuous).inter isOpen_regularModel
  have hp'mem : p' ∈ coordIso e' ⁻¹' ball (coordIso e' p') R0 ∩
      regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := by
    refine ⟨?_, hp'reg⟩
    exact Metric.mem_ball_self hR0
  have hU'at : ContDiffAt ℝ 2 U' p' :=
    hballRep.contDiffOn.contDiffAt (hopen'.mem_nhds hp'mem)
  have hUeq : U =ᶠ[𝓝 p] fun z => U' (flatten β b z) := by
    have hopenSlit : IsOpen {z : RealConeModel κ ι | z.cone b ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (RealConeModel.continuous_cone b)
    filter_upwards [hopenSlit.mem_nhds hpslit] with z hz
    simp only [U']
    rw [unflatten_flatten β b (hβ b).le hz]
  have hunf : unflatten β b p' = p := by
    dsimp [p']
    exact unflatten_flatten β b (hβ b).le hpslit
  have hUp' : U' p' = U p := by
    dsimp [U']
    rw [hunf]
  have hvalue : |U p| ≤ Cval * NR := by
    rw [← hUp']
    calc
      |U' p'| ≤ |C0| * N0 := hval0
      _ ≤ |C0| * (KN * NR) := mul_le_mul_of_nonneg_left hN0_le (abs_nonneg _)
      _ = Cval * NR := by rw [hCvaldef]; ring
  have hflatdiff : DifferentiableAt ℝ (flatten β b) p :=
    (hasFDerivAt_flatten hpslit).differentiableAt
  have hU'diff : DifferentiableAt ℝ U' p' := hU'at.differentiableAt (by norm_num)
  have hfd : fderiv ℝ U p =
      (fderiv ℝ U' p').comp (fderiv ℝ (flatten β b) p) := by
    rw [hUeq.fderiv_eq]
    simpa [p', Function.comp_def] using
      (fderiv_comp (𝕜 := ℝ) p hU'diff hflatdiff)
  have hfdflat : fderiv ℝ (flatten β b) p = flattenDeriv β b p :=
    (hasFDerivAt_flatten hpslit).fderiv
  have hnormflat : ‖fderiv ℝ (flatten β b) p‖ ≤ 1 := by
    rw [hfdflat]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa using norm_flattenDeriv_le_sharp_m7 (hβ b).le hpslit z
  have hderiv_le : ‖fderiv ℝ U p‖ ≤ ‖fderiv ℝ U' p'‖ := by
    rw [hfd]
    calc
      ‖(fderiv ℝ U' p').comp (fderiv ℝ (flatten β b) p)‖ ≤
          ‖fderiv ℝ U' p'‖ * ‖fderiv ℝ (flatten β b) p‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ U' p'‖ * 1 :=
        mul_le_mul_of_nonneg_left hnormflat (norm_nonneg _)
      _ = ‖fderiv ℝ U' p'‖ := mul_one _
  have hder_bound : ‖fderiv ℝ U p‖ ≤ Cder * R⁻¹ * NR := by
    calc
      ‖fderiv ℝ U p‖ ≤ ‖fderiv ℝ U' p'‖ := hderiv_le
      _ ≤ |C0| * R0⁻¹ * N0 := hder0
      _ = |C0| * (Q * R⁻¹) * N0 := by rw [hR0_inv]
      _ ≤ |C0| * (Q * R⁻¹) * (KN * NR) :=
        mul_le_mul_of_nonneg_left hN0_le (by positivity)
      _ = Cder * R⁻¹ * NR := by rw [hCderdef]; ring
  have harg0 : (p.cone b).arg = 0 := by
    rw [hpcone, Complex.arg_ofReal_of_nonneg ht0.le]
  have hnormp : ‖p.cone b‖ = t0 := by
    rw [hpcone]
    simp [abs_of_pos ht0]
  have ht0inv0 : 0 ≤ t0⁻¹ := inv_nonneg.mpr ht0.le
  have ht0inv : t0⁻¹ ≤ (2 * R)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  refine ⟨hvalue.trans (mul_le_mul_of_nonneg_right hCval_le hNR0), ?_, ?_⟩
  · apply hder_bound.trans
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_right hCder_le
        (mul_nonneg (inv_nonneg.mpr hR.le) hNR0))
  · intro D
    have hDval := hformula U U' p hp hpslit hU'at hUeq D
    rw [harg0, hnormp] at hDval
    change D.eval U p =
      (∑ j : Fin 3, m D j 0 * (Dsm D j).eval U' p') +
        t0⁻¹ * (∑ i : Fin 2, m1 D i 0 *
          fderiv ℝ U' p' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)) at hDval
    have hDj : ∀ j : Fin 3, |(Dsm D j).eval U' p'| ≤ |C0| * R0⁻¹ ^ 2 * N0 :=
      fun j => hD0 (Dsm D j)
    have hmi : ∀ i : Fin 2,
        |fderiv ℝ U' p' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)| ≤
          |C0| * R0⁻¹ * N0 := by
      intro i
      calc
        |fderiv ℝ U' p' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)| =
            ‖fderiv ℝ U' p' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ U' p'‖ *
            ‖EuclideanSpace.single (Sum.inr (Sum.inr i)) (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ U' p'‖ := by simp
        _ ≤ |C0| * R0⁻¹ * N0 := hder0
    have hsumj : |∑ j : Fin 3, m D j 0 * (Dsm D j).eval U' p'| ≤
        3 * (M0 * (|C0| * R0⁻¹ ^ 2 * N0)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
          |m D j 0 * (Dsm D j).eval U' p'| ≤ M0 * (|C0| * R0⁻¹ ^ 2 * N0) := by
        intro j _
        rw [abs_mul]
        exact mul_le_mul ((hm_bd D j).2 0).1 (hDj j) (abs_nonneg _) hM0
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
    have hsumi : |∑ i : Fin 2, m1 D i 0 *
        fderiv ℝ U' p' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)| ≤
        2 * (M0 * (|C0| * R0⁻¹ * N0)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
          |m1 D i 0 * fderiv ℝ U' p'
            (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1)| ≤
            M0 * (|C0| * R0⁻¹ * N0) := by
        intro i _
        rw [abs_mul]
        exact mul_le_mul ((hm1_bd D i).2 0).1 (hmi i) (abs_nonneg _) hM0
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
    have hsecond_abs : |t0⁻¹ * (∑ i : Fin 2, m1 D i 0 *
        fderiv ℝ U' p' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1))| ≤
        t0⁻¹ * (2 * (M0 * (|C0| * R0⁻¹ * N0))) := by
      rw [abs_mul, abs_of_nonneg ht0inv0]
      exact mul_le_mul_of_nonneg_left hsumi ht0inv0
    have hkey : 3 * (M0 * (|C0| * R0⁻¹ ^ 2 * N0)) +
        t0⁻¹ * (2 * (M0 * (|C0| * R0⁻¹ * N0))) ≤ Csecond * R⁻¹ ^ 2 * NR := by
      calc
        3 * (M0 * (|C0| * R0⁻¹ ^ 2 * N0)) +
            t0⁻¹ * (2 * (M0 * (|C0| * R0⁻¹ * N0))) ≤
          3 * (M0 * (|C0| * (Q ^ 2 * R⁻¹ ^ 2) * (KN * NR))) +
            (2 * R)⁻¹ * (2 * (M0 * (|C0| * (Q * R⁻¹) * (KN * NR)))) := by
              simp_rw [hR0_inv_sq, hR0_inv]
              gcongr
        _ = Csecond * R⁻¹ ^ 2 * NR := by
              rw [hCseconddef]
              field_simp [hR.ne'] <;> ring
    rw [hDval]
    calc
      |(∑ j : Fin 3, m D j 0 * (Dsm D j).eval U' p') +
          t0⁻¹ * (∑ i : Fin 2, m1 D i 0 *
            fderiv ℝ U' p' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1))| ≤
        |∑ j : Fin 3, m D j 0 * (Dsm D j).eval U' p'| +
          |t0⁻¹ * (∑ i : Fin 2, m1 D i 0 *
            fderiv ℝ U' p' (EuclideanSpace.single (Sum.inr (Sum.inr i)) 1))| :=
        abs_add_le _ _
      _ ≤ 3 * (M0 * (|C0| * R0⁻¹ ^ 2 * N0)) +
          t0⁻¹ * (2 * (M0 * (|C0| * R0⁻¹ * N0))) := add_le_add hsumj hsecond_abs
      _ ≤ Csecond * R⁻¹ ^ 2 * NR := hkey
      _ ≤ C * R⁻¹ ^ 2 * NR := by
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_right hCsecond_le
            (mul_nonneg (sq_nonneg R⁻¹) hNR0))

/-- Far-field harmonic bound, with the exact statement of the tracked open target. -/
theorem harmonicBound_far_m7 [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) (b : κ)
    (IH : ∀ e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d, ∃ C : ℝ,
      ∀ p ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2), ∀ R : ℝ, 0 < R →
        HarmonicBoundAt (fun a : {a : κ // a ≠ b} => β a.1) e' C p R) :
    ∃ C : ℝ, ∀ p ∈ regularModel κ ι, ∀ R : ℝ, 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HarmonicBoundAt β e C p R := by
  classical
  let e' := Classical.choice (swarm_flattenIndexEquiv b e)
  obtain ⟨C0, hC0⟩ := IH e'
  obtain ⟨C, hC⟩ := harmonicBound_far_pos_m7 hd β hβ e b e' hC0
  refine ⟨C, ?_⟩
  intro p hp R hR hRb
  let t : ℝ := Complex.arg (p.cone b)
  let p' : RealConeModel κ ι := coneRot (ι := ι) b (-t) p
  have hp'reg : p' ∈ regularModel κ ι :=
    (swarm_regularModel_coneRot_iff b (-t) p).mpr hp
  have hRb' : R ≤ ‖p'.cone b‖ / 2 := by
    dsimp [p']
    rw [coneRot_norm_cone_m7]
    exact hRb
  have hpos : ∃ t0 : ℝ, 0 < t0 ∧ p'.cone b = (t0 : ℂ) := by
    refine ⟨‖p.cone b‖, norm_pos_iff.mpr (hp b), ?_⟩
    exact coneRot_neg_arg_cone_m7 b p
  have hbound' := hC p' hp'reg R hR hRb' hpos
  exact harmonicBoundAt_pullback_coneRot_m7 (t := t) hp hR (by
    simpa only [p', t] using hbound')

end M7

/-- Far from the singular set of the factor `b`. Rotate so that `p.cone b > 0`
(`cone_isWeakSolution_rot`, `swarm_isRep_coneRot_pullback`), flatten `b` (`flatten_ball`,
`flatten_transport`), use `IH` at `flatten β b p`, and return with `eval_flatten` and
`‖p.cone b‖⁻¹ ≤ 1 / (2 R)`. -/
theorem harmonicBound_far [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) (b : κ)
    (IH : ∀ e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d, ∃ C : ℝ,
      ∀ p ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2), ∀ R : ℝ, 0 < R →
        HarmonicBoundAt (fun a : {a : κ // a ≠ b} => β a.1) e' C p R) :
    ∃ C : ℝ, ∀ p ∈ regularModel κ ι, ∀ R : ℝ, 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HarmonicBoundAt β e C p R := by
  exact M7.harmonicBound_far_m7 hd β hβ e b IH

set_option maxHeartbeats 4000000

lemma m9_harmonicBoundAt_mono {β : κ → ConeAngle} {e : RealConeIndex κ ι ≃ Fin d}
    {C C' : ℝ} {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) (hCC : C ≤ C')
    (h : HarmonicBoundAt β e C p R) : HarmonicBoundAt β e C' p R := by
  intro hpair U hh hU
  obtain ⟨h1, h2, h3⟩ := h hpair U hh hU
  have hs := Real.sqrt_nonneg (scaledNormSq hpair.fst (Metric.ball (coordIso e p) R) R)
  have hRinv : 0 ≤ R⁻¹ := (inv_pos.mpr hR).le
  have hR2 : 0 ≤ R⁻¹ ^ 2 := sq_nonneg _
  refine ⟨h1.trans ?_, h2.trans ?_, fun D => (h3 D).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hCC hs
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hRinv) hs
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hR2) hs

lemma m9_isRep_restrict {e : RealConeIndex κ ι ≃ Fin d}
    {Ωbig Ωsmall : Set 𝔼} (hsub : Ωsmall ⊆ Ωbig)
    {h : L2Pair volume Ωbig} {U : RealConeModel κ ι → ℝ}
    (hU : IsRep e h U) : IsRep e (L2Pair.restrict hsub h) U := by
  refine ⟨?_, ?_⟩
  · have h1 := restrictLp_ae hsub h.fst
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub hU.ae_eq
    filter_upwards [h1, h2] with x hx1 hx2
    rw [L2Pair.restrict_fst, hx1, hx2]
  · refine hU.contDiffOn.mono ?_
    intro y hy
    exact ⟨hsub hy.1, hy.2⟩

lemma m9_sqrt_scaledNormSq_le_of_subset {f : 𝔼 → ℝ} {x y : 𝔼} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (hsub : Metric.ball x r ⊆ Metric.ball y R)
    (hf : MemLp f 2 (volume.restrict (Metric.ball y R))) :
    Real.sqrt (scaledNormSq f (Metric.ball x r) r) ≤
      (R / r) ^ d * Real.sqrt (scaledNormSq f (Metric.ball y R) R) := by
  have hSN := m5_scaledNormSq_ball_subset (d := d) hr hR hsub hf
  have hSN0 : 0 ≤ scaledNormSq f (Metric.ball y R) R := m5_scaledNormSq_nonneg hR
  have ht1 : (1 : ℝ) ≤ R / r := (one_le_div hr).mpr hrR
  have hpow1 : (1 : ℝ) ≤ (R / r) ^ d := one_le_pow₀ ht1
  have hsqrtpow : Real.sqrt ((R / r) ^ d) ≤ (R / r) ^ d := by
    have hle : (R / r) ^ d ≤ ((R / r) ^ d) ^ 2 := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left hpow1 (by positivity : 0 ≤ (R / r) ^ d)
    calc Real.sqrt ((R / r) ^ d) ≤ Real.sqrt (((R / r) ^ d) ^ 2) := Real.sqrt_le_sqrt hle
      _ = (R / r) ^ d := Real.sqrt_sq (by positivity)
  calc Real.sqrt (scaledNormSq f (Metric.ball x r) r)
      ≤ Real.sqrt ((R / r) ^ d * scaledNormSq f (Metric.ball y R) R) := Real.sqrt_le_sqrt hSN
    _ = Real.sqrt ((R / r) ^ d) * Real.sqrt (scaledNormSq f (Metric.ball y R) R) :=
        Real.sqrt_mul (by positivity) _
    _ ≤ (R / r) ^ d * Real.sqrt (scaledNormSq f (Metric.ball y R) R) :=
        mul_le_mul_of_nonneg_right hsqrtpow (Real.sqrt_nonneg _)

lemma m9_harmonicBoundAt_restrict_radius {β : κ → ConeAngle} {e : RealConeIndex κ ι ≃ Fin d}
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {p : RealConeModel κ ι} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (hbound : HarmonicBoundAt β e C₀ p r) :
    HarmonicBoundAt β e (C₀ * (R / r) ^ (d + 2)) p R := by
  intro hpair U hh hU
  have hsub : Metric.ball (coordIso e p) r ⊆ Metric.ball (coordIso e p) R :=
    Metric.ball_subset_ball hrR
  let hpair_r : L2Pair volume (Metric.ball (coordIso e p) r) := L2Pair.restrict hsub hpair
  have hh_r : (coneCoeff β e).IsWeakSolution 0 hpair_r := by
    have h := hh.restrict hsub
    simpa using h
  have hU_r : IsRep e hpair_r U := m9_isRep_restrict hsub hU
  obtain ⟨h1, h2, h3⟩ := hbound hpair_r U hh_r hU_r
  have hSNeq : scaledNormSq hpair_r.fst (Metric.ball (coordIso e p) r) r =
      scaledNormSq hpair.fst (Metric.ball (coordIso e p) r) r :=
    m5_scaledNormSq_restrict_fst hsub hpair r
  have hN : Real.sqrt (scaledNormSq hpair_r.fst (Metric.ball (coordIso e p) r) r) ≤
      (R / r) ^ d * Real.sqrt (scaledNormSq hpair.fst (Metric.ball (coordIso e p) R) R) := by
    rw [hSNeq]
    exact m9_sqrt_scaledNormSq_le_of_subset hr hR hrR hsub (Lp.memLp hpair.fst)
  set t : ℝ := R / r with ht
  have ht1 : (1 : ℝ) ≤ t := (one_le_div hr).mpr hrR
  have ht0 : 0 ≤ t := le_trans zero_le_one ht1
  have hN0 : 0 ≤ Real.sqrt (scaledNormSq hpair.fst (Metric.ball (coordIso e p) R) R) :=
    Real.sqrt_nonneg _
  have hRinv0 : 0 ≤ R⁻¹ := (inv_pos.mpr hR).le
  have hinv_eq : r⁻¹ = t * R⁻¹ := by
    rw [ht]; field_simp
  have hpow_le : ∀ k : ℕ, k ≤ d + 2 → t ^ k ≤ t ^ (d + 2) := fun k hk =>
    pow_le_pow_right₀ ht1 hk
  have hNr : Real.sqrt (scaledNormSq hpair_r.fst (Metric.ball (coordIso e p) r) r) ≤
      t ^ d * Real.sqrt (scaledNormSq hpair.fst (Metric.ball (coordIso e p) R) R) := by
    simpa [ht] using hN
  refine ⟨?_, ?_, fun D => ?_⟩
  · calc |U p| ≤ C₀ * Real.sqrt (scaledNormSq hpair_r.fst
        (Metric.ball (coordIso e p) r) r) := h1
      _ ≤ C₀ * (t ^ d * Real.sqrt (scaledNormSq hpair.fst
          (Metric.ball (coordIso e p) R) R)) :=
          mul_le_mul_of_nonneg_left hNr hC₀
      _ ≤ C₀ * t ^ (d + 2) * Real.sqrt (scaledNormSq hpair.fst
          (Metric.ball (coordIso e p) R) R) := by
          have htd : t ^ d ≤ t ^ (d + 2) := hpow_le d (Nat.le_add_right d 2)
          nlinarith [mul_le_mul_of_nonneg_left htd hC₀, hN0]
  · calc ‖fderiv ℝ U p‖ ≤ C₀ * r⁻¹ * Real.sqrt (scaledNormSq hpair_r.fst
        (Metric.ball (coordIso e p) r) r) := h2
      _ ≤ C₀ * r⁻¹ * (t ^ d * Real.sqrt (scaledNormSq hpair.fst
          (Metric.ball (coordIso e p) R) R)) :=
          mul_le_mul_of_nonneg_left hNr (mul_nonneg hC₀ (inv_nonneg.mpr hr.le))
      _ = C₀ * t ^ (d + 1) * R⁻¹ * Real.sqrt (scaledNormSq hpair.fst
          (Metric.ball (coordIso e p) R) R) := by
          rw [hinv_eq]; ring
      _ ≤ C₀ * t ^ (d + 2) * R⁻¹ * Real.sqrt (scaledNormSq hpair.fst
          (Metric.ball (coordIso e p) R) R) := by
          have htd : t ^ (d + 1) ≤ t ^ (d + 2) := hpow_le (d + 1) (by omega)
          have hcoef : C₀ * t ^ (d + 1) ≤ C₀ * t ^ (d + 2) :=
            mul_le_mul_of_nonneg_left htd hC₀
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hRinv0) hN0
  · have hD := h3 D
    calc |D.eval U p| ≤ C₀ * r⁻¹ ^ 2 * Real.sqrt (scaledNormSq hpair_r.fst
          (Metric.ball (coordIso e p) r) r) := hD
      _ ≤ C₀ * r⁻¹ ^ 2 * (t ^ d * Real.sqrt (scaledNormSq hpair.fst
          (Metric.ball (coordIso e p) R) R)) :=
          mul_le_mul_of_nonneg_left hNr (mul_nonneg hC₀ (sq_nonneg _))
      _ = C₀ * t ^ (d + 2) * R⁻¹ ^ 2 * Real.sqrt (scaledNormSq hpair.fst
          (Metric.ball (coordIso e p) R) R) := by
          rw [hinv_eq]; ring
      _ ≤ C₀ * t ^ (d + 2) * R⁻¹ ^ 2 * Real.sqrt (scaledNormSq hpair.fst
          (Metric.ball (coordIso e p) R) R) := le_rfl


noncomputable def m9_pureEucl (c : ι → ℝ) : RealConeModel κ ι :=
  RealConeModel.ofCones 0 c

@[simp] lemma m9_pureEucl_cone (c : ι → ℝ) (a : κ) :
    (m9_pureEucl (κ := κ) (ι := ι) c).cone a = 0 := by
  simp [m9_pureEucl]

@[simp] lemma m9_pureEucl_eucl (c : ι → ℝ) (i : ι) :
    (m9_pureEucl (κ := κ) (ι := ι) c).eucl i = c i := by
  simp [m9_pureEucl]

@[simp] lemma m9_cone_sub_pureEucl (y : RealConeModel κ ι) (c : ι → ℝ) (a : κ) :
    (y - m9_pureEucl (κ := κ) (ι := ι) c).cone a = y.cone a := by
  simp

@[simp] lemma m9_eucl_sub_pureEucl (y : RealConeModel κ ι) (c : ι → ℝ) (i : ι) :
    (y - m9_pureEucl (κ := κ) (ι := ι) c).eucl i = y.eucl i - c i := by
  simp

lemma m9_mem_regularModel_sub_pureEucl_iff (c : ι → ℝ) (y : RealConeModel κ ι) :
    y - m9_pureEucl (κ := κ) (ι := ι) c ∈ regularModel κ ι ↔ y ∈ regularModel κ ι := by
  simp [regularModel]

lemma m9_contDiffOn_sub_pureEucl_mem_explicitH2 {β : κ → ConeAngle}
    (hβ : ∀ a, (β a).beta ≤ 1)
    {P : RealConeModel κ ι → ℝ} (hP : P ∈ explicitH2 β) (c : ι → ℝ) :
    (fun y => P (y - m9_pureEucl (κ := κ) (ι := ι) c)) ∈ explicitH2 (ι := ι) β := by
  classical
  refine Submodule.span_induction
    (p := fun f _ => (fun y : RealConeModel κ ι => f (y - m9_pureEucl c)) ∈ explicitH2 (ι := ι) β)
    ?_ ?_ ?_ ?_ hP
  · rintro f (((rfl | ⟨j, rfl⟩) | ⟨a, ha, rfl | rfl⟩) | ⟨cc, Q, hQ, rfl⟩)
    · exact one_mem_explicitH2
    · have hfun : (fun y : RealConeModel κ ι => (fun z => z.eucl j) (y - m9_pureEucl c)) =
          fun y => y.eucl j - c j := by funext y; simp
      rw [hfun]
      have h := Submodule.sub_mem _ (eucl_mem_explicitH2 (β := β) j)
        (Submodule.smul_mem _ (c j) (one_mem_explicitH2 (β := β) (ι := ι)))
      convert h using 1
      funext y; simp
    · have hfun : (fun y : RealConeModel κ ι => harmCosFn (β a).beta 1 a (y - m9_pureEucl c)) =
          harmCosFn (β a).beta 1 a := by
        funext y; simp [harmCosFn]
      rw [hfun]
      exact harmCos_mem_explicitH2 ha
    · have hfun : (fun y : RealConeModel κ ι => harmSinFn (β a).beta 1 a (y - m9_pureEucl c)) =
          harmSinFn (β a).beta 1 a := by
        funext y; simp [harmSinFn]
      rw [hfun]
      exact harmSin_mem_explicitH2 ha
    · -- quadratic
      let a : ι → ℝ := fun i => -(∑ j, Q i j * c j) - ∑ j, Q j i * c j
      let d : ℝ := ∑ i, ∑ j, Q i j * c i * c j
      have hlin : (fun y : RealConeModel κ ι => ∑ i, a i * y.eucl i) ∈ explicitH2 (ι := ι) β := by
        have : (fun y : RealConeModel κ ι => ∑ i, a i * y.eucl i) =
            ∑ i, a i • (fun y : RealConeModel κ ι => y.eucl i) := by
          funext y
          simp [Finset.sum_apply]
        rw [this]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (eucl_mem_explicitH2 i)
      have hconst : (fun _ : RealConeModel κ ι => d) ∈ explicitH2 (ι := ι) β := by
        have := Submodule.smul_mem _ d (one_mem_explicitH2 (β := β) (ι := ι))
        convert this using 1
        funext y; simp
      have hgoal : (fun y : RealConeModel κ ι => quadFn cc Q (y - m9_pureEucl c)) =
          quadFn cc Q + ((fun y : RealConeModel κ ι => ∑ i, a i * y.eucl i) +
            (fun _ : RealConeModel κ ι => d)) := by
        funext y
        simp only [Pi.add_apply, quadFn, RealConeModel.cone_sub, m9_pureEucl_cone, sub_zero,
          m9_eucl_sub_pureEucl]
        set s : ι → ℝ := fun i => y.eucl i
        have hquad : (∑ i, ∑ j, Q i j * ((s i - c i) * (s j - c j))) =
            (∑ i, ∑ j, Q i j * (s i * s j)) + (∑ i, a i * s i) + d := by
          have h1 : ∀ i j : ι, Q i j * ((s i - c i) * (s j - c j)) =
              Q i j * (s i * s j) - Q i j * c j * s i - Q i j * c i * s j + Q i j * c i * c j := by
            intro i j; ring
          simp_rw [h1]
          have hsep : (∑ i, ∑ j, (Q i j * (s i * s j) - Q i j * c j * s i -
              Q i j * c i * s j + Q i j * c i * c j)) =
              (∑ i, ∑ j, Q i j * (s i * s j)) -
                (∑ i, ∑ j, Q i j * c j * s i) -
                (∑ i, ∑ j, Q i j * c i * s j) +
                (∑ i, ∑ j, Q i j * c i * c j) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          rw [hsep]
          have hA : (∑ i, ∑ j, Q i j * c j * s i) = ∑ i, (∑ j, Q i j * c j) * s i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
          have hB : (∑ i, ∑ j, Q i j * c i * s j) = ∑ i, (∑ j, Q j i * c j) * s i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
          rw [hA, hB]
          have ha_sum : (∑ i, a i * s i) = -(∑ i, (∑ j, Q i j * c j) * s i) -
              (∑ i, (∑ j, Q j i * c j) * s i) := by
            simp only [a, sub_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
          rw [ha_sum]
          simp only [d]
          ring
        rw [show (∑ i, (∑ j, Q i j * ((s i - c i) * (s j - c j)))) =
            (∑ i, ∑ j, Q i j * ((s i - c i) * (s j - c j))) from rfl]
        rw [hquad]
        simp only [s]
        ring
      rw [hgoal]
      exact Submodule.add_mem _ (quadFn_mem_explicitH2 hQ) (Submodule.add_mem _ hlin hconst)
  · have h : (fun y : RealConeModel κ ι => (0 : ℝ)) = 0 := rfl
    simp only [Pi.zero_apply]; exact Submodule.zero_mem _
  · intro f g hf hg ihf ihg
    have hfun : (fun y : RealConeModel κ ι => (f + g) (y - m9_pureEucl c)) =
        (fun y => f (y - m9_pureEucl c)) + (fun y => g (y - m9_pureEucl c)) := rfl
    rw [hfun]
    exact Submodule.add_mem _ ihf ihg
  · intro r f hf ihf
    have hfun : (fun y : RealConeModel κ ι => (r • f) (y - m9_pureEucl c)) =
        r • (fun y => f (y - m9_pureEucl c)) := rfl
    rw [hfun]
    exact Submodule.smul_mem _ r ihf

lemma m9_contDiffOn_sub_pureEucl_of_explicitH2 {β : κ → ConeAngle}
    (hβ : ∀ a, (β a).beta ≤ 1)
    {P : RealConeModel κ ι → ℝ} (hP : P ∈ explicitH2 β) (c : ι → ℝ) :
    ContDiffOn ℝ 2 (fun y => P (y - m9_pureEucl (κ := κ) (ι := ι) c))
      (regularModel κ ι) := by
  have hclass := explicitH2_le_classicalHarmonic hβ hP
  have hsub : ContDiff ℝ 2 (fun y : RealConeModel κ ι => y - m9_pureEucl c) :=
    contDiff_id.sub contDiff_const
  have hmaps : MapsTo (fun y : RealConeModel κ ι => y - m9_pureEucl c)
      (regularModel κ ι) (regularModel κ ι) := by
    intro y hy
    exact (m9_mem_regularModel_sub_pureEucl_iff c y).mpr hy
  have h := hclass.contDiffOn.comp hsub.contDiffOn hmaps
  simpa only [Function.comp_def] using h

lemma m9_exists_isRep_explicitH2 [NeZero d]
    {β : κ → ConeAngle} (hβ : ∀ a, (β a).beta ≤ 1)
    {P : RealConeModel κ ι → ℝ} (hP : P ∈ explicitH2 β)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ v : L2Pair volume Ω, (coneCoeff β e).IsWeakSolution 0 v ∧ IsRep e v P := by
  obtain ⟨hu, hg, hv⟩ := isWeakSolution_of_mem_explicitH2 hβ hP e hΩ hb
  refine ⟨classicalPair hu hg, hv, ?_, ?_⟩
  · filter_upwards [hu.coeFn_toLp] with x hx
    rw [classicalPair_fst, hx]
  · exact (explicitH2_le_classicalHarmonic hβ hP).contDiffOn.mono inter_subset_right


lemma m9_contDiffAt_comp_toModel {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hU : ContDiffAt ℝ 2 U y) :
    ContDiffAt ℝ 2 (fun c : PolarPoint κ ι => U c.toModel) (polarOf y) := by
  have hU' : ContDiffAt ℝ 2 U (polarOf y).toModel := by
    simpa only [polarOf_toModel] using hU
  have h := hU'.comp (polarOf y) (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffAt
  simpa [Function.comp_def] using h

lemma m9_D2Op_eval_add {β : κ → ConeAngle} {D : D2Op β ι}
    {U V : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hU : ContDiffAt ℝ 2 U y) (hV : ContDiffAt ℝ 2 V y) :
    D.eval (fun z => U z + V z) y = D.eval U y + D.eval V y := by
  have hU' := m9_contDiffAt_comp_toModel (κ := κ) (ι := ι) hU
  have hV' := m9_contDiffAt_comp_toModel (κ := κ) (ι := ι) hV
  have hfun : (fun c : PolarPoint κ ι => (U c.toModel + V c.toModel)) =
      (fun c : PolarPoint κ ι => U c.toModel) + (fun c => V c.toModel) := rfl
  change D.apply (fun c : PolarPoint κ ι => U c.toModel + V c.toModel) (polarOf y) = _
  rw [hfun, D2Op.apply_add hU' hV']
  rfl

lemma m9_D2Op_eval_const_smul {β : κ → ConeAngle} {D : D2Op β ι}
    {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (r : ℝ)
    (hU : ContDiffAt ℝ 2 U y) :
    D.eval (fun z => r * U z) y = r * D.eval U y := by
  have hU' := m9_contDiffAt_comp_toModel (κ := κ) (ι := ι) hU
  have hfun : (fun c : PolarPoint κ ι => r * U c.toModel) =
      r • (fun c : PolarPoint κ ι => U c.toModel) := rfl
  change D.apply (fun c : PolarPoint κ ι => r * U c.toModel) (polarOf y) = _
  rw [hfun, D2Op.apply_const_smul hU' r]
  rfl

lemma m9_D2Op_eval_sub {β : κ → ConeAngle} {D : D2Op β ι}
    {U V : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hU : ContDiffAt ℝ 2 U y) (hV : ContDiffAt ℝ 2 V y) :
    D.eval (fun z => U z - V z) y = D.eval U y - D.eval V y := by
  have hneg : ContDiffAt ℝ 2 (fun z => -V z) y := hV.neg
  have hfun : (fun z : RealConeModel κ ι => U z - V z) = fun z => U z + (-V z) := by
    funext z; ring
  rw [hfun, m9_D2Op_eval_add hU hneg]
  have hneg2 : D.eval (fun z : RealConeModel κ ι => -V z) y = - D.eval V y := by
    have := m9_D2Op_eval_const_smul (D := D) (-1) hV
    simpa using this
  rw [hneg2]; ring

noncomputable def m9_polarAdd (v c : PolarPoint κ ι) : PolarPoint κ ι :=
  fun k => c k + v k

noncomputable def m9_shiftS (v : ι → ℝ) : PolarPoint κ ι :=
  fun k => match k with
  | .s i => v i
  | _ => 0

lemma m9_polarAdd_update (v c : PolarPoint κ ι) (k : ConeVar κ ι) (u : ℝ) :
    m9_polarAdd v (Function.update c k u) =
      Function.update (m9_polarAdd v c) k (v k + u) := by
  funext j
  by_cases h : j = k
  · subst h
    simp [m9_polarAdd, add_comm]
  · simp [m9_polarAdd, Function.update, h]

lemma m9_toModel_polarAdd_S (v : ι → ℝ) (c : PolarPoint κ ι) :
    (m9_polarAdd (m9_shiftS (κ := κ) (ι := ι) v) c).toModel =
      c.toModel + m9_pureEucl (κ := κ) (ι := ι) v := by
  refine RealConeModel.ext_cone_eucl (fun a => ?_) (fun i => ?_)
  · simp [m9_polarAdd, m9_shiftS, m9_pureEucl, PolarPoint.cone_toModel,
      RealConeModel.cone_add]
  · simp [m9_polarAdd, m9_shiftS, m9_pureEucl, PolarPoint.eucl_toModel,
      RealConeModel.eucl_add]

lemma m9_polarOf_sub_pureEucl (p : RealConeModel κ ι) (v : ι → ℝ) :
    polarOf (p - m9_pureEucl (κ := κ) (ι := ι) v) =
      m9_polarAdd (m9_shiftS (κ := κ) (ι := ι) (-v)) (polarOf p) := by
  funext k
  cases k with
  | r a => simp [polarOf, m9_polarAdd, m9_shiftS, m9_pureEucl]
  | θ a => simp [polarOf, m9_polarAdd, m9_shiftS, m9_pureEucl]
  | s i =>
    simp only [polarOf, m9_polarAdd, m9_shiftS, m9_pureEucl, RealConeModel.eucl_sub,
      RealConeModel.eucl_ofCones]
    simp [sub_eq_add_neg]

lemma m9_pd_polarAdd (W : PolarPoint κ ι → ℝ) (v : PolarPoint κ ι)
    (k : ConeVar κ ι) (c : PolarPoint κ ι) :
    pd k (fun c => W (m9_polarAdd v c)) c = pd k W (m9_polarAdd v c) := by
  simp only [pd]
  have hfun : (fun u => W (m9_polarAdd v (Function.update c k u))) =
      fun u => W (Function.update (m9_polarAdd v c) k (v k + u)) := by
    funext u; rw [m9_polarAdd_update]
  rw [hfun]
  have hvk : v k + c k = m9_polarAdd v c k := by simp [m9_polarAdd, add_comm]
  have h := deriv_comp_const_add (fun x =>
    W (Function.update (m9_polarAdd v c) k x)) (v k) (c k)
  rw [h, hvk]

lemma m9_pd_pd_polarAdd (W : PolarPoint κ ι → ℝ) (v : PolarPoint κ ι)
    (k l : ConeVar κ ι) (c : PolarPoint κ ι) :
    pd k (pd l (fun c => W (m9_polarAdd v c))) c =
      pd k (pd l W) (m9_polarAdd v c) := by
  have hpd : pd l (fun c => W (m9_polarAdd v c)) =
      fun c => pd l W (m9_polarAdd v c) := by
    funext c'; exact m9_pd_polarAdd W v l c'
  rw [hpd]
  change deriv (fun u => pd l W (m9_polarAdd v (Function.update c k u))) (c k) = _
  have hfun : (fun u => pd l W (m9_polarAdd v (Function.update c k u))) =
      fun u => (pd l W) (Function.update (m9_polarAdd v c) k (v k + u)) := by
    funext u; rw [m9_polarAdd_update]
  rw [hfun]
  have hvk : v k + c k = m9_polarAdd v c k := by simp [m9_polarAdd, add_comm]
  have h := deriv_comp_const_add (fun x =>
    (pd l W) (Function.update (m9_polarAdd v c) k x)) (v k) (c k)
  rw [h, hvk]
  rfl

lemma m9_D2Op_apply_polarAdd {β : κ → ConeAngle} (D : D2Op β ι)
    (W : PolarPoint κ ι → ℝ) (v : PolarPoint κ ι)
    (hv : ∀ a, v (.r a) = 0) (c : PolarPoint κ ι) :
    D.apply (fun c' => W (m9_polarAdd v c')) c = D.apply W (m9_polarAdd v c) := by
  cases D with
  | ss i j => simp only [D2Op.apply, m9_pd_pd_polarAdd]
  | rs a i => simp only [D2Op.apply, m9_pd_pd_polarAdd]
  | θs a i =>
    simp only [D2Op.apply, m9_pd_polarAdd, m9_pd_pd_polarAdd]
    simp [m9_polarAdd, hv a]
  | rr a b hab => simp only [D2Op.apply, m9_pd_pd_polarAdd]
  | θθ a b hab =>
    simp only [D2Op.apply, m9_pd_polarAdd, m9_pd_pd_polarAdd]
    simp [m9_polarAdd, hv a, hv b]
  | rθ a b hab =>
    simp only [D2Op.apply, m9_pd_polarAdd, m9_pd_pd_polarAdd]
    simp [m9_polarAdd, hv b]
  | lap a =>
    simp only [D2Op.apply, coneLaplacian, m9_pd_polarAdd, m9_pd_pd_polarAdd]
    simp [m9_polarAdd, hv a]
  | rrPure a h => simp only [D2Op.apply, m9_pd_pd_polarAdd]
  | θθPure a h =>
    simp only [D2Op.apply, m9_pd_polarAdd, m9_pd_pd_polarAdd]
    simp [m9_polarAdd, hv a]
  | rθPure a h =>
    simp only [D2Op.apply, m9_pd_polarAdd, m9_pd_pd_polarAdd]
    simp [m9_polarAdd, hv a]

lemma m9_pureEucl_neg (v : ι → ℝ) :
    m9_pureEucl (κ := κ) (ι := ι) (-v) = -m9_pureEucl (κ := κ) (ι := ι) v := by
  refine RealConeModel.ext_cone_eucl (fun a => ?_) (fun i => ?_)
  · apply Complex.ext <;> simp [m9_pureEucl, RealConeModel.ofCones, RealConeModel.cone]
  · simp [m9_pureEucl, RealConeModel.ofCones, RealConeModel.eucl]

lemma m9_shiftS_r (v : ι → ℝ) (a : κ) : m9_shiftS (κ := κ) (ι := ι) v (.r a) = 0 := rfl

lemma m9_D2Op_eval_sub_pureEucl {β : κ → ConeAngle} (D : D2Op β ι)
    (P : RealConeModel κ ι → ℝ) (v : ι → ℝ) (p : RealConeModel κ ι) :
    D.eval (fun y => P (y - m9_pureEucl (κ := κ) (ι := ι) v)) p =
      D.eval P (p - m9_pureEucl (κ := κ) (ι := ι) v) := by
  let Ppol : PolarPoint κ ι → ℝ := fun c => P c.toModel
  have hfun : (fun c : PolarPoint κ ι =>
      P (c.toModel - m9_pureEucl (κ := κ) (ι := ι) v)) =
      fun c => Ppol (m9_polarAdd (m9_shiftS (κ := κ) (ι := ι) (-v)) c) := by
    funext c
    simp only [Ppol]
    rw [m9_toModel_polarAdd_S (κ := κ) (ι := ι) (-v) c, m9_pureEucl_neg]
    simp [sub_eq_add_neg]
  unfold D2Op.eval
  change D.apply (fun c : PolarPoint κ ι =>
    P (c.toModel - m9_pureEucl (κ := κ) (ι := ι) v)) (polarOf p) = _
  rw [hfun, m9_D2Op_apply_polarAdd D Ppol (m9_shiftS (κ := κ) (ι := ι) (-v))
    (fun a => m9_shiftS_r (κ := κ) (ι := ι) (-v) a) (polarOf p)]
  rw [← m9_polarOf_sub_pureEucl (κ := κ) (ι := ι) p v]


lemma m9_fderiv_sub_pureEucl_apply (P : RealConeModel κ ι → ℝ) (c : ι → ℝ)
    (y v : RealConeModel κ ι)
    (hP : DifferentiableAt ℝ P (y - m9_pureEucl (κ := κ) (ι := ι) c)) :
    fderiv ℝ (fun z : RealConeModel κ ι => P (z - m9_pureEucl (κ := κ) (ι := ι) c)) y v =
      fderiv ℝ P (y - m9_pureEucl (κ := κ) (ι := ι) c) v := by
  have hlin : HasFDerivAt (fun z : RealConeModel κ ι => z - m9_pureEucl (κ := κ) (ι := ι) c)
      (ContinuousLinearMap.id ℝ (RealConeModel κ ι)) y := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) y).sub_const (m9_pureEucl (κ := κ) (ι := ι) c)
  have hcomp := hP.hasFDerivAt.comp y hlin
  have hfun : (fun z : RealConeModel κ ι => P (z - m9_pureEucl (κ := κ) (ι := ι) c)) =
      P ∘ (fun z : RealConeModel κ ι => z - m9_pureEucl (κ := κ) (ι := ι) c) := rfl
  rw [hfun, hcomp.fderiv]
  simp


lemma m9_holderExponentBound_nonneg {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    0 ≤ holderExponentBound b := by
  unfold holderExponentBound
  split_ifs with h
  · have hb2 : (2 : ℝ) ≤ b⁻¹ := by
      have h1 : (1 / 2 : ℝ)⁻¹ < b⁻¹ :=
        (inv_lt_inv₀ (by norm_num : (0:ℝ) < 1/2) hb0).mpr h
      norm_num at h1
      linarith
    linarith
  · have hb2 : (1 : ℝ) ≤ b⁻¹ := by
      have h1 : (1 : ℝ)⁻¹ < b⁻¹ := (inv_lt_inv₀ zero_lt_one hb0).mpr hb1
      norm_num at h1
      linarith
    linarith

lemma m9_fderiv_sub_pureEucl (P : RealConeModel κ ι → ℝ) (c : ι → ℝ)
    (y : RealConeModel κ ι)
    (hP : DifferentiableAt ℝ P (y - m9_pureEucl (κ := κ) (ι := ι) c)) :
    fderiv ℝ (fun z : RealConeModel κ ι => P (z - m9_pureEucl (κ := κ) (ι := ι) c)) y =
      fderiv ℝ P (y - m9_pureEucl (κ := κ) (ι := ι) c) := by
  apply ContinuousLinearMap.ext
  intro v
  exact m9_fderiv_sub_pureEucl_apply P c y v hP

lemma m9_fst_sub_l2Pair {Ω : Set 𝔼} (v w : L2Pair volume Ω) :
    (v - w).fst = v.fst - w.fst := by
  have h := (WithLp.fstL 2 ℝ (Lp ℝ 2 (volume.restrict Ω))
    (Lp 𝔼 2 (volume.restrict Ω))).map_sub v w
  simpa [WithLp.fstL_apply] using h

lemma m9_isWeakSolution_zero_sub {β : κ → ConeAngle} {e : RealConeIndex κ ι ≃ Fin d}
    {Ω : Set 𝔼} {v w : L2Pair volume Ω}
    (hv : (coneCoeff β e).IsWeakSolution 0 v)
    (hw : (coneCoeff β e).IsWeakSolution 0 w) :
    (coneCoeff β e).IsWeakSolution 0 (v - w) := by
  have h := hv.sub hw
  rwa [sub_self] at h


def m9_H2ScaledProp (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (C_H2 : ℝ) : Prop :=
  ∀ P ∈ explicitH2 (ι := ι) β, ∀ R : ℝ, 0 < R →
    (∀ y ∈ ball (0 : RealConeModel κ ι) R ∩ regularModel κ ι,
      ContDiffAt ℝ 2 P y ∧
      |P y| ≤ C_H2 * √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R) R) ∧
      ‖fderiv ℝ P y‖ ≤
        C_H2 * R⁻¹ * √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R) R)) ∧
    (∀ D : D2Op β ι, ∃ τ : ℝ,
      |τ| ≤ C_H2 * R⁻¹ ^ 2 * √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R) R) ∧
      ∀ y ∈ regularModel κ ι, D.eval P y = τ)

lemma m9_near_large [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {Cfar C_H2 : ℝ} (hCfar : 0 ≤ Cfar) (hC_H2 : 0 ≤ C_H2)
    (hfar : ∀ b : κ, ∀ p ∈ regularModel κ ι, ∀ R : ℝ, 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HarmonicBoundAt β e Cfar p R)
    (hH2 : m9_H2ScaledProp (κ := κ) (ι := ι) (d := d) β e C_H2)
    [Nonempty κ] {p : RealConeModel κ ι} (hp : p ∈ regularModel κ ι) {b : κ}
    (hmax : ∀ a, ‖p.cone a‖ ≤ ‖p.cone b‖)
    {R : ℝ} (hR : 0 < R) (hRK : 2 * ((Fintype.card κ : ℝ) + 1) * ‖p.cone b‖ < R) :
    HarmonicBoundAt β e
      (Cfar * 4 * ((2 * ((Fintype.card κ : ℝ) + 1)) ^ (d + 4) * 2 ^ d) + C_H2 * 2 ^ (d + 2))
      p R := by
  classical
  intro hpair U hh hU
  have hβle : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set ϱ : ℝ := ‖p.cone b‖ with hϱdef
  have hϱ0 : 0 ≤ ϱ := norm_nonneg _
  have hϱpos : 0 < ϱ := by
    rw [hϱdef]
    exact norm_pos_iff.mpr (hp b)
  set K : ℝ := 2 * (n + 1) with hKdef
  have hKge : (1 : ℝ) ≤ K := by rw [hKdef]; linarith
  have hKge2 : (2 : ℝ) ≤ K := by rw [hKdef]; linarith
  set R₂ : ℝ := R / 2 with hR₂def
  have hR₂pos : 0 < R₂ := by rw [hR₂def]; positivity
  set r : ℝ := ϱ / 2 with hrdef
  have hrpos : 0 < r := by rw [hrdef]; positivity
  set r' : ℝ := (n + 1) * ϱ with hr'def
  have hr'pos : 0 < r' := by rw [hr'def]; positivity
  have hr'R₂ : r' < R₂ := by
    rw [hr'def, hR₂def]
    nlinarith [hn0, hϱ0, hRK]
  have hr'r : r' / r = K := by
    rw [hr'def, hrdef, hKdef]
    field_simp [hϱpos.ne']
  have hr'R₂eq : r' / R₂ = K * ϱ / R := by
    rw [hr'def, hR₂def, hKdef]
    field_simp
  have hrR : r ≤ R := by
    rw [hrdef]
    have hKϱ : K * ϱ < R := by rw [hKdef]; linarith
    have : ϱ / 2 < R / 2 := by nlinarith [hKge2, hϱ0]
    linarith
  have hKϱ_lt_R : K * ϱ < R := by rw [hKdef]; linarith
  have hϱ_le_R : ϱ ≤ R := by nlinarith [hKge, hϱ0, hKϱ_lt_R]
  have hϱ_lt_R : ϱ < R := by nlinarith [hKge2, hϱpos, hKϱ_lt_R]
  have hR2eq : R / R₂ = 2 := by rw [hR₂def]; field_simp
  -- vertex point and distance
  set p₀ : RealConeModel κ ι := vertexOf p with hp₀def
  have hp0_cone : ∀ a, p₀.cone a = 0 := by
    intro a
    rw [hp₀def]; simp [vertexOf]
  have hp0_eq : p₀ = m9_pureEucl (κ := κ) (ι := ι) p.eucl := by
    rw [hp₀def]; rfl
  have hdist_p0 : ‖p - p₀‖ ≤ n * ϱ := by
    rw [hn, hϱdef]
    exact norm_sub_vertexOf_le hϱ0 (fun a => hmax a)
  have hdist_lt_R₂ : ‖p - p₀‖ < R₂ := by
    have h1 : n * ϱ < R / 2 := by nlinarith [hn0, hϱ0, hRK]
    rw [hR₂def]
    exact hdist_p0.trans_lt h1
  have hdist_p0_comm : dist p₀ p = ‖p - p₀‖ := by
    rw [dist_eq_norm, norm_sub_rev]
  -- ball inclusions
  have hsub0 : ball (coordIso e p₀) R₂ ⊆ ball (coordIso e p) R := by
    rw [← (coordIso e).image_ball p₀ R₂, ← (coordIso e).image_ball p R]
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rw [Metric.mem_ball] at hy ⊢
    have htri : dist y p ≤ dist y p₀ + dist p₀ p := dist_triangle y p₀ p
    rw [hdist_p0_comm] at htri
    have hlt : dist y p₀ + ‖p - p₀‖ < R := by
      have h1 : n * ϱ < R / 2 := by nlinarith [hn0, hϱ0, hRK]
      linarith [hy, hdist_p0]
    exact htri.trans_lt hlt
  have hsub_r : ball (coordIso e p) r ⊆ ball (coordIso e p₀) r' := by
    rw [← (coordIso e).image_ball p r, ← (coordIso e).image_ball p₀ r']
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rw [Metric.mem_ball] at hy ⊢
    have htri : dist y p₀ ≤ dist y p + dist p p₀ := dist_triangle y p p₀
    have hpp : dist p p₀ = ‖p - p₀‖ := by rw [dist_eq_norm, norm_sub_rev]
    rw [hpp] at htri
    have hle : r + n * ϱ ≤ r' := by
      rw [hrdef, hr'def]
      nlinarith [hn0, hϱ0]
    exact htri.trans_lt (by linarith [hy, hdist_p0, hle])
  -- restrict to vertex ball and apply vertex expansion
  let h0 : L2Pair volume (ball (coordIso e p₀) R₂) := L2Pair.restrict hsub0 hpair
  have hh0 : (coneCoeff β e).IsWeakSolution 0 h0 := by
    have h := hh.restrict hsub0
    simpa using h
  have hμ0 : ∀ a : κ, (0 : ℝ) ≤ holderExponentBound (β a).beta :=
    fun a => m9_holderExponentBound_nonneg (β a).pos (hβ a)
  obtain ⟨P, hP, hP_N, hdecay⟩ :=
    vertex_expansion (κ := κ) (ι := ι) (d := d) hd β hβ e (μ := 0)
      (by norm_num) hμ0 hp0_cone hR₂pos hh0
  have hP_N' : scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R₂) R₂ ≤
      scaledNormSq (h0.fst : 𝔼 → ℝ) (ball (coordIso e p₀) R₂) R₂ := hP_N
  -- pair for the shifted P
  let Psh : RealConeModel κ ι → ℝ := fun y => P (y - m9_pureEucl (κ := κ) (ι := ι) p.eucl)
  have hPsh_mem : Psh ∈ explicitH2 (ι := ι) β :=
    m9_contDiffOn_sub_pureEucl_mem_explicitH2 hβle hP p.eucl
  have hPsh_contDiff : ContDiffOn ℝ 2 Psh (regularModel κ ι) :=
    m9_contDiffOn_sub_pureEucl_of_explicitH2 hβle hP p.eucl
  obtain ⟨Ppair, hPweak, hPrep⟩ :=
    m9_exists_isRep_explicitH2 (κ := κ) (ι := ι) (d := d) hβle hPsh_mem e
      (Ω := ball (coordIso e p) r) Metric.isOpen_ball Metric.isBounded_ball
  obtain ⟨Ppair_big, -, hPrep_big⟩ :=
    m9_exists_isRep_explicitH2 (κ := κ) (ι := ι) (d := d) hβle hPsh_mem e
      (Ω := ball (coordIso e p₀) r') Metric.isOpen_ball Metric.isBounded_ball
  -- restrict h to ball p r
  have hsub_rR : ball (coordIso e p) r ⊆ ball (coordIso e p) R :=
    Metric.ball_subset_ball hrR
  let hrpair : L2Pair volume (ball (coordIso e p) r) := L2Pair.restrict hsub_rR hpair
  have hhr : (coneCoeff β e).IsWeakSolution 0 hrpair := by
    have h := hh.restrict hsub_rR
    simpa using h
  let w : L2Pair volume (ball (coordIso e p) r) := hrpair - Ppair
  have hhw : (coneCoeff β e).IsWeakSolution 0 w :=
    m9_isWeakSolution_zero_sub hhr hPweak
  let U_w : RealConeModel κ ι → ℝ := fun y => U y - Psh y
  have hwfst : w.fst = hrpair.fst - Ppair.fst := m9_fst_sub_l2Pair hrpair Ppair
  have hae_w : (w.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) r)]
      fun x => (hpair.fst : 𝔼 → ℝ) x - Psh ((coordIso e).symm x) := by
    filter_upwards [Lp.coeFn_sub hrpair.fst Ppair.fst, restrictLp_ae hsub_rR hpair.fst,
      hPrep.ae_eq] with x hx1 hx2 hx3
    rw [hwfst]
    have hx1' : ((hrpair.fst - Ppair.fst : Lp ℝ 2 (volume.restrict (ball (coordIso e p) r))) :
        𝔼 → ℝ) x = (hrpair.fst : 𝔼 → ℝ) x - (Ppair.fst : 𝔼 → ℝ) x := hx1
    have hx2' : (hrpair.fst : 𝔼 → ℝ) x = (hpair.fst : 𝔼 → ℝ) x := by
      simpa [hrpair] using hx2
    rw [hx1', hx2', hx3]
  have hUw : IsRep e w U_w := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_w, ae_restrict_of_ae_restrict_of_subset hsub_rR hU.ae_eq] with x hx1 hx4
      rw [hx1, hx4]
    · -- smoothness
      have hU' : ContDiffOn ℝ 2 U (coordIso e ⁻¹' ball (coordIso e p) r ∩ regularModel κ ι) :=
        hU.contDiffOn.mono (by
          intro y hy
          exact ⟨Metric.ball_subset_ball hrR hy.1, hy.2⟩)
      have hP' : ContDiffOn ℝ 2 Psh (coordIso e ⁻¹' ball (coordIso e p) r ∩ regularModel κ ι) :=
        hPsh_contDiff.mono inter_subset_right
      have h := hU'.sub hP'
      simpa only [U_w, Pi.sub_apply] using h
  -- now the scaled norm estimates
  set N : ℝ := Real.sqrt (scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R) with hNdef
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  -- h0 norm vs hpair norm
  have hSN_h0 : scaledNormSq (h0.fst : 𝔼 → ℝ) (ball (coordIso e p₀) R₂) R₂ ≤
      2 ^ d * scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R := by
    have hae0 : (h0.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p₀) R₂)]
        (hpair.fst : 𝔼 → ℝ) := restrictLp_ae hsub0 hpair.fst
    rw [m5_scaledNormSq_congr_ae hae0]
    have hR2eq' : R / (R / 2) = 2 := by field_simp
    have h := m5_scaledNormSq_ball_subset (d := d) hR₂pos hR hsub0 (Lp.memLp hpair.fst)
    simpa [hR₂def, hR2eq'] using h
  -- N_P bound
  have hSN_P : scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R₂) R₂ ≤
      2 ^ d * scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R :=
    hP_N'.trans hSN_h0
  have hNP_sqrt_le :
      √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R₂) R₂) ≤ 2 ^ d * N := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have h2d1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      have h2d_le : (2 : ℝ) ^ d ≤ ((2 : ℝ) ^ d) ^ 2 := by nlinarith
      have hNrm := m5_scaledNormSq_nonneg (f := (hpair.fst : 𝔼 → ℝ))
        (B := ball (coordIso e p) R) hR
      have hNsq : N ^ 2 = scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R := by
        rw [hNdef, Real.sq_sqrt hNrm]
      calc scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R₂) R₂
          ≤ 2 ^ d * scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R := hSN_P
        _ ≤ (2 ^ d) ^ 2 * scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R :=
            mul_le_mul_of_nonneg_right h2d_le hNrm
        _ = (2 ^ d * N) ^ 2 := by rw [mul_pow, hNsq]
  -- Wfun and its MemLp on ball p0 r'
  set Wfun : 𝔼 → ℝ := fun x => (hpair.fst : 𝔼 → ℝ) x - P ((coordIso e).symm x - p₀) with hWfundef
  have hWfun_mem : MemLp Wfun 2 (volume.restrict (ball (coordIso e p₀) r')) := by
    have hsub_r'R₂ : ball (coordIso e p₀) r' ⊆ ball (coordIso e p₀) R₂ :=
      Metric.ball_subset_ball (le_of_lt hr'R₂)
    have h0m : MemLp (h0.fst : 𝔼 → ℝ) 2 (volume.restrict (ball (coordIso e p₀) r')) :=
      memLp_restrict_of_subset hsub_r'R₂ h0.fst
    have hPm : MemLp (Ppair_big.fst : 𝔼 → ℝ) 2 (volume.restrict (ball (coordIso e p₀) r')) :=
      Lp.memLp Ppair_big.fst
    have hdiff : MemLp (fun x => (h0.fst : 𝔼 → ℝ) x - (Ppair_big.fst : 𝔼 → ℝ) x) 2
        (volume.restrict (ball (coordIso e p₀) r')) := h0m.sub hPm
    have hae0' : (h0.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p₀) r')]
        (hpair.fst : 𝔼 → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset hsub_r'R₂ (restrictLp_ae hsub0 hpair.fst)
    have hPae : (Ppair_big.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p₀) r')]
        fun x => Psh ((coordIso e).symm x) := hPrep_big.ae_eq
    have hcongr : Wfun =ᵐ[volume.restrict (ball (coordIso e p₀) r')]
        fun x => (h0.fst : 𝔼 → ℝ) x - (Ppair_big.fst : 𝔼 → ℝ) x := by
      filter_upwards [hae0', hPae] with x hx0 hxP
      simp only [Wfun, hx0, hxP, Psh, hp0_eq]
    exact MemLp.ae_eq hcongr.symm hdiff
  -- decay at r'
  have hSN_W_big : scaledNormSq Wfun (ball (coordIso e p₀) r') r' ≤
      (K * ϱ / R) ^ 4 * (2 ^ d * scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R) := by
    have hdec := hdecay r' hr'pos (le_of_lt hr'R₂)
    have hexp : 2 * (2 + (0:ℝ)) = 4 := by norm_num
    rw [hexp] at hdec
    have hpow : (r' / R₂) ^ (4 : ℝ) = (r' / R₂) ^ (4 : ℕ) := Real.rpow_natCast _ 4
    rw [hpow] at hdec
    have hae_dec : Wfun =ᵐ[volume.restrict (ball (coordIso e p₀) r')]
        fun x => (h0.fst : 𝔼 → ℝ) x - P ((coordIso e).symm x - p₀) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (le_of_lt hr'R₂))
        (restrictLp_ae hsub0 hpair.fst)] with x hx
      have hx' : (hpair.fst : 𝔼 → ℝ) x = (h0.fst : 𝔼 → ℝ) x := hx.symm
      simp only [Wfun, hx']
    have hdec' : scaledNormSq Wfun (ball (coordIso e p₀) r') r' ≤
        (r' / R₂) ^ 4 * scaledNormSq (h0.fst : 𝔼 → ℝ) (ball (coordIso e p₀) R₂) R₂ := by
      rw [m5_scaledNormSq_congr_ae hae_dec]
      exact hdec
    rw [hr'R₂eq] at hdec'
    calc scaledNormSq Wfun (ball (coordIso e p₀) r') r'
        ≤ (K * ϱ / R) ^ 4 * scaledNormSq (h0.fst : 𝔼 → ℝ) (ball (coordIso e p₀) R₂) R₂ := hdec'
      _ ≤ (K * ϱ / R) ^ 4 * (2 ^ d * scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R) := by
          gcongr
  -- small ball vs big ball for Wfun
  have hSN_W_small : scaledNormSq Wfun (ball (coordIso e p) r) r ≤
      K ^ d * scaledNormSq Wfun (ball (coordIso e p₀) r') r' := by
    have h := m5_scaledNormSq_ball_subset (d := d) hrpos hr'pos hsub_r hWfun_mem
    rwa [hr'r] at h
  -- w.fst = Wfun a.e. on ball p r
  have hw_ae : (w.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) r)] Wfun := by
    filter_upwards [hae_w] with x hx
    rw [hx]
    simp only [Wfun, Psh, hp0_eq]
  have hSN_small_eq : scaledNormSq (w.fst : 𝔼 → ℝ) (ball (coordIso e p) r) r =
      scaledNormSq Wfun (ball (coordIso e p) r) r :=
    m5_scaledNormSq_congr_ae hw_ae
  -- combine
  have hSN_w : scaledNormSq (w.fst : 𝔼 → ℝ) (ball (coordIso e p) r) r ≤
      K ^ (d + 4) * 2 ^ d * (ϱ / R) ^ 4 *
        scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R := by
    rw [hSN_small_eq]
    refine hSN_W_small.trans ?_
    refine (mul_le_mul_of_nonneg_left hSN_W_big (pow_nonneg (by rw [hKdef]; positivity) d)).trans_eq ?_
    field_simp [hR.ne', hKdef]
    ring
  set A : ℝ := K ^ (d + 4) * 2 ^ d with hAdef
  have hA1 : (1 : ℝ) ≤ A := by
    rw [hAdef]
    have h1 : (1 : ℝ) ≤ K ^ (d + 4) := one_le_pow₀ hKge
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  have hA0 : 0 ≤ A := le_trans zero_le_one hA1
  have hNw_bound : Real.sqrt (scaledNormSq (w.fst : 𝔼 → ℝ) (ball (coordIso e p) r) r) ≤
      A * (ϱ / R) ^ 2 * N := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hSN_h_nonneg : 0 ≤ scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R :=
        m5_scaledNormSq_nonneg hR
      have hϱR0 : 0 ≤ ϱ / R := div_nonneg hϱ0 hR.le
      have hsq_eq : (A * (ϱ / R) ^ 2 * N) ^ 2 =
          A ^ 2 * (ϱ / R) ^ 4 * scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R := by
        rw [mul_pow, mul_pow]
        rw [show N ^ 2 = scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R by
          rw [hNdef, Real.sq_sqrt hSN_h_nonneg]]
        ring
      rw [hsq_eq]
      have hstep : A * (ϱ / R) ^ 4 * scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R ≤
          A ^ 2 * (ϱ / R) ^ 4 * scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R := by
        have h1 : A ≤ A ^ 2 := by nlinarith
        have h2 : 0 ≤ (ϱ / R) ^ 4 * scaledNormSq (hpair.fst : 𝔼 → ℝ) (ball (coordIso e p) R) R := by
          positivity
        have := mul_le_mul_of_nonneg_right h1 h2
        nlinarith
      exact hSN_w.trans hstep
  -- apply hfar to w at radius r
  have hfar_w := hfar b p hp r hrpos (le_refl (‖p.cone b‖ / 2))
  obtain ⟨hw1, hw2, hw3⟩ := hfar_w w U_w hhw hUw
  -- P bounds at p - p0
  have hy0_mem : p - p₀ ∈ regularModel κ ι := by
    have := (m9_mem_regularModel_sub_pureEucl_iff (κ := κ) (ι := ι) p.eucl p).mpr hp
    rwa [← hp0_eq] at this
  have hy0_ball : p - p₀ ∈ ball (0 : RealConeModel κ ι) R₂ ∩ regularModel κ ι := by
    refine ⟨?_, hy0_mem⟩
    rw [mem_ball_zero_iff]
    exact hdist_lt_R₂
  have hH2P := hH2 P hP R₂ hR₂pos
  have hH2val := hH2P.1 (p - p₀) hy0_ball
  have hPval_bound : |P (p - p₀)| ≤ C_H2 * (2 ^ d * N) := by
    have h1 : |P (p - p₀)| ≤ C_H2 * √(scaledNormSq (fun x => P ((coordIso e).symm x))
        (ball (0 : 𝔼) R₂) R₂) := hH2val.2.1
    exact h1.trans (mul_le_mul_of_nonneg_left hNP_sqrt_le hC_H2)
  have hPder_bound : ‖fderiv ℝ P (p - p₀)‖ ≤ C_H2 * 2 ^ (d + 1) * R⁻¹ * N := by
    have h1 : ‖fderiv ℝ P (p - p₀)‖ ≤ C_H2 * R₂⁻¹ *
        √(scaledNormSq (fun x => P ((coordIso e).symm x)) (ball (0 : 𝔼) R₂) R₂) := hH2val.2.2
    calc ‖fderiv ℝ P (p - p₀)‖
        ≤ C_H2 * R₂⁻¹ * √(scaledNormSq (fun x => P ((coordIso e).symm x))
            (ball (0 : 𝔼) R₂) R₂) := h1
      _ ≤ C_H2 * R₂⁻¹ * (2 ^ d * N) :=
          mul_le_mul_of_nonneg_left hNP_sqrt_le (mul_nonneg hC_H2 (inv_nonneg.mpr hR₂pos.le))
      _ = C_H2 * 2 ^ (d + 1) * R⁻¹ * N := by
          rw [hR₂def]; field_simp
          rw [show C_H2 * 2 * 2 ^ d * N = C_H2 * (2 * 2 ^ d) * N by ring]
          rw [show (2 : ℝ) * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ']]
          ring
  -- value estimate
  have hUw_at : |U_w p| ≤ Cfar * (A * (ϱ / R) ^ 2 * N) := by
    have h1 : |U_w p| ≤ Cfar * √(scaledNormSq (w.fst : 𝔼 → ℝ) (ball (coordIso e p) r) r) := hw1
    exact h1.trans (mul_le_mul_of_nonneg_left hNw_bound hCfar)
  have hval_far_le : Cfar * (A * (ϱ / R) ^ 2 * N) ≤ Cfar * A * N := by
    have hθ1 : (ϱ / R) ^ 2 ≤ 1 := by
      have h0 : ϱ / R ≤ 1 := (div_le_one hR).mpr hϱ_le_R
      have hθ0 : 0 ≤ ϱ / R := div_nonneg hϱ0 hR.le
      nlinarith
    have h1 : A * (ϱ / R) ^ 2 * N ≤ A * N := by
      calc A * (ϱ / R) ^ 2 * N = A * ((ϱ / R) ^ 2 * N) := by ring
        _ ≤ A * (1 * N) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ1 hN0) hA0
        _ = A * N := by ring
    calc Cfar * (A * (ϱ / R) ^ 2 * N) = Cfar * (A * (ϱ / R) ^ 2 * N) := rfl
      _ ≤ Cfar * (A * N) := mul_le_mul_of_nonneg_left h1 hCfar
      _ = Cfar * A * N := by ring
  have hU_val : |U p| ≤ Cfar * 4 * A * N + C_H2 * 2 ^ (d + 2) * N := by
    have hsplit : U p = U_w p + P (p - p₀) := by
      simp [U_w, Psh, hp0_eq]
    calc |U p| = |U_w p + P (p - p₀)| := by rw [hsplit]
      _ ≤ |U_w p| + |P (p - p₀)| := abs_add_le _ _
      _ ≤ Cfar * A * N + C_H2 * (2 ^ d * N) :=
          add_le_add (hUw_at.trans hval_far_le) hPval_bound
      _ ≤ Cfar * 4 * A * N + C_H2 * 2 ^ (d + 2) * N := by
          have h2d : (2 : ℝ) ^ d ≤ 2 ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h2d' : C_H2 * (2 ^ d * N) ≤ C_H2 * 2 ^ (d + 2) * N := by
            have hm := mul_le_mul_of_nonneg_left h2d hC_H2
            calc C_H2 * (2 ^ d * N) = (C_H2 * 2 ^ d) * N := by ring
              _ ≤ (C_H2 * 2 ^ (d + 2)) * N := mul_le_mul_of_nonneg_right hm hN0
              _ = C_H2 * 2 ^ (d + 2) * N := by ring
          have hA4 : Cfar * A ≤ Cfar * 4 * A := by nlinarith [hCfar, hA0]
          have h1 : Cfar * A * N ≤ Cfar * 4 * A * N :=
            mul_le_mul_of_nonneg_right hA4 hN0
          exact add_le_add h1 h2d'
  -- differentiability at p
  have hp_ball : coordIso e p ∈ ball (coordIso e p) R := Metric.mem_ball_self hR
  have hU_diff : DifferentiableAt ℝ U p := by
    have hopen : IsOpen (coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι) :=
      (Metric.isOpen_ball.preimage (coordIso e).continuous).inter isOpen_regularModel
    have hcd : ContDiffAt ℝ 2 U p := hU.contDiffOn.contDiffAt (hopen.mem_nhds ⟨hp_ball, hp⟩)
    exact hcd.differentiableAt (by norm_num)
  have hPsh_cd : ContDiffAt ℝ 2 Psh p :=
    hPsh_contDiff.contDiffAt (isOpen_regularModel.mem_nhds hp)
  have hPsh_diff : DifferentiableAt ℝ Psh p := hPsh_cd.differentiableAt (by norm_num)
  have hUw_diff : DifferentiableAt ℝ U_w p := hU_diff.sub hPsh_diff
  have hUw_cd : ContDiffAt ℝ 2 U_w p := by
    have hopen : IsOpen (coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι) :=
      (Metric.isOpen_ball.preimage (coordIso e).continuous).inter isOpen_regularModel
    have hUcd : ContDiffAt ℝ 2 U p := hU.contDiffOn.contDiffAt (hopen.mem_nhds ⟨hp_ball, hp⟩)
    have h := hUcd.sub hPsh_cd
    simpa only [U_w, Pi.sub_apply] using h
  -- derivative estimate
  have hder_far_le : ‖fderiv ℝ U_w p‖ ≤ Cfar * 4 * A * R⁻¹ * N := by
    have h2 : ‖fderiv ℝ U_w p‖ ≤ Cfar * r⁻¹ * √(scaledNormSq (w.fst : 𝔼 → ℝ)
        (ball (coordIso e p) r) r) := hw2
    have hrn : ‖fderiv ℝ U_w p‖ ≤ Cfar * r⁻¹ * (A * (ϱ / R) ^ 2 * N) :=
      h2.trans (mul_le_mul_of_nonneg_left hNw_bound (mul_nonneg hCfar (inv_nonneg.mpr hrpos.le)))
    have hr_inv : r⁻¹ = 2 * ϱ⁻¹ := by rw [hrdef]; field_simp
    have hcalc : Cfar * r⁻¹ * (A * (ϱ / R) ^ 2 * N) =
        Cfar * (2 * A * (ϱ / R)) * R⁻¹ * N := by
      rw [hr_inv]; field_simp [hϱpos.ne', hR.ne']
    have hθle : ϱ / R ≤ 1 := (div_le_one hR).mpr hϱ_le_R
    have hstep : Cfar * (2 * A * (ϱ / R)) * R⁻¹ * N ≤ Cfar * 4 * A * R⁻¹ * N := by
      have hcoef : Cfar * (2 * A * (ϱ / R)) ≤ Cfar * 4 * A := by
        have h1 : 2 * A * (ϱ / R) ≤ 4 * A := by nlinarith [hA0, hθle]
        calc Cfar * (2 * A * (ϱ / R)) ≤ Cfar * (4 * A) := mul_le_mul_of_nonneg_left h1 hCfar
          _ = Cfar * 4 * A := by ring
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hR.le)) hN0
    calc ‖fderiv ℝ U_w p‖ ≤ Cfar * r⁻¹ * (A * (ϱ / R) ^ 2 * N) := hrn
      _ = Cfar * (2 * A * (ϱ / R)) * R⁻¹ * N := hcalc
      _ ≤ Cfar * 4 * A * R⁻¹ * N := hstep
  have hPder' : ‖fderiv ℝ Psh p‖ ≤ C_H2 * 2 ^ (d + 1) * R⁻¹ * N := by
    have hPdiff_y0 : DifferentiableAt ℝ P (p - p₀) := by
      have hclass := explicitH2_le_classicalHarmonic hβle hP
      exact hclass.differentiableAt hy0_mem
    have hfd0 : fderiv ℝ Psh p = fderiv ℝ P (p - m9_pureEucl (κ := κ) (ι := ι) p.eucl) := by
      change fderiv ℝ (fun z : RealConeModel κ ι =>
        P (z - m9_pureEucl (κ := κ) (ι := ι) p.eucl)) p = _
      have hd : DifferentiableAt ℝ P (p - m9_pureEucl (κ := κ) (ι := ι) p.eucl) := by
        simpa only [hp0_eq] using hPdiff_y0
      exact m9_fderiv_sub_pureEucl P p.eucl p hd
    have hfd : fderiv ℝ Psh p = fderiv ℝ P (p - p₀) := by
      rw [hfd0, ← hp0_eq]
    rw [hfd]
    exact hPder_bound
  have hU_der : ‖fderiv ℝ U p‖ ≤ Cfar * 4 * A * R⁻¹ * N + C_H2 * 2 ^ (d + 1) * R⁻¹ * N := by
    have hsplit : U = fun y => U_w y + Psh y := by
      funext y; simp [U_w]
    have hfd : fderiv ℝ U p = fderiv ℝ U_w p + fderiv ℝ Psh p := by
      rw [hsplit]
      have hfun : (fun y => U_w y + Psh y) = U_w + Psh := rfl
      rw [hfun, fderiv_add hUw_diff hPsh_diff]
    calc ‖fderiv ℝ U p‖ = ‖fderiv ℝ U_w p + fderiv ℝ Psh p‖ := by rw [hfd]
      _ ≤ ‖fderiv ℝ U_w p‖ + ‖fderiv ℝ Psh p‖ := norm_add_le _ _
      _ ≤ Cfar * 4 * A * R⁻¹ * N + C_H2 * 2 ^ (d + 1) * R⁻¹ * N :=
          add_le_add hder_far_le hPder'
  have hU_val' : |U p| ≤ (Cfar * 4 * A + C_H2 * 2 ^ (d + 2)) * N := by
    calc |U p| ≤ Cfar * 4 * A * N + C_H2 * 2 ^ (d + 2) * N := hU_val
      _ = (Cfar * 4 * A + C_H2 * 2 ^ (d + 2)) * N := by ring
  have hder' : ‖fderiv ℝ U p‖ ≤ (Cfar * 4 * A + C_H2 * 2 ^ (d + 2)) * R⁻¹ * N := by
    have h2d : (2 : ℝ) ^ (d + 1) ≤ 2 ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsum_le : Cfar * 4 * A * R⁻¹ * N + C_H2 * 2 ^ (d + 1) * R⁻¹ * N ≤
        (Cfar * 4 * A + C_H2 * 2 ^ (d + 2)) * R⁻¹ * N := by
      have hN_R : 0 ≤ R⁻¹ * N := mul_nonneg (inv_nonneg.mpr hR.le) hN0
      have hcoef : C_H2 * 2 ^ (d + 1) ≤ C_H2 * 2 ^ (d + 2) :=
        mul_le_mul_of_nonneg_left h2d hC_H2
      nlinarith
    calc ‖fderiv ℝ U p‖ ≤ Cfar * 4 * A * R⁻¹ * N + C_H2 * 2 ^ (d + 1) * R⁻¹ * N := hU_der
      _ ≤ (Cfar * 4 * A + C_H2 * 2 ^ (d + 2)) * R⁻¹ * N := hsum_le
  refine ⟨hU_val', hder', ?_⟩
  intro D
  obtain ⟨τ, hτbound, hτconst⟩ := hH2P.2 D

  have hPd0 : D.eval Psh p = D.eval P (p - m9_pureEucl (κ := κ) (ι := ι) p.eucl) := by
    change D.eval (fun y : RealConeModel κ ι =>
      P (y - m9_pureEucl (κ := κ) (ι := ι) p.eucl)) p = _
    exact m9_D2Op_eval_sub_pureEucl D P p.eucl p
  have hPdval : D.eval Psh p = D.eval P (p - p₀) := by
    rw [hPd0, ← hp0_eq]
  have hPτ : D.eval P (p - p₀) = τ := hτconst (p - p₀) hy0_mem
  have hDeval : D.eval U p = D.eval U_w p + D.eval Psh p := by
    have hsplit : U = fun y => U_w y + Psh y := by funext y; simp [U_w]
    rw [hsplit]
    exact m9_D2Op_eval_add (D := D) hUw_cd hPsh_cd
  have hDfar_le : |D.eval U_w p| ≤ Cfar * 4 * A * R⁻¹ ^ 2 * N := by
    have h3 : |D.eval U_w p| ≤ Cfar * r⁻¹ ^ 2 * √(scaledNormSq (w.fst : 𝔼 → ℝ)
        (ball (coordIso e p) r) r) := hw3 D
    have hrn : |D.eval U_w p| ≤ Cfar * r⁻¹ ^ 2 * (A * (ϱ / R) ^ 2 * N) :=
      h3.trans (mul_le_mul_of_nonneg_left hNw_bound (mul_nonneg hCfar (sq_nonneg _)))
    have hr_inv2 : r⁻¹ ^ 2 = 4 * ϱ⁻¹ ^ 2 := by rw [hrdef]; field_simp; norm_num
    have hcalc : Cfar * r⁻¹ ^ 2 * (A * (ϱ / R) ^ 2 * N) = Cfar * 4 * A * R⁻¹ ^ 2 * N := by
      rw [hr_inv2]; field_simp [hϱpos.ne', hR.ne']
    calc |D.eval U_w p| ≤ Cfar * r⁻¹ ^ 2 * (A * (ϱ / R) ^ 2 * N) := hrn
      _ = Cfar * 4 * A * R⁻¹ ^ 2 * N := hcalc
  have hP_D_bound : |D.eval P (p - p₀)| ≤ C_H2 * 2 ^ (d + 2) * R⁻¹ ^ 2 * N := by
    have hτb' : |τ| ≤ C_H2 * R₂⁻¹ ^ 2 * (2 ^ d * N) :=
      hτbound.trans (mul_le_mul_of_nonneg_left hNP_sqrt_le (mul_nonneg hC_H2 (sq_nonneg _)))
    have hτb'' : |τ| ≤ C_H2 * 2 ^ (d + 2) * R⁻¹ ^ 2 * N := by
      have hR2inv : R₂⁻¹ ^ 2 = 4 * R⁻¹ ^ 2 := by rw [hR₂def]; field_simp; norm_num
      calc |τ| ≤ C_H2 * R₂⁻¹ ^ 2 * (2 ^ d * N) := hτb'
        _ = C_H2 * 2 ^ (d + 2) * R⁻¹ ^ 2 * N := by
            rw [hR2inv]; field_simp
            have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [h4]
            calc C_H2 * 2 ^ 2 * 2 ^ d * N = C_H2 * (2 ^ 2 * 2 ^ d) * N := by ring
              _ = C_H2 * 2 ^ (2 + d) * N := by rw [pow_add]
              _ = C_H2 * N * 2 ^ (d + 2) := by
                  rw [show 2 + d = d + 2 by omega]; ring
    rw [hPτ]; exact hτb''
  have hDU : |D.eval U p| ≤ Cfar * 4 * A * R⁻¹ ^ 2 * N + C_H2 * 2 ^ (d + 2) * R⁻¹ ^ 2 * N := by
    rw [hDeval]
    calc |D.eval U_w p + D.eval Psh p| ≤ |D.eval U_w p| + |D.eval Psh p| := abs_add_le _ _
      _ = |D.eval U_w p| + |D.eval P (p - p₀)| := by rw [hPdval]
      _ ≤ Cfar * 4 * A * R⁻¹ ^ 2 * N + C_H2 * 2 ^ (d + 2) * R⁻¹ ^ 2 * N :=
          add_le_add hDfar_le hP_D_bound
  calc |D.eval U p| ≤ Cfar * 4 * A * R⁻¹ ^ 2 * N + C_H2 * 2 ^ (d + 2) * R⁻¹ ^ 2 * N := hDU
    _ = (Cfar * 4 * A + C_H2 * 2 ^ (d + 2)) * R⁻¹ ^ 2 * N := by ring


theorem harmonicBound_near_m9 [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {C₀ : ℝ}
    (hfar : ∀ b : κ, ∀ p ∈ regularModel κ ι, ∀ R : ℝ, 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HarmonicBoundAt β e C₀ p R) [Nonempty κ] :
    ∃ C : ℝ, ∀ p ∈ regularModel κ ι, ∀ R : ℝ, 0 < R → HarmonicBoundAt β e C p R := by
  classical
  obtain ⟨C_H2, hC_H2, hH2all⟩ := explicitH2_bounds (κ := κ) (ι := ι) (d := d) β hβ e
  have hH2 : m9_H2ScaledProp (κ := κ) (ι := ι) (d := d) β e C_H2 := by
    intro P hP R hR
    exact ⟨(hH2all P hP R hR).1, (hH2all P hP R hR).2.1⟩
  let Cfar : ℝ := max C₀ 0
  have hCfar : 0 ≤ Cfar := le_max_right _ _
  have hfar' : ∀ b : κ, ∀ p ∈ regularModel κ ι, ∀ R : ℝ, 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HarmonicBoundAt β e Cfar p R := fun b p hp R hR hRb =>
    m9_harmonicBoundAt_mono hR (le_max_left _ _) (hfar b p hp R hR hRb)
  let K : ℝ := 2 * ((Fintype.card κ : ℝ) + 1)
  have hKge1 : (1 : ℝ) ≤ K := by
    have hc : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
    change (1 : ℝ) ≤ 2 * ((Fintype.card κ : ℝ) + 1)
    linarith
  let A : ℝ := K ^ (d + 4) * 2 ^ d
  let C_large : ℝ := Cfar * 4 * A + C_H2 * 2 ^ (d + 2)
  let C_mid : ℝ := Cfar * (2 * K) ^ (d + 2)
  let C : ℝ := max C_large (max C_mid Cfar)
  refine ⟨C, fun p hp R hR => ?_⟩
  obtain ⟨b, -, hbmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset κ) (fun a : κ => ‖p.cone a‖)
      Finset.univ_nonempty
  by_cases hcase1 : R ≤ ‖p.cone b‖ / 2
  · refine m9_harmonicBoundAt_mono hR ?_ (hfar' b p hp R hR hcase1)
    exact (le_max_right _ _).trans (le_max_right _ _)
  · have h1 : ‖p.cone b‖ / 2 < R := lt_of_not_ge hcase1
    by_cases hcase2 : R ≤ K * ‖p.cone b‖
    · have hϱpos : 0 < ‖p.cone b‖ := norm_pos_iff.mpr (hp b)
      have hrpos : 0 < ‖p.cone b‖ / 2 := by positivity
      have hrR : ‖p.cone b‖ / 2 ≤ R := le_of_lt h1
      have hbound := hfar' b p hp (‖p.cone b‖ / 2) hrpos (le_refl _)
      have hmid := m9_harmonicBoundAt_restrict_radius hCfar hrpos hR hrR hbound
      have ht_le : R / (‖p.cone b‖ / 2) ≤ 2 * K := by
        rw [div_le_iff₀ (by positivity)]
        have h2 : R ≤ K * ‖p.cone b‖ := hcase2
        nlinarith [hϱpos]
      have hpow_le : (R / (‖p.cone b‖ / 2)) ^ (d + 2) ≤ (2 * K) ^ (d + 2) :=
        pow_le_pow_left₀ (by positivity) ht_le (d + 2)
      have hcoef : Cfar * (R / (‖p.cone b‖ / 2)) ^ (d + 2) ≤ C := by
        have hle_mid : Cfar * (R / (‖p.cone b‖ / 2)) ^ (d + 2) ≤ C_mid := by
          exact mul_le_mul_of_nonneg_left hpow_le hCfar
        exact hle_mid.trans ((le_max_left _ _).trans (le_max_right _ _))
      exact m9_harmonicBoundAt_mono hR hcoef hmid
    · have hlarge_cond : K * ‖p.cone b‖ < R := lt_of_not_ge hcase2
      have hbmax' : ∀ a : κ, ‖p.cone a‖ ≤ ‖p.cone b‖ :=
        fun a => hbmax a (Finset.mem_univ a)
      have hlarge := m9_near_large hd β hβ e hCfar hC_H2 hfar' hH2 hp hbmax' hR hlarge_cond
      have hcoef : Cfar * 4 * ((2 * ((Fintype.card κ : ℝ) + 1)) ^ (d + 4) * 2 ^ d) +
          C_H2 * 2 ^ (d + 2) ≤ C := by
        have hEq : Cfar * 4 * ((2 * ((Fintype.card κ : ℝ) + 1)) ^ (d + 4) * 2 ^ d) +
            C_H2 * 2 ^ (d + 2) = C_large := rfl
        rw [hEq]
        exact le_max_left _ _
      exact m9_harmonicBoundAt_mono hR hcoef hlarge

/-- Near the singular set. Take `b` with `ϱ = ‖p.cone b‖` maximal and the three cases of
`hessianBound_near`. For large `R` let `P` be the expansion of `h` at `vertexOf p` on the ball of
radius `R / 2` (`vertex_expansion` with `μ = 0`), apply `hfar` to `h - P` on `ball p (ϱ / 2)` and
`explicitH2_bounds` to `P`. -/
theorem harmonicBound_near [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {C₀ : ℝ}
    (hfar : ∀ b : κ, ∀ p ∈ regularModel κ ι, ∀ R : ℝ, 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HarmonicBoundAt β e C₀ p R) [Nonempty κ] :
    ∃ C : ℝ, ∀ p ∈ regularModel κ ι, ∀ R : ℝ, 0 < R → HarmonicBoundAt β e C p R := by
  exact harmonicBound_near_m9 hd β hβ e hfar

set_option maxHeartbeats 200000

theorem harmonicBound_all [NeZero d] (hd : 2 ≤ d) (n : ℕ) :
    ∀ {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι],
      Fintype.card κ = n → ∀ (β : κ → ConeAngle), (∀ a, (β a).beta < 1) →
      ∀ (e : RealConeIndex κ ι ≃ Fin d), ∃ C : ℝ, ∀ p ∈ regularModel κ ι, ∀ R : ℝ, 0 < R →
        HarmonicBoundAt β e C p R := by
  induction n with
  | zero =>
    intro κ ι _ _ _ _ hn β hβ e
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hn
    obtain ⟨C, hC⟩ := harmonic_bound_empty hd β hβ e
    exact ⟨C, fun p hp R hR h U hh hU => hC p R h U hp hR hh hU⟩
  | succ n ih =>
    intro κ ι _ _ _ _ hn β hβ e
    have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    have hfar : ∀ b : κ, ∃ C : ℝ, ∀ p ∈ regularModel κ ι, ∀ R : ℝ, 0 < R → R ≤ ‖p.cone b‖ / 2 →
        HarmonicBoundAt β e C p R := by
      intro b
      have hc : Fintype.card {a : κ // a ≠ b} = n := by
        rw [swarm_card_cone_ne, hn, Nat.add_sub_cancel]
      exact harmonicBound_far hd β hβ e b fun e' =>
        ih (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2) hc (fun a => β a.1) (fun a => hβ a.1) e'
    choose C hC using hfar
    have hmono : ∀ {C C' : ℝ} {p : RealConeModel κ ι} {R : ℝ}, 0 < R → C ≤ C' →
        HarmonicBoundAt β e C p R → HarmonicBoundAt β e C' p R := by
      intro C C' p R hR hCC h h' U hh hU
      obtain ⟨h1, h2, h3⟩ := h h' U hh hU
      have hs := Real.sqrt_nonneg (scaledNormSq h'.fst (ball (coordIso e p) R) R)
      have hR' : 0 ≤ R⁻¹ := (inv_pos.mpr hR).le
      refine ⟨h1.trans (by gcongr), h2.trans (by gcongr), fun D => (h3 D).trans (by gcongr)⟩
    exact harmonicBound_near hd β hβ e (C₀ := ∑ b, |C b|) fun b p hp R hR hRb =>
      hmono hR ((le_abs_self _).trans (Finset.single_le_sum (f := fun b => |C b|)
        (fun b _ => abs_nonneg _) (Finset.mem_univ b))) (hC b p hp R hR hRb)

theorem harmonic_bound [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, ∀ (p : RealConeModel κ ι) (R : ℝ) (h : L2Pair volume (ball (coordIso e p) R))
      (U : RealConeModel κ ι → ℝ), p ∈ regularModel κ ι → 0 < R →
      (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
      |U p| ≤ C * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
      ‖fderiv ℝ U p‖ ≤ C * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
      ∀ D : D2Op β ι, |D.eval U p| ≤ C * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R) := by
  obtain ⟨C, hC⟩ := harmonicBound_all hd _ rfl β hβ e
  exact ⟨C, fun p R h U hp hR hh hU => hC p hp R hR h U hh hU⟩

end ConicalKahler.Sobolev
