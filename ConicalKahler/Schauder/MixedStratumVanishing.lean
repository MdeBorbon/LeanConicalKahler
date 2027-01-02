module

public import ConicalKahler.Schauder.HolderEstimate

/-!
# Remark 5.2: mixed derivatives of the degree-≤2 harmonic polynomials

Algebraic core: every *mixed* operator of `𝒟₂` (a mixed conical–Euclidean or
conical–conical operator) annihilates `explicitH2` identically on the regular
locus.  This is the Lean form of the observation in Remark 5.2 of
de Borbon–Edwards that `D P = 0` for all `P ∈ 𝓗_{≤2}` occurring in the proof.
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.MixedStratumVanishing

open RealConeModel
open ConicalKahler

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The mixed operators of `𝒟₂`: mixed Euclidean–conical and mixed
conical–conical operators (including the angular mixed terms). -/
def IsMixedD2 {β : κ → ConeAngle} : D2Op β ι → Prop
  | .rs _ _ => True
  | .θs _ _ => True
  | .rr _ _ _ => True
  | .θθ _ _ _ => True
  | .rθ _ _ _ => True
  | _ => False

@[simp] lemma isMixedD2_rs {β : κ → ConeAngle} (a : κ) (i : ι) :
    IsMixedD2 (.rs (β := β) a i) := trivial
@[simp] lemma isMixedD2_θs {β : κ → ConeAngle} (a : κ) (i : ι) :
    IsMixedD2 (.θs (β := β) a i) := trivial
@[simp] lemma isMixedD2_rr {β : κ → ConeAngle} (a b : κ) (hab : a ≠ b) :
    IsMixedD2 (.rr (β := β) (ι := ι) a b hab) := trivial
@[simp] lemma isMixedD2_θθ {β : κ → ConeAngle} (a b : κ) (hab : a ≠ b) :
    IsMixedD2 (.θθ (β := β) (ι := ι) a b hab) := trivial
@[simp] lemma isMixedD2_rθ {β : κ → ConeAngle} (a b : κ) (hab : a ≠ b) :
    IsMixedD2 (.rθ (β := β) (ι := ι) a b hab) := trivial

lemma not_isMixedD2_ss {β : κ → ConeAngle} (i j : ι) :
    ¬ IsMixedD2 (.ss (β := β) i j) := by simp [IsMixedD2]
lemma not_isMixedD2_lap {β : κ → ConeAngle} (a : κ) :
    ¬ IsMixedD2 (.lap (β := β) (ι := ι) a) := by simp [IsMixedD2]
lemma not_isMixedD2_rrPure {β : κ → ConeAngle} (a : κ) (h : (β a).beta < 1 / 2) :
    ¬ IsMixedD2 (.rrPure (β := β) (ι := ι) a h) := by simp [IsMixedD2]
lemma not_isMixedD2_θθPure {β : κ → ConeAngle} (a : κ) (h : (β a).beta < 1 / 2) :
    ¬ IsMixedD2 (.θθPure (β := β) (ι := ι) a h) := by simp [IsMixedD2]
lemma not_isMixedD2_rθPure {β : κ → ConeAngle} (a : κ) (h : (β a).beta < 1 / 2) :
    ¬ IsMixedD2 (.rθPure (β := β) (ι := ι) a h) := by simp [IsMixedD2]

/-! ### Mixed derivatives kill the quadratic generators -/

lemma mixed_apply_coord_r_sq_zero {β : κ → ConeAngle} {D : D2Op β ι} (hD : IsMixedD2 D)
    (b : κ) (c : PolarPoint κ ι) :
    D.apply (fun c' : PolarPoint κ ι => c' (.r b) ^ 2) c = 0 := by
  cases D with
  | rs a i => simp [D2Op.apply, pd_pd_coord_sq]
  | θs a i => simp [D2Op.apply, pd_pd_coord_sq]
  | rr a a' ha =>
      rw [D2Op.apply, pd_pd_coord_sq]
      split_ifs with hcon
      · simp only [ConeVar.r.injEq] at hcon
        exact absurd (hcon.2.symm.trans hcon.1) ha
      · ring
  | θθ a a' ha => simp [D2Op.apply, pd_pd_coord_sq]
  | rθ a a' ha => simp [D2Op.apply, pd_pd_coord_sq]
  | _ => simp [IsMixedD2] at hD

lemma mixed_apply_coord_s_mul_zero {β : κ → ConeAngle} {D : D2Op β ι} (hD : IsMixedD2 D)
    (i j : ι) (c : PolarPoint κ ι) :
    D.apply (fun c' : PolarPoint κ ι => c' (.s i) * c' (.s j)) c = 0 := by
  cases D with
  | rs a i' => simp [D2Op.apply, pd_pd_coord_mul]
  | θs a i' => simp [D2Op.apply, pd_pd_coord_mul]
  | rr a a' ha => simp [D2Op.apply, pd_pd_coord_mul]
  | θθ a a' ha => simp [D2Op.apply, pd_pd_coord_mul]
  | rθ a a' ha => simp [D2Op.apply, pd_pd_coord_mul]
  | _ => simp [IsMixedD2] at hD

lemma contDiffAt_coord_r_sq_m1 (a : κ) (c : PolarPoint κ ι) :
    ContDiffAt ℝ 2 (fun c' : PolarPoint κ ι => c' (.r a) ^ 2) c :=
  ((contDiff_apply ℝ ℝ (ConeVar.r a)).pow 2).contDiffAt

lemma contDiffAt_coord_s_mul_m1 (i j : ι) (c : PolarPoint κ ι) :
    ContDiffAt ℝ 2 (fun c' : PolarPoint κ ι => c' (.s i) * c' (.s j)) c :=
  ((contDiff_apply ℝ ℝ (ConeVar.s i)).mul (contDiff_apply ℝ ℝ (ConeVar.s j))).contDiffAt

lemma mixed_apply_quadFn_zero {β : κ → ConeAngle} {D : D2Op β ι} (hD : IsMixedD2 D)
    (cc : κ → ℝ) (Q : ι → ι → ℝ) (c : PolarPoint κ ι) :
    D.apply (fun c' => quadFn cc Q c'.toModel) c = 0 := by
  classical
  rw [quadFn_toModel cc Q]
  have hcd1 : ContDiffAt ℝ 2
      (fun c' : PolarPoint κ ι => ∑ a, cc a * c' (.r a) ^ 2) c :=
    ContDiffAt.sum fun a _ => contDiffAt_const.mul (contDiffAt_coord_r_sq_m1 a c)
  have hcd2 : ContDiffAt ℝ 2
      (fun c' : PolarPoint κ ι => ∑ i, ∑ j, Q i j * (c' (.s i) * c' (.s j))) c :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      contDiffAt_const.mul (contDiffAt_coord_s_mul_m1 i j c)
  have happly : D.apply (fun c' : PolarPoint κ ι =>
      (∑ a, cc a * c' (.r a) ^ 2) + (∑ i, ∑ j, Q i j * (c' (.s i) * c' (.s j)))) c =
      D.apply ((fun c' : PolarPoint κ ι => ∑ a, cc a * c' (.r a) ^ 2) +
        fun c' => ∑ i, ∑ j, Q i j * (c' (.s i) * c' (.s j))) c := rfl
  rw [happly, D2Op.apply_add hcd1 hcd2 D]
  have h1 : D.apply (fun c' : PolarPoint κ ι => ∑ a, cc a * c' (.r a) ^ 2) c = 0 := by
    rw [D2Op.apply_sum (β := β) D Finset.univ (U := fun a (c' : PolarPoint κ ι) =>
      cc a * c' (.r a) ^ 2) (fun a _ => contDiffAt_const.mul (contDiffAt_coord_r_sq_m1 a c))]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hfun : (fun c' : PolarPoint κ ι => cc a * c' (.r a) ^ 2) =
        cc a • (fun c' : PolarPoint κ ι => c' (.r a) ^ 2) := by
      funext c'; simp
    rw [hfun, D2Op.apply_const_smul (contDiffAt_coord_r_sq_m1 a c) (cc a) D,
      mixed_apply_coord_r_sq_zero hD a c, mul_zero]
  have h2 : D.apply (fun c' : PolarPoint κ ι => ∑ i, ∑ j, Q i j * (c' (.s i) * c' (.s j))) c = 0 := by
    have hin : ∀ i, ContDiffAt ℝ 2
        (fun c' : PolarPoint κ ι => ∑ j, Q i j * (c' (.s i) * c' (.s j))) c := fun i =>
      ContDiffAt.sum fun j _ => contDiffAt_const.mul (contDiffAt_coord_s_mul_m1 i j c)
    rw [D2Op.apply_sum (β := β) D Finset.univ
      (U := fun i (c' : PolarPoint κ ι) => ∑ j, Q i j * (c' (.s i) * c' (.s j)))
      (fun i _ => hin i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [D2Op.apply_sum (β := β) D Finset.univ
      (U := fun j (c' : PolarPoint κ ι) => Q i j * (c' (.s i) * c' (.s j)))
      (fun j _ => contDiffAt_const.mul (contDiffAt_coord_s_mul_m1 i j c))]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hfun : (fun c' : PolarPoint κ ι => Q i j * (c' (.s i) * c' (.s j))) =
        Q i j • (fun c' : PolarPoint κ ι => c' (.s i) * c' (.s j)) := by
      funext c'; simp
    rw [hfun, D2Op.apply_const_smul (contDiffAt_coord_s_mul_m1 i j c) (Q i j) D,
      mixed_apply_coord_s_mul_zero hD i j c, mul_zero]
  rw [h1, h2, add_zero]

/-! ### Mixed derivatives kill the harmonic degree-one generators -/

lemma mixed_apply_harmCos_zero {β : κ → ConeAngle} {D : D2Op β ι} (_hD : IsMixedD2 D)
    {a : κ} (ha : 1 / 2 ≤ (β a).beta) (c : PolarPoint κ ι) (hc : c ∈ regularPolar κ ι) :
    D.apply (fun c' => harmCosFn (ι := ι) (β a).beta 1 a c'.toModel) c = 0 := by
  have hev := harmCosFn_toModel_eventuallyEq (ι := ι) (β a).beta 1 a (hc a)
  rw [D2Op.apply_congr hev D]
  have hΔ : coneLaplacian (β a).beta a
      (fun c : PolarPoint κ ι => coneHarmonicCos (β a).beta 1 (c (.r a)) (c (.θ a))) c = 0 :=
    coneLaplacian_harmonicCos (β a).pos 1 a (hc a)
  exact D2Op.apply_factor_eq_zero (fun r θ => coneHarmonicCos (β a).beta 1 r θ) a c ha hΔ D

lemma mixed_apply_harmSin_zero {β : κ → ConeAngle} {D : D2Op β ι} (_hD : IsMixedD2 D)
    {a : κ} (ha : 1 / 2 ≤ (β a).beta) (c : PolarPoint κ ι) (hc : c ∈ regularPolar κ ι) :
    D.apply (fun c' => harmSinFn (ι := ι) (β a).beta 1 a c'.toModel) c = 0 := by
  have hev := harmSinFn_toModel_eventuallyEq (ι := ι) (β a).beta 1 a (hc a)
  rw [D2Op.apply_congr hev D]
  have hΔ : coneLaplacian (β a).beta a
      (fun c : PolarPoint κ ι => coneHarmonicSin (β a).beta 1 (c (.r a)) (c (.θ a))) c = 0 :=
    coneLaplacian_harmonicSin (β a).pos 1 a (hc a)
  exact D2Op.apply_factor_eq_zero (fun r θ => coneHarmonicSin (β a).beta 1 r θ) a c ha hΔ D

/-! ### Linear and constant generators -/

lemma mixed_apply_const_zero {β : κ → ConeAngle} {D : D2Op β ι} (hD : IsMixedD2 D)
    (c : PolarPoint κ ι) :
    D.apply (fun _ : PolarPoint κ ι => (1 : ℝ)) c = 0 := by
  cases D <;> simp [D2Op.apply, coneLaplacian, pd_const]

lemma mixed_apply_eucl_zero {β : κ → ConeAngle} {D : D2Op β ι} (hD : IsMixedD2 D)
    (j : ι) (c : PolarPoint κ ι) :
    D.apply (fun c' : PolarPoint κ ι => c' (.s j)) c = 0 := by
  cases D with
  | rs a i =>
      have h1 : pd (.s i) (fun c' : PolarPoint κ ι => c' (.s j)) = fun _ => if (ConeVar.s j) = (ConeVar.s i) then 1 else 0 :=
        pd_coord (ConeVar.s i) (ConeVar.s j)
      simp [D2Op.apply, h1, pd_const]
  | θs a i =>
      have h1 : pd (.s i) (fun c' : PolarPoint κ ι => c' (.s j)) = fun _ => if (ConeVar.s j) = (ConeVar.s i) then 1 else 0 :=
        pd_coord (ConeVar.s i) (ConeVar.s j)
      simp [D2Op.apply, h1, pd_const]
  | rr a b hab =>
      have h1 : pd (.r b) (fun c' : PolarPoint κ ι => c' (.s j)) = fun _ => if (ConeVar.s j) = (ConeVar.r b) then 1 else 0 :=
        pd_coord (ConeVar.r b) (ConeVar.s j)
      simp [D2Op.apply, h1, pd_const]
  | θθ a b hab =>
      have h1 : pd (.θ b) (fun c' : PolarPoint κ ι => c' (.s j)) = fun _ => if (ConeVar.s j) = (ConeVar.θ b) then 1 else 0 :=
        pd_coord (ConeVar.θ b) (ConeVar.s j)
      simp [D2Op.apply, h1, pd_const]
  | rθ a b hab =>
      have h1 : pd (.θ b) (fun c' : PolarPoint κ ι => c' (.s j)) = fun _ => if (ConeVar.s j) = (ConeVar.θ b) then 1 else 0 :=
        pd_coord (ConeVar.θ b) (ConeVar.s j)
      simp [D2Op.apply, h1, pd_const]
  | _ => simp [IsMixedD2] at hD

/-! ### The algebraic theorem on `explicitH2` -/

/-- Every mixed operator of `𝒟₂` annihilates every function in the paper's
degree-`≤2` harmonic polynomial space `explicitH2` at every regular polar point. -/
theorem mixed_apply_explicitH2_zero {β : κ → ConeAngle} {D : D2Op β ι} (hD : IsMixedD2 D)
    (P : explicitH2 (ι := ι) β) :
    ∀ c ∈ regularPolar κ ι, D.apply (fun c' => (P : RealConeModel κ ι → ℝ) c'.toModel) c = 0 := by
  classical
  -- Use linearity of `d2Functional` via the spanning list.
  have hgen : ∀ f ∈ h2Generators (ι := ι) β,
      (∀ c ∈ regularPolar κ ι, D.apply (fun c' => f c'.toModel) c = 0) := by
    intro f hf
    -- unfold h2Generators
    simp only [h2Generators, Set.mem_union, Set.mem_range, Set.mem_ofPred_eq] at hf
    rcases hf with ((rfl | ⟨j, rfl⟩) | ⟨a, ha, rfl | rfl⟩) | ⟨cc, Q, hQ, rfl⟩
    · intro c hc
      simpa using mixed_apply_const_zero (β := β) (D := D) hD c
    · intro c hc
      simpa using mixed_apply_eucl_zero (β := β) (D := D) hD j c
    · intro c hc
      exact mixed_apply_harmCos_zero hD ha c hc
    · intro c hc
      exact mixed_apply_harmSin_zero hD ha c hc
    · intro c hc
      simpa using mixed_apply_quadFn_zero (β := β) (D := D) hD cc Q c
  -- Span induction using `D2Op.apply_add` / `apply_const_smul`.
  have hspan : ∀ f ∈ Submodule.span ℝ (h2Generators (ι := ι) β),
      (∀ c ∈ regularPolar κ ι, D.apply (fun c' => f c'.toModel) c = 0) := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · exact hgen
    · intro c hc
      change D.apply (0 : PolarPoint κ ι → ℝ) c = 0
      exact D2Op.apply_zero D c
    · intro x y hx hy hx0 hy0
      intro c hc
      have hxc : ContDiffAt ℝ 2 (fun c' : PolarPoint κ ι => x c'.toModel) c := by
        -- both are in d2ConstSpace by finite dimension/explicitH2_le_comap
        have hxmem : x ∈ explicitH2 (ι := ι) β := hx
        exact (contDiffOn_toPolar_of_mem_explicitH2 hxmem).contDiffAt
          (isOpen_regularPolar.mem_nhds hc)
      have hyc : ContDiffAt ℝ 2 (fun c' : PolarPoint κ ι => y c'.toModel) c := by
        have hymem : y ∈ explicitH2 (ι := ι) β := hy
        exact (contDiffOn_toPolar_of_mem_explicitH2 hymem).contDiffAt
          (isOpen_regularPolar.mem_nhds hc)
      have hfun : (fun c' : PolarPoint κ ι => (x + y) c'.toModel) =
          (fun c' => x c'.toModel) + fun c' => y c'.toModel := rfl
      rw [hfun, D2Op.apply_add hxc hyc D, hx0 c hc, hy0 c hc, add_zero]
    · intro a x hx hx0
      intro c hc
      have hxc : ContDiffAt ℝ 2 (fun c' : PolarPoint κ ι => x c'.toModel) c := by
        have hxmem : x ∈ explicitH2 (ι := ι) β := hx
        exact (contDiffOn_toPolar_of_mem_explicitH2 hxmem).contDiffAt
          (isOpen_regularPolar.mem_nhds hc)
      have hfun : (fun c' : PolarPoint κ ι => (a • x) c'.toModel) =
          a • (fun c' => x c'.toModel) := by
        funext c'; simp
      rw [hfun, D2Op.apply_const_smul hxc a D, hx0 c hc, mul_zero]
  exact hspan (P : RealConeModel κ ι → ℝ) P.2

/-- The same statement for `D.eval` on the real model. -/
theorem mixed_eval_explicitH2_zero {β : κ → ConeAngle} {D : D2Op β ι} (hD : IsMixedD2 D)
    {P : RealConeModel κ ι → ℝ} (hP : P ∈ explicitH2 (ι := ι) β)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    D.eval P y = 0 := by
  change D.apply (fun c' => P c'.toModel) (polarOf y) = 0
  exact mixed_apply_explicitH2_zero hD ⟨P, hP⟩ (polarOf y) (fun a => polarOf_r_pos hy a)

end ConicalKahler.Sobolev.MixedStratumVanishing



/-!
# Harmonic solutions at a common vertex: zero Campanato constant for mixed derivatives

This is the harmonic model case of Remark 5.2: at a point `p` lying on *all*
cone strata (`p.cone a = 0` for every cone factor `a`), every mixed second
derivative `D ∈ 𝒟₂` of a weakly harmonic solution has Campanato constant `0`.
The proof combines the vertex expansion (`vertex_expansion`) with the pointwise
`D2Op` bound off the singular set (`harmonic_bound`).
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.MixedStratumVanishing

open RealConeModel
open ConicalKahler
open ConicalKahler.Sobolev.M9Assembly
open ConicalKahler.Sobolev.M7Campanato

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Comparison of scaled `L²` norms on nested balls. -/
lemma scaledNormSq_ball_le_of_subset [NeZero d] {f : 𝔼 → ℝ} {x y : 𝔼} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hsub : Metric.ball x r ⊆ Metric.ball y R)
    (hf : IntegrableOn (fun z => f z ^ 2) (Metric.ball y R) volume) :
    scaledNormSq f (Metric.ball x r) r ≤
      (R / r) ^ d * scaledNormSq f (Metric.ball y R) R := by
  unfold scaledNormSq
  have hint : ∫ z in Metric.ball x r, f z ^ 2 ≤ ∫ z in Metric.ball y R, f z ^ 2 :=
    setIntegral_mono_set hf (Eventually.of_forall fun z => sq_nonneg (f z))
      (Eventually.of_forall hsub)
  have hnonneg : 0 ≤ ∫ z in Metric.ball y R, f z ^ 2 :=
    integral_nonneg fun z => sq_nonneg (f z)
  have h1 : (r ^ d)⁻¹ * ∫ z in Metric.ball x r, f z ^ 2 ≤
      (r ^ d)⁻¹ * ∫ z in Metric.ball y R, f z ^ 2 :=
    mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (pow_nonneg hr.le d))
  calc (r ^ d)⁻¹ * ∫ z in Metric.ball x r, f z ^ 2
      ≤ (r ^ d)⁻¹ * ∫ z in Metric.ball y R, f z ^ 2 := h1
    _ = (R / r) ^ d * ((R ^ d)⁻¹ * ∫ z in Metric.ball y R, f z ^ 2) := by
        rw [div_pow]
        have hrd : r ^ d ≠ 0 := pow_ne_zero _ hr.ne'
        have hRd : R ^ d ≠ 0 := pow_ne_zero _ hR.ne'
        field_simp [hrd, hRd]

/-- A point all of whose cone coordinates vanish is the pure Euclidean point
with the same Euclidean coordinates. -/
lemma eq_pureEucl_of_forall_cone_eq_zero {p : RealConeModel κ ι}
    (hp : ∀ a, p.cone a = 0) :
    p = m9_pureEucl (κ := κ) (ι := ι) p.eucl := by
  refine RealConeModel.ext_cone_eucl (fun a => ?_) (fun i => ?_)
  · simp only [m9_pureEucl_cone]
    exact hp a
  · simp only [m9_pureEucl_eucl]

/-- **Harmonic zero-`τ` estimate at a common vertex for mixed derivatives.**
For a weakly harmonic function on a ball centred at a point where all cone
coordinates vanish, every mixed operator `D ∈ 𝒟₂` satisfies the pointwise
Hölder-type bound with no constant term. -/
theorem harmonic_commonVertex_mixed_zeroBound [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : RealConeModel κ ι), (∀ a, p.cone a = 0) →
      ∀ (R : ℝ) (hR : 0 < R)
        (h : L2Pair volume (Metric.ball (coordIso e p) R))
        (U : RealConeModel κ ι → ℝ),
        (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
        ∀ (D : D2Op β ι), IsMixedD2 D →
        ∀ y ∈ regularModel κ ι, 0 < ‖y - p‖ → ‖y - p‖ < R / 4 →
          |D.eval U y| ≤
            C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
              √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
  obtain ⟨Chb, hChb⟩ := harmonic_bound hd β hβ e
  refine ⟨|Chb| * (16 * (2 : ℝ) ^ (2 + μ) * Real.sqrt ((8 : ℝ) ^ d)), by positivity, ?_⟩
  intro p hp R hR h U hh hrep D hD y hyreg hypos hyR
  have hβle : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  have hpure := eq_pureEucl_of_forall_cone_eq_zero (κ := κ) (ι := ι) hp
  -- vertex expansion near p
  obtain ⟨P, hP, hPbound, hdecay⟩ :=
    vertex_expansion hd β hβ e hμ1 hμ hp hR hh
  let Psh : RealConeModel κ ι → ℝ := fun y => P (y - p)
  have hPsh_eq : Psh = fun y => P (y - m9_pureEucl (κ := κ) (ι := ι) p.eucl) := by
    funext y
    dsimp [Psh]
    exact congrArg (fun z => P (y - z)) hpure
  have hPsh_mem : Psh ∈ explicitH2 (ι := ι) β := by
    rw [hPsh_eq]
    exact m9_contDiffOn_sub_pureEucl_mem_explicitH2 hβle hP p.eucl
  have hPsh_cd : ContDiffOn ℝ 2 Psh (regularModel κ ι) := by
    rw [hPsh_eq]
    exact m9_contDiffOn_sub_pureEucl_of_explicitH2 hβle hP p.eucl
  obtain ⟨Ppair, hPweak, hPrep⟩ :=
    m9_exists_isRep_explicitH2 hβle hPsh_mem e (Ω := Metric.ball (coordIso e p) R)
      Metric.isOpen_ball Metric.isBounded_ball
  let Wpair : L2Pair volume (Metric.ball (coordIso e p) R) := h - Ppair
  let UW : RealConeModel κ ι → ℝ := fun y => U y - Psh y
  have hWweak : (coneCoeff β e).IsWeakSolution 0 Wpair :=
    m9_isWeakSolution_zero_sub hh hPweak
  have hWrep : IsRep e Wpair UW := m9_isRep_sub hrep hPrep
  -- a.e. identification with the vertex-expansion remainder
  let Wt : 𝔼 → ℝ := fun x => (h.fst : 𝔼 → ℝ) x - P ((coordIso e).symm x - p)
  have hW_ae : (Wpair.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (coordIso e p) R)] Wt := by
    filter_upwards [hrep.ae_eq, hPrep.ae_eq, Lp.coeFn_sub h.fst Ppair.fst] with x hx1 hx2 hx3
    dsimp only [Wpair, Wt]
    rw [WithLp.sub_fst, hx3, Pi.sub_apply, hx1, hx2]
  -- decay of the `L²` norm of `Wpair` on every concentric sub-ball
  have hWdecay : ∀ r : ℝ, 0 < r → r ≤ R →
      scaledNormSq (Wpair.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) r) r ≤
        (r / R) ^ (2 * (2 + μ)) *
          scaledNormSq h.fst (Metric.ball (coordIso e p) R) R := by
    intro r hr hrR
    have hsub : Metric.ball (coordIso e p) r ⊆ Metric.ball (coordIso e p) R :=
      Metric.ball_subset_ball hrR
    have haer : (Wpair.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (coordIso e p) r)] Wt :=
      ae_restrict_of_ae_restrict_of_subset hsub hW_ae
    rw [m9_scaledNormSq_congr_ae haer]
    exact hdecay r hr hrR
  -- the pointwise bound from `harmonic_bound` on a small ball around `y`
  set δ : ℝ := ‖y - p‖ with hδdef
  set r₀ : ℝ := δ / 4 with hr₀def
  have hδpos : 0 < δ := hypos
  have hr₀pos : 0 < r₀ := by rw [hr₀def]; positivity
  have hdistyp : dist y p = δ := by rw [hδdef, dist_eq_norm]
  have hsub_yp : Metric.ball (coordIso e y) r₀ ⊆ Metric.ball (coordIso e p) R := by
    refine m8v_ball_subset_coord (e := e) (x := y) (y := p) (r := r₀) (R := R) ?_
    rw [hdistyp]
    have : δ + r₀ = 5 * δ / 4 := by rw [hr₀def]; ring
    rw [this]
    nlinarith
  have hy_mem_ball : y ∈ Metric.ball p R := by
    rw [Metric.mem_ball, hdistyp]
    nlinarith
  have hy_in : y ∈ coordIso e ⁻¹' Metric.ball (coordIso e p) R ∩ regularModel κ ι := by
    refine ⟨?_, hyreg⟩
    rw [swarm_preimage_ball_coordIso]
    exact hy_mem_ball
  have hWres : (coneCoeff β e).IsWeakSolution 0 (L2Pair.restrict hsub_yp Wpair) := by
    simpa using hWweak.restrict hsub_yp
  have hWresrep : IsRep e (L2Pair.restrict hsub_yp Wpair) UW :=
    swarm_IsRep_restrict hsub_yp hWrep
  obtain ⟨-, -, hDbound⟩ :=
    hChb y r₀ (L2Pair.restrict hsub_yp Wpair) UW hyreg hr₀pos hWres hWresrep
  have hD_y := hDbound D
  -- compare the scaled norms: inner ball around `y`, ball of radius `2 δ` at `p`
  have h2δpos : 0 < 2 * δ := by positivity
  have h2δR : 2 * δ ≤ R := by nlinarith
  have hsub_small : Metric.ball (coordIso e y) r₀ ⊆
      Metric.ball (coordIso e p) (2 * δ) := by
    refine m8v_ball_subset_coord (e := e) (x := y) (y := p) (r := r₀) (R := 2 * δ) ?_
    rw [hdistyp, hr₀def]
    nlinarith
  have hintW2δ : IntegrableOn (fun z => (Wpair.fst : 𝔼 → ℝ) z ^ 2)
      (Metric.ball (coordIso e p) (2 * δ)) volume := by
    have hmem : MemLp (Wpair.fst : 𝔼 → ℝ) 2
        (volume.restrict (Metric.ball (coordIso e p) R)) := Lp.memLp Wpair.fst
    have hsqR : IntegrableOn (fun z => (Wpair.fst : 𝔼 → ℝ) z ^ 2)
        (Metric.ball (coordIso e p) R) volume :=
      (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    exact hsqR.mono_set (Metric.ball_subset_ball h2δR)
  have hnorm_restrict :
      scaledNormSq (L2Pair.restrict hsub_yp Wpair).fst (Metric.ball (coordIso e y) r₀) r₀ =
        scaledNormSq (Wpair.fst : 𝔼 → ℝ) (Metric.ball (coordIso e y) r₀) r₀ := by
    simpa only [L2Pair.restrict_fst] using
      m5_scaledNormSq_restrict_fst hsub_yp Wpair r₀
  have hscale_compare :
      scaledNormSq (L2Pair.restrict hsub_yp Wpair).fst (Metric.ball (coordIso e y) r₀) r₀ ≤
        (2 * δ / r₀) ^ d *
          scaledNormSq (Wpair.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) (2 * δ)) (2 * δ) := by
    rw [hnorm_restrict]
    exact scaledNormSq_ball_le_of_subset (f := (Wpair.fst : 𝔼 → ℝ)) hr₀pos h2δpos hsub_small
      hintW2δ
  have hratio_eq : (2 * δ) / r₀ = 8 := by rw [hr₀def]; field_simp; ring
  have hsqrt_le :
      √(scaledNormSq (L2Pair.restrict hsub_yp Wpair).fst (Metric.ball (coordIso e y) r₀) r₀) ≤
        Real.sqrt ((8 : ℝ) ^ d) * (2 * δ / R) ^ (2 + μ) *
          √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
    have hsqrtmono := Real.sqrt_le_sqrt hscale_compare
    have hdec2 := hWdecay (2 * δ) h2δpos h2δR
    have hsqrtdec : √(scaledNormSq (Wpair.fst : 𝔼 → ℝ)
          (Metric.ball (coordIso e p) (2 * δ)) (2 * δ)) ≤
        √((2 * δ / R) ^ (2 * (2 + μ))) *
          √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
      calc
        √(scaledNormSq (Wpair.fst : 𝔼 → ℝ)
            (Metric.ball (coordIso e p) (2 * δ)) (2 * δ))
            ≤ √((2 * δ / R) ^ (2 * (2 + μ)) *
                scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) :=
              Real.sqrt_le_sqrt hdec2
        _ = √((2 * δ / R) ^ (2 * (2 + μ))) *
              √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
              rw [Real.sqrt_mul (Real.rpow_nonneg (div_nonneg h2δpos.le hR.le) _)]
    calc
      √(scaledNormSq (L2Pair.restrict hsub_yp Wpair).fst
          (Metric.ball (coordIso e y) r₀) r₀)
          ≤ √((2 * δ / r₀) ^ d *
              scaledNormSq (Wpair.fst : 𝔼 → ℝ)
                (Metric.ball (coordIso e p) (2 * δ)) (2 * δ)) := hsqrtmono
      _ = Real.sqrt ((8 : ℝ) ^ d) *
              √(scaledNormSq (Wpair.fst : 𝔼 → ℝ)
                (Metric.ball (coordIso e p) (2 * δ)) (2 * δ)) := by
              rw [hratio_eq, Real.sqrt_mul (by positivity)]
      _ ≤ Real.sqrt ((8 : ℝ) ^ d) *
              (√((2 * δ / R) ^ (2 * (2 + μ))) *
                √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R)) := by
              exact mul_le_mul_of_nonneg_left hsqrtdec (Real.sqrt_nonneg _)
      _ = Real.sqrt ((8 : ℝ) ^ d) * (2 * δ / R) ^ (2 + μ) *
              √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
              have hsqrtpow : √((2 * δ / R) ^ (2 * (2 + μ))) =
                  (2 * δ / R) ^ (2 + μ) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg h2δpos.le hR.le)]
                congr 1
                ring
              rw [hsqrtpow]
              ring
  -- the `Psh` term vanishes for mixed operators
  have hDPsh : D.eval Psh y = 0 :=
    mixed_eval_explicitH2_zero hD hPsh_mem hyreg
  have hUWcd : ContDiffAt ℝ 2 UW y := by
    exact m9_isRep_contDiffAt Metric.isOpen_ball hWrep hy_in
  have hPshcd : ContDiffAt ℝ 2 Psh y :=
    hPsh_cd.contDiffAt (isOpen_regularModel.mem_nhds hyreg)
  have hU_eq : U = fun z => UW z + Psh z := by
    funext z; simp [UW]
  have hDU : D.eval U y = D.eval UW y := by
    rw [hU_eq, m9_D2Op_eval_add hUWcd hPshcd, hDPsh, add_zero]
  rw [hDU]
  -- assemble the constants
  have hChb_nonneg : 0 ≤ |Chb| := abs_nonneg _
  refine hD_y.trans ?_
  have hpref : 0 ≤ |Chb| * (16 * (2 : ℝ) ^ (2 + μ) * Real.sqrt ((8 : ℝ) ^ d)) *
      (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
        √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by positivity
  calc
    Chb * r₀⁻¹ ^ 2 *
        √(scaledNormSq (L2Pair.restrict hsub_yp Wpair).fst
          (Metric.ball (coordIso e y) r₀) r₀)
        ≤ |Chb| * r₀⁻¹ ^ 2 *
            √(scaledNormSq (L2Pair.restrict hsub_yp Wpair).fst
              (Metric.ball (coordIso e y) r₀) r₀) := by
          have h1 : Chb * r₀⁻¹ ^ 2 ≤ |Chb| * r₀⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self Chb) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ ≤ |Chb| * r₀⁻¹ ^ 2 *
          (Real.sqrt ((8 : ℝ) ^ d) * (2 * δ / R) ^ (2 + μ) *
            √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R)) := by
          exact mul_le_mul_of_nonneg_left hsqrt_le
            (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ = |Chb| * (16 * (2 : ℝ) ^ (2 + μ) * Real.sqrt ((8 : ℝ) ^ d)) *
          (δ / R) ^ μ * R⁻¹ ^ 2 *
            √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
          rw [hr₀def]
          have hRne : R ≠ 0 := hR.ne'
          have h2δpow : (2 * δ / R) ^ (2 + μ) =
              (2 : ℝ) ^ (2 + μ) * (δ / R) ^ (2 + μ) := by
            rw [show 2 * δ / R = (2 : ℝ) * (δ / R) by ring]
            exact Real.mul_rpow (by norm_num) (div_nonneg hδpos.le hR.le)
          rw [h2δpow]
          have hpow : (δ / R) ^ (2 + μ) = (δ / R) ^ μ * (δ / R) ^ 2 := by
            rw [show (δ / R) ^ (2 + μ) = (δ / R) ^ (μ + 2) by congr 1; ring]
            rw [Real.rpow_add (div_pos hδpos hR)]
            norm_num [Real.rpow_two]
          rw [hpow]
          have hδR2 : (δ / R) ^ 2 = δ ^ 2 * R⁻¹ ^ 2 := by
            rw [div_pow, inv_pow, div_eq_mul_inv]
          rw [hδR2]
          field_simp [hRne]
          norm_num
          ring
    _ = |Chb| * (16 * (2 : ℝ) ^ (2 + μ) * Real.sqrt ((8 : ℝ) ^ d)) *
          (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
            √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
          rw [hδdef]



lemma nonempty_of_isMixedD2 {β : κ → ConeAngle} {D : D2Op β ι} (hD : IsMixedD2 D) :
    Nonempty κ := by
  cases D with
  | rs a i => exact ⟨a⟩
  | θs a i => exact ⟨a⟩
  | rr a b hab => exact ⟨a⟩
  | θθ a b hab => exact ⟨a⟩
  | rθ a b hab => exact ⟨a⟩
  | ss i j => simp [IsMixedD2] at hD
  | lap a => simp [IsMixedD2] at hD
  | rrPure a h => simp [IsMixedD2] at hD
  | θθPure a h => simp [IsMixedD2] at hD
  | rθPure a h => simp [IsMixedD2] at hD

set_option maxHeartbeats 4000000 in
/-- **Zero-`τ` small-radii estimate at a common vertex for mixed derivatives of weak
solutions.** If `x` lies on every cone stratum (`x.cone a = 0` for all `a`), then for
every mixed operator `D ∈ 𝒟₂` the second-derivative term has Campanato constant `0`
on all sufficiently small Euclidean balls about `x`. -/
theorem weak_commonVertex_mixed_zeroBound [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (hα0 : 0 < α) (hαμ : α < μ) :
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧
      ∀ (f : RealConeModel κ ι → ℝ)
        (F : Lp ℝ 2 (volume.restrict (Metric.ball (0 : 𝔼) 2)))
        (u : L2Pair volume (Metric.ball (0 : 𝔼) 2))
        (U : RealConeModel κ ι → ℝ),
      (∃ H₀ : ℝ, ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 2,
        ∀ z ∈ Metric.ball (0 : RealConeModel κ ι) 2,
          |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι)
            (ConeProduct.mk z) ^ α) →
      (F : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) 2)]
        (fun x => f ((coordIso e).symm x)) →
      (coneCoeff β e).IsWeakSolution (-F) u → IsRep e u U →
      ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
        (∀ a, x.cone a = 0) →
        ∀ H : ℝ, 0 ≤ H →
        (∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
          |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι)
            (ConeProduct.mk y) ^ α) →
        ∀ D : D2Op β ι, IsMixedD2 D →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
          IntegrableOn (fun y => D.eval U y ^ 2) (Metric.ball x ρ) ∧
          ∫ y in Metric.ball x ρ, D.eval U y ^ 2 ≤
            (C * (|f x| + H + ‖u.fst‖) * ρ ^ α) ^ 2 * ρ ^ d := by
  classical
  have hμ0 : 0 < μ := lt_trans hα0 hαμ
  have hα1 : α < 1 := hαμ.trans_le hμ1
  obtain ⟨C_T_raw, hT_raw⟩ := telescope (coneCoeff β e) hα0
  obtain ⟨C_HH_raw, hCHH_nonneg, hHH_raw0⟩ :=
    harmonic_commonVertex_mixed_zeroBound hd β hβ e hμ0 hμ1 hμ
  let c_HH : ℝ := 1 / 4
  have hc_HH_pos : 0 < c_HH := by norm_num
  obtain ⟨C_H_raw, c_H, hc_H_pos, hHess_raw⟩ := hessian_bound hd β hβ e
  let CT : ℝ := |C_T_raw|
  let CHH : ℝ := C_HH_raw
  let CH : ℝ := |C_H_raw|
  have hCT : 0 ≤ CT := abs_nonneg _
  have hCHH : 0 ≤ CHH := hCHH_nonneg
  have hCH : 0 ≤ CH := abs_nonneg _
  -- adjusted telescope constant
  have hT : ∀ (x : 𝔼) (r H : ℝ) (g : Lp ℝ 2 (volume.restrict (Metric.ball x r)))
      (u : L2Pair volume (Metric.ball x r)), 0 < r → 0 ≤ H →
      (coneCoeff β e).IsWeakSolution g u →
      (∀ s : ℝ, 0 < s → s ≤ r → √(scaledNormSq (g : 𝔼 → ℝ) (Metric.ball x s) s) ≤ H * s ^ α) →
      ∃ (h₀ : L2Pair volume (Metric.ball x r))
        (w : ∀ k : ℕ, L2Pair volume (Metric.ball x (r / 2 ^ k)))
        (G : ∀ k : ℕ, L2Pair volume (Metric.ball x (r / 2 ^ (k + 1)))),
        (coneCoeff β e).IsWeakSolution 0 h₀ ∧
        √(scaledNormSq (h₀.fst : 𝔼 → ℝ) (Metric.ball x r) r) ≤
          √(scaledNormSq (u.fst : 𝔼 → ℝ) (Metric.ball x r) r) + CT * H * r ^ (2 + α) ∧
        (∀ k, (coneCoeff β e).IsWeakSolution 0 (G k) ∧
          √(scaledNormSq ((G k).fst : 𝔼 → ℝ) (Metric.ball x (r / 2 ^ (k + 1)))
              (r / 2 ^ (k + 1))) ≤
            CT * H * (r / 2 ^ k) ^ (2 + α)) ∧
        (∀ k, (∃ gk : Lp ℝ 2 (volume.restrict (Metric.ball x (r / 2 ^ k))),
            (gk : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball x (r / 2 ^ k))] (g : 𝔼 → ℝ) ∧
            (coneCoeff β e).IsWeakSolution gk (w k)) ∧
          √(scaledNormSq ((w k).fst : 𝔼 → ℝ) (Metric.ball x (r / 2 ^ k)) (r / 2 ^ k)) ≤
            CT * H * (r / 2 ^ k) ^ (2 + α)) ∧
        ∀ m : ℕ, ∀ᵐ y ∂volume.restrict (Metric.ball x (r / 2 ^ m)),
          (u.fst : 𝔼 → ℝ) y = ((w m).fst : 𝔼 → ℝ) y + (h₀.fst : 𝔼 → ℝ) y -
            ∑ k ∈ Finset.range m, ((G k).fst : 𝔼 → ℝ) y := by
    intro x r H g u hr hH hsol hg
    obtain ⟨h0, w, G, hh0, h0n, hG, hw, hId⟩ := hT_raw x r H g u hr hH hsol hg
    refine ⟨h0, w, G, hh0, ?_, ?_, ?_, hId⟩
    · have hA : 0 ≤ H * r ^ (2 + α) :=
        mul_nonneg hH (Real.rpow_nonneg hr.le _)
      calc √(scaledNormSq (h0.fst : 𝔼 → ℝ) (Metric.ball x r) r)
          ≤ √(scaledNormSq (u.fst : 𝔼 → ℝ) (Metric.ball x r) r) + C_T_raw * H * r ^ (2 + α) := h0n
        _ ≤ √(scaledNormSq (u.fst : 𝔼 → ℝ) (Metric.ball x r) r) + CT * H * r ^ (2 + α) := by
            apply add_le_add_right
            calc C_T_raw * H * r ^ (2 + α) = C_T_raw * (H * r ^ (2 + α)) := by ring
              _ ≤ CT * (H * r ^ (2 + α)) := mul_le_mul_of_nonneg_right (le_abs_self C_T_raw) hA
              _ = CT * H * r ^ (2 + α) := by ring
    · intro k
      refine ⟨(hG k).1, ?_⟩
      have hA : 0 ≤ H * (r / 2 ^ k) ^ (2 + α) :=
        mul_nonneg hH (Real.rpow_nonneg (div_nonneg hr.le (pow_nonneg (by norm_num) k)) _)
      calc √(scaledNormSq ((G k).fst : 𝔼 → ℝ) (Metric.ball x (r / 2 ^ (k + 1)))
              (r / 2 ^ (k + 1)))
          ≤ C_T_raw * H * (r / 2 ^ k) ^ (2 + α) := (hG k).2
        _ ≤ CT * H * (r / 2 ^ k) ^ (2 + α) := by
            calc C_T_raw * H * (r / 2 ^ k) ^ (2 + α)
                = C_T_raw * (H * (r / 2 ^ k) ^ (2 + α)) := by ring
              _ ≤ CT * (H * (r / 2 ^ k) ^ (2 + α)) :=
                  mul_le_mul_of_nonneg_right (le_abs_self C_T_raw) hA
              _ = CT * H * (r / 2 ^ k) ^ (2 + α) := by ring
    · intro k
      refine ⟨(hw k).1, ?_⟩
      have hA : 0 ≤ H * (r / 2 ^ k) ^ (2 + α) :=
        mul_nonneg hH (Real.rpow_nonneg (div_nonneg hr.le (pow_nonneg (by norm_num) k)) _)
      calc √(scaledNormSq ((w k).fst : 𝔼 → ℝ) (Metric.ball x (r / 2 ^ k)) (r / 2 ^ k))
          ≤ C_T_raw * H * (r / 2 ^ k) ^ (2 + α) := (hw k).2
        _ ≤ CT * H * (r / 2 ^ k) ^ (2 + α) := by
            calc C_T_raw * H * (r / 2 ^ k) ^ (2 + α)
                = C_T_raw * (H * (r / 2 ^ k) ^ (2 + α)) := by ring
              _ ≤ CT * (H * (r / 2 ^ k) ^ (2 + α)) :=
                  mul_le_mul_of_nonneg_right (le_abs_self C_T_raw) hA
              _ = CT * H * (r / 2 ^ k) ^ (2 + α) := by ring
  -- harmonic zero-bound at a common vertex
  have hHH : ∀ (p : RealConeModel κ ι) (R : ℝ)
      (h : L2Pair volume (Metric.ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
      0 < R → (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
      (∀ a, p.cone a = 0) → ∀ D : D2Op β ι, IsMixedD2 D →
      ∀ y ∈ regularModel κ ι, 0 < ‖y - p‖ → ‖y - p‖ < c_HH * R →
        |D.eval U y| ≤ CHH * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
          √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R) := by
    intro p R h U hR hsol hrep hpcone D hD y hyreg hypos hdist
    have hdist' : ‖y - p‖ < R / 4 := by
      simpa [c_HH, div_eq_mul_inv, mul_comm] using hdist
    exact hHH_raw0 p hpcone R hR h U hsol hrep D hD y hyreg hypos hdist' 
  -- adjusted hessian bound constant
  have hHess : ∀ (p : RealConeModel κ ι) (R : ℝ)
      (F : Lp ℝ 2 (volume.restrict (Metric.ball (coordIso e p) R)))
      (v : L2Pair volume (Metric.ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
      0 < R → (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) (Metric.ball p (c_H * R)) ∧
      ∫ y in Metric.ball p (c_H * R), D.eval U y ^ 2 ≤
        CH * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
    intro p R F v U hR hsol hrep D
    obtain ⟨hint, hbound⟩ := hHess_raw p R F v U hR hsol hrep D
    refine ⟨hint, le_trans hbound ?_⟩
    have hA : 0 ≤ ‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_abs_self C_H_raw) hA
  -- normalized quadratic and its weak solution
  obtain ⟨cc, Q, hlap⟩ := exists_quadFn_laplacian_one (d := d) hd β e
  obtain ⟨pq, rq, hpq_sol, hrq_ae, hpq_rep⟩ := quadFn_weakSolution (β := β) e cc Q hlap
  let qfun : RealConeModel κ ι → ℝ := quadFn cc Q
  let Pnorm : ℝ := ‖pq.fst‖
  let Bq : ℝ := 4 * ∑ a, |cc a| + 2 * ∑ i, ∑ j, |Q i j|
  have hBq_nonneg : 0 ≤ Bq := by
    have h1 : 0 ≤ ∑ a, |cc a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    have h2 : 0 ≤ ∑ i, ∑ j, |Q i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    dsimp [Bq]; positivity
  have hPnorm_nonneg : 0 ≤ Pnorm := norm_nonneg _
  let c : ℝ := min 1 (min c_H c_HH)
  have hc : 0 < c := lt_min zero_lt_one (lt_min hc_H_pos hc_HH_pos)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcH : c ≤ c_H := (min_le_right _ _).trans (min_le_left _ _)
  have hcHH : c ≤ c_HH := (min_le_right _ _).trans (min_le_right _ _)
  let qα : ℝ := (1 / 2 : ℝ) ^ α
  let qδ : ℝ := (1 / 2 : ℝ) ^ (μ - α)
  have hqα0 : 0 < qα := by dsimp [qα]; positivity
  have hqα1 : qα < 1 := by
    dsimp [qα]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hα0
  have hqδ0 : 0 < qδ := by dsimp [qδ]; positivity
  have hqδ1 : qδ < 1 := by
    dsimp [qδ]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hαμ)
  have hinvα : 0 ≤ (1 - qα)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hqα1.le)
  have hinvδ : 0 ≤ (1 - qδ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hqδ1.le)
  let V1 : ℝ := (volume (ball (0 : 𝔼) 1)).toReal
  let Vm : ℝ := (volume (ball (0 : RealConeModel κ ι) 1)).toReal
  let K0 : ℝ := 1 + Pnorm + CT * √V1
  let KE : ℝ := CHH * K0 +
    (4 * CHH * CT * (2 : ℝ) ^ α) * √V1 * (1 - qδ)⁻¹
  let Econst : ℝ := KE
  let KW : ℝ := CH * (V1 + CT ^ 2 * V1)
  let KI : ℝ := 2 * Econst ^ 2 * Vm
  let Kscale : ℝ := (2 / c) ^ (d + 2 * α)
  let Kint : ℝ := (2 * KW + KI) * Kscale
  let Cstar : ℝ := 1 + Kint
  have hV10 : 0 ≤ V1 := ENNReal.toReal_nonneg
  have hVm0 : 0 ≤ Vm := ENNReal.toReal_nonneg
  have hK0 : 0 ≤ K0 := by dsimp [K0]; positivity
  have hKE : 0 ≤ KE := by dsimp [KE]; positivity
  have hEconst : 0 ≤ Econst := by simpa [Econst] using hKE
  have hKW : 0 ≤ KW := by dsimp [KW]; positivity
  have hKI : 0 ≤ KI := by dsimp [KI]; positivity
  have hKscale : 0 ≤ Kscale := Real.rpow_nonneg (by positivity) _
  have hKint : 0 ≤ Kint := mul_nonneg
    (add_nonneg (mul_nonneg (by norm_num) hKW) hKI) hKscale
  have hCstar : 0 ≤ Cstar := by dsimp [Cstar]; positivity
  refine ⟨Cstar, c, hCstar, hc, ?_⟩
  intro f F u U hf hF hu hU x hx hxcone H hH hfx D hD
  have hκ : Nonempty κ := nonempty_of_isMixedD2 hD
  have hx_ne_reg : x ∉ regularModel κ ι := by
    intro hxreg
    obtain ⟨a⟩ := hκ
    exact hxreg a (hxcone a)
  have hy_ne_x : ∀ {y : RealConeModel κ ι}, y ∈ regularModel κ ι → y ≠ x := by
    intro y hy hyx
    exact hx_ne_reg (hyx ▸ hy)
  have hy_pos : ∀ {y : RealConeModel κ ι}, y ∈ regularModel κ ι → 0 < ‖y - x‖ := by
    intro y hy
    rw [norm_pos_iff]
    intro hzero
    exact hy_ne_x hy (sub_eq_zero.mp hzero)
  obtain ⟨H₀, hH₀⟩ := hf
  let X : 𝔼 := coordIso e x
  have hxnorm : ‖x‖ < 1 := by simpa using hx
  have hXnorm : ‖X‖ < 1 := by
    dsimp [X]
    rw [(coordIso e).norm_map]
    exact hxnorm
  have hballX : ball X 1 ⊆ ball (0 : 𝔼) 2 := by
    intro y hy
    have htri := norm_add_le (y - X) X
    rw [sub_add_cancel] at htri
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  let û : L2Pair volume (ball X 1) :=
    L2Pair.restrict hballX u - (f x) • L2Pair.restrict hballX pq
  let g : Lp ℝ 2 (volume.restrict (ball X 1)) :=
    restrictLp hballX (-F) - (f x) • restrictLp hballX rq
  have husol : (coneCoeff β e).IsWeakSolution g û := by
    dsimp [û, g]
    exact (hu.restrict hballX).sub
      (CoeffField.IsWeakSolution.smul (coneCoeff β e) (hpq_sol.restrict hballX) (f x))
  have hV : IsRep e û (fun y => U y - f x * qfun y) := by
    dsimp [û, qfun]
    exact IsRep.sub_smul (swarm_IsRep_restrict hballX hU)
      (swarm_IsRep_restrict hballX hpq_rep) (f x)
  have hg_ae : (g : 𝔼 → ℝ) =ᵐ[volume.restrict (ball X 1)]
      (fun z => f x - f ((coordIso e).symm z)) := by
    change (((restrictLp hballX (-F) - (f x) • restrictLp hballX rq :
      Lp ℝ 2 (volume.restrict (ball X 1))) : 𝔼 → ℝ) =ᵐ[volume.restrict (ball X 1)]
      (fun z => f x - f ((coordIso e).symm z)))
    filter_upwards [Lp.coeFn_sub (restrictLp hballX (-F))
        ((f x) • restrictLp hballX rq),
      Lp.coeFn_smul (f x) (restrictLp hballX rq),
      restrictLp_ae hballX (-F), restrictLp_ae hballX rq,
      ae_restrict_of_ae_restrict_of_subset hballX hF,
      ae_restrict_of_ae_restrict_of_subset hballX hrq_ae,
      ae_restrict_of_ae_restrict_of_subset hballX (Lp.coeFn_neg F)] with z h1 h2 h3 h4 h5 h6 h7
    rw [h1]
    simp only [Pi.sub_apply]
    rw [h2]
    simp only [Pi.smul_apply]
    rw [h3, h4, h7]
    simp only [Pi.neg_apply, smul_eq_mul]
    rw [h5, h6]
    ring
  have hg_bound : ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ᵐ z ∂volume.restrict (ball X s), |(g : 𝔼 → ℝ) z| ≤ H * ‖z - X‖ ^ α := by
    intro s hs hs1
    have hsub1 : ball X s ⊆ ball X 1 := ball_subset_ball hs1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub1 hg_ae,
      ae_restrict_mem isOpen_ball.measurableSet] with z hz hzs
    rw [hz]
    have hzs' : ‖z - X‖ < s := by
      simpa [Metric.mem_ball, dist_eq_norm] using hzs
    have hnorm : ‖(coordIso e).symm z - x‖ = ‖z - X‖ := by
      simpa [X] using ((coordIso e).symm.norm_map (z - X))
    have hcone : dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk ((coordIso e).symm z)) ≤ ‖z - X‖ := by
      rw [dist_comm]
      calc
        dist (ConeProduct.mk ((coordIso e).symm z) : ConeProduct β ι)
            (ConeProduct.mk x) ≤ ‖(coordIso e).symm z - x‖ :=
          cone_dist_le_norm hβ _ _
        _ = ‖z - X‖ := hnorm
    have hcone1 : dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk ((coordIso e).symm z)) < 1 :=
      hcone.trans_lt (hzs'.trans_le hs1)
    have hh := hfx ((coordIso e).symm z) hcone1
    calc
      |f x - f ((coordIso e).symm z)| = |f ((coordIso e).symm z) - f x| :=
        abs_sub_comm _ _
      _ ≤ H * dist (ConeProduct.mk x : ConeProduct β ι)
          (ConeProduct.mk ((coordIso e).symm z)) ^ α := hh
      _ ≤ H * ‖z - X‖ ^ α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hcone hα0.le) hH
  let Htel : ℝ := H * √V1
  have hV1pos : 0 < V1 := by
    dsimp [V1]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hHtel : 0 ≤ Htel := mul_nonneg hH (Real.sqrt_nonneg _)
  have hgtel : ∀ s : ℝ, 0 < s → s ≤ 1 →
      √(scaledNormSq (g : 𝔼 → ℝ) (ball X s) s) ≤ Htel * s ^ α := by
    intro s hs hs1
    have hsub1 : ball X s ⊆ ball X 1 := ball_subset_ball hs1
    have hmem : MemLp (g : 𝔼 → ℝ) 2 (volume.restrict (ball X s)) :=
      (Lp.memLp g).mono_measure (Measure.restrict_mono hsub1 le_rfl)
    calc
      √(scaledNormSq (g : 𝔼 → ℝ) (ball X s) s) ≤
          H * s ^ α * √((volume (ball (0 : 𝔼) 1)).toReal) :=
        m9_sqrt_scaledNormSq_le_of_ae_bound hs hs1 hH hα0 (g : 𝔼 → ℝ) hmem
          (hg_bound s hs hs1)
      _ = Htel * s ^ α := by dsimp [Htel, V1]; ring
  obtain ⟨h0, w, G, hh0, h0n, hG, hw, hId⟩ :=
    hT X 1 Htel g û zero_lt_one hHtel husol hgtel
  have hballx : ball x 1 ⊆ ball (0 : RealConeModel κ ι) 2 := by
    intro y hy
    have hyE : coordIso e y ∈ ball X 1 := by
      simpa [X, Metric.mem_ball] using hy
    have hy2E := hballX hyE
    rw [Metric.mem_ball, dist_zero_right] at hy2E ⊢
    rwa [(coordIso e).norm_map] at hy2E
  have hpow_le (k : ℕ) : 1 / (2 : ℝ) ^ k ≤ 1 := by
    exact (div_le_one (pow_pos (by norm_num) k)).mpr (one_le_pow₀ (by norm_num))
  have hrep_zero : ∀ {Ω : Set 𝔼}, IsOpen Ω → ∀ {v : L2Pair volume Ω},
      (coneCoeff β e).IsWeakSolution 0 v → ∃ V : RealConeModel κ ι → ℝ, IsRep e v V := by
    intro Ω hΩ v hv
    refine exists_isRep hd β hβ e (Ω := Ω) hΩ hα0 hα1 (f := fun _ => 0) ?_ (F := 0) ?_ (v := v) hv
    · intro y hy
      refine ⟨1, zero_lt_one, 0, ?_⟩
      intro z hz z' hz'
      simp
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz
      simpa only [Pi.zero_apply] using hz
  let gfun : RealConeModel κ ι → ℝ := fun y => f x - f y
  have hlocal_gfun : ∀ {Ω : Set 𝔼}, IsOpen Ω → Ω ⊆ ball X 1 →
      ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H' : ℝ,
        ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |gfun z - gfun z'| ≤ H' * ‖z - z'‖ ^ α := by
    intro Ω hΩ hΩsub y hy
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp
      (hΩ.preimage (coordIso e).continuous) y hy.1
    refine ⟨r, hr, |H₀|, ?_⟩
    intro z hz z' hz'
    have hzE := hΩsub (hrsub hz)
    have hz'E := hΩsub (hrsub hz')
    have hz1 : z ∈ ball x 1 := by
      rw [← swarm_preimage_ball_coordIso e x 1]
      simpa [X] using hzE
    have hz'1 : z' ∈ ball x 1 := by
      rw [← swarm_preimage_ball_coordIso e x 1]
      simpa [X] using hz'E
    have hbound := hH₀ z (hballx hz1) z' (hballx hz'1)
    have harg : gfun z - gfun z' = f z' - f z := by
      dsimp [gfun]
      ring
    calc
      |gfun z - gfun z'| = |f z - f z'| := by rw [harg, abs_sub_comm]
      _ ≤ H₀ * dist (ConeProduct.mk z : ConeProduct β ι) (ConeProduct.mk z') ^ α := hbound
      _ ≤ |H₀| * dist (ConeProduct.mk z : ConeProduct β ι) (ConeProduct.mk z') ^ α :=
        mul_le_mul_of_nonneg_right (le_abs_self H₀) (Real.rpow_nonneg dist_nonneg _)
      _ ≤ |H₀| * ‖z - z'‖ ^ α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (cone_dist_le_norm hβ z z') hα0.le) (abs_nonneg _)
  obtain ⟨H0fun, hH0fun⟩ := hrep_zero isOpen_ball hh0
  have hGrep : ∀ k : ℕ, ∃ V : RealConeModel κ ι → ℝ, IsRep e (G k) V := by
    intro k
    exact hrep_zero isOpen_ball (hG k).1
  choose Gfun hGfun using hGrep
  have hgw : ∀ k : ℕ, ∃ gk : Lp ℝ 2 (volume.restrict (ball X (1 / 2 ^ k))),
      (gk : 𝔼 → ℝ) =ᵐ[volume.restrict (ball X (1 / 2 ^ k))] (g : 𝔼 → ℝ) ∧
      (coneCoeff β e).IsWeakSolution gk (w k) := fun k => (hw k).1
  choose gk hgk using hgw
  have hWrep : ∀ k : ℕ, ∃ V : RealConeModel κ ι → ℝ, IsRep e (w k) V := by
    intro k
    have hΩsub : ball X (1 / 2 ^ k) ⊆ ball X 1 := ball_subset_ball (hpow_le k)
    refine exists_isRep hd β hβ e (Ω := ball X (1 / 2 ^ k)) isOpen_ball hα0 hα1
      (f := gfun) (hlocal_gfun isOpen_ball hΩsub) (F := gk k) ?_ (v := w k) (hgk k).2
    exact (hgk k).1.trans (ae_restrict_of_ae_restrict_of_subset hΩsub hg_ae)
  choose Wfun hWfun using hWrep
  let R : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k
  have hRpos (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have hRle1 (k : ℕ) : R k ≤ 1 := by
    simpa [R, one_div_pow] using hpow_le k
  have hR0 : R 0 = 1 := by simp [R]
  have hRsucc (k : ℕ) : R (k + 1) = R k / 2 := by
    dsimp [R]
    rw [pow_succ]
    ring
  have hG_zero (k : ℕ) : ∀ y ∈ regularModel κ ι, 0 < ‖y - x‖ →
      ‖y - x‖ < c_HH * R (k + 1) →
      |D.eval (Gfun k) y| ≤ CHH * (‖y - x‖ / R (k + 1)) ^ μ *
        (R (k + 1))⁻¹ ^ 2 *
        √(scaledNormSq (G k).fst (ball (coordIso e x) (R (k + 1))) (R (k + 1))) := by
    intro y hyreg hypos0 hdist
    have hRk : R (k + 1) = 1 / 2 ^ (k + 1) := by simp [R]
    have hdist' : ‖y - x‖ < c_HH * (1 / 2 ^ (k + 1)) := by
      rw [hRk] at hdist
      exact hdist
    have h := hHH x (1 / 2 ^ (k + 1)) (G k) (Gfun k) (by positivity) (hG k).1 (hGfun k)
      hxcone D hD y hyreg hypos0 hdist'
    simpa [hRk] using h
  have h0_zero : ∀ y ∈ regularModel κ ι, 0 < ‖y - x‖ →
      ‖y - x‖ < c_HH * 1 →
      |D.eval H0fun y| ≤ CHH * (‖y - x‖ / 1) ^ μ * 1⁻¹ ^ 2 *
        √(scaledNormSq h0.fst (ball (coordIso e x) 1) 1) := by
    intro y hyreg hypos0 hdist
    exact hHH x 1 h0 H0fun zero_lt_one hh0 hH0fun hxcone D hD y hyreg hypos0 hdist
  let Ω : ℕ → Set 𝔼 := fun k => ball X (1 / 2 ^ k)
  have hΩsub0 (k : ℕ) : Ω k ⊆ ball X 1 := by
    exact ball_subset_ball (hpow_le k)
  have hR_eq (k : ℕ) : R k = 1 / (2 : ℝ) ^ k := by simp [R]
  have hRanti : ∀ {a b : ℕ}, a ≤ b → R b ≤ R a := by
    intro a b hab
    dsimp [R]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  have hΩsubG : ∀ {k j : ℕ}, j < k → Ω k ⊆ ball X (1 / 2 ^ (j + 1)) := by
    intro k j hj
    dsimp [Ω]
    rw [← hR_eq k, ← hR_eq (j + 1)]
    exact ball_subset_ball (hRanti (Nat.succ_le_of_lt hj))
  let Gres (k j : ℕ) : L2Pair volume (Ω k) :=
    if hj : j < k then L2Pair.restrict (hΩsubG hj) (G j) else 0
  let CGres (k j : ℕ) : RealConeModel κ ι → ℝ := if j < k then Gfun j else 0
  have hGres_rep (k j : ℕ) : IsRep e (Gres k j) (CGres k j) := by
    dsimp [Gres, CGres]
    split_ifs with hj
    · exact swarm_IsRep_restrict (hΩsubG hj) (hGfun j)
    · exact m9_isRep_zero
  have h0res_rep (k : ℕ) : IsRep e (L2Pair.restrict (hΩsub0 k) h0) H0fun :=
    swarm_IsRep_restrict (hΩsub0 k) hH0fun
  have hsum_rep (k : ℕ) : IsRep e (∑ j ∈ Finset.range k, Gres k j)
      (fun y => ∑ j ∈ Finset.range k, CGres k j y) :=
    m9_isRep_finset_sum (Finset.range k) (Gres k) (CGres k) (fun j _ => hGres_rep k j)
  have hadd_rep (k : ℕ) : IsRep e (w k + L2Pair.restrict (hΩsub0 k) h0)
      (fun y => Wfun k y + H0fun y) :=
    m9_isRep_add (hWfun k) (h0res_rep k)
  let cp (k : ℕ) : L2Pair volume (Ω k) :=
    w k + L2Pair.restrict (hΩsub0 k) h0 - ∑ j ∈ Finset.range k, Gres k j
  let Cfun (k : ℕ) : RealConeModel κ ι → ℝ :=
    fun y => Wfun k y + H0fun y - ∑ j ∈ Finset.range k, CGres k j y
  have hcp_rep (k : ℕ) : IsRep e (cp k) (Cfun k) := by
    exact m9_isRep_sub (hadd_rep k) (hsum_rep k)
  have hCfun_eval (k : ℕ) {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' Ω k ∩ regularModel κ ι) :
      D.eval (Cfun k) y = D.eval (Wfun k) y + D.eval H0fun y -
        ∑ j ∈ Finset.range k, D.eval (CGres k j) y := by
    dsimp [Cfun]
    rw [m9_eval_sub isOpen_ball (hadd_rep k) (hsum_rep k) hy D,
      m9_eval_add isOpen_ball (hWfun k) (h0res_rep k) hy D,
      m9_eval_finset_sum isOpen_ball (Finset.range k) (Gres k) (CGres k)
        (fun j _ => hGres_rep k j) hy D]
  have hGres_ae (k j : ℕ) : (Gres k j).fst =ᵐ[volume.restrict (Ω k)]
      (fun z => if j < k then (G j).fst z else 0) := by
    dsimp [Gres]
    split_ifs with hj
    · exact restrictLp_ae (hΩsubG hj) (G j).fst
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω k))] with z hz
      simpa only [WithLp.zero_fst, Pi.zero_apply] using hz
  have hcp_ae (k : ℕ) :
      (L2Pair.restrict (hΩsub0 k) û).fst =ᵐ[volume.restrict (Ω k)] (cp k).fst := by
    simp only [cp, WithLp.sub_fst, WithLp.add_fst, L2Pair.restrict_fst,
      m9_withLp_finsetSum_fst]
    filter_upwards [restrictLp_ae (hΩsub0 k) û.fst,
      restrictLp_ae (hΩsub0 k) h0.fst,
      Lp.coeFn_add (w k).fst (restrictLp (hΩsub0 k) h0.fst),
      Lp.coeFn_sub ((w k).fst + restrictLp (hΩsub0 k) h0.fst)
        (∑ j ∈ Finset.range k, (Gres k j).fst),
      Lp.coeFn_fun_finsetSum (Finset.range k) (fun j => (Gres k j).fst),
      ae_all_iff.mpr (hGres_ae k), hId k] with z hures h0res hadd hsub hsum hall hid
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hadd]
    simp only [Pi.add_apply]
    rw [hsum]
    rw [hures, h0res]
    have hGsum : (∑ j ∈ Finset.range k, (Gres k j).fst z) =
        ∑ j ∈ Finset.range k, (G j).fst z := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hall j]
      simp [Finset.mem_range.mp hj]
    rw [hGsum]
    exact hid
  let Vfun : RealConeModel κ ι → ℝ := fun y => U y - f x * qfun y
  have hVres_rep (k : ℕ) : IsRep e (L2Pair.restrict (hΩsub0 k) û) Vfun := by
    simpa [Vfun] using swarm_IsRep_restrict (hΩsub0 k) hV
  have hdecomp (k : ℕ) {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' Ω k ∩ regularModel κ ι) :
      D.eval Vfun y = D.eval (Wfun k) y + D.eval H0fun y -
        ∑ j ∈ Finset.range k, D.eval (Gfun j) y := by
    have heq := IsRep.eval_eq_of_ae_fst isOpen_ball (hVres_rep k) (hcp_rep k)
      (hcp_ae k) hy D
    rw [heq, hCfun_eval k hy]
    have hDsum : (∑ j ∈ Finset.range k, D.eval (CGres k j) y) =
        ∑ j ∈ Finset.range k, D.eval (Gfun j) y := by
      apply Finset.sum_congr rfl
      intro j hj
      have hCG : CGres k j = Gfun j := by
        simp [CGres, Finset.mem_range.mp hj]
      rw [hCG]
    rw [hDsum]
  let N : ℝ := |f x| + H + ‖u.fst‖
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hfxN : |f x| ≤ N := by
    dsimp [N]
    linarith [norm_nonneg u.fst]
  have hHN : H ≤ N := by
    dsimp [N]
    linarith [abs_nonneg (f x), norm_nonneg u.fst]
  have huN : ‖u.fst‖ ≤ N := by
    dsimp [N]
    linarith [abs_nonneg (f x)]
  have hûr : √(scaledNormSq û.fst (ball X 1) 1) ≤
      √(scaledNormSq (restrictLp hballX u.fst) (ball X 1) 1) +
        √(scaledNormSq ((f x) • restrictLp hballX pq.fst) (ball X 1) 1) := by
    simpa [û, WithLp.sub_fst, WithLp.smul_fst, L2Pair.restrict_fst] using
      (m9_sqrt_scaledNormSq_sub_le_Lp (B := ball X 1) (R := 1) zero_lt_one
        (restrictLp hballX u.fst) ((f x) • restrictLp hballX pq.fst))
  have hu_res : √(scaledNormSq (restrictLp hballX u.fst) (ball X 1) 1) ≤ ‖u.fst‖ := by
    calc
      _ ≤ √(scaledNormSq (u.fst : 𝔼 → ℝ) (ball (0 : 𝔼) 2) 1) :=
        m9_sqrt_scaledNormSq_restrict_same_le hballX zero_lt_one u.fst
      _ = ‖u.fst‖ := by rw [m9_sqrt_scaledNormSq_eq_Lp zero_lt_one]; simp
  have hq_res : √(scaledNormSq (restrictLp hballX pq.fst) (ball X 1) 1) ≤ Pnorm := by
    calc
      _ ≤ √(scaledNormSq (pq.fst : 𝔼 → ℝ) (ball (0 : 𝔼) 2) 1) :=
        m9_sqrt_scaledNormSq_restrict_same_le hballX zero_lt_one pq.fst
      _ = Pnorm := by rw [m9_sqrt_scaledNormSq_eq_Lp zero_lt_one]; simp [Pnorm]
  have hq_smul : √(scaledNormSq ((f x) • restrictLp hballX pq.fst) (ball X 1) 1) ≤
      |f x| * Pnorm := by
    calc
      _ = |f x| * √(scaledNormSq (restrictLp hballX pq.fst) (ball X 1) 1) :=
        m9_sqrt_scaledNormSq_smul_Lp zero_lt_one (f x) _
      _ ≤ |f x| * Pnorm := mul_le_mul_of_nonneg_left hq_res (abs_nonneg _)
  have hûnorm : √(scaledNormSq û.fst (ball X 1) 1) ≤ ‖u.fst‖ + |f x| * Pnorm :=
    hûr.trans (add_le_add hu_res hq_smul)
  have h0n' : √(scaledNormSq h0.fst (ball X 1) 1) ≤
      √(scaledNormSq û.fst (ball X 1) 1) + CT * Htel := by
    simpa using h0n
  have h0normN : √(scaledNormSq h0.fst (ball X 1) 1) ≤ K0 * N := by
    calc
      _ ≤ ‖u.fst‖ + |f x| * Pnorm + CT * Htel := h0n'.trans (add_le_add hûnorm le_rfl)
      _ ≤ K0 * N := by
        dsimp [K0, Htel]
        have h1 := mul_le_mul_of_nonneg_left hfxN hPnorm_nonneg
        have h2 := mul_le_mul_of_nonneg_left hHN
          (mul_nonneg hCT (Real.sqrt_nonneg V1))
        nlinarith
  have hGnorm (k : ℕ) :
      √(scaledNormSq (G k).fst (ball (coordIso e x) (R (k + 1))) (R (k + 1))) ≤
        CT * Htel * (R k) ^ (2 + α) := by
    simpa [R, one_div_pow] using (hG k).2
  have hG_error : ∀ {k j : ℕ}, j < k → ∀ {y : RealConeModel κ ι},
      y ∈ regularModel κ ι → y ∈ ball x (c * R k) →
      |D.eval (Gfun j) y| ≤
        (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ μ * (R (j + 1)) ^ (α - μ) := by
    intro k j hj y hyreg hyball
    have hy_norm : ‖y - x‖ < c * R k := by
      simpa [Metric.mem_ball, dist_eq_norm] using hyball
    have hRle : R k ≤ R (j + 1) := hRanti (Nat.succ_le_of_lt hj)
    have hdist : ‖y - x‖ < c_HH * R (j + 1) := hy_norm.trans_le (calc
      c * R k ≤ c_HH * R k := mul_le_mul_of_nonneg_right hcHH (hRpos k).le
      _ ≤ c_HH * R (j + 1) := mul_le_mul_of_nonneg_left hRle hc_HH_pos.le)
    have hraw := hG_zero j y hyreg (hy_pos hyreg) hdist
    have hraw2 : |D.eval (Gfun j) y| ≤ CHH * (‖y - x‖ / R (j + 1)) ^ μ *
        (R (j + 1))⁻¹ ^ 2 * (CT * Htel * (R j) ^ (2 + α)) := by
      apply hraw.trans
      exact mul_le_mul_of_nonneg_left (hGnorm j) (by positivity)
    have hpow : ‖y - x‖ ^ μ ≤ (c * R k) ^ μ :=
      Real.rpow_le_rpow (norm_nonneg _) hy_norm.le hμ0.le
    calc
      |D.eval (Gfun j) y| ≤ CHH * (‖y - x‖ / R (j + 1)) ^ μ *
          (R (j + 1))⁻¹ ^ 2 * (CT * Htel * (R j) ^ (2 + α)) := hraw2
      _ = CHH * CT * Htel * ((‖y - x‖ / R (j + 1)) ^ μ *
          (R (j + 1))⁻¹ ^ 2 * (R j) ^ (2 + α)) := by ring
      _ = CHH * CT * Htel * (4 * (2 : ℝ) ^ α * ‖y - x‖ ^ μ *
          (R (j + 1)) ^ (α - μ)) := by
        rw [m9_error_algebra (norm_nonneg _) (hRpos j) (hRsucc j)]
      _ = (4 * CHH * CT * (2 : ℝ) ^ α * Htel * (R (j + 1)) ^ (α - μ)) *
          ‖y - x‖ ^ μ := by ring
      _ ≤ (4 * CHH * CT * (2 : ℝ) ^ α * Htel * (R (j + 1)) ^ (α - μ)) *
          (c * R k) ^ μ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ μ *
          (R (j + 1)) ^ (α - μ) := by ring
  have h0_error (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |D.eval H0fun y| ≤ (CHH * K0) * N * (c * R k) ^ α := by
    have hy_norm : ‖y - x‖ < c * R k := by
      simpa [Metric.mem_ball, dist_eq_norm] using hyball
    have hs0 : 0 < c * R k := mul_pos hc (hRpos k)
    have hs1 : c * R k ≤ 1 := by
      calc
        c * R k ≤ 1 * R k := mul_le_mul_of_nonneg_right hc1 (hRpos k).le
        _ = R k := one_mul _
        _ ≤ 1 := hRle1 k
    have hdist : ‖y - x‖ < c_HH * 1 := hy_norm.trans_le (by
      calc
        c * R k ≤ c * 1 := mul_le_mul_of_nonneg_left (hRle1 k) hc.le
        _ = c := mul_one _
        _ ≤ c_HH := hcHH
        _ = c_HH * 1 := (mul_one _).symm)
    have hraw := h0_zero y hyreg (hy_pos hyreg) hdist
    have hraw2 : |D.eval H0fun y| ≤ CHH * ‖y - x‖ ^ μ * (K0 * N) := by
      calc
        |D.eval H0fun y| ≤ CHH * (‖y - x‖ / 1) ^ μ * 1⁻¹ ^ 2 *
            √(scaledNormSq h0.fst (ball (coordIso e x) 1) 1) := hraw
        _ = CHH * ‖y - x‖ ^ μ * √(scaledNormSq h0.fst (ball (coordIso e x) 1) 1) := by
          simp
        _ ≤ CHH * ‖y - x‖ ^ μ * (K0 * N) :=
          mul_le_mul_of_nonneg_left h0normN (by positivity)
    have hpowμ : ‖y - x‖ ^ μ ≤ (c * R k) ^ μ :=
      Real.rpow_le_rpow (norm_nonneg _) hy_norm.le hμ0.le
    have hpowα : (c * R k) ^ μ ≤ (c * R k) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hαμ.le
    calc
      |D.eval H0fun y| ≤ CHH * ‖y - x‖ ^ μ * (K0 * N) := hraw2
      _ = (CHH * (K0 * N)) * ‖y - x‖ ^ μ := by ring
      _ ≤ (CHH * (K0 * N)) * (c * R k) ^ α :=
        mul_le_mul_of_nonneg_left (hpowμ.trans hpowα) (by positivity)
      _ = (CHH * K0) * N * (c * R k) ^ α := by ring
  have hHtelN : Htel ≤ √V1 * N := by
    dsimp [Htel]
    calc
      H * √V1 ≤ N * √V1 := mul_le_mul_of_nonneg_right hHN (Real.sqrt_nonneg _)
      _ = √V1 * N := mul_comm _ _
  have hgk_norm_sq (k : ℕ) :
      ‖gk k‖ ^ 2 ≤ (R k) ^ d * (Htel * (R k) ^ α) ^ 2 := by
    rw [m9_norm_sq_eq_radius_mul_scaledNormSq (hRpos k).ne' (gk k)]
    simp only [hR_eq k]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hgk_ae : (gk k : 𝔼 → ℝ) =ᵐ[volume.restrict (ball X (1 / 2 ^ k))] (g : 𝔼 → ℝ) :=
      (hgk k).1
    rw [m9_scaledNormSq_congr_ae hgk_ae]
    have hsqrt := hgtel (1 / 2 ^ k) (by positivity) (hpow_le k)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt (m9_scaledNormSq_nonneg (by positivity : (0 : ℝ) < 1 / 2 ^ k) _)] at hsq
  have hw_norm_sq (k : ℕ) :
      ‖(w k).fst‖ ^ 2 ≤ (R k) ^ d * (CT * Htel * (R k) ^ (2 + α)) ^ 2 := by
    rw [m9_norm_sq_eq_radius_mul_scaledNormSq (hRpos k).ne' (w k).fst]
    simp only [hR_eq k]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsqrt : √(scaledNormSq (w k).fst (ball X (1 / 2 ^ k)) (1 / 2 ^ k)) ≤
        CT * Htel * (1 / 2 ^ k) ^ (2 + α) := by
      exact (hw k).2
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt (m9_scaledNormSq_nonneg (by positivity : (0 : ℝ) < 1 / 2 ^ k) _)] at hsq
  have hWraw (k : ℕ) :
      IntegrableOn (fun y => D.eval (Wfun k) y ^ 2) (ball x (c_H * R k)) ∧
        ∫ y in ball x (c_H * R k), D.eval (Wfun k) y ^ 2 ≤
          CH * (‖gk k‖ ^ 2 + (R k)⁻¹ ^ 4 * ‖(w k).fst‖ ^ 2) := by
    have h := hHess x (1 / 2 ^ k) (gk k) (w k) (Wfun k) (by positivity)
      (hgk k).2 (hWfun k) D
    simpa only [hR_eq k] using h
  have hWint (k : ℕ) : IntegrableOn (fun y => D.eval (Wfun k) y ^ 2) (ball x (c * R k)) := by
    have hraw := hWraw k
    apply hraw.1.mono_set
    exact ball_subset_ball (mul_le_mul_of_nonneg_right hcH (hRpos k).le)
  have hWboundN (k : ℕ) :
      ∫ y in ball x (c * R k), D.eval (Wfun k) y ^ 2 ≤
        KW * N ^ 2 * (R k) ^ (d + 2 * α) := by
    have hraw := hWraw k
    have hsubc : ball x (c * R k) ⊆ ball x (c_H * R k) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right hcH (hRpos k).le)
    have hfirst : ∫ y in ball x (c * R k), D.eval (Wfun k) y ^ 2 ≤
        CH * (‖gk k‖ ^ 2 + (R k)⁻¹ ^ 4 * ‖(w k).fst‖ ^ 2) :=
      (setIntegral_mono_set hraw.1 (Eventually.of_forall fun y => sq_nonneg _)
        (Eventually.of_forall hsubc)).trans hraw.2
    have hsecond : ∫ y in ball x (c * R k), D.eval (Wfun k) y ^ 2 ≤
        CH * ((R k) ^ d * (Htel * (R k) ^ α) ^ 2 +
          (R k)⁻¹ ^ 4 * ((R k) ^ d * (CT * Htel * (R k) ^ (2 + α)) ^ 2)) := by
      apply hfirst.trans
      gcongr
      · exact hgk_norm_sq k
      · exact hw_norm_sq k
    have halgebra : ∫ y in ball x (c * R k), D.eval (Wfun k) y ^ 2 ≤
        CH * (Htel ^ 2 + (CT * Htel) ^ 2) * (R k) ^ (d + 2 * α) := by
      apply hsecond.trans
      rw [m9_hessian_algebra (hRpos k)]
      ring_nf
      exact le_rfl
    have hHtel_sq : Htel ^ 2 ≤ V1 * N ^ 2 := by
      calc
        Htel ^ 2 ≤ (√V1 * N) ^ 2 := pow_le_pow_left₀ (by positivity) hHtelN 2
        _ = V1 * N ^ 2 := by rw [mul_pow, Real.sq_sqrt hV10]
    have hCTH_sq : (CT * Htel) ^ 2 ≤ CT ^ 2 * V1 * N ^ 2 := by
      calc
        (CT * Htel) ^ 2 = CT ^ 2 * Htel ^ 2 := by ring
        _ ≤ CT ^ 2 * (V1 * N ^ 2) := mul_le_mul_of_nonneg_left hHtel_sq (sq_nonneg _)
        _ = CT ^ 2 * V1 * N ^ 2 := by ring
    apply halgebra.trans
    have hcoef : CH * (Htel ^ 2 + (CT * Htel) ^ 2) ≤
        CH * (V1 + CT ^ 2 * V1) * N ^ 2 := by
      calc
        CH * (Htel ^ 2 + (CT * Htel) ^ 2) ≤
            CH * ((V1 + CT ^ 2 * V1) * N ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hCH
          calc
            Htel ^ 2 + (CT * Htel) ^ 2 ≤ V1 * N ^ 2 + CT ^ 2 * V1 * N ^ 2 :=
              add_le_add hHtel_sq hCTH_sq
            _ = (V1 + CT ^ 2 * V1) * N ^ 2 := by ring
        _ = CH * (V1 + CT ^ 2 * V1) * N ^ 2 := by ring
    calc
      CH * (Htel ^ 2 + (CT * Htel) ^ 2) * (R k) ^ (d + 2 * α)
          ≤ (CH * (V1 + CT ^ 2 * V1) * N ^ 2) * (R k) ^ (d + 2 * α) := by
            gcongr
      _ = KW * N ^ 2 * (R k) ^ (d + 2 * α) := by dsimp [KW]

  have hG_error_ratio : ∀ {k j : ℕ}, j < k → ∀ {y : RealConeModel κ ι},
      y ∈ regularModel κ ι → y ∈ ball x (c * R k) →
      |D.eval (Gfun j) y| ≤
        (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α *
          ((R k) / (R (j + 1))) ^ (μ - α) := by
    intro k j hj y hyreg hyball
    calc
      |D.eval (Gfun j) y| ≤
          (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ μ *
            (R (j + 1)) ^ (α - μ) := hG_error hj hyreg hyball
      _ = (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α *
            ((c * R k) / (R (j + 1))) ^ (μ - α) := by
        have hidentity := m9_error_ratio_algebra (a := c * R k) (b := R (j + 1))
          (α := α) (μ := μ) (mul_pos hc (hRpos k)) (hRpos (j + 1))
        linear_combination (4 * CHH * CT * (2 : ℝ) ^ α * Htel) * hidentity
      _ ≤ (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α *
            ((R k) / (R (j + 1))) ^ (μ - α) := by
        have hratio : (c * R k) / (R (j + 1)) ≤ (R k) / (R (j + 1)) := by
          apply div_le_div_of_nonneg_right _ (hRpos (j + 1)).le
          simpa using mul_le_mul_of_nonneg_right hc1 (hRpos k).le
        have hpow := Real.rpow_le_rpow (by positivity) hratio (sub_nonneg.mpr hαμ.le)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hcRpow (k : ℕ) : (c * R k) ^ α ≤ (R k) ^ α := by
    apply Real.rpow_le_rpow (by positivity) _ hα0.le
    simpa using mul_le_mul_of_nonneg_right hc1 (hRpos k).le
  have hG_sum_raw (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |∑ j ∈ Finset.range k, D.eval (Gfun j) y| ≤
        (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α * (1 - qδ)⁻¹ := by
    calc
      |∑ j ∈ Finset.range k, D.eval (Gfun j) y| ≤
          ∑ j ∈ Finset.range k, |D.eval (Gfun j) y| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k, (4 * CHH * CT * (2 : ℝ) ^ α) * Htel *
            (c * R k) ^ α * ((R k) / (R (j + 1))) ^ (μ - α) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hG_error_ratio (Finset.mem_range.mp hj) hyreg hyball
      _ = (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α *
            ∑ j ∈ Finset.range k, qδ ^ (k - 1 - j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hr : ((R k) / (R (j + 1))) ^ (μ - α) = qδ ^ (k - 1 - j) :=
          m9_ratio_rpow_half (Finset.mem_range.mp hj) (μ - α)
        rw [hr]
      _ ≤ (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α * (1 - qδ)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (m9_sum_range_reflect_geometric_le hqδ0.le hqδ1 k) (by positivity)
  have hG_sum_N (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |∑ j ∈ Finset.range k, D.eval (Gfun j) y| ≤
        ((4 * CHH * CT * (2 : ℝ) ^ α) * √V1 * (1 - qδ)⁻¹) * N * (R k) ^ α := by
    calc
      |∑ j ∈ Finset.range k, D.eval (Gfun j) y| ≤
          (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α * (1 - qδ)⁻¹ :=
        hG_sum_raw k hyreg hyball
      _ ≤ (4 * CHH * CT * (2 : ℝ) ^ α) * (√V1 * N) * (R k) ^ α * (1 - qδ)⁻¹ := by
        have hmul := mul_le_mul hHtelN (hcRpow k) (by positivity) (by positivity)
        have hA : 0 ≤ (4 * CHH * CT * (2 : ℝ) ^ α) * (1 - qδ)⁻¹ := by positivity
        calc
          (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α * (1 - qδ)⁻¹ =
              ((4 * CHH * CT * (2 : ℝ) ^ α) * (1 - qδ)⁻¹) *
                (Htel * (c * R k) ^ α) := by ring
          _ ≤ ((4 * CHH * CT * (2 : ℝ) ^ α) * (1 - qδ)⁻¹) *
                ((√V1 * N) * (R k) ^ α) := mul_le_mul_of_nonneg_left hmul hA
          _ = (4 * CHH * CT * (2 : ℝ) ^ α) * (√V1 * N) * (R k) ^ α * (1 - qδ)⁻¹ := by
            ring
      _ = ((4 * CHH * CT * (2 : ℝ) ^ α) * √V1 * (1 - qδ)⁻¹) * N * (R k) ^ α := by
        ring
  have h0_error_N (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |D.eval H0fun y| ≤ (CHH * K0) * N * (R k) ^ α := by
    calc
      |D.eval H0fun y| ≤ (CHH * K0) * N * (c * R k) ^ α :=
        h0_error k hyreg hyball
      _ ≤ (CHH * K0) * N * (R k) ^ α :=
        mul_le_mul_of_nonneg_left (hcRpow k) (by positivity)
  have hharm_error (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |D.eval H0fun y - ∑ j ∈ Finset.range k, D.eval (Gfun j) y| ≤
        Econst * N * (R k) ^ α := by
    calc
      |D.eval H0fun y - ∑ j ∈ Finset.range k, D.eval (Gfun j) y| ≤
          |D.eval H0fun y| + |∑ j ∈ Finset.range k, D.eval (Gfun j) y| := by
        simpa [sub_eq_add_neg] using
          abs_add_le (D.eval H0fun y) (-∑ j ∈ Finset.range k, D.eval (Gfun j) y)
      _ ≤ (CHH * K0) * N * (R k) ^ α +
            ((4 * CHH * CT * (2 : ℝ) ^ α) * √V1 * (1 - qδ)⁻¹) * N * (R k) ^ α :=
        add_le_add (h0_error_N k hyreg hyball) (hG_sum_N k hyreg hyball)
      _ = Econst * N * (R k) ^ α := by dsimp [Econst, KE]; ring
  have hV_eval {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' ball X 1 ∩ regularModel κ ι) :
      D.eval Vfun y = D.eval U y - f x * D.eval qfun y := by
    dsimp [Vfun, qfun]
    exact IsRep.eval_sub_smul isOpen_ball (swarm_IsRep_restrict hballX hU)
      (swarm_IsRep_restrict hballX hpq_rep) (f x) hy D
  have hq_eval {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
      D.eval qfun y = 0 := by
    change D.apply (fun c' : PolarPoint κ ι => quadFn cc Q c'.toModel) (polarOf y) = 0
    exact mixed_apply_quadFn_zero hD cc Q (polarOf y)
  have hpoint_eq (k : ℕ) {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' Ω k ∩ regularModel κ ι)
      (hyball : y ∈ ball x (c * R k)) :
      D.eval U y = D.eval (Wfun k) y +
        (D.eval H0fun y - ∑ j ∈ Finset.range k, D.eval (Gfun j) y) := by
    have hd := hdecomp k hy
    have hy1 : y ∈ coordIso e ⁻¹' ball X 1 ∩ regularModel κ ι :=
      ⟨hΩsub0 k hy.1, hy.2⟩
    rw [hV_eval hy1, hq_eval hy.2, mul_zero, sub_zero] at hd
    rw [hd]
    ring
  have hpoint_bound (k : ℕ) {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' Ω k ∩ regularModel κ ι)
      (hyball : y ∈ ball x (c * R k)) :
      |D.eval U y| ≤ |D.eval (Wfun k) y| + Econst * N * (R k) ^ α := by
    rw [hpoint_eq k hy hyball]
    calc
      |D.eval (Wfun k) y +
          (D.eval H0fun y - ∑ j ∈ Finset.range k, D.eval (Gfun j) y)| ≤
          |D.eval (Wfun k) y| +
            |D.eval H0fun y - ∑ j ∈ Finset.range k, D.eval (Gfun j) y| :=
        abs_add_le _ _
      _ ≤ |D.eval (Wfun k) y| + Econst * N * (R k) ^ α :=
        add_le_add le_rfl (hharm_error k hy.2 hyball)
  intro ρ hρ0 hρc
  obtain ⟨k, hkρ, hkcompare⟩ := m9_exists_half_pow_scale hρ0 hc hρc
  change ρ ≤ c * R k at hkρ
  change R k < 2 * ρ / c at hkcompare
  have hball : ball x ρ ⊆ ball x (c * R k) := ball_subset_ball hkρ
  have hρR : ρ ≤ R k := by
    calc
      ρ ≤ c * R k := hkρ
      _ ≤ 1 * R k := mul_le_mul_of_nonneg_right hc1 (hRpos k).le
      _ = R k := one_mul _
  have hρ1 : ρ ≤ 1 := hρR.trans (hRle1 k)
  have hscale : R k ≤ (2 / c) * ρ := by
    calc
      R k ≤ 2 * ρ / c := hkcompare.le
      _ = (2 / c) * ρ := by ring
  have hscalepow : (R k) ^ (d + 2 * α) ≤ Kscale * ρ ^ (d + 2 * α) := by
    dsimp [Kscale]
    rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / c) (by positivity : (0 : ℝ) ≤ ρ)]
    exact Real.rpow_le_rpow (hRpos k).le hscale (by positivity)
  have hvol : (volume (ball x ρ)).toReal ≤ Vm * (R k) ^ d := by
    calc
      (volume (ball x ρ)).toReal ≤ (volume (ball x (R k))).toReal :=
        ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball hρR))
      _ = (R k) ^ d * (volume (ball (0 : RealConeModel κ ι) 1)).toReal :=
        volume_ball_model_real e x (hRpos k)
      _ = Vm * (R k) ^ d := by dsimp [Vm]; ring
  have hρsubset : ball x ρ ⊆ coordIso e ⁻¹' ball (0 : 𝔼) 2 := by
    intro y hy
    have hy' : ‖y - x‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have htri := norm_add_le (y - x) x
    rw [sub_add_cancel] at htri
    have hynorm : ‖y‖ < 2 := by linarith
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, (coordIso e).norm_map]
    exact hynorm
  have hmeas : AEStronglyMeasurable (D.eval U) (volume.restrict (ball x ρ)) :=
    m9_aestronglyMeasurable_eval (Ω := ball (0 : 𝔼) 2) isOpen_ball hU D hρsubset
  have hWρ : IntegrableOn (fun y => D.eval (Wfun k) y ^ 2) (ball x ρ) :=
    (hWint k).mono_set hball
  have hae : ∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι := by
    rw [show (∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι) ↔
      ∀ᵐ y : RealConeModel κ ι, ∀ a, y.cone a ≠ 0 from Iff.rfl, ae_all_iff]
    exact fun a => ae_cone_ne_zero a
  have hnae : ∀ᵐ y ∂volume.restrict (ball x ρ),
      |D.eval U y| ≤ |D.eval (Wfun k) y| + Econst * N * (R k) ^ α := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem isOpen_ball.measurableSet]
      with y hyreg hyρ
    have hyR : y ∈ ball x (R k) := (ball_subset_ball hρR) hyρ
    have hyE : coordIso e y ∈ ball X (R k) := by
      simpa [X, Metric.mem_ball] using hyR
    have hyΩ : y ∈ coordIso e ⁻¹' Ω k := by
      change coordIso e y ∈ ball X (1 / 2 ^ k)
      simpa only [hR_eq k] using hyE
    exact hpoint_bound k ⟨hyΩ, hyreg⟩ (hball hyρ)
  obtain ⟨hint, hintbound⟩ := m9_integrableOn_sq_and_integral_le hmeas hWρ
    measure_ball_lt_top.ne (by positivity) hnae
  refine ⟨hint, ?_⟩
  have hWρbound : ∫ y in ball x ρ, D.eval (Wfun k) y ^ 2 ≤
      KW * N ^ 2 * (R k) ^ (d + 2 * α) :=
    (setIntegral_mono_set (hWint k) (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hball)).trans (hWboundN k)
  have hE_sq : 2 * (Econst * N * (R k) ^ α) ^ 2 * (Vm * (R k) ^ d) =
      KI * N ^ 2 * (R k) ^ (d + 2 * α) := by
    dsimp [KI]
    rw [m9_rpow_dimension_add (hRpos k)]
    ring
  calc
    ∫ y in ball x ρ, D.eval U y ^ 2 ≤
        2 * (∫ y in ball x ρ, D.eval (Wfun k) y ^ 2) +
          2 * (Econst * N * (R k) ^ α) ^ 2 * (volume (ball x ρ)).toReal := hintbound
    _ ≤ 2 * (KW * N ^ 2 * (R k) ^ (d + 2 * α)) +
          2 * (Econst * N * (R k) ^ α) ^ 2 * (Vm * (R k) ^ d) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hWρbound (by norm_num)
      · exact mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = 2 * (KW * N ^ 2 * (R k) ^ (d + 2 * α)) +
          KI * N ^ 2 * (R k) ^ (d + 2 * α) := by rw [hE_sq]
    _ = (2 * KW + KI) * N ^ 2 * (R k) ^ (d + 2 * α) := by ring
    _ ≤ (2 * KW + KI) * N ^ 2 * (Kscale * ρ ^ (d + 2 * α)) :=
      mul_le_mul_of_nonneg_left hscalepow (by positivity)
    _ = Kint * N ^ 2 * ρ ^ (d + 2 * α) := by dsimp [Kint]; ring
    _ ≤ Cstar ^ 2 * N ^ 2 * ρ ^ (d + 2 * α) := by
      have hK_C : Kint ≤ Cstar ^ 2 := by
        have := m9_le_sq_one_add hKint (by norm_num : (0 : ℝ) ≤ 0)
        simpa [Cstar] using this
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK_C (sq_nonneg N)) (Real.rpow_nonneg hρ0.le _)
    _ = (Cstar * N * ρ ^ α) ^ 2 * ρ ^ d := by
      rw [m9_rpow_dimension_add hρ0]
      ring


set_option maxHeartbeats 4000000 in
/-- **Remark 5.2 at a common singular point: the Campanato constant vanishes.**
If `x` lies on every cone stratum and `D` is a mixed operator, then any constant `τ`
satisfying the Campanato-type small-ball estimate at `x` for `D.eval U` must be `0`. -/
theorem weak_commonVertex_campanatoConstant_eq_zero [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (hα0 : 0 < α) (hαμ : α < μ)
    {f : RealConeModel κ ι → ℝ}
    {F : Lp ℝ 2 (volume.restrict (Metric.ball (0 : 𝔼) 2))}
    {u : L2Pair volume (Metric.ball (0 : 𝔼) 2)}
    {U : RealConeModel κ ι → ℝ}
    (hf : ∃ H₀ : ℝ, ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 2,
      ∀ z ∈ Metric.ball (0 : RealConeModel κ ι) 2,
        |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι)
          (ConeProduct.mk z) ^ α)
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) 2)]
      (fun x => f ((coordIso e).symm x)))
    (hu : (coneCoeff β e).IsWeakSolution (-F) u) (hU : IsRep e u U)
    {x : RealConeModel κ ι} (hx : x ∈ Metric.ball (0 : RealConeModel κ ι) 1)
    (hxcone : ∀ a, x.cone a = 0) {H : ℝ} (hH : 0 ≤ H)
    (hfx : ∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
      |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk y) ^ α)
    {D : D2Op β ι} (hD : IsMixedD2 D)
    {τ C₁ r₁ : ℝ} (hr₁ : 0 < r₁)
    (hτ : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₁ →
      IntegrableOn (fun y => (D.eval U y - τ) ^ 2) (Metric.ball x ρ) ∧
      ∫ y in Metric.ball x ρ, (D.eval U y - τ) ^ 2 ≤
        (C₁ * ρ ^ α) ^ 2 * ρ ^ d) :
    τ = 0 := by
  classical
  obtain ⟨C₀, r₀, hC₀, hr₀, hzero⟩ :=
    weak_commonVertex_mixed_zeroBound hd β hβ e hμ1 hμ hα0 hαμ
  have hcard : Fintype.card (RealConeIndex κ ι) = d := by simpa using Fintype.card_congr e
  haveI : Nonempty (RealConeIndex κ ι) :=
    Fintype.card_pos_iff.mp (by rw [hcard]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  haveI : Nontrivial (RealConeModel κ ι) := inferInstance
  set N : ℝ := |f x| + H + ‖u.fst‖ with hNdef
  have hN0 : 0 ≤ N := by rw [hNdef]; positivity
  set V : ℝ := (volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal with hVdef
  have hVpos : 0 < V := m7_volume_ball01_pos
  set m : ℝ := min r₀ r₁ with hmdef
  have hm0 : 0 < m := lt_min hr₀ hr₁
  have hmr₀ : m ≤ r₀ := min_le_left _ _
  have hmr₁ : m ≤ r₁ := min_le_right _ _
  have hmain : ∀ ρ : ℝ, 0 < ρ → ρ ≤ m →
      τ ^ 2 ≤ (2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) / V) * (ρ ^ α) ^ 2 := by
    intro ρ hρ0 hρm
    obtain ⟨hint0, hbound0⟩ :=
      hzero f F u U hf hF hu hU x hx hxcone H hH hfx D hD ρ hρ0 (hρm.trans hmr₀)
    obtain ⟨hintτ, hboundτ⟩ := hτ ρ hρ0 (hρm.trans hmr₁)
    have hIntConst : IntegrableOn (fun _ : RealConeModel κ ι => τ ^ 2) (Metric.ball x ρ) volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hIntRHS : IntegrableOn (fun y => 2 * D.eval U y ^ 2 + 2 * (D.eval U y - τ) ^ 2)
        (Metric.ball x ρ) volume := (hint0.const_mul 2).add (hintτ.const_mul 2)
    have hpt : ∀ y : RealConeModel κ ι,
        τ ^ 2 ≤ 2 * D.eval U y ^ 2 + 2 * (D.eval U y - τ) ^ 2 := by
      intro y
      nlinarith [sq_nonneg (D.eval U y + (D.eval U y - τ))]
    have hIntLe : ∫ y in Metric.ball x ρ, τ ^ 2 ≤
        ∫ y in Metric.ball x ρ, (2 * D.eval U y ^ 2 + 2 * (D.eval U y - τ) ^ 2) :=
      integral_mono hIntConst hIntRHS hpt
    have hConstInt : ∫ y in Metric.ball x ρ, τ ^ 2 =
        τ ^ 2 * (volume (Metric.ball x ρ)).toReal := by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
    have hRHSInt : ∫ y in Metric.ball x ρ,
          (2 * D.eval U y ^ 2 + 2 * (D.eval U y - τ) ^ 2) =
        2 * (∫ y in Metric.ball x ρ, D.eval U y ^ 2) +
          2 * (∫ y in Metric.ball x ρ, (D.eval U y - τ) ^ 2) := by
      rw [integral_add (hint0.const_mul 2) (hintτ.const_mul 2),
        integral_const_mul, integral_const_mul]
    have hineq : τ ^ 2 * (volume (Metric.ball x ρ)).toReal ≤
        2 * ((C₀ * N * ρ ^ α) ^ 2 * ρ ^ d) +
          2 * ((C₁ * ρ ^ α) ^ 2 * ρ ^ d) := by
      calc
        τ ^ 2 * (volume (Metric.ball x ρ)).toReal
            = ∫ y in Metric.ball x ρ, τ ^ 2 := hConstInt.symm
        _ ≤ ∫ y in Metric.ball x ρ, (2 * D.eval U y ^ 2 +
              2 * (D.eval U y - τ) ^ 2) := hIntLe
        _ = 2 * (∫ y in Metric.ball x ρ, D.eval U y ^ 2) +
              2 * (∫ y in Metric.ball x ρ, (D.eval U y - τ) ^ 2) := hRHSInt
        _ ≤ 2 * ((C₀ * N * ρ ^ α) ^ 2 * ρ ^ d) +
              2 * ((C₁ * ρ ^ α) ^ 2 * ρ ^ d) := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_left hbound0 (by norm_num)
              · exact mul_le_mul_of_nonneg_left hboundτ (by norm_num)
    rw [volume_ball_model_real e x hρ0, ← hVdef] at hineq
    have hρdpos : 0 < ρ ^ d := pow_pos hρ0 d
    have hRHSrew : 2 * ((C₀ * N * ρ ^ α) ^ 2 * ρ ^ d) +
          2 * ((C₁ * ρ ^ α) ^ 2 * ρ ^ d) =
        (2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) * (ρ ^ α) ^ 2) * ρ ^ d := by ring
    rw [hRHSrew] at hineq
    have hineq' : (τ ^ 2 * V) * ρ ^ d ≤
        (2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) * (ρ ^ α) ^ 2) * ρ ^ d := by
      calc
        (τ ^ 2 * V) * ρ ^ d = τ ^ 2 * (ρ ^ d * V) := by ring
        _ ≤ 2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) * (ρ ^ α) ^ 2 * ρ ^ d := hineq
        _ = (2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) * (ρ ^ α) ^ 2) * ρ ^ d := by ring
    have hcancel := le_of_mul_le_mul_right hineq' hρdpos
    -- hcancel : τ^2 * V ≤ 2*((C0 N)^2+(C1 N)^2) * (ρ^α)^2
    calc τ ^ 2 ≤ (2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) * (ρ ^ α) ^ 2) / V := by
          rw [le_div_iff₀ hVpos]
          simpa [mul_comm] using hcancel
      _ = (2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) / V) * (ρ ^ α) ^ 2 := by ring
  set Bconst : ℝ := 2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) / V with hBdef
  have hB0 : 0 ≤ Bconst := by rw [hBdef]; positivity
  set ρs : ℕ → ℝ := fun n => m * (1 / 2 : ℝ) ^ n with hρsdef
  have hρs_pos : ∀ n : ℕ, 0 < ρs n := by
    intro n; rw [hρsdef]; positivity
  have hρs_le : ∀ n : ℕ, ρs n ≤ m := by
    intro n
    rw [hρsdef]
    have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hpow0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hseq0 : Tendsto (fun n : ℕ => ρs n) atTop (𝓝 0) := by
    have h := hpow0.const_mul m
    simpa [hρsdef, Function.comp_def] using h
  have hrpow0 : Tendsto (fun n : ℕ => (ρs n) ^ α) atTop (𝓝 0) := by
    have h := (Real.continuous_rpow_const hα0.le).continuousAt.tendsto.comp hseq0
    simpa [Function.comp_def, Real.zero_rpow hα0.ne'] using h
  have hsq0 : Tendsto (fun n : ℕ => ((ρs n) ^ α) ^ 2) atTop (𝓝 0) := by
    have h := hrpow0.mul hrpow0
    simpa [pow_two] using h
  have htend0 : Tendsto (fun n : ℕ => Bconst * ((ρs n) ^ α) ^ 2) atTop (𝓝 0) := by
    have h := hsq0.const_mul Bconst
    simpa using h
  by_contra hne
  have hτ2pos : 0 < τ ^ 2 := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, Bconst * ((ρs n) ^ α) ^ 2 < τ ^ 2 :=
    htend0.eventually (Iio_mem_nhds hτ2pos)
  obtain ⟨n, hn⟩ := hev.exists
  have hb := hmain (ρs n) (hρs_pos n) (hρs_le n)
  linarith



set_option maxHeartbeats 4000000 in
/-- **Remark 5.2 at a common singular point: vanishing of every continuous
representative.**  If `g` is continuous at a point `x` lying on every cone
stratum and agrees a.e. on the unit ball with `D.eval U` for a mixed operator
`D ∈ 𝒟₂`, then `g x = 0`. -/
theorem weak_commonVertex_continuousRep_eq_zero [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (hα0 : 0 < α) (hαμ : α < μ)
    {f : RealConeModel κ ι → ℝ}
    {F : Lp ℝ 2 (volume.restrict (Metric.ball (0 : 𝔼) 2))}
    {u : L2Pair volume (Metric.ball (0 : 𝔼) 2)}
    {U : RealConeModel κ ι → ℝ}
    (hf : ∃ H₀ : ℝ, ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 2,
      ∀ z ∈ Metric.ball (0 : RealConeModel κ ι) 2,
        |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι)
          (ConeProduct.mk z) ^ α)
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) 2)]
      (fun x => f ((coordIso e).symm x)))
    (hu : (coneCoeff β e).IsWeakSolution (-F) u) (hU : IsRep e u U)
    {x : RealConeModel κ ι} (hx : x ∈ Metric.ball (0 : RealConeModel κ ι) 1)
    (hxcone : ∀ a, x.cone a = 0) {H : ℝ} (hH : 0 ≤ H)
    (hfx : ∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
      |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk y) ^ α)
    {D : D2Op β ι} (hD : IsMixedD2 D)
    {g : RealConeModel κ ι → ℝ} (hgcont : ContinuousAt g x)
    (hg : g =ᵐ[volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1)] D.eval U) :
    g x = 0 := by
  classical
  obtain ⟨C₀, r₀, hC₀, hr₀, hzero⟩ :=
    weak_commonVertex_mixed_zeroBound hd β hβ e hμ1 hμ hα0 hαμ
  have hcard : Fintype.card (RealConeIndex κ ι) = d := by
    simpa using Fintype.card_congr e
  haveI : Nonempty (RealConeIndex κ ι) :=
    Fintype.card_pos_iff.mp (by rw [hcard]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  haveI : Nontrivial (RealConeModel κ ι) := inferInstance
  have hfin : Module.finrank ℝ (RealConeModel κ ι) = d := by
    rw [finrank_euclideanSpace, Fintype.card_congr e, Fintype.card_fin]
  set N : ℝ := |f x| + H + ‖u.fst‖ with hNdef
  have hN0 : 0 ≤ N := by rw [hNdef]; positivity
  set V0 : ℝ := (volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal with hV0def
  have hV0pos : 0 < V0 := m7_volume_ball01_pos
  have hxnorm : ‖x‖ < 1 := by simpa using hx
  set R : ℝ := min r₀ (1 - ‖x‖) with hRdef
  have hRpos : 0 < R := lt_min hr₀ (by linarith)
  have hRr₀ : R ≤ r₀ := min_le_left _ _
  have hRle : R ≤ 1 - ‖x‖ := min_le_right _ _
  have hball1 : Metric.ball x R ⊆ Metric.ball (0 : RealConeModel κ ι) 1 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    have hy' : ‖y - x‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have htri := norm_add_le (y - x) x
    rw [sub_add_cancel] at htri
    linarith
  have hball2 : Metric.ball x R ⊆ Metric.ball (0 : RealConeModel κ ι) 2 :=
    hball1.trans (Metric.ball_subset_ball (by norm_num))
  have hpre2 : Metric.ball (0 : RealConeModel κ ι) 2 =
      (coordIso e) ⁻¹' Metric.ball (0 : 𝔼) 2 := by
    rw [← map_zero (coordIso e), swarm_preimage_ball_coordIso]
  set Cavg : ℝ := C₀ * N / Real.sqrt V0 with hCavgdef
  have hCavg0 : 0 ≤ Cavg := by rw [hCavgdef]; positivity
  have hAvg_bound : ∀ r : ℝ, 0 < r → r ≤ R →
      |m7Avg g (Metric.ball x r)| ≤ Cavg * r ^ α := by
    intro r hr hrR
    have hr0 : r ≤ r₀ := hrR.trans hRr₀
    obtain ⟨hintD2, hboundD2⟩ :=
      hzero f F u U hf hF hu hU x hx hxcone H hH hfx D hD r hr hr0
    have hmeasD : AEStronglyMeasurable (D.eval U) (volume.restrict (Metric.ball x r)) := by
      have hsub : Metric.ball x r ⊆ (coordIso e) ⁻¹' Metric.ball (0 : 𝔼) 2 := by
        rw [← hpre2]
        exact (Metric.ball_subset_ball hrR).trans hball2
      exact m9_aestronglyMeasurable_eval (Ω := Metric.ball (0 : 𝔼) 2)
        isOpen_ball hU D hsub
    have hmemD2 : MemLp (D.eval U) 2 (volume.restrict (Metric.ball x r)) :=
      (memLp_two_iff_integrable_sq hmeasD).mpr hintD2
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hintD : IntegrableOn (D.eval U) (Metric.ball x r) volume :=
      hmemD2.integrable (by norm_num)
    have hae_g : g =ᵐ[volume.restrict (Metric.ball x r)] D.eval U :=
      ae_restrict_of_ae_restrict_of_subset ((Metric.ball_subset_ball hrR).trans hball1) hg
    have hAvg_eq : m7Avg g (Metric.ball x r) = m7Avg (D.eval U) (Metric.ball x r) := by
      unfold m7Avg
      rw [setAverage_eq, setAverage_eq]
      congr 1
      exact integral_congr_ae hae_g
    rw [hAvg_eq]
    have hle_avg := m7_abs_avg_sub_le (g := D.eval U) (x := x) (r := r) hr hintD hintD2 0
    simp only [sub_zero] at hle_avg
    have hScaled_le : m7ScaledNormSq (D.eval U) (Metric.ball x r) r ≤
        (C₀ * N * r ^ α) ^ 2 := by
      unfold m7ScaledNormSq
      rw [hfin]
      calc
        (r ^ d)⁻¹ * ∫ y in Metric.ball x r, D.eval U y ^ 2
            ≤ (r ^ d)⁻¹ * ((C₀ * N * r ^ α) ^ 2 * r ^ d) :=
              mul_le_mul_of_nonneg_left hboundD2 (inv_nonneg.mpr (pow_nonneg hr.le d))
        _ = (C₀ * N * r ^ α) ^ 2 := by
              field_simp [pow_ne_zero d hr.ne']
    have havg_sq_eq : (⨍ y in Metric.ball x r, D.eval U y ^ 2 ∂volume) =
        m7ScaledNormSq (D.eval U) (Metric.ball x r) r / V0 := by
      have h := m7_scaledNormSq_eq_mul_avgSq (f := D.eval U) (x := x) (r := r) hr
      rw [← hV0def] at h
      rw [h]
      field_simp [hV0pos.ne']
    have hsqrt_le : Real.sqrt (⨍ y in Metric.ball x r, D.eval U y ^ 2 ∂volume) ≤
        Cavg * r ^ α := by
      rw [havg_sq_eq]
      have hdivle : m7ScaledNormSq (D.eval U) (Metric.ball x r) r / V0 ≤
          (C₀ * N * r ^ α) ^ 2 / V0 :=
        div_le_div_of_nonneg_right hScaled_le hV0pos.le
      calc
        Real.sqrt (m7ScaledNormSq (D.eval U) (Metric.ball x r) r / V0)
            ≤ Real.sqrt ((C₀ * N * r ^ α) ^ 2 / V0) := Real.sqrt_le_sqrt hdivle
        _ = C₀ * N * r ^ α / Real.sqrt V0 := by
              rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
        _ = Cavg * r ^ α := by rw [hCavgdef]; ring
    exact hle_avg.trans hsqrt_le
  -- `MemLp` of `g` on all small balls, from the zero estimate
  have hgmem : ∀ r : ℝ, 0 < r → r ≤ R → MemLp g 2 (volume.restrict (Metric.ball x r)) := by
    intro r hr hrR
    have hr0 : r ≤ r₀ := hrR.trans hRr₀
    obtain ⟨hintD2, -⟩ :=
      hzero f F u U hf hF hu hU x hx hxcone H hH hfx D hD r hr hr0
    have hsub : Metric.ball x r ⊆ (coordIso e) ⁻¹' Metric.ball (0 : 𝔼) 2 := by
      rw [← hpre2]
      exact (Metric.ball_subset_ball hrR).trans hball2
    have hmeasD := m9_aestronglyMeasurable_eval (Ω := Metric.ball (0 : 𝔼) 2)
      isOpen_ball hU D hsub
    have hmemD2 : MemLp (D.eval U) 2 (volume.restrict (Metric.ball x r)) :=
      (memLp_two_iff_integrable_sq hmeasD).mpr hintD2
    have hae_g : g =ᵐ[volume.restrict (Metric.ball x r)] D.eval U :=
      ae_restrict_of_ae_restrict_of_subset ((Metric.ball_subset_ball hrR).trans hball1) hg
    exact hmemD2.ae_eq hae_g.symm
  have havg_cont := m7_tendsto_avg_continuousAt (g := g) (x := x) (R := R)
    hRpos hgmem hgcont
  have htend_bound : Tendsto (fun r : ℝ => Cavg * r ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ => r ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hα0.le).continuousAt (x := (0 : ℝ))).tendsto
      have h' := h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [Real.zero_rpow hα0.ne'] using h'
    have h := hpow.const_mul Cavg
    simpa using h
  have htend_zero : Tendsto (fun r : ℝ => m7Avg g (Metric.ball x r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend_bound ε hε
    refine ⟨min δ₁ R, lt_min hδ₁pos hRpos, ?_⟩
    intro r hrpos hrδ
    have hrpos' : 0 < r := hrpos
    have hrδ' : r < min δ₁ R := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hrpos'] at hrδ
      exact hrδ
    have hrR : r ≤ R := (le_of_lt hrδ').trans (min_le_right _ _)
    have hrδ₁ : dist r 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hrpos']
      exact lt_of_lt_of_le hrδ' (min_le_left _ _)
    have hupper := hδ₁ (x := r) hrpos hrδ₁
    rw [Real.dist_eq, sub_zero] at hupper
    have hnonneg : 0 ≤ Cavg * r ^ α := by positivity
    rw [abs_of_nonneg hnonneg] at hupper
    have hbound := hAvg_bound r hrpos' hrR
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt hbound hupper
  exact tendsto_nhds_unique havg_cont htend_zero



set_option maxHeartbeats 4000000 in
/-- **Remark 5.2 for the Campanato constant of Theorem 1.1 at a common vertex.**
If `x` lies on every cone stratum and `D` is a mixed operator, then the constant `τ`
in the Campanato estimate for `D.eval U` at `x` (on cone balls of radius `≤ 1/2`)
is `0`.  At such a point cone balls are Euclidean balls
(`ConeProduct.ball_of_cone_eq_zero`). -/
theorem schauder_commonVertex_mixed_campanatoConstant_eq_zero [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (hα0 : 0 < α) (hαμ : α < μ)
    {f : RealConeModel κ ι → ℝ}
    {F : Lp ℝ 2 (volume.restrict (Metric.ball (0 : 𝔼) 2))}
    {u : L2Pair volume (Metric.ball (0 : 𝔼) 2)}
    {U : RealConeModel κ ι → ℝ}
    (hf : ∃ H₀ : ℝ, ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 2,
      ∀ z ∈ Metric.ball (0 : RealConeModel κ ι) 2,
        |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι)
          (ConeProduct.mk z) ^ α)
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) 2)]
      (fun x => f ((coordIso e).symm x)))
    (hu : (coneCoeff β e).IsWeakSolution (-F) u) (hU : IsRep e u U)
    {x : RealConeModel κ ι} (hx : x ∈ Metric.ball (0 : RealConeModel κ ι) 1)
    (hxcone : ∀ a, x.cone a = 0) {H : ℝ} (hH : 0 ≤ H)
    (hfx : ∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
      |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk y) ^ α)
    {D : D2Op β ι} (hD : IsMixedD2 D)
    {τ K : ℝ} (hK : 0 ≤ K)
    (hτ : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      IntegrableOn (fun y => (D.eval U y - τ) ^ 2)
        (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) ∧
      Real.sqrt ((ρ ^ d)⁻¹ *
        ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
          (D.eval U y - τ) ^ 2) ≤ K * ρ ^ α) :
    τ = 0 := by
  have hconverted : ∀ ρ : ℝ, 0 < ρ → ρ ≤ (1 / 2 : ℝ) →
      IntegrableOn (fun y => (D.eval U y - τ) ^ 2) (Metric.ball x ρ) ∧
      ∫ y in Metric.ball x ρ, (D.eval U y - τ) ^ 2 ≤
        (K * ρ ^ α) ^ 2 * ρ ^ d := by
    intro ρ hρ0 hρhalf
    obtain ⟨hint, hsqrt⟩ := hτ ρ hρ0 hρhalf
    have hball := ConeProduct.ball_of_cone_eq_zero (β := β) hxcone ρ
    rw [hball] at hint hsqrt
    refine ⟨hint, ?_⟩
    have hvol_nonneg : 0 ≤ (ρ ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hρ0.le d)
    have hA_nonneg : 0 ≤ (ρ ^ d)⁻¹ *
        ∫ y in Metric.ball x ρ, (D.eval U y - τ) ^ 2 :=
      mul_nonneg hvol_nonneg (integral_nonneg fun y => sq_nonneg _)
    have hKα_nonneg : 0 ≤ K * ρ ^ α := mul_nonneg hK (Real.rpow_nonneg hρ0.le α)
    have hsq : (ρ ^ d)⁻¹ * ∫ y in Metric.ball x ρ, (D.eval U y - τ) ^ 2 ≤
        (K * ρ ^ α) ^ 2 := by
      have := sq_le_sq' (a := Real.sqrt ((ρ ^ d)⁻¹ * ∫ y in Metric.ball x ρ,
          (D.eval U y - τ) ^ 2)) (b := K * ρ ^ α) ?_ ?_
      · rwa [Real.sq_sqrt hA_nonneg] at this
      · linarith [Real.sqrt_nonneg ((ρ ^ d)⁻¹ * ∫ y in Metric.ball x ρ,
          (D.eval U y - τ) ^ 2)]
      · exact hsqrt
    have hρdpos : 0 < ρ ^ d := pow_pos hρ0 d
    calc ∫ y in Metric.ball x ρ, (D.eval U y - τ) ^ 2
        = ρ ^ d * ((ρ ^ d)⁻¹ * ∫ y in Metric.ball x ρ, (D.eval U y - τ) ^ 2) := by
          field_simp [pow_ne_zero d hρ0.ne']
      _ ≤ ρ ^ d * (K * ρ ^ α) ^ 2 := mul_le_mul_of_nonneg_left hsq hρdpos.le
      _ = (K * ρ ^ α) ^ 2 * ρ ^ d := by ring
  exact weak_commonVertex_campanatoConstant_eq_zero hd β hβ e hμ1 hμ hα0 hαμ
    hf hF hu hU hx hxcone hH hfx hD (C₁ := K) (r₁ := 1 / 2) (by norm_num) hconverted



/-! ### Partial strata: flattening one regular cone factor -/

/-- A mixed operator involving the distinguished cone factor `a0`. -/
def MixedAtCone {β : κ → ConeAngle} (a0 : κ) : D2Op β ι → Prop
  | .rs a _ => a = a0
  | .θs a _ => a = a0
  | .rr a b _ => a = a0 ∨ b = a0
  | .θθ a b _ => a = a0 ∨ b = a0
  | .rθ a b _ => a = a0 ∨ b = a0
  | _ => False

lemma mixedAtCone_imp_mixed {β : κ → ConeAngle} {a0 : κ} {D : D2Op β ι}
    (h : MixedAtCone a0 D) : IsMixedD2 D := by
  cases D with
  | rs a i => exact trivial
  | θs a i => exact trivial
  | rr a b hab => exact trivial
  | θθ a b hab => exact trivial
  | rθ a b hab => exact trivial
  | ss i j => simp [MixedAtCone] at h
  | lap a => simp [MixedAtCone] at h
  | rrPure a h => simp [MixedAtCone] at h
  | θθPure a h => simp [MixedAtCone] at h
  | rθPure a h => simp [MixedAtCone] at h

set_option maxHeartbeats 2000000 in
/-- Flattening formula for a mixed operator involving `a0 ≠ b`, with no first-order
remainder and with every reduced operator still mixed involving `a0`. -/
lemma eval_flatten_mixed_noFirst {β : κ → ConeAngle} (b : κ) (a0 : κ) (ha0b : a0 ≠ b)
    (D : D2Op β ι) (hD : MixedAtCone a0 D) :
    ∃ (m : Fin 3 → ℝ → ℝ)
      (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2)) (M : ℝ),
      0 ≤ M ∧
      (∀ j t, |m j t| ≤ M) ∧
      (∀ j, MixedAtCone (⟨a0, ha0b⟩ : {a : κ // a ≠ b}) (D' j)) ∧
      ∀ (U : RealConeModel κ ι → ℝ)
        (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
        (y : RealConeModel κ ι), y ∈ regularModel κ ι → y.cone b ∈ Complex.slitPlane →
        ContDiffAt ℝ 2 U' (flatten β b y) →
        U =ᶠ[𝓝 y] (fun z => U' (flatten β b z)) →
        D.eval U y = ∑ j : Fin 3, m j (y.cone b).arg *
          (D' j).eval U' (flatten β b y) := by
  classical
  -- The proof splits by the constructor of `D`.
  cases D with
  | rs a i =>
      simp only [MixedAtCone] at hD
      subst a
      let a' : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
      let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
      let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        ![.rs a' (Sum.inl i), .rs a' (Sum.inl i), .rs a' (Sum.inl i)]
      let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
      have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
          (c : PolarPoint κ ι), (∀ a, 0 < c (.r a)) →
          ContDiffAt ℝ 2 V (polarFlattenMap β b c) →
          (D2Op.rs (β := β) a0 i).apply (fun c' => V (polarFlattenMap β b c')) c =
            (∑ j, m j (c (.θ b)) * (D' j).apply V (polarFlattenMap β b c)) +
            (c (.r b))⁻¹ * ∑ i, m₁ i (c (.θ b)) *
              pd (.s (Sum.inr i)) V (polarFlattenMap β b c) := by
        intro V c hr hV
        simpa [m, D', m₁, a', D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
          (pd_pd_comp_Φ_r_s_other (β := β) (b := b) hV ha0b i)
      refine ⟨m, D', 1, by norm_num, ?_, ?_, ?_⟩
      · intro j t; fin_cases j <;> simp [m]
      · intro j
        fin_cases j <;> simp [D', MixedAtCone] <;>
          first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
            (right; apply Subtype.ext; rfl)
      · intro U U' y hy hs hU' hU
        have h := eval_flatten_of_polar β b (.rs a0 i) m D' m₁ hpol U U' y hy hs hU' hU
        simpa [m, m₁, Fin.sum_univ_two] using h
  | θs a i =>
      simp only [MixedAtCone] at hD
      subst a
      let a' : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
      let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
      let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
        ![.θs a' (Sum.inl i), .θs a' (Sum.inl i), .θs a' (Sum.inl i)]
      let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
      have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
          (c : PolarPoint κ ι), (∀ a, 0 < c (.r a)) →
          ContDiffAt ℝ 2 V (polarFlattenMap β b c) →
          (D2Op.θs (β := β) a0 i).apply (fun c' => V (polarFlattenMap β b c')) c =
            (∑ j, m j (c (.θ b)) * (D' j).apply V (polarFlattenMap β b c)) +
            (c (.r b))⁻¹ * ∑ i, m₁ i (c (.θ b)) *
              pd (.s (Sum.inr i)) V (polarFlattenMap β b c) := by
        intro V c hr hV
        have h := pd_pd_comp_Φ_θ_s_other (β := β) (b := b) hV ha0b i
        have h' := congrArg (fun x : ℝ => (c (.r a0))⁻¹ * x) h
        simpa [m, D', m₁, a', D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two,
          polarFlattenMap] using h' 
      refine ⟨m, D', 1, by norm_num, ?_, ?_, ?_⟩
      · intro j t; fin_cases j <;> simp [m]
      · intro j
        fin_cases j <;> simp [D', MixedAtCone] <;>
          first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
            (right; apply Subtype.ext; rfl)
      · intro U U' y hy hs hU' hU
        have h := eval_flatten_of_polar β b (.θs a0 i) m D' m₁ hpol U U' y hy hs hU' hU
        simpa [m, m₁, Fin.sum_univ_two] using h
  | rr a c hac =>
      -- dispatch on which index is `a0`
      by_cases ha : a = a0
      · subst a
        have hac' : c ≠ a0 := Ne.symm hac
        by_cases hc : c = b
        · subst c
          let a₁ : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
          let m : Fin 3 → ℝ → ℝ :=
            ![fun t => Real.cos ((β b).beta * t),
              fun t => Real.sin ((β b).beta * t), fun _ => 0]
          let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
            ![.rs a₁ (Sum.inr (0 : Fin 2)), .rs a₁ (Sum.inr (1 : Fin 2)),
              .rs a₁ (Sum.inr (0 : Fin 2))]
          let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
          have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
              (c : PolarPoint κ ι), (∀ a, 0 < c (.r a)) →
              ContDiffAt ℝ 2 V (polarFlattenMap β b c) →
              (D2Op.rr (β := β) a0 b hac).apply (fun c' => V (polarFlattenMap β b c')) c =
                (∑ j, m j (c (.θ b)) * (D' j).apply V (polarFlattenMap β b c)) +
                (c (.r b))⁻¹ * ∑ i, m₁ i (c (.θ b)) *
                  pd (.s (Sum.inr i)) V (polarFlattenMap β b c) := by
            intro V c hr hV
            simpa [m, D', m₁, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
              (pd_pd_comp_Φ_r_other_r_b (β := β) (b := b) hV ha0b)
          refine ⟨m, D', 1, by norm_num, ?_, ?_, ?_⟩
          · intro j t; fin_cases j <;> simp [m]
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
          · intro j
            fin_cases j <;> simp [D', MixedAtCone] <;>
              first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
                (right; apply Subtype.ext; rfl)
          · intro U U' y hy hs hU' hU
            have h := eval_flatten_of_polar β b (.rr a0 b hac) m D' m₁ hpol U U' y hy hs hU' hU
            simpa [m, m₁, Fin.sum_univ_two] using h
        · let a₁ : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
          let a₂ : {a : κ // a ≠ b} := ⟨c, hc⟩
          have hac'' : a₁ ≠ a₂ := by
            intro h
            exact hac (congrArg Subtype.val h)
          let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
          let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
            ![.rr a₁ a₂ hac'', .rr a₁ a₂ hac'', .rr a₁ a₂ hac'']
          let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
          have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
              (c₀ : PolarPoint κ ι), (∀ a, 0 < c₀ (.r a)) →
              ContDiffAt ℝ 2 V (polarFlattenMap β b c₀) →
              (D2Op.rr (β := β) a0 c hac).apply
                  (fun c' => V (polarFlattenMap β b c')) c₀ =
                (∑ j, m j (c₀ (.θ b)) * (D' j).apply V (polarFlattenMap β b c₀)) +
                (c₀ (.r b))⁻¹ * ∑ i, m₁ i (c₀ (.θ b)) *
                  pd (.s (Sum.inr i)) V (polarFlattenMap β b c₀) := by
            intro V c₀ hr hV
            simpa [m, D', m₁, a₁, a₂, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
              (pd_pd_comp_Φ_r_r_other (β := β) (b := b) hV ha0b hc)
          refine ⟨m, D', 1, by norm_num, ?_, ?_, ?_⟩
          · intro j t; fin_cases j <;> simp [m]
          · intro j
            fin_cases j <;> simp [D', MixedAtCone] <;>
              first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
                (right; apply Subtype.ext; rfl)
          · intro U U' y hy hs hU' hU
            have h := eval_flatten_of_polar β b (.rr a0 c hac) m D' m₁ hpol U U' y hy hs hU' hU
            simpa [m, m₁, Fin.sum_univ_two] using h
      · by_cases hc : c = a0
        · subst c
          by_cases ha_b : a = b
          · subst a
            let a₁ : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
            let m : Fin 3 → ℝ → ℝ :=
              ![fun t => Real.cos ((β b).beta * t),
                fun t => Real.sin ((β b).beta * t), fun _ => 0]
            let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
              ![.rs a₁ (Sum.inr (0 : Fin 2)), .rs a₁ (Sum.inr (1 : Fin 2)),
                .rs a₁ (Sum.inr (0 : Fin 2))]
            let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
            have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
                (c₀ : PolarPoint κ ι), (∀ a, 0 < c₀ (.r a)) →
                ContDiffAt ℝ 2 V (polarFlattenMap β b c₀) →
                (D2Op.rr (β := β) b a0 (Ne.symm ha0b)).apply
                    (fun c' => V (polarFlattenMap β b c')) c₀ =
                  (∑ j, m j (c₀ (.θ b)) * (D' j).apply V (polarFlattenMap β b c₀)) +
                  (c₀ (.r b))⁻¹ * ∑ i, m₁ i (c₀ (.θ b)) *
                    pd (.s (Sum.inr i)) V (polarFlattenMap β b c₀) := by
              intro V c₀ hr hV
              simpa [m, D', m₁, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
                (pd_pd_comp_Φ_r_b_r_other (β := β) (b := b) hV ha0b)
            refine ⟨m, D', 1, by norm_num, ?_, ?_, ?_⟩
            · intro j t; fin_cases j <;> simp [m]
              · exact Real.abs_cos_le_one _
              · exact Real.abs_sin_le_one _
            · intro j
              fin_cases j <;> simp [D', MixedAtCone] <;>
                first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
                  (right; apply Subtype.ext; rfl)
            · intro U U' y hy hs hU' hU
              have h := eval_flatten_of_polar β b (.rr b a0 (Ne.symm ha0b)) m D' m₁ hpol
                U U' y hy hs hU' hU
              simpa [m, m₁, Fin.sum_univ_two] using h
          · let a₁ : {a : κ // a ≠ b} := ⟨a, ha_b⟩
            let a₂ : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
            have hne : a₁ ≠ a₂ := by
              intro h
              exact ha (congrArg Subtype.val h)
            let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
            let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
              ![.rr a₁ a₂ hne, .rr a₁ a₂ hne, .rr a₁ a₂ hne]
            let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
            have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
                (c₀ : PolarPoint κ ι), (∀ a, 0 < c₀ (.r a)) →
                ContDiffAt ℝ 2 V (polarFlattenMap β b c₀) →
                (D2Op.rr (β := β) a a0 hac).apply
                    (fun c' => V (polarFlattenMap β b c')) c₀ =
                  (∑ j, m j (c₀ (.θ b)) * (D' j).apply V (polarFlattenMap β b c₀)) +
                  (c₀ (.r b))⁻¹ * ∑ i, m₁ i (c₀ (.θ b)) *
                    pd (.s (Sum.inr i)) V (polarFlattenMap β b c₀) := by
              intro V c₀ hr hV
              simpa [m, D', m₁, a₁, a₂, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
                (pd_pd_comp_Φ_r_r_other (β := β) (b := b) hV ha_b ha0b)
            refine ⟨m, D', 1, by norm_num, ?_, ?_, ?_⟩
            · intro j t; fin_cases j <;> simp [m]
            · intro j
              fin_cases j <;> simp [D', MixedAtCone] <;>
                first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
                  (right; apply Subtype.ext; rfl)
            · intro U U' y hy hs hU' hU
              have h := eval_flatten_of_polar β b (.rr a a0 hac) m D' m₁ hpol U U' y hy hs hU' hU
              simpa [m, m₁, Fin.sum_univ_two] using h
        · simp [MixedAtCone, ha, hc] at hD
  | θθ a c hac =>
      -- symmetric to `rr` with angular derivatives
      by_cases ha : a = a0
      · subst a
        have hac' : c ≠ a0 := Ne.symm hac
        by_cases hc : c = b
        · subst c
          let a₁ : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
          let m : Fin 3 → ℝ → ℝ :=
            ![fun t => -(β b).beta * Real.sin ((β b).beta * t),
              fun t => (β b).beta * Real.cos ((β b).beta * t), fun _ => 0]
          let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
            ![.θs a₁ (Sum.inr (0 : Fin 2)), .θs a₁ (Sum.inr (1 : Fin 2)),
              .θs a₁ (Sum.inr (0 : Fin 2))]
          let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
          have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
              (c₀ : PolarPoint κ ι), (∀ a, 0 < c₀ (.r a)) →
              ContDiffAt ℝ 2 V (polarFlattenMap β b c₀) →
              (D2Op.θθ (β := β) a0 b hac).apply
                  (fun c' => V (polarFlattenMap β b c')) c₀ =
                (∑ j, m j (c₀ (.θ b)) * (D' j).apply V (polarFlattenMap β b c₀)) +
                (c₀ (.r b))⁻¹ * ∑ i, m₁ i (c₀ (.θ b)) *
                  pd (.s (Sum.inr i)) V (polarFlattenMap β b c₀) := by
            intro V c₀ hr hV
            simp [m, D', m₁, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two]
            rw [pd_pd_comp_Φ_θ_other_θ_b hV ha0b]
            field_simp [ne_of_gt (hr a0), ne_of_gt (hr b)]
            <;> ring
          refine ⟨m, D', 2 * |(β b).beta|, by positivity, ?_, ?_, ?_⟩
          · intro j t; fin_cases j <;> simp [m]
            · have h := Real.abs_sin_le_one ((β b).beta * t)
              have hβ := abs_nonneg (β b).beta
              nlinarith [mul_le_mul_of_nonneg_left h hβ]
            · have h := Real.abs_cos_le_one ((β b).beta * t)
              have hβ := abs_nonneg (β b).beta
              nlinarith [mul_le_mul_of_nonneg_left h hβ]
          · intro j
            fin_cases j <;> simp [D', MixedAtCone] <;>
              first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
                (right; apply Subtype.ext; rfl)
          · intro U U' y hy hs hU' hU
            have h := eval_flatten_of_polar β b (.θθ a0 b hac) m D' m₁ hpol U U' y hy hs hU' hU
            simpa [m, m₁, Fin.sum_univ_two] using h
        · let a₁ : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
          let a₂ : {a : κ // a ≠ b} := ⟨c, hc⟩
          have hac'' : a₁ ≠ a₂ := by
            intro h
            exact hac (congrArg Subtype.val h)
          let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
          let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
            ![.θθ a₁ a₂ hac'', .θθ a₁ a₂ hac'', .θθ a₁ a₂ hac'']
          let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
          have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
              (c₀ : PolarPoint κ ι), (∀ a, 0 < c₀ (.r a)) →
              ContDiffAt ℝ 2 V (polarFlattenMap β b c₀) →
              (D2Op.θθ (β := β) a0 c hac).apply
                  (fun c' => V (polarFlattenMap β b c')) c₀ =
                (∑ j, m j (c₀ (.θ b)) * (D' j).apply V (polarFlattenMap β b c₀)) +
                (c₀ (.r b))⁻¹ * ∑ i, m₁ i (c₀ (.θ b)) *
                  pd (.s (Sum.inr i)) V (polarFlattenMap β b c₀) := by
            intro V c₀ hr hV
            simpa [m, D', m₁, a₁, a₂, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
              (congrArg (fun x : ℝ => (c₀ (.r a0) * c₀ (.r c))⁻¹ * x)
                (pd_pd_comp_Φ_θ_θ_other (β := β) (b := b) hV ha0b hc))
          refine ⟨m, D', 1, by norm_num, ?_, ?_, ?_⟩
          · intro j t; fin_cases j <;> simp [m]
          · intro j
            fin_cases j <;> simp [D', MixedAtCone] <;>
              first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
                (right; apply Subtype.ext; rfl)
          · intro U U' y hy hs hU' hU
            have h := eval_flatten_of_polar β b (.θθ a0 c hac) m D' m₁ hpol U U' y hy hs hU' hU
            simpa [m, m₁, Fin.sum_univ_two] using h
      · by_cases hc : c = a0
        · subst c
          by_cases ha_b : a = b
          · subst a
            let a₁ : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
            let m : Fin 3 → ℝ → ℝ :=
              ![fun t => -(β b).beta * Real.sin ((β b).beta * t),
                fun t => (β b).beta * Real.cos ((β b).beta * t), fun _ => 0]
            let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
              ![.θs a₁ (Sum.inr (0 : Fin 2)), .θs a₁ (Sum.inr (1 : Fin 2)),
                .θs a₁ (Sum.inr (0 : Fin 2))]
            let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
            have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
                (c₀ : PolarPoint κ ι), (∀ a, 0 < c₀ (.r a)) →
                ContDiffAt ℝ 2 V (polarFlattenMap β b c₀) →
                (D2Op.θθ (β := β) b a0 (Ne.symm ha0b)).apply
                    (fun c' => V (polarFlattenMap β b c')) c₀ =
                  (∑ j, m j (c₀ (.θ b)) * (D' j).apply V (polarFlattenMap β b c₀)) +
                  (c₀ (.r b))⁻¹ * ∑ i, m₁ i (c₀ (.θ b)) *
                    pd (.s (Sum.inr i)) V (polarFlattenMap β b c₀) := by
              intro V c₀ hr hV
              simp [m, D', m₁, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two]
              rw [pd_pd_comp_Φ_θ_b_θ_other hV ha0b]
              field_simp [ne_of_gt (hr b), ne_of_gt (hr a0)]
              <;> ring
            refine ⟨m, D', 2 * |(β b).beta|, by positivity, ?_, ?_, ?_⟩
            · intro j t; fin_cases j <;> simp [m]
              · have h := Real.abs_sin_le_one ((β b).beta * t)
                have hβ := abs_nonneg (β b).beta
                nlinarith [mul_le_mul_of_nonneg_left h hβ]
              · have h := Real.abs_cos_le_one ((β b).beta * t)
                have hβ := abs_nonneg (β b).beta
                nlinarith [mul_le_mul_of_nonneg_left h hβ]
            · intro j
              fin_cases j <;> simp [D', MixedAtCone] <;>
                first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
                  (right; apply Subtype.ext; rfl)
            · intro U U' y hy hs hU' hU
              have h := eval_flatten_of_polar β b (.θθ b a0 (Ne.symm ha0b)) m D' m₁ hpol
                U U' y hy hs hU' hU
              simpa [m, m₁, Fin.sum_univ_two] using h
          · let a₁ : {a : κ // a ≠ b} := ⟨a, ha_b⟩
            let a₂ : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
            have hne : a₁ ≠ a₂ := by
              intro h
              exact ha (congrArg Subtype.val h)
            let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
            let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
              ![.θθ a₁ a₂ hne, .θθ a₁ a₂ hne, .θθ a₁ a₂ hne]
            let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
            have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
                (c₀ : PolarPoint κ ι), (∀ a, 0 < c₀ (.r a)) →
                ContDiffAt ℝ 2 V (polarFlattenMap β b c₀) →
                (D2Op.θθ (β := β) a a0 hac).apply
                    (fun c' => V (polarFlattenMap β b c')) c₀ =
                  (∑ j, m j (c₀ (.θ b)) * (D' j).apply V (polarFlattenMap β b c₀)) +
                  (c₀ (.r b))⁻¹ * ∑ i, m₁ i (c₀ (.θ b)) *
                    pd (.s (Sum.inr i)) V (polarFlattenMap β b c₀) := by
              intro V c₀ hr hV
              simpa [m, D', m₁, a₁, a₂, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
                (congrArg (fun x : ℝ => (c₀ (.r a) * c₀ (.r a0))⁻¹ * x)
                  (pd_pd_comp_Φ_θ_θ_other (β := β) (b := b) hV ha_b ha0b))
            refine ⟨m, D', 1, by norm_num, ?_, ?_, ?_⟩
            · intro j t; fin_cases j <;> simp [m]
            · intro j
              fin_cases j <;> simp [D', MixedAtCone] <;>
                first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
                  (right; apply Subtype.ext; rfl)
            · intro U U' y hy hs hU' hU
              have h := eval_flatten_of_polar β b (.θθ a a0 hac) m D' m₁ hpol U U' y hy hs hU' hU
              simpa [m, m₁, Fin.sum_univ_two] using h
        · simp [MixedAtCone, ha, hc] at hD
  | rθ a c hac =>
      by_cases ha : a = a0
      · subst a
        have hac' : c ≠ a0 := Ne.symm hac
        by_cases hc : c = b
        · subst c
          let a₁ : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
          let m : Fin 3 → ℝ → ℝ :=
            ![fun t => -(β b).beta * Real.sin ((β b).beta * t),
              fun t => (β b).beta * Real.cos ((β b).beta * t), fun _ => 0]
          let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
            ![.rs a₁ (Sum.inr (0 : Fin 2)), .rs a₁ (Sum.inr (1 : Fin 2)),
              .rs a₁ (Sum.inr (0 : Fin 2))]
          let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
          have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
              (c₀ : PolarPoint κ ι), (∀ a, 0 < c₀ (.r a)) →
              ContDiffAt ℝ 2 V (polarFlattenMap β b c₀) →
              (D2Op.rθ (β := β) a0 b hac).apply
                  (fun c' => V (polarFlattenMap β b c')) c₀ =
                (∑ j, m j (c₀ (.θ b)) * (D' j).apply V (polarFlattenMap β b c₀)) +
                (c₀ (.r b))⁻¹ * ∑ i, m₁ i (c₀ (.θ b)) *
                  pd (.s (Sum.inr i)) V (polarFlattenMap β b c₀) := by
            intro V c₀ hr hV
            simp [m, D', m₁, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two]
            rw [pd_pd_comp_Φ_r_other_θ_b hV ha0b]
            field_simp [ne_of_gt (hr b)]
            <;> ring
          refine ⟨m, D', 2 * |(β b).beta|, by positivity, ?_, ?_, ?_⟩
          · intro j t; fin_cases j <;> simp [m]
            · have h := Real.abs_sin_le_one ((β b).beta * t)
              have hβ := abs_nonneg (β b).beta
              nlinarith [mul_le_mul_of_nonneg_left h hβ]
            · have h := Real.abs_cos_le_one ((β b).beta * t)
              have hβ := abs_nonneg (β b).beta
              nlinarith [mul_le_mul_of_nonneg_left h hβ]
          · intro j
            fin_cases j <;> simp [D', MixedAtCone] <;>
              first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
                (right; apply Subtype.ext; rfl)
          · intro U U' y hy hs hU' hU
            have h := eval_flatten_of_polar β b (.rθ a0 b hac) m D' m₁ hpol U U' y hy hs hU' hU
            simpa [m, m₁, Fin.sum_univ_two] using h
        · let a₁ : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
          let a₂ : {a : κ // a ≠ b} := ⟨c, hc⟩
          have hac'' : a₁ ≠ a₂ := by
            intro h
            exact hac (congrArg Subtype.val h)
          let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
          let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
            ![.rθ a₁ a₂ hac'', .rθ a₁ a₂ hac'', .rθ a₁ a₂ hac'']
          let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
          have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
              (c₀ : PolarPoint κ ι), (∀ a, 0 < c₀ (.r a)) →
              ContDiffAt ℝ 2 V (polarFlattenMap β b c₀) →
              (D2Op.rθ (β := β) a0 c hac).apply
                  (fun c' => V (polarFlattenMap β b c')) c₀ =
                (∑ j, m j (c₀ (.θ b)) * (D' j).apply V (polarFlattenMap β b c₀)) +
                (c₀ (.r b))⁻¹ * ∑ i, m₁ i (c₀ (.θ b)) *
                  pd (.s (Sum.inr i)) V (polarFlattenMap β b c₀) := by
            intro V c₀ hr hV
            simpa [m, D', m₁, a₁, a₂, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
              (congrArg (fun x : ℝ => (c₀ (.r c))⁻¹ * x)
                (pd_pd_comp_Φ_r_θ_other (β := β) (b := b) hV ha0b hc))
          refine ⟨m, D', 1, by norm_num, ?_, ?_, ?_⟩
          · intro j t; fin_cases j <;> simp [m]
          · intro j
            fin_cases j <;> simp [D', MixedAtCone] <;>
              first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
                (right; apply Subtype.ext; rfl)
          · intro U U' y hy hs hU' hU
            have h := eval_flatten_of_polar β b (.rθ a0 c hac) m D' m₁ hpol U U' y hy hs hU' hU
            simpa [m, m₁, Fin.sum_univ_two] using h
      · by_cases hc : c = a0
        · subst c
          by_cases ha_b : a = b
          · subst a
            let a₁ : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
            let m : Fin 3 → ℝ → ℝ :=
              ![fun t => Real.cos ((β b).beta * t),
                fun t => Real.sin ((β b).beta * t), fun _ => 0]
            let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
              ![.θs a₁ (Sum.inr (0 : Fin 2)), .θs a₁ (Sum.inr (1 : Fin 2)),
                .θs a₁ (Sum.inr (0 : Fin 2))]
            let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
            have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
                (c₀ : PolarPoint κ ι), (∀ a, 0 < c₀ (.r a)) →
                ContDiffAt ℝ 2 V (polarFlattenMap β b c₀) →
                (D2Op.rθ (β := β) b a0 (Ne.symm ha0b)).apply
                    (fun c' => V (polarFlattenMap β b c')) c₀ =
                  (∑ j, m j (c₀ (.θ b)) * (D' j).apply V (polarFlattenMap β b c₀)) +
                  (c₀ (.r b))⁻¹ * ∑ i, m₁ i (c₀ (.θ b)) *
                    pd (.s (Sum.inr i)) V (polarFlattenMap β b c₀) := by
              intro V c₀ hr hV
              simp [m, D', m₁, a₁, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two]
              rw [pd_pd_comp_Φ_r_b_θ_other hV ha0b]
              ring
            refine ⟨m, D', 1, by norm_num, ?_, ?_, ?_⟩
            · intro j t; fin_cases j <;> simp [m]
              · exact Real.abs_cos_le_one _
              · exact Real.abs_sin_le_one _
            · intro j
              fin_cases j <;> simp [D', MixedAtCone] <;>
                first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
                  (right; apply Subtype.ext; rfl)
            · intro U U' y hy hs hU' hU
              have h := eval_flatten_of_polar β b (.rθ b a0 (Ne.symm ha0b)) m D' m₁ hpol
                U U' y hy hs hU' hU
              simpa [m, m₁, Fin.sum_univ_two] using h
          · let a₁ : {a : κ // a ≠ b} := ⟨a, ha_b⟩
            let a₂ : {a : κ // a ≠ b} := ⟨a0, ha0b⟩
            have hne : a₁ ≠ a₂ := by
              intro h
              exact ha (congrArg Subtype.val h)
            let m : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]
            let D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2) :=
              ![.rθ a₁ a₂ hne, .rθ a₁ a₂ hne, .rθ a₁ a₂ hne]
            let m₁ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 0]
            have hpol : ∀ (V : PolarPoint {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
                (c₀ : PolarPoint κ ι), (∀ a, 0 < c₀ (.r a)) →
                ContDiffAt ℝ 2 V (polarFlattenMap β b c₀) →
                (D2Op.rθ (β := β) a a0 hac).apply
                    (fun c' => V (polarFlattenMap β b c')) c₀ =
                  (∑ j, m j (c₀ (.θ b)) * (D' j).apply V (polarFlattenMap β b c₀)) +
                  (c₀ (.r b))⁻¹ * ∑ i, m₁ i (c₀ (.θ b)) *
                    pd (.s (Sum.inr i)) V (polarFlattenMap β b c₀) := by
              intro V c₀ hr hV
              simpa [m, D', m₁, a₁, a₂, D2Op.apply, Fin.sum_univ_three, Fin.sum_univ_two] using
                (congrArg (fun x : ℝ => (c₀ (.r a0))⁻¹ * x)
                  (pd_pd_comp_Φ_r_θ_other (β := β) (b := b) hV ha_b ha0b))
            refine ⟨m, D', 1, by norm_num, ?_, ?_, ?_⟩
            · intro j t; fin_cases j <;> simp [m]
            · intro j
              fin_cases j <;> simp [D', MixedAtCone] <;>
                first | rfl | (apply Subtype.ext; rfl) | (left; apply Subtype.ext; rfl) |
                  (right; apply Subtype.ext; rfl)
            · intro U U' y hy hs hU' hU
              have h := eval_flatten_of_polar β b (.rθ a a0 hac) m D' m₁ hpol U U' y hy hs hU' hU
              simpa [m, m₁, Fin.sum_univ_two] using h
        · simp [MixedAtCone, ha, hc] at hD
  | ss i j => simp [MixedAtCone] at hD
  | lap a => simp [MixedAtCone] at hD
  | rrPure a h => simp [MixedAtCone] at hD
  | θθPure a h => simp [MixedAtCone] at hD
  | rθPure a h => simp [MixedAtCone] at hD


/-! ### Uniform flattening data for mixed operators at a fixed stratum factor -/

set_option maxHeartbeats 2000000 in
/-- Uniform version of `eval_flatten_mixed_noFirst`: a single constant `M0` bounds all
angular coefficients for every operator mixed at `a0`. -/
lemma eval_flatten_mixed_noFirst_uniform {β : κ → ConeAngle} (b a0 : κ) (ha0b : a0 ≠ b) :
    ∃ (m : D2Op β ι → Fin 3 → ℝ → ℝ)
      (D' : D2Op β ι → Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2))
      (M0 : ℝ), 0 ≤ M0 ∧
      (∀ D j t, |m D j t| ≤ M0) ∧
      (∀ D (hD : MixedAtCone a0 D) (j : Fin 3),
        MixedAtCone (⟨a0, ha0b⟩ : {a : κ // a ≠ b}) (D' D j)) ∧
      ∀ (D : D2Op β ι) (hD : MixedAtCone a0 D)
        (U : RealConeModel κ ι → ℝ)
        (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
        (y : RealConeModel κ ι), y ∈ regularModel κ ι → y.cone b ∈ Complex.slitPlane →
        ContDiffAt ℝ 2 U' (flatten β b y) →
        U =ᶠ[𝓝 y] (fun z => U' (flatten β b z)) →
        D.eval U y = ∑ j : Fin 3, m D j (y.cone b).arg *
          (D' D j).eval U' (flatten β b y) := by
  classical
  have h_exists : ∀ D : D2Op β ι,
      ∃ (m : Fin 3 → ℝ → ℝ)
        (D' : Fin 3 → D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2)) (M : ℝ),
        0 ≤ M ∧ (∀ j t, |m j t| ≤ M) ∧
        (MixedAtCone a0 D →
          (∀ j, MixedAtCone (⟨a0, ha0b⟩ : {a : κ // a ≠ b}) (D' j)) ∧
          ∀ (U : RealConeModel κ ι → ℝ)
            (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
            (y : RealConeModel κ ι), y ∈ regularModel κ ι → y.cone b ∈ Complex.slitPlane →
            ContDiffAt ℝ 2 U' (flatten β b y) →
            U =ᶠ[𝓝 y] (fun z => U' (flatten β b z)) →
            D.eval U y = ∑ j : Fin 3, m j (y.cone b).arg *
              (D' j).eval U' (flatten β b y)) := by
    intro D
    by_cases hD : MixedAtCone a0 D
    · obtain ⟨m, D', M, hM0, hmb, hD', heval⟩ :=
        eval_flatten_mixed_noFirst b a0 ha0b D hD
      exact ⟨m, D', M, hM0, hmb, fun _ => ⟨hD', heval⟩⟩
    · refine ⟨fun _ _ => 0, fun _ => .lap (β := fun a : {a : κ // a ≠ b} => β a.1)
        (ι := ι ⊕ Fin 2) ⟨a0, ha0b⟩, 0, le_rfl, ?_, fun h => absurd h hD⟩
      intro j t
      simp
  choose m D' M hrest using h_exists
  letI : Fintype (D2Op β ι) := Fintype.ofFinite (D2Op β ι)
  let M0 : ℝ := ∑ D : D2Op β ι, max (M D) 0
  have hM00 : 0 ≤ M0 := Finset.sum_nonneg fun D _ => le_max_right _ _
  have hMle : ∀ D : D2Op β ι, M D ≤ M0 := by
    intro D
    exact (le_max_left _ _).trans
      (Finset.single_le_sum (f := fun D => max (M D) 0)
        (fun D _ => le_max_right _ _) (Finset.mem_univ D))
  refine ⟨m, D', M0, hM00, ?_, ?_, ?_⟩
  · intro D j t
    exact ((hrest D).2.1 j t).trans (hMle D)
  · intro D hD j
    exact ((hrest D).2.2 hD).1 j
  · intro D hD U U' y hy hs hU' hU
    exact ((hrest D).2.2 hD).2 U U' y hy hs hU' hU


/-! ### Harmonic mixed zero-bound on a partial stratum: one flattening step -/

set_option maxHeartbeats 4000000 in
/-- One induction step of the partial-strata harmonic zero bound.  The point `p` has
positive real cone coordinate in the regular factor `b`; `a0 ≠ b` is a stratum factor.
The hypothesis `hIH` is the same bound in the reduced model after flattening `b`. -/
theorem harmonic_mixed_step_aligned [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d)
    (a0 b : κ) (ha0b : a0 ≠ b)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {μ C_IH : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    (hCIH0 : 0 ≤ C_IH)
    (hIH : ∀ (p' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) (R' : ℝ), 0 < R' →
      (∀ c, p'.cone c ≠ 0 → 2 * R' ≤ ‖p'.cone c‖) →
      p'.cone (⟨a0, ha0b⟩ : {a : κ // a ≠ b}) = 0 →
      ∀ (h' : L2Pair volume (Metric.ball (coordIso e' p') R'))
        (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ),
        (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution 0 h' →
        IsRep e' h' U' →
        ∀ D' : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2),
          MixedAtCone (⟨a0, ha0b⟩ : {a : κ // a ≠ b}) D' →
          ∀ y' ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2),
            0 < ‖y' - p'‖ → ‖y' - p'‖ < R' / 4 →
            |D'.eval U' y'| ≤
              C_IH * (‖y' - p'‖ / R') ^ μ * R'⁻¹ ^ 2 *
                √(scaledNormSq h'.fst (Metric.ball (coordIso e' p') R') R')) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : RealConeModel κ ι) (R t : ℝ), 0 < R → 0 < t →
        p.cone b = (t : ℂ) → 2 * R ≤ t →
        (∀ c, p.cone c ≠ 0 → 2 * R ≤ ‖p.cone c‖) →
        p.cone a0 = 0 →
        ∀ (h : L2Pair volume (Metric.ball (coordIso e p) R))
          (U : RealConeModel κ ι → ℝ),
          (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
          ∀ D : D2Op β ι, MixedAtCone a0 D →
          ∀ y ∈ regularModel κ ι, 0 < ‖y - p‖ → ‖y - p‖ < R / 4 →
            |D.eval U y| ≤
              C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
                √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
  classical
  -- data and constants
  obtain ⟨m, D', M0, hM00, hmb, hDmix, hformula⟩ :=
    eval_flatten_mixed_noFirst_uniform (β := β) (ι := ι) b a0 ha0b
  obtain ⟨CH_raw, hH⟩ := harmonic_bound hd β hβ e
  let CH : ℝ := |CH_raw|
  have hCH0 : 0 ≤ CH := abs_nonneg _
  obtain ⟨c0, hc0pos, hflat⟩ := flatten_ball (κ := κ) (ι := ι) β b (hβ b).le
  let cfl : ℝ := min c0 (1 / 2)
  have hcflpos : 0 < cfl := lt_min hc0pos (by norm_num)
  have hcfl_le_c0 : cfl ≤ c0 := min_le_left _ _
  have hcfl_le_half : cfl ≤ 1 / 2 := min_le_right _ _
  have hcfl_le_one : cfl ≤ 1 := hcfl_le_half.trans (by norm_num)
  let η : ℝ := cfl / 8
  have hηpos : 0 < η := by dsimp [η]; positivity
  -- far-field constant (the crude harmonic pointwise bound on a small ball at `y`)
  let Cfar : ℝ := CH * 16 * (4 : ℝ) ^ d * (η⁻¹) ^ (d + 2) * η ^ (-μ)
  have hCfar0 : 0 ≤ Cfar := by
    dsimp [Cfar]
    positivity
  -- near-field constant (the induction hypothesis in the flattened model)
  let Ksc : ℝ := Real.sqrt ((β b).beta * (cfl⁻¹) ^ d)
  have hKsc0 : 0 ≤ Ksc := Real.sqrt_nonneg _
  let Cnear : ℝ := 3 * M0 * C_IH * (cfl⁻¹) ^ (2 + μ) * Ksc
  have hCnear0 : 0 ≤ Cnear := by
    dsimp [Cnear]
    positivity
  refine ⟨Cfar + Cnear, add_nonneg hCfar0 hCnear0, ?_⟩
  intro p R t hR ht hpcone hRt hRrad hpcone0 h U hh hU D hD y hyreg hypos hyR
  set δ : ℝ := ‖y - p‖ with hδdef
  have hδpos : 0 < δ := hypos
  -- positive real part of y_b and p_b
  have hp_re : 0 < (p.cone b).re := by
    rw [hpcone]
    simpa using ht
  have hy_re : 0 < (y.cone b).re := by
    have hcone_le : ‖y.cone b - p.cone b‖ ≤ ‖y - p‖ := by
      have hsq := cone_norm_sq_le (y - p) b
      rw [cone_sub] at hsq
      have hroot := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hroot
    have hRb : R ≤ t / 2 := by linarith
    have hdist : ‖y.cone b - (t : ℂ)‖ < t / 2 := by
      rw [hpcone] at hcone_le
      exact lt_of_le_of_lt hcone_le (by nlinarith [hyR, hRb])
    have habs := Complex.abs_re_le_norm (y.cone b - (t : ℂ))
    have h1 : |(y.cone b).re - t| < t / 2 := by
      have hsub : (y.cone b - (t : ℂ)).re = (y.cone b).re - t := by simp
      rw [← hsub]
      exact lt_of_le_of_lt habs hdist
    linarith [(abs_lt.mp h1).1]
  have hy_ball : y ∈ Metric.ball p R := by
    rw [Metric.mem_ball, dist_eq_norm]
    nlinarith
  have hRb : R ≤ t / 2 := by linarith
  obtain ⟨hslitLip, himage⟩ := hflat p t R ht hpcone hR hRb
  have hyslit : y.cone b ∈ Complex.slitPlane := (hslitLip y hy_ball).1
  set NR : ℝ := √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) with hNRdef
  have hNR0 : 0 ≤ NR := Real.sqrt_nonneg _
  have hscR_nonneg : 0 ≤ scaledNormSq h.fst (Metric.ball (coordIso e p) R) R := by
    rw [scaledNormSq]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hR.le d))
      (integral_nonneg fun z => sq_nonneg _)
  have hNRsq : NR ^ 2 = scaledNormSq h.fst (Metric.ball (coordIso e p) R) R := by
    rw [hNRdef, Real.sq_sqrt hscR_nonneg]
  -- split: `y` away from `p` at scale `η R`, or near enough to flatten.
  by_cases hfar : η * R ≤ δ
  · -- ===== far case: use harmonic_bound on the ball of radius δ/4 at y =====
    have hδle : δ ≤ R / 4 := hyR.le
    set r : ℝ := δ / 4 with hrdef
    have hrpos : 0 < r := by rw [hrdef]; positivity
    have hsub_y : Metric.ball (coordIso e y) r ⊆ Metric.ball (coordIso e p) R := by
      refine m8v_ball_subset_coord (e := e) (x := y) (y := p) (r := r) (R := R) ?_
      rw [dist_eq_norm, ← hδdef, hrdef]
      nlinarith
    let h_y : L2Pair volume (Metric.ball (coordIso e y) r) :=
      L2Pair.restrict hsub_y h
    have hweak_y : (coneCoeff β e).IsWeakSolution 0 h_y := by
      have hres := hh.restrict hsub_y
      rw [map_zero] at hres
      simpa [h_y] using hres
    have hrep_y : IsRep e h_y U := swarm_IsRep_restrict hsub_y hU
    obtain ⟨-, -, hDy⟩ := hH y r h_y U hyreg hrpos hweak_y hrep_y
    have hDy' := hDy D
    have hsc_eq : scaledNormSq h_y.fst (Metric.ball (coordIso e y) r) r =
        scaledNormSq h.fst (Metric.ball (coordIso e y) r) r := by
      simpa only [L2Pair.restrict_fst, h_y] using m5_scaledNormSq_restrict_fst hsub_y h r
    have hintR : IntegrableOn (fun z => (h.fst : 𝔼 → ℝ) z ^ 2)
        (Metric.ball (coordIso e p) R) volume := by
      have hmem : MemLp (h.fst : 𝔼 → ℝ) 2 (volume.restrict (Metric.ball (coordIso e p) R)) :=
        Lp.memLp h.fst
      exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    have hsc_cmp : scaledNormSq h.fst (Metric.ball (coordIso e y) r) r ≤
        (R / r) ^ d * scaledNormSq h.fst (Metric.ball (coordIso e p) R) R :=
      scaledNormSq_ball_le_of_subset (f := (h.fst : 𝔼 → ℝ)) hrpos hR hsub_y hintR
    have hz1 : 1 ≤ R / r := by
      rw [hrdef, le_div_iff₀ (by positivity : (0 : ℝ) < δ / 4)]
      nlinarith [hδpos, hδle, show δ < R by nlinarith]
    have hsqrt_compare : √(scaledNormSq h_y.fst (Metric.ball (coordIso e y) r) r) ≤
        (R / r) ^ d * NR := by
      rw [hsc_eq]
      have h1 := Real.sqrt_le_sqrt hsc_cmp
      have hsqrt_mul : √((R / r) ^ d * scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) =
          √((R / r) ^ d) * NR := by
        rw [Real.sqrt_mul (by positivity)]
      rw [hsqrt_mul] at h1
      have hsqrt_le_pow : √((R / r) ^ d) ≤ (R / r) ^ d := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (R / r) d,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ R / r)]
        exact Real.rpow_le_rpow_of_exponent_le hz1 (by
          have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          push_cast
          nlinarith)
      have hmul := mul_le_mul_of_nonneg_right hsqrt_le_pow hNR0
      exact h1.trans (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul)
    -- bounds in terms of `Cfar`
    let q : ℝ := δ / R
    have hqpos : 0 < q := by dsimp [q]; positivity
    have hq_ge : η ≤ q := by
      dsimp [q]
      rw [le_div_iff₀ hR]
      simpa [mul_comm] using hfar
    have hfar_raw : |D.eval U y| ≤
        CH * 16 * δ⁻¹ ^ 2 * (R / r) ^ d * NR := by
      have hc := hDy'
      have hc' : |D.eval U y| ≤ CH * r⁻¹ ^ 2 *
          √(scaledNormSq h_y.fst (Metric.ball (coordIso e y) r) r) := by
        refine hc.trans ?_
        have hle : CH_raw * r⁻¹ ^ 2 ≤ CH * r⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self CH_raw) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
      have hr_inv : r⁻¹ ^ 2 = 16 * δ⁻¹ ^ 2 := by
        rw [hrdef]
        field_simp [hδpos.ne']
        ring
      rw [hr_inv] at hc'
      calc |D.eval U y| ≤ CH * (16 * δ⁻¹ ^ 2) *
            √(scaledNormSq h_y.fst (Metric.ball (coordIso e y) r) r) := by
            simpa [mul_assoc] using hc'
        _ ≤ CH * (16 * δ⁻¹ ^ 2) * ((R / r) ^ d * NR) :=
            mul_le_mul_of_nonneg_left hsqrt_compare (by positivity)
        _ = CH * 16 * δ⁻¹ ^ 2 * (R / r) ^ d * NR := by ring
    have hfar_bound : |D.eval U y| ≤
        Cfar * (δ / R) ^ μ * R⁻¹ ^ 2 * NR := by
      change |D.eval U y| ≤ Cfar * q ^ μ * R⁻¹ ^ 2 * NR
      have hz_eq : δ⁻¹ ^ 2 * (R / r) ^ d =
          R⁻¹ ^ 2 * (4 : ℝ) ^ d * (q⁻¹) ^ (d + 2) := by
        have hRr : R / r = 4 * q⁻¹ := by
          dsimp [q, r]
          field_simp [hδpos.ne', hR.ne']
        have hδeq : δ = q * R := by
          dsimp [q]
          field_simp [hR.ne']
        have hδinv : δ⁻¹ = q⁻¹ * R⁻¹ := by
          rw [hδeq, mul_inv]
        rw [hRr, mul_pow, hδinv, mul_pow, pow_add]
        ring
      have hpow_neg : (q⁻¹) ^ (d + 2) ≤
          (η⁻¹) ^ (d + 2) * η ^ (-μ) * q ^ μ := by
        have hinv_le : q⁻¹ ≤ η⁻¹ := inv_anti₀ hηpos hq_ge
        have hp1 : (q⁻¹) ^ (d + 2) ≤ (η⁻¹) ^ (d + 2) :=
          pow_le_pow_left₀ (inv_nonneg.mpr hqpos.le) hinv_le (d + 2)
        have hbase1 : 1 ≤ η⁻¹ * q := by
          calc (1 : ℝ) = η⁻¹ * η := by field_simp [hηpos.ne']
            _ ≤ η⁻¹ * q := mul_le_mul_of_nonneg_left hq_ge (inv_nonneg.mpr hηpos.le)
        have hprod1 : 1 ≤ η ^ (-μ) * q ^ μ := by
          have hmul : (η⁻¹ * q) ^ μ = η ^ (-μ) * q ^ μ := by
            rw [Real.mul_rpow (inv_nonneg.mpr hηpos.le) hqpos.le]
            rw [Real.rpow_neg_eq_inv_rpow]
          rw [← hmul]
          exact Real.one_le_rpow hbase1 hμ0.le
        have hA0 : 0 ≤ (η⁻¹) ^ (d + 2) := by positivity
        have hprod : (η⁻¹) ^ (d + 2) ≤
            (η⁻¹) ^ (d + 2) * (η ^ (-μ) * q ^ μ) :=
          le_mul_of_one_le_right hA0 hprod1
        refine hp1.trans (hprod.trans ?_)
        ring_nf
        exact le_rfl
      have hterm : CH * 16 * δ⁻¹ ^ 2 * (R / r) ^ d * NR ≤
          CH * 16 * (R⁻¹ ^ 2 * (4 : ℝ) ^ d *
            ((η⁻¹) ^ (d + 2) * η ^ (-μ) * q ^ μ)) * NR := by
        have h1 : δ⁻¹ ^ 2 * (R / r) ^ d ≤
            R⁻¹ ^ 2 * (4 : ℝ) ^ d *
              ((η⁻¹) ^ (d + 2) * η ^ (-μ) * q ^ μ) := by
          rw [hz_eq]
          have hcoef0 : 0 ≤ R⁻¹ ^ 2 * (4 : ℝ) ^ d := by positivity
          exact mul_le_mul_of_nonneg_left hpow_neg hcoef0
        have htmp := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ CH * 16)
        have htmp2 := mul_le_mul_of_nonneg_right htmp hNR0
        calc CH * 16 * δ⁻¹ ^ 2 * (R / r) ^ d * NR
            = (CH * 16) * (δ⁻¹ ^ 2 * (R / r) ^ d) * NR := by ring
          _ ≤ (CH * 16) * (R⁻¹ ^ 2 * (4 : ℝ) ^ d *
                ((η⁻¹) ^ (d + 2) * η ^ (-μ) * q ^ μ)) * NR := htmp2
          _ = CH * 16 * (R⁻¹ ^ 2 * (4 : ℝ) ^ d *
                ((η⁻¹) ^ (d + 2) * η ^ (-μ) * q ^ μ)) * NR := by ring
      refine hfar_raw.trans (le_trans hterm ?_)
      have hCeq : Cfar * q ^ μ * R⁻¹ ^ 2 * NR =
          CH * 16 * (R⁻¹ ^ 2 * (4 : ℝ) ^ d *
            ((η⁻¹) ^ (d + 2) * η ^ (-μ) * q ^ μ)) * NR := by
        dsimp [Cfar]
        ring
      rw [← hCeq]
    have hmono : Cfar * q ^ μ * R⁻¹ ^ 2 * NR ≤ (Cfar + Cnear) * q ^ μ * R⁻¹ ^ 2 * NR := by
      have hqμ0 : 0 ≤ q ^ μ := Real.rpow_nonneg hqpos.le μ
      have hRinv0 : 0 ≤ R⁻¹ ^ 2 := by positivity
      gcongr
      linarith [hCnear0]
    exact hfar_bound.trans (by simpa [q] using hmono)
  · -- ===== near case: flatten b and apply the induction hypothesis =====
    have hnear_lt : δ < cfl * R / 8 := by
      dsimp [η] at hfar
      linarith
    let p' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := flatten β b p
    let y' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := flatten β b y
    let R' : ℝ := cfl * R
    have hR'pos : 0 < R' := mul_pos hcflpos hR
    have hdelta'le : ‖y' - p'‖ ≤ δ := by
      simpa [p', y', δ] using (hslitLip y hy_ball).2
    have hdelta'pos : 0 < ‖y' - p'‖ := by
      have hge := flatten_lipschitz_ge β b (hβ b).le hy_re hp_re
      have hpos : 0 < (β b).beta * δ := mul_pos (β b).pos hδpos
      have hle : (β b).beta * δ ≤ ‖y' - p'‖ := by
        simpa [p', y', δ] using hge
      linarith
    have hdelta'lt : ‖y' - p'‖ < R' / 4 := by
      have h1 : ‖y' - p'‖ ≤ δ := hdelta'le
      have h2 : δ < R' / 8 := by dsimp [R']; nlinarith
      nlinarith
    -- the image ball is inside the flattened image
    have hflat_sub : Metric.ball (coordIso e' p') R' ⊆
        flatMapE β b e e' '' Metric.ball (coordIso e p) R := by
      intro z hz
      have hz' : ‖(coordIso e').symm z - p'‖ < R' := by
        have hdist : ‖(coordIso e').symm z - p'‖ = ‖z - coordIso e' p'‖ := by
          rw [show (coordIso e').symm z - p' = (coordIso e').symm (z - coordIso e' p') by
            simp [map_sub]]
          exact (coordIso e').symm.norm_map (z - coordIso e' p')
        rw [hdist]
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hzball : (coordIso e').symm z ∈ Metric.ball p' (cfl * R) := by
        simpa [p', R', Metric.mem_ball, dist_eq_norm] using hz'
      have hzball0 : (coordIso e').symm z ∈ Metric.ball (flatten β b p) (c0 * R) := by
        refine Metric.ball_subset_ball ?_ hzball
        exact mul_le_mul_of_nonneg_right hcfl_le_c0 hR.le
      obtain ⟨w, hw, hwz⟩ := himage hzball0
      refine ⟨coordIso e w, ?_, ?_⟩
      · have hwnorm : ‖w - p‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        rw [Metric.mem_ball, dist_eq_norm]
        have h := (coordIso e).norm_map (w - p)
        rw [map_sub] at h
        rw [h]
        exact hwnorm
      · simp only [flatMapE]
        rw [LinearIsometryEquiv.symm_apply_apply, hwz]
        exact (coordIso e').apply_symm_apply z
    have hΩ : IsOpen (Metric.ball (coordIso e p) R) := Metric.isOpen_ball
    have hs : ∀ x ∈ Metric.ball (coordIso e p) R,
        ((coordIso e).symm x).cone b ∈ Complex.slitPlane := by
      intro x hx
      have hxball : (coordIso e).symm x ∈ Metric.ball p R := by
        rw [← swarm_preimage_ball_coordIso e p R, mem_preimage,
          LinearIsometryEquiv.apply_symm_apply]
        exact hx
      exact (hslitLip _ hxball).1
    obtain ⟨hTopen, hTinj, F', h', hweakF', haeF, haev, hnormF, hnormv⟩ :=
      flatten_transport β b (hβ b).le e e' hΩ hs hh (flatMapE β b e e') (fun x => rfl)
    have hF'0 : F' = 0 := by
      have h0 : ‖F'‖ = 0 := by
        have hsq : ‖F'‖ ^ 2 = 0 := by simpa using hnormF
        nlinarith [norm_nonneg F']
      exact norm_eq_zero.mp h0
    have hweak0 : (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution 0 h' := by
      simpa [hF'0] using hweakF'
    let hball : L2Pair volume (Metric.ball (coordIso e' p') R') :=
      L2Pair.restrict hflat_sub h'
    have hballWeak : (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution 0 hball := by
      have hres := hweak0.restrict hflat_sub
      rw [map_zero] at hres
      simpa [hball] using hres
    let U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ :=
      fun z => U (unflatten β b z)
    have hballRep : IsRep e' hball U' :=
      isRep_flatten_restrict (β := β) (e := e) (b := b) (e' := e') (hβ b).le hΩ hs hU
        haev hTopen.measurableSet hflat_sub
    have hp'cone0 : p'.cone (⟨a0, ha0b⟩ : {a : κ // a ≠ b}) = 0 := by
      rw [show p' = flatten β b p from rfl, flatten_cone]
      exact hpcone0
    have hRrad' : ∀ c : {a : κ // a ≠ b}, p'.cone c ≠ 0 → 2 * R' ≤ ‖p'.cone c‖ := by
      intro c hc
      rw [show p' = flatten β b p from rfl, flatten_cone] at hc ⊢
      have h2 := hRrad c.1 hc
      have hR'le : R' ≤ R := by
        dsimp [R']
        calc cfl * R ≤ 1 * R := mul_le_mul_of_nonneg_right hcfl_le_one hR.le
          _ = R := one_mul R
      nlinarith
    have hy'reg : y' ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) :=
      swarm_flatten_mem_regularModel hyreg
    -- `y'` is in the ball where the induction hypothesis applies
    have hy'ball : y' ∈ Metric.ball p' R' := by
      rw [Metric.mem_ball, dist_eq_norm]
      have := hdelta'le
      have h2 : δ < R' / 8 := by dsimp [R']; nlinarith
      linarith
    -- bound the reduced `L²` norm
    have hintR : IntegrableOn (fun z => (h.fst : 𝔼 → ℝ) z ^ 2)
        (Metric.ball (coordIso e p) R) volume := by
      have hmem : MemLp (h.fst : 𝔼 → ℝ) 2 (volume.restrict (Metric.ball (coordIso e p) R)) :=
        Lp.memLp h.fst
      exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    have hnorm_h : ‖h.fst‖ ^ 2 = R ^ d * scaledNormSq h.fst (Metric.ball (coordIso e p) R) R := by
      have hsh := scaledNormSq_eq_norm_sq (d := d) (B := Metric.ball (coordIso e p) R) (ρ := R)
        (f := h.fst)
      rw [hsh]
      field_simp [pow_ne_zero d hR.ne']
    have hnorm_hball : ‖hball.fst‖ ^ 2 ≤ (β b).beta * ‖h.fst‖ ^ 2 := by
      rw [show hball.fst = restrictLp hflat_sub h'.fst from L2Pair.restrict_fst hflat_sub h']
      calc ‖restrictLp hflat_sub h'.fst‖ ^ 2 ≤ ‖h'.fst‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_restrictLp_le hflat_sub h'.fst) 2
        _ = (β b).beta * ‖h.fst‖ ^ 2 := hnormv
    have hsc_hball : scaledNormSq hball.fst (Metric.ball (coordIso e' p') R') R' ≤
        ((β b).beta * (cfl⁻¹) ^ d) * scaledNormSq h.fst (Metric.ball (coordIso e p) R) R := by
      rw [scaledNormSq_eq_norm_sq]
      have hstep := mul_le_mul_of_nonneg_left hnorm_hball (inv_nonneg.mpr (pow_nonneg hR'pos.le d))
      -- transform powers
      have hR'd : (R' ^ d)⁻¹ = (cfl ^ d)⁻¹ * (R ^ d)⁻¹ := by
        dsimp [R']
        rw [mul_pow, mul_inv]
      calc (R' ^ d)⁻¹ * ‖hball.fst‖ ^ 2
          ≤ (R' ^ d)⁻¹ * ((β b).beta * ‖h.fst‖ ^ 2) := hstep
        _ = (R' ^ d)⁻¹ * ((β b).beta * (R ^ d * scaledNormSq h.fst (Metric.ball (coordIso e p) R) R)) := by
            rw [hnorm_h]
        _ = ((β b).beta * (cfl⁻¹) ^ d) * scaledNormSq h.fst (Metric.ball (coordIso e p) R) R := by
            rw [hR'd]
            have hcne : cfl ≠ 0 := hcflpos.ne'
            have hRne : R ≠ 0 := hR.ne'
            have hpowc : (cfl ^ d)⁻¹ = cfl⁻¹ ^ d := by rw [inv_pow]
            rw [hpowc]
            have hpowR : (R ^ d)⁻¹ * R ^ d = 1 := inv_mul_cancel₀ (pow_ne_zero d hRne)
            field_simp [pow_ne_zero d hRne]
    have hsqrt_hball : √(scaledNormSq hball.fst (Metric.ball (coordIso e' p') R') R') ≤
        Ksc * NR := by
      have h1 := Real.sqrt_le_sqrt hsc_hball
      have hmul : √(((β b).beta * (cfl⁻¹) ^ d) *
          scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) =
          Ksc * NR := by
        have hfac0 : 0 ≤ (β b).beta * (cfl⁻¹) ^ d :=
          mul_nonneg (β b).pos.le (pow_nonneg (inv_nonneg.mpr hcflpos.le) d)
        rw [Real.sqrt_mul hfac0]
      rw [hmul] at h1
      exact h1
    -- apply the induction hypothesis to each reduced operator
    have hprob : ∀ j : Fin 3, |(D' D j).eval U' y'| ≤
        (C_IH * (cfl⁻¹) ^ (2 + μ) * Ksc) * (δ / R) ^ μ * R⁻¹ ^ 2 * NR := by
      intro j
      have hres := hIH p' R' hR'pos hRrad' hp'cone0 hball U' hballWeak hballRep
        (D' D j) (hDmix D hD j) y' hy'reg hdelta'pos hdelta'lt
      have hδ'R' : (‖y' - p'‖ / R') ^ μ ≤ (cfl⁻¹) ^ μ * (δ / R) ^ μ := by
        have hratio : ‖y' - p'‖ / R' ≤ cfl⁻¹ * (δ / R) := by
          have h1 : ‖y' - p'‖ ≤ δ := hdelta'le
          have h2 : (R')⁻¹ = cfl⁻¹ * R⁻¹ := by
            dsimp [R']
            rw [mul_inv]
          calc ‖y' - p'‖ / R' = ‖y' - p'‖ * R'⁻¹ := by rw [div_eq_mul_inv]
            _ ≤ δ * R'⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hR'pos.le)
            _ = δ * ((cfl⁻¹) * R⁻¹) := by rw [h2]
            _ = cfl⁻¹ * (δ / R) := by rw [div_eq_mul_inv]; ring
        have hpow := Real.rpow_le_rpow (by positivity) hratio hμ0.le
        rw [Real.mul_rpow (by positivity : 0 ≤ cfl⁻¹) (div_nonneg hδpos.le hR.le)] at hpow
        exact hpow
      have hR'inv : R'⁻¹ ^ 2 = cfl⁻¹ ^ 2 * R⁻¹ ^ 2 := by
        dsimp [R']
        rw [mul_inv, mul_pow]
      have hp : (cfl⁻¹) ^ μ * ((cfl⁻¹) ^ 2) = (cfl⁻¹) ^ (2 + μ) := by
        rw [← Real.rpow_natCast (cfl⁻¹) 2, ← Real.rpow_add (by positivity : 0 < cfl⁻¹)]
        congr 1
        push_cast
        ring
      have hstep : C_IH * (‖y' - p'‖ / R') ^ μ * R'⁻¹ ^ 2 *
            √(scaledNormSq hball.fst (Metric.ball (coordIso e' p') R') R') ≤
          C_IH * (cfl⁻¹) ^ (2 + μ) * Ksc * (δ / R) ^ μ * R⁻¹ ^ 2 * NR := by
        have h1 : C_IH * (‖y' - p'‖ / R') ^ μ ≤
            C_IH * ((cfl⁻¹) ^ μ * (δ / R) ^ μ) :=
          mul_le_mul_of_nonneg_left hδ'R' hCIH0
        have hleft : C_IH * (‖y' - p'‖ / R') ^ μ * R'⁻¹ ^ 2 ≤
            C_IH * ((cfl⁻¹) ^ μ * (δ / R) ^ μ) * R'⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        have hprod : C_IH * (‖y' - p'‖ / R') ^ μ * R'⁻¹ ^ 2 *
              √(scaledNormSq hball.fst (Metric.ball (coordIso e' p') R') R') ≤
            C_IH * ((cfl⁻¹) ^ μ * (δ / R) ^ μ) * R'⁻¹ ^ 2 * (Ksc * NR) := by
          simpa [mul_assoc] using mul_le_mul hleft hsqrt_hball (Real.sqrt_nonneg _) (by positivity)
        refine hprod.trans_eq ?_
        rw [hR'inv]
        have hring : C_IH * ((cfl⁻¹) ^ μ * (δ / R) ^ μ) * (cfl⁻¹ ^ 2 * R⁻¹ ^ 2) *
            (Ksc * NR) =
            C_IH * ((cfl⁻¹) ^ μ * (cfl⁻¹) ^ 2) * Ksc * (δ / R) ^ μ * R⁻¹ ^ 2 * NR := by ring
        rw [hring, hp]
      exact hres.trans hstep
    -- evaluate `D` via the flattening formula
    have hU'at : ContDiffAt ℝ 2 U' y' := by
      have hopen' : IsOpen (coordIso e' ⁻¹' Metric.ball (coordIso e' p') R' ∩
          regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :=
        (Metric.isOpen_ball.preimage (coordIso e').continuous).inter isOpen_regularModel
      have hy'mem : y' ∈ coordIso e' ⁻¹' Metric.ball (coordIso e' p') R' ∩
          regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := ⟨by
            simpa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, p', y'] using hy'ball, hy'reg⟩
      exact hballRep.contDiffOn.contDiffAt (hopen'.mem_nhds hy'mem)
    have hUeq : U =ᶠ[𝓝 y] fun z => U' (flatten β b z) := by
      have hopenSlit : IsOpen {z : RealConeModel κ ι | z.cone b ∈ Complex.slitPlane} :=
        Complex.isOpen_slitPlane.preimage (RealConeModel.continuous_cone b)
      filter_upwards [hopenSlit.mem_nhds hyslit] with z hz
      simp only [U']
      rw [unflatten_flatten β b (hβ b).le hz]
    have hDval := hformula D hD U U' y hyreg hyslit hU'at hUeq
    have hsum_bound : |∑ j : Fin 3, m D j (y.cone b).arg * (D' D j).eval U' y'| ≤
        3 * (M0 * ((C_IH * (cfl⁻¹) ^ (2 + μ) * Ksc) *
          (δ / R) ^ μ * R⁻¹ ^ 2 * NR)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
          |m D j (y.cone b).arg * (D' D j).eval U' y'| ≤
            M0 * ((C_IH * (cfl⁻¹) ^ (2 + μ) * Ksc) *
              (δ / R) ^ μ * R⁻¹ ^ 2 * NR) := by
        intro j _
        rw [abs_mul]
        have hcb : |m D j (y.cone b).arg| ≤ M0 := hmb D j (y.cone b).arg
        have hmul := mul_le_mul hcb (hprob j) (abs_nonneg _) hM00
        simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
    have hD_bound : |D.eval U y| ≤
        Cnear * (δ / R) ^ μ * R⁻¹ ^ 2 * NR := by
      rw [hDval]
      refine hsum_bound.trans ?_
      dsimp [Cnear]
      ring_nf
      exact le_rfl
    have hmono : Cnear * (δ / R) ^ μ * R⁻¹ ^ 2 * NR ≤
        (Cfar + Cnear) * (δ / R) ^ μ * R⁻¹ ^ 2 * NR := by
      have hqμ0 : 0 ≤ (δ / R) ^ μ := Real.rpow_nonneg (div_nonneg hδpos.le hR.le) μ
      have hRinv0 : 0 ≤ R⁻¹ ^ 2 := by positivity
      gcongr
      linarith [hCfar0]
    exact hD_bound.trans hmono


/-! ### Harmonic mixed zero-bound on arbitrary partial strata -/

set_option maxHeartbeats 4000000 in
/-- **Harmonic partial-strata mixed zero bound.**  For a weakly harmonic function on a
ball `B(p,R)`, a mixed operator involving a factor `a0` whose radius vanishes at `p`,
the pointwise decay factor `(‖y-p‖/R)^μ` holds with no constant term, provided the
ball does not meet the singular sets of the other (non-zero) cone factors.  The constant
is uniform in the point `p`, the stratum factor `a0`, the radius `R` and the operator. -/
theorem harmonic_partial_mixed_zeroBound_all [NeZero d] (hd : 2 ≤ d) (n : ℕ) :
    ∀ {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι],
      Fintype.card κ = n → ∀ (β : κ → ConeAngle), (∀ a, (β a).beta < 1) →
      ∀ (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ}, 0 < μ → μ ≤ 1 →
      (∀ a, μ ≤ holderExponentBound (β a).beta) →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (a0 : κ) (p : RealConeModel κ ι) (R : ℝ), 0 < R →
          (∀ b, p.cone b ≠ 0 → 2 * R ≤ ‖p.cone b‖) → p.cone a0 = 0 →
          ∀ (h : L2Pair volume (Metric.ball (coordIso e p) R))
            (U : RealConeModel κ ι → ℝ),
            (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
            ∀ D : D2Op β ι, MixedAtCone a0 D →
            ∀ y ∈ regularModel κ ι, 0 < ‖y - p‖ → ‖y - p‖ < R / 4 →
              |D.eval U y| ≤
                C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
                  √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
  induction n with
  | zero =>
      intro κ ι _ _ _ _ hn β hβ e μ hμ0 hμ1 hμ
      refine ⟨0, le_rfl, ?_⟩
      intro a0
      have hEmpty : IsEmpty κ := Fintype.card_eq_zero_iff.mp hn
      exact isEmptyElim a0
  | succ n ih =>
      intro κ ι _ _ _ _ hn β hβ e μ hμ0 hμ1 hμ
      classical
      -- common vertex constant
      obtain ⟨Ccom, hCcom0, hCcom⟩ :=
        harmonic_commonVertex_mixed_zeroBound hd β hβ e hμ0 hμ1 hμ
      -- induction constants and bounds in all reduced models
      have hreduced : ∀ b : κ,
          ∃ (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
            (C_IH : ℝ), 0 ≤ C_IH ∧
            ∀ (a0' : {a : κ // a ≠ b}) (p' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2))
              (R' : ℝ), 0 < R' →
              (∀ c, p'.cone c ≠ 0 → 2 * R' ≤ ‖p'.cone c‖) → p'.cone a0' = 0 →
              ∀ (h' : L2Pair volume (Metric.ball (coordIso e' p') R'))
                (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ),
                (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution 0 h' →
                IsRep e' h' U' →
                ∀ D' : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2),
                  MixedAtCone a0' D' →
                  ∀ y' ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2),
                    0 < ‖y' - p'‖ → ‖y' - p'‖ < R' / 4 →
                    |D'.eval U' y'| ≤
                      C_IH * (‖y' - p'‖ / R') ^ μ * R'⁻¹ ^ 2 *
                        √(scaledNormSq h'.fst (Metric.ball (coordIso e' p') R') R') := by
        intro b
        let e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d :=
          Classical.choice (swarm_flattenIndexEquiv b e)
        have hcard' : Fintype.card {a : κ // a ≠ b} = n := by
          rw [swarm_card_cone_ne, hn, Nat.add_sub_cancel]
        obtain ⟨C_IH, hC_IH0, hIH⟩ :=
          ih (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2) hcard'
            (fun a : {a : κ // a ≠ b} => β a.1) (fun a => hβ a.1) e' hμ0 hμ1
            (fun a : {a : κ // a ≠ b} => hμ a.1)
        exact ⟨e', C_IH, hC_IH0, hIH⟩
      choose e'_b C_IH_b hrest_b using hreduced
      have hCIH0_b : ∀ b, 0 ≤ C_IH_b b := fun b => (hrest_b b).1
      have hIH_b : ∀ b, ∀ (a0' : {a : κ // a ≠ b})
          (p' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) (R' : ℝ), 0 < R' →
          (∀ c, p'.cone c ≠ 0 → 2 * R' ≤ ‖p'.cone c‖) → p'.cone a0' = 0 →
          ∀ (h' : L2Pair volume (Metric.ball (coordIso (e'_b b) p') R'))
            (U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ),
            (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) (e'_b b)).IsWeakSolution 0 h' →
            IsRep (e'_b b) h' U' →
            ∀ D' : D2Op (fun a : {a : κ // a ≠ b} => β a.1) (ι ⊕ Fin 2),
              MixedAtCone a0' D' →
              ∀ y' ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2),
                0 < ‖y' - p'‖ → ‖y' - p'‖ < R' / 4 →
                |D'.eval U' y'| ≤
                  C_IH_b b * (‖y' - p'‖ / R') ^ μ * R'⁻¹ ^ 2 *
                    √(scaledNormSq h'.fst (Metric.ball (coordIso (e'_b b) p') R') R') :=
        fun b => (hrest_b b).2
      -- aligned step constants for every ordered pair `(a0,b)`
      let stepConst : ∀ (a0 b : κ), a0 ≠ b → ℝ := fun a0 b ha0b =>
        Classical.choose
          (harmonic_mixed_step_aligned hd β hβ e a0 b ha0b (e'_b b) hμ0 hμ1 hμ
            (hCIH0_b b) (hIH_b b ⟨a0, ha0b⟩))
      have hstepConst0 : ∀ (a0 b : κ) (ha0b : a0 ≠ b), 0 ≤ stepConst a0 b ha0b := by
        intro a0 b ha0b
        exact (Classical.choose_spec
          (harmonic_mixed_step_aligned hd β hβ e a0 b ha0b (e'_b b) hμ0 hμ1 hμ
            (hCIH0_b b) (hIH_b b ⟨a0, ha0b⟩))).1
      -- a single constant dominating all pairs
      let Ctab : ℝ := ∑ a0 : κ, ∑ b : κ,
        if h : a0 ≠ b then max (stepConst a0 b h) (0 : ℝ) else (0 : ℝ)
      have hCtab0 : 0 ≤ Ctab := by
        dsimp [Ctab]
        refine Finset.sum_nonneg fun a0 _ => Finset.sum_nonneg fun b _ => ?_
        by_cases h : a0 ≠ b
        · rw [dif_pos h]; exact le_max_right _ _
        · rw [dif_neg h]
      let C : ℝ := Ccom + Ctab
      have hC0 : 0 ≤ C := add_nonneg hCcom0 hCtab0
      refine ⟨C, hC0, ?_⟩
      intro a0 p R hR hRrad hpcone0 h U hh hU D hD y hyreg hypos hyR
      by_cases hcommon : ∀ b, p.cone b = 0
      · -- all cone coordinates vanish at `p`: use the common-vertex theorem
        have hDmix : IsMixedD2 D := mixedAtCone_imp_mixed hD
        have hbound := hCcom p hcommon R hR h U hh hU D hDmix y hyreg hypos hyR
        refine hbound.trans ?_
        have hA0 : 0 ≤ (‖y - p‖ / R) ^ μ :=
          Real.rpow_nonneg (div_nonneg hypos.le hR.le) μ
        have hB0 : 0 ≤ R⁻¹ ^ 2 := by positivity
        have hN0 : 0 ≤ √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) :=
          Real.sqrt_nonneg _
        gcongr
        linarith [hCtab0]
      · -- a non-zero factor `b` exists; rotate it to the positive real axis
        push_neg at hcommon
        obtain ⟨b, hb⟩ := hcommon
        have ha0b : a0 ≠ b := by
          intro h
          apply hb
          rw [← h]
          exact hpcone0
        let t : ℝ := Complex.arg (p.cone b)
        let p0 : RealConeModel κ ι := coneRot (ι := ι) b (-t) p
        let y0 : RealConeModel κ ι := coneRot (ι := ι) b (-t) y
        let L := rotE e b t
        let h0 : L2Pair volume (Metric.ball (coordIso e p0) R) :=
          isoPair L Metric.isOpen_ball.measurableSet (rotE_preimage_ball_center e b t p R) h
        let U0 : RealConeModel κ ι → ℝ := fun z => U (coneRot (ι := ι) b t z)
        have hh0 : (coneCoeff β e).IsWeakSolution 0 h0 := by
          have hrot := cone_isWeakSolution_rot β e b t (Ω := Metric.ball (coordIso e p) R)
            (Ω' := Metric.ball (coordIso e p0) R) Metric.isOpen_ball.measurableSet
            (rotE_preimage_ball_center e b t p R) hh
          simpa [h0, L, p0] using hrot
        have hU0 : IsRep e h0 U0 := by
          simpa [h0, U0, L, p0] using isRep_isoPair_rotE (b := b) (t := t) hU
        have hp0cone_b : p0.cone b = (‖p.cone b‖ : ℂ) := by
          simpa [p0, t] using ConicalKahler.Sobolev.M7.coneRot_neg_arg_cone_m7 b p
        have htpos : 0 < ‖p.cone b‖ := norm_pos_iff.mpr hb
        have hRt : 2 * R ≤ ‖p.cone b‖ := hRrad b hb
        have hcone_norm0 : ∀ c : κ, ‖p0.cone c‖ = ‖p.cone c‖ := by
          intro c
          dsimp [p0]
          rw [coneRot_apply, cone_coneRotₗ]
          split_ifs with hcb
          · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          · rfl
        have hRrad0 : ∀ c : κ, p0.cone c ≠ 0 → 2 * R ≤ ‖p0.cone c‖ := by
          intro c hc
          have hc_orig : p.cone c ≠ 0 := by
            intro hzero
            apply hc
            have hnorm := hcone_norm0 c
            rw [hzero, norm_zero] at hnorm
            exact norm_eq_zero.mp hnorm
          rw [hcone_norm0 c]
          exact hRrad c hc_orig
        have hp0cone0 : p0.cone a0 = 0 := by
          have heq : p0.cone a0 = p.cone a0 := by
            dsimp [p0]
            rw [coneRot_apply, cone_coneRotₗ]
            simp [ha0b]
          rw [heq, hpcone0]
        have hy0reg : y0 ∈ regularModel κ ι :=
          (swarm_regularModel_coneRot_iff b (-t) y).mpr hyreg
        have hdist0 : ‖y0 - p0‖ = ‖y - p‖ := by
          have h := (coneRot (ι := ι) b (-t)).norm_map (y - p)
          simpa [y0, p0, map_sub] using h
        have hy0pos : 0 < ‖y0 - p0‖ := by rw [hdist0]; exact hypos
        have hy0R : ‖y0 - p0‖ < R / 4 := by rw [hdist0]; exact hyR
        have hsc0 : scaledNormSq h0.fst (Metric.ball (coordIso e p0) R) R =
            scaledNormSq h.fst (Metric.ball (coordIso e p) R) R := by
          have h := scaledNormSq_isoPair L Metric.isOpen_ball.measurableSet
            (rotE_preimage_ball_center e b t p R) h R
          simpa [h0, L, p0] using h
        -- the value of `D` is rotation invariant
        have hy_ball : y ∈ Metric.ball p R := by
          rw [Metric.mem_ball, dist_eq_norm]
          nlinarith
        have hy_in : y ∈ coordIso e ⁻¹' Metric.ball (coordIso e p) R ∩ regularModel κ ι := by
          refine ⟨?_, hyreg⟩
          rw [swarm_preimage_ball_coordIso]
          exact hy_ball
        have hUat_y : ContDiffAt ℝ 2 U y :=
          hU.contDiffOn.contDiffAt
            (((Metric.isOpen_ball.preimage (coordIso e).continuous).inter isOpen_regularModel).mem_nhds hy_in)
        have hrot_eq : coneRot (ι := ι) b t y0 = y := by
          dsimp [y0]
          rw [coneRot_add]
          rw [add_neg_cancel]
          simp [coneRot_apply, coneRotₗ_zero]
        have hUat_rot : ContDiffAt ℝ 2 U (coneRot (ι := ι) b t y0) := by
          rw [hrot_eq]; exact hUat_y
        have hDeval : D.eval U0 y0 = D.eval U y := by
          have h := D2Op_eval_coneRot (β := β) b t U y0 hy0reg hUat_rot D
          rw [hrot_eq] at h
          exact h
        -- apply the aligned step for this `(a0,b)`
        have hstep_spec := (Classical.choose_spec
          (harmonic_mixed_step_aligned hd β hβ e a0 b ha0b (e'_b b) hμ0 hμ1 hμ
            (hCIH0_b b) (hIH_b b ⟨a0, ha0b⟩))).2
        have hbound0 := hstep_spec p0 R (‖p.cone b‖) hR htpos hp0cone_b hRt
          hRrad0 hp0cone0 h0 U0 hh0 hU0 D hD y0 hy0reg hy0pos hy0R
        have hbound1 : |D.eval U y| ≤
            stepConst a0 b ha0b * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
              √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
          have h1 := hbound0
          rw [hDeval, hdist0, hsc0] at h1
          simpa [stepConst] using h1
        -- dominate `stepConst` by `C`
        have hstep_le_Ctab : stepConst a0 b ha0b ≤ Ctab := by
          dsimp [Ctab]
          have houter : (∑ b : κ, if h : a0 ≠ b then max (stepConst a0 b h) (0 : ℝ) else (0 : ℝ)) ≤
              ∑ x : κ, ∑ b : κ, if h : x ≠ b then max (stepConst x b h) (0 : ℝ) else (0 : ℝ) :=
            Finset.single_le_sum (f := fun x : κ =>
              ∑ b : κ, if h : x ≠ b then max (stepConst x b h) (0 : ℝ) else (0 : ℝ))
              (fun x _ => Finset.sum_nonneg fun b _ => by
                by_cases h : x ≠ b <;> simp [h])
              (Finset.mem_univ a0)
          have hinner : (if h : a0 ≠ b then max (stepConst a0 b h) (0 : ℝ) else (0 : ℝ)) ≤
              ∑ b : κ, if h : a0 ≠ b then max (stepConst a0 b h) (0 : ℝ) else (0 : ℝ) :=
            Finset.single_le_sum (f := fun b : κ =>
              if h : a0 ≠ b then max (stepConst a0 b h) (0 : ℝ) else (0 : ℝ))
              (fun b _ => by by_cases h : a0 ≠ b <;> simp [h])
              (Finset.mem_univ b)
          have hb_le : stepConst a0 b ha0b ≤
              (if h : a0 ≠ b then max (stepConst a0 b h) (0 : ℝ) else (0 : ℝ)) := by
            rw [dif_pos ha0b]
            exact le_max_left _ _
          exact hb_le.trans (hinner.trans houter)
        have hstep_le_C : stepConst a0 b ha0b ≤ C := by
          have : stepConst a0 b ha0b ≤ Ctab := hstep_le_Ctab
          dsimp [C]
          linarith [hCcom0]
        refine hbound1.trans ?_
        have hA0 : 0 ≤ (‖y - p‖ / R) ^ μ :=
          Real.rpow_nonneg (div_nonneg hypos.le hR.le) μ
        have hB0 : 0 ≤ R⁻¹ ^ 2 := by positivity
        have hN0 : 0 ≤ √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) :=
          Real.sqrt_nonneg _
        gcongr


set_option maxHeartbeats 4000000 in
/-- **Remark 5.2 on a partial stratum: weak-solution zero bound.**  At a point `x`
where `x.cone a0 = 0` (other cone radii may be non-zero), every mixed operator `D`
involving `a0` satisfies the small-ball `L²` estimate with no constant term.  The
constants depend on `x` and `a0` (through the distance of `x` to the other singular
sets), uniformly in the data `f,F,u,U` on the fixed ball of radius `2`. -/
theorem weak_partial_mixed_zeroBound_at [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (hα0 : 0 < α) (hαμ : α < μ) :
    ∀ (x : RealConeModel κ ι), x ∈ Metric.ball (0 : RealConeModel κ ι) 1 →
      ∀ (a0 : κ), x.cone a0 = 0 →
      ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧
        ∀ (f : RealConeModel κ ι → ℝ)
          (F : Lp ℝ 2 (volume.restrict (Metric.ball (0 : 𝔼) 2)))
          (u : L2Pair volume (Metric.ball (0 : 𝔼) 2))
          (U : RealConeModel κ ι → ℝ),
        (∃ H₀ : ℝ, ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 2,
          ∀ z ∈ Metric.ball (0 : RealConeModel κ ι) 2,
            |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι)
              (ConeProduct.mk z) ^ α) →
        (F : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) 2)]
          (fun x => f ((coordIso e).symm x)) →
        (coneCoeff β e).IsWeakSolution (-F) u → IsRep e u U →
        ∀ H : ℝ, 0 ≤ H →
        (∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
          |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι)
            (ConeProduct.mk y) ^ α) →
        ∀ D : D2Op β ι, MixedAtCone a0 D →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
          IntegrableOn (fun y => D.eval U y ^ 2) (Metric.ball x ρ) ∧
          ∫ y in Metric.ball x ρ, D.eval U y ^ 2 ≤
            (C * (|f x| + H + ‖u.fst‖) * ρ ^ α) ^ 2 * ρ ^ d := by
  classical
  intro x hx a0 hxcone0
  have hμ0 : 0 < μ := lt_trans hα0 hαμ
  have hα1 : α < 1 := hαμ.trans_le hμ1
  have hxnorm : ‖x‖ < 1 := by simpa using hx
  -- choose a small working radius adapted to the non-zero cone radii at `x`
  let radmin : κ → ℝ := fun b => if x.cone b = 0 then 1 else ‖x.cone b‖
  have hradmin_pos : ∀ b, 0 < radmin b := by
    intro b
    dsimp [radmin]
    split_ifs with h
    · norm_num
    · exact norm_pos_iff.mpr h
  obtain ⟨bmin, -, hbmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset κ) radmin ⟨a0, Finset.mem_univ a0⟩
  let tmin : ℝ := radmin bmin
  have htmin_pos : 0 < tmin := hradmin_pos bmin
  have htmin_le : ∀ b, x.cone b ≠ 0 → tmin ≤ ‖x.cone b‖ := by
    intro b hb
    have h := hbmin b (Finset.mem_univ b)
    dsimp [tmin, radmin] at h ⊢
    simpa [hb] using h
  let rt : ℝ := min (min (1 / 2) ((1 - ‖x‖) / 2)) (tmin / 4)
  have hrtpos : 0 < rt := by
    dsimp [rt]
    exact lt_min (lt_min (by norm_num) (by linarith)) (by linarith)
  have hrt_le_half : rt ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hrt_le_one : rt ≤ 1 := hrt_le_half.trans (by norm_num)
  have hrt_le_dist : rt ≤ (1 - ‖x‖) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hrt_le_tmin4 : rt ≤ tmin / 4 := min_le_right _ _
  have hrad_of_le : ∀ {R : ℝ}, R ≤ rt → ∀ b, x.cone b ≠ 0 → 2 * R ≤ ‖x.cone b‖ := by
    intro R hR b hb
    have h1 : 2 * R ≤ 2 * rt := by gcongr
    have h2 : 2 * rt ≤ tmin / 2 := by linarith
    have h3 : tmin ≤ ‖x.cone b‖ := htmin_le b hb
    linarith
  obtain ⟨C_T_raw, hT_raw⟩ := telescope (coneCoeff β e) hα0
  obtain ⟨C_HH_raw, hCHH_nonneg, hHH_raw0⟩ :=
    harmonic_partial_mixed_zeroBound_all hd (Fintype.card κ) rfl β hβ e hμ0 hμ1 hμ
  let c_HH : ℝ := 1 / 4
  have hc_HH_pos : 0 < c_HH := by norm_num
  obtain ⟨C_H_raw, c_H, hc_H_pos, hHess_raw⟩ := hessian_bound hd β hβ e
  let CT : ℝ := |C_T_raw|
  let CHH : ℝ := C_HH_raw
  let CH : ℝ := |C_H_raw|
  have hCT : 0 ≤ CT := abs_nonneg _
  have hCHH : 0 ≤ CHH := hCHH_nonneg
  have hCH : 0 ≤ CH := abs_nonneg _
  -- adjusted telescope constant
  have hT : ∀ (x : 𝔼) (r H : ℝ) (g : Lp ℝ 2 (volume.restrict (Metric.ball x r)))
      (u : L2Pair volume (Metric.ball x r)), 0 < r → 0 ≤ H →
      (coneCoeff β e).IsWeakSolution g u →
      (∀ s : ℝ, 0 < s → s ≤ r → √(scaledNormSq (g : 𝔼 → ℝ) (Metric.ball x s) s) ≤ H * s ^ α) →
      ∃ (h₀ : L2Pair volume (Metric.ball x r))
        (w : ∀ k : ℕ, L2Pair volume (Metric.ball x (r / 2 ^ k)))
        (G : ∀ k : ℕ, L2Pair volume (Metric.ball x (r / 2 ^ (k + 1)))),
        (coneCoeff β e).IsWeakSolution 0 h₀ ∧
        √(scaledNormSq (h₀.fst : 𝔼 → ℝ) (Metric.ball x r) r) ≤
          √(scaledNormSq (u.fst : 𝔼 → ℝ) (Metric.ball x r) r) + CT * H * r ^ (2 + α) ∧
        (∀ k, (coneCoeff β e).IsWeakSolution 0 (G k) ∧
          √(scaledNormSq ((G k).fst : 𝔼 → ℝ) (Metric.ball x (r / 2 ^ (k + 1)))
              (r / 2 ^ (k + 1))) ≤
            CT * H * (r / 2 ^ k) ^ (2 + α)) ∧
        (∀ k, (∃ gk : Lp ℝ 2 (volume.restrict (Metric.ball x (r / 2 ^ k))),
            (gk : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball x (r / 2 ^ k))] (g : 𝔼 → ℝ) ∧
            (coneCoeff β e).IsWeakSolution gk (w k)) ∧
          √(scaledNormSq ((w k).fst : 𝔼 → ℝ) (Metric.ball x (r / 2 ^ k)) (r / 2 ^ k)) ≤
            CT * H * (r / 2 ^ k) ^ (2 + α)) ∧
        ∀ m : ℕ, ∀ᵐ y ∂volume.restrict (Metric.ball x (r / 2 ^ m)),
          (u.fst : 𝔼 → ℝ) y = ((w m).fst : 𝔼 → ℝ) y + (h₀.fst : 𝔼 → ℝ) y -
            ∑ k ∈ Finset.range m, ((G k).fst : 𝔼 → ℝ) y := by
    intro x r H g u hr hH hsol hg
    obtain ⟨h0, w, G, hh0, h0n, hG, hw, hId⟩ := hT_raw x r H g u hr hH hsol hg
    refine ⟨h0, w, G, hh0, ?_, ?_, ?_, hId⟩
    · have hA : 0 ≤ H * r ^ (2 + α) :=
        mul_nonneg hH (Real.rpow_nonneg hr.le _)
      calc √(scaledNormSq (h0.fst : 𝔼 → ℝ) (Metric.ball x r) r)
          ≤ √(scaledNormSq (u.fst : 𝔼 → ℝ) (Metric.ball x r) r) + C_T_raw * H * r ^ (2 + α) := h0n
        _ ≤ √(scaledNormSq (u.fst : 𝔼 → ℝ) (Metric.ball x r) r) + CT * H * r ^ (2 + α) := by
            apply add_le_add_right
            calc C_T_raw * H * r ^ (2 + α) = C_T_raw * (H * r ^ (2 + α)) := by ring
              _ ≤ CT * (H * r ^ (2 + α)) := mul_le_mul_of_nonneg_right (le_abs_self C_T_raw) hA
              _ = CT * H * r ^ (2 + α) := by ring
    · intro k
      refine ⟨(hG k).1, ?_⟩
      have hA : 0 ≤ H * (r / 2 ^ k) ^ (2 + α) :=
        mul_nonneg hH (Real.rpow_nonneg (div_nonneg hr.le (pow_nonneg (by norm_num) k)) _)
      calc √(scaledNormSq ((G k).fst : 𝔼 → ℝ) (Metric.ball x (r / 2 ^ (k + 1)))
              (r / 2 ^ (k + 1)))
          ≤ C_T_raw * H * (r / 2 ^ k) ^ (2 + α) := (hG k).2
        _ ≤ CT * H * (r / 2 ^ k) ^ (2 + α) := by
            calc C_T_raw * H * (r / 2 ^ k) ^ (2 + α)
                = C_T_raw * (H * (r / 2 ^ k) ^ (2 + α)) := by ring
              _ ≤ CT * (H * (r / 2 ^ k) ^ (2 + α)) :=
                  mul_le_mul_of_nonneg_right (le_abs_self C_T_raw) hA
              _ = CT * H * (r / 2 ^ k) ^ (2 + α) := by ring
    · intro k
      refine ⟨(hw k).1, ?_⟩
      have hA : 0 ≤ H * (r / 2 ^ k) ^ (2 + α) :=
        mul_nonneg hH (Real.rpow_nonneg (div_nonneg hr.le (pow_nonneg (by norm_num) k)) _)
      calc √(scaledNormSq ((w k).fst : 𝔼 → ℝ) (Metric.ball x (r / 2 ^ k)) (r / 2 ^ k))
          ≤ C_T_raw * H * (r / 2 ^ k) ^ (2 + α) := (hw k).2
        _ ≤ CT * H * (r / 2 ^ k) ^ (2 + α) := by
            calc C_T_raw * H * (r / 2 ^ k) ^ (2 + α)
                = C_T_raw * (H * (r / 2 ^ k) ^ (2 + α)) := by ring
              _ ≤ CT * (H * (r / 2 ^ k) ^ (2 + α)) :=
                  mul_le_mul_of_nonneg_right (le_abs_self C_T_raw) hA
              _ = CT * H * (r / 2 ^ k) ^ (2 + α) := by ring
  -- harmonic zero-bound on the partial stratum at `x`
  have hHH : ∀ (R : ℝ) (h : L2Pair volume (Metric.ball (coordIso e x) R))
      (U : RealConeModel κ ι → ℝ),
      0 < R → R ≤ rt → (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
      ∀ D : D2Op β ι, MixedAtCone a0 D →
      ∀ y ∈ regularModel κ ι, 0 < ‖y - x‖ → ‖y - x‖ < c_HH * R →
        |D.eval U y| ≤ CHH * (‖y - x‖ / R) ^ μ * R⁻¹ ^ 2 *
          √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e x) R) R) := by
    intro R h U hR hRle hsol hrep D hD y hyreg hypos hdist
    have hdist' : ‖y - x‖ < R / 4 := by
      simpa [c_HH, div_eq_mul_inv, mul_comm] using hdist
    exact hHH_raw0 a0 x R hR (hrad_of_le hRle) hxcone0 h U hsol hrep D hD y hyreg
      hypos hdist'
  -- adjusted hessian bound constant
  have hHess : ∀ (p : RealConeModel κ ι) (R : ℝ)
      (F : Lp ℝ 2 (volume.restrict (Metric.ball (coordIso e p) R)))
      (v : L2Pair volume (Metric.ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
      0 < R → (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) (Metric.ball p (c_H * R)) ∧
      ∫ y in Metric.ball p (c_H * R), D.eval U y ^ 2 ≤
        CH * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
    intro p R F v U hR hsol hrep D
    obtain ⟨hint, hbound⟩ := hHess_raw p R F v U hR hsol hrep D
    refine ⟨hint, le_trans hbound ?_⟩
    have hA : 0 ≤ ‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_abs_self C_H_raw) hA
  -- normalized quadratic and its weak solution
  obtain ⟨cc, Q, hlap⟩ := exists_quadFn_laplacian_one (d := d) hd β e
  obtain ⟨pq, rq, hpq_sol, hrq_ae, hpq_rep⟩ := quadFn_weakSolution (β := β) e cc Q hlap
  let qfun : RealConeModel κ ι → ℝ := quadFn cc Q
  let Pnorm : ℝ := ‖pq.fst‖
  let Bq : ℝ := 4 * ∑ a, |cc a| + 2 * ∑ i, ∑ j, |Q i j|
  have hBq_nonneg : 0 ≤ Bq := by
    have h1 : 0 ≤ ∑ a, |cc a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    have h2 : 0 ≤ ∑ i, ∑ j, |Q i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    dsimp [Bq]; positivity
  have hPnorm_nonneg : 0 ≤ Pnorm := norm_nonneg _
  let c : ℝ := min 1 (min c_H c_HH)
  have hc : 0 < c := lt_min zero_lt_one (lt_min hc_H_pos hc_HH_pos)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcH : c ≤ c_H := (min_le_right _ _).trans (min_le_left _ _)
  have hcHH : c ≤ c_HH := (min_le_right _ _).trans (min_le_right _ _)
  let qα : ℝ := (1 / 2 : ℝ) ^ α
  let qδ : ℝ := (1 / 2 : ℝ) ^ (μ - α)
  have hqα0 : 0 < qα := by dsimp [qα]; positivity
  have hqα1 : qα < 1 := by
    dsimp [qα]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hα0
  have hqδ0 : 0 < qδ := by dsimp [qδ]; positivity
  have hqδ1 : qδ < 1 := by
    dsimp [qδ]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hαμ)
  have hinvα : 0 ≤ (1 - qα)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hqα1.le)
  have hinvδ : 0 ≤ (1 - qδ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hqδ1.le)
  let V1 : ℝ := (volume (ball (0 : 𝔼) 1)).toReal
  let Vm : ℝ := (volume (ball (0 : RealConeModel κ ι) 1)).toReal
  let Srt : ℝ := √((rt ^ d)⁻¹)
  have hSrt0 : 0 ≤ Srt := Real.sqrt_nonneg _
  let K0 : ℝ := 1 + Srt * (1 + Pnorm) + CT * √V1
  let CHHadj : ℝ := CHH * (rt⁻¹) ^ (2 + μ)
  have hCHHadj0 : 0 ≤ CHHadj := by dsimp [CHHadj]; positivity
  let KE : ℝ := CHHadj * K0 +
    (4 * CHH * CT * (2 : ℝ) ^ α) * √V1 * (1 - qδ)⁻¹
  let Econst : ℝ := KE
  let KW : ℝ := CH * (V1 + CT ^ 2 * V1)
  let KI : ℝ := 2 * Econst ^ 2 * Vm
  let Kscale : ℝ := (2 / c) ^ (d + 2 * α)
  let Kint : ℝ := (2 * KW + KI) * Kscale
  let Cstar : ℝ := 1 + Kint
  have hV10 : 0 ≤ V1 := ENNReal.toReal_nonneg
  have hVm0 : 0 ≤ Vm := ENNReal.toReal_nonneg
  have hK0 : 0 ≤ K0 := by dsimp [K0]; positivity
  have hKE : 0 ≤ KE := by dsimp [KE]; positivity
  have hEconst : 0 ≤ Econst := by simpa [Econst] using hKE
  have hKW : 0 ≤ KW := by dsimp [KW]; positivity
  have hKI : 0 ≤ KI := by dsimp [KI]; positivity
  have hKscale : 0 ≤ Kscale := Real.rpow_nonneg (by positivity) _
  have hKint : 0 ≤ Kint := mul_nonneg
    (add_nonneg (mul_nonneg (by norm_num) hKW) hKI) hKscale
  have hCstar : 0 ≤ Cstar := by dsimp [Cstar]; positivity
  refine ⟨Cstar, c * rt, hCstar, mul_pos hc hrtpos, ?_⟩
  intro f F u U hf hF hu hU H hH hfx D hD
  have hDmix : IsMixedD2 D := mixedAtCone_imp_mixed hD
  have hx_ne_reg : x ∉ regularModel κ ι := by
    intro hxreg
    exact hxreg a0 hxcone0
  have hy_ne_x : ∀ {y : RealConeModel κ ι}, y ∈ regularModel κ ι → y ≠ x := by
    intro y hy hyx
    exact hx_ne_reg (hyx ▸ hy)
  have hy_pos : ∀ {y : RealConeModel κ ι}, y ∈ regularModel κ ι → 0 < ‖y - x‖ := by
    intro y hy
    rw [norm_pos_iff]
    intro hzero
    exact hy_ne_x hy (sub_eq_zero.mp hzero)
  obtain ⟨H₀, hH₀⟩ := hf
  let X : 𝔼 := coordIso e x
  have hXnorm : ‖X‖ < 1 := by
    dsimp [X]
    rw [(coordIso e).norm_map]
    exact hxnorm
  have hballX : ball X rt ⊆ ball (0 : 𝔼) 2 := by
    intro y hy
    have hyX : ‖y - X‖ < rt := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hXnormeq : ‖X‖ = ‖x‖ := by
      dsimp [X]
      rw [(coordIso e).norm_map]
    have hnormy : ‖y‖ < 1 := by
      have h1 : ‖y‖ ≤ ‖y - X‖ + ‖X‖ := by
        have := norm_add_le (y - X) X
        rw [sub_add_cancel] at this
        exact this
      have h2 : rt ≤ 1 - ‖x‖ := by linarith [hrt_le_dist]
      rw [hXnormeq] at h1
      nlinarith
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  let û : L2Pair volume (ball X rt) :=
    L2Pair.restrict hballX u - (f x) • L2Pair.restrict hballX pq
  let g : Lp ℝ 2 (volume.restrict (ball X rt)) :=
    restrictLp hballX (-F) - (f x) • restrictLp hballX rq
  have husol : (coneCoeff β e).IsWeakSolution g û := by
    dsimp [û, g]
    exact (hu.restrict hballX).sub
      (CoeffField.IsWeakSolution.smul (coneCoeff β e) (hpq_sol.restrict hballX) (f x))
  have hV : IsRep e û (fun y => U y - f x * qfun y) := by
    dsimp [û, qfun]
    exact IsRep.sub_smul (swarm_IsRep_restrict hballX hU)
      (swarm_IsRep_restrict hballX hpq_rep) (f x)
  have hg_ae : (g : 𝔼 → ℝ) =ᵐ[volume.restrict (ball X rt)]
      (fun z => f x - f ((coordIso e).symm z)) := by
    change (((restrictLp hballX (-F) - (f x) • restrictLp hballX rq :
      Lp ℝ 2 (volume.restrict (ball X rt))) : 𝔼 → ℝ) =ᵐ[volume.restrict (ball X rt)]
      (fun z => f x - f ((coordIso e).symm z)))
    filter_upwards [Lp.coeFn_sub (restrictLp hballX (-F))
        ((f x) • restrictLp hballX rq),
      Lp.coeFn_smul (f x) (restrictLp hballX rq),
      restrictLp_ae hballX (-F), restrictLp_ae hballX rq,
      ae_restrict_of_ae_restrict_of_subset hballX hF,
      ae_restrict_of_ae_restrict_of_subset hballX hrq_ae,
      ae_restrict_of_ae_restrict_of_subset hballX (Lp.coeFn_neg F)] with z h1 h2 h3 h4 h5 h6 h7
    rw [h1]
    simp only [Pi.sub_apply]
    rw [h2]
    simp only [Pi.smul_apply]
    rw [h3, h4, h7]
    simp only [Pi.neg_apply, smul_eq_mul]
    rw [h5, h6]
    ring
  have hg_bound : ∀ s : ℝ, 0 < s → s ≤ rt →
      ∀ᵐ z ∂volume.restrict (ball X s), |(g : 𝔼 → ℝ) z| ≤ H * ‖z - X‖ ^ α := by
    intro s hs hs1
    have hsub1 : ball X s ⊆ ball X rt := ball_subset_ball hs1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub1 hg_ae,
      ae_restrict_mem isOpen_ball.measurableSet] with z hz hzs
    rw [hz]
    have hzs' : ‖z - X‖ < s := by
      simpa [Metric.mem_ball, dist_eq_norm] using hzs
    have hnorm : ‖(coordIso e).symm z - x‖ = ‖z - X‖ := by
      simpa [X] using ((coordIso e).symm.norm_map (z - X))
    have hcone : dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk ((coordIso e).symm z)) ≤ ‖z - X‖ := by
      rw [dist_comm]
      calc
        dist (ConeProduct.mk ((coordIso e).symm z) : ConeProduct β ι)
            (ConeProduct.mk x) ≤ ‖(coordIso e).symm z - x‖ :=
          cone_dist_le_norm hβ _ _
        _ = ‖z - X‖ := hnorm
    have hcone1 : dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk ((coordIso e).symm z)) < 1 :=
      hcone.trans_lt (hzs'.trans_le (hs1.trans hrt_le_one))
    have hh := hfx ((coordIso e).symm z) hcone1
    calc
      |f x - f ((coordIso e).symm z)| = |f ((coordIso e).symm z) - f x| :=
        abs_sub_comm _ _
      _ ≤ H * dist (ConeProduct.mk x : ConeProduct β ι)
          (ConeProduct.mk ((coordIso e).symm z)) ^ α := hh
      _ ≤ H * ‖z - X‖ ^ α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hcone hα0.le) hH
  let Htel : ℝ := H * √V1
  have hV1pos : 0 < V1 := by
    dsimp [V1]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hHtel : 0 ≤ Htel := mul_nonneg hH (Real.sqrt_nonneg _)
  have hgtel : ∀ s : ℝ, 0 < s → s ≤ rt →
      √(scaledNormSq (g : 𝔼 → ℝ) (ball X s) s) ≤ Htel * s ^ α := by
    intro s hs hs1
    have hsub1 : ball X s ⊆ ball X rt := ball_subset_ball hs1
    have hmem : MemLp (g : 𝔼 → ℝ) 2 (volume.restrict (ball X s)) :=
      (Lp.memLp g).mono_measure (Measure.restrict_mono hsub1 le_rfl)
    calc
      √(scaledNormSq (g : 𝔼 → ℝ) (ball X s) s) ≤
          H * s ^ α * √((volume (ball (0 : 𝔼) 1)).toReal) :=
        m9_sqrt_scaledNormSq_le_of_ae_bound hs (hs1.trans hrt_le_one) hH hα0 (g : 𝔼 → ℝ) hmem
          (hg_bound s hs hs1)
      _ = Htel * s ^ α := by dsimp [Htel, V1]; ring
  obtain ⟨h0, w, G, hh0, h0n, hG, hw, hId⟩ :=
    hT X rt Htel g û hrtpos hHtel husol hgtel
  have hballx : ball x 1 ⊆ ball (0 : RealConeModel κ ι) 2 := by
    intro y hy
    have hy' : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have htri := norm_add_le (y - x) x
    rw [sub_add_cancel] at htri
    have hynorm : ‖y‖ < 2 := by linarith
    have h2 : ‖(coordIso e) y‖ < 2 := by
      rw [(coordIso e).norm_map]
      exact hynorm
    simpa [Metric.mem_ball, dist_eq_norm] using h2
  have hpow_le (k : ℕ) : 1 / (2 : ℝ) ^ k ≤ 1 := by
    exact (div_le_one (pow_pos (by norm_num) k)).mpr (one_le_pow₀ (by norm_num))
  have hrep_zero : ∀ {Ω : Set 𝔼}, IsOpen Ω → ∀ {v : L2Pair volume Ω},
      (coneCoeff β e).IsWeakSolution 0 v → ∃ V : RealConeModel κ ι → ℝ, IsRep e v V := by
    intro Ω hΩ v hv
    refine exists_isRep hd β hβ e (Ω := Ω) hΩ hα0 hα1 (f := fun _ => 0) ?_ (F := 0) ?_ (v := v) hv
    · intro y hy
      refine ⟨1, zero_lt_one, 0, ?_⟩
      intro z hz z' hz'
      simp
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz
      simpa only [Pi.zero_apply] using hz
  let gfun : RealConeModel κ ι → ℝ := fun y => f x - f y
  have hlocal_gfun : ∀ {Ω : Set 𝔼}, IsOpen Ω → Ω ⊆ ball X rt →
      ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H' : ℝ,
        ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |gfun z - gfun z'| ≤ H' * ‖z - z'‖ ^ α := by
    intro Ω hΩ hΩsub y hy
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp
      (hΩ.preimage (coordIso e).continuous) y hy.1
    refine ⟨r, hr, |H₀|, ?_⟩
    intro z hz z' hz'
    have hzE := hΩsub (hrsub hz)
    have hz'E := hΩsub (hrsub hz')
    have hz1 : z ∈ ball x rt := by
      rw [← swarm_preimage_ball_coordIso e x rt]
      simpa [X] using hzE
    have hz'1 : z' ∈ ball x rt := by
      rw [← swarm_preimage_ball_coordIso e x rt]
      simpa [X] using hz'E
    have hze1 : z ∈ ball x 1 := ball_subset_ball hrt_le_one hz1
    have hze'1 : z' ∈ ball x 1 := ball_subset_ball hrt_le_one hz'1
    have hbound := hH₀ z (hballx hze1) z' (hballx hze'1)
    have harg : gfun z - gfun z' = f z' - f z := by
      dsimp [gfun]
      ring
    calc
      |gfun z - gfun z'| = |f z - f z'| := by rw [harg, abs_sub_comm]
      _ ≤ H₀ * dist (ConeProduct.mk z : ConeProduct β ι) (ConeProduct.mk z') ^ α := hbound
      _ ≤ |H₀| * dist (ConeProduct.mk z : ConeProduct β ι) (ConeProduct.mk z') ^ α :=
        mul_le_mul_of_nonneg_right (le_abs_self H₀) (Real.rpow_nonneg dist_nonneg _)
      _ ≤ |H₀| * ‖z - z'‖ ^ α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (cone_dist_le_norm hβ z z') hα0.le) (abs_nonneg _)
  obtain ⟨H0fun, hH0fun⟩ := hrep_zero isOpen_ball hh0
  have hGrep : ∀ k : ℕ, ∃ V : RealConeModel κ ι → ℝ, IsRep e (G k) V := by
    intro k
    exact hrep_zero isOpen_ball (hG k).1
  choose Gfun hGfun using hGrep
  let R : ℕ → ℝ := fun k => rt / (2 : ℝ) ^ k
  have hR_eq_div (n : ℕ) : R n = rt * (1 / 2 : ℝ) ^ n := by
    dsimp [R]
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, div_eq_mul_inv]
  have hRpos (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have hRle_rt (k : ℕ) : R k ≤ rt := by
    dsimp [R]
    exact div_le_self hrtpos.le (one_le_pow₀ (by norm_num))
  have hRle1 (k : ℕ) : R k ≤ 1 := (hRle_rt k).trans hrt_le_one
  have hR0 : R 0 = rt := by simp [R]
  have hRsucc (k : ℕ) : R (k + 1) = R k / 2 := by
    dsimp [R]
    rw [pow_succ]
    field_simp [pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)]
  have hgw : ∀ k : ℕ, ∃ gk : Lp ℝ 2 (volume.restrict (ball X (R k))),
      (gk : 𝔼 → ℝ) =ᵐ[volume.restrict (ball X (R k))] (g : 𝔼 → ℝ) ∧
      (coneCoeff β e).IsWeakSolution gk (w k) := fun k => (hw k).1
  choose gk hgk using hgw
  have hWrep : ∀ k : ℕ, ∃ V : RealConeModel κ ι → ℝ, IsRep e (w k) V := by
    intro k
    have hRle_rt : R k ≤ rt := by
      dsimp [R]
      exact div_le_self hrtpos.le (one_le_pow₀ (by norm_num))
    have hΩsub : ball X (R k) ⊆ ball X rt := ball_subset_ball hRle_rt
    refine exists_isRep hd β hβ e (Ω := ball X (R k)) isOpen_ball hα0 hα1
      (f := gfun) (hlocal_gfun isOpen_ball hΩsub) (F := gk k) ?_ (v := w k) (hgk k).2
    exact (hgk k).1.trans (ae_restrict_of_ae_restrict_of_subset hΩsub hg_ae)
  choose Wfun hWfun using hWrep
  have hG_zero (k : ℕ) : ∀ y ∈ regularModel κ ι, 0 < ‖y - x‖ →
      ‖y - x‖ < c_HH * R (k + 1) →
      |D.eval (Gfun k) y| ≤ CHH * (‖y - x‖ / R (k + 1)) ^ μ *
        (R (k + 1))⁻¹ ^ 2 *
        √(scaledNormSq (G k).fst (ball (coordIso e x) (R (k + 1))) (R (k + 1))) := by
    intro y hyreg hypos0 hdist
    have h := hHH (R (k + 1)) (G k) (Gfun k) (hRpos (k + 1)) (hRle_rt (k + 1))
      (hG k).1 (hGfun k) D hD y hyreg hypos0 hdist
    exact h
  have h0_zero : ∀ y ∈ regularModel κ ι, 0 < ‖y - x‖ →
      ‖y - x‖ < c_HH * rt →
      |D.eval H0fun y| ≤ CHH * (‖y - x‖ / rt) ^ μ * rt⁻¹ ^ 2 *
        √(scaledNormSq h0.fst (ball (coordIso e x) rt) rt) := by
    intro y hyreg hypos0 hdist
    exact hHH rt h0 H0fun hrtpos le_rfl hh0 hH0fun D hD y hyreg hypos0 hdist
  let Ω : ℕ → Set 𝔼 := fun k => ball X (R k)
  have hΩsub0 (k : ℕ) : Ω k ⊆ ball X rt := ball_subset_ball (hRle_rt k)
  have hR_eq (k : ℕ) : R k = rt / (2 : ℝ) ^ k := rfl
  have hRanti : ∀ {a b : ℕ}, a ≤ b → R b ≤ R a := by
    intro a b hab
    dsimp [R]
    exact div_le_div_of_nonneg_left hrtpos.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hab)
  have hΩsubG : ∀ {k j : ℕ}, j < k → Ω k ⊆ ball X (R (j + 1)) := by
    intro k j hj
    dsimp [Ω]
    exact ball_subset_ball (hRanti (Nat.succ_le_of_lt hj))
  let Gres (k j : ℕ) : L2Pair volume (Ω k) :=
    if hj : j < k then L2Pair.restrict (hΩsubG hj) (G j) else 0
  let CGres (k j : ℕ) : RealConeModel κ ι → ℝ := if j < k then Gfun j else 0
  have hGres_rep (k j : ℕ) : IsRep e (Gres k j) (CGres k j) := by
    dsimp [Gres, CGres]
    split_ifs with hj
    · exact swarm_IsRep_restrict (hΩsubG hj) (hGfun j)
    · exact m9_isRep_zero
  have h0res_rep (k : ℕ) : IsRep e (L2Pair.restrict (hΩsub0 k) h0) H0fun :=
    swarm_IsRep_restrict (hΩsub0 k) hH0fun
  have hsum_rep (k : ℕ) : IsRep e (∑ j ∈ Finset.range k, Gres k j)
      (fun y => ∑ j ∈ Finset.range k, CGres k j y) :=
    m9_isRep_finset_sum (Finset.range k) (Gres k) (CGres k) (fun j _ => hGres_rep k j)
  have hadd_rep (k : ℕ) : IsRep e (w k + L2Pair.restrict (hΩsub0 k) h0)
      (fun y => Wfun k y + H0fun y) :=
    m9_isRep_add (hWfun k) (h0res_rep k)
  let cp (k : ℕ) : L2Pair volume (Ω k) :=
    w k + L2Pair.restrict (hΩsub0 k) h0 - ∑ j ∈ Finset.range k, Gres k j
  let Cfun (k : ℕ) : RealConeModel κ ι → ℝ :=
    fun y => Wfun k y + H0fun y - ∑ j ∈ Finset.range k, CGres k j y
  have hcp_rep (k : ℕ) : IsRep e (cp k) (Cfun k) := by
    exact m9_isRep_sub (hadd_rep k) (hsum_rep k)
  have hCfun_eval (k : ℕ) {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' Ω k ∩ regularModel κ ι) :
      D.eval (Cfun k) y = D.eval (Wfun k) y + D.eval H0fun y -
        ∑ j ∈ Finset.range k, D.eval (CGres k j) y := by
    dsimp [Cfun]
    rw [m9_eval_sub isOpen_ball (hadd_rep k) (hsum_rep k) hy D,
      m9_eval_add isOpen_ball (hWfun k) (h0res_rep k) hy D,
      m9_eval_finset_sum isOpen_ball (Finset.range k) (Gres k) (CGres k)
        (fun j _ => hGres_rep k j) hy D]
  have hGres_ae (k j : ℕ) : (Gres k j).fst =ᵐ[volume.restrict (Ω k)]
      (fun z => if j < k then (G j).fst z else 0) := by
    dsimp [Gres]
    split_ifs with hj
    · exact restrictLp_ae (hΩsubG hj) (G j).fst
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω k))] with z hz
      simpa only [WithLp.zero_fst, Pi.zero_apply] using hz
  have hcp_ae (k : ℕ) :
      (L2Pair.restrict (hΩsub0 k) û).fst =ᵐ[volume.restrict (Ω k)] (cp k).fst := by
    simp only [cp, WithLp.sub_fst, WithLp.add_fst, L2Pair.restrict_fst,
      m9_withLp_finsetSum_fst]
    filter_upwards [restrictLp_ae (hΩsub0 k) û.fst,
      restrictLp_ae (hΩsub0 k) h0.fst,
      Lp.coeFn_add (w k).fst (restrictLp (hΩsub0 k) h0.fst),
      Lp.coeFn_sub ((w k).fst + restrictLp (hΩsub0 k) h0.fst)
        (∑ j ∈ Finset.range k, (Gres k j).fst),
      Lp.coeFn_fun_finsetSum (Finset.range k) (fun j => (Gres k j).fst),
      ae_all_iff.mpr (hGres_ae k), hId k] with z hures h0res hadd hsub hsum hall hid
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hadd]
    simp only [Pi.add_apply]
    rw [hsum]
    rw [hures, h0res]
    have hGsum : (∑ j ∈ Finset.range k, (Gres k j).fst z) =
        ∑ j ∈ Finset.range k, (G j).fst z := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hall j]
      simp [Finset.mem_range.mp hj]
    rw [hGsum]
    exact hid
  let Vfun : RealConeModel κ ι → ℝ := fun y => U y - f x * qfun y
  have hVres_rep (k : ℕ) : IsRep e (L2Pair.restrict (hΩsub0 k) û) Vfun := by
    simpa [Vfun] using swarm_IsRep_restrict (hΩsub0 k) hV
  have hdecomp (k : ℕ) {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' Ω k ∩ regularModel κ ι) :
      D.eval Vfun y = D.eval (Wfun k) y + D.eval H0fun y -
        ∑ j ∈ Finset.range k, D.eval (Gfun j) y := by
    have heq := IsRep.eval_eq_of_ae_fst isOpen_ball (hVres_rep k) (hcp_rep k)
      (hcp_ae k) hy D
    rw [heq, hCfun_eval k hy]
    have hDsum : (∑ j ∈ Finset.range k, D.eval (CGres k j) y) =
        ∑ j ∈ Finset.range k, D.eval (Gfun j) y := by
      apply Finset.sum_congr rfl
      intro j hj
      have hCG : CGres k j = Gfun j := by
        simp [CGres, Finset.mem_range.mp hj]
      rw [hCG]
    rw [hDsum]
  let N : ℝ := |f x| + H + ‖u.fst‖
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hfxN : |f x| ≤ N := by
    dsimp [N]
    linarith [norm_nonneg u.fst]
  have hHN : H ≤ N := by
    dsimp [N]
    linarith [abs_nonneg (f x), norm_nonneg u.fst]
  have huN : ‖u.fst‖ ≤ N := by
    dsimp [N]
    linarith [abs_nonneg (f x)]
  have hûr : √(scaledNormSq û.fst (ball X rt) rt) ≤
      √(scaledNormSq (restrictLp hballX u.fst) (ball X rt) rt) +
        √(scaledNormSq ((f x) • restrictLp hballX pq.fst) (ball X rt) rt) := by
    simpa [û, WithLp.sub_fst, WithLp.smul_fst, L2Pair.restrict_fst] using
      (m9_sqrt_scaledNormSq_sub_le_Lp (B := ball X rt) (R := rt) hrtpos
        (restrictLp hballX u.fst) ((f x) • restrictLp hballX pq.fst))
  have hu_res : √(scaledNormSq (restrictLp hballX u.fst) (ball X rt) rt) ≤ Srt * ‖u.fst‖ := by
    calc
      _ ≤ √(scaledNormSq (u.fst : 𝔼 → ℝ) (ball (0 : 𝔼) 2) rt) :=
        m9_sqrt_scaledNormSq_restrict_same_le hballX hrtpos u.fst
      _ = Srt * ‖u.fst‖ := by
        rw [m9_sqrt_scaledNormSq_eq_Lp hrtpos (u.fst)]
  have hq_res : √(scaledNormSq (restrictLp hballX pq.fst) (ball X rt) rt) ≤ Srt * Pnorm := by
    calc
      _ ≤ √(scaledNormSq (pq.fst : 𝔼 → ℝ) (ball (0 : 𝔼) 2) rt) :=
        m9_sqrt_scaledNormSq_restrict_same_le hballX hrtpos pq.fst
      _ = Srt * Pnorm := by
        rw [m9_sqrt_scaledNormSq_eq_Lp hrtpos (pq.fst)]
  have hq_smul : √(scaledNormSq ((f x) • restrictLp hballX pq.fst) (ball X rt) rt) ≤
      |f x| * (Srt * Pnorm) := by
    calc
      _ = |f x| * √(scaledNormSq (restrictLp hballX pq.fst) (ball X rt) rt) :=
        m9_sqrt_scaledNormSq_smul_Lp hrtpos (f x) _
      _ ≤ |f x| * (Srt * Pnorm) := mul_le_mul_of_nonneg_left hq_res (abs_nonneg _)
  have hûnorm : √(scaledNormSq û.fst (ball X rt) rt) ≤
      Srt * (‖u.fst‖ + |f x| * Pnorm) := by
    calc
      _ ≤ Srt * ‖u.fst‖ + |f x| * (Srt * Pnorm) := hûr.trans (add_le_add hu_res hq_smul)
      _ = Srt * (‖u.fst‖ + |f x| * Pnorm) := by ring
  have h0n' : √(scaledNormSq h0.fst (ball X rt) rt) ≤
      √(scaledNormSq û.fst (ball X rt) rt) + CT * Htel := by
    calc √(scaledNormSq h0.fst (ball X rt) rt)
        ≤ √(scaledNormSq û.fst (ball X rt) rt) + CT * Htel * rt ^ (2 + α) := h0n
      _ ≤ √(scaledNormSq û.fst (ball X rt) rt) + CT * Htel := by
          have hpow : rt ^ (2 + α) ≤ 1 :=
            Real.rpow_le_one hrtpos.le hrt_le_one (by positivity)
          have hcoef : 0 ≤ CT * Htel := mul_nonneg hCT hHtel
          have hle : CT * Htel * rt ^ (2 + α) ≤ CT * Htel := by
            simpa using mul_le_mul_of_nonneg_left hpow hcoef
          exact add_le_add le_rfl hle
  have h0normN : √(scaledNormSq h0.fst (ball X rt) rt) ≤ K0 * N := by
    calc √(scaledNormSq h0.fst (ball X rt) rt)
        ≤ Srt * (‖u.fst‖ + |f x| * Pnorm) + CT * Htel := h0n'.trans (add_le_add hûnorm le_rfl)
      _ ≤ K0 * N := by
          dsimp [K0, Htel]
          have h1 : ‖u.fst‖ + |f x| * Pnorm ≤ N * (1 + Pnorm) := by
            have : |f x| * Pnorm ≤ N * Pnorm := mul_le_mul_of_nonneg_right hfxN hPnorm_nonneg
            nlinarith [huN, hfxN, hPnorm_nonneg, hN]
          have h2 : Srt * (‖u.fst‖ + |f x| * Pnorm) ≤ Srt * (N * (1 + Pnorm)) :=
            mul_le_mul_of_nonneg_left h1 hSrt0
          have h3 : CT * Htel ≤ CT * √V1 * N := by
            dsimp [Htel]
            have hx := mul_le_mul_of_nonneg_left hHN (mul_nonneg hCT (Real.sqrt_nonneg V1))
            nlinarith [hCT, Real.sqrt_nonneg V1, hN]
          nlinarith [h2, h3, hSrt0, hCT, Real.sqrt_nonneg V1, hN]
  have hGnorm (k : ℕ) :
      √(scaledNormSq (G k).fst (ball (coordIso e x) (R (k + 1))) (R (k + 1))) ≤
        CT * Htel * (R k) ^ (2 + α) := by
    simpa [R] using (hG k).2
  have hG_error : ∀ {k j : ℕ}, j < k → ∀ {y : RealConeModel κ ι},
      y ∈ regularModel κ ι → y ∈ ball x (c * R k) →
      |D.eval (Gfun j) y| ≤
        (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ μ * (R (j + 1)) ^ (α - μ) := by
    intro k j hj y hyreg hyball
    have hy_norm : ‖y - x‖ < c * R k := by
      simpa [Metric.mem_ball, dist_eq_norm] using hyball
    have hRle : R k ≤ R (j + 1) := hRanti (Nat.succ_le_of_lt hj)
    have hdist : ‖y - x‖ < c_HH * R (j + 1) := hy_norm.trans_le (calc
      c * R k ≤ c_HH * R k := mul_le_mul_of_nonneg_right hcHH (hRpos k).le
      _ ≤ c_HH * R (j + 1) := mul_le_mul_of_nonneg_left hRle hc_HH_pos.le)
    have hraw := hG_zero j y hyreg (hy_pos hyreg) hdist
    have hraw2 : |D.eval (Gfun j) y| ≤ CHH * (‖y - x‖ / R (j + 1)) ^ μ *
        (R (j + 1))⁻¹ ^ 2 * (CT * Htel * (R j) ^ (2 + α)) := by
      apply hraw.trans
      exact mul_le_mul_of_nonneg_left (hGnorm j) (by positivity)
    have hpow : ‖y - x‖ ^ μ ≤ (c * R k) ^ μ :=
      Real.rpow_le_rpow (norm_nonneg _) hy_norm.le hμ0.le
    calc
      |D.eval (Gfun j) y| ≤ CHH * (‖y - x‖ / R (j + 1)) ^ μ *
          (R (j + 1))⁻¹ ^ 2 * (CT * Htel * (R j) ^ (2 + α)) := hraw2
      _ = CHH * CT * Htel * ((‖y - x‖ / R (j + 1)) ^ μ *
          (R (j + 1))⁻¹ ^ 2 * (R j) ^ (2 + α)) := by ring
      _ = CHH * CT * Htel * (4 * (2 : ℝ) ^ α * ‖y - x‖ ^ μ *
          (R (j + 1)) ^ (α - μ)) := by
        rw [m9_error_algebra (norm_nonneg _) (hRpos j) (hRsucc j)]
      _ = (4 * CHH * CT * (2 : ℝ) ^ α * Htel * (R (j + 1)) ^ (α - μ)) *
          ‖y - x‖ ^ μ := by ring
      _ ≤ (4 * CHH * CT * (2 : ℝ) ^ α * Htel * (R (j + 1)) ^ (α - μ)) *
          (c * R k) ^ μ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ μ *
          (R (j + 1)) ^ (α - μ) := by ring
  have h0_error (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |D.eval H0fun y| ≤ (CHHadj * K0) * N * (c * R k) ^ α := by
    have hy_norm : ‖y - x‖ < c * R k := by
      simpa [Metric.mem_ball, dist_eq_norm] using hyball
    have hs0 : 0 < c * R k := mul_pos hc (hRpos k)
    have hs1 : c * R k ≤ 1 := by
      calc
        c * R k ≤ 1 * R k := mul_le_mul_of_nonneg_right hc1 (hRpos k).le
        _ = R k := one_mul _
        _ ≤ 1 := hRle1 k
    have hRle_rt : R k ≤ rt := hRle_rt k
    have hdist : ‖y - x‖ < c_HH * rt := by
      have hle : c * R k ≤ c_HH * rt := by
        calc c * R k ≤ c * rt := mul_le_mul_of_nonneg_left hRle_rt hc.le
          _ ≤ c_HH * rt := mul_le_mul_of_nonneg_right hcHH hrtpos.le
      exact hy_norm.trans_le hle
    have hraw := h0_zero y hyreg (hy_pos hyreg) hdist
    have hraw2 : |D.eval H0fun y| ≤
        CHH * (‖y - x‖ / rt) ^ μ * rt⁻¹ ^ 2 * (K0 * N) := by
      exact hraw.trans (mul_le_mul_of_nonneg_left h0normN (by positivity))
    have hδle : ‖y - x‖ ≤ R k := by
      calc ‖y - x‖ ≤ c * R k := hy_norm.le
        _ ≤ R k := by nlinarith [hc1, hRpos k]
    have hdivpow : (‖y - x‖ / rt) ^ μ ≤ (c * R k) ^ α * (rt⁻¹) ^ μ := by
      have h1 : (‖y - x‖ / rt) ^ μ = ‖y - x‖ ^ μ * (rt⁻¹) ^ μ := by
        rw [div_eq_mul_inv,
          Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr hrtpos.le)]
      rw [h1]
      have h2 : ‖y - x‖ ^ μ ≤ (c * R k) ^ α := by
        calc ‖y - x‖ ^ μ ≤ (c * R k) ^ μ := Real.rpow_le_rpow (norm_nonneg _) hy_norm.le hμ0.le
          _ ≤ (c * R k) ^ α := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hαμ.le
      exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (inv_nonneg.mpr hrtpos.le) μ)
    have hfac : (‖y - x‖ / rt) ^ μ * rt⁻¹ ^ 2 ≤
        (c * R k) ^ α * (rt⁻¹) ^ (2 + μ) := by
      calc (‖y - x‖ / rt) ^ μ * rt⁻¹ ^ 2
          ≤ ((c * R k) ^ α * (rt⁻¹) ^ μ) * rt⁻¹ ^ 2 := by
            exact mul_le_mul_of_nonneg_right hdivpow (sq_nonneg _)
        _ = (c * R k) ^ α * ((rt⁻¹) ^ μ * (rt⁻¹) ^ 2) := by ring
        _ = (c * R k) ^ α * (rt⁻¹) ^ (2 + μ) := by
            have hpow : (rt⁻¹) ^ μ * (rt⁻¹) ^ 2 = (rt⁻¹) ^ (2 + μ) := by
              rw [← Real.rpow_natCast (rt⁻¹) 2, ← Real.rpow_add (by positivity : 0 < rt⁻¹)]
              congr 1; push_cast; ring
            rw [hpow]
    calc
      |D.eval H0fun y|
          ≤ CHH * ((c * R k) ^ α * (rt⁻¹) ^ (2 + μ)) * (K0 * N) := by
            refine hraw2.trans ?_
            have h1 : CHH * (‖y - x‖ / rt) ^ μ * rt⁻¹ ^ 2 ≤
                CHH * ((c * R k) ^ α * (rt⁻¹) ^ (2 + μ)) := by
              calc CHH * (‖y - x‖ / rt) ^ μ * rt⁻¹ ^ 2
                  = CHH * ((‖y - x‖ / rt) ^ μ * rt⁻¹ ^ 2) := by ring
                _ ≤ CHH * ((c * R k) ^ α * (rt⁻¹) ^ (2 + μ)) :=
                    mul_le_mul_of_nonneg_left hfac hCHH
            calc CHH * (‖y - x‖ / rt) ^ μ * rt⁻¹ ^ 2 * (K0 * N)
                = (CHH * (‖y - x‖ / rt) ^ μ * rt⁻¹ ^ 2) * (K0 * N) := by ring
              _ ≤ (CHH * ((c * R k) ^ α * (rt⁻¹) ^ (2 + μ))) * (K0 * N) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (CHHadj * K0) * N * (c * R k) ^ α := by dsimp [CHHadj]; ring
  have hHtelN : Htel ≤ √V1 * N := by
    dsimp [Htel]
    calc
      H * √V1 ≤ N * √V1 := mul_le_mul_of_nonneg_right hHN (Real.sqrt_nonneg _)
      _ = √V1 * N := mul_comm _ _
  have hgk_norm_sq (k : ℕ) :
      ‖gk k‖ ^ 2 ≤ (R k) ^ d * (Htel * (R k) ^ α) ^ 2 := by
    rw [m9_norm_sq_eq_radius_mul_scaledNormSq (hRpos k).ne' (gk k)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hgk_ae : (gk k : 𝔼 → ℝ) =ᵐ[volume.restrict (ball X (R k))] (g : 𝔼 → ℝ) :=
      (hgk k).1
    rw [m9_scaledNormSq_congr_ae hgk_ae]
    have hsqrt := hgtel (R k) (hRpos k) (hRle_rt k)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt (m9_scaledNormSq_nonneg (hRpos k) _)] at hsq
  have hw_norm_sq (k : ℕ) :
      ‖(w k).fst‖ ^ 2 ≤ (R k) ^ d * (CT * Htel * (R k) ^ (2 + α)) ^ 2 := by
    rw [m9_norm_sq_eq_radius_mul_scaledNormSq (hRpos k).ne' (w k).fst]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsqrt : √(scaledNormSq (w k).fst (ball X (R k)) (R k)) ≤
        CT * Htel * (R k) ^ (2 + α) := by
      simpa [R] using (hw k).2
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt (m9_scaledNormSq_nonneg (hRpos k) _)] at hsq
  have hWraw (k : ℕ) :
      IntegrableOn (fun y => D.eval (Wfun k) y ^ 2) (ball x (c_H * R k)) ∧
        ∫ y in ball x (c_H * R k), D.eval (Wfun k) y ^ 2 ≤
          CH * (‖gk k‖ ^ 2 + (R k)⁻¹ ^ 4 * ‖(w k).fst‖ ^ 2) := by
    exact hHess x (R k) (gk k) (w k) (Wfun k) (hRpos k)
      (hgk k).2 (hWfun k) D
  have hWint (k : ℕ) : IntegrableOn (fun y => D.eval (Wfun k) y ^ 2) (ball x (c * R k)) := by
    have hraw := hWraw k
    apply hraw.1.mono_set
    exact ball_subset_ball (mul_le_mul_of_nonneg_right hcH (hRpos k).le)
  have hWboundN (k : ℕ) :
      ∫ y in ball x (c * R k), D.eval (Wfun k) y ^ 2 ≤
        KW * N ^ 2 * (R k) ^ (d + 2 * α) := by
    have hraw := hWraw k
    have hsubc : ball x (c * R k) ⊆ ball x (c_H * R k) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right hcH (hRpos k).le)
    have hfirst : ∫ y in ball x (c * R k), D.eval (Wfun k) y ^ 2 ≤
        CH * (‖gk k‖ ^ 2 + (R k)⁻¹ ^ 4 * ‖(w k).fst‖ ^ 2) :=
      (setIntegral_mono_set hraw.1 (Eventually.of_forall fun y => sq_nonneg _)
        (Eventually.of_forall hsubc)).trans hraw.2
    have hsecond : ∫ y in ball x (c * R k), D.eval (Wfun k) y ^ 2 ≤
        CH * ((R k) ^ d * (Htel * (R k) ^ α) ^ 2 +
          (R k)⁻¹ ^ 4 * ((R k) ^ d * (CT * Htel * (R k) ^ (2 + α)) ^ 2)) := by
      apply hfirst.trans
      gcongr
      · exact hgk_norm_sq k
      · exact hw_norm_sq k
    have halgebra : ∫ y in ball x (c * R k), D.eval (Wfun k) y ^ 2 ≤
        CH * (Htel ^ 2 + (CT * Htel) ^ 2) * (R k) ^ (d + 2 * α) := by
      apply hsecond.trans
      rw [m9_hessian_algebra (hRpos k)]
      ring_nf
      exact le_rfl
    have hHtel_sq : Htel ^ 2 ≤ V1 * N ^ 2 := by
      calc
        Htel ^ 2 ≤ (√V1 * N) ^ 2 := pow_le_pow_left₀ (by positivity) hHtelN 2
        _ = V1 * N ^ 2 := by rw [mul_pow, Real.sq_sqrt hV10]
    have hCTH_sq : (CT * Htel) ^ 2 ≤ CT ^ 2 * V1 * N ^ 2 := by
      calc
        (CT * Htel) ^ 2 = CT ^ 2 * Htel ^ 2 := by ring
        _ ≤ CT ^ 2 * (V1 * N ^ 2) := mul_le_mul_of_nonneg_left hHtel_sq (sq_nonneg _)
        _ = CT ^ 2 * V1 * N ^ 2 := by ring
    apply halgebra.trans
    have hcoef : CH * (Htel ^ 2 + (CT * Htel) ^ 2) ≤
        CH * (V1 + CT ^ 2 * V1) * N ^ 2 := by
      calc
        CH * (Htel ^ 2 + (CT * Htel) ^ 2) ≤
            CH * ((V1 + CT ^ 2 * V1) * N ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hCH
          calc
            Htel ^ 2 + (CT * Htel) ^ 2 ≤ V1 * N ^ 2 + CT ^ 2 * V1 * N ^ 2 :=
              add_le_add hHtel_sq hCTH_sq
            _ = (V1 + CT ^ 2 * V1) * N ^ 2 := by ring
        _ = CH * (V1 + CT ^ 2 * V1) * N ^ 2 := by ring
    calc
      CH * (Htel ^ 2 + (CT * Htel) ^ 2) * (R k) ^ (d + 2 * α)
          ≤ (CH * (V1 + CT ^ 2 * V1) * N ^ 2) * (R k) ^ (d + 2 * α) := by
            gcongr
      _ = KW * N ^ 2 * (R k) ^ (d + 2 * α) := by dsimp [KW]

  have hG_error_ratio : ∀ {k j : ℕ}, j < k → ∀ {y : RealConeModel κ ι},
      y ∈ regularModel κ ι → y ∈ ball x (c * R k) →
      |D.eval (Gfun j) y| ≤
        (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α *
          ((R k) / (R (j + 1))) ^ (μ - α) := by
    intro k j hj y hyreg hyball
    calc
      |D.eval (Gfun j) y| ≤
          (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ μ *
            (R (j + 1)) ^ (α - μ) := hG_error hj hyreg hyball
      _ = (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α *
            ((c * R k) / (R (j + 1))) ^ (μ - α) := by
        have hidentity := m9_error_ratio_algebra (a := c * R k) (b := R (j + 1))
          (α := α) (μ := μ) (mul_pos hc (hRpos k)) (hRpos (j + 1))
        linear_combination (4 * CHH * CT * (2 : ℝ) ^ α * Htel) * hidentity
      _ ≤ (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α *
            ((R k) / (R (j + 1))) ^ (μ - α) := by
        have hratio : (c * R k) / (R (j + 1)) ≤ (R k) / (R (j + 1)) := by
          apply div_le_div_of_nonneg_right _ (hRpos (j + 1)).le
          simpa using mul_le_mul_of_nonneg_right hc1 (hRpos k).le
        have hpow := Real.rpow_le_rpow (by positivity) hratio (sub_nonneg.mpr hαμ.le)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hcRpow (k : ℕ) : (c * R k) ^ α ≤ (R k) ^ α := by
    apply Real.rpow_le_rpow (by positivity) _ hα0.le
    simpa using mul_le_mul_of_nonneg_right hc1 (hRpos k).le
  have hG_sum_raw (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |∑ j ∈ Finset.range k, D.eval (Gfun j) y| ≤
        (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α * (1 - qδ)⁻¹ := by
    calc
      |∑ j ∈ Finset.range k, D.eval (Gfun j) y| ≤
          ∑ j ∈ Finset.range k, |D.eval (Gfun j) y| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k, (4 * CHH * CT * (2 : ℝ) ^ α) * Htel *
            (c * R k) ^ α * ((R k) / (R (j + 1))) ^ (μ - α) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hG_error_ratio (Finset.mem_range.mp hj) hyreg hyball
      _ = (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α *
            ∑ j ∈ Finset.range k, qδ ^ (k - 1 - j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hratio_eq : (R k) / (R (j + 1)) =
            (1 / 2 : ℝ) ^ k / (1 / 2 : ℝ) ^ (j + 1) := by
          rw [hR_eq_div k, hR_eq_div (j + 1)]
          field_simp [hrtpos.ne']
        have hr : ((R k) / (R (j + 1))) ^ (μ - α) = qδ ^ (k - 1 - j) := by
          rw [hratio_eq]
          exact m9_ratio_rpow_half (Finset.mem_range.mp hj) (μ - α)
        rw [hr]
      _ ≤ (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α * (1 - qδ)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (m9_sum_range_reflect_geometric_le hqδ0.le hqδ1 k) (by positivity)
  have hG_sum_N (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |∑ j ∈ Finset.range k, D.eval (Gfun j) y| ≤
        ((4 * CHH * CT * (2 : ℝ) ^ α) * √V1 * (1 - qδ)⁻¹) * N * (R k) ^ α := by
    calc
      |∑ j ∈ Finset.range k, D.eval (Gfun j) y| ≤
          (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α * (1 - qδ)⁻¹ :=
        hG_sum_raw k hyreg hyball
      _ ≤ (4 * CHH * CT * (2 : ℝ) ^ α) * (√V1 * N) * (R k) ^ α * (1 - qδ)⁻¹ := by
        have hmul := mul_le_mul hHtelN (hcRpow k) (by positivity) (by positivity)
        have hA : 0 ≤ (4 * CHH * CT * (2 : ℝ) ^ α) * (1 - qδ)⁻¹ := by positivity
        calc
          (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α * (1 - qδ)⁻¹ =
              ((4 * CHH * CT * (2 : ℝ) ^ α) * (1 - qδ)⁻¹) *
                (Htel * (c * R k) ^ α) := by ring
          _ ≤ ((4 * CHH * CT * (2 : ℝ) ^ α) * (1 - qδ)⁻¹) *
                ((√V1 * N) * (R k) ^ α) := mul_le_mul_of_nonneg_left hmul hA
          _ = (4 * CHH * CT * (2 : ℝ) ^ α) * (√V1 * N) * (R k) ^ α * (1 - qδ)⁻¹ := by
            ring
      _ = ((4 * CHH * CT * (2 : ℝ) ^ α) * √V1 * (1 - qδ)⁻¹) * N * (R k) ^ α := by
        ring
  have h0_error_N (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |D.eval H0fun y| ≤ (CHHadj * K0) * N * (R k) ^ α := by
    calc
      |D.eval H0fun y| ≤ (CHHadj * K0) * N * (c * R k) ^ α :=
        h0_error k hyreg hyball
      _ ≤ (CHHadj * K0) * N * (R k) ^ α :=
        mul_le_mul_of_nonneg_left (hcRpow k) (by positivity)
  have hharm_error (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |D.eval H0fun y - ∑ j ∈ Finset.range k, D.eval (Gfun j) y| ≤
        Econst * N * (R k) ^ α := by
    calc
      |D.eval H0fun y - ∑ j ∈ Finset.range k, D.eval (Gfun j) y| ≤
          |D.eval H0fun y| + |∑ j ∈ Finset.range k, D.eval (Gfun j) y| := by
        simpa [sub_eq_add_neg] using
          abs_add_le (D.eval H0fun y) (-∑ j ∈ Finset.range k, D.eval (Gfun j) y)
      _ ≤ (CHHadj * K0) * N * (R k) ^ α +
            ((4 * CHH * CT * (2 : ℝ) ^ α) * √V1 * (1 - qδ)⁻¹) * N * (R k) ^ α :=
        add_le_add (h0_error_N k hyreg hyball) (hG_sum_N k hyreg hyball)
      _ = Econst * N * (R k) ^ α := by dsimp [Econst, KE]; ring
  have hV_eval {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' ball X rt ∩ regularModel κ ι) :
      D.eval Vfun y = D.eval U y - f x * D.eval qfun y := by
    dsimp [Vfun, qfun]
    exact IsRep.eval_sub_smul isOpen_ball (swarm_IsRep_restrict hballX hU)
      (swarm_IsRep_restrict hballX hpq_rep) (f x) hy D
  have hq_eval {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
      D.eval qfun y = 0 := by
    change D.apply (fun c' : PolarPoint κ ι => quadFn cc Q c'.toModel) (polarOf y) = 0
    exact mixed_apply_quadFn_zero hDmix cc Q (polarOf y)
  have hpoint_eq (k : ℕ) {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' Ω k ∩ regularModel κ ι)
      (hyball : y ∈ ball x (c * R k)) :
      D.eval U y = D.eval (Wfun k) y +
        (D.eval H0fun y - ∑ j ∈ Finset.range k, D.eval (Gfun j) y) := by
    have hd := hdecomp k hy
    have hy1 : y ∈ coordIso e ⁻¹' ball X rt ∩ regularModel κ ι :=
      ⟨hΩsub0 k hy.1, hy.2⟩
    rw [hV_eval hy1, hq_eval hy.2, mul_zero, sub_zero] at hd
    rw [hd]
    ring
  have hpoint_bound (k : ℕ) {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' Ω k ∩ regularModel κ ι)
      (hyball : y ∈ ball x (c * R k)) :
      |D.eval U y| ≤ |D.eval (Wfun k) y| + Econst * N * (R k) ^ α := by
    rw [hpoint_eq k hy hyball]
    calc
      |D.eval (Wfun k) y +
          (D.eval H0fun y - ∑ j ∈ Finset.range k, D.eval (Gfun j) y)| ≤
          |D.eval (Wfun k) y| +
            |D.eval H0fun y - ∑ j ∈ Finset.range k, D.eval (Gfun j) y| :=
        abs_add_le _ _
      _ ≤ |D.eval (Wfun k) y| + Econst * N * (R k) ^ α :=
        add_le_add le_rfl (hharm_error k hy.2 hyball)
  intro ρ hρ0 hρc
  have hρc' : ρ ≤ c * rt := hρc
  obtain ⟨k, hkρ0, hkcompare0⟩ :=
    m9_exists_half_pow_scale hρ0 (mul_pos hc hrtpos) hρc'
  have hRpow : R k = rt * (1 / 2 : ℝ) ^ k := hR_eq_div k
  have hkρ : ρ ≤ c * R k := by
    rw [hRpow]
    simpa [mul_assoc] using hkρ0
  have hkcompare : R k < 2 * ρ / c := by
    rw [hRpow]
    have hmul := mul_lt_mul_of_pos_left hkcompare0 hrtpos
    have heqR : rt * (2 * ρ / (c * rt)) = 2 * ρ / c := by
      field_simp [hrtpos.ne', hc.ne']
    rwa [heqR] at hmul
  have hball : ball x ρ ⊆ ball x (c * R k) := ball_subset_ball hkρ
  have hρR : ρ ≤ R k := by
    calc
      ρ ≤ c * R k := hkρ
      _ ≤ 1 * R k := mul_le_mul_of_nonneg_right hc1 (hRpos k).le
      _ = R k := one_mul _
  have hρ1 : ρ ≤ 1 := hρR.trans (hRle1 k)
  have hscale : R k ≤ (2 / c) * ρ := by
    calc
      R k ≤ 2 * ρ / c := hkcompare.le
      _ = (2 / c) * ρ := by ring
  have hscalepow : (R k) ^ (d + 2 * α) ≤ Kscale * ρ ^ (d + 2 * α) := by
    dsimp [Kscale]
    rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / c) (by positivity : (0 : ℝ) ≤ ρ)]
    exact Real.rpow_le_rpow (hRpos k).le hscale (by positivity)
  have hvol : (volume (ball x ρ)).toReal ≤ Vm * (R k) ^ d := by
    calc
      (volume (ball x ρ)).toReal ≤ (volume (ball x (R k))).toReal :=
        ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball hρR))
      _ = (R k) ^ d * (volume (ball (0 : RealConeModel κ ι) 1)).toReal :=
        volume_ball_model_real e x (hRpos k)
      _ = Vm * (R k) ^ d := by dsimp [Vm]; ring
  have hρsubset : ball x ρ ⊆ coordIso e ⁻¹' ball (0 : 𝔼) 2 := by
    intro y hy
    have hy' : ‖y - x‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have htri := norm_add_le (y - x) x
    rw [sub_add_cancel] at htri
    have hynorm : ‖y‖ < 2 := by linarith
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, (coordIso e).norm_map]
    exact hynorm
  have hmeas : AEStronglyMeasurable (D.eval U) (volume.restrict (ball x ρ)) :=
    m9_aestronglyMeasurable_eval (Ω := ball (0 : 𝔼) 2) isOpen_ball hU D hρsubset
  have hWρ : IntegrableOn (fun y => D.eval (Wfun k) y ^ 2) (ball x ρ) :=
    (hWint k).mono_set hball
  have hae : ∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι := by
    rw [show (∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι) ↔
      ∀ᵐ y : RealConeModel κ ι, ∀ a, y.cone a ≠ 0 from Iff.rfl, ae_all_iff]
    exact fun a => ae_cone_ne_zero a
  have hnae : ∀ᵐ y ∂volume.restrict (ball x ρ),
      |D.eval U y| ≤ |D.eval (Wfun k) y| + Econst * N * (R k) ^ α := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem isOpen_ball.measurableSet]
      with y hyreg hyρ
    have hyR : y ∈ ball x (R k) := (ball_subset_ball hρR) hyρ
    have hyE : coordIso e y ∈ ball X (R k) := by
      simpa [X, Metric.mem_ball] using hyR
    have hyΩ : y ∈ coordIso e ⁻¹' Ω k := by
      change coordIso e y ∈ ball X (R k)
      exact hyE
    exact hpoint_bound k ⟨hyΩ, hyreg⟩ (hball hyρ)
  obtain ⟨hint, hintbound⟩ := m9_integrableOn_sq_and_integral_le hmeas hWρ
    measure_ball_lt_top.ne (by positivity) hnae
  refine ⟨hint, ?_⟩
  have hWρbound : ∫ y in ball x ρ, D.eval (Wfun k) y ^ 2 ≤
      KW * N ^ 2 * (R k) ^ (d + 2 * α) :=
    (setIntegral_mono_set (hWint k) (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hball)).trans (hWboundN k)
  have hE_sq : 2 * (Econst * N * (R k) ^ α) ^ 2 * (Vm * (R k) ^ d) =
      KI * N ^ 2 * (R k) ^ (d + 2 * α) := by
    dsimp [KI]
    rw [m9_rpow_dimension_add (hRpos k)]
    ring
  calc
    ∫ y in ball x ρ, D.eval U y ^ 2 ≤
        2 * (∫ y in ball x ρ, D.eval (Wfun k) y ^ 2) +
          2 * (Econst * N * (R k) ^ α) ^ 2 * (volume (ball x ρ)).toReal := hintbound
    _ ≤ 2 * (KW * N ^ 2 * (R k) ^ (d + 2 * α)) +
          2 * (Econst * N * (R k) ^ α) ^ 2 * (Vm * (R k) ^ d) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hWρbound (by norm_num)
      · exact mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = 2 * (KW * N ^ 2 * (R k) ^ (d + 2 * α)) +
          KI * N ^ 2 * (R k) ^ (d + 2 * α) := by rw [hE_sq]
    _ = (2 * KW + KI) * N ^ 2 * (R k) ^ (d + 2 * α) := by ring
    _ ≤ (2 * KW + KI) * N ^ 2 * (Kscale * ρ ^ (d + 2 * α)) :=
      mul_le_mul_of_nonneg_left hscalepow (by positivity)
    _ = Kint * N ^ 2 * ρ ^ (d + 2 * α) := by dsimp [Kint]; ring
    _ ≤ Cstar ^ 2 * N ^ 2 * ρ ^ (d + 2 * α) := by
      have hK_C : Kint ≤ Cstar ^ 2 := by
        have := m9_le_sq_one_add hKint (by norm_num : (0 : ℝ) ≤ 0)
        simpa [Cstar] using this
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK_C (sq_nonneg N)) (Real.rpow_nonneg hρ0.le _)
    _ = (Cstar * N * ρ ^ α) ^ 2 * ρ ^ d := by
      rw [m9_rpow_dimension_add hρ0]
      ring


/-- Convenience wrapper: pointwise harmonic zero bound on partial strata. -/
theorem harmonic_partial_mixed_zeroBound [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a0 : κ) (p : RealConeModel κ ι) (R : ℝ), 0 < R →
        (∀ b, p.cone b ≠ 0 → 2 * R ≤ ‖p.cone b‖) → p.cone a0 = 0 →
        ∀ (h : L2Pair volume (Metric.ball (coordIso e p) R))
          (U : RealConeModel κ ι → ℝ),
          (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
          ∀ D : D2Op β ι, MixedAtCone a0 D →
          ∀ y ∈ regularModel κ ι, 0 < ‖y - p‖ → ‖y - p‖ < R / 4 →
            |D.eval U y| ≤
              C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
                √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) :=
  harmonic_partial_mixed_zeroBound_all hd (Fintype.card κ) rfl β hβ e hμ0 hμ1 hμ

set_option maxHeartbeats 4000000 in
/-- **Remark 5.2 on a partial stratum: the Campanato constant vanishes.**  If
`x.cone a0 = 0` and `D` is a mixed operator involving `a0`, then any constant `τ`
satisfying the Campanato-like small-ball estimate at `x` for `D.eval U` must be `0`. -/
theorem weak_partialStrata_campanatoConstant_eq_zero [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (hα0 : 0 < α) (hαμ : α < μ) :
    ∀ {f : RealConeModel κ ι → ℝ}
      {F : Lp ℝ 2 (volume.restrict (Metric.ball (0 : 𝔼) 2))}
      {u : L2Pair volume (Metric.ball (0 : 𝔼) 2)}
      {U : RealConeModel κ ι → ℝ},
      (∃ H₀ : ℝ, ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 2,
        ∀ z ∈ Metric.ball (0 : RealConeModel κ ι) 2,
          |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι)
            (ConeProduct.mk z) ^ α) →
      (F : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) 2)]
        (fun x => f ((coordIso e).symm x)) →
      (coneCoeff β e).IsWeakSolution (-F) u → IsRep e u U →
      ∀ (x : RealConeModel κ ι), x ∈ Metric.ball (0 : RealConeModel κ ι) 1 →
      ∀ (a0 : κ), x.cone a0 = 0 →
      ∀ {H : ℝ}, 0 ≤ H →
      (∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
        |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι)
          (ConeProduct.mk y) ^ α) →
      ∀ {D : D2Op β ι}, MixedAtCone a0 D →
      ∀ {τ C₁ r₁ : ℝ}, 0 < r₁ →
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ r₁ →
        IntegrableOn (fun y => (D.eval U y - τ) ^ 2) (Metric.ball x ρ) ∧
        ∫ y in Metric.ball x ρ, (D.eval U y - τ) ^ 2 ≤
          (C₁ * ρ ^ α) ^ 2 * ρ ^ d) →
      τ = 0 := by
  classical
  intro f F u U hf hF hu hU x hx a0 hxcone0 H hH hfx D hD τ C₁ r₁ hr₁ hτ
  obtain ⟨C₀, r₀, hC₀, hr₀, hzero⟩ :=
    weak_partial_mixed_zeroBound_at hd β hβ e hμ1 hμ hα0 hαμ x hx a0 hxcone0
  have hcard : Fintype.card (RealConeIndex κ ι) = d := by simpa using Fintype.card_congr e
  haveI : Nonempty (RealConeIndex κ ι) :=
    Fintype.card_pos_iff.mp (by rw [hcard]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  haveI : Nontrivial (RealConeModel κ ι) := inferInstance
  set N : ℝ := |f x| + H + ‖u.fst‖ with hNdef
  have hN0 : 0 ≤ N := by rw [hNdef]; positivity
  set V : ℝ := (volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal with hVdef
  have hVpos : 0 < V := m7_volume_ball01_pos
  set m : ℝ := min r₀ r₁ with hmdef
  have hm0 : 0 < m := lt_min hr₀ hr₁
  have hmr₀ : m ≤ r₀ := min_le_left _ _
  have hmr₁ : m ≤ r₁ := min_le_right _ _
  have hmain : ∀ ρ : ℝ, 0 < ρ → ρ ≤ m →
      τ ^ 2 ≤ (2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) / V) * (ρ ^ α) ^ 2 := by
    intro ρ hρ0 hρm
    obtain ⟨hint0, hbound0⟩ :=
      hzero f F u U hf hF hu hU H hH hfx D hD ρ hρ0 (hρm.trans hmr₀)
    obtain ⟨hintτ, hboundτ⟩ := hτ ρ hρ0 (hρm.trans hmr₁)
    have hIntConst : IntegrableOn (fun _ : RealConeModel κ ι => τ ^ 2) (Metric.ball x ρ) volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hIntRHS : IntegrableOn (fun y => 2 * D.eval U y ^ 2 + 2 * (D.eval U y - τ) ^ 2)
        (Metric.ball x ρ) volume := (hint0.const_mul 2).add (hintτ.const_mul 2)
    have hpt : ∀ y : RealConeModel κ ι,
        τ ^ 2 ≤ 2 * D.eval U y ^ 2 + 2 * (D.eval U y - τ) ^ 2 := by
      intro y
      nlinarith [sq_nonneg (D.eval U y + (D.eval U y - τ))]
    have hIntLe : ∫ y in Metric.ball x ρ, τ ^ 2 ≤
        ∫ y in Metric.ball x ρ, (2 * D.eval U y ^ 2 + 2 * (D.eval U y - τ) ^ 2) :=
      integral_mono hIntConst hIntRHS hpt
    have hConstInt : ∫ y in Metric.ball x ρ, τ ^ 2 =
        τ ^ 2 * (volume (Metric.ball x ρ)).toReal := by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
    have hRHSInt : ∫ y in Metric.ball x ρ,
          (2 * D.eval U y ^ 2 + 2 * (D.eval U y - τ) ^ 2) =
        2 * (∫ y in Metric.ball x ρ, D.eval U y ^ 2) +
          2 * (∫ y in Metric.ball x ρ, (D.eval U y - τ) ^ 2) := by
      rw [integral_add (hint0.const_mul 2) (hintτ.const_mul 2),
        integral_const_mul, integral_const_mul]
    have hineq : τ ^ 2 * (volume (Metric.ball x ρ)).toReal ≤
        2 * ((C₀ * N * ρ ^ α) ^ 2 * ρ ^ d) +
          2 * ((C₁ * ρ ^ α) ^ 2 * ρ ^ d) := by
      calc
        τ ^ 2 * (volume (Metric.ball x ρ)).toReal
            = ∫ y in Metric.ball x ρ, τ ^ 2 := hConstInt.symm
        _ ≤ ∫ y in Metric.ball x ρ, (2 * D.eval U y ^ 2 +
              2 * (D.eval U y - τ) ^ 2) := hIntLe
        _ = 2 * (∫ y in Metric.ball x ρ, D.eval U y ^ 2) +
              2 * (∫ y in Metric.ball x ρ, (D.eval U y - τ) ^ 2) := hRHSInt
        _ ≤ 2 * ((C₀ * N * ρ ^ α) ^ 2 * ρ ^ d) +
              2 * ((C₁ * ρ ^ α) ^ 2 * ρ ^ d) := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_left hbound0 (by norm_num)
              · exact mul_le_mul_of_nonneg_left hboundτ (by norm_num)
    rw [volume_ball_model_real e x hρ0, ← hVdef] at hineq
    have hρdpos : 0 < ρ ^ d := pow_pos hρ0 d
    have hRHSrew : 2 * ((C₀ * N * ρ ^ α) ^ 2 * ρ ^ d) +
          2 * ((C₁ * ρ ^ α) ^ 2 * ρ ^ d) =
        (2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) * (ρ ^ α) ^ 2) * ρ ^ d := by ring
    rw [hRHSrew] at hineq
    have hineq' : (τ ^ 2 * V) * ρ ^ d ≤
        (2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) * (ρ ^ α) ^ 2) * ρ ^ d := by
      calc
        (τ ^ 2 * V) * ρ ^ d = τ ^ 2 * (ρ ^ d * V) := by ring
        _ ≤ 2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) * (ρ ^ α) ^ 2 * ρ ^ d := hineq
        _ = (2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) * (ρ ^ α) ^ 2) * ρ ^ d := by ring
    have hcancel := le_of_mul_le_mul_right hineq' hρdpos
    -- hcancel : τ^2 * V ≤ 2*((C0 N)^2+(C1 N)^2) * (ρ^α)^2
    calc τ ^ 2 ≤ (2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) * (ρ ^ α) ^ 2) / V := by
          rw [le_div_iff₀ hVpos]
          simpa [mul_comm] using hcancel
      _ = (2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) / V) * (ρ ^ α) ^ 2 := by ring
  set Bconst : ℝ := 2 * ((C₀ * N) ^ 2 + (C₁) ^ 2) / V with hBdef
  have hB0 : 0 ≤ Bconst := by rw [hBdef]; positivity
  set ρs : ℕ → ℝ := fun n => m * (1 / 2 : ℝ) ^ n with hρsdef
  have hρs_pos : ∀ n : ℕ, 0 < ρs n := by
    intro n; rw [hρsdef]; positivity
  have hρs_le : ∀ n : ℕ, ρs n ≤ m := by
    intro n
    rw [hρsdef]
    have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hpow0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hseq0 : Tendsto (fun n : ℕ => ρs n) atTop (𝓝 0) := by
    have h := hpow0.const_mul m
    simpa [hρsdef, Function.comp_def] using h
  have hrpow0 : Tendsto (fun n : ℕ => (ρs n) ^ α) atTop (𝓝 0) := by
    have h := (Real.continuous_rpow_const hα0.le).continuousAt.tendsto.comp hseq0
    simpa [Function.comp_def, Real.zero_rpow hα0.ne'] using h
  have hsq0 : Tendsto (fun n : ℕ => ((ρs n) ^ α) ^ 2) atTop (𝓝 0) := by
    have h := hrpow0.mul hrpow0
    simpa [pow_two] using h
  have htend0 : Tendsto (fun n : ℕ => Bconst * ((ρs n) ^ α) ^ 2) atTop (𝓝 0) := by
    have h := hsq0.const_mul Bconst
    simpa using h
  by_contra hne
  have hτ2pos : 0 < τ ^ 2 := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, Bconst * ((ρs n) ^ α) ^ 2 < τ ^ 2 :=
    htend0.eventually (Iio_mem_nhds hτ2pos)
  obtain ⟨n, hn⟩ := hev.exists
  have hb := hmain (ρs n) (hρs_pos n) (hρs_le n)
  linarith





set_option maxHeartbeats 4000000 in
/-- **Remark 5.2 on a partial stratum: vanishing of every continuous representative.**
If `g` is continuous at `x` with `x.cone a0 = 0` and agrees a.e. on the unit ball with
`D.eval U` for a mixed operator `D` involving `a0`, then `g x = 0`. -/
theorem weak_partialStrata_continuousRep_eq_zero [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (hα0 : 0 < α) (hαμ : α < μ) :
    ∀ {f : RealConeModel κ ι → ℝ}
      {F : Lp ℝ 2 (volume.restrict (Metric.ball (0 : 𝔼) 2))}
      {u : L2Pair volume (Metric.ball (0 : 𝔼) 2)}
      {U : RealConeModel κ ι → ℝ},
      (∃ H₀ : ℝ, ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 2,
        ∀ z ∈ Metric.ball (0 : RealConeModel κ ι) 2,
          |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι)
            (ConeProduct.mk z) ^ α) →
      (F : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) 2)]
        (fun x => f ((coordIso e).symm x)) →
      (coneCoeff β e).IsWeakSolution (-F) u → IsRep e u U →
      ∀ (x : RealConeModel κ ι), x ∈ Metric.ball (0 : RealConeModel κ ι) 1 →
      ∀ (a0 : κ), x.cone a0 = 0 →
      ∀ {H : ℝ}, 0 ≤ H →
      (∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
        |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι)
          (ConeProduct.mk y) ^ α) →
      ∀ {D : D2Op β ι}, MixedAtCone a0 D →
      ∀ {g : RealConeModel κ ι → ℝ}, ContinuousAt g x →
      g =ᵐ[volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1)] D.eval U →
      g x = 0 := by
  classical
  intro f F u U hf hF hu hU x hx a0 hxcone0 H hH hfx D hD g hgcont hg
  obtain ⟨C₀, r₀, hC₀, hr₀, hzero⟩ :=
    weak_partial_mixed_zeroBound_at hd β hβ e hμ1 hμ hα0 hαμ x hx a0 hxcone0
  have hcard : Fintype.card (RealConeIndex κ ι) = d := by
    simpa using Fintype.card_congr e
  haveI : Nonempty (RealConeIndex κ ι) :=
    Fintype.card_pos_iff.mp (by rw [hcard]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  haveI : Nontrivial (RealConeModel κ ι) := inferInstance
  have hfin : Module.finrank ℝ (RealConeModel κ ι) = d := by
    rw [finrank_euclideanSpace, Fintype.card_congr e, Fintype.card_fin]
  set N : ℝ := |f x| + H + ‖u.fst‖ with hNdef
  have hN0 : 0 ≤ N := by rw [hNdef]; positivity
  set V0 : ℝ := (volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal with hV0def
  have hV0pos : 0 < V0 := m7_volume_ball01_pos
  have hxnorm : ‖x‖ < 1 := by simpa using hx
  set R : ℝ := min r₀ (1 - ‖x‖) with hRdef
  have hRpos : 0 < R := lt_min hr₀ (by linarith)
  have hRr₀ : R ≤ r₀ := min_le_left _ _
  have hRle : R ≤ 1 - ‖x‖ := min_le_right _ _
  have hball1 : Metric.ball x R ⊆ Metric.ball (0 : RealConeModel κ ι) 1 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    have hy' : ‖y - x‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have htri := norm_add_le (y - x) x
    rw [sub_add_cancel] at htri
    linarith
  have hball2 : Metric.ball x R ⊆ Metric.ball (0 : RealConeModel κ ι) 2 :=
    hball1.trans (Metric.ball_subset_ball (by norm_num))
  have hpre2 : Metric.ball (0 : RealConeModel κ ι) 2 =
      (coordIso e) ⁻¹' Metric.ball (0 : 𝔼) 2 := by
    rw [← map_zero (coordIso e), swarm_preimage_ball_coordIso]
  set Cavg : ℝ := C₀ * N / Real.sqrt V0 with hCavgdef
  have hCavg0 : 0 ≤ Cavg := by rw [hCavgdef]; positivity
  have hAvg_bound : ∀ r : ℝ, 0 < r → r ≤ R →
      |m7Avg g (Metric.ball x r)| ≤ Cavg * r ^ α := by
    intro r hr hrR
    have hr0 : r ≤ r₀ := hrR.trans hRr₀
    obtain ⟨hintD2, hboundD2⟩ :=
      hzero f F u U hf hF hu hU H hH hfx D hD r hr hr0
    have hmeasD : AEStronglyMeasurable (D.eval U) (volume.restrict (Metric.ball x r)) := by
      have hsub : Metric.ball x r ⊆ (coordIso e) ⁻¹' Metric.ball (0 : 𝔼) 2 := by
        rw [← hpre2]
        exact (Metric.ball_subset_ball hrR).trans hball2
      exact m9_aestronglyMeasurable_eval (Ω := Metric.ball (0 : 𝔼) 2)
        isOpen_ball hU D hsub
    have hmemD2 : MemLp (D.eval U) 2 (volume.restrict (Metric.ball x r)) :=
      (memLp_two_iff_integrable_sq hmeasD).mpr hintD2
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hintD : IntegrableOn (D.eval U) (Metric.ball x r) volume :=
      hmemD2.integrable (by norm_num)
    have hae_g : g =ᵐ[volume.restrict (Metric.ball x r)] D.eval U :=
      ae_restrict_of_ae_restrict_of_subset ((Metric.ball_subset_ball hrR).trans hball1) hg
    have hAvg_eq : m7Avg g (Metric.ball x r) = m7Avg (D.eval U) (Metric.ball x r) := by
      unfold m7Avg
      rw [setAverage_eq, setAverage_eq]
      congr 1
      exact integral_congr_ae hae_g
    rw [hAvg_eq]
    have hle_avg := m7_abs_avg_sub_le (g := D.eval U) (x := x) (r := r) hr hintD hintD2 0
    simp only [sub_zero] at hle_avg
    have hScaled_le : m7ScaledNormSq (D.eval U) (Metric.ball x r) r ≤
        (C₀ * N * r ^ α) ^ 2 := by
      unfold m7ScaledNormSq
      rw [hfin]
      calc
        (r ^ d)⁻¹ * ∫ y in Metric.ball x r, D.eval U y ^ 2
            ≤ (r ^ d)⁻¹ * ((C₀ * N * r ^ α) ^ 2 * r ^ d) :=
              mul_le_mul_of_nonneg_left hboundD2 (inv_nonneg.mpr (pow_nonneg hr.le d))
        _ = (C₀ * N * r ^ α) ^ 2 := by
              field_simp [pow_ne_zero d hr.ne']
    have havg_sq_eq : (⨍ y in Metric.ball x r, D.eval U y ^ 2 ∂volume) =
        m7ScaledNormSq (D.eval U) (Metric.ball x r) r / V0 := by
      have h := m7_scaledNormSq_eq_mul_avgSq (f := D.eval U) (x := x) (r := r) hr
      rw [← hV0def] at h
      rw [h]
      field_simp [hV0pos.ne']
    have hsqrt_le : Real.sqrt (⨍ y in Metric.ball x r, D.eval U y ^ 2 ∂volume) ≤
        Cavg * r ^ α := by
      rw [havg_sq_eq]
      have hdivle : m7ScaledNormSq (D.eval U) (Metric.ball x r) r / V0 ≤
          (C₀ * N * r ^ α) ^ 2 / V0 :=
        div_le_div_of_nonneg_right hScaled_le hV0pos.le
      calc
        Real.sqrt (m7ScaledNormSq (D.eval U) (Metric.ball x r) r / V0)
            ≤ Real.sqrt ((C₀ * N * r ^ α) ^ 2 / V0) := Real.sqrt_le_sqrt hdivle
        _ = C₀ * N * r ^ α / Real.sqrt V0 := by
              rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
        _ = Cavg * r ^ α := by rw [hCavgdef]; ring
    exact hle_avg.trans hsqrt_le
  -- `MemLp` of `g` on all small balls, from the zero estimate
  have hgmem : ∀ r : ℝ, 0 < r → r ≤ R → MemLp g 2 (volume.restrict (Metric.ball x r)) := by
    intro r hr hrR
    have hr0 : r ≤ r₀ := hrR.trans hRr₀
    obtain ⟨hintD2, -⟩ :=
      hzero f F u U hf hF hu hU H hH hfx D hD r hr hr0
    have hsub : Metric.ball x r ⊆ (coordIso e) ⁻¹' Metric.ball (0 : 𝔼) 2 := by
      rw [← hpre2]
      exact (Metric.ball_subset_ball hrR).trans hball2
    have hmeasD := m9_aestronglyMeasurable_eval (Ω := Metric.ball (0 : 𝔼) 2)
      isOpen_ball hU D hsub
    have hmemD2 : MemLp (D.eval U) 2 (volume.restrict (Metric.ball x r)) :=
      (memLp_two_iff_integrable_sq hmeasD).mpr hintD2
    have hae_g : g =ᵐ[volume.restrict (Metric.ball x r)] D.eval U :=
      ae_restrict_of_ae_restrict_of_subset ((Metric.ball_subset_ball hrR).trans hball1) hg
    exact hmemD2.ae_eq hae_g.symm
  have havg_cont := m7_tendsto_avg_continuousAt (g := g) (x := x) (R := R)
    hRpos hgmem hgcont
  have htend_bound : Tendsto (fun r : ℝ => Cavg * r ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ => r ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hα0.le).continuousAt (x := (0 : ℝ))).tendsto
      have h' := h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [Real.zero_rpow hα0.ne'] using h'
    have h := hpow.const_mul Cavg
    simpa using h
  have htend_zero : Tendsto (fun r : ℝ => m7Avg g (Metric.ball x r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend_bound ε hε
    refine ⟨min δ₁ R, lt_min hδ₁pos hRpos, ?_⟩
    intro r hrpos hrδ
    have hrpos' : 0 < r := hrpos
    have hrδ' : r < min δ₁ R := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hrpos'] at hrδ
      exact hrδ
    have hrR : r ≤ R := (le_of_lt hrδ').trans (min_le_right _ _)
    have hrδ₁ : dist r 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hrpos']
      exact lt_of_lt_of_le hrδ' (min_le_left _ _)
    have hupper := hδ₁ (x := r) hrpos hrδ₁
    rw [Real.dist_eq, sub_zero] at hupper
    have hnonneg : 0 ≤ Cavg * r ^ α := by positivity
    rw [abs_of_nonneg hnonneg] at hupper
    have hbound := hAvg_bound r hrpos' hrR
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt hbound hupper
  exact tendsto_nhds_unique havg_cont htend_zero






/-! ### First-order operators and Remark 5.3 -/

section FirstOrder
open ConicalKahler.Sobolev.SwarmM2

/-- The first-order operators of Remark 5.3: the frame derivatives
`∂_{r_a}`, `(β_a r_a)⁻¹ ∂_{θ_a}` and `∂_{s_i}`. -/
inductive D1Op (β : κ → ConeAngle) (ι : Type) where
  | r (a : κ)
  | θ (a : κ)
  | s (i : ι)

namespace D1Op

variable {β : κ → ConeAngle}

/-- The underlying polar coordinate variable of a first-order operator. -/
def toVar : D1Op β ι → ConeVar κ ι
  | .r a => .r a
  | .θ a => .θ a
  | .s i => .s i

/-- Action on functions of the real model by the orthonormal frame derivative. -/
noncomputable def apply (D : D1Op β ι) (U : RealConeModel κ ι → ℝ)
    (y : RealConeModel κ ι) : ℝ :=
  frameD β D.toVar U y

/-- Operators whose derivative is in the direction of the cone factor `a0`
(normal to the stratum `{y | y.cone a0 = 0}`). -/
def IsNormalAt (a0 : κ) : D1Op β ι → Prop
  | .r a => a = a0
  | .θ a => a = a0
  | .s _ => False

@[simp] lemma isNormalAt_r {a0 a : κ} : IsNormalAt (β := β) (ι := ι) a0 (.r a) ↔ a = a0 := Iff.rfl
@[simp] lemma isNormalAt_θ {a0 a : κ} : IsNormalAt (β := β) (ι := ι) a0 (.θ a) ↔ a = a0 := Iff.rfl
@[simp] lemma not_isNormalAt_s (a0 : κ) (i : ι) :
    ¬ IsNormalAt (β := β) (ι := ι) a0 (.s i) := id

/-- On regular points `D1Op.apply` is the directional derivative along the frame field. -/
lemma apply_eq_dir (D : D1Op β ι) {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hU : DifferentiableAt ℝ U y) (hy : y ∈ regularModel κ ι) :
    D.apply U y = dir (ConicalKahler.Sobolev.M8.frameField_m8 β D.toVar) U y := by
  cases D with
  | r a => exact ConicalKahler.Sobolev.M8.frameD_eq_dir_m8 β (.r a) hU hy
  | θ a => exact ConicalKahler.Sobolev.M8.frameD_eq_dir_m8 β (.θ a) hU hy
  | s i => exact ConicalKahler.Sobolev.M8.frameD_eq_dir_m8 β (.s i) hU hy

lemma apply_add (D : D1Op β ι) {U V : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hU : DifferentiableAt ℝ U y) (hV : DifferentiableAt ℝ V y)
    (hy : y ∈ regularModel κ ι) :
    D.apply (fun z => U z + V z) y = D.apply U y + D.apply V y := by
  have hsum : DifferentiableAt ℝ (fun z => U z + V z) y := hU.add hV
  rw [apply_eq_dir (D := D) (U := fun z => U z + V z) hsum hy]
  rw [apply_eq_dir (D := D) (U := U) hU hy, apply_eq_dir (D := D) (U := V) hV hy]
  dsimp [dir]
  rw [show (fun z => U z + V z) = U + V from rfl, fderiv_add hU hV]
  rfl

lemma apply_const_smul (D : D1Op β ι) {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hU : DifferentiableAt ℝ U y) (c : ℝ) (hy : y ∈ regularModel κ ι) :
    D.apply (fun z => c * U z) y = c * D.apply U y := by
  rw [apply_eq_dir D (hU.const_mul c) hy, apply_eq_dir D hU hy]
  dsimp [dir]
  rw [fderiv_const_mul hU c]
  rfl

lemma apply_sum {α : Type*} (D : D1Op β ι) (s : Finset α)
    (F : α → RealConeModel κ ι → ℝ) {y : RealConeModel κ ι}
    (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) y) (hy : y ∈ regularModel κ ι) :
    D.apply (fun z => ∑ a ∈ s, F a z) y = ∑ a ∈ s, D.apply (F a) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : DifferentiableAt ℝ (fun _ : RealConeModel κ ι => (0 : ℝ)) y :=
        differentiableAt_const 0
      have h := apply_eq_dir D (U := fun _ => (0 : ℝ)) h0 hy
      simp [dir] at h ⊢
      exact h
  | @insert a s ha ih =>
      have hFa : DifferentiableAt ℝ (F a) y := hF a (Finset.mem_insert_self a s)
      have hFs : ∀ b ∈ s, DifferentiableAt ℝ (F b) y :=
        fun b hb => hF b (Finset.mem_insert_of_mem hb)
      have hsumdiff : DifferentiableAt ℝ (fun z => ∑ b ∈ s, F b z) y :=
        DifferentiableAt.fun_sum hFs
      have hsplit : (fun z => ∑ b ∈ insert a s, F b z) =
          fun z => F a z + ∑ b ∈ s, F b z := by
        funext z
        exact Finset.sum_insert ha
      rw [hsplit, apply_add D hFa hsumdiff hy, ih hFs]
      simp [Finset.sum_insert ha]

end D1Op

/-- A function whose normal first-order derivatives at the factor `a0` vanish to order `μ`
with a uniform constant on the unit ball. -/
def HasNormalFirstOrderBound (β : κ → ConeAngle) (μ : ℝ) (a0 : κ)
    (P : RealConeModel κ ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D1Op β ι, D.IsNormalAt a0 →
    ∀ y ∈ regularModel κ ι, ‖y‖ < 1 →
      |D.apply P y| ≤ C * ‖y.cone a0‖ ^ μ

end FirstOrder


section FirstOrderBounds
open ConicalKahler.Sobolev.SwarmM2

/-- `pd` is linear on finite sums of differentiable polar functions. -/
lemma pd_finset_sum {α : Type*} (s : Finset α)
    (F : α → PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) (k : ConeVar κ ι)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) c) :
    pd k (fun c' => ∑ i ∈ s, F i c') c = ∑ i ∈ s, pd k (F i) c := by
  classical
  revert hF
  refine Finset.induction_on s ?_ ?_
  · intro hF
    have hfun : (fun c' : PolarPoint κ ι => ∑ i ∈ (∅ : Finset α), F i c') =
        fun _ => (0 : ℝ) := by
      funext c'
      simp
    rw [hfun, pd_const, Finset.sum_empty]
  · intro a t ha ih hF
    have hFa : DifferentiableAt ℝ (F a) c := hF a (Finset.mem_insert_self a t)
    have hFt : ∀ i ∈ t, DifferentiableAt ℝ (F i) c :=
      fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum : DifferentiableAt ℝ (fun c' => ∑ i ∈ t, F i c') c :=
      DifferentiableAt.fun_sum hFt
    have hsplit : (fun c' : PolarPoint κ ι => ∑ i ∈ insert a t, F i c') =
        F a + fun c' => ∑ i ∈ t, F i c' := by
      funext c'
      simp only [Pi.add_apply]
      exact Finset.sum_insert ha
    rw [hsplit, pd_add hFa hsum k, ih hFt, Finset.sum_insert ha]

/-- Common differentiability facts for `quadFn` in polar coordinates. -/
lemma quadFn_polar_diff1 (cc : κ → ℝ) (Q : ι → ι → ℝ) (c : PolarPoint κ ι) :
    DifferentiableAt ℝ (fun c' : PolarPoint κ ι => ∑ a ∈ Finset.univ,
      cc a * c' (.r a) ^ 2) c := by
  refine DifferentiableAt.fun_sum fun a _ => ?_
  exact (differentiableAt_const (cc a)).mul ((differentiableAt_apply (𝕜 := ℝ) (.r a) c).pow 2)

lemma quadFn_polar_diff2 (cc : κ → ℝ) (Q : ι → ι → ℝ) (c : PolarPoint κ ι) :
    DifferentiableAt ℝ (fun c' : PolarPoint κ ι => ∑ i ∈ Finset.univ,
      ∑ j ∈ Finset.univ, Q i j * (c' (.s i) * c' (.s j))) c := by
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  exact (differentiableAt_const (Q i j)).mul
    ((differentiableAt_apply (𝕜 := ℝ) (.s i) c).mul
      (differentiableAt_apply (𝕜 := ℝ) (.s j) c))

lemma pd_quadFn_left (cc : κ → ℝ) (Q : ι → ι → ℝ) (k : ConeVar κ ι) (c : PolarPoint κ ι) :
    pd k (fun c' : PolarPoint κ ι => ∑ a ∈ Finset.univ, cc a * c' (.r a) ^ 2) c =
      ∑ a ∈ Finset.univ, pd k (fun c' : PolarPoint κ ι => cc a * c' (.r a) ^ 2) c := by
  refine pd_finset_sum Finset.univ (fun a c' => cc a * c' (.r a) ^ 2) c k ?_
  intro a _
  exact (differentiableAt_const (cc a)).mul ((differentiableAt_apply (𝕜 := ℝ) (.r a) c).pow 2)

lemma pd_quadFn_right (cc : κ → ℝ) (Q : ι → ι → ℝ) (k : ConeVar κ ι) (c : PolarPoint κ ι) :
    pd k (fun c' : PolarPoint κ ι => ∑ i ∈ Finset.univ,
      ∑ j ∈ Finset.univ, Q i j * (c' (.s i) * c' (.s j))) c =
      ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
        pd k (fun c' : PolarPoint κ ι => Q i j * (c' (.s i) * c' (.s j))) c := by
  rw [pd_finset_sum Finset.univ (fun i c' => ∑ j ∈ Finset.univ,
    Q i j * (c' (.s i) * c' (.s j))) c k (fun i _ => quadFn_polar_diff2 cc Q c |> fun _ =>
      DifferentiableAt.fun_sum fun j _ =>
        (differentiableAt_const (Q i j)).mul
          ((differentiableAt_apply (𝕜 := ℝ) (.s i) c).mul
            (differentiableAt_apply (𝕜 := ℝ) (.s j) c)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact pd_finset_sum Finset.univ (fun j c' => Q i j * (c' (.s i) * c' (.s j))) c k
    (fun j _ => (differentiableAt_const (Q i j)).mul
      ((differentiableAt_apply (𝕜 := ℝ) (.s i) c).mul
        (differentiableAt_apply (𝕜 := ℝ) (.s j) c)))

/-- First polar derivative of `quadFn` in a cone radial direction. -/
lemma pd_r_quadFn (cc : κ → ℝ) (Q : ι → ι → ℝ) (a0 : κ) (c : PolarPoint κ ι) :
    pd (.r a0) (fun c' : PolarPoint κ ι => quadFn cc Q c'.toModel) c =
      2 * cc a0 * c (.r a0) := by
  rw [quadFn_toModel]
  have hsplit : (fun c' : PolarPoint κ ι =>
      (∑ a ∈ Finset.univ, cc a * c' (.r a) ^ 2) +
        (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, Q i j * (c' (.s i) * c' (.s j)))) =
      (fun c' : PolarPoint κ ι => ∑ a ∈ Finset.univ, cc a * c' (.r a) ^ 2) +
        fun c' => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
          Q i j * (c' (.s i) * c' (.s j)) := rfl
  rw [hsplit, pd_add (quadFn_polar_diff1 cc Q c) (quadFn_polar_diff2 cc Q c) (.r a0)]
  have h1 : pd (.r a0)
      (fun c' : PolarPoint κ ι => ∑ a ∈ Finset.univ, cc a * c' (.r a) ^ 2) c =
      2 * cc a0 * c (.r a0) := by
    rw [pd_quadFn_left cc Q (.r a0) c]
    rw [Finset.sum_eq_single a0]
    · have hf : DifferentiableAt ℝ (fun c' : PolarPoint κ ι => c' (.r a0) ^ 2) c :=
        (differentiableAt_apply (𝕜 := ℝ) (.r a0) c).pow 2
      rw [show (fun c' : PolarPoint κ ι => cc a0 * c' (.r a0) ^ 2) =
          cc a0 • (fun c' : PolarPoint κ ι => c' (.r a0) ^ 2) from rfl,
        pd_const_smul hf (cc a0) (.r a0), pd_coord_sq]
      simp
      ring
    · intro a _ ha
      have hf : DifferentiableAt ℝ (fun c' : PolarPoint κ ι => c' (.r a) ^ 2) c :=
        (differentiableAt_apply (𝕜 := ℝ) (.r a) c).pow 2
      rw [show (fun c' : PolarPoint κ ι => cc a * c' (.r a) ^ 2) =
          cc a • (fun c' : PolarPoint κ ι => c' (.r a) ^ 2) from rfl,
        pd_const_smul hf (cc a) (.r a0), pd_coord_sq]
      simp [ha]
    · exact fun h => absurd (Finset.mem_univ a0) h
  have h2 : pd (.r a0)
      (fun c' : PolarPoint κ ι => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
        Q i j * (c' (.s i) * c' (.s j))) c = 0 := by
    rw [pd_quadFn_right cc Q (.r a0) c]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    have hf : DifferentiableAt ℝ (fun c' : PolarPoint κ ι => c' (.s i) * c' (.s j)) c :=
      (differentiableAt_apply (𝕜 := ℝ) (.s i) c).mul
        (differentiableAt_apply (𝕜 := ℝ) (.s j) c)
    rw [show (fun c' : PolarPoint κ ι => Q i j * (c' (.s i) * c' (.s j))) =
        Q i j • (fun c' : PolarPoint κ ι => c' (.s i) * c' (.s j)) from rfl,
      pd_const_smul hf (Q i j) (.r a0)]
    have hmul := pd_coord_mul (.r a0) (.s i) (.s j)
    have hzero : pd (.r a0) (fun c' : PolarPoint κ ι => c' (.s i) * c' (.s j)) c = 0 := by
      rw [hmul]
      simp
    rw [hzero, mul_zero]
  rw [h1, h2, add_zero]

/-- First polar angular derivative of `quadFn` vanishes identically. -/
lemma pd_theta_quadFn (cc : κ → ℝ) (Q : ι → ι → ℝ) (a0 : κ) (c : PolarPoint κ ι) :
    pd (.θ a0) (fun c' : PolarPoint κ ι => quadFn cc Q c'.toModel) c = 0 := by
  rw [quadFn_toModel]
  have hsplit : (fun c' : PolarPoint κ ι =>
      (∑ a ∈ Finset.univ, cc a * c' (.r a) ^ 2) +
        (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, Q i j * (c' (.s i) * c' (.s j)))) =
      (fun c' : PolarPoint κ ι => ∑ a ∈ Finset.univ, cc a * c' (.r a) ^ 2) +
        fun c' => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
          Q i j * (c' (.s i) * c' (.s j)) := rfl
  rw [hsplit, pd_add (quadFn_polar_diff1 cc Q c) (quadFn_polar_diff2 cc Q c) (.θ a0)]
  have h1 : pd (.θ a0)
      (fun c' : PolarPoint κ ι => ∑ a ∈ Finset.univ, cc a * c' (.r a) ^ 2) c = 0 := by
    rw [pd_quadFn_left cc Q (.θ a0) c]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hf : DifferentiableAt ℝ (fun c' : PolarPoint κ ι => c' (.r a) ^ 2) c :=
      (differentiableAt_apply (𝕜 := ℝ) (.r a) c).pow 2
    rw [show (fun c' : PolarPoint κ ι => cc a * c' (.r a) ^ 2) =
        cc a • (fun c' : PolarPoint κ ι => c' (.r a) ^ 2) from rfl,
      pd_const_smul hf (cc a) (.θ a0), pd_coord_sq]
    simp
  have h2 : pd (.θ a0)
      (fun c' : PolarPoint κ ι => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
        Q i j * (c' (.s i) * c' (.s j))) c = 0 := by
    rw [pd_quadFn_right cc Q (.θ a0) c]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    have hf : DifferentiableAt ℝ (fun c' : PolarPoint κ ι => c' (.s i) * c' (.s j)) c :=
      (differentiableAt_apply (𝕜 := ℝ) (.s i) c).mul
        (differentiableAt_apply (𝕜 := ℝ) (.s j) c)
    rw [show (fun c' : PolarPoint κ ι => Q i j * (c' (.s i) * c' (.s j))) =
        Q i j • (fun c' : PolarPoint κ ι => c' (.s i) * c' (.s j)) from rfl,
      pd_const_smul hf (Q i j) (.θ a0)]
    have hmul := pd_coord_mul (.θ a0) (.s i) (.s j)
    have hzero : pd (.θ a0) (fun c' : PolarPoint κ ι => c' (.s i) * c' (.s j)) c = 0 := by
      rw [hmul]
      simp
    rw [hzero, mul_zero]
  rw [h1, h2, add_zero]

/-- A polar function depending only on a different cone factor has zero normal derivative. -/
lemma pd_normal_of_depends_other {a a0 : κ} (ha : a ≠ a0) (F : ℝ → ℝ → ℝ)
    (c : PolarPoint κ ι) :
    pd (.r a0) (fun c' : PolarPoint κ ι => F (c' (.r a)) (c' (.θ a))) c = 0 ∧
    pd (.θ a0) (fun c' : PolarPoint κ ι => F (c' (.r a)) (c' (.θ a))) c = 0 := by
  constructor
  · unfold pd
    have hfun : (fun t : ℝ => F (Function.update c (.r a0) t (.r a))
        (Function.update c (.r a0) t (.θ a))) =
        fun _ => F (c (.r a)) (c (.θ a)) := by
      funext t
      have h1 : Function.update c (.r a0) t (.r a) = c (.r a) := by
        rw [Function.update_of_ne]
        intro h
        exact ha (ConeVar.r.inj h)
      have h2 : Function.update c (.r a0) t (.θ a) = c (.θ a) := by
        rw [Function.update_of_ne]
        intro h
        cases h
      rw [h1, h2]
    rw [hfun, deriv_const]
  · unfold pd
    have hfun : (fun t : ℝ => F (Function.update c (.θ a0) t (.r a))
        (Function.update c (.θ a0) t (.θ a))) =
        fun _ => F (c (.r a)) (c (.θ a)) := by
      funext t
      have h1 : Function.update c (.θ a0) t (.r a) = c (.r a) := by
        rw [Function.update_of_ne]
        intro h
        cases h
      have h2 : Function.update c (.θ a0) t (.θ a) = c (.θ a) := by
        rw [Function.update_of_ne]
        intro h
        exact ha (ConeVar.θ.inj h)
      rw [h1, h2]
    rw [hfun, deriv_const]

end FirstOrderBounds


section FirstOrderHarmonicGenerators
open ConicalKahler.Sobolev.SwarmM2

/-! ### Normal frame derivatives of the explicit harmonic generators -/

lemma frameD_r_harmCosFn (β : κ → ConeAngle) {b : ℝ} (a : κ) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    frameD β (.r a) (harmCosFn (ι := ι) b 1 a) y =
      deriv (fun s => coneHarmonicCos b 1 s ((polarOf y) (.θ a))) ((polarOf y) (.r a)) := by
  have hc : 0 < (polarOf y) (.r a) := polarOf_r_pos hy a
  have hev := harmCosFn_toModel_eventuallyEq b 1 a hc
  have hpd : pd (.r a) (fun c' : PolarPoint κ ι => harmCosFn (ι := ι) b 1 a c'.toModel)
      (polarOf y) =
      deriv (fun s => coneHarmonicCos b 1 s ((polarOf y) (.θ a))) ((polarOf y) (.r a)) := by
    rw [pd_congr hev (.r a)]
    unfold harmonicCos
    exact pd_r_factor (fun r θ => coneHarmonicCos b 1 r θ) a (polarOf y)
  simpa [frameD, hpd]

lemma frameD_theta_harmCosFn (β : κ → ConeAngle) {b : ℝ} (a : κ) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    frameD β (.θ a) (harmCosFn (ι := ι) b 1 a) y =
      ((β a).beta * ‖y.cone a‖)⁻¹ *
        deriv (fun t => coneHarmonicCos b 1 ((polarOf y) (.r a)) t) ((polarOf y) (.θ a)) := by
  have hc : 0 < (polarOf y) (.r a) := polarOf_r_pos hy a
  have hev := harmCosFn_toModel_eventuallyEq b 1 a hc
  have hpd : pd (.θ a) (fun c' : PolarPoint κ ι => harmCosFn (ι := ι) b 1 a c'.toModel)
      (polarOf y) =
      deriv (fun t => coneHarmonicCos b 1 ((polarOf y) (.r a)) t) ((polarOf y) (.θ a)) := by
    rw [pd_congr hev (.θ a)]
    unfold harmonicCos
    exact pd_theta_factor (fun r θ => coneHarmonicCos b 1 r θ) a (polarOf y)
  simpa [frameD, hpd]

lemma frameD_r_harmSinFn (β : κ → ConeAngle) {b : ℝ} (a : κ) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    frameD β (.r a) (harmSinFn (ι := ι) b 1 a) y =
      deriv (fun s => coneHarmonicSin b 1 s ((polarOf y) (.θ a))) ((polarOf y) (.r a)) := by
  have hc : 0 < (polarOf y) (.r a) := polarOf_r_pos hy a
  have hev := harmSinFn_toModel_eventuallyEq b 1 a hc
  have hpd : pd (.r a) (fun c' : PolarPoint κ ι => harmSinFn (ι := ι) b 1 a c'.toModel)
      (polarOf y) =
      deriv (fun s => coneHarmonicSin b 1 s ((polarOf y) (.θ a))) ((polarOf y) (.r a)) := by
    rw [pd_congr hev (.r a)]
    unfold harmonicSin
    exact pd_r_factor (fun r θ => coneHarmonicSin b 1 r θ) a (polarOf y)
  simpa [frameD, hpd]

lemma frameD_theta_harmSinFn (β : κ → ConeAngle) {b : ℝ} (a : κ) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    frameD β (.θ a) (harmSinFn (ι := ι) b 1 a) y =
      ((β a).beta * ‖y.cone a‖)⁻¹ *
        deriv (fun t => coneHarmonicSin b 1 ((polarOf y) (.r a)) t) ((polarOf y) (.θ a)) := by
  have hc : 0 < (polarOf y) (.r a) := polarOf_r_pos hy a
  have hev := harmSinFn_toModel_eventuallyEq b 1 a hc
  have hpd : pd (.θ a) (fun c' : PolarPoint κ ι => harmSinFn (ι := ι) b 1 a c'.toModel)
      (polarOf y) =
      deriv (fun t => coneHarmonicSin b 1 ((polarOf y) (.r a)) t) ((polarOf y) (.θ a)) := by
    rw [pd_congr hev (.θ a)]
    unfold harmonicSin
    exact pd_theta_factor (fun r θ => coneHarmonicSin b 1 r θ) a (polarOf y)
  simpa [frameD, hpd]

lemma abs_frameD_r_harmCosFn_le (β : κ → ConeAngle) {b : ℝ} (hb : 0 < b) (a : κ)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |frameD β (.r a) (harmCosFn (ι := ι) b 1 a) y| ≤
      b⁻¹ * ‖y.cone a‖ ^ ((1 : ℝ) / b - 1) := by
  rw [frameD_r_harmCosFn β a hy]
  have hc : 0 < (polarOf y) (.r a) := polarOf_r_pos hy a
  have hbound := (coneHarmonicCos_bounds (k := 1) (θ := (polarOf y) (.θ a)) hb hc).2.1
  have hb' : ((1 : ℕ) : ℝ) / b = b⁻¹ := by norm_num
  simpa [polarOf, hb'] using hbound

lemma abs_frameD_theta_harmCosFn_le (β : κ → ConeAngle) {b : ℝ} (hb : 0 < b) (a : κ)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |frameD β (.θ a) (harmCosFn (ι := ι) b 1 a) y| ≤
      ((β a).beta)⁻¹ * ‖y.cone a‖ ^ ((1 : ℝ) / b - 1) := by
  rw [frameD_theta_harmCosFn β a hy]
  have hc : 0 < (polarOf y) (.r a) := polarOf_r_pos hy a
  have hbound := (coneHarmonicCos_bounds (k := 1) (θ := (polarOf y) (.θ a)) hb hc).2.2.1
  have hrne : ‖y.cone a‖ ≠ 0 := norm_ne_zero_iff.mpr (hy a)
  have hbne : b ≠ 0 := hb.ne'
  have halg : ((β a).beta * ‖y.cone a‖)⁻¹ *
      deriv (fun t => coneHarmonicCos b 1 ((polarOf y) (.r a)) t) ((polarOf y) (.θ a)) =
      ((β a).beta)⁻¹ * (‖y.cone a‖⁻¹ *
        deriv (fun t => coneHarmonicCos b 1 ((polarOf y) (.r a)) t) ((polarOf y) (.θ a))) := by
    field_simp [hrne]
  rw [halg, abs_mul, abs_of_pos (inv_pos.mpr (β a).pos)]
  have hbound' : |‖y.cone a‖⁻¹ *
      deriv (fun t => coneHarmonicCos b 1 ((polarOf y) (.r a)) t) ((polarOf y) (.θ a))| ≤
      ((1 : ℕ) : ℝ) * ‖y.cone a‖ ^ (((1 : ℕ) : ℝ) / b - 1) := by
    simpa [polarOf] using hbound
  have hpos : 0 ≤ ((β a).beta)⁻¹ := inv_nonneg.mpr (β a).pos.le
  refine (mul_le_mul_of_nonneg_left hbound' hpos).trans ?_
  simp

lemma abs_frameD_r_harmSinFn_le (β : κ → ConeAngle) {b : ℝ} (hb : 0 < b) (a : κ)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |frameD β (.r a) (harmSinFn (ι := ι) b 1 a) y| ≤
      b⁻¹ * ‖y.cone a‖ ^ ((1 : ℝ) / b - 1) := by
  rw [frameD_r_harmSinFn β a hy]
  have hc : 0 < (polarOf y) (.r a) := polarOf_r_pos hy a
  have hbound := (coneHarmonicSin_bounds (k := 1) (θ := (polarOf y) (.θ a)) hb hc).2.1
  have hb' : ((1 : ℕ) : ℝ) / b = b⁻¹ := by norm_num
  simpa [polarOf, hb'] using hbound

lemma abs_frameD_theta_harmSinFn_le (β : κ → ConeAngle) {b : ℝ} (hb : 0 < b) (a : κ)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    |frameD β (.θ a) (harmSinFn (ι := ι) b 1 a) y| ≤
      ((β a).beta)⁻¹ * ‖y.cone a‖ ^ ((1 : ℝ) / b - 1) := by
  rw [frameD_theta_harmSinFn β a hy]
  have hc : 0 < (polarOf y) (.r a) := polarOf_r_pos hy a
  have hbound := (coneHarmonicSin_bounds (k := 1) (θ := (polarOf y) (.θ a)) hb hc).2.2.1
  have hrne : ‖y.cone a‖ ≠ 0 := norm_ne_zero_iff.mpr (hy a)
  have halg : ((β a).beta * ‖y.cone a‖)⁻¹ *
      deriv (fun t => coneHarmonicSin b 1 ((polarOf y) (.r a)) t) ((polarOf y) (.θ a)) =
      ((β a).beta)⁻¹ * (‖y.cone a‖⁻¹ *
        deriv (fun t => coneHarmonicSin b 1 ((polarOf y) (.r a)) t) ((polarOf y) (.θ a))) := by
    field_simp [hrne]
  rw [halg, abs_mul, abs_of_pos (inv_pos.mpr (β a).pos)]
  have hbound' : |‖y.cone a‖⁻¹ *
      deriv (fun t => coneHarmonicSin b 1 ((polarOf y) (.r a)) t) ((polarOf y) (.θ a))| ≤
      ((1 : ℕ) : ℝ) * ‖y.cone a‖ ^ (((1 : ℕ) : ℝ) / b - 1) := by
    simpa [polarOf] using hbound
  have hpos : 0 ≤ ((β a).beta)⁻¹ := inv_nonneg.mpr (β a).pos.le
  refine (mul_le_mul_of_nonneg_left hbound' hpos).trans ?_
  simp

end FirstOrderHarmonicGenerators


section FirstOrderExplicitH2
open ConicalKahler.Sobolev.SwarmM2

/-- Vanishing of a normal first-order derivative on a harmonic generator depending on a
different cone factor. -/
lemma D1Op_apply_harmCosFn_of_ne {β : κ → ConeAngle} {b : ℝ} {a a0 : κ} (ha : a ≠ a0)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (D : D1Op β ι) (hD : D.IsNormalAt a0) :
    D.apply (harmCosFn (ι := ι) b 1 a) y = 0 := by
  cases D with
  | r a1 =>
      have h1 : a1 = a0 := hD
      subst h1
      have hfun : (fun c' : PolarPoint κ ι => harmCosFn (ι := ι) b 1 a c'.toModel) =
          fun c' => (fun r θ => harmCosC b 1 (polarMap (r, θ))) (c' (.r a)) (c' (.θ a)) := by
        funext c'
        simp [harmCosFn, PolarPoint.cone_toModel]
      have hpd := (pd_normal_of_depends_other ha
        (fun r θ => harmCosC b 1 (polarMap (r, θ))) (polarOf y)).1
      simpa [D1Op.apply, frameD, hfun, hpd]
  | θ a1 =>
      have h1 : a1 = a0 := hD
      subst a1
      have hfun : (fun c' : PolarPoint κ ι => harmCosFn (ι := ι) b 1 a c'.toModel) =
          fun c' => (fun r θ => harmCosC b 1 (polarMap (r, θ))) (c' (.r a)) (c' (.θ a)) := by
        funext c'
        simp [harmCosFn, PolarPoint.cone_toModel]
      have hpd := (pd_normal_of_depends_other ha
        (fun r θ => harmCosC b 1 (polarMap (r, θ))) (polarOf y)).2
      change ((β a0).beta * ‖y.cone a0‖)⁻¹ *
          pd (.θ a0) (fun c' : PolarPoint κ ι => harmCosFn (ι := ι) b 1 a c'.toModel) (polarOf y) = 0
      rw [hfun, hpd, mul_zero]
  | s i => exact absurd hD id

lemma D1Op_apply_harmSinFn_of_ne {β : κ → ConeAngle} {b : ℝ} {a a0 : κ} (ha : a ≠ a0)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (D : D1Op β ι) (hD : D.IsNormalAt a0) :
    D.apply (harmSinFn (ι := ι) b 1 a) y = 0 := by
  cases D with
  | r a1 =>
      have h1 : a1 = a0 := hD
      subst h1
      have hfun : (fun c' : PolarPoint κ ι => harmSinFn (ι := ι) b 1 a c'.toModel) =
          fun c' => (fun r θ => harmSinC b 1 (polarMap (r, θ))) (c' (.r a)) (c' (.θ a)) := by
        funext c'
        simp [harmSinFn, PolarPoint.cone_toModel]
      have hpd := (pd_normal_of_depends_other ha
        (fun r θ => harmSinC b 1 (polarMap (r, θ))) (polarOf y)).1
      simpa [D1Op.apply, frameD, hfun, hpd]
  | θ a1 =>
      have h1 : a1 = a0 := hD
      subst a1
      have hfun : (fun c' : PolarPoint κ ι => harmSinFn (ι := ι) b 1 a c'.toModel) =
          fun c' => (fun r θ => harmSinC b 1 (polarMap (r, θ))) (c' (.r a)) (c' (.θ a)) := by
        funext c'
        simp [harmSinFn, PolarPoint.cone_toModel]
      have hpd := (pd_normal_of_depends_other ha
        (fun r θ => harmSinC b 1 (polarMap (r, θ))) (polarOf y)).2
      change ((β a0).beta * ‖y.cone a0‖)⁻¹ *
          pd (.θ a0) (fun c' : PolarPoint κ ι => harmSinFn (ι := ι) b 1 a c'.toModel) (polarOf y) = 0
      rw [hfun, hpd, mul_zero]
  | s i => exact absurd hD id

/-- Differentiability on the regular part, included in the property used for the
span induction. -/
def NiceNormalFirstOrder (β : κ → ConeAngle) (μ : ℝ) (a0 : κ)
    (P : RealConeModel κ ι → ℝ) : Prop :=
  (∀ y ∈ regularModel κ ι, DifferentiableAt ℝ P y) ∧
    HasNormalFirstOrderBound β μ a0 P

lemma niceNormalFirstOrder_zero {β : κ → ConeAngle} {μ : ℝ} {a0 : κ} :
    NiceNormalFirstOrder β μ a0 (fun _ : RealConeModel κ ι => (0 : ℝ)) := by
  refine ⟨fun y _ => differentiableAt_const (0 : ℝ), 0, le_rfl, ?_⟩
  intro D hD y hy _
  have hdiff : DifferentiableAt ℝ (fun _ : RealConeModel κ ι => (0 : ℝ)) y :=
    differentiableAt_const 0
  have h := D.apply_eq_dir (U := fun _ : RealConeModel κ ι => (0 : ℝ)) hdiff hy
  rw [h]
  simp [dir]

lemma niceNormalFirstOrder_add {β : κ → ConeAngle} {μ : ℝ} {a0 : κ}
    {P Q : RealConeModel κ ι → ℝ}
    (hP : NiceNormalFirstOrder β μ a0 P) (hQ : NiceNormalFirstOrder β μ a0 Q) :
    NiceNormalFirstOrder β μ a0 (P + Q) := by
  obtain ⟨hPd, CP, hCP0, hPbound⟩ := hP
  obtain ⟨hQd, CQ, hCQ0, hQbound⟩ := hQ
  refine ⟨fun y hy => (hPd y hy).add (hQd y hy), CP + CQ, add_nonneg hCP0 hCQ0, ?_⟩
  intro D hD y hy hy1
  have hsum : D.apply (P + Q) y = D.apply P y + D.apply Q y := by
    exact D.apply_add (U := P) (V := Q) (hPd y hy) (hQd y hy) hy
  rw [hsum]
  have h1 := hPbound D hD y hy hy1
  have h2 := hQbound D hD y hy hy1
  have hpow0 : 0 ≤ ‖y.cone a0‖ ^ μ := Real.rpow_nonneg (norm_nonneg _) μ
  calc |D.apply P y + D.apply Q y| ≤ |D.apply P y| + |D.apply Q y| := abs_add_le _ _
    _ ≤ CP * ‖y.cone a0‖ ^ μ + CQ * ‖y.cone a0‖ ^ μ := add_le_add h1 h2
    _ = (CP + CQ) * ‖y.cone a0‖ ^ μ := by ring

lemma niceNormalFirstOrder_smul {β : κ → ConeAngle} {μ : ℝ} {a0 : κ}
    {P : RealConeModel κ ι → ℝ} (hP : NiceNormalFirstOrder β μ a0 P) (c : ℝ) :
    NiceNormalFirstOrder β μ a0 (fun z => c * P z) := by
  obtain ⟨hPd, CP, hCP0, hPbound⟩ := hP
  refine ⟨fun y hy => (hPd y hy).const_mul c, |c| * CP, mul_nonneg (abs_nonneg c) hCP0, ?_⟩
  intro D hD y hy hy1
  have hsm : D.apply (fun z => c * P z) y = c * D.apply P y :=
    D.apply_const_smul (U := P) (hPd y hy) c hy
  rw [hsm, abs_mul]
  have h1 := hPbound D hD y hy hy1
  calc |c| * |D.apply P y| ≤ |c| * (CP * ‖y.cone a0‖ ^ μ) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    _ = |c| * CP * ‖y.cone a0‖ ^ μ := by ring

lemma niceNormalFirstOrder_one {β : κ → ConeAngle} {μ : ℝ} {a0 : κ} :
    NiceNormalFirstOrder β μ a0 (fun _ : RealConeModel κ ι => (1 : ℝ)) := by
  refine ⟨fun y _ => differentiableAt_const (1 : ℝ), 0, le_rfl, ?_⟩
  intro D hD y hy _
  have hzero : D.apply (fun _ : RealConeModel κ ι => (1 : ℝ)) y = 0 := by
    cases D with
    | r a =>
        change pd (.r a) (fun _ : PolarPoint κ ι => (1 : ℝ)) (polarOf y) = 0
        simp [pd]
    | θ a =>
        change ((β a).beta * ‖y.cone a‖)⁻¹ *
            pd (.θ a) (fun _ : PolarPoint κ ι => (1 : ℝ)) (polarOf y) = 0
        simp [pd]
    | s i => exact absurd hD id
  rw [hzero, abs_zero]
  exact mul_nonneg le_rfl (Real.rpow_nonneg (norm_nonneg _) μ)

lemma niceNormalFirstOrder_eucl (i : ι) {β : κ → ConeAngle} {μ : ℝ} {a0 : κ} :
    NiceNormalFirstOrder β μ a0 (fun y : RealConeModel κ ι => y.eucl i) := by
  refine ⟨fun y _ => ((contDiff_eucl (κ := κ) (ι := ι) (n := 1) i).differentiable
    (by norm_num)) y, 0, le_rfl, ?_⟩
  intro D hD y hy _
  have hfun : (fun c' : PolarPoint κ ι => (c'.toModel).eucl i) =
      fun c' => c' (.s i) := by
    funext c'; rfl
  have hzero : D.apply (fun y : RealConeModel κ ι => y.eucl i) y = 0 := by
    cases D with
    | r a =>
        change pd (.r a) (fun c' : PolarPoint κ ι => (c'.toModel).eucl i) (polarOf y) = 0
        rw [hfun, pd_coord]
        simp
    | θ a =>
        change ((β a).beta * ‖y.cone a‖)⁻¹ *
            pd (.θ a) (fun c' : PolarPoint κ ι => (c'.toModel).eucl i) (polarOf y) = 0
        rw [hfun, pd_coord]
        simp
    | s i' => exact absurd hD id
  rw [hzero, abs_zero]
  exact mul_nonneg le_rfl (Real.rpow_nonneg (norm_nonneg _) μ)

lemma niceNormalFirstOrder_harmCos {β : κ → ConeAngle} {μ : ℝ} (hμ1 : μ ≤ 1)
    (a a0 : κ) (ha : 1 / 2 ≤ (β a).beta)
    (hμa : μ ≤ holderExponentBound (β a).beta) :
    NiceNormalFirstOrder β μ a0 (harmCosFn (ι := ι) (β a).beta 1 a) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    exact ((contDiffOn_harmCosFn (β a).beta 1 a).contDiffAt
      (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
  · by_cases hfac : a = a0
    · subst a
      have hμexp : μ ≤ (1 : ℝ) / (β a0).beta - 1 := by
        have h := hμa
        rw [holderExponentBound, if_neg (not_lt.mpr ha)] at h
        simpa [one_div] using h
      refine ⟨((β a0).beta)⁻¹, inv_nonneg.mpr (β a0).pos.le, ?_⟩
      intro D hD y hy hy1
      have hrpos : 0 < ‖y.cone a0‖ := norm_pos_iff.mpr (hy a0)
      have hrle1 : ‖y.cone a0‖ ≤ 1 := by
        calc ‖y.cone a0‖ ≤ ‖y‖ := norm_cone_le y a0
          _ ≤ 1 := hy1.le
      have hpowle : ‖y.cone a0‖ ^ ((1 : ℝ) / (β a0).beta - 1) ≤
          ‖y.cone a0‖ ^ μ := by
        have hle := Real.rpow_le_rpow_of_exponent_ge hrpos hrle1 hμexp
        simpa using hle
      cases D with
      | r a1 =>
          have h1 : a1 = a0 := hD
          subst a1
          have h := abs_frameD_r_harmCosFn_le (β := β) (hb := (β a0).pos) a0 hy
          exact h.trans (mul_le_mul_of_nonneg_left hpowle (inv_nonneg.mpr (β a0).pos.le))
      | θ a1 =>
          have h1 : a1 = a0 := hD
          subst a1
          have h := abs_frameD_theta_harmCosFn_le (β := β) (hb := (β a0).pos) a0 hy
          exact h.trans (mul_le_mul_of_nonneg_left hpowle (inv_nonneg.mpr (β a0).pos.le))
      | s i => exact absurd hD id
    · refine ⟨0, le_rfl, ?_⟩
      intro D hD y hy hy1
      rw [D1Op_apply_harmCosFn_of_ne hfac hy D hD, abs_zero]
      exact mul_nonneg le_rfl (Real.rpow_nonneg (norm_nonneg _) μ)

lemma niceNormalFirstOrder_harmSin {β : κ → ConeAngle} {μ : ℝ} (hμ1 : μ ≤ 1)
    (a a0 : κ) (ha : 1 / 2 ≤ (β a).beta)
    (hμa : μ ≤ holderExponentBound (β a).beta) :
    NiceNormalFirstOrder β μ a0 (harmSinFn (ι := ι) (β a).beta 1 a) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    exact ((contDiffOn_harmSinFn (β a).beta 1 a).contDiffAt
      (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
  · by_cases hfac : a = a0
    · subst a
      have hμexp : μ ≤ (1 : ℝ) / (β a0).beta - 1 := by
        have h := hμa
        rw [holderExponentBound, if_neg (not_lt.mpr ha)] at h
        simpa [one_div] using h
      refine ⟨((β a0).beta)⁻¹, inv_nonneg.mpr (β a0).pos.le, ?_⟩
      intro D hD y hy hy1
      have hrpos : 0 < ‖y.cone a0‖ := norm_pos_iff.mpr (hy a0)
      have hrle1 : ‖y.cone a0‖ ≤ 1 := by
        calc ‖y.cone a0‖ ≤ ‖y‖ := norm_cone_le y a0
          _ ≤ 1 := hy1.le
      have hpowle : ‖y.cone a0‖ ^ ((1 : ℝ) / (β a0).beta - 1) ≤
          ‖y.cone a0‖ ^ μ := by
        have hle := Real.rpow_le_rpow_of_exponent_ge hrpos hrle1 hμexp
        simpa using hle
      cases D with
      | r a1 =>
          have h1 : a1 = a0 := hD
          subst a1
          have h := abs_frameD_r_harmSinFn_le (β := β) (hb := (β a0).pos) a0 hy
          exact h.trans (mul_le_mul_of_nonneg_left hpowle (inv_nonneg.mpr (β a0).pos.le))
      | θ a1 =>
          have h1 : a1 = a0 := hD
          subst a1
          have h := abs_frameD_theta_harmSinFn_le (β := β) (hb := (β a0).pos) a0 hy
          exact h.trans (mul_le_mul_of_nonneg_left hpowle (inv_nonneg.mpr (β a0).pos.le))
      | s i => exact absurd hD id
    · refine ⟨0, le_rfl, ?_⟩
      intro D hD y hy hy1
      rw [D1Op_apply_harmSinFn_of_ne hfac hy D hD, abs_zero]
      exact mul_nonneg le_rfl (Real.rpow_nonneg (norm_nonneg _) μ)

lemma niceNormalFirstOrder_quad {β : κ → ConeAngle} {μ : ℝ} (hμ1 : μ ≤ 1)
    (a0 : κ) (cc : κ → ℝ) (Q : ι → ι → ℝ) :
    NiceNormalFirstOrder β μ a0 (quadFn cc Q) := by
  refine ⟨?_, 2 * |cc a0|, by positivity, ?_⟩
  · intro y hy
    exact (ConicalKahler.Sobolev.M10.hasTangentialLipschitz_quadFn (κ := κ) (ι := ι) cc Q).1 y hy
  · intro D hD y hy hy1
    have hrpos : 0 < ‖y.cone a0‖ := norm_pos_iff.mpr (hy a0)
    have hrle1 : ‖y.cone a0‖ ≤ 1 := by
      calc ‖y.cone a0‖ ≤ ‖y‖ := norm_cone_le y a0
        _ ≤ 1 := hy1.le
    cases D with
    | r a =>
        have h1 : a = a0 := hD
        subst a
        have hval : (D1Op.r (β := β) a0).apply (quadFn cc Q) y =
            2 * cc a0 * ‖y.cone a0‖ := by
          change frameD β (.r a0) (quadFn cc Q) y = _
          simp only [frameD]
          rw [pd_r_quadFn]
          rfl
        rw [hval, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
        have h2 : |(2 : ℝ)| = 2 := by norm_num
        rw [h2]
        have hrlepow : ‖y.cone a0‖ ≤ ‖y.cone a0‖ ^ μ := by
          have hle := Real.rpow_le_rpow_of_exponent_ge hrpos hrle1 hμ1
          simpa using hle
        have hmul := mul_le_mul_of_nonneg_left hrlepow (by positivity : 0 ≤ 2 * |cc a0|)
        calc 2 * |cc a0| * ‖y.cone a0‖ ≤ 2 * |cc a0| * ‖y.cone a0‖ ^ μ := hmul
          _ = 2 * |cc a0| * ‖y.cone a0‖ ^ μ := by ring
    | θ a =>
        have h1 : a = a0 := hD
        subst a
        have hval : (D1Op.θ (β := β) a0).apply (quadFn cc Q) y = 0 := by
          change ((β a0).beta * ‖y.cone a0‖)⁻¹ *
            pd (.θ a0) (fun c' : PolarPoint κ ι => quadFn cc Q c'.toModel) (polarOf y) = 0
          rw [pd_theta_quadFn, mul_zero]
        rw [hval, abs_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) μ)
    | s i => exact absurd hD id

lemma niceNormalFirstOrder_of_mem_explicitH2 {β : κ → ConeAngle} {μ : ℝ}
    (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    {P : RealConeModel κ ι → ℝ} (hP : P ∈ explicitH2 (ι := ι) β) (a0 : κ) :
    NiceNormalFirstOrder β μ a0 P := by
  refine Submodule.span_induction (p := fun f _ => NiceNormalFirstOrder β μ a0 f)
    ?_ ?_ ?_ ?_ hP
  · intro f hf
    rcases hf with (((rfl | ⟨i, rfl⟩) | ⟨a, ha, rfl | rfl⟩) | ⟨cc, Q, hQ, rfl⟩)
    · exact niceNormalFirstOrder_one
    · exact niceNormalFirstOrder_eucl i
    · exact niceNormalFirstOrder_harmCos hμ1 a a0 ha (hμ a)
    · exact niceNormalFirstOrder_harmSin hμ1 a a0 ha (hμ a)
    · exact niceNormalFirstOrder_quad hμ1 a0 cc Q
  · exact niceNormalFirstOrder_zero
  · intro f g _ _ hf hg
    exact niceNormalFirstOrder_add hf hg
  · intro c f _ hf
    exact niceNormalFirstOrder_smul hf c

end FirstOrderExplicitH2


section FirstOrderUniformExplicitH2
open ConicalKahler.Sobolev.SwarmM2

lemma D1Op.apply_congr_of_eventuallyEq {β : κ → ConeAngle} {P Q : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (h : P =ᶠ[𝓝 y] Q) (D : D1Op β ι) :
    D.apply P y = D.apply Q y := by
  have hpol : (fun c : PolarPoint κ ι => P c.toModel) =ᶠ[𝓝 (polarOf y)]
      (fun c : PolarPoint κ ι => Q c.toModel) := by
    have hcont : Tendsto (fun c : PolarPoint κ ι => c.toModel) (𝓝 (polarOf y)) (𝓝 y) := by
      have hc := (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 0)).continuous.tendsto
        (polarOf y)
      simpa [polarOf_toModel] using hc
    filter_upwards [hcont.eventually h] with c hc
    exact hc
  cases D with
  | r a =>
      simp only [D1Op.apply, D1Op.toVar, frameD]
      exact pd_congr hpol (.r a)
  | θ a =>
      simp only [D1Op.apply, D1Op.toVar, frameD]
      rw [pd_congr hpol (.θ a)]
  | s i =>
      simp only [D1Op.apply, D1Op.toVar, frameD]
      exact pd_congr hpol (.s i)

set_option maxHeartbeats 8000000 in
/-- Uniform unit-ball first-order normal bound for all `P ∈ explicitH2`. -/
theorem explicitH2_normalFirstOrder_bound_unit {β : κ → ConeAngle}
    (hβ : ∀ a, (β a).beta < 1) {μ : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (a0 : κ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ P ∈ explicitH2 (ι := ι) β, ∀ D : D1Op β ι, D.IsNormalAt a0 →
        ∀ y ∈ regularModel κ ι, ‖y‖ < 1 →
          |D.apply P y| ≤ C * ‖y.cone a0‖ ^ μ *
            Real.sqrt (∫ z in Metric.ball (0 : RealConeModel κ ι) 1, P z ^ 2) := by
  classical
  let hβle : ∀ a, (β a).beta ≤ 1 := fun a => le_of_lt (hβ a)
  let W := explicitH2 (ι := ι) β
  haveI : FiniteDimensional ℝ W := finiteDimensional_explicitH2
  let T : W →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1)) :=
    toBallLp (ι := ι) (κ := κ) (β := β) hβle
  let R := LinearMap.range T
  haveI : FiniteDimensional ℝ R := LinearMap.finiteDimensional_range T
  let b : Module.Basis (Fin (Module.finrank ℝ R)) ℝ R := Module.finBasis ℝ R
  have hmem : ∀ i, ∃ P : W, T P = (b i : R) := fun i => LinearMap.mem_range.mp (b i).2
  choose PB hPB using hmem
  let coeffLin : R →L[ℝ] (Fin (Module.finrank ℝ R) → ℝ) :=
    (b.equivFun : R →ₗ[ℝ] (Fin (Module.finrank ℝ R) → ℝ)).toContinuousLinearMap
  let K : ℝ := ‖coeffLin‖
  have hK_nonneg : 0 ≤ K := norm_nonneg coeffLin
  have hBdiff : ∀ i, ∀ y ∈ regularModel κ ι,
      DifferentiableAt ℝ (PB i : RealConeModel κ ι → ℝ) y := fun i =>
    (niceNormalFirstOrder_of_mem_explicitH2 (κ := κ) (ι := ι) (β := β) hμ1 hμ
      (PB i).2 a0).1
  have hBbound : ∀ i, ∃ M : ℝ, 0 ≤ M ∧
      ∀ D : D1Op β ι, D.IsNormalAt a0 → ∀ y ∈ regularModel κ ι, ‖y‖ < 1 →
        |D.apply (PB i : RealConeModel κ ι → ℝ) y| ≤ M * ‖y.cone a0‖ ^ μ :=
    fun i => (niceNormalFirstOrder_of_mem_explicitH2 (κ := κ) (ι := ι) (β := β)
      hμ1 hμ (PB i).2 a0).2
  choose M hM0 hMbound using hBbound
  let Msum : ℝ := ∑ i, M i
  have hMsum0 : 0 ≤ Msum := Finset.sum_nonneg fun i _ => hM0 i
  let C : ℝ := Msum * (Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * K
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg hMsum0 (Nat.cast_nonneg _)) hK_nonneg
  refine ⟨C, hC_nonneg, ?_⟩
  intro P hPmem D hD y hy hy1
  let Q : R := ⟨T ⟨P, hPmem⟩, ⟨⟨P, hPmem⟩, rfl⟩⟩
  let a : Fin (Module.finrank ℝ R) → ℝ := b.equivFun Q
  let combW : W := ∑ i, a i • PB i
  have hQval : (Q : Lp ℝ 2 (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1))) =
      ∑ i, a i • ((b i : R) : Lp ℝ 2 (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1))) := by
    have h := congrArg
      (fun x : R => (x : Lp ℝ 2 (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1))))
      (b.sum_repr Q).symm
    rw [Submodule.coe_sum] at h
    simp_rw [Submodule.coe_smul] at h
    simpa [a, Module.Basis.equivFun_apply] using h
  have hcomb : T combW = (Q : Lp ℝ 2 (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1))) := by
    change T (∑ i, a i • PB i) = _
    rw [map_sum]
    simp only [map_smul]
    have hPsum : ∑ i, a i • T (PB i) =
        ∑ i, a i • ((b i : R) : Lp ℝ 2 (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hPB i]
    rw [hPsum, ← hQval]
  have hsubzero : T (⟨P, hPmem⟩ - combW) = 0 := by
    rw [map_sub, hcomb]
    simp [Q]
  set Pcomb : RealConeModel κ ι → ℝ := fun y => ∑ i, a i * (PB i : RealConeModel κ ι → ℝ) y
  have hcombW_fun : (combW : RealConeModel κ ι → ℝ) = Pcomb := by
    dsimp [combW, Pcomb]
    rw [Submodule.coe_sum]
    funext y
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul]
    rfl
  have hsubfst : ((⟨P, hPmem⟩ - combW : W) : RealConeModel κ ι → ℝ) =
      fun y => P y - Pcomb y := by
    change (P : RealConeModel κ ι → ℝ) - (combW : RealConeModel κ ι → ℝ) =
      fun y => P y - Pcomb y
    rw [hcombW_fun]
    rfl
  have hae : (fun y : RealConeModel κ ι => P y - Pcomb y) =ᵐ[volume.restrict
      (Metric.ball (0 : RealConeModel κ ι) 1)] 0 := by
    have hL : (memLp_ball_of_mem_explicitH2 (κ := κ) (ι := ι) hβle
        (⟨P, hPmem⟩ - combW).2).toLp
        ((⟨P, hPmem⟩ - combW : W) : RealConeModel κ ι → ℝ) = 0 := by
      change toBallLp (ι := ι) (κ := κ) (β := β) hβle
        (⟨P, hPmem⟩ - combW) = 0 at hsubzero
      exact hsubzero
    have h1 := Lp.eq_zero_iff_ae_eq_zero.mp hL
    have h2 := (memLp_ball_of_mem_explicitH2 (κ := κ) (ι := ι) hβle
      (⟨P, hPmem⟩ - combW).2).coeFn_toLp
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz2] at hz1
    have hfun := congrFun hsubfst z
    rw [hfun] at hz1
    simpa using hz1
  let Uset : Set (RealConeModel κ ι) :=
    Metric.ball (0 : RealConeModel κ ι) 1 ∩ regularModel κ ι
  have hUopen : IsOpen Uset := Metric.isOpen_ball.inter isOpen_regularModel
  have hPcont : ContinuousOn (fun z : RealConeModel κ ι => P z) Uset :=
    (explicitH2_le_classicalHarmonic hβle hPmem).contDiffOn.continuousOn.mono
      inter_subset_right
  have hPcombcont : ContinuousOn Pcomb Uset := by
    refine continuousOn_finset_sum _ fun i _ => ?_
    exact continuousOn_const.mul
      ((explicitH2_le_classicalHarmonic hβle (PB i).2).contDiffOn.continuousOn.mono
        inter_subset_right)
  have hzeroU : EqOn (fun z => P z - Pcomb z) 0 Uset := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume)
    · exact ae_restrict_of_ae_restrict_of_subset inter_subset_left hae
    · exact hUopen
    · exact hPcont.sub hPcombcont
    · exact continuousOn_const
  have hcoeff : ‖a‖ ≤ K * Real.sqrt (∫ z in Metric.ball (0 : RealConeModel κ ι) 1, P z ^ 2) := by
    have h1 : ‖a‖ ≤ K * ‖(Q : Lp ℝ 2 (volume.restrict
        (Metric.ball (0 : RealConeModel κ ι) 1)))‖ := by
      have hle := coeffLin.le_opNorm Q
      simpa [a, coeffLin] using hle
    have h2 : ‖(Q : Lp ℝ 2 (volume.restrict
        (Metric.ball (0 : RealConeModel κ ι) 1)))‖ =
        Real.sqrt (∫ z in Metric.ball (0 : RealConeModel κ ι) 1, P z ^ 2) := by
      change ‖toBallLp (ι := ι) (κ := κ) (β := β) hβle (⟨P, hPmem⟩ : W)‖ = _
      rw [m5_norm_toBallLp (κ := κ) (ι := ι) (β := β) hβle ⟨P, hPmem⟩]
    rwa [h2] at h1
  have hsum_le : ∑ i, |a i| ≤
      (Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * ‖a‖ := by
    calc ∑ i, |a i| ≤ ∑ i, ‖a‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa [Real.norm_eq_abs] using norm_le_pi_norm a i
      _ = (Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * ‖a‖ := by simp
  have hyU : y ∈ Uset := ⟨by simpa [mem_ball_zero_iff] using hy1, hy⟩
  have hPeq_near : (fun z : RealConeModel κ ι => P z) =ᶠ[𝓝 y] Pcomb := by
    filter_upwards [hUopen.mem_nhds hyU] with z hz
    exact sub_eq_zero.mp (hzeroU hz)
  have hApply_eq : D.apply P y = D.apply Pcomb y :=
    D1Op.apply_congr_of_eventuallyEq hPeq_near D
  have hApply_sum : D.apply Pcomb y = ∑ i, a i * D.apply (PB i : RealConeModel κ ι → ℝ) y := by
    have hFdiff : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ R))),
        DifferentiableAt ℝ (fun z : RealConeModel κ ι => a i * (PB i : RealConeModel κ ι → ℝ) z) y :=
      fun i _ => (hBdiff i y hy).const_mul (a i)
    have hsum1 : D.apply (fun z : RealConeModel κ ι => ∑ i, a i *
        (PB i : RealConeModel κ ι → ℝ) z) y =
        ∑ i, D.apply (fun z : RealConeModel κ ι => a i *
          (PB i : RealConeModel κ ι → ℝ) z) y :=
      D.apply_sum Finset.univ (fun i z => a i * (PB i : RealConeModel κ ι → ℝ) z) hFdiff hy
    have hsum2 : ∀ i, D.apply (fun z : RealConeModel κ ι => a i *
        (PB i : RealConeModel κ ι → ℝ) z) y =
        a i * D.apply (PB i : RealConeModel κ ι → ℝ) y := by
      intro i
      exact D.apply_const_smul (U := (PB i : RealConeModel κ ι → ℝ)) (hBdiff i y hy) (a i) hy
    calc D.apply Pcomb y
        = D.apply (fun z : RealConeModel κ ι => ∑ i, a i *
            (PB i : RealConeModel κ ι → ℝ) z) y := rfl
      _ = ∑ i, D.apply (fun z : RealConeModel κ ι => a i *
            (PB i : RealConeModel κ ι → ℝ) z) y := hsum1
      _ = ∑ i, a i * D.apply (PB i : RealConeModel κ ι → ℝ) y := by
          exact Finset.sum_congr rfl fun i _ => hsum2 i
  rw [hApply_eq, hApply_sum]
  set N : ℝ := Real.sqrt (∫ z in Metric.ball (0 : RealConeModel κ ι) 1, P z ^ 2)
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hrpow0 : 0 ≤ ‖y.cone a0‖ ^ μ := Real.rpow_nonneg (norm_nonneg _) μ
  calc |∑ i, a i * D.apply (PB i : RealConeModel κ ι → ℝ) y|
      ≤ ∑ i, |a i * D.apply (PB i : RealConeModel κ ι → ℝ) y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |a i| * |D.apply (PB i : RealConeModel κ ι → ℝ) y| := by
        refine Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ i, |a i| * (M i * ‖y.cone a0‖ ^ μ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (hMbound i D hD y hy hy1) (abs_nonneg _)
    _ = (∑ i, |a i| * M i) * ‖y.cone a0‖ ^ μ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (∑ i, |a i| * Msum) * ‖y.cone a0‖ ^ μ := by
        have hle : ∑ i, |a i| * M i ≤ ∑ i, |a i| * Msum := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hMi : M i ≤ Msum := Finset.single_le_sum (f := M) (fun j _ => hM0 j) (Finset.mem_univ i)
          exact mul_le_mul_of_nonneg_left hMi (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right hle hrpow0
    _ = (∑ i, |a i|) * Msum * ‖y.cone a0‖ ^ μ := by
        rw [← Finset.sum_mul]
    _ ≤ ((Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * ‖a‖) * Msum * ‖y.cone a0‖ ^ μ := by
        have h1 := mul_le_mul_of_nonneg_right hsum_le hMsum0
        exact mul_le_mul_of_nonneg_right h1 hrpow0
    _ ≤ ((Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * (K * N)) * Msum *
          ‖y.cone a0‖ ^ μ := by
        have h1 := mul_le_mul_of_nonneg_left hcoeff hK_nonneg
        have h2 := mul_le_mul_of_nonneg_right h1 hN0
        -- h2 : ‖a‖ * N ≤ K * N * N? Wait hcoeff: ‖a‖ ≤ K*N; no need h2
        have h3 : (Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * ‖a‖ ≤
            (Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * (K * N) :=
          mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h3 hMsum0) hrpow0
    _ = C * ‖y.cone a0‖ ^ μ * N := by
        dsimp [C]
        ring

end FirstOrderUniformExplicitH2


section FirstOrderScaling
open ConicalKahler.Sobolev.SwarmM2

lemma vfX_smul (a : κ) {r : ℝ} (hr : 0 < r) (z : RealConeModel κ ι) :
    SwarmM2.vfX a (r • z) = SwarmM2.vfX a z := by
  refine RealConeModel.ext_cone_eucl (fun b => ?_) (fun i => ?_)
  · by_cases hb : b = a
    · subst hb
      by_cases hz : z.cone b = 0
      · simp [SwarmM2.vfX, cone_coneIncl, cone_smul, hz]
      · simp only [SwarmM2.vfX, cone_smul, cone_coneIncl, ↓reduceIte, PiLp.smul_apply,
          smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        have hn0 : (↑‖z.cone b‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        rw [Complex.ofReal_inv, Complex.ofReal_inv, Complex.ofReal_mul]
        field_simp [hn0, hz, Complex.ofReal_ne_zero.mpr hr.ne']
    · simp [SwarmM2.vfX, cone_coneIncl, hb]
  · simp [SwarmM2.vfX]

lemma rotJ_smul (a : κ) (r : ℝ) (z : RealConeModel κ ι) :
    rotJ a (r • z) = r • rotJ a z := by
  simp [rotJ_apply, cone_smul, map_mul, Complex.real_smul]

lemma vfY_smul (β : κ → ConeAngle) (a : κ) {r : ℝ} (hr : 0 < r) (z : RealConeModel κ ι) :
    SwarmM2.vfY β a (r • z) = SwarmM2.vfY β a z := by
  change ((β a).beta * ‖(r • z).cone a‖)⁻¹ • rotJ a (r • z) =
    ((β a).beta * ‖z.cone a‖)⁻¹ • rotJ a z
  rw [rotJ_smul, cone_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, smul_smul]
  congr 1
  field_simp [hr.ne', (β a).pos.ne']

lemma frameField_m8_smul (β : κ → ConeAngle) (k : ConeVar κ ι) {r : ℝ} (hr : 0 < r)
    (z : RealConeModel κ ι) :
    ConicalKahler.Sobolev.M8.frameField_m8 β k (r • z) =
      ConicalKahler.Sobolev.M8.frameField_m8 β k z := by
  cases k with
  | r a => exact vfX_smul a hr z
  | θ a => exact vfY_smul β a hr z
  | s i => rfl

lemma frameD_smul_arg (β : κ → ConeAngle) (k : ConeVar κ ι) {r : ℝ} (hr : 0 < r)
    {U : RealConeModel κ ι → ℝ} {z : RealConeModel κ ι}
    (hU : DifferentiableAt ℝ U (r • z)) (hz : z ∈ regularModel κ ι) :
    frameD β k U (r • z) = r⁻¹ * frameD β k (fun w => U (r • w)) z := by
  have hyreg : (r • z) ∈ regularModel κ ι := by
    intro a
    simp only [cone_smul, mul_ne_zero_iff, Complex.ofReal_eq_zero]
    exact ⟨Complex.ofReal_ne_zero.mpr hr.ne', hz a⟩
  have hlin : DifferentiableAt ℝ (fun w : RealConeModel κ ι => r • w) z :=
    ((r • ContinuousLinearMap.id ℝ (RealConeModel κ ι)).hasFDerivAt).differentiableAt
  have hU' : DifferentiableAt ℝ (fun w => U (r • w)) z := hU.comp z hlin
  rw [ConicalKahler.Sobolev.M8.frameD_eq_dir_m8 β k hU hyreg,
    ConicalKahler.Sobolev.M8.frameD_eq_dir_m8 β k hU' hz]
  dsimp [dir]
  rw [frameField_m8_smul β k hr z]
  have hfd : HasFDerivAt (fun w : RealConeModel κ ι => U (r • w))
      ((fderiv ℝ U (r • z)).comp (r • ContinuousLinearMap.id ℝ (RealConeModel κ ι))) z := by
    have hcomp := (show HasFDerivAt U (fderiv ℝ U (r • z)) (r • z) from hU.hasFDerivAt).comp z
      (show HasFDerivAt (fun w : RealConeModel κ ι => r • w)
        (r • ContinuousLinearMap.id ℝ (RealConeModel κ ι)) z from
        (r • ContinuousLinearMap.id ℝ (RealConeModel κ ι)).hasFDerivAt)
    simpa [Function.comp_def] using hcomp
  rw [hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul,
    smul_eq_mul, ContinuousLinearMap.id_apply]
  field_simp [hr.ne']

lemma D1Op_apply_smul_arg {β : κ → ConeAngle} (D : D1Op β ι) {r : ℝ} (hr : 0 < r)
    {U : RealConeModel κ ι → ℝ} {z : RealConeModel κ ι}
    (hU : DifferentiableAt ℝ U (r • z)) (hz : z ∈ regularModel κ ι) :
    D.apply U (r • z) = r⁻¹ * D.apply (fun w => U (r • w)) z :=
  frameD_smul_arg β D.toVar hr hU hz

set_option maxHeartbeats 4000000 in
/-- Uniform first-order normal estimate for `explicitH2` on arbitrary balls. -/
theorem explicitH2_normalFirstOrder_bound [NeZero d] {β : κ → ConeAngle}
    (hβ : ∀ a, (β a).beta < 1) {μ : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (a0 : κ)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (R : ℝ), 0 < R → ∀ P ∈ explicitH2 (ι := ι) β,
        ∀ D : D1Op β ι, D.IsNormalAt a0 →
        ∀ z ∈ regularModel κ ι, ‖z‖ < R →
          |D.apply P z| ≤ C * (‖z.cone a0‖ / R) ^ μ * R⁻¹ *
            Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
              (Metric.ball (0 : 𝔼) R) R) := by
  classical
  obtain ⟨Cunit, hCunit0, hunit⟩ :=
    explicitH2_normalFirstOrder_bound_unit (κ := κ) (ι := ι) (β := β) hβ hμ1 hμ a0
  refine ⟨Cunit, hCunit0, ?_⟩
  intro R hR P hPmem D hD z hz hzR
  let P_R : RealConeModel κ ι → ℝ := fun y => P (R • y)
  have hPR : P_R ∈ explicitH2 (ι := ι) β := comp_smul_mem_explicitH2 hR hPmem
  let w : RealConeModel κ ι := R⁻¹ • z
  have hRw : R • w = z := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hwreg : w ∈ regularModel κ ι := by
    intro a
    have hza := hz a
    dsimp [w]
    rw [cone_smul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hR.ne')) hza
  have hwnorm : ‖w‖ < 1 := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have h1 : R⁻¹ * ‖z‖ < R⁻¹ * R := mul_lt_mul_of_pos_left hzR (inv_pos.mpr hR)
    simpa [inv_mul_cancel₀ hR.ne'] using h1
  have hbound := hunit P_R hPR D hD w hwreg hwnorm
  have hUdiff : DifferentiableAt ℝ P z :=
    (explicitH2_le_classicalHarmonic (fun a => le_of_lt (hβ a)) hPmem).differentiableAt hz
  have hscaled_eval : D.apply P z = R⁻¹ * D.apply P_R w := by
    have h := frameD_smul_arg β D.toVar hR (U := P) (z := w)
      (by simpa [hRw] using hUdiff) hwreg
    rw [hRw] at h
    simpa [D1Op.apply, P_R] using h
  have hwcone : ‖w.cone a0‖ = ‖z.cone a0‖ / R := by
    dsimp [w]
    rw [cone_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      div_eq_mul_inv, mul_comm]
  let PE : 𝔼 → ℝ := fun x => P ((coordIso e).symm x)
  let P_RE : 𝔼 → ℝ := fun x => P_R ((coordIso e).symm x)
  have hPR_E : P_RE = fun x : 𝔼 => PE (R • x) := by
    funext x
    simp only [P_RE, PE, P_R]
    have hsm : (coordIso e).symm (R • x) = R • (coordIso e).symm x := by simp
    rw [hsm]
  have hsqrt_eq : Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P_R y ^ 2) =
      Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) R) R) := by
    congr 1
    rw [ConicalKahler.Sobolev.M5HB.m5_integral_unit_eq_scaledNormSq (e := e) P_R]
    simp only [one_pow, one_mul]
    rw [show (fun x : 𝔼 => P_R ((coordIso e).symm x)) = P_RE from rfl, hPR_E]
    have hdil := setIntegral_ball_dilate (d := d) hR (0 : 𝔼) 1 (fun y => PE y ^ 2)
    simpa [scaledNormSq, smul_eq_mul] using hdil
  rw [hscaled_eval, abs_mul, abs_of_pos (inv_pos.mpr hR)]
  have hbound' : |D.apply P_R w| ≤ Cunit * (‖z.cone a0‖ / R) ^ μ *
      Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) R) R) := by
    rw [← hwcone, ← hsqrt_eq]
    exact hbound
  calc R⁻¹ * |D.apply P_R w|
      ≤ R⁻¹ * (Cunit * (‖z.cone a0‖ / R) ^ μ *
          Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) R) R)) :=
        mul_le_mul_of_nonneg_left hbound' (inv_nonneg.mpr hR.le)
    _ = Cunit * (‖z.cone a0‖ / R) ^ μ * R⁻¹ *
          Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) R) R) := by ring

end FirstOrderScaling


section FirstOrderTranslation
open ConicalKahler.Sobolev.SwarmM2

lemma vfX_add_pureEucl (a : κ) (c : ι → ℝ) (y : RealConeModel κ ι) :
    SwarmM2.vfX a (y + m9_pureEucl (κ := κ) (ι := ι) c) = SwarmM2.vfX a y := by
  refine RealConeModel.ext_cone_eucl (fun b => ?_) (fun i => ?_)
  · by_cases hb : b = a
    · subst hb
      simp [SwarmM2.vfX, cone_coneIncl]
    · simp [SwarmM2.vfX, cone_coneIncl, hb]
  · simp [SwarmM2.vfX]

lemma rotJ_add_pureEucl (a : κ) (c : ι → ℝ) (y : RealConeModel κ ι) :
    rotJ a (y + m9_pureEucl (κ := κ) (ι := ι) c) = rotJ a y := by
  refine RealConeModel.ext_cone_eucl (fun b => ?_) (fun i => ?_)
  · simp [rotJ_apply, cone_coneIncl]
  · simp [rotJ_apply, eucl_coneIncl]

lemma vfY_add_pureEucl (β : κ → ConeAngle) (a : κ) (c : ι → ℝ) (y : RealConeModel κ ι) :
    SwarmM2.vfY β a (y + m9_pureEucl (κ := κ) (ι := ι) c) = SwarmM2.vfY β a y := by
  refine RealConeModel.ext_cone_eucl (fun b => ?_) (fun i => ?_)
  · by_cases hb : b = a
    · subst hb
      simp [SwarmM2.vfY, SwarmM2.vfR, rotJ_apply, cone_coneIncl]
    · simp [SwarmM2.vfY, SwarmM2.vfR, rotJ_apply, cone_coneIncl, hb]
  · simp [SwarmM2.vfY, SwarmM2.vfR, rotJ_apply, eucl_coneIncl]

lemma frameField_add_pureEucl (β : κ → ConeAngle) (k : ConeVar κ ι) (c : ι → ℝ)
    (y : RealConeModel κ ι) :
    ConicalKahler.Sobolev.M8.frameField_m8 β k (y + m9_pureEucl (κ := κ) (ι := ι) c) =
      ConicalKahler.Sobolev.M8.frameField_m8 β k y := by
  cases k with
  | r a => exact vfX_add_pureEucl a c y
  | θ a => exact vfY_add_pureEucl β a c y
  | s i => rfl

lemma D1Op_apply_translate_add {β : κ → ConeAngle} (D : D1Op β ι) (c : ι → ℝ)
    {P : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hP : DifferentiableAt ℝ P (y + m9_pureEucl (κ := κ) (ι := ι) c))
    (hyreg : y ∈ regularModel κ ι)
    (hyureg : (y + m9_pureEucl (κ := κ) (ι := ι) c) ∈ regularModel κ ι) :
    D.apply (fun z => P (z + m9_pureEucl (κ := κ) (ι := ι) c)) y =
      D.apply P (y + m9_pureEucl (κ := κ) (ι := ι) c) := by
  have hlin : DifferentiableAt ℝ (fun z : RealConeModel κ ι =>
      z + m9_pureEucl (κ := κ) (ι := ι) c) y :=
    ((hasFDerivAt_id y).add_const (m9_pureEucl (κ := κ) (ι := ι) c)).differentiableAt
  have htransdiff : DifferentiableAt ℝ
      (fun z => P (z + m9_pureEucl (κ := κ) (ι := ι) c)) y := hP.comp y hlin
  rw [D.apply_eq_dir htransdiff hyreg, D.apply_eq_dir hP hyureg]
  dsimp [dir]
  rw [frameField_add_pureEucl β D.toVar c y]
  have hfd : HasFDerivAt (fun z : RealConeModel κ ι =>
      P (z + m9_pureEucl (κ := κ) (ι := ι) c)) (fderiv ℝ P
        (y + m9_pureEucl (κ := κ) (ι := ι) c)) y := by
    have h := hP.hasFDerivAt.comp y
      ((hasFDerivAt_id y).add_const (m9_pureEucl (κ := κ) (ι := ι) c))
    simpa [Function.comp_def] using h
  rw [hfd.fderiv]

lemma m9_pureEucl_neg (c : ι → ℝ) :
    m9_pureEucl (κ := κ) (ι := ι) (-c) = -m9_pureEucl (κ := κ) (ι := ι) c := by
  apply RealConeModel.ext_cone_eucl
  · intro a
    simp only [m9_pureEucl_cone]
    rw [show -m9_pureEucl (κ := κ) (ι := ι) c =
      (-1 : ℝ) • m9_pureEucl (κ := κ) (ι := ι) c by simp, cone_smul]
    simp [m9_pureEucl]
  · intro i
    simp only [m9_pureEucl_eucl]
    rw [show -m9_pureEucl (κ := κ) (ι := ι) c =
      (-1 : ℝ) • m9_pureEucl (κ := κ) (ι := ι) c by simp, eucl_smul]
    simp [m9_pureEucl]

lemma D1Op_apply_translate_sub {β : κ → ConeAngle} (D : D1Op β ι) (c : ι → ℝ)
    {P : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hP : DifferentiableAt ℝ P (y - m9_pureEucl (κ := κ) (ι := ι) c))
    (hyreg : y ∈ regularModel κ ι)
    (hyureg : (y - m9_pureEucl (κ := κ) (ι := ι) c) ∈ regularModel κ ι) :
    D.apply (fun z => P (z - m9_pureEucl (κ := κ) (ι := ι) c)) y =
      D.apply P (y - m9_pureEucl (κ := κ) (ι := ι) c) := by
  have h := D1Op_apply_translate_add (β := β) D (-c) (P := P) (y := y)
    (by simpa [m9_pureEucl_neg, sub_eq_add_neg] using hP) hyreg
    (by simpa [m9_pureEucl_neg, sub_eq_add_neg] using hyureg)
  simpa [m9_pureEucl_neg, sub_eq_add_neg] using h

/-- Translation of `scaledNormSq` on a ball centred at a common vertex. -/
lemma scaledNormSq_translate_pureEucl [NeZero d] (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R : ℝ) (P : RealConeModel κ ι → ℝ) :
    scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (coordIso e p) R) R =
      scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x + p))
        (Metric.ball (0 : 𝔼) R) R := by
  let pe : 𝔼 := coordIso e p
  let g : 𝔼 → ℝ := fun x => P ((coordIso e).symm x) ^ 2
  have hset : (· + pe) ⁻¹' Metric.ball pe R = Metric.ball (0 : 𝔼) R := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
  have hsub : ∀ x : 𝔼, P ((coordIso e).symm x + p) =
      P ((coordIso e).symm (x + pe)) := by
    intro x
    have h : (coordIso e).symm (x + pe) = (coordIso e).symm x + p := by
      apply (coordIso e).injective
      simp [pe, map_add]
    rw [h]
  unfold scaledNormSq
  congr 1
  change ∫ x in Metric.ball pe R, g x =
    ∫ x in Metric.ball (0 : 𝔼) R, P ((coordIso e).symm x + p) ^ 2
  have hrhs : ∫ x in Metric.ball (0 : 𝔼) R, P ((coordIso e).symm x + p) ^ 2 =
      ∫ x in Metric.ball (0 : 𝔼) R, g (x + pe) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [g, hsub x]
  rw [hrhs]
  exact (setIntegral_comp_add (v := pe) (Ω := Metric.ball pe R)
    (Ω' := Metric.ball (0 : 𝔼) R) measurableSet_ball hset g).symm

set_option maxHeartbeats 4000000 in
/-- First-order normal bound for `explicitH2` on balls centred at a common vertex. -/
theorem explicitH2_normalFirstOrder_bound_center [NeZero d] {β : κ → ConeAngle}
    (hβ : ∀ a, (β a).beta < 1) {μ : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (a0 : κ)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : RealConeModel κ ι), (∀ a, p.cone a = 0) →
      ∀ (R : ℝ), 0 < R → ∀ P ∈ explicitH2 (ι := ι) β,
        ∀ D : D1Op β ι, D.IsNormalAt a0 →
        ∀ z ∈ regularModel κ ι, dist z p < R →
          |D.apply P z| ≤ C * (‖z.cone a0‖ / R) ^ μ * R⁻¹ *
            Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
              (Metric.ball (coordIso e p) R) R) := by
  classical
  obtain ⟨C0, hC0, hbound0⟩ :=
    explicitH2_normalFirstOrder_bound (κ := κ) (ι := ι) (β := β) hβ hμ1 hμ a0 e
  refine ⟨C0, hC0, ?_⟩
  intro p hp R hR P hPmem D hD z hz hzRp
  have hp_eq : p = m9_pureEucl (κ := κ) (ι := ι) p.eucl :=
    eq_pureEucl_of_forall_cone_eq_zero hp
  let pe : RealConeModel κ ι := m9_pureEucl (κ := κ) (ι := ι) p.eucl
  let P' : RealConeModel κ ι → ℝ := fun w => P (w + pe)
  have hP'mem : P' ∈ explicitH2 (ι := ι) β := by
    have h := m9_contDiffOn_sub_pureEucl_mem_explicitH2 (β := β)
      (fun a => le_of_lt (hβ a)) hPmem (-p.eucl)
    have heq : (fun y : RealConeModel κ ι => P (y - m9_pureEucl (κ := κ) (ι := ι) (-p.eucl))) = P' := by
      funext y
      have hneg : m9_pureEucl (κ := κ) (ι := ι) (-p.eucl) = -pe := by
        apply RealConeModel.ext_cone_eucl
        · intro a
          simp only [m9_pureEucl_cone]
          rw [show -pe = (-1 : ℝ) • pe by simp, cone_smul]
          simp [pe, m9_pureEucl]
        · intro i
          simp only [m9_pureEucl_eucl]
          rw [show -pe = (-1 : ℝ) • pe by simp, eucl_smul]
          simp [pe, m9_pureEucl]
      rw [hneg, sub_neg_eq_add]
    rwa [heq] at h
  let w : RealConeModel κ ι := z - pe
  have hwz : w + pe = z := by dsimp [w]; abel
  have hwreg : w ∈ regularModel κ ι := by
    intro a
    rw [show w.cone a = z.cone a by dsimp [w, pe]; simp]
    exact hz a
  have hwnorm : ‖w‖ < R := by
    have hdist : dist z p = ‖w‖ := by
      rw [hp_eq]
      dsimp [w, pe]
      rw [dist_eq_norm]
    simpa [hdist] using hzRp
  have hdiff_z : DifferentiableAt ℝ P z :=
    (explicitH2_le_classicalHarmonic (fun a => le_of_lt (hβ a)) hPmem).differentiableAt hz
  have hP_diff : DifferentiableAt ℝ P (w + pe) := by
    simpa [hwz] using hdiff_z
  have hyz : (w + m9_pureEucl (κ := κ) (ι := ι) p.eucl) ∈ regularModel κ ι := by
    change w + pe ∈ regularModel κ ι
    rw [hwz]
    exact hz
  have htrans := D1Op_apply_translate_add (β := β) D p.eucl
    (P := P) (y := w) hP_diff hwreg hyz
  have hval_eq : D.apply P z = D.apply P' w := by
    have h := htrans
    rw [hwz] at h
    simpa [P', pe] using h.symm
  have hbound := hbound0 R hR P' hP'mem D hD w hwreg hwnorm
  have hwcone : ‖w.cone a0‖ = ‖z.cone a0‖ := by
    dsimp [w, pe]
    simp
  have hsc : scaledNormSq (fun x : 𝔼 => P' ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R =
      scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (coordIso e p) R) R := by
    have hsub : ∀ x : 𝔼, P' ((coordIso e).symm x) =
        P ((coordIso e).symm x + pe) := by
      intro x
      dsimp [P']
    have hpe : pe = p := hp_eq.symm
    rw [show (fun x : 𝔼 => P' ((coordIso e).symm x)) =
        (fun x : 𝔼 => P ((coordIso e).symm x + pe)) from funext hsub]
    rw [hpe, ← scaledNormSq_translate_pureEucl e p R P]
  rw [hval_eq]
  have hbound' : |D.apply P' w| ≤ C0 * (‖z.cone a0‖ / R) ^ μ * R⁻¹ *
      Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (coordIso e p) R) R) := by
    rw [← hwcone, ← hsc]
    exact hbound
  exact hbound'

end FirstOrderTranslation


section FirstOrderHarmonicCommon
open ConicalKahler.Sobolev.SwarmM2

set_option maxHeartbeats 4000000 in
/-- **First-order normal vanishing at a common vertex (Remark 5.3).**
For a weakly harmonic function near a common vertex, the normal first-order frame
derivatives `∂_{r_a}`, `(β_a r_a)⁻¹∂_{θ_a}` satisfy the zero-constant Hölder bound. -/
theorem harmonic_commonVertex_firstOrder_zeroBound [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (a0 : κ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : RealConeModel κ ι), (∀ a, p.cone a = 0) →
      ∀ (R : ℝ) (hR : 0 < R)
        (h : L2Pair volume (Metric.ball (coordIso e p) R))
        (U : RealConeModel κ ι → ℝ),
        (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
        ∀ (D : D1Op β ι), D.IsNormalAt a0 →
        ∀ y ∈ regularModel κ ι, 0 < ‖y - p‖ → ‖y - p‖ < R / 4 →
          |D.apply U y| ≤
            C * (‖y - p‖ / R) ^ μ * R⁻¹ *
              √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
  classical
  obtain ⟨Chb, hChb⟩ := harmonic_bound hd β hβ e
  obtain ⟨Cexp, hCexp0, hExp⟩ :=
    explicitH2_normalFirstOrder_bound (κ := κ) (ι := ι) (β := β) hβ hμ1 hμ a0 e
  let CH : ℝ := |Chb|
  have hCH0 : 0 ≤ CH := abs_nonneg _
  let Cnorm : ℝ := max 1 ((β a0).beta)⁻¹
  have hCnorm0 : 0 ≤ Cnorm := le_trans zero_le_one (le_max_left _ _)
  let CW : ℝ := CH * Cnorm * (4 * Real.sqrt ((8 : ℝ) ^ d) * (2 : ℝ) ^ (2 + μ))
  have hCW0 : 0 ≤ CW := by
    dsimp [CW]
    positivity
  refine ⟨Cexp + CW, add_nonneg hCexp0 hCW0, ?_⟩
  intro p hp R hR h U hh hrep D hD y hyreg hypos hyR
  have hβle : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  have hpure := eq_pureEucl_of_forall_cone_eq_zero (κ := κ) (ι := ι) hp
  -- vertex expansion near p
  obtain ⟨P, hP, hPbound, hdecay⟩ :=
    vertex_expansion hd β hβ e hμ1 hμ hp hR hh
  let pe : RealConeModel κ ι := m9_pureEucl (κ := κ) (ι := ι) p.eucl
  let Psh : RealConeModel κ ι → ℝ := fun y => P (y - p)
  have hPsh_eq : Psh = fun y => P (y - pe) := by
    funext y
    dsimp [Psh, pe]
    exact congrArg (fun z => P (y - z)) hpure
  have hPsh_mem : Psh ∈ explicitH2 (ι := ι) β := by
    rw [hPsh_eq]
    exact m9_contDiffOn_sub_pureEucl_mem_explicitH2 hβle hP p.eucl
  have hPsh_cd : ContDiffOn ℝ 2 Psh (regularModel κ ι) := by
    rw [hPsh_eq]
    exact m9_contDiffOn_sub_pureEucl_of_explicitH2 hβle hP p.eucl
  obtain ⟨Ppair, hPweak, hPrep⟩ :=
    m9_exists_isRep_explicitH2 hβle hPsh_mem e (Ω := Metric.ball (coordIso e p) R)
      Metric.isOpen_ball Metric.isBounded_ball
  let Wpair : L2Pair volume (Metric.ball (coordIso e p) R) := h - Ppair
  let UW : RealConeModel κ ι → ℝ := fun y => U y - Psh y
  have hWweak : (coneCoeff β e).IsWeakSolution 0 Wpair :=
    m9_isWeakSolution_zero_sub hh hPweak
  have hWrep : IsRep e Wpair UW := m9_isRep_sub hrep hPrep
  let Wt : 𝔼 → ℝ := fun x => (h.fst : 𝔼 → ℝ) x - P ((coordIso e).symm x - p)
  have hW_ae : (Wpair.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (coordIso e p) R)] Wt := by
    filter_upwards [hrep.ae_eq, hPrep.ae_eq, Lp.coeFn_sub h.fst Ppair.fst] with x hx1 hx2 hx3
    dsimp only [Wpair, Wt]
    rw [WithLp.sub_fst, hx3, Pi.sub_apply, hx1, hx2]
  have hWdecay : ∀ r : ℝ, 0 < r → r ≤ R →
      scaledNormSq (Wpair.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) r) r ≤
        (r / R) ^ (2 * (2 + μ)) *
          scaledNormSq h.fst (Metric.ball (coordIso e p) R) R := by
    intro r hr hrR
    have hsub : Metric.ball (coordIso e p) r ⊆ Metric.ball (coordIso e p) R :=
      Metric.ball_subset_ball hrR
    have haer : (Wpair.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (coordIso e p) r)] Wt :=
      ae_restrict_of_ae_restrict_of_subset hsub hW_ae
    rw [m9_scaledNormSq_congr_ae haer]
    exact hdecay r hr hrR
  set δ : ℝ := ‖y - p‖ with hδdef
  set r₀ : ℝ := δ / 4 with hr₀def
  have hδpos : 0 < δ := hypos
  have hr₀pos : 0 < r₀ := by rw [hr₀def]; positivity
  have hdistyp : dist y p = δ := by rw [hδdef, dist_eq_norm]
  have hsub_yp : Metric.ball (coordIso e y) r₀ ⊆ Metric.ball (coordIso e p) R := by
    refine m8v_ball_subset_coord (e := e) (x := y) (y := p) (r := r₀) (R := R) ?_
    rw [hdistyp]
    have : δ + r₀ = 5 * δ / 4 := by rw [hr₀def]; ring
    rw [this]
    nlinarith
  have hy_mem_ball : y ∈ Metric.ball p R := by
    rw [Metric.mem_ball, hdistyp]
    nlinarith
  have hy_in : y ∈ coordIso e ⁻¹' Metric.ball (coordIso e p) R ∩ regularModel κ ι := by
    refine ⟨?_, hyreg⟩
    rw [swarm_preimage_ball_coordIso]
    exact hy_mem_ball
  have hWres : (coneCoeff β e).IsWeakSolution 0 (L2Pair.restrict hsub_yp Wpair) := by
    simpa using hWweak.restrict hsub_yp
  have hWresrep : IsRep e (L2Pair.restrict hsub_yp Wpair) UW :=
    swarm_IsRep_restrict hsub_yp hWrep
  obtain ⟨-, hder_y, -⟩ :=
    hChb y r₀ (L2Pair.restrict hsub_yp Wpair) UW hyreg hr₀pos hWres hWresrep
  -- compare the scaled norms
  have h2δpos : 0 < 2 * δ := by positivity
  have h2δR : 2 * δ ≤ R := by nlinarith
  have hsub_small : Metric.ball (coordIso e y) r₀ ⊆
      Metric.ball (coordIso e p) (2 * δ) := by
    refine m8v_ball_subset_coord (e := e) (x := y) (y := p) (r := r₀) (R := 2 * δ) ?_
    rw [hdistyp, hr₀def]
    nlinarith
  have hintW2δ : IntegrableOn (fun z => (Wpair.fst : 𝔼 → ℝ) z ^ 2)
      (Metric.ball (coordIso e p) (2 * δ)) volume := by
    have hmem : MemLp (Wpair.fst : 𝔼 → ℝ) 2
        (volume.restrict (Metric.ball (coordIso e p) R)) := Lp.memLp Wpair.fst
    have hsqR : IntegrableOn (fun z => (Wpair.fst : 𝔼 → ℝ) z ^ 2)
        (Metric.ball (coordIso e p) R) volume :=
      (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    exact hsqR.mono_set (Metric.ball_subset_ball h2δR)
  have hnorm_restrict :
      scaledNormSq (L2Pair.restrict hsub_yp Wpair).fst (Metric.ball (coordIso e y) r₀) r₀ =
        scaledNormSq (Wpair.fst : 𝔼 → ℝ) (Metric.ball (coordIso e y) r₀) r₀ := by
    simpa only [L2Pair.restrict_fst] using
      m5_scaledNormSq_restrict_fst hsub_yp Wpair r₀
  have hscale_compare :
      scaledNormSq (L2Pair.restrict hsub_yp Wpair).fst (Metric.ball (coordIso e y) r₀) r₀ ≤
        (2 * δ / r₀) ^ d *
          scaledNormSq (Wpair.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) (2 * δ)) (2 * δ) := by
    rw [hnorm_restrict]
    exact scaledNormSq_ball_le_of_subset (f := (Wpair.fst : 𝔼 → ℝ)) hr₀pos h2δpos hsub_small
      hintW2δ
  have hratio_eq : (2 * δ) / r₀ = 8 := by rw [hr₀def]; field_simp; ring
  have hsqrt_le :
      √(scaledNormSq (L2Pair.restrict hsub_yp Wpair).fst (Metric.ball (coordIso e y) r₀) r₀) ≤
        Real.sqrt ((8 : ℝ) ^ d) * (2 * δ / R) ^ (2 + μ) *
          √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
    have hsqrtmono := Real.sqrt_le_sqrt hscale_compare
    have hdec2 := hWdecay (2 * δ) h2δpos h2δR
    have hsqrtdec : √(scaledNormSq (Wpair.fst : 𝔼 → ℝ)
          (Metric.ball (coordIso e p) (2 * δ)) (2 * δ)) ≤
        √((2 * δ / R) ^ (2 * (2 + μ))) *
          √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
      calc
        √(scaledNormSq (Wpair.fst : 𝔼 → ℝ)
            (Metric.ball (coordIso e p) (2 * δ)) (2 * δ))
            ≤ √((2 * δ / R) ^ (2 * (2 + μ)) *
                scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) :=
              Real.sqrt_le_sqrt hdec2
        _ = √((2 * δ / R) ^ (2 * (2 + μ))) *
              √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
              rw [Real.sqrt_mul (Real.rpow_nonneg (div_nonneg h2δpos.le hR.le) _)]
    calc
      √(scaledNormSq (L2Pair.restrict hsub_yp Wpair).fst
          (Metric.ball (coordIso e y) r₀) r₀)
          ≤ √((2 * δ / r₀) ^ d *
              scaledNormSq (Wpair.fst : 𝔼 → ℝ)
                (Metric.ball (coordIso e p) (2 * δ)) (2 * δ)) := hsqrtmono
      _ = Real.sqrt ((8 : ℝ) ^ d) *
              √(scaledNormSq (Wpair.fst : 𝔼 → ℝ)
                (Metric.ball (coordIso e p) (2 * δ)) (2 * δ)) := by
              rw [hratio_eq, Real.sqrt_mul (by positivity)]
      _ ≤ Real.sqrt ((8 : ℝ) ^ d) *
              (√((2 * δ / R) ^ (2 * (2 + μ))) *
                √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R)) := by
              exact mul_le_mul_of_nonneg_left hsqrtdec (Real.sqrt_nonneg _)
      _ = Real.sqrt ((8 : ℝ) ^ d) * (2 * δ / R) ^ (2 + μ) *
              √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
              have hsqrtpow : √((2 * δ / R) ^ (2 * (2 + μ))) =
                  (2 * δ / R) ^ (2 + μ) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg h2δpos.le hR.le)]
                congr 1
                ring
              rw [hsqrtpow]
              ring
  -- bound the remainder term through the gradient bound
  have hUWcd : ContDiffAt ℝ 2 UW y := m9_isRep_contDiffAt Metric.isOpen_ball hWrep hy_in
  have hUWdiff : DifferentiableAt ℝ UW y := hUWcd.differentiableAt (by norm_num)
  have hframe_norm : ‖ConicalKahler.Sobolev.M8.frameField_m8 β D.toVar y‖ ≤ Cnorm := by
    cases D with
    | r a1 =>
        have h1 : a1 = a0 := hD
        subst a1
        dsimp [D1Op.toVar, ConicalKahler.Sobolev.M8.frameField_m8, Cnorm]
        exact (norm_vfX (hyreg a0)).le.trans (le_max_left _ _)
    | θ a1 =>
        have h1 : a1 = a0 := hD
        subst a1
        dsimp [D1Op.toVar, ConicalKahler.Sobolev.M8.frameField_m8, Cnorm]
        exact (norm_vfY β (hyreg a0)).le.trans (le_max_right _ _)
    | s i => exact absurd hD id
  have hDW_eq : D.apply UW y =
      fderiv ℝ UW y (ConicalKahler.Sobolev.M8.frameField_m8 β D.toVar y) := by
    rw [D.apply_eq_dir hUWdiff hyreg]
    rfl
  have hder_abs : ‖fderiv ℝ UW y‖ ≤ CH * r₀⁻¹ *
      √(scaledNormSq (L2Pair.restrict hsub_yp Wpair).fst (Metric.ball (coordIso e y) r₀) r₀) := by
    have h1 : Chb * r₀⁻¹ ≤ CH * r₀⁻¹ :=
      mul_le_mul_of_nonneg_right (le_abs_self Chb) (inv_nonneg.mpr hr₀pos.le)
    exact hder_y.trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
  have hDW_bound : |D.apply UW y| ≤
      CH * Cnorm * r₀⁻¹ *
        (Real.sqrt ((8 : ℝ) ^ d) * (2 * δ / R) ^ (2 + μ) *
          √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R)) := by
    rw [hDW_eq]
    have hle := (ContinuousLinearMap.le_opNorm (fderiv ℝ UW y)
      (ConicalKahler.Sobolev.M8.frameField_m8 β D.toVar y))
    have hnormeq : |fderiv ℝ UW y (ConicalKahler.Sobolev.M8.frameField_m8 β D.toVar y)| =
        ‖fderiv ℝ UW y (ConicalKahler.Sobolev.M8.frameField_m8 β D.toVar y)‖ :=
      (Real.norm_eq_abs _).symm
    rw [hnormeq]
    calc ‖fderiv ℝ UW y (ConicalKahler.Sobolev.M8.frameField_m8 β D.toVar y)‖
        ≤ ‖fderiv ℝ UW y‖ * ‖ConicalKahler.Sobolev.M8.frameField_m8 β D.toVar y‖ := hle
      _ ≤ (CH * r₀⁻¹ *
              √(scaledNormSq (L2Pair.restrict hsub_yp Wpair).fst
                (Metric.ball (coordIso e y) r₀) r₀)) * Cnorm :=
            mul_le_mul hder_abs hframe_norm (norm_nonneg _)
              (by positivity : 0 ≤ CH * r₀⁻¹ * √(scaledNormSq
                (L2Pair.restrict hsub_yp Wpair).fst (Metric.ball (coordIso e y) r₀) r₀))
      _ ≤ (CH * r₀⁻¹ *
              (Real.sqrt ((8 : ℝ) ^ d) * (2 * δ / R) ^ (2 + μ) *
                √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R))) * Cnorm := by
            gcongr
      _ = CH * Cnorm * r₀⁻¹ *
            (Real.sqrt ((8 : ℝ) ^ d) * (2 * δ / R) ^ (2 + μ) *
              √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R)) := by ring
  -- bound the explicit harmonic part
  have hz : y - pe ∈ regularModel κ ι := by
    rw [show y - pe = y - m9_pureEucl (κ := κ) (ι := ι) p.eucl from rfl,
      m9_mem_regularModel_sub_pureEucl_iff]
    exact hyreg
  have hPdiff_z : DifferentiableAt ℝ P (y - pe) :=
    (explicitH2_le_classicalHarmonic hβle hP).differentiableAt hz
  have hDPsh_eq : D.apply Psh y = D.apply P (y - pe) := by
    rw [hPsh_eq]
    exact D1Op_apply_translate_sub (β := β) D p.eucl
      (P := P) (y := y) hPdiff_z hyreg (by
        rw [show y - m9_pureEucl (κ := κ) (ι := ι) p.eucl = y - pe from rfl]
        exact hz)
  have hznorm : ‖y - pe‖ < R := by
    have heq : ‖y - pe‖ = δ := by
      have hpe : pe = p := hpure.symm
      rw [hpe, hδdef]
    rw [heq]
    nlinarith
  have hExp_bound := hExp R hR P hP D hD (y - pe) hz hznorm
  have hconele : ‖(y - pe).cone a0‖ ≤ δ := by
    have h1 := norm_cone_le (y - pe) a0
    have h2 : ‖y - pe‖ = δ := by
      have hpe : pe = p := hpure.symm
      rw [hpe, hδdef]
    linarith
  have hpowle : (‖(y - pe).cone a0‖ / R) ^ μ ≤ (δ / R) ^ μ := by
    apply Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hR.le)
    exact div_le_div_of_nonneg_right hconele hR.le
    exact hμ0.le
  have hsqrtP : Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) R) R) ≤
      Real.sqrt (scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) :=
    Real.sqrt_le_sqrt hPbound
  have hDPsh_bound : |D.apply Psh y| ≤
      Cexp * (δ / R) ^ μ * R⁻¹ *
        √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
    rw [hDPsh_eq]
    calc |D.apply P (y - pe)|
        ≤ Cexp * (‖(y - pe).cone a0‖ / R) ^ μ * R⁻¹ *
            √(scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
              (Metric.ball (0 : 𝔼) R) R) := hExp_bound
      _ ≤ Cexp * (δ / R) ^ μ * R⁻¹ *
            √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
          have hnonneg : 0 ≤ Cexp * (δ / R) ^ μ * R⁻¹ := by
            have hq := Real.rpow_nonneg (div_nonneg hδpos.le hR.le) μ
            positivity
          have hleft : Cexp * (‖(y - pe).cone a0‖ / R) ^ μ * R⁻¹ ≤
              Cexp * (δ / R) ^ μ * R⁻¹ := by
            have h1 : Cexp * (‖(y - pe).cone a0‖ / R) ^ μ ≤
                Cexp * (δ / R) ^ μ :=
              mul_le_mul_of_nonneg_left hpowle hCexp0
            exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hR.le)
          exact mul_le_mul hleft hsqrtP (Real.sqrt_nonneg _) hnonneg
  -- decompose U into the explicit harmonic part and the remainder
  have hU_eq : U = fun z => Psh z + UW z := by
    funext z
    dsimp [UW]
    ring
  have hPsh_diff_y : DifferentiableAt ℝ Psh y :=
    (hPsh_cd.contDiffAt (isOpen_regularModel.mem_nhds hyreg)).differentiableAt (by norm_num)
  have hDU_sum : D.apply U y = D.apply Psh y + D.apply UW y := by
    rw [hU_eq]
    exact D.apply_add (U := Psh) (V := UW) hPsh_diff_y hUWdiff hyreg
  -- convert the remainder bound to the desired form
  have hδR_le : δ / R ≤ 1 := by
    rw [div_le_one hR]
    nlinarith
  have hqpos : 0 < δ / R := div_pos hδpos hR
  have h2δpow : (2 * δ / R) ^ (2 + μ) =
      (2 : ℝ) ^ (2 + μ) * (δ / R) ^ (2 + μ) := by
    rw [show 2 * δ / R = (2 : ℝ) * (δ / R) by ring]
    exact Real.mul_rpow (by norm_num) (div_nonneg hδpos.le hR.le)
  have hpowδ : (δ / R) ^ (2 + μ) = (δ / R) ^ μ * (δ / R) ^ 2 := by
    rw [show (δ / R) ^ (2 + μ) = (δ / R) ^ (μ + 2) by congr 1; ring]
    rw [Real.rpow_add hqpos]
    norm_num [Real.rpow_two]
  have hδR2 : (δ / R) ^ 2 = δ ^ 2 * R⁻¹ ^ 2 := by
    rw [div_pow, inv_pow, div_eq_mul_inv]
  have hfac_eq : r₀⁻¹ * (2 * δ / R) ^ (2 + μ) =
      4 * (2 : ℝ) ^ (2 + μ) * (δ / R) ^ μ * (δ / R) * R⁻¹ := by
    rw [hr₀def, h2δpow, hpowδ, hδR2]
    field_simp [hδpos.ne', hR.ne']
  have hfac_le : r₀⁻¹ * (2 * δ / R) ^ (2 + μ) ≤
      4 * (2 : ℝ) ^ (2 + μ) * (δ / R) ^ μ * R⁻¹ := by
    rw [hfac_eq]
    have hqμ0 : 0 ≤ (δ / R) ^ μ := Real.rpow_nonneg hqpos.le μ
    have hconst0 : 0 ≤ 4 * (2 : ℝ) ^ (2 + μ) * (δ / R) ^ μ := by positivity
    have hstep : (δ / R) * R⁻¹ ≤ 1 * R⁻¹ :=
      mul_le_mul_of_nonneg_right hδR_le (inv_nonneg.mpr hR.le)
    calc 4 * (2 : ℝ) ^ (2 + μ) * (δ / R) ^ μ * (δ / R) * R⁻¹
        = (4 * (2 : ℝ) ^ (2 + μ) * (δ / R) ^ μ) * ((δ / R) * R⁻¹) := by ring
      _ ≤ (4 * (2 : ℝ) ^ (2 + μ) * (δ / R) ^ μ) * (1 * R⁻¹) :=
          mul_le_mul_of_nonneg_left hstep hconst0
      _ = 4 * (2 : ℝ) ^ (2 + μ) * (δ / R) ^ μ * R⁻¹ := by ring
  have hDW_bound' : |D.apply UW y| ≤
      CW * (δ / R) ^ μ * R⁻¹ *
        √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
    refine hDW_bound.trans ?_
    have hN0 : 0 ≤ √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) :=
      Real.sqrt_nonneg _
    have hA0 : 0 ≤ CH * Cnorm * Real.sqrt ((8 : ℝ) ^ d) := by positivity
    calc CH * Cnorm * r₀⁻¹ *
          (Real.sqrt ((8 : ℝ) ^ d) * (2 * δ / R) ^ (2 + μ) *
            √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R))
        = CH * Cnorm * Real.sqrt ((8 : ℝ) ^ d) *
            (r₀⁻¹ * (2 * δ / R) ^ (2 + μ)) *
            √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by ring
      _ ≤ CH * Cnorm * Real.sqrt ((8 : ℝ) ^ d) *
            (4 * (2 : ℝ) ^ (2 + μ) * (δ / R) ^ μ * R⁻¹) *
            √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
          gcongr
      _ = CW * (δ / R) ^ μ * R⁻¹ *
            √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
          dsimp [CW]
          ring
  rw [hDU_sum]
  calc |D.apply Psh y + D.apply UW y|
      ≤ |D.apply Psh y| + |D.apply UW y| := abs_add_le _ _
    _ ≤ (Cexp + CW) * (δ / R) ^ μ * R⁻¹ *
          √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by
        have := add_le_add hDPsh_bound hDW_bound'
        calc |D.apply Psh y| + |D.apply UW y|
            ≤ Cexp * (δ / R) ^ μ * R⁻¹ *
                √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) +
              CW * (δ / R) ^ μ * R⁻¹ *
                √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := this
          _ = (Cexp + CW) * (δ / R) ^ μ * R⁻¹ *
                √(scaledNormSq h.fst (Metric.ball (coordIso e p) R) R) := by ring

end FirstOrderHarmonicCommon


section FirstOrderExplicitH2Tendsto
open ConicalKahler.Sobolev.SwarmM2

/-- **Normal first derivatives of explicit harmonic polynomials vanish on every stratum.**
For any point `x` with `x.cone a0 = 0` (other cone radii may be non-zero), every normal
first-order frame derivative of every `P ∈ explicitH2` tends to `0` as `y → x` through
regular points. -/
theorem explicitH2_normalFirstOrder_tendsto_zero_at_stratum [NeZero d]
    {β : κ → ConeAngle} (hβ : ∀ a, (β a).beta < 1) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta)
    (a0 : κ) (e : RealConeIndex κ ι ≃ Fin d)
    {x : RealConeModel κ ι} (hxcone : x.cone a0 = 0) (hxball : ‖x‖ < 1) :
    ∀ P ∈ explicitH2 (ι := ι) β, ∀ D : D1Op β ι, D.IsNormalAt a0 →
      Tendsto (fun y : RealConeModel κ ι => D.apply P y)
        (𝓝[regularModel κ ι] x) (𝓝 0) := by
  classical
  obtain ⟨C0, hC0, hbound⟩ :=
    explicitH2_normalFirstOrder_bound (κ := κ) (ι := ι) (β := β) hβ hμ1 hμ a0 e
  intro P hPmem D hD
  let S : ℝ := Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
    (Metric.ball (0 : 𝔼) 2) 2)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  let g : RealConeModel κ ι → ℝ := fun y =>
    C0 * (‖y.cone a0‖ / 2) ^ μ * (2 : ℝ)⁻¹ * S
  have hcont_cone : Tendsto (fun y : RealConeModel κ ι => ‖y.cone a0‖)
      (𝓝[regularModel κ ι] x) (𝓝 0) := by
    have h0 := (((RealConeModel.continuous_cone a0).norm.continuousAt (x := x)).tendsto).mono_left
      (nhdsWithin_le_nhds (s := regularModel κ ι))
    simpa [hxcone] using h0
  have hcont_rpow : Tendsto (fun y : RealConeModel κ ι => (‖y.cone a0‖ / 2) ^ μ)
      (𝓝[regularModel κ ι] x) (𝓝 0) := by
    have hdiv : Tendsto (fun y : RealConeModel κ ι => ‖y.cone a0‖ / 2)
        (𝓝[regularModel κ ι] x) (𝓝 0) := by
      simpa using hcont_cone.div_const 2
    have hrpow0 := ((Real.continuous_rpow_const hμ0.le).continuousAt (x := (0 : ℝ))).tendsto
    have hcomp := hrpow0.comp hdiv
    simpa [Function.comp_def, Real.zero_rpow hμ0.ne'] using hcomp
  have hg_tendsto : Tendsto g (𝓝[regularModel κ ι] x) (𝓝 0) := by
    have h := (hcont_rpow.const_mul C0).mul_const ((2 : ℝ)⁻¹ * S)
    simpa [g, mul_assoc] using h
  have hle_ev : ∀ᶠ y in 𝓝[regularModel κ ι] x, |D.apply P y| ≤ g y := by
    have hball : ∀ᶠ y in 𝓝 (x : RealConeModel κ ι), ‖y - x‖ < 1 :=
      Metric.ball_mem_nhds x zero_lt_one
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hyball hyreg
    have hy2 : ‖y‖ < 2 := by
      have htri := norm_add_le (y - x) x
      rw [sub_add_cancel] at htri
      linarith
    have h := hbound 2 (by norm_num) P hPmem D hD y hyreg hy2
    simpa [g, S] using h
  have hzero : Tendsto (fun _ : RealConeModel κ ι => (0 : ℝ))
      (𝓝[regularModel κ ι] x) (𝓝 0) := tendsto_const_nhds
  have habs_tendsto : Tendsto (fun y : RealConeModel κ ι => |D.apply P y|)
      (𝓝[regularModel κ ι] x) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hg_tendsto
      (Eventually.of_forall fun y => abs_nonneg _) hle_ev
  have hnorm : Tendsto (fun y : RealConeModel κ ι => ‖D.apply P y‖)
      (𝓝[regularModel κ ι] x) (𝓝 0) := by
    simpa [Real.norm_eq_abs] using habs_tendsto
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

end FirstOrderExplicitH2Tendsto


/-- **Remark 5.2 on a partial stratum, cone-ball form.**  If `x.cone a0 = 0` and
`D` is a mixed operator involving `a0`, then any Campanato constant satisfying the
cone-ball estimate of Theorem 1.1 must be `0`.  The Euclidean ball of the same
radius is contained in the cone ball because `d_g ≤ |·|` for cone angles `≤ 1`. -/
theorem schauder_partialStrata_mixed_campanatoConstant_eq_zero [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (hα0 : 0 < α) (hαμ : α < μ)
    {f : RealConeModel κ ι → ℝ}
    {F : Lp ℝ 2 (volume.restrict (Metric.ball (0 : 𝔼) 2))}
    {u : L2Pair volume (Metric.ball (0 : 𝔼) 2)}
    {U : RealConeModel κ ι → ℝ}
    (hf : ∃ H₀ : ℝ, ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 2,
      ∀ z ∈ Metric.ball (0 : RealConeModel κ ι) 2,
        |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι)
          (ConeProduct.mk z) ^ α)
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) 2)]
      (fun x => f ((coordIso e).symm x)))
    (hu : (coneCoeff β e).IsWeakSolution (-F) u) (hU : IsRep e u U)
    {x : RealConeModel κ ι} (hx : x ∈ Metric.ball (0 : RealConeModel κ ι) 1)
    (a0 : κ) (hxcone0 : x.cone a0 = 0)
    {H : ℝ} (hH : 0 ≤ H)
    (hfx : ∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
      |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk y) ^ α)
    {D : D2Op β ι} (hD : MixedAtCone a0 D)
    {τ K : ℝ} (hK : 0 ≤ K)
    (hτ : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      IntegrableOn (fun y => (D.eval U y - τ) ^ 2)
        (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) ∧
      Real.sqrt ((ρ ^ d)⁻¹ *
        ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
          (D.eval U y - τ) ^ 2) ≤ K * ρ ^ α) :
    τ = 0 := by
  have hconverted : ∀ ρ : ℝ, 0 < ρ → ρ ≤ (1 / 2 : ℝ) →
      IntegrableOn (fun y => (D.eval U y - τ) ^ 2) (Metric.ball x ρ) ∧
      ∫ y in Metric.ball x ρ, (D.eval U y - τ) ^ 2 ≤
        (K * ρ ^ α) ^ 2 * ρ ^ d := by
    intro ρ hρ0 hρhalf
    obtain ⟨hint, hsqrt⟩ := hτ ρ hρ0 hρhalf
    have hsub : Metric.ball x ρ ⊆
        ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ := by
      intro y hy
      have hy' : ‖x - y‖ < ρ := by
        rw [Metric.mem_ball, dist_eq_norm] at hy
        rwa [norm_sub_rev]
      have hle := (ConeProduct.dist_bounds_of_le_one (β := β) (fun a => (hβ a).le)
        (b := 0) le_rfl (by norm_num) (fun a => (β a).pos.le) x y).2
      rw [Set.mem_preimage, Metric.mem_ball, dist_comm]
      exact hle.trans_lt hy' 
    refine ⟨hint.mono_set hsub, ?_⟩
    have hmono := setIntegral_mono_set hint (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hsub)
    have hvol_nonneg : 0 ≤ (ρ ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hρ0.le d)
    have hA_nonneg : 0 ≤ (ρ ^ d)⁻¹ *
        ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
          (D.eval U y - τ) ^ 2 :=
      mul_nonneg hvol_nonneg (integral_nonneg fun y => sq_nonneg _)
    have hKα_nonneg : 0 ≤ K * ρ ^ α := mul_nonneg hK (Real.rpow_nonneg hρ0.le α)
    have hsq : (ρ ^ d)⁻¹ *
        ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
          (D.eval U y - τ) ^ 2 ≤ (K * ρ ^ α) ^ 2 := by
      have := sq_le_sq' (a := Real.sqrt ((ρ ^ d)⁻¹ *
          ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
            (D.eval U y - τ) ^ 2)) (b := K * ρ ^ α) ?_ ?_
      · rwa [Real.sq_sqrt hA_nonneg] at this
      · linarith [Real.sqrt_nonneg ((ρ ^ d)⁻¹ *
          ∫ y in ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ,
            (D.eval U y - τ) ^ 2)]
      · exact hsqrt
    have hρdpos : 0 < ρ ^ d := pow_pos hρ0 d
    have hcone_bound : ∫ y in ConeProduct.mk ⁻¹' Metric.ball
          (ConeProduct.mk x : ConeProduct β ι) ρ, (D.eval U y - τ) ^ 2 ≤
        (K * ρ ^ α) ^ 2 * ρ ^ d := by
      calc ∫ y in ConeProduct.mk ⁻¹' Metric.ball
            (ConeProduct.mk x : ConeProduct β ι) ρ, (D.eval U y - τ) ^ 2
          = ρ ^ d * ((ρ ^ d)⁻¹ * ∫ y in ConeProduct.mk ⁻¹' Metric.ball
              (ConeProduct.mk x : ConeProduct β ι) ρ, (D.eval U y - τ) ^ 2) := by
              field_simp [pow_ne_zero d hρ0.ne']
        _ ≤ ρ ^ d * (K * ρ ^ α) ^ 2 := mul_le_mul_of_nonneg_left hsq hρdpos.le
        _ = (K * ρ ^ α) ^ 2 * ρ ^ d := by ring
    exact hmono.trans hcone_bound
  exact weak_partialStrata_campanatoConstant_eq_zero hd β hβ e hμ1 hμ hα0 hαμ
    hf hF hu hU x hx a0 hxcone0 hH hfx hD (C₁ := K) (r₁ := 1 / 2) (by norm_num) hconverted

end ConicalKahler.Sobolev.MixedStratumVanishing
