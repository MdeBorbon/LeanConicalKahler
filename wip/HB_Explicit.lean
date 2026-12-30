import HB_UnitBounds
import ConicalKahler.Sobolev.Corollary35
import ConicalKahler.Sobolev.Rotation
import ConicalKahler.Schauder.Regularity

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 4000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real
open ConicalKahler
open ConicalKahler.Sobolev
open RealConeModel

namespace ConicalKahler.Sobolev.M5HB

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### Finiteness of `D2Op` and a uniform Corollary 3.5 constant -/

abbrev D2Ne (κ : Type) [DecidableEq κ] := {p : κ × κ // p.1 ≠ p.2}
abbrev D2Pure (β : κ → ConeAngle) [DecidableEq κ] := {a : κ // (β a).beta < 1 / 2}

abbrev D2OpCode (β : κ → ConeAngle) (ι : Type) [DecidableEq κ] [DecidableEq ι] :=
  (ι × ι) ⊕ (κ × ι) ⊕ (κ × ι) ⊕ D2Ne κ ⊕ D2Ne κ ⊕ D2Ne κ ⊕ κ ⊕
    D2Pure β ⊕ D2Pure β ⊕ D2Pure β

namespace D2OpCode

def codeSS {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : ι × ι) : D2OpCode β ι :=
  .inl p
def codeRS {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : κ × ι) : D2OpCode β ι :=
  .inr (.inl p)
def codeθS {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : κ × ι) : D2OpCode β ι :=
  .inr (.inr (.inl p))
def codeRR {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : D2Ne κ) : D2OpCode β ι :=
  .inr (.inr (.inr (.inl p)))
def codeθθ {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : D2Ne κ) : D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inl p))))
def codeRθ {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : D2Ne κ) : D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inl p)))))
def codeLap {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : κ) : D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))
def codeRRPure {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : D2Pure β) : D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
def codeθθPure {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : D2Pure β) : D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))
def codeRθPure {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : D2Pure β) : D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr a))))))))

def decode (β : κ → ConeAngle) [DecidableEq κ] [DecidableEq ι] :
    D2OpCode β ι → D2Op β ι
  | .inl p => .ss p.1 p.2
  | .inr (.inl p) => .rs p.1 p.2
  | .inr (.inr (.inl p)) => .θs p.1 p.2
  | .inr (.inr (.inr (.inl p))) => .rr p.1.1 p.1.2 p.2
  | .inr (.inr (.inr (.inr (.inl p)))) => .θθ p.1.1 p.1.2 p.2
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) => .rθ p.1.1 p.1.2 p.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))) => .lap a
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))) => .rrPure a.1 a.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))) => .θθPure a.1 a.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr a)))))))) => .rθPure a.1 a.2

lemma decode_surjective (β : κ → ConeAngle) [DecidableEq κ] [DecidableEq ι] :
    Function.Surjective (decode β (ι := ι)) := by
  intro D
  cases D with
  | ss i j => exact ⟨codeSS (β := β) (i, j), rfl⟩
  | rs a i => exact ⟨codeRS (β := β) (a, i), rfl⟩
  | θs a i => exact ⟨codeθS (β := β) (a, i), rfl⟩
  | rr a b hab => exact ⟨codeRR (β := β) ⟨(a, b), hab⟩, rfl⟩
  | θθ a b hab => exact ⟨codeθθ (β := β) ⟨(a, b), hab⟩, rfl⟩
  | rθ a b hab => exact ⟨codeRθ (β := β) ⟨(a, b), hab⟩, rfl⟩
  | lap a => exact ⟨codeLap (β := β) a, rfl⟩
  | rrPure a h => exact ⟨codeRRPure (β := β) ⟨a, h⟩, rfl⟩
  | θθPure a h => exact ⟨codeθθPure (β := β) ⟨a, h⟩, rfl⟩
  | rθPure a h => exact ⟨codeRθPure (β := β) ⟨a, h⟩, rfl⟩

end D2OpCode

instance m5_finite_D2Op (β : κ → ConeAngle) : Finite (D2Op β ι) :=
  Finite.of_surjective (D2OpCode.decode β) (D2OpCode.decode_surjective β)

lemma m5_uniform_corollary_3_5 {β : κ → ConeAngle} (hβ : ∀ a, (β a).beta ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D2Op β ι, ∀ P ∈ explicitH2 (ι := ι) β, ∃ τ : ℝ,
      (∀ c ∈ regularPolar κ ι, D.apply (fun c' => P c'.toModel) c = τ) ∧
      |τ| ≤ C * Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by
  classical
  letI := Fintype.ofFinite (D2Op β ι)
  choose CD hCD using fun D : D2Op β ι => corollary_3_5 (ι := ι) (κ := κ) hβ D
  let C : ℝ := ∑ D, max 0 (CD D)
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun D _ => le_max_left _ _
  refine ⟨C, hC_nonneg, fun D P hP => ?_⟩
  obtain ⟨τ, hτ, hbound⟩ := hCD D P hP
  refine ⟨τ, hτ, hbound.trans ?_⟩
  have hle : CD D ≤ C := by
    refine (le_max_right 0 (CD D)).trans ?_
    exact Finset.single_le_sum (f := fun E => max 0 (CD E))
      (fun E _ => le_max_left _ _) (Finset.mem_univ D)
  have hN_nonneg : 0 ≤ Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2) :=
    Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right hle hN_nonneg


/-! ### Basic Euclidean/model integral and dilation helpers -/

lemma m5_integral_ball_coordIso_gen (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (r : ℝ) (f : RealConeModel κ ι → ℝ) :
    ∫ x in Metric.ball (coordIso e p) r, f ((coordIso e).symm x) =
      ∫ y in Metric.ball p r, f y := by
  have h := (coordIso e).measurePreserving.setIntegral_preimage_emb
    ((coordIso e).toHomeomorph).measurableEmbedding
    (fun x : 𝔼 => f ((coordIso e).symm x)) (Metric.ball (coordIso e p) r)
  rw [swarm_preimage_ball_coordIso] at h
  simpa using h.symm

lemma m5_integral_unit_eq_scaledNormSq (e : RealConeIndex κ ι ≃ Fin d)
    (P : RealConeModel κ ι → ℝ) :
    (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P y ^ 2) =
      (1 : ℝ) ^ d * scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) 1) 1 := by
  have h := m5_integral_ball_coordIso_gen (e := e) (0 : RealConeModel κ ι) 1
    (fun y => P y ^ 2)
  simp only [map_zero] at h
  rw [show (1 : ℝ) ^ d * scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
        (Metric.ball (0 : 𝔼) 1) 1 =
      ∫ x in Metric.ball (0 : 𝔼) 1, P ((coordIso e).symm x) ^ 2 by
    simp [scaledNormSq]]
  exact h.symm

/-! ### Polar dilation and `D2Op` scaling -/

def m5_polarMult (k : ConeVar κ ι) (t : ℝ) : ℝ :=
  match k with
  | .r _ => t
  | .θ _ => 1
  | .s _ => t

def m5_polarScale (t : ℝ) : PolarPoint κ ι → PolarPoint κ ι :=
  fun c k => m5_polarMult k t * c k

lemma m5_polarScale_update (t : ℝ) (c : PolarPoint κ ι) (k : ConeVar κ ι) (u : ℝ) :
    m5_polarScale (κ := κ) (ι := ι) t (Function.update c k u) =
      Function.update (m5_polarScale t c) k (m5_polarMult k t * u) := by
  funext j
  by_cases h : j = k
  · subst h
    simp [m5_polarScale]
  · simp [m5_polarScale, Function.update, h]

lemma m5_toModel_polarScale (t : ℝ) (c : PolarPoint κ ι) :
    (m5_polarScale (κ := κ) (ι := ι) t c).toModel = t • c.toModel := by
  refine RealConeModel.ext_cone_eucl (fun a => ?_) (fun i => ?_)
  · simp only [PolarPoint.cone_toModel, m5_polarScale, m5_polarMult, cone_smul, polarMap]
    rw [Complex.ofReal_mul]
    ring
  · simp [PolarPoint.eucl_toModel, m5_polarScale, m5_polarMult]

lemma m5_polarOf_smul_pos {r : ℝ} (hr : 0 < r) (w : RealConeModel κ ι) :
    polarOf (r • w) = m5_polarScale (κ := κ) (ι := ι) r (polarOf w) := by
  funext k
  cases k with
  | r a =>
    simp only [polarOf, m5_polarScale, m5_polarMult, cone_smul]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  | θ a =>
    simp only [polarOf, m5_polarScale, m5_polarMult, cone_smul, one_mul]
    exact Complex.arg_real_mul _ hr
  | s i =>
    simp [polarOf, m5_polarScale, m5_polarMult]

lemma m5_pd_polarScale (W : PolarPoint κ ι → ℝ) (t : ℝ)
    (k : ConeVar κ ι) (c : PolarPoint κ ι) :
    pd k (fun c => W (m5_polarScale (κ := κ) (ι := ι) t c)) c =
      m5_polarMult k t * pd k W (m5_polarScale t c) := by
  simp only [pd]
  have hfun : (fun u => W (m5_polarScale (κ := κ) (ι := ι) t (Function.update c k u))) =
      (fun u => W (Function.update (m5_polarScale t c) k (m5_polarMult k t * u))) := by
    funext u
    rw [m5_polarScale_update]
  rw [hfun]
  have h := deriv_comp_mul_left (m5_polarMult k t)
    (fun v => W (Function.update (m5_polarScale (κ := κ) (ι := ι) t c) k v)) (c k)
  rw [h]
  simp only [smul_eq_mul]
  rfl

lemma m5_pd_pd_polarScale (W : PolarPoint κ ι → ℝ) (t : ℝ)
    (k l : ConeVar κ ι) (c : PolarPoint κ ι) :
    pd k (pd l (fun c => W (m5_polarScale (κ := κ) (ι := ι) t c))) c =
      m5_polarMult k t * (m5_polarMult l t *
        pd k (pd l W) (m5_polarScale t c)) := by
  have hpd_l : pd l (fun c => W (m5_polarScale (κ := κ) (ι := ι) t c)) =
      fun c => m5_polarMult l t * pd l W (m5_polarScale t c) := by
    funext c'
    exact m5_pd_polarScale W t l c'
  rw [hpd_l]
  change deriv (fun u => m5_polarMult l t *
        pd l W (m5_polarScale (κ := κ) (ι := ι) t (Function.update c k u))) (c k) = _
  have hfun : (fun u => m5_polarMult l t *
        pd l W (m5_polarScale (κ := κ) (ι := ι) t (Function.update c k u))) =
      fun u => m5_polarMult l t *
        (pd l W) (Function.update (m5_polarScale t c) k (m5_polarMult k t * u)) := by
    funext u
    rw [m5_polarScale_update]
  rw [hfun, deriv_const_mul_field]
  have h := deriv_comp_mul_left (m5_polarMult k t)
    (fun v => (pd l W) (Function.update (m5_polarScale (κ := κ) (ι := ι) t c) k v)) (c k)
  rw [h]
  simp only [smul_eq_mul]
  change m5_polarMult l t * (m5_polarMult k t *
    deriv (fun v => pd l W (Function.update (m5_polarScale (κ := κ) (ι := ι) t c) k v))
      (m5_polarScale t c k)) = _
  rw [show pd k (pd l W) (m5_polarScale (κ := κ) (ι := ι) t c) =
    deriv (fun v => pd l W (Function.update (m5_polarScale t c) k v))
      (m5_polarScale t c k) from rfl]
  ring

lemma m5_D2Op_apply_polarScale {β : κ → ConeAngle} (D : D2Op β ι)
    (W : PolarPoint κ ι → ℝ) {t : ℝ} (ht : t ≠ 0) (c : PolarPoint κ ι) :
    D.apply (fun c' => W (m5_polarScale (κ := κ) (ι := ι) t c')) c =
      t ^ 2 * D.apply W (m5_polarScale t c) := by
  cases D with
  | ss i j =>
    simp only [D2Op.apply, m5_pd_pd_polarScale, m5_polarMult]
    ring
  | rs a i =>
    simp only [D2Op.apply, m5_pd_pd_polarScale, m5_polarMult]
    ring
  | θs a i =>
    simp only [D2Op.apply, m5_pd_polarScale, m5_pd_pd_polarScale, m5_polarMult,
      m5_polarScale]
    field_simp [ht]
  | rr a b hab =>
    simp only [D2Op.apply, m5_pd_pd_polarScale, m5_polarMult]
    ring
  | θθ a b hab =>
    simp only [D2Op.apply, m5_pd_polarScale, m5_pd_pd_polarScale, m5_polarMult,
      m5_polarScale]
    field_simp [ht]
  | rθ a b hab =>
    simp only [D2Op.apply, m5_pd_polarScale, m5_pd_pd_polarScale, m5_polarMult,
      m5_polarScale]
    field_simp [ht]
  | lap a =>
    simp only [D2Op.apply, coneLaplacian, m5_pd_polarScale, m5_pd_pd_polarScale,
      m5_polarMult, m5_polarScale]
    field_simp [ht]
  | rrPure a h =>
    simp only [D2Op.apply, m5_pd_pd_polarScale, m5_polarMult]
    ring
  | θθPure a h =>
    simp only [D2Op.apply, m5_pd_polarScale, m5_pd_pd_polarScale, m5_polarMult,
      m5_polarScale]
    field_simp [ht]
  | rθPure a h =>
    simp only [D2Op.apply, m5_pd_polarScale, m5_pd_pd_polarScale, m5_polarMult,
      m5_polarScale]
    field_simp [ht]



lemma m5_D2Op_eval_smul {β : κ → ConeAngle} (D : D2Op β ι)
    (P : RealConeModel κ ι → ℝ) {r : ℝ} (hr : 0 < r) (w : RealConeModel κ ι) :
    D.eval P (r • w) =
      (r⁻¹) ^ 2 * D.eval (fun y => P (r • y)) w := by
  let W : PolarPoint κ ι → ℝ := fun c => P c.toModel
  let P_r : RealConeModel κ ι → ℝ := fun y => P (r • y)
  have hfun : (fun c' : PolarPoint κ ι => P_r c'.toModel) =
      fun c' => W (m5_polarScale (κ := κ) (ι := ι) r c') := by
    funext c'
    simp only [P_r, W]
    rw [m5_toModel_polarScale]
  have happly := m5_D2Op_apply_polarScale (κ := κ) (ι := ι) (β := β) D W hr.ne'
    (polarOf w)
  have hnonzero : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  unfold D2Op.eval
  rw [m5_polarOf_smul_pos hr w]
  change D.apply W (m5_polarScale (κ := κ) (ι := ι) r (polarOf w)) = _
  have hPr : D.apply (fun c' : PolarPoint κ ι => P_r c'.toModel) (polarOf w) =
      r ^ 2 * D.apply W (m5_polarScale (κ := κ) (ι := ι) r (polarOf w)) := by
    rw [hfun]
    exact happly
  change D.apply W (m5_polarScale (κ := κ) (ι := ι) r (polarOf w)) =
    (r⁻¹) ^ 2 * D.apply (fun c' : PolarPoint κ ι => P_r c'.toModel) (polarOf w)
  calc D.apply W (m5_polarScale (κ := κ) (ι := ι) r (polarOf w))
      = (r ^ 2)⁻¹ * D.apply (fun c' : PolarPoint κ ι => P_r c'.toModel) (polarOf w) := by
        rw [hPr]
        field_simp [hnonzero]
    _ = (r⁻¹) ^ 2 * D.apply (fun c' : PolarPoint κ ι => P_r c'.toModel) (polarOf w) := by
        rw [inv_pow]

set_option maxHeartbeats 2000000 in
lemma m5_explicitH2_scaled_bounds [NeZero d] {β : κ → ConeAngle} (hβ : ∀ a, (β a).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r → ∀ P ∈ explicitH2 (ι := ι) β,
      ∀ z ∈ regularModel κ ι, ‖z‖ < r →
        |P z| ≤ C * Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
            (Metric.ball (0 : 𝔼) r) r) ∧
        ‖fderiv ℝ P z‖ ≤ C * r⁻¹ * Real.sqrt (scaledNormSq
            (fun x : 𝔼 => P ((coordIso e).symm x)) (Metric.ball (0 : 𝔼) r) r) ∧
        ∀ D : D2Op β ι, |D.eval P z| ≤ C * r⁻¹ ^ 2 * Real.sqrt (scaledNormSq
            (fun x : 𝔼 => P ((coordIso e).symm x)) (Metric.ball (0 : 𝔼) r) r) := by
  classical
  obtain ⟨Cunit, hCunit_nonneg, hunit⟩ := hb10_explicitH2_unit_bounds (κ := κ) (ι := ι) (β := β) hβ
  obtain ⟨C3, hC3_nonneg, h3⟩ := m5_uniform_corollary_3_5 (κ := κ) (ι := ι) (β := β) hβ
  let C : ℝ := Cunit + C3
  have hC_nonneg : 0 ≤ C := add_nonneg hCunit_nonneg hC3_nonneg
  refine ⟨C, hC_nonneg, fun r hr P hP z hz hzr => ?_⟩
  let P_r : RealConeModel κ ι → ℝ := fun y => P (r • y)
  have hPr : P_r ∈ explicitH2 (ι := ι) β := comp_smul_mem_explicitH2 hr hP
  let PE : 𝔼 → ℝ := fun x => P ((coordIso e).symm x)
  let PrE : 𝔼 → ℝ := fun x => P_r ((coordIso e).symm x)
  have hPrE : PrE = fun x : 𝔼 => PE (r • x) := by
    funext x
    simp only [PrE, PE, P_r]
    have hsm : (coordIso e).symm (r • x) = r • (coordIso e).symm x := by
      simp
    rw [hsm]
  have hint_eq : (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P_r y ^ 2) =
      scaledNormSq PE (Metric.ball (0 : 𝔼) r) r := by
    rw [m5_integral_unit_eq_scaledNormSq e P_r]
    simp only [one_pow, one_mul]
    rw [show (fun x : 𝔼 => P_r ((coordIso e).symm x)) = PrE from rfl, hPrE]
    have hdil := setIntegral_ball_dilate (d := d) hr (0 : 𝔼) 1 (fun y => PE y ^ 2)
    simpa [scaledNormSq, smul_eq_mul] using hdil
  have hsqrt_eq : Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1, P_r y ^ 2) =
      Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) r) r) := by
    rw [hint_eq]
  let w : RealConeModel κ ι := r⁻¹ • z
  have hrw : r • w = z := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hw_reg : w ∈ regularModel κ ι := by
    intro a
    have hza := hz a
    dsimp [w]
    rw [cone_smul]
    exact smul_ne_zero (inv_ne_zero hr.ne') hza
  have hw_norm : ‖w‖ < 1 := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have h1 : r⁻¹ * ‖z‖ < r⁻¹ * r :=
      mul_lt_mul_of_pos_left hzr (inv_pos.mpr hr)
    simpa [inv_mul_cancel₀ hr.ne'] using h1
  obtain ⟨hval_r, hder_r⟩ := hunit P_r hPr w hw_reg hw_norm
  have hval_r' : |P z| ≤ Cunit * Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) r) r) := by
    have hPz : P_r w = P z := by
      dsimp [P_r]
      rw [hrw]
    rw [hPz, hsqrt_eq] at hval_r
    exact hval_r
  have hPdiff : DifferentiableAt ℝ P z := by
    have hc : IsClassicalHarmonic β P := explicitH2_le_classicalHarmonic hβ hP
    exact hc.differentiableAt hz
  have hfderiv_smul : fderiv ℝ P_r w = r • fderiv ℝ P z := by
    have hlin : HasFDerivAt (fun y : RealConeModel κ ι => r • y)
        (r • ContinuousLinearMap.id ℝ (RealConeModel κ ι)) w := by
      have h := (r • ContinuousLinearMap.id ℝ (RealConeModel κ ι)).hasFDerivAt (x := w)
      have hfun : (fun y : RealConeModel κ ι =>
          (r • ContinuousLinearMap.id ℝ (RealConeModel κ ι)) y) = fun y => r • y := by
        funext y
        simp
      change HasFDerivAt (fun y : RealConeModel κ ι =>
        (r • ContinuousLinearMap.id ℝ (RealConeModel κ ι)) y) _ w at h
      rwa [hfun] at h
    have hPz : HasFDerivAt P (fderiv ℝ P z) (r • w) := by
      simpa [hrw] using hPdiff.hasFDerivAt
    have hcomp : HasFDerivAt P_r ((fderiv ℝ P z).comp
        (r • ContinuousLinearMap.id ℝ (RealConeModel κ ι))) w := by
      simpa [P_r, Function.comp_def] using hPz.comp w hlin
    rw [hcomp.fderiv]
    ext v
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
  have hder_r' : ‖fderiv ℝ P z‖ ≤
      Cunit * r⁻¹ * Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) r) r) := by
    have hnorm_rel : ‖fderiv ℝ P z‖ = r⁻¹ * ‖fderiv ℝ P_r w‖ := by
      calc ‖fderiv ℝ P z‖ = r⁻¹ * (r * ‖fderiv ℝ P z‖) := by
            field_simp [hr.ne']
        _ = r⁻¹ * ‖fderiv ℝ P_r w‖ := by
            rw [hfderiv_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc ‖fderiv ℝ P z‖ = r⁻¹ * ‖fderiv ℝ P_r w‖ := hnorm_rel
      _ ≤ r⁻¹ * (Cunit * Real.sqrt (∫ y in Metric.ball (0 : RealConeModel κ ι) 1,
            P_r y ^ 2)) := mul_le_mul_of_nonneg_left hder_r (inv_nonneg.mpr hr.le)
      _ = Cunit * r⁻¹ * Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) r) r) := by
          rw [hsqrt_eq]
          ring
  refine ⟨?_, ?_, fun D => ?_⟩
  · calc |P z| ≤ Cunit * Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) r) r) := hval_r'
      _ ≤ C * Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) r) r) := by
          gcongr
          dsimp [C]; linarith [hC3_nonneg]
  · calc ‖fderiv ℝ P z‖ ≤ Cunit * r⁻¹ *
        Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) r) r) := hder_r'
      _ ≤ C * r⁻¹ * Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) r) r) := by
          gcongr
          dsimp [C]; linarith [hC3_nonneg]
  · obtain ⟨τ, hτconst, hτbound⟩ := h3 D P_r hPr
    have hτeq : D.eval P_r w = τ := by
      unfold D2Op.eval
      exact hτconst (polarOf w) (fun a => polarOf_r_pos hw_reg a)
    have hbound_r : |D.eval P_r w| ≤
        C3 * Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) r) r) := by
      rw [hτeq]
      have hb := hτbound
      rw [hsqrt_eq] at hb
      exact hb
    have hscale : D.eval P z = (r⁻¹) ^ 2 * D.eval P_r w := by
      have := m5_D2Op_eval_smul (κ := κ) (ι := ι) D P hr w
      rw [show r • w = z from hrw] at this
      exact this
    rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg (r⁻¹))]
    calc r⁻¹ ^ 2 * |D.eval P_r w|
        ≤ r⁻¹ ^ 2 * (C3 * Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) r) r)) := by
          gcongr
      _ = C3 * r⁻¹ ^ 2 * Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) r) r) := by ring
      _ ≤ C * r⁻¹ ^ 2 * Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) r) r) := by
          gcongr
          dsimp [C]; linarith [hCunit_nonneg]



/-! ### Polar coordinate translations and `D2Op` invariance -/

def m5_polarAdd (v : PolarPoint κ ι) (c : PolarPoint κ ι) : PolarPoint κ ι :=
  fun k => c k + v k

def m5_shiftSVec (v : ι → ℝ) : PolarPoint κ ι :=
  fun k => match k with
  | .s i => v i
  | _ => 0

def m5_shiftThetaVec (b : κ) (t : ℝ) : PolarPoint κ ι :=
  fun k => match k with
  | .θ a => if a = b then t else 0
  | _ => 0

def m5_pureEucl (v : ι → ℝ) : RealConeModel κ ι :=
  RealConeModel.ofCones 0 v

lemma m5_polarAdd_update (v : PolarPoint κ ι) (c : PolarPoint κ ι)
    (k : ConeVar κ ι) (u : ℝ) :
    m5_polarAdd v (Function.update c k u) =
      Function.update (m5_polarAdd v c) k (v k + u) := by
  funext j
  by_cases h : j = k
  · subst h
    simp [m5_polarAdd, add_comm]
  · simp [m5_polarAdd, Function.update, h]

lemma m5_toModel_polarAdd_S (v : ι → ℝ) (c : PolarPoint κ ι) :
    (m5_polarAdd (m5_shiftSVec (κ := κ) (ι := ι) v) c).toModel =
      c.toModel + m5_pureEucl (κ := κ) (ι := ι) v := by
  refine RealConeModel.ext_cone_eucl (fun a => ?_) (fun i => ?_)
  · simp [m5_polarAdd, m5_shiftSVec, m5_pureEucl, PolarPoint.cone_toModel,
      RealConeModel.cone_add]
  · simp [m5_polarAdd, m5_shiftSVec, m5_pureEucl, PolarPoint.eucl_toModel,
      RealConeModel.eucl_add]

lemma m5_toModel_polarAdd_theta (b : κ) (t : ℝ) (c : PolarPoint κ ι) :
    (m5_polarAdd (m5_shiftThetaVec (κ := κ) (ι := ι) b t) c).toModel =
      coneRot (ι := ι) b t c.toModel := by
  refine RealConeModel.ext_cone_eucl (fun a => ?_) (fun i => ?_)
  · simp only [PolarPoint.cone_toModel, coneRot_apply, cone_coneRotₗ, m5_polarAdd,
      m5_shiftThetaVec, m5_shiftSVec]
    by_cases h : a = b
    · subst h
      simp only [↓reduceIte, polarMap, Complex.ofReal_mul]
      have hexp : Complex.exp (((c (.θ a) + t : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((c (.θ a) : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    · simp [h]
  · simp [PolarPoint.eucl_toModel, coneRot_apply, m5_polarAdd, m5_shiftThetaVec]

lemma m5_pd_polarAdd (W : PolarPoint κ ι → ℝ) (v : PolarPoint κ ι)
    (k : ConeVar κ ι) (c : PolarPoint κ ι) :
    pd k (fun c => W (m5_polarAdd v c)) c = pd k W (m5_polarAdd v c) := by
  simp only [pd]
  have hfun : (fun u => W (m5_polarAdd v (Function.update c k u))) =
      fun u => W (Function.update (m5_polarAdd v c) k (v k + u)) := by
    funext u
    rw [m5_polarAdd_update]
  rw [hfun]
  have h := deriv_comp_const_add (fun x =>
    W (Function.update (m5_polarAdd v c) k x)) (v k) (c k)
  rw [h]
  have hvk : v k + c k = m5_polarAdd v c k := by
    simp [m5_polarAdd, add_comm]
  rw [hvk]

lemma m5_pd_pd_polarAdd (W : PolarPoint κ ι → ℝ) (v : PolarPoint κ ι)
    (k l : ConeVar κ ι) (c : PolarPoint κ ι) :
    pd k (pd l (fun c => W (m5_polarAdd v c))) c =
      pd k (pd l W) (m5_polarAdd v c) := by
  have hpd : pd l (fun c => W (m5_polarAdd v c)) =
      fun c => pd l W (m5_polarAdd v c) := by
    funext c'
    exact m5_pd_polarAdd W v l c'
  rw [hpd]
  change deriv (fun u => pd l W (m5_polarAdd v (Function.update c k u))) (c k) = _
  have hfun : (fun u => pd l W (m5_polarAdd v (Function.update c k u))) =
      fun u => (pd l W) (Function.update (m5_polarAdd v c) k (v k + u)) := by
    funext u
    rw [m5_polarAdd_update]
  rw [hfun]
  have h := deriv_comp_const_add (fun x =>
    (pd l W) (Function.update (m5_polarAdd v c) k x)) (v k) (c k)
  rw [h]
  have hvk : v k + c k = m5_polarAdd v c k := by
    simp [m5_polarAdd, add_comm]
  rw [hvk]
  rfl

lemma m5_D2Op_apply_polarAdd {β : κ → ConeAngle} (D : D2Op β ι)
    (W : PolarPoint κ ι → ℝ) (v : PolarPoint κ ι)
    (hv : ∀ a, v (.r a) = 0) (c : PolarPoint κ ι) :
    D.apply (fun c' => W (m5_polarAdd v c')) c = D.apply W (m5_polarAdd v c) := by
  cases D with
  | ss i j =>
    simp only [D2Op.apply, m5_pd_pd_polarAdd]
  | rs a i =>
    simp only [D2Op.apply, m5_pd_pd_polarAdd]
  | θs a i =>
    simp only [D2Op.apply, m5_pd_polarAdd, m5_pd_pd_polarAdd]
    simp [m5_polarAdd, hv a]
  | rr a b hab =>
    simp only [D2Op.apply, m5_pd_pd_polarAdd]
  | θθ a b hab =>
    simp only [D2Op.apply, m5_pd_polarAdd, m5_pd_pd_polarAdd]
    simp [m5_polarAdd, hv a, hv b]
  | rθ a b hab =>
    simp only [D2Op.apply, m5_pd_polarAdd, m5_pd_pd_polarAdd]
    simp [m5_polarAdd, hv b]
  | lap a =>
    simp only [D2Op.apply, coneLaplacian, m5_pd_polarAdd, m5_pd_pd_polarAdd]
    simp [m5_polarAdd, hv a]
  | rrPure a h =>
    simp only [D2Op.apply, m5_pd_pd_polarAdd]
  | θθPure a h =>
    simp only [D2Op.apply, m5_pd_polarAdd, m5_pd_pd_polarAdd]
    simp [m5_polarAdd, hv a]
  | rθPure a h =>
    simp only [D2Op.apply, m5_pd_polarAdd, m5_pd_pd_polarAdd]
    simp [m5_polarAdd, hv a]

lemma m5_shiftSVec_r (v : ι → ℝ) (a : κ) :
    m5_shiftSVec (κ := κ) (ι := ι) v (.r a) = 0 := rfl

lemma m5_shiftThetaVec_r (b : κ) (t : ℝ) (a : κ) :
    m5_shiftThetaVec (κ := κ) (ι := ι) b t (.r a) = 0 := rfl



lemma m5_pureEucl_neg (v : ι → ℝ) :
    m5_pureEucl (κ := κ) (ι := ι) (-v) = -m5_pureEucl (κ := κ) (ι := ι) v := by
  refine RealConeModel.ext_cone_eucl (fun a => ?_) (fun i => ?_)
  · apply Complex.ext
    · simp [m5_pureEucl, RealConeModel.cone]
    · simp [m5_pureEucl, RealConeModel.cone]
  · simp [m5_pureEucl, RealConeModel.eucl]

lemma m5_polarOf_sub_pureEucl (p : RealConeModel κ ι) (v : ι → ℝ) :
    polarOf (p - m5_pureEucl (κ := κ) (ι := ι) v) =
      m5_polarAdd (m5_shiftSVec (κ := κ) (ι := ι) (-v)) (polarOf p) := by
  funext k
  cases k with
  | r a => simp [polarOf, m5_polarAdd, m5_shiftSVec, m5_pureEucl]
  | θ a => simp [polarOf, m5_polarAdd, m5_shiftSVec, m5_pureEucl]
  | s i =>
    simp only [polarOf, m5_polarAdd, m5_shiftSVec, m5_pureEucl, RealConeModel.eucl_sub,
      RealConeModel.eucl_ofCones]
    simp [sub_eq_add_neg]

lemma m5_D2Op_eval_sub_pureEucl {β : κ → ConeAngle} (D : D2Op β ι)
    (P : RealConeModel κ ι → ℝ) (v : ι → ℝ) (p : RealConeModel κ ι) :
    D.eval (fun y => P (y - m5_pureEucl (κ := κ) (ι := ι) v)) p =
      D.eval P (p - m5_pureEucl (κ := κ) (ι := ι) v) := by
  let Ppol : PolarPoint κ ι → ℝ := fun c => P c.toModel
  have hfun : (fun c : PolarPoint κ ι => P (c.toModel - m5_pureEucl (κ := κ) (ι := ι) v)) =
      fun c => Ppol (m5_polarAdd (m5_shiftSVec (κ := κ) (ι := ι) (-v)) c) := by
    funext c
    simp only [Ppol]
    have htm : (m5_polarAdd (m5_shiftSVec (κ := κ) (ι := ι) (-v)) c).toModel =
        c.toModel - m5_pureEucl (κ := κ) (ι := ι) v := by
      rw [m5_toModel_polarAdd_S, m5_pureEucl_neg, sub_eq_add_neg]
    rw [htm]
  unfold D2Op.eval
  change D.apply (fun c : PolarPoint κ ι => P (c.toModel - m5_pureEucl (κ := κ) (ι := ι) v))
    (polarOf p) = _
  rw [hfun]
  rw [m5_D2Op_apply_polarAdd D Ppol (m5_shiftSVec (κ := κ) (ι := ι) (-v))
    (fun a => m5_shiftSVec_r (κ := κ) (ι := ι) (-v) a) (polarOf p)]
  rw [← m5_polarOf_sub_pureEucl (κ := κ) (ι := ι) p v]

lemma m5_polarOf_coneRot_neg_arg (b : κ) (p : RealConeModel κ ι) :
    polarOf (coneRot (ι := ι) b (-Complex.arg (p.cone b)) p) =
      m5_polarAdd (m5_shiftThetaVec (κ := κ) (ι := ι) b (-Complex.arg (p.cone b)))
        (polarOf p) := by
  funext k
  cases k with
  | r a =>
    simp only [polarOf, coneRot_apply, cone_coneRotₗ, m5_polarAdd, m5_shiftThetaVec]
    by_cases h : a = b
    · subst h
      simp only [↓reduceIte, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      simp
    · simp [h]
  | θ a =>
    simp only [polarOf, coneRot_apply, cone_coneRotₗ, m5_polarAdd, m5_shiftThetaVec]
    by_cases h : a = b
    · subst h
      simp only [↓reduceIte]
      rw [swarm_exp_neg_arg_mul]
      simp [Complex.arg_ofReal_of_nonneg (norm_nonneg _)]
    · simp [h]
  | s i =>
    simp [polarOf, coneRot_apply, m5_polarAdd, m5_shiftThetaVec]

lemma m5_shiftTheta_add_cancel (b : κ) (t : ℝ) (c : PolarPoint κ ι) :
    m5_polarAdd (m5_shiftThetaVec (κ := κ) (ι := ι) b t)
      (m5_polarAdd (m5_shiftThetaVec b (-t)) c) = c := by
  funext k
  cases k with
  | r a => simp [m5_polarAdd, m5_shiftThetaVec]
  | θ a =>
    by_cases h : a = b
    · subst h
      simp [m5_polarAdd, m5_shiftThetaVec]
    · simp [m5_polarAdd, m5_shiftThetaVec, h]
  | s i => simp [m5_polarAdd, m5_shiftThetaVec]

lemma m5_D2Op_eval_comp_coneRot_neg_arg {β : κ → ConeAngle} (D : D2Op β ι)
    (U : RealConeModel κ ι → ℝ) (b : κ) (p : RealConeModel κ ι) :
    D.eval (fun y => U (coneRot (ι := ι) b (Complex.arg (p.cone b)) y))
        (coneRot (ι := ι) b (-Complex.arg (p.cone b)) p) = D.eval U p := by
  let t : ℝ := Complex.arg (p.cone b)
  let p' : RealConeModel κ ι := coneRot (ι := ι) b (-t) p
  let Upol : PolarPoint κ ι → ℝ := fun c => U c.toModel
  have hfun : (fun c : PolarPoint κ ι => (fun y => U (coneRot (ι := ι) b t y)) c.toModel) =
      fun c => Upol (m5_polarAdd (m5_shiftThetaVec (κ := κ) (ι := ι) b t) c) := by
    funext c
    simp only [Upol]
    rw [← m5_toModel_polarAdd_theta (κ := κ) (ι := ι) b t c]
  have hp' : polarOf p' = m5_polarAdd (m5_shiftThetaVec (κ := κ) (ι := ι) b (-t))
      (polarOf p) := m5_polarOf_coneRot_neg_arg b p
  unfold D2Op.eval
  change D.apply (fun c : PolarPoint κ ι => (fun y => U (coneRot (ι := ι) b t y)) c.toModel)
    (polarOf p') = D.apply Upol (polarOf p)
  rw [hfun]
  rw [m5_D2Op_apply_polarAdd D Upol (m5_shiftThetaVec (κ := κ) (ι := ι) b t)
    (fun a => m5_shiftThetaVec_r (κ := κ) (ι := ι) b t a) (polarOf p')]
  rw [hp']
  rw [m5_shiftTheta_add_cancel]

lemma m5_opNorm_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (g : F →L[ℝ] ℝ) :
    ‖g.comp (L.toContinuousLinearEquiv.toContinuousLinearMap : E →L[ℝ] F)‖ = ‖g‖ := by
  apply le_antisymm
  · calc ‖g.comp (L.toContinuousLinearEquiv.toContinuousLinearMap : E →L[ℝ] F)‖
        ≤ ‖g‖ * ‖(L.toContinuousLinearEquiv.toContinuousLinearMap : E →L[ℝ] F)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖g‖ * 1 := by
          gcongr
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
          rw [one_mul]
          exact le_of_eq (L.norm_map x)
      _ = ‖g‖ := mul_one _
  · apply ContinuousLinearMap.opNorm_le_bound (f := g)
      (M := ‖g.comp (L.toContinuousLinearEquiv.toContinuousLinearMap : E →L[ℝ] F)‖)
    · exact norm_nonneg _
    · intro v
      have hcomp := ContinuousLinearMap.le_opNorm
        (g.comp (L.toContinuousLinearEquiv.toContinuousLinearMap : E →L[ℝ] F)) (L.symm v)
      have hv : L (L.symm v) = v := L.apply_symm_apply v
      calc ‖g v‖ = ‖g (L (L.symm v))‖ := by rw [hv]
        _ = ‖(g.comp (L.toContinuousLinearEquiv.toContinuousLinearMap : E →L[ℝ] F)) (L.symm v)‖ := rfl
        _ ≤ ‖g.comp (L.toContinuousLinearEquiv.toContinuousLinearMap : E →L[ℝ] F)‖ * ‖L.symm v‖ := hcomp
        _ = ‖g.comp (L.toContinuousLinearEquiv.toContinuousLinearMap : E →L[ℝ] F)‖ * ‖v‖ := by
            rw [L.symm.norm_map]

lemma m5_norm_fderiv_comp_coneRot (U : RealConeModel κ ι → ℝ)
    (b : κ) (t : ℝ) (x : RealConeModel κ ι)
    (hU : DifferentiableAt ℝ U (coneRot (ι := ι) b t x)) :
    ‖fderiv ℝ (fun y => U (coneRot (ι := ι) b t y)) x‖ =
      ‖fderiv ℝ U (coneRot (ι := ι) b t x)‖ := by
  let L := coneRot (ι := ι) b t
  have hLdiff : DifferentiableAt ℝ (fun y : RealConeModel κ ι => L y) x :=
    (L.toContinuousLinearEquiv.toContinuousLinearMap).differentiableAt
  have hUdiff : DifferentiableAt ℝ U (L x) := hU
  have hcomp := fderiv_comp (𝕜 := ℝ) x hUdiff hLdiff
  have hfL : fderiv ℝ (fun y : RealConeModel κ ι => L y) x =
      (L.toContinuousLinearEquiv.toContinuousLinearMap : RealConeModel κ ι →L[ℝ] RealConeModel κ ι) :=
    (L.toContinuousLinearEquiv.toContinuousLinearMap).fderiv
  have hfun : (fun y => U (coneRot (ι := ι) b t y)) = U ∘ L := rfl
  rw [hfun, hcomp, hfL]
  exact m5_opNorm_comp_linearIsometryEquiv L (fderiv ℝ U (L x))

end ConicalKahler.Sobolev.M5HB
