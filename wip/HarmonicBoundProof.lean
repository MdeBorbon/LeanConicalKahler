import ConicalKahler.Schauder.HarmonicBound
import ConicalKahler.Sobolev.Corollary35
import ConicalKahler.Sobolev.Rotation


open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev
open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

set_option maxHeartbeats 10000000 in
lemma hb10_explicitH2_unit_bounds (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ explicitH2 (ι := ι) β, ∀ z ∈ regularModel κ ι, ‖z‖ < 1 →
      |P z| ≤ C * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) ∧
      ‖fderiv ℝ P z‖ ≤ C * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by
  classical
  let W := explicitH2 (ι := ι) β
  haveI : FiniteDimensional ℝ W := finiteDimensional_explicitH2
  let T : W →ₗ[ℝ] Lp ℝ 2 (volume.restrict (ball (0 : RealConeModel κ ι) 1)) :=
    toBallLp (ι := ι) (κ := κ) (β := β) hβ
  let R := LinearMap.range T
  haveI : FiniteDimensional ℝ R := LinearMap.finiteDimensional_range T
  let b : Module.Basis (Fin (Module.finrank ℝ R)) ℝ R := Module.finBasis ℝ R
  have hmem : ∀ i, ∃ P : W, T P = (b i : R) := fun i => LinearMap.mem_range.mp (b i).2
  choose PB hPB using hmem
  let coeffLin : R →L[ℝ] (Fin (Module.finrank ℝ R) → ℝ) :=
    (b.equivFun : R →ₗ[ℝ] (Fin (Module.finrank ℝ R) → ℝ)).toContinuousLinearMap
  let K : ℝ := ‖coeffLin‖
  have hK_nonneg : 0 ≤ K := by rw [show K = ‖coeffLin‖ from rfl]; exact norm_nonneg coeffLin
  -- bounds for chosen basis preimages
  have hbounded : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : RealConeModel κ ι, ‖z‖ ≤ 1 → |(PB i : RealConeModel κ ι → ℝ) z| ≤ M := by
    intro i
    have hc : IsClassicalHarmonic β (PB i : RealConeModel κ ι → ℝ) :=
      explicitH2_le_classicalHarmonic hβ (PB i).2
    obtain ⟨M, hM⟩ := hc.bounded 1
    exact ⟨max M 0, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩
  have hdiffbounded : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ regularModel κ ι, ‖z‖ ≤ 1 → ‖fderiv ℝ (PB i : RealConeModel κ ι → ℝ) z‖ ≤ M := by
    intro i
    have hc : IsClassicalHarmonic β (PB i : RealConeModel κ ι → ℝ) :=
      explicitH2_le_classicalHarmonic hβ (PB i).2
    obtain ⟨M, hM⟩ := hc.fderiv_bounded 1
    exact ⟨max M 0, le_max_right _ _, fun z hz hzn => (hM z hz hzn).trans (le_max_left _ _)⟩
  choose Mv hMv using hbounded
  choose Md hMd using hdiffbounded
  let Msum : ℝ := ∑ i, Mv i
  let Dsum : ℝ := ∑ i, Md i
  have hMsum_nonneg : 0 ≤ Msum := Finset.sum_nonneg fun i _ => hMv i |>.1
  have hDsum_nonneg : 0 ≤ Dsum := Finset.sum_nonneg fun i _ => hMd i |>.1
  let C : ℝ := max (Msum * (Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * K)
    (Dsum * (Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * K)
  have hC_nonneg : 0 ≤ C := le_trans (mul_nonneg (mul_nonneg hMsum_nonneg (Nat.cast_nonneg _)) hK_nonneg) (le_max_left _ _)
  refine ⟨C, hC_nonneg, ?_⟩
  intro P hPmem z hzreg hznorm
  let Q : R := ⟨T ⟨P, hPmem⟩, ⟨⟨P, hPmem⟩, rfl⟩⟩
  let a : Fin (Module.finrank ℝ R) → ℝ := b.equivFun Q
  let combW : W := ∑ i, a i • PB i
  have hQval : (Q : Lp ℝ 2 (volume.restrict (ball (0 : RealConeModel κ ι) 1))) =
      ∑ i, a i • ((b i : R) : Lp ℝ 2 (volume.restrict (ball (0 : RealConeModel κ ι) 1))) := by
    have h := congrArg (fun x : R => (x : Lp ℝ 2 (volume.restrict (ball (0 : RealConeModel κ ι) 1))))
      (b.sum_repr Q).symm
    rw [Submodule.coe_sum] at h
    simp_rw [Submodule.coe_smul] at h
    simpa [a, Module.Basis.equivFun_apply] using h
  have hcomb : T combW = (Q : Lp ℝ 2 (volume.restrict (ball (0 : RealConeModel κ ι) 1))) := by
    change T (∑ i, a i • PB i) = _
    rw [map_sum]
    simp only [map_smul]
    have hPsum : ∑ i, a i • T (PB i) =
        ∑ i, a i • ((b i : R) : Lp ℝ 2 (volume.restrict (ball (0 : RealConeModel κ ι) 1))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hPB i]
    rw [hPsum, ← hQval]
  have hsubzero : T (⟨P, hPmem⟩ - combW) = 0 := by
    rw [map_sub, hcomb]
    simp [Q]
  -- get ae zero of difference function
  set Pcomb : RealConeModel κ ι → ℝ := fun y => ∑ i, a i * (PB i : RealConeModel κ ι → ℝ) y
  have hcombW_fun : (combW : RealConeModel κ ι → ℝ) = Pcomb := by
    dsimp [combW, Pcomb]
    rw [Submodule.coe_sum]
    funext y
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul]
    rfl
  have hsubfst : ((⟨P, hPmem⟩ - combW : W) : RealConeModel κ ι → ℝ) = fun y => P y - Pcomb y := by
    change (P : RealConeModel κ ι → ℝ) - (combW : RealConeModel κ ι → ℝ) = fun y => P y - Pcomb y
    rw [hcombW_fun]
    rfl
  have hae : (fun y : RealConeModel κ ι => P y - Pcomb y) =ᵐ[volume.restrict (ball (0 : RealConeModel κ ι) 1)] 0 := by
    -- hsubzero is T of subtype; unfold toBallLp
    have hL : (memLp_ball_of_mem_explicitH2 hβ (⟨P, hPmem⟩ - combW).2).toLp
        ((⟨P, hPmem⟩ - combW : W) : RealConeModel κ ι → ℝ) = 0 := by
      change toBallLp hβ (⟨P, hPmem⟩ - combW) = 0 at hsubzero
      exact hsubzero
    have h1 := Lp.eq_zero_iff_ae_eq_zero.mp hL
    have h2 := (memLp_ball_of_mem_explicitH2 hβ (⟨P, hPmem⟩ - combW).2).coeFn_toLp
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy2] at hy1
    have hfun := congrFun hsubfst y
    rw [hfun] at hy1
    simpa using hy1
  -- on open regular part of ball, difference is zero
  let U : Set (RealConeModel κ ι) := ball (0 : RealConeModel κ ι) 1 ∩ regularModel κ ι
  have hUopen : IsOpen U := Metric.isOpen_ball.inter isOpen_regularModel
  have hPcont : ContinuousOn (fun y : RealConeModel κ ι => P y) U :=
    (explicitH2_le_classicalHarmonic hβ hPmem).contDiffOn.continuousOn.mono inter_subset_right
  have hPcombcont : ContinuousOn Pcomb U := by
    refine continuousOn_finset_sum _ fun i _ => ?_
    exact continuousOn_const.mul ((explicitH2_le_classicalHarmonic hβ (PB i).2).contDiffOn.continuousOn.mono inter_subset_right)
  have hzeroU : EqOn (fun y => P y - Pcomb y) 0 U := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume)
    · exact ae_restrict_of_ae_restrict_of_subset inter_subset_left hae
    · exact hUopen
    · exact hPcont.sub hPcombcont
    · exact continuousOn_const
  -- coefficients bound
  have hcoeff : ‖a‖ ≤ K * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by
    have h1 : ‖a‖ ≤ K * ‖(Q : Lp ℝ 2 (volume.restrict (ball (0 : RealConeModel κ ι) 1)))‖ := by
      have hle := coeffLin.le_opNorm Q
      simpa [a, coeffLin] using hle
    have h2 : ‖(Q : Lp ℝ 2 (volume.restrict (ball (0 : RealConeModel κ ι) 1)))‖ =
        Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by
      change ‖toBallLp hβ (⟨P, hPmem⟩ : W)‖ = _
      rw [m5_norm_toBallLp]
    rwa [h2] at h1
  have hsum_le : ∑ i, |a i| ≤ (Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * ‖a‖ := by
    calc ∑ i, |a i| ≤ ∑ i, ‖a‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa [Real.norm_eq_abs] using norm_le_pi_norm a i
      _ = (Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * ‖a‖ := by
          simp
  have hzU : z ∈ U := ⟨by simpa [mem_ball_zero_iff] using hznorm, hzreg⟩
  have hzero := hzeroU hzU
  have hPeq : P z = Pcomb z := sub_eq_zero.mp hzero
  have hfun_eq : (fun y => P y) =ᶠ[𝓝 z] Pcomb := by
    filter_upwards [hUopen.mem_nhds hzU] with y hy
    exact sub_eq_zero.mp (hzeroU hy)
  have hdiffP : DifferentiableAt ℝ (fun y : RealConeModel κ ι => P y) z :=
    (explicitH2_le_classicalHarmonic hβ hPmem).differentiableAt hzreg
  have hdiffPi : ∀ i, DifferentiableAt ℝ (fun y : RealConeModel κ ι => (PB i : RealConeModel κ ι → ℝ) y) z := fun i =>
    (explicitH2_le_classicalHarmonic hβ (PB i).2).differentiableAt hzreg
  have hfderiv_eq : fderiv ℝ (fun y : RealConeModel κ ι => P y) z =
      ∑ i, a i • fderiv ℝ (fun y : RealConeModel κ ι => (PB i : RealConeModel κ ι → ℝ) y) z := by
    rw [hfun_eq.fderiv_eq]
    simp only [Pcomb]
    -- derivative of finite sum of scaled functions
    have hsum : HasFDerivAt (fun y : RealConeModel κ ι => ∑ i, a i * (PB i : RealConeModel κ ι → ℝ) y)
        (∑ i, a i • fderiv ℝ (fun y : RealConeModel κ ι => (PB i : RealConeModel κ ι → ℝ) y) z) z := by
      exact HasFDerivAt.fun_sum (u := Finset.univ)
        (fun i _ => (hdiffPi i).hasFDerivAt.const_mul (a i))
    exact hsum.fderiv
  have hN_nonneg : 0 ≤ Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) := Real.sqrt_nonneg _
  have hsum_le_K : ∑ i, |a i| ≤
      (Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * (K * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2)) := by
    calc ∑ i, |a i| ≤ (Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * ‖a‖ := hsum_le
      _ ≤ _ := by exact mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
  constructor
  · calc |P z| = |Pcomb z| := by rw [hPeq]
      _ = |∑ i, a i * (PB i : RealConeModel κ ι → ℝ) z| := rfl
      _ ≤ ∑ i, |a i * (PB i : RealConeModel κ ι → ℝ) z| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |a i| * |(PB i : RealConeModel κ ι → ℝ) z| := by
          refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i, |a i| * Mv i := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left ((hMv i).2 z (by simpa [mem_closedBall_zero_iff] using hznorm.le)) (abs_nonneg _)
      _ ≤ (∑ i, |a i|) * Msum := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => by
            have hnonneg : 0 ≤ |a i| := abs_nonneg _
            have hle : Mv i ≤ Msum := Finset.single_le_sum (fun j _ => (hMv j).1) (Finset.mem_univ i)
            nlinarith
      _ ≤ _ := by
          have h1 : (∑ i, |a i|) * Msum ≤
              ((Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * (K * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2))) * Msum :=
            mul_le_mul_of_nonneg_right hsum_le_K hMsum_nonneg
          calc (∑ i, |a i|) * Msum
              ≤ ((Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * (K * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2))) * Msum := h1
            _ = (Msum * (Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * K) * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by ring
            _ ≤ C * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by
                exact mul_le_mul_of_nonneg_right (le_max_left _ _) hN_nonneg
  · rw [hfderiv_eq]
    calc ‖∑ i, a i • fderiv ℝ (fun y : RealConeModel κ ι => (PB i : RealConeModel κ ι → ℝ) y) z‖
        ≤ ∑ i, ‖a i • fderiv ℝ (fun y : RealConeModel κ ι => (PB i : RealConeModel κ ι → ℝ) y) z‖ := norm_sum_le _ _
      _ ≤ ∑ i, |a i| * Md i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((hMd i).2 z hzreg (by simpa [mem_closedBall_zero_iff] using hznorm.le)) (abs_nonneg _)
      _ ≤ (∑ i, |a i|) * Dsum := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => by
            have hle : Md i ≤ Dsum := Finset.single_le_sum (fun j _ => (hMd j).1) (Finset.mem_univ i)
            nlinarith [abs_nonneg (a i)]
      _ ≤ _ := by
          have h1 : (∑ i, |a i|) * Dsum ≤
              ((Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * (K * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2))) * Dsum :=
            mul_le_mul_of_nonneg_right hsum_le_K hDsum_nonneg
          calc (∑ i, |a i|) * Dsum
              ≤ ((Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * (K * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2))) * Dsum := h1
            _ = (Dsum * (Fintype.card (Fin (Module.finrank ℝ R)) : ℝ) * K) * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by ring
            _ ≤ C * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by
                exact mul_le_mul_of_nonneg_right (le_max_right _ _) hN_nonneg

end ConicalKahler.Sobolev


@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 2000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.HB10

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The three estimates at one center and radius. -/
def BoundAt [NeZero d] (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (C : ℝ) (p : RealConeModel κ ι) (R : ℝ)
    (h : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ) : Prop :=
  |U p| ≤ C * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
  ‖fderiv ℝ U p‖ ≤ C * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
  ∀ D : D2Op β ι, |D.eval U p| ≤ C * R⁻¹ ^ 2 *
    √(scaledNormSq h.fst (ball (coordIso e p) R) R)

/-- The uniform estimate packaged for induction on the cone factors. -/
def Bound [NeZero d] (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : RealConeModel κ ι) (R : ℝ)
    (h : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
    p ∈ regularModel κ ι → 0 < R → (coneCoeff β e).IsWeakSolution 0 h →
    IsRep e h U → BoundAt β e C p R h U

/-! ### Finite codes for uniform constants over `D2Op` -/

abbrev D2Ne (κ : Type) [DecidableEq κ] := {p : κ × κ // p.1 ≠ p.2}
abbrev D2Pure (β : κ → ConeAngle) [DecidableEq κ] := {a : κ // (β a).beta < 1 / 2}

/-- A nested-sum code for all constructors of `D2Op`. -/
abbrev D2OpCode (β : κ → ConeAngle) (ι : Type) [DecidableEq κ] [DecidableEq ι] :=
  (ι × ι) ⊕ (κ × ι) ⊕ (κ × ι) ⊕ D2Ne κ ⊕ D2Ne κ ⊕ D2Ne κ ⊕ κ ⊕
    D2Pure β ⊕ D2Pure β ⊕ D2Pure β

namespace D2OpCode

def codeSS {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : ι × ι) : D2OpCode β ι :=
  .inl p
def codeRS {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : κ × ι) : D2OpCode β ι :=
  .inr (.inl p)
def codeΘS {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : κ × ι) : D2OpCode β ι :=
  .inr (.inr (.inl p))
def codeRR {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : D2Ne κ) : D2OpCode β ι :=
  .inr (.inr (.inr (.inl p)))
def codeΘΘ {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : D2Ne κ) : D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inl p))))
def codeRΘ {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : D2Ne κ) : D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inl p)))))
def codeLap {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : κ) : D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))
def codeRRPure {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : D2Pure β) : D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
def codeΘΘPure {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : D2Pure β) : D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))
def codeRΘPure {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : D2Pure β) : D2OpCode β ι :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr a))))))))

/-- Decode a finite operator code. -/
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

lemma decode_codeSS {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : ι × ι) :
    decode β (ι := ι) (codeSS (β := β) p) = .ss p.1 p.2 := rfl
lemma decode_codeRS {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : κ × ι) :
    decode β (ι := ι) (codeRS (β := β) p) = .rs p.1 p.2 := rfl
lemma decode_codeΘS {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : κ × ι) :
    decode β (ι := ι) (codeΘS (β := β) p) = .θs p.1 p.2 := rfl
lemma decode_codeRR {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : D2Ne κ) :
    decode β (ι := ι) (codeRR (β := β) p) = .rr p.1.1 p.1.2 p.2 := rfl
lemma decode_codeΘΘ {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : D2Ne κ) :
    decode β (ι := ι) (codeΘΘ (β := β) p) = .θθ p.1.1 p.1.2 p.2 := rfl
lemma decode_codeRΘ {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (p : D2Ne κ) :
    decode β (ι := ι) (codeRΘ (β := β) p) = .rθ p.1.1 p.1.2 p.2 := rfl
lemma decode_codeLap {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : κ) :
    decode β (ι := ι) (codeLap (β := β) a) = .lap a := rfl
lemma decode_codeRRPure {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : D2Pure β) :
    decode β (ι := ι) (codeRRPure (β := β) a) = .rrPure a.1 a.2 := rfl
lemma decode_codeΘΘPure {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : D2Pure β) :
    decode β (ι := ι) (codeΘΘPure (β := β) a) = .θθPure a.1 a.2 := rfl
lemma decode_codeRΘPure {β : κ → ConeAngle} [DecidableEq κ] [DecidableEq ι] (a : D2Pure β) :
    decode β (ι := ι) (codeRΘPure (β := β) a) = .rθPure a.1 a.2 := rfl

lemma decode_surjective (β : κ → ConeAngle) [DecidableEq κ] [DecidableEq ι] :
    Function.Surjective (decode β (ι := ι)) := by
  intro D
  cases D with
  | ss i j => exact ⟨codeSS (i, j), rfl⟩
  | rs a i => exact ⟨codeRS (a, i), rfl⟩
  | θs a i => exact ⟨codeΘS (a, i), rfl⟩
  | rr a b hab => exact ⟨codeRR ⟨(a, b), hab⟩, rfl⟩
  | θθ a b hab => exact ⟨codeΘΘ ⟨(a, b), hab⟩, rfl⟩
  | rθ a b hab => exact ⟨codeRΘ ⟨(a, b), hab⟩, rfl⟩
  | lap a => exact ⟨codeLap a, rfl⟩
  | rrPure a h => exact ⟨codeRRPure ⟨a, h⟩, rfl⟩
  | θθPure a h => exact ⟨codeΘΘPure ⟨a, h⟩, rfl⟩
  | rθPure a h => exact ⟨codeRΘPure ⟨a, h⟩, rfl⟩

end D2OpCode

instance (β : κ → ConeAngle) : Finite (D2Op β ι) :=
  Finite.of_surjective (D2OpCode.decode β) (D2OpCode.decode_surjective β)

/-- Unit-ball bounds for an explicit harmonic polynomial, uniformly in all second-order
operators. -/
lemma explicitH2_unit_all (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta ≤ 1) (b : κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ explicitH2 (ι := ι) β, ∀ z ∈ regularModel κ ι, ‖z‖ < 1 →
      |P z| ≤ C * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) ∧
      ‖fderiv ℝ P z‖ ≤ C * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) ∧
      ∀ D : D2Op β ι, |D.eval P z| ≤
        C * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by
  classical
  obtain ⟨C₀, hC₀, hbase⟩ :=
    ConicalKahler.Sobolev.hb10_explicitH2_unit_bounds (κ := κ) (ι := ι) β hβ
  letI : Nonempty (D2Op β ι) := ⟨.lap b⟩
  let cD : D2Op β ι → ℝ := fun D => max (Classical.choose (corollary_3_5 hβ D)) 0
  obtain ⟨D₀, hD₀⟩ := Finite.exists_max cD
  let C : ℝ := max C₀ (cD D₀)
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro P hP z hzreg hz
  have hN : 0 ≤ Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) :=
    Real.sqrt_nonneg _
  have h₀ := hbase P hP z hzreg hz
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hval : |P z| ≤ C * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) :=
    h₀.1.trans (mul_le_mul_of_nonneg_right hC₀C hN)
  have hder : ‖fderiv ℝ P z‖ ≤
      C * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) :=
    h₀.2.trans (mul_le_mul_of_nonneg_right hC₀C hN)
  refine ⟨hval, hder, ?_⟩
  intro D
  obtain ⟨τ, hτ, hτbound⟩ := Classical.choose_spec (corollary_3_5 hβ D) P hP
  have hpol : polarOf z ∈ regularPolar κ ι := fun a => polarOf_r_pos hzreg a
  have heval : D.eval P z = τ := hτ (polarOf z) hpol
  rw [heval]
  have hfirst : |τ| ≤ cD D * Real.sqrt (∫ y in ball (0 : RealConeModel κ ι) 1, P y ^ 2) := by
    exact hτbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN)
  have hcD : cD D ≤ C := (hD₀ D).trans (le_max_right _ _)
  exact hfirst.trans (mul_le_mul_of_nonneg_right hcD hN)

/-! ### Affine composition and rotation of polar operators -/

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
  have hcenter : rotE e b t (coordIso e (coneRot b (-t) p)) = coordIso e p := by
    rw [rotE_apply]
    congr 1
    rw [coneRot_add]
    simp
  rw [← hcenter]
  exact (rotE e b t).preimage_ball _ _

lemma boundAt_of_coneRot {β : κ → ConeAngle} [NeZero d] (b : κ) (t : ℝ) (C : ℝ)
    (e : RealConeIndex κ ι ≃ Fin d) (p : RealConeModel κ ι) (R : ℝ)
    (h : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ)
    (hp : p ∈ regularModel κ ι) (hR : 0 < R) (hU : IsRep e h U)
    (hΩ' : rotE e b t ⁻¹' ball (coordIso e p) R =
      ball (coordIso e (coneRot b (-t) p)) R)
    (hbound : BoundAt β e C (coneRot b (-t) p) R
      (isoPair (rotE e b t) Metric.isOpen_ball.measurableSet hΩ' h)
      (fun z => U (coneRot b t z))) :
    BoundAt β e C p R h U := by
  have hmodel : coneRot b t (coneRot b (-t) p) = p := by
    rw [coneRot_add]
    simp
  have hp' : coneRot b (-t) p ∈ regularModel κ ι :=
    (swarm_regularModel_coneRot_iff b (-t) p).mpr hp
  have hopen : IsOpen (coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι) :=
    (Metric.isOpen_ball.preimage (coordIso e).continuous).inter isOpen_regularModel
  have hpmem : p ∈ coordIso e ⁻¹' ball (coordIso e p) R ∩ regularModel κ ι := by
    refine ⟨?_, hp⟩
    exact Metric.mem_ball_self hR
  have hUp : ContDiffAt ℝ 2 U p := hU.contDiffOn.contDiffAt (hopen.mem_nhds hpmem)
  have hUpRot : ContDiffAt ℝ 2 U (coneRot b t (coneRot b (-t) p)) := by
    rwa [hmodel]
  let Rrot := coneRot (ι := ι) b t
  let p' := coneRot (ι := ι) b (-t) p
  let U' : RealConeModel κ ι → ℝ := fun z => U (Rrot z)
  have hmodel' : Rrot p' = p := hmodel
  have hvalU : U' p' = U p := by
    simp only [U', hmodel']
  have hfd : fderiv ℝ U' p' =
      (fderiv ℝ U p).comp (Rrot.toContinuousLinearEquiv : RealConeModel κ ι →L[ℝ] RealConeModel κ ι) := by
    have hfd' := Rrot.toContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ) (f := U) (x := p')
    rw [hmodel'] at hfd'
    exact hfd'
  have hnormderiv : ‖fderiv ℝ U' p'‖ = ‖fderiv ℝ U p‖ := by
    rw [hfd]
    simp
  have heval (D : D2Op β ι) : D.eval U' p' = D.eval U p := by
    have he := D2Op_eval_coneRot (β := β) b t U (coneRot b (-t) p) hp' hUpRot D
    rw [hmodel] at he
    exact he
  let L := rotE e b t
  let Ω : Set 𝔼 := ball (coordIso e p) R
  let Ω' : Set 𝔼 := ball (coordIso e p') R
  let h' : L2Pair volume Ω' := isoPair L Metric.isOpen_ball.measurableSet hΩ' h
  have hnorm : scaledNormSq h'.fst Ω' R = scaledNormSq h.fst Ω R :=
    scaledNormSq_isoPair L Metric.isOpen_ball.measurableSet hΩ' h R
  change BoundAt β e C p' R h' U' at hbound
  unfold BoundAt at hbound ⊢
  rcases hbound with ⟨hval, hder, hD⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hnorm, ← hvalU]
    exact hval
  · rw [← hnorm, ← hnormderiv]
    exact hder
  · intro D
    rw [← hnorm, ← heval D]
    exact hD D

end ConicalKahler.Sobolev.HB10
