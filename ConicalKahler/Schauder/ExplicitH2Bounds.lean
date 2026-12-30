module

public import ConicalKahler.Schauder.Euclid
public import ConicalKahler.Sobolev.Rotation
public import ConicalKahler.Schauder.Flatten

@[expose] public section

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

end ConicalKahler.Sobolev.M5HB

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.M10

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The derivative in the `i`-th Euclidean coordinate direction. -/
def tangentialDeriv (P : RealConeModel κ ι → ℝ) (i : ι) (y : RealConeModel κ ι) : ℝ :=
  fderiv ℝ P y (EuclideanSpace.single (Sum.inr i) 1)

/-- A function with a (not necessarily uniform) global Lipschitz bound for each
 tangential derivative on the regular part. -/
def HasTangentialLipschitz (P : RealConeModel κ ι → ℝ) : Prop :=
  (∀ y ∈ regularModel κ ι, DifferentiableAt ℝ P y) ∧
    ∀ i : ι, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ regularModel κ ι, ∀ y' ∈ regularModel κ ι,
      |tangentialDeriv P i y - tangentialDeriv P i y'| ≤ M * ‖y - y'‖

lemma hasTangentialLipschitz_const (c : ℝ) :
    HasTangentialLipschitz (fun _ : RealConeModel κ ι => c) := by
  refine ⟨fun y hy => differentiableAt_const c, fun i => ⟨0, le_rfl, ?_⟩⟩
  intro y hy y' hy'
  simp [tangentialDeriv]

lemma fderiv_eucl (j : ι) (y : RealConeModel κ ι) :
    fderiv ℝ (fun z : RealConeModel κ ι => z.eucl j) y =
      EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j : RealConeIndex κ ι) := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j : RealConeIndex κ ι)).fderiv

lemma tangentialDeriv_eucl (i j : ι) (y : RealConeModel κ ι) :
    tangentialDeriv (fun z : RealConeModel κ ι => z.eucl j) i y =
      if j = i then 1 else 0 := by
  rw [tangentialDeriv, fderiv_eucl]
  simp [RealConeModel.eucl, eq_comm]

lemma hasTangentialLipschitz_eucl (j : ι) :
    HasTangentialLipschitz (fun z : RealConeModel κ ι => z.eucl j) := by
  refine ⟨fun y hy => ((contDiff_eucl (n := 1) j).contDiffAt).differentiableAt (by norm_num),
    fun i => ⟨0, le_rfl, ?_⟩⟩
  intro y hy y' hy'
  rw [tangentialDeriv_eucl, tangentialDeriv_eucl]
  simp

lemma tangentialDeriv_harmCos (b : ℝ) (k : ℕ) (a : κ) (i : ι)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    tangentialDeriv (harmCosFn (ι := ι) b k a) i y = 0 := by
  have hc : ContDiffAt ℝ 2 (harmCosFn (ι := ι) b k a) y :=
    (contDiffOn_harmCosFn b k a).contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hd : DifferentiableAt ℝ (harmCosC b k) (y.cone a) :=
    (contDiffAt_harmCosC (n := 2) b k (hy a)).differentiableAt (by norm_num)
  rw [tangentialDeriv, harmCosFn_eq_comp,
    fderiv_comp y hd (coneProj (ι := ι) a).differentiableAt, (coneProj (ι := ι) a).fderiv]
  simp [Function.comp_def, RealConeModel.cone_single_inr]

lemma tangentialDeriv_harmSin (b : ℝ) (k : ℕ) (a : κ) (i : ι)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    tangentialDeriv (harmSinFn (ι := ι) b k a) i y = 0 := by
  have hc : ContDiffAt ℝ 2 (harmSinFn (ι := ι) b k a) y :=
    (contDiffOn_harmSinFn b k a).contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hd : DifferentiableAt ℝ (harmSinC b k) (y.cone a) :=
    (contDiffAt_harmSinC (n := 2) b k (hy a)).differentiableAt (by norm_num)
  rw [tangentialDeriv, harmSinFn_eq_comp,
    fderiv_comp y hd (coneProj (ι := ι) a).differentiableAt, (coneProj (ι := ι) a).fderiv]
  simp [Function.comp_def, RealConeModel.cone_single_inr]

lemma hasTangentialLipschitz_harmCos (b : ℝ) (k : ℕ) (a : κ) :
    HasTangentialLipschitz (harmCosFn (ι := ι) b k a) := by
  refine ⟨fun y hy => ((contDiffOn_harmCosFn b k a).contDiffAt
    (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num), fun i => ⟨0, le_rfl, ?_⟩⟩
  intro y hy y' hy'
  rw [tangentialDeriv_harmCos b k a i hy, tangentialDeriv_harmCos b k a i hy']
  simp

lemma hasTangentialLipschitz_harmSin (b : ℝ) (k : ℕ) (a : κ) :
    HasTangentialLipschitz (harmSinFn (ι := ι) b k a) := by
  refine ⟨fun y hy => ((contDiffOn_harmSinFn b k a).contDiffAt
    (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num), fun i => ⟨0, le_rfl, ?_⟩⟩
  intro y hy y' hy'
  rw [tangentialDeriv_harmSin b k a i hy, tangentialDeriv_harmSin b k a i hy']
  simp

lemma fderiv_coord_mul (j k : ι) (y v : RealConeModel κ ι) :
    fderiv ℝ (fun z : RealConeModel κ ι => z.eucl j * z.eucl k) y v =
      y.eucl k * v.eucl j + y.eucl j * v.eucl k := by
  let lj : RealConeModel κ ι →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j : RealConeIndex κ ι)
  let lk : RealConeModel κ ι →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr k : RealConeIndex κ ι)
  have h := (lj.hasFDerivAt (x := y)).mul (lk.hasFDerivAt (x := y))
  change HasFDerivAt (fun x : RealConeModel κ ι => lj x * lk x) _ y at h
  have hv := congrArg (fun L : RealConeModel κ ι →L[ℝ] ℝ => L v) h.fderiv
  simpa [lj, lk, RealConeModel.eucl, smul_eq_mul, add_comm] using hv

lemma abs_eucl_sub_le_norm (j : ι) (y y' : RealConeModel κ ι) :
    |y.eucl j - y'.eucl j| ≤ ‖y - y'‖ := by
  have h := PiLp.norm_apply_le (y - y') (Sum.inr j : RealConeIndex κ ι)
  simpa [RealConeModel.eucl, Real.norm_eq_abs] using h

lemma hasTangentialLipschitz_coord_mul (j k : ι) :
    HasTangentialLipschitz (fun z : RealConeModel κ ι => z.eucl j * z.eucl k) := by
  refine ⟨fun y hy => (((contDiff_eucl (n := 1) j).mul
    (contDiff_eucl (n := 1) k)).contDiffAt).differentiableAt (by norm_num), fun i =>
      ⟨2, by norm_num, ?_⟩⟩
  intro y hy y' hy'
  have halg : tangentialDeriv (fun z : RealConeModel κ ι => z.eucl j * z.eucl k) i y -
      tangentialDeriv (fun z : RealConeModel κ ι => z.eucl j * z.eucl k) i y' =
      (y.eucl k - y'.eucl k) * (if j = i then 1 else 0) +
        (y.eucl j - y'.eucl j) * (if k = i then 1 else 0) := by
    by_cases hji : j = i <;> by_cases hki : k = i <;>
      simp [tangentialDeriv, fderiv_coord_mul, RealConeModel.eucl_single_inr,
        hji, hki, eq_comm] <;> ring
  rw [halg]
  have hk := abs_eucl_sub_le_norm (κ := κ) k y y'
  have hj := abs_eucl_sub_le_norm (κ := κ) j y y'
  have hji : |(if j = i then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have hki : |(if k = i then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  calc
    |(y.eucl k - y'.eucl k) * (if j = i then 1 else 0) +
        (y.eucl j - y'.eucl j) * (if k = i then 1 else 0)| ≤
        |(y.eucl k - y'.eucl k) * (if j = i then 1 else 0)| +
          |(y.eucl j - y'.eucl j) * (if k = i then 1 else 0)| := abs_add_le _ _
    _ = |y.eucl k - y'.eucl k| * |(if j = i then (1 : ℝ) else 0)| +
          |y.eucl j - y'.eucl j| * |(if k = i then (1 : ℝ) else 0)| := by
            rw [abs_mul, abs_mul]
    _ ≤ |y.eucl k - y'.eucl k| * 1 + |y.eucl j - y'.eucl j| * 1 := by
          gcongr
    _ ≤ ‖y - y'‖ + ‖y - y'‖ := by
          simp only [mul_one]
          exact add_le_add hk hj
    _ = 2 * ‖y - y'‖ := by ring

lemma HasTangentialLipschitz.add {P Q : RealConeModel κ ι → ℝ}
    (hP : HasTangentialLipschitz P) (hQ : HasTangentialLipschitz Q) :
    HasTangentialLipschitz (P + Q) := by
  refine ⟨fun y hy => (hP.1 y hy).add (hQ.1 y hy), fun i => ?_⟩
  obtain ⟨M, hM, hPbound⟩ := hP.2 i
  obtain ⟨N, hN, hQbound⟩ := hQ.2 i
  refine ⟨M + N, add_nonneg hM hN, fun y hy y' hy' => ?_⟩
  have hyadd : tangentialDeriv (P + Q) i y =
      tangentialDeriv P i y + tangentialDeriv Q i y := by
    rw [tangentialDeriv, tangentialDeriv, tangentialDeriv,
      fderiv_add (hP.1 y hy) (hQ.1 y hy)]
    rfl
  have hy'add : tangentialDeriv (P + Q) i y' =
      tangentialDeriv P i y' + tangentialDeriv Q i y' := by
    rw [tangentialDeriv, tangentialDeriv, tangentialDeriv,
      fderiv_add (hP.1 y' hy') (hQ.1 y' hy')]
    rfl
  rw [hyadd, hy'add]
  calc
    |tangentialDeriv P i y + tangentialDeriv Q i y -
        (tangentialDeriv P i y' + tangentialDeriv Q i y')| =
        |(tangentialDeriv P i y - tangentialDeriv P i y') +
          (tangentialDeriv Q i y - tangentialDeriv Q i y')| := by ring_nf
    _ ≤ |tangentialDeriv P i y - tangentialDeriv P i y'| +
          |tangentialDeriv Q i y - tangentialDeriv Q i y'| := abs_add_le _ _
    _ ≤ M * ‖y - y'‖ + N * ‖y - y'‖ :=
          add_le_add (hPbound y hy y' hy') (hQbound y hy y' hy')
    _ = (M + N) * ‖y - y'‖ := by ring

lemma HasTangentialLipschitz.smul {P : RealConeModel κ ι → ℝ}
    (hP : HasTangentialLipschitz P) (r : ℝ) :
    HasTangentialLipschitz (r • P) := by
  refine ⟨fun y hy => (hP.1 y hy).const_smul r, fun i => ?_⟩
  obtain ⟨M, hM, hPbound⟩ := hP.2 i
  refine ⟨|r| * M, mul_nonneg (abs_nonneg r) hM, fun y hy y' hy' => ?_⟩
  have hyDeriv : tangentialDeriv (r • P) i y = r * tangentialDeriv P i y := by
    rw [tangentialDeriv, tangentialDeriv, fderiv_const_smul (hP.1 y hy)]
    rfl
  have hy'Deriv : tangentialDeriv (r • P) i y' = r * tangentialDeriv P i y' := by
    rw [tangentialDeriv, tangentialDeriv, fderiv_const_smul (hP.1 y' hy')]
    rfl
  rw [hyDeriv, hy'Deriv, ← mul_sub, abs_mul]
  calc
    |r| * |tangentialDeriv P i y - tangentialDeriv P i y'| ≤
        |r| * (M * ‖y - y'‖) :=
      mul_le_mul_of_nonneg_left (hPbound y hy y' hy') (abs_nonneg r)
    _ = (|r| * M) * ‖y - y'‖ := by ring

lemma hasTangentialLipschitz_sum {α : Type*} (s : Finset α)
    (P : α → RealConeModel κ ι → ℝ) (hP : ∀ a ∈ s, HasTangentialLipschitz (P a)) :
    HasTangentialLipschitz (∑ a ∈ s, P a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      rw [show (0 : RealConeModel κ ι → ℝ) = (fun _ => (0 : ℝ)) by funext y; rfl]
      exact hasTangentialLipschitz_const 0
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      apply HasTangentialLipschitz.add (hP a (Finset.mem_insert_self a s))
      apply ih
      intro b hb
      exact hP b (Finset.mem_insert_of_mem hb)

lemma tangentialDeriv_norm_cone_sq (a : κ) (i : ι) (y : RealConeModel κ ι) :
    tangentialDeriv (fun z : RealConeModel κ ι => ‖z.cone a‖ ^ 2) i y = 0 := by
  have hc : ContDiff ℝ 1 (fun z : ℂ => ‖z‖ ^ 2) := contDiff_norm_sq (n := 1) ℝ
  have hd : DifferentiableAt ℝ (fun z : ℂ => ‖z‖ ^ 2) (y.cone a) :=
    hc.contDiffAt.differentiableAt (by norm_num)
  rw [tangentialDeriv]
  rw [show (fun z : RealConeModel κ ι => ‖z.cone a‖ ^ 2) =
    (fun z : ℂ => ‖z‖ ^ 2) ∘ coneProj (ι := ι) a from rfl]
  rw [fderiv_comp y hd (coneProj (ι := ι) a).differentiableAt,
    (coneProj (ι := ι) a).fderiv]
  simp [Function.comp_def, RealConeModel.cone_single_inr]

lemma hasTangentialLipschitz_norm_cone_sq (a : κ) :
    HasTangentialLipschitz (fun z : RealConeModel κ ι => ‖z.cone a‖ ^ 2) := by
  have hc : ContDiff ℝ 1 (fun z : RealConeModel κ ι => ‖z.cone a‖ ^ 2) :=
    (contDiff_norm_sq (n := 1) ℝ).comp (coneProj (ι := ι) a).contDiff
  refine ⟨fun y hy => hc.contDiffAt.differentiableAt (by norm_num),
    fun i => ⟨0, le_rfl, ?_⟩⟩
  intro y hy y' hy'
  rw [tangentialDeriv_norm_cone_sq, tangentialDeriv_norm_cone_sq]
  simp

lemma hasTangentialLipschitz_quadFn (cc : κ → ℝ) (Q : ι → ι → ℝ) :
    HasTangentialLipschitz (quadFn cc Q) := by
  have hfun : quadFn (κ := κ) (ι := ι) cc Q =
      (∑ a, cc a • (fun z : RealConeModel κ ι => ‖z.cone a‖ ^ 2)) +
        ∑ i, ∑ j, Q i j • (fun z : RealConeModel κ ι => z.eucl i * z.eucl j) := by
    funext y
    simp [quadFn, Finset.sum_apply, smul_eq_mul]
  rw [hfun]
  apply HasTangentialLipschitz.add
  · apply hasTangentialLipschitz_sum
    intro a ha
    exact (hasTangentialLipschitz_norm_cone_sq (κ := κ) (ι := ι) a).smul (cc a)
  · apply hasTangentialLipschitz_sum
    intro i hi
    apply hasTangentialLipschitz_sum
    intro j hj
    exact (hasTangentialLipschitz_coord_mul (κ := κ) i j).smul (Q i j)

lemma hasTangentialLipschitz_of_mem_explicitH2 {β : κ → ConeAngle}
    {P : RealConeModel κ ι → ℝ} (hP : P ∈ explicitH2 β) :
    HasTangentialLipschitz P := by
  refine Submodule.span_induction (p := fun f _ => HasTangentialLipschitz f)
    ?_ ?_ ?_ ?_ hP
  · rintro f (((rfl | ⟨i, rfl⟩) | ⟨a, ha, rfl | rfl⟩) | ⟨cc, Q, hQ, rfl⟩)
    · exact hasTangentialLipschitz_const 1
    · exact hasTangentialLipschitz_eucl i
    · exact hasTangentialLipschitz_harmCos (β a).beta 1 a
    · exact hasTangentialLipschitz_harmSin (β a).beta 1 a
    · exact hasTangentialLipschitz_quadFn cc Q
  · exact hasTangentialLipschitz_const 0
  · rintro f g _ _ hf hg
    exact hf.add hg
  · rintro r f _ hf
    exact hf.smul r

lemma contDiffAt_pd_m10 {V : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι} {n : ℕ}
    (hV : ContDiffAt ℝ (n + 1) V c) (k : ConeVar κ ι) :
    ContDiffAt ℝ n (pd k V) c := by
  have hD : ContDiffAt ℝ n (fderiv ℝ V) c :=
    hV.fderiv_right (m := n) (by simp)
  have h := hD.clm_apply (contDiffAt_const (c := Pi.single k 1))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hV.eventually (by simp)] with c' hc'
  exact pd_eq_fderiv (hc'.differentiableAt (by norm_num)) k

lemma convex_regularPolar_m10 : Convex ℝ (regularPolar κ ι) := by
  intro x hx y hy a b ha hb hab k
  change 0 < (a • x + b • y) (.r k)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hxa := hx k
  have hyb := hy k
  by_cases ha0 : a = 0
  · subst a
    have hb1 : b = 1 := by linarith
    subst b
    simpa using hyb
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    exact add_pos_of_pos_of_nonneg (mul_pos hapos hxa) (mul_nonneg hb hyb.le)

lemma tangentialDeriv_eq_zero_of_toBallLp_eq_zero_m10 {β : κ → ConeAngle}
    (hβ : ∀ a, (β a).beta ≤ 1) (P : explicitH2 (ι := ι) β)
    (hzero : toBallLp (ι := ι) (κ := κ) hβ P = 0) (i : ι) :
    ∀ y ∈ regularModel κ ι, tangentialDeriv (P : RealConeModel κ ι → ℝ) i y = 0 := by
  let W : PolarPoint κ ι → ℝ := fun c => (P : RealConeModel κ ι → ℝ) c.toModel
  let V : PolarPoint κ ι → ℝ := pd (.s i) W
  have hW : ContDiffOn ℝ 2 W (regularPolar κ ι) := by
    simpa [W] using contDiffOn_toPolar_of_mem_explicitH2 P.2
  have hDzero (D : D2Op β ι) (c : PolarPoint κ ι) (hc : c ∈ regularPolar κ ι) :
      D.apply W c = 0 := by
    obtain ⟨τ, hτ⟩ := corollary_3_5_const P.2 D
    have hz := d2Functional_eq_zero hβ D hzero
    have hτ0 : τ = 0 := by
      have hb := hτ (basePolar κ ι) (basePolar_mem (κ := κ) (ι := ι))
      change D.apply W (basePolar κ ι) = τ at hb
      change D.apply W (basePolar κ ι) = 0 at hz
      rw [hb] at hz
      exact hz
    change D.apply (fun c' => (P : RealConeModel κ ι → ℝ) c'.toModel) c = 0
    exact (hτ c hc).trans hτ0
  have hVdiffAt (c : PolarPoint κ ι) (hc : c ∈ regularPolar κ ι) :
      DifferentiableAt ℝ V c := by
    have hWc : ContDiffAt ℝ 2 W c := hW.contDiffAt (isOpen_regularPolar.mem_nhds hc)
    have hVc : ContDiffAt ℝ 1 V c := by
      dsimp [V]
      apply contDiffAt_pd_m10 (n := 1) (k := .s i)
      convert hWc using 1 <;> norm_num
    exact hVc.differentiableAt (by norm_num)
  have hpd (k : ConeVar κ ι) (c : PolarPoint κ ι) (hc : c ∈ regularPolar κ ι) :
      pd k V c = 0 := by
    cases k with
    | r a =>
        have h := hDzero (.rs a i) c hc
        simpa [V, W, D2Op.apply] using h
    | θ a =>
        have h := hDzero (.θs a i) c hc
        simp only [D2Op.apply] at h
        change (c (.r a))⁻¹ * pd (.θ a) V c = 0 at h
        exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (hc a).ne')
    | s j =>
        have h := hDzero (.ss j i) c hc
        simpa [V, W, D2Op.apply] using h
  have hfderiv (c : PolarPoint κ ι) (hc : c ∈ regularPolar κ ι) :
      fderiv ℝ V c = 0 := by
    ext v
    rw [fderiv_apply_eq_sum_pd (hVdiffAt c hc) v]
    exact Finset.sum_eq_zero fun q hq => by rw [hpd q c hc, mul_zero]
  have hconst {c c' : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι)
      (hc' : c' ∈ regularPolar κ ι) : V c = V c' := by
    refine convex_regularPolar_m10.is_const_of_fderivWithin_eq_zero
      (fun z hz => (hVdiffAt z hz).differentiableWithinAt) ?_ hc hc'
    intro z hz
    rw [fderivWithin_of_isOpen isOpen_regularPolar hz]
    exact hfderiv z hz
  have hrel (y : RealConeModel κ ι) (hy : y ∈ regularModel κ ι) :
      V (polarOf y) = tangentialDeriv (P : RealConeModel κ ι → ℝ) i y := by
    have hPc : ContDiffAt ℝ 2 (P : RealConeModel κ ι → ℝ) (polarOf y).toModel := by
      rw [polarOf_toModel]
      exact (explicitH2_le_classicalHarmonic hβ P.2).contDiffOn.contDiffAt
        (isOpen_regularModel.mem_nhds hy)
    have h := pd_s_apply_eq hPc i
    rw [polarOf_toModel] at h
    simpa [V, W, tangentialDeriv] using h
  have hae : (P : RealConeModel κ ι → ℝ) =ᵐ[
      volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1)] 0 := by
    have h1 := Lp.eq_zero_iff_ae_eq_zero.mp hzero
    filter_upwards [h1, (memLp_ball_of_mem_explicitH2 hβ P.2).coeFn_toLp] with y hy1 hy2
    rw [← hy2]
    exact hy1
  have hUopen : IsOpen (Metric.ball (0 : RealConeModel κ ι) 1 ∩ regularModel κ ι) :=
    Metric.isOpen_ball.inter isOpen_regularModel
  have hPcont : ContinuousOn (P : RealConeModel κ ι → ℝ)
      (Metric.ball (0 : RealConeModel κ ι) 1 ∩ regularModel κ ι) :=
    (explicitH2_le_classicalHarmonic hβ P.2).contDiffOn.continuousOn.mono inter_subset_right
  have heq : EqOn (P : RealConeModel κ ι → ℝ) 0
      (Metric.ball (0 : RealConeModel κ ι) 1 ∩ regularModel κ ι) :=
    Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left hae) hUopen hPcont continuousOn_const
  let z0 : RealConeModel κ ι := (basePolar κ ι).toModel
  have hz0U : z0 ∈ Metric.ball (0 : RealConeModel κ ι) 1 ∩ regularModel κ ι := by
    refine ⟨?_, ?_⟩
    · exact mem_ball_zero_iff.mpr norm_basePolar_toModel_lt
    · exact toModel_mem_regularModel basePolar_mem
  have hev : (P : RealConeModel κ ι → ℝ) =ᶠ[𝓝 z0] (fun _ => (0 : ℝ)) := by
    filter_upwards [hUopen.mem_nhds hz0U] with y hy
    exact heq hy
  have hf0 : fderiv ℝ (P : RealConeModel κ ι → ℝ) z0 = 0 := by
    rw [hev.fderiv_eq]
    simp
  have htan0 : tangentialDeriv (P : RealConeModel κ ι → ℝ) i z0 = 0 := by
    simp [tangentialDeriv, hf0]
  intro y hy
  rw [← hrel y hy]
  have hcy : polarOf y ∈ regularPolar κ ι := fun a => polarOf_r_pos hy a
  have hc0 : polarOf z0 ∈ regularPolar κ ι := fun a => polarOf_r_pos hz0U.2 a
  calc
    V (polarOf y) = V (polarOf z0) := hconst hcy hc0
    _ = tangentialDeriv (P : RealConeModel κ ι → ℝ) i z0 := hrel z0 hz0U.2
    _ = 0 := htan0

lemma tangentialDeriv_sub {P Q : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι}
    (hP : DifferentiableAt ℝ P y) (hQ : DifferentiableAt ℝ Q y) (i : ι) :
    tangentialDeriv (P - Q) i y = tangentialDeriv P i y - tangentialDeriv Q i y := by
  rw [tangentialDeriv, tangentialDeriv, tangentialDeriv, fderiv_sub hP hQ]
  rfl

lemma tangentialDeriv_finset_sum_const_mul {α : Type*} [Fintype α]
    (a : α → ℝ) (P : α → RealConeModel κ ι → ℝ) {y : RealConeModel κ ι}
    (hP : ∀ i, DifferentiableAt ℝ (P i) y) (j : ι) :
    tangentialDeriv (fun z => ∑ i, a i * P i z) j y =
      ∑ i, a i * tangentialDeriv (P i) j y := by
  have hsum : HasFDerivAt (fun z : RealConeModel κ ι => ∑ i, a i * P i z)
      (∑ i, a i • fderiv ℝ (P i) y) y := by
    exact HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hP i).hasFDerivAt.const_mul (a i))
  unfold tangentialDeriv
  rw [hsum.fderiv]
  simp [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

lemma explicitH2_tangential_unit_bound_m10 (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ explicitH2 (ι := ι) β, ∀ i : ι,
      ∀ y ∈ regularModel κ ι, ∀ y' ∈ regularModel κ ι,
        |tangentialDeriv P i y - tangentialDeriv P i y'| ≤
          C * Real.sqrt (∫ z in Metric.ball (0 : RealConeModel κ ι) 1, P z ^ 2) * ‖y - y'‖ := by
  classical
  let V := explicitH2 (ι := ι) β
  haveI : FiniteDimensional ℝ V := finiteDimensional_explicitH2
  let T : V →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1)) :=
    toBallLp (ι := ι) (κ := κ) (β := β) hβ
  let R := LinearMap.range T
  haveI : FiniteDimensional ℝ R := LinearMap.finiteDimensional_range T
  let b : Module.Basis (Fin (Module.finrank ℝ R)) ℝ R := Module.finBasis ℝ R
  have hmem : ∀ i, ∃ P : V, T P = (b i : R) := fun i =>
    LinearMap.mem_range.mp (b i).2
  choose PB hPB using hmem
  let coeffLin : R →L[ℝ] (Fin (Module.finrank ℝ R) → ℝ) :=
    (b.equivFun : R →ₗ[ℝ] (Fin (Module.finrank ℝ R) → ℝ)).toContinuousLinearMap
  let K : ℝ := ‖coeffLin‖
  have hK : 0 ≤ K := by
    change 0 ≤ ‖coeffLin‖
    exact norm_nonneg coeffLin
  have hProps (i : Fin (Module.finrank ℝ R)) :
      HasTangentialLipschitz (PB i : RealConeModel κ ι → ℝ) :=
    hasTangentialLipschitz_of_mem_explicitH2 (PB i).2
  choose M hM using fun i j => (hProps i).2 j
  let Mi : Fin (Module.finrank ℝ R) → ℝ := fun i => ∑ j, M i j
  let S : ℝ := ∑ i, Mi i
  let C : ℝ := S * K
  have hMi (i : Fin (Module.finrank ℝ R)) : 0 ≤ Mi i := by
    dsimp [Mi]
    exact Finset.sum_nonneg fun j _ => (hM i j).1
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun i _ => hMi i
  refine ⟨C, mul_nonneg hS hK, ?_⟩
  intro P hP i y hy y' hy'
  let N : ℝ := Real.sqrt (∫ z in Metric.ball (0 : RealConeModel κ ι) 1, P z ^ 2)
  have hN : 0 ≤ N := by dsimp [N]; exact Real.sqrt_nonneg _
  change |tangentialDeriv P i y - tangentialDeriv P i y'| ≤ C * N * ‖y - y'‖
  let u : V := ⟨P, hP⟩
  let Q : R := ⟨T u, LinearMap.mem_range_self T u⟩
  let a : Fin (Module.finrank ℝ R) → ℝ := b.equivFun Q
  let comb : V := ∑ i, a i • PB i
  have hQval : (Q : Lp ℝ 2 (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1))) =
      ∑ i, a i • ((b i : R) : Lp ℝ 2
        (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1))) := by
    have h := congrArg (fun x : R => (x : Lp ℝ 2
      (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1)))) (b.sum_repr Q).symm
    rw [Submodule.coe_sum] at h
    simp_rw [Submodule.coe_smul] at h
    simpa [a, Module.Basis.equivFun_apply] using h
  have hcomb : T comb = (Q : Lp ℝ 2
      (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1))) := by
    change T (∑ i, a i • PB i) = _
    rw [map_sum]
    simp only [map_smul]
    have hPsum : ∑ i, a i • T (PB i) =
        ∑ i, a i • ((b i : R) : Lp ℝ 2
          (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hPB i]
    rw [hPsum, ← hQval]
  have hsubzero : T (u - comb) = 0 := by
    rw [map_sub, hcomb]
    simp [Q]
  have hcoeff : ‖a‖ ≤ K * ‖(Q : Lp ℝ 2
      (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1)))‖ := by
    have hle := coeffLin.le_opNorm Q
    simpa [a, coeffLin, K] using hle
  have hQnorm : ‖(Q : Lp ℝ 2 (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1)))‖ = N := by
    change ‖toBallLp (ι := ι) (κ := κ) (β := β) hβ u‖ = N
    rw [m5_norm_toBallLp (κ := κ) (ι := ι) β hβ u]
  have hcoeffN : ‖a‖ ≤ K * N := by rwa [hQnorm] at hcoeff
  have ha_le (i : Fin (Module.finrank ℝ R)) : |a i| ≤ ‖a‖ := by
    have h := norm_le_pi_norm a i
    rwa [Real.norm_eq_abs] at h
  have hDiff (Q' : V) (z : RealConeModel κ ι) (hz : z ∈ regularModel κ ι) :
      DifferentiableAt ℝ (Q' : RealConeModel κ ι → ℝ) z :=
    (explicitH2_le_classicalHarmonic hβ Q'.2).differentiableAt hz
  have hrem (z : RealConeModel κ ι) (hz : z ∈ regularModel κ ι) :
      tangentialDeriv ((u - comb : V) : RealConeModel κ ι → ℝ) i z =
        tangentialDeriv P i z - tangentialDeriv (comb : RealConeModel κ ι → ℝ) i z := by
    simpa [u] using
      (tangentialDeriv_sub (P := (u : RealConeModel κ ι → ℝ))
        (Q := (comb : RealConeModel κ ι → ℝ)) (hDiff u z hz) (hDiff comb z hz) i)
  have hremzero (z : RealConeModel κ ι) (hz : z ∈ regularModel κ ι) :
      tangentialDeriv ((u - comb : V) : RealConeModel κ ι → ℝ) i z = 0 :=
    tangentialDeriv_eq_zero_of_toBallLp_eq_zero_m10 hβ (u - comb) hsubzero i z hz
  have hPcomb (z : RealConeModel κ ι) (hz : z ∈ regularModel κ ι) :
      tangentialDeriv P i z = tangentialDeriv (comb : RealConeModel κ ι → ℝ) i z := by
    have h := hrem z hz
    rw [hremzero z hz] at h
    exact sub_eq_zero.mp h.symm
  have hcombW_fun : (comb : RealConeModel κ ι → ℝ) =
      fun z => ∑ i, a i * (PB i : RealConeModel κ ι → ℝ) z := by
    dsimp [comb]
    rw [Submodule.coe_sum]
    funext z
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul]
    rfl
  have hcombDeriv (z : RealConeModel κ ι) (hz : z ∈ regularModel κ ι) :
      tangentialDeriv (comb : RealConeModel κ ι → ℝ) i z =
        ∑ k, a k * tangentialDeriv (PB k : RealConeModel κ ι → ℝ) i z := by
    rw [hcombW_fun]
    exact tangentialDeriv_finset_sum_const_mul a
      (fun k => (PB k : RealConeModel κ ι → ℝ)) (fun k => hDiff (PB k) z hz) i
  rw [hPcomb y hy, hPcomb y' hy', hcombDeriv y hy, hcombDeriv y' hy']
  have halg : (∑ k, a k * tangentialDeriv (PB k : RealConeModel κ ι → ℝ) i y) -
      (∑ k, a k * tangentialDeriv (PB k : RealConeModel κ ι → ℝ) i y') =
      ∑ k, a k * (tangentialDeriv (PB k : RealConeModel κ ι → ℝ) i y -
        tangentialDeriv (PB k : RealConeModel κ ι → ℝ) i y') := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
  rw [halg]
  calc
    |∑ k, a k * (tangentialDeriv (PB k : RealConeModel κ ι → ℝ) i y -
        tangentialDeriv (PB k : RealConeModel κ ι → ℝ) i y')| ≤
        ∑ k, |a k * (tangentialDeriv (PB k : RealConeModel κ ι → ℝ) i y -
          tangentialDeriv (PB k : RealConeModel κ ι → ℝ) i y')| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |a k| * |tangentialDeriv (PB k : RealConeModel κ ι → ℝ) i y -
          tangentialDeriv (PB k : RealConeModel κ ι → ℝ) i y'| := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [abs_mul]
    _ ≤ ∑ k, |a k| * (M k i * ‖y - y'‖) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left ((hM k i).2 y hy y' hy') (abs_nonneg _)
    _ ≤ ∑ k, |a k| * (Mi k * ‖y - y'‖) := by
      apply Finset.sum_le_sum
      intro k hk
      have hle : M k i ≤ Mi k := by
        dsimp [Mi]
        exact Finset.single_le_sum (fun j _ => (hM k j).1) (Finset.mem_univ i)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (abs_nonneg _)
    _ ≤ ∑ k, ‖a‖ * (Mi k * ‖y - y'‖) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (ha_le k)
        (mul_nonneg (hMi k) (norm_nonneg _))
    _ = (S * ‖a‖) * ‖y - y'‖ := by
      calc
        ∑ k, ‖a‖ * (Mi k * ‖y - y'‖) = ∑ k, (‖a‖ * Mi k) * ‖y - y'‖ := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
        _ = (∑ k, ‖a‖ * Mi k) * ‖y - y'‖ := by rw [Finset.sum_mul]
        _ = (‖a‖ * ∑ k, Mi k) * ‖y - y'‖ := by rw [Finset.mul_sum]
        _ = (S * ‖a‖) * ‖y - y'‖ := by dsimp [S]; ring
    _ ≤ (S * (K * N)) * ‖y - y'‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left hcoeffN hS
    _ = C * N * ‖y - y'‖ := by dsimp [C]; ring

section ScaledBoundsM10

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma regularModel_smul_m10 {R : ℝ} (hR : R ≠ 0) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) : R • y ∈ regularModel κ ι := by
  intro a
  rw [RealConeModel.cone_smul]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hR) (hy a)

lemma tangentialDeriv_smul_m10 (P : RealConeModel κ ι → ℝ) {R : ℝ} (hR : 0 < R)
    {y : RealConeModel κ ι} (hP : DifferentiableAt ℝ P y) (i : ι) :
    tangentialDeriv (fun z => P (R • z)) i (R⁻¹ • y) = R * tangentialDeriv P i y := by
  let w : RealConeModel κ ι := R⁻¹ • y
  have hRw : R • w = y := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hlin : HasFDerivAt (fun z : RealConeModel κ ι => R • z)
      (R • ContinuousLinearMap.id ℝ (RealConeModel κ ι)) w := by
    have h := (R • ContinuousLinearMap.id ℝ (RealConeModel κ ι)).hasFDerivAt (x := w)
    have hfun : (fun z : RealConeModel κ ι =>
        (R • ContinuousLinearMap.id ℝ (RealConeModel κ ι)) z) = fun z => R • z := by
      funext z
      simp
    change HasFDerivAt (fun z : RealConeModel κ ι =>
      (R • ContinuousLinearMap.id ℝ (RealConeModel κ ι)) z) _ w at h
    rwa [hfun] at h
  have hPy : HasFDerivAt P (fderiv ℝ P y) (R • w) := by
    rw [hRw]
    exact hP.hasFDerivAt
  have hcomp : HasFDerivAt (fun z => P (R • z))
      ((fderiv ℝ P y).comp (R • ContinuousLinearMap.id ℝ (RealConeModel κ ι))) w := by
    simpa [Function.comp_def] using hPy.comp w hlin
  change tangentialDeriv (fun z => P (R • z)) i w = R * tangentialDeriv P i y
  rw [tangentialDeriv, tangentialDeriv, hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

lemma explicitH2_tangential_scaled_bound_m10 [NeZero d] (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta ≤ 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ explicitH2 (ι := ι) β, ∀ R : ℝ, 0 < R → ∀ i : ι,
      ∀ y ∈ regularModel κ ι, ∀ y' ∈ regularModel κ ι,
        |tangentialDeriv P i y - tangentialDeriv P i y'| ≤
          C * R⁻¹ ^ 2 * Real.sqrt (scaledNormSq
            (fun x : 𝔼 => P ((coordIso e).symm x)) (Metric.ball (0 : 𝔼) R) R) * ‖y - y'‖ := by
  obtain ⟨C, hC, hunit⟩ := explicitH2_tangential_unit_bound_m10 (κ := κ) (ι := ι) β hβ
  refine ⟨C, hC, ?_⟩
  intro P hP R hR i y hy y' hy'
  let PR : RealConeModel κ ι → ℝ := fun z => P (R • z)
  let PE : 𝔼 → ℝ := fun x => P ((coordIso e).symm x)
  let N : ℝ := Real.sqrt (scaledNormSq PE (Metric.ball (0 : 𝔼) R) R)
  change |tangentialDeriv P i y - tangentialDeriv P i y'| ≤
    C * R⁻¹ ^ 2 * N * ‖y - y'‖
  have hPR : PR ∈ explicitH2 (ι := ι) β := comp_smul_mem_explicitH2 hR hP
  let w : RealConeModel κ ι := R⁻¹ • y
  let w' : RealConeModel κ ι := R⁻¹ • y'
  have hw : w ∈ regularModel κ ι := regularModel_smul_m10 (inv_ne_zero hR.ne') hy
  have hw' : w' ∈ regularModel κ ι := regularModel_smul_m10 (inv_ne_zero hR.ne') hy'
  have hPy : DifferentiableAt ℝ P y :=
    (explicitH2_le_classicalHarmonic hβ hP).differentiableAt hy
  have hPy' : DifferentiableAt ℝ P y' :=
    (explicitH2_le_classicalHarmonic hβ hP).differentiableAt hy'
  have hdy : tangentialDeriv PR i w = R * tangentialDeriv P i y := by
    simpa [PR, w] using tangentialDeriv_smul_m10 P hR hPy i
  have hdy' : tangentialDeriv PR i w' = R * tangentialDeriv P i y' := by
    simpa [PR, w'] using tangentialDeriv_smul_m10 P hR hPy' i
  have hnormww' : ‖w - w'‖ = R⁻¹ * ‖y - y'‖ := by
    rw [show w - w' = R⁻¹ • (y - y') by dsimp [w, w']; rw [smul_sub]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  let PrE : 𝔼 → ℝ := fun x => PR ((coordIso e).symm x)
  have hPrE : PrE = fun x : 𝔼 => PE (R • x) := by
    funext x
    simp only [PrE, PE, PR]
    have hsm : (coordIso e).symm (R • x) = R • (coordIso e).symm x := by simp
    rw [hsm]
  have hint_eq : (∫ z in Metric.ball (0 : RealConeModel κ ι) 1, PR z ^ 2) =
      scaledNormSq PE (Metric.ball (0 : 𝔼) R) R := by
    rw [ConicalKahler.Sobolev.M5HB.m5_integral_unit_eq_scaledNormSq e PR]
    simp only [one_pow, one_mul]
    rw [show (fun x : 𝔼 => PR ((coordIso e).symm x)) = PrE from rfl, hPrE]
    have hdil := setIntegral_ball_dilate (d := d) hR (0 : 𝔼) 1 (fun y => PE y ^ 2)
    simpa [scaledNormSq, smul_eq_mul] using hdil
  have hsqrt_eq : Real.sqrt (∫ z in Metric.ball (0 : RealConeModel κ ι) 1, PR z ^ 2) = N := by
    dsimp [N]
    rw [hint_eq]
  have hun := hunit PR hPR i w hw w' hw'
  have hun' : R * |tangentialDeriv P i y - tangentialDeriv P i y'| ≤
      C * N * (R⁻¹ * ‖y - y'‖) := by
    rw [hdy, hdy'] at hun
    rw [hsqrt_eq, hnormww'] at hun
    rwa [← mul_sub, abs_mul, abs_of_pos hR] at hun
  apply le_of_mul_le_mul_left ?_ hR
  calc
    R * |tangentialDeriv P i y - tangentialDeriv P i y'| ≤
        C * N * (R⁻¹ * ‖y - y'‖) := hun'
    _ = R * (C * R⁻¹ ^ 2 * N * ‖y - y'‖) := by
      field_simp [hR.ne'] <;> ring

theorem explicitH2_bounds_m10 [NeZero d] (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ explicitH2 (ι := ι) β, ∀ R : ℝ, 0 < R →
      (∀ y ∈ Metric.ball (0 : RealConeModel κ ι) R ∩ regularModel κ ι,
        ContDiffAt ℝ 2 P y ∧
        |P y| ≤ C * √(scaledNormSq (fun x => P ((coordIso e).symm x)) (Metric.ball (0 : 𝔼) R) R) ∧
        ‖fderiv ℝ P y‖ ≤
          C * R⁻¹ * √(scaledNormSq (fun x => P ((coordIso e).symm x)) (Metric.ball (0 : 𝔼) R) R)) ∧
      (∀ D : D2Op β ι, ∃ τ : ℝ,
        |τ| ≤ C * R⁻¹ ^ 2 * √(scaledNormSq (fun x => P ((coordIso e).symm x)) (Metric.ball (0 : 𝔼) R) R) ∧
        ∀ y ∈ regularModel κ ι, D.eval P y = τ) ∧
      (∀ i : ι, ∀ y ∈ regularModel κ ι, ∀ y' ∈ regularModel κ ι,
        |fderiv ℝ P y (EuclideanSpace.single (Sum.inr i) 1) -
            fderiv ℝ P y' (EuclideanSpace.single (Sum.inr i) 1)| ≤
          C * R⁻¹ ^ 2 * ‖y - y'‖ *
            √(scaledNormSq (fun x => P ((coordIso e).symm x)) (Metric.ball (0 : 𝔼) R) R)) := by
  have hβle : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  obtain ⟨C₁, hC₁, hscaled⟩ :=
    ConicalKahler.Sobolev.M5HB.m5_explicitH2_scaled_bounds (κ := κ) (ι := ι) (d := d) hβle e
  obtain ⟨C₂, hC₂, htan⟩ :=
    explicitH2_tangential_scaled_bound_m10 (κ := κ) (ι := ι) (d := d) β hβle e
  let C : ℝ := C₁ + C₂
  have hC : 0 ≤ C := add_nonneg hC₁ hC₂
  have hC₁C : C₁ ≤ C := by dsimp [C]; linarith
  have hC₂C : C₂ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro P hP R hR
  let N : ℝ := Real.sqrt (scaledNormSq (fun x : 𝔼 => P ((coordIso e).symm x))
    (Metric.ball (0 : 𝔼) R) R)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  change (∀ y ∈ Metric.ball (0 : RealConeModel κ ι) R ∩ regularModel κ ι,
      ContDiffAt ℝ 2 P y ∧ |P y| ≤ C * N ∧ ‖fderiv ℝ P y‖ ≤ C * R⁻¹ * N) ∧
    (∀ D : D2Op β ι, ∃ τ : ℝ, |τ| ≤ C * R⁻¹ ^ 2 * N ∧
      ∀ y ∈ regularModel κ ι, D.eval P y = τ) ∧
    (∀ i : ι, ∀ y ∈ regularModel κ ι, ∀ y' ∈ regularModel κ ι,
      |fderiv ℝ P y (EuclideanSpace.single (Sum.inr i) 1) -
          fderiv ℝ P y' (EuclideanSpace.single (Sum.inr i) 1)| ≤
        C * R⁻¹ ^ 2 * ‖y - y'‖ * N)
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    have hyreg : y ∈ regularModel κ ι := hy.2
    have hynorm : ‖y‖ < R := mem_ball_zero_iff.mp hy.1
    obtain ⟨hval, hder, hD⟩ := hscaled R hR P hP y hyreg hynorm
    change |P y| ≤ C₁ * N at hval
    change ‖fderiv ℝ P y‖ ≤ C₁ * R⁻¹ * N at hder
    have hcont : ContDiffAt ℝ 2 P y :=
      (explicitH2_le_classicalHarmonic hβle hP).contDiffOn.contDiffAt
        (isOpen_regularModel.mem_nhds hyreg)
    refine ⟨hcont, ?_, ?_⟩
    · exact hval.trans (mul_le_mul_of_nonneg_right hC₁C hN)
    · exact hder.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₁C hRi) hN)
  · intro D
    obtain ⟨τ, hτ⟩ := corollary_3_5_const hP D
    let z₀ : RealConeModel κ ι := (R / 2) • (basePolar κ ι).toModel
    have hbaseReg : (basePolar κ ι).toModel ∈ regularModel κ ι :=
      toModel_mem_regularModel basePolar_mem
    have hz₀reg : z₀ ∈ regularModel κ ι := by
      dsimp [z₀]
      exact regularModel_smul_m10 (by positivity : R / 2 ≠ 0) hbaseReg
    have hz₀norm : ‖z₀‖ < R := by
      have hbaseNorm := norm_basePolar_toModel_lt (κ := κ) (ι := ι)
      have hR2 : 0 < R / 2 := by positivity
      dsimp [z₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR2]
      calc
        R / 2 * ‖(basePolar κ ι).toModel‖ < R / 2 * 1 :=
          mul_lt_mul_of_pos_left hbaseNorm hR2
        _ < R := by linarith
    have hp := (hscaled R hR P hP z₀ hz₀reg hz₀norm).2.2 D
    change |D.eval P z₀| ≤ C₁ * R⁻¹ ^ 2 * N at hp
    have heval : D.eval P z₀ = τ := by
      simpa [D2Op.eval] using hτ (polarOf z₀) (fun a => polarOf_r_pos hz₀reg a)
    refine ⟨τ, ?_, ?_⟩
    · calc
        |τ| = |D.eval P z₀| := by rw [heval]
        _ ≤ C₁ * R⁻¹ ^ 2 * N := hp
        _ ≤ C * R⁻¹ ^ 2 * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁C (sq_nonneg R⁻¹)) hN
    · intro y hy
      simpa [D2Op.eval] using hτ (polarOf y) (fun a => polarOf_r_pos hy a)
  · intro i y hy y' hy'
    have ht := htan P hP R hR i y hy y' hy'
    change |tangentialDeriv P i y - tangentialDeriv P i y'| ≤
      C₂ * R⁻¹ ^ 2 * N * ‖y - y'‖ at ht
    change |tangentialDeriv P i y - tangentialDeriv P i y'| ≤
      C * R⁻¹ ^ 2 * ‖y - y'‖ * N
    calc
      |tangentialDeriv P i y - tangentialDeriv P i y'| ≤
          C₂ * R⁻¹ ^ 2 * N * ‖y - y'‖ := ht
      _ ≤ C * R⁻¹ ^ 2 * N * ‖y - y'‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC₂C (sq_nonneg R⁻¹)) hN) (norm_nonneg _)
      _ = C * R⁻¹ ^ 2 * ‖y - y'‖ * N := by ring

end ScaledBoundsM10

end ConicalKahler.Sobolev.M10
