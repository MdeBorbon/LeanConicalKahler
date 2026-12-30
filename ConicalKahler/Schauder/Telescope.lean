module

public import ConicalKahler.Schauder.Statement
public import ConicalKahler.Sobolev.HarmonicApprox

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

private lemma scaledNormSq_congr_ae {B : Set 𝔼} {R : ℝ} {f g : 𝔼 → ℝ}
    (h : f =ᵐ[volume.restrict B] g) :
    scaledNormSq f B R = scaledNormSq g B R := by
  unfold scaledNormSq
  congr 1
  exact integral_congr_ae (h.mono fun x hx => by simp [hx])

private lemma sqrt_scaledNormSq_eq [NeZero d] {B : Set 𝔼} {R : ℝ} (hR : 0 < R)
    (f : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq (f : 𝔼 → ℝ) B R) = √((R ^ d)⁻¹) * ‖f‖ := by
  have h1 : scaledNormSq (f : 𝔼 → ℝ) B R = (R ^ d)⁻¹ * ‖f‖ ^ 2 := by
    rw [scaledNormSq, norm_sq_eq_integral_real]
  rw [h1]
  have ha : 0 ≤ (R ^ d)⁻¹ := by positivity
  rw [Real.sqrt_mul ha, Real.sqrt_sq (norm_nonneg f)]

private lemma sqrt_scaledNormSq_sub_le [NeZero d] {B : Set 𝔼} {R : ℝ} (hR : 0 < R)
    (f g : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq ((f - g : Lp ℝ 2 (volume.restrict B)) : 𝔼 → ℝ) B R) ≤
      √(scaledNormSq (f : 𝔼 → ℝ) B R) + √(scaledNormSq (g : 𝔼 → ℝ) B R) := by
  rw [sqrt_scaledNormSq_eq hR f, sqrt_scaledNormSq_eq hR g, sqrt_scaledNormSq_eq hR (f - g)]
  have ha : 0 ≤ √((R ^ d)⁻¹) := Real.sqrt_nonneg _
  calc √((R ^ d)⁻¹) * ‖f - g‖
      ≤ √((R ^ d)⁻¹) * (‖f‖ + ‖g‖) := mul_le_mul_of_nonneg_left (norm_sub_le f g) ha
    _ = √((R ^ d)⁻¹) * ‖f‖ + √((R ^ d)⁻¹) * ‖g‖ := by ring

private lemma sqrt_scaledNormSq_of_solution_le [NeZero d] (c : CoeffField 𝔼 volume)
    {x : 𝔼} {R : ℝ} (hR : 0 < R)
    {f : Lp ℝ 2 (volume.restrict (Metric.ball x R))}
    {w : L2Pair volume (Metric.ball x R)}
    (hw : w ∈ H01 volume (Metric.ball x R)) (hsol : c.IsWeakSolution f w) :
    √(scaledNormSq (w.fst : 𝔼 → ℝ) (Metric.ball x R) R) ≤
      (4 / c.lam) * R ^ 2 * √(scaledNormSq (f : 𝔼 → ℝ) (Metric.ball x R) R) := by
  have hlam := c.lam_mul_norm_fst_le hR.le Metric.ball_subset_closedBall hw hsol
  have hw' : ‖w.fst‖ ≤ (4 / c.lam) * R ^ 2 * ‖f‖ := by
    have hl := c.lam_pos
    have hconst : c.lam * ((4 / c.lam) * R ^ 2 * ‖f‖) = 4 * R ^ 2 * ‖f‖ := by
      field_simp [hl.ne']
    rw [← hconst] at hlam
    exact (mul_le_mul_iff_right₀ hl).mp hlam
  rw [sqrt_scaledNormSq_eq hR w.fst, sqrt_scaledNormSq_eq hR f]
  have ha : 0 ≤ √((R ^ d)⁻¹) := Real.sqrt_nonneg _
  calc √((R ^ d)⁻¹) * ‖w.fst‖
      ≤ √((R ^ d)⁻¹) * ((4 / c.lam) * R ^ 2 * ‖f‖) :=
        mul_le_mul_of_nonneg_left hw' ha
    _ = (4 / c.lam) * R ^ 2 * (√((R ^ d)⁻¹) * ‖f‖) := by ring

private lemma sqrt_scaledNormSq_restrict_le [NeZero d] {B Cset : Set 𝔼} {Rbig Rsmall : ℝ}
    (hsub : Cset ⊆ B) (hRbig : 0 < Rbig) (hRsmall : 0 < Rsmall)
    (hR : Rbig = 2 * Rsmall)
    (f : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq ((restrictLp hsub f : Lp ℝ 2 (volume.restrict Cset)) : 𝔼 → ℝ) Cset Rsmall) ≤
      √((2 : ℝ) ^ d) * √(scaledNormSq (f : 𝔼 → ℝ) B Rbig) := by
  have hnorm := norm_restrictLp_le hsub f
  have hb_nonneg : 0 ≤ √((Rsmall ^ d)⁻¹) := Real.sqrt_nonneg _
  rw [sqrt_scaledNormSq_eq hRsmall (restrictLp hsub f), sqrt_scaledNormSq_eq hRbig f]
  have hpow : Rbig ^ d = (2 : ℝ) ^ d * Rsmall ^ d := by rw [hR, mul_pow]
  have hinv : (Rsmall ^ d)⁻¹ = (2 : ℝ) ^ d * (Rbig ^ d)⁻¹ := by
    rw [hpow]
    have h2 : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    have hs : Rsmall ^ d ≠ 0 := pow_ne_zero d hRsmall.ne'
    field_simp [h2, hs]
  have hsqrt : √((Rsmall ^ d)⁻¹) = √((2 : ℝ) ^ d) * √((Rbig ^ d)⁻¹) := by
    rw [hinv]
    exact Real.sqrt_mul (by positivity) _
  rw [hsqrt]
  calc (√((2 : ℝ) ^ d) * √((Rbig ^ d)⁻¹)) * ‖restrictLp hsub f‖
      ≤ (√((2 : ℝ) ^ d) * √((Rbig ^ d)⁻¹)) * ‖f‖ :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = √((2 : ℝ) ^ d) * (√((Rbig ^ d)⁻¹) * ‖f‖) := by ring

private lemma sqrt_scaledNormSq_restrict_same_le [NeZero d] {B Cset : Set 𝔼} {R : ℝ}
    (hsub : Cset ⊆ B) (hR : 0 < R)
    (f : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq ((restrictLp hsub f : Lp ℝ 2 (volume.restrict Cset)) : 𝔼 → ℝ) Cset R) ≤
      √(scaledNormSq (f : 𝔼 → ℝ) B R) := by
  have hnorm := norm_restrictLp_le hsub f
  rw [sqrt_scaledNormSq_eq hR (restrictLp hsub f), sqrt_scaledNormSq_eq hR f]
  exact mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)


theorem telescope [NeZero d] (c : CoeffField 𝔼 volume) {α : ℝ} (hα0 : 0 < α) :
    ∃ C : ℝ, ∀ (x : 𝔼) (r H : ℝ) (g : Lp ℝ 2 (volume.restrict (ball x r)))
      (u : L2Pair volume (ball x r)), 0 < r → 0 ≤ H → c.IsWeakSolution g u →
      (∀ s : ℝ, 0 < s → s ≤ r → √(scaledNormSq g (ball x s) s) ≤ H * s ^ α) →
      ∃ (h₀ : L2Pair volume (ball x r)) (w : ∀ k : ℕ, L2Pair volume (ball x (r / 2 ^ k)))
        (G : ∀ k : ℕ, L2Pair volume (ball x (r / 2 ^ (k + 1)))),
        c.IsWeakSolution 0 h₀ ∧
        √(scaledNormSq h₀.fst (ball x r) r) ≤
          √(scaledNormSq u.fst (ball x r) r) + C * H * r ^ (2 + α) ∧
        (∀ k, c.IsWeakSolution 0 (G k) ∧
          √(scaledNormSq (G k).fst (ball x (r / 2 ^ (k + 1))) (r / 2 ^ (k + 1))) ≤
            C * H * (r / 2 ^ k) ^ (2 + α)) ∧
        (∀ k, (∃ gk : Lp ℝ 2 (volume.restrict (ball x (r / 2 ^ k))),
            (gk : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x (r / 2 ^ k))] g ∧
            c.IsWeakSolution gk (w k)) ∧
          √(scaledNormSq (w k).fst (ball x (r / 2 ^ k)) (r / 2 ^ k)) ≤
            C * H * (r / 2 ^ k) ^ (2 + α)) ∧
        ∀ m : ℕ, ∀ᵐ y ∂volume.restrict (ball x (r / 2 ^ m)),
          u.fst y = (w m).fst y + h₀.fst y - ∑ k ∈ Finset.range m, (G k).fst y := by
  let C : ℝ := (4 / c.lam) * (1 + √((2 : ℝ) ^ d))
  refine ⟨C, ?_⟩
  intro x r H g u hr hH hsol hg
  let R : ℕ → ℝ := fun k => r / (2 : ℝ) ^ k
  let B : ℕ → Set 𝔼 := fun k => Metric.ball x (R k)
  have hR_pos : ∀ k, 0 < R k := fun k => div_pos hr (pow_pos (by norm_num) k)
  have hR_zero : R 0 = r := by simp [R]
  have hR_le_r : ∀ k, R k ≤ r := by
    intro k
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    exact div_le_self hr.le hpow
  have hR_succ : ∀ k, R (k + 1) = R k / 2 := by
    intro k
    simp only [R]
    rw [pow_succ]
    field_simp
  have hR_succ_le : ∀ k, R (k + 1) ≤ R k := by
    intro k
    have h := hR_pos k
    rw [hR_succ k]
    linarith
  have hR_eq : ∀ k, R k = 2 * R (k + 1) := by
    intro k
    have h := hR_succ k
    linarith
  have hBr : ∀ k, B k ⊆ Metric.ball x r := fun k => Metric.ball_subset_ball (hR_le_r k)
  have hB_sub : ∀ k, B (k + 1) ⊆ B k := fun k => Metric.ball_subset_ball (hR_succ_le k)
  let gk : ∀ k : ℕ, Lp ℝ 2 (volume.restrict (B k)) := fun k => restrictLp (hBr k) g
  let U : ∀ k : ℕ, H01 volume (B k) := fun k =>
    (c.existsUnique_H01_isWeakSolution (Ω := B k) (x₀ := x) (R := R k) (hR_pos k).le
      (fun y hy => Metric.mem_closedBall.mpr (Metric.mem_ball.mp hy).le) (gk k)).exists.choose
  have hU_sol : ∀ k : ℕ, c.IsWeakSolution (gk k) (U k : L2Pair volume (B k)) := fun k =>
    (c.existsUnique_H01_isWeakSolution (Ω := B k) (x₀ := x) (R := R k) (hR_pos k).le
      (fun y hy => Metric.mem_closedBall.mpr (Metric.mem_ball.mp hy).le) (gk k)).exists.choose_spec
  let w : ∀ k : ℕ, L2Pair volume (ball x (r / 2 ^ k)) := fun k => (U k : L2Pair volume (B k))
  have hwk_sol : ∀ k : ℕ, c.IsWeakSolution (gk k) (w k) := hU_sol
  have hBr0_inv : Metric.ball x r ⊆ B 0 := by
    dsimp [B]
    rw [hR_zero]
  let wk0r : L2Pair volume (Metric.ball x r) := L2Pair.restrict hBr0_inv (w 0)
  let h0 : L2Pair volume (Metric.ball x r) := u - wk0r
  have h0_sol : c.IsWeakSolution 0 h0 := by
    have hw0r_sol : c.IsWeakSolution (restrictLp hBr0_inv (gk 0)) wk0r := by
      simpa [wk0r] using (hwk_sol 0).restrict hBr0_inv
    have h_gk0_ae : (gk 0 : 𝔼 → ℝ) =ᵐ[volume.restrict (B 0)] (g : 𝔼 → ℝ) :=
      restrictLp_ae (hBr 0) g
    have h_rgk_ae : (restrictLp hBr0_inv (gk 0) : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball x r)]
        (g : 𝔼 → ℝ) := by
      filter_upwards [restrictLp_ae hBr0_inv (gk 0),
        ae_restrict_of_ae_restrict_of_subset hBr0_inv h_gk0_ae] with y h1 h2
      exact h1.trans h2
    have heq : restrictLp hBr0_inv (gk 0) = g := Lp.ext h_rgk_ae
    have hdiff : c.IsWeakSolution (g - restrictLp hBr0_inv (gk 0)) (u - wk0r) := hsol.sub hw0r_sol
    have hdiff0 : c.IsWeakSolution 0 (u - wk0r) := by
      simpa [heq] using hdiff
    simpa [h0] using hdiff0
  have hC_ge : 4 / c.lam ≤ C := by
    dsimp [C]
    have hcoef : 0 ≤ 4 / c.lam := by
      have hl := c.lam_pos
      positivity
    have hs := Real.sqrt_nonneg ((2 : ℝ) ^ d)
    nlinarith
  have hC_pos : 0 < C := by
    have hl := c.lam_pos
    dsimp [C]
    positivity
  have hw_bound_raw : ∀ k, √(scaledNormSq (w k).fst (B k) (R k)) ≤
      (4 / c.lam) * H * R k ^ (2 + α) := by
    intro k
    have hmem : (w k) ∈ H01 volume (B k) := (U k).2
    have h1 := sqrt_scaledNormSq_of_solution_le c (hR_pos k) hmem (hU_sol k)
    have h_ae : (gk k : 𝔼 → ℝ) =ᵐ[volume.restrict (B k)] (g : 𝔼 → ℝ) :=
      restrictLp_ae (hBr k) g
    have hsc : scaledNormSq (gk k : 𝔼 → ℝ) (B k) (R k) =
        scaledNormSq (g : 𝔼 → ℝ) (B k) (R k) := scaledNormSq_congr_ae h_ae
    have h2 : √(scaledNormSq (gk k : 𝔼 → ℝ) (B k) (R k)) ≤ H * (R k) ^ α := by
      rw [hsc]
      exact hg (R k) (hR_pos k) (hR_le_r k)
    calc √(scaledNormSq (w k).fst (B k) (R k))
        ≤ (4 / c.lam) * (R k) ^ 2 * √(scaledNormSq (gk k : 𝔼 → ℝ) (B k) (R k)) := h1
      _ ≤ (4 / c.lam) * (R k) ^ 2 * (H * (R k) ^ α) := by
          apply mul_le_mul_of_nonneg_left h2
          have hl := c.lam_pos
          positivity
      _ = (4 / c.lam) * H * ((R k) ^ 2 * (R k) ^ α) := by ring
      _ = (4 / c.lam) * H * (R k) ^ (2 + α) := by
          have hp : (R k) ^ (2 + α) = (R k) ^ (2 : ℝ) * (R k) ^ α :=
            Real.rpow_add (hR_pos k) (2 : ℝ) α
          rw [hp, Real.rpow_two]
  have hw_bound : ∀ k, √(scaledNormSq (w k).fst (B k) (R k)) ≤ C * H * R k ^ (2 + α) := by
    intro k
    have hraw := hw_bound_raw k
    have hnonneg : 0 ≤ H * R k ^ (2 + α) :=
      mul_nonneg hH (le_of_lt (Real.rpow_pos_of_pos (hR_pos k) (2 + α)))
    calc √(scaledNormSq (w k).fst (B k) (R k))
        ≤ (4 / c.lam) * H * R k ^ (2 + α) := hraw
      _ = (4 / c.lam) * (H * R k ^ (2 + α)) := by ring
      _ ≤ C * (H * R k ^ (2 + α)) := mul_le_mul_of_nonneg_right hC_ge hnonneg
      _ = C * H * R k ^ (2 + α) := by ring
  have hwk0r_bound : √(scaledNormSq wk0r.fst (Metric.ball x r) r) ≤
      (4 / c.lam) * H * r ^ (2 + α) := by
    have h1 : √(scaledNormSq ((restrictLp hBr0_inv (w 0).fst :
        Lp ℝ 2 (volume.restrict (Metric.ball x r))) : 𝔼 → ℝ) (Metric.ball x r) r) ≤
        √(scaledNormSq ((w 0).fst : 𝔼 → ℝ) (B 0) r) :=
      sqrt_scaledNormSq_restrict_same_le (B := B 0) (Cset := Metric.ball x r) (R := r)
        hBr0_inv hr (w 0).fst
    have h1' : √(scaledNormSq wk0r.fst (Metric.ball x r) r) ≤
        √(scaledNormSq ((w 0).fst : 𝔼 → ℝ) (B 0) r) := by
      simpa [wk0r, L2Pair.restrict_fst] using h1
    calc √(scaledNormSq wk0r.fst (Metric.ball x r) r)
        ≤ √(scaledNormSq ((w 0).fst : 𝔼 → ℝ) (B 0) r) := h1'
      _ = √(scaledNormSq ((w 0).fst : 𝔼 → ℝ) (B 0) (R 0)) :=
          congrArg (fun ρ => √(scaledNormSq ((w 0).fst : 𝔼 → ℝ) (B 0) ρ)) hR_zero.symm
      _ ≤ (4 / c.lam) * H * (R 0) ^ (2 + α) := hw_bound_raw 0
      _ = (4 / c.lam) * H * r ^ (2 + α) :=
          congrArg (fun ρ => (4 / c.lam) * H * ρ ^ (2 + α)) hR_zero
  have h0_norm : √(scaledNormSq h0.fst (Metric.ball x r) r) ≤
      √(scaledNormSq u.fst (Metric.ball x r) r) + C * H * r ^ (2 + α) := by
    have hsub := sqrt_scaledNormSq_sub_le (B := Metric.ball x r) (R := r) hr u.fst wk0r.fst
    have hsub' : √(scaledNormSq h0.fst (Metric.ball x r) r) ≤
        √(scaledNormSq u.fst (Metric.ball x r) r) +
          √(scaledNormSq wk0r.fst (Metric.ball x r) r) := by
      simpa [h0] using hsub
    calc √(scaledNormSq h0.fst (Metric.ball x r) r)
        ≤ √(scaledNormSq u.fst (Metric.ball x r) r) +
            √(scaledNormSq wk0r.fst (Metric.ball x r) r) := hsub'
      _ ≤ √(scaledNormSq u.fst (Metric.ball x r) r) +
            (4 / c.lam) * H * r ^ (2 + α) := add_le_add le_rfl hwk0r_bound
      _ ≤ √(scaledNormSq u.fst (Metric.ball x r) r) + C * H * r ^ (2 + α) := by
          have hnonneg : 0 ≤ H * r ^ (2 + α) :=
            mul_nonneg hH (le_of_lt (Real.rpow_pos_of_pos hr (2 + α)))
          have hCbound : (4 / c.lam) * H * r ^ (2 + α) ≤ C * H * r ^ (2 + α) := by
            calc (4 / c.lam) * H * r ^ (2 + α)
                = (4 / c.lam) * (H * r ^ (2 + α)) := by ring
              _ ≤ C * (H * r ^ (2 + α)) := mul_le_mul_of_nonneg_right hC_ge hnonneg
              _ = C * H * r ^ (2 + α) := by ring
          exact add_le_add le_rfl hCbound
  let G : ∀ k : ℕ, L2Pair volume (ball x (r / 2 ^ (k + 1))) :=
    fun k => w (k + 1) - L2Pair.restrict (hB_sub k) (w k)
  have hG_sol : ∀ k : ℕ, c.IsWeakSolution 0 (G k) := by
    intro k
    have h1 := hwk_sol (k + 1)
    have h2 := (hwk_sol k).restrict (hB_sub k)
    have hsubsol : c.IsWeakSolution (gk (k + 1) - restrictLp (hB_sub k) (gk k))
        (w (k + 1) - L2Pair.restrict (hB_sub k) (w k)) := h1.sub h2
    have hLeft_ae : (gk (k + 1) : 𝔼 → ℝ) =ᵐ[volume.restrict (B (k + 1))] (g : 𝔼 → ℝ) :=
      restrictLp_ae (hBr (k + 1)) g
    have hRestr_ae : (restrictLp (hB_sub k) (gk k) : 𝔼 → ℝ) =ᵐ[volume.restrict (B (k + 1))] (gk k : 𝔼 → ℝ) :=
      restrictLp_ae (hB_sub k) (gk k)
    have hk_ae : (gk k : 𝔼 → ℝ) =ᵐ[volume.restrict (B (k + 1))] (g : 𝔼 → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset (hB_sub k) (restrictLp_ae (hBr k) g)
    have hRHS_ae : ((gk (k + 1) - restrictLp (hB_sub k) (gk k) :
        Lp ℝ 2 (volume.restrict (B (k + 1)))) : 𝔼 → ℝ) =ᵐ[volume.restrict (B (k + 1))]
        ((0 : Lp ℝ 2 (volume.restrict (B (k + 1)))) : 𝔼 → ℝ) := by
      filter_upwards [Lp.coeFn_sub (gk (k + 1)) (restrictLp (hB_sub k) (gk k)),
        Lp.coeFn_zero ℝ 2 (volume.restrict (B (k + 1))),
        hLeft_ae, hRestr_ae.trans hk_ae] with y hy hzero h1y h2y
      rw [hy, hzero]
      simp [h1y, h2y]
    have hRHS_eq : (gk (k + 1) - restrictLp (hB_sub k) (gk k) :
        Lp ℝ 2 (volume.restrict (B (k + 1)))) = 0 := Lp.ext hRHS_ae
    rw [hRHS_eq] at hsubsol
    simpa [G] using hsubsol
  have hG_bound : ∀ k : ℕ, √(scaledNormSq (G k).fst (B (k + 1)) (R (k + 1))) ≤
      C * H * (R k) ^ (2 + α) := by
    intro k
    let f1 : Lp ℝ 2 (volume.restrict (B (k + 1))) := (w (k + 1)).fst
    let f2 : Lp ℝ 2 (volume.restrict (B (k + 1))) :=
      (L2Pair.restrict (hB_sub k) (w k)).fst
    have hGsub := sqrt_scaledNormSq_sub_le (B := B (k + 1)) (R := R (k + 1))
      (hR_pos (k + 1)) f1 f2
    have hGsub' : √(scaledNormSq (G k).fst (B (k + 1)) (R (k + 1))) ≤
        √(scaledNormSq (f1 : 𝔼 → ℝ) (B (k + 1)) (R (k + 1))) +
          √(scaledNormSq (f2 : 𝔼 → ℝ) (B (k + 1)) (R (k + 1))) := by
      simpa [G, f1, f2, L2Pair.restrict_fst] using hGsub
    have hf1_bound : √(scaledNormSq (f1 : 𝔼 → ℝ) (B (k + 1)) (R (k + 1))) ≤
        (4 / c.lam) * H * (R k) ^ (2 + α) := by
      have hfb := hw_bound_raw (k + 1)
      have hle : R (k + 1) ^ (2 + α) ≤ R k ^ (2 + α) := by
        apply Real.rpow_le_rpow (le_of_lt (hR_pos (k + 1))) (hR_succ_le k)
        linarith
      have hHle : H * R (k + 1) ^ (2 + α) ≤ H * R k ^ (2 + α) :=
        mul_le_mul_of_nonneg_left hle hH
      have hcoef : 0 ≤ 4 / c.lam := by
        have hl := c.lam_pos
        positivity
      calc √(scaledNormSq (f1 : 𝔼 → ℝ) (B (k + 1)) (R (k + 1)))
          ≤ (4 / c.lam) * H * R (k + 1) ^ (2 + α) := hfb
        _ ≤ (4 / c.lam) * H * R k ^ (2 + α) := by
            have := mul_le_mul_of_nonneg_left hHle hcoef
            calc (4 / c.lam) * H * R (k + 1) ^ (2 + α)
                = (4 / c.lam) * (H * R (k + 1) ^ (2 + α)) := by ring
              _ ≤ (4 / c.lam) * (H * R k ^ (2 + α)) :=
                  mul_le_mul_of_nonneg_left hHle hcoef
              _ = (4 / c.lam) * H * R k ^ (2 + α) := by ring
    have hf2_bound : √(scaledNormSq (f2 : 𝔼 → ℝ) (B (k + 1)) (R (k + 1))) ≤
        √((2 : ℝ) ^ d) * ((4 / c.lam) * H * R k ^ (2 + α)) := by
      have hrestrict := sqrt_scaledNormSq_restrict_le (B := B k) (Cset := B (k + 1))
        (Rbig := R k) (Rsmall := R (k + 1)) (hB_sub k) (hR_pos k) (hR_pos (k + 1))
        (hR_eq k) (w k).fst
      have hrestrict' : √(scaledNormSq (f2 : 𝔼 → ℝ) (B (k + 1)) (R (k + 1))) ≤
          √((2 : ℝ) ^ d) * √(scaledNormSq ((w k).fst : 𝔼 → ℝ) (B k) (R k)) := by
        simpa [f2, L2Pair.restrict_fst] using hrestrict
      have hsqrt_nonneg : 0 ≤ √((2 : ℝ) ^ d) := Real.sqrt_nonneg _
      calc √(scaledNormSq (f2 : 𝔼 → ℝ) (B (k + 1)) (R (k + 1)))
          ≤ √((2 : ℝ) ^ d) * √(scaledNormSq ((w k).fst : 𝔼 → ℝ) (B k) (R k)) := hrestrict'
        _ ≤ √((2 : ℝ) ^ d) * ((4 / c.lam) * H * R k ^ (2 + α)) :=
            mul_le_mul_of_nonneg_left (hw_bound_raw k) hsqrt_nonneg
    have hsum : √(scaledNormSq (G k).fst (B (k + 1)) (R (k + 1))) ≤
        (4 / c.lam) * H * (R k) ^ (2 + α) +
          √((2 : ℝ) ^ d) * ((4 / c.lam) * H * R k ^ (2 + α)) :=
      hGsub'.trans (add_le_add hf1_bound hf2_bound)
    have hsum2 : (4 / c.lam) * H * (R k) ^ (2 + α) +
        √((2 : ℝ) ^ d) * ((4 / c.lam) * H * R k ^ (2 + α)) =
        C * H * (R k) ^ (2 + α) := by
      dsimp [C]
      ring
    rwa [hsum2] at hsum
  have hw0r_ae : (wk0r.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball x r)] ((w 0).fst : 𝔼 → ℝ) := by
    simpa [wk0r, L2Pair.restrict_fst] using restrictLp_ae hBr0_inv ((w 0).fst)
  have hh0_ae : (h0.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball x r)]
      (fun y => (u.fst : 𝔼 → ℝ) y - (wk0r.fst : 𝔼 → ℝ) y) := by
    have h := Lp.coeFn_sub (u.fst) (wk0r.fst)
    filter_upwards [h] with y hy
    simpa [h0, WithLp.sub_fst, Pi.sub_apply] using hy
  have hBase0 : ∀ᵐ y ∂volume.restrict (Metric.ball x r),
      (u.fst : 𝔼 → ℝ) y = (w 0).fst y + h0.fst y := by
    filter_upwards [hh0_ae, hw0r_ae] with y hh hw
    rw [hh, hw]
    ring
  have hball0_sub : Metric.ball x (r / (2 : ℝ) ^ 0) ⊆ Metric.ball x r := by
    apply Metric.ball_subset_ball
    simp
  have hBase : ∀ᵐ y ∂volume.restrict (ball x (r / 2 ^ 0)),
      (u.fst : 𝔼 → ℝ) y = (w 0).fst y + h0.fst y -
        ∑ k ∈ Finset.range 0, (G k).fst y := by
    have h := ae_restrict_of_ae_restrict_of_subset hball0_sub hBase0
    simpa [Finset.sum_range_zero] using h
  have hIdentity : ∀ m : ℕ, ∀ᵐ y ∂volume.restrict (ball x (r / 2 ^ m)),
      (u.fst : 𝔼 → ℝ) y = (w m).fst y + h0.fst y -
        ∑ k ∈ Finset.range m, (G k).fst y := by
    intro m
    induction m with
    | zero => exact hBase
    | succ m ih =>
        have ih' := ae_restrict_of_ae_restrict_of_subset (hB_sub m) ih
        have hwm_ae : ∀ᵐ y ∂volume.restrict (B (m + 1)),
            (w m).fst y = (w (m + 1)).fst y - (G m).fst y := by
          filter_upwards [Lp.coeFn_sub (w (m + 1)).fst (restrictLp (hB_sub m) (w m).fst),
            restrictLp_ae (hB_sub m) (w m).fst] with y hy hrestr
          have hGval : (G m).fst y =
              (w (m + 1)).fst y - (restrictLp (hB_sub m) (w m).fst) y := by
            simpa [G, L2Pair.restrict_fst] using hy
          linarith
        filter_upwards [ih', hwm_ae] with y hIH hwm
        rw [Finset.sum_range_succ]
        linarith
  refine ⟨h0, w, G, h0_sol, h0_norm, ?_, ?_, hIdentity⟩
  · intro k
    exact ⟨hG_sol k, hG_bound k⟩
  · intro k
    exact ⟨⟨gk k, restrictLp_ae (hBr k) g, hwk_sol k⟩, hw_bound k⟩

end ConicalKahler.Sobolev
