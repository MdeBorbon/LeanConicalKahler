module

public import ConicalKahler.Schauder.Regularity
public import ConicalKahler.Schauder.HarmonicBound
public import ConicalKahler.Schauder.ProductBochner

/-!
# The `L²` bound for the second derivatives

`hessian_bound`, uniform in the centre of the ball. It replaces Prop. 2.5 of the paper. The induction
on the number of cone factors, and the case near the singular set (`hessianBound_near`), are proved.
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

/-! ### `hessian_bound` -/

/-- The estimate of `hessian_bound` at the centre `p` of a ball of radius `R`. -/
def HessianBoundAt (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (C c : ℝ)
    (p : RealConeModel κ ι) (R : ℝ) : Prop :=
  ∀ (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
    (v : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
    (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
    IntegrableOn (fun y => D.eval U y ^ 2) (ball p (c * R)) ∧
    ∫ y in ball p (c * R), D.eval U y ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)

/-- **Open.** Vertex points, right-hand side smooth and zero near the singular set.

Let `η` be a smooth function of `‖y - p‖ ^ 2 / R ^ 2`, equal to `1` on `ball p (R / 4)` and supported
in `ball p (R / 2)`. Apply `product_bochner` to `η U`: it is `C³` by `IsRep.contDiffOn_three`, and its
derivatives are bounded near the singular set by `harmonic_bound` on balls of a fixed radius.
`exists_caccioppoli_ball_scaled` bounds the gradient term of `Δ (η U)`. -/
theorem hessianBound_vertex_smooth [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, ∀ (p : RealConeModel κ ι) (R ε : ℝ) (f : RealConeModel κ ι → ℝ)
      (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
      (v : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
      (∀ a, p.cone a = 0) → 0 < R → 0 < ε → ContDiff ℝ ∞ f →
      (∀ y, (∃ a, ‖y.cone a‖ < ε) → f y = 0) →
      (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (coordIso e p) R)] (fun x => f ((coordIso e).symm x)) →
      (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) (ball p (R / 4)) ∧
      ∫ y in ball p (R / 4), D.eval U y ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
  sorry

/-- **Open.** Vertex points, any `F ∈ L²`. Take test functions `f_j` on the regular part of the ball
with `f_j → F` in `L²`, solve `-Δ z_j = F - f_j` with `z_j ∈ H01`, and apply
`hessianBound_vertex_smooth` to `v - z_j`. Pass to the limit in `∫ (D U) φ = ∫ U (D* φ)` for test
functions `φ` on the regular part; `D U` is continuous there (`continuousOn_eval`). -/
theorem hessianBound_vertex [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, ∀ (p : RealConeModel κ ι) (R : ℝ), (∀ a, p.cone a = 0) → 0 < R →
      HessianBoundAt β e C (1 / 4) p R := by
  sorry

/-- **Open.** Far from the singular set of the factor `b`: flatten as in `harmonicBound_far`. The
first-order terms of `eval_flatten` are bounded by `exists_caccioppoli_ball_scaled`. -/
theorem hessianBound_far [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) (b : κ)
    (IH : ∀ e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d, ∃ C c : ℝ, 0 < c ∧
      ∀ (p : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) (R : ℝ), 0 < R →
        HessianBoundAt (fun a : {a : κ // a ≠ b} => β a.1) e' C c p R) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HessianBoundAt β e C c p R := by
  sorry

/-- The estimate passes to larger balls of comparable size. -/
theorem HessianBoundAt.of_subball {β : κ → ConeAngle} {e : RealConeIndex κ ι ≃ Fin d}
    {C C' c c' M : ℝ} {p q : RealConeModel κ ι} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hC : 0 ≤ C) (hM : 1 ≤ M) (hrR : R ≤ M * r) (hsub : ball q r ⊆ ball p R)
    (hsub' : ball p (c' * R) ⊆ ball q (c * r)) (hC' : C * M ^ 4 ≤ C')
    (h : HessianBoundAt β e C c q r) : HessianBoundAt β e C' c' p R := by
  intro F v U hv hU D
  have hsubE : ball (coordIso e q) r ⊆ ball (coordIso e p) R := by
    rw [← (coordIso e).image_ball, ← (coordIso e).image_ball]
    exact image_mono hsub
  obtain ⟨hi, hb⟩ := h _ _ U (hv.restrict hsubE) (swarm_IsRep_restrict hsubE hU) D
  refine ⟨hi.mono_set hsub', ?_⟩
  have h1 : ∫ y in ball p (c' * R), D.eval U y ^ 2 ≤ ∫ y in ball q (c * r), D.eval U y ^ 2 :=
    setIntegral_mono_set hi (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hsub')
  have hF : ‖restrictLp hsubE F‖ ^ 2 ≤ ‖F‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_restrictLp_le hsubE F) 2
  have hv' : ‖(L2Pair.restrict hsubE v).fst‖ ^ 2 ≤ ‖v.fst‖ ^ 2 := by
    rw [L2Pair.restrict_fst]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_restrictLp_le hsubE v.fst) 2
  have hrinv : r⁻¹ ^ 4 ≤ M ^ 4 * R⁻¹ ^ 4 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (inv_pos.mpr hr).le ?_ 4
    rw [← div_eq_mul_inv, le_div_iff₀ hR, inv_mul_le_iff₀ hr]
    linarith
  have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  have hFn : 0 ≤ ‖F‖ ^ 2 := sq_nonneg _
  have hvn : 0 ≤ ‖v.fst‖ ^ 2 := sq_nonneg _
  have hRn : 0 ≤ R⁻¹ ^ 4 := by positivity
  calc ∫ y in ball p (c' * R), D.eval U y ^ 2
      ≤ C * (‖restrictLp hsubE F‖ ^ 2 + r⁻¹ ^ 4 * ‖(L2Pair.restrict hsubE v).fst‖ ^ 2) :=
        h1.trans hb
    _ ≤ C * (‖F‖ ^ 2 + (M ^ 4 * R⁻¹ ^ 4) * ‖v.fst‖ ^ 2) := by gcongr
    _ ≤ C * (M ^ 4 * ‖F‖ ^ 2 + (M ^ 4 * R⁻¹ ^ 4) * ‖v.fst‖ ^ 2) := by
        gcongr
        nlinarith
    _ = C * M ^ 4 * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by ring
    _ ≤ C' * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by gcongr

/-- Near the singular set: use the vertex point `p₀`. -/
theorem hessianBound_near [NeZero d] (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {Cv C₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hv : ∀ (p : RealConeModel κ ι) (R : ℝ), (∀ a, p.cone a = 0) → 0 < R →
      HessianBoundAt β e Cv (1 / 4) p R)
    (hfar : ∀ (b : κ) (p : RealConeModel κ ι) (R : ℝ), 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HessianBoundAt β e C₀ c₀ p R) [Nonempty κ] :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R →
      HessianBoundAt β e C c p R := by
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hmono : ∀ {C C' c c' : ℝ} {p : RealConeModel κ ι} {R : ℝ}, 0 < R → C ≤ C' → c' ≤ c →
      HessianBoundAt β e C c p R → HessianBoundAt β e C' c' p R := by
    intro C C' c c' p R hR hC hc h F v U hv hU D
    obtain ⟨hi, hb⟩ := h F v U hv hU D
    have hs : ball p (c' * R) ⊆ ball p (c * R) := ball_subset_ball (by gcongr)
    refine ⟨hi.mono_set hs, (setIntegral_mono_set hi (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hs)).trans (hb.trans ?_)⟩
    have : 0 ≤ ‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 := by positivity
    gcongr
  -- constants
  set A : ℝ := |Cv| + |C₀| with hA
  have hA0 : 0 ≤ A := by positivity
  set M : ℝ := 32 * n with hM
  have hM1 : 1 ≤ M := by linarith
  refine ⟨A * M ^ 4, min (1 / 32) (c₀ / M), by positivity, fun p R hR => ?_⟩
  set c : ℝ := min (1 / 32) (c₀ / M) with hc
  have hc1 : c ≤ 1 / 32 := min_le_left _ _
  have hc2 : c * M ≤ c₀ := by
    have := min_le_right (1 / 32) (c₀ / M)
    rwa [← hc, le_div_iff₀ (by linarith)] at this
  have hcpos : 0 < c := by positivity
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun a => ‖p.cone a‖)
    Finset.univ_nonempty
  have hb' : ∀ a, ‖p.cone a‖ ≤ ‖p.cone b‖ := fun a => hb a (Finset.mem_univ a)
  set ϱ : ℝ := ‖p.cone b‖ with hϱ
  have hϱ0 : 0 ≤ ϱ := norm_nonneg _
  by_cases h1 : R ≤ ϱ / 2
  · -- far
    refine HessianBoundAt.of_subball (q := p) (r := R) hR hR (by positivity : 0 ≤ |C₀|) hM1
      (by nlinarith) Subset.rfl (ball_subset_ball ?_ : ball p (c * R) ⊆ ball p (c₀ * R)) ?_
      (hmono hR (le_abs_self _) le_rfl (hfar b p R hR h1))
    · have : c ≤ c₀ := by nlinarith
      gcongr
    · gcongr
      rw [hA]
      linarith [abs_nonneg Cv]
  · rw [not_le] at h1
    by_cases h2 : R ≤ 16 * n * ϱ
    · -- intermediate
      have hϱpos : 0 < ϱ := by
        rcases hϱ0.eq_or_lt with h | h
        · rw [← h] at h2
          linarith
        · exact h
      refine HessianBoundAt.of_subball (q := p) (r := ϱ / 2) (by linarith) hR
        (by positivity : 0 ≤ |C₀|) hM1 (by rw [hM]; linarith) (ball_subset_ball h1.le)
        (ball_subset_ball ?_ : ball p (c * R) ⊆ ball p (c₀ * (ϱ / 2))) ?_
        (hmono (by linarith) (le_abs_self _) le_rfl (hfar b p (ϱ / 2) (by linarith) le_rfl))
      · calc c * R ≤ c * (16 * n * ϱ) := by gcongr
          _ = c * M * (ϱ / 2) := by rw [hM]; ring
          _ ≤ c₀ * (ϱ / 2) := by gcongr
      · gcongr
        rw [hA]
        linarith [abs_nonneg Cv]
    · -- near
      rw [not_le] at h2
      have hd0 : ‖p - vertexOf p‖ ≤ R / 16 := by
        have := norm_sub_vertexOf_le hϱ0 hb'
        rw [← hn] at this
        linarith
      refine HessianBoundAt.of_subball (q := vertexOf p) (r := R / 2) (by linarith) hR
        (by positivity : 0 ≤ |Cv|) hM1 (by nlinarith) ?_ ?_ ?_
        (hmono (by linarith) (le_abs_self _) le_rfl
          (hv (vertexOf p) (R / 2) (fun a => by simp [vertexOf]) (by linarith)))
      · refine ball_subset_ball' ?_
        rw [dist_comm, dist_eq_norm]
        linarith
      · refine ball_subset_ball' ?_
        rw [dist_eq_norm]
        nlinarith
      · gcongr
        rw [hA]
        linarith [abs_nonneg C₀]

theorem hessianBound_all [NeZero d] (hd : 2 ≤ d) (n : ℕ) :
    ∀ {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι],
      Fintype.card κ = n → ∀ (β : κ → ConeAngle), (∀ a, (β a).beta < 1) →
      ∀ (e : RealConeIndex κ ι ≃ Fin d), ∃ C c : ℝ, 0 < c ∧
        ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R → HessianBoundAt β e C c p R := by
  induction n with
  | zero =>
    intro κ ι _ _ _ _ hn β hβ e
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hn
    obtain ⟨C, hC⟩ := hessianBound_vertex hd β hβ e
    exact ⟨C, 1 / 4, by norm_num, fun p R hR => hC p R (fun a => isEmptyElim a) hR⟩
  | succ n ih =>
    intro κ ι _ _ _ _ hn β hβ e
    have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    have hfar : ∀ b : κ, ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R →
        R ≤ ‖p.cone b‖ / 2 → HessianBoundAt β e C c p R := by
      intro b
      have hc : Fintype.card {a : κ // a ≠ b} = n := by
        rw [swarm_card_cone_ne, hn, Nat.add_sub_cancel]
      exact hessianBound_far hd β hβ e b fun e' =>
        ih (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2) hc (fun a => β a.1) (fun a => hβ a.1) e'
    choose C c hc hC using hfar
    obtain ⟨b₀, -, hb₀⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
    obtain ⟨Cv, hCv⟩ := hessianBound_vertex hd β hβ e
    refine hessianBound_near β e (C₀ := ∑ b, |C b|) (hc b₀) hCv fun b p R hR hRb => ?_
    intro F v U hv hU D
    obtain ⟨hi, hbd⟩ := hC b p R hR hRb F v U hv hU D
    have hs : ball p (c b₀ * R) ⊆ ball p (c b * R) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right (hb₀ b (Finset.mem_univ b)) hR.le)
    refine ⟨hi.mono_set hs, (setIntegral_mono_set hi (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hs)).trans (hbd.trans ?_)⟩
    have h0 : 0 ≤ ‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun b => |C b|) (fun b _ => abs_nonneg _) (Finset.mem_univ b))) h0

theorem hessian_bound [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ)
      (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
      (v : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ), 0 < R →
      (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) (ball p (c * R)) ∧
      ∫ y in ball p (c * R), D.eval U y ^ 2 ≤ C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
  obtain ⟨C, c, hc, hC⟩ := hessianBound_all hd _ rfl β hβ e
  exact ⟨C, c, hc, fun p R F v U hR hv hU => hC p R hR F v U hv hU⟩

end ConicalKahler.Sobolev
