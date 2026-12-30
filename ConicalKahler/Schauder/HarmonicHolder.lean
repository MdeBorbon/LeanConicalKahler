module

public import ConicalKahler.Schauder.HarmonicBound

/-!
# Hölder estimates for harmonic functions

The same induction as for `harmonic_bound`.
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

/-! ### `harmonic_holder` -/

/-- The estimates of `harmonic_holder` at the centre `p` of a ball of radius `R`. -/
def HarmonicHolderAt (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (μ C c : ℝ)
    (p : RealConeModel κ ι) (R : ℝ) : Prop :=
  ∀ (h : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
    (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
    (∀ D : D2Op β ι, ∃ τ : ℝ,
      |τ| ≤ C * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
      ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R → |D.eval U y - τ| ≤
        C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R)) ∧
    ∀ i : ι, ∃ τ : ℝ,
      |τ| ≤ C * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
      ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R →
        |fderiv ℝ U y (EuclideanSpace.single (Sum.inr i) 1) - τ| ≤
          C * (‖y - p‖ / R) ^ μ * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R)

/-- **Open.** Far from the singular set of the factor `b`: flatten as in `harmonicBound_far`. The
constant `τ` is the combination of the constants at `flatten β b p` with the coefficients of
`eval_flatten` taken at `p`; these coefficients have Lipschitz constant `C / ‖p.cone b‖`. -/
theorem harmonicHolder_far [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (b : κ)
    (IH : ∀ e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d, ∃ C c : ℝ, 0 < c ∧
      ∀ (p : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) (R : ℝ), 0 < R →
        HarmonicHolderAt (fun a : {a : κ // a ≠ b} => β a.1) e' μ C c p R) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HarmonicHolderAt β e μ C c p R := by
  sorry

/-- **Open.** Near the singular set, with `P` and `w = h - P` as in `harmonicBound_near`, now with the
exponent `μ`. Put `τ = D P + τ_w`, with `τ_w` from `hfar` for `w` on `ball p (ϱ / 2)`, and `τ_w = 0`
if `ϱ = 0`. For `‖y - p‖ < c' ϱ` use `hfar`; for `‖y - p‖ ≥ c' ϱ` use `harmonic_bound` for `w` on
`ball y ‖y - p‖`. -/
theorem harmonicHolder_near [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) {C₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfar : ∀ (b : κ) (p : RealConeModel κ ι) (R : ℝ), 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HarmonicHolderAt β e μ C₀ c₀ p R) [Nonempty κ] :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R →
      HarmonicHolderAt β e μ C c p R := by
  sorry

theorem HarmonicHolderAt.mono {β : κ → ConeAngle} {e : RealConeIndex κ ι ≃ Fin d}
    {μ C C' c c' : ℝ} {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R) (hC : C ≤ C') (hc : c' ≤ c)
    (h : HarmonicHolderAt β e μ C c p R) : HarmonicHolderAt β e μ C' c' p R := by
  intro h' U hh hU
  obtain ⟨h1, h2⟩ := h h' U hh hU
  have hs := Real.sqrt_nonneg (scaledNormSq h'.fst (ball (coordIso e p) R) R)
  have hR' : 0 ≤ R⁻¹ := (inv_pos.mpr hR).le
  have hp : ∀ y : RealConeModel κ ι, 0 ≤ (‖y - p‖ / R) ^ μ := fun y => by positivity
  refine ⟨fun D => ?_, fun i => ?_⟩
  · obtain ⟨τ, hτ, hy⟩ := h1 D
    refine ⟨τ, hτ.trans (by gcongr), fun y hyr hyp => (hy y hyr (hyp.trans_le ?_)).trans ?_⟩
    · gcongr
    · have := hp y
      gcongr
  · obtain ⟨τ, hτ, hy⟩ := h2 i
    refine ⟨τ, hτ.trans (by gcongr), fun y hyr hyp => (hy y hyr (hyp.trans_le ?_)).trans ?_⟩
    · gcongr
    · have := hp y
      gcongr

theorem harmonicHolder_all [NeZero d] (hd : 2 ≤ d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (n : ℕ) :
    ∀ {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι],
      Fintype.card κ = n → ∀ (β : κ → ConeAngle), (∀ a, (β a).beta < 1) →
      (∀ a, μ ≤ holderExponentBound (β a).beta) → ∀ (e : RealConeIndex κ ι ≃ Fin d),
      ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R →
        HarmonicHolderAt β e μ C c p R := by
  induction n with
  | zero =>
    intro κ ι _ _ _ _ hn β hβ hμ e
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hn
    obtain ⟨C, c, hc, hC⟩ := harmonic_holder_empty hd β hβ e hμ0 hμ1 hμ
    exact ⟨C, c, hc, fun p R hR h U hh hU => hC p R h U hR hh hU⟩
  | succ n ih =>
    intro κ ι _ _ _ _ hn β hβ hμ e
    have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    have hfar : ∀ b : κ, ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ), 0 < R →
        R ≤ ‖p.cone b‖ / 2 → HarmonicHolderAt β e μ C c p R := by
      intro b
      have hc : Fintype.card {a : κ // a ≠ b} = n := by
        rw [swarm_card_cone_ne, hn, Nat.add_sub_cancel]
      exact harmonicHolder_far hd β hβ e hμ0 hμ1 hμ b fun e' =>
        ih (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2) hc (fun a => β a.1) (fun a => hβ a.1)
          (fun a => hμ a.1) e'
    choose C c hc hC using hfar
    obtain ⟨b₀, -, hb₀⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
    exact harmonicHolder_near hd β hβ e hμ0 hμ1 hμ (C₀ := ∑ b, |C b|) (hc b₀)
      fun b p R hR hRb => HarmonicHolderAt.mono hR
        ((le_abs_self _).trans (Finset.single_le_sum (f := fun b => |C b|)
          (fun b _ => abs_nonneg _) (Finset.mem_univ b))) (hb₀ b (Finset.mem_univ b))
        (hC b p R hR hRb)

theorem harmonic_holder [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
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
            C * (‖y - p‖ / R) ^ μ * R⁻¹ * √(scaledNormSq h.fst (ball (coordIso e p) R) R) := by
  obtain ⟨C, c, hc, hC⟩ := harmonicHolder_all hd hμ0 hμ1 _ rfl β hβ hμ e
  exact ⟨C, c, hc, fun p R h U hR hh hU => hC p R hR h U hh hU⟩

end ConicalKahler.Sobolev
