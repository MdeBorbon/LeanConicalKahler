module

public import ConicalKahler.Schauder.VertexAt
public import ConicalKahler.Schauder.FlattenTransport
public import ConicalKahler.Schauder.Regularity
public import ConicalKahler.Schauder.ExplicitH2Bounds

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

/-- **Open.** Far from the singular set of the factor `b`. Rotate so that `p.cone b > 0`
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
  sorry

/-- **Open.** Near the singular set. Take `b` with `ϱ = ‖p.cone b‖` maximal and the three cases of
`hessianBound_near`. For large `R` let `P` be the expansion of `h` at `vertexOf p` on the ball of
radius `R / 2` (`vertex_expansion` with `μ = 0`), apply `hfar` to `h - P` on `ball p (ϱ / 2)` and
`explicitH2_bounds` to `P`. -/
theorem harmonicBound_near [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {C₀ : ℝ}
    (hfar : ∀ b : κ, ∀ p ∈ regularModel κ ι, ∀ R : ℝ, 0 < R → R ≤ ‖p.cone b‖ / 2 →
      HarmonicBoundAt β e C₀ p R) [Nonempty κ] :
    ∃ C : ℝ, ∀ p ∈ regularModel κ ι, ∀ R : ℝ, 0 < R → HarmonicBoundAt β e C p R := by
  sorry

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
