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
