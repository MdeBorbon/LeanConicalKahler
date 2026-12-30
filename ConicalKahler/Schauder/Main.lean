module

public import ConicalKahler.Schauder.Telescope
public import ConicalKahler.Schauder.Regularity
public import ConicalKahler.Schauder.HarmonicHolder
public import ConicalKahler.Schauder.HessianBound
public import ConicalKahler.Schauder.EvalContinuous
public import ConicalKahler.Schauder.SmallRadiiAssembly

/-!
# Theorem 1.1 of de Borbon–Edwards

Small radii are treated in `schauder_small_radii`, the remaining radii with a finite net of balls
(`integral_eval_sq_half_ball`).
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

/-! ### `theorem_1_1` -/

theorem setIntegral_finset_biUnion_le {X Y : Type*} [MeasurableSpace X] {ν : Measure X}
    (T : Finset Y) (S : Y → Set X) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hS : ∀ p ∈ T, MeasurableSet (S p)) (hi : ∀ p ∈ T, IntegrableOn g (S p) ν) :
    ∫ x in ⋃ p ∈ T, S p, g x ∂ν ≤ ∑ p ∈ T, ∫ x in S p, g x ∂ν := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hS' : ∀ p ∈ T, MeasurableSet (S p) := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hi' : ∀ p ∈ T, IntegrableOn g (S p) ν := fun p hp => hi p (Finset.mem_insert_of_mem hp)
    have hU : MeasurableSet (⋃ p ∈ T, S p) := Finset.measurableSet_biUnion T hS'
    have hiU : IntegrableOn g (⋃ p ∈ T, S p) ν := integrableOn_finset_iUnion.mpr hi'
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← union_sdiff_self,
      setIntegral_union disjoint_sdiff_right (hU.diff (hS a (Finset.mem_insert_self a T)))
        (hi a (Finset.mem_insert_self a T)) (hiU.mono_set sdiff_subset)]
    gcongr
    exact (setIntegral_mono_set hiU (Eventually.of_forall hg)
      (Eventually.of_forall sdiff_subset)).trans (ih hS' hi')

/-- `‖F‖²_{L²(ball p R)} ≤ A² |ball p R|` if `|f| ≤ A` on the ball. -/
theorem norm_restrictLp_sq_le [NeZero d] {e : RealConeIndex κ ι ≃ Fin d} {f : RealConeModel κ ι → ℝ}
    {Ω : Set 𝔼} {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {p : RealConeModel κ ι} {R A : ℝ} (hsub : ball (coordIso e p) R ⊆ Ω)
    (hA : ∀ y ∈ ball p R, |f y| ≤ A) :
    ‖restrictLp hsub F‖ ^ 2 ≤ A ^ 2 * (volume (ball (0 : 𝔼) R)).toReal := by
  have hfin : volume (ball (coordIso e p) R) < ⊤ := measure_ball_lt_top
  rw [norm_sq_eq_integral_real]
  have h1 : ∀ᵐ x ∂volume.restrict (ball (coordIso e p) R), (restrictLp hsub F) x ^ 2 ≤ A ^ 2 := by
    filter_upwards [restrictLp_ae hsub F, ae_restrict_of_ae_restrict_of_subset hsub hF,
      ae_restrict_mem isOpen_ball.measurableSet] with x h1 h2 h3
    rw [h1, h2]
    have h4 : (coordIso e).symm x ∈ ball p R := by
      rw [← swarm_preimage_ball_coordIso e, mem_preimage, LinearIsometryEquiv.apply_symm_apply]
      exact h3
    have h5 := hA _ h4
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h5 2
  calc ∫ x in ball (coordIso e p) R, (restrictLp hsub F) x ^ 2
      ≤ ∫ _x in ball (coordIso e p) R, A ^ 2 := by
        refine integral_mono_ae (Lp.memLp _).integrable_sq ?_ h1
        exact integrableOn_const hfin.ne
    _ = A ^ 2 * (volume (ball (0 : 𝔼) R)).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real,
          Measure.addHaar_ball_center]

/-- **The covering step:** `D U` is bounded in `L²` on the cone ball `B(x, 1/2)`. -/
theorem integral_eval_sq_half_ball [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : RealConeModel κ ι → ℝ) (F : Lp ℝ 2 (volume.restrict (ball (0 : 𝔼) 2)))
      (u : L2Pair volume (ball (0 : 𝔼) 2)) (U : RealConeModel κ ι → ℝ),
      (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 2)] (fun x => f ((coordIso e).symm x)) →
      (coneCoeff β e).IsWeakSolution (-F) u → IsRep e u U →
      ∀ x ∈ ball (0 : RealConeModel κ ι) 1, ∀ A : ℝ,
        (∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 → |f y| ≤ A) →
        ∀ D : D2Op β ι,
          IntegrableOn (fun y => D.eval U y ^ 2)
            (ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) (1 / 2)) ∧
          ∫ y in ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) (1 / 2),
            D.eval U y ^ 2 ≤ C * (A ^ 2 + ‖u.fst‖ ^ 2) := by
  classical
  obtain ⟨C₀, c, hc, hC₀⟩ := hessian_bound hd β hβ e
  -- a fixed finite net
  set R : ℝ := 1 / 4 with hR
  set s : ℝ := min c 1 * R with hs
  have hs0 : 0 < s := by positivity
  have hsR : s ≤ R := by
    rw [hs]
    calc min c 1 * R ≤ 1 * R := by gcongr; exact min_le_right _ _
      _ = R := one_mul R
  have hsc : s ≤ c * R := by
    rw [hs]
    gcongr
    exact min_le_left _ _
  obtain ⟨t, -, htfin, ht⟩ := (isCompact_closedBall (0 : RealConeModel κ ι) 2).finite_cover_balls hs0
  lift t to Finset (RealConeModel κ ι) using htfin
  set V : ℝ := (volume (ball (0 : 𝔼) R)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨t.card * (|C₀| * (V + R⁻¹ ^ 4)), by positivity, ?_⟩
  intro f F u U hF hu hU x hx A hA D
  have hdle : ∀ p q : RealConeModel κ ι,
      dist (ConeProduct.mk p : ConeProduct β ι) (ConeProduct.mk q) ≤ ‖p - q‖ := fun p q =>
    (ConeProduct.dist_bounds_of_le_one (fun a => (hβ a).le) le_rfl zero_le_one
      (fun a => (β a).pos.le) p q).2
  have h0 : ∀ y : RealConeModel κ ι,
      dist (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι) (ConeProduct.mk y) = ‖y‖ := by
    intro y
    rw [ConeProduct.dist_of_cone_eq_zero (fun a => cone_zero a)]
    simp
  set B : Set (RealConeModel κ ι) :=
    ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) (1 / 2) with hB
  have hx1 : ‖x‖ < 1 := by simpa using hx
  -- the points of the net whose balls meet `B`
  set T : Finset (RealConeModel κ ι) := t.filter fun p => (ball p s ∩ B).Nonempty
  have hT : T ⊆ t := Finset.filter_subset _ _
  have hBT : B ⊆ ⋃ p ∈ T, ball p s := by
    intro y hy
    have hy1 : dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 / 2 := by
      rw [dist_comm]
      exact hy
    have hy2 : y ∈ closedBall (0 : RealConeModel κ ι) 2 := by
      rw [mem_closedBall_zero_iff, ← h0 y]
      have := dist_triangle (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)
        (ConeProduct.mk x) (ConeProduct.mk y)
      rw [h0 x] at this
      linarith
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp (ht hy2)
    refine mem_iUnion₂.mpr ⟨p, ?_, hyp⟩
    exact Finset.mem_filter.mpr ⟨hp, y, hyp, hy⟩
  -- the estimate on one ball
  have hone : ∀ p ∈ T, IntegrableOn (fun y => D.eval U y ^ 2) (ball p s) ∧
      ∫ y in ball p s, D.eval U y ^ 2 ≤ |C₀| * (V + R⁻¹ ^ 4) * (A ^ 2 + ‖u.fst‖ ^ 2) := by
    intro p hp
    obtain ⟨-, z, hzp, hzB⟩ := Finset.mem_filter.mp hp
    have hz1 : dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk z) < 1 / 2 := by
      rw [dist_comm]
      exact hzB
    have hball : ∀ y ∈ ball p R,
        dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 := by
      intro y hy
      have h1 := dist_triangle (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk z)
        (ConeProduct.mk y)
      have h2 := dist_triangle (ConeProduct.mk z : ConeProduct β ι) (ConeProduct.mk p)
        (ConeProduct.mk y)
      have h3 := hdle z p
      have h4 := hdle p y
      rw [mem_ball, dist_eq_norm] at hzp hy
      rw [norm_sub_rev] at hy
      rw [hR] at hy hsR
      linarith
    have hsub2 : ball p R ⊆ ball (0 : RealConeModel κ ι) 2 := by
      intro y hy
      rw [mem_ball_zero_iff, ← h0 y]
      have := dist_triangle (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)
        (ConeProduct.mk x) (ConeProduct.mk y)
      rw [h0 x] at this
      linarith [hball y hy]
    have hsubE : ball (coordIso e p) R ⊆ ball (0 : 𝔼) 2 := by
      rw [← map_zero (coordIso e), ← (coordIso e).image_ball, ← (coordIso e).image_ball]
      exact image_mono hsub2
    obtain ⟨hi, hb⟩ := hC₀ p R (restrictLp hsubE (-F)) (L2Pair.restrict hsubE u) U (by norm_num)
      (hu.restrict hsubE) (swarm_IsRep_restrict hsubE hU) D
    have hsb : ball p s ⊆ ball p (c * R) := ball_subset_ball hsc
    refine ⟨hi.mono_set hsb, (setIntegral_mono_set hi (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hsb)).trans (hb.trans ?_)⟩
    have hF' : ‖restrictLp hsubE (-F)‖ ^ 2 ≤ A ^ 2 * V := by
      rw [map_neg, norm_neg]
      exact norm_restrictLp_sq_le hF hsubE fun y hy => hA y (hball y hy)
    have hu' : ‖(L2Pair.restrict hsubE u).fst‖ ^ 2 ≤ ‖u.fst‖ ^ 2 := by
      rw [L2Pair.restrict_fst]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_restrictLp_le hsubE u.fst) 2
    have hA2 : 0 ≤ A ^ 2 := sq_nonneg _
    have hu2 : 0 ≤ ‖u.fst‖ ^ 2 := sq_nonneg _
    have hRi : 0 ≤ R⁻¹ ^ 4 := by positivity
    calc C₀ * (‖restrictLp hsubE (-F)‖ ^ 2 + R⁻¹ ^ 4 * ‖(L2Pair.restrict hsubE u).fst‖ ^ 2)
        ≤ |C₀| * (‖restrictLp hsubE (-F)‖ ^ 2 + R⁻¹ ^ 4 * ‖(L2Pair.restrict hsubE u).fst‖ ^ 2) := by
          gcongr
          exact le_abs_self _
      _ ≤ |C₀| * (A ^ 2 * V + R⁻¹ ^ 4 * ‖u.fst‖ ^ 2) := by gcongr
      _ ≤ |C₀| * (V + R⁻¹ ^ 4) * (A ^ 2 + ‖u.fst‖ ^ 2) := by
          rw [mul_assoc]
          gcongr
          nlinarith [mul_nonneg hV0 hu2, mul_nonneg hRi hA2]
  -- sum over the net
  have hiU : IntegrableOn (fun y => D.eval U y ^ 2) (⋃ p ∈ T, ball p s) :=
    (integrableOn_finset_iUnion).mpr fun p hp => (hone p hp).1
  refine ⟨hiU.mono_set hBT, ?_⟩
  calc ∫ y in B, D.eval U y ^ 2 ≤ ∫ y in ⋃ p ∈ T, ball p s, D.eval U y ^ 2 :=
        setIntegral_mono_set hiU (Eventually.of_forall fun y => sq_nonneg _)
          (Eventually.of_forall hBT)
    _ ≤ ∑ p ∈ T, ∫ y in ball p s, D.eval U y ^ 2 :=
        setIntegral_finset_biUnion_le T _ (fun y => sq_nonneg _)
          (fun p _ => isOpen_ball.measurableSet) fun p hp => (hone p hp).1
    _ ≤ ∑ _p ∈ T, |C₀| * (V + R⁻¹ ^ 4) * (A ^ 2 + ‖u.fst‖ ^ 2) :=
        Finset.sum_le_sum fun p hp => (hone p hp).2
    _ = T.card * (|C₀| * (V + R⁻¹ ^ 4) * (A ^ 2 + ‖u.fst‖ ^ 2)) := by simp
    _ ≤ t.card * (|C₀| * (V + R⁻¹ ^ 4) * (A ^ 2 + ‖u.fst‖ ^ 2)) := by
        gcongr
    _ = t.card * (|C₀| * (V + R⁻¹ ^ 4)) * (A ^ 2 + ‖u.fst‖ ^ 2) := by ring

/-- Small Euclidean balls. Let `q` be a `quadFn` with `Δ q = 1` and `û = u - f(x) q`, so
`-Δ û = f(x) - f`. Apply `telescope` to `û` on `ball x 1`, `harmonic_holder` to `h₀` and `G k`, and
`hessian_bound` to `w m`; then `τ = D (f(x) q) + τ(h₀) - ∑_k τ_k`. See item 11 of the plan. -/
theorem schauder_small_radii [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (hα0 : 0 < α) (hαμ : α < μ) :
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧
      ∀ (f : RealConeModel κ ι → ℝ) (F : Lp ℝ 2 (volume.restrict (ball (0 : 𝔼) 2)))
      (u : L2Pair volume (ball (0 : 𝔼) 2)) (U : RealConeModel κ ι → ℝ),
      (∃ H₀ : ℝ, ∀ y ∈ ball (0 : RealConeModel κ ι) 2, ∀ z ∈ ball (0 : RealConeModel κ ι) 2,
        |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk z) ^ α) →
      (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 2)] (fun x => f ((coordIso e).symm x)) →
      (coneCoeff β e).IsWeakSolution (-F) u → IsRep e u U →
      ∀ x ∈ ball (0 : RealConeModel κ ι) 1, ∀ H : ℝ, 0 ≤ H →
        (∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
          |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α) →
        ∀ D : D2Op β ι, ∃ τ : ℝ, |τ| ≤ C * (|f x| + H + ‖u.fst‖) ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
            IntegrableOn (fun y => (D.eval U y - τ) ^ 2) (ball x ρ) ∧
            ∫ y in ball x ρ, (D.eval U y - τ) ^ 2 ≤
              (C * (|f x| + H + ‖u.fst‖) * ρ ^ α) ^ 2 * ρ ^ d := by
  exact m9_schauder_small_radii hd β hβ e hμ1 hμ hα0 hαμ

set_option maxHeartbeats 1000000 in
/-- **Theorem 1.1** (de Borbon–Edwards), from the two lemmas above. -/
theorem theorem_1_1 [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (hα0 : 0 < α) (hαμ : α < μ) :
    SchauderEstimate β e α := by
  obtain ⟨C, r₀, hC, hr₀, hsmall⟩ := schauder_small_radii hd β hβ e hμ1 hμ hα0 hαμ
  obtain ⟨C₂, hC₂, hbig⟩ := integral_eval_sq_half_ball hd β hβ e
  have hα1 : α < 1 := hαμ.trans_le hμ1
  set l : ℝ := ConeProduct.lowerConst β with hl
  have hl0 : 0 < l := ConeProduct.lowerConst_pos β
  have hl1 : l ≤ 1 := ConeProduct.lowerConst_le_one β
  set V : ℝ := (volume (ball (0 : RealConeModel κ ι) (1 / 2 / l))).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  -- the constants for small and for large radii
  set K₁ : ℝ := C * (l⁻¹) ^ (1 + d) with hK₁
  set K₂ : ℝ := √((l * min r₀ 1) ^ (d + 2))⁻¹ * √(2 * C₂ + 2 * C ^ 2 * V) with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨C + (K₁ + K₂), ?_⟩
  intro f F u hf hF hu
  obtain ⟨U, hU⟩ : ∃ U, IsRep e u U := by
    obtain ⟨H₀, hH₀⟩ := hf
    refine exists_isRep hd β hβ e isOpen_ball hα0 hα1 (f := fun y => -f y) ?_ ?_ hu
    · rintro y ⟨hy, -⟩
      have hy' : y ∈ ball (0 : RealConeModel κ ι) 2 := by
        rw [← map_zero (coordIso e), swarm_preimage_ball_coordIso] at hy
        exact hy
      obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp isOpen_ball y hy'
      refine ⟨r, hr, |H₀|, fun z hz z' hz' => ?_⟩
      have h1 := hH₀ z (hrb hz) z' (hrb hz')
      have h2 : dist (ConeProduct.mk z : ConeProduct β ι) (ConeProduct.mk z') ≤ ‖z - z'‖ :=
        (ConeProduct.dist_bounds_of_le_one (fun a => (hβ a).le) le_rfl zero_le_one
          (fun a => (β a).pos.le) z z').2
      rw [neg_sub_neg, abs_sub_comm]
      calc |f z - f z'| ≤ H₀ * dist (ConeProduct.mk z : ConeProduct β ι) (ConeProduct.mk z') ^ α := h1
        _ ≤ |H₀| * dist (ConeProduct.mk z : ConeProduct β ι) (ConeProduct.mk z') ^ α := by
            gcongr
            exact le_abs_self _
        _ ≤ |H₀| * ‖z - z'‖ ^ α := by gcongr
    · filter_upwards [Lp.coeFn_neg F, hF] with x h1 h2
      rw [h1, Pi.neg_apply, h2]
  refine ⟨U, hU, ?_⟩
  intro x hx H hH hfx D
  obtain ⟨τ, hτ, hρ⟩ := hsmall f F u U hf hF hu hU x hx H hH hfx D
  set N : ℝ := |f x| + H + ‖u.fst‖ with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨τ, (K₁ + K₂) * N, by positivity, ?_, ?_⟩
  · calc |τ| + (K₁ + K₂) * N ≤ C * N + (K₁ + K₂) * N := by gcongr
      _ = (C + (K₁ + K₂)) * N := by ring
  -- the bound of `f` on the cone ball of radius one
  have hA : ∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
      |f y| ≤ |f x| + H := by
    intro y hy
    have h1 := hfx y hy
    have h2 : dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α ≤ 1 :=
      Real.rpow_le_one dist_nonneg hy.le hα0.le
    have h3 : |f y| ≤ |f x| + |f y - f x| := by
      calc |f y| = |f x + (f y - f x)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith
  obtain ⟨hib, hbb⟩ := hbig f F u U hF hu hU x hx (|f x| + H) hA D
  -- cone balls lie in Euclidean balls
  have hsub : ∀ ρ : ℝ, ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) ρ ⊆
      ball x (ρ / l) := fun ρ =>
    (ConeProduct.ball_subset hl0 (zero_lt_one.trans_le (ConeProduct.one_le_upperConst β))
      ConeProduct.dist_bounds_uniform x ρ).2
  intro ρ hρ0 hρ1
  set B : Set (RealConeModel κ ι) :=
    ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) ρ with hB
  -- it suffices to bound the integral
  suffices h : IntegrableOn (fun y => (D.eval U y - τ) ^ 2) B ∧
      ∫ y in B, (D.eval U y - τ) ^ 2 ≤ ((K₁ + K₂) * N * ρ ^ α) ^ 2 * ρ ^ d by
    refine ⟨h.1, ?_⟩
    have hρd : 0 < ρ ^ d := by positivity
    rw [show (K₁ + K₂) * N * ρ ^ α = √(((K₁ + K₂) * N * ρ ^ α) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_mul_le_iff₀ hρd, mul_comm]
    exact h.2
  have hρα : 0 < ρ ^ α := by positivity
  by_cases hcase : ρ ≤ l * min r₀ 1
  · -- small radii
    have h1 : ρ / l ≤ r₀ := by
      rw [div_le_iff₀ hl0]
      calc ρ ≤ l * min r₀ 1 := hcase
        _ ≤ l * r₀ := by gcongr; exact min_le_left _ _
        _ = r₀ * l := mul_comm _ _
    obtain ⟨hi, hb⟩ := hρ (ρ / l) (by positivity) h1
    refine ⟨hi.mono_set (hsub ρ), (setIntegral_mono_set hi
      (Eventually.of_forall fun y => sq_nonneg _) (Eventually.of_forall (hsub ρ))).trans
      (hb.trans ?_)⟩
    have hli : 1 ≤ l⁻¹ := (one_le_inv₀ hl0).mpr hl1
    have h2 : (ρ / l) ^ α ≤ l⁻¹ * ρ ^ α := by
      rw [div_eq_mul_inv, Real.mul_rpow hρ0.le (by positivity), mul_comm]
      gcongr
      calc (l⁻¹) ^ α ≤ (l⁻¹) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hli hα1.le
        _ = l⁻¹ := Real.rpow_one _
    have h3 : (ρ / l) ^ d = (l⁻¹) ^ d * ρ ^ d := by
      rw [div_eq_mul_inv, mul_pow, mul_comm]
    have h4 : (l⁻¹) ^ d ≤ ((l⁻¹) ^ d) ^ 2 := by
      have : 1 ≤ (l⁻¹) ^ d := one_le_pow₀ hli
      nlinarith
    calc (C * N * (ρ / l) ^ α) ^ 2 * (ρ / l) ^ d
        ≤ (C * N * (l⁻¹ * ρ ^ α)) ^ 2 * (((l⁻¹) ^ d) ^ 2 * ρ ^ d) := by
          rw [h3]
          gcongr
      _ = (K₁ * N * ρ ^ α) ^ 2 * ρ ^ d := by
          rw [hK₁, pow_add, pow_one]
          ring
      _ ≤ ((K₁ + K₂) * N * ρ ^ α) ^ 2 * ρ ^ d := by
          gcongr
          linarith
  · -- large radii
    rw [not_le] at hcase
    set ρ₁ : ℝ := l * min r₀ 1 with hρ₁
    have hρ₁0 : 0 < ρ₁ := by positivity
    have hρ₁1 : ρ₁ ≤ 1 := by
      calc ρ₁ ≤ 1 * 1 := by
            rw [hρ₁]
            gcongr
            exact min_le_right _ _
        _ = 1 := one_mul 1
    set B₂ : Set (RealConeModel κ ι) :=
      ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) (1 / 2) with hB₂
    have hBB : B ⊆ B₂ := preimage_mono (ball_subset_ball hρ1)
    have hfin : volume (ball x (1 / 2 / l)) < ⊤ := measure_ball_lt_top
    have hfin₂ : volume B₂ < ⊤ := (measure_mono (hsub (1 / 2))).trans_lt hfin
    have hV₂ : (volume B₂).toReal ≤ V := by
      rw [hV, ← Measure.addHaar_ball_center volume x]
      exact ENNReal.toReal_mono hfin.ne (measure_mono (hsub (1 / 2)))
    -- `D U` is measurable on `B₂`
    have hB₂2 : B₂ ⊆ ball (0 : RealConeModel κ ι) 2 := by
      intro y hy
      have hy1 : dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 / 2 := by
        rw [dist_comm]
        exact hy
      have h1 := dist_triangle (ConeProduct.mk (0 : RealConeModel κ ι) : ConeProduct β ι)
        (ConeProduct.mk x) (ConeProduct.mk y)
      rw [ConeProduct.dist_of_cone_eq_zero (fun a => cone_zero a),
        ConeProduct.dist_of_cone_eq_zero (fun a => cone_zero a), zero_sub, zero_sub, norm_neg,
        norm_neg] at h1
      have hx1 : ‖x‖ < 1 := by simpa using hx
      rw [mem_ball_zero_iff]
      linarith
    have hae : ∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι := by
      rw [show (∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι) ↔
        ∀ᵐ y : RealConeModel κ ι, ∀ a, y.cone a ≠ 0 from Iff.rfl, ae_all_iff]
      exact fun a => ae_cone_ne_zero a
    have hmeas : AEStronglyMeasurable (D.eval U) (volume.restrict B₂) := by
      have hcont : ContinuousOn (D.eval U) (ball (0 : RealConeModel κ ι) 2 ∩ regularModel κ ι) := by
        refine continuousOn_eval D isOpen_ball ?_
        have h1 := hU.contDiffOn
        rw [← map_zero (coordIso e), swarm_preimage_ball_coordIso] at h1
        exact h1
      have h2 := hcont.aestronglyMeasurable (μ := volume)
        (isOpen_ball.inter isOpen_regularModel).measurableSet
      have h3 : volume.restrict (ball (0 : RealConeModel κ ι) 2 ∩ regularModel κ ι) =
          volume.restrict (ball (0 : RealConeModel κ ι) 2) :=
        Measure.restrict_congr_set (inter_ae_eq_left_of_ae_eq_univ
          (eventuallyEqSet_univ.mpr hae))
      rw [h3] at h2
      exact h2.mono_measure (Measure.restrict_mono hB₂2 le_rfl)
    have hconst : IntegrableOn (fun _ : RealConeModel κ ι => 2 * τ ^ 2) B₂ :=
      integrableOn_const hfin₂.ne
    have hdom : IntegrableOn (fun y => 2 * D.eval U y ^ 2 + 2 * τ ^ 2) B₂ :=
      (hib.const_mul 2).add hconst
    have hpt : ∀ y, (D.eval U y - τ) ^ 2 ≤ 2 * D.eval U y ^ 2 + 2 * τ ^ 2 := fun y => by
      nlinarith [sq_nonneg (D.eval U y + τ)]
    have hint : IntegrableOn (fun y => (D.eval U y - τ) ^ 2) B₂ := by
      refine Integrable.mono' hdom ((hmeas.sub aestronglyMeasurable_const).pow 2)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt y
    refine ⟨hint.mono_set hBB, ?_⟩
    have hA0 : 0 ≤ |f x| + H := by positivity
    have hu0 : 0 ≤ ‖u.fst‖ := norm_nonneg _
    have hNsq : (|f x| + H) ^ 2 + ‖u.fst‖ ^ 2 ≤ N ^ 2 := by
      rw [hN]
      nlinarith [mul_nonneg hA0 hu0]
    have hτsq : τ ^ 2 ≤ (C * N) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
    have hstep : ∫ y in B, (D.eval U y - τ) ^ 2 ≤ (2 * C₂ + 2 * C ^ 2 * V) * N ^ 2 := by
      calc ∫ y in B, (D.eval U y - τ) ^ 2 ≤ ∫ y in B₂, (D.eval U y - τ) ^ 2 :=
            setIntegral_mono_set hint (Eventually.of_forall fun y => sq_nonneg _)
              (Eventually.of_forall hBB)
        _ ≤ ∫ y in B₂, (2 * D.eval U y ^ 2 + 2 * τ ^ 2) :=
            integral_mono hint hdom hpt
        _ = 2 * (∫ y in B₂, D.eval U y ^ 2) + (volume B₂).toReal * (2 * τ ^ 2) := by
            rw [integral_add (hib.const_mul 2) hconst, integral_const_mul, setIntegral_const,
              smul_eq_mul, Measure.real]
        _ ≤ 2 * (C₂ * ((|f x| + H) ^ 2 + ‖u.fst‖ ^ 2)) + V * (2 * (C * N) ^ 2) := by gcongr
        _ ≤ 2 * (C₂ * N ^ 2) + V * (2 * (C * N) ^ 2) := by gcongr
        _ = (2 * C₂ + 2 * C ^ 2 * V) * N ^ 2 := by ring
    refine hstep.trans ?_
    have hS0 : 0 ≤ 2 * C₂ + 2 * C ^ 2 * V := by positivity
    have hK₂sq : K₂ ^ 2 = (ρ₁ ^ (d + 2))⁻¹ * (2 * C₂ + 2 * C ^ 2 * V) := by
      rw [hK₂, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hS0]
    have hpow : ρ₁ ^ (d + 2) ≤ (ρ ^ α) ^ 2 * ρ ^ d := by
      have h1 : ρ₁ ≤ ρ ^ α := by
        calc ρ₁ = ρ₁ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ρ₁ ^ α := Real.rpow_le_rpow_of_exponent_ge hρ₁0 hρ₁1 hα1.le
          _ ≤ ρ ^ α := Real.rpow_le_rpow hρ₁0.le hcase.le hα0.le
      calc ρ₁ ^ (d + 2) = ρ₁ ^ 2 * ρ₁ ^ d := by ring
        _ ≤ (ρ ^ α) ^ 2 * ρ ^ d := by gcongr
    calc (2 * C₂ + 2 * C ^ 2 * V) * N ^ 2
        = K₂ ^ 2 * N ^ 2 * ρ₁ ^ (d + 2) := by
          rw [hK₂sq]
          field_simp
      _ ≤ K₂ ^ 2 * N ^ 2 * ((ρ ^ α) ^ 2 * ρ ^ d) := by gcongr
      _ = (K₂ * N * ρ ^ α) ^ 2 * ρ ^ d := by ring
      _ ≤ ((K₁ + K₂) * N * ρ ^ α) ^ 2 * ρ ^ d := by
          gcongr
          linarith

end ConicalKahler.Sobolev
