module

public import ConicalKahler.Schauder.HolderEstimate
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ENNReal Pointwise
open ConicalKahler
open ConicalKahler.Sobolev.M7Campanato

namespace ConicalKahler.Sobolev.ConeCampanato

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Algebraic helper lemmas -/

/-- `ρ^N * (A ρ^α)^2 = A^2 ρ^{N+2α}`. -/
lemma m2_rho_pow_eq {ρ A α : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ρ ^ N * (A * ρ ^ α) ^ 2 = A ^ 2 * ρ ^ ((N : ℝ) + 2 * α) := by
  have h2 : (ρ ^ α) ^ 2 = ρ ^ (2 * α) := by
    rw [sq, ← Real.rpow_add hρ α α]
    congr 1
    ring
  have h3 : ρ ^ ((N : ℝ) + 2 * α) = ρ ^ N * ρ ^ (2 * α) := by
    rw [Real.rpow_add hρ (N : ℝ) (2 * α), Real.rpow_natCast]
  rw [h3, mul_pow, h2]
  ring

/-- Square-root normalisation: `√((r^N)⁻¹ A² (B r)^{N+2α}) = A √(B^N) B^α r^α`. -/
lemma m2_sqrt_scaled {r B A α : ℝ} (hr : 0 < r) (hB : 0 < B) (hA : 0 ≤ A) (N : ℕ) :
    Real.sqrt ((r ^ N)⁻¹ * (A ^ 2 * (B * r) ^ ((N : ℝ) + 2 * α)))
      = A * Real.sqrt (B ^ N) * B ^ α * r ^ α := by
  have hBr : 0 < B * r := mul_pos hB hr
  have hrN : 0 < r ^ N := pow_pos hr N
  have hpow : (B * r) ^ ((N : ℝ) + 2 * α)
      = (B ^ N * r ^ N) * (B ^ α * r ^ α) ^ 2 := by
    rw [Real.rpow_add hBr (N : ℝ) (2 * α), Real.rpow_natCast, mul_pow]
    congr 1
    rw [Real.mul_rpow hB.le hr.le, mul_pow]
    have hB2 : B ^ (2 * α) = (B ^ α) ^ 2 := by
      rw [sq, ← Real.rpow_add hB α α]; congr 1; ring
    have hr2 : r ^ (2 * α) = (r ^ α) ^ 2 := by
      rw [sq, ← Real.rpow_add hr α α]; congr 1; ring
    rw [hB2, hr2]
  have hsqrtB : Real.sqrt (B ^ N) ^ 2 = B ^ N := Real.sq_sqrt (by positivity)
  have hinside : (r ^ N)⁻¹ * (A ^ 2 * (B * r) ^ ((N : ℝ) + 2 * α))
      = (A * Real.sqrt (B ^ N) * B ^ α * r ^ α) ^ 2 := by
    rw [hpow]
    have hrhs : (A * Real.sqrt (B ^ N) * B ^ α * r ^ α) ^ 2
        = A ^ 2 * (Real.sqrt (B ^ N)) ^ 2 * (B ^ α) ^ 2 * (r ^ α) ^ 2 := by ring
    rw [hrhs, hsqrtB]
    field_simp [hrN.ne']
  rw [hinside, Real.sqrt_sq (by positivity)]

/-- Explicit constant in the Campanato--Morrey bound for a metric comparable with the
Euclidean distance. -/
noncomputable def m2CompConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (α b B : ℝ) : ℝ :=
  32 * m7SmallConst (E := E) α * Real.sqrt (B ^ (Module.finrank ℝ E)) * B ^ α *
    (b⁻¹) ^ α

lemma m2CompConst_nonneg [Nontrivial E] {α b B : ℝ} (hα : 0 < α) (hb : 0 < b)
    (hB : 0 < B) : 0 ≤ m2CompConst E α b B := by
  unfold m2CompConst
  have hsmall := m7SmallConst_nonneg (E := E) hα
  have hBα : 0 ≤ B ^ α := Real.rpow_nonneg hB.le α
  have hbα : 0 ≤ (b⁻¹) ^ α := Real.rpow_nonneg (inv_nonneg.mpr hb.le) α
  have hsq : 0 ≤ Real.sqrt (B ^ Module.finrank ℝ E) := Real.sqrt_nonneg _
  positivity

/-- **Campanato--Morrey for a metric comparable with the Euclidean distance.**

Let `δ` be any two-sided comparable metric on a finite-dimensional real inner-product space
(`b |x-y| ≤ δ(x,y) ≤ B |x-y|`, `b, B > 0`). If `g` has `L²` Campanato decay of exponent `α` on
all `δ`-balls centred in the unit Euclidean ball (radii up to `B/2`), then `g` has a
representative that is `α`-Hölder for `δ` on the unit Euclidean ball, with explicit constant. -/
theorem m2_campanato_holder_of_comparable [Nontrivial E]
    {δ : E → E → ℝ} {b B : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hδlow : ∀ x y, b * dist x y ≤ δ x y)
    (hδup : ∀ x y, δ x y ≤ B * dist x y)
    {g : E → ℝ} {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    (hmeas : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : E) 2)))
    (hdecay : ∀ x ∈ Metric.ball (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ B / 2 →
      ∃ c : ℝ,
        IntegrableOn (fun y => (g y - c) ^ 2) {y | δ x y < r} volume ∧
        Real.sqrt ((r ^ Module.finrank ℝ E)⁻¹ *
          ∫ y in {y | δ x y < r}, (g y - c) ^ 2) ≤ A * r ^ α) :
    ∃ g' : E → ℝ,
      (∀ x ∈ Metric.ball (0 : E) 1, ∀ y ∈ Metric.ball (0 : E) 1,
        |g' x - g' y| ≤ m2CompConst E α b B * A * δ x y ^ α) ∧
      (∀ x ∈ Metric.ball (0 : E) 1, ContinuousAt g x → g' x = g x) ∧
      (∀ x ∈ Metric.ball (0 : E) 1,
        Tendsto (fun n => m7Avg g (Metric.ball x (m7rseq (1 / 2) n)))
          atTop (𝓝 (g' x))) := by
  classical
  set N : ℕ := Module.finrank ℝ E with hN
  set A' : ℝ := A * Real.sqrt (B ^ N) * B ^ α with hA'def
  have hA' : 0 ≤ A' := by rw [hA'def]; positivity
  have hdata : ∀ x ∈ Metric.ball (0 : E) 1, M7BallData g x (1 / 2) A' α := by
    intro x hx
    have hx0 : dist x 0 < 1 := by simpa only [Metric.mem_ball] using hx
    constructor
    · intro r hr hrR
      set ρ : ℝ := B * r with hρ
      have hρpos : 0 < ρ := by rw [hρ]; exact mul_pos hB hr
      have hρle : ρ ≤ B / 2 := by rw [hρ]; nlinarith
      obtain ⟨c, hintδ, _⟩ := hdecay x hx ρ hρpos hρle
      have hsub : Metric.ball x r ⊆ {y | δ x y < ρ} := by
        intro y hy
        rw [Metric.mem_ball] at hy
        show δ x y < ρ
        calc δ x y ≤ B * dist x y := hδup x y
          _ = B * dist y x := by rw [dist_comm x y]
          _ < B * r := mul_lt_mul_of_pos_left hy hB
          _ = ρ := hρ
      have hint := hintδ.mono_set hsub
      have hballsub : Metric.ball x r ⊆ Metric.ball (0 : E) 2 := by
        intro y hy
        rw [Metric.mem_ball] at hy ⊢
        calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
          _ < r + 1 := add_lt_add hy hx0
          _ ≤ 2 := by linarith
      have hmeas' : AEStronglyMeasurable g (volume.restrict (Metric.ball x r)) :=
        hmeas.mono_measure (Measure.restrict_mono hballsub le_rfl)
      have hmeasSub : AEStronglyMeasurable (fun y => g y - c)
          (volume.restrict (Metric.ball x r)) :=
        hmeas'.sub aestronglyMeasurable_const
      have hmemSub : MemLp (fun y => g y - c) 2
          (volume.restrict (Metric.ball x r)) :=
        (memLp_two_iff_integrable_sq hmeasSub).mpr hint
      haveI : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
        isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      have hmemConst : MemLp (fun _ : E => c) 2
          (volume.restrict (Metric.ball x r)) := memLp_const c
      have heq : (fun y => g y - c) + (fun _ : E => c) = g := by
        funext y; simp
      rw [← heq]
      exact hmemSub.add hmemConst
    · intro r hr hrR
      set ρ : ℝ := B * r with hρ
      have hρpos : 0 < ρ := by rw [hρ]; exact mul_pos hB hr
      have hρle : ρ ≤ B / 2 := by rw [hρ]; nlinarith
      obtain ⟨c, hintδ, hsqrt⟩ := hdecay x hx ρ hρpos hρle
      have hsub : Metric.ball x r ⊆ {y | δ x y < ρ} := by
        intro y hy
        rw [Metric.mem_ball] at hy
        show δ x y < ρ
        calc δ x y ≤ B * dist x y := hδup x y
          _ = B * dist y x := by rw [dist_comm x y]
          _ < B * r := mul_lt_mul_of_pos_left hy hB
          _ = ρ := hρ
      have hsqrt' : (ρ ^ N)⁻¹ * ∫ y in {y | δ x y < ρ}, (g y - c) ^ 2
          ≤ (A * ρ ^ α) ^ 2 := (Real.sqrt_le_iff.mp hsqrt).2
      have hρNpos : 0 < ρ ^ N := pow_pos hρpos N
      have hIδ : ∫ y in {y | δ x y < ρ}, (g y - c) ^ 2
          ≤ A ^ 2 * ρ ^ ((N : ℝ) + 2 * α) := by
        have hmul := mul_le_mul_of_nonneg_left hsqrt' hρNpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hρNpos.ne', one_mul] at hmul
        calc ∫ y in {y | δ x y < ρ}, (g y - c) ^ 2
            ≤ ρ ^ N * (A * ρ ^ α) ^ 2 := hmul
          _ = A ^ 2 * ρ ^ ((N : ℝ) + 2 * α) := m2_rho_pow_eq hρpos N
      have hIball : ∫ y in Metric.ball x r, (g y - c) ^ 2
          ≤ ∫ y in {y | δ x y < ρ}, (g y - c) ^ 2 :=
        setIntegral_mono_set hintδ (Eventually.of_forall fun y => sq_nonneg _)
          (Eventually.of_forall hsub)
      have hm7 : m7ScaledNormSq (fun z => g z - c) (Metric.ball x r) r
          ≤ (r ^ N)⁻¹ * ∫ y in {y | δ x y < ρ}, (g y - c) ^ 2 := by
        unfold m7ScaledNormSq
        rw [hN]
        exact mul_le_mul_of_nonneg_left hIball
          (inv_nonneg.mpr (pow_nonneg hr.le (Module.finrank ℝ E)))
      refine ⟨c, ?_⟩
      calc Real.sqrt (m7ScaledNormSq (fun z => g z - c) (Metric.ball x r) r)
          ≤ Real.sqrt ((r ^ N)⁻¹ * ∫ y in {y | δ x y < ρ}, (g y - c) ^ 2) :=
            Real.sqrt_le_sqrt hm7
        _ ≤ Real.sqrt ((r ^ N)⁻¹ * (A ^ 2 * ρ ^ ((N : ℝ) + 2 * α))) := by
            apply Real.sqrt_le_sqrt
            exact mul_le_mul_of_nonneg_left hIδ
              (inv_nonneg.mpr (pow_nonneg hr.le N))
        _ = Real.sqrt ((r ^ N)⁻¹ * (A ^ 2 * (B * r) ^ ((N : ℝ) + 2 * α))) := by
            rw [hρ]
        _ = A' * r ^ α := by
            rw [hA'def]
            exact m2_sqrt_scaled hr hB hA N
  obtain ⟨g', hspec, hhold, hcont⟩ :=
    m7_campanato_holder_unit (E := E) hα hA' hdata
  refine ⟨g', ?_, hcont, hspec⟩
  intro x hx y hy
  have hδnonneg : 0 ≤ δ x y :=
    le_trans (mul_nonneg hb.le dist_nonneg) (hδlow x y)
  have hdist_le : dist x y ≤ b⁻¹ * δ x y := by
    calc dist x y = b⁻¹ * (b * dist x y) := by field_simp [hb.ne']
      _ ≤ b⁻¹ * δ x y := mul_le_mul_of_nonneg_left (hδlow x y)
          (inv_nonneg.mpr hb.le)
  have hpowdist : dist x y ^ α ≤ (b⁻¹) ^ α * δ x y ^ α := by
    calc dist x y ^ α ≤ (b⁻¹ * δ x y) ^ α :=
          Real.rpow_le_rpow dist_nonneg hdist_le hα.le
      _ = (b⁻¹) ^ α * δ x y ^ α :=
          Real.mul_rpow (inv_nonneg.mpr hb.le) hδnonneg
  have hsmall : 0 ≤ 32 * m7SmallConst (E := E) α := by
    have := m7SmallConst_nonneg (E := E) hα
    positivity
  have step := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowdist hA') hsmall
  calc |g' x - g' y|
      ≤ 32 * m7SmallConst (E := E) α * (A' * dist x y ^ α) := hhold x hx y hy
    _ ≤ 32 * m7SmallConst (E := E) α * (A' * ((b⁻¹) ^ α * δ x y ^ α)) := step
    _ = m2CompConst E α b B * A * δ x y ^ α := by
        rw [m2CompConst, hA'def, ← hN]
        ring



/-! ### Cone balls on `ConeProduct` -/

section ConeProduct

variable {κ ι : Type} [Fintype κ] [Fintype ι]

/-- A `ConeProduct` ball is the set where the cone distance to `x` is `< r`. -/
lemma m2_coneProduct_preimage_ball_eq {β : κ → ConeAngle}
    (x : RealConeModel κ ι) (r : ℝ) :
    ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) r
      = {y | dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < r} := by
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_ball]
  rw [dist_comm (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y)]

/-- **Campanato--Morrey for cone balls on an arbitrary product of cones.**

If `g` has `L²` Campanato decay of exponent `α` on every cone ball centred in the unit
Euclidean ball (radii up to `upperConst β / 2`), then `g` has a representative that is
`α`-Hölder for the cone distance on the unit Euclidean ball. -/
theorem m2_coneProduct_campanato_holder [Nontrivial (RealConeModel κ ι)]
    (β : κ → ConeAngle) {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    {g : RealConeModel κ ι → ℝ}
    (hmeas : AEStronglyMeasurable g
      (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 2)))
    (hdecay : ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
      ∀ r : ℝ, 0 < r → r ≤ ConeProduct.upperConst β / 2 →
        ∃ c : ℝ,
          IntegrableOn (fun y => (g y - c) ^ 2)
            (ConeProduct.mk ⁻¹'
              Metric.ball (ConeProduct.mk x : ConeProduct β ι) r) volume ∧
          Real.sqrt ((r ^ Module.finrank ℝ (RealConeModel κ ι))⁻¹ *
            ∫ y in ConeProduct.mk ⁻¹'
              Metric.ball (ConeProduct.mk x : ConeProduct β ι) r,
                (g y - c) ^ 2) ≤ A * r ^ α) :
    ∃ g' : RealConeModel κ ι → ℝ,
      (∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
        ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 1,
        |g' x - g' y| ≤
          m2CompConst (RealConeModel κ ι) α (ConeProduct.lowerConst β)
            (ConeProduct.upperConst β) * A *
            dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α) ∧
      (∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
        ContinuousAt g x → g' x = g x) ∧
      (∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
        Tendsto (fun n => m7Avg g (Metric.ball x (m7rseq (1 / 2) n)))
          atTop (𝓝 (g' x))) := by
  have hb : 0 < ConeProduct.lowerConst β := ConeProduct.lowerConst_pos β
  have hB : 0 < ConeProduct.upperConst β :=
    lt_of_lt_of_le zero_lt_one (ConeProduct.one_le_upperConst β)
  have hδlow : ∀ x y : RealConeModel κ ι,
      ConeProduct.lowerConst β * dist x y ≤
        dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) := by
    intro x y
    rw [dist_eq_norm]
    exact (ConeProduct.dist_bounds_uniform (β := β) x y).1
  have hδup : ∀ x y : RealConeModel κ ι,
      dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ≤
        ConeProduct.upperConst β * dist x y := by
    intro x y
    rw [dist_eq_norm]
    exact (ConeProduct.dist_bounds_uniform (β := β) x y).2
  have hdecay' : ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
      ∀ r : ℝ, 0 < r → r ≤ ConeProduct.upperConst β / 2 →
        ∃ c : ℝ,
          IntegrableOn (fun y => (g y - c) ^ 2)
            {y | dist (ConeProduct.mk x : ConeProduct β ι)
              (ConeProduct.mk y) < r} volume ∧
          Real.sqrt ((r ^ Module.finrank ℝ (RealConeModel κ ι))⁻¹ *
            ∫ y in {y | dist (ConeProduct.mk x : ConeProduct β ι)
              (ConeProduct.mk y) < r},
                (g y - c) ^ 2) ≤ A * r ^ α := by
    intro x hx r hr hrR
    obtain ⟨c, hi, hs⟩ := hdecay x hx r hr hrR
    rw [m2_coneProduct_preimage_ball_eq] at hi hs
    exact ⟨c, hi, hs⟩
  exact m2_campanato_holder_of_comparable (E := RealConeModel κ ι)
    (δ := fun x y => dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y))
    hb hB hδlow hδup hα hA hmeas hdecay'

/-- **Campanato--Morrey for cone balls, all cone angles `β_a ≤ 1`** (the paper's setting).

Here `B = 1`, so the decay hypothesis is required only for cone-ball radii `r ≤ 1/2`, and the
comparison constant is `lowerConst β` from `ConeProduct.dist_bounds_of_le_one`. -/
theorem m2_coneProduct_campanato_holder_le_one [Nontrivial (RealConeModel κ ι)]
    {β : κ → ConeAngle} (hβ1 : ∀ a, (β a).beta ≤ 1)
    {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    {g : RealConeModel κ ι → ℝ}
    (hmeas : AEStronglyMeasurable g
      (volume.restrict (Metric.ball (0 : RealConeModel κ ι) 2)))
    (hdecay : ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
        ∃ c : ℝ,
          IntegrableOn (fun y => (g y - c) ^ 2)
            (ConeProduct.mk ⁻¹'
              Metric.ball (ConeProduct.mk x : ConeProduct β ι) r) volume ∧
          Real.sqrt ((r ^ Module.finrank ℝ (RealConeModel κ ι))⁻¹ *
            ∫ y in ConeProduct.mk ⁻¹'
              Metric.ball (ConeProduct.mk x : ConeProduct β ι) r,
                (g y - c) ^ 2) ≤ A * r ^ α) :
    ∃ g' : RealConeModel κ ι → ℝ,
      (∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
        ∀ y ∈ Metric.ball (0 : RealConeModel κ ι) 1,
        |g' x - g' y| ≤
          m2CompConst (RealConeModel κ ι) α (ConeProduct.lowerConst β) 1 * A *
            dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α) ∧
      (∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
        ContinuousAt g x → g' x = g x) ∧
      (∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
        Tendsto (fun n => m7Avg g (Metric.ball x (m7rseq (1 / 2) n)))
          atTop (𝓝 (g' x))) := by
  have hb : 0 < ConeProduct.lowerConst β := ConeProduct.lowerConst_pos β
  have hb1 : ConeProduct.lowerConst β ≤ 1 := ConeProduct.lowerConst_le_one β
  have hble : ∀ a, ConeProduct.lowerConst β ≤ (β a).beta := by
    intro a
    exact (ConeProduct.lowerConst_le_min β a).trans (min_le_right _ _)
  have hδlow : ∀ x y : RealConeModel κ ι,
      ConeProduct.lowerConst β * dist x y ≤
        dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) := by
    intro x y
    rw [dist_eq_norm]
    exact (ConeProduct.dist_bounds_of_le_one hβ1 hb.le hb1 hble x y).1
  have hδup : ∀ x y : RealConeModel κ ι,
      dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ≤
        1 * dist x y := by
    intro x y
    rw [dist_eq_norm, one_mul]
    exact (ConeProduct.dist_bounds_of_le_one hβ1 hb.le hb1 hble x y).2
  have hdecay' : ∀ x ∈ Metric.ball (0 : RealConeModel κ ι) 1,
      ∀ r : ℝ, 0 < r → r ≤ (1 : ℝ) / 2 →
        ∃ c : ℝ,
          IntegrableOn (fun y => (g y - c) ^ 2)
            {y | dist (ConeProduct.mk x : ConeProduct β ι)
              (ConeProduct.mk y) < r} volume ∧
          Real.sqrt ((r ^ Module.finrank ℝ (RealConeModel κ ι))⁻¹ *
            ∫ y in {y | dist (ConeProduct.mk x : ConeProduct β ι)
              (ConeProduct.mk y) < r},
                (g y - c) ^ 2) ≤ A * r ^ α := by
    intro x hx r hr hrR
    obtain ⟨c, hi, hs⟩ := hdecay x hx r hr hrR
    rw [m2_coneProduct_preimage_ball_eq] at hi hs
    exact ⟨c, hi, hs⟩
  exact m2_campanato_holder_of_comparable (E := RealConeModel κ ι)
    (δ := fun x y => dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y))
    hb one_pos hδlow hδup hα hA hmeas hdecay'

end ConeProduct

/-! ### The single 2D cone -/

/-- **Campanato--Morrey for balls of the single 2D cone** `C(S¹_{2πβ})`, `β ≤ 1`. -/
theorem m2_coneTwo_campanato_holder (β : ConeAngle) (hβ1 : β.beta ≤ 1)
    {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    {g : ℂ → ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : ℂ) 2)))
    (hdecay : ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∃ c : ℝ,
        IntegrableOn (fun y => (g y - c) ^ 2) {y | coneDist β.beta x y < r} volume ∧
        Real.sqrt ((r ^ Module.finrank ℝ ℂ)⁻¹ *
          ∫ y in {y | coneDist β.beta x y < r}, (g y - c) ^ 2) ≤ A * r ^ α) :
    ∃ g' : ℂ → ℝ,
      (∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
        |g' x - g' y| ≤ m2CompConst ℂ α β.beta 1 * A * coneDist β.beta x y ^ α) ∧
      (∀ x ∈ Metric.ball (0 : ℂ) 1, ContinuousAt g x → g' x = g x) ∧
      (∀ x ∈ Metric.ball (0 : ℂ) 1,
        Tendsto (fun n => m7Avg g (Metric.ball x (m7rseq (1 / 2) n)))
          atTop (𝓝 (g' x))) := by
  have hb : 0 < β.beta := β.pos
  have hδlow : ∀ x y : ℂ, β.beta * dist x y ≤ coneDist β.beta x y := by
    intro x y
    rw [dist_eq_norm]
    exact mul_norm_sub_le_coneDist β.pos.le hβ1 x y
  have hδup : ∀ x y : ℂ, coneDist β.beta x y ≤ 1 * dist x y := by
    intro x y
    rw [dist_eq_norm, one_mul]
    exact coneDist_le_norm_sub β.pos.le hβ1 x y
  exact m2_campanato_holder_of_comparable (E := ℂ) (δ := coneDist β.beta)
    hb one_pos hδlow hδup hα hA hmeas hdecay


/-! ### Affine changes of variables and local balls -/

section Affine

/-- Set-integral version of translation invariance of Lebesgue measure:
`∫_{x0 + s} f = ∫_s f(x0 + ·)`. -/
lemma m2_setIntegral_add_left_image (x0 : E) (f : E → ℝ) (s : Set E) :
    ∫ x in (fun y => x0 + y) '' s, f x ∂volume = ∫ y in s, f (x0 + y) ∂volume := by
  let e : E ≃ᵐ E := (Homeomorph.addLeft x0).toMeasurableEquiv
  have he : (e : E → E) = fun y => x0 + y := by
    simp [e, Homeomorph.coe_addLeft]
  have hmap : Measure.map e volume = volume := by
    rw [show Measure.map e volume = Measure.map (fun y => x0 + y) volume by rw [he]]
    exact map_add_left_eq_self volume x0
  have h := setIntegral_map_equiv (μ := volume) e f ((fun y => x0 + y) '' s)
  rw [hmap, he] at h
  have hpre : (fun y : E => x0 + y) ⁻¹' ((fun y => x0 + y) '' s) = s := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨z, hz, hzx⟩
      exact add_left_cancel hzx ▸ hz
    · intro hy
      exact ⟨y, hy, rfl⟩
  rw [hpre] at h
  exact h

/-- **Affine change of variables for set integrals**: `∫_{φ⁻¹ s} f(φ z) dz = ρ^{-N} ∫_s f`
for `φ z = x0 + ρ z`. This holds for an arbitrary function `f` (junk values included). -/
lemma m2_setIntegral_affine (x0 : E) {ρ : ℝ} (hρ : 0 < ρ)
    (f : E → ℝ) (s : Set E) :
    ∫ z in (fun z => x0 + ρ • z) ⁻¹' s, f (x0 + ρ • z) ∂volume
      = (ρ ^ Module.finrank ℝ E)⁻¹ * (∫ x in s, f x ∂volume) := by
  have himg : s = (fun u => x0 + u) '' (ρ • ((fun z => x0 + ρ • z) ⁻¹' s)) := by
    ext x
    constructor
    · intro hx
      refine ⟨ρ • (ρ⁻¹ • (x - x0)), ?_, ?_⟩
      · refine Set.mem_smul_set.mpr ⟨ρ⁻¹ • (x - x0), ?_, rfl⟩
        rw [Set.mem_preimage]
        have hxeq : x0 + ρ • (ρ⁻¹ • (x - x0)) = x := by
          rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
          abel
        rwa [hxeq]
      · rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
        abel
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hu
      rw [Set.mem_preimage] at hz
      have hz' : x0 + ρ • z ∈ s := hz
      have : (fun z => x0 + ρ • z) z = x0 + ρ • z := rfl
      simpa [Set.mem_preimage] using hz'
  calc
    ∫ z in (fun z => x0 + ρ • z) ⁻¹' s, f (x0 + ρ • z) ∂volume
        = ∫ z in (fun z => x0 + ρ • z) ⁻¹' s, (fun u => f (x0 + u)) (ρ • z) ∂volume := rfl
    _ = (ρ ^ Module.finrank ℝ E)⁻¹ *
          ∫ u in ρ • ((fun z => x0 + ρ • z) ⁻¹' s), f (x0 + u) ∂volume := by
      rw [Measure.setIntegral_comp_smul_of_pos volume (fun u => f (x0 + u)) _ hρ]
      simp [smul_eq_mul]
    _ = (ρ ^ Module.finrank ℝ E)⁻¹ *
          ∫ x in (fun u => x0 + u) ''
            (ρ • ((fun z => x0 + ρ • z) ⁻¹' s)), f x ∂volume := by
      rw [m2_setIntegral_add_left_image]
    _ = (ρ ^ Module.finrank ℝ E)⁻¹ * ∫ x in s, f x ∂volume := by
      conv_rhs => rw [himg]

/-- The affine map `z ↦ x0 + ρ z` scales Lebesgue measure by `(ρ^N)⁻¹`. -/
lemma m2_map_affine_volume (x0 : E) {ρ : ℝ} (hρ : 0 < ρ) :
    Measure.map (fun z : E => x0 + ρ • z) volume
      = ENNReal.ofReal ((ρ ^ Module.finrank ℝ E)⁻¹) • volume := by
  have hsmul : Measure.map (fun z : E => ρ • z) volume
      = ENNReal.ofReal ((ρ ^ Module.finrank ℝ E)⁻¹) • volume := by
    have h := Measure.map_addHaar_smul (μ := (volume : Measure E)) hρ.ne'
    rw [h]
    congr 1
    rw [abs_of_pos (inv_pos.mpr (pow_pos hρ _))]
  have htrans : Measure.map (fun u : E => x0 + u) volume = volume :=
    map_add_left_eq_self volume x0
  have hcomp : (fun z : E => x0 + ρ • z) =
      (fun u : E => x0 + u) ∘ (fun z : E => ρ • z) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add x0) (measurable_const_smul ρ)]
  rw [hsmul]
  have : Measure.map (fun u : E => x0 + u)
      (ENNReal.ofReal ((ρ ^ Module.finrank ℝ E)⁻¹) • volume)
      = ENNReal.ofReal ((ρ ^ Module.finrank ℝ E)⁻¹) •
          Measure.map (fun u : E => x0 + u) volume := by
    rw [Measure.map_smul (ENNReal.ofReal ((ρ ^ Module.finrank ℝ E)⁻¹))
      (measurable_const_add x0).aemeasurable]
  rw [this, htrans]

/-- Integrability is preserved by the affine map `z ↦ x0 + ρ z`. -/
lemma m2_integrableOn_affine_iff (x0 : E) {ρ : ℝ} (hρ : 0 < ρ)
    {f : E → ℝ} {s : Set E} :
    IntegrableOn (fun z => f (x0 + ρ • z)) ((fun z => x0 + ρ • z) ⁻¹' s) volume
      ↔ IntegrableOn f s volume := by
  let e : E ≃ᵐ E :=
    ((Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft x0)).toMeasurableEquiv
  have he : (e : E → E) = fun z => x0 + ρ • z := by
    funext z
    simp [e, Homeomorph.trans, Homeomorph.smulOfNeZero, Homeomorph.addLeft]
  have hmap : Measure.map (e : E → E) volume
      = ENNReal.ofReal ((ρ ^ Module.finrank ℝ E)⁻¹) • volume := by
    rw [he, m2_map_affine_volume x0 hρ]
  have hc0 : ENNReal.ofReal ((ρ ^ Module.finrank ℝ E)⁻¹) ≠ 0 := by
    apply ENNReal.ofReal_ne_zero_iff.mpr
    positivity
  have hct : ENNReal.ofReal ((ρ ^ Module.finrank ℝ E)⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hgoal : IntegrableOn (fun z => f (x0 + ρ • z))
        ((fun z => x0 + ρ • z) ⁻¹' s) volume
      ↔ IntegrableOn (f ∘ (e : E → E)) ((e : E → E) ⁻¹' s) volume := by
    simp only [Function.comp_def, he]
  rw [hgoal, ← integrableOn_map_equiv e (μ := volume) (s := s), hmap]
  rw [IntegrableOn, Measure.restrict_smul, integrable_smul_measure hc0 hct, ← IntegrableOn]

end Affine


/-- Volume of a Euclidean ball in a finite-dimensional real inner-product space. -/
lemma m2_volume_ball_toReal [Nontrivial E] (x : E) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball x r)).toReal =
      r ^ Module.finrank ℝ E * (volume (Metric.ball (0 : E) 1)).toReal := by
  rw [Measure.addHaar_ball volume x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]

lemma m2_unit_ball_volume_pos [Nontrivial E] :
    0 < (volume (Metric.ball (0 : E) 1)).toReal := by
  have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : E) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  have hfin : volume (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  exact ENNReal.toReal_pos hpos.ne' hfin

/-- The Euclidean ball average is invariant under the affine map `z ↦ x0 + ρ z`:
the Jacobian factor cancels between numerator and denominator. -/
lemma m2_m7Avg_affine [Nontrivial E] (x0 : E) {ρ : ℝ} (hρ : 0 < ρ)
    (g : E → ℝ) (y : E) {r : ℝ} (hr : 0 < r) :
    m7Avg (fun z => g (x0 + ρ • z)) (Metric.ball y r)
      = m7Avg g (Metric.ball (x0 + ρ • y) (ρ * r)) := by
  have hset : (fun z : E => x0 + ρ • z) ⁻¹'
      Metric.ball (x0 + ρ • y) (ρ * r) = Metric.ball y r := by
    ext z
    simp only [Set.mem_preimage, Metric.mem_ball]
    have hd : dist (x0 + ρ • z) (x0 + ρ • y) = ρ * dist z y := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : x0 + ρ • z - (x0 + ρ • y) = ρ • (z - y) := by
        rw [smul_sub]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hρ.le]
    rw [hd, mul_lt_mul_iff_of_pos_left hρ]
  have hint : ∫ z in Metric.ball y r, g (x0 + ρ • z) ∂volume
      = (ρ ^ Module.finrank ℝ E)⁻¹ *
          ∫ x in Metric.ball (x0 + ρ • y) (ρ * r), g x ∂volume := by
    have h := m2_setIntegral_affine x0 hρ g (Metric.ball (x0 + ρ • y) (ρ * r))
    rw [hset] at h
    exact h
  have hvol : (volume (Metric.ball y r)).toReal =
      (ρ ^ Module.finrank ℝ E)⁻¹ *
        (volume (Metric.ball (x0 + ρ • y) (ρ * r))).toReal := by
    rw [m2_volume_ball_toReal y hr.le,
      m2_volume_ball_toReal (x0 + ρ • y) (by positivity), mul_pow]
    field_simp [pow_pos hρ _ |>.ne']
  rw [m7Avg_eq, m7Avg_eq, hint, hvol]
  have hρN : ρ ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hρ.ne'
  have hvx : (volume (Metric.ball (x0 + ρ • y) (ρ * r))).toReal ≠ 0 :=
    m7_volume_ball_real_ne_zero (mul_pos hρ hr)
  field_simp [hρN, hvx]

section LocalBall

/-- **Local Campanato--Morrey for a metric comparable with the Euclidean distance.**

On any Euclidean ball `B_E(x0, ρ)`, if `g` has `L²` Campanato decay of exponent `α` on all
`δ`-balls centred in `B_E(x0, ρ)` (radii up to `ρ B / 2`), then `g` has a representative that
is `α`-Hölder for `δ` on `B_E(x0, ρ)`, with a constant independent of `x0` and `ρ`. -/
theorem m2_campanato_holder_ball [Nontrivial E]
    {δ : E → E → ℝ} {b B : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hδlow : ∀ x y, b * dist x y ≤ δ x y)
    (hδup : ∀ x y, δ x y ≤ B * dist x y)
    {g : E → ℝ} {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    (x0 : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hmeas : AEStronglyMeasurable g volume)
    (hdecay : ∀ x ∈ Metric.ball x0 ρ, ∀ r : ℝ, 0 < r → r ≤ ρ * B / 2 →
      ∃ c : ℝ,
        IntegrableOn (fun y => (g y - c) ^ 2) {y | δ x y < r} volume ∧
        Real.sqrt ((r ^ Module.finrank ℝ E)⁻¹ *
          ∫ y in {y | δ x y < r}, (g y - c) ^ 2) ≤ A * r ^ α) :
    ∃ g' : E → ℝ,
      (∀ x ∈ Metric.ball x0 ρ, ∀ y ∈ Metric.ball x0 ρ,
        |g' x - g' y| ≤ m2CompConst E α b B * A * δ x y ^ α) ∧
      (∀ x ∈ Metric.ball x0 ρ, ContinuousAt g x → g' x = g x) ∧
      (∀ x ∈ Metric.ball x0 ρ,
        Tendsto (fun n => m7Avg g (Metric.ball x (ρ * m7rseq (1 / 2) n)))
          atTop (𝓝 (g' x))) := by
  let φ : E → E := fun z => x0 + ρ • z
  let G : E → ℝ := fun z => g (φ z)
  let δ' : E → E → ℝ := fun y z => δ (φ y) (φ z) / ρ
  have hdist_affine : ∀ y z : E, dist (φ y) (φ z) = ρ * dist y z := by
    intro y z
    dsimp [φ]
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : x0 + ρ • y - (x0 + ρ • z) = ρ • (y - z) := by
      rw [smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hρ.le]
  have hδ'low : ∀ y z, b * dist y z ≤ δ' y z := by
    intro y z
    have h := hδlow (φ y) (φ z)
    rw [hdist_affine] at h
    dsimp [δ']
    rw [le_div_iff₀ hρ]
    calc b * dist y z * ρ = b * (ρ * dist y z) := by ring
      _ ≤ δ (φ y) (φ z) := h
  have hδ'up : ∀ y z, δ' y z ≤ B * dist y z := by
    intro y z
    have h := hδup (φ y) (φ z)
    rw [hdist_affine] at h
    dsimp [δ']
    rw [div_le_iff₀ hρ]
    calc δ (φ y) (φ z) ≤ B * (ρ * dist y z) := h
      _ = B * dist y z * ρ := by ring
  have hφq : Measure.QuasiMeasurePreserving φ volume volume := by
    refine ⟨?_, ?_⟩
    · exact (measurable_const_add x0).comp (measurable_const_smul ρ)
    · rw [m2_map_affine_volume x0 hρ]
      exact Measure.smul_absolutelyContinuous
  have hmeasG : AEStronglyMeasurable G volume :=
    hmeas.comp_quasiMeasurePreserving hφq
  have hdecayG : ∀ y ∈ Metric.ball (0 : E) 1, ∀ s : ℝ, 0 < s → s ≤ B / 2 →
      ∃ c : ℝ,
        IntegrableOn (fun z => (G z - c) ^ 2) {z | δ' y z < s} volume ∧
        Real.sqrt ((s ^ Module.finrank ℝ E)⁻¹ *
          ∫ z in {z | δ' y z < s}, (G z - c) ^ 2) ≤
            (A * ρ ^ α) * s ^ α := by
    intro y hy s hs hsB
    have hy_norm : ‖y‖ < 1 := by
      have := Metric.mem_ball.mp hy
      simpa [dist_eq_norm] using this
    have hxy : φ y ∈ Metric.ball x0 ρ := by
      rw [Metric.mem_ball]
      have h1 : dist (φ y) x0 = ρ * ‖y‖ := by
        dsimp [φ]
        rw [dist_eq_norm]
        have hsub : x0 + ρ • y - x0 = ρ • y := by abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hρ.le]
      rw [h1]
      calc ρ * ‖y‖ < ρ * 1 := mul_lt_mul_of_pos_left hy_norm hρ
        _ = ρ := mul_one ρ
    have hrs : ρ * s ≤ ρ * B / 2 := by
      calc ρ * s ≤ ρ * (B / 2) := mul_le_mul_of_nonneg_left hsB hρ.le
        _ = ρ * B / 2 := by ring
    obtain ⟨c, hint_x, hsqrt_x⟩ :=
      hdecay (φ y) hxy (ρ * s) (mul_pos hρ hs) hrs
    let S_z : Set E := {z | δ' y z < s}
    let S_x : Set E := {x | δ (φ y) x < ρ * s}
    have hset : S_z = φ ⁻¹' S_x := by
      ext z
      simp only [S_z, S_x, Set.mem_ofPred_eq, Set.mem_preimage, δ']
      rw [div_lt_iff₀ hρ, mul_comm s ρ]
    have hint_z : IntegrableOn (fun z => (G z - c) ^ 2) S_z volume := by
      rw [hset]
      have := (m2_integrableOn_affine_iff x0 hρ
        (f := fun x => (g x - c) ^ 2) (s := S_x)).2 hint_x
      exact this
    have hint_eq : ∫ z in S_z, (G z - c) ^ 2 ∂volume
        = (ρ ^ Module.finrank ℝ E)⁻¹ * ∫ x in S_x, (g x - c) ^ 2 ∂volume := by
      rw [hset]
      exact m2_setIntegral_affine x0 hρ (fun x => (g x - c) ^ 2) S_x
    have hscale : (s ^ Module.finrank ℝ E)⁻¹ *
          ∫ z in S_z, (G z - c) ^ 2 ∂volume
        = ((ρ * s) ^ Module.finrank ℝ E)⁻¹ *
          ∫ x in S_x, (g x - c) ^ 2 ∂volume := by
      rw [hint_eq, ← mul_assoc]
      congr 1
      rw [mul_pow]
      ring
    refine ⟨c, hint_z, ?_⟩
    calc Real.sqrt ((s ^ Module.finrank ℝ E)⁻¹ *
          ∫ z in S_z, (G z - c) ^ 2 ∂volume)
        = Real.sqrt (((ρ * s) ^ Module.finrank ℝ E)⁻¹ *
            ∫ x in S_x, (g x - c) ^ 2 ∂volume) := by rw [hscale]
      _ ≤ A * (ρ * s) ^ α := hsqrt_x
      _ = (A * ρ ^ α) * s ^ α := by
          rw [Real.mul_rpow hρ.le hs.le]
          ring
  have hA' : 0 ≤ A * ρ ^ α := mul_nonneg hA (Real.rpow_nonneg hρ.le α)
  obtain ⟨G', hG'hold, hG'cont, hG'spec⟩ := m2_campanato_holder_of_comparable
    (E := E) (δ := δ') hb hB hδ'low hδ'up hα hA'
    (hmeasG.mono_measure Measure.restrict_le_self) hdecayG
  let ψ : E → E := fun x => ρ⁻¹ • (x - x0)
  let g' : E → ℝ := fun x => G' (ψ x)
  have hψφ : ∀ y : E, ψ (φ y) = y := by
    intro y
    dsimp [ψ, φ]
    rw [show x0 + ρ • y - x0 = ρ • y by abel, smul_smul,
      inv_mul_cancel₀ hρ.ne', one_smul]
  have hφψ : ∀ x : E, φ (ψ x) = x := by
    intro x
    dsimp [ψ, φ]
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    abel
  have hψ_ball : ∀ x ∈ Metric.ball x0 ρ, ψ x ∈ Metric.ball (0 : E) 1 := by
    intro x hx
    rw [Metric.mem_ball]
    have hx' : ‖x - x0‖ < ρ := by
      have := Metric.mem_ball.mp hx
      simpa [dist_eq_norm] using this
    dsimp [ψ]
    rw [dist_eq_norm, sub_zero, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    calc ρ⁻¹ * ‖x - x0‖ < ρ⁻¹ * ρ :=
          mul_lt_mul_of_pos_left hx' (inv_pos.mpr hρ)
      _ = 1 := inv_mul_cancel₀ hρ.ne'
  refine ⟨g', ?_, ?_, ?_⟩
  · intro x hx z hz
    have hψx := hψ_ball x hx
    have hψz := hψ_ball z hz
    have hhold := hG'hold (ψ x) hψx (ψ z) hψz
    have hδ'eq : δ' (ψ x) (ψ z) = δ x z / ρ := by
      dsimp [δ']
      rw [hφψ x, hφψ z]
    rw [hδ'eq] at hhold
    have hδnonneg : 0 ≤ δ x z :=
      le_trans (mul_nonneg hb.le dist_nonneg) (hδlow x z)
    have hpow : (δ x z / ρ) ^ α = (ρ ^ α)⁻¹ * δ x z ^ α := by
      rw [Real.div_rpow hδnonneg hρ.le, div_eq_mul_inv]
      ring
    have hcancel : ρ ^ α * (ρ ^ α)⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hρ α))
    calc |g' x - g' z| = |G' (ψ x) - G' (ψ z)| := rfl
      _ ≤ m2CompConst E α b B * (A * ρ ^ α) * (δ x z / ρ) ^ α := hhold
      _ = m2CompConst E α b B * (A * ρ ^ α) * ((ρ ^ α)⁻¹ * δ x z ^ α) := by
            rw [hpow]
      _ = m2CompConst E α b B * A * δ x z ^ α := by
            have hc : A * ρ ^ α * (ρ ^ α)⁻¹ = A := by
              rw [mul_assoc, hcancel, mul_one]
            calc m2CompConst E α b B * (A * ρ ^ α) * ((ρ ^ α)⁻¹ * δ x z ^ α)
                = m2CompConst E α b B * ((A * ρ ^ α) * (ρ ^ α)⁻¹) * δ x z ^ α := by ring
              _ = m2CompConst E α b B * A * δ x z ^ α := by rw [hc]
  · intro x hx hgx
    have hψx := hψ_ball x hx
    have hcontG : ContinuousAt G (ψ x) := by
      have hφcont : ContinuousAt φ (ψ x) :=
        (continuous_const.add (continuous_const_smul ρ)).continuousAt
      have hgx' : ContinuousAt g (φ (ψ x)) := by
        simpa [hφψ x] using hgx
      simpa [G, Function.comp_def] using hgx'.comp hφcont
    have hEq := hG'cont (ψ x) hψx hcontG
    have hGval : G (ψ x) = g x := by
      dsimp [G]
      rw [hφψ x]
    dsimp [g']
    rw [hEq, hGval]
  · intro x hx
    have hψx := hψ_ball x hx
    have hspec := hG'spec (ψ x) hψx
    have hfun : (fun n => m7Avg G (Metric.ball (ψ x) (m7rseq (1 / 2) n)))
        = fun n => m7Avg g (Metric.ball x (ρ * m7rseq (1 / 2) n)) := by
      funext n
      have h := m2_m7Avg_affine x0 hρ g (ψ x) (r := m7rseq (1 / 2) n)
        (m7rseq_pos (by norm_num : (0 : ℝ) < 1 / 2) n)
      have hφψx : x0 + ρ • ψ x = x := hφψ x
      simpa [G, hφψx] using h
    rw [← hfun]
    simpa [g'] using hspec

end LocalBall


/-! ### Local cone-ball versions -/

section LocalCone

variable {κ ι : Type} [Fintype κ] [Fintype ι]

/-- **Local Campanato--Morrey for cone balls on an arbitrary product of cones.** -/
theorem m2_coneProduct_campanato_holder_ball [Nontrivial (RealConeModel κ ι)]
    (β : κ → ConeAngle) {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    (x0 : RealConeModel κ ι) {ρ : ℝ} (hρ : 0 < ρ)
    {g : RealConeModel κ ι → ℝ}
    (hmeas : AEStronglyMeasurable g volume)
    (hdecay : ∀ x ∈ Metric.ball x0 ρ, ∀ r : ℝ, 0 < r →
      r ≤ ρ * ConeProduct.upperConst β / 2 →
        ∃ c : ℝ,
          IntegrableOn (fun y => (g y - c) ^ 2)
            (ConeProduct.mk ⁻¹'
              Metric.ball (ConeProduct.mk x : ConeProduct β ι) r) volume ∧
          Real.sqrt ((r ^ Module.finrank ℝ (RealConeModel κ ι))⁻¹ *
            ∫ y in ConeProduct.mk ⁻¹'
              Metric.ball (ConeProduct.mk x : ConeProduct β ι) r,
                (g y - c) ^ 2) ≤ A * r ^ α) :
    ∃ g' : RealConeModel κ ι → ℝ,
      (∀ x ∈ Metric.ball x0 ρ, ∀ y ∈ Metric.ball x0 ρ,
        |g' x - g' y| ≤
          m2CompConst (RealConeModel κ ι) α (ConeProduct.lowerConst β)
            (ConeProduct.upperConst β) * A *
            dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α) ∧
      (∀ x ∈ Metric.ball x0 ρ, ContinuousAt g x → g' x = g x) ∧
      (∀ x ∈ Metric.ball x0 ρ,
        Tendsto (fun n => m7Avg g (Metric.ball x (ρ * m7rseq (1 / 2) n)))
          atTop (𝓝 (g' x))) := by
  have hb : 0 < ConeProduct.lowerConst β := ConeProduct.lowerConst_pos β
  have hB : 0 < ConeProduct.upperConst β :=
    lt_of_lt_of_le zero_lt_one (ConeProduct.one_le_upperConst β)
  have hδlow : ∀ x y : RealConeModel κ ι,
      ConeProduct.lowerConst β * dist x y ≤
        dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) := by
    intro x y
    rw [dist_eq_norm]
    exact (ConeProduct.dist_bounds_uniform (β := β) x y).1
  have hδup : ∀ x y : RealConeModel κ ι,
      dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ≤
        ConeProduct.upperConst β * dist x y := by
    intro x y
    rw [dist_eq_norm]
    exact (ConeProduct.dist_bounds_uniform (β := β) x y).2
  have hdecay' : ∀ x ∈ Metric.ball x0 ρ, ∀ r : ℝ, 0 < r →
      r ≤ ρ * ConeProduct.upperConst β / 2 →
        ∃ c : ℝ,
          IntegrableOn (fun y => (g y - c) ^ 2)
            {y | dist (ConeProduct.mk x : ConeProduct β ι)
              (ConeProduct.mk y) < r} volume ∧
          Real.sqrt ((r ^ Module.finrank ℝ (RealConeModel κ ι))⁻¹ *
            ∫ y in {y | dist (ConeProduct.mk x : ConeProduct β ι)
              (ConeProduct.mk y) < r},
                (g y - c) ^ 2) ≤ A * r ^ α := by
    intro x hx r hr hrR
    obtain ⟨c, hi, hs⟩ := hdecay x hx r hr hrR
    rw [m2_coneProduct_preimage_ball_eq] at hi hs
    exact ⟨c, hi, hs⟩
  exact m2_campanato_holder_ball (E := RealConeModel κ ι)
    (δ := fun x y => dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y))
    hb hB hδlow hδup hα hA x0 hρ hmeas hdecay'

/-- **Local Campanato--Morrey for cone balls, all angles `β_a ≤ 1`** (paper setting),
with `B = 1` and radius bound `ρ / 2`. -/
theorem m2_coneProduct_campanato_holder_ball_le_one [Nontrivial (RealConeModel κ ι)]
    {β : κ → ConeAngle} (hβ1 : ∀ a, (β a).beta ≤ 1)
    {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    (x0 : RealConeModel κ ι) {ρ : ℝ} (hρ : 0 < ρ)
    {g : RealConeModel κ ι → ℝ}
    (hmeas : AEStronglyMeasurable g volume)
    (hdecay : ∀ x ∈ Metric.ball x0 ρ, ∀ r : ℝ, 0 < r → r ≤ ρ / 2 →
        ∃ c : ℝ,
          IntegrableOn (fun y => (g y - c) ^ 2)
            (ConeProduct.mk ⁻¹'
              Metric.ball (ConeProduct.mk x : ConeProduct β ι) r) volume ∧
          Real.sqrt ((r ^ Module.finrank ℝ (RealConeModel κ ι))⁻¹ *
            ∫ y in ConeProduct.mk ⁻¹'
              Metric.ball (ConeProduct.mk x : ConeProduct β ι) r,
                (g y - c) ^ 2) ≤ A * r ^ α) :
    ∃ g' : RealConeModel κ ι → ℝ,
      (∀ x ∈ Metric.ball x0 ρ, ∀ y ∈ Metric.ball x0 ρ,
        |g' x - g' y| ≤
          m2CompConst (RealConeModel κ ι) α (ConeProduct.lowerConst β) 1 * A *
            dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α) ∧
      (∀ x ∈ Metric.ball x0 ρ, ContinuousAt g x → g' x = g x) ∧
      (∀ x ∈ Metric.ball x0 ρ,
        Tendsto (fun n => m7Avg g (Metric.ball x (ρ * m7rseq (1 / 2) n)))
          atTop (𝓝 (g' x))) := by
  have hb : 0 < ConeProduct.lowerConst β := ConeProduct.lowerConst_pos β
  have hb1 : ConeProduct.lowerConst β ≤ 1 := ConeProduct.lowerConst_le_one β
  have hble : ∀ a, ConeProduct.lowerConst β ≤ (β a).beta := by
    intro a
    exact (ConeProduct.lowerConst_le_min β a).trans (min_le_right _ _)
  have hδlow : ∀ x y : RealConeModel κ ι,
      ConeProduct.lowerConst β * dist x y ≤
        dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) := by
    intro x y
    rw [dist_eq_norm]
    exact (ConeProduct.dist_bounds_of_le_one hβ1 hb.le hb1 hble x y).1
  have hδup : ∀ x y : RealConeModel κ ι,
      dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ≤
        1 * dist x y := by
    intro x y
    rw [dist_eq_norm, one_mul]
    exact (ConeProduct.dist_bounds_of_le_one hβ1 hb.le hb1 hble x y).2
  have hdecay' : ∀ x ∈ Metric.ball x0 ρ, ∀ r : ℝ, 0 < r → r ≤ ρ / 2 →
        ∃ c : ℝ,
          IntegrableOn (fun y => (g y - c) ^ 2)
            {y | dist (ConeProduct.mk x : ConeProduct β ι)
              (ConeProduct.mk y) < r} volume ∧
          Real.sqrt ((r ^ Module.finrank ℝ (RealConeModel κ ι))⁻¹ *
            ∫ y in {y | dist (ConeProduct.mk x : ConeProduct β ι)
              (ConeProduct.mk y) < r},
                (g y - c) ^ 2) ≤ A * r ^ α := by
    intro x hx r hr hrR
    obtain ⟨c, hi, hs⟩ := hdecay x hx r hr hrR
    rw [m2_coneProduct_preimage_ball_eq] at hi hs
    exact ⟨c, hi, hs⟩
  have h := m2_campanato_holder_ball (E := RealConeModel κ ι)
    (δ := fun x y => dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y))
    hb one_pos hδlow hδup hα hA x0 hρ hmeas ?_
  · exact h
  · intro x hx r hr hrR
    refine hdecay' x hx r hr ?_
    calc r ≤ ρ * 1 / 2 := hrR
      _ = ρ / 2 := by ring

end LocalCone

/-- **Local Campanato--Morrey for balls of the single 2D cone** `C(S¹_{2πβ})`, `β ≤ 1`. -/
theorem m2_coneTwo_campanato_holder_ball (β : ConeAngle) (hβ1 : β.beta ≤ 1)
    {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    (x0 : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℝ}
    (hmeas : AEStronglyMeasurable g volume)
    (hdecay : ∀ x ∈ Metric.ball x0 ρ, ∀ r : ℝ, 0 < r → r ≤ ρ / 2 →
      ∃ c : ℝ,
        IntegrableOn (fun y => (g y - c) ^ 2) {y | coneDist β.beta x y < r} volume ∧
        Real.sqrt ((r ^ Module.finrank ℝ ℂ)⁻¹ *
          ∫ y in {y | coneDist β.beta x y < r}, (g y - c) ^ 2) ≤ A * r ^ α) :
    ∃ g' : ℂ → ℝ,
      (∀ x ∈ Metric.ball x0 ρ, ∀ y ∈ Metric.ball x0 ρ,
        |g' x - g' y| ≤ m2CompConst ℂ α β.beta 1 * A * coneDist β.beta x y ^ α) ∧
      (∀ x ∈ Metric.ball x0 ρ, ContinuousAt g x → g' x = g x) ∧
      (∀ x ∈ Metric.ball x0 ρ,
        Tendsto (fun n => m7Avg g (Metric.ball x (ρ * m7rseq (1 / 2) n)))
          atTop (𝓝 (g' x))) := by
  have hb : 0 < β.beta := β.pos
  have hδlow : ∀ x y : ℂ, β.beta * dist x y ≤ coneDist β.beta x y := by
    intro x y
    rw [dist_eq_norm]
    exact mul_norm_sub_le_coneDist β.pos.le hβ1 x y
  have hδup : ∀ x y : ℂ, coneDist β.beta x y ≤ 1 * dist x y := by
    intro x y
    rw [dist_eq_norm, one_mul]
    exact coneDist_le_norm_sub β.pos.le hβ1 x y
  have hdecay' : ∀ x ∈ Metric.ball x0 ρ, ∀ r : ℝ, 0 < r → r ≤ ρ * 1 / 2 →
      ∃ c : ℝ,
        IntegrableOn (fun y => (g y - c) ^ 2) {y | coneDist β.beta x y < r} volume ∧
        Real.sqrt ((r ^ Module.finrank ℝ ℂ)⁻¹ *
          ∫ y in {y | coneDist β.beta x y < r}, (g y - c) ^ 2) ≤ A * r ^ α := by
    intro x hx r hr hrR
    refine hdecay x hx r hr ?_
    calc r ≤ ρ * 1 / 2 := hrR
      _ = ρ / 2 := by ring
  exact m2_campanato_holder_ball (E := ℂ) (δ := coneDist β.beta)
    hb one_pos hδlow hδup hα hA x0 hρ hmeas hdecay'


/-! ### Volume estimates and Ahlfors regularity of cone balls -/

section ConeBallVolume

variable {κ ι : Type} [Fintype κ] [Fintype ι]

/-- **Ahlfors volume bounds for balls of the product cone**:
`V (r/B)^N ≤ vol(B_d(x,r)) ≤ V (r/b)^N` with `b = lowerConst β`, `B = upperConst β`,
`V` the Euclidean unit-ball volume and `N = finrank`. -/
theorem m2_coneProduct_volume_bounds [Nontrivial (RealConeModel κ ι)]
    (β : κ → ConeAngle) (x : RealConeModel κ ι) {r : ℝ} (hr : 0 < r) :
    (r / ConeProduct.upperConst β) ^ Module.finrank ℝ (RealConeModel κ ι) *
        (volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal
      ≤ (volume (ConeProduct.mk ⁻¹'
          Metric.ball (ConeProduct.mk x : ConeProduct β ι) r)).toReal ∧
    (volume (ConeProduct.mk ⁻¹'
          Metric.ball (ConeProduct.mk x : ConeProduct β ι) r)).toReal
      ≤ (r / ConeProduct.lowerConst β) ^ Module.finrank ℝ (RealConeModel κ ι) *
        (volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal := by
  have hb : 0 < ConeProduct.lowerConst β := ConeProduct.lowerConst_pos β
  have hB : 0 < ConeProduct.upperConst β :=
    lt_of_lt_of_le zero_lt_one (ConeProduct.one_le_upperConst β)
  have hsub := ConeProduct.ball_subset hb hB
    (fun p q => ConeProduct.dist_bounds_uniform (β := β) p q) x r
  have hfin_cone : volume (ConeProduct.mk ⁻¹'
      Metric.ball (ConeProduct.mk x : ConeProduct β ι) r) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub.2) measure_ball_lt_top
  constructor
  · have hmono : volume (Metric.ball x (r / ConeProduct.upperConst β)) ≤
        volume (ConeProduct.mk ⁻¹'
          Metric.ball (ConeProduct.mk x : ConeProduct β ι) r) :=
      measure_mono hsub.1
    have hreal := ENNReal.toReal_mono hfin_cone.ne hmono
    rw [m2_volume_ball_toReal x (div_nonneg hr.le hB.le)] at hreal
    exact hreal
  · have hmono : volume (ConeProduct.mk ⁻¹'
        Metric.ball (ConeProduct.mk x : ConeProduct β ι) r) ≤
        volume (Metric.ball x (r / ConeProduct.lowerConst β)) :=
      measure_mono hsub.2
    have hreal := ENNReal.toReal_mono measure_ball_lt_top.ne hmono
    rw [m2_volume_ball_toReal x (div_nonneg hr.le hb.le)] at hreal
    exact hreal

/-- **Cone balls form a `BallFamily`** (Ahlfors regularity and doubling) for the product cone. -/
theorem m2_coneProduct_ballFamily [Nontrivial (RealConeModel κ ι)]
    (β : κ → ConeAngle) (x : RealConeModel κ ι) :
    BallFamily (volume : Measure (RealConeModel κ ι))
      (fun r => ConeProduct.mk ⁻¹'
        Metric.ball (ConeProduct.mk x : ConeProduct β ι) r)
      (Module.finrank ℝ (RealConeModel κ ι))
      ((volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal /
        ConeProduct.upperConst β ^ Module.finrank ℝ (RealConeModel κ ι))
      ((volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal /
        ConeProduct.lowerConst β ^ Module.finrank ℝ (RealConeModel κ ι)) := by
  have hb : 0 < ConeProduct.lowerConst β := ConeProduct.lowerConst_pos β
  have hB : 0 < ConeProduct.upperConst β :=
    lt_of_lt_of_le zero_lt_one (ConeProduct.one_le_upperConst β)
  have hV : 0 < (volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal :=
    m2_unit_ball_volume_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r r' hr hr' y hy
    rw [Set.mem_preimage, Metric.mem_ball] at hy ⊢
    exact lt_of_lt_of_le hy hr'
  · intro r hr _
    exact lt_of_le_of_lt (measure_mono
      (ConeProduct.ball_subset hb hB
        (fun p q => ConeProduct.dist_bounds_uniform (β := β) p q) x r).2)
      measure_ball_lt_top
  · intro r hr _
    have hbounds := m2_coneProduct_volume_bounds β x hr
    have hlow := hbounds.1
    calc ((volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal /
            ConeProduct.upperConst β ^ Module.finrank ℝ (RealConeModel κ ι)) *
            r ^ Module.finrank ℝ (RealConeModel κ ι)
        = (r / ConeProduct.upperConst β) ^ Module.finrank ℝ (RealConeModel κ ι) *
            (volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal := by
          rw [div_pow]
          field_simp [pow_pos hB _ |>.ne']
      _ ≤ (volume (ConeProduct.mk ⁻¹'
            Metric.ball (ConeProduct.mk x : ConeProduct β ι) r)).toReal := hlow
  · intro r hr _
    have hbounds := m2_coneProduct_volume_bounds β x hr
    have hup := hbounds.2
    calc (volume (ConeProduct.mk ⁻¹'
            Metric.ball (ConeProduct.mk x : ConeProduct β ι) r)).toReal
        ≤ (r / ConeProduct.lowerConst β) ^ Module.finrank ℝ (RealConeModel κ ι) *
            (volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal := hup
      _ = ((volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal /
            ConeProduct.lowerConst β ^ Module.finrank ℝ (RealConeModel κ ι)) *
            r ^ Module.finrank ℝ (RealConeModel κ ι) := by
          rw [div_pow]
          field_simp [pow_pos hb _ |>.ne']
  · exact div_pos hV (pow_pos hB _)



/-- Real-valued volume doubling for cone balls with constant `(2 B / b)^N`. -/
theorem m2_coneProduct_volume_doubling_real [Nontrivial (RealConeModel κ ι)]
    (β : κ → ConeAngle) (x : RealConeModel κ ι) {r : ℝ} (hr : 0 < r) :
    (volume (ConeProduct.mk ⁻¹'
        Metric.ball (ConeProduct.mk x : ConeProduct β ι) (2 * r))).toReal
      ≤ (2 * ConeProduct.upperConst β / ConeProduct.lowerConst β) ^
          Module.finrank ℝ (RealConeModel κ ι) *
        (volume (ConeProduct.mk ⁻¹'
          Metric.ball (ConeProduct.mk x : ConeProduct β ι) r)).toReal := by
  have hb : 0 < ConeProduct.lowerConst β := ConeProduct.lowerConst_pos β
  have hB : 0 < ConeProduct.upperConst β :=
    lt_of_lt_of_le zero_lt_one (ConeProduct.one_le_upperConst β)
  have hV := m2_unit_ball_volume_pos (E := RealConeModel κ ι)
  have h2 := (m2_coneProduct_volume_bounds β x (r := 2 * r) (by positivity)).2
  have h1 := (m2_coneProduct_volume_bounds β x hr).1
  calc (volume (ConeProduct.mk ⁻¹'
        Metric.ball (ConeProduct.mk x : ConeProduct β ι) (2 * r))).toReal
      ≤ ((2 * r) / ConeProduct.lowerConst β) ^
            Module.finrank ℝ (RealConeModel κ ι) *
          (volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal := h2
    _ = (2 * ConeProduct.upperConst β / ConeProduct.lowerConst β) ^
            Module.finrank ℝ (RealConeModel κ ι) *
          ((r / ConeProduct.upperConst β) ^
            Module.finrank ℝ (RealConeModel κ ι) *
            (volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal) := by
        simp only [div_pow, mul_pow]
        field_simp [pow_pos hb _ |>.ne', pow_pos hB _ |>.ne']
    _ ≤ (2 * ConeProduct.upperConst β / ConeProduct.lowerConst β) ^
            Module.finrank ℝ (RealConeModel κ ι) *
          (volume (ConeProduct.mk ⁻¹'
            Metric.ball (ConeProduct.mk x : ConeProduct β ι) r)).toReal :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

end ConeBallVolume

end ConicalKahler.Sobolev.ConeCampanato
