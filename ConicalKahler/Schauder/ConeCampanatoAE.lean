module

public import ConicalKahler.Schauder.ConeCampanato
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
open ConicalKahler
open ConicalKahler.Sobolev.M7Campanato
open ConicalKahler.Sobolev.ConeCampanato

namespace ConicalKahler.Sobolev.ConeCampanatoAE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Open and closed balls have the same Haar measure up to a null set. -/
lemma closedBall_ae_eq_ball [Nontrivial E] (x : E) (r : ℝ) :
    Metric.closedBall x r =ᵐ[volume] Metric.ball x r := by
  refine (ae_eq_of_subset_of_measure_ge (μ := volume) Metric.ball_subset_closedBall
    (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm

/-- The average over a closed ball equals the average over the corresponding open ball. -/
lemma average_closedBall_eq_m7Avg [Nontrivial E] (g : E → ℝ) (x : E) (r : ℝ) :
    (⨍ y in Metric.closedBall x r, g y ∂volume) = m7Avg g (Metric.ball x r) := by
  unfold m7Avg
  exact setAverage_congr (closedBall_ae_eq_ball x r)

/-- Lebesgue differentiation along the exact radius sequence used by the Campanato
representative. -/
lemma ae_tendsto_m7Avg [Nontrivial E] {g : E → ℝ} (hg : LocallyIntegrable g volume) :
    ∀ᵐ x ∂volume,
      Tendsto (fun n => m7Avg g (Metric.ball x (m7rseq (1 / 2 : ℝ) n)))
        atTop (𝓝 (g x)) := by
  have hseq : Tendsto (m7rseq (1 / 2 : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨m7rseq_tendsto_zero _, ?_⟩
    exact Eventually.of_forall fun n => m7rseq_pos (by norm_num) n
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average
    (μ := (volume : Measure E)) hg 1] with x hx
  have h := hx (ι := ℕ) (l := atTop) (fun _ => x) (m7rseq (1 / 2 : ℝ)) hseq
    (Eventually.of_forall fun n => by
      simp only [Metric.mem_closedBall, dist_self, one_mul]
      exact (m7rseq_pos (by norm_num : (0 : ℝ) < 1 / 2) n).le)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact average_closedBall_eq_m7Avg g x (m7rseq (1 / 2 : ℝ) n)

/-- A function represented by limits of its Campanato ball averages agrees almost
everywhere with the original function on the open unit ball.  Only integrability on
the closed unit ball is needed. -/
lemma ae_eq_of_integrableOn_closedBall_of_tendsto_m7Avg [Nontrivial E]
    {g g' : E → ℝ} (hint : IntegrableOn g (Metric.closedBall (0 : E) 1) volume)
    (hlim : ∀ x ∈ Metric.ball (0 : E) 1,
      Tendsto (fun n => m7Avg g (Metric.ball x (m7rseq (1 / 2 : ℝ) n)))
        atTop (𝓝 (g' x))) :
    g' =ᵐ[volume.restrict (Metric.ball (0 : E) 1)] g := by
  let f : E → ℝ := (Metric.closedBall (0 : E) 1).indicator g
  have hfint : Integrable f volume :=
    hint.integrable_indicator measurableSet_closedBall
  have hfloc : LocallyIntegrable f volume := hfint.locallyIntegrable
  filter_upwards [ae_restrict_of_ae (ae_tendsto_m7Avg (g := f) hfloc),
    ae_restrict_mem measurableSet_ball] with x hx hxa
  have hxclosed : x ∈ Metric.closedBall (0 : E) 1 := Metric.ball_subset_closedBall hxa
  have hfx : f x = g x := by simp [f, hxclosed]
  have hsub : ∀ᶠ n in atTop,
      Metric.closedBall x (m7rseq (1 / 2 : ℝ) n) ⊆ Metric.ball (0 : E) 1 := by
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ),
        Metric.closedBall x r ⊆ Metric.ball (0 : E) 1 :=
      eventually_closedBall_subset (isOpen_ball.mem_nhds hxa)
    exact (m7rseq_tendsto_zero (1 / 2 : ℝ)).eventually hev
  have hxg : Tendsto (fun n => m7Avg g (Metric.ball x (m7rseq (1 / 2 : ℝ) n)))
      atTop (𝓝 (g x)) := by
    rw [← hfx]
    refine hx.congr' ?_
    filter_upwards [hsub] with n hn
    unfold m7Avg
    refine setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun y hy => ?_)
    have hy' : y ∈ Metric.ball (0 : E) 1 := hn (Metric.ball_subset_closedBall hy)
    simp [f, Metric.ball_subset_closedBall hy']
  exact tendsto_nhds_unique (hlim x hxa) hxg

/-- The Campanato decay hypothesis gives an `L²` bound on a fixed Euclidean ball.
Only the upper metric comparison is needed for this local integrability step. -/
lemma memLp_half_of_comparable_decay [Nontrivial E]
    {δ : E → E → ℝ} {B : ℝ} (hB : 0 < B)
    (hδup : ∀ x y, δ x y ≤ B * dist x y)
    {g : E → ℝ} {α A : ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : E) 2)))
    (hdecay : ∀ x ∈ Metric.ball (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ B / 2 →
      ∃ c : ℝ,
        IntegrableOn (fun y => (g y - c) ^ 2) {y | δ x y < r} volume ∧
        Real.sqrt ((r ^ Module.finrank ℝ E)⁻¹ *
          ∫ y in {y | δ x y < r}, (g y - c) ^ 2) ≤ A * r ^ α)
    (x : E) (hx : x ∈ Metric.ball (0 : E) 1) :
    MemLp g 2 (volume.restrict (Metric.ball x (1 / 2 : ℝ))) := by
  obtain ⟨c, hintδ, _⟩ := hdecay x hx (B / 2) (by positivity) le_rfl
  have hsub : Metric.ball x (1 / 2 : ℝ) ⊆ {y | δ x y < B / 2} := by
    intro y hy
    rw [Metric.mem_ball] at hy
    show δ x y < B / 2
    calc
      δ x y ≤ B * dist x y := hδup x y
      _ = B * dist y x := by rw [dist_comm x y]
      _ < B * (1 / 2 : ℝ) := mul_lt_mul_of_pos_left hy hB
      _ = B / 2 := by ring
  have hint := hintδ.mono_set hsub
  have hx0 : dist x 0 < 1 := by simpa only [Metric.mem_ball] using hx
  have hballsub : Metric.ball x (1 / 2 : ℝ) ⊆ Metric.ball (0 : E) 2 := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    calc
      dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
      _ < 1 / 2 + 1 := add_lt_add hy hx0
      _ < 2 := by norm_num
  have hmeas' : AEStronglyMeasurable g (volume.restrict (Metric.ball x (1 / 2 : ℝ))) :=
    hmeas.mono_measure (Measure.restrict_mono hballsub le_rfl)
  have hmeasSub : AEStronglyMeasurable (fun y => g y - c)
      (volume.restrict (Metric.ball x (1 / 2 : ℝ))) :=
    hmeas'.sub aestronglyMeasurable_const
  letI : IsFiniteMeasure (volume.restrict (Metric.ball x (1 / 2 : ℝ))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hmemSub : MemLp (fun y => g y - c) 2
      (volume.restrict (Metric.ball x (1 / 2 : ℝ))) :=
    (memLp_two_iff_integrable_sq hmeasSub).mpr hint
  have hmemConst : MemLp (fun _ : E => c) 2
      (volume.restrict (Metric.ball x (1 / 2 : ℝ))) := memLp_const c
  have heq : (fun y => g y - c) + (fun _ : E => c) = g := by
    funext y
    simp
  rw [← heq]
  exact hmemSub.add hmemConst

/-- The fixed-ball `L²` bounds imply local integrability on the closed unit ball,
including its boundary. -/
lemma locallyIntegrableOn_closedBall_of_comparable_decay [Nontrivial E]
    {δ : E → E → ℝ} {B : ℝ} (hB : 0 < B)
    (hδup : ∀ x y, δ x y ≤ B * dist x y)
    {g : E → ℝ} {α A : ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : E) 2)))
    (hdecay : ∀ x ∈ Metric.ball (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ B / 2 →
      ∃ c : ℝ,
        IntegrableOn (fun y => (g y - c) ^ 2) {y | δ x y < r} volume ∧
        Real.sqrt ((r ^ Module.finrank ℝ E)⁻¹ *
          ∫ y in {y | δ x y < r}, (g y - c) ^ 2) ≤ A * r ^ α) :
    LocallyIntegrableOn g (Metric.closedBall (0 : E) 1) volume := by
  intro y hy
  have hyclosure : y ∈ closure (Metric.ball (0 : E) 1) := by
    rw [closure_ball 0 one_ne_zero]
    exact hy
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp hyclosure (1 / 4 : ℝ) (by norm_num)
  have hmem := memLp_half_of_comparable_decay hB hδup hmeas hdecay x hx
  have hintX : IntegrableOn g (Metric.ball x (1 / 2 : ℝ)) volume := by
    letI : IsFiniteMeasure (volume.restrict (Metric.ball x (1 / 2 : ℝ))) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact hmem.integrable (by norm_num)
  refine ⟨Metric.ball y (1 / 4 : ℝ),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y (by norm_num)), ?_⟩
  apply hintX.mono_set
  apply Metric.ball_subset_ball'
  linarith

/-- Campanato decay gives integrability on the whole closed unit ball. -/
lemma integrableOn_closedBall_of_comparable_decay [Nontrivial E]
    {δ : E → E → ℝ} {B : ℝ} (hB : 0 < B)
    (hδup : ∀ x y, δ x y ≤ B * dist x y)
    {g : E → ℝ} {α A : ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : E) 2)))
    (hdecay : ∀ x ∈ Metric.ball (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ B / 2 →
      ∃ c : ℝ,
        IntegrableOn (fun y => (g y - c) ^ 2) {y | δ x y < r} volume ∧
        Real.sqrt ((r ^ Module.finrank ℝ E)⁻¹ *
          ∫ y in {y | δ x y < r}, (g y - c) ^ 2) ≤ A * r ^ α) :
    IntegrableOn g (Metric.closedBall (0 : E) 1) volume :=
  (locallyIntegrableOn_closedBall_of_comparable_decay hB hδup hmeas hdecay).integrableOn_isCompact
    (isCompact_closedBall 0 1)

/-- Almost-everywhere identification of any representative defined by the Campanato
average limits, using only the original comparable-metric decay hypotheses. -/
lemma ae_eq_of_comparable_decay_of_tendsto_m7Avg [Nontrivial E]
    {δ : E → E → ℝ} {B : ℝ} (hB : 0 < B)
    (hδup : ∀ x y, δ x y ≤ B * dist x y)
    {g g' : E → ℝ} {α A : ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : E) 2)))
    (hdecay : ∀ x ∈ Metric.ball (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ B / 2 →
      ∃ c : ℝ,
        IntegrableOn (fun y => (g y - c) ^ 2) {y | δ x y < r} volume ∧
        Real.sqrt ((r ^ Module.finrank ℝ E)⁻¹ *
          ∫ y in {y | δ x y < r}, (g y - c) ^ 2) ≤ A * r ^ α)
    (hlim : ∀ x ∈ Metric.ball (0 : E) 1,
      Tendsto (fun n => m7Avg g (Metric.ball x (m7rseq (1 / 2 : ℝ) n)))
        atTop (𝓝 (g' x))) :
    g' =ᵐ[volume.restrict (Metric.ball (0 : E) 1)] g :=
  ae_eq_of_integrableOn_closedBall_of_tendsto_m7Avg
    (integrableOn_closedBall_of_comparable_decay hB hδup hmeas hdecay) hlim

/-- **Campanato--Morrey with almost-everywhere identification of the representative.**
This is `m2_campanato_holder_of_comparable` with the additional and final conclusion
`g' =ᵐ[volume.restrict (ball 0 1)] g`; all hypotheses are unchanged. -/
theorem m7_campanato_holder_of_comparable_ae [Nontrivial E]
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
          atTop (𝓝 (g' x))) ∧
      g' =ᵐ[volume.restrict (Metric.ball (0 : E) 1)] g := by
  obtain ⟨g', hhold, hcont, hlim⟩ :=
    m2_campanato_holder_of_comparable hb hB hδlow hδup hα hA hmeas hdecay
  refine ⟨g', hhold, hcont, hlim, ?_⟩
  exact ae_eq_of_comparable_decay_of_tendsto_m7Avg hB hδup hmeas hdecay hlim

section ConeProduct

variable {κ ι : Type} [Fintype κ] [Fintype ι]

/-- **Cone-product Campanato--Morrey with a.e. identification.**  The first three
conclusions are exactly those of `m2_coneProduct_campanato_holder`; the last one is
new and is proved by Euclidean Lebesgue differentiation on the underlying
`RealConeModel`. -/
theorem m7_coneProduct_campanato_holder_ae [Nontrivial (RealConeModel κ ι)]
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
          atTop (𝓝 (g' x))) ∧
      g' =ᵐ[volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1)] g := by
  obtain ⟨g', hhold, hcont, hlim⟩ :=
    m2_coneProduct_campanato_holder β hα hA hmeas hdecay
  refine ⟨g', hhold, hcont, hlim, ?_⟩
  have hB : 0 < ConeProduct.upperConst β :=
    lt_of_lt_of_le zero_lt_one (ConeProduct.one_le_upperConst β)
  have hδup : ∀ x y : RealConeModel κ ι,
      dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ≤
        ConeProduct.upperConst β * dist x y := by
    intro x y
    rw [dist_eq_norm]
    exact (ConeProduct.dist_bounds_uniform (β := β) x y).2
  refine ae_eq_of_comparable_decay_of_tendsto_m7Avg
    (δ := fun x y => dist (ConeProduct.mk x : ConeProduct β ι)
      (ConeProduct.mk y)) (α := α) (A := A) hB hδup hmeas ?_ hlim
  intro x hx r hr hrR
  obtain ⟨c, hi, hs⟩ := hdecay x hx r hr hrR
  rw [m2_coneProduct_preimage_ball_eq] at hi hs
  exact ⟨c, hi, hs⟩

end ConeProduct

end ConicalKahler.Sobolev.ConeCampanatoAE
