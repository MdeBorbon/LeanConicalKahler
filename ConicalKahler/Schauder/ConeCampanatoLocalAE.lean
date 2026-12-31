module

public import ConicalKahler.Schauder.ConeCampanato
public import ConicalKahler.Schauder.ConeCampanatoAE
public import Mathlib.MeasureTheory.Covering.DensityTheorem

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Pointwise symmDiff
open ConicalKahler.Sobolev.M7Campanato
open ConicalKahler
open ConicalKahler.Sobolev.ConeCampanato

namespace ConicalKahler.Sobolev.ConeCampanatoLocalAE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma setAverage_restrict_of_subset {μ : Measure E} {s t : Set E} (hst : s ⊆ t) (f : E → ℝ) :
    ⨍ y in s, f y ∂(μ.restrict t) = ⨍ y in s, f y ∂μ := by
  have hreal : (μ.restrict t).real s = μ.real s := by
    rw [← measureReal_restrict_apply_univ (μ := μ.restrict t) (s := s)]
    rw [Measure.restrict_restrict_of_subset hst]
    rw [measureReal_restrict_apply_univ (μ := μ) (s := s)]
  have hint : (∫ y in s, f y ∂(μ.restrict t)) = ∫ y in s, f y ∂μ := by
    rw [Measure.restrict_restrict_of_subset hst]
  rw [setAverage_eq, setAverage_eq, hreal, hint]


lemma integrableOn_of_integrableOn_sq_sub {f : E → ℝ} {s : Set E} {c : ℝ}
    (hmeas : AEStronglyMeasurable f (volume.restrict s))
    (hfin : volume s < ∞)
    (h : IntegrableOn (fun y => (f y - c) ^ 2) s volume) :
    IntegrableOn f s volume := by
  haveI : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hfin.ne
  have hmem : MemLp (fun y => f y - c) 2 (volume.restrict s) :=
    (memLp_two_iff_integrable_sq (hmeas.sub aestronglyMeasurable_const)).mpr h
  have hint : Integrable (fun y => f y - c) (volume.restrict s) :=
    hmem.integrable (by norm_num)
  have hsum : Integrable (fun y => (f y - c) + c) (volume.restrict s) :=
    hint.add (integrable_const c)
  show Integrable f (volume.restrict s)
  convert hsum using 1
  ext y
  ring


section ConeProduct

variable {κ ι : Type} [Fintype κ] [Fintype ι]

/-- Cone-product Campanato--Morrey for all cone angles `β_a ≤ 1` (the paper's
setting), with almost-everywhere agreement of the representative with `g` on
the unit Euclidean ball.  This is `m2_coneProduct_campanato_holder_le_one`
with one additional conjunct. -/
theorem m2_coneProduct_campanato_holder_le_one_ae [Nontrivial (RealConeModel κ ι)]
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
          atTop (𝓝 (g' x))) ∧
      g' =ᵐ[volume.restrict (Metric.ball (0 : RealConeModel κ ι) 1)] g := by
  obtain ⟨g', hhold, hcont, hspec⟩ :=
    ConicalKahler.Sobolev.ConeCampanato.m2_coneProduct_campanato_holder_le_one
      hβ1 hα hA hmeas hdecay
  refine ⟨g', hhold, hcont, hspec, ?_⟩
  have hb : 0 < ConeProduct.lowerConst β := ConeProduct.lowerConst_pos β
  have hb1 : ConeProduct.lowerConst β ≤ 1 := ConeProduct.lowerConst_le_one β
  have hble : ∀ a, ConeProduct.lowerConst β ≤ (β a).beta := by
    intro a
    exact (ConeProduct.lowerConst_le_min β a).trans (min_le_right _ _)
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
  exact ConicalKahler.Sobolev.ConeCampanatoAE.ae_eq_of_comparable_decay_of_tendsto_m7Avg
    (δ := fun x y => dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y))
    (B := 1) one_pos hδup hmeas hdecay' hspec

end ConeProduct

/-- Single 2D-cone Campanato--Morrey, with almost-everywhere agreement of the
representative with `g` on the unit Euclidean ball.  This is
`m2_coneTwo_campanato_holder` with one additional conjunct. -/
theorem m2_coneTwo_campanato_holder_ae (β : ConeAngle) (hβ1 : β.beta ≤ 1)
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
          atTop (𝓝 (g' x))) ∧
      g' =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)] g := by
  obtain ⟨g', hhold, hcont, hspec⟩ :=
    ConicalKahler.Sobolev.ConeCampanato.m2_coneTwo_campanato_holder
      β hβ1 hα hA hmeas hdecay
  refine ⟨g', hhold, hcont, hspec, ?_⟩
  have hδup : ∀ x y : ℂ, coneDist β.beta x y ≤ 1 * dist x y := by
    intro x y
    rw [dist_eq_norm, one_mul]
    exact coneDist_le_norm_sub β.pos.le hβ1 x y
  exact ConicalKahler.Sobolev.ConeCampanatoAE.ae_eq_of_comparable_decay_of_tendsto_m7Avg
    (E := ℂ) (δ := coneDist β.beta) (B := 1) one_pos hδup hmeas hdecay hspec


section LocalBall

/-- Lebesgue differentiation along scaled dyadic radii on an arbitrary Euclidean ball. -/
theorem ae_tendsto_scaled_dyadic_avg_of_locallyIntegrable [Nontrivial E]
    (x0 : E) {ρ : ℝ} (hρ : 0 < ρ) {g : E → ℝ}
    (hg : LocallyIntegrable g (volume.restrict (Metric.ball x0 ρ))) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x0 ρ)),
      Tendsto (fun n => m7Avg g (Metric.ball x ((ρ * m7rseq (1 / 2) n))))
        atTop (𝓝 (g x)) := by
  classical
  set S : Set E := Metric.ball x0 ρ with hS
  set ν : Measure E := volume.restrict S with hν
  set v : VitaliFamily (volume : Measure E) :=
    IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure E) 1 with hv
  set v' : VitaliFamily ν := v.mono ν Measure.absolutelyContinuous_restrict with hv'
  have hdiff : ∀ᵐ x ∂ν, Tendsto (fun a : Set E => ⨍ y in a, g y ∂ν)
      (v'.filterAt x) (𝓝 (g x)) := v'.ae_tendsto_average (f := g) hg
  have hδlim : Tendsto (fun n : ℕ => ρ * m7rseq (1 / 2 : ℝ) n) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 := (m7rseq_tendsto_zero (1 / 2 : ℝ)).const_mul ρ
      simpa using h0
    · exact Eventually.of_forall fun n => mul_pos hρ (m7rseq_pos (by norm_num) n)
  filter_upwards [hdiff, ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball]
    with x hxlim hxS
  have hxball : x ∈ Metric.ball x0 ρ := hxS
  have hclosed_tendsto :
      Tendsto (fun n : ℕ => Metric.closedBall x (ρ * m7rseq (1 / 2 : ℝ) n)) atTop
        (v.filterAt x) := by
    refine IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt
      (μ := (volume : Measure E)) (K := 1) (x := x)
      (fun _ => x) (fun n => ρ * m7rseq (1 / 2 : ℝ) n) hδlim ?_
    filter_upwards with n
    simp only [Metric.mem_closedBall, dist_self]
    have hpos := (mul_pos hρ (m7rseq_pos (by norm_num : (0 : ℝ) < 1 / 2) n)).le
    nlinarith
  have hclosed_avg : Tendsto
      (fun n : ℕ => ⨍ y in Metric.closedBall x (ρ * m7rseq (1 / 2 : ℝ) n), g y ∂ν)
      atTop (𝓝 (g x)) := hxlim.comp hclosed_tendsto
  have hdist_lt : dist x x0 < ρ := by simpa using hxball
  have hgap : 0 < ρ - dist x x0 := sub_pos.mpr hdist_lt
  have hev : ∀ᶠ n : ℕ in atTop, ρ * m7rseq (1 / 2 : ℝ) n < ρ - dist x x0 := by
    have h0 : Tendsto (fun n : ℕ => ρ * m7rseq (1 / 2 : ℝ) n) atTop (𝓝 (0 : ℝ)) := by
      have := (m7rseq_tendsto_zero (1 / 2 : ℝ)).const_mul ρ
      simpa using this
    exact (tendsto_order.1 h0).2 _ hgap
  have hseq_eq : ∀ᶠ n : ℕ in atTop,
      (⨍ y in Metric.closedBall x (ρ * m7rseq (1 / 2 : ℝ) n), g y ∂ν)
        = m7Avg g (Metric.ball x (ρ * m7rseq (1 / 2 : ℝ) n)) := by
    filter_upwards [hev] with n hn
    have hsub : Metric.closedBall x (ρ * m7rseq (1 / 2 : ℝ) n) ⊆ S := by
      intro y hy
      rw [Metric.mem_closedBall] at hy
      rw [hS, Metric.mem_ball]
      have htri := dist_triangle y x x0
      linarith [hy, hdist_lt.le]
    rw [setAverage_restrict_of_subset hsub (f := g)]
    exact ConicalKahler.Sobolev.ConeCampanatoAE.average_closedBall_eq_m7Avg g x
      (ρ * m7rseq (1 / 2 : ℝ) n)
  exact hclosed_avg.congr' (hseq_eq.mono fun n hn => hn)

/-- Local `L¹` integrability on balls of radius `ρ/2` inside `ball x0 ρ`,
from the local comparable-metric Campanato decay. -/
lemma integrableOn_ball_scaled_of_campanato {δ : E → E → ℝ} {B : ℝ} (hB : 0 < B)
    (hδup : ∀ x y, δ x y ≤ B * dist x y)
    {g : E → ℝ} {α A : ℝ}
    (hmeas : AEStronglyMeasurable g volume)
    {x0 : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hdecay : ∀ x ∈ Metric.ball x0 ρ, ∀ r : ℝ, 0 < r → r ≤ ρ * B / 2 →
      ∃ c : ℝ, IntegrableOn (fun y => (g y - c) ^ 2) {y | δ x y < r} volume ∧
        Real.sqrt ((r ^ Module.finrank ℝ E)⁻¹ *
          ∫ y in {y | δ x y < r}, (g y - c) ^ 2) ≤ A * r ^ α) :
    ∀ x ∈ Metric.ball x0 ρ, IntegrableOn g (Metric.ball x (ρ / 2)) volume := by
  intro x hx
  obtain ⟨c, hint, _⟩ := hdecay x hx (ρ * B / 2) (by positivity) (le_refl _)
  have hsub : Metric.ball x (ρ / 2) ⊆ {y | δ x y < ρ * B / 2} := by
    intro y hy
    rw [Metric.mem_ball] at hy
    show δ x y < ρ * B / 2
    calc δ x y ≤ B * dist x y := hδup x y
      _ = B * dist y x := by rw [dist_comm x y]
      _ < B * (ρ / 2) := mul_lt_mul_of_pos_left hy hB
      _ = ρ * B / 2 := by ring
  have hint' : IntegrableOn (fun y => (g y - c) ^ 2) (Metric.ball x (ρ / 2)) volume :=
    hint.mono_set hsub
  have hmeas' : AEStronglyMeasurable g (volume.restrict (Metric.ball x (ρ / 2))) :=
    hmeas.mono_measure Measure.restrict_le_self
  exact integrableOn_of_integrableOn_sq_sub hmeas' measure_ball_lt_top hint'

/-- Local integrability on `volume.restrict (ball x0 ρ)` from local Campanato decay. -/
lemma locallyIntegrable_restrict_ball_of_campanato {δ : E → E → ℝ} {B : ℝ}
    (hB : 0 < B) (hδup : ∀ x y, δ x y ≤ B * dist x y)
    {g : E → ℝ} {α A : ℝ}
    (hmeas : AEStronglyMeasurable g volume)
    {x0 : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hdecay : ∀ x ∈ Metric.ball x0 ρ, ∀ r : ℝ, 0 < r → r ≤ ρ * B / 2 →
      ∃ c : ℝ, IntegrableOn (fun y => (g y - c) ^ 2) {y | δ x y < r} volume ∧
        Real.sqrt ((r ^ Module.finrank ℝ E)⁻¹ *
          ∫ y in {y | δ x y < r}, (g y - c) ^ 2) ≤ A * r ^ α) :
    LocallyIntegrable g (volume.restrict (Metric.ball x0 ρ)) := by
  classical
  set S : Set E := Metric.ball x0 ρ with hS
  have hbx := integrableOn_ball_scaled_of_campanato (α := α) (A := A) hB hδup hmeas hρ hdecay
  intro y
  rcases lt_trichotomy (dist y x0) ρ with hy_in | hy_eq | hy_out
  · -- y inside the ball
    refine ⟨Metric.ball y (ρ / 2), Metric.ball_mem_nhds y (half_pos hρ), ?_⟩
    have hyS : y ∈ S := by rw [hS]; exact hy_in
    exact (hbx y hyS).restrict
  · -- y on the boundary sphere
    set x : E := x0 + (3 / 4 : ℝ) • (y - x0) with hxdef
    have hxy_norm : ‖y - x0‖ = ρ := by
      have : dist y x0 = ‖y - x0‖ := dist_eq_norm y x0
      linarith
    have hxS : x ∈ S := by
      rw [hS, Metric.mem_ball]
      have hsub : x - x0 = (3 / 4 : ℝ) • (y - x0) := by
        rw [hxdef]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), hxy_norm]
      nlinarith
    have hyx : dist y x = ρ / 4 := by
      have hdiff : y - x = (1 / 4 : ℝ) • (y - x0) := by
        rw [hxdef]
        have : y - (x0 + (3 / 4 : ℝ) • (y - x0)) = (1 / 4 : ℝ) • (y - x0) := by
          module
        exact this
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), hxy_norm]
      ring
    refine ⟨Metric.ball y (ρ / 4), Metric.ball_mem_nhds y (by positivity), ?_⟩
    have hsub : Metric.ball y (ρ / 4) ∩ S ⊆ Metric.ball x (ρ / 2) := by
      intro z hz
      rw [Set.mem_inter_iff] at hz
      rw [Metric.mem_ball] at hz ⊢
      have htri := dist_triangle z y x
      have hzy : dist z y < ρ / 4 := hz.1
      linarith
    have hint : IntegrableOn g (Metric.ball y (ρ / 4) ∩ S) volume :=
      (hbx x hxS).mono_set hsub
    rw [IntegrableOn]
    rw [Measure.restrict_restrict (μ := volume) (t := S) measurableSet_ball]
    exact hint
  · -- y outside the ball
    set s : Set E := Metric.ball y ((dist y x0 - ρ) / 2) with hsdef
    have hrpos : 0 < (dist y x0 - ρ) / 2 := by linarith
    have hs_nhds : s ∈ 𝓝 y := Metric.ball_mem_nhds y hrpos
    refine ⟨s, hs_nhds, ?_⟩
    have hinter : s ∩ S = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      intro hz
      rw [hsdef, Metric.mem_ball] at hz
      have hzS : dist z x0 < ρ := by
        rw [hS, Metric.mem_ball] at hz
        exact hz.2
      have htri : dist y x0 ≤ dist y z + dist z x0 := dist_triangle y z x0
      rw [dist_comm y z] at htri
      linarith [hz.1, hzS]
    have hzero : (volume.restrict S).restrict s = 0 := by
      rw [Measure.restrict_restrict (μ := volume) (t := S) measurableSet_ball, hinter,
        Measure.restrict_empty]
    rw [IntegrableOn, hzero]
    exact integrable_zero_measure

end LocalBall

/-- Local Campanato--Morrey for a metric comparable with the Euclidean distance,
with almost-everywhere agreement of the representative with `g` on the ball. -/
theorem m2_campanato_holder_ball_ae [Nontrivial E]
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
        |g' x - g' y| ≤ ConicalKahler.Sobolev.ConeCampanato.m2CompConst E α b B * A * δ x y ^ α) ∧
      (∀ x ∈ Metric.ball x0 ρ, ContinuousAt g x → g' x = g x) ∧
      (∀ x ∈ Metric.ball x0 ρ,
        Tendsto (fun n => m7Avg g (Metric.ball x (ρ * m7rseq (1 / 2) n)))
          atTop (𝓝 (g' x))) ∧
      g' =ᵐ[volume.restrict (Metric.ball x0 ρ)] g := by
  obtain ⟨g', hhold, hcont, hspec⟩ :=
    ConicalKahler.Sobolev.ConeCampanato.m2_campanato_holder_ball
      hb hB hδlow hδup hα hA x0 hρ hmeas hdecay
  refine ⟨g', hhold, hcont, hspec, ?_⟩
  filter_upwards [ae_tendsto_scaled_dyadic_avg_of_locallyIntegrable x0 hρ
      (locallyIntegrable_restrict_ball_of_campanato hB hδup hmeas hρ hdecay),
    ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball] with x hxlim hxball
  exact tendsto_nhds_unique (hspec x hxball) hxlim

section LocalConeBall

variable {κ ι : Type} [Fintype κ] [Fintype ι]

/-- Local cone-product Campanato--Morrey with a.e. identification on the ball. -/
theorem m2_coneProduct_campanato_holder_ball_ae [Nontrivial (RealConeModel κ ι)]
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
          atTop (𝓝 (g' x))) ∧
      g' =ᵐ[volume.restrict (Metric.ball x0 ρ)] g := by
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
  exact m2_campanato_holder_ball_ae (E := RealConeModel κ ι)
    (δ := fun x y => dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y))
    hb hB hδlow hδup hα hA x0 hρ hmeas hdecay'

/-- Local cone-product Campanato--Morrey for all cone angles `β_a ≤ 1`,
with a.e. identification on the ball. -/
theorem m2_coneProduct_campanato_holder_ball_le_one_ae [Nontrivial (RealConeModel κ ι)]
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
          atTop (𝓝 (g' x))) ∧
      g' =ᵐ[volume.restrict (Metric.ball x0 ρ)] g := by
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
  have hdecay' : ∀ x ∈ Metric.ball x0 ρ, ∀ r : ℝ, 0 < r → r ≤ ρ * 1 / 2 →
        ∃ c : ℝ,
          IntegrableOn (fun y => (g y - c) ^ 2)
            {y | dist (ConeProduct.mk x : ConeProduct β ι)
              (ConeProduct.mk y) < r} volume ∧
          Real.sqrt ((r ^ Module.finrank ℝ (RealConeModel κ ι))⁻¹ *
            ∫ y in {y | dist (ConeProduct.mk x : ConeProduct β ι)
              (ConeProduct.mk y) < r},
                (g y - c) ^ 2) ≤ A * r ^ α := by
    intro x hx r hr hrR
    have hrR' : r ≤ ρ / 2 := by
      calc r ≤ ρ * 1 / 2 := hrR
        _ = ρ / 2 := by ring
    obtain ⟨c, hi, hs⟩ := hdecay x hx r hr hrR'
    rw [m2_coneProduct_preimage_ball_eq] at hi hs
    exact ⟨c, hi, hs⟩
  exact m2_campanato_holder_ball_ae (E := RealConeModel κ ι)
    (δ := fun x y => dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y))
    (B := 1) hb one_pos hδlow hδup hα hA x0 hρ hmeas hdecay'

end LocalConeBall

/-- Local Campanato--Morrey for balls of the single 2D cone, with a.e.
identification on the ball. -/
theorem m2_coneTwo_campanato_holder_ball_ae (β : ConeAngle) (hβ1 : β.beta ≤ 1)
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
          atTop (𝓝 (g' x))) ∧
      g' =ᵐ[volume.restrict (Metric.ball x0 ρ)] g := by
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
  exact m2_campanato_holder_ball_ae (E := ℂ) (δ := coneDist β.beta) (B := 1)
    hb one_pos hδlow hδup hα hA x0 hρ hmeas hdecay'


end ConicalKahler.Sobolev.ConeCampanatoLocalAE
