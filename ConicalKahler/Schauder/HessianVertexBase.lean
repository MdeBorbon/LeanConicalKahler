module

public import ConicalKahler.Schauder.ProductBochner
public import ConicalKahler.Schauder.Regularity
public import ConicalKahler.Schauder.HarmonicBound
public import ConicalKahler.Schauder.Flatten
public import ConicalKahler.Sobolev.Rotation
public import Mathlib.MeasureTheory.Function.Jacobian


@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel Sobolev.Euclidean

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

/-! ### Elementary lemmas -/

theorem scaledNormSq_nonneg' {f : EE → ℝ} {B : Set EE} {r : ℝ} (hr : 0 < r) :
    0 ≤ scaledNormSq f B r := by
  rw [scaledNormSq]
  positivity

theorem sqrt_scaledNormSq_sq' {f : EE → ℝ} {B : Set EE} {r : ℝ} (hr : 0 < r) :
    Real.sqrt (scaledNormSq f B r) ^ 2 = scaledNormSq f B r :=
  Real.sq_sqrt (scaledNormSq_nonneg' hr)

theorem norm_sq_fst_eq {Ω : Set EE} (v : L2Pair volume Ω) :
    ‖v.fst‖ ^ 2 = ∫ x in Ω, (v.fst x) ^ 2 := by
  rw [norm_sq_eq_integral_L2 v.fst]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [Real.norm_eq_abs, sq_abs]

theorem coordIso_preimage_ball (e : RealConeIndex κ ι ≃ Fin d) (p : RealConeModel κ ι) (R : ℝ) :
    coordIso e ⁻¹' ball (coordIso e p) R = ball p R := by
  ext y
  simp only [mem_preimage, mem_ball]
  rw [(coordIso e).dist_map]

theorem ae_regular_model (e : RealConeIndex κ ι ≃ Fin d) :
    ∀ᵐ y : RealConeModel κ ι, ∀ a, y.cone a ≠ 0 := by
  have h := (coordIso e).measurePreserving.quasiMeasurePreserving.ae (ae_regular (ι := ι) e)
  filter_upwards [h] with y hy
  simpa using hy

theorem IsRep.restrict' {e : RealConeIndex κ ι ≃ Fin d} {Ω Ω' : Set EE} (hΩ'Ω : Ω' ⊆ Ω)
    {v : L2Pair volume Ω} {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    IsRep e (L2Pair.restrict hΩ'Ω v) U where
  ae_eq := by
    filter_upwards [restrictLp_ae hΩ'Ω v.fst,
      ae_restrict_of_ae_restrict_of_subset hΩ'Ω hU.ae_eq] with x h1 h2
    change (restrictLp hΩ'Ω v.fst : EE → ℝ) x = _
    rw [h1, h2]
  contDiffOn := hU.contDiffOn.mono (fun y hy => ⟨hΩ'Ω hy.1, hy.2⟩)



namespace HessPartial

/-! ### A measurability lemma for indicator functions of continuous-on-open functions -/

theorem measurable_indicator_of_continuousOn {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {O : Set X} (hO : IsOpen O) {g : X → ℝ} (hg : ContinuousOn g O) :
    Measurable (O.indicator g) := by
  classical
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap (O.indicator g) (MeasurableSpace.generateFrom {s | IsOpen s}) ≤ _
  rw [MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro t ⟨U, hU, rfl⟩
  have hpre : (O.indicator g) ⁻¹' U = (O ∩ g ⁻¹' U) ∪ (Oᶜ ∩ if (0 : ℝ) ∈ U then univ else ∅) := by
    ext x
    by_cases hx : x ∈ O <;> simp [hx]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · exact (hg.isOpen_inter_preimage hO hU).measurableSet
  · by_cases h0 : (0 : ℝ) ∈ U
    · simp [h0, hO.measurableSet.compl]
    · simp [h0]

/-! ### Measurability of `polarOf` -/

theorem measurable_polarOf : Measurable (polarOf : RealConeModel κ ι → PolarPoint κ ι) := by
  have h : (polarOf : RealConeModel κ ι → PolarPoint κ ι) =
      fun y (k : ConeVar κ ι) => polarOf y k := rfl
  rw [h]
  refine measurable_pi_iff.mpr fun k => ?_
  cases k with
  | r a =>
      show Measurable fun y : RealConeModel κ ι => ‖((y.cone a) : ℂ)‖
      have hcont : Continuous fun y : RealConeModel κ ι => ‖((y.cone a) : ℂ)‖ :=
        continuous_norm.comp (continuous_cone a)
      exact hcont.measurable
  | θ a =>
      show Measurable fun y : RealConeModel κ ι => Complex.arg (y.cone a)
      have hcont : Continuous fun y : RealConeModel κ ι => y.cone a := continuous_cone a
      exact Complex.measurable_arg.comp hcont.measurable
  | s i =>
      show Measurable fun y : RealConeModel κ ι => y.eucl i
      exact (PiLp.continuous_apply 2 (fun _ : RealConeIndex κ ι => ℝ) (Sum.inr i)).measurable

/-! ### `pd` is the derivative along a coordinate direction -/

theorem pd_eq_fderiv {F : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (hc : DifferentiableAt ℝ F c) (k : ConeVar κ ι) :
    pd k F c = fderiv ℝ F c (Pi.single k (1 : ℝ)) := by
  unfold pd
  have hfun : (fun t : ℝ => F (Function.update c k t)) =
      fun t => F (c + (t - c k) • (Pi.single k (1 : ℝ) : PolarPoint κ ι)) := by
    funext t
    congr 1
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hfun]
  have hγ : HasDerivAt (fun t : ℝ => c + (t - c k) • (Pi.single k (1 : ℝ) : PolarPoint κ ι))
      (Pi.single k (1 : ℝ) : PolarPoint κ ι) (c k) := by
    have h := ((hasDerivAt_id (c k)).sub_const (c k)).smul_const
      (Pi.single k (1 : ℝ) : PolarPoint κ ι)
    simpa using h.const_add c
  exact (hc.hasFDerivAt.comp_hasDerivAt_of_eq (c k) hγ (by simp)).deriv

theorem continuousOn_pd {O : Set (PolarPoint κ ι)} (hO : IsOpen O) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {F : PolarPoint κ ι → ℝ} (hF : ContDiffOn ℝ n F O) (k : ConeVar κ ι) :
    ContinuousOn (fun c => pd k F c) O := by
  have hfd : ContinuousOn (fderiv ℝ F) O := hF.continuousOn_fderiv_of_isOpen hO hn
  have heval : ContinuousOn (fun c => fderiv ℝ F c (Pi.single k (1 : ℝ))) O :=
    hfd.clm_apply continuousOn_const
  refine heval.congr ?_
  intro c hc
  exact pd_eq_fderiv ((hF.contDiffAt (hO.mem_nhds hc)).differentiableAt (by
    intro h; rw [h] at hn; exact absurd hn (by norm_num))) k

theorem contDiffOn_one_pd {O : Set (PolarPoint κ ι)} (hO : IsOpen O)
    {F : PolarPoint κ ι → ℝ} (hF : ContDiffOn ℝ 2 F O) (k : ConeVar κ ι) :
    ContDiffOn ℝ 1 (fun c => pd k F c) O := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ F) O := hF.fderiv_of_isOpen hO (by norm_num)
  have heval : ContDiffOn ℝ 1 (fun c => fderiv ℝ F c (Pi.single k (1 : ℝ))) O :=
    hfd.clm_apply contDiffOn_const
  refine heval.congr ?_
  intro c hc
  exact pd_eq_fderiv ((hF.contDiffAt (hO.mem_nhds hc)).differentiableAt (by norm_num)) k

theorem continuousOn_d2Op_apply {O : Set (PolarPoint κ ι)} (hO : IsOpen O)
    (hr : ∀ c ∈ O, ∀ a, c (.r a) ≠ 0) {β : κ → ConeAngle} {F : PolarPoint κ ι → ℝ}
    (hF : ContDiffOn ℝ 2 F O) (D : D2Op β ι) :
    ContinuousOn (fun c => D.apply F c) O := by
  have hc1 : ∀ k : ConeVar κ ι, ContDiffOn ℝ 1 (fun c => pd k F c) O := fun k =>
    contDiffOn_one_pd hO hF k
  have hc2 : ∀ k l : ConeVar κ ι, ContinuousOn (fun c => pd k (pd l F) c) O := fun k l =>
    continuousOn_pd hO (n := 1) le_rfl (hc1 l) k
  have hcont_r : ∀ a : κ, ContinuousOn (fun c : PolarPoint κ ι => c (.r a)) O := fun a =>
    (continuous_apply _).continuousOn
  have hinv : ∀ a : κ, ContinuousOn (fun c : PolarPoint κ ι => (c (.r a))⁻¹) O := fun a =>
    (hcont_r a).inv₀ (fun c hc => hr c hc a)
  cases D with
  | ss i j => exact hc2 (.s i) (.s j)
  | rs a i => exact hc2 (.r a) (.s i)
  | θs a i => exact (hinv a).mul (hc2 (.θ a) (.s i))
  | rr a b _ => exact hc2 (.r a) (.r b)
  | θθ a b _ =>
      have h1 : ContinuousOn (fun c : PolarPoint κ ι => (c (.r a) * c (.r b))⁻¹) O :=
        ((hcont_r a).mul (hcont_r b)).inv₀ (fun c hc => mul_ne_zero (hr c hc a) (hr c hc b))
      exact h1.mul (hc2 (.θ a) (.θ b))
  | rθ a b _ => exact (hinv b).mul (hc2 (.r a) (.θ b))
  | lap a =>
      have h1 : ContinuousOn (fun c => pd (.r a) (pd (.r a) F) c) O := hc2 (.r a) (.r a)
      have h2 : ContinuousOn (fun c => (c (.r a))⁻¹ * pd (.r a) F c) O :=
        (hinv a).mul (continuousOn_pd hO (n := 2) (by norm_num) hF (.r a))
      have h3 : ContinuousOn
          (fun c : PolarPoint κ ι => ((β a).beta * c (.r a))⁻¹ ^ 2 *
            pd (.θ a) (pd (.θ a) F) c) O := by
        have hβ : ContinuousOn (fun c : PolarPoint κ ι => ((β a).beta * c (.r a))⁻¹ ^ 2) O :=
          ((continuousOn_const.mul (hcont_r a)).inv₀
            (fun c hc => mul_ne_zero (β a).pos.ne' (hr c hc a))).pow 2
        exact hβ.mul (hc2 (.θ a) (.θ a))
      exact (h1.add h2).add h3
  | rrPure a _ => exact hc2 (.r a) (.r a)
  | θθPure a _ =>
      have h1 : ContinuousOn (fun c : PolarPoint κ ι => (c (.r a))⁻¹ ^ 2) O := (hinv a).pow 2
      exact h1.mul (hc2 (.θ a) (.θ a))
  | rθPure a _ => exact (hinv a).mul (hc2 (.r a) (.θ a))


/-! ### A.e. strong measurability of `D.eval U` for a representative -/

theorem aestronglyMeasurable_d2Op_eval [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set EE} (hΩ : IsOpen Ω) {v : L2Pair volume Ω}
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) (D : D2Op β ι) :
    AEStronglyMeasurable (fun y : RealConeModel κ ι => D.eval U y)
      (volume.restrict (coordIso e ⁻¹' Ω)) := by
  classical
  set O : Set (PolarPoint κ ι) :=
    {c | (∀ a, 0 < c (.r a)) ∧ coordIso e c.toModel ∈ Ω} with hOdef
  have hO : IsOpen O := by
    have h1 : IsOpen {c : PolarPoint κ ι | ∀ a, 0 < c (.r a)} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun a =>
        isOpen_lt continuous_const (continuous_apply (ConeVar.r a))
    have h2 : IsOpen {c : PolarPoint κ ι | coordIso e c.toModel ∈ Ω} := by
      have hcont : Continuous fun c : PolarPoint κ ι => coordIso e c.toModel :=
        (coordIso e).continuous.comp
          (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 0)).continuous
      exact hΩ.preimage hcont
    exact h1.inter h2
  have hr : ∀ c ∈ O, ∀ a, c (.r a) ≠ 0 := fun c hc a => (hc.1 a).ne'
  have hFcd : ContDiffOn ℝ 2 (fun c : PolarPoint κ ι => U c.toModel) O := by
    have hf : ContDiffOn ℝ 2 (fun c : PolarPoint κ ι => PolarPoint.toModel c) O :=
      (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffOn.mono (subset_univ O)
    refine hU.contDiffOn.comp hf fun c hc => ?_
    refine ⟨hc.2, fun a => ?_⟩
    rw [PolarPoint.cone_toModel]
    exact polarMap_ne_zero (x := (c (.r a), c (.θ a))) (hc.1 a)
  have hcont := continuousOn_d2Op_apply hO hr hFcd D
  have hE : Measurable (O.indicator (fun c : PolarPoint κ ι => D.apply (fun c' => U c'.toModel) c)) :=
    measurable_indicator_of_continuousOn hO hcont
  have hcomp : Measurable (fun y : RealConeModel κ ι =>
      (O.indicator (fun c : PolarPoint κ ι => D.apply (fun c' => U c'.toModel) c)) (polarOf y)) :=
    hE.comp measurable_polarOf
  refine (hcomp.aestronglyMeasurable).congr ?_
  have hreg : ∀ᵐ y ∂volume.restrict (coordIso e ⁻¹' Ω), y ∈ regularModel κ ι :=
    ae_restrict_of_ae (ae_regular_model e)
  have hOp : MeasurableSet (coordIso e ⁻¹' Ω : Set (RealConeModel κ ι)) :=
    (hΩ.preimage (coordIso e).continuous).measurableSet
  filter_upwards [hreg, ae_restrict_mem hOp] with y hyreg hyΩ
  have hmemO : polarOf y ∈ O := by
    refine ⟨fun a => ?_, ?_⟩
    · exact polarOf_r_pos hyreg a
    · have h' : (polarOf y).toModel = y := polarOf_toModel y
      rw [h']
      exact hyΩ
  have hval : (O.indicator (fun c : PolarPoint κ ι => D.apply (fun c' => U c'.toModel) c)) (polarOf y)
      = D.apply (fun c' => U c'.toModel) (polarOf y) := Set.indicator_of_mem hmemO _
  rw [hval]
  rfl


/-! ### Volume of model balls -/

theorem volume_ball_model [NeZero d] (e : RealConeIndex κ ι ≃ Fin d)
    (x : RealConeModel κ ι) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : RealConeModel κ ι) 1) := by
  have hc : Fintype.card (RealConeIndex κ ι) = d := by
    rw [← Fintype.card_fin d]
    exact Fintype.card_congr e
  have : Nonempty (RealConeIndex κ ι) :=
    Fintype.card_pos_iff.mp (by rw [hc]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  have : Nontrivial (RealConeModel κ ι) := inferInstance
  rw [Measure.addHaar_ball volume x hr]
  have hfin : Module.finrank ℝ (RealConeModel κ ι) = d := by
    rw [finrank_euclideanSpace, hc]
  rw [hfin]

/-! ### The harmonic case of `hessian_bound` -/

/-- The harmonic case (`F = 0`) of `hessian_bound`, deduced from the black-box statement of
`harmonic_bound`. -/
theorem swarm_hessian_bound_harmonic [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    (hbound : ∃ C : ℝ, ∀ (p : RealConeModel κ ι) (R : ℝ)
      (h : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
      p ∈ regularModel κ ι → 0 < R →
      (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
      |U p| ≤ C * √(scaledNormSq (h.fst : EE → ℝ) (ball (coordIso e p) R) R) ∧
      ‖fderiv ℝ U p‖ ≤ C * R⁻¹ * √(scaledNormSq (h.fst : EE → ℝ) (ball (coordIso e p) R) R) ∧
      ∀ D : D2Op β ι, |D.eval U p| ≤
        C * R⁻¹ ^ 2 * √(scaledNormSq (h.fst : EE → ℝ) (ball (coordIso e p) R) R)) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ)
      (v : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ), 0 < R →
      (coneCoeff β e).IsWeakSolution 0 v → IsRep e v U → ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) (ball p (c * R)) ∧
      ∫ y in ball p (c * R), D.eval U y ^ 2 ≤ C * (R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
  classical
  obtain ⟨C₀, hC₀⟩ := hbound
  set C₁ : ℝ := max C₀ 0 with hC₁def
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  have hC₀C₁ : C₀ ≤ C₁ := le_max_left _ _
  set volU : ℝ := (volume (ball (0 : RealConeModel κ ι) 1)).toReal with hvolUdef
  have hvolU0 : 0 ≤ volU := ENNReal.toReal_nonneg
  refine ⟨C₁ ^ 2 * 16 * volU, 1 / 2, by norm_num, ?_⟩
  intro p R v U hR hv hU D
  set s : ℝ := R / 2 with hsdef
  have hs : 0 < s := by rw [hsdef]; linarith
  -- volume finiteness
  have hvol_fin : volume (ball p (1 / 2 * R)) ≠ (⊤ : ℝ≥0∞) := by
    rw [volume_ball_model e p (by nlinarith)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top.ne)
  have hvolB_fin : volume (ball (0 : RealConeModel κ ι) 1) ≠ (⊤ : ℝ≥0∞) := measure_ball_lt_top.ne
  -- the pointwise estimate at a.e. point
  set K : ℝ := C₁ ^ 2 * (s⁻¹ ^ 2) ^ 2 * ((s ^ d)⁻¹ * ‖v.fst‖ ^ 2) with hKdef
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    have h1 : 0 ≤ s⁻¹ ^ 2 := by positivity
    positivity
  have hpoint : ∀ y ∈ ball p (1 / 2 * R), y ∈ regularModel κ ι →
      (D.eval U y) ^ 2 ≤ K := by
    intro y hy hyreg
    have hsub : ball (coordIso e y) s ⊆ ball (coordIso e p) R := by
      intro x hx
      rw [mem_ball] at hx ⊢
      have h1 : dist (coordIso e y) (coordIso e p) = dist y p := (coordIso e).dist_map y p
      have h2 : dist y p < 1 / 2 * R := by
        have := hy
        rwa [mem_ball] at this
      calc dist x (coordIso e p)
          ≤ dist x (coordIso e y) + dist (coordIso e y) (coordIso e p) := dist_triangle _ _ _
        _ < s + 1 / 2 * R := by rw [h1]; linarith
        _ = R := by rw [hsdef]; ring
    set h' : L2Pair volume (ball (coordIso e y) s) := L2Pair.restrict hsub v with h'def
    have hh : (coneCoeff β e).IsWeakSolution 0 h' := by
      have h1 := hv.restrict hsub
      simpa using h1
    have hU' : IsRep e h' U := hU.restrict' hsub
    have hb := hC₀ y s h' U hyreg hs hh hU'
    have hD := hb.2.2 D
    -- the scaled norm bound
    have hS_eq : scaledNormSq (h'.fst : EE → ℝ) (ball (coordIso e y) s) s =
        (s ^ d)⁻¹ * ∫ x in ball (coordIso e y) s, (v.fst x) ^ 2 := by
      rw [scaledNormSq]
      congr 1
      refine integral_congr_ae ?_
      have hfst : (h'.fst : EE → ℝ) =ᵐ[volume.restrict (ball (coordIso e y) s)]
          (v.fst : EE → ℝ) := by
        have := restrictLp_ae hsub v.fst
        simpa [h', L2Pair.restrict_fst] using this
      filter_upwards [hfst] with x hx
      rw [hx]
    have hint_le : ∫ x in ball (coordIso e y) s, (v.fst x) ^ 2 ≤ ‖v.fst‖ ^ 2 := by
      rw [norm_sq_fst_eq v]
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun x => sq_nonneg _) hsub.eventuallyLE
      exact (Lp.memLp v.fst).integrable_sq
    have hS_le : scaledNormSq (h'.fst : EE → ℝ) (ball (coordIso e y) s) s ≤
        (s ^ d)⁻¹ * ‖v.fst‖ ^ 2 := by
      rw [hS_eq]
      have hsd : 0 ≤ (s ^ d)⁻¹ := by positivity
      exact mul_le_mul_of_nonneg_left hint_le hsd
    have hS0 : 0 ≤ scaledNormSq (h'.fst : EE → ℝ) (ball (coordIso e y) s) s :=
      scaledNormSq_nonneg' hs
    have hstep : |D.eval U y| ≤ C₁ * (s⁻¹ ^ 2) *
        √(scaledNormSq (h'.fst : EE → ℝ) (ball (coordIso e y) s) s) := by
      refine hD.trans ?_
      have h1 : C₀ * (s⁻¹ ^ 2) *
          √(scaledNormSq (h'.fst : EE → ℝ) (ball (coordIso e y) s) s) ≤
          C₁ * (s⁻¹ ^ 2) * √(scaledNormSq (h'.fst : EE → ℝ) (ball (coordIso e y) s) s) := by
        have ha : 0 ≤ s⁻¹ ^ 2 := by positivity
        have hb' : 0 ≤ √(scaledNormSq (h'.fst : EE → ℝ) (ball (coordIso e y) s) s) :=
          Real.sqrt_nonneg _
        gcongr
      exact h1
    have hsq : (D.eval U y) ^ 2 ≤ C₁ ^ 2 * (s⁻¹ ^ 2) ^ 2 *
        ((s ^ d)⁻¹ * ‖v.fst‖ ^ 2) := by
      have h2 := pow_le_pow_left₀ (abs_nonneg (D.eval U y)) hstep 2
      rw [sq_abs] at h2
      refine h2.trans ?_
      rw [mul_pow, mul_pow, sqrt_scaledNormSq_sq' hs]
      have hfactor : 0 ≤ C₁ ^ 2 * (s⁻¹ ^ 2) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left hS_le hfactor
    exact hsq
  -- a.e. bound on the ball
  have hae : ∀ᵐ y ∂(volume.restrict (ball p (1 / 2 * R))), (D.eval U y) ^ 2 ≤ K := by
    filter_upwards [ae_restrict_of_ae (ae_regular_model e), ae_restrict_mem measurableSet_ball]
      with y hyreg hyball
    exact hpoint y hyball hyreg
  -- measurability
  have hmeas : AEStronglyMeasurable (fun y : RealConeModel κ ι => D.eval U y ^ 2)
      (volume.restrict (ball p (1 / 2 * R))) := by
    have hm0 : AEStronglyMeasurable (fun y : RealConeModel κ ι => D.eval U y)
        (volume.restrict (coordIso e ⁻¹' ball (coordIso e p) R)) :=
      aestronglyMeasurable_d2Op_eval β e isOpen_ball hU D
    have hsub' : ball p (1 / 2 * R) ⊆ coordIso e ⁻¹' ball (coordIso e p) R := by
      rw [coordIso_preimage_ball]
      exact ball_subset_ball (by nlinarith)
    have hm1 : AEStronglyMeasurable (fun y : RealConeModel κ ι => D.eval U y)
        (volume.restrict (ball p (1 / 2 * R))) :=
      hm0.mono_measure (Measure.restrict_mono hsub' le_rfl)
    exact hm1.pow 2
  -- integrability
  have hIntK : Integrable (fun _ : RealConeModel κ ι => K)
      (volume.restrict (ball p (1 / 2 * R))) := by
    have h := integrableOn_const (μ := volume) (s := ball p (1 / 2 * R)) (C := K) hvol_fin (by simp)
    simpa [IntegrableOn] using h
  have hInt_sq : Integrable (fun y : RealConeModel κ ι => (D.eval U y) ^ 2)
      (volume.restrict (ball p (1 / 2 * R))) := by
    refine Integrable.mono' hIntK hmeas ?_
    filter_upwards [hae] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hy
  refine ⟨hInt_sq, ?_⟩
  have hmono : ∫ y in ball p (1 / 2 * R), (D.eval U y) ^ 2 ≤
      ∫ y in ball p (1 / 2 * R), K :=
    integral_mono_ae hInt_sq hIntK hae
  refine hmono.trans ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def]
  -- compute the volume
  rw [volume_ball_model e p (by nlinarith)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [hvolUdef]
  -- now pure algebra
  rw [hKdef, hsdef]
  have hR0 : R ≠ 0 := hR.ne'
  field_simp
  ring_nf
  apply le_of_eq
  ring

end HessPartial
theorem m9_isRep_contDiffOn_comp [NeZero d] (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set EE}
    {v : L2Pair volume Ω} {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    ContDiffOn ℝ 2 (fun x => U ((coordIso e).symm x)) (Ω \ coneSingular e) := by
  apply hU.contDiffOn.comp (coordIso e).symm.contDiff.contDiffOn
  intro x hx
  constructor
  · rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
    exact hx.1
  · intro a ha
    apply hx.2
    rw [coneSingular_eq]
    exact ⟨a, by simpa using ha⟩

/-- The classical gradient of an `IsRep` representative agrees a.e. with the weak
gradient in its `L2Pair`. -/
theorem m9_isRep_gradient_ae [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set EE} (hΩ : IsOpen Ω)
    {F : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω}
    (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    (fun x => gradient (fun y => U ((coordIso e).symm y)) x) =ᵐ[volume.restrict Ω]
      (fun x => v.snd x) := by
  let u : EE → ℝ := fun x => U ((coordIso e).symm x)
  let S : Set EE := Ω \ coneSingular e
  have hS : IsOpen S := isOpen_regularPart e hΩ
  have hSΩ : S ⊆ Ω := sdiff_subset
  have huS : ContDiffOn ℝ 2 u S := by
    simpa only [u, S] using m9_isRep_contDiffOn_comp e hU
  have hu1 : ContDiffOn ℝ 1 u S := huS.of_le (by norm_num)
  have hdu : ContinuousOn (fderiv ℝ u) S :=
    hu1.continuousOn_fderiv_of_isOpen hS le_rfl
  have hclassCont (i : Fin d) : ContinuousOn
      (fun x => fderiv ℝ u x (EuclideanSpace.single i 1)) S :=
    hdu.clm_apply continuousOn_const
  have hclass (i : Fin d) : HasWeakPartialDeriv i
      (fun x => fderiv ℝ u x (EuclideanSpace.single i 1)) u S := by
    intro φ hφc hφs hφS
    let hφ : IsTestFn S φ := ⟨hφc, hφs, hφS⟩
    simpa [hφ] using
      (setIntegral_mul_fderiv_eq_neg_of_contDiffOn (Ω := S) hS (Subset.refl S)
        hu1 hφ (EuclideanSpace.single i 1))
  have haeS : (v.fst : EE → ℝ) =ᵐ[volume.restrict S] u := by
    change ∀ᵐ x ∂volume.restrict S, (v.fst : EE → ℝ) x = u x
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSΩ hU.ae_eq] with x hx
    exact hx
  have hweak (i : Fin d) : HasWeakPartialDeriv i (fun x => v.snd x i) u S := by
    have h := (hasWeakPartialDeriv_of_mem_W12 (v := v) hv.1 i).restrict hSΩ
    intro φ hφc hφs hφS
    have h' := h φ hφc hφs hφS
    have hleft : (∫ x in S, (v.fst : EE → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in S, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      filter_upwards [haeS] with x hx
      rw [hx]
    rw [hleft] at h'
    exact h'
  have hlocSnd (i : Fin d) : LocallyIntegrableOn (fun x => v.snd x i) S volume := by
    have hmem : MemLp (fun x => v.snd x i) 2 (volume.restrict Ω) := memLp_snd_apply v i
    have hloc : LocallyIntegrableOn (fun x => v.snd x i) Ω volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict (hmem.locallyIntegrable (by norm_num))
    exact hloc.mono_set hSΩ
  have hae (i : Fin d) : ∀ᵐ x ∂volume, x ∈ S →
      fderiv ℝ u x (EuclideanSpace.single i 1) = v.snd x i := by
    let a : EE → ℝ := fun x => fderiv ℝ u x (EuclideanSpace.single i 1)
    let b : EE → ℝ := fun x => v.snd x i
    have hloca : LocallyIntegrableOn a S volume := by
      exact (hclassCont i).locallyIntegrableOn hS.measurableSet
    have hlocb : LocallyIntegrableOn b S volume := hlocSnd i
    have hloc : LocallyIntegrableOn (a - b) S volume := hloca.sub hlocb
    have hzero : ∀ (g : EE → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ S →
        ∫ x, g x • (a - b) x = 0 := by
      intro g hg hgcomp hgS
      have hc := hclass i g hg hgcomp hgS
      have hw := hweak i g hg hgcomp hgS
      have hleft : (∫ x in S, u x * fderiv ℝ g x (EuclideanSpace.single i 1)) =
          ∫ x in S, (v.fst : EE → ℝ) x * fderiv ℝ g x (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        filter_upwards [haeS] with x hx
        rw [hx]
      rw [hleft] at hc
      have hright : (∫ x in S, a x * g x) = ∫ x in S, b x * g x := by
        dsimp [a, b]
        linarith
      have hout : ∀ x, x ∉ S → g x • (a - b) x = 0 := by
        intro x hx
        have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hgS h))
        rw [hgx]
        simp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
      have hIntA : IntegrableOn (fun x => g x * a x) S volume := by
        have h : IntegrableOn
            (fun x => fderiv ℝ u x (EuclideanSpace.single i 1) * g x) S volume :=
          (integrable_mul_of_continuousOn (μ := volume) hS (hclassCont i)
            hg.continuous hgS hgcomp).integrableOn
        simpa only [a, mul_comm] using h
      have hIntB : IntegrableOn (fun x => g x * b x) S volume := by
        have hbmem : MemLp b 2 (volume.restrict S) := by
          exact (memLp_snd_apply v i).mono_measure (Measure.restrict_mono hSΩ le_rfl)
        have hgmem : MemLp g 2 (volume.restrict S) :=
          (hg.continuous.memLp_of_hasCompactSupport (μ := volume) hgcomp).restrict S
        exact integrable_mul_of_memLp_two hgmem hbmem
      simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
      rw [integral_sub hIntA hIntB]
      have hright' : (∫ x in S, g x * a x) = ∫ x in S, g x * b x := by
        simpa only [mul_comm] using hright
      rw [hright', sub_self]
    have h := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hzero
    filter_upwards [h] with x hx
    intro hxS
    have hx' := hx hxS
    simp only [Pi.sub_apply, sub_eq_zero] at hx'
    simpa only [a, b] using hx'
  have hgrad : ∀ᵐ x ∂volume, x ∈ S → gradient u x = v.snd x := by
    have hall : ∀ᵐ x ∂volume, ∀ i : Fin d, x ∈ S →
        fderiv ℝ u x (EuclideanSpace.single i 1) = v.snd x i := ae_all_iff.mpr hae
    filter_upwards [hall] with x hx
    intro hxS
    ext i
    rw [gradient_apply_single]
    exact hx i hxS
  filter_upwards [ae_restrict_of_ae hgrad, ae_restrict_of_ae (ae_notMem_coneSingular e),
    ae_restrict_mem hΩ.measurableSet] with x hx hxSing hxΩ
  apply hx
  exact ⟨hxΩ, hxSing⟩

/-- The representative of an `IsRep` is square integrable on its domain. -/
theorem m9_isRep_memLp [NeZero d] (_β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set EE}
    {v : L2Pair volume Ω} {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    MemLp (fun x => U ((coordIso e).symm x)) 2 (volume.restrict Ω) :=
  (memLp_congr_ae hU.ae_eq).mp (Lp.memLp v.fst)

/-- The classical gradient of an `IsRep` representative is square integrable. -/
theorem m9_isRep_memLp_gradient [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set EE} (hΩ : IsOpen Ω)
    {F : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω}
    (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    MemLp (gradient (fun y => U ((coordIso e).symm y))) 2 (volume.restrict Ω) :=
  (memLp_congr_ae (m9_isRep_gradient_ae β e hΩ hv hU)).mpr (Lp.memLp v.snd)

/-- An `IsRep` weak solution is its own classical pair. -/
theorem m9_isRep_eq_classicalPair [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set EE} (hΩ : IsOpen Ω)
    {F : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω}
    (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    let u : EE → ℝ := fun x => U ((coordIso e).symm x)
    let hu : MemLp u 2 (volume.restrict Ω) := m9_isRep_memLp β e hU
    let hg : MemLp (gradient u) 2 (volume.restrict Ω) := m9_isRep_memLp_gradient β e hΩ hv hU
    v = classicalPair hu hg := by
  dsimp only
  let u : EE → ℝ := fun x => U ((coordIso e).symm x)
  let hu : MemLp u 2 (volume.restrict Ω) := m9_isRep_memLp β e hU
  let hg : MemLp (gradient u) 2 (volume.restrict Ω) := m9_isRep_memLp_gradient β e hΩ hv hU
  apply L2Pair.ext volume
  · apply Lp.ext
    filter_upwards [hU.ae_eq, hu.coeFn_toLp] with x hx1 hx2
    rw [classicalPair_fst, hx2]
    exact hx1
  · apply Lp.ext
    filter_upwards [m9_isRep_gradient_ae β e hΩ hv hU, hg.coeFn_toLp] with x hx1 hx2
    rw [classicalPair_snd, hx2]
    exact hx1.symm

/-- An `IsRep` weak solution satisfies the paper Laplacian equation pointwise on the
regular part when its right-hand side is continuous there. -/
theorem m9_isRep_paperLaplacian [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set EE} (hΩ : IsOpen Ω)
    {v : L2Pair volume Ω} {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U)
    {f : EE → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hfc : ContinuousOn f (Ω \ coneSingular e))
    (hv : (coneCoeff β e).IsWeakSolution (hf.toLp f) v)
    {c : PolarPoint κ ι} (hc : ∀ a, 0 < c (.r a))
    (hcΩ : coordIso e c.toModel ∈ Ω) :
    -paperLaplacian β (fun c' => U c'.toModel) c = f (coordIso e c.toModel) := by
  let u : EE → ℝ := fun x => U ((coordIso e).symm x)
  let hu : MemLp u 2 (volume.restrict Ω) := m9_isRep_memLp β e hU
  let hg : MemLp (gradient u) 2 (volume.restrict Ω) :=
    m9_isRep_memLp_gradient β e hΩ hv hU
  have hpair : v = classicalPair hu hg := by
    dsimp only [hu, hg, u]
    exact m9_isRep_eq_classicalPair β e hΩ hv hU
  have huS : ContDiffOn ℝ 2 u (Ω \ coneSingular e) := by
    simpa only [u] using m9_isRep_contDiffOn_comp e hU
  have hw : (coneCoeff β e).IsWeakSolution (hf.toLp f) (classicalPair hu hg) := by
    rwa [← hpair]
  have h := cone_classical_of_isWeakSolution β e hΩ huS hu hg hf hfc hw hc hcΩ
  simpa only [u, LinearIsometryEquiv.symm_apply_apply] using h

/-- Scaled Caccioppoli for the classical gradient of an `IsRep` weak solution. -/
theorem m9_caccioppoli_isRep [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)}
    (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧
      (coneCoeff β e).lam *
          ∫ x in ball (coordIso e p) (R / 2),
            ‖gradient (fun y => U ((coordIso e).symm y)) x‖ ^ 2 ≤
        (R / 2) ^ 2 * ‖F‖ ^ 2 +
          (1 + 4 * (coneCoeff β e).Λ * Γ ^ 2) / (R / 2) ^ 2 * ‖v.fst‖ ^ 2 := by
  obtain ⟨Γ, hΓ, hcac⟩ := exists_caccioppoli_ball_scaled (d := d)
  refine ⟨Γ, hΓ, ?_⟩
  let q : EE := coordIso e p
  let u : EE → ℝ := fun x => U ((coordIso e).symm x)
  have hR2 : 0 < R / 2 := by positivity
  have hsub : ball q (2 * (R / 2)) ⊆ ball q R := by
    rw [show 2 * (R / 2) = R by ring]
  have h := hcac (coneCoeff β e) (fun t ht x => coneCoeffA_smul β e ht.ne' x)
    (Ω := ball q R) isOpen_ball q hR2 hsub hv
  rw [show 2 * (R / 2) = R by ring] at h
  rw [← norm_sq_eq_integral_real F, ← norm_sq_eq_integral_real v.fst] at h
  have hgrad := m9_isRep_gradient_ae β e (Ω := ball q R) isOpen_ball hv hU
  have hgrad' := ae_restrict_of_ae_restrict_of_subset
    (Metric.ball_subset_ball (show R / 2 ≤ R by linarith)) hgrad
  have hleft : (∫ x in ball q (R / 2), ‖v.snd x‖ ^ 2) =
      ∫ x in ball q (R / 2), ‖gradient u x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hgrad'] with x hx
    rw [hx]
  rw [hleft] at h
  simpa only [q, u] using h

/-- Change of variables between a model ball and its Euclidean coordinate ball. -/
theorem m9_setIntegral_coordIso (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (r : ℝ) (g : RealConeModel κ ι → ℝ) :
    (∫ y in ball p r, g y) = ∫ x in ball (coordIso e p) r, g ((coordIso e).symm x) := by
  let L := coordIso e
  have hpre : L ⁻¹' ball (L p) r = ball p r := L.isometry.preimage_ball p r
  have hmp : MeasurePreserving L (volume.restrict (ball p r))
      (volume.restrict (ball (L p) r)) := by
    rw [← hpre]
    exact L.measurePreserving.restrict_preimage measurableSet_ball
  have h := hmp.integral_comp L.toHomeomorph.measurableEmbedding
    (fun x : EE => g (L.symm x))
  simpa only [L, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using h

/-- Coordinate change preserves the norm of the first derivative. -/
theorem m9_gradient_comp_coordIso_norm (e : RealConeIndex κ ι ≃ Fin d)
    (U : RealConeModel κ ι → ℝ) (x : EE) :
    ‖gradient (fun y => U ((coordIso e).symm y)) x‖ =
      ‖fderiv ℝ U ((coordIso e).symm x)‖ := by
  rw [gradient_comp_linearIsometryEquiv (coordIso e).symm U x]
  rw [LinearIsometryEquiv.norm_map]
  exact (toDual ℝ (RealConeModel κ ι)).symm.norm_map _

/-- Scaled Caccioppoli on a model ball for the representative's Fréchet derivative. -/
theorem m9_caccioppoli_model [NeZero d] (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R : ℝ} (hR : 0 < R)
    {F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R))}
    {v : L2Pair volume (ball (coordIso e p) R)}
    (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧
      (coneCoeff β e).lam * ∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2 ≤
        (R / 2) ^ 2 * ‖F‖ ^ 2 +
          (1 + 4 * (coneCoeff β e).Λ * Γ ^ 2) / (R / 2) ^ 2 * ‖v.fst‖ ^ 2 := by
  obtain ⟨Γ, hΓ, h⟩ := m9_caccioppoli_isRep β e hR hv hU
  refine ⟨Γ, hΓ, ?_⟩
  have hEuclidean : (∫ y in ball p (R / 2), ‖fderiv ℝ U y‖ ^ 2) =
      ∫ x in ball (coordIso e p) (R / 2),
        ‖gradient (fun z => U ((coordIso e).symm z)) x‖ ^ 2 := by
    rw [m9_setIntegral_coordIso e p (R / 2) (fun y => ‖fderiv ℝ U y‖ ^ 2)]
    apply integral_congr_ae
    filter_upwards with x
    rw [m9_gradient_comp_coordIso_norm]
  rw [hEuclidean]
  exact h
/-! ### Symmetry and linearity of the inverse metric operator -/

theorem productConeBilin_swap (β : κ → ConeAngle) (p u v : RealConeModel κ ι) :
    productConeBilin β p u v = productConeBilin β p v u := by
  simp only [productConeBilin, paperConeBilin_comm, mul_comm]

theorem coneInvOp_inner_swap (β : κ → ConeAngle) (p : RealConeModel κ ι) (v w : RealConeModel κ ι) :
    ⟪coneInvOp β p v, w⟫_ℝ = ⟪v, coneInvOp β p w⟫_ℝ := by
  rw [inner_coneInvOp, real_inner_comm, inner_coneInvOp]
  exact productConeBilin_swap _ _ _ _

/-! ### Euclidean gradient and divergence product rules on a general `EuclideanSpace ℝ n` -/

section Euclidean

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem gradient_ofLp_eq (φ : EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) (k : n) :
    (gradient φ x).ofLp k = fderiv ℝ φ x (EuclideanSpace.single k 1) := by
  have h := inner_gradient φ x (EuclideanSpace.single k 1)
  rw [PiLp.inner_apply] at h
  rw [← h]
  have hsing : ∀ i : n, (EuclideanSpace.single k (1:ℝ) : EuclideanSpace ℝ n).ofLp i =
      if i = k then 1 else 0 := by
    intro i
    simp [PiLp.single_apply]
  simp only [hsing]
  simp


theorem swarm_gradient_mul {f g : EuclideanSpace ℝ n → ℝ} {x : EuclideanSpace ℝ n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x = f x • gradient g x + g x • gradient f x := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient, inner_add_left, inner_smul_left, inner_smul_left, inner_gradient,
    inner_gradient]
  simp only [smul_eq_mul, starRingEnd_apply, star_trivial]
  change (fderiv ℝ (f * g) x) w = _
  rw [fderiv_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem divergence_add_eq {V W : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {x : EuclideanSpace ℝ n}
    (hV : ∀ k : n, DifferentiableAt ℝ (fun y => V y k) x)
    (hW : ∀ k : n, DifferentiableAt ℝ (fun y => W y k) x) :
    divergence (fun y => V y + W y) x = divergence V x + divergence W x := by
  unfold divergence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfun : (fun y => (V y + W y) k) = (fun y => V y k) + fun y => W y k := rfl
  rw [hfun, fderiv_add (hV k) (hW k)]
  simp

theorem divergence_congr {V W : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {x : EuclideanSpace ℝ n} (h : V =ᶠ[𝓝 x] W) :
    divergence V x = divergence W x := by
  unfold divergence
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : (fun y => V y k) =ᶠ[𝓝 x] (fun y => W y k) :=
    h.mono fun y hy => congrArg (fun z : EuclideanSpace ℝ n => z.ofLp k) hy
  rw [Filter.EventuallyEq.fderiv_eq h2]

/-- **Divergence product rule**: `div(φ V) = ⟨∇φ, V⟩ + φ div V`. -/
theorem divergence_smul_eq {φ : EuclideanSpace ℝ n → ℝ}
    {V : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n}
    (hφ : DifferentiableAt ℝ φ x)
    (hV : ∀ k : n, DifferentiableAt ℝ (fun y => V y k) x) :
    divergence (fun y => φ y • V y) x = ⟪gradient φ x, V x⟫_ℝ + φ x * divergence V x := by
  unfold divergence
  have hk : ∀ k : n,
      fderiv ℝ (fun y => (φ y • V y) k) x (EuclideanSpace.single k 1) =
        φ x * fderiv ℝ (fun y => V y k) x (EuclideanSpace.single k 1) +
          V x k * fderiv ℝ φ x (EuclideanSpace.single k 1) := by
    intro k
    have hfun : (fun y => (φ y • V y) k) = fun y => φ y * (V y k) := rfl
    rw [hfun, fderiv_fun_mul hφ (hV k)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hinner : ⟪gradient φ x, V x⟫_ℝ = ∑ k : n,
      V x k * fderiv ℝ φ x (EuclideanSpace.single k 1) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← gradient_ofLp_eq φ x k]
    simp [mul_comm]
  simp_rw [hk, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hinner]
  change φ x * divergence V x + ∑ k : n, V x k * fderiv ℝ φ x (EuclideanSpace.single k 1) =
    ∑ k : n, V x k * fderiv ℝ φ x (EuclideanSpace.single k 1) + φ x * divergence V x
  ring

end Euclidean

/-! ### Product rule for the paper Laplacian -/

/-- For `η, u` of class `C²` at a regular point of the model, the paper's Laplacian satisfies
the product rule `Δ(ηu) = η Δu + 2⟨g⁻¹∇u,∇η⟩ + u Δη`. -/
theorem paperLaplacian_mul [NeZero d] {β : κ → ConeAngle} {u η : RealConeModel κ ι → ℝ}
    {c : PolarPoint κ ι} (hc : ∀ a, 0 < c (.r a))
    (hu : ContDiffAt ℝ 2 u c.toModel) (hη : ContDiffAt ℝ 2 η c.toModel) :
    paperLaplacian β (fun c' => (η * u) c'.toModel) c =
      η c.toModel * paperLaplacian β (fun c' => u c'.toModel) c +
        2 * ⟪coneInvOp β c.toModel (gradient u c.toModel), gradient η c.toModel⟫_ℝ +
        u c.toModel * paperLaplacian β (fun c' => η c'.toModel) c := by
  change paperLaplacian β (fun c' : PolarPoint κ ι => η c'.toModel * u c'.toModel) c = _
  have hreg : ∀ a, c.toModel.cone a ≠ 0 := fun a => by
    rw [PolarPoint.cone_toModel]
    exact polarMap_ne_zero (hc a)
  have hopen : IsOpen {y : RealConeModel κ ι | ∀ a, y.cone a ≠ 0} := isOpen_regular
  -- open neighbourhood of `c.toModel` inside the regular set on which `u` and `η` are C²
  obtain ⟨Uu, hUu_mem, hUu_cd⟩ := hu.contDiffOn (m := 2) (n := 2) le_rfl (by simp)
  obtain ⟨Uu', hUu'_sub, hUu'_open, hcUu'⟩ := _root_.mem_nhds_iff.mp hUu_mem
  obtain ⟨Uη, hUη_mem, hUη_cd⟩ := hη.contDiffOn (m := 2) (n := 2) le_rfl (by simp)
  obtain ⟨Uη', hUη'_sub, hUη'_open, hcUη'⟩ := _root_.mem_nhds_iff.mp hUη_mem
  set O : Set (RealConeModel κ ι) :=
    Uu' ∩ Uη' ∩ {y : RealConeModel κ ι | ∀ a, y.cone a ≠ 0} with hOdef
  have hO_open : IsOpen O := (hUu'_open.inter hUη'_open).inter hopen
  have hcO : c.toModel ∈ O := ⟨⟨hcUu', hcUη'⟩, hreg⟩
  have hO_sub_u : O ⊆ Uu' := fun y hy => hy.1.1
  have hO_sub_η : O ⊆ Uη' := fun y hy => hy.1.2
  have hO_reg : ∀ y ∈ O, ∀ a, y.cone a ≠ 0 := fun y hy => hy.2
  have huO : ContDiffOn ℝ 2 u O := hUu_cd.mono (hO_sub_u.trans hUu'_sub)
  have hηO : ContDiffOn ℝ 2 η O := hUη_cd.mono (hO_sub_η.trans hUη'_sub)
  -- the vector field `g⁻¹ ∇(ηu)` equals `η g⁻¹∇u + u g⁻¹∇η` near `c.toModel`
  have hfield : (fun y : RealConeModel κ ι => coneInvOp β y (gradient (fun z => η z * u z) y)) =ᶠ[𝓝 c.toModel]
      fun y => η y • coneInvOp β y (gradient u y) + u y • coneInvOp β y (gradient η y) := by
    refine Filter.mem_of_superset (hO_open.mem_nhds hcO) ?_
    intro y hy
    change coneInvOp β y (gradient (fun z => η z * u z) y) =
      η y • coneInvOp β y (gradient u y) + u y • coneInvOp β y (gradient η y)
    have hyu : DifferentiableAt ℝ u y :=
      (huO.contDiffAt (hO_open.mem_nhds hy)).differentiableAt (by norm_num)
    have hyη : DifferentiableAt ℝ η y :=
      (hηO.contDiffAt (hO_open.mem_nhds hy)).differentiableAt (by norm_num)
    rw [swarm_gradient_mul hyη hyu, map_add, map_smul, map_smul]
  have hG : ContDiffAt ℝ 2 (fun z => η z * u z) c.toModel := hη.mul hu
  have hdiv := divergence_coneInvOp_gradient β hc hG
  rw [← hdiv, divergence_congr hfield]
  -- differentiability of the two vector fields at `c.toModel`
  have hη_diff : DifferentiableAt ℝ η c.toModel := hη.differentiableAt (by norm_num)
  have hu_diff : DifferentiableAt ℝ u c.toModel := hu.differentiableAt (by norm_num)
  have hVu_k : ∀ k : RealConeIndex κ ι,
      DifferentiableAt ℝ (fun y => coneInvOp β y (gradient u y) k) c.toModel := by
    intro k
    have hcd : ContDiffOn ℝ 1 (fun y => coneInvOp β y (gradient u y) k) O := by
      exact contDiffOn_coneInvOp_gradient_apply β hO_open hO_reg huO k
    exact (hcd.contDiffAt (hO_open.mem_nhds hcO)).differentiableAt (by norm_num)
  have hVη_k : ∀ k : RealConeIndex κ ι,
      DifferentiableAt ℝ (fun y => coneInvOp β y (gradient η y) k) c.toModel := by
    intro k
    have hcd : ContDiffOn ℝ 1 (fun y => coneInvOp β y (gradient η y) k) O := by
      exact contDiffOn_coneInvOp_gradient_apply β hO_open hO_reg hηO k
    exact (hcd.contDiffAt (hO_open.mem_nhds hcO)).differentiableAt (by norm_num)
  have hV_k : ∀ k : RealConeIndex κ ι,
      DifferentiableAt ℝ (fun y => (η y • coneInvOp β y (gradient u y)) k) c.toModel := by
    intro k
    exact hη_diff.mul (hVu_k k)
  have hW_k : ∀ k : RealConeIndex κ ι,
      DifferentiableAt ℝ (fun y => (u y • coneInvOp β y (gradient η y)) k) c.toModel := by
    intro k
    exact hu_diff.mul (hVη_k k)
  rw [divergence_add_eq hV_k hW_k]
  have hVeq : divergence (fun y : RealConeModel κ ι => η y • coneInvOp β y (gradient u y))
      c.toModel =
      ⟪gradient η c.toModel, coneInvOp β c.toModel (gradient u c.toModel)⟫_ℝ +
        η c.toModel * paperLaplacian β (fun c' => u c'.toModel) c := by
    rw [divergence_smul_eq hη_diff hVu_k, divergence_coneInvOp_gradient β hc hu]
  have hWeq : divergence (fun y : RealConeModel κ ι => u y • coneInvOp β y (gradient η y))
      c.toModel =
      ⟪gradient u c.toModel, coneInvOp β c.toModel (gradient η c.toModel)⟫_ℝ +
        u c.toModel * paperLaplacian β (fun c' => η c'.toModel) c := by
    rw [divergence_smul_eq hu_diff hVη_k, divergence_coneInvOp_gradient β hc hη]
  rw [hVeq, hWeq]
  have hswap : ⟪gradient η c.toModel, coneInvOp β c.toModel (gradient u c.toModel)⟫_ℝ =
      ⟪coneInvOp β c.toModel (gradient u c.toModel), gradient η c.toModel⟫_ℝ :=
    real_inner_comm _ _
  have hsymm : ⟪gradient u c.toModel, coneInvOp β c.toModel (gradient η c.toModel)⟫_ℝ =
      ⟪coneInvOp β c.toModel (gradient u c.toModel), gradient η c.toModel⟫_ℝ := by
    rw [coneInvOp_inner_swap]
  rw [hswap, hsymm]
  ring


/-! ### Product rules for the polar coordinate derivatives `pd` -/

theorem swarm_pd_mul {F G : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (hF : DifferentiableAt ℝ F c) (hG : DifferentiableAt ℝ G c) (k : ConeVar κ ι) :
    pd k (fun c => F c * G c) c = F c * pd k G c + G c * pd k F c := by
  change pd k (F * G) c = F c * pd k G c + G c * pd k F c
  have h1 : pd k (F * G) c = fderiv ℝ (F * G) c (Pi.single k (1 : ℝ)) :=
    pd_eq_fderiv (hF.mul hG) k
  rw [h1, pd_eq_fderiv hF k, pd_eq_fderiv hG k, fderiv_mul hF hG]
  simp [smul_eq_mul]

theorem swarm_contDiffOn_one_pd {O : Set (PolarPoint κ ι)} (hO : IsOpen O)
    {F : PolarPoint κ ι → ℝ} (hF : ContDiffOn ℝ 2 F O) (k : ConeVar κ ι) :
    ContDiffOn ℝ 1 (fun c => pd k F c) O := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ F) O := hF.fderiv_of_isOpen hO (by norm_num)
  have heval : ContDiffOn ℝ 1 (fun c => fderiv ℝ F c (Pi.single k (1 : ℝ))) O :=
    hfd.clm_apply contDiffOn_const
  refine heval.congr ?_
  intro c hc
  exact pd_eq_fderiv ((hF.contDiffAt (hO.mem_nhds hc)).differentiableAt (by norm_num)) k

/-- Product rule for a second polar derivative of a product of two `C²` functions. -/
theorem swarm_pd_pd_mul {O : Set (PolarPoint κ ι)} (hO : IsOpen O)
    {F G : PolarPoint κ ι → ℝ} (hF : ContDiffOn ℝ 2 F O) (hG : ContDiffOn ℝ 2 G O)
    {c : PolarPoint κ ι} (hc : c ∈ O) (k l : ConeVar κ ι) :
    pd l (pd k (fun c => F c * G c)) c =
      pd l (pd k F) c * G c + pd k F c * pd l G c + pd l F c * pd k G c +
        F c * pd l (pd k G) c := by
  have hopen := hO
  -- `pd k (F * G)` agrees on `O` with `F * pd k G + G * pd k F`
  have hval : ∀ c' ∈ O, pd k (fun c => F c * G c) c' =
      F c' * pd k G c' + G c' * pd k F c' := by
    intro c' hc'
    have hFc : DifferentiableAt ℝ F c' :=
      (hF.contDiffAt (hO.mem_nhds hc')).differentiableAt (by norm_num)
    have hGc : DifferentiableAt ℝ G c' :=
      (hG.contDiffAt (hO.mem_nhds hc')).differentiableAt (by norm_num)
    exact swarm_pd_mul hFc hGc k
  have hevent : pd k (fun c => F c * G c) =ᶠ[𝓝 c]
      fun c' => F c' * pd k G c' + G c' * pd k F c' := by
    filter_upwards [hO.mem_nhds hc] with c' hc'
    exact hval c' hc'
  rw [pd_congr hevent l]
  have hFc : DifferentiableAt ℝ F c :=
    (hF.contDiffAt (hO.mem_nhds hc)).differentiableAt (by norm_num)
  have hGc : DifferentiableAt ℝ G c :=
    (hG.contDiffAt (hO.mem_nhds hc)).differentiableAt (by norm_num)
  have hpdG : DifferentiableAt ℝ (fun c => pd k G c) c :=
    ((swarm_contDiffOn_one_pd hO hG k).contDiffAt (hO.mem_nhds hc)).differentiableAt
      (by norm_num)
  have hpdF : DifferentiableAt ℝ (fun c => pd k F c) c :=
    ((swarm_contDiffOn_one_pd hO hF k).contDiffAt (hO.mem_nhds hc)).differentiableAt
      (by norm_num)
  have hA : DifferentiableAt ℝ (fun c' => F c' * pd k G c') c := hFc.mul hpdG
  have hB : DifferentiableAt ℝ (fun c' => G c' * pd k F c') c := hGc.mul hpdF
  have hsum : (fun c' => F c' * pd k G c' + G c' * pd k F c') =
      (fun c' => F c' * pd k G c') + fun c' => G c' * pd k F c' := rfl
  rw [hsum, pd_add hA hB]
  have h1 := swarm_pd_mul hFc hpdG l
  have h2 := swarm_pd_mul hGc hpdF l
  rw [h1, h2]
  ring

/-! ### Polar derivatives along the Euclidean coordinates `s_i` -/

/-- First derivative along `s_i` of a `C²` function composed with `toModel`. -/
theorem swarm_pd_s_eq {u : RealConeModel κ ι → ℝ} {c : PolarPoint κ ι}
    (hu : ContDiffAt ℝ 1 u c.toModel) (i : ι) :
    pd (.s i) (fun c' : PolarPoint κ ι => u c'.toModel) c =
      fderiv ℝ u c.toModel (EuclideanSpace.single (Sum.inr i) 1) := by
  unfold pd
  simp_rw [toModel_update_s]
  have hγ : HasDerivAt (fun t : ℝ => c.toModel +
      (t - c (.s i)) • (EuclideanSpace.single (Sum.inr i) 1 : RealConeModel κ ι))
      (EuclideanSpace.single (Sum.inr i) 1 : RealConeModel κ ι) (c (.s i)) := by
    have h := ((hasDerivAt_id (c (.s i))).sub_const (c (.s i))).smul_const
      (EuclideanSpace.single (Sum.inr i) 1 : RealConeModel κ ι)
    simpa using h.const_add c.toModel
  exact ((hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    (c (.s i)) hγ (by simp)).deriv

/-- Mixed second derivative along `s_i`, `s_j` of a `C²` function composed with `toModel`. -/
theorem swarm_pd_s_s_eq {u : RealConeModel κ ι → ℝ} {c : PolarPoint κ ι}
    (hu : ContDiffAt ℝ 2 u c.toModel) (i j : ι) :
    pd (.s i) (pd (.s j) (fun c' : PolarPoint κ ι => u c'.toModel)) c =
      fderiv ℝ (fderiv ℝ u) c.toModel (EuclideanSpace.single (Sum.inr i) 1)
        (EuclideanSpace.single (Sum.inr j) 1) := by
  -- on a neighbourhood of `c`, `pd (.s j)` is `fderiv u · e_j` composed with `toModel`
  have hcont : Continuous fun c' : PolarPoint κ ι => c'.toModel :=
    (PolarPoint.contDiff_toModel (n := 0)).continuous
  have hnear : ∀ᶠ c' in 𝓝 c, ContDiffAt ℝ 2 u c'.toModel :=
    (hcont.tendsto c).eventually (hu.eventually (by simp))
  have hev : (fun c' : PolarPoint κ ι => pd (.s j) (fun c'' => u c''.toModel) c') =ᶠ[𝓝 c]
      fun c' => fderiv ℝ u c'.toModel (EuclideanSpace.single (Sum.inr j) 1) := by
    filter_upwards [hnear] with c' hc'
    exact swarm_pd_s_eq (hc'.of_le (by norm_num)) j
  rw [pd_congr (h := hev) (k := .s i)]
  -- restrict to the affine line `t ↦ c.toModel + (t - c (s i)) • e_i`
  set ei : RealConeModel κ ι := EuclideanSpace.single (Sum.inr i) 1 with heidef
  set ej : RealConeModel κ ι := EuclideanSpace.single (Sum.inr j) 1 with hejdef
  set γ : ℝ → RealConeModel κ ι := fun t => c.toModel + (t - c (.s i)) • ei with hγdef
  have hfun : (fun t : ℝ => (fun c' : PolarPoint κ ι =>
      fderiv ℝ u c'.toModel ej) (Function.update c (.s i) t)) =
      fun t => fderiv ℝ u (γ t) ej := by
    funext t
    have h1 : PolarPoint.toModel (Function.update c (.s i) t) = γ t := by
      rw [toModel_update_s, hγdef, heidef]
    rw [← h1]
  unfold pd
  rw [hfun]
  have hγ : HasDerivAt γ ei (c (.s i)) := by
    rw [hγdef]
    have h := ((hasDerivAt_id (c (.s i))).sub_const (c (.s i))).smul_const ei
    simpa using h.const_add c.toModel
  have hD : DifferentiableAt ℝ (fderiv ℝ u) c.toModel :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun t => fderiv ℝ u (γ t))
      (fderiv ℝ (fderiv ℝ u) c.toModel ei) (c (.s i)) := by
    have hγ0 : γ (c (.s i)) = c.toModel := by rw [hγdef]; simp
    have hD' : DifferentiableAt ℝ (fderiv ℝ u) (γ (c (.s i))) := by
      rw [hγ0]; exact hD
    have hcomp := hD'.hasFDerivAt.comp_hasDerivAt (c (.s i)) hγ
    rw [hγ0] at hcomp
    simpa [Function.comp_def] using hcomp
  have h2 : HasDerivAt (fun t => fderiv ℝ u (γ t) ej)
      (fderiv ℝ (fderiv ℝ u) c.toModel ei ej) (c (.s i)) := by
    simpa using h1.clm_apply (hasDerivAt_const (c (.s i)) ej)
  exact h2.deriv


/-! ### The empty-cone (`κ` empty) specializations -/

section EmptyCone

variable [IsEmpty κ]

theorem regularModel_eq_univ : regularModel κ ι = Set.univ := by
  ext y
  simp only [regularModel, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact fun a => isEmptyElim a

theorem coneSingular_eq_empty [NeZero d] (e : RealConeIndex κ ι ≃ Fin d) : coneSingular e = ∅ := by
  rw [coneSingular_eq]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, _⟩
  exact (IsEmpty.false a).elim

/-- The two `s`-indices of the only possible operator type when `κ` is empty. -/
noncomputable def ssData {β : κ → ConeAngle} : D2Op β ι → ι × ι
  | .ss i j => (i, j)
  | .rs a _ => isEmptyElim a
  | .θs a _ => isEmptyElim a
  | .rr a _ _ => isEmptyElim a
  | .θθ a _ _ => isEmptyElim a
  | .rθ a _ _ => isEmptyElim a
  | .lap a => isEmptyElim a
  | .rrPure a _ => isEmptyElim a
  | .θθPure a _ => isEmptyElim a
  | .rθPure a _ => isEmptyElim a

theorem d2Op_apply_empty {β : κ → ConeAngle} (D : D2Op β ι)
    (F : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    D.apply F c = pd (.s (ssData D).1) (pd (.s (ssData D).2) F) c := by
  cases D with
  | ss i j => rfl
  | rs a _ => exact isEmptyElim a
  | θs a _ => exact isEmptyElim a
  | rr a _ _ => exact (IsEmpty.false a).elim
  | θθ a _ _ => exact (IsEmpty.false a).elim
  | rθ a _ _ => exact (IsEmpty.false a).elim
  | lap a => exact (IsEmpty.false a).elim
  | rrPure a _ => exact (IsEmpty.false a).elim
  | θθPure a _ => exact (IsEmpty.false a).elim
  | rθPure a _ => exact (IsEmpty.false a).elim

theorem d2Op_eval_empty_eq {β : κ → ConeAngle} {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hU : ContDiffAt ℝ 2 U y) (D : D2Op β ι) :
    D.eval U y = fderiv ℝ (fderiv ℝ U) y
      (EuclideanSpace.single (Sum.inr (ssData D).1) 1)
      (EuclideanSpace.single (Sum.inr (ssData D).2) 1) := by
  rw [D2Op.eval, d2Op_apply_empty]
  have hc : ContDiffAt ℝ 2 U (polarOf y).toModel := by rwa [polarOf_toModel]
  rw [swarm_pd_s_s_eq hc (ssData D).1 (ssData D).2, polarOf_toModel]

theorem paperLaplacian_empty_eq {β : κ → ConeAngle} {u : RealConeModel κ ι → ℝ}
    {c : PolarPoint κ ι} (hu : ContDiffAt ℝ 2 u c.toModel) :
    paperLaplacian β (fun c' => u c'.toModel) c =
      ∑ i : ι, fderiv ℝ (fderiv ℝ u) c.toModel
        (EuclideanSpace.single (Sum.inr i) 1) (EuclideanSpace.single (Sum.inr i) 1) := by
  unfold paperLaplacian
  have hzero : (∑ a : κ, coneLaplacian (β a).beta a (fun c' => u c'.toModel) c) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    exact isEmptyElim a
  rw [hzero, zero_add]
  exact Finset.sum_congr rfl fun i _ => swarm_pd_s_s_eq hu i i

end EmptyCone


end ConicalKahler.Sobolev
