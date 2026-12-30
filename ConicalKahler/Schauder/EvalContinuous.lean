module

public import ConicalKahler.Schauder.Statement

/-!
# `D U` is continuous off the singular set

`continuousOn_eval`: if `U` is `C²` on `O ∩ reg`, then `D U` is continuous there for every
`D ∈ 𝒟₂`. The point is that `polarOf` jumps where `arg = π`, but `D V (c)` depends only on the
point with polar coordinates `c` (`D2Op.apply_eq_of_toModel_eq`), so a local continuous choice of
the angles can be used instead (`polarLift`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

/-! ### Continuity of `D U` off the singular set -/

theorem pd_add_of_periodic {V : PolarPoint κ ι → ℝ} {s : PolarPoint κ ι}
    (hs : ∀ x, V (x + s) = V x) (k : ConeVar κ ι) (x : PolarPoint κ ι) :
    pd k V (x + s) = pd k V x := by
  have h : (fun t => V (Function.update (x + s) k t)) =
      fun t => (fun t => V (Function.update x k t)) (t - s k) := by
    funext t
    have : Function.update (x + s) k t = Function.update x k (t - s k) + s := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp
      · simp [hj]
    simp only [this, hs]
  simp only [pd]
  rw [h]
  exact (deriv_comp_sub_const (f := fun t => V (Function.update x k t)) (s k) _).trans (by simp)

/-- `D V (c)` depends only on the point with polar coordinates `c`. -/
theorem _root_.ConicalKahler.D2Op.apply_eq_of_toModel_eq {β : κ → ConeAngle} (D : D2Op β ι) (U : RealConeModel κ ι → ℝ)
    {c c' : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι) (hc' : c' ∈ regularPolar κ ι)
    (h : c.toModel = c'.toModel) :
    D.apply (fun c => U c.toModel) c = D.apply (fun c => U c.toModel) c' := by
  have hr : ∀ a, c' (.r a) = c (.r a) := fun a => by
    have h1 := congrArg (fun y => ‖cone y a‖) h
    simpa [polarMap, abs_of_pos (hc a), abs_of_pos (hc' a)] using h1.symm
  have hθ : ∀ a, ∃ n : ℤ, c' (.θ a) = c (.θ a) + n * (2 * Real.pi) := fun a => by
    have h1 := congrArg (fun y => cone y a) h
    simp only [PolarPoint.cone_toModel, polarMap] at h1
    rw [hr a] at h1
    have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hc a).ne') h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2.symm
    refine ⟨n, ?_⟩
    have h3 := congrArg Complex.im hn
    simpa using h3
  set s : PolarPoint κ ι := c' - c with hs
  have hc's : c' = c + s := by rw [hs, add_sub_cancel]
  have hsr : ∀ a, s (.r a) = 0 := fun a => by rw [hs, Pi.sub_apply, hr a, sub_self]
  have hss : ∀ i, s (.s i) = 0 := fun i => by
    have h1 := congrArg (fun y => eucl y i) h
    simp only [PolarPoint.eucl_toModel] at h1
    rw [hs, Pi.sub_apply, h1, sub_self]
  have hper : ∀ x : PolarPoint κ ι, U (x + s).toModel = U x.toModel := fun x => by
    congr 1
    refine ext_cone_eucl (fun a => ?_) (fun i => ?_)
    · obtain ⟨n, hn⟩ := hθ a
      have hsθ : s (.θ a) = n * (2 * Real.pi) := by rw [hs, Pi.sub_apply, hn]; ring
      simp only [PolarPoint.cone_toModel, Pi.add_apply, hsr a, add_zero, polarMap, hsθ]
      congr 1
      push_cast
      rw [add_mul, Complex.exp_add, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · simp [hss i]
  have h1 := fun k => pd_add_of_periodic (V := fun c => U c.toModel) hper k
  have h2 := fun k l => pd_add_of_periodic (h1 l) k
  rw [hc's]
  cases D <;> simp only [D2Op.apply, coneLaplacian, h1, h2, Pi.add_apply, hsr, add_zero]

/-- A continuous choice of polar coordinates near a regular point. -/
def polarLift (c₀ : PolarPoint κ ι) (y : RealConeModel κ ι) : PolarPoint κ ι
  | .r a => ‖y.cone a‖
  | .θ a => Complex.arg (y.cone a * Complex.exp (-(c₀ (.θ a) : ℂ) * Complex.I)) + c₀ (.θ a)
  | .s i => y.eucl i

theorem polarLift_toModel (c₀ : PolarPoint κ ι) (y : RealConeModel κ ι) :
    (polarLift c₀ y).toModel = y := by
  refine ext_cone_eucl (fun a => ?_) (fun i => by simp [polarLift])
  simp only [PolarPoint.cone_toModel, polarLift, polarMap]
  set u : ℂ := Complex.exp (-(c₀ (.θ a) : ℂ) * Complex.I) with hu
  have hnu : ‖u‖ = 1 := by
    rw [hu, show (-(c₀ (.θ a) : ℂ) * Complex.I) = ((-(c₀ (.θ a)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h1 := Complex.norm_mul_exp_arg_mul_I (y.cone a * u)
  rw [norm_mul, hnu, mul_one] at h1
  push_cast
  rw [add_mul, Complex.exp_add, ← mul_assoc, h1, hu, mul_assoc, ← Complex.exp_add]
  simp

theorem polarLift_polarOf (y₀ : RealConeModel κ ι) :
    polarLift (polarOf y₀) y₀ = polarOf y₀ := by
  funext k
  cases k with
  | r a => rfl
  | s i => rfl
  | θ a =>
    simp only [polarLift, polarOf]
    have h1 : y₀.cone a * Complex.exp (-(Complex.arg (y₀.cone a) : ℂ) * Complex.I) =
        ((‖y₀.cone a‖ : ℝ) : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (y₀.cone a)]
      rw [mul_assoc, Complex.norm_mul_exp_arg_mul_I, ← Complex.exp_add]
      simp
    rw [h1, Complex.arg_ofReal_of_nonneg (norm_nonneg _), zero_add]

theorem continuousAt_polarLift {y₀ : RealConeModel κ ι} (hy₀ : y₀ ∈ regularModel κ ι) :
    ContinuousAt (polarLift (polarOf y₀)) y₀ := by
  refine continuousAt_pi.mpr fun k => ?_
  cases k with
  | r a => exact (continuous_cone a).norm.continuousAt
  | s i =>
    exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i : RealConeIndex κ ι)).continuous.continuousAt
  | θ a =>
    refine ContinuousAt.add ?_ continuousAt_const
    refine ContinuousAt.comp (g := Complex.arg) ?_
      ((continuous_cone a).mul continuous_const).continuousAt
    have h1 : y₀.cone a * Complex.exp (-(Complex.arg (y₀.cone a) : ℂ) * Complex.I) =
        ((‖y₀.cone a‖ : ℝ) : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (y₀.cone a)]
      rw [mul_assoc, Complex.norm_mul_exp_arg_mul_I, ← Complex.exp_add]
      simp
    refine Complex.continuousAt_arg ?_
    simp only [polarOf]
    rw [h1]
    exact Complex.ofReal_mem_slitPlane.mpr (norm_pos_iff.mpr (hy₀ a))

theorem continuousAt_pd {V : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι} (hV : ContDiffAt ℝ 2 V c)
    (k : ConeVar κ ι) : ContinuousAt (pd k V) c := by
  have h1 : ContinuousAt (fderiv ℝ V) c :=
    (hV.fderiv_right (m := 1) (by norm_num)).continuousAt
  refine (h1.clm_apply (continuousAt_const (y := Pi.single k 1))).congr ?_
  filter_upwards [hV.eventually (by simp)] with c' hc'
  exact (pd_eq_fderiv (hc'.differentiableAt (by norm_num)) k).symm

theorem continuousAt_pd_pd {V : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι} (hV : ContDiffAt ℝ 2 V c)
    (k l : ConeVar κ ι) : ContinuousAt (pd k (pd l V)) c := by
  have h1 : ContinuousAt (fderiv ℝ (fderiv ℝ V)) c :=
    ((hV.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  refine ((h1.clm_apply (continuousAt_const (y := Pi.single k 1))).clm_apply
    (continuousAt_const (y := Pi.single l 1))).congr ?_
  filter_upwards [hV.eventually (by simp)] with c' hc'
  exact (pd_pd_eq_fderiv hc' k l).symm

theorem continuousAt_apply {β : κ → ConeAngle} (D : D2Op β ι) {V : PolarPoint κ ι → ℝ}
    {c : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι) (hV : ContDiffAt ℝ 2 V c) :
    ContinuousAt (D.apply V) c := by
  have h1 := fun k => continuousAt_pd hV k
  have h2 := fun k l => continuousAt_pd_pd hV k l
  have hr : ∀ a : κ, ContinuousAt (fun c : PolarPoint κ ι => (c (.r a))⁻¹) c := fun a =>
    (continuous_apply _).continuousAt.inv₀ (hc a).ne'
  cases D with
  | ss i j => exact h2 _ _
  | rs a i => exact h2 _ _
  | θs a i => exact (hr a).mul (h2 _ _)
  | rr a b hab => exact h2 _ _
  | θθ a b hab =>
    have h3 : ContinuousAt (fun c : PolarPoint κ ι => c (.r a) * c (.r b)) c :=
      (continuous_apply (ConeVar.r a)).continuousAt.mul (continuous_apply (ConeVar.r b)).continuousAt
    exact (h3.inv₀ (mul_pos (hc a) (hc b)).ne').mul (h2 _ _)
  | rθ a b hab => exact (hr b).mul (h2 _ _)
  | lap a =>
    exact ((h2 (.r a) (.r a)).add ((hr a).mul (h1 (.r a)))).add
      (ContinuousAt.mul (((continuousAt_const.mul (continuous_apply _).continuousAt).inv₀
        (mul_pos (β a).pos (hc a)).ne').pow 2) (h2 (.θ a) (.θ a)))
  | rrPure a h => exact h2 _ _
  | θθPure a h => exact ((hr a).pow 2).mul (h2 _ _)
  | rθPure a h => exact (hr a).mul (h2 _ _)

/-- **`D U` is continuous where `U` is `C²`, off the singular set.** -/
theorem continuousOn_eval {β : κ → ConeAngle} (D : D2Op β ι) {O : Set (RealConeModel κ ι)}
    (hO : IsOpen O) {U : RealConeModel κ ι → ℝ} (hU : ContDiffOn ℝ 2 U (O ∩ regularModel κ ι)) :
    ContinuousOn (D.eval U) (O ∩ regularModel κ ι) := by
  intro y₀ hy₀
  refine ContinuousAt.continuousWithinAt ?_
  have hc₀ : polarOf y₀ ∈ regularPolar κ ι := fun a => polarOf_r_pos hy₀.2 a
  have hUat : ContDiffAt ℝ 2 U (polarOf y₀).toModel := by
    rw [polarOf_toModel]
    exact hU.contDiffAt ((hO.inter isOpen_regularModel).mem_nhds hy₀)
  have hV : ContDiffAt ℝ 2 (fun c : PolarPoint κ ι => U c.toModel) (polarOf y₀) :=
    hUat.comp _ PolarPoint.contDiff_toModel.contDiffAt
  have h1 : ContinuousAt (fun y => D.apply (fun c => U c.toModel) (polarLift (polarOf y₀) y)) y₀ := by
    refine ContinuousAt.comp (g := D.apply fun c => U c.toModel) ?_ (continuousAt_polarLift hy₀.2)
    rw [polarLift_polarOf]
    exact continuousAt_apply D hc₀ hV
  refine h1.congr ?_
  filter_upwards [isOpen_regularModel.mem_nhds hy₀.2] with y hy
  refine D2Op.apply_eq_of_toModel_eq D U (fun a => ?_) (fun a => polarOf_r_pos hy a) ?_
  · exact norm_pos_iff.mpr (hy a)
  · rw [polarLift_toModel, polarOf_toModel]

end ConicalKahler.Sobolev
