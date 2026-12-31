module

public import ConicalKahler.Real.D2Linear
public import ConicalKahler.Sobolev.Divergence
public import ConicalKahler.Sobolev.Polar
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# The intrinsic Hessian of the product cone metric in polar coordinates

This file defines the polar-coordinate components of the covariant Hessian of the paper's model
metric `g = ∑_a (dr_a² + β_a² r_a² dθ_a²) + ds²` on the regular part `{r_a > 0}`, together with
its orthonormal-frame components, and computes them for radial functions and for the linear
coordinate function `u(y) = Re(y_a)`.

The coordinate Christoffel symbols in the polar coordinates are
`Γ^r_{θθ} = -β² r`, `Γ^θ_{rθ} = Γ^θ_{θr} = 1/r`, all other components zero, and the orthonormal
frame is `E_{r_a} = ∂_{r_a}`, `E_{θ_a} = (β_a r_a)⁻¹ ∂_{θ_a}`, `E_{s_i} = ∂_{s_i}`.

Main declarations:

* `polarHess`, `orthHess`, `orthD`, `frameConn`, `frameHess`: the coordinate and orthonormal-frame
  components of the intrinsic Hessian; `frameHess_eq_orthHess_*` identifies the frame-connection
  expression with `orthHess` on the components of one cone factor.
* `orthHess_symm`: symmetry of the Hessian on `C²` germs.
* `orthHess_trace_eq_paperLaplacian`: the trace of the Hessian is `paperLaplacian` on the regular
  part.
* `orthHess_coordRePolar_rr`, `orthHess_coordRePolar_rθ`, `orthHess_coordRePolar_θr`,
  `orthHess_coordRePolar_tt`, `orthHess_coordReModel_tt_eq`: the intrinsic Hessian of the linear
  coordinate `Re(y_a)` (audit eq. (4.1)).
* `orthHess_coordRePolar_tt_unbounded`: the angular component of that Hessian is unbounded near
  the vertex for `β_a ≠ 1`.
* `lintegral_plane_coord_sq_div_normSq_sq_ball` and
  `lintegral_singleCone_hessian_coordRe_sq`: on the single 2D cone model, the squared intrinsic
  Hessian of `Re(y)` has divergent `L²` integral on the unit ball for `β ≠ 1` (audit eq. (4.2)).
* `orthHess_radialPolar_rr`, `orthHess_radialPolar_tt`, `orthHess_radialPolar_rθ`,
  `orthHess_radialPolar_θr`, `orthHess_radialPolar_trace_factor`: the intrinsic Hessian of a
  radial function `f(r_a)`.

What is **not** claimed here: Proposition 2.5 for the intrinsic Hessian of weak solutions, any
equivalence between intrinsic and Euclidean `W^{2,2}` norms, or the global Bochner equality. The
theorems above are restricted exact computations with explicit hypotheses.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory Set Metric
open scoped ContDiff ENNReal Real
open ConicalKahler.Sobolev

namespace ConicalKahler.IntrinsicHessian

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The coordinate Christoffel symbols of the product cone metric in polar coordinates.
`chrCoord β k l m c = Γ^m_{kl}(c)`. -/
noncomputable def chrCoord (β : κ → ConeAngle) (k l m : ConeVar κ ι) (c : PolarPoint κ ι) : ℝ :=
  match k, l, m with
  | .θ a, .θ b, .r d => if a = b ∧ b = d then -((β a).beta ^ 2 * c (.r a)) else 0
  | .r a, .θ b, .θ d => if a = b ∧ b = d then (c (.r a))⁻¹ else 0
  | .θ a, .r b, .θ d => if a = b ∧ b = d then (c (.r a))⁻¹ else 0
  | _, _, _ => 0

/-- The coordinate components of the covariant Hessian in polar coordinates:
`polarHess β k l U c = ∂_k∂_l U(c) - Γ^m_{kl}(c) ∂_m U(c)`. -/
noncomputable def polarHess (β : κ → ConeAngle) (k l : ConeVar κ ι)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) : ℝ :=
  pd k (pd l U) c - ∑ m, chrCoord β k l m c * pd m U c

/-- The scaling factors of the orthonormal frame `E_k = scale_k⁻¹ ∂_k`. -/
noncomputable def orthScale (β : κ → ConeAngle) (k : ConeVar κ ι) (c : PolarPoint κ ι) : ℝ :=
  match k with
  | .r _ => 1
  | .θ a => (β a).beta * c (.r a)
  | .s _ => 1

/-- The orthonormal-frame components of the covariant Hessian:
`orthHess β k l U c = Hess U(E_k, E_l)(c)`. -/
noncomputable def orthHess (β : κ → ConeAngle) (k l : ConeVar κ ι)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) : ℝ :=
  (orthScale β k c * orthScale β l c)⁻¹ * polarHess β k l U c

/-- The directional derivative along the orthonormal frame field `E_k`. -/
noncomputable def orthD (β : κ → ConeAngle) (k : ConeVar κ ι)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) : ℝ :=
  (orthScale β k c)⁻¹ * pd k U c

/-- The Levi-Civita connection coefficients in the orthonormal frame:
`∇_{E_k} E_l = ∑_m frameConn k l m E_m`. The only nonzero ones are
`∇_{E_{θ_a}} E_{r_a} = r_a⁻¹ E_{θ_a}` and `∇_{E_{θ_a}} E_{θ_a} = -r_a⁻¹ E_{r_a}`. -/
noncomputable def frameConn (β : κ → ConeAngle) (k l m : ConeVar κ ι) (c : PolarPoint κ ι) : ℝ :=
  match k, l, m with
  | .θ a, .r b, .θ d => if a = b ∧ b = d then (c (.r a))⁻¹ else 0
  | .θ a, .θ b, .r d => if a = b ∧ b = d then -(c (.r a))⁻¹ else 0
  | _, _, _ => 0

/-- The covariant Hessian expressed through frame derivatives and the connection coefficients. -/
noncomputable def frameHess (β : κ → ConeAngle) (k l : ConeVar κ ι)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) : ℝ :=
  orthD β k (orthD β l U) c - ∑ m, frameConn β k l m c * orthD β m U c

section Basic

/-! ### Symmetry of the Hessian -/

/-- Mixed polar coordinate partial derivatives commute on `C²` germs. -/
theorem pd_pd_comm {U : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (hU : ContDiffAt ℝ 2 U c) (k l : ConeVar κ ι) :
    pd k (pd l U) c = pd l (pd k U) c := by
  rw [pd_pd_eq_fderiv hU k l, pd_pd_eq_fderiv hU l k]
  exact (hU.isSymmSndFDerivAt (by norm_num)) (Pi.single k 1) (Pi.single l 1)

theorem chrCoord_swap (β : κ → ConeAngle) (k l m : ConeVar κ ι) (c : PolarPoint κ ι) :
    chrCoord β k l m c = chrCoord β l k m c := by
  cases k <;> cases l <;> cases m <;> simp [chrCoord] <;> split_ifs <;> simp_all

theorem frameConn_swap_zero (β : κ → ConeAngle) (k l m : ConeVar κ ι) (c : PolarPoint κ ι) :
    frameConn β k l m c + frameConn β k m l c = 0 := by
  cases k <;> cases l <;> cases m <;> simp [frameConn] <;> split_ifs <;> simp_all

/-- The coordinate polar Hessian is symmetric on `C²` germs. -/
theorem polarHess_symm (β : κ → ConeAngle) {U : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (hU : ContDiffAt ℝ 2 U c) (k l : ConeVar κ ι) :
    polarHess β k l U c = polarHess β l k U c := by
  unfold polarHess
  rw [pd_pd_comm hU k l, Finset.sum_congr rfl fun m _ => by rw [chrCoord_swap β k l m c]]

/-- The orthonormal-frame Hessian is symmetric on `C²` germs. -/
theorem orthHess_symm (β : κ → ConeAngle) {U : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (hU : ContDiffAt ℝ 2 U c) (k l : ConeVar κ ι) :
    orthHess β k l U c = orthHess β l k U c := by
  unfold orthHess
  rw [mul_comm (orthScale β k c), polarHess_symm β hU k l]

end Basic

/-! ### Diagonal components and the Laplacian -/

theorem chrCoord_rr (β : κ → ConeAngle) (a : κ) (m : ConeVar κ ι) (c : PolarPoint κ ι) :
    chrCoord β (.r a) (.r a) m c = 0 := by
  cases m <;> simp [chrCoord]

theorem chrCoord_ss (β : κ → ConeAngle) (i : ι) (m : ConeVar κ ι) (c : PolarPoint κ ι) :
    chrCoord β (.s i) (.s i) m c = 0 := by
  cases m <;> simp [chrCoord]

theorem chrCoord_tt (β : κ → ConeAngle) (a : κ) (m : ConeVar κ ι) (c : PolarPoint κ ι) :
    chrCoord β (.θ a) (.θ a) m c =
      if m = .r a then -((β a).beta ^ 2 * c (.r a)) else 0 := by
  cases m with
  | r b =>
      by_cases h : b = a
      · subst h; simp [chrCoord]
      · simp [chrCoord, h, Ne.symm h]
  | θ b =>
      by_cases h : b = a
      · subst h; simp [chrCoord]
      · simp [chrCoord, h, Ne.symm h]
  | s i => simp [chrCoord]

theorem polarHess_rr (β : κ → ConeAngle) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    polarHess β (.r a) (.r a) U c = pd (.r a) (pd (.r a) U) c := by
  simp [polarHess, chrCoord_rr]

theorem polarHess_ss (β : κ → ConeAngle) (i : ι) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    polarHess β (.s i) (.s i) U c = pd (.s i) (pd (.s i) U) c := by
  simp [polarHess, chrCoord_ss]

theorem polarHess_tt (β : κ → ConeAngle) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    polarHess β (.θ a) (.θ a) U c =
      pd (.θ a) (pd (.θ a) U) c + (β a).beta ^ 2 * c (.r a) * pd (.r a) U c := by
  simp only [polarHess, chrCoord_tt]
  rw [Finset.sum_eq_single (.r a)]
  · simp
  · intro m _ hm
    simp [hm]
  · intro h
    simp at h

theorem orthHess_rr (β : κ → ConeAngle) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    orthHess β (.r a) (.r a) U c = pd (.r a) (pd (.r a) U) c := by
  simp [orthHess, orthScale, polarHess_rr]

theorem orthHess_ss (β : κ → ConeAngle) (i : ι) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    orthHess β (.s i) (.s i) U c = pd (.s i) (pd (.s i) U) c := by
  simp [orthHess, orthScale, polarHess_ss]

theorem orthHess_tt (β : κ → ConeAngle) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    orthHess β (.θ a) (.θ a) U c =
      ((β a).beta * c (.r a))⁻¹ ^ 2 *
        (pd (.θ a) (pd (.θ a) U) c + (β a).beta ^ 2 * c (.r a) * pd (.r a) U c) := by
  unfold orthHess
  simp only [orthScale, polarHess_tt]
  rw [mul_inv_rev]
  simp only [sq]

/-- **The trace of the intrinsic Hessian is the paper's Laplacian.** -/
theorem orthHess_trace_eq_paperLaplacian (β : κ → ConeAngle) (U : PolarPoint κ ι → ℝ)
    {c : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι) :
    (∑ a : κ, (orthHess β (.r a) (.r a) U c + orthHess β (.θ a) (.θ a) U c)) +
      ∑ i : ι, orthHess β (.s i) (.s i) U c = paperLaplacian β U c := by
  have hterm : ∀ a : κ,
      ((β a).beta * c (.r a))⁻¹ ^ 2 *
          (pd (.θ a) (pd (.θ a) U) c + (β a).beta ^ 2 * c (.r a) * pd (.r a) U c) =
        (c (.r a))⁻¹ * pd (.r a) U c +
          ((β a).beta * c (.r a))⁻¹ ^ 2 * pd (.θ a) (pd (.θ a) U) c := by
    intro a
    have hr : c (.r a) ≠ 0 := (hc a).ne'
    have hb : (β a).beta ≠ 0 := (β a).pos.ne'
    field_simp [hr, hb]
    ring
  rw [paperLaplacian]
  simp only [orthHess_rr, orthHess_tt, orthHess_ss, coneLaplacian, hterm]
  simp_rw [Finset.sum_add_distrib]
  ring

/-! ### The linear coordinate function `u(y) = Re(y_a)` -/

/-- The polar-coordinate expression `r_a cos θ_a` of the linear coordinate `Re(y_a)`. -/
noncomputable def coordRePolar (a : κ) : PolarPoint κ ι → ℝ :=
  fun c => c (.r a) * Real.cos (c (.θ a))

theorem pd_r_coordRePolar (a : κ) (c : PolarPoint κ ι) :
    pd (.r a) (coordRePolar (κ := κ) (ι := ι) a) c = Real.cos (c (.θ a)) := by
  simp only [coordRePolar, pd,
    Function.update_self, Function.update_of_ne (by simp : (ConeVar.θ a) ≠ (ConeVar.r a))]
  have h : HasDerivAt (fun t : ℝ => t * Real.cos (c (.θ a)))
      (Real.cos (c (.θ a))) (c (.r a)) := by
    simpa using (hasDerivAt_id (c (.r a))).mul_const (Real.cos (c (.θ a)))
  exact h.deriv

theorem pd_theta_coordRePolar (a : κ) (c : PolarPoint κ ι) :
    pd (.θ a) (coordRePolar (κ := κ) (ι := ι) a) c =
      -c (.r a) * Real.sin (c (.θ a)) := by
  simp only [coordRePolar, pd,
    Function.update_self, Function.update_of_ne (by simp : (ConeVar.r a) ≠ (ConeVar.θ a))]
  have h : HasDerivAt (fun t : ℝ => c (.r a) * Real.cos t)
      (c (.r a) * -Real.sin (c (.θ a))) (c (.θ a)) :=
    (Real.hasDerivAt_cos (c (.θ a))).const_mul (c (.r a))
  rw [h.deriv]
  ring

theorem pd_r_pd_r_coordRePolar (a : κ) (c : PolarPoint κ ι) :
    pd (.r a) (pd (.r a) (coordRePolar (κ := κ) (ι := ι) a)) c = 0 := by
  have h : pd (.r a) (coordRePolar (κ := κ) (ι := ι) a) =
      fun c : PolarPoint κ ι => Real.cos (c (.θ a)) := funext (pd_r_coordRePolar a)
  rw [h]
  simp only [pd,
    Function.update_self, Function.update_of_ne (by simp : (ConeVar.θ a) ≠ (ConeVar.r a))]
  exact deriv_const _ _

theorem pd_theta_pd_theta_coordRePolar (a : κ) (c : PolarPoint κ ι) :
    pd (.θ a) (pd (.θ a) (coordRePolar (κ := κ) (ι := ι) a)) c =
      -c (.r a) * Real.cos (c (.θ a)) := by
  have h : pd (.θ a) (coordRePolar (κ := κ) (ι := ι) a) =
      fun c : PolarPoint κ ι => -c (.r a) * Real.sin (c (.θ a)) :=
    funext (pd_theta_coordRePolar a)
  rw [h]
  simp only [pd,
    Function.update_self, Function.update_of_ne (by simp : (ConeVar.r a) ≠ (ConeVar.θ a))]
  have hc : HasDerivAt (fun t : ℝ => -c (.r a) * Real.sin t)
      (-c (.r a) * Real.cos (c (.θ a))) (c (.θ a)) :=
    (Real.hasDerivAt_sin (c (.θ a))).const_mul (-c (.r a))
  rw [hc.deriv]

theorem pd_r_pd_theta_coordRePolar (a : κ) (c : PolarPoint κ ι) :
    pd (.r a) (pd (.θ a) (coordRePolar (κ := κ) (ι := ι) a)) c =
      -Real.sin (c (.θ a)) := by
  have h : pd (.θ a) (coordRePolar (κ := κ) (ι := ι) a) =
      fun c : PolarPoint κ ι => -c (.r a) * Real.sin (c (.θ a)) :=
    funext (pd_theta_coordRePolar a)
  rw [h]
  simp only [pd,
    Function.update_self, Function.update_of_ne (by simp : (ConeVar.θ a) ≠ (ConeVar.r a))]
  have hc : HasDerivAt (fun t : ℝ => -t * Real.sin (c (.θ a)))
      (-Real.sin (c (.θ a))) (c (.r a)) := by
    have := ((hasDerivAt_id (c (.r a))).neg).mul_const (Real.sin (c (.θ a)))
    simpa using this
  exact hc.deriv

theorem pd_theta_pd_r_coordRePolar (a : κ) (c : PolarPoint κ ι) :
    pd (.θ a) (pd (.r a) (coordRePolar (κ := κ) (ι := ι) a)) c =
      -Real.sin (c (.θ a)) := by
  have h : pd (.r a) (coordRePolar (κ := κ) (ι := ι) a) =
      fun c : PolarPoint κ ι => Real.cos (c (.θ a)) := funext (pd_r_coordRePolar a)
  rw [h]
  simp only [pd,
    Function.update_self, Function.update_of_ne (by simp : (ConeVar.r a) ≠ (ConeVar.θ a))]
  exact (Real.hasDerivAt_cos (c (.θ a))).deriv

theorem chrCoord_rθ (β : κ → ConeAngle) (a : κ) (m : ConeVar κ ι) (c : PolarPoint κ ι) :
    chrCoord β (.r a) (.θ a) m c = if m = .θ a then (c (.r a))⁻¹ else 0 := by
  cases m with
  | r b =>
      by_cases h : b = a
      · subst h; simp [chrCoord]
      · simp [chrCoord, h, Ne.symm h]
  | θ b =>
      by_cases h : b = a
      · subst h; simp [chrCoord]
      · simp [chrCoord, h, Ne.symm h]
  | s i => simp [chrCoord]

theorem chrCoord_θr (β : κ → ConeAngle) (a : κ) (m : ConeVar κ ι) (c : PolarPoint κ ι) :
    chrCoord β (.θ a) (.r a) m c = if m = .θ a then (c (.r a))⁻¹ else 0 := by
  cases m with
  | r b =>
      by_cases h : b = a
      · subst h; simp [chrCoord]
      · simp [chrCoord, h, Ne.symm h]
  | θ b =>
      by_cases h : b = a
      · subst h; simp [chrCoord]
      · simp [chrCoord, h, Ne.symm h]
  | s i => simp [chrCoord]

theorem polarHess_rθ (β : κ → ConeAngle) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    polarHess β (.r a) (.θ a) U c =
      pd (.r a) (pd (.θ a) U) c - (c (.r a))⁻¹ * pd (.θ a) U c := by
  simp only [polarHess, chrCoord_rθ]
  rw [Finset.sum_eq_single (.θ a)]
  · simp
  · intro m _ hm
    simp [hm]
  · intro h; simp at h

theorem polarHess_θr (β : κ → ConeAngle) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    polarHess β (.θ a) (.r a) U c =
      pd (.θ a) (pd (.r a) U) c - (c (.r a))⁻¹ * pd (.θ a) U c := by
  simp only [polarHess, chrCoord_θr]
  rw [Finset.sum_eq_single (.θ a)]
  · simp
  · intro m _ hm
    simp [hm]
  · intro h; simp at h

theorem orthHess_rθ (β : κ → ConeAngle) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    orthHess β (.r a) (.θ a) U c =
      ((β a).beta * c (.r a))⁻¹ *
        (pd (.r a) (pd (.θ a) U) c - (c (.r a))⁻¹ * pd (.θ a) U c) := by
  unfold orthHess
  simp only [orthScale, polarHess_rθ, mul_inv_rev, mul_one, one_mul]

theorem orthHess_θr (β : κ → ConeAngle) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    orthHess β (.θ a) (.r a) U c =
      ((β a).beta * c (.r a))⁻¹ *
        (pd (.θ a) (pd (.r a) U) c - (c (.r a))⁻¹ * pd (.θ a) U c) := by
  unfold orthHess
  simp only [orthScale, polarHess_θr, mul_inv_rev, mul_one, one_mul]

theorem orthHess_coordRePolar_rr (β : κ → ConeAngle) (a : κ) (c : PolarPoint κ ι) :
    orthHess β (.r a) (.r a) (coordRePolar (κ := κ) (ι := ι) a) c = 0 := by
  rw [orthHess_rr, pd_r_pd_r_coordRePolar]

theorem orthHess_coordRePolar_rθ (β : κ → ConeAngle) (a : κ) (c : PolarPoint κ ι)
    (hc : c (.r a) ≠ 0) :
    orthHess β (.r a) (.θ a) (coordRePolar (κ := κ) (ι := ι) a) c = 0 := by
  rw [orthHess_rθ, pd_r_pd_theta_coordRePolar, pd_theta_coordRePolar]
  field_simp [hc]
  ring

theorem orthHess_coordRePolar_θr (β : κ → ConeAngle) (a : κ) (c : PolarPoint κ ι)
    (hc : c (.r a) ≠ 0) :
    orthHess β (.θ a) (.r a) (coordRePolar (κ := κ) (ι := ι) a) c = 0 := by
  rw [orthHess_θr, pd_theta_pd_r_coordRePolar, pd_theta_coordRePolar]
  field_simp [hc]
  ring

/-- **The intrinsic Hessian of the linear coordinate `x = Re(y_a)`**: the only nonzero
orthonormal-frame component is the angular-angular component
`∇²_g u(e_{θ_a}, e_{θ_a}) = (β_a² - 1)/(β_a² r_a) cos θ_a`. This is eq. (4.1) of the audit. -/
theorem orthHess_coordRePolar_tt (β : κ → ConeAngle) (a : κ) (c : PolarPoint κ ι)
    (hc : 0 < c (.r a)) :
    orthHess β (.θ a) (.θ a) (coordRePolar (κ := κ) (ι := ι) a) c =
      ((β a).beta ^ 2 - 1) / ((β a).beta ^ 2 * c (.r a)) * Real.cos (c (.θ a)) := by
  rw [orthHess_tt, pd_theta_pd_theta_coordRePolar, pd_r_coordRePolar]
  have hr : c (.r a) ≠ 0 := hc.ne'
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  field_simp [hr, hb]
  ring

/-! ### Transfer to the real model and the Euclidean comparison -/

/-- Polar coordinates of a point of the real model (the local copy used here). -/
noncomputable def polarOfM3 (y : RealConeModel κ ι) : PolarPoint κ ι
  | .r a => ‖y.cone a‖
  | .θ a => Complex.arg (y.cone a)
  | .s i => y.eucl i

/-- The linear coordinate function `u(y) = Re(y.cone a)` on the real model. -/
noncomputable def coordReModel (a : κ) : RealConeModel κ ι → ℝ :=
  fun y => (y.cone a).re

theorem coordRePolar_polarOf (a : κ) {y : RealConeModel κ ι} (hy : y.cone a ≠ 0) :
    coordRePolar (κ := κ) (ι := ι) a (polarOfM3 y) = coordReModel a y := by
  simp only [coordRePolar, coordReModel, polarOfM3]
  rw [Complex.cos_arg hy]
  have hr : ‖y.cone a‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp

/-- **The intrinsic Hessian of the linear coordinate `Re(y_a)` at a regular point**, in the
orthonormal frame component `(e_{θ_a}, e_{θ_a})`:
`(β_a² - 1)/(β_a² |y_a|) · (Re y_a)/|y_a|`. -/
theorem orthHess_coordReModel_tt (β : κ → ConeAngle) (a : κ) {y : RealConeModel κ ι}
    (hy : y.cone a ≠ 0) :
    orthHess β (.θ a) (.θ a) (coordRePolar (κ := κ) (ι := ι) a) (polarOfM3 y) =
      ((β a).beta ^ 2 - 1) / ((β a).beta ^ 2 * ‖y.cone a‖) *
        ((y.cone a).re / ‖y.cone a‖) := by
  rw [orthHess_coordRePolar_tt β a (polarOfM3 y) (norm_pos_iff.mpr hy)]
  simp only [polarOfM3]
  rw [Complex.cos_arg hy]

/-- The same formula in terms of `Complex.normSq`: `∇²_g u(e_θ, e_θ) =
((β² - 1) Re y_a) / (β² |y_a|²)`. -/
theorem orthHess_coordReModel_tt_eq (β : κ → ConeAngle) (a : κ) {y : RealConeModel κ ι}
    (hy : y.cone a ≠ 0) :
    orthHess β (.θ a) (.θ a) (coordRePolar (κ := κ) (ι := ι) a) (polarOfM3 y) =
      ((β a).beta ^ 2 - 1) * (y.cone a).re /
        ((β a).beta ^ 2 * Complex.normSq (y.cone a)) := by
  rw [orthHess_coordReModel_tt β a hy, Complex.normSq_eq_norm_sq]
  have hr : ‖y.cone a‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp [hr]

/-- The Euclidean second derivative of the linear coordinate `Re(y_a)` vanishes. -/
theorem fderiv_fderiv_coordReModel_eq_zero (a : κ) (y : RealConeModel κ ι) :
    fderiv ℝ (fderiv ℝ (coordReModel (κ := κ) (ι := ι) a)) y = 0 := by
  have h : fderiv ℝ (coordReModel (κ := κ) (ι := ι) a) =
      fun _ => (Complex.reCLM.comp (ConicalKahler.Sobolev.coneProj a)) := by
    funext z
    have hz : HasFDerivAt (coordReModel (κ := κ) (ι := ι) a)
        (Complex.reCLM.comp (ConicalKahler.Sobolev.coneProj a)) z :=
      (Complex.reCLM.comp (ConicalKahler.Sobolev.coneProj a)).hasFDerivAt
    exact hz.fderiv
  rw [h]
  simpa [Function.const] using
    (fderiv_const (𝕜 := ℝ) (E := RealConeModel κ ι)
      (c := (Complex.reCLM.comp (ConicalKahler.Sobolev.coneProj a))))

/-! ### Unboundedness of the intrinsic Hessian of a linear coordinate -/

/-- The point with polar coordinates `r_a = r`, `θ` coordinates `0` and all other radii `1`. -/
noncomputable def rayPolar (a : κ) (r : ℝ) : PolarPoint κ ι :=
  Function.update
    (fun k : ConeVar κ ι => match k with | .θ _ => (0 : ℝ) | _ => 1) (.r a) r

theorem rayPolar_r (a : κ) (r : ℝ) : rayPolar (κ := κ) (ι := ι) a r (.r a) = r := by
  simp [rayPolar]

theorem rayPolar_theta (a : κ) (r : ℝ) : rayPolar (κ := κ) (ι := ι) a r (.θ a) = 0 := by
  simp [rayPolar]

theorem rayPolar_mem_regularPolar (a : κ) {r : ℝ} (hr : 0 < r) :
    rayPolar (κ := κ) (ι := ι) a r ∈ regularPolar κ ι := by
  intro b
  by_cases h : b = a
  · subst h
    rw [rayPolar_r]
    exact hr
  · have hne : (ConeVar.r (κ := κ) (ι := ι) b) ≠ (.r a) := by
      simpa using h
    rw [rayPolar, Function.update_of_ne hne]
    change (0 : ℝ) < 1
    norm_num

theorem orthHess_coordRePolar_tt_ray (β : κ → ConeAngle) (a : κ) {r : ℝ} (hr : 0 < r) :
    orthHess β (.θ a) (.θ a) (coordRePolar (κ := κ) (ι := ι) a) (rayPolar a r) =
      ((β a).beta ^ 2 - 1) / ((β a).beta ^ 2 * r) := by
  rw [orthHess_coordRePolar_tt β a (rayPolar a r) (by simpa [rayPolar] using hr)]
  simp [rayPolar]

/-- **The intrinsic Hessian of a linear coordinate is unbounded near the vertex** for any
`β_a ≠ 1`: `|∇²_g u(e_{θ_a}, e_{θ_a})| = |(β_a² - 1)/(β_a² r_a)| cos θ_a` blows up as
`r_a → 0`. -/
theorem orthHess_coordRePolar_tt_unbounded (β : κ → ConeAngle) (a : κ)
    (hβ : (β a).beta ≠ 1) :
    ∀ M : ℝ, ∃ c ∈ regularPolar κ ι,
      M < |orthHess β (.θ a) (.θ a) (coordRePolar (κ := κ) (ι := ι) a) c| := by
  intro M
  have hb : 0 < (β a).beta := (β a).pos
  have hsq : (β a).beta ^ 2 - 1 ≠ 0 := by
    intro h
    have h2 : (β a).beta ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp h2 with h1 | h1
    · exact hβ h1
    · linarith
  have hnum : 0 < |(β a).beta ^ 2 - 1| := abs_pos.mpr hsq
  have hk : 0 < |(β a).beta ^ 2 - 1| / (β a).beta ^ 2 :=
    div_pos hnum (pow_pos hb 2)
  set K : ℝ := max 1 (M + 1) with hKdef
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMK : M < K := by
    have h1 : M < M + 1 := by linarith
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  set r : ℝ := |(β a).beta ^ 2 - 1| / (β a).beta ^ 2 / K with hrdef
  have hr : 0 < r := div_pos hk hK
  refine ⟨rayPolar a r, rayPolar_mem_regularPolar a hr, ?_⟩
  rw [orthHess_coordRePolar_tt_ray β a hr]
  have hden : 0 < (β a).beta ^ 2 * r := mul_pos (pow_pos hb 2) hr
  rw [abs_div, abs_of_pos hden]
  have hKval : |(β a).beta ^ 2 - 1| / ((β a).beta ^ 2 * r) = K := by
    rw [hrdef]
    have hb2 : (β a).beta ^ 2 ≠ 0 := (pow_pos hb 2).ne'
    have hnum' : |(β a).beta ^ 2 - 1| ≠ 0 := hnum.ne'
    field_simp [hb2, hnum', hK.ne']
  rw [hKval]
  exact hMK

/-! ### Radial functions -/

/-- The polar expression `f(r_a)` of a function of the radius of one cone factor. -/
noncomputable def radialPolar (a : κ) (f : ℝ → ℝ) : PolarPoint κ ι → ℝ :=
  fun c => f (c (.r a))

theorem pd_r_radialPolar (a : κ) (f : ℝ → ℝ) (c : PolarPoint κ ι) :
    pd (.r a) (radialPolar (κ := κ) (ι := ι) a f) c = deriv f (c (.r a)) := by
  simp [radialPolar, pd]

theorem pd_theta_radialPolar (a : κ) (f : ℝ → ℝ) (c : PolarPoint κ ι) :
    pd (.θ a) (radialPolar (κ := κ) (ι := ι) a f) c = 0 := by
  simp [radialPolar, pd]

theorem pd_r_pd_r_radialPolar (a : κ) (f : ℝ → ℝ) (c : PolarPoint κ ι) :
    pd (.r a) (pd (.r a) (radialPolar (κ := κ) (ι := ι) a f)) c =
      deriv (deriv f) (c (.r a)) := by
  have h : pd (.r a) (radialPolar (κ := κ) (ι := ι) a f) =
      fun c : PolarPoint κ ι => deriv f (c (.r a)) :=
    funext (pd_r_radialPolar a f)
  rw [h]
  simp [pd]

theorem pd_theta_pd_theta_radialPolar (a : κ) (f : ℝ → ℝ) (c : PolarPoint κ ι) :
    pd (.θ a) (pd (.θ a) (radialPolar (κ := κ) (ι := ι) a f)) c = 0 := by
  have h : pd (.θ a) (radialPolar (κ := κ) (ι := ι) a f) = 0 :=
    funext (pd_theta_radialPolar a f)
  rw [h]
  simp [pd]

theorem pd_r_pd_theta_radialPolar (a : κ) (f : ℝ → ℝ) (c : PolarPoint κ ι) :
    pd (.r a) (pd (.θ a) (radialPolar (κ := κ) (ι := ι) a f)) c = 0 := by
  have h : pd (.θ a) (radialPolar (κ := κ) (ι := ι) a f) = 0 :=
    funext (pd_theta_radialPolar a f)
  rw [h]
  simp [pd]

theorem pd_theta_pd_r_radialPolar (a : κ) (f : ℝ → ℝ) (c : PolarPoint κ ι) :
    pd (.θ a) (pd (.r a) (radialPolar (κ := κ) (ι := ι) a f)) c = 0 := by
  have h : pd (.r a) (radialPolar (κ := κ) (ι := ι) a f) =
      fun c : PolarPoint κ ι => deriv f (c (.r a)) :=
    funext (pd_r_radialPolar a f)
  rw [h]
  simp [pd]

theorem orthHess_radialPolar_rr (β : κ → ConeAngle) (a : κ) (f : ℝ → ℝ)
    (c : PolarPoint κ ι) :
    orthHess β (.r a) (.r a) (radialPolar (κ := κ) (ι := ι) a f) c =
      deriv (deriv f) (c (.r a)) := by
  rw [orthHess_rr, pd_r_pd_r_radialPolar]

theorem orthHess_radialPolar_tt (β : κ → ConeAngle) (a : κ) (f : ℝ → ℝ)
    (c : PolarPoint κ ι) (hc : c (.r a) ≠ 0) :
    orthHess β (.θ a) (.θ a) (radialPolar (κ := κ) (ι := ι) a f) c =
      deriv f (c (.r a)) / c (.r a) := by
  rw [orthHess_tt, pd_theta_pd_theta_radialPolar, pd_r_radialPolar]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  field_simp [hc, hb]
  ring

theorem orthHess_radialPolar_rθ (β : κ → ConeAngle) (a : κ) (f : ℝ → ℝ)
    (c : PolarPoint κ ι) (hc : c (.r a) ≠ 0) :
    orthHess β (.r a) (.θ a) (radialPolar (κ := κ) (ι := ι) a f) c = 0 := by
  rw [orthHess_rθ, pd_r_pd_theta_radialPolar, pd_theta_radialPolar]
  field_simp [hc]
  ring

theorem orthHess_radialPolar_θr (β : κ → ConeAngle) (a : κ) (f : ℝ → ℝ)
    (c : PolarPoint κ ι) (hc : c (.r a) ≠ 0) :
    orthHess β (.θ a) (.r a) (radialPolar (κ := κ) (ι := ι) a f) c = 0 := by
  rw [orthHess_θr, pd_theta_pd_r_radialPolar, pd_theta_radialPolar]
  field_simp [hc]
  ring

/-- For a radial function `f(r_a)`, the trace of the intrinsic Hessian is the radial
Laplacian `f''(r_a) + f'(r_a)/r_a`. -/
theorem orthHess_radialPolar_trace_factor (β : κ → ConeAngle) (a : κ) (f : ℝ → ℝ)
    (c : PolarPoint κ ι) (hc : c (.r a) ≠ 0) :
    orthHess β (.r a) (.r a) (radialPolar (κ := κ) (ι := ι) a f) c +
      orthHess β (.θ a) (.θ a) (radialPolar (κ := κ) (ι := ι) a f) c =
      deriv (deriv f) (c (.r a)) + deriv f (c (.r a)) / c (.r a) := by
  rw [orthHess_radialPolar_rr, orthHess_radialPolar_tt β a f c hc]

/-! ### The intrinsic Hessian of a linear coordinate is not in `L²` (audit eq. (4.2)) -/

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

lemma lintegral_Ioo_inv : ∫⁻ r in Ioo (0:ℝ) 1, ENNReal.ofReal (r⁻¹) = ⊤ := by
  have hnot : ¬ IntegrableOn (fun r : ℝ => r⁻¹) (Ioo 0 1) := by
    intro h
    have h' : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Ioo 0 1) := by
      simpa [Real.rpow_neg_one] using h
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) (t := 1) zero_lt_one).mp h'
    norm_num at this
  by_contra hne
  have hne' : ∫⁻ r, ENNReal.ofReal (r⁻¹) ∂(volume.restrict (Ioo (0:ℝ) 1)) ≠ ⊤ := hne
  have hint : Integrable (fun r : ℝ => r⁻¹) (volume.restrict (Ioo (0:ℝ) 1)) := by
    rw [← MeasureTheory.lintegral_ofReal_ne_top_iff_integrable]
    · exact hne'
    · exact measurable_inv.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact inv_nonneg.mpr hr.1.le
  exact hnot hint

lemma norm_sq_fin2 (x : E₂) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma sphere_coord_pos :
    ∫⁻ ξ : ConicalKahler.Sobolev.Sph 2,
        ENNReal.ofReal (((ξ : E₂) 0) ^ 2) ∂(ConicalKahler.Sobolev.sphMeasure 2) ≠ 0 := by
  let U : Set (ConicalKahler.Sobolev.Sph 2) := {ξ | (1 : ℝ) / 2 < (ξ : E₂) 0}
  have hcont : Continuous (fun ξ : ConicalKahler.Sobolev.Sph 2 => (ξ : E₂) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
  have hUopen : IsOpen U := isOpen_lt continuous_const hcont
  have hUne : U.Nonempty := by
    refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩
    change (1 : ℝ) / 2 < (EuclideanSpace.single 0 1 : E₂) 0
    norm_num [EuclideanSpace.single]
  have hσU : ConicalKahler.Sobolev.sphMeasure 2 U ≠ 0 := hUopen.measure_ne_zero _ hUne
  have hmono1 : ∫⁻ ξ in U, ENNReal.ofReal ((1:ℝ)/4) ∂(ConicalKahler.Sobolev.sphMeasure 2)
      ≤ ∫⁻ ξ in U, ENNReal.ofReal (((ξ : E₂) 0) ^ 2) ∂(ConicalKahler.Sobolev.sphMeasure 2) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hUopen.measurableSet] with ξ hξ
    apply ENNReal.ofReal_le_ofReal
    have hx : (1:ℝ)/2 < (ξ : E₂) 0 := hξ
    nlinarith
  have hmono2 : ∫⁻ ξ in U, ENNReal.ofReal (((ξ : E₂) 0) ^ 2)
        ∂(ConicalKahler.Sobolev.sphMeasure 2)
      ≤ ∫⁻ ξ : ConicalKahler.Sobolev.Sph 2, ENNReal.ofReal (((ξ : E₂) 0) ^ 2)
        ∂(ConicalKahler.Sobolev.sphMeasure 2) := by
    simpa using lintegral_mono_set (μ := ConicalKahler.Sobolev.sphMeasure 2)
      (f := fun ξ : ConicalKahler.Sobolev.Sph 2 => ENNReal.ofReal (((ξ : E₂) 0) ^ 2))
      (subset_univ U)
  have hpos : ENNReal.ofReal ((1:ℝ)/4) * ConicalKahler.Sobolev.sphMeasure 2 U ≠ 0 :=
    (ENNReal.mul_pos (by simp) hσU).ne' 
  intro hzero
  have hchain := le_trans (by rw [setLIntegral_const]) (le_trans hmono1 hmono2)
  rw [hzero] at hchain
  have : ENNReal.ofReal ((1:ℝ)/4) * ConicalKahler.Sobolev.sphMeasure 2 U = 0 :=
    le_antisymm hchain zero_le
  exact hpos this

example (p : ConicalKahler.Sobolev.Sph 2 × Ioi (0:ℝ)) :
    (((ConicalKahler.Sobolev.sphPolarMap p) 0) ^ 2) /
        ((((ConicalKahler.Sobolev.sphPolarMap p) 0) ^ 2 +
          ((ConicalKahler.Sobolev.sphPolarMap p) 1) ^ 2) ^ 2) =
      (((p.1 : E₂) 0) ^ 2) / ((p.2 : ℝ) ^ 2) := by
  have h0 : ConicalKahler.Sobolev.sphPolarMap p 0 = (p.2 : ℝ) * ((p.1 : E₂) 0) := by
    simp [ConicalKahler.Sobolev.sphPolarMap]
  have h1 : ConicalKahler.Sobolev.sphPolarMap p 1 = (p.2 : ℝ) * ((p.1 : E₂) 1) := by
    simp [ConicalKahler.Sobolev.sphPolarMap]
  have hnorm : ‖(p.1 : E₂)‖ = 1 := by
    have := p.1.2
    simpa [Metric.mem_sphere, dist_zero_right] using this
  have hsq : ((p.1 : E₂) 0) ^ 2 + ((p.1 : E₂) 1) ^ 2 = 1 := by
    have := norm_sq_fin2 (p.1 : E₂)
    rw [hnorm] at this
    norm_num at this
    linarith
  have hr : (p.2 : ℝ) ≠ 0 := p.2.2.ne'
  rw [h0, h1]
  have hsum : ((p.2 : ℝ) * ((p.1 : E₂) 0)) ^ 2 + ((p.2 : ℝ) * ((p.1 : E₂) 1)) ^ 2
      = (p.2 : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, hsq, mul_one]
  rw [hsum]
  field_simp [hr]

lemma lintegral_radial_inv_sq :
    ∫⁻ r : Ioi (0:ℝ),
        (if (r:ℝ) < 1 then ENNReal.ofReal (1 / (r:ℝ) ^ 2) else 0)
        ∂(ConicalKahler.Sobolev.radMeasure 2) = ⊤ := by
  have hbmeas : Measurable
      (fun r : ℝ => if r < 1 then ENNReal.ofReal (1 / r ^ 2) else 0) := by
    refine Measurable.ite measurableSet_Iio ?_ measurable_const
    fun_prop
  rw [ConicalKahler.Sobolev.lintegral_radMeasure (d := 2)
    (f := fun r : ℝ => if r < 1 then ENNReal.ofReal (1 / r ^ 2) else 0) hbmeas]
  have hcongr : (fun r : ℝ => ENNReal.ofReal (r ^ (2 - 1)) *
        (if r < 1 then ENNReal.ofReal (1 / r ^ 2) else 0))
      =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (Ioo (0:ℝ) 1).indicator (fun r : ℝ => ENNReal.ofReal (r⁻¹)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrpos : (0:ℝ) < r := hr
    by_cases hr1 : r < 1
    · have hmem : r ∈ Ioo (0:ℝ) 1 := ⟨hrpos, hr1⟩
      rw [indicator_of_mem hmem, if_pos hr1]
      have hp : r ^ (2 - 1) = r := by norm_num
      rw [hp, ← ENNReal.ofReal_mul hrpos.le]
      congr 1
      field_simp [hrpos.ne']
    · have hnot : r ∉ Ioo (0:ℝ) 1 := fun h => hr1 h.2
      rw [indicator_of_notMem hnot, if_neg hr1, mul_zero]
  rw [lintegral_congr_ae hcongr, lintegral_indicator measurableSet_Ioo]
  rw [Measure.restrict_restrict_of_subset (s := Ioo (0:ℝ) 1) (t := Ioi (0:ℝ))
    (μ := (volume : Measure ℝ)) Ioo_subset_Ioi_self]
  exact lintegral_Ioo_inv

lemma sphPolarMap_coord_frac (p : ConicalKahler.Sobolev.Sph 2 × Ioi (0:ℝ)) :
    (((ConicalKahler.Sobolev.sphPolarMap p) 0) ^ 2) /
        ((((ConicalKahler.Sobolev.sphPolarMap p) 0) ^ 2 +
          ((ConicalKahler.Sobolev.sphPolarMap p) 1) ^ 2) ^ 2) =
      (((p.1 : E₂) 0) ^ 2) / ((p.2 : ℝ) ^ 2) := by
  have h0 : ConicalKahler.Sobolev.sphPolarMap p 0 = (p.2 : ℝ) * ((p.1 : E₂) 0) := by
    simp [ConicalKahler.Sobolev.sphPolarMap]
  have h1 : ConicalKahler.Sobolev.sphPolarMap p 1 = (p.2 : ℝ) * ((p.1 : E₂) 1) := by
    simp [ConicalKahler.Sobolev.sphPolarMap]
  have hnorm : ‖(p.1 : E₂)‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using p.1.2
  have hsq : ((p.1 : E₂) 0) ^ 2 + ((p.1 : E₂) 1) ^ 2 = 1 := by
    have := norm_sq_fin2 (p.1 : E₂)
    rw [hnorm] at this
    norm_num at this
    linarith
  have hr : (p.2 : ℝ) ≠ 0 := p.2.2.ne'
  rw [h0, h1]
  have hsum : ((p.2 : ℝ) * ((p.1 : E₂) 0)) ^ 2 + ((p.2 : ℝ) * ((p.1 : E₂) 1)) ^ 2
      = (p.2 : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, hsq, mul_one]
  rw [hsum]
  field_simp [hr]

theorem lintegral_plane_coord_sq_div_normSq_sq_ball :
    ∫⁻ x in Metric.ball (0 : E₂) 1,
      ENNReal.ofReal ((x 0) ^ 2 / ((x 0) ^ 2 + (x 1) ^ 2) ^ 2) = ⊤ := by
  have h0 : Measurable (fun x : E₂ => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable
  have h1 : Measurable (fun x : E₂ => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable
  have hGmeas : Measurable (fun x : E₂ =>
      ENNReal.ofReal ((x 0) ^ 2 / ((x 0) ^ 2 + (x 1) ^ 2) ^ 2)) := by
    exact ENNReal.measurable_ofReal.comp
      ((h0.pow_const 2).div (((h0.pow_const 2).add (h1.pow_const 2)).pow_const 2))
  rw [← lintegral_indicator measurableSet_ball]
  rw [ConicalKahler.Sobolev.lintegral_polar (d := 2)]
  let a : ConicalKahler.Sobolev.Sph 2 → ℝ≥0∞ :=
    fun ξ => ENNReal.ofReal (((ξ : E₂) 0) ^ 2)
  let b : Ioi (0:ℝ) → ℝ≥0∞ :=
    fun r => if (r:ℝ) < 1 then ENNReal.ofReal (1 / (r:ℝ) ^ 2) else 0
  have hprod : ∀ p : ConicalKahler.Sobolev.Sph 2 × Ioi (0:ℝ),
      (Metric.ball (0 : E₂) 1).indicator
        (fun x : E₂ => ENNReal.ofReal ((x 0) ^ 2 / ((x 0) ^ 2 + (x 1) ^ 2) ^ 2))
        (ConicalKahler.Sobolev.sphPolarMap p) = a p.1 * b p.2 := by
    intro p
    by_cases hr1 : (p.2 : ℝ) < 1
    · have hmem : ConicalKahler.Sobolev.sphPolarMap p ∈ Metric.ball (0 : E₂) 1 := by
        rw [Metric.mem_ball, dist_zero_right, ConicalKahler.Sobolev.norm_sphPolarMap]
        exact hr1
      rw [indicator_of_mem hmem]
      simp only [a, b]
      rw [if_pos hr1]
      change ENNReal.ofReal _ = ENNReal.ofReal (((p.1 : E₂) 0) ^ 2) *
        ENNReal.ofReal (1 / (p.2 : ℝ) ^ 2)
      rw [sphPolarMap_coord_frac p, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      ring
    · have hnot : ConicalKahler.Sobolev.sphPolarMap p ∉ Metric.ball (0 : E₂) 1 := by
        rw [Metric.mem_ball, dist_zero_right, ConicalKahler.Sobolev.norm_sphPolarMap]
        exact hr1
      rw [indicator_of_notMem hnot]
      simp only [a, b]
      rw [if_neg hr1, mul_zero]
  simp_rw [hprod]
  have hameas : AEMeasurable a (ConicalKahler.Sobolev.sphMeasure 2) := by
    have hcont : Continuous (fun ξ : ConicalKahler.Sobolev.Sph 2 => ((ξ : E₂) 0) ^ 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).pow 2
    exact (ENNReal.measurable_ofReal.comp hcont.measurable).aemeasurable
  have hbmeas : AEMeasurable b (ConicalKahler.Sobolev.radMeasure 2) := by
    have hm : Measurable b := by
      refine Measurable.ite (measurableSet_Iio.preimage measurable_subtype_coe) ?_ measurable_const
      fun_prop
    exact hm.aemeasurable
  rw [MeasureTheory.lintegral_prod_mul (μ := ConicalKahler.Sobolev.sphMeasure 2)
    (ν := ConicalKahler.Sobolev.radMeasure 2) (f := a) (g := b) hameas hbmeas]
  rw [lintegral_radial_inv_sq]
  exact ENNReal.mul_top sphere_coord_pos

/-! ### The single cone model: divergence of the `L²` integral of the intrinsic Hessian -/

/-- The real coordinates of a single 2D cone factor, identified with `Fin 2`. -/
def coneIndexUnitEmptyEquivFinTwo : RealConeIndex Unit Empty ≃ Fin 2 where
  toFun
    | .inl (i, _) => i
    | .inr j => j.elim
  invFun i := .inl (i, ())
  left_inv := by
    rintro (⟨i, ⟨⟩⟩ | j)
    · rfl
    · exact j.elim
  right_inv := by intro i; rfl

theorem coordIso_unitEmpty_zero (y : RealConeModel Unit Empty) :
    (y.cone ()).re = (coordIso coneIndexUnitEmptyEquivFinTwo y) 0 := by
  simp [RealConeModel.cone, coordIso, coneIndexUnitEmptyEquivFinTwo]

theorem coordIso_unitEmpty_one (y : RealConeModel Unit Empty) :
    (y.cone ()).im = (coordIso coneIndexUnitEmptyEquivFinTwo y) 1 := by
  simp [RealConeModel.cone, coordIso, coneIndexUnitEmptyEquivFinTwo]

theorem normSq_cone_unitEmpty (y : RealConeModel Unit Empty) :
    Complex.normSq (y.cone ()) =
      (coordIso coneIndexUnitEmptyEquivFinTwo y 0) ^ 2 +
        (coordIso coneIndexUnitEmptyEquivFinTwo y 1) ^ 2 := by
  rw [Complex.normSq_apply]
  simp [RealConeModel.cone, coordIso, coneIndexUnitEmptyEquivFinTwo]
  ring

/-- **Audit eq. (4.2) on the single 2D cone**: for `β ≠ 1`, the squared intrinsic Hessian
of the linear coordinate `Re(y)` has divergent `L²` integral on the unit ball. -/
theorem lintegral_singleCone_hessian_coordRe_sq (β : Unit → ConeAngle)
    (hβ : (β ()).beta ≠ 1) :
    ∫⁻ y in Metric.ball (0 : RealConeModel Unit Empty) 1,
      ENNReal.ofReal ((orthHess β (.θ ()) (.θ ())
        (coordRePolar (κ := Unit) (ι := Empty) ()) (polarOfM3 y)) ^ 2)
      ∂(productConeVolume (ι := Empty) β) = ⊤ := by
  let F : RealConeModel Unit Empty → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((orthHess β (.θ ()) (.θ ())
      (coordRePolar (κ := Unit) (ι := Empty) ()) (polarOfM3 y)) ^ 2)
  let G : E₂ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((((β ()).beta ^ 2 - 1) * x 0 /
      ((β ()).beta ^ 2 * (x 0 ^ 2 + x 1 ^ 2))) ^ 2)
  have hFG : ∀ y : RealConeModel Unit Empty, y.cone () ≠ 0 →
      F y = G (coordIso coneIndexUnitEmptyEquivFinTwo y) := by
    intro y hy
    simp only [F, G]
    rw [orthHess_coordReModel_tt_eq β () hy]
    rw [← normSq_cone_unitEmpty y, coordIso_unitEmpty_zero y]
  have hnull : volume {y : RealConeModel Unit Empty | y.cone () = 0} = 0 := by
    have hset : {y : RealConeModel Unit Empty | y.cone () = 0} = {0} := by
      ext y
      constructor
      · intro hy
        apply RealConeModel.ext_cone_eucl
        · intro a; cases a; simpa using hy
        · intro i; exact i.elim
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        simp
    rw [hset, measure_singleton]
  have hae : F =ᵐ[(volume : Measure (RealConeModel Unit Empty))]
      fun y => G (coordIso coneIndexUnitEmptyEquivFinTwo y) := by
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hnull] with y hy
    exact hFG y hy
  have hGmeas : Measurable G := by
    have h0 : Measurable (fun x : E₂ => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable
    have h1 : Measurable (fun x : E₂ => x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable
    simp only [G]
    refine ENNReal.measurable_ofReal.comp ?_
    have hinner : Measurable (fun x : E₂ =>
        (((β ()).beta ^ 2 - 1) * x 0) /
          ((β ()).beta ^ 2 * (x 0 ^ 2 + x 1 ^ 2))) := by
      refine (measurable_const.mul h0).div ?_
      exact measurable_const.mul ((h0.pow_const 2).add (h1.pow_const 2))
    exact hinner.pow_const 2
  have hvol : productConeVolume (ι := Empty) β =
      ENNReal.ofReal ((β ()).beta) • (volume : Measure (RealConeModel Unit Empty)) := by
    rw [productConeVolume_eq]
    simp
  have hchange : ∫⁻ y in Metric.ball (0 : RealConeModel Unit Empty) 1, F y ∂volume
      = ∫⁻ x in Metric.ball (0 : E₂) 1, G x ∂volume := by
    let L : RealConeModel Unit Empty ≃ₗᵢ[ℝ] E₂ := coordIso coneIndexUnitEmptyEquivFinTwo
    have hpre : L ⁻¹' Metric.ball (0 : E₂) 1 =
        Metric.ball (0 : RealConeModel Unit Empty) 1 := by
      ext y
      simp [L, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    rw [← hpre]
    calc ∫⁻ y in L ⁻¹' Metric.ball (0 : E₂) 1, F y ∂volume
        = ∫⁻ y in L ⁻¹' Metric.ball (0 : E₂) 1, G (L y) ∂volume := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_of_ae hae] with y hy
          exact hy
      _ = ∫⁻ x in Metric.ball (0 : E₂) 1, G x ∂volume :=
          L.measurePreserving.setLIntegral_comp_preimage measurableSet_ball hGmeas
  have hb : (β ()).beta ≠ 0 := (β ()).pos.ne'
  have hCpos : 0 < (((β ()).beta ^ 2 - 1) / (β ()).beta ^ 2) ^ 2 := by
    have hsq : (β ()).beta ^ 2 - 1 ≠ 0 := by
      intro h
      have h2 : (β ()).beta ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp h2 with h1 | h1
      · exact hβ h1
      · linarith [(β ()).pos]
    have hq : ((β ()).beta ^ 2 - 1) / (β ()).beta ^ 2 ≠ 0 :=
      div_ne_zero hsq (pow_ne_zero 2 hb)
    positivity
  let C : ℝ := (((β ()).beta ^ 2 - 1) / (β ()).beta ^ 2) ^ 2
  let Frac : E₂ → ℝ := fun x => (x 0) ^ 2 / ((x 0) ^ 2 + (x 1) ^ 2) ^ 2
  have hFracmeas : Measurable (fun x : E₂ => ENNReal.ofReal (Frac x)) := by
    have h0 : Measurable (fun x : E₂ => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable
    have h1 : Measurable (fun x : E₂ => x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable
    simp only [Frac]
    exact ENNReal.measurable_ofReal.comp
      ((h0.pow_const 2).div (((h0.pow_const 2).add (h1.pow_const 2)).pow_const 2))
  have haeG : G =ᵐ[volume]
      fun x : E₂ => ENNReal.ofReal C * ENNReal.ofReal (Frac x) := by
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
      (measure_singleton (0 : E₂))] with x hx
    have hxne : x ≠ 0 := by simpa using hx
    have hsum : (x 0) ^ 2 + (x 1) ^ 2 ≠ 0 := by
      intro hs
      apply hxne
      have hn := norm_sq_fin2 x
      rw [hs] at hn
      have hnorm : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
      exact norm_eq_zero.mp hnorm
    simp only [G, C, Frac]
    have halg : ((((β ()).beta ^ 2 - 1) * x 0) /
        ((β ()).beta ^ 2 * (x 0 ^ 2 + x 1 ^ 2))) ^ 2 =
        (((β ()).beta ^ 2 - 1) / (β ()).beta ^ 2) ^ 2 *
          ((x 0) ^ 2 / ((x 0) ^ 2 + (x 1) ^ 2) ^ 2) := by
      field_simp [hb, hsum]
    rw [halg, ENNReal.ofReal_mul (by positivity)]
  have hGint : ∫⁻ x in Metric.ball (0 : E₂) 1, G x ∂volume = ⊤ := by
    calc ∫⁻ x in Metric.ball (0 : E₂) 1, G x ∂volume
        = ∫⁻ x in Metric.ball (0 : E₂) 1,
            ENNReal.ofReal C * ENNReal.ofReal (Frac x) ∂volume := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_of_ae haeG] with x hx
          exact hx
      _ = ENNReal.ofReal C *
            ∫⁻ x in Metric.ball (0 : E₂) 1, ENNReal.ofReal (Frac x) ∂volume := by
          rw [lintegral_const_mul _ hFracmeas]
      _ = ENNReal.ofReal C * ⊤ := by
          rw [show (∫⁻ x in Metric.ball (0 : E₂) 1, ENNReal.ofReal (Frac x) ∂volume) = ⊤ from
            lintegral_plane_coord_sq_div_normSq_sq_ball]
      _ = ⊤ := ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hCpos)
  change ∫⁻ y in Metric.ball (0 : RealConeModel Unit Empty) 1, F y
      ∂(productConeVolume (ι := Empty) β) = ⊤
  rw [hvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, hchange, hGint]
  exact ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (β ()).pos)

/-! ### Auxiliary: the frame expression agrees with the coordinate expression -/

theorem pd_mul_local {a U : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (ha : DifferentiableAt ℝ a c) (hU : DifferentiableAt ℝ U c) (k : ConeVar κ ι) :
    pd k (fun c => a c * U c) c = pd k a c * U c + a c * pd k U c := by
  change pd k (a * U) c = pd k a c * U c + a c * pd k U c
  rw [pd_eq_fderiv (ha.mul hU), pd_eq_fderiv ha, pd_eq_fderiv hU]
  rw [fderiv_mul ha hU]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem differentiableAt_pd_local {U : PolarPoint κ ι → ℝ} {c : PolarPoint κ ι}
    (hU : ContDiffAt ℝ 2 U c) (l : ConeVar κ ι) :
    DifferentiableAt ℝ (pd l U) c := by
  have hev : pd l U =ᶠ[𝓝 c] fun c' => fderiv ℝ U c' (Pi.single l 1) := by
    filter_upwards [hU.eventually (by simp)] with c' hc'
    exact pd_eq_fderiv (hc'.differentiableAt (by norm_num)) l
  have hD : DifferentiableAt ℝ (fderiv ℝ U) c :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (hD.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hev

/-- Inverse scaling factor `orthScale⁻¹`. -/
noncomputable def scaleInv (β : κ → ConeAngle) (k : ConeVar κ ι) (c : PolarPoint κ ι) : ℝ :=
  (orthScale β k c)⁻¹

@[simp] theorem scaleInv_theta (β : κ → ConeAngle) (a : κ) (c : PolarPoint κ ι) :
    scaleInv β (.θ a) c = ((β a).beta * c (.r a))⁻¹ := by
  simp [scaleInv, orthScale]

@[simp] theorem scaleInv_r (β : κ → ConeAngle) (a : κ) (c : PolarPoint κ ι) :
    scaleInv β (.r a) c = 1 := by
  simp [scaleInv, orthScale]

@[simp] theorem scaleInv_s (β : κ → ConeAngle) (i : ι) (c : PolarPoint κ ι) :
    scaleInv β (.s i) c = 1 := by
  simp [scaleInv, orthScale]

theorem orthD_eq_scaleInv (β : κ → ConeAngle) (k : ConeVar κ ι) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    orthD β k U c = scaleInv β k c * pd k U c := rfl

theorem differentiableAt_scaleInv_r (β : κ → ConeAngle) (a : κ) (c : PolarPoint κ ι) :
    DifferentiableAt ℝ (scaleInv β (.r a)) c := by
  have h : DifferentiableAt ℝ (fun _ : PolarPoint κ ι => (1 : ℝ)) c :=
    differentiableAt_const _
  convert h using 1
  funext x
  simp [scaleInv, orthScale]

theorem differentiableAt_scaleInv_s (β : κ → ConeAngle) (i : ι) (c : PolarPoint κ ι) :
    DifferentiableAt ℝ (scaleInv β (.s i)) c := by
  have h : DifferentiableAt ℝ (fun _ : PolarPoint κ ι => (1 : ℝ)) c :=
    differentiableAt_const _
  convert h using 1
  funext x
  simp [scaleInv, orthScale]

theorem differentiableAt_scaleInv_theta (β : κ → ConeAngle) (a : κ) {c : PolarPoint κ ι}
    (hc : c (.r a) ≠ 0) :
    DifferentiableAt ℝ (scaleInv β (.θ a)) c := by
  have h1 : DifferentiableAt ℝ (fun c : PolarPoint κ ι => (β a).beta * c (.r a)) c :=
    (differentiableAt_const _).mul (differentiableAt_apply (𝕜 := ℝ) (.r a) c)
  have h2 : DifferentiableAt ℝ (fun c : PolarPoint κ ι => (β a).beta * c (.r a))⁻¹ c :=
    h1.inv (mul_ne_zero (β a).pos.ne' hc)
  convert h2 using 1
  funext x
  simp [scaleInv, orthScale]

theorem pd_scaleInv_theta_of_ne_r (β : κ → ConeAngle) (a : κ) {k : ConeVar κ ι}
    (hk : k ≠ .r a) (c : PolarPoint κ ι) :
    pd k (scaleInv β (.θ a)) c = 0 := by
  simp [scaleInv, orthScale, pd, Function.update_of_ne (Ne.symm hk)]

theorem pd_r_scaleInv_theta (β : κ → ConeAngle) (a : κ) {c : PolarPoint κ ι}
    (hc : c (.r a) ≠ 0) :
    pd (.r a) (scaleInv β (.θ a)) c =
      -1 / ((β a).beta * c (.r a) ^ 2) := by
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hlin : HasDerivAt (fun t : ℝ => (β a).beta * t) (β a).beta (c (.r a)) := by
    simpa using (hasDerivAt_id (c (.r a))).const_mul ((β a).beta)
  have hnonzero : (β a).beta * c (.r a) ≠ 0 := mul_ne_zero hb hc
  have hinv := hlin.inv hnonzero
  simp only [scaleInv, orthScale, pd, Function.update_self,
    Function.update_of_ne (by simp : (ConeVar.θ a) ≠ (ConeVar.r a))]
  refine hinv.deriv.trans ?_
  field_simp [hb, hc]

theorem pd_scaleInv_r (β : κ → ConeAngle) (a : κ) (k : ConeVar κ ι) (c : PolarPoint κ ι) :
    pd k (scaleInv β (.r a)) c = 0 := by
  simp [scaleInv, orthScale, pd]

theorem pd_scaleInv_s (β : κ → ConeAngle) (i : ι) (k : ConeVar κ ι) (c : PolarPoint κ ι) :
    pd k (scaleInv β (.s i)) c = 0 := by
  simp [scaleInv, orthScale, pd]

theorem orthD_r (β : κ → ConeAngle) (a : κ) (U : PolarPoint κ ι → ℝ) :
    orthD β (.r a) U = pd (.r a) U := by
  funext c; simp [orthD, orthScale]

theorem orthD_s (β : κ → ConeAngle) (i : ι) (U : PolarPoint κ ι → ℝ) :
    orthD β (.s i) U = pd (.s i) U := by
  funext c; simp [orthD, orthScale]

theorem frameHess_rr (β : κ → ConeAngle) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    frameHess β (.r a) (.r a) U c = pd (.r a) (pd (.r a) U) c := by
  unfold frameHess
  rw [Finset.sum_eq_zero]
  · rw [orthD_r, orthD_r]
    simp
  · intro m _
    simp [frameConn]

theorem frameHess_ss (β : κ → ConeAngle) (i : ι) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    frameHess β (.s i) (.s i) U c = pd (.s i) (pd (.s i) U) c := by
  unfold frameHess
  rw [Finset.sum_eq_zero]
  · rw [orthD_s, orthD_s]
    simp
  · intro m _
    simp [frameConn]

theorem frameHess_rθ (β : κ → ConeAngle) (a : κ) {U : PolarPoint κ ι → ℝ}
    {c : PolarPoint κ ι} (hU : ContDiffAt ℝ 2 U c) (hc : c (.r a) ≠ 0) :
    frameHess β (.r a) (.θ a) U c =
      ((β a).beta * c (.r a))⁻¹ *
        (pd (.r a) (pd (.θ a) U) c - (c (.r a))⁻¹ * pd (.θ a) U c) := by
  have hsum : (∑ m, frameConn β (.r a) (.θ a) m c * orthD β m U c) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m <;> simp [frameConn]
  have hframe : frameHess β (.r a) (.θ a) U c =
      pd (.r a) (fun c => scaleInv β (.θ a) c * pd (.θ a) U c) c := by
    unfold frameHess
    rw [hsum, sub_zero]
    change orthD β (.r a) (orthD β (.θ a) U) c = _
    rw [orthD_r]
    rfl
  rw [hframe, pd_mul_local (differentiableAt_scaleInv_theta β a hc)
    (differentiableAt_pd_local hU (.θ a)) (.r a)]
  rw [pd_r_scaleInv_theta β a hc]
  simp only [scaleInv_theta]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  field_simp [hb, hc]
  ring

theorem frameHess_θr (β : κ → ConeAngle) (a : κ) {U : PolarPoint κ ι → ℝ}
    {c : PolarPoint κ ι} (hU : ContDiffAt ℝ 2 U c) (hc : c (.r a) ≠ 0) :
    frameHess β (.θ a) (.r a) U c =
      ((β a).beta * c (.r a))⁻¹ *
        (pd (.θ a) (pd (.r a) U) c - (c (.r a))⁻¹ * pd (.θ a) U c) := by
  have hstep : orthD β (.θ a) (orthD β (.r a) U) c =
      ((β a).beta * c (.r a))⁻¹ * pd (.θ a) (pd (.r a) U) c := by
    rw [orthD_r]
    change scaleInv β (.θ a) c * pd (.θ a) (pd (.r a) U) c = _
    rw [scaleInv_theta]
  have hsum : (∑ m, frameConn β (.θ a) (.r a) m c * orthD β m U c) =
      (c (.r a))⁻¹ * ((β a).beta * c (.r a))⁻¹ * pd (.θ a) U c := by
    rw [Finset.sum_eq_single (.θ a)]
    · simp [frameConn, orthD, orthScale]
      ring
    · intro m _ hm
      cases m with
      | r b => simp [frameConn]
      | θ b =>
          have hb : b ≠ a := fun h => hm (by rw [h])
          simp [frameConn, hb, Ne.symm hb]
      | s i => simp [frameConn]
    · intro h; simp at h
  unfold frameHess
  rw [hstep, hsum]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  field_simp [hb, hc]

theorem frameHess_tt (β : κ → ConeAngle) (a : κ) {U : PolarPoint κ ι → ℝ}
    {c : PolarPoint κ ι} (hU : ContDiffAt ℝ 2 U c) (hc : c (.r a) ≠ 0) :
    frameHess β (.θ a) (.θ a) U c =
      ((β a).beta * c (.r a))⁻¹ ^ 2 *
        (pd (.θ a) (pd (.θ a) U) c + (β a).beta ^ 2 * c (.r a) * pd (.r a) U c) := by
  have hstep : orthD β (.θ a) (orthD β (.θ a) U) c =
      scaleInv β (.θ a) c ^ 2 * pd (.θ a) (pd (.θ a) U) c := by
    have hinner : orthD β (.θ a) U =
        fun c => scaleInv β (.θ a) c * pd (.θ a) U c := rfl
    rw [hinner]
    change scaleInv β (.θ a) c *
      pd (.θ a) (fun c => scaleInv β (.θ a) c * pd (.θ a) U c) c = _
    rw [pd_mul_local (differentiableAt_scaleInv_theta β a hc)
      (differentiableAt_pd_local hU (.θ a)) (.θ a)]
    rw [pd_scaleInv_theta_of_ne_r β a (by simp) c]
    ring
  have hsum : (∑ m, frameConn β (.θ a) (.θ a) m c * orthD β m U c) =
      -(c (.r a))⁻¹ * pd (.r a) U c := by
    rw [Finset.sum_eq_single (.r a)]
    · simp [frameConn, orthD_r]
    · intro m _ hm
      cases m with
      | r b =>
          have hb : b ≠ a := fun h => hm (by rw [h])
          simp [frameConn, hb, Ne.symm hb]
      | θ b => simp [frameConn]
      | s i => simp [frameConn]
    · intro h; simp at h
  unfold frameHess
  rw [hstep, hsum]
  simp only [scaleInv_theta]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  field_simp [hb, hc]
  ring

theorem frameHess_eq_orthHess_rr (β : κ → ConeAngle) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    frameHess β (.r a) (.r a) U c = orthHess β (.r a) (.r a) U c := by
  rw [frameHess_rr, orthHess_rr]

theorem frameHess_eq_orthHess_ss (β : κ → ConeAngle) (i : ι) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    frameHess β (.s i) (.s i) U c = orthHess β (.s i) (.s i) U c := by
  rw [frameHess_ss, orthHess_ss]

theorem frameHess_eq_orthHess_rθ (β : κ → ConeAngle) (a : κ) {U : PolarPoint κ ι → ℝ}
    {c : PolarPoint κ ι} (hU : ContDiffAt ℝ 2 U c) (hc : c (.r a) ≠ 0) :
    frameHess β (.r a) (.θ a) U c = orthHess β (.r a) (.θ a) U c := by
  rw [frameHess_rθ β a hU hc, orthHess_rθ]

theorem frameHess_eq_orthHess_θr (β : κ → ConeAngle) (a : κ) {U : PolarPoint κ ι → ℝ}
    {c : PolarPoint κ ι} (hU : ContDiffAt ℝ 2 U c) (hc : c (.r a) ≠ 0) :
    frameHess β (.θ a) (.r a) U c = orthHess β (.θ a) (.r a) U c := by
  rw [frameHess_θr β a hU hc, orthHess_θr]

theorem frameHess_eq_orthHess_tt (β : κ → ConeAngle) (a : κ) {U : PolarPoint κ ι → ℝ}
    {c : PolarPoint κ ι} (hU : ContDiffAt ℝ 2 U c) (hc : c (.r a) ≠ 0) :
    frameHess β (.θ a) (.θ a) U c = orthHess β (.θ a) (.θ a) U c := by
  rw [frameHess_tt β a hU hc, orthHess_tt]

end ConicalKahler.IntrinsicHessian
