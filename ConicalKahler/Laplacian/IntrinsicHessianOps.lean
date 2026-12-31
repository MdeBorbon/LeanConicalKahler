module

public import ConicalKahler.Laplacian.IntrinsicHessian

/-!
# Dictionary between the operators `𝒟₂` and the intrinsic Hessian

This file proves the pointwise identities expressing every operator of the paper's list `𝒟₂`
(`ConicalKahler.D2Op`) in terms of the orthonormal-frame components `orthHess` of the intrinsic
Hessian (`ConicalKahler.IntrinsicHessian`) and first-order coordinate derivatives `pd`.

The identities are purely pointwise algebra on the polar coordinate domain.  On the regular part
`regularPolar` (`r_a > 0` for every cone factor) all the divisions are legitimate; the statements
below explicitly carry only the non-vanishing radii that are actually used.

## Main results

* `orthHess_rs`, `orthHess_sr`, `orthHess_ss_gen`, `orthHess_rr_gen`, `orthHess_θs`,
  `orthHess_θθ_of_ne`, `orthHess_rθ_of_ne`, `orthHess_θr_of_ne`: the orthonormal-frame Hessian
  components for all pairs of coordinate directions, including the mixed conical directions and
  the Euclidean directions.
* `D2Op.apply_ss`, `D2Op.apply_rs`, `D2Op.apply_θs`, `D2Op.apply_rr`, `D2Op.apply_θθ`,
  `D2Op.apply_rθ`, `D2Op.apply_lap`, `D2Op.apply_rrPure`, `D2Op.apply_θθPure`,
  `D2Op.apply_rθPure`: the dictionary for every constructor of `D2Op`.
* `d2ToOrthHess` and `D2Op.apply_eq_dictionary`: the bundled dictionary, i.e. at every
  `c ∈ regularPolar` and for every `D : D2Op β ι`, `D.apply U c = d2ToOrthHess β U c D`.
* `paperLaplacian_eq_sum_dictionary` and `paperLaplacian_eq_sum_D2Op_apply`: the trace identity
  written with the dictionary entries and with the operators `D2Op.lap`, `D2Op.ss`.
* `inv_sq_pd_theta_pd_theta_eq`, `inv_pd_r_pd_theta_eq`: the two rearranged identities of
  `PAPER_REVIEW.md` §S1, i.e.
  `r⁻² ∂²_θ = β² orthHess θθ − β² r⁻¹ ∂_r` and
  `r⁻¹ ∂²_{rθ} = β orthHess rθ + r⁻² ∂_θ`.
* `d2ToOrthHessSymm` and `D2Op.apply_eq_dictionary_symm`: for `C²` functions (`ContDiffAt ℝ 2 U c`)
  on the regular polar domain, the same dictionary with the two Hessian arguments read in the
  symmetric order, using `orthHess_symm`.
* `orthHess_trace_eq_paperLaplacian` (already in `IntrinsicHessian.lean`) is the trace identity
  `Δ_β + Δ_s = tr ∇²`.

Differentiability of `U` is not needed for the pointwise dictionary identities in their original
ordering: the operators are defined with the total `deriv` (`pd`), and the identities hold
algebraically at every point of the regular polar domain.  In particular, every `C²` (or smooth)
`U` on the regular domain satisfies them; the symmetric-order dictionary additionally uses the
`ContDiffAt` hypothesis.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConicalKahler
open ConicalKahler.IntrinsicHessian
open scoped ContDiff

namespace ConicalKahler.IntrinsicHessianOps

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-! ### Christoffel symbols on mixed components -/

theorem chrCoord_rr_gen (β : κ → ConeAngle) (a b : κ) (m : ConeVar κ ι)
    (c : PolarPoint κ ι) : chrCoord β (.r a) (.r b) m c = 0 := by
  cases m <;> simp [chrCoord]

theorem chrCoord_ss_gen (β : κ → ConeAngle) (i j : ι) (m : ConeVar κ ι)
    (c : PolarPoint κ ι) : chrCoord β (.s i) (.s j) m c = 0 := by
  cases m <;> simp [chrCoord]

theorem chrCoord_rs (β : κ → ConeAngle) (a : κ) (i : ι) (m : ConeVar κ ι)
    (c : PolarPoint κ ι) : chrCoord β (.r a) (.s i) m c = 0 := by
  cases m <;> simp [chrCoord]

theorem chrCoord_sr (β : κ → ConeAngle) (i : ι) (a : κ) (m : ConeVar κ ι)
    (c : PolarPoint κ ι) : chrCoord β (.s i) (.r a) m c = 0 := by
  cases m <;> simp [chrCoord]

theorem chrCoord_θs (β : κ → ConeAngle) (a : κ) (i : ι) (m : ConeVar κ ι)
    (c : PolarPoint κ ι) : chrCoord β (.θ a) (.s i) m c = 0 := by
  cases m <;> simp [chrCoord]

theorem chrCoord_sθ (β : κ → ConeAngle) (i : ι) (a : κ) (m : ConeVar κ ι)
    (c : PolarPoint κ ι) : chrCoord β (.s i) (.θ a) m c = 0 := by
  cases m <;> simp [chrCoord]

theorem chrCoord_θθ_of_ne (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    (m : ConeVar κ ι) (c : PolarPoint κ ι) :
    chrCoord β (.θ a) (.θ b) m c = 0 := by
  cases m with
  | r d => simp [chrCoord, hab]
  | θ d => simp [chrCoord]
  | s i => simp [chrCoord]

theorem chrCoord_rθ_of_ne (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    (m : ConeVar κ ι) (c : PolarPoint κ ι) :
    chrCoord β (.r a) (.θ b) m c = 0 := by
  cases m with
  | r d => simp [chrCoord]
  | θ d => simp [chrCoord, hab]
  | s i => simp [chrCoord]

theorem chrCoord_θr_of_ne (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    (m : ConeVar κ ι) (c : PolarPoint κ ι) :
    chrCoord β (.θ a) (.r b) m c = 0 := by
  cases m with
  | r d => simp [chrCoord]
  | θ d => simp [chrCoord, hab]
  | s i => simp [chrCoord]

/-! ### Polar Hessian on mixed components -/

theorem polarHess_eq_pd_pd_of_chrCoord_zero (β : κ → ConeAngle) (k l : ConeVar κ ι)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι)
    (h : ∀ m, chrCoord β k l m c = 0) :
    polarHess β k l U c = pd k (pd l U) c := by
  simp [polarHess, h]

theorem polarHess_rr_gen (β : κ → ConeAngle) (a b : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    polarHess β (.r a) (.r b) U c = pd (.r a) (pd (.r b) U) c :=
  polarHess_eq_pd_pd_of_chrCoord_zero β _ _ U c fun m => chrCoord_rr_gen β a b m c

theorem polarHess_ss_gen (β : κ → ConeAngle) (i j : ι) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    polarHess β (.s i) (.s j) U c = pd (.s i) (pd (.s j) U) c :=
  polarHess_eq_pd_pd_of_chrCoord_zero β _ _ U c fun m => chrCoord_ss_gen β i j m c

theorem polarHess_rs (β : κ → ConeAngle) (a : κ) (i : ι) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    polarHess β (.r a) (.s i) U c = pd (.r a) (pd (.s i) U) c :=
  polarHess_eq_pd_pd_of_chrCoord_zero β _ _ U c fun m => chrCoord_rs β a i m c

theorem polarHess_sr (β : κ → ConeAngle) (i : ι) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    polarHess β (.s i) (.r a) U c = pd (.s i) (pd (.r a) U) c :=
  polarHess_eq_pd_pd_of_chrCoord_zero β _ _ U c fun m => chrCoord_sr β i a m c

theorem polarHess_θs (β : κ → ConeAngle) (a : κ) (i : ι) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    polarHess β (.θ a) (.s i) U c = pd (.θ a) (pd (.s i) U) c :=
  polarHess_eq_pd_pd_of_chrCoord_zero β _ _ U c fun m => chrCoord_θs β a i m c

theorem polarHess_sθ (β : κ → ConeAngle) (i : ι) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    polarHess β (.s i) (.θ a) U c = pd (.s i) (pd (.θ a) U) c :=
  polarHess_eq_pd_pd_of_chrCoord_zero β _ _ U c fun m => chrCoord_sθ β i a m c

theorem polarHess_rr_of_ne (β : κ → ConeAngle) (a b : κ) (_hab : a ≠ b)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    polarHess β (.r a) (.r b) U c = pd (.r a) (pd (.r b) U) c :=
  polarHess_rr_gen β a b U c

theorem polarHess_θθ_of_ne (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    polarHess β (.θ a) (.θ b) U c = pd (.θ a) (pd (.θ b) U) c :=
  polarHess_eq_pd_pd_of_chrCoord_zero β _ _ U c fun m => chrCoord_θθ_of_ne β a b hab m c

theorem polarHess_rθ_of_ne (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    polarHess β (.r a) (.θ b) U c = pd (.r a) (pd (.θ b) U) c :=
  polarHess_eq_pd_pd_of_chrCoord_zero β _ _ U c fun m => chrCoord_rθ_of_ne β a b hab m c

theorem polarHess_θr_of_ne (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    polarHess β (.θ a) (.r b) U c = pd (.θ a) (pd (.r b) U) c :=
  polarHess_eq_pd_pd_of_chrCoord_zero β _ _ U c fun m => chrCoord_θr_of_ne β a b hab m c

/-! ### Orthonormal-frame Hessian on mixed components -/

theorem orthHess_rr_gen (β : κ → ConeAngle) (a b : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    orthHess β (.r a) (.r b) U c = pd (.r a) (pd (.r b) U) c := by
  simp [orthHess, orthScale, polarHess_rr_gen]

theorem orthHess_ss_gen (β : κ → ConeAngle) (i j : ι) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    orthHess β (.s i) (.s j) U c = pd (.s i) (pd (.s j) U) c := by
  simp [orthHess, orthScale, polarHess_ss_gen]

theorem orthHess_rs (β : κ → ConeAngle) (a : κ) (i : ι) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    orthHess β (.r a) (.s i) U c = pd (.r a) (pd (.s i) U) c := by
  simp [orthHess, orthScale, polarHess_rs]

theorem orthHess_sr (β : κ → ConeAngle) (i : ι) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    orthHess β (.s i) (.r a) U c = pd (.s i) (pd (.r a) U) c := by
  simp [orthHess, orthScale, polarHess_sr]

theorem orthHess_θs (β : κ → ConeAngle) (a : κ) (i : ι) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    orthHess β (.θ a) (.s i) U c =
      ((β a).beta * c (.r a))⁻¹ * pd (.θ a) (pd (.s i) U) c := by
  simp [orthHess, orthScale, polarHess_θs]

theorem orthHess_sθ (β : κ → ConeAngle) (i : ι) (a : κ) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    orthHess β (.s i) (.θ a) U c =
      ((β a).beta * c (.r a))⁻¹ * pd (.s i) (pd (.θ a) U) c := by
  simp [orthHess, orthScale, polarHess_sθ]

theorem orthHess_θθ_of_ne (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    orthHess β (.θ a) (.θ b) U c =
      (((β a).beta * c (.r a)) * ((β b).beta * c (.r b)))⁻¹ *
        pd (.θ a) (pd (.θ b) U) c := by
  simp [orthHess, orthScale, polarHess_θθ_of_ne β a b hab]

theorem orthHess_rθ_of_ne (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    orthHess β (.r a) (.θ b) U c =
      ((β b).beta * c (.r b))⁻¹ * pd (.r a) (pd (.θ b) U) c := by
  simp [orthHess, orthScale, polarHess_rθ_of_ne β a b hab]

theorem orthHess_θr_of_ne (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    orthHess β (.θ a) (.r b) U c =
      ((β a).beta * c (.r a))⁻¹ * pd (.θ a) (pd (.r b) U) c := by
  simp [orthHess, orthScale, polarHess_θr_of_ne β a b hab]

/-! ### The dictionary for each operator of `𝒟₂` -/

theorem D2Op.apply_ss (β : κ → ConeAngle) (i j : ι) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    (D2Op.ss i j : D2Op β ι).apply U c = orthHess β (.s i) (.s j) U c := by
  simp [D2Op.apply, orthHess_ss_gen]

theorem D2Op.apply_rs (β : κ → ConeAngle) (a : κ) (i : ι) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    (D2Op.rs a i : D2Op β ι).apply U c = orthHess β (.r a) (.s i) U c := by
  simp [D2Op.apply, orthHess_rs]

theorem D2Op.apply_θs (β : κ → ConeAngle) (a : κ) (i : ι) (U : PolarPoint κ ι → ℝ)
    {c : PolarPoint κ ι} (hc : c (.r a) ≠ 0) :
    (D2Op.θs a i : D2Op β ι).apply U c =
      (β a).beta * orthHess β (.θ a) (.s i) U c := by
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  simp only [D2Op.apply, orthHess_θs]
  field_simp [hc, hb]

theorem D2Op.apply_rr (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    (D2Op.rr a b hab : D2Op β ι).apply U c = orthHess β (.r a) (.r b) U c := by
  simp [D2Op.apply, orthHess_rr_gen]

theorem D2Op.apply_θθ (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    (U : PolarPoint κ ι → ℝ) {c : PolarPoint κ ι}
    (ha : c (.r a) ≠ 0) (hb' : c (.r b) ≠ 0) :
    (D2Op.θθ a b hab : D2Op β ι).apply U c =
      (β a).beta * (β b).beta * orthHess β (.θ a) (.θ b) U c := by
  have hβa : (β a).beta ≠ 0 := (β a).pos.ne'
  have hβb : (β b).beta ≠ 0 := (β b).pos.ne'
  simp only [D2Op.apply, orthHess_θθ_of_ne β a b hab]
  field_simp [ha, hb', hβa, hβb]

theorem D2Op.apply_rθ (β : κ → ConeAngle) (a b : κ) (hab : a ≠ b)
    (U : PolarPoint κ ι → ℝ) {c : PolarPoint κ ι} (hb' : c (.r b) ≠ 0) :
    (D2Op.rθ a b hab : D2Op β ι).apply U c =
      (β b).beta * orthHess β (.r a) (.θ b) U c := by
  have hβb : (β b).beta ≠ 0 := (β b).pos.ne'
  simp only [D2Op.apply, orthHess_rθ_of_ne β a b hab]
  field_simp [hb', hβb]

theorem D2Op.apply_lap (β : κ → ConeAngle) (a : κ) (U : PolarPoint κ ι → ℝ)
    {c : PolarPoint κ ι} (hc : c (.r a) ≠ 0) :
    (D2Op.lap a : D2Op β ι).apply U c =
      orthHess β (.r a) (.r a) U c + orthHess β (.θ a) (.θ a) U c := by
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  simp only [D2Op.apply, orthHess_rr, orthHess_tt, coneLaplacian]
  field_simp [hc, hb]
  ring

theorem D2Op.apply_rrPure (β : κ → ConeAngle) (a : κ) (h : (β a).beta < 1 / 2)
    (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    (D2Op.rrPure a h : D2Op β ι).apply U c = orthHess β (.r a) (.r a) U c := by
  simp [D2Op.apply, orthHess_rr]

theorem D2Op.apply_θθPure (β : κ → ConeAngle) (a : κ) (h : (β a).beta < 1 / 2)
    (U : PolarPoint κ ι → ℝ) {c : PolarPoint κ ι} (hc : c (.r a) ≠ 0) :
    (D2Op.θθPure a h : D2Op β ι).apply U c =
      (β a).beta ^ 2 * orthHess β (.θ a) (.θ a) U c -
        (β a).beta ^ 2 * (c (.r a))⁻¹ * pd (.r a) U c := by
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  simp only [D2Op.apply, orthHess_tt]
  field_simp [hc, hb]
  ring

theorem D2Op.apply_rθPure (β : κ → ConeAngle) (a : κ) (h : (β a).beta < 1 / 2)
    (U : PolarPoint κ ι → ℝ) {c : PolarPoint κ ι} (hc : c (.r a) ≠ 0) :
    (D2Op.rθPure a h : D2Op β ι).apply U c =
      (β a).beta * orthHess β (.r a) (.θ a) U c +
        (c (.r a))⁻¹ ^ 2 * pd (.θ a) U c := by
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  simp only [D2Op.apply, orthHess_rθ]
  field_simp [hc, hb]
  ring


/-! ### The bundled dictionary -/

/-- The explicit combination of orthonormal-frame Hessian components and first-order coordinate
derivatives assigned to each operator of `𝒟₂`. -/
noncomputable def d2ToOrthHess (β : κ → ConeAngle) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) : D2Op β ι → ℝ
  | .ss i j => orthHess β (.s i) (.s j) U c
  | .rs a i => orthHess β (.r a) (.s i) U c
  | .θs a i => (β a).beta * orthHess β (.θ a) (.s i) U c
  | .rr a b _ => orthHess β (.r a) (.r b) U c
  | .θθ a b _ => (β a).beta * (β b).beta * orthHess β (.θ a) (.θ b) U c
  | .rθ a b _ => (β b).beta * orthHess β (.r a) (.θ b) U c
  | .lap a => orthHess β (.r a) (.r a) U c + orthHess β (.θ a) (.θ a) U c
  | .rrPure a _ => orthHess β (.r a) (.r a) U c
  | .θθPure a _ =>
      (β a).beta ^ 2 * orthHess β (.θ a) (.θ a) U c -
        (β a).beta ^ 2 * (c (.r a))⁻¹ * pd (.r a) U c
  | .rθPure a _ =>
      (β a).beta * orthHess β (.r a) (.θ a) U c +
        (c (.r a))⁻¹ ^ 2 * pd (.θ a) U c

/-- **Dictionary theorem**: at every point `c` of the regular polar domain, the action of every
operator `D ∈ 𝒟₂` on `U` is the explicit combination `d2ToOrthHess β U c D` of orthonormal-frame
Hessian components and first-order coordinate derivatives. -/
theorem D2Op.apply_eq_dictionary (β : κ → ConeAngle) (U : PolarPoint κ ι → ℝ)
    {c : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι) (D : D2Op β ι) :
    D.apply U c = d2ToOrthHess β U c D := by
  cases D with
  | ss i j => exact D2Op.apply_ss β i j U c
  | rs a i => exact D2Op.apply_rs β a i U c
  | θs a i => exact D2Op.apply_θs β a i U (hc a).ne'
  | rr a b hab => exact D2Op.apply_rr β a b hab U c
  | θθ a b hab => exact D2Op.apply_θθ β a b hab U (hc a).ne' (hc b).ne'
  | rθ a b hab => exact D2Op.apply_rθ β a b hab U (hc b).ne'
  | lap a => exact D2Op.apply_lap β a U (hc a).ne'
  | rrPure a h => exact D2Op.apply_rrPure β a h U c
  | θθPure a h => exact D2Op.apply_θθPure β a h U (hc a).ne'
  | rθPure a h => exact D2Op.apply_rθPure β a h U (hc a).ne'


/-- The trace identity written with the `𝒟₂` dictionaries: the paper's Laplacian is the sum of
the dictionary entries for the conical Laplacians `D.lap a` and the Euclidean `D.ss i i`. -/
theorem paperLaplacian_eq_sum_dictionary (β : κ → ConeAngle) (U : PolarPoint κ ι → ℝ)
    {c : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι) :
    paperLaplacian β U c =
      (∑ a : κ, d2ToOrthHess β U c (.lap a)) +
        ∑ i : ι, d2ToOrthHess β U c (.ss i i) := by
  rw [← orthHess_trace_eq_paperLaplacian β U hc]
  simp only [d2ToOrthHess]

/-- The trace identity in terms of the operators of `𝒟₂`: `Δ = ∑_a Δ_{β_a} + ∑_i ∂²_{s_i}`,
where the summands are the values of `D2Op.lap a` and `D2Op.ss i i`. -/
theorem paperLaplacian_eq_sum_D2Op_apply (β : κ → ConeAngle) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) :
    paperLaplacian β U c =
      (∑ a : κ, (D2Op.lap a : D2Op β ι).apply U c) +
        ∑ i : ι, (D2Op.ss i i : D2Op β ι).apply U c := by
  simp [paperLaplacian, D2Op.apply]


/-! ### Smooth functions: symmetric form of the dictionary -/

/-- The dictionary with the two Hessian arguments read in the opposite order.  This is a genuine
use of the smoothness hypothesis: the two expressions agree for `C²` functions at `c` by
`orthHess_symm`. -/
noncomputable def d2ToOrthHessSymm (β : κ → ConeAngle) (U : PolarPoint κ ι → ℝ)
    (c : PolarPoint κ ι) : D2Op β ι → ℝ
  | .ss i j => orthHess β (.s j) (.s i) U c
  | .rs a i => orthHess β (.s i) (.r a) U c
  | .θs a i => (β a).beta * orthHess β (.s i) (.θ a) U c
  | .rr a b _ => orthHess β (.r b) (.r a) U c
  | .θθ a b _ => (β a).beta * (β b).beta * orthHess β (.θ b) (.θ a) U c
  | .rθ a b _ => (β b).beta * orthHess β (.θ b) (.r a) U c
  | .lap a => orthHess β (.r a) (.r a) U c + orthHess β (.θ a) (.θ a) U c
  | .rrPure a _ => orthHess β (.r a) (.r a) U c
  | .θθPure a _ =>
      (β a).beta ^ 2 * orthHess β (.θ a) (.θ a) U c -
        (β a).beta ^ 2 * (c (.r a))⁻¹ * pd (.r a) U c
  | .rθPure a _ =>
      (β a).beta * orthHess β (.θ a) (.r a) U c +
        (c (.r a))⁻¹ ^ 2 * pd (.θ a) U c

/-- **Symmetric dictionary theorem** for `C²` functions on the regular polar domain: the action
of every operator of `𝒟₂` is the same explicit combination of Hessian entries read in the
symmetric order. -/
theorem D2Op.apply_eq_dictionary_symm (β : κ → ConeAngle) (U : PolarPoint κ ι → ℝ)
    {c : PolarPoint κ ι} (hc : c ∈ regularPolar κ ι) (hU : ContDiffAt ℝ 2 U c)
    (D : D2Op β ι) :
    D.apply U c = d2ToOrthHessSymm β U c D := by
  cases D with
  | ss i j =>
      simp only [d2ToOrthHessSymm]
      rw [D2Op.apply_ss β i j U c, orthHess_symm β hU (.s i) (.s j)]
  | rs a i =>
      simp only [d2ToOrthHessSymm]
      rw [D2Op.apply_rs β a i U c, orthHess_symm β hU (.r a) (.s i)]
  | θs a i =>
      simp only [d2ToOrthHessSymm]
      rw [D2Op.apply_θs β a i U (hc a).ne', orthHess_symm β hU (.θ a) (.s i)]
  | rr a b hab =>
      simp only [d2ToOrthHessSymm]
      rw [D2Op.apply_rr β a b hab U c, orthHess_symm β hU (.r a) (.r b)]
  | θθ a b hab =>
      simp only [d2ToOrthHessSymm]
      rw [D2Op.apply_θθ β a b hab U (hc a).ne' (hc b).ne',
        orthHess_symm β hU (.θ a) (.θ b)]
  | rθ a b hab =>
      simp only [d2ToOrthHessSymm]
      rw [D2Op.apply_rθ β a b hab U (hc b).ne',
        orthHess_symm β hU (.r a) (.θ b)]
  | lap a =>
      simp only [d2ToOrthHessSymm]
      exact D2Op.apply_lap β a U (hc a).ne'
  | rrPure a h =>
      simp only [d2ToOrthHessSymm]
      exact D2Op.apply_rrPure β a h U c
  | θθPure a h =>
      simp only [d2ToOrthHessSymm]
      exact D2Op.apply_θθPure β a h U (hc a).ne'
  | rθPure a h =>
      simp only [d2ToOrthHessSymm]
      rw [D2Op.apply_rθPure β a h U (hc a).ne',
        orthHess_symm β hU (.r a) (.θ a)]

/-! ### Rearranged forms explicitly displayed in `PAPER_REVIEW.md` §S1 -/

/-- `r⁻² ∂²_θ = β² orthHess θθ − β² r⁻¹ ∂_r` on the regular part. -/
theorem inv_sq_pd_theta_pd_theta_eq (β : κ → ConeAngle) (a : κ)
    (U : PolarPoint κ ι → ℝ) {c : PolarPoint κ ι} (hc : c (.r a) ≠ 0) :
    (c (.r a))⁻¹ ^ 2 * pd (.θ a) (pd (.θ a) U) c =
      (β a).beta ^ 2 * orthHess β (.θ a) (.θ a) U c -
        (β a).beta ^ 2 * (c (.r a))⁻¹ * pd (.r a) U c := by
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  simp only [orthHess_tt]
  field_simp [hc, hb]
  ring

/-- `r⁻¹ ∂²_{rθ} = β orthHess rθ + r⁻² ∂_θ` on the regular part. -/
theorem inv_pd_r_pd_theta_eq (β : κ → ConeAngle) (a : κ)
    (U : PolarPoint κ ι → ℝ) {c : PolarPoint κ ι} (hc : c (.r a) ≠ 0) :
    (c (.r a))⁻¹ * pd (.r a) (pd (.θ a) U) c =
      (β a).beta * orthHess β (.r a) (.θ a) U c +
        (c (.r a))⁻¹ ^ 2 * pd (.θ a) U c := by
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  simp only [orthHess_rθ]
  field_simp [hc, hb]
  ring

end ConicalKahler.IntrinsicHessianOps
