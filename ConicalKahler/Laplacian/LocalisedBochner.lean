module

public import ConicalKahler.Schauder.ProductBochnerAux
public import ConicalKahler.Laplacian.IntrinsicHessianOps

/-!
# Localised Bochner divergence identity on a single 2D cone

This file formalises the pointwise localised Bochner identity of
`PAPER_REVIEW.md` §C (audit (5.1)) on the regular part of a single 2D cone
`RealConeModel Unit Empty` with cone angle `2π β`.

The statement is in the orthonormal polar frame `X = ∂_r`, `Y = (β r)⁻¹ ∂_θ`
of the cone model.  It contains explicit Christoffel-symbol terms through
`hθθM = Y(Y v) + r⁻¹ X v`, which is the `(θ,θ)` component of the intrinsic
Hessian in the frame `(X,Y)`.

On the regular part, `divergence` (the Euclidean model divergence) agrees with
the Riemannian divergence of the cone metric because the metric volume density
is the constant `β` times the Euclidean model density; explicitly, for smooth
`A, B`, `divergence (A • X + B • Y) = A r⁻¹ + X A + Y B`.  The main theorem is
stated with `F = -Δv` as in `PAPER_REVIEW.md` §C; equivalently, in terms of
`Δ = lapM` it reads
`div(½(η²∇|∇v|² − |∇v|²∇η²) − η² Δv ∇v)
 = η²|Hess v|² − η²(Δv)² − 2η Δv ⟨∇η,∇v⟩ − ½ Δ(η²)|∇v|²`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Filter Topology
open scoped ContDiff

namespace ConicalKahler.LocalisedBochner

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.IntrinsicHessian
open ConicalKahler.Sobolev.SwarmM2
open ConicalKahler.Sobolev.SwarmM6

/-- The real model of a single 2D cone (`C(S¹_{2πβ})` topologically `ℝ²`). -/
abbrev M := RealConeModel Unit Empty

/-- The unit radial frame field `X = ∂_r` of the single cone factor. -/
noncomputable def Xf : M → M := vfX (κ := Unit) (ι := Empty) ()

/-- The unit angular frame field `Y = (β r)⁻¹ ∂_θ` of the single cone factor. -/
noncomputable def Yf (β : Unit → ConeAngle) : M → M := vfY β ()

/-- The radius `r = ‖y‖` of the cone point `y`. -/
noncomputable def radiusM (y : M) : ℝ := ‖y.cone ()‖

/-- `|∇v|²` in the orthonormal frame `(X,Y)`. -/
noncomputable def gradNormSqM (β : Unit → ConeAngle) (v : M → ℝ) (y : M) : ℝ :=
  (dir (Xf) v y) ^ 2 + (dir (Yf β) v y) ^ 2

/-- `Hess v (X,X)` in the orthonormal frame `(X,Y)`. -/
noncomputable def hrrM (_β : Unit → ConeAngle) (v : M → ℝ) (y : M) : ℝ :=
  dir Xf (dir Xf v) y

/-- `Hess v (X,Y)` in the orthonormal frame `(X,Y)`. -/
noncomputable def hrθM (β : Unit → ConeAngle) (v : M → ℝ) (y : M) : ℝ :=
  dir Xf (dir (Yf β) v) y

/-- `Hess v (Y,X)` in the orthonormal frame `(X,Y)`. -/
noncomputable def hθrM (β : Unit → ConeAngle) (v : M → ℝ) (y : M) : ℝ :=
  dir (Yf β) (dir Xf v) y - (radiusM y)⁻¹ * dir (Yf β) v y

/-- `Hess v (Y,Y)` in the orthonormal frame `(X,Y)`; this is
`Y(Y v) + r⁻¹ X v`, i.e. the Christoffel-symbol term `-Γ^r_{θθ} ∂_r`
appears as the explicit `r⁻¹ X v`. -/
noncomputable def hθθM (β : Unit → ConeAngle) (v : M → ℝ) (y : M) : ℝ :=
  dir (Yf β) (dir (Yf β) v) y + (radiusM y)⁻¹ * dir Xf v y

/-- Squared intrinsic Hessian norm `|∇²v|²` in the orthonormal frame. -/
noncomputable def hessNormSqM (β : Unit → ConeAngle) (v : M → ℝ) (y : M) : ℝ :=
  (hrrM β v y) ^ 2 + 2 * (hrθM β v y) ^ 2 + (hθθM β v y) ^ 2

/-- The cone Laplacian `div_g ∇_g v` in the orthonormal frame. -/
noncomputable def lapM (β : Unit → ConeAngle) (v : M → ℝ) (y : M) : ℝ :=
  dir Xf (dir Xf v) y + (radiusM y)⁻¹ * dir Xf v y +
    dir (Yf β) (dir (Yf β) v) y

/-- The metric pairing `⟨∇u, ∇v⟩` in the orthonormal frame. -/
noncomputable def gradDotM (β : Unit → ConeAngle) (u v : M → ℝ) (y : M) : ℝ :=
  dir Xf u y * dir Xf v y + dir (Yf β) u y * dir (Yf β) v y

/-- The local Bochner flux field `W` of `PAPER_REVIEW.md` §C (with `F = -Δv`):
`W = ½(η² ∇|∇v|² − |∇v|² ∇η²) + η² F ∇v`. -/
noncomputable def bochnerFluxM (β : Unit → ConeAngle) (v η : M → ℝ) (y : M) : M :=
  let G : M → ℝ := fun z => gradNormSqM β v z
  let H : M → ℝ := fun z => η z ^ 2
  let F : M → ℝ := fun z => -lapM β v z
  let A : ℝ := (1 / 2 : ℝ) * (η y ^ 2 * dir Xf G y - G y * dir Xf H y) +
    η y ^ 2 * F y * dir Xf v y
  let B : ℝ := (1 / 2 : ℝ) * (η y ^ 2 * dir (Yf β) G y - G y * dir (Yf β) H y) +
    η y ^ 2 * F y * dir (Yf β) v y
  A • Xf y + B • Yf β y


/-! ### Smoothness and differentiability of the frame fields -/

lemma contDiffOn_Xf_two : ContDiffOn ℝ 2 Xf (regularModel Unit Empty) := by
  have h : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (vfX (κ := Unit) (ι := Empty) ())
      (regularModel Unit Empty) := contDiffOn_vfX (κ := Unit) (ι := Empty) ()
  exact h.of_le (by norm_num)

lemma contDiffOn_Xf_one : ContDiffOn ℝ 1 Xf (regularModel Unit Empty) :=
  contDiffOn_Xf_two.of_le (by norm_num)

lemma contDiffOn_Yf_two (β : Unit → ConeAngle) :
    ContDiffOn ℝ 2 (Yf β) (regularModel Unit Empty) := by
  have h : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (vfY (κ := Unit) (ι := Empty) β ())
      (regularModel Unit Empty) := contDiffOn_vfY (κ := Unit) (ι := Empty) β ()
  exact h.of_le (by norm_num)

lemma contDiffOn_Yf_one (β : Unit → ConeAngle) :
    ContDiffOn ℝ 1 (Yf β) (regularModel Unit Empty) :=
  contDiffOn_Yf_two β |>.of_le (by norm_num)

lemma differentiableAt_Xf {y : M} (hy : y ∈ regularModel Unit Empty) :
    DifferentiableAt ℝ Xf y :=
  differentiableAt_vfX (κ := Unit) (ι := Empty) () hy

lemma differentiableAt_Yf (β : Unit → ConeAngle) {y : M}
    (hy : y ∈ regularModel Unit Empty) :
    DifferentiableAt ℝ (Yf β) y :=
  differentiableAt_vfY (κ := Unit) (ι := Empty) β () hy

lemma differentiableAt_dir_X_of_contDiffAt (β : Unit → ConeAngle) {f : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty) (hf : ContDiffAt ℝ 2 f y) :
    DifferentiableAt ℝ (dir Xf f) y :=
  differentiableAt_dir β hf (differentiableAt_Xf hy)

lemma differentiableAt_dir_Y_of_contDiffAt (β : Unit → ConeAngle) {f : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty) (hf : ContDiffAt ℝ 2 f y) :
    DifferentiableAt ℝ (dir (Yf β) f) y :=
  differentiableAt_dir β hf (differentiableAt_Yf β hy)

lemma differentiableAt_dir_X_of_contDiffOn (β : Unit → ConeAngle) {f : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty)
    (hf : ContDiffOn ℝ 2 f (regularModel Unit Empty)) :
    DifferentiableAt ℝ (dir Xf f) y :=
  differentiableAt_dir_X_of_contDiffAt β hy (hf.contDiffAt (isOpen_regularModel.mem_nhds hy))

lemma differentiableAt_dir_Y_of_contDiffOn (β : Unit → ConeAngle) {f : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty)
    (hf : ContDiffOn ℝ 2 f (regularModel Unit Empty)) :
    DifferentiableAt ℝ (dir (Yf β) f) y :=
  differentiableAt_dir_Y_of_contDiffAt β hy (hf.contDiffAt (isOpen_regularModel.mem_nhds hy))


/-! ### Elementary identities for the Hessian components -/

/-- On a single cone factor the Euclidean model divergence of a frame vector field
`A X + B Y` is the Riemannian divergence `A r⁻¹ + X A + Y B`. -/
lemma divergence_flux_frame (β : Unit → ConeAngle) {A B : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty)
    (hA : DifferentiableAt ℝ A y) (hB : DifferentiableAt ℝ B y) :
    divergence (fun z : M => A z • Xf z + B z • Yf β z) y =
      A y * (radiusM y)⁻¹ + dir Xf A y + dir (Yf β) B y := by
  have hdivA : divergence (fun z : M => A z • Xf z) y =
      A y * (radiusM y)⁻¹ + dir Xf A y := by
    have hXcoord : ∀ k : RealConeIndex Unit Empty,
        DifferentiableAt ℝ (fun z : M => (Xf z) k) y :=
      fun k => differentiableAt_apply_field Xf (differentiableAt_Xf hy) k
    have h := divergence_smul_field (f := A) (V := Xf) hA hXcoord
    have hdivX : divergence Xf y = (radiusM y)⁻¹ := by
      simpa [Xf, radiusM] using divergence_vfX (κ := Unit) (ι := Empty) () hy
    rw [hdivX] at h
    simpa [dir] using h
  have hdivB : divergence (fun z : M => B z • Yf β z) y = dir (Yf β) B y := by
    have hYcoord : ∀ k : RealConeIndex Unit Empty,
        DifferentiableAt ℝ (fun z : M => (Yf β z) k) y :=
      fun k => differentiableAt_apply_field (Yf β) (differentiableAt_Yf β hy) k
    have h := divergence_smul_field (f := B) (V := Yf β) hB hYcoord
    have hdivY : divergence (Yf β) y = 0 := by
      simpa [Yf] using divergence_vfY (κ := Unit) (ι := Empty) β () hy
    rw [hdivY] at h
    simpa [dir] using h
  have hcoordA : ∀ k : RealConeIndex Unit Empty,
      DifferentiableAt ℝ (fun z : M => (A z • Xf z) k) y := fun k =>
    differentiableAt_apply_field (fun z => A z • Xf z)
      (hA.smul (differentiableAt_Xf hy)) k
  have hcoordB : ∀ k : RealConeIndex Unit Empty,
      DifferentiableAt ℝ (fun z : M => (B z • Yf β z) k) y := fun k =>
    differentiableAt_apply_field (fun z => B z • Yf β z)
      (hB.smul (differentiableAt_Yf β hy)) k
  have h := divergence_fun_add hcoordA hcoordB
  change divergence (fun z : M => (fun z => A z • Xf z) z + (fun z => B z • Yf β z) z) y = _
  rw [h, hdivA, hdivB]

lemma hθrM_eq_hrθM (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty) (hv : ContDiffOn ℝ 2 v (regularModel Unit Empty)) :
    hθrM β v y = hrθM β v y := by
  unfold hθrM hrθM
  have hv2 : ContDiffAt ℝ 2 v y := hv.contDiffAt (isOpen_regularModel.mem_nhds hy)
  have h := dir_Y_dir_X_eq β () hv2 hy
  simp only [Xf, Yf, radiusM] at h ⊢
  rw [h]
  ring

lemma lapM_eq_hrr_add_hθθ (β : Unit → ConeAngle) (v : M → ℝ) (y : M) :
    lapM β v y = hrrM β v y + hθθM β v y := by
  unfold lapM hrrM hθθM
  ring


lemma dir_sq {V : M → M} {f : M → ℝ} {y : M} (hf : DifferentiableAt ℝ f y) :
    dir V (fun z => f z ^ 2) y = 2 * f y * dir V f y := by
  have hfun : (fun z => f z ^ 2) = fun z => f z * f z := by
    funext z; ring
  rw [hfun, dir_mul hf hf]
  ring


lemma dir_X_gradNormSqM (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty)
    (hv : ContDiffOn ℝ 2 v (regularModel Unit Empty)) :
    dir Xf (gradNormSqM β v) y =
      2 * (dir Xf v y * hrrM β v y + dir (Yf β) v y * hrθM β v y) := by
  have hpD : DifferentiableAt ℝ (fun z => dir Xf v z) y :=
    differentiableAt_dir_X_of_contDiffOn β hy hv
  have hqD : DifferentiableAt ℝ (fun z => dir (Yf β) v z) y :=
    differentiableAt_dir_Y_of_contDiffOn β hy hv
  have hG : gradNormSqM β v = fun z => (dir Xf v z) ^ 2 + (dir (Yf β) v z) ^ 2 := by
    funext z; rfl
  have hp2D : DifferentiableAt ℝ (fun z => (dir Xf v z) ^ 2) y := hpD.pow 2
  have hq2D : DifferentiableAt ℝ (fun z => (dir (Yf β) v z) ^ 2) y := hqD.pow 2
  have hsq1 : dir Xf (fun z => (dir Xf v z) ^ 2) y =
      2 * dir Xf v y * dir Xf (fun z => dir Xf v z) y := by
    simpa using dir_sq (V := Xf) hpD
  have hsq2 : dir Xf (fun z => (dir (Yf β) v z) ^ 2) y =
      2 * dir (Yf β) v y * dir Xf (fun z => dir (Yf β) v z) y := by
    simpa using dir_sq (V := Xf) hqD
  rw [hG]
  change dir Xf (fun z => (dir Xf v z) ^ 2 + (dir (Yf β) v z) ^ 2) y = _
  rw [dir_add (f := fun z => (dir Xf v z) ^ 2) (g := fun z => (dir (Yf β) v z) ^ 2)
    hp2D hq2D, hsq1, hsq2]
  unfold hrrM hrθM
  ring

lemma dir_Y_gradNormSqM (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty)
    (hv : ContDiffOn ℝ 2 v (regularModel Unit Empty)) :
    dir (Yf β) (gradNormSqM β v) y =
      2 * (dir Xf v y * hrθM β v y + dir (Yf β) v y * hθθM β v y) := by
  have hv2at : ContDiffAt ℝ 2 v y := hv.contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hpD : DifferentiableAt ℝ (fun z => dir Xf v z) y :=
    differentiableAt_dir_X_of_contDiffOn β hy hv
  have hqD : DifferentiableAt ℝ (fun z => dir (Yf β) v z) y :=
    differentiableAt_dir_Y_of_contDiffOn β hy hv
  have hG : gradNormSqM β v = fun z => (dir Xf v z) ^ 2 + (dir (Yf β) v z) ^ 2 := by
    funext z; rfl
  have hp2D : DifferentiableAt ℝ (fun z => (dir Xf v z) ^ 2) y := hpD.pow 2
  have hq2D : DifferentiableAt ℝ (fun z => (dir (Yf β) v z) ^ 2) y := hqD.pow 2
  have hsq1 : dir (Yf β) (fun z => (dir Xf v z) ^ 2) y =
      2 * dir Xf v y * dir (Yf β) (fun z => dir Xf v z) y := by
    simpa using dir_sq (V := Yf β) hpD
  have hsq2 : dir (Yf β) (fun z => (dir (Yf β) v z) ^ 2) y =
      2 * dir (Yf β) v y * dir (Yf β) (fun z => dir (Yf β) v z) y := by
    simpa using dir_sq (V := Yf β) hqD
  rw [hG]
  change dir (Yf β) (fun z => (dir Xf v z) ^ 2 + (dir (Yf β) v z) ^ 2) y = _
  rw [dir_add (f := fun z => (dir Xf v z) ^ 2) (g := fun z => (dir (Yf β) v z) ^ 2)
    hp2D hq2D, hsq1, hsq2]
  have hpY : dir (Yf β) (fun z => dir Xf v z) y =
      hrθM β v y + (radiusM y)⁻¹ * dir (Yf β) v y := by
    have h := dir_Y_dir_X_eq β () hv2at hy
    simp only [Xf, Yf, radiusM] at h ⊢
    exact h
  have hqY : dir (Yf β) (fun z => dir (Yf β) v z) y =
      hθθM β v y - (radiusM y)⁻¹ * dir Xf v y := by
    unfold hθθM
    ring
  rw [hpY, hqY]
  ring


/-! ### Third-order frame commutation identities -/

lemma dir_X_hrθM (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty)
    (hv : ContDiffOn ℝ 3 v (regularModel Unit Empty)) :
    dir Xf (hrθM β v) y =
      dir (Yf β) (hrrM β v) y - 2 * (radiusM y)⁻¹ * hrθM β v y := by
  let p : M → ℝ := fun z => dir Xf v z
  let q : M → ℝ := fun z => dir (Yf β) v z
  let a : M → ℝ := fun z => dir Xf p z
  let b : M → ℝ := fun z => dir Xf q z
  change dir Xf b y = dir (Yf β) a y - 2 * (radiusM y)⁻¹ * b y
  have hv2on : ContDiffOn ℝ 2 v (regularModel Unit Empty) := hv.of_le (by norm_num)
  have hp2on : ContDiffOn ℝ 2 p (regularModel Unit Empty) := by
    simpa [p] using contDiffOn_dir_two_reg hv contDiffOn_Xf_two
  have hq2on : ContDiffOn ℝ 2 q (regularModel Unit Empty) := by
    simpa [q] using contDiffOn_dir_two_reg hv (contDiffOn_Yf_two β)
  have hb1on : ContDiffOn ℝ 1 b (regularModel Unit Empty) := by
    simpa [b] using contDiffOn_dir_one_reg hq2on contDiffOn_Xf_one
  have hp2at : ContDiffAt ℝ 2 p y := hp2on.contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hqD : DifferentiableAt ℝ q y := contDiffOn_two_differentiableAt hq2on hy
  have hbD : DifferentiableAt ℝ b y := contDiffOn_one_differentiableAt hb1on hy
  have hrpos : 0 < radiusM y := norm_pos_iff.mpr (hy ())
  have hrne : radiusM y ≠ 0 := hrpos.ne'
  have hrinvD : DifferentiableAt ℝ (fun z => (radiusM z)⁻¹) y :=
    (differentiableAt_r (κ := Unit) (ι := Empty) () hy).inv hrne
  have hrinvX : dir Xf (fun z => (radiusM z)⁻¹) y = -((radiusM y) ^ 2)⁻¹ := by
    simpa [radiusM, Xf] using dir_X_r_inv (κ := Unit) (ι := Empty) () hy
  have hYp_fun : (fun z => dir (Yf β) p z) =ᶠ[𝓝 y]
      fun z => b z + (radiusM z)⁻¹ * q z := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    have hv2z : ContDiffAt ℝ 2 v z := hv2on.contDiffAt (isOpen_regularModel.mem_nhds hz)
    have hz' := dir_Y_dir_X_eq β () hv2z hz
    change dir (Yf β) (dir Xf v) z =
      dir Xf (dir (Yf β) v) z + (radiusM z)⁻¹ * dir (Yf β) v z at hz'
    simpa only [p, q, b, Xf, Yf] using hz'
  have hYp : dir (Yf β) p y = b y + (radiusM y)⁻¹ * q y := by
    have hv2at : ContDiffAt ℝ 2 v y := hv2on.contDiffAt (isOpen_regularModel.mem_nhds hy)
    have h := dir_Y_dir_X_eq β () hv2at hy
    change dir (Yf β) (dir Xf v) y =
      dir Xf (dir (Yf β) v) y + (radiusM y)⁻¹ * dir (Yf β) v y at h
    simpa only [p, q, b, Xf, Yf] using h
  have h := dir_X_dir_Y_eq β () hp2at hy
  change dir Xf (dir (Yf β) p) y =
    dir (Yf β) (dir Xf p) y - (radiusM y)⁻¹ * dir (Yf β) p y at h
  have hL : dir Xf (fun z => dir (Yf β) p z) y =
      dir Xf (fun z => b z + (radiusM z)⁻¹ * q z) y :=
    dir_congr_eventually (V := Xf) hYp_fun
  have hL' : dir Xf (dir (Yf β) p) y =
      dir Xf (fun z => b z + (radiusM z)⁻¹ * q z) y := by
    simpa [Function.comp_def] using hL
  rw [hL'] at h
  have hrinvqD : DifferentiableAt ℝ (fun z => (radiusM z)⁻¹ * q z) y :=
    hrinvD.mul hqD
  have hsum : dir Xf (fun z => b z + (radiusM z)⁻¹ * q z) y =
      dir Xf b y + dir Xf (fun z => (radiusM z)⁻¹ * q z) y := by
    change dir Xf (fun z => (fun z => b z) z + (fun z => (radiusM z)⁻¹ * q z) z) y = _
    exact dir_add (V := Xf) (f := fun z => b z) (g := fun z => (radiusM z)⁻¹ * q z)
      hbD hrinvqD
  have hprod : dir Xf (fun z => (radiusM z)⁻¹ * q z) y =
      (radiusM y)⁻¹ * dir Xf q y + q y * dir Xf (fun z => (radiusM z)⁻¹) y := by
    change dir Xf (fun z => (fun z => (radiusM z)⁻¹) z * q z) y = _
    exact dir_mul (V := Xf) (f := fun z => (radiusM z)⁻¹) (g := q) hrinvD hqD
  rw [hsum, hprod, hrinvX] at h
  rw [hYp] at h
  have hXq : dir Xf q y = b y := rfl
  rw [hXq] at h
  have h' := h
  field_simp [hrne] at h'
  ring_nf at h'
  have hsq : dir Xf b y * radiusM y ^ 2 =
      radiusM y ^ 2 * dir (Yf β) a y - 2 * radiusM y * b y := by
    linarith
  have h2 : dir Xf b y * radiusM y =
      radiusM y * dir (Yf β) a y - 2 * b y := by
    apply mul_right_cancel₀ hrne
    calc
      (dir Xf b y * radiusM y) * radiusM y = dir Xf b y * radiusM y ^ 2 := by ring
      _ = radiusM y ^ 2 * dir (Yf β) a y - 2 * radiusM y * b y := hsq
      _ = (radiusM y * dir (Yf β) a y - 2 * b y) * radiusM y := by ring
  calc
    dir Xf b y = (dir Xf b y * radiusM y) * (radiusM y)⁻¹ := by field_simp [hrne]
    _ = (radiusM y * dir (Yf β) a y - 2 * b y) * (radiusM y)⁻¹ := by rw [h2]
    _ = dir (Yf β) a y - 2 * (radiusM y)⁻¹ * b y := by
      field_simp [hrne]

lemma dir_Y_hrθM (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty)
    (hv : ContDiffOn ℝ 3 v (regularModel Unit Empty)) :
    dir (Yf β) (hrθM β v) y =
      dir Xf (hθθM β v) y + (radiusM y)⁻¹ * (hθθM β v y - hrrM β v y) := by
  let p : M → ℝ := fun z => dir Xf v z
  let q : M → ℝ := fun z => dir (Yf β) v z
  let a : M → ℝ := fun z => dir Xf p z
  let b : M → ℝ := fun z => dir Xf q z
  let c : M → ℝ := fun z => dir (Yf β) q z
  change dir (Yf β) b y =
    dir Xf (hθθM β v) y + (radiusM y)⁻¹ * (hθθM β v y - a y)
  have hv2on : ContDiffOn ℝ 2 v (regularModel Unit Empty) := hv.of_le (by norm_num)
  have hp2on : ContDiffOn ℝ 2 p (regularModel Unit Empty) := by
    simpa [p] using contDiffOn_dir_two_reg hv contDiffOn_Xf_two
  have hq2on : ContDiffOn ℝ 2 q (regularModel Unit Empty) := by
    simpa [q] using contDiffOn_dir_two_reg hv (contDiffOn_Yf_two β)
  have hq2at : ContDiffAt ℝ 2 q y := hq2on.contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hc1on : ContDiffOn ℝ 1 c (regularModel Unit Empty) := by
    simpa [c] using contDiffOn_dir_one_reg hq2on (contDiffOn_Yf_one β)
  have hrpos : 0 < radiusM y := norm_pos_iff.mpr (hy ())
  have hrne : radiusM y ≠ 0 := hrpos.ne'
  have hcD : DifferentiableAt ℝ c y := contDiffOn_one_differentiableAt hc1on hy
  have hpD : DifferentiableAt ℝ p y := contDiffOn_two_differentiableAt hp2on hy
  have hrinvD : DifferentiableAt ℝ (fun z => (radiusM z)⁻¹) y :=
    (differentiableAt_r (κ := Unit) (ι := Empty) () hy).inv hrne
  have hHD : DifferentiableAt ℝ (hθθM β v) y := by
    have hfun : hθθM β v = fun z => c z + (radiusM z)⁻¹ * p z := by
      funext z
      rfl
    rw [hfun]
    exact hcD.add (hrinvD.mul hpD)
  have hrinvX : dir Xf (fun z => (radiusM z)⁻¹) y = -((radiusM y) ^ 2)⁻¹ := by
    simpa [radiusM, Xf] using dir_X_r_inv (κ := Unit) (ι := Empty) () hy
  have h := dir_Y_dir_X_eq β () hq2at hy
  change dir (Yf β) (dir Xf q) y =
    dir Xf (dir (Yf β) q) y + (radiusM y)⁻¹ * dir (Yf β) q y at h
  have hYq : dir (Yf β) q y = c y := rfl
  have hYb : dir (Yf β) b y = dir Xf c y + (radiusM y)⁻¹ * c y := by
    simpa only [b, c, q] using h
  have hc_fun : c =ᶠ[𝓝 y] fun z => hθθM β v z - (radiusM z)⁻¹ * p z := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    have hfun : hθθM β v z = c z + (radiusM z)⁻¹ * p z := rfl
    rw [hfun]
    ring
  have hc_eq : c y = hθθM β v y - (radiusM y)⁻¹ * p y := by
    have := hc_fun.self_of_nhds
    simpa using this
  have hXc : dir Xf c y =
      dir Xf (fun z => hθθM β v z - (radiusM z)⁻¹ * p z) y :=
    dir_congr_eventually (V := Xf) hc_fun
  have hrinvpD : DifferentiableAt ℝ (fun z => (radiusM z)⁻¹ * p z) y :=
    hrinvD.mul hpD
  have hsub : dir Xf (fun z => hθθM β v z - (radiusM z)⁻¹ * p z) y =
      dir Xf (hθθM β v) y - dir Xf (fun z => (radiusM z)⁻¹ * p z) y := by
    change dir Xf (fun z => (fun z => hθθM β v z) z - (fun z => (radiusM z)⁻¹ * p z) z) y = _
    exact dir_sub (V := Xf) (f := fun z => hθθM β v z)
      (g := fun z => (radiusM z)⁻¹ * p z) hHD hrinvpD
  have hprod : dir Xf (fun z => (radiusM z)⁻¹ * p z) y =
      (radiusM y)⁻¹ * dir Xf p y + p y * dir Xf (fun z => (radiusM z)⁻¹) y := by
    change dir Xf (fun z => (fun z => (radiusM z)⁻¹) z * p z) y = _
    exact dir_mul (V := Xf) (f := fun z => (radiusM z)⁻¹) (g := p) hrinvD hpD
  have hXp : dir Xf p y = a y := rfl
  rw [hXc, hsub, hprod, hrinvX, hXp] at hYb
  rw [hc_eq] at hYb
  have h' := hYb
  field_simp [hrne] at h'
  ring_nf at h'
  have hsq : dir (Yf β) b y * radiusM y ^ 2 =
      radiusM y ^ 2 * dir Xf (hθθM β v) y + radiusM y * hθθM β v y -
        radiusM y * a y := by
    linarith
  have h2 : dir (Yf β) b y * radiusM y =
      radiusM y * dir Xf (hθθM β v) y + (hθθM β v y - a y) := by
    apply mul_right_cancel₀ hrne
    calc
      (dir (Yf β) b y * radiusM y) * radiusM y = dir (Yf β) b y * radiusM y ^ 2 := by ring
      _ = radiusM y ^ 2 * dir Xf (hθθM β v) y + radiusM y * hθθM β v y -
            radiusM y * a y := hsq
      _ = (radiusM y * dir Xf (hθθM β v) y + (hθθM β v y - a y)) * radiusM y := by ring
  calc
    dir (Yf β) b y = (dir (Yf β) b y * radiusM y) * (radiusM y)⁻¹ := by field_simp [hrne]
    _ = (radiusM y * dir Xf (hθθM β v) y + (hθθM β v y - a y)) * (radiusM y)⁻¹ := by rw [h2]
    _ = dir Xf (hθθM β v) y + (radiusM y)⁻¹ * (hθθM β v y - a y) := by
      field_simp [hrne]


/-! ### The pointwise Bochner identity in the orthonormal frame -/

lemma lap_gradNormSqM (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty)
    (hv : ContDiffOn ℝ 3 v (regularModel Unit Empty)) :
    lapM β (gradNormSqM β v) y =
      2 * hessNormSqM β v y + 2 * gradDotM β v (lapM β v) y := by
  let p : M → ℝ := fun z => dir Xf v z
  let q : M → ℝ := fun z => dir (Yf β) v z
  let a : M → ℝ := fun z => hrrM β v z
  let b : M → ℝ := fun z => hrθM β v z
  let H : M → ℝ := fun z => hθθM β v z
  let L : M → ℝ := fun z => lapM β v z
  have hv2on : ContDiffOn ℝ 2 v (regularModel Unit Empty) := hv.of_le (by norm_num)
  have hp2on : ContDiffOn ℝ 2 p (regularModel Unit Empty) := by
    simpa [p] using contDiffOn_dir_two_reg hv contDiffOn_Xf_two
  have hq2on : ContDiffOn ℝ 2 q (regularModel Unit Empty) := by
    simpa [q] using contDiffOn_dir_two_reg hv (contDiffOn_Yf_two β)
  have hc1on : ContDiffOn ℝ 1 (fun z => dir (Yf β) q z) (regularModel Unit Empty) :=
    contDiffOn_dir_one_reg hq2on (contDiffOn_Yf_one β)
  have ha1on : ContDiffOn ℝ 1 a (regularModel Unit Empty) := by
    have h := contDiffOn_dir_one_reg hp2on contDiffOn_Xf_one
    simpa [a, hrrM, p] using h
  have hb1on : ContDiffOn ℝ 1 b (regularModel Unit Empty) := by
    have h := contDiffOn_dir_one_reg hq2on contDiffOn_Xf_one
    simpa [b, hrθM, q] using h
  have hpD : DifferentiableAt ℝ p y := contDiffOn_two_differentiableAt hp2on hy
  have hqD : DifferentiableAt ℝ q y := contDiffOn_two_differentiableAt hq2on hy
  have haD : DifferentiableAt ℝ a y := contDiffOn_one_differentiableAt ha1on hy
  have hbD : DifferentiableAt ℝ b y := contDiffOn_one_differentiableAt hb1on hy
  have hcD : DifferentiableAt ℝ (fun z => dir (Yf β) q z) y :=
    contDiffOn_one_differentiableAt hc1on hy
  have hrpos : 0 < radiusM y := norm_pos_iff.mpr (hy ())
  have hrne : radiusM y ≠ 0 := hrpos.ne'
  have hrinvD : DifferentiableAt ℝ (fun z => (radiusM z)⁻¹) y :=
    (differentiableAt_r (κ := Unit) (ι := Empty) () hy).inv hrne
  have hHD : DifferentiableAt ℝ H y := by
    have hfun : H = fun z => (dir (Yf β) q z) + (radiusM z)⁻¹ * p z := by
      funext z
      rfl
    rw [hfun]
    exact hcD.add (hrinvD.mul hpD)
  -- eventual formulae for XG and YG
  have hXG_fun : dir Xf (gradNormSqM β v) =ᶠ[𝓝 y]
      fun z => 2 * (p z * hrrM β v z + q z * hrθM β v z) := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    have hz' := dir_X_gradNormSqM (β := β) (v := v) hz hv2on
    simpa [p, q] using hz'
  have hYG_fun : dir (Yf β) (gradNormSqM β v) =ᶠ[𝓝 y]
      fun z => 2 * (p z * hrθM β v z + q z * hθθM β v z) := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    have hz' := dir_Y_gradNormSqM (β := β) (v := v) hz hv2on
    simpa [p, q] using hz'
  -- derivatives of the components
  have hYp : dir (Yf β) p y = b y + (radiusM y)⁻¹ * q y := by
    have hv2at : ContDiffAt ℝ 2 v y := hv2on.contDiffAt (isOpen_regularModel.mem_nhds hy)
    have h := dir_Y_dir_X_eq β () hv2at hy
    change dir (Yf β) (dir Xf v) y =
      dir Xf (dir (Yf β) v) y + (radiusM y)⁻¹ * dir (Yf β) v y at h
    simpa only [p, q, b, hrθM, Xf, Yf] using h
  have hYq : dir (Yf β) q y = H y - (radiusM y)⁻¹ * p y := by
    change dir (Yf β) (dir (Yf β) v) y = hθθM β v y - (radiusM y)⁻¹ * dir Xf v y
    unfold hθθM
    ring
  have hXp : dir Xf p y = a y := rfl
  have hXq : dir Xf q y = b y := rfl
  have hXb : dir Xf b y = dir (Yf β) a y - 2 * (radiusM y)⁻¹ * b y := by
    have h := dir_X_hrθM (β := β) (v := v) hy hv
    change dir Xf b y = dir (Yf β) a y - 2 * (radiusM y)⁻¹ * b y at h
    exact h
  have hYb : dir (Yf β) b y = dir Xf H y + (radiusM y)⁻¹ * (H y - a y) := by
    have h := dir_Y_hrθM (β := β) (v := v) hy hv
    change dir (Yf β) b y = dir Xf H y + (radiusM y)⁻¹ * (H y - a y) at h
    exact h
  -- compute X(XG)
  have hpaD : DifferentiableAt ℝ (fun z => p z * a z) y := hpD.mul haD
  have hqbD : DifferentiableAt ℝ (fun z => q z * b z) y := hqD.mul hbD
  have hsumX_D : DifferentiableAt ℝ (fun z => p z * a z + q z * b z) y := hpaD.add hqbD
  have hXG2 : dir Xf (fun z => 2 * (p z * hrrM β v z + q z * hrθM β v z)) y =
      2 * (p y * dir Xf (hrrM β v) y + a y * a y +
        q y * dir Xf (hrθM β v) y + b y * b y) := by
    have hfun : (fun z => 2 * (p z * hrrM β v z + q z * hrθM β v z)) =
        fun z => 2 * (p z * a z + q z * b z) := by
      funext z; rfl
    rw [hfun]
    change dir Xf (fun z => 2 * (p z * a z + q z * b z)) y = _
    rw [dir_const_mul (V := Xf) (f := fun z => p z * a z + q z * b z) 2 hsumX_D]
    have h1 : dir Xf (fun z => p z * a z + q z * b z) y =
        dir Xf (fun z => p z * a z) y + dir Xf (fun z => q z * b z) y := by
      change dir Xf (fun z => (fun z => p z * a z) z + (fun z => q z * b z) z) y = _
      exact dir_add (V := Xf) hpaD hqbD
    have h2 : dir Xf (fun z => p z * a z) y = p y * dir Xf a y + a y * dir Xf p y :=
      dir_mul (V := Xf) hpD haD
    have h3 : dir Xf (fun z => q z * b z) y = q y * dir Xf b y + b y * dir Xf q y :=
      dir_mul (V := Xf) hqD hbD
    rw [h1, h2, h3, hXp, hXq, hXb]
    ring
  -- compute Y(YG)
  have hypD : DifferentiableAt ℝ (fun z => p z * b z) y := hpD.mul hbD
  have hqHD : DifferentiableAt ℝ (fun z => q z * H z) y := hqD.mul hHD
  have hsumY_D : DifferentiableAt ℝ (fun z => p z * b z + q z * H z) y := hypD.add hqHD
  have hYG2 : dir (Yf β) (fun z => 2 * (p z * b z + q z * H z)) y =
      2 * (p y * dir (Yf β) b y + b y * dir (Yf β) p y +
        q y * dir (Yf β) H y + H y * dir (Yf β) q y) := by
    rw [dir_const_mul (V := Yf β) (f := fun z => p z * b z + q z * H z) 2 hsumY_D]
    have h1 : dir (Yf β) (fun z => p z * b z + q z * H z) y =
        dir (Yf β) (fun z => p z * b z) y + dir (Yf β) (fun z => q z * H z) y := by
      change dir (Yf β) (fun z => (fun z => p z * b z) z + (fun z => q z * H z) z) y = _
      exact dir_add (V := Yf β) hypD hqHD
    have h2 : dir (Yf β) (fun z => p z * b z) y =
        p y * dir (Yf β) b y + b y * dir (Yf β) p y :=
      dir_mul (V := Yf β) hpD hbD
    have h3 : dir (Yf β) (fun z => q z * H z) y =
        q y * dir (Yf β) H y + H y * dir (Yf β) q y :=
      dir_mul (V := Yf β) hqD hHD
    rw [h1, h2, h3]
    ring
  -- combine into the Laplacian of G
  have hXG_fun' : dir Xf (gradNormSqM β v) =ᶠ[𝓝 y]
      fun z => 2 * (p z * a z + q z * b z) := by
    filter_upwards [hXG_fun] with z hz
    simpa [a, b] using hz
  have hYG_fun' : dir (Yf β) (gradNormSqM β v) =ᶠ[𝓝 y]
      fun z => 2 * (p z * b z + q z * H z) := by
    filter_upwards [hYG_fun] with z hz
    simpa [b, H] using hz
  have hXG_val : dir Xf (gradNormSqM β v) y = 2 * (p y * a y + q y * b y) := by
    have := hXG_fun'.self_of_nhds
    simpa [a, b] using this
  have hYG_val : dir (Yf β) (gradNormSqM β v) y = 2 * (p y * b y + q y * H y) := by
    have := hYG_fun'.self_of_nhds
    simpa [b, H] using this
  have hXXG_val : dir Xf (dir Xf (gradNormSqM β v)) y =
      dir Xf (fun z => 2 * (p z * a z + q z * b z)) y :=
    dir_congr_eventually (V := Xf) hXG_fun'
  have hYYG_val : dir (Yf β) (dir (Yf β) (gradNormSqM β v)) y =
      dir (Yf β) (fun z => 2 * (p z * b z + q z * H z)) y :=
    dir_congr_eventually (V := Yf β) hYG_fun'
  -- rewrite hXG2 and hYG2 into local a,b,H
  have hXG2' : dir Xf (fun z => 2 * (p z * a z + q z * b z)) y =
      2 * (p y * dir Xf a y + a y * a y + q y * dir Xf b y + b y * b y) := by
    have h := hXG2
    -- hXG2 has `fun z => 2 * (p z * hrrM β v z + q z * hrθM β v z)`
    change dir Xf (fun z => 2 * (p z * a z + q z * b z)) y =
      2 * (p y * dir Xf (hrrM β v) y + a y * a y +
        q y * dir Xf (hrθM β v) y + b y * b y) at h ⊢
    simpa [Function.comp_def] using h
  have hYG2' : dir (Yf β) (fun z => 2 * (p z * b z + q z * H z)) y =
      2 * (p y * dir (Yf β) b y + b y * dir (Yf β) p y +
        q y * dir (Yf β) H y + H y * dir (Yf β) q y) := hYG2
  -- derivative of L = a + H
  have hLfun : L = fun z => a z + H z := by
    funext z
    exact lapM_eq_hrr_add_hθθ β v z
  have hXL : dir Xf L y = dir Xf a y + dir Xf H y := by
    rw [hLfun]
    change dir Xf (fun z => (fun z => a z) z + (fun z => H z) z) y = _
    exact dir_add (V := Xf) haD hHD
  have hYL : dir (Yf β) L y = dir (Yf β) a y + dir (Yf β) H y := by
    rw [hLfun]
    change dir (Yf β) (fun z => (fun z => a z) z + (fun z => H z) z) y = _
    exact dir_add (V := Yf β) haD hHD
  -- final algebra
  have hMain : lapM β (gradNormSqM β v) y =
      dir Xf (fun z => 2 * (p z * a z + q z * b z)) y +
        (radiusM y)⁻¹ * (2 * (p y * a y + q y * b y)) +
        dir (Yf β) (fun z => 2 * (p z * b z + q z * H z)) y := by
    unfold lapM
    rw [hXXG_val, hXG_val, hYYG_val]
  rw [hMain, hXG2', hYG2']
  rw [hXb, hYb, hYp, hYq]
  have hRHS : 2 * hessNormSqM β v y + 2 * gradDotM β v (lapM β v) y =
      2 * (a y ^ 2 + 2 * b y ^ 2 + H y ^ 2) +
        2 * (p y * (dir Xf a y + dir Xf H y) +
          q y * (dir (Yf β) a y + dir (Yf β) H y)) := by
    unfold hessNormSqM gradDotM
    rw [show lapM β v = L from rfl, hXL, hYL]
  rw [hRHS]
  have hrne' : radiusM y ≠ 0 := hrne
  field_simp [hrne']
  ring


lemma contDiffOn_gradNormSqM_two (β : Unit → ConeAngle) {v : M → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel Unit Empty)) :
    ContDiffOn ℝ 2 (gradNormSqM β v) (regularModel Unit Empty) := by
  have hp2on : ContDiffOn ℝ 2 (fun z : M => dir Xf v z) (regularModel Unit Empty) :=
    contDiffOn_dir_two_reg hv contDiffOn_Xf_two
  have hq2on : ContDiffOn ℝ 2 (fun z : M => dir (Yf β) v z) (regularModel Unit Empty) :=
    contDiffOn_dir_two_reg hv (contDiffOn_Yf_two β)
  have hfun : gradNormSqM β v =
      fun z : M => (dir Xf v z) ^ 2 + (dir (Yf β) v z) ^ 2 := by
    funext z; rfl
  rw [hfun]
  exact (hp2on.pow 2).add (hq2on.pow 2)

lemma contDiffOn_hrrM_one (β : Unit → ConeAngle) {v : M → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel Unit Empty)) :
    ContDiffOn ℝ 1 (hrrM β v) (regularModel Unit Empty) := by
  have hp2on : ContDiffOn ℝ 2 (fun z : M => dir Xf v z) (regularModel Unit Empty) :=
    contDiffOn_dir_two_reg hv contDiffOn_Xf_two
  have h := contDiffOn_dir_one_reg hp2on contDiffOn_Xf_one
  have hfun : hrrM β v = dir Xf (fun z : M => dir Xf v z) := by
    funext z; rfl
  rwa [hfun]

lemma contDiffOn_hrθM_one (β : Unit → ConeAngle) {v : M → ℝ}
    (hv : ContDiffOn ℝ 3 v (regularModel Unit Empty)) :
    ContDiffOn ℝ 1 (hrθM β v) (regularModel Unit Empty) := by
  have hq2on : ContDiffOn ℝ 2 (fun z : M => dir (Yf β) v z) (regularModel Unit Empty) :=
    contDiffOn_dir_two_reg hv (contDiffOn_Yf_two β)
  have h := contDiffOn_dir_one_reg hq2on contDiffOn_Xf_one
  have hfun : hrθM β v = dir Xf (fun z : M => dir (Yf β) v z) := by
    funext z; rfl
  rwa [hfun]

/-! ### The localised Bochner divergence identity for a single 2D cone -/

theorem localised_bochner_single_cone
    (β : Unit → ConeAngle) {v η : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty)
    (hv : ContDiffOn ℝ 3 v (regularModel Unit Empty))
    (hη : ContDiffOn ℝ 3 η (regularModel Unit Empty)) :
    divergence (bochnerFluxM β v η) y =
      η y ^ 2 * hessNormSqM β v y - η y ^ 2 * (lapM β v y) ^ 2
        - 2 * η y * lapM β v y * gradDotM β η v y
        - (1 / 2 : ℝ) * lapM β (fun z => η z ^ 2) y * gradNormSqM β v y := by
  let p : M → ℝ := fun z => dir Xf v z
  let q : M → ℝ := fun z => dir (Yf β) v z
  let a : M → ℝ := fun z => hrrM β v z
  let b : M → ℝ := fun z => hrθM β v z
  let H : M → ℝ := fun z => hθθM β v z
  let G : M → ℝ := fun z => gradNormSqM β v z
  let J : M → ℝ := fun z => η z ^ 2
  let L : M → ℝ := fun z => lapM β v z
  let F : M → ℝ := fun z => -lapM β v z
  let A : M → ℝ := fun z =>
    (1 / 2 : ℝ) * (J z * dir Xf G z - G z * dir Xf J z) + J z * F z * p z
  let B : M → ℝ := fun z =>
    (1 / 2 : ℝ) * (J z * dir (Yf β) G z - G z * dir (Yf β) J z) + J z * F z * q z
  have hv2on : ContDiffOn ℝ 2 v (regularModel Unit Empty) := hv.of_le (by norm_num)
  have hp2on : ContDiffOn ℝ 2 p (regularModel Unit Empty) := by
    simpa [p] using contDiffOn_dir_two_reg hv contDiffOn_Xf_two
  have hq2on : ContDiffOn ℝ 2 q (regularModel Unit Empty) := by
    simpa [q] using contDiffOn_dir_two_reg hv (contDiffOn_Yf_two β)
  have hη3at : ContDiffAt ℝ 3 η y := hη.contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hηD : DifferentiableAt ℝ η y := hη3at.differentiableAt (by norm_num)
  have hpD : DifferentiableAt ℝ p y := contDiffOn_two_differentiableAt hp2on hy
  have hqD : DifferentiableAt ℝ q y := contDiffOn_two_differentiableAt hq2on hy
  have ha1on : ContDiffOn ℝ 1 a (regularModel Unit Empty) := by
    change ContDiffOn ℝ 1 (hrrM β v) (regularModel Unit Empty)
    exact contDiffOn_hrrM_one β hv
  have hb1on : ContDiffOn ℝ 1 b (regularModel Unit Empty) := by
    change ContDiffOn ℝ 1 (hrθM β v) (regularModel Unit Empty)
    exact contDiffOn_hrθM_one β hv
  have haD : DifferentiableAt ℝ a y := contDiffOn_one_differentiableAt ha1on hy
  have hbD : DifferentiableAt ℝ b y := contDiffOn_one_differentiableAt hb1on hy
  have hc1on : ContDiffOn ℝ 1 (fun z : M => dir (Yf β) q z) (regularModel Unit Empty) :=
    contDiffOn_dir_one_reg hq2on (contDiffOn_Yf_one β)
  have hcD : DifferentiableAt ℝ (fun z : M => dir (Yf β) q z) y :=
    contDiffOn_one_differentiableAt hc1on hy
  have hrpos : 0 < radiusM y := norm_pos_iff.mpr (hy ())
  have hrne : radiusM y ≠ 0 := hrpos.ne'
  have hrinvD : DifferentiableAt ℝ (fun z : M => (radiusM z)⁻¹) y :=
    (differentiableAt_r (κ := Unit) (ι := Empty) () hy).inv hrne
  have hHD : DifferentiableAt ℝ H y := by
    have hfun : H = fun z => (dir (Yf β) q z) + (radiusM z)⁻¹ * p z := by
      funext z
      rfl
    rw [hfun]
    exact hcD.add (hrinvD.mul hpD)
  have hLfun : L = fun z => a z + H z := by
    funext z
    exact lapM_eq_hrr_add_hθθ β v z
  have hLD : DifferentiableAt ℝ L y := by
    rw [hLfun]
    exact haD.add hHD
  have hF_diff : DifferentiableAt ℝ F y := by
    change DifferentiableAt ℝ (fun z => -L z) y
    exact hLD.neg
  have hG2on : ContDiffOn ℝ 2 G (regularModel Unit Empty) := by
    change ContDiffOn ℝ 2 (gradNormSqM β v) (regularModel Unit Empty)
    exact contDiffOn_gradNormSqM_two β hv
  have hGD : DifferentiableAt ℝ G y := contDiffOn_two_differentiableAt hG2on hy
  have hη2on : ContDiffOn ℝ 2 η (regularModel Unit Empty) := hη.of_le (by norm_num)
  have hJ2on : ContDiffOn ℝ 2 J (regularModel Unit Empty) := by
    change ContDiffOn ℝ 2 (fun z : M => η z ^ 2) (regularModel Unit Empty)
    exact hη2on.pow 2
  have hJdiff : DifferentiableAt ℝ J y := contDiffOn_two_differentiableAt hJ2on hy
  have hXG_diff : DifferentiableAt ℝ (dir Xf G) y :=
    differentiableAt_dir_X_of_contDiffOn β hy hG2on
  have hYG_diff : DifferentiableAt ℝ (dir (Yf β) G) y :=
    differentiableAt_dir_Y_of_contDiffOn β hy hG2on
  have hXJ_diff : DifferentiableAt ℝ (dir Xf J) y :=
    differentiableAt_dir_X_of_contDiffOn β hy hJ2on
  have hYJ_diff : DifferentiableAt ℝ (dir (Yf β) J) y :=
    differentiableAt_dir_Y_of_contDiffOn β hy hJ2on
  -- differentiability of A and B
  have hA1 : DifferentiableAt ℝ (fun z : M => J z * dir Xf G z) y :=
    hJdiff.mul hXG_diff
  have hA2 : DifferentiableAt ℝ (fun z : M => G z * dir Xf J z) y :=
    hGD.mul hXJ_diff
  have hA3 : DifferentiableAt ℝ (fun z : M => J z * F z * p z) y :=
    (hJdiff.mul hF_diff).mul hpD
  have hA_diff : DifferentiableAt ℝ A y := by
    have h1 : DifferentiableAt ℝ
        (fun z : M => (1 / 2 : ℝ) * (J z * dir Xf G z - G z * dir Xf J z)) y :=
      (hA1.sub hA2).const_mul (1 / 2 : ℝ)
    exact h1.add hA3
  have hB1 : DifferentiableAt ℝ (fun z : M => J z * dir (Yf β) G z) y :=
    hJdiff.mul hYG_diff
  have hB2 : DifferentiableAt ℝ (fun z : M => G z * dir (Yf β) J z) y :=
    hGD.mul hYJ_diff
  have hB3 : DifferentiableAt ℝ (fun z : M => J z * F z * q z) y :=
    (hJdiff.mul hF_diff).mul hqD
  have hB_diff : DifferentiableAt ℝ B y := by
    have h1 : DifferentiableAt ℝ
        (fun z : M => (1 / 2 : ℝ) * (J z * dir (Yf β) G z - G z * dir (Yf β) J z)) y :=
      (hB1.sub hB2).const_mul (1 / 2 : ℝ)
    exact h1.add hB3
  -- pointwise values of XG, YG, XJ, YJ
  have hXG_fun : dir Xf G =ᶠ[𝓝 y] fun z => 2 * (p z * a z + q z * b z) := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    have hz' := dir_X_gradNormSqM (β := β) (v := v) hz hv2on
    simpa [p, q, a, b] using hz'
  have hYG_fun : dir (Yf β) G =ᶠ[𝓝 y] fun z => 2 * (p z * b z + q z * H z) := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    have hz' := dir_Y_gradNormSqM (β := β) (v := v) hz hv2on
    simpa [p, q, b, H] using hz'
  have hXG_val : dir Xf G y = 2 * (p y * a y + q y * b y) := by
    have h := hXG_fun.self_of_nhds
    simpa [Function.comp_def] using h
  have hYG_val : dir (Yf β) G y = 2 * (p y * b y + q y * H y) := by
    have h := hYG_fun.self_of_nhds
    simpa [Function.comp_def] using h
  have hXJ_val : dir Xf J y = 2 * η y * dir Xf η y := by
    simpa [J] using dir_sq (V := Xf) hηD
  have hYJ_val : dir (Yf β) J y = 2 * η y * dir (Yf β) η y := by
    simpa [J] using dir_sq (V := Yf β) hηD
  -- divergence of the flux
  have hflux : bochnerFluxM β v η = fun z => A z • Xf z + B z • Yf β z := by
    funext z
    simp only [bochnerFluxM, A, B, G, J, F, p, q]
  have hdivA : divergence (fun z : M => A z • Xf z) y =
      A y * (radiusM y)⁻¹ + dir Xf A y := by
    have hXcoord : ∀ k : RealConeIndex Unit Empty,
        DifferentiableAt ℝ (fun z : M => (Xf z) k) y :=
      fun k => differentiableAt_apply_field Xf (differentiableAt_Xf hy) k
    have h := divergence_smul_field (f := A) (V := Xf) hA_diff hXcoord
    have hdivX : divergence Xf y = (radiusM y)⁻¹ := by
      simpa [Xf, radiusM] using divergence_vfX (κ := Unit) (ι := Empty) () hy
    rw [hdivX] at h
    simpa [dir] using h
  have hdivB : divergence (fun z : M => B z • Yf β z) y =
      dir (Yf β) B y := by
    have hYcoord : ∀ k : RealConeIndex Unit Empty,
        DifferentiableAt ℝ (fun z : M => (Yf β z) k) y :=
      fun k => differentiableAt_apply_field (Yf β) (differentiableAt_Yf β hy) k
    have h := divergence_smul_field (f := B) (V := Yf β) hB_diff hYcoord
    have hdivY : divergence (Yf β) y = 0 := by
      simpa [Yf] using divergence_vfY (κ := Unit) (ι := Empty) β () hy
    rw [hdivY] at h
    simpa [dir] using h
  have hdiv_flux : divergence (fun z : M => A z • Xf z + B z • Yf β z) y =
      A y * (radiusM y)⁻¹ + dir Xf A y + dir (Yf β) B y := by
    have hcoordA : ∀ k : RealConeIndex Unit Empty,
        DifferentiableAt ℝ (fun z : M => (A z • Xf z) k) y := fun k =>
      differentiableAt_apply_field (fun z => A z • Xf z)
        (hA_diff.smul (differentiableAt_Xf hy)) k
    have hcoordB : ∀ k : RealConeIndex Unit Empty,
        DifferentiableAt ℝ (fun z : M => (B z • Yf β z) k) y := fun k =>
      differentiableAt_apply_field (fun z => B z • Yf β z)
        (hB_diff.smul (differentiableAt_Yf β hy)) k
    have h := divergence_fun_add hcoordA hcoordB
    change divergence (fun z : M => (fun z => A z • Xf z) z + (fun z => B z • Yf β z) z) y =
      A y * (radiusM y)⁻¹ + dir Xf A y + dir (Yf β) B y
    rw [h, hdivA, hdivB]
  have hdiv_main : divergence (bochnerFluxM β v η) y =
      A y * (radiusM y)⁻¹ + dir Xf A y + dir (Yf β) B y := by
    rw [hflux, hdiv_flux]
  -- derivative of A along X
  have hXA : dir Xf A y =
      1 / 2 * (J y * dir Xf (dir Xf G) y - G y * dir Xf (dir Xf J) y)
        + J y * F y * a y + J y * dir Xf F y * p y
        + dir Xf J y * F y * p y := by
    have hJF : DifferentiableAt ℝ (fun z : M => J z * F z) y := hJdiff.mul hF_diff
    have hsub12 : DifferentiableAt ℝ
        (fun z : M => J z * dir Xf G z - G z * dir Xf J z) y := hA1.sub hA2
    have hT1 : dir Xf (fun z : M =>
        (1 / 2 : ℝ) * (J z * dir Xf G z - G z * dir Xf J z)) y =
        (1 / 2 : ℝ) * (J y * dir Xf (dir Xf G) y -
          G y * dir Xf (dir Xf J) y) := by
      rw [dir_const_mul (V := Xf)
        (f := fun z : M => J z * dir Xf G z - G z * dir Xf J z)
        (1 / 2 : ℝ) hsub12]
      congr 1
      have hsubd : dir Xf (fun z : M =>
          J z * dir Xf G z - G z * dir Xf J z) y =
          dir Xf (fun z : M => J z * dir Xf G z) y -
            dir Xf (fun z : M => G z * dir Xf J z) y := by
        change dir Xf (fun z : M =>
          (fun z => J z * dir Xf G z) z - (fun z => G z * dir Xf J z) z) y = _
        exact dir_sub (V := Xf) hA1 hA2
      have hprod1 : dir Xf (fun z : M => J z * dir Xf G z) y =
          J y * dir Xf (dir Xf G) y + dir Xf G y * dir Xf J y :=
        dir_mul (V := Xf) hJdiff hXG_diff
      have hprod2 : dir Xf (fun z : M => G z * dir Xf J z) y =
          G y * dir Xf (dir Xf J) y + dir Xf J y * dir Xf G y :=
        dir_mul (V := Xf) hGD hXJ_diff
      rw [hsubd, hprod1, hprod2]
      ring
    have hT3 : dir Xf (fun z : M => J z * F z * p z) y =
        J y * F y * dir Xf p y + J y * dir Xf F y * p y +
          dir Xf J y * F y * p y := by
      have h1 : dir Xf (fun z : M => J z * F z * p z) y =
          (J y * F y) * dir Xf p y +
            p y * dir Xf (fun z : M => J z * F z) y := by
        change dir Xf (fun z : M => (fun z => J z * F z) z * p z) y = _
        exact dir_mul (V := Xf) hJF hpD
      have h2 : dir Xf (fun z : M => J z * F z) y =
          J y * dir Xf F y + F y * dir Xf J y :=
        dir_mul (V := Xf) hJdiff hF_diff
      rw [h1, h2]
      have hXp : dir Xf p y = a y := rfl
      rw [hXp]
      ring
    have hterm1_diff : DifferentiableAt ℝ (fun z : M =>
        (1 / 2 : ℝ) * (J z * dir Xf G z - G z * dir Xf J z)) y :=
      hsub12.const_mul (1 / 2 : ℝ)
    have hstep : dir Xf A y =
        dir Xf (fun z : M =>
          (1 / 2 : ℝ) * (J z * dir Xf G z - G z * dir Xf J z)) y +
          dir Xf (fun z : M => J z * F z * p z) y := by
      change dir Xf (fun z : M => (fun z =>
        (1 / 2 : ℝ) * (J z * dir Xf G z - G z * dir Xf J z)) z +
          (fun z => J z * F z * p z) z) y = _
      exact dir_add (V := Xf) hterm1_diff hA3
    rw [hstep, hT1, hT3, show dir Xf p y = a y from rfl]
    ring
  -- derivative of B along Y
  have hYq : dir (Yf β) q y = H y - (radiusM y)⁻¹ * p y := by
    change dir (Yf β) (dir (Yf β) v) y =
      hθθM β v y - (radiusM y)⁻¹ * dir Xf v y
    unfold hθθM
    ring
  have hYB : dir (Yf β) B y =
      1 / 2 * (J y * dir (Yf β) (dir (Yf β) G) y -
        G y * dir (Yf β) (dir (Yf β) J) y)
        + J y * F y * (H y - (radiusM y)⁻¹ * p y)
        + J y * dir (Yf β) F y * q y
        + dir (Yf β) J y * F y * q y := by
    have hJF : DifferentiableAt ℝ (fun z : M => J z * F z) y := hJdiff.mul hF_diff
    have hsub12 : DifferentiableAt ℝ
        (fun z : M => J z * dir (Yf β) G z - G z * dir (Yf β) J z) y := hB1.sub hB2
    have hT1 : dir (Yf β) (fun z : M =>
        (1 / 2 : ℝ) * (J z * dir (Yf β) G z - G z * dir (Yf β) J z)) y =
        (1 / 2 : ℝ) * (J y * dir (Yf β) (dir (Yf β) G) y -
          G y * dir (Yf β) (dir (Yf β) J) y) := by
      rw [dir_const_mul (V := Yf β)
        (f := fun z : M => J z * dir (Yf β) G z - G z * dir (Yf β) J z)
        (1 / 2 : ℝ) hsub12]
      congr 1
      have hsubd : dir (Yf β) (fun z : M =>
          J z * dir (Yf β) G z - G z * dir (Yf β) J z) y =
          dir (Yf β) (fun z : M => J z * dir (Yf β) G z) y -
            dir (Yf β) (fun z : M => G z * dir (Yf β) J z) y := by
        change dir (Yf β) (fun z : M =>
          (fun z => J z * dir (Yf β) G z) z -
            (fun z => G z * dir (Yf β) J z) z) y = _
        exact dir_sub (V := Yf β) hB1 hB2
      have hprod1 : dir (Yf β) (fun z : M => J z * dir (Yf β) G z) y =
          J y * dir (Yf β) (dir (Yf β) G) y +
            dir (Yf β) G y * dir (Yf β) J y :=
        dir_mul (V := Yf β) hJdiff hYG_diff
      have hprod2 : dir (Yf β) (fun z : M => G z * dir (Yf β) J z) y =
          G y * dir (Yf β) (dir (Yf β) J) y +
            dir (Yf β) J y * dir (Yf β) G y :=
        dir_mul (V := Yf β) hGD hYJ_diff
      rw [hsubd, hprod1, hprod2]
      ring
    have hT3 : dir (Yf β) (fun z : M => J z * F z * q z) y =
        J y * F y * dir (Yf β) q y + J y * dir (Yf β) F y * q y +
          dir (Yf β) J y * F y * q y := by
      have h1 : dir (Yf β) (fun z : M => J z * F z * q z) y =
          (J y * F y) * dir (Yf β) q y +
            q y * dir (Yf β) (fun z : M => J z * F z) y := by
        change dir (Yf β) (fun z : M => (fun z => J z * F z) z * q z) y = _
        exact dir_mul (V := Yf β) hJF hqD
      have h2 : dir (Yf β) (fun z : M => J z * F z) y =
          J y * dir (Yf β) F y + F y * dir (Yf β) J y :=
        dir_mul (V := Yf β) hJdiff hF_diff
      rw [h1, h2, hYq]
      ring
    have hterm1_diff : DifferentiableAt ℝ (fun z : M =>
        (1 / 2 : ℝ) * (J z * dir (Yf β) G z - G z * dir (Yf β) J z)) y :=
      hsub12.const_mul (1 / 2 : ℝ)
    have hstep : dir (Yf β) B y =
        dir (Yf β) (fun z : M =>
          (1 / 2 : ℝ) * (J z * dir (Yf β) G z - G z * dir (Yf β) J z)) y +
          dir (Yf β) (fun z : M => J z * F z * q z) y := by
      change dir (Yf β) (fun z : M => (fun z =>
        (1 / 2 : ℝ) * (J z * dir (Yf β) G z - G z * dir (Yf β) J z)) z +
          (fun z => J z * F z * q z) z) y = _
      exact dir_add (V := Yf β) hterm1_diff hB3
    rw [hstep, hT1, hT3, hYq]
    ring
  -- derivatives of F = -L
  have hXF_val : dir Xf F y = - dir Xf L y := by
    change dir Xf (fun z : M => -L z) y = - dir Xf L y
    exact dir_neg (V := Xf) hLD
  have hYF_val : dir (Yf β) F y = - dir (Yf β) L y := by
    change dir (Yf β) (fun z : M => -L z) y = - dir (Yf β) L y
    exact dir_neg (V := Yf β) hLD
  -- combine the three pieces of the divergence
  have hcombine : A y * (radiusM y)⁻¹ + dir Xf A y + dir (Yf β) B y =
      (1 / 2 : ℝ) * J y * lapM β G y
        - (1 / 2 : ℝ) * G y * lapM β J y
        + J y * F y * L y
        + J y * dir Xf F y * p y + J y * dir (Yf β) F y * q y
        + F y * (p y * dir Xf J y + q y * dir (Yf β) J y) := by
    have hLapG_exp : lapM β G y =
        dir Xf (dir Xf G) y + (radiusM y)⁻¹ * dir Xf G y +
          dir (Yf β) (dir (Yf β) G) y := rfl
    have hLapJ_exp : lapM β J y =
        dir Xf (dir Xf J) y + (radiusM y)⁻¹ * dir Xf J y +
          dir (Yf β) (dir (Yf β) J) y := rfl
    rw [hXA, hYB, hLapG_exp, hLapJ_exp]
    unfold A
    rw [show L y = a y + H y from congrFun hLfun y]
    ring
  -- Bochner identity for G
  have hLapG : lapM β G y =
      2 * hessNormSqM β v y + 2 * gradDotM β v (lapM β v) y := by
    change lapM β (gradNormSqM β v) y = _
    exact lap_gradNormSqM β hy hv
  -- expand the metric pairing with lap v
  have hgradDotL : gradDotM β v (lapM β v) y =
      p y * dir Xf L y + q y * dir (Yf β) L y := by
    unfold gradDotM
    rfl
  -- final algebra
  rw [hdiv_main, hcombine]
  rw [hLapG, hgradDotL, hXF_val, hYF_val, hXJ_val, hYJ_val]
  have hJF_fun : J = fun z : M => η z ^ 2 := rfl
  have hL_def : L = fun z : M => lapM β v z := rfl
  have hF_def : F = fun z : M => - lapM β v z := rfl
  have hG_def : G = fun z : M => gradNormSqM β v z := rfl
  have hgradDot : gradDotM β η v y =
      dir Xf η y * p y + dir (Yf β) η y * q y := by
    unfold gradDotM
    rfl
  rw [hgradDot]
  simp only [J, F, L, G]
  have hrne' : radiusM y ≠ 0 := hrne
  field_simp [hrne']
  ring


/-! ### Bridge to `IntrinsicHessian` and the paper's polar Laplacian -/

/-- `∂_r` in the polar frame is the radial field `X`. -/
lemma orthD_r_model (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty) (hv : DifferentiableAt ℝ v y) :
    orthD β (.r ()) (fun c => v c.toModel) (polarOf y) = dir Xf v y := by
  rw [orthD_r]
  have hcP : polarOf y ∈ regularPolar Unit Empty := fun a => polarOf_r_pos hy a
  have hdiff : DifferentiableAt ℝ v (polarOf y).toModel := by
    rw [polarOf_toModel y]; exact hv
  have h := pd_eq_dir (β := β) hcP hdiff (.r ())
  rw [polarOf_toModel y] at h
  simpa [Xf, vfOfVar] using h

/-- `(β r)⁻¹ ∂_θ` in the polar frame is the angular field `Y`. -/
lemma orthD_θ_model (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty) (hv : DifferentiableAt ℝ v y) :
    orthD β (.θ ()) (fun c => v c.toModel) (polarOf y) = dir (Yf β) v y := by
  rw [orthD_eq_scaleInv]
  have hcP : polarOf y ∈ regularPolar Unit Empty := fun a => polarOf_r_pos hy a
  have hdiff : DifferentiableAt ℝ v (polarOf y).toModel := by
    rw [polarOf_toModel y]; exact hv
  have h := pd_eq_dir (β := β) hcP hdiff (.θ ())
  rw [polarOf_toModel y] at h
  have hs : scaleInv β (.θ ()) (polarOf y) = ((β ()).beta * ‖y.cone ()‖)⁻¹ := by
    simp [scaleInv, orthScale, polarOf]
  rw [hs, h]
  have hRY : dir (vfY β ()) v y = ((β ()).beta * ‖y.cone ()‖)⁻¹ * dir (vfR ()) v y := by
    simpa [Yf] using (dir_Y_eq_mul_dir_R (β := β) () (g := v) (y := y))
  change ((β ()).beta * ‖y.cone ()‖)⁻¹ * dir (vfR ()) v y = dir (Yf β) v y
  rw [← hRY]
  rfl

lemma gradDotM_eq_sum_orthD (β : Unit → ConeAngle) {u v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty)
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    gradDotM β u v y =
      ∑ k : ConeVar Unit Empty,
        orthD β k (fun c => u c.toModel) (polarOf y) *
          orthD β k (fun c => v c.toModel) (polarOf y) := by
  unfold gradDotM
  rw [show (Finset.univ : Finset (ConeVar Unit Empty)) = {.r (), .θ ()} by decide]
  simp [orthD_r_model β hy hu, orthD_r_model β hy hv,
    orthD_θ_model β hy hu, orthD_θ_model β hy hv]

lemma hrrM_eq_orthHess_rr (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty) (hv : ContDiffAt ℝ 2 v y) :
    hrrM β v y =
      orthHess β (.r ()) (.r ()) (fun c => v c.toModel) (polarOf y) := by
  rw [orthHess_rr]
  have h := pd_pd_eq_dir_dir (β := β) hy hv (.r ()) (.r ())
  have h' : dir (vfOfVar (ι := Empty) β (.r ()))
      (dir (vfOfVar (ι := Empty) β (.r ())) v) y =
      pd (.r ()) (pd (.r ()) (fun c => v c.toModel)) (polarOf y) := h.symm
  simpa [hrrM, Xf, vfOfVar] using h'

lemma lapM_eq_paperLaplacian (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty) (hv : ContDiffAt ℝ 2 v y) :
    lapM β v y = paperLaplacian β (fun c => v c.toModel) (polarOf y) := by
  have h := lap_eval_eq (κ := Unit) (ι := Empty) β () (v := v) hv hy
  have h2 : (D2Op.lap (β := β) (ι := Empty) ()).eval v y =
      paperLaplacian β (fun c => v c.toModel) (polarOf y) := by
    simp [D2Op.eval, D2Op.apply, paperLaplacian]
  rw [← h2]
  simpa [lapM, radiusM, Xf, Yf] using h.symm


lemma hrθM_eq_orthHess_rθ (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty) (hv : ContDiffAt ℝ 2 v y) :
    hrθM β v y =
      orthHess β (.r ()) (.θ ()) (fun c => v c.toModel) (polarOf y) := by
  rw [orthHess_rθ]
  have hcP : polarOf y ∈ regularPolar Unit Empty := fun a => polarOf_r_pos hy a
  have hdiff : DifferentiableAt ℝ v (polarOf y).toModel := by
    rw [polarOf_toModel y]; exact hv.differentiableAt (by norm_num)
  have hpd_rθ := pd_pd_eq_dir_dir (β := β) hy hv (.r ()) (.θ ())
  have hpd_θ := pd_eq_dir (β := β) hcP hdiff (.θ ())
  rw [polarOf_toModel y] at hpd_θ
  have hpd_rθ' : pd (.r ()) (pd (.θ ()) (fun c => v c.toModel)) (polarOf y) =
      dir Xf (dir (vfR ()) v) y := by
    simpa [Xf, vfOfVar] using hpd_rθ
  have hpd_θ' : pd (.θ ()) (fun c => v c.toModel) (polarOf y) =
      dir (vfR ()) v y := by
    simpa [vfOfVar] using hpd_θ
  have hX_R := dir_X_dir_R (β := β) () hv hy
  have hX_R' : dir Xf (dir (vfR ()) v) y =
      (β ()).beta * dir (vfY β ()) v y +
        (β ()).beta * ‖y.cone ()‖ * dir Xf (dir (vfY β ()) v) y := by
    simpa [Xf] using hX_R
  have hR_Y := dir_R_eq_mul_dir_Y (β := β) () (g := v) (y := y) hy
  rw [hpd_rθ', hpd_θ', hX_R', hR_Y]
  rw [show polarOf y (.r ()) = ‖y.cone ()‖ from rfl]
  change dir Xf (dir (vfY β ()) v) y =
    ((β ()).beta * ‖y.cone ()‖)⁻¹ *
      ((β ()).beta * dir (vfY β ()) v y +
        (β ()).beta * ‖y.cone ()‖ * dir Xf (dir (vfY β ()) v) y -
        ‖y.cone ()‖⁻¹ * (((β ()).beta * ‖y.cone ()‖) * dir (vfY β ()) v y))
  have hb : (β ()).beta ≠ 0 := (β ()).pos.ne'
  have hr : ‖y.cone ()‖ ≠ 0 := (norm_pos_iff.mpr (hy ())).ne'
  field_simp [hb, hr]
  ring

lemma hθθM_eq_orthHess_tt (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty) (hv : ContDiffAt ℝ 2 v y) :
    hθθM β v y =
      orthHess β (.θ ()) (.θ ()) (fun c => v c.toModel) (polarOf y) := by
  rw [orthHess_tt]
  have hcP : polarOf y ∈ regularPolar Unit Empty := fun a => polarOf_r_pos hy a
  have hdiff : DifferentiableAt ℝ v (polarOf y).toModel := by
    rw [polarOf_toModel y]; exact hv.differentiableAt (by norm_num)
  have hpd_θθ := pd_pd_eq_dir_dir (β := β) hy hv (.θ ()) (.θ ())
  have hpd_r := pd_eq_dir (β := β) hcP hdiff (.r ())
  rw [polarOf_toModel y] at hpd_r
  have hR2 := dir_R_dir_R (β := β) () hv hy
  have hpd_θθ' : pd (.θ ()) (pd (.θ ()) (fun c => v c.toModel)) (polarOf y) =
      dir (vfR ()) (dir (vfR ()) v) y := by
    simpa [vfOfVar] using hpd_θθ
  have hpd_r' : pd (.r ()) (fun c => v c.toModel) (polarOf y) =
      dir Xf v y := by
    simpa [Xf, vfOfVar] using hpd_r
  rw [hpd_θθ', hpd_r', hR2]
  rw [show polarOf y (.r ()) = ‖y.cone ()‖ from rfl]
  change dir (vfY β ()) (dir (vfY β ()) v) y + ‖y.cone ()‖⁻¹ * dir Xf v y =
    (((β ()).beta * ‖y.cone ()‖)⁻¹) ^ 2 *
      (((β ()).beta * ‖y.cone ()‖) ^ 2 *
          dir (vfY β ()) (dir (vfY β ()) v) y +
        (β ()).beta ^ 2 * ‖y.cone ()‖ * dir Xf v y)
  have hb : (β ()).beta ≠ 0 := (β ()).pos.ne'
  have hr : ‖y.cone ()‖ ≠ 0 := (norm_pos_iff.mpr (hy ())).ne'
  field_simp [hb, hr]


lemma gradNormSqM_eq_sum_orthD (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty) (hv : DifferentiableAt ℝ v y) :
    gradNormSqM β v y =
      ∑ k : ConeVar Unit Empty, (orthD β k (fun c => v c.toModel) (polarOf y)) ^ 2 := by
  unfold gradNormSqM
  rw [show (Finset.univ : Finset (ConeVar Unit Empty)) = {.r (), .θ ()} by decide]
  simp [orthD_r_model β hy hv, orthD_θ_model β hy hv]

lemma hessNormSqM_eq_sum_orthHess (β : Unit → ConeAngle) {v : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty)
    (hv : ContDiffOn ℝ 2 v (regularModel Unit Empty)) :
    hessNormSqM β v y =
      ∑ k : ConeVar Unit Empty, ∑ l : ConeVar Unit Empty,
        (orthHess β k l (fun c => v c.toModel) (polarOf y)) ^ 2 := by
  have hv2at : ContDiffAt ℝ 2 v y := hv.contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hU2 : ContDiffAt ℝ 2 (fun c : PolarPoint Unit Empty => v c.toModel) (polarOf y) := by
    have hcomp : ContDiffAt ℝ 2 (PolarPoint.toModel (κ := Unit) (ι := Empty)) (polarOf y) :=
      (PolarPoint.contDiff_toModel (κ := Unit) (ι := Empty) (n := 2)).contDiffAt
    have hv2at' : ContDiffAt ℝ 2 v (polarOf y).toModel := by
      rwa [polarOf_toModel y]
    have h := ContDiffAt.comp (f := PolarPoint.toModel (κ := Unit) (ι := Empty))
      (g := v) (polarOf y) hv2at' hcomp
    simpa [Function.comp_def] using h
  unfold hessNormSqM
  rw [show (Finset.univ : Finset (ConeVar Unit Empty)) = {.r (), .θ ()} by decide]
  simp
  rw [hrrM_eq_orthHess_rr β hy hv2at, hrθM_eq_orthHess_rθ β hy hv2at,
    hθθM_eq_orthHess_tt β hy hv2at]
  have hsymm : orthHess β (.θ ()) (.r ()) (fun c : PolarPoint Unit Empty => v c.toModel)
      (polarOf y) = orthHess β (.r ()) (.θ ()) (fun c : PolarPoint Unit Empty => v c.toModel)
      (polarOf y) := (orthHess_symm β hU2 (.r ()) (.θ ())).symm
  rw [hsymm]
  ring


/-- The localised Bochner identity with the Hessian norm, gradient pairing and Laplacian
written in the `IntrinsicHessian` polar-frame API (`orthHess`, `orthD`, `paperLaplacian`). -/
theorem localised_bochner_single_cone_paper
    (β : Unit → ConeAngle) {v η : M → ℝ} {y : M}
    (hy : y ∈ regularModel Unit Empty)
    (hv : ContDiffOn ℝ 3 v (regularModel Unit Empty))
    (hη : ContDiffOn ℝ 3 η (regularModel Unit Empty)) :
    divergence (bochnerFluxM β v η) y =
      η y ^ 2 *
          (∑ k : ConeVar Unit Empty, ∑ l : ConeVar Unit Empty,
            (orthHess β k l (fun c => v c.toModel) (polarOf y)) ^ 2)
        - η y ^ 2 *
          (paperLaplacian β (fun c => v c.toModel) (polarOf y)) ^ 2
        - 2 * η y * paperLaplacian β (fun c => v c.toModel) (polarOf y) *
          (∑ k : ConeVar Unit Empty,
            orthD β k (fun c => η c.toModel) (polarOf y) *
              orthD β k (fun c => v c.toModel) (polarOf y))
        - (1 / 2 : ℝ) *
          paperLaplacian β (fun c => (η c.toModel) ^ 2) (polarOf y) *
          (∑ k : ConeVar Unit Empty,
            (orthD β k (fun c => v c.toModel) (polarOf y)) ^ 2) := by
  have hv2on : ContDiffOn ℝ 2 v (regularModel Unit Empty) := hv.of_le (by norm_num)
  have hη2on : ContDiffOn ℝ 2 η (regularModel Unit Empty) := hη.of_le (by norm_num)
  have hv2at : ContDiffAt ℝ 2 v y := hv2on.contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hvD : DifferentiableAt ℝ v y := hv2at.differentiableAt (by norm_num)
  have hηD : DifferentiableAt ℝ η y := hη2on.contDiffAt (isOpen_regularModel.mem_nhds hy)
    |>.differentiableAt (by norm_num)
  have hJ2on : ContDiffOn ℝ 2 (fun z : M => η z ^ 2) (regularModel Unit Empty) := by
    exact hη2on.pow 2
  have hJ2at : ContDiffAt ℝ 2 (fun z : M => η z ^ 2) y :=
    hJ2on.contDiffAt (isOpen_regularModel.mem_nhds hy)
  rw [localised_bochner_single_cone β hy hv hη]
  rw [hessNormSqM_eq_sum_orthHess β hy hv2on]
  rw [lapM_eq_paperLaplacian β hy hv2at]
  rw [gradDotM_eq_sum_orthD (β := β) hy hηD hvD]
  rw [gradNormSqM_eq_sum_orthD β hy hvD]
  have hlast : lapM β (fun z : M => η z ^ 2) y =
      paperLaplacian β (fun c : PolarPoint Unit Empty => (η c.toModel) ^ 2) (polarOf y) := by
    have h := lapM_eq_paperLaplacian (β := β) (v := fun z : M => η z ^ 2) hy hJ2at
    simpa using h
  rw [hlast]

end ConicalKahler.LocalisedBochner
