module

public import ConicalKahler.Schauder.Flatten
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# The flattening map is a diffeomorphism off the cut

Smoothness of `develop` and `flatten`, the local inverse, and the maps `swarmPhi`, `swarmPsi` in
Euclidean coordinates.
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

/-! ### Smoothness of `develop` and `flatten` -/

lemma swarm_contDiffAt_arg {n : WithTop ℕ∞} {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ n Complex.arg w := by
  have hlog : ContDiffAt ℝ n Complex.log w :=
    ContDiffAt.restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ) (analyticAt_clog hw).contDiffAt
  have hfun : (fun z : ℂ => Complex.arg z) = fun z => Complex.im (Complex.log z) := by
    funext z
    exact (Complex.log_im z).symm
  change ContDiffAt ℝ n (fun z : ℂ => Complex.arg z) w
  rw [hfun]
  exact Complex.imCLM.contDiff.contDiffAt.comp w hlog

lemma swarm_contDiffAt_develop {t : ℝ} {w : ℂ} (hw : w ∈ Complex.slitPlane) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (develop t) w := by
  have hne : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hnorm : ContDiffAt ℝ n (fun z : ℂ => ‖z‖) w := contDiffAt_norm ℝ hne
  have harg : ContDiffAt ℝ n Complex.arg w := swarm_contDiffAt_arg hw
  have hfun : develop t = fun z : ℂ =>
      ((‖z‖ : ℝ) : ℂ) * Complex.exp (((t * Complex.arg z : ℝ) : ℂ) * Complex.I) := by
    funext z
    rfl
  rw [hfun]
  have hnormC : ContDiffAt ℝ n (fun z : ℂ => ((‖z‖ : ℝ) : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w hnorm
  have hargC : ContDiffAt ℝ n (fun z : ℂ => ((t * Complex.arg z : ℝ) : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_const.mul harg)
  exact hnormC.mul (Complex.contDiff_exp.contDiffAt.comp w (hargC.mul contDiffAt_const))

lemma swarm_contDiffAt_cone {a : κ} {y : RealConeModel κ ι} {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun z : RealConeModel κ ι => z.cone a) y :=
  (coneProj (ι := ι) a).contDiff.contDiffAt

lemma swarm_contDiffAt_flatten {β : κ → ConeAngle} {b : κ} {y : RealConeModel κ ι}
    (hy : y.cone b ∈ Complex.slitPlane) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (flatten β b) y := by
  have hcomp : ∀ q : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2),
      ContDiffAt ℝ n (fun z : RealConeModel κ ι => (flatten β b z) q) y := by
    intro q
    rcases q with ⟨k, a⟩ | q
    · fin_cases k
      · change ContDiffAt ℝ n (fun z : RealConeModel κ ι =>
            (flatten β b z) (Sum.inl ((0 : Fin 2), a))) y
        have h : (fun z : RealConeModel κ ι =>
            (flatten β b z) (Sum.inl ((0 : Fin 2), a))) =
            fun z => (z.cone a.1).re := by
          funext z
          simp [flatten, RealConeModel.cone, RealConeModel.ofCones]
        rw [h]
        exact Complex.reCLM.contDiff.contDiffAt.comp y swarm_contDiffAt_cone
      · change ContDiffAt ℝ n (fun z : RealConeModel κ ι =>
            (flatten β b z) (Sum.inl ((1 : Fin 2), a))) y
        have h : (fun z : RealConeModel κ ι =>
            (flatten β b z) (Sum.inl ((1 : Fin 2), a))) =
            fun z => (z.cone a.1).im := by
          funext z
          simp [flatten, RealConeModel.cone, RealConeModel.ofCones]
        rw [h]
        exact Complex.imCLM.contDiff.contDiffAt.comp y swarm_contDiffAt_cone
    · rcases q with i | k
      · change ContDiffAt ℝ n (fun z : RealConeModel κ ι =>
            (flatten β b z) (Sum.inr (Sum.inl i))) y
        have h : (fun z : RealConeModel κ ι =>
            (flatten β b z) (Sum.inr (Sum.inl i))) =
            fun z => z.eucl i := by
          funext z
          simp [flatten, RealConeModel.eucl, RealConeModel.ofCones]
        rw [h]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i : RealConeIndex κ ι)).contDiff).contDiffAt
      · fin_cases k
        · change ContDiffAt ℝ n (fun z : RealConeModel κ ι =>
              (flatten β b z) (Sum.inr (Sum.inr (0 : Fin 2)))) y
          have h : (fun z : RealConeModel κ ι =>
              (flatten β b z) (Sum.inr (Sum.inr (0 : Fin 2)))) =
              fun z => (develop (β b).beta (z.cone b)).re := by
            funext z
            simp [flatten, RealConeModel.ofCones]
          rw [h]
          exact Complex.reCLM.contDiff.contDiffAt.comp y
            ((swarm_contDiffAt_develop (t := (β b).beta) hy).comp y swarm_contDiffAt_cone)
        · change ContDiffAt ℝ n (fun z : RealConeModel κ ι =>
              (flatten β b z) (Sum.inr (Sum.inr (1 : Fin 2)))) y
          have h : (fun z : RealConeModel κ ι =>
              (flatten β b z) (Sum.inr (Sum.inr (1 : Fin 2)))) =
              fun z => (develop (β b).beta (z.cone b)).im := by
            funext z
            simp [flatten, RealConeModel.ofCones]
          rw [h]
          exact Complex.imCLM.contDiff.contDiffAt.comp y
            ((swarm_contDiffAt_develop (t := (β b).beta) hy).comp y swarm_contDiffAt_cone)
  exact (contDiffAt_piLp 2).mpr hcomp


/-! ### Local inverse of `flatten` -/

/-- The two new Euclidean coordinates of a flattened model, as a complex number. -/
def swarmPlaneComplex {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (b : κ) (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) : ℂ :=
  ⟨z.eucl (Sum.inr (0 : Fin 2)), z.eucl (Sum.inr (1 : Fin 2))⟩

/-- Explicit inverse of `flatten β b` on the sector where `develop β` is invertible. -/
def swarmFlattenInv {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (β : κ → ConeAngle) (b : κ)
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) : RealConeModel κ ι :=
  ofCones (fun a => if h : a = b then develop ((β b).beta)⁻¹ (swarmPlaneComplex b z)
                    else z.cone ⟨a, h⟩)
    (fun i => z.eucl (Sum.inl i))

@[simp] lemma swarmFlattenInv_cone_b {β : κ → ConeAngle} {b : κ}
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    (swarmFlattenInv β b z).cone b = develop ((β b).beta)⁻¹ (swarmPlaneComplex b z) := by
  simp [swarmFlattenInv]

lemma swarmFlattenInv_cone_ne {β : κ → ConeAngle} {b : κ} {a : κ} (ha : a ≠ b)
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    (swarmFlattenInv β b z).cone a = z.cone ⟨a, ha⟩ := by
  simp [swarmFlattenInv, ha]

@[simp] lemma swarmFlattenInv_eucl {β : κ → ConeAngle} {b : κ} (i : ι)
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :
    (swarmFlattenInv β b z).eucl i = z.eucl (Sum.inl i) := by
  simp [swarmFlattenInv]

lemma swarmPlaneComplex_flatten (β : κ → ConeAngle) (b : κ) (y : RealConeModel κ ι) :
    swarmPlaneComplex b (flatten β b y) = develop (β b).beta (y.cone b) := by
  apply Complex.ext <;> simp [swarmPlaneComplex, flatten]

lemma swarm_develop_mem_slitPlane {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) : develop β w ∈ Complex.slitPlane := by
  have hwne : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hargw : |Complex.arg w| < Real.pi := by
    have hne := (Complex.mem_slitPlane_iff_arg.mp hw).1
    have h1 := Complex.neg_pi_lt_arg w
    have h2 := Complex.arg_le_pi w
    rw [abs_lt]
    exact ⟨h1, lt_of_le_of_ne h2 hne⟩
  have hargβ : |β * Complex.arg w| < Real.pi := by
    rw [abs_mul, abs_of_pos hβ0]
    calc β * |Complex.arg w| ≤ 1 * |Complex.arg w| := by gcongr
      _ = |Complex.arg w| := one_mul _
      _ < Real.pi := hargw
  have hargd : Complex.arg (develop β w) = β * Complex.arg w :=
    develop_arg_eq hβ0 hwne hargβ
  have hne_pi : Complex.arg (develop β w) ≠ Real.pi := by
    rw [hargd]
    exact (abs_lt.mp hargβ).2.ne
  refine Complex.mem_slitPlane_iff_arg.mpr ⟨hne_pi, ?_⟩
  intro hzero
  have hn := develop_norm β w
  rw [hzero, norm_zero] at hn
  exact hwne (norm_eq_zero.mp hn.symm)

lemma swarm_develop_inv_develop {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    develop β⁻¹ (develop β w) = w := by
  have hwne : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hargw : |Complex.arg w| < Real.pi := by
    have hne := (Complex.mem_slitPlane_iff_arg.mp hw).1
    have h1 := Complex.neg_pi_lt_arg w
    have h2 := Complex.arg_le_pi w
    rw [abs_lt]
    exact ⟨h1, lt_of_le_of_ne h2 hne⟩
  have hargβ : |β * Complex.arg w| < Real.pi := by
    rw [abs_mul, abs_of_pos hβ0]
    calc β * |Complex.arg w| ≤ 1 * |Complex.arg w| := by gcongr
      _ = |Complex.arg w| := one_mul _
      _ < Real.pi := hargw
  have hargd : Complex.arg (develop β w) = β * Complex.arg w :=
    develop_arg_eq hβ0 hwne hargβ
  have hdne : develop β w ≠ 0 := by
    intro h
    have hn := develop_norm β w
    rw [h, norm_zero] at hn
    exact hwne (norm_eq_zero.mp hn.symm)
  have hinvpos : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hinvarg : |β⁻¹ * Complex.arg (develop β w)| < Real.pi := by
    rw [hargd, ← mul_assoc, inv_mul_cancel₀ hβ0.ne', one_mul]
    exact hargw
  have harg2 : Complex.arg (develop β⁻¹ (develop β w)) =
      β⁻¹ * Complex.arg (develop β w) :=
    develop_arg_eq hinvpos hdne hinvarg
  have hnorm2 : ‖develop β⁻¹ (develop β w)‖ = ‖develop β w‖ := develop_norm _ _
  have hnorm1 : ‖develop β w‖ = ‖w‖ := develop_norm _ _
  apply Complex.ext_norm_arg
  · rw [hnorm2, hnorm1]
  · rw [harg2, hargd, ← mul_assoc, inv_mul_cancel₀ hβ0.ne', one_mul]

-- actual right inverse lemma
lemma swarm_flatten_flattenInv {β : κ → ConeAngle} {b : κ}
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2))
    (hη : swarmPlaneComplex b z ∈ Complex.slitPlane)
    (harg : |(β b).beta⁻¹ * Complex.arg (swarmPlaneComplex b z)| < Real.pi) :
    flatten β b (swarmFlattenInv β b z) = z := by
  apply RealConeModel.ext_cone_eucl (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2)
  · intro a
    have ha : a.1 ≠ b := a.2
    change (flatten β b (swarmFlattenInv β b z)).cone a = z.cone a
    simp [flatten, swarmFlattenInv_cone_ne ha]
  · intro j
    cases j with
    | inl i =>
      change (flatten β b (swarmFlattenInv β b z)).eucl (Sum.inl i) = z.eucl (Sum.inl i)
      simp [flatten, swarmFlattenInv_eucl]
    | inr k =>
      fin_cases k
      · change (flatten β b (swarmFlattenInv β b z)).eucl (Sum.inr (0 : Fin 2)) =
          z.eucl (Sum.inr (0 : Fin 2))
        rw [flatten_eucl_inr_zero, swarmFlattenInv_cone_b,
          develop_apply_develop_inv (β b).pos (Complex.slitPlane_ne_zero hη) harg]
        simp [swarmPlaneComplex]
      · change (flatten β b (swarmFlattenInv β b z)).eucl (Sum.inr (1 : Fin 2)) =
          z.eucl (Sum.inr (1 : Fin 2))
        rw [flatten_eucl_inr_one, swarmFlattenInv_cone_b,
          develop_apply_develop_inv (β b).pos (Complex.slitPlane_ne_zero hη) harg]
        simp [swarmPlaneComplex]

lemma swarm_flattenInv_flatten {β : κ → ConeAngle} {b : κ} (hb : (β b).beta ≤ 1)
    {y : RealConeModel κ ι} (hy : y.cone b ∈ Complex.slitPlane) :
    swarmFlattenInv β b (flatten β b y) = y := by
  apply RealConeModel.ext_cone_eucl
  · intro a
    by_cases ha : a = b
    · subst ha
      rw [swarmFlattenInv_cone_b, swarmPlaneComplex_flatten]
      exact swarm_develop_inv_develop (β a).pos hb hy
    · change (swarmFlattenInv β b (flatten β b y)).cone a =
        y.cone a
      rw [swarmFlattenInv_cone_ne ha]
      simp [flatten]
  · intro i
    simp [swarmFlattenInv_eucl, flatten]

lemma swarm_contDiffAt_planeComplex {b : κ}
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (swarmPlaneComplex (ι := ι) b) z := by
  have h1 : ContDiffAt ℝ n (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      z'.eucl (Sum.inr (0 : Fin 2))) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr (0 : Fin 2)) :
      RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2))).contDiff).contDiffAt
  have h2 : ContDiffAt ℝ n (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      z'.eucl (Sum.inr (1 : Fin 2))) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr (1 : Fin 2)) :
      RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2))).contDiff).contDiffAt
  have hpair : ContDiffAt ℝ n (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      (z'.eucl (Sum.inr (0 : Fin 2)), z'.eucl (Sum.inr (1 : Fin 2)))) z := h1.prodMk h2
  have hlin : ContDiffAt ℝ n (fun p : ℝ × ℝ => Complex.equivRealProdCLM.symm p)
      (z.eucl (Sum.inr (0 : Fin 2)), z.eucl (Sum.inr (1 : Fin 2))) :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap).contDiff.contDiffAt
  have hcomp := hlin.comp z hpair
  convert hcomp using 1
  funext z'
  apply Complex.ext <;> simp [swarmPlaneComplex, Complex.equivRealProdCLM_symm_apply]

lemma swarm_contDiffAt_cone_real {a : κ} {y : RealConeModel κ ι} {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun z : RealConeModel κ ι => (z.cone a).re) y :=
  Complex.reCLM.contDiff.contDiffAt.comp y swarm_contDiffAt_cone

lemma swarm_contDiffAt_cone_im {a : κ} {y : RealConeModel κ ι} {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun z : RealConeModel κ ι => (z.cone a).im) y :=
  Complex.imCLM.contDiff.contDiffAt.comp y swarm_contDiffAt_cone

lemma swarm_contDiffAt_flattenInv {β : κ → ConeAngle} {b : κ}
    {z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)}
    (hη : swarmPlaneComplex b z ∈ Complex.slitPlane) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (swarmFlattenInv β b) z := by
  have hcomp : ∀ q : RealConeIndex κ ι,
      ContDiffAt ℝ n (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
        (swarmFlattenInv β b z') q) z := by
    intro q
    rcases q with ⟨k, a⟩ | j
    · by_cases ha : a = b
      · subst a
        fin_cases k
        · change ContDiffAt ℝ n (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
              ((swarmFlattenInv β b z').cone b).re) z
          have hcongr : (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((swarmFlattenInv β b z').cone b).re) =
              fun z' => (develop (β b).beta⁻¹
                (swarmPlaneComplex (κ := κ) (ι := ι) b z')).re := by
            funext z'; simp
          rw [hcongr]
          have hplane : ContDiffAt ℝ n (swarmPlaneComplex (κ := κ) (ι := ι) b) z :=
            swarm_contDiffAt_planeComplex z
          exact Complex.reCLM.contDiff.contDiffAt.comp z
            ((swarm_contDiffAt_develop (t := (β b).beta⁻¹) hη).comp z hplane)
        · change ContDiffAt ℝ n (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
              ((swarmFlattenInv β b z').cone b).im) z
          have hcongr : (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((swarmFlattenInv β b z').cone b).im) =
              fun z' => (develop (β b).beta⁻¹
                (swarmPlaneComplex (κ := κ) (ι := ι) b z')).im := by
            funext z'; simp
          rw [hcongr]
          have hplane : ContDiffAt ℝ n (swarmPlaneComplex (κ := κ) (ι := ι) b) z :=
            swarm_contDiffAt_planeComplex z
          exact Complex.imCLM.contDiff.contDiffAt.comp z
            ((swarm_contDiffAt_develop (t := (β b).beta⁻¹) hη).comp z hplane)
      · fin_cases k
        · change ContDiffAt ℝ n (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
              ((swarmFlattenInv β b z').cone a).re) z
          have hcongr : (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((swarmFlattenInv β b z').cone a).re) =
              fun z' => (z'.cone ⟨a, ha⟩).re := by
            funext z'; simp [swarmFlattenInv, ha]
          rw [hcongr]
          exact swarm_contDiffAt_cone_real
        · change ContDiffAt ℝ n (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
              ((swarmFlattenInv β b z').cone a).im) z
          have hcongr : (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((swarmFlattenInv β b z').cone a).im) =
              fun z' => (z'.cone ⟨a, ha⟩).im := by
            funext z'; simp [swarmFlattenInv, ha]
          rw [hcongr]
          exact swarm_contDiffAt_cone_im
    · change ContDiffAt ℝ n (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
          (swarmFlattenInv β b z').eucl j) z
      have hcongr : (fun z' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
            (swarmFlattenInv β b z').eucl j) = fun z' => z'.eucl (Sum.inl j) := by
        funext z'; simp
      rw [hcongr]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl j) :
        RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2))).contDiff).contDiffAt
  exact (contDiffAt_piLp 2).mpr hcomp


/-! ### Measurability and quasi-measure-preservation -/

lemma swarm_measurable_cone (a : κ) :
    Measurable (fun z : RealConeModel κ ι => z.cone a) :=
  RealConeModel.continuous_cone a |>.measurable

lemma swarm_measurable_eucl (i : ι) :
    Measurable (fun z : RealConeModel κ ι => z.eucl i) := by
  have h : (fun z : RealConeModel κ ι => z.eucl i) =
      fun z => z (Sum.inr i) := rfl
  rw [h]
  exact (PiLp.continuous_apply 2 (fun _ : RealConeIndex κ ι => ℝ) (Sum.inr i)).measurable

lemma swarm_measurable_develop (t : ℝ) : Measurable (develop t) := by
  unfold develop
  have hnorm : Measurable (fun w : ℂ => ((‖w‖ : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_norm
  have harg : Measurable (fun w : ℂ => Complex.arg w) := Complex.measurable_arg
  have hexp : Measurable (fun w : ℂ => Complex.exp (((t * Complex.arg w : ℝ) : ℂ) * Complex.I)) :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (measurable_const.mul harg)).mul
      measurable_const)
  exact hnorm.mul hexp

lemma swarm_measurable_flatten (β : κ → ConeAngle) (b : κ) :
    Measurable (flatten (ι := ι) β b) := by
  let e := MeasurableEquiv.toLp 2 (RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)
  have hcomp : Measurable (fun z : RealConeModel κ ι =>
      (WithLp.ofLp (flatten β b z) : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ)) := by
    refine measurable_pi_iff.mpr fun q => ?_
    rcases q with ⟨k, a⟩ | q
    · fin_cases k
      · change Measurable (fun z : RealConeModel κ ι => ((flatten β b z).cone a).re)
        have h : (fun z : RealConeModel κ ι => ((flatten β b z).cone a).re) =
            fun z => (z.cone a.1).re := by
          funext z; simp [flatten, RealConeModel.cone, RealConeModel.ofCones]
        rw [h]
        exact Complex.measurable_re.comp (swarm_measurable_cone a.1)
      · change Measurable (fun z : RealConeModel κ ι => ((flatten β b z).cone a).im)
        have h : (fun z : RealConeModel κ ι => ((flatten β b z).cone a).im) =
            fun z => (z.cone a.1).im := by
          funext z; simp [flatten, RealConeModel.cone, RealConeModel.ofCones]
        rw [h]
        exact Complex.measurable_im.comp (swarm_measurable_cone a.1)
    · rcases q with i | k
      · change Measurable (fun z : RealConeModel κ ι =>
            (flatten β b z).eucl (Sum.inl i))
        have h : (fun z : RealConeModel κ ι => (flatten β b z).eucl (Sum.inl i)) =
            fun z => z.eucl i := by
          funext z; simp [flatten, RealConeModel.eucl, RealConeModel.ofCones]
        rw [h]
        exact swarm_measurable_eucl i
      · fin_cases k
        · change Measurable (fun z : RealConeModel κ ι =>
              (develop (β b).beta (z.cone b)).re)
          exact Complex.measurable_re.comp
            ((swarm_measurable_develop (β b).beta).comp (swarm_measurable_cone b))
        · change Measurable (fun z : RealConeModel κ ι =>
              (develop (β b).beta (z.cone b)).im)
          exact Complex.measurable_im.comp
            ((swarm_measurable_develop (β b).beta).comp (swarm_measurable_cone b))
  have hEq : (fun z : RealConeModel κ ι => e (WithLp.ofLp (flatten β b z))) =
      flatten β b := by
    funext z; rfl
  rw [← hEq]
  exact e.measurable.comp hcomp

lemma swarm_measurable_ofRealCLM : Measurable (Complex.ofRealCLM : ℝ → ℂ) :=
  Complex.measurable_ofReal

lemma swarm_quasiMeasurePreserving_of_inv {O O' : Set 𝔼} (hO : IsOpen O) (hO' : IsOpen O')
    {f g : 𝔼 → 𝔼} (hfmeas : Measurable f)
    (hfdiff : ∀ x ∈ O, DifferentiableAt ℝ f x)
    (hgdiff : ∀ y ∈ O', DifferentiableAt ℝ g y)
    (hginj : InjOn g O')
    (hfO : MapsTo f O O') (hgO : MapsTo g O' O)
    (hfg : ∀ y ∈ O', f (g y) = y) (hgf : ∀ x ∈ O, g (f x) = x) :
    MeasureTheory.Measure.QuasiMeasurePreserving f (volume.restrict O) (volume.restrict O') := by
  refine ⟨hfmeas, MeasureTheory.Measure.AbsolutelyContinuous.mk ?_⟩
  intro S hSmeas hSnull
  set S' : Set 𝔼 := S ∩ O'
  have hS'meas : MeasurableSet S' := hSmeas.inter hO'.measurableSet
  have hS'null : volume S' = 0 := by
    have h := Measure.restrict_apply hSmeas (μ := volume) (s := O')
    rw [show S' = S ∩ O' from rfl, ← h]
    exact hSnull
  have himg_null : volume (g '' S') = 0 := by
    have hcv := lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume) (f := g)
      (f' := fun y => fderiv ℝ g y) (s := S') hS'meas
      (fun y hy => (hgdiff y hy.2).hasFDerivAt.hasFDerivWithinAt)
      (hginj.mono Set.inter_subset_right)
    rw [← hcv]
    exact setLIntegral_measure_zero S' (fun y => ENNReal.ofReal |(fderiv ℝ g y).det|) hS'null
  have hpre_eq : O ∩ f ⁻¹' S = g '' S' := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hxO, hxS⟩
      have hfxO' := hfO hxO
      refine ⟨f x, ⟨hxS, hfxO'⟩, ?_⟩
      exact (hgf x hxO)
    · rintro ⟨y, ⟨hyS, hyO'⟩, rfl⟩
      refine ⟨hgO hyO', ?_⟩
      change f (g y) ∈ S
      rw [hfg y hyO']
      exact hyS
  have hpre_null : volume.restrict O (f ⁻¹' S) = 0 := by
    have hmeas_pre : MeasurableSet (f ⁻¹' S) := hfmeas hSmeas
    rw [Measure.restrict_apply hmeas_pre, Set.inter_comm]
    rw [hpre_eq]
    exact himg_null
  rw [Measure.map_apply hfmeas hSmeas]
  exact hpre_null


/-! ### The Euclidean-coordinate maps `Φ` and `Ψ` and their local inverse relation -/

def swarmPhi (e : RealConeIndex κ ι ≃ Fin d) (β : κ → ConeAngle) (b : κ)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) : 𝔼 → 𝔼 :=
  fun x => coordIso e' (flatten β b ((coordIso e).symm x))

def swarmPsi (e : RealConeIndex κ ι ≃ Fin d) (β : κ → ConeAngle) (b : κ)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) : 𝔼 → 𝔼 :=
  fun z => coordIso e (swarmFlattenInv β b ((coordIso e').symm z))

lemma swarm_swarmPhi_apply (e : RealConeIndex κ ι ≃ Fin d) (β : κ → ConeAngle) (b : κ)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) (x : 𝔼) :
    swarmPhi e β b e' x = coordIso e' (flatten β b ((coordIso e).symm x)) := rfl

lemma swarm_swarmPsi_apply (e : RealConeIndex κ ι ≃ Fin d) (β : κ → ConeAngle) (b : κ)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) (z : 𝔼) :
    swarmPsi e β b e' z = coordIso e (swarmFlattenInv β b ((coordIso e').symm z)) := rfl

lemma swarmPsi_swarmPhi {e : RealConeIndex κ ι ≃ Fin d} {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1) {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    swarmPsi e β b e' (swarmPhi e β b e' x) = x := by
  simp only [swarmPsi, swarmPhi, LinearIsometryEquiv.symm_apply_apply]
  rw [swarm_flattenInv_flatten (β := β) (b := b) hb hx,
    LinearIsometryEquiv.apply_symm_apply]

lemma swarm_measurable_swarmPhi {e : RealConeIndex κ ι ≃ Fin d}
    (β : κ → ConeAngle) (b : κ)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) :
    Measurable (swarmPhi e β b e') := by
  have hL1 : Measurable (coordIso e).symm := (coordIso e).symm.continuous.measurable
  have hL2 : Measurable (coordIso e') := (coordIso e').continuous.measurable
  exact hL2.comp ((swarm_measurable_flatten (κ := κ) (ι := ι) β b).comp hL1)

lemma swarm_contDiffAt_swarmPhi {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d} {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (swarmPhi e β b e') x := by
  have hlin1 : ContDiffAt ℝ n (coordIso e).symm x :=
    (((coordIso e).symm.toContinuousLinearEquiv :
      𝔼 →L[ℝ] RealConeModel κ ι)).contDiff.contDiffAt
  have hflat : ContDiffAt ℝ n (flatten β b) ((coordIso e).symm x) :=
    swarm_contDiffAt_flatten hx
  have hcomp : ContDiffAt ℝ n (fun x' => flatten β b ((coordIso e).symm x')) x :=
    hflat.comp x hlin1
  have hlin2 : ContDiffAt ℝ n (coordIso e') (flatten β b ((coordIso e).symm x)) :=
    (((coordIso e').toContinuousLinearEquiv :
      RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) →L[ℝ] 𝔼)).contDiff.contDiffAt
  exact hlin2.comp x hcomp

lemma swarm_contDiffAt_swarmPsi {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d} {z : 𝔼}
    (hz : swarmPlaneComplex (κ := κ) (ι := ι) b ((coordIso e').symm z) ∈ Complex.slitPlane)
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (swarmPsi e β b e') z := by
  have hlin1 : ContDiffAt ℝ n (coordIso e').symm z :=
    (((coordIso e').symm.toContinuousLinearEquiv :
      𝔼 →L[ℝ] RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2))).contDiff.contDiffAt
  have hinv : ContDiffAt ℝ n (swarmFlattenInv β b)
      ((coordIso e').symm z) :=
    swarm_contDiffAt_flattenInv (κ := κ) (ι := ι) (β := β) (b := b) hz
  have hcomp : ContDiffAt ℝ n (fun z' => swarmFlattenInv β b ((coordIso e').symm z')) z :=
    hinv.comp z hlin1
  have hlin2 : ContDiffAt ℝ n (coordIso e)
      (swarmFlattenInv β b ((coordIso e').symm z)) :=
    (((coordIso e).toContinuousLinearEquiv : RealConeModel κ ι →L[ℝ] 𝔼)).contDiff.contDiffAt
  exact hlin2.comp z hcomp

lemma swarm_planeComplex_flatten_inv_conditions {β : κ → ConeAngle} {b : κ}
    (hb : (β b).beta ≤ 1) {y : RealConeModel κ ι}
    (hy : y.cone b ∈ Complex.slitPlane) :
    swarmPlaneComplex (κ := κ) (ι := ι) b (flatten β b y) ∈ Complex.slitPlane ∧
      |(β b).beta⁻¹ * Complex.arg
        (swarmPlaneComplex (κ := κ) (ι := ι) b (flatten β b y))| < Real.pi := by
  have hη : swarmPlaneComplex (κ := κ) (ι := ι) b (flatten β b y) =
      develop (β b).beta (y.cone b) := swarmPlaneComplex_flatten β b y
  constructor
  · rw [hη]
    exact swarm_develop_mem_slitPlane (β b).pos hb hy
  · rw [hη]
    have hne : y.cone b ≠ 0 := Complex.slitPlane_ne_zero hy
    have hargw : |Complex.arg (y.cone b)| < Real.pi := by
      have hne' := (Complex.mem_slitPlane_iff_arg.mp hy).1
      have h1 := Complex.neg_pi_lt_arg (y.cone b)
      have h2 := Complex.arg_le_pi (y.cone b)
      rw [abs_lt]
      exact ⟨h1, lt_of_le_of_ne h2 hne'⟩
    have hargβ : |(β b).beta * Complex.arg (y.cone b)| < Real.pi := by
      rw [abs_mul, abs_of_pos (β b).pos]
      calc (β b).beta * |Complex.arg (y.cone b)|
          ≤ 1 * |Complex.arg (y.cone b)| := by gcongr
        _ = |Complex.arg (y.cone b)| := one_mul _
        _ < Real.pi := hargw
    have hargd := develop_arg_eq (β b).pos hne hargβ
    rw [hargd, ← mul_assoc, inv_mul_cancel₀ (β b).pos.ne', one_mul]
    exact hargw


lemma swarm_flatten_mem_regularModel {β : κ → ConeAngle} {b : κ} {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) :
    flatten β b y ∈ regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := by
  intro a
  rw [flatten_cone]
  exact hy a.1

lemma swarm_coord_symm_swarmPhi {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d} (x : 𝔼) :
    (coordIso e').symm (swarmPhi e β b e' x) = flatten β b ((coordIso e).symm x) := by
  simp [swarmPhi]

end ConicalKahler.Sobolev
