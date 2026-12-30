module

public import ConicalKahler.Schauder.Euclid
public import ConicalKahler.Schauder.Flatten
public import ConicalKahler.Sobolev.FourierModes
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### Basic helper lemmas copied/adapted from prior work -/

theorem swarm_eqOn_regular_of_ae_comp {e : RealConeIndex κ ι ≃ Fin d} [NeZero d]
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {U V : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι))
    (hV : ContDiffOn ℝ 2 V ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι))
    (hae : (fun x : 𝔼 => U ((coordIso e).symm x)) =ᵐ[volume.restrict Ω]
      (fun x : 𝔼 => V ((coordIso e).symm x))) :
    ∀ y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι, U y = V y := by
  set L := coordIso e
  set Ωreg : Set 𝔼 := Ω \ coneSingular e
  have hΩreg : IsOpen Ωreg := (isOpen_regularPart e hΩ)
  have hUreg : ContDiffOn ℝ 2 (fun x : 𝔼 => U (L.symm x)) Ωreg := by
    refine (hU.comp L.symm.contDiff.contDiffOn ?_)
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
      exact hx.1
    · intro a
      exact regular_of_mem_regularPart e hx a
  have hVreg : ContDiffOn ℝ 2 (fun x : 𝔼 => V (L.symm x)) Ωreg := by
    refine (hV.comp L.symm.contDiff.contDiffOn ?_)
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
      exact hx.1
    · intro a
      exact regular_of_mem_regularPart e hx a
  have hae' : (fun x : 𝔼 => U (L.symm x)) =ᵐ[volume.restrict Ωreg]
      (fun x : 𝔼 => V (L.symm x)) :=
    ae_restrict_of_ae_restrict_of_subset (fun x hx => hx.1) hae
  have heq := Measure.eqOn_open_of_ae_eq hae' hΩreg hUreg.continuousOn hVreg.continuousOn
  intro y hy
  have hx : L y ∈ Ωreg := by
    refine ⟨?_, ?_⟩
    · show L y ∈ Ω
      rw [← Set.mem_preimage]
      exact hy.1
    · rw [coneSingular_eq]
      rintro ⟨a, ha⟩
      have hya : y.cone a = 0 := by
        simpa [L] using ha
      exact hy.2 a hya
  have := heq hx
  simpa [L] using this

theorem swarm_IsRep_eqOn {e : RealConeIndex κ ι ≃ Fin d} [NeZero d] {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {v : L2Pair volume Ω} {U V : RealConeModel κ ι → ℝ}
    (hU : IsRep e v U) (hV : IsRep e v V) :
    ∀ y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι, U y = V y := by
  refine swarm_eqOn_regular_of_ae_comp hΩ hU.contDiffOn hV.contDiffOn ?_
  filter_upwards [hU.ae_eq, hV.ae_eq] with x h1 h2
  rw [← h1, h2]

theorem swarm_IsRep_restrict {e : RealConeIndex κ ι ≃ Fin d} {Ω Ω' : Set 𝔼} (hΩ'Ω : Ω' ⊆ Ω)
    {v : L2Pair volume Ω} {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    IsRep e (L2Pair.restrict hΩ'Ω v) U where
  ae_eq := by
    filter_upwards [restrictLp_ae hΩ'Ω v.fst,
      ae_restrict_of_ae_restrict_of_subset hΩ'Ω hU.ae_eq] with x h1 h2
    change (restrictLp hΩ'Ω v.fst : 𝔼 → ℝ) x = _
    rw [h1, h2]
  contDiffOn := hU.contDiffOn.mono (fun y hy => ⟨hΩ'Ω hy.1, hy.2⟩)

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


/-! ### The pulled-back right-hand side and its local Hölder property -/

def swarmFlatRhs (β : κ → ConeAngle) (b : κ) {ι : Type} [DecidableEq ι] [Fintype ι]
    (f : RealConeModel κ ι → ℝ)
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) : ℝ :=
  f (swarmFlattenInv β b z)

lemma swarmFlatRhs_local_holder {e : RealConeIndex κ ι ≃ Fin d} {β : κ → ConeAngle} {b : κ} (hb : (β b).beta ≤ 1)
    {Ω : Set 𝔼} {α : ℝ} (hα0 : 0 < α) {f : RealConeModel κ ι → ℝ}
    (hf : ∀ y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α)
    {y0 : RealConeModel κ ι} (hy0Ω : y0 ∈ (coordIso e) ⁻¹' Ω)
    (hy0reg : y0 ∈ regularModel κ ι) (hslit : y0.cone b ∈ Complex.slitPlane) :
    ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball (flatten β b y0) r, ∀ z' ∈ ball (flatten β b y0) r,
        |swarmFlatRhs β b f z - swarmFlatRhs β b f z'| ≤ H * ‖z - z'‖ ^ α := by
  obtain ⟨r0, hr0, H0, hH0⟩ := hf y0 ⟨hy0Ω, hy0reg⟩
  obtain ⟨hη, harg⟩ := swarm_planeComplex_flatten_inv_conditions (κ := κ) (ι := ι) (β := β) (b := b) hb hslit
  set z0 : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := flatten β b y0
  have hinv_at : ContDiffAt ℝ 1 (swarmFlattenInv β b) z0 :=
    swarm_contDiffAt_flattenInv (κ := κ) (ι := ι) (β := β) (b := b) hη
  obtain ⟨K, t, ht, hLip⟩ := hinv_at.exists_lipschitzOnWith
  obtain ⟨rK, hrK, hball_t⟩ := Metric.mem_nhds_iff.mp ht
  have hinv_z0 : swarmFlattenInv β b z0 = y0 :=
    swarm_flattenInv_flatten (β := β) (b := b) hb hslit
  have hcont : ContinuousAt (swarmFlattenInv β b) z0 := hinv_at.continuousAt
  have hpre : ∀ᶠ z in 𝓝 z0, swarmFlattenInv β b z ∈ Metric.ball y0 r0 := by
    have hbase : swarmFlattenInv β b z0 ∈ Metric.ball y0 r0 := by
      rw [hinv_z0]; simpa [Metric.mem_ball] using hr0
    exact hcont.tendsto.eventually (Metric.isOpen_ball.mem_nhds hbase)
  obtain ⟨rIn, hrIn, hball_in⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨min rK rIn, lt_min hrK hrIn, ?_⟩
  set H : ℝ := max H0 0 * max 1 ((K : ℝ) ^ α)
  refine ⟨H, ?_⟩
  intro z hz z' hz'
  have hz_t : z ∈ t := hball_t (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hz'_t : z' ∈ t := hball_t (Metric.ball_subset_ball (min_le_left _ _) hz')
  have hz_in : swarmFlattenInv β b z ∈ Metric.ball y0 r0 :=
    hball_in (Metric.ball_subset_ball (min_le_right _ _) hz)
  have hz'_in : swarmFlattenInv β b z' ∈ Metric.ball y0 r0 :=
    hball_in (Metric.ball_subset_ball (min_le_right _ _) hz')
  have hhold := hH0 _ hz_in _ hz'_in
  change |f (swarmFlattenInv β b z) - f (swarmFlattenInv β b z')| ≤
    H * ‖z - z'‖ ^ α
  have hlip : ‖swarmFlattenInv β b z - swarmFlattenInv β b z'‖ ≤
      (K : ℝ) * ‖z - z'‖ := by
    have h := hLip.dist_le_mul z hz_t z' hz'_t
    simpa [dist_eq_norm] using h
  have hlip_pow : ‖swarmFlattenInv β b z - swarmFlattenInv β b z'‖ ^ α ≤
      ((K : ℝ) ^ α) * ‖z - z'‖ ^ α := by
    have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
    have h1 : ‖swarmFlattenInv β b z - swarmFlattenInv β b z'‖ ^ α ≤
        ((K : ℝ) * ‖z - z'‖) ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) hlip hα0.le
    have h2 : ((K : ℝ) * ‖z - z'‖) ^ α = (K : ℝ) ^ α * ‖z - z'‖ ^ α :=
      Real.mul_rpow hK0 (norm_nonneg _)
    exact h1.trans_eq h2
  have hHnonneg : 0 ≤ max H0 0 := le_max_right _ _
  have hH0le : H0 ≤ max H0 0 := le_max_left _ _
  have hmax1 : (0 : ℝ) ≤ max 1 ((K : ℝ) ^ α) := le_trans zero_le_one (le_max_left _ _)
  have hpow_nonneg : 0 ≤ ‖z - z'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
  calc |f (swarmFlattenInv β b z) - f (swarmFlattenInv β b z')|
      ≤ H0 * ‖swarmFlattenInv β b z - swarmFlattenInv β b z'‖ ^ α := hhold
    _ ≤ (max H0 0) * (((K : ℝ) ^ α) * ‖z - z'‖ ^ α) := by
        refine mul_le_mul ?_ hlip_pow (Real.rpow_nonneg (norm_nonneg _) α) hHnonneg
        exact hH0le
    _ ≤ (max H0 0) * (max 1 ((K : ℝ) ^ α) * ‖z - z'‖ ^ α) := by
        refine mul_le_mul_of_nonneg_left ?_ hHnonneg
        exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg (norm_nonneg _) α)
    _ = H * ‖z - z'‖ ^ α := by ring


/-! ### Local quasi-measure-preservation and pullback of a representative -/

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

lemma swarm_quasiMeasurePreserving_swarmPhi {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1) {O : Set 𝔼} (hO : IsOpen O)
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    (hO' : IsOpen (swarmPhi e β b e' '' O)) :
    MeasureTheory.Measure.QuasiMeasurePreserving (swarmPhi e β b e')
      (volume.restrict O) (volume.restrict (swarmPhi e β b e' '' O)) := by
  set O' : Set 𝔼 := swarmPhi e β b e' '' O
  have hfmeas : Measurable (swarmPhi e β b e') := swarm_measurable_swarmPhi β b e'
  have hfdiff : ∀ x ∈ O, DifferentiableAt ℝ (swarmPhi e β b e') x := by
    intro x hx
    exact (swarm_contDiffAt_swarmPhi (e := e) (e' := e') (β := β) (b := b)
      (hsO x hx) (n := 1)).differentiableAt (by norm_num)
  have hgdiff : ∀ z ∈ O', DifferentiableAt ℝ (swarmPsi e β b e') z := by
    intro z hz
    rcases hz with ⟨x, hxO, rfl⟩
    have hy : ((coordIso e).symm x).cone b ∈ Complex.slitPlane := hsO x hxO
    have hη : swarmPlaneComplex (κ := κ) (ι := ι) b
        ((coordIso e').symm (swarmPhi e β b e' x)) ∈ Complex.slitPlane := by
      rw [swarm_coord_symm_swarmPhi]
      exact (swarm_planeComplex_flatten_inv_conditions (κ := κ) (ι := ι) hb hy).1
    exact (swarm_contDiffAt_swarmPsi (e := e) (e' := e') (β := β) (b := b)
      hη (n := 1)).differentiableAt (by norm_num)
  have hleft : ∀ x ∈ O, swarmPsi e β b e' (swarmPhi e β b e' x) = x := by
    intro x hx
    exact swarmPsi_swarmPhi (e := e) (β := β) (b := b) (e' := e') hb (hsO x hx)
  have hgO : MapsTo (swarmPsi e β b e') O' O := by
    intro z hz
    rcases hz with ⟨x, hxO, rfl⟩
    rw [hleft x hxO]
    exact hxO
  have hfO : MapsTo (swarmPhi e β b e') O O' := by
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hfg : ∀ y ∈ O', swarmPhi e β b e' (swarmPsi e β b e' y) = y := by
    intro y hy
    rcases hy with ⟨x, hxO, rfl⟩
    rw [hleft x hxO]
  have hginj : InjOn (swarmPsi e β b e') O' := by
    intro y1 hy1 y2 hy2 heq
    rw [← hfg y1 hy1, ← hfg y2 hy2, heq]
  have hgf : ∀ x ∈ O, swarmPsi e β b e' (swarmPhi e β b e' x) = x := hleft
  exact swarm_quasiMeasurePreserving_of_inv hO hO' hfmeas hfdiff hgdiff hginj hfO hgO hfg hgf

lemma swarm_local_pullback {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    {O : Set 𝔼} (hO : IsOpen O) (hO' : IsOpen (swarmPhi e β b e' '' O))
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {v : L2Pair volume O} {v' : L2Pair volume (swarmPhi e β b e' '' O)}
    (hv'ae : ∀ᵐ x ∂volume.restrict O, v'.fst (swarmPhi e β b e' x) = v.fst x)
    {U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    (hU' : IsRep e' v' U')
    {n : WithTop ℕ∞}
    (hU'reg : ContDiffOn ℝ n U' ((coordIso e') ⁻¹' (swarmPhi e β b e' '' O) ∩
      regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)))
    (hQMP : MeasureTheory.Measure.QuasiMeasurePreserving (swarmPhi e β b e')
      (volume.restrict O) (volume.restrict (swarmPhi e β b e' '' O))) :
    ContDiffOn ℝ n (fun z => U' (flatten β b z))
        ((coordIso e) ⁻¹' O ∩ regularModel κ ι) ∧
      (fun x : 𝔼 => U' (flatten β b ((coordIso e).symm x))) =ᵐ[volume.restrict O]
        v.fst := by
  constructor
  · intro z hz
    rcases hz with ⟨hzO, hzreg⟩
    have hxO : coordIso e z ∈ O := hzO
    have hsymm : (coordIso e).symm (coordIso e z) = z :=
      LinearIsometryEquiv.symm_apply_apply (coordIso e) z
    have hsz : z.cone b ∈ Complex.slitPlane := by
      have := hsO (coordIso e z) hxO
      rwa [hsymm] at this
    have hflat_at : ContDiffAt ℝ n (flatten β b) z := swarm_contDiffAt_flatten hsz
    have hmemO' : flatten β b z ∈ (coordIso e') ⁻¹' (swarmPhi e β b e' '' O) ∩
        regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := by
      refine ⟨?_, swarm_flatten_mem_regularModel hzreg⟩
      change coordIso e' (flatten β b z) ∈ swarmPhi e β b e' '' O
      refine ⟨coordIso e z, hxO, ?_⟩
      simp [swarmPhi]
    have hopen' : IsOpen ((coordIso e') ⁻¹' (swarmPhi e β b e' '' O) ∩
        regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :=
      (hO'.preimage (coordIso e').continuous).inter isOpen_regularModel
    have hUat : ContDiffAt ℝ n U' (flatten β b z) :=
      hU'reg.contDiffAt (hopen'.mem_nhds hmemO')
    exact (hUat.comp z hflat_at).contDiffWithinAt
  · have h1 := hQMP.ae_eq_comp hU'.ae_eq
    filter_upwards [h1, hv'ae] with x hx1 hx2
    have hcx := swarm_coord_symm_swarmPhi (e := e) (β := β) (b := b) (e' := e') x
    -- hx1 : v'.fst (Φ x) = U' ((coordIso e').symm (Φ x))
    change U' (flatten β b ((coordIso e).symm x)) = v.fst x
    rw [← hcx]
    exact hx1.symm.trans (by
      -- hx2 has v'.fst (Φ x) = v.fst x
      exact hx2)


lemma swarm_measurable_planeComplex (b : κ) :
    Measurable (swarmPlaneComplex (κ := κ) (ι := ι) b) := by
  have h0 : Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      z.eucl (Sum.inr (0 : Fin 2))) := swarm_measurable_eucl (Sum.inr (0 : Fin 2))
  have h1 : Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      z.eucl (Sum.inr (1 : Fin 2))) := swarm_measurable_eucl (Sum.inr (1 : Fin 2))
  have hpair : Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      (z.eucl (Sum.inr (0 : Fin 2)), z.eucl (Sum.inr (1 : Fin 2)))) := h0.prodMk h1
  have hlin : Measurable (fun p : ℝ × ℝ => Complex.equivRealProdCLM.symm p) :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap).continuous.measurable
  have hcomp := hlin.comp hpair
  convert hcomp using 1
  funext z
  apply Complex.ext <;> simp [swarmPlaneComplex, Complex.equivRealProdCLM_symm_apply]

lemma swarm_measurable_flattenInv (β : κ → ConeAngle) (b : κ) :
    Measurable (swarmFlattenInv (ι := ι) β b) := by
  let e := MeasurableEquiv.toLp 2 (RealConeIndex κ ι → ℝ)
  have hcomp : Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      (WithLp.ofLp (swarmFlattenInv β b z) : RealConeIndex κ ι → ℝ)) := by
    refine measurable_pi_iff.mpr fun q => ?_
    rcases q with ⟨k, a⟩ | j
    · fin_cases k
      · change Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
            ((swarmFlattenInv β b z).cone a).re)
        by_cases ha : a = b
        · subst a
          have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((swarmFlattenInv β b z).cone b).re) =
              fun z => (develop ((β b).beta)⁻¹
                (swarmPlaneComplex (κ := κ) (ι := ι) b z)).re := by
            funext z; simp
          rw [hcongr]
          exact Complex.measurable_re.comp
            ((swarm_measurable_develop ((β b).beta)⁻¹).comp
              (swarm_measurable_planeComplex (κ := κ) (ι := ι) b))
        · have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((swarmFlattenInv β b z).cone a).re) =
              fun z => (z.cone ⟨a, ha⟩).re := by
            funext z; simp [swarmFlattenInv, ha]
          rw [hcongr]
          exact Complex.measurable_re.comp (swarm_measurable_cone (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2) ⟨a, ha⟩)
      · change Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
            ((swarmFlattenInv β b z).cone a).im)
        by_cases ha : a = b
        · subst a
          have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((swarmFlattenInv β b z).cone b).im) =
              fun z => (develop ((β b).beta)⁻¹
                (swarmPlaneComplex (κ := κ) (ι := ι) b z)).im := by
            funext z; simp
          rw [hcongr]
          exact Complex.measurable_im.comp
            ((swarm_measurable_develop ((β b).beta)⁻¹).comp
              (swarm_measurable_planeComplex (κ := κ) (ι := ι) b))
        · have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((swarmFlattenInv β b z).cone a).im) =
              fun z => (z.cone ⟨a, ha⟩).im := by
            funext z; simp [swarmFlattenInv, ha]
          rw [hcongr]
          exact Complex.measurable_im.comp (swarm_measurable_cone (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2) ⟨a, ha⟩)
    · change Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
          (swarmFlattenInv β b z).eucl j)
      have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
            (swarmFlattenInv β b z).eucl j) = fun z => z.eucl (Sum.inl j) := by
        funext z; simp
      rw [hcongr]
      exact swarm_measurable_eucl (Sum.inl j)
  have hEq : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      e (WithLp.ofLp (swarmFlattenInv β b z))) = swarmFlattenInv β b := by
    funext z; rfl
  rw [← hEq]
  exact e.measurable.comp hcomp

lemma swarm_measurable_swarmPsi {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d} :
    Measurable (swarmPsi e β b e') := by
  have hL1 : Measurable (coordIso e').symm := (coordIso e').symm.continuous.measurable
  have hL2 : Measurable (coordIso e) := (coordIso e).continuous.measurable
  exact hL2.comp ((swarm_measurable_flattenInv (κ := κ) (ι := ι) β b).comp hL1)

lemma swarm_quasiMeasurePreserving_swarmPsi {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1) {O : Set 𝔼} (hO : IsOpen O)
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    (hO' : IsOpen (swarmPhi e β b e' '' O)) :
    MeasureTheory.Measure.QuasiMeasurePreserving (swarmPsi e β b e')
      (volume.restrict (swarmPhi e β b e' '' O)) (volume.restrict O) := by
  set O' : Set 𝔼 := swarmPhi e β b e' '' O
  have hfmeas : Measurable (swarmPsi e β b e') := swarm_measurable_swarmPsi
  have hfdiff : ∀ z ∈ O', DifferentiableAt ℝ (swarmPsi e β b e') z := by
    intro z hz
    rcases hz with ⟨x, hxO, rfl⟩
    have hy : ((coordIso e).symm x).cone b ∈ Complex.slitPlane := hsO x hxO
    have hη : swarmPlaneComplex (κ := κ) (ι := ι) b
        ((coordIso e').symm (swarmPhi e β b e' x)) ∈ Complex.slitPlane := by
      rw [swarm_coord_symm_swarmPhi]
      exact (swarm_planeComplex_flatten_inv_conditions (κ := κ) (ι := ι) hb hy).1
    exact (swarm_contDiffAt_swarmPsi (e := e) (e' := e') (β := β) (b := b)
      hη (n := 1)).differentiableAt (by norm_num)
  have hgdiff : ∀ x ∈ O, DifferentiableAt ℝ (swarmPhi e β b e') x := by
    intro x hx
    exact (swarm_contDiffAt_swarmPhi (e := e) (e' := e') (β := β) (b := b)
      (hsO x hx) (n := 1)).differentiableAt (by norm_num)
  have hleft : ∀ x ∈ O, swarmPsi e β b e' (swarmPhi e β b e' x) = x := by
    intro x hx
    exact swarmPsi_swarmPhi (e := e) (β := β) (b := b) (e' := e') hb (hsO x hx)
  have hginj : InjOn (swarmPhi e β b e') O := by
    intro x1 hx1 x2 hx2 heq
    rw [← hleft x1 hx1, ← hleft x2 hx2, heq]
  have hfO : MapsTo (swarmPsi e β b e') O' O := by
    intro z hz
    rcases hz with ⟨x, hxO, rfl⟩
    rw [hleft x hxO]
    exact hxO
  have hgO : MapsTo (swarmPhi e β b e') O O' := by
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hfg : ∀ y ∈ O, swarmPsi e β b e' (swarmPhi e β b e' y) = y := hleft
  have hgf : ∀ z ∈ O', swarmPhi e β b e' (swarmPsi e β b e' z) = z := by
    intro z hz
    rcases hz with ⟨x, hxO, rfl⟩
    rw [hleft x hxO]
  exact swarm_quasiMeasurePreserving_of_inv hO' hO hfmeas hfdiff hgdiff hginj hfO hgO
    hfg hgf


set_option maxHeartbeats 1000000 in
lemma swarm_flatRhs_holder_on_image {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ} (hb : (β b).beta ≤ 1)
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    {Ω : Set 𝔼} {O : Set 𝔼} (hOΩ : O ⊆ Ω)
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {α : ℝ} (hα0 : 0 < α) {f : RealConeModel κ ι → ℝ}
    (hf : ∀ y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α) :
    ∀ z ∈ (coordIso e') ⁻¹' (swarmPhi e β b e' '' O) ∩
        regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2),
      ∃ r > 0, ∃ H : ℝ,
        ∀ z₁ ∈ ball z r, ∀ z₂ ∈ ball z r,
          |swarmFlatRhs β b f z₁ - swarmFlatRhs β b f z₂| ≤ H * ‖z₁ - z₂‖ ^ α := by
  intro z hz
  rcases hz with ⟨hzO', hzreg'⟩
  rcases hzO' with ⟨xE, hxO, hxeq⟩
  set y0 : RealConeModel κ ι := (coordIso e).symm xE
  have hzflat : flatten β b y0 = z := by
    have := congrArg (coordIso e').symm hxeq
    simpa [swarm_coord_symm_swarmPhi, y0] using this
  have hy0Ω : y0 ∈ (coordIso e) ⁻¹' Ω := by
    rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
    exact hOΩ hxO
  have hslit : y0.cone b ∈ Complex.slitPlane := hsO xE hxO
  have hy0reg : y0 ∈ regularModel κ ι := by
    intro a
    by_cases ha : a = b
    · subst a
      exact Complex.slitPlane_ne_zero hslit
    · have hne : z.cone ⟨a, ha⟩ ≠ 0 := hzreg' ⟨a, ha⟩
      have hrewrite : y0.cone a = z.cone ⟨a, ha⟩ := by
        rw [← hzflat, flatten_cone]
      rw [hrewrite]
      exact hne
  obtain ⟨r, hr, H, hH⟩ :=
    swarmFlatRhs_local_holder (e := e) (κ := κ) (ι := ι) (β := β) (b := b) hb hα0 hf
      hy0Ω hy0reg hslit
  refine ⟨r, hr, H, ?_⟩
  intro z₁ hz₁ z₂ hz₂
  have hz₁' : z₁ ∈ ball (flatten β b y0) r := by rwa [hzflat]
  have hz₂' : z₂ ∈ ball (flatten β b y0) r := by rwa [hzflat]
  exact hH z₁ hz₁' z₂ hz₂' 

lemma swarm_flatRhs_ae {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ} (hb : (β b).beta ≤ 1)
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : RealConeModel κ ι → ℝ}
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {O : Set 𝔼} (hO : IsOpen O) (hO' : IsOpen (swarmPhi e β b e' '' O))
    (hOΩ : O ⊆ Ω)
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {F' : Lp ℝ 2 (volume.restrict (swarmPhi e β b e' '' O))}
    (hF'ae : ∀ᵐ x ∂volume.restrict O, F' (swarmPhi e β b e' x) = F x) :
    (F' : 𝔼 → ℝ) =ᵐ[volume.restrict (swarmPhi e β b e' '' O)]
      fun z => swarmFlatRhs β b f ((coordIso e').symm z) := by
  have hQMP := swarm_quasiMeasurePreserving_swarmPsi (e := e) (β := β) (b := b)
    (e' := e') hb hO hsO hO'
  have hgood : ∀ᵐ x ∂volume.restrict O,
      (F' (swarmPhi e β b e' x) = F x ∧
        F x = f ((coordIso e).symm x)) := by
    filter_upwards [hF'ae, ae_restrict_of_ae_restrict_of_subset hOΩ hF] with x h1 h2
    exact ⟨h1, h2⟩
  have hpull := hQMP.ae hgood
  filter_upwards [hpull, ae_restrict_mem hO'.measurableSet] with z hz hzO'
  rcases hzO' with ⟨x, hxO, hxeq⟩
  have hleftx : swarmPsi e β b e' (swarmPhi e β b e' x) = x :=
    swarmPsi_swarmPhi (e := e) (β := β) (b := b) (e' := e') hb (hsO x hxO)
  have hright : swarmPhi e β b e' (swarmPsi e β b e' z) = z := by
    rw [← hxeq, hleftx]
  have hFpz : (F' : 𝔼 → ℝ) z = (F : 𝔼 → ℝ) (swarmPsi e β b e' z) := by
    calc (F' : 𝔼 → ℝ) z
        = (F' : 𝔼 → ℝ) (swarmPhi e β b e' (swarmPsi e β b e' z)) := by
            rw [hright]
      _ = (F : 𝔼 → ℝ) (swarmPsi e β b e' z) := hz.1
  rw [hFpz, hz.2]
  simp [swarmFlatRhs, swarmPsi]


lemma swarm_preimage_ball_coordIso (e : RealConeIndex κ ι ≃ Fin d)
    (y : RealConeModel κ ι) (r : ℝ) :
    (coordIso e) ⁻¹' Metric.ball (coordIso e y) r = Metric.ball y r := by
  rw [LinearIsometryEquiv.preimage_ball, LinearIsometryEquiv.symm_apply_apply]

lemma swarm_local_ae_agree [NeZero d] {e : RealConeIndex κ ι ≃ Fin d} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {v : L2Pair volume Ω} {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {y1 y2 : RealConeModel κ ι} {r1 r2 : ℝ} {U1 U2 : RealConeModel κ ι → ℝ}
    (hDiff1 : ContDiffOn ℝ n U1 (Metric.ball y1 r1 ∩ regularModel κ ι))
    (hDiff2 : ContDiffOn ℝ n U2 (Metric.ball y2 r2 ∩ regularModel κ ι))
    (hAe1 : (fun x : 𝔼 => U1 ((coordIso e).symm x)) =ᵐ[volume.restrict (Metric.ball (coordIso e y1) r1)]
      v.fst)
    (hAe2 : (fun x : 𝔼 => U2 ((coordIso e).symm x)) =ᵐ[volume.restrict (Metric.ball (coordIso e y2) r2)]
      v.fst)
    {z : RealConeModel κ ι} (hz1 : z ∈ Metric.ball y1 r1) (hz2 : z ∈ Metric.ball y2 r2)
    (hzreg : z ∈ regularModel κ ι) : U1 z = U2 z := by
  set E : Set 𝔼 := Metric.ball (coordIso e y1) r1 ∩ Metric.ball (coordIso e y2) r2
  have hE : IsOpen E := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hpre : (coordIso e) ⁻¹' E = Metric.ball y1 r1 ∩ Metric.ball y2 r2 := by
    ext x
    have h1 : x ∈ (coordIso e) ⁻¹' Metric.ball (coordIso e y1) r1 ↔ x ∈ Metric.ball y1 r1 := by
      rw [swarm_preimage_ball_coordIso]
    have h2 : x ∈ (coordIso e) ⁻¹' Metric.ball (coordIso e y2) r2 ↔ x ∈ Metric.ball y2 r2 := by
      rw [swarm_preimage_ball_coordIso]
    simp only [E, Set.mem_preimage, Set.mem_inter_iff]
    exact and_congr (by simpa only [Set.mem_preimage] using h1)
      (by simpa only [Set.mem_preimage] using h2)
  have hDiff1' : ContDiffOn ℝ 2 U1 ((coordIso e) ⁻¹' E ∩ regularModel κ ι) := by
    refine (hDiff1.of_le hn).mono fun w hw => ?_
    rw [hpre] at hw
    exact ⟨hw.1.1, hw.2⟩
  have hDiff2' : ContDiffOn ℝ 2 U2 ((coordIso e) ⁻¹' E ∩ regularModel κ ι) := by
    refine (hDiff2.of_le hn).mono fun w hw => ?_
    rw [hpre] at hw
    exact ⟨hw.1.2, hw.2⟩
  have hAe : (fun x : 𝔼 => U1 ((coordIso e).symm x)) =ᵐ[volume.restrict E]
      (fun x : 𝔼 => U2 ((coordIso e).symm x)) := by
    have hsub1 : E ⊆ Metric.ball (coordIso e y1) r1 := fun x hx => hx.1
    have hsub2 : E ⊆ Metric.ball (coordIso e y2) r2 := fun x hx => hx.2
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub1 hAe1
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub2 hAe2
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
  have heq := swarm_eqOn_regular_of_ae_comp hE hDiff1' hDiff2' hAe
  apply heq
  refine ⟨?_, hzreg⟩
  change coordIso e z ∈ E
  have hz1E : coordIso e z ∈ Metric.ball (coordIso e y1) r1 := by
    rw [Metric.mem_ball, (coordIso e).dist_map]
    exact Metric.mem_ball.mp hz1
  have hz2E : coordIso e z ∈ Metric.ball (coordIso e y2) r2 := by
    rw [Metric.mem_ball, (coordIso e).dist_map]
    exact Metric.mem_ball.mp hz2
  exact ⟨hz1E, hz2E⟩


lemma swarm_glue_local [NeZero d] {e : RealConeIndex κ ι ≃ Fin d} {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) {v : L2Pair volume Ω} {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    (hlocal : ∀ y : {y : RealConeModel κ ι // y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι},
      ∃ r : ℝ, ∃ (_ : 0 < r), ∃ U : RealConeModel κ ι → ℝ,
        Metric.ball y.1 r ⊆ (coordIso e) ⁻¹' Ω ∧
        ContDiffOn ℝ n U (Metric.ball y.1 r ∩ regularModel κ ι) ∧
        (fun x : 𝔼 => U ((coordIso e).symm x)) =ᵐ[volume.restrict
          (Metric.ball (coordIso e y.1) r)] v.fst) :
    ∃ U : RealConeModel κ ι → ℝ, IsRep e v U ∧
      ContDiffOn ℝ n U ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι) := by
  classical
  let S : Set (RealConeModel κ ι) := (coordIso e) ⁻¹' Ω ∩ regularModel κ ι
  have hSopen : IsOpen S :=
    (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel
  choose rloc hrloc Uloc hballsub hUdiff hUae using hlocal
  let B : {y : RealConeModel κ ι // y ∈ S} → Set (RealConeModel κ ι) :=
    fun y => Metric.ball y.1 (rloc y)
  have hBopen : ∀ y, IsOpen (B y) := fun y => Metric.isOpen_ball
  obtain ⟨T, hTcount, hTunion⟩ :=
    TopologicalSpace.isOpen_iUnion_countable B hBopen
  have hcover_all : ∀ z ∈ S, ∃ y : {y : RealConeModel κ ι // y ∈ S}, z ∈ B y := by
    intro z hz
    refine ⟨⟨z, hz⟩, ?_⟩
    rw [Metric.mem_ball, dist_self]
    exact hrloc ⟨z, hz⟩
  have hcover_T : ∀ z ∈ S, ∃ y ∈ T, z ∈ B y := by
    intro z hz
    rcases hcover_all z hz with ⟨y, hy⟩
    have hmem : z ∈ ⋃ i : {y : RealConeModel κ ι // y ∈ S}, B i :=
      Set.mem_iUnion.mpr ⟨y, hy⟩
    rw [← hTunion] at hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨i, hiT, hzi⟩
    exact ⟨i, hiT, hzi⟩
  let U : RealConeModel κ ι → ℝ := fun z =>
    if h : ∃ y : {y : RealConeModel κ ι // y ∈ S}, z ∈ B y then
      Uloc (Classical.choose h) z
    else 0
  have hU_agree : ∀ (y : {y : RealConeModel κ ι // y ∈ S})
      {z : RealConeModel κ ι}, z ∈ B y → z ∈ regularModel κ ι → U z = Uloc y z := by
    intro y z hzB hzreg
    have hex : ∃ y' : {y : RealConeModel κ ι // y ∈ S}, z ∈ B y' := ⟨y, hzB⟩
    have hchoose : z ∈ B (Classical.choose hex) := Classical.choose_spec hex
    simp only [U, dif_pos hex]
    exact swarm_local_ae_agree (e := e) (Ω := Ω) hΩ (v := v) (n := n) hn
      (y1 := (Classical.choose hex).1) (y2 := y.1)
      (r1 := rloc (Classical.choose hex)) (r2 := rloc y)
      (U1 := Uloc (Classical.choose hex)) (U2 := Uloc y)
      (hUdiff (Classical.choose hex)) (hUdiff y)
      (by simpa [B] using hUae (Classical.choose hex))
      (by simpa [B] using hUae y)
      hchoose hzB hzreg
  have hU_diff : ContDiffOn ℝ n U S := by
    intro z hzS
    let yz : {y : RealConeModel κ ι // y ∈ S} := ⟨z, hzS⟩
    have hzB : z ∈ B yz := by
      rw [Metric.mem_ball, dist_self]
      exact hrloc yz
    have hopen_loc : IsOpen (Metric.ball yz.1 (rloc yz) ∩ regularModel κ ι) :=
      Metric.isOpen_ball.inter isOpen_regularModel
    have hzmem : z ∈ Metric.ball yz.1 (rloc yz) ∩ regularModel κ ι := ⟨hzB, hzS.2⟩
    have hUloc_at : ContDiffWithinAt ℝ n (Uloc yz) S z :=
      ((hUdiff yz).contDiffAt (hopen_loc.mem_nhds hzmem)).contDiffWithinAt
    have hev : U =ᶠ[𝓝[S] z] Uloc yz := by
      have hball_ev : ∀ᶠ w in 𝓝[S] z, w ∈ B yz :=
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hzB)
      filter_upwards [self_mem_nhdsWithin, hball_ev] with w hwS hwB
      exact hU_agree yz hwB hwS.2
    have hz_eq : U z = Uloc yz z := hU_agree yz hzB hzS.2
    exact hUloc_at.congr_of_eventuallyEq hev hz_eq
  let E : {y : RealConeModel κ ι // y ∈ S} → Set 𝔼 :=
    fun y => Metric.ball (coordIso e y.1) (rloc y)
  have hE_open : ∀ y, IsOpen (E y) := fun y => Metric.isOpen_ball
  have hE_eq_image : ∀ y, E y = coordIso e '' B y := by
    intro y
    rw [show E y = Metric.ball (coordIso e y.1) (rloc y) from rfl]
    rw [show B y = Metric.ball y.1 (rloc y) from rfl]
    exact ((coordIso e).image_ball y.1 (rloc y)).symm
  have hloc_ae : ∀ y : {y : RealConeModel κ ι // y ∈ S},
      (fun x : 𝔼 => U ((coordIso e).symm x)) =ᵐ[volume.restrict (E y)] v.fst := by
    intro y
    have hAe := hUae y
    have hsing : ∀ᵐ x ∂volume.restrict (E y), x ∉ coneSingular e :=
      ae_restrict_of_ae (ae_notMem_coneSingular e)
    have hmemE : ∀ᵐ x ∂volume.restrict (E y), x ∈ E y :=
      ae_restrict_mem (Metric.isOpen_ball.measurableSet)
    filter_upwards [hAe, hsing, hmemE] with x hxae hxsing hxE
    have hxball : x ∈ Metric.ball (coordIso e y.1) (rloc y) := hxE
    have hzb : (coordIso e).symm x ∈ Metric.ball y.1 (rloc y) := by
      have hdist : dist ((coordIso e).symm x) y.1 = dist x (coordIso e y.1) := by
        simpa using ((coordIso e).symm).dist_map x (coordIso e y.1)
      rw [Metric.mem_ball, hdist]
      exact Metric.mem_ball.mp hxball
    have hzreg : (coordIso e).symm x ∈ regularModel κ ι :=
      IsClassicalHarmonic.coordIso_symm_mem_regularModel e hxsing
    have hUeq := hU_agree y (by simpa [B] using hzb) hzreg
    have hxae' : Uloc y ((coordIso e).symm x) = v.fst x := hxae
    rw [show U ((coordIso e).symm x) = Uloc y ((coordIso e).symm x) from hUeq]
    exact hxae'
  have hae_union : ∀ᵐ x ∂volume.restrict (⋃ y ∈ T, E y),
      (fun x : 𝔼 => U ((coordIso e).symm x)) x = v.fst x := by
    rw [ae_restrict_biUnion_iff E hTcount]
    intro y _
    exact hloc_ae y
  -- cover Ω minus singular set
  let U_T : Set 𝔼 := ⋃ y ∈ T, E y
  have hU_T_subset : U_T ⊆ Ω := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨y, _, hxy⟩
    have hxB : (coordIso e).symm x ∈ B y := by
      have hdist : dist ((coordIso e).symm x) y.1 = dist x (coordIso e y.1) := by
        simpa using ((coordIso e).symm).dist_map x (coordIso e y.1)
      rw [show B y = Metric.ball y.1 (rloc y) from rfl, Metric.mem_ball, hdist]
      exact Metric.mem_ball.mp hxy
    have hsub := hballsub y hxB
    rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply] at hsub
    exact hsub
  have hcover_reg : Ω \ coneSingular e ⊆ U_T := by
    intro x hx
    rcases hx with ⟨hxΩ, hxsing⟩
    set z : RealConeModel κ ι := (coordIso e).symm x
    have hzS : z ∈ S := by
      refine ⟨?_, IsClassicalHarmonic.coordIso_symm_mem_regularModel e hxsing⟩
      rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
      exact hxΩ
    rcases hcover_T z hzS with ⟨y, hyT, hzy⟩
    have hxE : x ∈ E y := by
      have hzB : z ∈ B y := hzy
      have hzball : z ∈ Metric.ball y.1 (rloc y) := hzB
      have hxball : x ∈ Metric.ball (coordIso e y.1) (rloc y) := by
        rw [show x = coordIso e z by simp [z]]
        rw [Metric.mem_ball, (coordIso e).dist_map]
        exact Metric.mem_ball.mp hzball
      exact hxball
    exact Set.mem_iUnion₂.mpr ⟨y, hyT, hxE⟩
  have hdecomp : Ω = U_T ∪ (Ω ∩ coneSingular e) := by
    ext x
    constructor
    · intro hxΩ
      by_cases hxT : x ∈ U_T
      · exact Or.inl hxT
      · by_cases hxs : x ∈ coneSingular e
        · exact Or.inr ⟨hxΩ, hxs⟩
        · exact False.elim (hxT (hcover_reg ⟨hxΩ, hxs⟩))
    · intro hx
      rcases hx with hxT | hxS
      · exact hU_T_subset hxT
      · exact hxS.1
  have hsing_null : volume (Ω ∩ coneSingular e) = 0 := by
    have h1 : volume (coneSingular e) = 0 := by
      simpa using (ae_iff.mp (ae_notMem_coneSingular e))
    exact measure_mono_null Set.inter_subset_right h1
  have hae_union_plus : ∀ᵐ x ∂volume.restrict (U_T ∪ (Ω ∩ coneSingular e)),
      (fun x : 𝔼 => U ((coordIso e).symm x)) x = (v.fst : 𝔼 → ℝ) x := by
    rw [ae_restrict_union_iff]
    constructor
    · exact hae_union
    · have hzero : volume.restrict (Ω ∩ coneSingular e) = 0 :=
        Measure.restrict_eq_zero.mpr hsing_null
      rw [hzero, ae_zero]
      exact eventually_bot
  have hae_reg : ∀ᵐ x ∂volume.restrict Ω,
      (fun x : 𝔼 => U ((coordIso e).symm x)) x = (v.fst : 𝔼 → ℝ) x := by
    have hst : (U_T ∪ (Ω ∩ coneSingular e)) =ᵐ[volume] Ω :=
      Filter.EventuallyEq.of_eq hdecomp.symm
    exact ae_restrict_of_ae_eq_of_ae_restrict hst hae_union_plus
  refine ⟨U, ⟨?_, ?_⟩, hU_diff⟩
  · have hae_reg' : (fun x : 𝔼 => U ((coordIso e).symm x)) =ᵐ[volume.restrict Ω]
        (v.fst : 𝔼 → ℝ) := hae_reg
    exact Filter.EventuallyEq.symm hae_reg'
  · exact (hU_diff.of_le hn)


lemma swarm_flatten_prepare [NeZero d] {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ} (hb : (β b).beta ≤ 1)
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {F : Lp ℝ 2 (volume.restrict Ω)}
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    {y : RealConeModel κ ι} (hyΩ : y ∈ (coordIso e) ⁻¹' Ω)
    (hyslit : y.cone b ∈ Complex.slitPlane) :
    ∃ r : ℝ, 0 < r ∧
      ∃ (F' : Lp ℝ 2 (volume.restrict
          (swarmPhi e β b e' '' Metric.ball (coordIso e y) r)))
        (v' : L2Pair volume
          (swarmPhi e β b e' '' Metric.ball (coordIso e y) r)),
        Metric.ball (coordIso e y) r ⊆ Ω ∧
        (∀ x ∈ Metric.ball (coordIso e y) r,
          ((coordIso e).symm x).cone b ∈ Complex.slitPlane) ∧
        IsOpen (swarmPhi e β b e' '' Metric.ball (coordIso e y) r) ∧
        (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution F' v' ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball (coordIso e y) r),
          F' (swarmPhi e β b e' x) = F x) ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball (coordIso e y) r),
          v'.fst (swarmPhi e β b e' x) = v.fst x) ∧
        MeasureTheory.Measure.QuasiMeasurePreserving (swarmPhi e β b e')
          (volume.restrict (Metric.ball (coordIso e y) r))
          (volume.restrict (swarmPhi e β b e' '' Metric.ball (coordIso e y) r)) ∧
        MeasureTheory.Measure.QuasiMeasurePreserving (swarmPsi e β b e')
          (volume.restrict (swarmPhi e β b e' '' Metric.ball (coordIso e y) r))
          (volume.restrict (Metric.ball (coordIso e y) r)) := by
  have hopen : IsOpen ((coordIso e) ⁻¹' Ω ∩ {z : RealConeModel κ ι | z.cone b ∈ Complex.slitPlane}) :=
    (hΩ.preimage (coordIso e).continuous).inter
      (Complex.isOpen_slitPlane.preimage (RealConeModel.continuous_cone b))
  have hmem : y ∈ (coordIso e) ⁻¹' Ω ∩ {z : RealConeModel κ ι | z.cone b ∈ Complex.slitPlane} :=
    ⟨hyΩ, hyslit⟩
  obtain ⟨r, hr, hballsub⟩ := Metric.isOpen_iff.mp hopen y hmem
  set O : Set 𝔼 := Metric.ball (coordIso e y) r with hOdef
  have hO : IsOpen O := Metric.isOpen_ball
  have hpreO : (coordIso e) ⁻¹' O = Metric.ball y r := by
    rw [hOdef]
    exact swarm_preimage_ball_coordIso e y r
  have hOΩ : O ⊆ Ω := by
    intro x hx
    have hx'm : (coordIso e).symm x ∈ Metric.ball y r := by
      have hxpre : (coordIso e).symm x ∈ (coordIso e) ⁻¹' O := by
        simp [LinearIsometryEquiv.symm_apply_apply, hx]
      rwa [hpreO] at hxpre
    have hsub := hballsub hx'm
    have h := hsub.1
    rwa [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply] at h
  have hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane := by
    intro x hx
    have hx'm : (coordIso e).symm x ∈ Metric.ball y r := by
      have hxpre : (coordIso e).symm x ∈ (coordIso e) ⁻¹' O := by
        simp [LinearIsometryEquiv.symm_apply_apply, hx]
      rwa [hpreO] at hxpre
    exact (hballsub hx'm).2
  let vO : L2Pair volume O := L2Pair.restrict hOΩ v
  let FO : Lp ℝ 2 (volume.restrict O) := restrictLp hOΩ F
  have hvO : (coneCoeff β e).IsWeakSolution FO vO := hv.restrict hOΩ
  obtain ⟨hO', hinj, F', v', hv', hF'ae, hv'ae, hFnorm, hvnorm⟩ :=
    flatten_transport (Ω := O) β b hb e e' hO hsO hvO (swarmPhi e β b e') (fun x => rfl)
  -- adjust a.e. equalities to global F and v
  have hFae : ∀ᵐ x ∂volume.restrict O, F' (swarmPhi e β b e' x) = F x := by
    filter_upwards [hF'ae, restrictLp_ae hOΩ F] with x h1 h2
    exact h1.trans h2
  have hvae : ∀ᵐ x ∂volume.restrict O, v'.fst (swarmPhi e β b e' x) = v.fst x := by
    filter_upwards [hv'ae, restrictLp_ae hOΩ v.fst] with x h1 h2
    exact h1.trans h2
  have hQΦ := swarm_quasiMeasurePreserving_swarmPhi (e := e) (β := β) (b := b)
    (e' := e') hb hO hsO hO'
  have hQΨ := swarm_quasiMeasurePreserving_swarmPsi (e := e) (β := β) (b := b)
    (e' := e') hb hO hsO hO'
  exact ⟨r, hr, F', v', by simpa [O] using hOΩ, by simpa [O] using hsO,
    by simpa [O] using hO', hv', hFae, hvae, by simpa [O] using hQΦ,
    by simpa [O] using hQΨ⟩

lemma swarm_flatRhs_smooth_on_image {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ} (hb : (β b).beta ≤ 1)
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : RealConeModel κ ι → ℝ}
    (hf : ContDiffOn ℝ ∞ f ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι))
    {O : Set 𝔼} (hOΩ : O ⊆ Ω)
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    ContDiffOn ℝ ∞ (swarmFlatRhs β b f)
      ((coordIso e') ⁻¹' (swarmPhi e β b e' '' O) ∩
        regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
  intro z hz
  rcases hz with ⟨hzO', hzreg'⟩
  rcases hzO' with ⟨xE, hxO, hxeq⟩
  set y0 : RealConeModel κ ι := (coordIso e).symm xE
  have hzflat : flatten β b y0 = z := by
    have := congrArg (coordIso e').symm hxeq
    simpa [swarm_coord_symm_swarmPhi, y0] using this
  have hy0Ω : y0 ∈ (coordIso e) ⁻¹' Ω := by
    rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
    exact hOΩ hxO
  have hslit : y0.cone b ∈ Complex.slitPlane := hsO xE hxO
  have hy0reg : y0 ∈ regularModel κ ι := by
    intro a
    by_cases ha : a = b
    · subst a
      exact Complex.slitPlane_ne_zero hslit
    · have hne : z.cone ⟨a, ha⟩ ≠ 0 := hzreg' ⟨a, ha⟩
      have hrewrite : y0.cone a = z.cone ⟨a, ha⟩ := by
        rw [← hzflat, flatten_cone]
      rw [hrewrite]
      exact hne
  have hη : swarmPlaneComplex (κ := κ) (ι := ι) b z ∈ Complex.slitPlane := by
    rw [← hzflat]
    exact (swarm_planeComplex_flatten_inv_conditions (κ := κ) (ι := ι) hb hslit).1
  have hflat_inv_at : ContDiffAt ℝ ∞ (swarmFlattenInv β b) z :=
    swarm_contDiffAt_flattenInv (κ := κ) (ι := ι) (β := β) (b := b) hη
  have hflatval : swarmFlattenInv β b z = y0 := by
    rw [← hzflat]
    exact swarm_flattenInv_flatten (β := β) (b := b) hb hslit
  have hopen : IsOpen ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι) :=
    (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel
  have hfat : ContDiffAt ℝ ∞ f (swarmFlattenInv β b z) := by
    rw [hflatval]
    exact hf.contDiffAt (hopen.mem_nhds ⟨hy0Ω, hy0reg⟩)
  have hcomp : ContDiffAt ℝ ∞ (fun z' => f (swarmFlattenInv β b z')) z :=
    hfat.comp z hflat_inv_at
  exact hcomp.contDiffWithinAt

/-! ### Coordinate and rotation helpers for the induction (added by m8). -/

lemma swarm_card_cone_ne {κ : Type} [Fintype κ] [DecidableEq κ] (b : κ) :
    Fintype.card {a : κ // a ≠ b} = Fintype.card κ - 1 := by
  classical
  rw [Fintype.card_subtype_compl (fun a => a = b)]
  simp

lemma swarm_flattenIndexEquiv {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d) :
    Nonempty (RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) := by
  classical
  have hecard := Fintype.card_congr e
  have hκ : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨b⟩
  have hsub : Fintype.card {a : κ // a ≠ b} = Fintype.card κ - 1 :=
    swarm_card_cone_ne b
  have hnew : Fintype.card (RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2)) = d := by
    simp only [RealConeIndex, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin] at hecard ⊢
    rw [hsub] at *
    simp only [Fintype.card_sum, Fintype.card_fin] at *
    omega
  exact ⟨Fintype.equivFinOfCardEq hnew⟩

lemma swarm_exp_neg_arg_mul (w : ℂ) :
    Complex.exp ((-Complex.arg w : ℝ) * Complex.I) * w = (‖w‖ : ℂ) := by
  have h : Complex.exp ((-Complex.arg w : ℝ) * Complex.I) *
      Complex.exp ((Complex.arg w : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hz : (-Complex.arg w : ℝ) * Complex.I + (Complex.arg w : ℝ) * Complex.I = 0 := by
      push_cast
      ring
    rw [hz, Complex.exp_zero]
  calc
    Complex.exp ((-Complex.arg w : ℝ) * Complex.I) * w =
        Complex.exp ((-Complex.arg w : ℝ) * Complex.I) *
          ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℝ) * Complex.I)) := by
      rw [Complex.norm_mul_exp_arg_mul_I]
    _ = (‖w‖ : ℂ) * (Complex.exp ((-Complex.arg w : ℝ) * Complex.I) *
          Complex.exp ((Complex.arg w : ℝ) * Complex.I)) := by ring
    _ = (‖w‖ : ℂ) := by rw [h, mul_one]

lemma swarm_coneRot_neg_arg_mem_slitPlane {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (b : κ) {y : RealConeModel κ ι}
    (hy : y.cone b ≠ 0) :
    (coneRot b (-Complex.arg (y.cone b)) y).cone b ∈ Complex.slitPlane := by
  rw [coneRot_apply, cone_coneRotₗ]
  simp only
  rw [swarm_exp_neg_arg_mul]
  exact Complex.ofReal_mem_slitPlane.mpr (norm_pos_iff.mpr hy)

lemma swarm_coordIso_symm_rotE {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ}
    (e : RealConeIndex κ ι ≃ Fin d) (a : κ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (coordIso e).symm (rotE e a t x) = coneRot a t ((coordIso e).symm x) := by
  simp [rotE_apply]

lemma swarm_coordIso_symm_rotE_symm {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ}
    (e : RealConeIndex κ ι ≃ Fin d) (a : κ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (coordIso e).symm ((rotE e a t).symm x) = coneRot a (-t) ((coordIso e).symm x) := by
  rw [rotE_symm]
  exact swarm_coordIso_symm_rotE e a (-t) x

lemma swarm_regularModel_coneRot {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {a : κ} (t : ℝ)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    coneRot a t y ∈ regularModel κ ι := by
  intro b
  by_cases h : b = a
  · subst b
    simp [coneRot_apply, hy a]
  · simp [coneRot_apply, h, hy b]

lemma swarm_regularModel_coneRot_iff {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (a : κ) (t : ℝ) (y : RealConeModel κ ι) :
    coneRot a t y ∈ regularModel κ ι ↔ y ∈ regularModel κ ι := by
  constructor
  · intro h
    have h' := swarm_regularModel_coneRot (a := a) (-t) h
    rw [coneRot_add, neg_add_cancel] at h'
    simpa [coneRot_apply, coneRotₗ_zero] using h'
  · exact swarm_regularModel_coneRot t

/-! ### Transport of right-hand sides and representatives by cone rotations. -/

def SwarmLocalHolder {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (α : ℝ)
    (f : RealConeModel κ ι → ℝ) : Prop :=
  ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
    ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α

lemma swarmLocalHolder_coneRot {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} {α : ℝ}
    {f : RealConeModel κ ι → ℝ} (hf : SwarmLocalHolder e (Ω := Ω) α f) (a : κ) (t : ℝ) :
    SwarmLocalHolder e (Ω := rotE e a t ⁻¹' Ω) α (fun y => f (coneRot (ι := ι) a t y)) := by
  intro y hy
  have hyΩ : coneRot (ι := ι) a t y ∈ coordIso e ⁻¹' Ω := by
    change coordIso e (coneRot (ι := ι) a t y) ∈ Ω
    have hy' : rotE e a t (coordIso e y) ∈ Ω := hy.1
    simpa [rotE_apply] using hy'
  have hyreg : coneRot (ι := ι) a t y ∈ regularModel κ ι :=
    (swarm_regularModel_coneRot_iff a t y).mpr hy.2
  obtain ⟨r, hr, H, hH⟩ := hf (coneRot (ι := ι) a t y) ⟨hyΩ, hyreg⟩
  refine ⟨r, hr, H, ?_⟩
  intro z hz z' hz'
  have hzmap : coneRot (ι := ι) a t z ∈ Metric.ball (coneRot (ι := ι) a t y) r := by
    rw [Metric.mem_ball, (coneRot (ι := ι) a t).dist_map]
    exact Metric.mem_ball.mp hz
  have hz'map : coneRot (ι := ι) a t z' ∈ Metric.ball (coneRot (ι := ι) a t y) r := by
    rw [Metric.mem_ball, (coneRot (ι := ι) a t).dist_map]
    exact Metric.mem_ball.mp hz'
  have h := hH (coneRot (ι := ι) a t z) hzmap (coneRot (ι := ι) a t z') hz'map
  have hnorm : ‖coneRot (ι := ι) a t z - coneRot (ι := ι) a t z'‖ = ‖z - z'‖ := by
    rw [← (coneRot (ι := ι) a t).map_sub, (coneRot (ι := ι) a t).norm_map]
  rw [hnorm] at h
  exact h

set_option maxHeartbeats 1000000 in
lemma swarmContDiffOn_coneRot {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {n : WithTop ℕ∞}
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} {f : RealConeModel κ ι → ℝ}
    (hf : ContDiffOn ℝ n f (coordIso e ⁻¹' Ω ∩ regularModel κ ι)) (a : κ) (t : ℝ) :
    ContDiffOn ℝ n (fun y => f (coneRot (ι := ι) a t y))
      (coordIso e ⁻¹' (rotE e a t ⁻¹' Ω) ∩ regularModel κ ι) := by
  have hmaps : Set.MapsTo (coneRot (ι := ι) a t)
      (coordIso e ⁻¹' (rotE e a t ⁻¹' Ω) ∩ regularModel κ ι)
      (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
    intro y hy
    have hyΩ : coneRot (ι := ι) a t y ∈ coordIso e ⁻¹' Ω := by
      change coordIso e (coneRot (ι := ι) a t y) ∈ Ω
      have hy' : rotE e a t (coordIso e y) ∈ Ω := hy.1
      simpa [rotE_apply] using hy'
    exact ⟨hyΩ, (swarm_regularModel_coneRot_iff a t y).mpr hy.2⟩
  have h := ContDiffOn.comp (n := n)
    (s := coordIso e ⁻¹' (rotE e a t ⁻¹' Ω) ∩ regularModel κ ι)
    (t := coordIso e ⁻¹' Ω ∩ regularModel κ ι)
    (g := f) (f := coneRot (ι := ι) a t) hf
    (show ContDiffOn ℝ n (coneRot (ι := ι) a t)
      (coordIso e ⁻¹' (rotE e a t ⁻¹' Ω) ∩ regularModel κ ι) from
      (LinearIsometryEquiv.contDiff (n := n) (coneRot (ι := ι) a t)).contDiffOn) hmaps
  simpa only [Function.comp_def] using h

lemma swarm_isoLp_ae_rotE {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d]
    (e : RealConeIndex κ ι ≃ Fin d) {a : κ} {t : ℝ} {Ω Ω' : Set 𝔼} (hΩ : IsOpen Ω)
    (hΩ' : rotE e a t ⁻¹' Ω = Ω') {f : RealConeModel κ ι → ℝ}
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x)) :
    (isoLp (rotE e a t) ℝ hΩ.measurableSet hΩ' F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω']
      fun x => f (coneRot (ι := ι) a t ((coordIso e).symm x)) := by
  have hmp := measurePreserving_restrict_preimage (rotE e a t) hΩ.measurableSet hΩ'
  have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hF
  filter_upwards [isoLp_ae (rotE e a t) hΩ.measurableSet hΩ' F, hcomp] with x hx1 hx2
  rw [hx1]
  simpa only [Function.comp_apply, swarm_coordIso_symm_rotE] using hx2

set_option maxHeartbeats 1000000 in
lemma swarm_isRep_coneRot_pullback {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d]
    (e : RealConeIndex κ ι ≃ Fin d) {a : κ} {t : ℝ} {Ω Ω' : Set 𝔼}
    (hΩ : IsOpen Ω) (hΩ' : rotE e a t ⁻¹' Ω = Ω')
    {v : L2Pair volume Ω} {U' : RealConeModel κ ι → ℝ}
    (hU' : IsRep e (isoPair (rotE e a t) hΩ.measurableSet hΩ' v) U') :
    IsRep e v (fun y => U' (coneRot (ι := ι) a (-t) y)) := by
  let L := rotE e a t
  have hΩ'open : IsOpen Ω' := by
    rw [← hΩ']
    exact hΩ.preimage L.continuous
  have hmaps : Set.MapsTo (coneRot (ι := ι) a (-t))
      (coordIso e ⁻¹' Ω ∩ regularModel κ ι)
      (coordIso e ⁻¹' Ω' ∩ regularModel κ ι) := by
    intro y hy
    have hcoord : coordIso e (coneRot (ι := ι) a (-t) y) = L.symm (coordIso e y) := by
      have h := congrArg (coordIso e)
        (swarm_coordIso_symm_rotE_symm e a t (coordIso e y))
      simpa [L] using h.symm
    have hyΩ : coneRot (ι := ι) a (-t) y ∈ coordIso e ⁻¹' Ω' := by
      change coordIso e (coneRot (ι := ι) a (-t) y) ∈ Ω'
      rw [hcoord, ← hΩ']
      change L (L.symm (coordIso e y)) ∈ Ω
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hy.1
    exact ⟨hyΩ, (swarm_regularModel_coneRot_iff a (-t) y).mpr hy.2⟩
  have hcont := ContDiffOn.comp (n := 2)
    (s := coordIso e ⁻¹' Ω ∩ regularModel κ ι)
    (t := coordIso e ⁻¹' Ω' ∩ regularModel κ ι)
    (g := U') (f := coneRot (ι := ι) a (-t)) hU'.contDiffOn
    (show ContDiffOn ℝ 2 (coneRot (ι := ι) a (-t))
      (coordIso e ⁻¹' Ω ∩ regularModel κ ι) from
      (LinearIsometryEquiv.contDiff (n := 2) (coneRot (ι := ι) a (-t))).contDiffOn) hmaps
  have hpre : L.symm ⁻¹' Ω' = Ω := by
    ext x
    change L.symm x ∈ Ω' ↔ x ∈ Ω
    rw [← hΩ']
    change L (L.symm x) ∈ Ω ↔ x ∈ Ω
    simp
  have hmp : MeasurePreserving L.symm (volume.restrict Ω) (volume.restrict Ω') :=
    measurePreserving_restrict_preimage L.symm hΩ'open.measurableSet hpre
  have hUae := hmp.quasiMeasurePreserving.ae_eq_comp hU'.ae_eq
  have hvae := hmp.quasiMeasurePreserving.ae_eq_comp
    (isoLp_ae L hΩ.measurableSet hΩ' v.fst)
  refine ⟨?_, by simpa only [Function.comp_def] using hcont⟩
  filter_upwards [hUae, hvae] with x hxU hxv
  have hxv' : (isoLp L ℝ hΩ.measurableSet hΩ' v.fst : 𝔼 → ℝ) (L.symm x) = v.fst x := by
    simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using hxv
  calc
    v.fst x = (isoLp L ℝ hΩ.measurableSet hΩ' v.fst : 𝔼 → ℝ) (L.symm x) := hxv'.symm
    _ = U' ((coordIso e).symm (L.symm x)) := hxU
    _ = U' (coneRot (ι := ι) a (-t) ((coordIso e).symm x)) := by
      rw [show (coordIso e).symm (L.symm x) = coneRot (ι := ι) a (-t) ((coordIso e).symm x) by
        simpa [L] using swarm_coordIso_symm_rotE_symm e a t x]

set_option maxHeartbeats 1000000 in
lemma swarm_isRep_coneRot_pullback_general {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d] {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (e : RealConeIndex κ ι ≃ Fin d) {a : κ} {t : ℝ} {Ω Ω' : Set 𝔼}
    (hΩ : IsOpen Ω) (hΩ' : rotE e a t ⁻¹' Ω = Ω')
    {v : L2Pair volume Ω} {v' : L2Pair volume Ω'}
    (hv'ae : ∀ᵐ x ∂volume.restrict Ω', v'.fst x = v.fst (rotE e a t x))
    {U' : RealConeModel κ ι → ℝ} (hU' : IsRep e v' U')
    (hU'reg : ContDiffOn ℝ n U' (coordIso e ⁻¹' Ω' ∩ regularModel κ ι)) :
    IsRep e v (fun y => U' (coneRot (ι := ι) a (-t) y)) ∧
      ContDiffOn ℝ n (fun y => U' (coneRot (ι := ι) a (-t) y))
        (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
  let L := rotE e a t
  have hΩ'open : IsOpen Ω' := by
    rw [← hΩ']
    exact hΩ.preimage L.continuous
  have hmaps : Set.MapsTo (coneRot (ι := ι) a (-t))
      (coordIso e ⁻¹' Ω ∩ regularModel κ ι)
      (coordIso e ⁻¹' Ω' ∩ regularModel κ ι) := by
    intro y hy
    have hcoord : coordIso e (coneRot (ι := ι) a (-t) y) = L.symm (coordIso e y) := by
      have h := congrArg (coordIso e)
        (swarm_coordIso_symm_rotE_symm e a t (coordIso e y))
      simpa [L] using h.symm
    have hyΩ : coneRot (ι := ι) a (-t) y ∈ coordIso e ⁻¹' Ω' := by
      change coordIso e (coneRot (ι := ι) a (-t) y) ∈ Ω'
      rw [hcoord, ← hΩ']
      change L (L.symm (coordIso e y)) ∈ Ω
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hy.1
    exact ⟨hyΩ, (swarm_regularModel_coneRot_iff a (-t) y).mpr hy.2⟩
  have hcont := ContDiffOn.comp (n := n)
    (s := coordIso e ⁻¹' Ω ∩ regularModel κ ι)
    (t := coordIso e ⁻¹' Ω' ∩ regularModel κ ι)
    (g := U') (f := coneRot (ι := ι) a (-t)) hU'reg
    (show ContDiffOn ℝ n (coneRot (ι := ι) a (-t))
      (coordIso e ⁻¹' Ω ∩ regularModel κ ι) from
      (LinearIsometryEquiv.contDiff (n := n) (coneRot (ι := ι) a (-t))).contDiffOn) hmaps
  have hcont' : ContDiffOn ℝ n (fun y => U' (coneRot (ι := ι) a (-t) y))
      (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
    simpa only [Function.comp_def] using hcont
  have hpre : L.symm ⁻¹' Ω' = Ω := by
    ext x
    change L.symm x ∈ Ω' ↔ x ∈ Ω
    rw [← hΩ']
    change L (L.symm x) ∈ Ω ↔ x ∈ Ω
    simp
  have hmp : MeasurePreserving L.symm (volume.restrict Ω) (volume.restrict Ω') :=
    measurePreserving_restrict_preimage L.symm hΩ'open.measurableSet hpre
  have hUae := hmp.quasiMeasurePreserving.ae_eq_comp hU'.ae_eq
  have hvae := hmp.quasiMeasurePreserving.ae_eq_comp hv'ae
  refine ⟨⟨?_, hcont'.of_le hn⟩, hcont'⟩
  filter_upwards [hUae, hvae] with x hxU hxv
  have hxv' : v'.fst (L.symm x) = v.fst x := by
    simp only [Function.comp_apply] at hxv
    change v'.fst (L.symm x) = v.fst (L (L.symm x)) at hxv
    rwa [LinearIsometryEquiv.apply_symm_apply] at hxv
  calc
    v.fst x = v'.fst (L.symm x) := hxv'.symm
    _ = U' ((coordIso e).symm (L.symm x)) := hxU
    _ = U' (coneRot (ι := ι) a (-t) ((coordIso e).symm x)) := by
      rw [show (coordIso e).symm (L.symm x) =
        coneRot (ι := ι) a (-t) ((coordIso e).symm x) by
          simpa [L] using swarm_coordIso_symm_rotE_symm e a t x]

/-! ### Right-hand-side classes for the joint `C²`/`C³` induction. -/

lemma swarmLocalHolder_of_contDiff {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ}
    (hf : ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι)) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ SwarmLocalHolder e (Ω := Ω) α f := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro y hy
  have hopen : IsOpen (coordIso e ⁻¹' Ω ∩ regularModel κ ι) :=
    (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel
  have hfat : ContDiffAt ℝ 1 f y :=
    (hf.contDiffAt (hopen.mem_nhds hy)).of_le (by simp)
  obtain ⟨K, t, ht, hLip⟩ := hfat.exists_lipschitzOnWith
  obtain ⟨rK, hrK, hball_t⟩ := Metric.mem_nhds_iff.mp ht
  let r := min (rK / 2) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrK' : r ≤ rK := by
    dsimp [r]
    linarith [min_le_left (rK / 2) (1 / 2)]
  refine ⟨r, hr, (K : ℝ), ?_⟩
  intro z hz z' hz'
  have hzt : z ∈ t := hball_t (Metric.ball_subset_ball hrK' hz)
  have hz't : z' ∈ t := hball_t (Metric.ball_subset_ball hrK' hz')
  have hdist : ‖z - z'‖ ≤ 1 := by
    rw [← dist_eq_norm]
    calc
      dist z z' ≤ dist z y + dist y z' := dist_triangle _ _ _
      _ = dist z y + dist z' y := by rw [dist_comm y z']
      _ ≤ r + r := add_le_add (Metric.mem_ball.mp hz).le (Metric.mem_ball.mp hz').le
      _ ≤ 1 := by dsimp [r]; linarith [min_le_right (rK / 2) (1 / 2)]
  have hpow : ‖z - z'‖ ≤ ‖z - z'‖ ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge' (x := ‖z - z'‖) (y := (1 : ℝ))
      (z := (1 / 2 : ℝ)) (norm_nonneg _) hdist (by norm_num) (by norm_num)
    simpa only [Real.rpow_one] using h
  calc
    |f z - f z'| = ‖f z - f z'‖ := (Real.norm_eq_abs _).symm
    _ ≤ (K : ℝ) * ‖z - z'‖ := hLip.norm_sub_le hzt hz't
    _ ≤ (K : ℝ) * ‖z - z'‖ ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow K.coe_nonneg

def SwarmRhsClass {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (n : WithTop ℕ∞)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (f : RealConeModel κ ι → ℝ) : Prop :=
  (n = 2 ∧ ∃ α : ℝ, 0 < α ∧ α < 1 ∧ SwarmLocalHolder e (Ω := Ω) α f) ∨
    (n = 3 ∧ ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι))

lemma swarmRhsClass_rotate {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {n : WithTop ℕ∞}
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} {f : RealConeModel κ ι → ℝ}
    (hf : SwarmRhsClass n e (Ω := Ω) f) (a : κ) (t : ℝ) :
    SwarmRhsClass n e (Ω := rotE e a t ⁻¹' Ω) (fun y => f (coneRot (ι := ι) a t y)) := by
  rcases hf with ⟨rfl, α, hα0, hα1, hf⟩ | ⟨rfl, hf⟩
  · exact Or.inl ⟨rfl, α, hα0, hα1, swarmLocalHolder_coneRot e hf a t⟩
  · exact Or.inr ⟨rfl, swarmContDiffOn_coneRot e hf a t⟩

lemma swarmRhsClass_flatten {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {n : WithTop ℕ∞}
    (e : RealConeIndex κ ι ≃ Fin d) {Ω O : Set 𝔼} (hΩ : IsOpen Ω)
    (hOΩ : O ⊆ Ω) {β : κ → ConeAngle} {b : κ} (hb : (β b).beta ≤ 1)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {f : RealConeModel κ ι → ℝ} (hf : SwarmRhsClass n e (Ω := Ω) f) :
    SwarmRhsClass n e'
      (Ω := swarmPhi e β b e' '' O) (swarmFlatRhs β b f) := by
  rcases hf with ⟨rfl, α, hα0, hα1, hf⟩ | ⟨rfl, hf⟩
  · exact Or.inl ⟨rfl, α, hα0, hα1,
      swarm_flatRhs_holder_on_image (e := e) hb hOΩ hsO hα0 hf⟩
  · exact Or.inr ⟨rfl, swarm_flatRhs_smooth_on_image (e := e) hb hΩ hf hOΩ hsO⟩

/-! ### One inductive local chart. -/

def SwarmRepStatement {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d] (n : WithTop ℕ∞) : Prop :=
  ∀ (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ} (hf : SwarmRhsClass n e (Ω := Ω) f)
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v),
    ∃ U, IsRep e v U ∧ ContDiffOn ℝ n U (coordIso e ⁻¹' Ω ∩ regularModel κ ι)

set_option maxHeartbeats 2000000 in
lemma swarm_local_rep_step {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d] [Nonempty κ] {n : WithTop ℕ∞}
    (hn : 2 ≤ n)
    (IH : ∀ {κ' ι' : Type} [Fintype κ'] [Fintype ι'] [DecidableEq κ'] [DecidableEq ι'],
      Fintype.card κ' < Fintype.card κ → SwarmRepStatement (d := d) n (κ := κ') (ι := ι'))
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ} (hfclass : SwarmRhsClass n e (Ω := Ω) f)
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) :
    ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι,
      ∃ r : ℝ, ∃ (_ : 0 < r), ∃ U : RealConeModel κ ι → ℝ,
        Metric.ball y r ⊆ coordIso e ⁻¹' Ω ∧
        ContDiffOn ℝ n U (Metric.ball y r ∩ regularModel κ ι) ∧
        (fun x : 𝔼 => U ((coordIso e).symm x)) =ᵐ[volume.restrict
          (Metric.ball (coordIso e y) r)] v.fst := by
  intro y hy
  let b : κ := Classical.choice (inferInstance : Nonempty κ)
  let t : ℝ := Complex.arg (y.cone b)
  let L := rotE e b t
  let Ω' : Set 𝔼 := L ⁻¹' Ω
  let y' : RealConeModel κ ι := coneRot (ι := ι) b (-t) y
  let f' : RealConeModel κ ι → ℝ := fun z => f (coneRot (ι := ι) b t z)
  let F' : Lp ℝ 2 (volume.restrict Ω') := isoLp L ℝ hΩ.measurableSet rfl F
  let v' : L2Pair volume Ω' := isoPair L hΩ.measurableSet rfl v
  have hΩ'open : IsOpen Ω' := hΩ.preimage L.continuous
  have hcoord : coordIso e y' = L.symm (coordIso e y) := by
    have h := congrArg (coordIso e)
      (swarm_coordIso_symm_rotE_symm e b t (coordIso e y))
    simpa [y', L] using h.symm
  have hy'Ω : y' ∈ coordIso e ⁻¹' Ω' := by
    change coordIso e y' ∈ L ⁻¹' Ω
    rw [hcoord]
    change L (L.symm (coordIso e y)) ∈ Ω
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hy.1
  have hy'reg : y' ∈ regularModel κ ι :=
    (swarm_regularModel_coneRot_iff b (-t) y).mpr hy.2
  have hyslit : y'.cone b ∈ Complex.slitPlane := by
    dsimp [y', t]
    exact swarm_coneRot_neg_arg_mem_slitPlane b (hy.2 b)
  have hv' : (coneCoeff β e).IsWeakSolution F' v' := by
    simpa [F', v', L, Ω'] using
      (cone_isWeakSolution_rot β e b t hΩ.measurableSet rfl hv)
  have hF' : (F' : 𝔼 → ℝ) =ᵐ[volume.restrict Ω']
      fun x => f' ((coordIso e).symm x) := by
    simpa [F', f', L, Ω'] using
      (swarm_isoLp_ae_rotE (a := b) (t := t) e hΩ (rfl : rotE e b t ⁻¹' Ω = Ω') hF)
  have hf'class : SwarmRhsClass n e (Ω := Ω') f' := by
    simpa [f', L, Ω'] using swarmRhsClass_rotate (n := n) e hfclass b t
  let e' := Classical.choice (swarm_flattenIndexEquiv b e)
  obtain ⟨r, hr, Fflat, vflat, hBsub, hsB, himageOpen, hvflat, hFflat_ae,
    hvflat_ae, hQΦ, hQΨ⟩ :=
    swarm_flatten_prepare (e := e) (e' := e') (β := β) (b := b) (hβ b).le
      hΩ'open hv' hy'Ω hyslit
  let B : Set 𝔼 := Metric.ball (coordIso e y') r
  change B ⊆ Ω' at hBsub
  change ∀ x ∈ B, ((coordIso e).symm x).cone b ∈ Complex.slitPlane at hsB
  change IsOpen (swarmPhi e β b e' '' B) at himageOpen
  have hFflat : (Fflat : 𝔼 → ℝ) =ᵐ[volume.restrict (swarmPhi e β b e' '' B)]
      fun z => swarmFlatRhs β b f' ((coordIso e').symm z) := by
    exact swarm_flatRhs_ae (e := e) (e' := e') (β := β) (b := b) (hβ b).le
      hΩ'open hF' Metric.isOpen_ball himageOpen hBsub hsB hFflat_ae
  have hfflatclass : SwarmRhsClass n e'
      (Ω := swarmPhi e β b e' '' B) (swarmFlatRhs β b f') :=
    swarmRhsClass_flatten e hΩ'open hBsub (hβ b).le e' hsB hf'class
  have hcardlt : Fintype.card {a : κ // a ≠ b} < Fintype.card κ := by
    rw [swarm_card_cone_ne]
    have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr inferInstance
    omega
  obtain ⟨Uflat, hUflat, hUflatreg⟩ :=
    (IH (κ' := {a : κ // a ≠ b}) (ι' := ι ⊕ Fin 2) hcardlt)
      (fun a => β a.1) (fun a => hβ a.1) e' himageOpen hfflatclass hFflat hvflat
  let vB : L2Pair volume B := L2Pair.restrict hBsub v'
  have hvflat_aeB : ∀ᵐ x ∂volume.restrict B,
      vflat.fst (swarmPhi e β b e' x) = vB.fst x := by
    filter_upwards [hvflat_ae, restrictLp_ae hBsub v'.fst] with x hx1 hx2
    exact hx1.trans hx2.symm
  obtain ⟨hcompReg, hcompAe⟩ :=
    swarm_local_pullback (e := e) (e' := e') (β := β) (b := b)
      Metric.isOpen_ball himageOpen hsB hvflat_aeB hUflat hUflatreg hQΦ
  have hUcomp : IsRep e vB (fun z => Uflat (flatten β b z)) :=
    ⟨hcompAe.symm, hcompReg.of_le hn⟩
  let Ω'' : Set 𝔼 := Metric.ball (coordIso e y) r
  have hcenter : L (coordIso e y') = coordIso e y := by
    rw [hcoord, LinearIsometryEquiv.apply_symm_apply]
  have himageBall : L '' B = Ω'' := by
    dsimp [B, Ω'']
    rw [L.image_ball, hcenter]
  have hΩ''pre : L ⁻¹' Ω'' = B := by
    dsimp [B, Ω'']
    rw [L.preimage_ball, ← hcoord]
  have hΩ''sub : Ω'' ⊆ Ω := by
    rw [← himageBall]
    rintro z ⟨x, hx, rfl⟩
    exact hBsub hx
  have hΩ''open : IsOpen Ω'' := Metric.isOpen_ball
  let v'' : L2Pair volume Ω'' := L2Pair.restrict hΩ''sub v
  have hglobal : ∀ᵐ x ∂volume.restrict Ω', v'.fst x = v.fst (L x) := by
    filter_upwards [isoLp_ae L hΩ.measurableSet (rfl : L ⁻¹' Ω = Ω') v.fst] with x hx
    simpa [v'] using hx
  have hmp : MeasurePreserving L (volume.restrict B) (volume.restrict Ω'') :=
    measurePreserving_restrict_preimage L hΩ''open.measurableSet hΩ''pre
  have himageAe := hmp.quasiMeasurePreserving.ae_eq_comp (restrictLp_ae hΩ''sub v.fst)
  have hv''ae : ∀ᵐ x ∂volume.restrict B, vB.fst x = v''.fst (L x) := by
    filter_upwards [restrictLp_ae hBsub v'.fst,
      ae_restrict_of_ae_restrict_of_subset hBsub hglobal, himageAe] with x hxB hxG hxI
    exact hxB.trans (hxG.trans hxI.symm)
  obtain ⟨hrep, hrepReg⟩ :=
    swarm_isRep_coneRot_pullback_general (a := b) (t := t) (n := n) hn e
      hΩ''open hΩ''pre hv''ae hUcomp hcompReg
  refine ⟨r, hr, fun z => Uflat (flatten β b (coneRot (ι := ι) b (-t) z)), ?_, ?_, ?_⟩
  · rw [← swarm_preimage_ball_coordIso e y r]
    exact Set.preimage_mono hΩ''sub
  · simpa only [Ω'', swarm_preimage_ball_coordIso] using hrepReg
  · change ∀ᵐ x ∂volume.restrict Ω'',
      Uflat (flatten β b (coneRot (ι := ι) b (-t) ((coordIso e).symm x))) = v.fst x
    filter_upwards [hrep.ae_eq, restrictLp_ae hΩ''sub v.fst] with x hxU hxv
    exact hxU.symm.trans hxv

set_option maxHeartbeats 2000000 in
theorem swarm_exists_rep_of_class {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d] {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hd : 2 ≤ d) : SwarmRepStatement (d := d) n (κ := κ) (ι := ι) := by
  induction hcard : Fintype.card κ using Nat.strong_induction_on generalizing κ ι with
  | h m ih =>
    unfold SwarmRepStatement
    intro β hβ e Ω hΩ f hfclass F hF v hv
    cases isEmpty_or_nonempty κ with
    | inl hκ =>
      letI := hκ
      rcases hfclass with ⟨rfl, α, hα0, hα1, hf⟩ | ⟨rfl, hf⟩
      · obtain ⟨U, hU⟩ := exists_isRep_empty hd β hβ e hΩ hα0 hα1 hf hF hv
        exact ⟨U, hU, hU.contDiffOn⟩
      · obtain ⟨α, hα0, hα1, hfholder⟩ := swarmLocalHolder_of_contDiff e hΩ hf
        obtain ⟨U, hU⟩ := exists_isRep_empty hd β hβ e hΩ hα0 hα1 hfholder hF hv
        have hU3 := IsRep.contDiffOn_three_empty hd β hβ e hΩ hf hF hv hU
        exact ⟨U, hU, hU3⟩
    | inr hκ =>
      letI := hκ
      have IH : ∀ {κ' ι' : Type} [Fintype κ'] [Fintype ι']
          [DecidableEq κ'] [DecidableEq ι'],
          Fintype.card κ' < Fintype.card κ →
            SwarmRepStatement (d := d) n (κ := κ') (ι := ι') := by
        intro κ' ι' instκ' instι' instDκ' instDι' hlt
        exact ih (Fintype.card κ') (by rwa [← hcard]) (κ := κ') (ι := ι') rfl
      have hlocal := swarm_local_rep_step (n := n) hn IH β hβ e hΩ hfclass hF hv
      obtain ⟨U, hU, hUreg⟩ := swarm_glue_local hΩ hn (fun y => hlocal y.1 y.2)
      exact ⟨U, hU, hUreg⟩

/-! ### Exact-statement exports for `Regularity.lean`. -/

theorem swarm_exists_isRep [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : RealConeModel κ ι → ℝ}
    (hf : ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α)
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) :
    ∃ U, IsRep e v U := by
  have hclass : SwarmRhsClass 2 e (Ω := Ω) f :=
    Or.inl ⟨rfl, α, hα0, hα1, hf⟩
  obtain ⟨U, hU, -⟩ := swarm_exists_rep_of_class (n := 2) (by norm_num) hd
    β hβ e hΩ hclass hF hv
  exact ⟨U, hU⟩

theorem swarm_IsRep_contDiffOn_three [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : RealConeModel κ ι → ℝ}
    (hf : ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι))
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    ContDiffOn ℝ 3 U (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
  have hclass : SwarmRhsClass 3 e (Ω := Ω) f := Or.inr ⟨rfl, hf⟩
  obtain ⟨V, hV, hV3⟩ := swarm_exists_rep_of_class (n := 3) (by norm_num) hd
    β hβ e hΩ hclass hF hv
  exact hV3.congr (fun y hy => swarm_IsRep_eqOn hΩ hU hV y hy)


theorem exists_isRep [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {f : RealConeModel κ ι → ℝ}
    (hf : ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α)
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) : ∃ U, IsRep e v U :=
  swarm_exists_isRep hd β hβ e hΩ hα0 hα1 hf hF hv

theorem IsRep.contDiffOn_three [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ} (hf : ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι))
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    ContDiffOn ℝ 3 U (coordIso e ⁻¹' Ω ∩ regularModel κ ι) :=
  swarm_IsRep_contDiffOn_three hd β hβ e hΩ hf hF hv hU

end ConicalKahler.Sobolev
