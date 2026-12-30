module

public import ConicalKahler.Real.Normalisation
public import ConicalKahler.Real.D2Linear

@[expose] public section

/-!
# Product Laplacian normalisation in the paper's real coordinates

Fresh-member development.  The main theorem identifies the Laplace--Beltrami operator of a
product cone model with one half of `paperLaplacian`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Topology ContDiff Real
open Filter Set

namespace ConicalKahler.M8ProductNormalization

open ConicalKahler

variable {N : ℕ}

/-- The complex point associated with a lifted polar point of the real model attached to `θ`. -/
noncomputable def polarToComplex (θ : ConeWeights N)
    (c : PolarPoint θ.ConeIdx (Fin 2 × θ.SmoothIdx)) : E N :=
  WithLp.toLp 2 fun j =>
    match h : θ.angle j with
    | some β => realConeChart β.beta⁻¹
        (polarMap (c (.r ⟨j, by simp [h]⟩), c (.θ ⟨j, by simp [h]⟩)))
    | none => (⟨c (.s (0, ⟨j, by simp [h]⟩)), c (.s (1, ⟨j, by simp [h]⟩))⟩ : ℂ)

@[simp] theorem polarToComplex_apply_cone (θ : ConeWeights N)
    (c : PolarPoint θ.ConeIdx (Fin 2 × θ.SmoothIdx)) (a : θ.ConeIdx) :
    polarToComplex θ c a.1 = realConeChart (θ.coneAngleOf a).beta⁻¹
      (polarMap (c (.r a), c (.θ a))) := by
  unfold polarToComplex
  simp only
  split
  case h_1 β heq =>
    have hβ : β = θ.coneAngleOf a :=
      Option.some.inj (heq.symm.trans (θ.angle_coneIdx a))
    subst β
    rfl
  case h_2 heq =>
    have ha := a.2
    simp [heq] at ha

@[simp] theorem polarToComplex_apply_smooth (θ : ConeWeights N)
    (c : PolarPoint θ.ConeIdx (Fin 2 × θ.SmoothIdx)) (j : θ.SmoothIdx) :
    polarToComplex θ c j.1 = (⟨c (.s (0, j)), c (.s (1, j))⟩ : ℂ) := by
  unfold polarToComplex
  simp only
  split
  case h_1 β heq =>
    have hj := j.2
    simp [heq] at hj
  case h_2 heq =>
    rfl

/-- `polarToComplex` is a right inverse of the real chart. -/
@[simp] theorem realChart_polarToComplex (θ : ConeWeights N)
    (c : PolarPoint θ.ConeIdx (Fin 2 × θ.SmoothIdx)) :
    θ.realChart (polarToComplex θ c) = c.toModel := by
  refine RealConeModel.ext_cone_eucl (fun a => ?_) (fun ij => ?_)
  · rw [ConeWeights.realChart_cone, polarToComplex_apply_cone, PolarPoint.cone_toModel]
    exact realConeChart_realConeChart_inv (θ.coneAngleOf a).pos _
  · rcases ij with ⟨i, j⟩
    rw [ConeWeights.realChart_eucl, polarToComplex_apply_smooth]
    fin_cases i <;> simp

/-- On a regular polar point, a cone coordinate is the expected complex polar coordinate. -/
theorem polarToComplex_apply_cone_eq_polar (θ : ConeWeights N)
    (c : PolarPoint θ.ConeIdx (Fin 2 × θ.SmoothIdx)) (a : θ.ConeIdx)
    (ha : 0 < c (.r a)) :
    polarToComplex θ c a.1 = polarMap (c (.r a) ^ (θ.coneAngleOf a).beta⁻¹, c (.θ a)) := by
  rw [polarToComplex_apply_cone]
  apply (realConeChartHomeomorph (θ.coneAngleOf a).pos).injective
  change realConeChart (θ.coneAngleOf a).beta
      (realConeChart (θ.coneAngleOf a).beta⁻¹ (polarMap (c (.r a), c (.θ a)))) =
    realConeChart (θ.coneAngleOf a).beta
      (polarMap (c (.r a) ^ (θ.coneAngleOf a).beta⁻¹, c (.θ a)))
  rw [realConeChart_realConeChart_inv (θ.coneAngleOf a).pos,
    realConeChart_polarMap (θ.coneAngleOf a).pos.ne' ha]

/-- The real chart of a radial complex coordinate curve is the corresponding polar curve. -/
theorem realChart_coordSlice_cone_radius (θ : ConeWeights N) (a : θ.ConeIdx) (z : E N)
    (c : PolarPoint θ.ConeIdx (Fin 2 × θ.SmoothIdx)) (hz : θ.realChart z = c.toModel)
    {s : ℝ} (hs : 0 < s) :
    θ.realChart (coordSlice a.1 z
      (polarMap (s ^ (θ.coneAngleOf a).beta⁻¹, c (.θ a)))) =
      PolarPoint.toModel (Function.update c (.r a) s) := by
  refine RealConeModel.ext_cone_eucl (fun b => ?_) (fun ij => ?_)
  · by_cases hba : b = a
    · subst b
      rw [ConeWeights.realChart_cone, coordSlice_apply_self,
        realConeChart_polarMap (θ.coneAngleOf a).pos.ne' hs]
      simp
    · have hb : b.1 ≠ a.1 := fun h => hba (Subtype.ext h)
      have hbz := congrArg (fun w : θ.RealModel => w.cone b) hz
      simp only [ConeWeights.realChart_cone, PolarPoint.cone_toModel] at hbz
      rw [ConeWeights.realChart_cone, coordSlice_apply_of_ne _ _ _ hb]
      simpa [hba] using hbz
  · have hij : ij.2.1 ≠ a.1 := by
      intro h
      have hs := θ.angle_smoothIdx ij.2
      rw [h, θ.angle_coneIdx a] at hs
      cases hs
    have hiz := congrArg (fun w : θ.RealModel => w.eucl ij) hz
    simp only [ConeWeights.realChart_eucl, PolarPoint.eucl_toModel] at hiz
    rw [ConeWeights.realChart_eucl, coordSlice_apply_of_ne _ _ _ hij]
    simpa using hiz

/-- The real chart of an angular complex coordinate curve is the corresponding polar curve. -/
theorem realChart_coordSlice_cone_angle (θ : ConeWeights N) (a : θ.ConeIdx) (z : E N)
    (c : PolarPoint θ.ConeIdx (Fin 2 × θ.SmoothIdx)) (hz : θ.realChart z = c.toModel)
    (ha : 0 < c (.r a)) (t : ℝ) :
    θ.realChart (coordSlice a.1 z
      (polarMap (c (.r a) ^ (θ.coneAngleOf a).beta⁻¹, t))) =
      PolarPoint.toModel (Function.update c (.θ a) t) := by
  refine RealConeModel.ext_cone_eucl (fun b => ?_) (fun ij => ?_)
  · by_cases hba : b = a
    · subst b
      rw [ConeWeights.realChart_cone, coordSlice_apply_self,
        realConeChart_polarMap (θ.coneAngleOf a).pos.ne' ha]
      simp
    · have hb : b.1 ≠ a.1 := fun h => hba (Subtype.ext h)
      have hbz := congrArg (fun w : θ.RealModel => w.cone b) hz
      simp only [ConeWeights.realChart_cone, PolarPoint.cone_toModel] at hbz
      rw [ConeWeights.realChart_cone, coordSlice_apply_of_ne _ _ _ hb]
      simpa [hba] using hbz
  · have hij : ij.2.1 ≠ a.1 := by
      intro h
      have hs := θ.angle_smoothIdx ij.2
      rw [h, θ.angle_coneIdx a] at hs
      cases hs
    have hiz := congrArg (fun w : θ.RealModel => w.eucl ij) hz
    simp only [ConeWeights.realChart_eucl, PolarPoint.eucl_toModel] at hiz
    rw [ConeWeights.realChart_eucl, coordSlice_apply_of_ne _ _ _ hij]
    simpa using hiz

/-- The real chart of the real part curve in a smooth complex coordinate. -/
theorem realChart_coordSlice_smooth_re (θ : ConeWeights N) (j : θ.SmoothIdx) (z : E N)
    (c : PolarPoint θ.ConeIdx (Fin 2 × θ.SmoothIdx)) (hz : θ.realChart z = c.toModel)
    (t : ℝ) :
    θ.realChart (coordSlice j.1 z (⟨t, (z j.1).im⟩ : ℂ)) =
      PolarPoint.toModel (Function.update c (.s (0, j)) t) := by
  refine RealConeModel.ext_cone_eucl (fun b => ?_) (fun ij => ?_)
  · have hb : b.1 ≠ j.1 := by
      intro h
      have hs := θ.angle_coneIdx b
      rw [h, θ.angle_smoothIdx j] at hs
      cases hs
    have hbz := congrArg (fun w : θ.RealModel => w.cone b) hz
    simp only [ConeWeights.realChart_cone, PolarPoint.cone_toModel] at hbz
    rw [ConeWeights.realChart_cone, coordSlice_apply_of_ne _ _ _ hb]
    simpa using hbz
  · rcases ij with ⟨i, k⟩
    by_cases hkj : k = j
    · subst k
      fin_cases i
      · rw [ConeWeights.realChart_eucl, coordSlice_apply_self]
        simp
      · have hiz := congrArg (fun w : θ.RealModel => w.eucl (1, j)) hz
        simp only [ConeWeights.realChart_eucl, PolarPoint.eucl_toModel] at hiz
        rw [ConeWeights.realChart_eucl, coordSlice_apply_self]
        simpa using hiz
    · have hk : k.1 ≠ j.1 := fun h => hkj (Subtype.ext h)
      have hiz := congrArg (fun w : θ.RealModel => w.eucl (i, k)) hz
      simp only [ConeWeights.realChart_eucl, PolarPoint.eucl_toModel] at hiz
      rw [ConeWeights.realChart_eucl, coordSlice_apply_of_ne _ _ _ hk]
      simpa [hkj] using hiz

/-- The real chart of the imaginary part curve in a smooth complex coordinate. -/
theorem realChart_coordSlice_smooth_im (θ : ConeWeights N) (j : θ.SmoothIdx) (z : E N)
    (c : PolarPoint θ.ConeIdx (Fin 2 × θ.SmoothIdx)) (hz : θ.realChart z = c.toModel)
    (t : ℝ) :
    θ.realChart (coordSlice j.1 z (⟨(z j.1).re, t⟩ : ℂ)) =
      PolarPoint.toModel (Function.update c (.s (1, j)) t) := by
  refine RealConeModel.ext_cone_eucl (fun b => ?_) (fun ij => ?_)
  · have hb : b.1 ≠ j.1 := by
      intro h
      have hs := θ.angle_coneIdx b
      rw [h, θ.angle_smoothIdx j] at hs
      cases hs
    have hbz := congrArg (fun w : θ.RealModel => w.cone b) hz
    simp only [ConeWeights.realChart_cone, PolarPoint.cone_toModel] at hbz
    rw [ConeWeights.realChart_cone, coordSlice_apply_of_ne _ _ _ hb]
    simpa using hbz
  · rcases ij with ⟨i, k⟩
    by_cases hkj : k = j
    · subst k
      fin_cases i
      · have hiz := congrArg (fun w : θ.RealModel => w.eucl (0, j)) hz
        simp only [ConeWeights.realChart_eucl, PolarPoint.eucl_toModel] at hiz
        rw [ConeWeights.realChart_eucl, coordSlice_apply_self]
        simpa using hiz
      · rw [ConeWeights.realChart_eucl, coordSlice_apply_self]
        simp
    · have hk : k.1 ≠ j.1 := fun h => hkj (Subtype.ext h)
      have hiz := congrArg (fun w : θ.RealModel => w.eucl (i, k)) hz
      simp only [ConeWeights.realChart_eucl, PolarPoint.eucl_toModel] at hiz
      rw [ConeWeights.realChart_eucl, coordSlice_apply_of_ne _ _ _ hk]
      simpa [hkj] using hiz

/-- The flat Laplacian in a complex coordinate as two Cartesian second derivatives. -/
theorem coordLaplacian_eq_deriv_smooth_curves {f : E N → ℝ} {z : E N}
    (hf : ContDiffAt ℝ 2 f z) (j : Fin N) :
    coordLaplacian j f z =
      deriv (deriv fun t : ℝ => f (coordSlice j z (⟨t, (z j).im⟩ : ℂ))) (z j).re +
        deriv (deriv fun t : ℝ => f (coordSlice j z (⟨(z j).re, t⟩ : ℂ))) (z j).im := by
  have hre_fun : (fun t : ℝ => coordSlice j z (⟨t, (z j).im⟩ : ℂ)) =
      fun t => z + (t - (z j).re) • EuclideanSpace.single j (1 : ℂ) := by
    funext t
    apply PiLp.ext
    intro k
    by_cases h : k = j
    · subst k
      apply Complex.ext <;> simp [coordSlice_apply_self, Complex.real_smul]
    · simp [coordSlice_apply_of_ne _ _ _ h, h]
  have him_fun : (fun t : ℝ => coordSlice j z (⟨(z j).re, t⟩ : ℂ)) =
      fun t => z + (t - (z j).im) • (Complex.I • EuclideanSpace.single j (1 : ℂ)) := by
    funext t
    apply PiLp.ext
    intro k
    by_cases h : k = j
    · subst k
      apply Complex.ext <;> simp [coordSlice_apply_self, Complex.real_smul]
    · simp [coordSlice_apply_of_ne _ _ _ h, h]
  have hζ : (⟨(z j).re, (z j).im⟩ : ℂ) = z j := by
    apply Complex.ext <;> simp
  have hγ0 : coordSlice j z (⟨(z j).re, (z j).im⟩ : ℂ) = z := by
    rw [hζ]
    simp [coordSlice]
  have hderiv_re : ∀ᶠ t : ℝ in 𝓝 (z j).re,
      HasDerivAt (fun t : ℝ => coordSlice j z (⟨t, (z j).im⟩ : ℂ))
        (EuclideanSpace.single j (1 : ℂ)) t := by
    filter_upwards with t
    rw [hre_fun]
    simpa using (((hasDerivAt_id t).sub_const (z j).re).smul_const
      (EuclideanSpace.single j (1 : ℂ))).const_add z
  have hderiv_im : ∀ᶠ t : ℝ in 𝓝 (z j).im,
      HasDerivAt (fun t : ℝ => coordSlice j z (⟨(z j).re, t⟩ : ℂ))
        (Complex.I • EuclideanSpace.single j (1 : ℂ)) t := by
    filter_upwards with t
    rw [him_fun]
    simpa using (((hasDerivAt_id t).sub_const (z j).im).smul_const
      (Complex.I • EuclideanSpace.single j (1 : ℂ))).const_add z
  have hre := deriv_deriv_comp_curve (f := f)
    (γ := fun t : ℝ => coordSlice j z (⟨t, (z j).im⟩ : ℂ))
    (γ' := fun _ : ℝ => EuclideanSpace.single j (1 : ℂ)) (γ'' := 0)
    (s := (z j).re) (by rw [hγ0]; exact hf) hderiv_re (hasDerivAt_const _ _)
  have him := deriv_deriv_comp_curve (f := f)
    (γ := fun t : ℝ => coordSlice j z (⟨(z j).re, t⟩ : ℂ))
    (γ' := fun _ : ℝ => Complex.I • EuclideanSpace.single j (1 : ℂ)) (γ'' := 0)
    (s := (z j).im) (by rw [hγ0]; exact hf) hderiv_im (hasDerivAt_const _ _)
  rw [hγ0] at hre him
  simp only [map_zero, add_zero] at hre him
  rw [coordLaplacian, hre, him]

/-- The second coordinate derivative as a derivative along an updated coordinate line. -/
theorem pd_pd_update {κ ι : Type} [DecidableEq κ] [DecidableEq ι]
    (k : ConeVar κ ι) (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    pd k (pd k U) c = deriv (deriv fun t => U (Function.update c k t)) (c k) := by
  simp only [pd, Function.update_idem, Function.update_self]

/-- The cone Laplacian in updated-coordinate form. -/
theorem coneLaplacian_eq_deriv_update {κ ι : Type} [DecidableEq κ] [DecidableEq ι]
    (b : ℝ) (a : κ) (U : PolarPoint κ ι → ℝ) (c : PolarPoint κ ι) :
    coneLaplacian b a U c =
      deriv (deriv fun t => U (Function.update c (.r a) t)) (c (.r a)) +
        (c (.r a))⁻¹ * deriv (fun t => U (Function.update c (.r a) t)) (c (.r a)) +
        (b * c (.r a))⁻¹ ^ 2 *
          deriv (deriv fun t => U (Function.update c (.θ a) t)) (c (.θ a)) := by
  rw [coneLaplacian, pd_pd_update, pd_pd_update]
  rfl

/-- One cone summand of the complex product formula is half the real cone Laplacian. -/
theorem coordLaplacian_div_modelWeight_cone (θ : ConeWeights N) (a : θ.ConeIdx)
    (z : E N) (c : PolarPoint θ.ConeIdx (Fin 2 × θ.SmoothIdx))
    (hz : θ.realChart z = c.toModel) (ha : 0 < c (.r a))
    {u : θ.RealModel → ℝ}
    (hu : ContDiffAt ℝ 2 (fun w => u (θ.realChart w)) z)
    (hza : z a.1 = polarMap (c (.r a) ^ (θ.coneAngleOf a).beta⁻¹, c (.θ a))) :
    coordLaplacian a.1 (fun w => u (θ.realChart w)) z /
        (2 * modelWeight θ z a.1) =
      coneLaplacian (θ.coneAngleOf a).beta a (fun c' => u c'.toModel) c / 2 := by
  have hslice : coordSlice a.1 z
      (polarMap (c (.r a) ^ (θ.coneAngleOf a).beta⁻¹, c (.θ a))) = z := by
    rw [← hza]
    simp [coordSlice]
  have hform := coordLaplacian_div_modelWeight_conePolar θ
    (f := fun w => u (θ.realChart w)) (j := a.1) (β := θ.coneAngleOf a)
    (θ.angle_coneIdx a) z ha (by rw [hslice]; exact hu)
  rw [hslice] at hform
  have hr : (fun s : ℝ => u (θ.realChart (coordSlice a.1 z
        (polarMap (s ^ (θ.coneAngleOf a).beta⁻¹, c (.θ a)))))) =ᶠ[𝓝 (c (.r a))]
      (fun s => u (PolarPoint.toModel (Function.update c (.r a) s))) := by
    filter_upwards [lt_mem_nhds ha] with s hs
    exact congrArg u (realChart_coordSlice_cone_radius θ a z c hz hs)
  have hθ : (fun t : ℝ => u (θ.realChart (coordSlice a.1 z
        (polarMap (c (.r a) ^ (θ.coneAngleOf a).beta⁻¹, t))))) =
      (fun t => u (PolarPoint.toModel (Function.update c (.θ a) t))) := by
    funext t
    exact congrArg u (realChart_coordSlice_cone_angle θ a z c hz ha t)
  rw [hr.deriv.deriv_eq, hr.deriv_eq, hθ] at hform
  rw [coneLaplacian_eq_deriv_update]
  exact hform

/-- The flat Laplacian of a smooth complex coordinate is the sum of its two real
coordinate second derivatives. -/
theorem coordLaplacian_smooth_eq_sum_pd (θ : ConeWeights N) (j : θ.SmoothIdx)
    (z : E N) (c : PolarPoint θ.ConeIdx (Fin 2 × θ.SmoothIdx))
    (hz : θ.realChart z = c.toModel) {u : θ.RealModel → ℝ}
    (hu : ContDiffAt ℝ 2 (fun w => u (θ.realChart w)) z) :
    coordLaplacian j.1 (fun w => u (θ.realChart w)) z =
      ∑ i : Fin 2, pd (.s (i, j)) (pd (.s (i, j)) (fun c' => u c'.toModel)) c := by
  rw [coordLaplacian_eq_deriv_smooth_curves hu j.1, Fin.sum_univ_two]
  have hre : (fun t : ℝ => u (θ.realChart
        (coordSlice j.1 z (⟨t, (z j.1).im⟩ : ℂ)))) =
      (fun t => u (PolarPoint.toModel (Function.update c (.s (0, j)) t))) := by
    funext t
    exact congrArg u (realChart_coordSlice_smooth_re θ j z c hz t)
  have him : (fun t : ℝ => u (θ.realChart
        (coordSlice j.1 z (⟨(z j.1).re, t⟩ : ℂ)))) =
      (fun t => u (PolarPoint.toModel (Function.update c (.s (1, j)) t))) := by
    funext t
    exact congrArg u (realChart_coordSlice_smooth_im θ j z c hz t)
  have hzre : (z j.1).re = c (.s (0, j)) := by
    have h := congrArg (fun w : θ.RealModel => w.eucl (0, j)) hz
    simpa using h
  have hzim : (z j.1).im = c (.s (1, j)) := by
    have h := congrArg (fun w : θ.RealModel => w.eucl (1, j)) hz
    simpa using h
  rw [hre, him, hzre, hzim]
  simp only [pd_pd_update]

/-- One smooth summand of the complex product formula is half the corresponding
two real coordinate second derivatives. -/
theorem coordLaplacian_div_modelWeight_smooth (θ : ConeWeights N) (j : θ.SmoothIdx)
    (z : E N) (c : PolarPoint θ.ConeIdx (Fin 2 × θ.SmoothIdx))
    (hz : θ.realChart z = c.toModel) {u : θ.RealModel → ℝ}
    (hu : ContDiffAt ℝ 2 (fun w => u (θ.realChart w)) z) :
    coordLaplacian j.1 (fun w => u (θ.realChart w)) z /
        (2 * modelWeight θ z j.1) =
      (∑ i : Fin 2, pd (.s (i, j)) (pd (.s (i, j)) (fun c' => u c'.toModel)) c) / 2 := by
  rw [modelWeight_of_none (θ.angle_smoothIdx j), mul_one,
    coordLaplacian_smooth_eq_sum_pd θ j z c hz hu]

/-- **Product Laplacian normalisation in real coordinates.** At a regular lifted polar
point, the Laplace--Beltrami operator of the Kähler product model is one half of the
paper's Laplacian in all cone and Euclidean coordinates. -/
theorem laplaceBeltrami_modelConeFormOn_eq_half_paperLaplacian (θ : ConeWeights N)
    {V : TopologicalSpace.Opens (E N)} (hV : (V : Set (E N)) ⊆ modelDomain θ)
    {u : θ.RealModel → ℝ}
    (hu : ContDiffOn ℝ ∞ (fun w => u (θ.realChart w)) V)
    (c : PolarPoint θ.ConeIdx (Fin 2 × θ.SmoothIdx)) (hc : ∀ a, 0 < c (.r a))
    (hz : polarToComplex θ c ∈ V) :
    laplaceBeltrami (modelConeFormOn θ V hV) (restrictSmooth V hu)
        ⟨polarToComplex θ c, hz⟩ =
      paperLaplacian θ.coneAngleOf (fun c' => u c'.toModel) c / 2 := by
  let z : E N := polarToComplex θ c
  have hzchart : θ.realChart z = c.toModel := by
    dsimp [z]
    exact realChart_polarToComplex θ c
  have hu2 : ContDiffAt ℝ 2 (fun w => u (θ.realChart w)) z :=
    (hu.contDiffAt (V.isOpen.mem_nhds hz)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hza (a : θ.ConeIdx) :
      z a.1 = polarMap (c (.r a) ^ (θ.coneAngleOf a).beta⁻¹, c (.θ a)) := by
    dsimp [z]
    exact polarToComplex_apply_cone_eq_polar θ c a (hc a)
  have hconeSum :
      (∑ a : θ.ConeIdx, coordLaplacian a.1 (fun w => u (θ.realChart w)) z /
        (2 * modelWeight θ z a.1)) =
      ∑ a : θ.ConeIdx, coneLaplacian (θ.coneAngleOf a).beta a
        (fun c' => u c'.toModel) c / 2 := by
    apply Finset.sum_congr rfl
    intro a _
    exact coordLaplacian_div_modelWeight_cone θ a z c hzchart (hc a) hu2 (hza a)
  have hsmoothSum :
      (∑ j : θ.SmoothIdx, coordLaplacian j.1 (fun w => u (θ.realChart w)) z /
        (2 * modelWeight θ z j.1)) =
      ∑ j : θ.SmoothIdx, (∑ i : Fin 2,
        pd (.s (i, j)) (pd (.s (i, j)) (fun c' => u c'.toModel)) c) / 2 := by
    apply Finset.sum_congr rfl
    intro j _
    exact coordLaplacian_div_modelWeight_smooth θ j z c hzchart hu2
  change laplaceBeltrami (modelConeFormOn θ V hV) (restrictSmooth V hu) ⟨z, hz⟩ = _
  rw [laplaceBeltrami_modelConeFormOn θ hV hu ⟨z, hz⟩]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => (θ.angle j).isSome)
    (fun j => coordLaplacian j (fun w => u (θ.realChart w)) z /
      (2 * modelWeight θ z j))]
  rw [hconeSum, hsmoothSum, paperLaplacian]
  simp only [add_div, Finset.sum_div, Fintype.sum_prod_type_right]

end ConicalKahler.M8ProductNormalization
