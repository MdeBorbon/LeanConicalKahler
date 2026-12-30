module

public import ConicalKahler.Real.Bridge
public import Mathlib.Analysis.Calculus.FDeriv.WithLp

@[expose] public section

noncomputable section

namespace ConicalKahler.ConeWeights

open ConicalKahler
open scoped ContDiff

variable {N : ℕ}

/-- The complex cone component of `realChart` is differentiable away from its vertex. -/
theorem exists_hasFDerivAt_realChart_cone_aux (θ : ConeWeights N) {z : E N}
    (a : θ.ConeIdx) (hz : z a.1 ≠ 0) :
    ∃ L : E N →L[ℝ] ℂ,
      HasFDerivAt (fun w : E N => (θ.realChart w).cone a) L z := by
  let P : E N →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) a.1).restrictScalars ℝ
  have hP : HasFDerivAt (fun w : E N => w a.1) P z := P.hasFDerivAt
  have h := (hasFDerivAt_realConeChart (θ.coneAngleOf a).beta hz).comp z hP
  have hfun : (fun w : E N => (θ.realChart w).cone a) =
      realConeChart (θ.coneAngleOf a).beta ∘ fun w : E N => w a.1 := by
    funext w
    simp
  rw [hfun]
  exact ⟨_, h⟩

/-- Each real coordinate of a cone component of `realChart` is differentiable. -/
theorem differentiableAt_realChart_cone_coordinate_aux (θ : ConeWeights N) {z : E N}
    (a : θ.ConeIdx) (hz : z a.1 ≠ 0) (i : Fin 2) :
    DifferentiableAt ℝ (fun w : E N => θ.realChart w (Sum.inl (i, a))) z := by
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_realChart_cone_aux θ a hz
  have hc : DifferentiableAt ℝ (fun w : E N => (θ.realChart w).cone a) z :=
    hL.differentiableAt
  fin_cases i
  · simpa [RealConeModel.cone, Function.comp_def] using
      (Complex.reCLM.differentiableAt.comp z hc)
  · simpa [RealConeModel.cone, Function.comp_def] using
      (Complex.imCLM.differentiableAt.comp z hc)

/-- Each Euclidean coordinate of `realChart` is differentiable. -/
theorem differentiableAt_realChart_eucl_coordinate_aux (θ : ConeWeights N) (z : E N)
    (ij : Fin 2 × θ.SmoothIdx) :
    DifferentiableAt ℝ (fun w : E N => θ.realChart w (Sum.inr ij)) z := by
  rcases ij with ⟨i, j⟩
  fin_cases i
  · change DifferentiableAt ℝ (fun w : E N => θ.realChart w (Sum.inr (0, j))) z
    have hfun : (fun w : E N => θ.realChart w (Sum.inr (0, j))) =
        fun w : E N => (w j.1).re := by
      funext w
      simpa [RealConeModel.eucl] using θ.realChart_eucl w (0, j)
    rw [hfun]
    fun_prop
  · change DifferentiableAt ℝ (fun w : E N => θ.realChart w (Sum.inr (1, j))) z
    have hfun : (fun w : E N => θ.realChart w (Sum.inr (1, j))) =
        fun w : E N => (w j.1).im := by
      funext w
      simpa [RealConeModel.eucl] using θ.realChart_eucl w (1, j)
    rw [hfun]
    fun_prop

/-- Differentiability of the whole real chart on the regular model domain. -/
theorem differentiableAt_realChart_whole_aux (θ : ConeWeights N) {z : E N}
    (hz : ∀ a : θ.ConeIdx, z a.1 ≠ 0) :
    DifferentiableAt ℝ θ.realChart z := by
  rw [differentiableAt_piLp]
  intro k
  rcases k with ⟨i, a⟩ | ij
  · exact differentiableAt_realChart_cone_coordinate_aux θ a (hz a) i
  · exact differentiableAt_realChart_eucl_coordinate_aux θ z ij

/-- The derivative of a real coordinate of a cone component agrees with `realChartDeriv`. -/
theorem fderiv_realChart_cone_coordinate_aux (θ : ConeWeights N) {z : E N}
    (a : θ.ConeIdx) (hz : z a.1 ≠ 0) (i : Fin 2) (v : E N) :
    fderiv ℝ (fun w : E N => θ.realChart w (Sum.inl (i, a))) z v =
      θ.realChartDeriv z v (Sum.inl (i, a)) := by
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_realChart_cone_aux θ a hz
  have hc : DifferentiableAt ℝ (fun w : E N => (θ.realChart w).cone a) z :=
    hL.differentiableAt
  have hre := fderiv_comp (x := z) (f := fun w : E N => (θ.realChart w).cone a)
    (g := Complex.reCLM) Complex.reCLM.differentiableAt hc
  have him := fderiv_comp (x := z) (f := fun w : E N => (θ.realChart w).cone a)
    (g := Complex.imCLM) Complex.imCLM.differentiableAt hc
  rw [Complex.reCLM.fderiv] at hre
  rw [Complex.imCLM.fderiv] at him
  have hrev := congrArg (fun M : E N →L[ℝ] ℝ => M v) hre
  have himv := congrArg (fun M : E N →L[ℝ] ℝ => M v) him
  simp only [ContinuousLinearMap.comp_apply] at hrev himv
  rw [θ.fderiv_realChart_cone a hz v] at hrev himv
  fin_cases i
  · simpa [RealConeModel.cone, Function.comp_def] using hrev
  · simpa [RealConeModel.cone, Function.comp_def] using himv

/-- The derivative of a Euclidean coordinate agrees with `realChartDeriv`. -/
theorem fderiv_realChart_eucl_coordinate_aux (θ : ConeWeights N) (z v : E N)
    (ij : Fin 2 × θ.SmoothIdx) :
    fderiv ℝ (fun w : E N => θ.realChart w (Sum.inr ij)) z v =
      θ.realChartDeriv z v (Sum.inr ij) := by
  let P : E N →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) ij.2.1).restrictScalars ℝ
  have hP : HasFDerivAt (fun w : E N => w ij.2.1) P z := P.hasFDerivAt
  rcases ij with ⟨i, j⟩
  fin_cases i
  · change fderiv ℝ (fun w : E N => (w j.1).re) z v = (v j.1).re
    have h := Complex.reCLM.hasFDerivAt.comp z hP
    have hv := congrArg (fun M : E N →L[ℝ] ℝ => M v) h.fderiv
    simpa [P, Function.comp_def] using hv
  · change fderiv ℝ (fun w : E N => (w j.1).im) z v = (v j.1).im
    have h := Complex.imCLM.hasFDerivAt.comp z hP
    have hv := congrArg (fun M : E N →L[ℝ] ℝ => M v) h.fderiv
    simpa [P, Function.comp_def] using hv

/-- The derivative of a coordinate of a map into `EuclideanSpace` is the corresponding
coordinate of the whole derivative. -/
theorem fderiv_coordinate_euclideanSpace_aux
    {H η : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Finite η]
    {f : H → EuclideanSpace ℝ η} {y : H} (hf : DifferentiableAt ℝ f y)
    (i : η) (v : H) :
    fderiv ℝ (fun x => f x i) y v = fderiv ℝ f y v i := by
  have := Fintype.ofFinite η
  have he := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : η => ℝ)).comp_hasFDerivAt_iff
    (f := f) (x := y) (f' := fderiv ℝ f y)).mpr hf.hasFDerivAt
  have hi := (hasFDerivAt_pi'.1 he) i
  have hi' : HasFDerivAt (fun x => f x i)
      (PiLp.proj 2 (fun _ : η => ℝ) i ∘L fderiv ℝ f y) y := by
    convert hi using 1
    · funext x
      rfl
    · ext w
      rfl
  rw [hi'.fderiv]
  rfl

/-- **Whole-chart derivative.** On the regular model domain, the Fréchet derivative of
`ConeWeights.realChart` as a map into the whole `RealConeModel` is `realChartDeriv`. -/
theorem fderiv_realChart_apply_whole (θ : ConeWeights N) {z : E N}
    (hz : ∀ a : θ.ConeIdx, z a.1 ≠ 0) (v : E N) :
    fderiv ℝ θ.realChart z v = θ.realChartDeriv z v := by
  have hd := differentiableAt_realChart_whole_aux θ hz
  apply PiLp.ext
  intro k
  rw [← fderiv_coordinate_euclideanSpace_aux hd k v]
  rcases k with ⟨i, a⟩ | ij
  · exact fderiv_realChart_cone_coordinate_aux θ a (hz a) i v
  · exact fderiv_realChart_eucl_coordinate_aux θ z v ij

/-- The whole-chart derivative, with the regularity hypothesis written as membership in
`modelDomain θ`. -/
theorem fderiv_realChart_apply_whole_of_mem_modelDomain (θ : ConeWeights N) {z : E N}
    (hz : z ∈ modelDomain θ) (v : E N) :
    fderiv ℝ θ.realChart z v = θ.realChartDeriv z v := by
  exact fderiv_realChart_apply_whole θ
    (fun a => hz a.1 (θ.coneAngleOf a) (θ.angle_coneIdx a)) v

/-- The whole real chart has an honest Fréchet derivative at every regular point. -/
theorem hasFDerivAt_realChart_whole (θ : ConeWeights N) {z : E N}
    (hz : ∀ a : θ.ConeIdx, z a.1 ≠ 0) :
    HasFDerivAt θ.realChart (fderiv ℝ θ.realChart z) z :=
  (differentiableAt_realChart_whole_aux θ hz).hasFDerivAt

end ConicalKahler.ConeWeights
