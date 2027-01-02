module

public import ConicalKahler.Sobolev.ExplicitHarmonic
public import ConicalKahler.Schauder.Glue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.M9Radius

open ConicalKahler RealConeModel

/-- The cone angle `β = 1/2` on one cone factor. -/
def betaHalf : Fin 1 → ConicalKahler.ConeAngle := fun _ => ⟨1 / 2, by norm_num⟩

/-- A numbering of the four real coordinates on `C_{1/2} × ℝ²`. -/
def coordsFour : RealConeIndex (Fin 1) (Fin 2) ≃ Fin 4 :=
  Fintype.equivFinOfCardEq (by simp)

/-- The point on the vertex stratum with Euclidean coordinates `(s,t)`. -/
def vertexPoint (s t : ℝ) : RealConeModel (Fin 1) (Fin 2) :=
  RealConeModel.ofCones (fun _ => 0) ![s, t]

@[simp] lemma vertexPoint_cone (s t : ℝ) (a : Fin 1) :
    (vertexPoint s t).cone a = 0 := by
  simp [vertexPoint]

@[simp] lemma vertexPoint_eucl_zero (s t : ℝ) :
    (vertexPoint s t).eucl 0 = s := by
  simp [vertexPoint]

@[simp] lemma vertexPoint_eucl_one (s t : ℝ) :
    (vertexPoint s t).eucl 1 = t := by
  simp [vertexPoint]

/-- The harmonic exponential family `exp(N(s-2)) cos(Nt)`, independent of the cone factor. -/
def counterU (N : ℝ) (y : RealConeModel (Fin 1) (Fin 2)) : ℝ :=
  Real.exp (N * (y.eucl 0 - 2)) * Real.cos (N * y.eucl 1)

lemma contDiff_counterU (N : ℝ) : ContDiff ℝ ∞ (counterU N) := by
  unfold counterU
  exact (((contDiff_const.mul ((contDiff_eucl 0).sub contDiff_const)).exp).mul
    ((contDiff_const.mul (contDiff_eucl 1)).cos))

lemma counterU_toModel (N : ℝ) (c : PolarPoint (Fin 1) (Fin 2)) :
    counterU N c.toModel =
      Real.exp (N * (c (.s 0) - 2)) * Real.cos (N * c (.s 1)) := by
  simp [counterU]

lemma hasDerivAt_counterU_s (N s t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (N * (s - 2)) * Real.cos (N * t))
      (N * (Real.exp (N * (s - 2)) * Real.cos (N * t))) s := by
  apply HasDerivAt.congr_deriv
    ((((hasDerivAt_id s).sub_const 2).const_mul N).exp.mul_const (Real.cos (N * t)))
  dsimp
  ring

lemma hasDerivAt_counterU_t (N s t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (N * (s - 2)) * Real.cos (N * t))
      (-(N * Real.exp (N * (s - 2)) * Real.sin (N * t))) t := by
  apply HasDerivAt.congr_deriv
    ((((hasDerivAt_id t).const_mul N).cos).const_mul (Real.exp (N * (s - 2))))
  dsimp
  ring

lemma deriv_counterU_s (N s t : ℝ) :
    deriv (fun s : ℝ => Real.exp (N * (s - 2)) * Real.cos (N * t)) s =
      N * (Real.exp (N * (s - 2)) * Real.cos (N * t)) :=
  (hasDerivAt_counterU_s N s t).deriv

lemma deriv_counterU_t (N s t : ℝ) :
    deriv (fun t : ℝ => Real.exp (N * (s - 2)) * Real.cos (N * t)) t =
      -(N * Real.exp (N * (s - 2)) * Real.sin (N * t)) :=
  (hasDerivAt_counterU_t N s t).deriv

lemma deriv_deriv_counterU_s (N s t : ℝ) :
    deriv (deriv fun s : ℝ => Real.exp (N * (s - 2)) * Real.cos (N * t)) s =
      N ^ 2 * (Real.exp (N * (s - 2)) * Real.cos (N * t)) := by
  have hfun : deriv (fun s : ℝ => Real.exp (N * (s - 2)) * Real.cos (N * t)) =
      fun s => N * (Real.exp (N * (s - 2)) * Real.cos (N * t)) := by
    funext s
    exact deriv_counterU_s N s t
  rw [hfun]
  have h := (hasDerivAt_counterU_s N s t).const_mul N
  convert h.deriv using 1
  ring

lemma deriv_deriv_counterU_t (N s t : ℝ) :
    deriv (deriv fun t : ℝ => Real.exp (N * (s - 2)) * Real.cos (N * t)) t =
      -(N ^ 2 * (Real.exp (N * (s - 2)) * Real.cos (N * t))) := by
  have hfun : deriv (fun t : ℝ => Real.exp (N * (s - 2)) * Real.cos (N * t)) =
      fun t => -(N * Real.exp (N * (s - 2)) * Real.sin (N * t)) := by
    funext t
    exact deriv_counterU_t N s t
  rw [hfun]
  have h := ((((hasDerivAt_id t).const_mul N).sin).const_mul
    (N * Real.exp (N * (s - 2)))).neg
  convert h.deriv using 1
  · congr 1
  · simp only [id_eq]
    ring

lemma pd_counterU_s (N : ℝ) (c : PolarPoint (Fin 1) (Fin 2)) :
    pd (.s 0) (fun c' => counterU N c'.toModel) c = N * counterU N c.toModel := by
  unfold pd
  have hupdate : (fun t => counterU N (PolarPoint.toModel (Function.update c (.s 0) t))) =
      (fun t => Real.exp (N * (t - 2)) * Real.cos (N * c (.s 1))) := by
    funext t
    rw [counterU_toModel]
    simp
  rw [hupdate, deriv_counterU_s, counterU_toModel]

lemma pd_counterU_t (N : ℝ) (c : PolarPoint (Fin 1) (Fin 2)) :
    pd (.s 1) (fun c' => counterU N c'.toModel) c =
      -(N * Real.exp (N * (c (.s 0) - 2)) * Real.sin (N * c (.s 1))) := by
  unfold pd
  have hupdate : (fun t => counterU N (PolarPoint.toModel (Function.update c (.s 1) t))) =
      (fun t => Real.exp (N * (c (.s 0) - 2)) * Real.cos (N * t)) := by
    funext t
    rw [counterU_toModel]
    simp
  rw [hupdate, deriv_counterU_t]

lemma pd_pd_counterU_s (N : ℝ) (c : PolarPoint (Fin 1) (Fin 2)) :
    pd (.s 0) (pd (.s 0) fun c' => counterU N c'.toModel) c =
      N ^ 2 * counterU N c.toModel := by
  have hfun : pd (.s 0) (fun c' : PolarPoint (Fin 1) (Fin 2) => counterU N c'.toModel) =
      fun c' => N * counterU N c'.toModel := by
    funext c'
    exact pd_counterU_s N c'
  rw [hfun]
  unfold pd
  have hupdate : (fun t => N * counterU N (PolarPoint.toModel (Function.update c (.s 0) t))) =
      (fun t => N * (Real.exp (N * (t - 2)) * Real.cos (N * c (.s 1)))) := by
    funext t
    rw [counterU_toModel]
    simp
  rw [hupdate]
  have h := (hasDerivAt_counterU_s N (c (.s 0)) (c (.s 1))).const_mul N
  rw [h.deriv, counterU_toModel]
  ring

lemma pd_pd_counterU_t (N : ℝ) (c : PolarPoint (Fin 1) (Fin 2)) :
    pd (.s 1) (pd (.s 1) fun c' => counterU N c'.toModel) c =
      -(N ^ 2 * counterU N c.toModel) := by
  have hfun : pd (.s 1) (fun c' : PolarPoint (Fin 1) (Fin 2) => counterU N c'.toModel) =
      fun c' => -(N * Real.exp (N * (c' (.s 0) - 2)) * Real.sin (N * c' (.s 1))) := by
    funext c'
    exact pd_counterU_t N c'
  rw [hfun]
  unfold pd
  dsimp only
  have hupdate : (fun t => -(N * Real.exp (N * ((Function.update c (.s 1) t) (.s 0) - 2)) *
      Real.sin (N * (Function.update c (.s 1) t) (.s 1)))) =
      (fun t => -(N * Real.exp (N * (c (.s 0) - 2)) * Real.sin (N * t))) := by
    funext t
    simp
  rw [hupdate]
  have hone : deriv (fun t : ℝ => Real.exp (N * (c (.s 0) - 2)) * Real.cos (N * t)) =
      (fun t => -(N * Real.exp (N * (c (.s 0) - 2)) * Real.sin (N * t))) := by
    funext t
    exact deriv_counterU_t N (c (.s 0)) t
  rw [← hone, deriv_deriv_counterU_t, counterU_toModel]

lemma paperLaplacian_counterU (N : ℝ) (c : PolarPoint (Fin 1) (Fin 2)) :
    paperLaplacian betaHalf (fun c' => counterU N c'.toModel) c = 0 := by
  rw [paperLaplacian]
  have hcone : ∑ a : Fin 1,
      coneLaplacian (betaHalf a).beta a (fun c' => counterU N c'.toModel) c = 0 := by
    rw [show (fun c' : PolarPoint (Fin 1) (Fin 2) => counterU N c'.toModel) =
      fun c' => Real.exp (N * (c' (.s 0) - 2)) * Real.cos (N * c' (.s 1)) from
        funext (counterU_toModel N)]
    apply Finset.sum_eq_zero
    intro a _
    simp [coneLaplacian, pd]
  rw [hcone, zero_add]
  rw [Fin.sum_univ_two, pd_pd_counterU_s, pd_pd_counterU_t]
  ring

/-- The explicit family is classically, hence weakly, harmonic across the cone stratum. -/
lemma isClassicalHarmonic_counterU (N : ℝ) :
    IsClassicalHarmonic betaHalf (counterU N) := by
  apply IsClassicalHarmonic.of_contDiff ((contDiff_counterU N).of_le (by norm_num))
  intro c _
  exact paperLaplacian_counterU N c

lemma eval_ss_counterU (N : ℝ) (y : RealConeModel (Fin 1) (Fin 2)) :
    (D2Op.ss (β := betaHalf) 0 0).eval (counterU N) y = N ^ 2 * counterU N y := by
  change pd (.s 0) (pd (.s 0) fun c' => counterU N c'.toModel) (polarOf y) = _
  rw [pd_pd_counterU_s]
  rfl

/-- The same function in the Euclidean coordinates used by the weak formulation. -/
def counterE (N : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  counterU N ((coordIso coordsFour).symm x)

lemma contDiff_counterE (N : ℝ) : ContDiff ℝ ∞ (counterE N) :=
  (contDiff_counterU N).comp (coordIso coordsFour).symm.contDiff

lemma continuous_counterE (N : ℝ) : Continuous (counterE N) :=
  (contDiff_counterE N).continuous

/-- Square integrability of the explicit function on `B₂`. -/
abbrev counterMemLp (N : ℝ) : MemLp (counterE N) 2
    (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 4)) 2)) :=
  (isClassicalHarmonic_counterU N).memLp coordsFour Metric.isOpen_ball Metric.isBounded_ball

/-- Square integrability of its classical gradient on `B₂`. -/
abbrev counterMemLp_gradient (N : ℝ) : MemLp (gradient (counterE N)) 2
    (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 4)) 2)) :=
  (isClassicalHarmonic_counterU N).memLp_gradient coordsFour Metric.isOpen_ball Metric.isBounded_ball

/-- The explicit weak-solution pair on `B₂`. -/
def counterPair (N : ℝ) : L2Pair volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 2) :=
  classicalPair (counterMemLp N) (counterMemLp_gradient N)

lemma isWeakSolution_counterPair (N : ℝ) :
    (coneCoeff betaHalf coordsFour).IsWeakSolution 0 (counterPair N) := by
  unfold counterPair counterMemLp counterMemLp_gradient counterE
  exact (isClassicalHarmonic_counterU N).isWeakSolution coordsFour Metric.isOpen_ball Metric.isBounded_ball

/-- The explicit smooth representative of `counterPair`. -/
lemma isRep_counterU (N : ℝ) : IsRep coordsFour (counterPair N) (counterU N) where
  ae_eq := by
    change (counterMemLp N).toLp (counterE N) =ᵐ[
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 4)) 2)] (counterE N)
    exact (counterMemLp N).coeFn_toLp
  contDiffOn := ((contDiff_counterU N).of_le (by norm_num)).contDiffOn.mono (subset_univ _)

lemma norm_counterPair_fst_sq (N : ℝ) :
    ‖(counterPair N).fst‖ ^ 2 =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 4)) 2, counterE N x ^ 2 := by
  simpa only [counterPair, classicalPair_fst, Real.norm_eq_abs, sq_abs] using
    (norm_toLp_sq (counterMemLp N))

lemma abs_counterE_le_one {N : ℕ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 2) :
    |counterE (N : ℝ) x| ≤ 1 := by
  let y := (coordIso coordsFour).symm x
  have hx' : ‖x‖ < 2 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hy : ‖y‖ < 2 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hx'
  have hs : |y.eucl 0| ≤ ‖y‖ := by
    simpa only [RealConeModel.eucl, Real.norm_eq_abs] using
      (PiLp.norm_apply_le y (Sum.inr 0 : RealConeIndex (Fin 1) (Fin 2)))
  have hs2 : y.eucl 0 ≤ 2 := (le_abs_self _).trans (hs.trans hy.le)
  have harg : (N : ℝ) * (y.eucl 0 - 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (sub_nonpos.mpr hs2)
  rw [counterE, counterU, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp ((N : ℝ) * (y.eucl 0 - 2)) * |Real.cos ((N : ℝ) * y.eucl 1)|
        ≤ Real.exp ((N : ℝ) * (y.eucl 0 - 2)) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ = Real.exp ((N : ℝ) * (y.eucl 0 - 2)) := mul_one _
    _ ≤ 1 := Real.exp_le_one_iff.mpr harg

lemma tendsto_counterE {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 2) :
    Tendsto (fun N : ℕ => counterE (N : ℝ) x) atTop (𝓝 0) := by
  let y := (coordIso coordsFour).symm x
  have hx' : ‖x‖ < 2 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hy : ‖y‖ < 2 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hx'
  have hs : |y.eucl 0| ≤ ‖y‖ := by
    simpa only [RealConeModel.eucl, Real.norm_eq_abs] using
      (PiLp.norm_apply_le y (Sum.inr 0 : RealConeIndex (Fin 1) (Fin 2)))
  have hs2 : y.eucl 0 < 2 := (le_abs_self _).trans_lt (hs.trans_lt hy)
  have harg : Tendsto (fun N : ℕ => (N : ℝ) * (y.eucl 0 - 2)) atTop atBot :=
    (tendsto_mul_const_atBot_of_neg (sub_neg.mpr hs2)).2 tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun N : ℕ => Real.exp ((N : ℝ) * (y.eucl 0 - 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  rw [tendsto_zero_iff_norm_tendsto_zero]
  change Tendsto (fun N : ℕ => ‖counterU (N : ℝ) y‖) atTop (𝓝 0)
  apply squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hexp
  calc
    ‖counterU (N : ℝ) y‖ =
        Real.exp ((N : ℝ) * (y.eucl 0 - 2)) * |Real.cos ((N : ℝ) * y.eucl 1)| := by
      simp only [counterU, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp ((N : ℝ) * (y.eucl 0 - 2)) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ = Real.exp ((N : ℝ) * (y.eucl 0 - 2)) := mul_one _

lemma tendsto_integral_counterE_sq :
    Tendsto (fun N : ℕ => ∫ x in ball (0 : EuclideanSpace ℝ (Fin 4)) 2,
      counterE (N : ℝ) x ^ 2) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 4)) 2)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 4)) 2))
    (F := fun N : ℕ => fun x => counterE (N : ℝ) x ^ 2)
    (f := fun _ : EuclideanSpace ℝ (Fin 4) => (0 : ℝ))
    (bound := fun _ : EuclideanSpace ℝ (Fin 4) => (1 : ℝ))
    (fun N => ((continuous_counterE (N : ℝ)).pow 2).aestronglyMeasurable)
    (integrable_const (1 : ℝ)) (fun (N : ℕ) => by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [← sq_abs]
      simpa using (pow_le_pow_left₀ (abs_nonneg (counterE (N : ℝ) x))
        (abs_counterE_le_one (N := N) hx) 2)) (by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      simpa using (tendsto_counterE hx).pow 2)
  simpa using h

lemma tendsto_norm_counterPair_fst :
    Tendsto (fun N : ℕ => ‖(counterPair (N : ℝ)).fst‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun N : ℕ => ‖(counterPair (N : ℝ)).fst‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [norm_counterPair_fst_sq]
    exact tendsto_integral_counterE_sq
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Function.comp_apply, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- The large centre, radius, small-ball centre and small-ball radius. -/
def xN (N : ℝ) : RealConeModel (Fin 1) (Fin 2) := vertexPoint (1 - 1 / N) 0
def yN (N : ℝ) : RealConeModel (Fin 1) (Fin 2) := vertexPoint (2 - 3 / N) 0
def rhoN (N : ℝ) : ℝ := 1 - 1 / N
def deltaN (N : ℝ) : ℝ := 1 / (2 * N)

lemma vertexPoint_sub (s t s' t' : ℝ) :
    vertexPoint s t - vertexPoint s' t' = vertexPoint (s - s') (t - t') := by
  apply RealConeModel.ext_cone_eucl
  · intro a
    simp [vertexPoint]
  · intro i
    fin_cases i <;> simp [vertexPoint, RealConeModel.eucl, RealConeModel.ofCones]

lemma norm_vertexPoint (s t : ℝ) :
    ‖vertexPoint s t‖ = Real.sqrt (s ^ 2 + t ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vertexPoint s t)), norm_sq_eq]
  congr 1
  simp [Fin.sum_univ_two]

lemma dist_vertexPoint (s s' : ℝ) :
    dist (vertexPoint s 0) (vertexPoint s' 0) = |s - s'| := by
  rw [dist_eq_norm, vertexPoint_sub]
  simpa [Real.sqrt_sq_eq_abs] using norm_vertexPoint (s - s') 0

lemma coneBall_vertexPoint (s t ρ : ℝ) :
    ConeProduct.mk ⁻¹' ball (ConeProduct.mk (vertexPoint s t) : ConeProduct betaHalf (Fin 2)) ρ =
      Metric.ball (vertexPoint s t) ρ := by
  apply ConeProduct.ball_of_cone_eq_zero (β := betaHalf)
  intro a
  simp

lemma abs_eucl_sub_lt_of_mem_ball {y z : RealConeModel (Fin 1) (Fin 2)} {δ : ℝ}
    (hz : z ∈ Metric.ball y δ) (i : Fin 2) : |z.eucl i - y.eucl i| < δ := by
  have h := PiLp.norm_apply_le (z - y) (Sum.inr i : RealConeIndex (Fin 1) (Fin 2))
  have hdist : ‖z - y‖ < δ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have h' : |z.eucl i - y.eucl i| ≤ ‖z - y‖ := by
    simpa only [RealConeModel.eucl, Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] using h
  exact h'.trans_lt hdist

lemma rhoN_pos {N : ℝ} (hN : 4 ≤ N) : 0 < rhoN N := by
  have hN0 : 0 < N := by linarith
  have hi : 1 / N ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num) hN
  dsimp [rhoN]
  linarith

lemma rhoN_lt_one {N : ℝ} (hN : 4 ≤ N) : rhoN N < 1 := by
  have hN0 : 0 < N := by linarith
  have hi : 0 < 1 / N := one_div_pos.mpr hN0
  dsimp [rhoN]
  linarith

lemma three_quarters_le_rhoN {N : ℝ} (hN : 4 ≤ N) : 3 / 4 ≤ rhoN N := by
  have hi : 1 / N ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num) hN
  dsimp [rhoN]
  linarith

lemma xN_mem_ball {N : ℝ} (hN : 4 ≤ N) :
    xN N ∈ Metric.ball (0 : RealConeModel (Fin 1) (Fin 2)) 1 := by
  have hN0 : 0 < N := by linarith
  have hi : 0 < 1 / N := one_div_pos.mpr hN0
  have hi4 : 1 / N ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hN
  rw [Metric.mem_ball, dist_zero_right]
  change ‖vertexPoint (1 - 1 / N) 0‖ < 1
  rw [norm_vertexPoint]
  have hnonneg : 0 ≤ 1 - 1 / N := by linarith
  rw [show (1 - 1 / N) ^ 2 + (0 : ℝ) ^ 2 = (1 - 1 / N) ^ 2 by ring,
    Real.sqrt_sq hnonneg]
  linarith

lemma small_ball_subset_large {N : ℝ} (hN : 4 ≤ N) :
    Metric.ball (yN N) (deltaN N) ⊆ Metric.ball (xN N) (rhoN N) := by
  have hN0 : 0 < N := by linarith
  have hNne : N ≠ 0 := hN0.ne'
  have hi : 0 < 1 / N := one_div_pos.mpr hN0
  have hi4 : 1 / N ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hN
  have hi2 : 2 / N ≤ 1 / 2 := by
    calc
      2 / N = 2 * (1 / N) := by ring
      _ ≤ 2 * (1 / 4) := by gcongr
      _ = 1 / 2 := by norm_num
  intro z hz
  rw [Metric.mem_ball] at hz ⊢
  have hdist : dist (yN N) (xN N) = 1 - 2 / N := by
    change dist (vertexPoint (2 - 3 / N) 0) (vertexPoint (1 - 1 / N) 0) = _
    rw [dist_vertexPoint]
    rw [show 2 - 3 / N - (1 - 1 / N) = 1 - 2 / N by ring,
      abs_of_nonneg (by linarith : 0 ≤ 1 - 2 / N)]
  have htri := dist_triangle z (yN N) (xN N)
  rw [hdist] at htri
  have hdelta_eq : N * deltaN N = 1 / 2 := by
    dsimp [deltaN]
    field_simp [hNne]
  have hmul := mul_lt_mul_of_pos_left hz hN0
  rw [hdelta_eq] at hmul
  have hz' : dist z (yN N) < 1 / (2 * N) := by
    apply (mul_lt_mul_iff_of_pos_left hN0).mp
    calc
      N * dist z (yN N) < 1 / 2 := hmul
      _ = N * (1 / (2 * N)) := by field_simp [hNne]
  have hbound : dist z (yN N) + (1 - 2 / N) < rhoN N := by
    dsimp [rhoN]
    ring_nf at hz' ⊢
    have hi' : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN0
    linarith
  exact htri.trans_lt hbound

lemma small_ball_subset_ball_two {N : ℝ} (hN : 4 ≤ N) :
    Metric.ball (yN N) (deltaN N) ⊆ Metric.ball (0 : RealConeModel (Fin 1) (Fin 2)) 2 := by
  have hN0 : 0 < N := by linarith
  have hNne : N ≠ 0 := hN0.ne'
  have hi4 : 1 / N ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hN
  have hi3 : 3 / N ≤ 3 / 4 := by
    calc
      3 / N = 3 * (1 / N) := by ring
      _ ≤ 3 * (1 / 4) := by gcongr
      _ = 3 / 4 := by norm_num
  intro z hz
  rw [Metric.mem_ball] at hz ⊢
  rw [dist_zero_right]
  have hznorm : ‖z - yN N‖ < deltaN N := by
    simpa only [dist_eq_norm] using hz
  have hy : ‖yN N‖ = 2 - 3 / N := by
    change ‖vertexPoint (2 - 3 / N) 0‖ = _
    rw [norm_vertexPoint]
    rw [show (2 - 3 / N) ^ 2 + (0 : ℝ) ^ 2 = (2 - 3 / N) ^ 2 by ring,
      Real.sqrt_sq (by linarith : 0 ≤ 2 - 3 / N)]
  have htri : ‖z‖ ≤ ‖z - yN N‖ + ‖yN N‖ := by
    simpa only [dist_zero_right, dist_eq_norm, sub_zero] using dist_triangle z (yN N) 0
  rw [hy] at htri
  have hdelta_eq : N * deltaN N = 1 / 2 := by
    dsimp [deltaN]
    field_simp [hNne]
  have hmul := mul_lt_mul_of_pos_left hznorm hN0
  rw [hdelta_eq] at hmul
  have hz' : ‖z - yN N‖ < 1 / (2 * N) := by
    apply (mul_lt_mul_iff_of_pos_left hN0).mp
    calc
      N * ‖z - yN N‖ < 1 / 2 := hmul
      _ = N * (1 / (2 * N)) := by field_simp [hNne]
  apply htri.trans_lt
  ring_nf at hz' ⊢
  have hi : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN0
  linarith

lemma counterU_lower_on_small {N : ℝ} (hN : 4 ≤ N) {z : RealConeModel (Fin 1) (Fin 2)}
    (hz : z ∈ Metric.ball (yN N) (deltaN N)) : Real.exp (-4) / 2 ≤ counterU N z := by
  have hN0 : 0 < N := by linarith
  have hNne : N ≠ 0 := hN0.ne'
  have hs := abs_eucl_sub_lt_of_mem_ball hz 0
  have ht := abs_eucl_sub_lt_of_mem_ball hz 1
  simp only [yN, vertexPoint_eucl_zero] at hs
  simp only [yN, vertexPoint_eucl_one, sub_zero] at ht
  have hs_lower : 2 - 3 / N - deltaN N < z.eucl 0 := by
    have hlow := (abs_lt.mp hs).1
    linarith
  have hNt : |N * z.eucl 1| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hN0]
    have hlt := mul_lt_mul_of_pos_left ht hN0
    have heq : N * deltaN N = 1 / 2 := by
      dsimp [deltaN]
      field_simp [hNne]
    rw [heq] at hlt
    exact hlt.le
  have hsq : (N * z.eucl 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hsquare := pow_le_pow_left₀ (abs_nonneg (N * z.eucl 1)) hNt 2
    simpa only [sq_abs] using hsquare
  have hcos : 1 / 2 ≤ Real.cos (N * z.eucl 1) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := N * z.eucl 1)
    nlinarith
  have hmul := mul_lt_mul_of_pos_left hs_lower hN0
  have hexpand : N * (2 - 3 / N - deltaN N) = 2 * N - 7 / 2 := by
    dsimp [deltaN]
    field_simp [hNne]
    ring
  rw [hexpand] at hmul
  have harg : -4 ≤ N * (z.eucl 0 - 2) := by
    nlinarith
  have hexp : Real.exp (-4) ≤ Real.exp (N * (z.eucl 0 - 2)) :=
    Real.exp_le_exp.mpr harg
  rw [counterU]
  calc
    Real.exp (-4) / 2 = Real.exp (-4) * (1 / 2) := by ring
    _ ≤ Real.exp (N * (z.eucl 0 - 2)) * Real.cos (N * z.eucl 1) :=
      mul_le_mul hexp hcos (by norm_num) (Real.exp_pos _).le

lemma sq_sub_counterU_lower_on_small {N τ : ℝ} (hN : 4 ≤ N)
    {z : RealConeModel (Fin 1) (Fin 2)} (hz : z ∈ Metric.ball (yN N) (deltaN N))
    (hτ : |τ| ≤ N ^ 2 * Real.exp (-4) / 4) :
    (N ^ 2 * Real.exp (-4) / 4) ^ 2 ≤ (N ^ 2 * counterU N z - τ) ^ 2 := by
  have hu := counterU_lower_on_small hN hz
  have hD : N ^ 2 * (Real.exp (-4) / 2) ≤ N ^ 2 * counterU N z :=
    mul_le_mul_of_nonneg_left hu (sq_nonneg N)
  have hB : 0 ≤ N ^ 2 * Real.exp (-4) / 4 := by positivity
  have hτ' : τ ≤ N ^ 2 * Real.exp (-4) / 4 := (le_abs_self τ).trans hτ
  have hline : N ^ 2 * Real.exp (-4) / 4 ≤ N ^ 2 * counterU N z - τ := by
    nlinarith
  exact pow_le_pow_left₀ hB hline 2

lemma volume_ball_model (c : RealConeModel (Fin 1) (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball c r)).toReal =
      r ^ 4 * (volume (Metric.ball (0 : RealConeModel (Fin 1) (Fin 2)) 1)).toReal := by
  rw [Measure.addHaar_ball volume c hr, finrank_euclideanSpace]
  have hcard : Fintype.card (RealConeIndex (Fin 1) (Fin 2)) = 4 := by simp
  rw [hcard, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr 4)]

lemma unit_ball_volume_pos :
    0 < (volume (Metric.ball (0 : RealConeModel (Fin 1) (Fin 2)) 1)).toReal := by
  apply ENNReal.toReal_pos
  · exact (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  · exact measure_ball_lt_top.ne

lemma integral_sq_sub_counterU_lower {N τ : ℝ} (hN : 4 ≤ N)
    (hτ : |τ| ≤ N ^ 2 * Real.exp (-4) / 4) :
    (N ^ 2 * Real.exp (-4) / 4) ^ 2 * (volume (Metric.ball (yN N) (deltaN N))).toReal ≤
      ∫ z in Metric.ball (yN N) (deltaN N), (N ^ 2 * counterU N z - τ) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hδ : 0 < deltaN N := by dsimp [deltaN]; positivity
  have hconst : IntegrableOn (fun _ : RealConeModel (Fin 1) (Fin 2) =>
      (N ^ 2 * Real.exp (-4) / 4) ^ 2) (Metric.ball (yN N) (deltaN N)) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hcont : Continuous (fun z : RealConeModel (Fin 1) (Fin 2) =>
      (N ^ 2 * counterU N z - τ) ^ 2) :=
    ((continuous_const.mul (contDiff_counterU N).continuous).sub continuous_const).pow 2
  have hint : IntegrableOn (fun z : RealConeModel (Fin 1) (Fin 2) =>
      (N ^ 2 * counterU N z - τ) ^ 2) (Metric.ball (yN N) (deltaN N)) volume :=
    (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (yN N) (deltaN N))).mono_set Metric.ball_subset_closedBall
  have hle := integral_mono_ae hconst hint (by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    exact sq_sub_counterU_lower_on_small hN hz hτ)
  simpa only [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] using hle

lemma small_integral_lower_constant {N τ : ℝ} (hN : 4 ≤ N)
    (hτ : |τ| ≤ N ^ 2 * Real.exp (-4) / 4) :
    (1 / 16) * (Real.exp (-4) ^ 2 / 16) *
        (volume (Metric.ball (0 : RealConeModel (Fin 1) (Fin 2)) 1)).toReal ≤
      ∫ z in Metric.ball (yN N) (deltaN N), (N ^ 2 * counterU N z - τ) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hNne : N ≠ 0 := hN0.ne'
  have hδ : 0 ≤ deltaN N := by dsimp [deltaN]; positivity
  have h := integral_sq_sub_counterU_lower hN hτ
  rw [volume_ball_model (yN N) hδ] at h
  have hcancel : N ^ 4 * deltaN N ^ 4 = 1 / 16 := by
    dsimp [deltaN]
    field_simp [hNne]
    ring
  have hconst_eq : (N ^ 2 * Real.exp (-4) / 4) ^ 2 *
      (deltaN N ^ 4 * (volume (Metric.ball (0 : RealConeModel (Fin 1) (Fin 2)) 1)).toReal) =
      (N ^ 4 * deltaN N ^ 4) * (Real.exp (-4) ^ 2 / 16) *
        (volume (Metric.ball (0 : RealConeModel (Fin 1) (Fin 2)) 1)).toReal := by
    ring
  rw [hconst_eq, hcancel] at h
  exact h

lemma radiusLowerConstant_pos :
    0 < (1 / 16) * (Real.exp (-4) ^ 2 / 16) *
      (volume (Metric.ball (0 : RealConeModel (Fin 1) (Fin 2)) 1)).toReal := by
  have h := unit_ball_volume_pos
  positivity

lemma coneBall_xN (N : ℝ) :
    ConeProduct.mk ⁻¹' ball (ConeProduct.mk (xN N) : ConeProduct betaHalf (Fin 2)) (rhoN N) =
      Metric.ball (xN N) (rhoN N) := by
  simpa only [xN] using coneBall_vertexPoint (1 - 1 / N) 0 (rhoN N)

lemma ae_mem_regularModel :
    ∀ᵐ y : RealConeModel (Fin 1) (Fin 2), y ∈ regularModel (Fin 1) (Fin 2) := by
  rw [show (∀ᵐ y : RealConeModel (Fin 1) (Fin 2), y ∈ regularModel (Fin 1) (Fin 2)) ↔
    ∀ᵐ y : RealConeModel (Fin 1) (Fin 2), ∀ a, y.cone a ≠ 0 from Iff.rfl, ae_all_iff]
  exact fun a => ae_cone_ne_zero a

lemma eval_eq_counterU_of_isRep {N : ℝ} {U : RealConeModel (Fin 1) (Fin 2) → ℝ}
    (hU : IsRep coordsFour (counterPair N) U) {y : RealConeModel (Fin 1) (Fin 2)}
    (hy : y ∈ (coordIso coordsFour) ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 4)) 2 ∩
      regularModel (Fin 1) (Fin 2)) (D : D2Op betaHalf (Fin 2)) :
    D.eval U y = D.eval (counterU N) y := by
  have hopen : IsOpen ((coordIso coordsFour) ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 4)) 2 ∩
      regularModel (Fin 1) (Fin 2)) :=
    (Metric.isOpen_ball.preimage (coordIso coordsFour).continuous).inter isOpen_regularModel
  have hcongr : U =ᶠ[𝓝 y] counterU N := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact swarm_IsRep_eqOn Metric.isOpen_ball hU (isRep_counterU N) z hz
  unfold D2Op.eval
  apply D.apply_congr
  have hcont : ContinuousAt (fun c : PolarPoint (Fin 1) (Fin 2) => c.toModel) (polarOf y) :=
    (PolarPoint.contDiff_toModel (κ := Fin 1) (ι := Fin 2) (n := 0)).continuous.continuousAt
  have h2 : U =ᶠ[𝓝 (polarOf y).toModel] counterU N := by
    rw [polarOf_toModel]
    exact hcongr
  exact h2.comp_tendsto hcont.tendsto

lemma ae_eval_eq_counterU_on_small {N : ℝ} (hN : 4 ≤ N)
    {U : RealConeModel (Fin 1) (Fin 2) → ℝ} (hU : IsRep coordsFour (counterPair N) U)
    (D : D2Op betaHalf (Fin 2)) :
    (fun y => D.eval U y) =ᵐ[volume.restrict (Metric.ball (yN N) (deltaN N))]
      (fun y => D.eval (counterU N) y) := by
  filter_upwards [ae_restrict_of_ae ae_mem_regularModel,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hyreg hyball
  apply eval_eq_counterU_of_isRep hU (D := D)
  refine ⟨?_, hyreg⟩
  have hy2 := small_ball_subset_ball_two hN hyball
  rw [Set.mem_preimage, Metric.mem_ball]
  have hmap := (coordIso coordsFour).dist_map y 0
  rw [map_zero] at hmap
  rw [hmap]
  exact hy2

lemma integral_large_lower_of_isRep {N τ : ℝ} (hN : 4 ≤ N)
    (hτ : |τ| ≤ N ^ 2 * Real.exp (-4) / 4)
    {U : RealConeModel (Fin 1) (Fin 2) → ℝ} (hU : IsRep coordsFour (counterPair N) U)
    (hint : IntegrableOn (fun y => ((D2Op.ss (β := betaHalf) 0 0).eval U y - τ) ^ 2)
      (Metric.ball (xN N) (rhoN N)) volume) :
    (1 / 16) * (Real.exp (-4) ^ 2 / 16) *
        (volume (Metric.ball (0 : RealConeModel (Fin 1) (Fin 2)) 1)).toReal ≤
      ∫ y in Metric.ball (xN N) (rhoN N),
        ((D2Op.ss (β := betaHalf) 0 0).eval U y - τ) ^ 2 := by
  have hsub := small_ball_subset_large hN
  have hmono := setIntegral_mono_set hint (Eventually.of_forall fun y => sq_nonneg _)
    hsub.eventuallyLE
  have hae : (fun y => ((D2Op.ss (β := betaHalf) 0 0).eval U y - τ) ^ 2) =ᵐ[
      volume.restrict (Metric.ball (yN N) (deltaN N))]
      (fun y => (N ^ 2 * counterU N y - τ) ^ 2) := by
    filter_upwards [ae_eval_eq_counterU_on_small hN hU (D2Op.ss (β := betaHalf) 0 0)] with y hy
    rw [hy, eval_ss_counterU]
  have hsmall : (1 / 16) * (Real.exp (-4) ^ 2 / 16) *
      (volume (Metric.ball (0 : RealConeModel (Fin 1) (Fin 2)) 1)).toReal ≤
      ∫ y in Metric.ball (yN N) (deltaN N),
        ((D2Op.ss (β := betaHalf) 0 0).eval U y - τ) ^ 2 := by
    rw [integral_congr_ae hae]
    exact small_integral_lower_constant hN hτ
  exact hsmall.trans hmono

section General

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The unrestricted radius variant of `SchauderEstimate`, with `0 < ρ < 1` in place of
`0 < ρ ≤ 1/2`. All other hypotheses and conclusions are identical. -/
def UnrestrictedSchauderEstimate [NeZero d] (β : κ → ConicalKahler.ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (α : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (f : RealConeModel κ ι → ℝ) (F : Lp ℝ 2 (volume.restrict (ball (0 : 𝔼) 2)))
    (u : L2Pair volume (ball (0 : 𝔼) 2)),
    (∃ H₀ : ℝ, ∀ y ∈ ball (0 : RealConeModel κ ι) 2, ∀ z ∈ ball (0 : RealConeModel κ ι) 2,
      |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk z) ^ α) →
    (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 2)] (fun x => f ((coordIso e).symm x)) →
    (coneCoeff β e).IsWeakSolution (-F) u →
    ∃ U : RealConeModel κ ι → ℝ, IsRep e u U ∧
      ∀ x ∈ ball (0 : RealConeModel κ ι) 1, ∀ H : ℝ, 0 ≤ H →
        (∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
          |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α) →
        ∀ D : D2Op β ι, ∃ τ K : ℝ, 0 ≤ K ∧ |τ| + K ≤ C * (|f x| + H + ‖u.fst‖) ∧
          ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
            IntegrableOn (fun y => (D.eval U y - τ) ^ 2)
              (ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) ρ) ∧
            √((ρ ^ d)⁻¹ * ∫ y in ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct β ι) ρ,
              (D.eval U y - τ) ^ 2) ≤ K * ρ ^ α

end General

lemma betaHalf_lt_one : ∀ a, (betaHalf a).beta < 1 := by
  intro a
  norm_num [betaHalf]

lemma one_le_holderExponentBound_betaHalf :
    ∀ a, 1 ≤ holderExponentBound (betaHalf a).beta := by
  intro a
  norm_num [betaHalf, holderExponentBound]

lemma half_lt_holderExponentBound_betaHalf (α : ℝ) (_hα0 : 0 < α) (hα1 : α < 1) :
    ∀ a, α < holderExponentBound (betaHalf a).beta := by
  intro a
  linarith [_hα0, one_le_holderExponentBound_betaHalf a]

/-- The uniform estimate cannot be extended from `ρ ≤ 1/2` to all `0 < ρ < 1`, even for
`f = 0`, on `C_{1/2} × ℝ²`. -/
theorem not_unrestrictedSchauderEstimate_betaHalf (α : ℝ) (hα : 0 < α) :
    ¬ UnrestrictedSchauderEstimate betaHalf coordsFour α := by
  rintro ⟨C, hC⟩
  let L : ℝ := (1 / 16) * (Real.exp (-4) ^ 2 / 16) *
    (volume (Metric.ball (0 : RealConeModel (Fin 1) (Fin 2)) 1)).toReal
  let ε : ℝ := min (Real.exp (-4) / 4) (Real.sqrt L)
  have hL : 0 < L := by
    dsimp [L]
    exact radiusLowerConstant_pos
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (by positivity) (Real.sqrt_pos.mpr hL)
  have hprod : Tendsto (fun N : ℕ => |C| * ‖(counterPair (N : ℝ)).fst‖) atTop (𝓝 0) := by
    simpa using (Filter.Tendsto.const_mul |C| tendsto_norm_counterPair_fst)
  have hevent := ((tendsto_order.1 hprod).2 ε hε).and (eventually_ge_atTop 4)
  obtain ⟨N, hprodN, hN4⟩ := hevent.exists
  have hN : 4 ≤ (N : ℝ) := by exact_mod_cast hN4
  obtain ⟨U, hUrep, hU⟩ := hC (fun _ : RealConeModel (Fin 1) (Fin 2) => (0 : ℝ))
    (0 : Lp ℝ 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 4)) 2)))
    (counterPair (N : ℝ)) (by
      refine ⟨0, ?_⟩
      intro y hy z hz
      simp) (by
      filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 4)) 2))] with x hx
      simpa only [Pi.zero_apply] using hx) (by
      simpa using isWeakSolution_counterPair (N : ℝ))
  obtain ⟨τ, K, hK, hBound, hCamp⟩ := hU (xN (N : ℝ)) (xN_mem_ball hN) 0 le_rfl
    (by intro y hy; simp) (D2Op.ss (β := betaHalf) 0 0)
  have hBound' : |τ| + K ≤ C * ‖(counterPair (N : ℝ)).fst‖ := by
    simpa using hBound
  have hτupper : |τ| ≤ |C| * ‖(counterPair (N : ℝ)).fst‖ := by
    calc
      |τ| ≤ |τ| + K := by linarith [abs_nonneg τ]
      _ ≤ C * ‖(counterPair (N : ℝ)).fst‖ := hBound'
      _ ≤ |C| * ‖(counterPair (N : ℝ)).fst‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
  have hKupper : K ≤ |C| * ‖(counterPair (N : ℝ)).fst‖ := by
    calc
      K ≤ |τ| + K := by linarith [abs_nonneg τ]
      _ ≤ C * ‖(counterPair (N : ℝ)).fst‖ := hBound'
      _ ≤ |C| * ‖(counterPair (N : ℝ)).fst‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
  have hτsmall : |τ| ≤ Real.exp (-4) / 4 := by
    apply hτupper.trans
    exact (hprodN.trans_le (min_le_left _ _)).le
  have hNsq : 1 ≤ (N : ℝ) ^ 2 := by nlinarith
  have hτ : |τ| ≤ (N : ℝ) ^ 2 * Real.exp (-4) / 4 := by
    calc
      |τ| ≤ Real.exp (-4) / 4 := hτsmall
      _ = 1 * (Real.exp (-4) / 4) := by ring
      _ ≤ (N : ℝ) ^ 2 * (Real.exp (-4) / 4) :=
        mul_le_mul_of_nonneg_right hNsq (by positivity)
      _ = (N : ℝ) ^ 2 * Real.exp (-4) / 4 := by ring
  have hCamp' := hCamp (rhoN (N : ℝ)) (rhoN_pos hN) (rhoN_lt_one hN)
  rw [coneBall_xN (N : ℝ)] at hCamp'
  have hInt := integral_large_lower_of_isRep hN hτ hUrep hCamp'.1
  have hI0 : 0 ≤ ∫ y in Metric.ball (xN (N : ℝ)) (rhoN (N : ℝ)),
      ((D2Op.ss (β := betaHalf) 0 0).eval U y - τ) ^ 2 := by
    apply setIntegral_nonneg Metric.isOpen_ball.measurableSet
    intro y hy
    exact sq_nonneg _
  have hsqrtLI : Real.sqrt L ≤ Real.sqrt (∫ y in Metric.ball (xN (N : ℝ)) (rhoN (N : ℝ)),
      ((D2Op.ss (β := betaHalf) 0 0).eval U y - τ) ^ 2) := by
    apply Real.sqrt_le_sqrt
    exact hInt
  have hrho4 : rhoN (N : ℝ) ^ 4 ≤ 1 :=
    pow_le_one₀ (rhoN_pos hN).le (rhoN_lt_one hN).le
  have hinv : 1 ≤ (rhoN (N : ℝ) ^ 4)⁻¹ :=
    (one_le_inv₀ (pow_pos (rhoN_pos hN) 4)).mpr hrho4
  have hIle : (∫ y in Metric.ball (xN (N : ℝ)) (rhoN (N : ℝ)),
      ((D2Op.ss (β := betaHalf) 0 0).eval U y - τ) ^ 2) ≤
      (rhoN (N : ℝ) ^ 4)⁻¹ * ∫ y in Metric.ball (xN (N : ℝ)) (rhoN (N : ℝ)),
        ((D2Op.ss (β := betaHalf) 0 0).eval U y - τ) ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right hinv hI0
  have hsqrt : Real.sqrt L ≤ Real.sqrt ((rhoN (N : ℝ) ^ 4)⁻¹ *
      ∫ y in Metric.ball (xN (N : ℝ)) (rhoN (N : ℝ)),
        ((D2Op.ss (β := betaHalf) 0 0).eval U y - τ) ^ 2) :=
    hsqrtLI.trans (Real.sqrt_le_sqrt hIle)
  have hpow : rhoN (N : ℝ) ^ α ≤ 1 :=
    Real.rpow_le_one (rhoN_pos hN).le (rhoN_lt_one hN).le hα.le
  have hKrho : K * rhoN (N : ℝ) ^ α ≤ K := by
    simpa using mul_le_mul_of_nonneg_left hpow hK
  have hsqrtK : Real.sqrt L ≤ K := hsqrt.trans (hCamp'.2.trans hKrho)
  have hKlt : K < Real.sqrt L :=
    hKupper.trans_lt (hprodN.trans_le (min_le_right _ _))
  exact (not_lt_of_ge hsqrtK) hKlt

end ConicalKahler.Sobolev.M9Radius
