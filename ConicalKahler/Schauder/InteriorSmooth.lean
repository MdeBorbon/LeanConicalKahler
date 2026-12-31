module

public import ConicalKahler.Schauder.Regularity

/-!
# Interior smoothness of weak solutions in the flat model (empty cone set)

`M9.contDiffOn_three_coord_empty` upgrades a `C²` representative of a weak solution with
`C^∞` right-hand side to `C³`. This file bootstraps that step to all orders, proving Weyl-type
interior regularity `C^∞` for weak solutions on an open set of `EuclideanSpace ℝ (Fin d)` when
the right-hand side is `C^∞` and the coefficient field is the identity (`IsEmpty κ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.InteriorSmooth

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The tangential derivative of a weak solution with smooth right-hand side is again a weak
solution with smooth right-hand side, in a smaller ball.  This packages the first half of
`M9.contDiffOn_two_directional_of_tangential`. -/
lemma exists_weakSolution_directional_empty [NeZero d] [IsEmpty κ]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) {Ω U : Set 𝔼} {x : 𝔼} {r h₀ : ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hr : 0 < r) (hh₀ : 0 < h₀)
    (hroomU : cthickening h₀ (closure U) ⊆ Ω)
    (hroomV : cthickening h₀ (closure (ball x r)) ⊆ U)
    (hVΩ : closedBall x r ⊆ Ω)
    {f : 𝔼 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {F : Lp ℝ 2 (volume.restrict Ω)} (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] f)
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    {u : 𝔼 → ℝ} (huv : (v.fst : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] u)
    (hu1 : ContDiffOn ℝ 1 u Ω) (k : Fin d) :
    ∃ (w : L2Pair volume (ball x r)) (Df : Lp ℝ 2 (volume.restrict (ball x r))),
      w ∈ W12 volume (ball x r) ∧
      (coneCoeff β e).IsWeakSolution Df w ∧
      (Df : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x r)]
        (fun y => fderiv ℝ f y (EuclideanSpace.single k 1)) ∧
      (w.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x r)]
        (fun y => fderiv ℝ u y (EuclideanSpace.single k 1)) := by
  have hVball : ball x r ⊆ Ω := Metric.ball_subset_closedBall.trans hVΩ
  have hVc : IsCompact (closure (ball x r)) :=
    (isCompact_closedBall x r).of_isClosed_subset _root_.isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hA : ∀ (t : ℝ) (y : 𝔼), (coneCoeff β e).A (y + t • ek k) = (coneCoeff β e).A y := by
    intro t y
    rw [m5_coneCoeff_A_empty, m5_coneCoeff_A_empty]
  obtain ⟨C, hCpos, hC⟩ := tangential_regularity (c := coneCoeff β e)
    hΩ hΩb hU Metric.isOpen_ball hVc hh₀ hroomU hroomV hA
  obtain ⟨w, hwW, hdir, hb₁, hb₂⟩ := hC F v hv
  let vV : L2Pair volume (ball x r) := L2Pair.restrict hVball v
  let FV : Lp ℝ 2 (volume.restrict (ball x r)) := restrictLp hVball F
  have huvV : (vV.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x r)] u := by
    have h0 := restrictLp_ae hVball v.fst
    have h1 := ae_restrict_of_ae_restrict_of_subset hVball huv
    filter_upwards [h0, h1] with y hy0 hy1
    simpa [vV] using hy0.trans hy1
  have hFV : (FV : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x r)] f := by
    have h0 := restrictLp_ae hVball F
    have h1 := ae_restrict_of_ae_restrict_of_subset hVball hF
    filter_upwards [h0, h1] with y hy0 hy1
    simpa [FV] using hy0.trans hy1
  have hdirV : Sobolev.Euclidean.HasWeakPartialDeriv k
      (w.fst : 𝔼 → ℝ) (vV.fst : 𝔼 → ℝ) (ball x r) := by
    apply M9.hasWeakPartialDeriv_congr_function_ae (g := (vV.fst : 𝔼 → ℝ)) ?_ hdir
    have h0 := restrictLp_ae hVball v.fst
    filter_upwards [h0] with y hy
    simpa [vV] using hy.symm
  have hvV : (coneCoeff β e).IsWeakSolution FV vV := by
    simpa [vV, FV] using hv.restrict hVball
  have hdf_smooth : ContDiffOn ℝ ∞
      (fun y => fderiv ℝ f y (EuclideanSpace.single k 1)) Ω :=
    (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hdf_mem : MemLp (fun y => fderiv ℝ f y (EuclideanSpace.single k 1)) 2
      (volume.restrict (ball x r)) :=
    m5_memLp_ball_of_continuousOn hr (hdf_smooth.continuousOn.mono hVΩ)
  let Df : Lp ℝ 2 (volume.restrict (ball x r)) := hdf_mem.toLp _
  have hDf : (Df : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x r)]
      fun y => fderiv ℝ f y (EuclideanSpace.single k 1) := by
    simpa [Df] using hdf_mem.coeFn_toLp
  have hfV1 : ContDiffOn ℝ 1 f (ball x r) := (hf.mono hVball).of_le (by norm_num)
  have hwSol : (coneCoeff β e).IsWeakSolution Df w :=
    M9.isWeakSolution_directional_empty β e Metric.isOpen_ball hvV.1 hwW hdirV hvV hFV hDf hfV1
  have hdirU : Sobolev.Euclidean.HasWeakPartialDeriv k
      (w.fst : 𝔼 → ℝ) u (ball x r) :=
    M9.hasWeakPartialDeriv_congr_function_ae huvV hdirV
  have huV1 : ContDiffOn ℝ 1 u (ball x r) := hu1.mono hVball
  have hclassical := M9.hasWeakPartialDeriv_of_contDiffOn Metric.isOpen_ball huV1 k
  have huD : ContDiffOn ℝ 0 (fderiv ℝ u) Ω := hu1.fderiv_of_isOpen hΩ (by norm_num)
  have hducontClosed : ContinuousOn (fun y => fderiv ℝ u y (EuclideanSpace.single k 1))
      (closedBall x r) := (huD.continuousOn.clm_apply continuousOn_const).mono hVΩ
  have hdu_mem : MemLp (fun y => fderiv ℝ u y (EuclideanSpace.single k 1)) 2
      (volume.restrict (ball x r)) := m5_memLp_ball_of_continuousOn hr hducontClosed
  have hae : (w.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball x r)]
      fun y => fderiv ℝ u y (EuclideanSpace.single k 1) :=
    Sobolev.Euclidean.HasWeakPartialDeriv.ae_eq Metric.isOpen_ball hdirU hclassical
      ((Lp.memLp w.fst).locallyIntegrable (by norm_num))
      (hdu_mem.locallyIntegrable (by norm_num))
  exact ⟨w, Df, hwW, hwSol, hDf, hae⟩


/-- **Bootstrap step.**  In the flat model (`IsEmpty κ`), if `u` is `C^n` (`n ≥ 2`) on an open
set `Ω`, represents a weak solution of `-Δ u = f` with `f` of class `C^∞`, then `u` is
`C^{n+1}` on `Ω`. -/
theorem contDiffOn_succ_of_weakSolution_empty [NeZero d] [IsEmpty κ]
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∀ (j : ℕ) {Ω : Set 𝔼}, IsOpen Ω → ∀ {u f : 𝔼 → ℝ},
      ContDiffOn ℝ (2 + j) u Ω → ContDiffOn ℝ ∞ f Ω →
      ∀ {F : Lp ℝ 2 (volume.restrict Ω)}, (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] f →
      ∀ {v : L2Pair volume Ω}, (coneCoeff β e).IsWeakSolution F v →
      (v.fst : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] u → ContDiffOn ℝ (2 + j + 1) u Ω := by
  intro j
  induction j with
  | zero =>
    intro Ω hΩ u f hu hf F hF v hv huv
    have h := M9.contDiffOn_three_coord_empty hd β hβ e hΩ hu hf hF hv huv
    have h' : (2 + ((0:ℕ) : WithTop ℕ∞) + 1 : WithTop ℕ∞) = 3 := by decide
    simpa only [h'] using h
  | succ j ih =>
    intro Ω hΩ u f hu hf F hF v hv huv
    have hloc : ∀ k : Fin d, ContDiffOn ℝ ((2 + j : ℕ) + 1)
        (fun y => fderiv ℝ u y (EuclideanSpace.single k 1)) Ω := by
      intro k
      apply contDiffOn_of_locally_contDiffOn
      intro x hx
      obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hΩ x hx
      let U : Set 𝔼 := Metric.ball x (R / 2)
      have hR2 : 0 < R / 2 := by positivity
      have hR4 : 0 < R / 4 := by positivity
      have hUsub : closure U ⊆ Metric.ball x R := by
        refine Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball ?_)
        linarith
      have hVsubU : closure (Metric.ball x (R / 4)) ⊆ U := by
        refine Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball ?_)
        linarith
      have hUc : IsCompact (closure U) :=
        (isCompact_closedBall x (R / 2)).of_isClosed_subset _root_.isClosed_closure
          Metric.closure_ball_subset_closedBall
      have hVc : IsCompact (closure (Metric.ball x (R / 4))) :=
        (isCompact_closedBall x (R / 4)).of_isClosed_subset _root_.isClosed_closure
          Metric.closure_ball_subset_closedBall
      obtain ⟨hU0, hU0pos, hUroom⟩ :=
        hUc.exists_cthickening_subset_open Metric.isOpen_ball hUsub
      obtain ⟨hV0, hV0pos, hVroom⟩ :=
        hVc.exists_cthickening_subset_open Metric.isOpen_ball hVsubU
      let h₀ : ℝ := min hU0 hV0
      have hh₀ : 0 < h₀ := lt_min hU0pos hV0pos
      have hroomU : cthickening h₀ (closure U) ⊆ Metric.ball x R :=
        (cthickening_mono (min_le_left _ _) _).trans hUroom
      have hroomV : cthickening h₀ (closure (Metric.ball x (R / 4))) ⊆ U :=
        (cthickening_mono (min_le_right _ _) _).trans hVroom
      have hVΩ : closedBall x (R / 4) ⊆ Metric.ball x R :=
        Metric.closedBall_subset_ball (by linarith)
      let vR : L2Pair volume (Metric.ball x R) := L2Pair.restrict hRsub v
      let FR : Lp ℝ 2 (volume.restrict (Metric.ball x R)) := restrictLp hRsub F
      have hFR : (FR : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball x R)] f := by
        have h0 := restrictLp_ae hRsub F
        have h1 := ae_restrict_of_ae_restrict_of_subset hRsub hF
        filter_upwards [h0, h1] with y hy0 hy1
        simpa [FR] using hy0.trans hy1
      have huvR : (vR.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball x R)] u := by
        have h0 := restrictLp_ae hRsub v.fst
        have h1 := ae_restrict_of_ae_restrict_of_subset hRsub huv
        filter_upwards [h0, h1] with y hy0 hy1
        simpa [vR] using hy0.trans hy1
      have hvR : (coneCoeff β e).IsWeakSolution FR vR := by
        simpa [vR, FR] using hv.restrict hRsub
      have huR : ContDiffOn ℝ ((2 + j : ℕ) + 1) u (Metric.ball x R) := by
        have h : ContDiffOn ℝ (2 + (j + 1)) u (Metric.ball x R) := hu.mono hRsub
        simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc] using h
      have huR1 : ContDiffOn ℝ 1 u (Metric.ball x R) :=
        huR.of_le (by
          have hle : (1 : ℕ) ≤ 2 + j + 1 := by omega
          exact_mod_cast hle)
      obtain ⟨w, Df, hwW, hwSol, hDf, hwae⟩ :=
        exists_weakSolution_directional_empty β e Metric.isOpen_ball Metric.isBounded_ball
          Metric.isOpen_ball hR4 hh₀ hroomU hroomV hVΩ (hf.mono hRsub) hFR hvR huvR
          huR1 k
      have hf' : ContDiffOn ℝ ∞
          (fun y => fderiv ℝ f y (EuclideanSpace.single k 1)) (Metric.ball x (R / 4)) := by
        have h := ((hf.fderiv_of_isOpen hΩ (by simp)).clm_apply
          (contDiffOn_const (c := EuclideanSpace.single k 1)) : ContDiffOn ℝ ∞
            (fun y => fderiv ℝ f y (EuclideanSpace.single k 1)) Ω)
        exact h.mono (fun y hy => hRsub (Metric.ball_subset_ball (by linarith) hy))
      have hu' : ContDiffOn ℝ (2 + j)
          (fun y => fderiv ℝ u y (EuclideanSpace.single k 1)) (Metric.ball x (R / 4)) := by
        have hfd : ContDiffOn ℝ (2 + j) (fderiv ℝ u) Ω :=
          hu.fderiv_of_isOpen hΩ (le_rfl)
        have h := hfd.clm_apply (contDiffOn_const (c := EuclideanSpace.single k 1))
        exact h.mono (fun y hy => hRsub (Metric.ball_subset_ball (by linarith) hy))
      have hstep := ih (Ω := Metric.ball x (R / 4)) Metric.isOpen_ball
        (u := fun y => fderiv ℝ u y (EuclideanSpace.single k 1))
        (f := fun y => fderiv ℝ f y (EuclideanSpace.single k 1))
        hu' hf' (F := Df) hDf (v := w) hwSol hwae
      refine ⟨Metric.ball x (R / 4), Metric.isOpen_ball, Metric.mem_ball_self hR4, ?_⟩
      exact hstep.mono (fun y hy => hy.2)
    have hD : ContDiffOn ℝ ((2 + j : ℕ) + 1) (fderiv ℝ u) Ω := by
      rw [contDiffOn_clm_apply]
      intro y
      have heq : (fun x => fderiv ℝ u x y) =
          (fun x => ∑ k : Fin d, y k * fderiv ℝ u x (EuclideanSpace.single k 1)) := by
        funext x
        exact fderiv_eq_sum_coord x y
      rw [heq]
      exact ContDiffOn.sum fun k _ => contDiffOn_const.mul (hloc k)
    have hdiff : DifferentiableOn ℝ u Ω := by
      have hne : ((2 + j : ℕ) + 1 : WithTop ℕ∞) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (2 + j)
      exact hu.differentiableOn hne
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨hdiff, by simp, ?_⟩
    exact hD


/-- **Weyl regularity in the flat model.**  A weak solution on an open set with `C^∞` right-hand
side has a `C^∞` representative. -/
theorem exists_contDiffOn_infty_empty [NeZero d] [IsEmpty κ]
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : 𝔼 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {F : Lp ℝ 2 (volume.restrict Ω)} (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] f)
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) :
    ∃ u : 𝔼 → ℝ, ContDiffOn ℝ ∞ u Ω ∧ (v.fst : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] u := by
  let fm : RealConeModel κ ι → ℝ := fun y => f (coordIso e y)
  have hFm : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => fm ((coordIso e).symm x) := by
    filter_upwards [hF] with x hx
    simpa [fm] using hx
  have hfm : ContDiffOn ℝ ∞ fm (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
    have hmaps : MapsTo (coordIso e) (coordIso e ⁻¹' Ω ∩ regularModel κ ι) Ω :=
      fun y hy => hy.1
    have hcomp := hf.comp (coordIso e).contDiff.contDiffOn hmaps
    simpa [fm, Function.comp_def] using hcomp
  have hopen : IsOpen (coordIso e ⁻¹' Ω ∩ regularModel κ ι) :=
    (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel
  obtain ⟨U, hUrep⟩ := exists_isRep_empty (κ := κ) (ι := ι) (d := d) hd β hβ e hΩ
    (α := (1 : ℝ) / 2) (by norm_num) (by norm_num) (f := fm)
    (fun y hy => M9.exists_local_holder_of_contDiffOn hopen hfm (by norm_num) y hy)
    hFm hv
  let u : 𝔼 → ℝ := fun x => U ((coordIso e).symm x)
  have huv : (v.fst : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] u := by
    simpa [u] using hUrep.ae_eq
  have hu2 : ContDiffOn ℝ 2 u Ω := by
    have hmaps : MapsTo (coordIso e).symm Ω (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
      intro x hx
      refine ⟨?_, ?_⟩
      · simpa using hx
      · rw [m5_regularModel_empty]
        exact mem_univ _
    have hcomp := hUrep.contDiffOn.comp (coordIso e).symm.contDiff.contDiffOn hmaps
    simpa [u, Function.comp_def] using hcomp
  have hall : ∀ j : ℕ, ContDiffOn ℝ ((2 : WithTop ℕ∞) + (j : WithTop ℕ∞)) u Ω := by
    intro j
    induction j with
    | zero => simpa using hu2
    | succ j ih =>
        have hstep := contDiffOn_succ_of_weakSolution_empty (κ := κ) (ι := ι) (d := d)
          hd β hβ e j hΩ ih hf hF hv huv
        have he : ((2 : WithTop ℕ∞) + ((j + 1 : ℕ) : WithTop ℕ∞)) =
            (2 + (j : WithTop ℕ∞) + 1) := by push_cast; ring
        rw [he]
        exact hstep
  refine ⟨u, contDiffOn_infty.mpr ?_, huv⟩
  intro n
  by_cases hn : n ≤ 2
  · have hle : (n : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hn
    exact hu2.of_le hle
  · have h2n : 2 ≤ n := le_of_not_ge hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2n
    have hcast : ((2 + j : ℕ) : WithTop ℕ∞) = (2 : WithTop ℕ∞) + (j : WithTop ℕ∞) := by
      push_cast; ring
    rw [hcast]
    exact hall j


/-! ### Interior `C^∞` regularity for cone coefficient fields off the singular set -/

/-- Right-hand sides on the real cone model that are `C^∞` on the regular part. -/
def SwarmSmoothRhs (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼}
    (f : RealConeModel κ ι → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι)

lemma swarmSmoothRhs_rotate (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼}
    {f : RealConeModel κ ι → ℝ} (hf : SwarmSmoothRhs e (Ω := Ω) f) (a : κ) (t : ℝ) :
    SwarmSmoothRhs e (Ω := rotE e a t ⁻¹' Ω) (fun y => f (coneRot (ι := ι) a t y)) := by
  simpa [SwarmSmoothRhs] using swarmContDiffOn_coneRot (n := ∞) e hf a t

/-- The predicate of the `C^∞` induction over the number of cone factors. -/
def SwarmSmoothRepStatement {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d] (n : WithTop ℕ∞) : Prop :=
  ∀ (β : κ → ConeAngle) (_hβ : ∀ a, (β a).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ} (hf : SwarmSmoothRhs e (Ω := Ω) f)
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v),
    ∃ U, IsRep e v U ∧ ContDiffOn ℝ n U (coordIso e ⁻¹' Ω ∩ regularModel κ ι)

set_option maxHeartbeats 2000000 in
lemma swarm_local_rep_step_smooth {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d] [Nonempty κ] {n : WithTop ℕ∞}
    (hn : 2 ≤ n)
    (IH : ∀ {κ' ι' : Type} [Fintype κ'] [Fintype ι'] [DecidableEq κ'] [DecidableEq ι'],
      Fintype.card κ' < Fintype.card κ → SwarmSmoothRepStatement (d := d) n (κ := κ') (ι := ι'))
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ} (hf : SwarmSmoothRhs e (Ω := Ω) f)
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
  have hf' : SwarmSmoothRhs e (Ω := Ω') f' := by
    simpa [f', L, Ω'] using swarmSmoothRhs_rotate e hf b t
  let e' := Classical.choice (swarm_flattenIndexEquiv b e)
  obtain ⟨r, hr, Fflat, vflat, hBsub, hsB, himageOpen, hvflat, hFflat_ae,
    hvflat_ae, hQΦ, hQΨ⟩ :=
    swarm_flatten_prepare (e := e) (e' := e') (β := β) (b := b) (hβ b)
      hΩ'open hv' hy'Ω hyslit
  let B : Set 𝔼 := Metric.ball (coordIso e y') r
  change B ⊆ Ω' at hBsub
  change ∀ x ∈ B, ((coordIso e).symm x).cone b ∈ Complex.slitPlane at hsB
  change IsOpen (swarmPhi e β b e' '' B) at himageOpen
  have hFflat : (Fflat : 𝔼 → ℝ) =ᵐ[volume.restrict (swarmPhi e β b e' '' B)]
      fun z => swarmFlatRhs β b f' ((coordIso e').symm z) := by
    exact swarm_flatRhs_ae (e := e) (e' := e') (β := β) (b := b) (hβ b)
      hΩ'open hF' Metric.isOpen_ball himageOpen hBsub hsB hFflat_ae
  have hfflat : SwarmSmoothRhs e'
      (Ω := swarmPhi e β b e' '' B) (swarmFlatRhs β b f') := by
    simpa [SwarmSmoothRhs] using
      swarm_flatRhs_smooth_on_image (e := e) (β := β) (b := b) (hβ b)
        hΩ'open hf' hBsub hsB
  have hcardlt : Fintype.card {a : κ // a ≠ b} < Fintype.card κ := by
    rw [swarm_card_cone_ne]
    have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr inferInstance
    omega
  obtain ⟨Uflat, hUflat, hUflatreg⟩ :=
    (IH (κ' := {a : κ // a ≠ b}) (ι' := ι ⊕ Fin 2) hcardlt)
      (fun a => β a.1) (fun a => hβ a.1) e' himageOpen hfflat hFflat hvflat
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
theorem swarm_exists_rep_of_smooth {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d] {n : WithTop ℕ∞} (hn : 2 ≤ n) (hnle : n ≤ (∞ : WithTop ℕ∞))
    (hd : 2 ≤ d) : SwarmSmoothRepStatement (d := d) n (κ := κ) (ι := ι) := by
  induction hcard : Fintype.card κ using Nat.strong_induction_on generalizing κ ι with
  | h m ih =>
    unfold SwarmSmoothRepStatement
    intro β hβ e Ω hΩ f hf F hF v hv
    cases isEmpty_or_nonempty κ with
    | inl hκ =>
      letI := hκ
      have hfe : ContDiffOn ℝ ∞ (fun x => f ((coordIso e).symm x)) Ω := by
        have hmaps : MapsTo (coordIso e).symm Ω (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
          intro x hx
          refine ⟨?_, ?_⟩
          · simpa using hx
          · rw [m5_regularModel_empty]
            exact mem_univ _
        have h := hf.comp (coordIso e).symm.contDiff.contDiffOn hmaps
        simpa [Function.comp_def, SwarmSmoothRhs] using h
      have hβlt : ∀ a, (β a).beta < 1 := fun a => (IsEmpty.false a).elim
      obtain ⟨u, huTop, huv⟩ := exists_contDiffOn_infty_empty (κ := κ) (ι := ι) (d := d)
        hd β hβlt e hΩ hfe hF hv
      have hUtop : ContDiffOn ℝ ∞ (fun y => u (coordIso e y))
          (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
        have hmaps : MapsTo (coordIso e) (coordIso e ⁻¹' Ω ∩ regularModel κ ι) Ω :=
          fun y hy => hy.1
        have h := huTop.comp (coordIso e).contDiff.contDiffOn hmaps
        simpa [Function.comp_def] using h
      refine ⟨fun y => u (coordIso e y), ⟨?_, ?_⟩, ?_⟩
      · filter_upwards [huv] with x hx
        simpa using hx
      · exact hUtop.of_le (WithTop.coe_le_coe.mpr le_top)
      · exact hUtop.of_le hnle
    | inr hκ =>
      letI := hκ
      have IH : ∀ {κ' ι' : Type} [Fintype κ'] [Fintype ι']
          [DecidableEq κ'] [DecidableEq ι'],
          Fintype.card κ' < Fintype.card κ →
            SwarmSmoothRepStatement (d := d) n (κ := κ') (ι := ι') := by
        intro κ' ι' instκ' instι' instDκ' instDι' hlt
        exact ih (Fintype.card κ') (by rwa [← hcard]) (κ := κ') (ι := ι') rfl
      have hlocal := swarm_local_rep_step_smooth (n := n) hn IH β hβ e hΩ hf hF hv
      obtain ⟨U, hU, hUreg⟩ := swarm_glue_local hΩ hn (fun y => hlocal y.1 y.2)
      exact ⟨U, hU, hUreg⟩

/-- **Interior `C^∞` regularity of weak solutions off the singular set.**  For cone coefficient
fields with all angles `< 1` and a right-hand side `C^∞` on the regular part, every weak solution
has a representative `U` that is `C^∞` on the regular part (and `C²` globally there, i.e. `IsRep`). -/
theorem exists_isRep_contDiffOn_infty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta ≤ 1) (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ}
    (hf : ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι))
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) :
    ∃ U, IsRep e v U ∧ ContDiffOn ℝ ∞ U (coordIso e ⁻¹' Ω ∩ regularModel κ ι) :=
  swarm_exists_rep_of_smooth (κ := κ) (ι := ι) (d := d) (n := (∞ : WithTop ℕ∞))
    (WithTop.coe_le_coe.mpr le_top) le_rfl hd β hβ e hΩ hf hF hv

/-- **Weyl lemma for weakly harmonic functions on the cone model**: a weakly harmonic function
(weak solution with right-hand side `0`) is `C^∞` on the regular part, with `IsRep` representative. -/
theorem exists_isRep_contDiffOn_infty_of_isWeakSolution_zero [NeZero d] (hd : 2 ≤ d)
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta ≤ 1) (e : RealConeIndex κ ι ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution 0 v) :
    ∃ U, IsRep e v U ∧ ContDiffOn ℝ ∞ U (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
  refine exists_isRep_contDiffOn_infty hd β hβ e hΩ
    (f := fun _ => (0 : ℝ)) (contDiffOn_const) (F := 0) ?_ hv
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
  simpa using hx


/-- Every `C²` representative of a weak solution with `C^∞` right-hand side is automatically
`C^∞` on the regular part.  This is the all-order strengthening of `IsRep.contDiffOn_three`. -/
theorem IsRep.contDiffOn_infty [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta ≤ 1) (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ}
    (hf : ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι))
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    ContDiffOn ℝ ∞ U (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
  obtain ⟨V, hVrep, hVtop⟩ := exists_isRep_contDiffOn_infty hd β hβ e hΩ hf hF hv
  exact hVtop.congr (fun y hy => (swarm_IsRep_eqOn hΩ hU hVrep y hy))

end ConicalKahler.Sobolev.InteriorSmooth
