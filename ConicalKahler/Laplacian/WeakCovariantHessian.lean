module

public import ConicalKahler.Schauder.HessianVertexGeneralAux
public import ConicalKahler.Laplacian.IntrinsicHessianOps
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open Filter Topology MeasureTheory Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.WeakCovariant

open RealConeModel
open ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M2VertexLimit
open ConicalKahler.IntrinsicHessian
open ConicalKahler.IntrinsicHessianOps
open ConicalKahler.Sobolev.SwarmM2
open ConicalKahler.Sobolev.SwarmM6

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- A smooth test function on the regular locus, compactly supported in `Ω ∩ regularModel`.
Only smoothness on the regular locus is required; this makes the class stable under `frameD`
and `adjFrame`. -/
def RegularTest (Ω : Set (RealConeModel κ ι)) (φ : RealConeModel κ ι → ℝ) : Prop :=
  ContDiffOn ℝ ∞ φ (regularModel κ ι) ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ Ω ∩ regularModel κ ι

lemma RegularTest.of_global {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφreg : tsupport φ ⊆ Ω ∩ regularModel κ ι) : RegularTest Ω φ :=
  ⟨hφ.contDiffOn, hφs, hφreg⟩

/-- A function continuous on the regular locus and supported there is continuous globally.
Outside the regular locus it is locally zero because its topological support is contained there. -/
lemma continuous_of_regular_support {f : RealConeModel κ ι → ℝ}
    (hf : ContinuousOn f (regularModel κ ι))
    (hsub : tsupport f ⊆ regularModel κ ι) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ regularModel κ ι
  · exact hf.continuousAt (isOpen_regularModel.mem_nhds hy)
  · have hy' : y ∉ tsupport f := fun h => hy (hsub h)
    have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
    have hev : f =ᶠ[𝓝 y] 0 := by
      filter_upwards [hopen.mem_nhds hy'] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    exact continuousAt_const.congr_of_eventuallyEq hev

lemma memLp_of_regular_support {Ω : Set (RealConeModel κ ι)} {f : RealConeModel κ ι → ℝ}
    (hf : ContinuousOn f (regularModel κ ι)) (hcomp : HasCompactSupport f)
    (hsub : tsupport f ⊆ regularModel κ ι) :
    MemLp f 2 (volume.restrict Ω) :=
  ((continuous_of_regular_support hf hsub).memLp_of_hasCompactSupport hcomp).mono_measure
    Measure.restrict_le_self

lemma RegularTest.memLp {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) : MemLp φ 2 (volume.restrict Ω) :=
  memLp_of_regular_support hφ.1.continuousOn hφ.2.1 (hφ.2.2.trans inter_subset_right)

lemma tsupport_frameD_subset (β : κ → ConeAngle) (k : ConeVar κ ι)
    (φ : RealConeModel κ ι → ℝ) :
    tsupport (frameD β k φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro y hy
  by_contra hy'
  exact hy (frameD_eq_zero_of_notMem_tsupport β k hy')

lemma regularTest_frameD {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) (β : κ → ConeAngle) (k : ConeVar κ ι) :
    RegularTest Ω (frameD β k φ) := by
  rcases hφ with ⟨hφsmooth, hφcomp, hφreg⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiffOn_infty] at hφsmooth ⊢
    intro n
    exact contDiffOn_frameD β k (n := n) (hφsmooth (n + 1))
  · exact IsCompact.of_isClosed_subset hφcomp.isCompact
      (isClosed_tsupport (frameD β k φ)) (tsupport_frameD_subset β k φ)
  · exact (tsupport_frameD_subset β k φ).trans hφreg

lemma regularTest_adjFrame {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) (β : κ → ConeAngle) (k : ConeVar κ ι) :
    RegularTest Ω (adjFrame β k φ) := by
  rcases hφ with ⟨hφsmooth, hφcomp, hφreg⟩
  have hframe : ContDiffOn ℝ ∞ (frameD β k φ) (regularModel κ ι) := by
    rw [contDiffOn_infty] at hφsmooth ⊢
    intro n
    exact contDiffOn_frameD β k (n := n) (hφsmooth (n + 1))
  have hdiv : ContDiffOn ℝ ∞ (fun y => divFrame β k y * φ y) (regularModel κ ι) :=
    (contDiffOn_divFrame β k).mul hφsmooth
  refine ⟨?_, ?_, ?_⟩
  · change ContDiffOn ℝ ∞
      (fun y => frameD β k φ y + divFrame β k y * φ y) (regularModel κ ι)
    exact hframe.add hdiv
  · exact IsCompact.of_isClosed_subset hφcomp.isCompact
      (isClosed_tsupport (adjFrame β k φ)) (tsupport_adjFrame_subset β k φ)
  · exact (tsupport_adjFrame_subset β k φ).trans hφreg

/-- The Levi-Civita connection coefficients in the orthonormal frame, transported from polar
coordinates to the real model. -/
noncomputable def connCoeff (_β : κ → ConeAngle) (i j m : ConeVar κ ι) :
    RealConeModel κ ι → ℝ :=
  match i, j, m with
  | .θ a, .r b, .θ d =>
      if a = b ∧ b = d then (fun y => ‖y.cone a‖⁻¹) else (fun _ => 0)
  | .θ a, .θ b, .r d =>
      if a = b ∧ b = d then (fun y => -‖y.cone a‖⁻¹) else (fun _ => 0)
  | _, _, _ => (fun _ => 0)

lemma connCoeff_eq_frameConn (β : κ → ConeAngle) (i j m : ConeVar κ ι)
    (y : RealConeModel κ ι) :
    connCoeff β i j m y = frameConn β i j m (polarOf y) := by
  cases i <;> cases j <;> cases m <;>
    simp [connCoeff, frameConn, polarOf] <;> split_ifs <;> simp_all

/-- `du (nabla_{E_i} E_j)`, expressed in the weak frame gradient `G`. -/
noncomputable def connAction (_β : κ → ConeAngle) (i j : ConeVar κ ι)
    (G : ConeVar κ ι → RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  match i, j with
  | .θ a, .r b => if a = b then ‖y.cone a‖⁻¹ * G (.θ a) y else 0
  | .θ a, .θ b => if a = b then (-‖y.cone a‖⁻¹) * G (.r a) y else 0
  | _, _ => 0

lemma connAction_eq_sum_connCoeff (β : κ → ConeAngle) (i j : ConeVar κ ι)
    (G : ConeVar κ ι → RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    connAction β i j G y = ∑ m, connCoeff β i j m y * G m y := by
  classical
  cases i with
  | r a =>
      cases j <;> simp only [connAction]
      all_goals
        symm
        apply Finset.sum_eq_zero
        intro m _
        cases m <;> simp [connCoeff]
  | s i =>
      cases j <;> simp only [connAction]
      all_goals
        symm
        apply Finset.sum_eq_zero
        intro m _
        cases m <;> simp [connCoeff]
  | θ a =>
      cases j with
      | r b =>
          by_cases h : a = b
          · subst b
            simp only [connAction]
            symm
            rw [Finset.sum_eq_single (.θ a)]
            · simp [connCoeff]
            · intro m _ hm
              cases m with
              | r c => simp [connCoeff]
              | θ c =>
                  by_cases hca : a = c
                  · subst c
                    exact (hm rfl).elim
                  · simp [connCoeff, hca]
              | s i => simp [connCoeff]
            · intro hmem
              simp at hmem
          · simp only [connAction, ite_eq_right h]
            symm
            apply Finset.sum_eq_zero
            intro m _
            cases m <;> simp [connCoeff, h]
      | θ b =>
          by_cases h : a = b
          · subst b
            simp only [connAction]
            symm
            rw [Finset.sum_eq_single (.r a)]
            · simp [connCoeff]
            · intro m _ hm
              cases m with
              | r c =>
                  by_cases hca : a = c
                  · subst c
                    exact (hm rfl).elim
                  · simp [connCoeff, hca]
              | θ c => simp [connCoeff]
              | s i => simp [connCoeff]
            · intro hmem
              simp at hmem
          · simp only [connAction, ite_eq_right h]
            symm
            apply Finset.sum_eq_zero
            intro m _
            cases m <;> simp [connCoeff, h]
      | s i =>
          simp only [connAction]
          symm
          apply Finset.sum_eq_zero
          intro m _
          cases m <;> simp [connCoeff]

/-- The connection action is precisely the sum of the transported `frameConn` coefficients. -/
lemma connAction_eq_sum (β : κ → ConeAngle) (i j : ConeVar κ ι)
    (G : ConeVar κ ι → RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) :
    connAction β i j G y = ∑ m, frameConn β i j m (polarOf y) * G m y := by
  rw [connAction_eq_sum_connCoeff]
  apply Finset.sum_congr rfl
  intro m _
  rw [connCoeff_eq_frameConn]

lemma contDiffOn_connCoeff (β : κ → ConeAngle) (i j m : ConeVar κ ι) :
    ContDiffOn ℝ ∞ (connCoeff β i j m) (regularModel κ ι) := by
  have hinv (a : κ) : ContDiffOn ℝ ∞
      (fun y : RealConeModel κ ι => ‖y.cone a‖⁻¹) (regularModel κ ι) := by
    change ContDiffOn ℝ ∞ (divFrame β (.r a)) (regularModel κ ι)
    exact contDiffOn_divFrame β (.r a)
  unfold connCoeff
  cases i <;> cases j <;> cases m
  all_goals dsimp
  all_goals (try split_ifs)
  all_goals
    first
      | exact contDiffOn_const
      | simpa using hinv _
      | simpa using (hinv _).neg

lemma regularTest_connCoeff {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) (β : κ → ConeAngle) (i j m : ConeVar κ ι) :
    RegularTest Ω (fun y => connCoeff β i j m y * φ y) := by
  rcases hφ with ⟨hφsmooth, hφcomp, hφreg⟩
  have hsub : tsupport (fun y => connCoeff β i j m y * φ y) ⊆ tsupport φ :=
    tsupport_mul_subset_right
  refine ⟨(contDiffOn_connCoeff β i j m).mul hφsmooth, ?_, hsub.trans hφreg⟩
  exact IsCompact.of_isClosed_subset hφcomp.isCompact
    (isClosed_tsupport (fun y => connCoeff β i j m y * φ y)) hsub

/-- Extend an `L²` product on `Ω` by zero outside `Ω`. -/
lemma integrable_mul_of_memLp_of_tsupport_subset {Ω : Set (RealConeModel κ ι)}
    (hΩ : MeasurableSet Ω) {f g : RealConeModel κ ι → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (hsub : tsupport (fun y => f y * g y) ⊆ Ω) :
    Integrable (fun y => f y * g y) := by
  have h : Integrable (f * g) (volume.restrict Ω) := hf.integrable_mul hg
  have hi : Integrable (Ω.indicator (f * g)) volume :=
    IntegrableOn.integrable_indicator h hΩ
  refine hi.congr ?_
  filter_upwards with y
  by_cases hy : y ∈ Ω
  · simp [hy, Pi.mul_apply]
  · have hy' : y ∉ tsupport (fun z => f z * g z) := fun hmem => hy (hsub hmem)
    have hz : (fun z => f z * g z) y = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => f z * g z) hy'
    simp [hy, hz]

lemma integrable_mul_regularTest {Ω : Set (RealConeModel κ ι)} (hΩ : MeasurableSet Ω)
    {f φ : RealConeModel κ ι → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hφ : RegularTest Ω φ) : Integrable (fun y => f y * φ y) :=
  integrable_mul_of_memLp_of_tsupport_subset hΩ hf hφ.memLp
    (tsupport_mul_subset_right.trans (hφ.2.2.trans inter_subset_left))

/-- Integrals against a fixed test function depend only on the a.e. values on an open set
containing its support. -/
lemma integral_mul_congr_of_ae_eq_on {V : Set (RealConeModel κ ι)} (hV : MeasurableSet V)
    {f g ψ : RealConeModel κ ι → ℝ} (hfg : f =ᵐ[volume.restrict V] g)
    (hψ : tsupport ψ ⊆ V) :
    (∫ y, f y * ψ y) = ∫ y, g y * ψ y := by
  apply integral_congr_ae
  change ∀ᵐ y ∂(volume.restrict V), f y = g y at hfg
  rw [ae_restrict_iff' hV] at hfg
  filter_upwards [hfg] with y hy
  by_cases hyV : y ∈ V
  · rw [hy hyV]
  · have hyψ : y ∉ tsupport ψ := fun h => hyV (hψ h)
    rw [image_eq_zero_of_notMem_tsupport hyψ, mul_zero, mul_zero]

/-- Distribution uniqueness on an open subset of the regular locus. -/
lemma ae_eq_of_integral_eq_on_regular {Ω V : Set (RealConeModel κ ι)}
    (hΩopen : IsOpen Ω) (hΩfin : volume Ω < ⊤) (hVopen : IsOpen V) (hVsub : V ⊆ Ω)
    {H H' : RealConeModel κ ι → ℝ}
    (hHmem : MemLp H 2 (volume.restrict Ω)) (hH'mem : MemLp H' 2 (volume.restrict Ω))
    (hpair : ∀ φ : RealConeModel κ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V ∩ regularModel κ ι →
      (∫ y, H y * φ y) = ∫ y, H' y * φ y) :
    H =ᵐ[volume.restrict (V ∩ regularModel κ ι)] H' := by
  let U : Set (RealConeModel κ ι) := V ∩ regularModel κ ι
  have hUopen : IsOpen U := hVopen.inter isOpen_regularModel
  have hΩmeas : MeasurableSet Ω := hΩopen.measurableSet
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩfin.ne
  have hHi : IntegrableOn H Ω := hHmem.integrable (by norm_num)
  have hH'i : IntegrableOn H' Ω := hH'mem.integrable (by norm_num)
  have hHi_sub : IntegrableOn (fun y => H y - H' y) Ω := by
    refine (hHi.sub hH'i).congr ?_
    filter_upwards with y
    rfl
  have hloc : LocallyIntegrableOn (fun y => H y - H' y) U volume :=
    ((hHi_sub.mono_set hVsub).mono_set inter_subset_left).locallyIntegrableOn
  have hzero : ∀ φ : RealConeModel κ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ y, φ y • (H y - H' y) = 0 := by
    intro φ hφ hφcomp hφU
    have hφΩ : tsupport φ ⊆ Ω := hφU.trans (inter_subset_left.trans hVsub)
    have hφmem : MemLp φ 2 (volume.restrict Ω) :=
      (hφ.continuous.memLp_of_hasCompactSupport hφcomp).mono_measure Measure.restrict_le_self
    have hHprod : Integrable (fun y => H y * φ y) :=
      integrable_mul_of_memLp_of_tsupport_subset hΩmeas hHmem hφmem
        (tsupport_mul_subset_right.trans hφΩ)
    have hH'prod : Integrable (fun y => H' y * φ y) :=
      integrable_mul_of_memLp_of_tsupport_subset hΩmeas hH'mem hφmem
        (tsupport_mul_subset_right.trans hφΩ)
    have hHprod' : Integrable (fun y => φ y * H y) :=
      hHprod.congr (Eventually.of_forall fun y => by ring)
    have hH'prod' : Integrable (fun y => φ y * H' y) :=
      hH'prod.congr (Eventually.of_forall fun y => by ring)
    have heq : (∫ y, H y * φ y) = ∫ y, H' y * φ y := hpair φ hφ hφcomp hφU
    have heq' : (∫ y, φ y * H y) = ∫ y, φ y * H' y := by
      rw [show (∫ y, φ y * H y) = ∫ y, H y * φ y from
        integral_congr_ae (Eventually.of_forall fun y => by ring)]
      rw [show (∫ y, φ y * H' y) = ∫ y, H' y * φ y from
        integral_congr_ae (Eventually.of_forall fun y => by ring)]
      exact heq
    rw [show (fun y => φ y • (H y - H' y)) =
      (fun y => φ y * H y) - (fun y => φ y * H' y) by
        funext y; simp [smul_eq_mul]; ring]
    change (∫ y, φ y * H y - φ y * H' y) = 0
    rw [integral_sub hHprod' hH'prod', heq', sub_self]
  have hae := hUopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hzero
  change ∀ᵐ y ∂(volume.restrict U), H y = H' y
  rw [ae_restrict_iff' hUopen.measurableSet]
  filter_upwards [hae] with y hy
  intro hyU
  exact sub_eq_zero.mp (hy hyU)

/-- A weak frame gradient on `Ω`. The pairing is the formal adjoint identity for every
regular test function; all functions are required to be `L²` on the whole of `Ω`. -/
structure WeakFrameGradient (β : κ → ConeAngle) (Ω : Set (RealConeModel κ ι))
    (u : RealConeModel κ ι → ℝ) (G : ConeVar κ ι → RealConeModel κ ι → ℝ) : Prop where
  u_mem : MemLp u 2 (volume.restrict Ω)
  G_mem : ∀ k, MemLp (G k) 2 (volume.restrict Ω)
  grad_pairing : ∀ k φ, RegularTest Ω φ →
    (∫ y, u y * adjFrame β k φ y) = -∫ y, G k y * φ y

/-- An intrinsic weak covariant Hessian. `H i j` represents `Hess u (E_i,E_j)` and the
pairing is exactly integration by parts of `E_i (E_j u) - du(nabla_{E_i}E_j)`. -/
structure WeakCovariantHessian (β : κ → ConeAngle) (Ω : Set (RealConeModel κ ι))
    (u : RealConeModel κ ι → ℝ) (G : ConeVar κ ι → RealConeModel κ ι → ℝ)
    extends WeakFrameGradient β Ω u G where
  H : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ
  H_mem : ∀ i j, MemLp (H i j) 2 (volume.restrict Ω)
  hess_pairing : ∀ i j φ, RegularTest Ω φ →
    (∫ y, H i j y * φ y) =
      -(∫ y, G j y * adjFrame β i φ y) - ∫ y, φ y * connAction β i j G y

/-- Uniqueness of the weak covariant Hessian on the whole regular part of `Ω`. -/
lemma WeakCovariantHessian.eq_ae {Ω : Set (RealConeModel κ ι)}
    (hΩopen : IsOpen Ω) (hΩfin : volume Ω < ⊤) {u : RealConeModel κ ι → ℝ}
    {G : ConeVar κ ι → RealConeModel κ ι → ℝ} {β : κ → ConeAngle}
    (A B : WeakCovariantHessian β Ω u G) (i j : ConeVar κ ι) :
    A.H i j =ᵐ[volume.restrict (Ω ∩ regularModel κ ι)] B.H i j := by
  apply ae_eq_of_integral_eq_on_regular hΩopen hΩfin hΩopen (Subset.rfl)
    (A.H_mem i j) (B.H_mem i j)
  intro φ hφ hφcomp hφreg
  have htest : RegularTest Ω φ := RegularTest.of_global hφ hφcomp hφreg
  rw [A.hess_pairing i j φ htest, B.hess_pairing i j φ htest]

/-- The connection action depends only on the a.e. values of the frame gradient. -/
lemma connAction_congr_ae {V : Set (RealConeModel κ ι)} {β : κ → ConeAngle}
    {G₁ G₂ : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hG : ∀ m, G₁ m =ᵐ[volume.restrict V] G₂ m) (i j : ConeVar κ ι) :
    connAction β i j G₁ =ᵐ[volume.restrict V] connAction β i j G₂ := by
  have hAll : ∀ᵐ y ∂(volume.restrict V), ∀ m, G₁ m y = G₂ m y := ae_all_iff.2 hG
  filter_upwards [hAll] with y hy
  cases i <;> cases j <;> simp [connAction, hy]

/-- Locality: on an open subset, the weak Hessian is determined by the a.e. frame gradient
there. In particular, changing `u` by a constant (or changing it off the subset) does not
change the Hessian. -/
lemma WeakCovariantHessian.eq_ae_on_of_grad_ae {Ω V : Set (RealConeModel κ ι)}
    (hΩopen : IsOpen Ω) (hΩfin : volume Ω < ⊤) (hVopen : IsOpen V) (hVsub : V ⊆ Ω)
    {β : κ → ConeAngle} {u₁ u₂ : RealConeModel κ ι → ℝ}
    {G₁ G₂ : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u₁ G₁) (B : WeakCovariantHessian β Ω u₂ G₂)
    (hG : ∀ m, G₁ m =ᵐ[volume.restrict V] G₂ m) (i j : ConeVar κ ι) :
    A.H i j =ᵐ[volume.restrict (V ∩ regularModel κ ι)] B.H i j := by
  apply ae_eq_of_integral_eq_on_regular hΩopen hΩfin hVopen hVsub
    (A.H_mem i j) (B.H_mem i j)
  intro φ hφ hφcomp hφreg
  have hφV : tsupport φ ⊆ V := hφreg.trans inter_subset_left
  have hφΩset : tsupport φ ⊆ Ω ∩ regularModel κ ι := by
    intro y hy
    have hy' := hφreg hy
    exact ⟨hVsub hy'.1, hy'.2⟩
  have htest : RegularTest Ω φ := RegularTest.of_global hφ hφcomp hφΩset
  have hadjV : tsupport (adjFrame β i φ) ⊆ V :=
    (tsupport_adjFrame_subset β i φ).trans hφV
  have hfirst : (∫ y, G₁ j y * adjFrame β i φ y) =
      ∫ y, G₂ j y * adjFrame β i φ y :=
    integral_mul_congr_of_ae_eq_on hVopen.measurableSet (hG j) hadjV
  have hconn : connAction β i j G₁ =ᵐ[volume.restrict V] connAction β i j G₂ :=
    connAction_congr_ae hG i j
  have hsecond : (∫ y, φ y * connAction β i j G₁ y) =
      ∫ y, φ y * connAction β i j G₂ y := by
    simpa [mul_comm] using
      (integral_mul_congr_of_ae_eq_on hVopen.measurableSet hconn hφV)
  rw [A.hess_pairing i j φ htest, B.hess_pairing i j φ htest, hfirst, hsecond]

/-- The classical frame gradient of a function on the real model. -/
noncomputable def classicalGrad (β : κ → ConeAngle) (U : RealConeModel κ ι → ℝ) :
    ConeVar κ ι → RealConeModel κ ι → ℝ :=
  fun k y => frameD β k U y

/-- The classical covariant Hessian in the orthonormal frame, written using the same
connection action as the weak pairing. -/
noncomputable def classicalHess (β : κ → ConeAngle) (U : RealConeModel κ ι → ℝ)
    (i j : ConeVar κ ι) (y : RealConeModel κ ι) : ℝ :=
  frameD β i (frameD β j U) y - connAction β i j (classicalGrad β U) y

/-- The existing polar `orthHess`, transported to the real model. -/
noncomputable def modelOrthHess (β : κ → ConeAngle) (U : RealConeModel κ ι → ℝ)
    (i j : ConeVar κ ι) (y : RealConeModel κ ι) : ℝ :=
  orthHess β i j (fun c => U c.toModel) (polarOf y)

lemma pd_model_eq_dir (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι)
    (hU : DifferentiableAt ℝ U y) (k : ConeVar κ ι) :
    pd k (fun c => U c.toModel) (polarOf y) = dir (vfOfVar β k) U y := by
  have hc : polarOf y ∈ regularPolar κ ι := fun a => polarOf_r_pos hy a
  have hU' : DifferentiableAt ℝ U (polarOf y).toModel := by
    rw [polarOf_toModel]
    exact hU
  rw [pd_eq_dir β hc hU' k, polarOf_toModel]

lemma classicalHess_rr (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (a b : κ) :
    classicalHess β U (.r a) (.r b) y = modelOrthHess β U (.r a) (.r b) y := by
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [frameD_nested_eq_dir_m5 β (.r a) (.r b) hU hy]
  rw [orthHess_rr_gen]
  rw [pd_pd_eq_dir_dir β hy hUat (.r a) (.r b)]
  simp [frameField_m5, vfOfVar]

lemma classicalHess_ss (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (i j : ι) :
    classicalHess β U (.s i) (.s j) y = modelOrthHess β U (.s i) (.s j) y := by
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [frameD_nested_eq_dir_m5 β (.s i) (.s j) hU hy]
  rw [orthHess_ss_gen]
  rw [pd_pd_eq_dir_dir β hy hUat (.s i) (.s j)]
  simp [frameField_m5, vfOfVar]

lemma classicalHess_rs (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (a : κ) (i : ι) :
    classicalHess β U (.r a) (.s i) y = modelOrthHess β U (.r a) (.s i) y := by
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [frameD_nested_eq_dir_m5 β (.r a) (.s i) hU hy]
  rw [orthHess_rs]
  rw [pd_pd_eq_dir_dir β hy hUat (.r a) (.s i)]
  simp [frameField_m5, vfOfVar]

lemma classicalHess_sr (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (i : ι) (a : κ) :
    classicalHess β U (.s i) (.r a) y = modelOrthHess β U (.s i) (.r a) y := by
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [frameD_nested_eq_dir_m5 β (.s i) (.r a) hU hy]
  rw [orthHess_sr]
  rw [pd_pd_eq_dir_dir β hy hUat (.s i) (.r a)]
  simp [frameField_m5, vfOfVar]

lemma classicalHess_θs (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (a : κ) (i : ι) :
    classicalHess β U (.θ a) (.s i) y = modelOrthHess β U (.θ a) (.s i) y := by
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [frameD_nested_eq_dir_m5 β (.θ a) (.s i) hU hy]
  rw [orthHess_θs]
  rw [pd_pd_eq_dir_dir β hy hUat (.θ a) (.s i)]
  simp only [vfOfVar, frameField_m5, polarOf]
  rw [dir_R_eq_mul_dir_Y β a hy]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  field_simp [hb, hr]

lemma classicalHess_sθ (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (i : ι) (a : κ) :
    classicalHess β U (.s i) (.θ a) y = modelOrthHess β U (.s i) (.θ a) y := by
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [frameD_nested_eq_dir_m5 β (.s i) (.θ a) hU hy]
  rw [orthHess_sθ]
  rw [pd_pd_eq_dir_dir β hy hUat (.s i) (.θ a)]
  simp only [vfOfVar, frameField_m5, polarOf]
  have hloc : dir (vfR a) U =ᶠ[𝓝 y]
      fun z => ((β a).beta * ‖z.cone a‖) * dir (vfY β a) U z := by
    filter_upwards [isOpen_regularModel.mem_nhds hy] with z hz
    exact dir_R_eq_mul_dir_Y β a hz
  rw [dir_congr_eventually hloc]
  have hr : DifferentiableAt ℝ (fun z => (β a).beta * ‖z.cone a‖) y :=
    (differentiableAt_r a hy).const_mul (β a).beta
  have hq : DifferentiableAt ℝ (dir (vfY β a) U) y :=
    differentiableAt_dir_Y β a hUat hy
  rw [dir_mul hr hq, dir_const_mul (β a).beta (differentiableAt_r a hy),
    dir_r_S β a hy i]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr0 : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  field_simp [hb, hr0]
  ring

lemma classicalHess_rθ_same (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (a : κ) :
    classicalHess β U (.r a) (.θ a) y = modelOrthHess β U (.r a) (.θ a) y := by
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [frameD_nested_eq_dir_m5 β (.r a) (.θ a) hU hy]
  rw [orthHess_rθ]
  rw [pd_pd_eq_dir_dir β hy hUat (.r a) (.θ a)]
  rw [pd_model_eq_dir β hy (hUat.differentiableAt (by norm_num)) (.θ a)]
  simp only [vfOfVar, frameField_m5, polarOf]
  rw [dir_X_dir_R β a hUat hy]
  rw [dir_R_eq_mul_dir_Y β a hy]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  field_simp [hb, hr]
  ring

lemma classicalHess_rθ_of_ne (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) {a b : κ} (hab : a ≠ b) :
    classicalHess β U (.r a) (.θ b) y = modelOrthHess β U (.r a) (.θ b) y := by
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  unfold classicalHess modelOrthHess
  simp only [connAction, sub_zero]
  rw [frameD_nested_eq_dir_m5 β (.r a) (.θ b) hU hy]
  rw [orthHess_rθ_of_ne β a b hab]
  rw [pd_pd_eq_dir_dir β hy hUat (.r a) (.θ b)]
  simp only [vfOfVar, frameField_m5, polarOf]
  rw [dir_X_dir_R_eq β hab hy hUat]
  have hb : (β b).beta ≠ 0 := (β b).pos.ne'
  have hr : ‖y.cone b‖ ≠ 0 := (norm_pos_iff.mpr (hy b)).ne'
  field_simp [hb, hr]

lemma classicalHess_θr_same (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (a : κ) :
    classicalHess β U (.θ a) (.r a) y = modelOrthHess β U (.θ a) (.r a) y := by
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  unfold classicalHess modelOrthHess
  simp only [connAction, ite_eq_left, classicalGrad]
  rw [frameD_nested_eq_dir_m5 β (.θ a) (.r a) hU hy]
  rw [frameD_eq_dirField_m5 β (.θ a) hy (hUat.differentiableAt (by norm_num))]
  rw [orthHess_θr]
  rw [pd_pd_eq_dir_dir β hy hUat (.θ a) (.r a)]
  rw [pd_model_eq_dir β hy (hUat.differentiableAt (by norm_num)) (.θ a)]
  simp only [vfOfVar, frameField_m5, polarOf]
  simp only [dir_R_eq_mul_dir_Y β a hy]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  field_simp [hb, hr]

lemma classicalHess_θr_of_ne (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) {a b : κ} (hab : a ≠ b) :
    classicalHess β U (.θ a) (.r b) y = modelOrthHess β U (.θ a) (.r b) y := by
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  unfold classicalHess modelOrthHess
  simp only [connAction, hab, ite_false, sub_zero]
  rw [frameD_nested_eq_dir_m5 β (.θ a) (.r b) hU hy]
  rw [orthHess_θr_of_ne β a b hab]
  rw [pd_pd_eq_dir_dir β hy hUat (.θ a) (.r b)]
  simp only [vfOfVar, frameField_m5, polarOf]
  rw [dir_R_eq_mul_dir_Y β a hy]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  field_simp [hb, hr]

lemma classicalHess_θθ_same (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (a : κ) :
    classicalHess β U (.θ a) (.θ a) y = modelOrthHess β U (.θ a) (.θ a) y := by
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  unfold classicalHess modelOrthHess
  simp only [connAction, ite_eq_left, classicalGrad]
  rw [frameD_nested_eq_dir_m5 β (.θ a) (.θ a) hU hy]
  rw [frameD_eq_dirField_m5 β (.r a) hy (hUat.differentiableAt (by norm_num))]
  rw [orthHess_tt]
  rw [pd_pd_eq_dir_dir β hy hUat (.θ a) (.θ a)]
  rw [pd_model_eq_dir β hy (hUat.differentiableAt (by norm_num)) (.r a)]
  simp only [vfOfVar, frameField_m5, polarOf]
  rw [dir_R_dir_R β a hUat hy]
  have hb : (β a).beta ≠ 0 := (β a).pos.ne'
  have hr : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  field_simp [hb, hr]
  ring

lemma classicalHess_θθ_of_ne (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) {a b : κ} (hab : a ≠ b) :
    classicalHess β U (.θ a) (.θ b) y = modelOrthHess β U (.θ a) (.θ b) y := by
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  unfold classicalHess modelOrthHess
  simp only [connAction, hab, ite_false, sub_zero]
  rw [frameD_nested_eq_dir_m5 β (.θ a) (.θ b) hU hy]
  rw [orthHess_θθ_of_ne β a b hab]
  rw [pd_pd_eq_dir_dir β hy hUat (.θ a) (.θ b)]
  simp only [vfOfVar, frameField_m5, polarOf]
  rw [dir_R_dir_R_cross β hab hy hUat]
  have hba : (β a).beta ≠ 0 := (β a).pos.ne'
  have hbb : (β b).beta ≠ 0 := (β b).pos.ne'
  have hra : ‖y.cone a‖ ≠ 0 := (norm_pos_iff.mpr (hy a)).ne'
  have hrb : ‖y.cone b‖ ≠ 0 := (norm_pos_iff.mpr (hy b)).ne'
  field_simp [hba, hbb, hra, hrb]

/-- For a classical `C²` representative on the regular locus, the frame-connection
expression is exactly the existing intrinsic `orthHess`, for every pair of frame directions. -/
lemma classicalHess_eq_modelOrthHess (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (i j : ConeVar κ ι) :
    classicalHess β U i j y = modelOrthHess β U i j y := by
  cases i with
  | r a =>
      cases j with
      | r b => exact classicalHess_rr β hU hy a b
      | θ b =>
          by_cases h : a = b
          · subst b
            exact classicalHess_rθ_same β hU hy a
          · exact classicalHess_rθ_of_ne β hU hy h
      | s k => exact classicalHess_rs β hU hy a k
  | θ a =>
      cases j with
      | r b =>
          by_cases h : a = b
          · subst b
            exact classicalHess_θr_same β hU hy a
          · exact classicalHess_θr_of_ne β hU hy h
      | θ b =>
          by_cases h : a = b
          · subst b
            exact classicalHess_θθ_same β hU hy a
          · exact classicalHess_θθ_of_ne β hU hy h
      | s k => exact classicalHess_θs β hU hy a k
  | s k =>
      cases j with
      | r a => exact classicalHess_sr β hU hy k a
      | θ a => exact classicalHess_sθ β hU hy k a
      | s l => exact classicalHess_ss β hU hy k l

lemma integrable_continuousOn_mul_regularTest {Ω : Set (RealConeModel κ ι)}
    {f φ : RealConeModel κ ι → ℝ} (hf : ContinuousOn f (regularModel κ ι))
    (hφ : RegularTest Ω φ) : Integrable (fun y => f y * φ y) := by
  have hsub : tsupport (fun y => f y * φ y) ⊆ tsupport φ := tsupport_mul_subset_right
  apply integrable_of_continuousOn_hasCompactSupport (hf.mul hφ.1.continuousOn)
  · exact IsCompact.of_isClosed_subset hφ.2.1.isCompact
      (isClosed_tsupport (fun y => f y * φ y)) hsub
  · exact hsub.trans (hφ.2.2.trans inter_subset_right)

lemma continuousOn_connAction (β : κ → ConeAngle) (i j : ConeVar κ ι)
    (G : ConeVar κ ι → RealConeModel κ ι → ℝ)
    (hG : ∀ m, ContinuousOn (G m) (regularModel κ ι)) :
    ContinuousOn (connAction β i j G) (regularModel κ ι) := by
  have heq : connAction β i j G = fun y => ∑ m, connCoeff β i j m y * G m y := by
    funext y
    exact connAction_eq_sum_connCoeff β i j G y
  rw [heq]
  apply continuousOn_finsetSum
  intro m _
  exact (contDiffOn_connCoeff β i j m).continuousOn.mul (hG m)

/-- A classical `C²` representative with the stated `L²` bounds gives a genuine weak
covariant Hessian. No `IsRep` witness or Euclidean second-derivative hypothesis is used. -/
noncomputable def classicalWeakHessian (β : κ → ConeAngle) (Ω : Set (RealConeModel κ ι))
    (U : RealConeModel κ ι → ℝ) (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hu_mem : MemLp U 2 (volume.restrict Ω))
    (hG_mem : ∀ k, MemLp (classicalGrad β U k) 2 (volume.restrict Ω))
    (hH_mem : ∀ i j, MemLp (classicalHess β U i j) 2 (volume.restrict Ω)) :
    WeakCovariantHessian β Ω U (classicalGrad β U) where
  toWeakFrameGradient :=
    { u_mem := hu_mem
      G_mem := hG_mem
      grad_pairing := by
        intro k φ hφ
        have hU1 : ContDiffOn ℝ 1 U (regularModel κ ι) := hU.of_le (by norm_num)
        have hframe : ContDiffOn ℝ 0 (frameD β k U) (regularModel κ ι) :=
          contDiffOn_frameD β k (n := 0) hU1
        have hframecont : ContinuousOn (frameD β k U) (regularModel κ ι) := by
          simpa using hframe.continuousOn
        have h := integral_frameD_mul_eq_neg β k hU1 hframecont
          (hφ.1.of_le (by simp)) hφ.2.1 (hφ.2.2.trans inter_subset_right)
        change (∫ y, U y * adjFrame β k φ y) = -∫ y, frameD β k U y * φ y
        linarith }
  H := classicalHess β U
  H_mem := hH_mem
  hess_pairing := by
    intro i j φ hφ
    have hU1 : ContDiffOn ℝ 1 U (regularModel κ ι) := hU.of_le (by norm_num)
    have hUj : ContDiffOn ℝ 1 (frameD β j U) (regularModel κ ι) := by
      have h := contDiffOn_frameD β j (n := 1) hU
      simpa using h
    have hnested : ContDiffOn ℝ 0 (frameD β i (frameD β j U)) (regularModel κ ι) :=
      contDiffOn_frameD β i (n := 0) hUj
    have hnestedcont : ContinuousOn (frameD β i (frameD β j U)) (regularModel κ ι) := by
      simpa using hnested.continuousOn
    have hGcont : ∀ m, ContinuousOn (classicalGrad β U m) (regularModel κ ι) := by
      intro m
      have h := contDiffOn_frameD β m (n := 0) hU1
      change ContinuousOn (frameD β m U) (regularModel κ ι)
      simpa using h.continuousOn
    have hφ1 : ContDiffOn ℝ 1 φ (regularModel κ ι) := hφ.1.of_le (by simp)
    have hφreg : tsupport φ ⊆ regularModel κ ι := hφ.2.2.trans inter_subset_right
    have hIBP := integral_frameD_mul_eq_neg β i hUj hnestedcont hφ1 hφ.2.1 hφreg
    have hfirst : Integrable (fun y => frameD β i (frameD β j U) y * φ y) :=
      integrable_continuousOn_mul_regularTest hnestedcont hφ
    have hconn : Integrable (fun y => connAction β i j (classicalGrad β U) y * φ y) :=
      integrable_continuousOn_mul_regularTest
        (continuousOn_connAction β i j (classicalGrad β U) hGcont) hφ
    unfold classicalHess
    calc
      (∫ y, (frameD β i (frameD β j U) y - connAction β i j (classicalGrad β U) y) * φ y) =
          (∫ y, frameD β i (frameD β j U) y * φ y) -
            ∫ y, connAction β i j (classicalGrad β U) y * φ y := by
              rw [← integral_sub hfirst hconn]
              apply integral_congr_ae
              filter_upwards with y
              ring
      _ = -(∫ y, classicalGrad β U j y * adjFrame β i φ y) -
            ∫ y, φ y * connAction β i j (classicalGrad β U) y := by
              rw [hIBP]
              have hcomm : (∫ y, connAction β i j (classicalGrad β U) y * φ y) =
                  ∫ y, φ y * connAction β i j (classicalGrad β U) y := by
                apply integral_congr_ae
                filter_upwards with y
                ring
              rw [hcomm]
              rfl

/-- The connection correction in the formal adjoint of the covariant Hessian. -/
noncomputable def adjConn (β : κ → ConeAngle) (i j : ConeVar κ ι)
    (φ : RealConeModel κ ι → ℝ) : RealConeModel κ ι → ℝ :=
  match i, j with
  | .θ a, .r b =>
      if a = b then adjFrame β (.θ a) (fun y => ‖y.cone a‖⁻¹ * φ y) else 0
  | .θ a, .θ b =>
      if a = b then adjFrame β (.r a) (fun y => (-‖y.cone a‖⁻¹) * φ y) else 0
  | _, _ => 0

/-- The formal adjoint of `Hess (E_i,E_j)`, with the connection correction included. -/
noncomputable def adjHess (β : κ → ConeAngle) (i j : ConeVar κ ι)
    (φ : RealConeModel κ ι → ℝ) : RealConeModel κ ι → ℝ :=
  adjFrame β j (adjFrame β i φ) + adjConn β i j φ

lemma regularTest_zero (Ω : Set (RealConeModel κ ι)) :
    RegularTest Ω (0 : RealConeModel κ ι → ℝ) := by
  refine ⟨contDiffOn_const, ?_, by simp⟩
  simp [HasCompactSupport]

lemma RegularTest.add {Ω : Set (RealConeModel κ ι)} {φ ψ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) (hψ : RegularTest Ω ψ) :
    RegularTest Ω (fun y => φ y + ψ y) := by
  refine ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, ?_⟩
  change tsupport (φ + ψ) ⊆ Ω ∩ regularModel κ ι
  exact (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)

lemma regularTest_adjConn {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) (β : κ → ConeAngle) (i j : ConeVar κ ι) :
    RegularTest Ω (adjConn β i j φ) := by
  cases i with
  | r a =>
      cases j <;> simpa [adjConn] using (regularTest_zero (Ω := Ω))
  | s k =>
      cases j <;> simpa [adjConn] using (regularTest_zero (Ω := Ω))
  | θ a =>
      cases j with
      | r b =>
          by_cases h : a = b
          · subst b
            simpa [adjConn, connCoeff] using
              (regularTest_adjFrame
                (regularTest_connCoeff hφ β (.θ a) (.r a) (.θ a)) β (.θ a))
          · simpa [adjConn, h] using (regularTest_zero (Ω := Ω))
      | θ b =>
          by_cases h : a = b
          · subst b
            simpa [adjConn, connCoeff] using
              (regularTest_adjFrame
                (regularTest_connCoeff hφ β (.θ a) (.θ a) (.r a)) β (.r a))
          · simpa [adjConn, h] using (regularTest_zero (Ω := Ω))
      | s k => simpa [adjConn] using (regularTest_zero (Ω := Ω))

lemma regularTest_adjHess {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) (β : κ → ConeAngle) (i j : ConeVar κ ι) :
    RegularTest Ω (adjHess β i j φ) := by
  unfold adjHess
  exact (regularTest_adjFrame (regularTest_adjFrame hφ β i) β j).add
    (regularTest_adjConn hφ β i j)

lemma WeakCovariantHessian.hess_pairing_eq_adjoint_of_zero
    {Ω : Set (RealConeModel κ ι)} {β : κ → ConeAngle} {u : RealConeModel κ ι → ℝ}
    {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (i j : ConeVar κ ι)
    (φ : RealConeModel κ ι → ℝ) (hφ : RegularTest Ω φ)
    (hconn : connAction β i j G = 0) (hadj : adjConn β i j φ = 0) :
    (∫ y, A.H i j y * φ y) = ∫ y, u y * adjHess β i j φ y := by
  have hgrad := A.grad_pairing j (adjFrame β i φ) (regularTest_adjFrame hφ β i)
  rw [A.hess_pairing i j φ hφ]
  simp only [hconn, hadj, adjHess, Pi.zero_apply, mul_zero, integral_zero, sub_zero,
    Pi.add_apply, add_zero]
  exact hgrad.symm

lemma WeakCovariantHessian.hess_pairing_eq_adjoint_of_single
    {Ω : Set (RealConeModel κ ι)} (hΩ : MeasurableSet Ω) {β : κ → ConeAngle}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (i j m : ConeVar κ ι)
    (φ : RealConeModel κ ι → ℝ) (hφ : RegularTest Ω φ)
    (c : RealConeModel κ ι → ℝ) (hc : RegularTest Ω (fun y => c y * φ y))
    (hconn : connAction β i j G = fun y => c y * G m y)
    (hadj : adjHess β i j φ = fun y =>
      adjFrame β j (adjFrame β i φ) y + adjFrame β m (fun z => c z * φ z) y) :
    (∫ y, A.H i j y * φ y) = ∫ y, u y * adjHess β i j φ y := by
  have hbase := A.grad_pairing j (adjFrame β i φ) (regularTest_adjFrame hφ β i)
  have hcorr := A.grad_pairing m (fun y => c y * φ y) hc
  have hbaseInt : Integrable (fun y => u y * adjFrame β j (adjFrame β i φ) y) :=
    integrable_mul_regularTest hΩ A.u_mem
      (regularTest_adjFrame (regularTest_adjFrame hφ β i) β j)
  have hcorrInt : Integrable (fun y => u y * adjFrame β m (fun z => c z * φ z) y) :=
    integrable_mul_regularTest hΩ A.u_mem (regularTest_adjFrame hc β m)
  have hsplit : (∫ y, u y * (adjFrame β j (adjFrame β i φ) y +
      adjFrame β m (fun z => c z * φ z) y)) =
      (∫ y, u y * adjFrame β j (adjFrame β i φ) y) +
        ∫ y, u y * adjFrame β m (fun z => c z * φ z) y := by
    rw [← integral_add hbaseInt hcorrInt]
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [A.hess_pairing i j φ hφ, hconn, hadj, hsplit]
  have hcomm : (∫ y, φ y * (c y * G m y)) = ∫ y, G m y * (c y * φ y) := by
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [hcomm]
  linarith

/-- The weak Hessian pairing is equivalently the pairing with the formal adjoint
`adjHess`, including its connection correction. -/
lemma WeakCovariantHessian.hess_pairing_eq_adjoint
    {Ω : Set (RealConeModel κ ι)} (hΩ : MeasurableSet Ω) {β : κ → ConeAngle}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (i j : ConeVar κ ι)
    (φ : RealConeModel κ ι → ℝ) (hφ : RegularTest Ω φ) :
    (∫ y, A.H i j y * φ y) = ∫ y, u y * adjHess β i j φ y := by
  cases i with
  | r a =>
      cases j with
      | r b =>
          apply A.hess_pairing_eq_adjoint_of_zero (.r a) (.r b) φ hφ
          · funext y; simp [connAction]
          · funext y; simp [adjConn]
      | θ b =>
          apply A.hess_pairing_eq_adjoint_of_zero (.r a) (.θ b) φ hφ
          · funext y; simp [connAction]
          · funext y; simp [adjConn]
      | s k =>
          apply A.hess_pairing_eq_adjoint_of_zero (.r a) (.s k) φ hφ
          · funext y; simp [connAction]
          · funext y; simp [adjConn]
  | θ a =>
      cases j with
      | r b =>
          by_cases h : a = b
          · subst b
            apply A.hess_pairing_eq_adjoint_of_single hΩ (.θ a) (.r a) (.θ a) φ hφ
              (fun y => ‖y.cone a‖⁻¹)
            · simpa [connCoeff] using
                (regularTest_connCoeff hφ β (.θ a) (.r a) (.θ a))
            · funext y; simp [connAction]
            · funext y; simp [adjHess, adjConn]
          · apply A.hess_pairing_eq_adjoint_of_zero (.θ a) (.r b) φ hφ
            · funext y; simp [connAction, h]
            · funext y; simp [adjConn, h]
      | θ b =>
          by_cases h : a = b
          · subst b
            apply A.hess_pairing_eq_adjoint_of_single hΩ (.θ a) (.θ a) (.r a) φ hφ
              (fun y => (-‖y.cone a‖⁻¹))
            · simpa [connCoeff] using
                (regularTest_connCoeff hφ β (.θ a) (.θ a) (.r a))
            · funext y; simp [connAction]
            · funext y; simp [adjHess, adjConn]
          · apply A.hess_pairing_eq_adjoint_of_zero (.θ a) (.θ b) φ hφ
            · funext y; simp [connAction, h]
            · funext y; simp [adjConn, h]
      | s k =>
          apply A.hess_pairing_eq_adjoint_of_zero (.θ a) (.s k) φ hφ
          · funext y; simp [connAction]
          · funext y; simp [adjConn]
  | s k =>
      cases j with
      | r a =>
          apply A.hess_pairing_eq_adjoint_of_zero (.s k) (.r a) φ hφ
          · funext y; simp [connAction]
          · funext y; simp [adjConn]
      | θ a =>
          apply A.hess_pairing_eq_adjoint_of_zero (.s k) (.θ a) φ hφ
          · funext y; simp [connAction]
          · funext y; simp [adjConn]
      | s l =>
          apply A.hess_pairing_eq_adjoint_of_zero (.s k) (.s l) φ hφ
          · funext y; simp [connAction]
          · funext y; simp [adjConn]

lemma regularTest_zero_apply (Ω : Set (RealConeModel κ ι)) :
    RegularTest Ω (fun _ => (0 : ℝ)) := by
  refine ⟨contDiffOn_const, ?_, by simp⟩
  simp [HasCompactSupport]

lemma RegularTest.neg {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) : RegularTest Ω (fun y => -φ y) := by
  refine ⟨hφ.1.neg, hφ.2.1.neg, ?_⟩
  change tsupport (-φ) ⊆ Ω ∩ regularModel κ ι
  rw [tsupport_neg]
  exact hφ.2.2

lemma RegularTest.sub {Ω : Set (RealConeModel κ ι)} {φ ψ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) (hψ : RegularTest Ω ψ) :
    RegularTest Ω (fun y => φ y - ψ y) := by
  refine ⟨hφ.1.sub hψ.1, hφ.2.1.sub hψ.2.1, ?_⟩
  change tsupport (φ - ψ) ⊆ Ω ∩ regularModel κ ι
  exact (tsupport_sub φ ψ).trans (union_subset hφ.2.2 hψ.2.2)

lemma regularTest_connAction {Ω : Set (RealConeModel κ ι)}
    {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hG : ∀ m, RegularTest Ω (G m)) (β : κ → ConeAngle) (i j : ConeVar κ ι) :
    RegularTest Ω (connAction β i j G) := by
  change RegularTest Ω (fun y => connAction β i j G y)
  cases i with
  | r a => cases j <;> simpa [connAction] using (regularTest_zero_apply (Ω := Ω))
  | s k => cases j <;> simpa [connAction] using (regularTest_zero_apply (Ω := Ω))
  | θ a =>
      cases j with
      | r b =>
          by_cases h : a = b
          · subst b
            simpa [connAction, connCoeff] using
              (regularTest_connCoeff (hG (.θ a)) β (.θ a) (.r a) (.θ a))
          · simpa [connAction, h] using (regularTest_zero_apply (Ω := Ω))
      | θ b =>
          by_cases h : a = b
          · subst b
            simpa [connAction, connCoeff] using
              (regularTest_connCoeff (hG (.r a)) β (.θ a) (.θ a) (.r a))
          · simpa [connAction, h] using (regularTest_zero_apply (Ω := Ω))
      | s k => simpa [connAction] using (regularTest_zero_apply (Ω := Ω))

lemma regularTest_classicalGrad {Ω : Set (RealConeModel κ ι)} {U : RealConeModel κ ι → ℝ}
    (hU : RegularTest Ω U) (β : κ → ConeAngle) (k : ConeVar κ ι) :
    RegularTest Ω (classicalGrad β U k) := by
  change RegularTest Ω (frameD β k U)
  exact regularTest_frameD hU β k

lemma regularTest_classicalHess {Ω : Set (RealConeModel κ ι)} {U : RealConeModel κ ι → ℝ}
    (hU : RegularTest Ω U) (β : κ → ConeAngle) (i j : ConeVar κ ι) :
    RegularTest Ω (classicalHess β U i j) := by
  unfold classicalHess
  exact (regularTest_frameD (regularTest_frameD hU β j) β i).sub
    (regularTest_connAction (fun m => regularTest_classicalGrad hU β m) β i j)

/-- Every regular test function has the required `L²` bounds on its classical derivatives. -/
noncomputable def classicalWeakHessian_of_regularTest {Ω : Set (RealConeModel κ ι)}
    {U : RealConeModel κ ι → ℝ} (hU : RegularTest Ω U) (β : κ → ConeAngle) :
    WeakCovariantHessian β Ω U (classicalGrad β U) :=
  classicalWeakHessian β Ω U (hU.1.of_le (by simp)) hU.memLp
    (fun k => (regularTest_classicalGrad hU β k).memLp)
    (fun i j => (regularTest_classicalHess hU β i j).memLp)

/-- Classical symmetry of the transported covariant Hessian. -/
lemma classicalHess_symm (β : κ → ConeAngle) {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι)) {y : RealConeModel κ ι}
    (hy : y ∈ regularModel κ ι) (i j : ConeVar κ ι) :
    classicalHess β U i j y = classicalHess β U j i y := by
  have hUat : ContDiffAt ℝ 2 U y := hU.contDiffAt (isOpen_regularModel.mem_nhds hy)
  have hUat' : ContDiffAt ℝ 2 U (polarOf y).toModel := by
    rwa [polarOf_toModel]
  have hU2 : ContDiffAt ℝ 2 (fun c => U c.toModel) (polarOf y) :=
    hUat'.comp (polarOf y)
      (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffAt
  rw [classicalHess_eq_modelOrthHess β hU hy i j,
    classicalHess_eq_modelOrthHess β hU hy j i]
  exact orthHess_symm β hU2 i j

/-- The formal adjoint Hessian is symmetric a.e. on the regular locus. The proof tests the
difference against arbitrary classical regular test functions and uses `orthHess_symm`. -/
lemma adjHess_symm_ae (β : κ → ConeAngle) {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Set.univ φ) (i j : ConeVar κ ι) :
    adjHess β i j φ =ᵐ[volume.restrict (regularModel κ ι)] adjHess β j i φ := by
  let D : RealConeModel κ ι → ℝ := fun y => adjHess β i j φ y - adjHess β j i φ y
  have hDtest : RegularTest Set.univ D :=
    (regularTest_adjHess hφ β i j).sub (regularTest_adjHess hφ β j i)
  have hDcont : Continuous D :=
    continuous_of_regular_support hDtest.1.continuousOn (hDtest.2.2.trans inter_subset_right)
  have hDint : Integrable D := hDcont.integrable_of_hasCompactSupport hDtest.2.1
  have hloc : LocallyIntegrableOn D (regularModel κ ι) volume :=
    hDint.locallyIntegrable.locallyIntegrableOn (regularModel κ ι)
  have hzero : ∀ g : RealConeModel κ ι → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ regularModel κ ι → ∫ y, g y • D y = 0 := by
    intro g hg hgs hgreg
    have hgtest : RegularTest Set.univ g := by
      apply RegularTest.of_global hg hgs
      simpa using hgreg
    let A := classicalWeakHessian_of_regularTest hgtest β
    have h1 := A.hess_pairing_eq_adjoint (by simp) i j φ hφ
    have h2 := A.hess_pairing_eq_adjoint (by simp) j i φ hφ
    change (∫ y, classicalHess β g i j y * φ y) = ∫ y, g y * adjHess β i j φ y at h1
    change (∫ y, classicalHess β g j i y * φ y) = ∫ y, g y * adjHess β j i φ y at h2
    have hclass : (∫ y, classicalHess β g i j y * φ y) =
        ∫ y, classicalHess β g j i y * φ y := by
      apply integral_congr_ae
      filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
      rw [classicalHess_symm β (hgtest.1.of_le (by simp)) hy i j]
    have hadj : (∫ y, g y * adjHess β i j φ y) =
        ∫ y, g y * adjHess β j i φ y := by
      rw [← h1, ← h2]
      exact hclass
    have hIint : Integrable (fun y => g y * adjHess β i j φ y) :=
      integrable_mul_regularTest (by simp) hgtest.memLp (regularTest_adjHess hφ β i j)
    have hJint : Integrable (fun y => g y * adjHess β j i φ y) :=
      integrable_mul_regularTest (by simp) hgtest.memLp (regularTest_adjHess hφ β j i)
    rw [show (fun y => g y • D y) =
      (fun y => g y * adjHess β i j φ y) - (fun y => g y * adjHess β j i φ y) by
        funext y
        simp [D, smul_eq_mul]
        ring]
    change (∫ y, g y * adjHess β i j φ y - g y * adjHess β j i φ y) = 0
    rw [integral_sub hIint hJint, hadj, sub_self]
  have hae := isOpen_regularModel.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hzero
  change ∀ᵐ y ∂(volume.restrict (regularModel κ ι)),
    adjHess β i j φ y = adjHess β j i φ y
  rw [ae_restrict_iff' isOpen_regularModel.measurableSet]
  filter_upwards [hae] with y hy
  intro hyreg
  exact sub_eq_zero.mp (hy hyreg)

/-- Every intrinsic weak covariant Hessian is symmetric a.e. on the regular part of `Ω`. -/
lemma WeakCovariantHessian.symm_ae {Ω : Set (RealConeModel κ ι)}
    (hΩopen : IsOpen Ω) (hΩfin : volume Ω < ⊤) {β : κ → ConeAngle}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (i j : ConeVar κ ι) :
    A.H i j =ᵐ[volume.restrict (Ω ∩ regularModel κ ι)] A.H j i := by
  apply ae_eq_of_integral_eq_on_regular hΩopen hΩfin hΩopen (Subset.rfl)
    (A.H_mem i j) (A.H_mem j i)
  intro φ hφ hφcomp hφreg
  have htest : RegularTest Ω φ := RegularTest.of_global hφ hφcomp hφreg
  have hφuniv : RegularTest Set.univ φ := by
    apply RegularTest.of_global hφ hφcomp
    simpa using hφreg.trans inter_subset_right
  have hs := adjHess_symm_ae β hφuniv i j
  have hs' : ∀ᵐ y ∂volume, y ∈ regularModel κ ι →
      adjHess β i j φ y = adjHess β j i φ y := by
    rw [← ae_restrict_iff' isOpen_regularModel.measurableSet]
    exact hs
  rw [A.hess_pairing_eq_adjoint hΩopen.measurableSet i j φ htest,
    A.hess_pairing_eq_adjoint hΩopen.measurableSet j i φ htest]
  apply integral_congr_ae
  filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι), hs'] with y hyreg hs
  rw [hs hyreg]

/-- Negation commutes with the formal frame adjoint at regular points. -/
lemma adjFrame_neg_on_regular (β : κ → ConeAngle) (k : ConeVar κ ι)
    {φ : RealConeModel κ ι → ℝ} (hφ : ContDiffOn ℝ 1 φ (regularModel κ ι))
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    adjFrame β k (fun z => -φ z) y = -adjFrame β k φ y := by
  have hφat : DifferentiableAt ℝ φ y :=
    (hφ.contDiffAt (isOpen_regularModel.mem_nhds hy)).differentiableAt (by norm_num)
  have hnegat : DifferentiableAt ℝ (fun z => -φ z) y := by
    simpa using hφat.neg
  have hframe : frameD β k (fun z => -φ z) y = -frameD β k φ y := by
    rw [frameD_eq_dirField_m5 (v := fun z => -φ z) β k hy hnegat,
      frameD_eq_dirField_m5 (v := φ) β k hy hφat]
    exact dir_neg hφat
  simp [adjFrame, hframe]
  ring

lemma adjHess_diag_eq_adjD (β : κ → ConeAngle) {φ : RealConeModel κ ι → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (regularModel κ ι)) (a : κ)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    (adjHess β (.r a) (.r a) φ + adjHess β (.θ a) (.θ a) φ) y =
      adjD β (D2Op.lap a) φ y := by
  have hψ : ContDiffOn ℝ 1 (fun z => divFrame β (.r a) z * φ z) (regularModel κ ι) :=
    ((contDiffOn_divFrame β (.r a)).of_le (by simp)).mul (hφ.of_le (by simp))
  have hneg := adjFrame_neg_on_regular β (.r a) hψ hy
  have hcoeff : (fun z => (-‖z.cone a‖⁻¹) * φ z) =
      (fun z => -(divFrame β (.r a) z * φ z)) := by
    funext z
    simp [divFrame]
  simp only [adjHess, adjConn, adjD, ite_eq_left, Pi.add_apply, Pi.zero_apply]
  rw [hcoeff, hneg]
  ring

lemma adjHess_ss_eq_adjD (β : κ → ConeAngle) (i : ι) (φ : RealConeModel κ ι → ℝ) :
    adjHess β (.s i) (.s i) φ = adjD β (D2Op.ss i i) φ := by
  funext y
  simp [adjHess, adjConn, adjD]

lemma regularTest_divFrame_mul {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) (β : κ → ConeAngle) (k : ConeVar κ ι) :
    RegularTest Ω (fun y => divFrame β k y * φ y) := by
  rcases hφ with ⟨hφsmooth, hφcomp, hφreg⟩
  have hsub : tsupport (fun y => divFrame β k y * φ y) ⊆ tsupport φ :=
    tsupport_mul_subset_right
  refine ⟨(contDiffOn_divFrame β k).mul hφsmooth, ?_, hsub.trans hφreg⟩
  exact IsCompact.of_isClosed_subset hφcomp.isCompact
    (isClosed_tsupport (fun y => divFrame β k y * φ y)) hsub

lemma regularTest_adjD_lap {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) (β : κ → ConeAngle) (a : κ) :
    RegularTest Ω (adjD β (D2Op.lap a) φ) := by
  have hA := regularTest_adjFrame (regularTest_adjFrame hφ β (.r a)) β (.r a)
  have hB := regularTest_adjFrame (regularTest_divFrame_mul hφ β (.r a)) β (.r a)
  have hC := regularTest_adjFrame (regularTest_adjFrame hφ β (.θ a)) β (.θ a)
  simpa [adjD] using hA.sub hB |>.add hC

lemma regularTest_adjD_ss {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) (β : κ → ConeAngle) (i : ι) :
    RegularTest Ω (adjD β (D2Op.ss i i) φ) := by
  simpa [adjD] using regularTest_adjFrame (regularTest_adjFrame hφ β (.s i)) β (.s i)

lemma integral_finsetSum_mul_regularTest {α : Type*} (s : Finset α)
    {Ω : Set (RealConeModel κ ι)} (hΩ : MeasurableSet Ω)
    {T : α → RealConeModel κ ι → ℝ}
    (hT : ∀ a ∈ s, MemLp (T a) 2 (volume.restrict Ω))
    {φ : RealConeModel κ ι → ℝ} (hφ : RegularTest Ω φ) :
    (∫ y, (∑ a ∈ s, T a y) * φ y) = ∑ a ∈ s, ∫ y, T a y * φ y := by
  calc
    (∫ y, (∑ a ∈ s, T a y) * φ y) = ∫ y, ∑ a ∈ s, T a y * φ y := by
      apply integral_congr_ae
      filter_upwards with y
      rw [Finset.sum_mul]
    _ = ∑ a ∈ s, ∫ y, T a y * φ y :=
      integral_finsetSum _ (fun a ha => integrable_mul_regularTest hΩ (hT a ha) hφ)

lemma integral_mul_finsetSum_regularTest {α : Type*} (s : Finset α)
    {Ω : Set (RealConeModel κ ι)} (hΩ : MeasurableSet Ω)
    {u : RealConeModel κ ι → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    {T : α → RealConeModel κ ι → ℝ} (hT : ∀ a ∈ s, RegularTest Ω (T a)) :
    (∫ y, u y * (∑ a ∈ s, T a y)) = ∑ a ∈ s, ∫ y, u y * T a y := by
  calc
    (∫ y, u y * (∑ a ∈ s, T a y)) = ∫ y, ∑ a ∈ s, u y * T a y := by
      apply integral_congr_ae
      filter_upwards with y
      rw [Finset.mul_sum]
    _ = ∑ a ∈ s, ∫ y, u y * T a y :=
      integral_finsetSum _ (fun a ha => integrable_mul_regularTest hΩ hu (hT a ha))

/-- Hessian trace contributions indexed by cone and Euclidean factors. -/
noncomputable def traceHFactor {β : κ → ConeAngle} {Ω : Set (RealConeModel κ ι)}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) : κ ⊕ ι → RealConeModel κ ι → ℝ
  | .inl a => fun y => A.H (.r a) (.r a) y + A.H (.θ a) (.θ a) y
  | .inr i => fun y => A.H (.s i) (.s i) y

/-- Formal-adjoint Laplacian contributions with the same factor indexing. -/
noncomputable def adjLapFactor (β : κ → ConeAngle) :
    κ ⊕ ι → (RealConeModel κ ι → ℝ) → RealConeModel κ ι → ℝ
  | .inl a => fun φ => adjD β (D2Op.lap a) φ
  | .inr i => fun φ => adjD β (D2Op.ss i i) φ

/-- The full intrinsic Hessian trace as a function on the model. -/
noncomputable def weakTrace {β : κ → ConeAngle} {Ω : Set (RealConeModel κ ι)}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (y : RealConeModel κ ι) : ℝ :=
  ∑ f, traceHFactor A f y

/-- The formal adjoint of the paper's product-cone Laplacian. -/
noncomputable def adjPaperLaplacian (β : κ → ConeAngle)
    (φ : RealConeModel κ ι → ℝ) (y : RealConeModel κ ι) : ℝ :=
  ∑ f, adjLapFactor β f φ y

lemma traceHFactor_mem {β : κ → ConeAngle} {Ω : Set (RealConeModel κ ι)}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (f : κ ⊕ ι) :
    MemLp (traceHFactor A f) 2 (volume.restrict Ω) := by
  cases f with
  | inl a =>
      change MemLp (fun y => A.H (.r a) (.r a) y + A.H (.θ a) (.θ a) y)
        2 (volume.restrict Ω)
      exact (A.H_mem (.r a) (.r a)).add (A.H_mem (.θ a) (.θ a))
  | inr i => exact A.H_mem (.s i) (.s i)

lemma adjLapFactor_regularTest {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) (β : κ → ConeAngle) (f : κ ⊕ ι) :
    RegularTest Ω (adjLapFactor β f φ) := by
  cases f with
  | inl a => exact regularTest_adjD_lap hφ β a
  | inr i => exact regularTest_adjD_ss hφ β i

lemma WeakCovariantHessian.traceFactor_pairing_inl
    {Ω : Set (RealConeModel κ ι)} (hΩ : MeasurableSet Ω) {β : κ → ConeAngle}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (a : κ)
    (φ : RealConeModel κ ι → ℝ) (hφ : RegularTest Ω φ) :
    (∫ y, traceHFactor A (.inl a) y * φ y) =
      ∫ y, u y * adjLapFactor β (.inl a) φ y := by
  have hrrInt : Integrable (fun y => A.H (.r a) (.r a) y * φ y) :=
    integrable_mul_regularTest hΩ (A.H_mem (.r a) (.r a)) hφ
  have hθInt : Integrable (fun y => A.H (.θ a) (.θ a) y * φ y) :=
    integrable_mul_regularTest hΩ (A.H_mem (.θ a) (.θ a)) hφ
  have hsplit : (∫ y, (A.H (.r a) (.r a) y + A.H (.θ a) (.θ a) y) * φ y) =
      (∫ y, A.H (.r a) (.r a) y * φ y) + ∫ y, A.H (.θ a) (.θ a) y * φ y := by
    rw [← integral_add hrrInt hθInt]
    apply integral_congr_ae
    filter_upwards with y
    ring
  change (∫ y, (A.H (.r a) (.r a) y + A.H (.θ a) (.θ a) y) * φ y) =
    ∫ y, u y * adjD β (D2Op.lap a) φ y
  rw [hsplit, A.hess_pairing_eq_adjoint hΩ (.r a) (.r a) φ hφ,
    A.hess_pairing_eq_adjoint hΩ (.θ a) (.θ a) φ hφ]
  have hUInt1 : Integrable (fun y => u y * adjHess β (.r a) (.r a) φ y) :=
    integrable_mul_regularTest hΩ A.u_mem (regularTest_adjHess hφ β (.r a) (.r a))
  have hUInt2 : Integrable (fun y => u y * adjHess β (.θ a) (.θ a) φ y) :=
    integrable_mul_regularTest hΩ A.u_mem (regularTest_adjHess hφ β (.θ a) (.θ a))
  have hsum : (∫ y, u y * adjHess β (.r a) (.r a) φ y) +
      (∫ y, u y * adjHess β (.θ a) (.θ a) φ y) =
      ∫ y, u y * (adjHess β (.r a) (.r a) φ y + adjHess β (.θ a) (.θ a) φ y) := by
    calc
      (∫ y, u y * adjHess β (.r a) (.r a) φ y) +
          (∫ y, u y * adjHess β (.θ a) (.θ a) φ y) =
          ∫ y, u y * adjHess β (.r a) (.r a) φ y + u y * adjHess β (.θ a) (.θ a) φ y :=
        (integral_add hUInt1 hUInt2).symm
      _ = ∫ y, u y * (adjHess β (.r a) (.r a) φ y + adjHess β (.θ a) (.θ a) φ y) := by
        apply integral_congr_ae
        filter_upwards with y
        ring
  rw [hsum]
  apply integral_congr_ae
  filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
  have hdiag := adjHess_diag_eq_adjD β hφ.1 a hy
  simp only [Pi.add_apply] at hdiag
  rw [hdiag]

lemma WeakCovariantHessian.traceFactor_pairing_inr
    {Ω : Set (RealConeModel κ ι)} (hΩ : MeasurableSet Ω) {β : κ → ConeAngle}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (i : ι)
    (φ : RealConeModel κ ι → ℝ) (hφ : RegularTest Ω φ) :
    (∫ y, traceHFactor A (.inr i) y * φ y) =
      ∫ y, u y * adjLapFactor β (.inr i) φ y := by
  change (∫ y, A.H (.s i) (.s i) y * φ y) = ∫ y, u y * adjD β (D2Op.ss i i) φ y
  rw [A.hess_pairing_eq_adjoint hΩ (.s i) (.s i) φ hφ]
  apply integral_congr_ae
  filter_upwards with y
  rw [adjHess_ss_eq_adjD]

lemma WeakCovariantHessian.traceFactor_pairing
    {Ω : Set (RealConeModel κ ι)} (hΩ : MeasurableSet Ω) {β : κ → ConeAngle}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (f : κ ⊕ ι)
    (φ : RealConeModel κ ι → ℝ) (hφ : RegularTest Ω φ) :
    (∫ y, traceHFactor A f y * φ y) = ∫ y, u y * adjLapFactor β f φ y := by
  cases f with
  | inl a => exact A.traceFactor_pairing_inl hΩ a φ hφ
  | inr i => exact A.traceFactor_pairing_inr hΩ i φ hφ

/-- **Trace identity for the intrinsic weak covariant Hessian.** The trace pairs with `φ`
exactly as the formal adjoint of the paper's product-cone Laplacian. -/
lemma WeakCovariantHessian.trace_pairing
    {Ω : Set (RealConeModel κ ι)} (hΩ : MeasurableSet Ω) {β : κ → ConeAngle}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (φ : RealConeModel κ ι → ℝ)
    (hφ : RegularTest Ω φ) :
    (∫ y, weakTrace A y * φ y) = ∫ y, u y * adjPaperLaplacian β φ y := by
  unfold weakTrace adjPaperLaplacian
  rw [integral_finsetSum_mul_regularTest (Finset.univ : Finset (κ ⊕ ι)) hΩ
    (fun f _ => traceHFactor_mem A f) hφ]
  rw [integral_mul_finsetSum_regularTest (Finset.univ : Finset (κ ⊕ ι)) hΩ A.u_mem
    (fun f _ => adjLapFactor_regularTest hφ β f)]
  apply Finset.sum_congr rfl
  intro f _
  exact A.traceFactor_pairing hΩ f φ hφ

/-- Restriction to the regular locus does not change the measure on any set. -/
lemma restrict_inter_regular_eq (Ω : Set (RealConeModel κ ι)) :
    volume.restrict (Ω ∩ regularModel κ ι) = volume.restrict Ω := by
  have hae : ∀ᵐ y ∂(volume.restrict Ω), y ∈ regularModel κ ι :=
    ae_restrict_of_ae (ae_mem_regularModel (κ := κ) (ι := ι))
  have hEq : (volume.restrict Ω).restrict (regularModel κ ι) = volume.restrict Ω :=
    Measure.restrict_eq_self_of_ae_mem hae
  have hEq2 : volume.restrict (Ω ∩ regularModel κ ι) =
      (volume.restrict Ω).restrict (regularModel κ ι) := by
    rw [Measure.restrict_restrict (μ := volume) (s := regularModel κ ι) (t := Ω)
      isOpen_regularModel.measurableSet, Set.inter_comm]
  rw [hEq2, hEq]

/-- Uniqueness holds a.e. on the whole domain; the singular set has measure zero. -/
lemma WeakCovariantHessian.eq_ae_all {Ω : Set (RealConeModel κ ι)}
    (hΩopen : IsOpen Ω) (hΩfin : volume Ω < ⊤) {β : κ → ConeAngle}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A B : WeakCovariantHessian β Ω u G) (i j : ConeVar κ ι) :
    A.H i j =ᵐ[volume.restrict Ω] B.H i j := by
  have h := A.eq_ae hΩopen hΩfin B i j
  rwa [restrict_inter_regular_eq] at h

/-- Symmetry holds a.e. on the whole domain; no values on the singular set are needed. -/
lemma WeakCovariantHessian.symm_ae_all {Ω : Set (RealConeModel κ ι)}
    (hΩopen : IsOpen Ω) (hΩfin : volume Ω < ⊤) {β : κ → ConeAngle}
    {u : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (i j : ConeVar κ ι) :
    A.H i j =ᵐ[volume.restrict Ω] A.H j i := by
  have h := A.symm_ae hΩopen hΩfin i j
  rwa [restrict_inter_regular_eq] at h

lemma classicalWeakHessian_apply_eq_modelOrthHess (β : κ → ConeAngle)
    {Ω : Set (RealConeModel κ ι)} {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel κ ι))
    (hu_mem : MemLp U 2 (volume.restrict Ω))
    (hG_mem : ∀ k, MemLp (classicalGrad β U k) 2 (volume.restrict Ω))
    (hH_mem : ∀ i j, MemLp (classicalHess β U i j) 2 (volume.restrict Ω))
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) (i j : ConeVar κ ι) :
    (classicalWeakHessian β Ω U hU hu_mem hG_mem hH_mem).H i j y =
      modelOrthHess β U i j y :=
  classicalHess_eq_modelOrthHess β hU hy i j

/-- Sign interface for the repository's convention `-Δu = F`: since `weakTrace` and
`adjPaperLaplacian` use `Δ`, the trace pairs with `-F` when the adjoint Laplacian pairs
with `-F`. The hypothesis is stated explicitly and is not assumed in the definition. -/
lemma WeakCovariantHessian.trace_pairing_eq_neg_rhs
    {Ω : Set (RealConeModel κ ι)} (hΩ : MeasurableSet Ω) {β : κ → ConeAngle}
    {u F : RealConeModel κ ι → ℝ} {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G)
    (hF : ∀ φ, RegularTest Ω φ →
      (∫ y, u y * adjPaperLaplacian β φ y) = -∫ y, F y * φ y)
    (φ : RealConeModel κ ι → ℝ) (hφ : RegularTest Ω φ) :
    (∫ y, weakTrace A y * φ y) = -∫ y, F y * φ y := by
  rw [A.trace_pairing hΩ φ hφ, hF φ hφ]

end ConicalKahler.Sobolev.WeakCovariant
