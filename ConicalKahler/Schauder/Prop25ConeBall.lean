module

public import ConicalKahler.Schauder.Prop25
public import ConicalKahler.Laplacian.IntrinsicWeakHessian

/-!
# Cone-ball upgrade of the local intrinsic Hessian estimate

The local Euclidean-ball weak covariant Hessian bound of `Prop25` is upgraded to
ratio-two product-cone balls `B(p, R) ⊂ B(p, 2R)` using a uniform grid cover and a
smooth partition of unity.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped BigOperators ContDiff ENNReal Real

namespace ConicalKahler.Sobolev.Prop25ConeBall

open RealConeModel ConicalKahler.Sobolev.SwarmM2 ConicalKahler.Sobolev.SwarmM6
open ConicalKahler.Sobolev.WeakCovariant
open ConicalKahler.IntrinsicHessian ConicalKahler.IntrinsicHessianOps

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### Cone balls and the coordinate isometry -/

lemma preimage_coneBall_eq (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R : ℝ) :
    (coordIso e) ⁻¹' coneBall β e p R =
      ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk p : ConeProduct β ι) R := by
  ext y
  simp only [Set.mem_preimage, coneBall, Set.mem_image]
  constructor
  · rintro ⟨q, hq, hqy⟩
    have hqeq : q = y := (coordIso e).injective hqy
    simpa [hqeq] using hq
  · intro hy
    exact ⟨y, hy, rfl⟩

lemma isOpen_coneModelBall (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R : ℝ) :
    IsOpen ((coordIso e) ⁻¹' coneBall β e p R) :=
  (isOpen_coneBall β e p R).preimage (coordIso e).continuous

lemma volume_coneModelBall_ne_top (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R : ℝ) :
    volume ((coordIso e) ⁻¹' coneBall β e p R) ≠ ⊤ := by
  rw [preimage_coneBall_eq]
  exact ConicalKahler.Sobolev.M9Assembly.volume_coneBall_ne_top β p R

lemma setIntegral_coneBall_coordIso (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R : ℝ) (g : RealConeModel κ ι → ℝ) :
    (∫ y in (coordIso e) ⁻¹' coneBall β e p R, g y) =
      ∫ x in coneBall β e p R, g ((coordIso e).symm x) := by
  let L := coordIso e
  have hset : MeasurableSet (coneBall β e p R) := (isOpen_coneBall β e p R).measurableSet
  have hmp : MeasurePreserving L (volume.restrict (L ⁻¹' coneBall β e p R))
      (volume.restrict (coneBall β e p R)) :=
    L.measurePreserving.restrict_preimage hset
  have h := hmp.integral_comp L.toHomeomorph.measurableEmbedding
    (fun x : 𝔼 => g (L.symm x))
  simpa only [L, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using h

lemma setIntegral_coneBall_comp_coordIso (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R : ℝ) (g : 𝔼 → ℝ) :
    (∫ x in coneBall β e p R, g x) =
      ∫ y in (coordIso e) ⁻¹' coneBall β e p R, g (coordIso e y) := by
  let L := coordIso e
  have hset : MeasurableSet (coneBall β e p R) := (isOpen_coneBall β e p R).measurableSet
  have hmp : MeasurePreserving L (volume.restrict (L ⁻¹' coneBall β e p R))
      (volume.restrict (coneBall β e p R)) :=
    L.measurePreserving.restrict_preimage hset
  have h := hmp.integral_comp L.toHomeomorph.measurableEmbedding g
  simpa only [L, Function.comp_apply] using h.symm

lemma coneBall_mono_local (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) {r R : ℝ} (h : r ≤ R) :
    coneBall β e p r ⊆ coneBall β e p R := by
  rintro x ⟨q, hq, rfl⟩
  exact ⟨q, Metric.ball_subset_ball h hq, rfl⟩

end ConicalKahler.Sobolev.Prop25ConeBall

namespace ConicalKahler.Sobolev.WeakCovariant

open RealConeModel ConicalKahler.Sobolev.M2VertexLimit

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-! ### A.e. congruence and restriction of weak frame gradients / Hessians -/

lemma WeakFrameGradient.eq_ae_on_regular {Ω : Set (RealConeModel κ ι)} (hΩopen : IsOpen Ω)
    (hΩfin : volume Ω < ⊤) {β : κ → ConeAngle}
    {u : RealConeModel κ ι → ℝ} {G G' : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakFrameGradient β Ω u G) (B : WeakFrameGradient β Ω u G')
    (k : ConeVar κ ι) :
    G k =ᵐ[volume.restrict (Ω ∩ regularModel κ ι)] G' k := by
  apply ae_eq_of_integral_eq_on_regular hΩopen hΩfin hΩopen (Subset.rfl)
    (A.G_mem k) (B.G_mem k)
  intro φ hφ hφcomp hφreg
  have htest : RegularTest Ω φ := RegularTest.of_global hφ hφcomp hφreg
  have hA := A.grad_pairing k φ htest
  have hB := B.grad_pairing k φ htest
  have hEq : (∫ y, G k y * φ y) = ∫ y, G' k y * φ y := by
    linarith
  simpa [mul_comm] using hEq

lemma WeakFrameGradient.eq_ae {Ω : Set (RealConeModel κ ι)} (hΩopen : IsOpen Ω)
    (hΩfin : volume Ω < ⊤) {β : κ → ConeAngle}
    {u : RealConeModel κ ι → ℝ} {G G' : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakFrameGradient β Ω u G) (B : WeakFrameGradient β Ω u G')
    (k : ConeVar κ ι) :
    G k =ᵐ[volume.restrict Ω] G' k := by
  have h := WeakFrameGradient.eq_ae_on_regular hΩopen hΩfin A B k
  rwa [restrict_inter_regular_eq] at h

def WeakFrameGradient.congr_ae {Ω : Set (RealConeModel κ ι)} (hΩmeas : MeasurableSet Ω)
    {β : κ → ConeAngle} {u u' : RealConeModel κ ι → ℝ}
    {G G' : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakFrameGradient β Ω u G)
    (hu : u =ᵐ[volume.restrict Ω] u')
    (hG : ∀ k, G k =ᵐ[volume.restrict Ω] G' k) :
    WeakFrameGradient β Ω u' G' where
  u_mem := MemLp.ae_eq hu A.u_mem
  G_mem := fun k => MemLp.ae_eq (hG k) (A.G_mem k)
  grad_pairing := by
    intro k φ hφ
    have hsupp : tsupport (adjFrame β k φ) ⊆ Ω :=
      (tsupport_adjFrame_subset β k φ).trans (hφ.2.2.trans inter_subset_left)
    have hL : (∫ y, u' y * adjFrame β k φ y) =
        ∫ y, u y * adjFrame β k φ y :=
      (integral_mul_congr_of_ae_eq_on hΩmeas hu hsupp).symm
    have hR : (∫ y, G' k y * φ y) = ∫ y, G k y * φ y := by
      have hsuppφ : tsupport φ ⊆ Ω := hφ.2.2.trans inter_subset_left
      exact (integral_mul_congr_of_ae_eq_on hΩmeas (hG k) hsuppφ).symm
    rw [hL, hR, A.grad_pairing k φ hφ]

def WeakCovariantHessian.congr_ae {Ω : Set (RealConeModel κ ι)} (hΩmeas : MeasurableSet Ω)
    {β : κ → ConeAngle} {u u' : RealConeModel κ ι → ℝ}
    {G G' : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G)
    (hu : u =ᵐ[volume.restrict Ω] u')
    (hG : ∀ k, G k =ᵐ[volume.restrict Ω] G' k) :
    WeakCovariantHessian β Ω u' G' where
  toWeakFrameGradient := A.toWeakFrameGradient.congr_ae hΩmeas hu hG
  H := A.H
  H_mem := A.H_mem
  hess_pairing := by
    intro i j φ hφ
    have hsuppAdj : tsupport (adjFrame β i φ) ⊆ Ω :=
      (tsupport_adjFrame_subset β i φ).trans (hφ.2.2.trans inter_subset_left)
    have h1 : (∫ y, G' j y * adjFrame β i φ y) =
        ∫ y, G j y * adjFrame β i φ y :=
      (integral_mul_congr_of_ae_eq_on hΩmeas (hG j) hsuppAdj).symm
    have hconn : connAction β i j G' =ᵐ[volume.restrict Ω] connAction β i j G :=
      (connAction_congr_ae (V := Ω) hG i j).symm
    have hsuppφ : tsupport φ ⊆ Ω := hφ.2.2.trans inter_subset_left
    have h2 : (∫ y, φ y * connAction β i j G' y) =
        ∫ y, φ y * connAction β i j G y := by
      have h := integral_mul_congr_of_ae_eq_on hΩmeas hconn hsuppφ
      simpa [mul_comm] using h
    rw [h1, h2]
    exact A.hess_pairing i j φ hφ

/-- Restriction of a weak frame gradient to a subset. -/
def WeakFrameGradient.restrict {Ω V : Set (RealConeModel κ ι)} (hVΩ : V ⊆ Ω)
    {β : κ → ConeAngle} {u : RealConeModel κ ι → ℝ}
    {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakFrameGradient β Ω u G) :
    WeakFrameGradient β V u G where
  u_mem := A.u_mem.mono_measure (Measure.restrict_mono hVΩ le_rfl)
  G_mem := fun k => (A.G_mem k).mono_measure (Measure.restrict_mono hVΩ le_rfl)
  grad_pairing := by
    intro k φ hφ
    exact A.grad_pairing k φ
      ⟨hφ.1, hφ.2.1, hφ.2.2.trans (Set.inter_subset_inter_left _ hVΩ)⟩

/-- Restriction of a weak covariant Hessian to a subset. -/
def WeakCovariantHessian.restrict {Ω V : Set (RealConeModel κ ι)} (hVΩ : V ⊆ Ω)
    {β : κ → ConeAngle} {u : RealConeModel κ ι → ℝ}
    {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) :
    WeakCovariantHessian β V u G where
  toWeakFrameGradient :=
    { u_mem := A.u_mem.mono_measure (Measure.restrict_mono hVΩ le_rfl)
      G_mem := fun k => (A.G_mem k).mono_measure (Measure.restrict_mono hVΩ le_rfl)
      grad_pairing := by
        intro k φ hφ
        exact A.grad_pairing k φ
          ⟨hφ.1, hφ.2.1, hφ.2.2.trans (Set.inter_subset_inter_left _ hVΩ)⟩ }
  H := A.H
  H_mem := fun i j => (A.H_mem i j).mono_measure (Measure.restrict_mono hVΩ le_rfl)
  hess_pairing := by
    intro i j φ hφ
    exact A.hess_pairing i j φ
      ⟨hφ.1, hφ.2.1, hφ.2.2.trans (Set.inter_subset_inter_left _ hVΩ)⟩

lemma WeakCovariantHessian.eq_ae_on_open_subset
    {Ω₁ Ω₂ V : Set (RealConeModel κ ι)}
    (hΩ₁open : IsOpen Ω₁) (hΩ₁fin : volume Ω₁ < ⊤)
    (hVopen : IsOpen V) (hV₁ : V ⊆ Ω₁) (hV₂ : V ⊆ Ω₂)
    {β : κ → ConeAngle} {u : RealConeModel κ ι → ℝ}
    {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω₁ u G) (B : WeakCovariantHessian β Ω₂ u G)
    (i j : ConeVar κ ι) :
    A.H i j =ᵐ[volume.restrict (V ∩ regularModel κ ι)] B.H i j := by
  have hfinV : volume V < ⊤ := lt_of_le_of_lt (measure_mono hV₁) hΩ₁fin
  exact WeakCovariantHessian.eq_ae hVopen hfinV
    (A.restrict hV₁) (B.restrict hV₂) i j

lemma RegularTest.contDiff_global {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) : ContDiff ℝ ∞ φ := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport φ
  · exact hφ.1.contDiffAt
      (isOpen_regularModel.mem_nhds (hφ.2.2.trans inter_subset_right hy))
  · have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    have hev : φ =ᶠ[𝓝 y] 0 := by
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma RegularTest.isTestFn {Ω : Set (RealConeModel κ ι)} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ) : IsTestFn Ω φ :=
  ⟨RegularTest.contDiff_global hφ, hφ.2.1, hφ.2.2.trans inter_subset_left⟩

end ConicalKahler.Sobolev.WeakCovariant

namespace ConicalKahler.Sobolev.Prop25ConeBall

open RealConeModel ConicalKahler.Sobolev.SwarmM2 ConicalKahler.Sobolev.SwarmM6
open ConicalKahler.Sobolev.WeakCovariant
open ConicalKahler.IntrinsicHessian ConicalKahler.IntrinsicHessianOps

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

open ConicalKahler.Sobolev.M2VertexLimit

lemma fderiv_comp_coordIso_symm_apply (e : RealConeIndex κ ι ≃ Fin d)
    (φ : RealConeModel κ ι → ℝ) {x : RealConeModel κ ι} (hφ : DifferentiableAt ℝ φ x)
    (w : RealConeModel κ ι) :
    fderiv ℝ (fun z : 𝔼 => φ ((coordIso e).symm z)) (coordIso e x) (coordIso e w) =
      fderiv ℝ φ x w := by
  let L := coordIso e
  let C : 𝔼 →L[ℝ] RealConeModel κ ι := L.symm.toContinuousLinearEquiv
  have hlin : HasFDerivAt (fun z : 𝔼 => L.symm z) C (L x) := C.hasFDerivAt
  have hφ' : HasFDerivAt φ (fderiv ℝ φ x) (L.symm (L x)) := by
    simpa using hφ.hasFDerivAt
  have hcomp := hφ'.comp (L x) hlin
  change fderiv ℝ (φ ∘ ⇑L.symm) (L x) (L w) = fderiv ℝ φ x w
  rw [hcomp.fderiv]
  simp [C, L]

/-- **Weak frame gradient on a cone-ball preimage from a weak solution.**  Transport the
Euclidean weak gradient of the solution to the real cone model and pair it with the intrinsic
orthonormal frame. -/
theorem exists_weak_frame_gradient_coneBall
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {p : RealConeModel κ ι} {R : ℝ}
    {F : Lp ℝ 2 (volume.restrict (coneBall β e p (2 * R)))}
    {v : L2Pair volume (coneBall β e p (2 * R))}
    (hv : (coneCoeff β e).IsWeakSolution F v) :
    ∃ G : ConeVar κ ι → RealConeModel κ ι → ℝ,
      WeakFrameGradient β ((coordIso e) ⁻¹' coneBall β e p (2 * R))
        (fun y => v.fst (coordIso e y)) G := by
  let L := coordIso e
  let Ωbig : Set 𝔼 := coneBall β e p (2 * R)
  let Ωmodel : Set (RealConeModel κ ι) := L ⁻¹' Ωbig
  have hΩbig_meas : MeasurableSet Ωbig := (isOpen_coneBall β e p (2 * R)).measurableSet
  have hmp : MeasurePreserving L (volume.restrict Ωmodel) (volume.restrict Ωbig) :=
    L.measurePreserving.restrict_preimage hΩbig_meas
  let fstLp : Lp ℝ 2 (volume.restrict Ωmodel) :=
    Lp.compMeasurePreserving L hmp v.fst
  let preSnd : Lp 𝔼 2 (volume.restrict Ωmodel) :=
    Lp.compMeasurePreserving L hmp v.snd
  let sndLp : Lp (RealConeModel κ ι) 2 (volume.restrict Ωmodel) :=
    (L.symm.toContinuousLinearEquiv : 𝔼 →L[ℝ] RealConeModel κ ι).compLp preSnd
  let vmodel : L2Pair volume Ωmodel := WithLp.toLp 2 (fstLp, sndLp)
  have hfst_ae : (fstLp : RealConeModel κ ι → ℝ) =ᵐ[volume.restrict Ωmodel]
      fun y => v.fst (L y) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (f := L) (hf := hmp) v.fst] with y hy
    simpa [fstLp, Function.comp_apply] using hy
  have hsnd_ae : (sndLp : RealConeModel κ ι → RealConeModel κ ι) =ᵐ[volume.restrict Ωmodel]
      fun y => L.symm (v.snd (L y)) := by
    filter_upwards
      [(L.symm.toContinuousLinearEquiv : 𝔼 →L[ℝ] RealConeModel κ ι).coeFn_compLp preSnd,
        Lp.coeFn_compMeasurePreserving (f := L) (hf := hmp) v.snd] with y h1 h2
    change sndLp y = L.symm (v.snd (L y))
    rw [show sndLp y =
      ((L.symm.toContinuousLinearEquiv : 𝔼 →L[ℝ] RealConeModel κ ι).compLp preSnd) y from rfl,
      h1]
    have h2' : preSnd y = v.snd (L y) := by
      simpa [preSnd, Function.comp_apply] using h2
    rw [h2']
    rfl
  have hvm_W12 : vmodel ∈ W12 volume Ωmodel := by
    rw [mem_W12]
    intro φ hφ w
    have hLHS : ⟪vmodel.fst, (hφ.memLp_fderiv_apply (μ := volume) w 2 Ωmodel).toLp
        (fun y => fderiv ℝ φ y w)⟫_ℝ =
        ∫ y in Ωmodel, fstLp y * fderiv ℝ φ y w ∂volume := by
      change ⟪fstLp, (hφ.memLp_fderiv_apply (μ := volume) w 2 Ωmodel).toLp
        (fun y => fderiv ℝ φ y w)⟫_ℝ = _
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hφ.memLp_fderiv_apply (μ := volume) w 2 Ωmodel).coeFn_toLp] with y hy
      rw [hy]
      simp [mul_comm]
    have hRHS : ⟪vmodel.snd, (hφ.memLp_smul_vec (μ := volume) w 2 Ωmodel).toLp
        (fun y => φ y • w)⟫_ℝ =
        ∫ y in Ωmodel, ⟪sndLp y, φ y • w⟫_ℝ ∂volume := by
      change ⟪sndLp, (hφ.memLp_smul_vec (μ := volume) w 2 Ωmodel).toLp
        (fun y => φ y • w)⟫_ℝ = _
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hφ.memLp_smul_vec (μ := volume) w 2 Ωmodel).coeFn_toLp] with y hy
      rw [hy]
    rw [hLHS, hRHS]
    let ψ : 𝔼 → ℝ := fun x => φ (L.symm x)
    have hψ : IsTestFn Ωbig ψ := by
      refine ⟨hφ.contDiff.comp L.symm.contDiff,
        hφ.hasCompactSupport.comp_homeomorph L.symm.toHomeomorph, ?_⟩
      intro x hx
      have hx' := hφ.tsupport_subset (tsupport_comp_subset_preimage φ L.symm.continuous hx)
      have hx'' : L (L.symm x) ∈ Ωbig := hx'
      simpa using hx''
    have hW := ConicalKahler.Sobolev.integral_fst_mul_fderiv hv.1 hψ (L w)
    have hEq_left : (∫ x in Ωbig, v.fst x * fderiv ℝ φ (L.symm x) w ∂volume) =
        ∫ y in Ωmodel, v.fst (L y) * fderiv ℝ φ y w ∂volume := by
      have hsub := setIntegral_coneBall_comp_coordIso β e p (2 * R)
        (fun x : 𝔼 => v.fst x * fderiv ℝ φ (L.symm x) w)
      have hsub' : (∫ x in Ωbig, v.fst x * fderiv ℝ φ (L.symm x) w ∂volume) =
          ∫ y in Ωmodel, v.fst (L y) * fderiv ℝ φ (L.symm (L y)) w ∂volume := by
        simpa [Ωbig, Ωmodel, L] using hsub
      rw [hsub']
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [L]
    have hLeft1 : (∫ y in Ωmodel, fstLp y * fderiv ℝ φ y w ∂volume) =
        ∫ x in Ωbig, v.fst x * fderiv ℝ φ (L.symm x) w ∂volume := by
      rw [hEq_left]
      refine integral_congr_ae ?_
      filter_upwards [hfst_ae] with y hy
      rw [hy]
    have hLeft2 : (∫ x in Ωbig, v.fst x * fderiv ℝ φ (L.symm x) w ∂volume) =
        ∫ x in Ωbig, v.fst x * fderiv ℝ ψ x (L w) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards with x
      have hpt := fderiv_comp_coordIso_symm_apply e φ (hφ.differentiable (L.symm x)) w
      have hpt' : fderiv ℝ φ (L.symm x) w = fderiv ℝ ψ x (L w) := by
        simpa [ψ, L] using hpt.symm
      rw [hpt']
    have hEq_right : (∫ x in Ωbig, ⟪v.snd x, L w⟫_ℝ * ψ x ∂volume) =
        ∫ y in Ωmodel, ⟪v.snd (L y), L w⟫_ℝ * ψ (L y) ∂volume := by
      have hsub := setIntegral_coneBall_comp_coordIso β e p (2 * R)
        (fun x : 𝔼 => ⟪v.snd x, L w⟫_ℝ * ψ x)
      simpa [Ωbig, Ωmodel, L] using hsub
    have hRight1 : (∫ y in Ωmodel, ⟪sndLp y, φ y • w⟫_ℝ ∂volume) =
        ∫ x in Ωbig, ⟪v.snd x, L w⟫_ℝ * ψ x ∂volume := by
      rw [hEq_right]
      refine integral_congr_ae ?_
      filter_upwards [hsnd_ae] with y hy
      rw [hy, real_inner_smul_right]
      have hiso : ⟪L.symm (v.snd (L y)), w⟫_ℝ = ⟪v.snd (L y), L w⟫_ℝ := by
        rw [← L.inner_map_map (L.symm (v.snd (L y))) w]
        simp
      rw [hiso]
      simp [ψ, L, mul_comm]
    have hInner : (∫ x in Ωbig, ⟪v.snd x, L w⟫_ℝ * ψ x ∂volume) =
        ∫ x in Ωbig, ψ x * ⟪v.snd x, L w⟫_ℝ ∂volume := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    rw [hLeft1, hLeft2, hRight1, hInner]
    linarith
  have hgrad := isWeakFrameGradOn_of_mem_W12 β hvm_W12
  let G : ConeVar κ ι → RealConeModel κ ι → ℝ :=
    fun k y => frameGradOfPair β (fun z => L.symm (v.snd (L z))) k y
  have hG_ae : ∀ k, frameGradOfPair β (fun z => vmodel.snd z) k
      =ᵐ[volume.restrict Ωmodel] G k := by
    intro k
    filter_upwards [hsnd_ae] with y hy
    change frameGradOfPair β (fun z => sndLp z) k y = G k y
    simp only [frameGradOfPair, G]
    rw [hy]
  have hWFG0 : WeakFrameGradient β Ωmodel vmodel.fst
      (fun k y => frameGradOfPair β (fun z => vmodel.snd z) k y) := by
    refine ⟨Lp.memLp vmodel.fst, fun k => memLp_frameGradOfPair β vmodel k, ?_⟩
    intro k φ hφ
    have hφtest : IsTestFn (Ωmodel ∩ regularModel κ ι) φ :=
      ⟨RegularTest.contDiff_global hφ, hφ.2.1, hφ.2.2⟩
    have hgradk := hgrad k φ hφtest
    have hφΩ : ∀ y ∉ Ωmodel, φ y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport (fun h => hy (hφ.2.2 h).1)
    have hAdjΩ : ∀ y ∉ Ωmodel, adjFrame β k φ y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport (fun h =>
        hy (hφ.2.2 ((tsupport_adjFrame_subset β k φ) h)).1)
    have hL : (∫ y, vmodel.fst y * adjFrame β k φ y) =
        ∫ y in Ωmodel, vmodel.fst y * adjFrame β k φ y := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
        (s := Ωmodel) (f := fun y => vmodel.fst y * adjFrame β k φ y) ?_).symm
      intro y hy
      rw [hAdjΩ y hy, mul_zero]
    have hR : (∫ y, frameGradOfPair β (fun z => vmodel.snd z) k y * φ y) =
        ∫ y in Ωmodel, frameGradOfPair β (fun z => vmodel.snd z) k y * φ y := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
        (s := Ωmodel) (f := fun y => frameGradOfPair β (fun z => vmodel.snd z) k y * φ y) ?_).symm
      intro y hy
      rw [hφΩ y hy, mul_zero]
    rw [hL, hR]
    exact hgradk
  have hu_model_ae : (fun y => vmodel.fst y) =ᵐ[volume.restrict Ωmodel]
      fun y => v.fst (L y) := hfst_ae
  have hG_model_ae : ∀ k, (fun y => frameGradOfPair β (fun z => vmodel.snd z) k y)
      =ᵐ[volume.restrict Ωmodel] G k := hG_ae
  have hWFG1 : WeakFrameGradient β Ωmodel (fun y => v.fst (L y)) G :=
    hWFG0.congr_ae (isOpen_coneModelBall β e p (2 * R)).measurableSet
      hu_model_ae hG_model_ae
  exact ⟨G, hWFG1⟩

/-! ### A uniform Euclidean grid covering a cone ball -/

/-- Index type of the finite grid: `(2N+1)^d` vertices. -/
abbrev GridIdx (d N : ℕ) := Fin d → Fin (2 * N + 1)

/-- Grid spacing for cone balls: a fixed fraction of `R`, depending on `β`, `d` and `c₀`. -/
noncomputable def gridStep (β : κ → ConeAngle) (d : ℕ) (R c0 : ℝ) : ℝ :=
  c0 * R / (16 * ConeProduct.upperConst β * Real.sqrt d)

/-- Number of grid steps on each side.  It depends only on `β`, `d`, `c₀`. -/
noncomputable def gridN (β : κ → ConeAngle) (d : ℕ) (c0 : ℝ) : ℕ :=
  Nat.ceil (16 * ConeProduct.upperConst β * Real.sqrt d /
    (c0 * ConeProduct.lowerConst β)) + 1

/-- The integer displacement of the grid vertex `k`. -/
noncomputable def gridInt {d N : ℕ} (k : GridIdx d N) (j : Fin d) : ℤ :=
  (k j : ℕ) - (N : ℤ)

noncomputable def gridOffset (β : κ → ConeAngle) (R c0 : ℝ) (N : ℕ)
    (k : GridIdx d N) : 𝔼 :=
  WithLp.toLp 2 fun j : Fin d => gridStep β d R c0 * (gridInt k j : ℝ)

noncomputable def gridCenterE (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) : 𝔼 :=
  coordIso e p + gridOffset β R c0 N k

noncomputable def gridCenter (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) : RealConeModel κ ι :=
  (coordIso e).symm (gridCenterE β e p R c0 N k)

lemma gridCenter_coordIso (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    coordIso e (gridCenter β e p R c0 N k) = gridCenterE β e p R c0 N k := by
  simp [gridCenter]

lemma exists_gridIdx_of_abs_le {d N : ℕ} {m : Fin d → ℤ}
    (hm : ∀ j, |m j| ≤ (N : ℤ)) :
    ∃ k : GridIdx d N, ∀ j, gridInt k j = m j := by
  classical
  have hcoord : ∀ j : Fin d, ∃ kj : Fin (2 * N + 1), (kj : ℕ) - (N : ℤ) = m j := by
    intro j
    have hle := abs_le.mp (hm j)
    have hnn : 0 ≤ m j + (N : ℤ) := by omega
    have hlt : (m j + (N : ℤ)).toNat < 2 * N + 1 := by
      have hcast : ((m j + (N : ℤ)).toNat : ℤ) = m j + (N : ℤ) :=
        Int.toNat_of_nonneg hnn
      omega
    refine ⟨⟨(m j + (N : ℤ)).toNat, hlt⟩, ?_⟩
    simp only
    rw [Int.toNat_of_nonneg hnn]
    ring
  choose k hk using hcoord
  exact ⟨k, fun j => by simpa [gridInt] using hk j⟩

lemma exists_gridIdx_round {d N : ℕ} (u : Fin d → ℝ) (step : ℝ) (hstep : 0 < step)
    (hN : ∀ j, |u j / step| + 1 / 2 ≤ (N : ℝ)) :
    ∃ k : GridIdx d N, ∀ j, |u j - step * (gridInt k j : ℝ)| ≤ step / 2 := by
  classical
  let m : Fin d → ℤ := fun j => round (u j / step)
  have hm : ∀ j, |m j| ≤ (N : ℤ) := by
    intro j
    have h1 : |u j / step - (m j : ℝ)| ≤ 1 / 2 := abs_sub_round (u j / step)
    have h2real : |(m j : ℝ)| ≤ (N : ℝ) := by
      calc |(m j : ℝ)|
          = |(u j / step) + (-(u j / step - (m j : ℝ)))| := by ring_nf
        _ ≤ |u j / step| + |-(u j / step - (m j : ℝ))| := abs_add_le _ _
        _ = |u j / step| + |u j / step - (m j : ℝ)| := by rw [abs_neg]
        _ ≤ (N : ℝ) := by linarith [hN j]
    have hcast : ((|m j| : ℤ) : ℝ) = |(m j : ℝ)| := Int.cast_abs
    have hle_real : ((|m j| : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
      simpa [hcast] using h2real
    exact_mod_cast hle_real
  obtain ⟨k, hk⟩ := exists_gridIdx_of_abs_le hm
  refine ⟨k, fun j => ?_⟩
  rw [hk j]
  have hEq : u j - step * (m j : ℝ) = step * (u j / step - (m j : ℝ)) := by
    field_simp [hstep.ne']
  rw [hEq, abs_mul, abs_of_pos hstep]
  exact mul_le_mul_of_nonneg_left
    (by simpa [m] using abs_sub_round (u j / step)) hstep.le

lemma exists_near_grid (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (hd : 0 < d) {p : RealConeModel κ ι} {R c0 : ℝ}
    (hR : 0 < R) (hc0 : 0 < c0) (hcle : c0 ≤ 1 / 4) {x : 𝔼}
    (hx : x ∈ coneBall β e p R) :
    ∃ k : GridIdx d (gridN β d c0),
      ‖x - gridCenterE β e p R c0 (gridN β d c0) k‖ <
        c0 * R / (4 * ConeProduct.upperConst β) ∧
      dist (ConeProduct.mk (β := β) (gridCenter β e p R c0 (gridN β d c0) k))
        (ConeProduct.mk (β := β) p) < 3 * R / 2 := by
  classical
  let up := ConeProduct.upperConst β
  let low := ConeProduct.lowerConst β
  have hup : 0 < up := zero_lt_one.trans_le (ConeProduct.one_le_upperConst β)
  have hlow : 0 < low := ConeProduct.lowerConst_pos β
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let N := gridN β d c0
  let step := gridStep β d R c0
  have hstep : 0 < step := by
    simp only [step, gridStep]
    positivity
  let K : ℝ := 16 * up * Real.sqrt d / (c0 * low)
  have hN_bound : K + 1 / 2 ≤ (N : ℝ) := by
    have hceil : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil K
    have hNval : (N : ℝ) = (Nat.ceil K : ℝ) + 1 := by
      have hNK : N = Nat.ceil K + 1 := rfl
      rw [hNK]
      push_cast
      rfl
    rw [hNval]
    linarith
  let u : Fin d → ℝ := fun j => x j - (coordIso e p) j
  have hx_closed : x ∈ Metric.closedBall (coordIso e p) (R / low) :=
    coneBall_subset_closedBall β e p R hx
  have hxnorm : ‖x - coordIso e p‖ ≤ R / low := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx_closed
  have hu : ∀ j, |u j| ≤ R / low := by
    intro j
    have hcoord := PiLp.norm_apply_le (x - coordIso e p) j
    have hcoord' : |u j| ≤ ‖x - coordIso e p‖ := by
      simpa [u, Real.norm_eq_abs] using hcoord
    exact hcoord'.trans hxnorm
  have hratio : (R / low) / step = K := by
    simp only [step, gridStep, K, up, low]
    field_simp
  have hround_bound : ∀ j, |u j / step| + 1 / 2 ≤ (N : ℝ) := by
    intro j
    have hratioj : |u j / step| = |u j| / step := by
      rw [abs_div, abs_of_pos hstep]
    calc |u j / step| + 1 / 2 = |u j| / step + 1 / 2 := by rw [hratioj]
      _ ≤ (R / low) / step + 1 / 2 := by
            exact add_le_add (div_le_div_of_nonneg_right (hu j) hstep.le) le_rfl
      _ = K + 1 / 2 := by rw [hratio]
      _ ≤ (N : ℝ) := hN_bound
  obtain ⟨k, hkerr⟩ := exists_gridIdx_round u step hstep hround_bound
  let v : 𝔼 := x - gridCenterE β e p R c0 N k
  have hvcoord : ∀ j : Fin d, v j = u j - step * (gridInt k j : ℝ) := by
    intro j
    simp [v, gridCenterE, gridOffset, u, step, N, PiLp.sub_apply]
    ring
  have hvbound : ∀ j : Fin d, |v j| ≤ step / 2 := by
    intro j
    rw [hvcoord j]
    exact hkerr j
  have hdiste : ‖v‖ < c0 * R / (4 * up) := by
    have hsq' : ‖v‖ ^ 2 ≤ (c0 * R / (32 * up)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc (∑ j : Fin d, (v j) ^ 2) ≤ ∑ _j : Fin d, (step / 2) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hvbound j) 2
        _ = (d : ℝ) * (step / 2) ^ 2 := by simp
        _ = (c0 * R / (32 * up)) ^ 2 := by
            simp only [step, gridStep, up]
            have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
            have hupne : ConeProduct.upperConst β ≠ 0 :=
              (zero_lt_one.trans_le (ConeProduct.one_le_upperConst β)).ne'
            have hc0ne : c0 ≠ 0 := hc0.ne'
            have hRne : R ≠ 0 := hR.ne'
            have hsqrtne : Real.sqrt d ≠ 0 := hsqrt.ne'
            field_simp
            rw [Real.sq_sqrt hd0.le]
            ring
    have houtpos2 : 0 < c0 * R / (32 * up) := by positivity
    have hle2 : ‖v‖ ≤ c0 * R / (32 * up) := by
      have h1 : |‖v‖| ≤ |c0 * R / (32 * up)| := (sq_le_sq.mp hsq')
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos houtpos2] at h1
    have hlt_frac : c0 * R / (32 * up) < c0 * R / (4 * up) := by
      have hupne : up ≠ 0 := hup.ne'
      have hc0ne : c0 ≠ 0 := hc0.ne'
      have hRne : R ≠ 0 := hR.ne'
      field_simp
      nlinarith [mul_pos hc0 hR, hup]
    exact lt_of_le_of_lt hle2 hlt_frac
  refine ⟨k, ?_, ?_⟩
  · simpa [v] using hdiste
  · let xm : RealConeModel κ ι := (coordIso e).symm x
    let q := gridCenter β e p R c0 N k
    let mkq : ConeProduct β ι := ConeProduct.mk q
    let mkxm : ConeProduct β ι := ConeProduct.mk xm
    let mkp : ConeProduct β ι := ConeProduct.mk p
    have hqL : coordIso e q = gridCenterE β e p R c0 N k := by
      simp [q, gridCenter]
    have hxcone : dist mkxm mkp < R := by
      have hxpre : (coordIso e).symm x ∈ (coordIso e) ⁻¹' coneBall β e p R := by
        simpa using hx
      rw [preimage_coneBall_eq] at hxpre
      simpa [mkxm, mkp, xm] using hxpre
    have hdist_qx : dist mkq mkxm ≤ up * ‖q - xm‖ :=
      (ConeProduct.dist_bounds_uniform (β := β) q xm).2
    have hnorm_qx : ‖q - xm‖ = ‖x - gridCenterE β e p R c0 N k‖ := by
      have hL := (coordIso e).dist_map q xm
      rw [hqL] at hL
      have hLxm : coordIso e xm = x := by simp [xm]
      rw [hLxm] at hL
      calc ‖q - xm‖ = dist q xm := by rw [dist_eq_norm]
        _ = dist (gridCenterE β e p R c0 N k) x := hL.symm
        _ = ‖x - gridCenterE β e p R c0 N k‖ := by rw [dist_eq_norm, norm_sub_rev]
    have hdist_lt : dist mkq mkxm < R / 16 := by
      rw [hnorm_qx] at hdist_qx
      have h2 : up * ‖x - gridCenterE β e p R c0 N k‖ <
          up * (c0 * R / (4 * up)) :=
        mul_lt_mul_of_pos_left (by simpa [v] using hdiste) hup
      have h3 : up * (c0 * R / (4 * up)) ≤ R / 16 := by
        have hupne : up ≠ 0 := hup.ne'
        have heq : up * (c0 * R / (4 * up)) = c0 * R / 4 := by
          field_simp [hupne]
        rw [heq]
        have := mul_le_mul_of_nonneg_right hcle hR.le
        nlinarith
      exact (hdist_qx.trans_lt h2).trans_le h3
    have htri := dist_triangle mkq mkxm mkp
    have htotal : dist mkq mkp < 3 * R / 2 := by
      linarith
    simpa [q, mkq, mkp] using htotal

/-! ### Smooth partition of unity on the good grid balls -/

/-- The good grid vertices: those whose cone distance to `p` is `< 3R/2`. -/
def gridGood (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) : Prop :=
  dist (ConeProduct.mk (β := β) (gridCenter β e p R c0 N k))
    (ConeProduct.mk (β := β) p) < 3 * R / 2

noncomputable def gridGoodFinset (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) : Finset (GridIdx d N) := by
  classical
  exact Finset.univ.filter (gridGood β e p R c0 N)

lemma mem_gridGoodFinset (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    k ∈ gridGoodFinset β e p R c0 N ↔ gridGood β e p R c0 N k := by
  classical
  simp [gridGoodFinset]

lemma gridGoodFinset_card_le (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) :
    (gridGoodFinset β e p R c0 N).card ≤ Fintype.card (GridIdx d N) :=
  (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)

/-- Local Hessian radius `c₀ R / (2 upperConst β)`. -/
noncomputable def gridOut (β : κ → ConeAngle) (R c0 : ℝ) : ℝ :=
  c0 * (R / (2 * ConeProduct.upperConst β))

lemma gridOut_pos (β : κ → ConeAngle) {R c0 : ℝ} (hR : 0 < R) (hc0 : 0 < c0) :
    0 < gridOut β R c0 := by
  have hup : 0 < ConeProduct.upperConst β :=
    zero_lt_one.trans_le (ConeProduct.one_le_upperConst β)
  simp only [gridOut]
  positivity

/-- Positive version of `gridOut`, used only to define total bump functions. -/
noncomputable def gridRadius (β : κ → ConeAngle) (R c0 : ℝ) : ℝ :=
  if 0 < gridOut β R c0 then gridOut β R c0 else 1

lemma gridRadius_eq {β : κ → ConeAngle} {R c0 : ℝ} (h : 0 < gridOut β R c0) :
    gridRadius β R c0 = gridOut β R c0 := by
  simp [gridRadius, h]

lemma gridRadius_pos (β : κ → ConeAngle) (R c0 : ℝ) : 0 < gridRadius β R c0 := by
  unfold gridRadius
  split_ifs with h
  · exact h
  · norm_num

/-- Bump used in the partition of unity: supported in radius `7 out / 8`, equal to one on
radius `out / 2`. -/
noncomputable def gridBumpData (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    ContDiffBump (gridCenter β e p R c0 N k) where
  rIn := gridRadius β R c0 / 2
  rOut := 7 * gridRadius β R c0 / 8
  rIn_pos := by have h := gridRadius_pos β R c0; linarith
  rIn_lt_rOut := by have h := gridRadius_pos β R c0; linarith

noncomputable def gridBump (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    RealConeModel κ ι → ℝ :=
  gridBumpData β e p R c0 N k

/-- Auxiliary bump used to define a smooth cutoff equal to one on a neighbourhood of the
small cone ball. -/
noncomputable def gridCutData (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    ContDiffBump (gridCenter β e p R c0 N k) where
  rIn := gridRadius β R c0 / 2
  rOut := 3 * gridRadius β R c0 / 4
  rIn_pos := by have h := gridRadius_pos β R c0; linarith
  rIn_lt_rOut := by have h := gridRadius_pos β R c0; linarith

noncomputable def gridCut (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    RealConeModel κ ι → ℝ :=
  gridCutData β e p R c0 N k

lemma gridBump_contDiff (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    ContDiff ℝ ∞ (gridBump β e p R c0 N k) :=
  (gridBumpData β e p R c0 N k).contDiff

lemma gridCut_contDiff (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    ContDiff ℝ ∞ (gridCut β e p R c0 N k) :=
  (gridCutData β e p R c0 N k).contDiff

lemma gridBump_nonneg (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) (y : RealConeModel κ ι) :
    0 ≤ gridBump β e p R c0 N k y :=
  (gridBumpData β e p R c0 N k).nonneg

lemma gridBump_le_one (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) (y : RealConeModel κ ι) :
    gridBump β e p R c0 N k y ≤ 1 :=
  (gridBumpData β e p R c0 N k).le_one

lemma gridCut_nonneg (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) (y : RealConeModel κ ι) :
    0 ≤ gridCut β e p R c0 N k y :=
  (gridCutData β e p R c0 N k).nonneg

lemma gridCut_le_one (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) (y : RealConeModel κ ι) :
    gridCut β e p R c0 N k y ≤ 1 :=
  (gridCutData β e p R c0 N k).le_one

lemma gridBump_eq_one_of_dist_le (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N)
    {y : RealConeModel κ ι} (hy : dist y (gridCenter β e p R c0 N k) ≤ gridRadius β R c0 / 2) :
    gridBump β e p R c0 N k y = 1 :=
  (gridBumpData β e p R c0 N k).one_of_mem_closedBall
    (by simpa [Metric.mem_closedBall, gridBumpData] using hy)

lemma gridCut_eq_one_of_dist_le (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N)
    {y : RealConeModel κ ι} (hy : dist y (gridCenter β e p R c0 N k) ≤ gridRadius β R c0 / 2) :
    gridCut β e p R c0 N k y = 1 :=
  (gridCutData β e p R c0 N k).one_of_mem_closedBall
    (by simpa [Metric.mem_closedBall, gridCutData] using hy)

lemma gridBump_support (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    Function.support (gridBump β e p R c0 N k) =
      Metric.ball (gridCenter β e p R c0 N k) (7 * gridRadius β R c0 / 8) :=
  (gridBumpData β e p R c0 N k).support_eq

lemma gridCut_support (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    Function.support (gridCut β e p R c0 N k) =
      Metric.ball (gridCenter β e p R c0 N k) (3 * gridRadius β R c0 / 4) :=
  (gridCutData β e p R c0 N k).support_eq

lemma gridBump_tsupport_subset_localBall (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    tsupport (gridBump β e p R c0 N k) ⊆
      Metric.ball (gridCenter β e p R c0 N k) (gridRadius β R c0) := by
  rw [tsupport, gridBump_support]
  have hclosed : IsClosed (Metric.closedBall (gridCenter β e p R c0 N k)
      (7 * gridRadius β R c0 / 8)) := Metric.isClosed_closedBall
  refine (closure_minimal (fun y hy => Metric.ball_subset_closedBall hy) hclosed).trans ?_
  intro y hy
  rw [Metric.mem_closedBall] at hy
  rw [Metric.mem_ball]
  have hout := gridRadius_pos β R c0
  nlinarith

lemma gridCut_tsupport_subset_localBall (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    tsupport (gridCut β e p R c0 N k) ⊆
      Metric.ball (gridCenter β e p R c0 N k) (gridRadius β R c0) := by
  rw [tsupport, gridCut_support]
  have hclosed : IsClosed (Metric.closedBall (gridCenter β e p R c0 N k)
      (3 * gridRadius β R c0 / 4)) := Metric.isClosed_closedBall
  refine (closure_minimal (fun y hy => Metric.ball_subset_closedBall hy) hclosed).trans ?_
  intro y hy
  rw [Metric.mem_closedBall] at hy
  rw [Metric.mem_ball]
  have hout := gridRadius_pos β R c0
  nlinarith

/-- Sum of the good partition bumps. -/
noncomputable def gridS (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (y : RealConeModel κ ι) : ℝ :=
  ∑ k ∈ gridGoodFinset β e p R c0 N, gridBump β e p R c0 N k y

/-- Smooth cutoff equal to one near the `R`-cone ball; equals `1 - ∏(1 - cut_k)`. -/
noncomputable def gridEta (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (y : RealConeModel κ ι) : ℝ :=
  1 - ∏ k ∈ gridGoodFinset β e p R c0 N, (1 - gridCut β e p R c0 N k y)

/-- Partition weight of the good grid ball `k`. -/
noncomputable def gridWeight (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N)
    (y : RealConeModel κ ι) : ℝ :=
  gridEta β e p R c0 N y * gridBump β e p R c0 N k y / gridS β e p R c0 N y

lemma gridS_nonneg (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (y : RealConeModel κ ι) :
    0 ≤ gridS β e p R c0 N y := by
  unfold gridS
  exact Finset.sum_nonneg fun k _ => gridBump_nonneg β e p R c0 N k y

private lemma finset_prod_one_sub_bounds {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∀ a ∈ s, 0 ≤ f a) → (∀ a ∈ s, f a ≤ 1) →
    0 ≤ ∏ a ∈ s, (1 - f a) ∧ ∏ a ∈ s, (1 - f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | insert a s ha ih =>
      intro hf0 hf1
      rw [Finset.prod_insert ha]
      have hs0 : ∀ k ∈ s, 0 ≤ f k := fun k hk => hf0 k (Finset.mem_insert_of_mem hk)
      have hs1 : ∀ k ∈ s, f k ≤ 1 := fun k hk => hf1 k (Finset.mem_insert_of_mem hk)
      have htail := ih hs0 hs1
      have ha0 : 0 ≤ 1 - f a := by
        have := hf1 a (Finset.mem_insert_self a s); linarith
      have ha1 : 1 - f a ≤ 1 := by
        have := hf0 a (Finset.mem_insert_self a s); linarith
      constructor
      · exact mul_nonneg ha0 htail.1
      · have hm := mul_le_mul ha1 htail.2 htail.1 (by norm_num)
        simpa using hm

lemma gridEta_bounds (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (y : RealConeModel κ ι) :
    0 ≤ gridEta β e p R c0 N y ∧ gridEta β e p R c0 N y ≤ 1 := by
  have hb := finset_prod_one_sub_bounds (gridGoodFinset β e p R c0 N)
    (fun k => gridCut β e p R c0 N k y)
    (fun k _ => gridCut_nonneg β e p R c0 N k y)
    (fun k _ => gridCut_le_one β e p R c0 N k y)
  unfold gridEta
  constructor <;> linarith

lemma gridEta_nonneg (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (y : RealConeModel κ ι) :
    0 ≤ gridEta β e p R c0 N y :=
  (gridEta_bounds β e p R c0 N y).1

lemma gridEta_le_one (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (y : RealConeModel κ ι) :
    gridEta β e p R c0 N y ≤ 1 :=
  (gridEta_bounds β e p R c0 N y).2

lemma gridS_pos_of_dist_le (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) {k : GridIdx d N}
    (hk : k ∈ gridGoodFinset β e p R c0 N) {y : RealConeModel κ ι}
    (hy : dist y (gridCenter β e p R c0 N k) ≤ gridRadius β R c0 / 2) :
    0 < gridS β e p R c0 N y := by
  have hb := gridBump_eq_one_of_dist_le β e p R c0 N k hy
  have hle : gridBump β e p R c0 N k y ≤ gridS β e p R c0 N y := by
    unfold gridS
    exact Finset.single_le_sum (fun l _ => gridBump_nonneg β e p R c0 N l y) hk
  linarith

lemma gridEta_eq_one_of_dist_le (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) {k : GridIdx d N}
    (hk : k ∈ gridGoodFinset β e p R c0 N) {y : RealConeModel κ ι}
    (hy : dist y (gridCenter β e p R c0 N k) ≤ gridRadius β R c0 / 2) :
    gridEta β e p R c0 N y = 1 := by
  have hc := gridCut_eq_one_of_dist_le β e p R c0 N k hy
  unfold gridEta
  have hprod : ∏ l ∈ gridGoodFinset β e p R c0 N, (1 - gridCut β e p R c0 N l y) = 0 := by
    refine Finset.prod_eq_zero hk ?_
    rw [hc]
    ring
  rw [hprod]
  ring

lemma gridS_pos_of_bump_pos (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) {k : GridIdx d N}
    (hk : k ∈ gridGoodFinset β e p R c0 N) {y : RealConeModel κ ι}
    (hpos : 0 < gridBump β e p R c0 N k y) :
    0 < gridS β e p R c0 N y := by
  have hle : gridBump β e p R c0 N k y ≤ gridS β e p R c0 N y := by
    unfold gridS
    exact Finset.single_le_sum (fun l _ => gridBump_nonneg β e p R c0 N l y) hk
  linarith

lemma gridS_contDiff (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (gridS β e p R c0 N) := by
  unfold gridS
  exact ContDiff.sum fun k _ => gridBump_contDiff β e p R c0 N k

lemma gridEta_contDiff (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (gridEta β e p R c0 N) := by
  unfold gridEta
  refine contDiff_const.sub ?_
  refine contDiff_prod fun k _ => ?_
  exact contDiff_const.sub (gridCut_contDiff β e p R c0 N k)

/-- The partition weight is smooth everywhere. -/
lemma gridWeight_contDiff (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    ContDiff ℝ ∞ (gridWeight β e p R c0 N k) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hS : 0 < gridS β e p R c0 N y
  · have hScont : ContinuousAt (gridS β e p R c0 N) y :=
      (gridS_contDiff β e p R c0 N).continuous.continuousAt
    have hSne : gridS β e p R c0 N y ≠ 0 := hS.ne'
    have heta : ContDiffAt ℝ ∞ (gridEta β e p R c0 N) y :=
      (gridEta_contDiff β e p R c0 N).contDiffAt
    have hbump : ContDiffAt ℝ ∞ (gridBump β e p R c0 N k) y :=
      (gridBump_contDiff β e p R c0 N k).contDiffAt
    have hS_at : ContDiffAt ℝ ∞ (gridS β e p R c0 N) y :=
      (gridS_contDiff β e p R c0 N).contDiffAt
    have hdiv : ContDiffAt ℝ ∞
        (fun z => gridEta β e p R c0 N z * gridBump β e p R c0 N k z /
          gridS β e p R c0 N z) y :=
      (heta.mul hbump).div hS_at hSne
    change ContDiffAt ℝ ∞
      (fun z => gridEta β e p R c0 N z * gridBump β e p R c0 N k z /
        gridS β e p R c0 N z) y
    exact hdiv
  · have hSnonneg := gridS_nonneg β e p R c0 N y
    have hS0 : gridS β e p R c0 N y = 0 := le_antisymm (not_lt.mp hS) hSnonneg
    -- all bumps on the good set vanish at y
    have hbump0 : ∀ l ∈ gridGoodFinset β e p R c0 N,
        gridBump β e p R c0 N l y = 0 := by
      intro l hl
      have hsum0 : ∑ m ∈ gridGoodFinset β e p R c0 N,
          gridBump β e p R c0 N m y = 0 := hS0
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun m _ => gridBump_nonneg β e p R c0 N m y)).mp hsum0 l hl
    -- hence all cut functions vanish in a neighbourhood, so eta vanishes there
    have hcut_far : ∀ l ∈ gridGoodFinset β e p R c0 N,
        3 * gridRadius β R c0 / 4 < dist y (gridCenter β e p R c0 N l) := by
      intro l hl
      have hb0 := hbump0 l hl
      by_contra hle
      push_neg at hle
      -- if in the support ball then the bump is positive
      have hmemBall : y ∈ Metric.ball (gridCenter β e p R c0 N l)
          (7 * gridRadius β R c0 / 8) := by
        rw [Metric.mem_ball]
        have hrad := gridRadius_pos β R c0
        nlinarith
      have hpos := (gridBumpData β e p R c0 N l).pos_of_mem_ball hmemBall
      exact hpos.ne' hb0
    -- choose for each good vertex a neighbourhood where its cut function is zero
    have hcut_ev : ∀ᶠ z in 𝓝 y,
        ∀ l ∈ gridGoodFinset β e p R c0 N, gridCut β e p R c0 N l z = 0 := by
      rw [eventually_all_finset]
      intro l hl
      let δ : ℝ := (dist y (gridCenter β e p R c0 N l) - 3 * gridRadius β R c0 / 4) / 2
      have hδ : 0 < δ := by
        dsimp [δ]
        linarith [hcut_far l hl]
      refine eventually_nhds_iff.mpr
        ⟨Metric.ball y δ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
      intro z hz
      have hzy : dist z y < δ := by simpa [Metric.mem_ball] using hz
      have htri := dist_triangle y z (gridCenter β e p R c0 N l)
      have hge : 3 * gridRadius β R c0 / 4 <
          dist z (gridCenter β e p R c0 N l) := by
        have hy_eq : dist y (gridCenter β e p R c0 N l) =
            2 * δ + 3 * gridRadius β R c0 / 4 := by
          dsimp [δ]; ring
        have hzy' : dist y z < δ := by simpa [dist_comm] using hzy
        linarith
      exact (gridCutData β e p R c0 N l).zero_of_le_dist
        (by simpa [gridCutData] using hge.le)
    have hevzero : gridWeight β e p R c0 N k =ᶠ[𝓝 y] 0 := by
      filter_upwards [hcut_ev] with z hcut0
      have heta0 : gridEta β e p R c0 N z = 0 := by
        unfold gridEta
        have hprod : ∏ l ∈ gridGoodFinset β e p R c0 N,
            (1 - gridCut β e p R c0 N l z) = 1 := by
          refine Finset.prod_eq_one fun l hl => ?_
          rw [hcut0 l hl]
          ring
        rw [hprod]
        ring
      simp [gridWeight, heta0]
    exact contDiffAt_const.congr_of_eventuallyEq hevzero

lemma gridWeight_nonneg (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N)
    (y : RealConeModel κ ι) :
    0 ≤ gridWeight β e p R c0 N k y := by
  unfold gridWeight
  exact div_nonneg (mul_nonneg
    (gridEta_nonneg β e p R c0 N y) (gridBump_nonneg β e p R c0 N k y))
    (gridS_nonneg β e p R c0 N y)

lemma gridWeight_tsupport_subset_localBall (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    tsupport (gridWeight β e p R c0 N k) ⊆
      Metric.ball (gridCenter β e p R c0 N k) (gridRadius β R c0) := by
  have hsupp : tsupport (gridWeight β e p R c0 N k) ⊆
      tsupport (gridBump β e p R c0 N k) := by
    apply closure_mono
    intro y hy
    have hb : gridBump β e p R c0 N k y ≠ 0 := by
      intro h0
      apply hy
      unfold gridWeight
      simp [h0]
    exact Function.mem_support.mpr hb
  exact hsupp.trans (gridBump_tsupport_subset_localBall β e p R c0 N k)

lemma gridWeight_hasCompactSupport (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (k : GridIdx d N) :
    HasCompactSupport (gridWeight β e p R c0 N k) := by
  rw [HasCompactSupport]
  refine (isCompact_closedBall (gridCenter β e p R c0 N k)
    (gridRadius β R c0)).of_isClosed_subset (isClosed_tsupport _) ?_
  exact (gridWeight_tsupport_subset_localBall β e p R c0 N k).trans
    Metric.ball_subset_closedBall

lemma gridWeight_sum_eq_one_of_mem_coneBall (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R c0 : ℝ}
    (hR : 0 < R) (hc0 : 0 < c0) (hcle : c0 ≤ 1 / 4)
    {y : RealConeModel κ ι} (hy : y ∈ (coordIso e) ⁻¹' coneBall β e p R) :
    ∑ k ∈ gridGoodFinset β e p R c0 (gridN β d c0),
        gridWeight β e p R c0 (gridN β d c0) k y = 1 := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let N := gridN β d c0
  let x : 𝔼 := coordIso e y
  have hx : x ∈ coneBall β e p R := hy
  obtain ⟨k, hdistE, hgood⟩ :=
    exists_near_grid β e hd (p := p) (R := R) (c0 := c0) hR hc0 hcle (x := x) hx
  have hk : k ∈ gridGoodFinset β e p R c0 N :=
    (mem_gridGoodFinset β e p R c0 N k).mpr hgood
  have hdist_eq : dist y (gridCenter β e p R c0 N k) =
      ‖x - gridCenterE β e p R c0 N k‖ := by
    have hL := (coordIso e).dist_map y (gridCenter β e p R c0 N k)
    rw [gridCenter_coordIso] at hL
    calc dist y (gridCenter β e p R c0 N k)
        = dist (coordIso e y) (gridCenterE β e p R c0 N k) := hL.symm
      _ = ‖x - gridCenterE β e p R c0 N k‖ := by rw [dist_eq_norm]
  have hout := gridOut_pos β (c0 := c0) hR hc0
  have hrad : gridRadius β R c0 = gridOut β R c0 := gridRadius_eq hout
  have hdist_le : dist y (gridCenter β e p R c0 N k) ≤ gridRadius β R c0 / 2 := by
    rw [hrad]
    have hdistE' : ‖x - gridCenterE β e p R c0 N k‖ <
        c0 * R / (4 * ConeProduct.upperConst β) := hdistE
    have hhalf : c0 * R / (4 * ConeProduct.upperConst β) = gridOut β R c0 / 2 := by
      simp only [gridOut]
      ring
    rw [hdist_eq, ← hhalf]
    exact hdistE'.le
  have hSpos := gridS_pos_of_dist_le β e p R c0 N hk hdist_le
  have heta := gridEta_eq_one_of_dist_le β e p R c0 N hk hdist_le
  have hsum : ∑ k ∈ gridGoodFinset β e p R c0 N,
      gridWeight β e p R c0 N k y = gridEta β e p R c0 N y := by
    simp_rw [gridWeight]
    rw [← Finset.sum_div]
    have hnum : ∑ k ∈ gridGoodFinset β e p R c0 N,
        gridEta β e p R c0 N y * gridBump β e p R c0 N k y =
        gridEta β e p R c0 N y * gridS β e p R c0 N y := by
      unfold gridS
      rw [Finset.mul_sum]
    rw [hnum, mul_div_cancel_right₀ _ hSpos.ne']
  rw [hsum, heta]

lemma gridWeight_le_one_of_mem_coneBall (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R c0 : ℝ}
    (hR : 0 < R) (hc0 : 0 < c0) (hcle : c0 ≤ 1 / 4)
    {y : RealConeModel κ ι} (hy : y ∈ (coordIso e) ⁻¹' coneBall β e p R)
    {k : GridIdx d (gridN β d c0)}
    (hk : k ∈ gridGoodFinset β e p R c0 (gridN β d c0)) :
    gridWeight β e p R c0 (gridN β d c0) k y ≤ 1 := by
  classical
  have hsum := gridWeight_sum_eq_one_of_mem_coneBall (β := β) (e := e)
    (p := p) (R := R) (c0 := c0) hR hc0 hcle hy
  have hle : gridWeight β e p R c0 (gridN β d c0) k y ≤
      ∑ l ∈ gridGoodFinset β e p R c0 (gridN β d c0),
        gridWeight β e p R c0 (gridN β d c0) l y :=
    Finset.single_le_sum (fun l _ => gridWeight_nonneg β e p R c0 (gridN β d c0) l y) hk
  linarith

lemma gridWeight_mul_regularTest (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {p : RealConeModel κ ι} {R c0 : ℝ} (hR : 0 < R) (hc0 : 0 < c0)
    {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest ((coordIso e) ⁻¹' coneBall β e p R) φ)
    (k : GridIdx d (gridN β d c0)) :
    RegularTest
      (Metric.ball (gridCenter β e p R c0 (gridN β d c0) k) (gridOut β R c0))
      (fun y => gridWeight β e p R c0 (gridN β d c0) k y * φ y) := by
  have hout := gridOut_pos β (c0 := c0) hR hc0
  have hrad : gridRadius β R c0 = gridOut β R c0 := gridRadius_eq hout
  have hglob : ContDiff ℝ ∞
      (fun y => gridWeight β e p R c0 (gridN β d c0) k y * φ y) :=
    (gridWeight_contDiff β e p R c0 (gridN β d c0) k).mul (RegularTest.contDiff_global hφ)
  have hcomp_w := gridWeight_hasCompactSupport β e p R c0 (gridN β d c0) k
  have hcomp : HasCompactSupport
      (fun y => gridWeight β e p R c0 (gridN β d c0) k y * φ y) :=
    HasCompactSupport.mul_right (f' := φ) hcomp_w
  refine ⟨hglob.contDiffOn, hcomp, ?_⟩
  intro y hy
  have hw : y ∈ tsupport (gridWeight β e p R c0 (gridN β d c0) k) :=
    tsupport_mul_subset_left hy
  have hφy : y ∈ tsupport φ := tsupport_mul_subset_right hy
  refine ⟨?_, (hφ.2.2 hφy).2⟩
  have hball := gridWeight_tsupport_subset_localBall β e p R c0 (gridN β d c0) k hw
  rw [hrad] at hball
  exact hball

lemma gridGood_ball_subset_coneBall (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {p : RealConeModel κ ι} {R c0 : ℝ} (hR : 0 < R)
    (N : ℕ) {k : GridIdx d N}
    (hgood : gridGood β e p R c0 N k) :
    Metric.ball (coordIso e (gridCenter β e p R c0 N k))
        (R / (2 * ConeProduct.upperConst β)) ⊆
      coneBall β e p (2 * R) := by
  classical
  let up := ConeProduct.upperConst β
  have hup : 0 < up := zero_lt_one.trans_le (ConeProduct.one_le_upperConst β)
  let q := gridCenter β e p R c0 N k
  let mkq : ConeProduct β ι := ConeProduct.mk q
  let mkp : ConeProduct β ι := ConeProduct.mk p
  intro x hx
  have hxnorm : ‖x - coordIso e q‖ < R / (2 * up) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  let y : RealConeModel κ ι := (coordIso e).symm x
  have hxy : x = coordIso e y := by simp [y]
  have hnorm_yq : ‖y - q‖ = ‖x - coordIso e q‖ := by
    have hL := (coordIso e).dist_map y q
    have hLx : coordIso e y = x := by simp [y]
    rw [hLx] at hL
    simpa [dist_eq_norm, norm_sub_rev] using hL.symm
  have hdist_yq : dist (ConeProduct.mk (β := β) y) mkq ≤ up * ‖y - q‖ :=
    (ConeProduct.dist_bounds_uniform (β := β) y q).2
  have hdist_qp : dist mkq mkp < 3 * R / 2 := hgood
  have hup_term : up * (R / (2 * up)) = R / 2 := by
    have hupne : up ≠ 0 := hup.ne'
    field_simp [hupne]
  have htri := dist_triangle (ConeProduct.mk (β := β) y) mkq mkp
  have htarget : dist (ConeProduct.mk (β := β) y) mkp < 2 * R := by
    have h1 : dist (ConeProduct.mk (β := β) y) mkq < up * (R / (2 * up)) := by
      have hstep : dist (ConeProduct.mk (β := β) y) mkq ≤
          up * ‖x - coordIso e q‖ := by
        rw [hnorm_yq] at hdist_yq
        exact hdist_yq
      have hlt : up * ‖x - coordIso e q‖ < up * (R / (2 * up)) :=
        mul_lt_mul_of_pos_left hxnorm hup
      exact hstep.trans_lt hlt
    rw [hup_term] at h1
    linarith
  have hycone : y ∈ (coordIso e) ⁻¹' coneBall β e p (2 * R) := by
    rw [preimage_coneBall_eq]
    simpa [Metric.mem_ball, mkp, y] using htarget
  have hxcone : coordIso e y ∈ coneBall β e p (2 * R) := hycone
  simpa [hxy] using hxcone

lemma exists_good_grid_dist_lt (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (hd : 0 < d) {p : RealConeModel κ ι} {R c0 : ℝ}
    (hR : 0 < R) (hc0 : 0 < c0) (hcle : c0 ≤ 1 / 4)
    {y : RealConeModel κ ι} (hy : y ∈ (coordIso e) ⁻¹' coneBall β e p R) :
    ∃ k : GridIdx d (gridN β d c0),
      k ∈ gridGoodFinset β e p R c0 (gridN β d c0) ∧
      dist y (gridCenter β e p R c0 (gridN β d c0) k) < gridRadius β R c0 / 2 := by
  classical
  let N := gridN β d c0
  let x : 𝔼 := coordIso e y
  have hx : x ∈ coneBall β e p R := hy
  obtain ⟨k, hdistE, hgood⟩ :=
    exists_near_grid β e hd (p := p) (R := R) (c0 := c0) hR hc0 hcle (x := x) hx
  refine ⟨k, (mem_gridGoodFinset β e p R c0 N k).mpr hgood, ?_⟩
  have hdist_eq : dist y (gridCenter β e p R c0 N k) =
      ‖x - gridCenterE β e p R c0 N k‖ := by
    have hL := (coordIso e).dist_map y (gridCenter β e p R c0 N k)
    rw [gridCenter_coordIso] at hL
    calc dist y (gridCenter β e p R c0 N k)
        = dist (coordIso e y) (gridCenterE β e p R c0 N k) := hL.symm
      _ = ‖x - gridCenterE β e p R c0 N k‖ := by rw [dist_eq_norm]
  have hout := gridOut_pos β (c0 := c0) hR hc0
  have hrad : gridRadius β R c0 = gridOut β R c0 := gridRadius_eq hout
  rw [hdist_eq, hrad]
  have hhalf : c0 * R / (4 * ConeProduct.upperConst β) = gridOut β R c0 / 2 := by
    simp only [gridOut]; ring
  rwa [← hhalf]

lemma gridEta_eq_one_of_mem_coneBall (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {p : RealConeModel κ ι} {R c0 : ℝ}
    (hR : 0 < R) (hc0 : 0 < c0) (hcle : c0 ≤ 1 / 4)
    {y : RealConeModel κ ι} (hy : y ∈ (coordIso e) ⁻¹' coneBall β e p R) :
    gridEta β e p R c0 (gridN β d c0) y = 1 := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨k, hk, hdist⟩ := exists_good_grid_dist_lt β e hd hR hc0 hcle hy
  exact gridEta_eq_one_of_dist_le β e p R c0 (gridN β d c0) hk hdist.le

lemma gridEta_eventuallyEq_one_of_mem_coneBall (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d)
    {p : RealConeModel κ ι} {R c0 : ℝ}
    (hR : 0 < R) (hc0 : 0 < c0) (hcle : c0 ≤ 1 / 4)
    {y : RealConeModel κ ι} (hy : y ∈ (coordIso e) ⁻¹' coneBall β e p R) :
    gridEta β e p R c0 (gridN β d c0) =ᶠ[𝓝 y] fun _ => 1 := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨k, hk, hdist⟩ := exists_good_grid_dist_lt β e hd hR hc0 hcle hy
  let δ : ℝ := gridRadius β R c0 / 2 - dist y (gridCenter β e p R c0 (gridN β d c0) k)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine eventually_nhds_iff.mpr
    ⟨Metric.ball y δ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
  intro z hz
  have hzy : dist z y < δ := by simpa [Metric.mem_ball] using hz
  have htri := dist_triangle z y (gridCenter β e p R c0 (gridN β d c0) k)
  have hdist_le : dist z (gridCenter β e p R c0 (gridN β d c0) k) ≤
      gridRadius β R c0 / 2 := by
    have hlt : dist z (gridCenter β e p R c0 (gridN β d c0) k) <
        gridRadius β R c0 / 2 := by
      have hδeq : dist y (gridCenter β e p R c0 (gridN β d c0) k) + δ =
          gridRadius β R c0 / 2 := by dsimp [δ]; ring
      linarith
    exact hlt.le
  exact gridEta_eq_one_of_dist_le β e p R c0 (gridN β d c0) hk hdist_le

lemma gridEta_eq_zero_of_gridS_eq_zero (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ)
    {y : RealConeModel κ ι} (hS0 : gridS β e p R c0 N y = 0) :
    gridEta β e p R c0 N y = 0 := by
  classical
  have hbump0 : ∀ l ∈ gridGoodFinset β e p R c0 N,
      gridBump β e p R c0 N l y = 0 := by
    intro l hl
    have hsum0 : ∑ m ∈ gridGoodFinset β e p R c0 N,
        gridBump β e p R c0 N m y = 0 := hS0
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun m _ => gridBump_nonneg β e p R c0 N m y)).mp hsum0 l hl
  have hcut0 : ∀ l ∈ gridGoodFinset β e p R c0 N,
      gridCut β e p R c0 N l y = 0 := by
    intro l hl
    have hb0 := hbump0 l hl
    have hdist : 7 * gridRadius β R c0 / 8 ≤ dist y (gridCenter β e p R c0 N l) := by
      by_contra hlt
      push Not at hlt
      have hmem : y ∈ Metric.ball (gridCenter β e p R c0 N l)
          (7 * gridRadius β R c0 / 8) := by
        simpa [Metric.mem_ball] using hlt
      have hpos := (gridBumpData β e p R c0 N l).pos_of_mem_ball hmem
      exact hpos.ne' hb0
    have hrad := gridRadius_pos β R c0
    exact (gridCutData β e p R c0 N l).zero_of_le_dist
      (by simpa [gridCutData] using (show 3 * gridRadius β R c0 / 4 ≤
        dist y (gridCenter β e p R c0 N l) by nlinarith))
  unfold gridEta
  have hprod : ∏ l ∈ gridGoodFinset β e p R c0 N,
      (1 - gridCut β e p R c0 N l y) = 1 := by
    refine Finset.prod_eq_one fun l hl => ?_
    rw [hcut0 l hl]
    ring
  rw [hprod]
  ring

lemma gridWeight_sum_eq_eta (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) (y : RealConeModel κ ι) :
    ∑ k ∈ gridGoodFinset β e p R c0 N, gridWeight β e p R c0 N k y =
      gridEta β e p R c0 N y := by
  classical
  by_cases hSpos : 0 < gridS β e p R c0 N y
  · have hSne := hSpos.ne'
    simp_rw [gridWeight]
    rw [← Finset.sum_div]
    have hnum : ∑ k ∈ gridGoodFinset β e p R c0 N,
        gridEta β e p R c0 N y * gridBump β e p R c0 N k y =
        gridEta β e p R c0 N y * gridS β e p R c0 N y := by
      unfold gridS
      rw [Finset.mul_sum]
    rw [hnum, mul_div_cancel_right₀ _ hSne]
  · have hS0 : gridS β e p R c0 N y = 0 :=
      le_antisymm (not_lt.mp hSpos) (gridS_nonneg β e p R c0 N y)
    have heta0 := gridEta_eq_zero_of_gridS_eq_zero β e p R c0 N hS0
    have hzero : ∀ k ∈ gridGoodFinset β e p R c0 N,
        gridWeight β e p R c0 N k y = 0 := by
      intro k _
      simp [gridWeight, heta0]
    rw [Finset.sum_eq_zero hzero, heta0]

lemma gridWeight_le_one_of_good (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    (p : RealConeModel κ ι) (R c0 : ℝ) (N : ℕ) {k : GridIdx d N}
    (hk : k ∈ gridGoodFinset β e p R c0 N) (y : RealConeModel κ ι) :
    gridWeight β e p R c0 N k y ≤ 1 := by
  classical
  unfold gridWeight
  by_cases hSpos : 0 < gridS β e p R c0 N y
  · have hSne := hSpos.ne'
    have hb_le_S : gridBump β e p R c0 N k y ≤ gridS β e p R c0 N y := by
      unfold gridS
      exact Finset.single_le_sum
        (fun l _ => gridBump_nonneg β e p R c0 N l y) hk
    have heta_le : gridEta β e p R c0 N y ≤ 1 := gridEta_le_one β e p R c0 N y
    have heta_nn : 0 ≤ gridEta β e p R c0 N y := gridEta_nonneg β e p R c0 N y
    have hb_nn : 0 ≤ gridBump β e p R c0 N k y := gridBump_nonneg β e p R c0 N k y
    have hnum_le : gridEta β e p R c0 N y * gridBump β e p R c0 N k y ≤
        gridS β e p R c0 N y := by
      calc gridEta β e p R c0 N y * gridBump β e p R c0 N k y
          ≤ 1 * gridBump β e p R c0 N k y :=
            mul_le_mul_of_nonneg_right heta_le hb_nn
        _ = gridBump β e p R c0 N k y := by ring
        _ ≤ gridS β e p R c0 N y := hb_le_S
    exact (div_le_one hSpos).mpr hnum_le
  · have hS0 : gridS β e p R c0 N y = 0 :=
      le_antisymm (not_lt.mp hSpos) (gridS_nonneg β e p R c0 N y)
    have heta0 := gridEta_eq_zero_of_gridS_eq_zero β e p R c0 N hS0
    simp [gridWeight, heta0]

lemma frameD_gridEta_eq_zero_of_mem_coneBall (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R c0 : ℝ}
    (hR : 0 < R) (hc0 : 0 < c0) (hcle : c0 ≤ 1 / 4)
    {y : RealConeModel κ ι}
    (hy : y ∈ (coordIso e) ⁻¹' coneBall β e p R)
    (hyreg : y ∈ regularModel κ ι) (i : ConeVar κ ι) :
    frameD β i (gridEta β e p R c0 (gridN β d c0)) y = 0 := by
  have heta_diff : DifferentiableAt ℝ (gridEta β e p R c0 (gridN β d c0)) y :=
    (gridEta_contDiff β e p R c0 (gridN β d c0)).differentiable (by simp) y
  rw [frameD_eq_dirField_m5 β i hyreg heta_diff]
  have hev : (gridEta β e p R c0 (gridN β d c0)) =ᶠ[𝓝 y]
      (fun _ : RealConeModel κ ι => (1 : ℝ)) :=
    gridEta_eventuallyEq_one_of_mem_coneBall β e hR hc0 hcle hy
  have hfderiv : fderiv ℝ (gridEta β e p R c0 (gridN β d c0)) y = 0 := by
    have h := hev.fderiv_eq (𝕜 := ℝ)
    simpa using h
  change fderiv ℝ (gridEta β e p R c0 (gridN β d c0)) y
    (frameField_m5 β i y) = 0
  rw [hfderiv]
  simp

lemma sum_adjFrame_weight_mul_eq (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {p : RealConeModel κ ι} {R c0 : ℝ}
    (hR : 0 < R) (hc0 : 0 < c0) (hcle : c0 ≤ 1 / 4)
    {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest ((coordIso e) ⁻¹' coneBall β e p R) φ)
    (i : ConeVar κ ι) {y : RealConeModel κ ι}
    (hyΩ : y ∈ (coordIso e) ⁻¹' coneBall β e p R)
    (hyreg : y ∈ regularModel κ ι) :
    ∑ k ∈ gridGoodFinset β e p R c0 (gridN β d c0),
        adjFrame β i
          (fun z => gridWeight β e p R c0 (gridN β d c0) k z * φ z) y =
      adjFrame β i φ y := by
  classical
  let N := gridN β d c0
  let S := gridGoodFinset β e p R c0 N
  have hW1 : ∑ k ∈ S, gridWeight β e p R c0 N k y = 1 :=
    gridWeight_sum_eq_one_of_mem_coneBall (β := β) (e := e)
      (p := p) (R := R) (c0 := c0) hR hc0 hcle hyΩ
  have hdiffw : ∀ k ∈ S, DifferentiableAt ℝ (gridWeight β e p R c0 N k) y :=
    fun k _ => (gridWeight_contDiff β e p R c0 N k).differentiable (by simp) y
  have hdiffφ : DifferentiableAt ℝ φ y :=
    (RegularTest.contDiff_global hφ).differentiable (by simp) y
  have hfs := frameD_sum β i S hyreg hdiffw
  have hsum_fun : (fun z => ∑ k ∈ S, gridWeight β e p R c0 N k z) =
      gridEta β e p R c0 N := by
    funext z
    exact gridWeight_sum_eq_eta β e p R c0 N z
  have hderiv_sum : ∑ k ∈ S, frameD β i (gridWeight β e p R c0 N k) y = 0 := by
    rw [← hfs, hsum_fun]
    exact frameD_gridEta_eq_zero_of_mem_coneBall β e hR hc0 hcle hyΩ hyreg i
  have hexpand :
      ∑ k ∈ S, adjFrame β i
        (fun z => gridWeight β e p R c0 N k z * φ z) y =
      ∑ k ∈ S, (gridWeight β e p R c0 N k y * frameD β i φ y +
        φ y * frameD β i (gridWeight β e p R c0 N k) y +
        divFrame β i y * (gridWeight β e p R c0 N k y * φ y)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold adjFrame
    rw [m4_frameD_mul β hyreg (hdiffw k hk) hdiffφ i]
  calc
    ∑ k ∈ S, adjFrame β i
        (fun z => gridWeight β e p R c0 N k z * φ z) y
        = ∑ k ∈ S, (gridWeight β e p R c0 N k y * frameD β i φ y +
            φ y * frameD β i (gridWeight β e p R c0 N k) y +
            divFrame β i y * (gridWeight β e p R c0 N k y * φ y)) := hexpand
    _ = (∑ k ∈ S, gridWeight β e p R c0 N k y) * frameD β i φ y +
          φ y * (∑ k ∈ S, frameD β i (gridWeight β e p R c0 N k) y) +
          divFrame β i y * ((∑ k ∈ S, gridWeight β e p R c0 N k y) * φ y) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        have h3 : ∑ k ∈ S, divFrame β i y *
            (gridWeight β e p R c0 N k y * φ y) =
            divFrame β i y * ((∑ k ∈ S, gridWeight β e p R c0 N k y) * φ y) := by
          rw [← Finset.mul_sum, Finset.sum_mul]
        rw [h3]
    _ = frameD β i φ y + 0 + divFrame β i y * φ y := by
        rw [hW1, hderiv_sum]
        ring
    _ = adjFrame β i φ y := by
        unfold adjFrame
        ring

lemma memLp_gridWeight_mul_local (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d)
    {p : RealConeModel κ ι} {R c0 : ℝ} (hR : 0 < R) (hc0 : 0 < c0)
    (N : ℕ) {k : GridIdx d N} (hk : k ∈ gridGoodFinset β e p R c0 N)
    {h : RealConeModel κ ι → ℝ}
    (hh : MemLp h 2 (volume.restrict
      (Metric.ball (gridCenter β e p R c0 N k) (gridOut β R c0)))) :
    MemLp (fun y => gridWeight β e p R c0 N k y * h y) 2
      (volume.restrict ((coordIso e) ⁻¹' coneBall β e p R)) := by
  classical
  let O : Set (RealConeModel κ ι) :=
    Metric.ball (gridCenter β e p R c0 N k) (gridOut β R c0)
  let Ω := (coordIso e) ⁻¹' coneBall β e p R
  let Sset : Set (RealConeModel κ ι) := Ω ∩ O
  have hOmeas : MeasurableSet O := measurableSet_ball
  have hΩmeas : MeasurableSet Ω :=
    (isOpen_coneModelBall β e p R).measurableSet
  have hSmeas : MeasurableSet Sset := hΩmeas.inter hOmeas
  have hS_sub_O : Sset ⊆ O := inter_subset_right
  have hhS : MemLp h 2 (volume.restrict Sset) :=
    hh.mono_measure (Measure.restrict_mono hS_sub_O le_rfl)
  have hw_cont : Continuous (gridWeight β e p R c0 N k) :=
    (gridWeight_contDiff β e p R c0 N k).continuous
  have hw_aesm : AEStronglyMeasurable (gridWeight β e p R c0 N k)
      (volume.restrict Sset) :=
    hw_cont.aestronglyMeasurable
  have hprod_aesm : AEStronglyMeasurable
      (fun y => gridWeight β e p R c0 N k y * h y)
      (volume.restrict Sset) :=
    hw_aesm.mul hhS.aestronglyMeasurable
  have hprod_mem : MemLp (fun y => gridWeight β e p R c0 N k y * h y) 2
      (volume.restrict Sset) := by
    refine hhS.of_le_mul hprod_aesm ?_ (c := 1)
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hw_nn : 0 ≤ gridWeight β e p R c0 N k y :=
      gridWeight_nonneg β e p R c0 N k y
    have hw_le : gridWeight β e p R c0 N k y ≤ 1 :=
      gridWeight_le_one_of_good β e p R c0 N hk y
    have hw_abs : |gridWeight β e p R c0 N k y| ≤ 1 := by
      rw [abs_of_nonneg hw_nn]; exact hw_le
    calc |gridWeight β e p R c0 N k y| * |h y|
        ≤ 1 * |h y| := mul_le_mul_of_nonneg_right hw_abs (abs_nonneg _)
      _ = 1 * ‖h y‖ := by rw [Real.norm_eq_abs]
  have hind : MemLp (Sset.indicator (fun y => gridWeight β e p R c0 N k y * h y)) 2
      (volume.restrict Ω) := by
    rw [memLp_indicator_iff_restrict hSmeas]
    have hrestrict : (volume.restrict Ω).restrict Sset = volume.restrict Sset :=
      Measure.restrict_restrict_of_subset (show Sset ⊆ Ω from inter_subset_left)
    rw [hrestrict]
    exact hprod_mem
  have heq : Sset.indicator (fun y => gridWeight β e p R c0 N k y * h y)
      =ᵐ[volume.restrict Ω] fun y => gridWeight β e p R c0 N k y * h y := by
    filter_upwards [ae_restrict_mem hΩmeas] with y hyΩ
    by_cases hyO : y ∈ O
    · simp [Sset, hyΩ, hyO]
    · have hw0 : gridWeight β e p R c0 N k y = 0 := by
        have hsub := gridWeight_tsupport_subset_localBall β e p R c0 N k
        have hrad := gridRadius_eq (gridOut_pos β (c0 := c0) hR hc0)
        by_contra hne
        apply hyO
        have hmem := hsub (subset_tsupport _ (Function.mem_support.mpr hne))
        simpa [O, hrad] using hmem
      simp [Sset, hyΩ, hyO, hw0]
  exact MemLp.ae_eq heq hind

lemma memLp_finset_sum_generic {α X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Finset α} {f : α → X → ℝ}
    (h : ∀ a ∈ s, MemLp (f a) 2 μ) :
    MemLp (fun x => ∑ a ∈ s, f a x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (MemLp.zero : MemLp (fun _ : X => (0 : ℝ)) 2 μ)
  | insert a s ha ih =>
      have ha_mem : MemLp (f a) 2 μ := h a (Finset.mem_insert_self a s)
      have hs_mem : ∀ b ∈ s, MemLp (f b) 2 μ :=
        fun b hb => h b (Finset.mem_insert_of_mem hb)
      have ih' := ih hs_mem
      have hadd := ha_mem.add ih'
      have hfun : (fun x => ∑ b ∈ insert a s, f b x) =
          f a + (fun x => ∑ b ∈ s, f b x) := by
        funext x
        rw [Finset.sum_insert ha]
        rfl
      rw [hfun]
      exact hadd

lemma integrable_of_memLp_restrict_of_tsupport_subset
    {Ω : Set (RealConeModel κ ι)} (hΩ : MeasurableSet Ω) (hΩfin : volume Ω < ⊤)
    {f : RealConeModel κ ι → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hsub : tsupport f ⊆ Ω) :
    Integrable f volume := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr hΩfin.ne
  have hi : Integrable (Ω.indicator f) volume :=
    IntegrableOn.integrable_indicator (hf.integrable (by norm_num)) hΩ
  refine hi.congr ?_
  filter_upwards with y
  by_cases hy : y ∈ Ω
  · simp [hy]
  · have hzero : f y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy (hsub h))
    simp [hy, hzero]

lemma sq_sum_weight_mul_le_sum_weight_mul_sq {α : Type*} (s : Finset α)
    (w h : α → ℝ)
    (hw_nonneg : ∀ k ∈ s, 0 ≤ w k)
    (hw_sum : ∑ k ∈ s, w k = 1) :
    (∑ k ∈ s, w k * h k) ^ 2 ≤
      ∑ k ∈ s, w k * (h k) ^ 2 := by
  classical
  let a : α → ℝ := fun k => Real.sqrt (w k)
  let b : α → ℝ := fun k => Real.sqrt (w k) * h k
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have ha2 : ∀ k ∈ s, a k ^ 2 = w k := by
    intro k hk
    dsimp [a]
    exact Real.sq_sqrt (hw_nonneg k hk)
  have hb2 : ∀ k ∈ s, b k ^ 2 = w k * (h k) ^ 2 := by
    intro k hk
    dsimp [b]
    rw [mul_pow, ha2 k hk]
  have hLHS : ∑ k ∈ s, a k * b k = ∑ k ∈ s, w k * h k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp [a, b]
    rw [← mul_assoc, Real.mul_self_sqrt (hw_nonneg k hk)]
  have hA : ∑ k ∈ s, a k ^ 2 = ∑ k ∈ s, w k :=
    Finset.sum_congr rfl ha2
  have hB : ∑ k ∈ s, b k ^ 2 = ∑ k ∈ s, w k * (h k) ^ 2 :=
    Finset.sum_congr rfl hb2
  rw [hLHS, hA, hB, hw_sum, one_mul] at hCS
  exact hCS

lemma local_restrict_fst_ae (e : RealConeIndex κ ι ≃ Fin d)
    {q : RealConeModel κ ι} {ri out : ℝ}
    (hOsub : Metric.ball q out ⊆ Metric.ball q ri)
    {Ω : Set 𝔼} (hball : Metric.ball (coordIso e q) ri ⊆ Ω)
    (v : L2Pair volume Ω) :
    (fun y => (L2Pair.restrict hball v).fst (coordIso e y))
      =ᵐ[volume.restrict (Metric.ball q out)]
      fun y => v.fst (coordIso e y) := by
  let L := coordIso e
  have hbase : restrictLp hball v.fst =ᵐ[volume.restrict (Metric.ball (L q) ri)] v.fst :=
    restrictLp_ae hball v.fst
  have hmp : MeasurePreserving L (volume.restrict (Metric.ball q ri))
      (volume.restrict (Metric.ball (L q) ri)) := by
    have h := L.measurePreserving.restrict_preimage
      (s := Metric.ball (L q) ri) measurableSet_ball
    rwa [L.isometry.preimage_ball] at h
  have hcomp : (fun y => restrictLp hball v.fst (L y))
      =ᵐ[volume.restrict (Metric.ball q ri)] fun y => v.fst (L y) := by
    have h := hmp.quasiMeasurePreserving.ae_eq_comp hbase
    filter_upwards [h] with y hy
    simpa [Function.comp_def] using hy
  have hsub := ae_restrict_of_ae_restrict_of_subset hOsub hcomp
  change (fun y => restrictLp hball v.fst (coordIso e y))
      =ᵐ[volume.restrict (Metric.ball q out)] fun y => v.fst (coordIso e y)
  filter_upwards [hsub] with y hy
  simpa [L, Function.comp_def] using hy

lemma align_local_WeakCovariantHessian {Ωall O : Set (RealConeModel κ ι)}
    {β : κ → ConeAngle} {u u' : RealConeModel κ ι → ℝ}
    {G G' : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hOopen : IsOpen O) (hOfin : volume O < ⊤) (hOsub_all : O ⊆ Ωall)
    (hWFGall : WeakFrameGradient β Ωall u G)
    (A : WeakCovariantHessian β O u' G')
    (hu : u' =ᵐ[volume.restrict O] u) :
    ∃ B : WeakCovariantHessian β O u G, ∀ i j, B.H i j = A.H i j := by
  have hWFG_restrict : WeakFrameGradient β O u G := hWFGall.restrict hOsub_all
  have hWFG_congr : WeakFrameGradient β O u' G :=
    hWFG_restrict.congr_ae hOopen.measurableSet hu.symm
      (fun j => EventuallyEq.rfl)
  have hG : ∀ j, G' j =ᵐ[volume.restrict O] G j :=
    fun j => WeakFrameGradient.eq_ae hOopen hOfin
      A.toWeakFrameGradient hWFG_congr j
  refine ⟨A.congr_ae hOopen.measurableSet hu hG, fun i j => rfl⟩

lemma gridWeight_mul_regularTest_global (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R c0 : ℝ}
    (hR : 0 < R) (hc0 : 0 < c0)
    {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest ((coordIso e) ⁻¹' coneBall β e p R) φ)
    (k : GridIdx d (gridN β d c0)) :
    RegularTest ((coordIso e) ⁻¹' coneBall β e p R)
      (fun y => gridWeight β e p R c0 (gridN β d c0) k y * φ y) := by
  have hglob : ContDiff ℝ ∞
      (fun y => gridWeight β e p R c0 (gridN β d c0) k y * φ y) :=
    (gridWeight_contDiff β e p R c0 (gridN β d c0) k).mul (RegularTest.contDiff_global hφ)
  have hcomp_w := gridWeight_hasCompactSupport β e p R c0 (gridN β d c0) k
  have hcomp : HasCompactSupport
      (fun y => gridWeight β e p R c0 (gridN β d c0) k y * φ y) :=
    HasCompactSupport.mul_right (f' := φ) hcomp_w
  refine ⟨hglob.contDiffOn, hcomp, ?_⟩
  intro y hy
  have hφy : y ∈ tsupport φ := tsupport_mul_subset_right hy
  exact hφ.2.2 hφy

lemma integrable_finset_sum_generic {α X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Finset α} {f : α → X → ℝ}
    (h : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun x => ∑ a ∈ s, f a x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (integrable_zero (α := X) (μ := μ) (E := ℝ))
  | insert a s ha ih =>
      have ha_mem : Integrable (f a) μ := h a (Finset.mem_insert_self a s)
      have hs_mem : ∀ b ∈ s, Integrable (f b) μ :=
        fun b hb => h b (Finset.mem_insert_of_mem hb)
      have ih' := ih hs_mem
      have hadd := ha_mem.add ih'
      have hfun : (fun x => ∑ b ∈ insert a s, f b x) =
          f a + (fun x => ∑ b ∈ s, f b x) := by
        funext x
        rw [Finset.sum_insert ha]
        rfl
      rw [hfun]
      exact hadd

lemma integrable_of_integrable_restrict_of_tsupport_subset
    {Ω : Set (RealConeModel κ ι)} (hΩ : MeasurableSet Ω)
    {f : RealConeModel κ ι → ℝ} (hf : Integrable f (volume.restrict Ω))
    (hsub : tsupport f ⊆ Ω) :
    Integrable f volume := by
  have hi : Integrable (Ω.indicator f) volume :=
    IntegrableOn.integrable_indicator hf hΩ
  refine hi.congr ?_
  filter_upwards with y
  by_cases hy : y ∈ Ω
  · simp [hy]
  · have hzero : f y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy (hsub h))
    simp [hy, hzero]

lemma integrable_regularTest_mul_connAction {Ω : Set (RealConeModel κ ι)}
    {β : κ → ConeAngle} {φ : RealConeModel κ ι → ℝ}
    (hφ : RegularTest Ω φ)
    {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (hG : ∀ m, MemLp (G m) 2 (volume.restrict Ω))
    (hΩ : MeasurableSet Ω) (i j : ConeVar κ ι) :
    Integrable (fun y => φ y * connAction β i j G y) := by
  have hEq : (fun y => φ y * connAction β i j G y) =
      fun y => ∑ m : ConeVar κ ι,
        (connCoeff β i j m y * φ y) * G m y := by
    funext y
    rw [connAction_eq_sum_connCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hEq]
  refine integrable_finset_sum_generic (fun m _ => ?_)
  have hreg := regularTest_connCoeff hφ β i j m
  have hmem : MemLp (fun y => connCoeff β i j m y * φ y) 2 (volume.restrict Ω) :=
    hreg.memLp
  have hint_restrict : Integrable
      ((fun y => connCoeff β i j m y * φ y) * G m) (volume.restrict Ω) :=
    hmem.integrable_mul (hG m)
  have hsub : tsupport (fun y => (connCoeff β i j m y * φ y) * G m y) ⊆ Ω := by
    refine tsupport_mul_subset_left.trans ?_
    exact (hreg.2.2.trans inter_subset_left)
  exact integrable_of_integrable_restrict_of_tsupport_subset hΩ hint_restrict hsub

lemma setIntegral_eq_of_eq_zero_diff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {U Ω : Set X} (hU : MeasurableSet U) (hΩ : MeasurableSet Ω)
    (hUΩ : U ⊆ Ω) (hz : ∀ x ∈ Ω, x ∉ U → f x = 0) :
    (∫ x in U, f x ∂μ) = ∫ x in Ω, f x ∂μ := by
  rw [← integral_indicator hU, ← integral_indicator hΩ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hxΩ : x ∈ Ω
  · by_cases hxU : x ∈ U
    · simp [hxU, hxΩ]
    · simp [hxU, hxΩ, hz x hxΩ hxU]
  · have hxU : x ∉ U := fun h => hxΩ (hUΩ h)
    simp [hxU, hxΩ]

lemma integrable_gridWeight_mul_sq_local (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R c0 : ℝ}
    (hR : 0 < R) (hc0 : 0 < c0) (N : ℕ) {k : GridIdx d N}
    (hk : k ∈ gridGoodFinset β e p R c0 N)
    {h : RealConeModel κ ι → ℝ}
    (hh : MemLp h 2 (volume.restrict
      (Metric.ball (gridCenter β e p R c0 N k) (gridOut β R c0)))) :
    Integrable (fun y => gridWeight β e p R c0 N k y * (h y) ^ 2)
      (volume.restrict ((coordIso e) ⁻¹' coneBall β e p R)) := by
  classical
  let O : Set (RealConeModel κ ι) :=
    Metric.ball (gridCenter β e p R c0 N k) (gridOut β R c0)
  let ΩR : Set (RealConeModel κ ι) := (coordIso e) ⁻¹' coneBall β e p R
  let Sset : Set (RealConeModel κ ι) := ΩR ∩ O
  have hOmeas : MeasurableSet O := measurableSet_ball
  have hΩRmeas : MeasurableSet ΩR := (isOpen_coneModelBall β e p R).measurableSet
  have hSmeas : MeasurableSet Sset := hΩRmeas.inter hOmeas
  have hHsqO : Integrable (fun y => (h y) ^ 2) (volume.restrict O) :=
    hh.integrable_sq
  have hHsqS : Integrable (fun y => (h y) ^ 2) (volume.restrict Sset) :=
    hHsqO.mono_measure (Measure.restrict_mono (show Sset ⊆ O from inter_subset_right) le_rfl)
  have hw_cont : Continuous (gridWeight β e p R c0 N k) :=
    (gridWeight_contDiff β e p R c0 N k).continuous
  have hw_nn : ∀ y, 0 ≤ gridWeight β e p R c0 N k y :=
    fun y => gridWeight_nonneg β e p R c0 N k y
  have hw_le : ∀ y, gridWeight β e p R c0 N k y ≤ 1 :=
    fun y => gridWeight_le_one_of_good β e p R c0 N hk y
  have hprodS : Integrable (fun y => gridWeight β e p R c0 N k y * (h y) ^ 2)
      (volume.restrict Sset) := by
    refine Integrable.mono hHsqS ?_ ?_
    · exact hw_cont.aestronglyMeasurable.mul hHsqS.aestronglyMeasurable
    · filter_upwards with y
      have hh2_nn : 0 ≤ (h y) ^ 2 := sq_nonneg _
      have hn1 : ‖gridWeight β e p R c0 N k y * (h y) ^ 2‖ =
          gridWeight β e p R c0 N k y * (h y) ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn y) hh2_nn)]
      have hn2 : ‖(h y) ^ 2‖ = (h y) ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg hh2_nn]
      rw [hn1, hn2]
      exact mul_le_of_le_one_left hh2_nn (hw_le y)
  have hprod_ind : Integrable
      (Sset.indicator (fun y => gridWeight β e p R c0 N k y * (h y) ^ 2))
      (volume.restrict ΩR) := by
    rw [integrable_indicator_iff hSmeas]
    unfold IntegrableOn
    rw [Measure.restrict_restrict_of_subset (show Sset ⊆ ΩR from inter_subset_left)]
    exact hprodS
  refine hprod_ind.congr ?_
  filter_upwards [ae_restrict_mem hΩRmeas] with y hyΩ
  by_cases hyO : y ∈ O
  · simp [Sset, hyΩ, hyO]
  · have hw0 : gridWeight β e p R c0 N k y = 0 := by
      by_contra hne
      apply hyO
      have hmem := gridWeight_tsupport_subset_localBall β e p R c0 N k
        (subset_tsupport _ (Function.mem_support.mpr hne))
      have hrad := gridRadius_eq (gridOut_pos β (c0 := c0) hR hc0)
      simpa [O, hrad] using hmem
    simp [Sset, hyΩ, hyO, hw0]

lemma integral_gridWeight_mul_sq_le_local (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) {p : RealConeModel κ ι} {R c0 : ℝ}
    (hR : 0 < R) (hc0 : 0 < c0) (N : ℕ) {k : GridIdx d N}
    (hk : k ∈ gridGoodFinset β e p R c0 N)
    {h : RealConeModel κ ι → ℝ}
    (hh : MemLp h 2 (volume.restrict
      (Metric.ball (gridCenter β e p R c0 N k) (gridOut β R c0)))) :
    (∫ y in (coordIso e) ⁻¹' coneBall β e p R,
        gridWeight β e p R c0 N k y * (h y) ^ 2) ≤
      ∫ y in Metric.ball (gridCenter β e p R c0 N k) (gridOut β R c0), (h y) ^ 2 := by
  classical
  let O : Set (RealConeModel κ ι) :=
    Metric.ball (gridCenter β e p R c0 N k) (gridOut β R c0)
  let ΩR : Set (RealConeModel κ ι) := (coordIso e) ⁻¹' coneBall β e p R
  let Sset : Set (RealConeModel κ ι) := ΩR ∩ O
  have hOmeas : MeasurableSet O := measurableSet_ball
  have hΩRmeas : MeasurableSet ΩR := (isOpen_coneModelBall β e p R).measurableSet
  have hSmeas : MeasurableSet Sset := hΩRmeas.inter hOmeas
  have hHsqO : Integrable (fun y => (h y) ^ 2) (volume.restrict O) :=
    hh.integrable_sq
  have hHsqS : Integrable (fun y => (h y) ^ 2) (volume.restrict Sset) :=
    hHsqO.mono_measure (Measure.restrict_mono (show Sset ⊆ O from inter_subset_right) le_rfl)
  have hprodΩ : Integrable (fun y => gridWeight β e p R c0 N k y * (h y) ^ 2)
      (volume.restrict ΩR) :=
    integrable_gridWeight_mul_sq_local β e hR hc0 N hk hh
  have hprodS : Integrable (fun y => gridWeight β e p R c0 N k y * (h y) ^ 2)
      (volume.restrict Sset) :=
    hprodΩ.mono_measure (Measure.restrict_mono (show Sset ⊆ ΩR from inter_subset_left) le_rfl)
  have hEq1 : (∫ y in ΩR, gridWeight β e p R c0 N k y * (h y) ^ 2) =
      ∫ y in Sset, gridWeight β e p R c0 N k y * (h y) ^ 2 := by
    refine (setIntegral_eq_of_eq_zero_diff hSmeas hΩRmeas
      (show Sset ⊆ ΩR from inter_subset_left) ?_).symm
    intro y hyΩ hyS
    have hyO : y ∉ O := fun hyO => hyS ⟨hyΩ, hyO⟩
    have hw0 : gridWeight β e p R c0 N k y = 0 := by
      by_contra hne
      apply hyO
      have hmem := gridWeight_tsupport_subset_localBall β e p R c0 N k
        (subset_tsupport _ (Function.mem_support.mpr hne))
      have hrad := gridRadius_eq (gridOut_pos β (c0 := c0) hR hc0)
      simpa [O, hrad] using hmem
    simp [hw0]
  rw [hEq1]
  have hmonoS : (∫ y in Sset, gridWeight β e p R c0 N k y * (h y) ^ 2) ≤
      ∫ y in Sset, (h y) ^ 2 := by
    refine setIntegral_mono_on hprodS hHsqS hSmeas (fun y _ => ?_)
    have hw1 := gridWeight_le_one_of_good β e p R c0 N hk y
    have hnn : 0 ≤ (h y) ^ 2 := sq_nonneg _
    nlinarith
  have hmonoO : (∫ y in Sset, (h y) ^ 2) ≤ ∫ y in O, (h y) ^ 2 := by
    refine setIntegral_mono_set hHsqO (Eventually.of_forall fun y => sq_nonneg (h y)) ?_
    exact Eventually.of_forall fun x hx => hx.2
  exact hmonoS.trans hmonoO

/-- **Existence of the weak covariant Hessian on a cone ball with a ratio-two estimate**,
first written over the model preimage of the cone ball. -/
theorem m4_exists_weak_covariant_hessian_coneBall_ratio_two_model [NeZero d]
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : RealConeModel κ ι) (R : ℝ)
        (F : Lp ℝ 2 (volume.restrict (coneBall β e p (2 * R))))
        (v : L2Pair volume (coneBall β e p (2 * R))),
        0 < R → (coneCoeff β e).IsWeakSolution F v →
        ∃ (G : ConeVar κ ι → RealConeModel κ ι → ℝ)
          (A : WeakCovariantHessian β ((coordIso e) ⁻¹' coneBall β e p R)
            (fun y => v.fst (coordIso e y)) G),
          (∀ i j, (∫ y in (coordIso e) ⁻¹' coneBall β e p R,
              A.H i j y ^ 2) ≤
            C * ((∫ x in coneBall β e p (2 * R), (F x) ^ 2) +
              R⁻¹ ^ 4 * (∫ x in coneBall β e p (2 * R), (v.fst x) ^ 2))) := by
  classical
  obtain ⟨C0, c0, hC0, hc0, hcle, hmain⟩ :=
    ConicalKahler.Sobolev.Prop25.m4_exists_weak_covariant_hessian_structure hd β hβ e
  let up := ConeProduct.upperConst β
  have hup : 0 < up := zero_lt_one.trans_le (ConeProduct.one_le_upperConst β)
  let N := gridN β d c0
  let M : ℝ := (Fintype.card (GridIdx d N) : ℝ)
  let Cglob : ℝ := M * C0 * max 1 ((2 * up) ^ 4)
  have hCglob : 0 ≤ Cglob := by
    have hM : 0 ≤ M := Nat.cast_nonneg _
    have hmax : 0 ≤ max 1 ((2 * up) ^ 4) :=
      le_trans zero_le_one (le_max_left _ _)
    exact mul_nonneg (mul_nonneg hM hC0) hmax
  refine ⟨Cglob, hCglob, ?_⟩
  intro p R F v hR hv
  let Ωbig : Set 𝔼 := coneBall β e p (2 * R)
  let ΩRmodel : Set (RealConeModel κ ι) := (coordIso e) ⁻¹' coneBall β e p R
  let Ωbigmodel : Set (RealConeModel κ ι) :=
    (coordIso e) ⁻¹' coneBall β e p (2 * R)
  let u : RealConeModel κ ι → ℝ := fun y => v.fst (coordIso e y)
  have hΩRmeas : MeasurableSet ΩRmodel :=
    (isOpen_coneModelBall β e p R).measurableSet
  have hΩRfin : volume ΩRmodel < ⊤ := by
    exact lt_top_iff_ne_top.mpr (volume_coneModelBall_ne_top β e p R)
  obtain ⟨G, hWFGall⟩ :=
    exists_weak_frame_gradient_coneBall (β := β) (e := e) (p := p) (R := R)
      (F := F) (v := v) hv
  have hΩRsubbig : ΩRmodel ⊆ Ωbigmodel := by
    intro y hy
    have hsub := coneBall_mono_local β e p (r := R) (R := 2 * R) (by linarith)
    exact hsub hy
  have hWFG_R : WeakFrameGradient β ΩRmodel u G :=
    hWFGall.restrict hΩRsubbig
  let S := gridGoodFinset β e p R c0 N
  let ri : ℝ := R / (2 * ConeProduct.upperConst β)
  have hri : 0 < ri := by
    simp only [ri]
    positivity
  let hsub : ∀ k : {k // k ∈ S},
      Metric.ball (coordIso e (gridCenter β e p R c0 N k.1)) ri ⊆
        coneBall β e p (2 * R) := by
    intro k
    have hgood := (mem_gridGoodFinset β e p R c0 N k.1).mp k.2
    simpa [ri] using gridGood_ball_subset_coneBall β e hR N hgood
  have hloc : ∀ k : {k // k ∈ S},
      ∃ (Gk : ConeVar κ ι → RealConeModel κ ι → ℝ)
        (Ak : WeakCovariantHessian β
          (Metric.ball (gridCenter β e p R c0 N k.1) (gridOut β R c0))
          (fun y => (L2Pair.restrict (hsub k) v).fst (coordIso e y)) Gk),
        ∀ i j, (∫ y in Metric.ball (gridCenter β e p R c0 N k.1) (gridOut β R c0),
            Ak.H i j y ^ 2) ≤
          C0 * (‖restrictLp (hsub k) F‖ ^ 2 +
            ri⁻¹ ^ 4 * ‖(L2Pair.restrict (hsub k) v).fst‖ ^ 2) := by
    intro k
    obtain ⟨Gk, Ak, hb, hadj⟩ := hmain
      (gridCenter β e p R c0 N k.1) ri
      (restrictLp (hsub k) F) (L2Pair.restrict (hsub k) v) hri (hv.restrict (hsub k))
    refine ⟨Gk, Ak, ?_⟩
    intro i j
    simpa [gridOut, ri] using hb i j
  choose Gk Ak hboundk using hloc
  let O : {k // k ∈ S} → Set (RealConeModel κ ι) := fun k =>
    Metric.ball (gridCenter β e p R c0 N k.1) (gridOut β R c0)
  have hgridOut_le_ri : gridOut β R c0 ≤ ri := by
    have h1 : c0 * ri ≤ (1 / 4 : ℝ) * ri :=
      mul_le_mul_of_nonneg_right hcle hri.le
    have h2 : (1 / 4 : ℝ) * ri ≤ ri := by nlinarith [hri]
    have h3 : gridOut β R c0 = c0 * ri := rfl
    linarith
  have halign : ∀ k : {k // k ∈ S},
      ∃ Bk : WeakCovariantHessian β (O k) u G,
        ∀ i j, Bk.H i j = (Ak k).H i j := by
    intro k
    have hOsub_ri : O k ⊆ Metric.ball (gridCenter β e p R c0 N k.1) ri :=
      Metric.ball_subset_ball hgridOut_le_ri
    have hOsub_all : O k ⊆ Ωbigmodel := by
      intro y hy
      have hyri : y ∈ Metric.ball (gridCenter β e p R c0 N k.1) ri := hOsub_ri hy
      have hyE : coordIso e y ∈
          Metric.ball (coordIso e (gridCenter β e p R c0 N k.1)) ri := by
        simpa [Metric.mem_ball, (coordIso e).dist_map] using hyri
      have hgood := (mem_gridGoodFinset β e p R c0 N k.1).mp k.2
      have hs := gridGood_ball_subset_coneBall β e hR N hgood
      simpa [ri, Ωbigmodel] using hs hyE
    have hu_k := local_restrict_fst_ae (e := e)
      (q := gridCenter β e p R c0 N k.1) (ri := ri) (out := gridOut β R c0)
      hOsub_ri (hsub k) v
    exact align_local_WeakCovariantHessian Metric.isOpen_ball
      (by simpa [O] using measure_ball_lt_top) hOsub_all hWFGall (Ak k) hu_k
  choose Bk hBkH using halign
  let Hglob : ConeVar κ ι → ConeVar κ ι → RealConeModel κ ι → ℝ :=
    fun i j y => ∑ k ∈ S.attach,
      gridWeight β e p R c0 N k.1 y * (Bk k).H i j y
  have hHglob_mem : ∀ i j, MemLp (Hglob i j) 2 (volume.restrict ΩRmodel) := by
    intro i j
    have hterms : ∀ k ∈ S.attach,
        MemLp (fun y => gridWeight β e p R c0 N k.1 y * (Bk k).H i j y) 2
          (volume.restrict ΩRmodel) := by
      intro k _
      exact memLp_gridWeight_mul_local (β := β) (e := e) (p := p) (R := R) (c0 := c0)
        hR hc0 N k.2 (by simpa [O, gridOut, ri] using (Bk k).H_mem i j)
    have hsum := memLp_finset_sum_generic (μ := volume.restrict ΩRmodel)
      (s := S.attach)
      (f := fun k y => gridWeight β e p R c0 N k.1 y * (Bk k).H i j y) hterms
    simpa [Hglob] using hsum
  let Aglob : WeakCovariantHessian β ΩRmodel u G := by
    refine
      { toWeakFrameGradient := hWFG_R
        H := Hglob
        H_mem := hHglob_mem
        hess_pairing := ?_ }
    intro i j φ hφ
    -- integrability of the terms cut off by each partition weight
    have hterm_mem : ∀ k : {k // k ∈ S},
        MemLp (fun y => gridWeight β e p R c0 N k.1 y * (Bk k).H i j y) 2
          (volume.restrict ΩRmodel) := by
      intro k
      exact memLp_gridWeight_mul_local (β := β) (e := e) (p := p) (R := R) (c0 := c0)
        hR hc0 N k.2 (by simpa [O, gridOut, ri] using (Bk k).H_mem i j)
    have hterm_int : ∀ k ∈ S.attach, Integrable
        (fun y => (gridWeight β e p R c0 N k.1 y * (Bk k).H i j y) * φ y) := by
      intro k _
      have hmem := hterm_mem k
      have hint : Integrable
          ((fun y => gridWeight β e p R c0 N k.1 y * (Bk k).H i j y) * φ)
          (volume.restrict ΩRmodel) :=
        hmem.integrable_mul hφ.memLp
      have hsub : tsupport
          (fun y => (gridWeight β e p R c0 N k.1 y * (Bk k).H i j y) * φ y) ⊆
          ΩRmodel := by
        refine tsupport_mul_subset_right.trans ?_
        exact hφ.2.2.trans inter_subset_left
      exact integrable_of_integrable_restrict_of_tsupport_subset hΩRmeas hint hsub
    have hLHS_split : (∫ y, Hglob i j y * φ y) =
        ∑ k ∈ S.attach, ∫ y,
          (gridWeight β e p R c0 N k.1 y * (Bk k).H i j y) * φ y := by
      have hfun : (fun y => Hglob i j y * φ y) =
          fun y => ∑ k ∈ S.attach,
            (gridWeight β e p R c0 N k.1 y * (Bk k).H i j y) * φ y := by
        funext y
        simp only [Hglob, Finset.sum_mul]
      rw [hfun]
      exact integral_finsetSum _ hterm_int
    -- local pairings
    have hpair_k : ∀ k : {k // k ∈ S},
        (∫ y, (gridWeight β e p R c0 N k.1 y * (Bk k).H i j y) * φ y) =
          -(∫ y, G j y * adjFrame β i
              (fun z => gridWeight β e p R c0 N k.1 z * φ z) y) -
            ∫ y, (gridWeight β e p R c0 N k.1 y * φ y) *
              connAction β i j G y := by
      intro k
      have hψO : RegularTest (O k)
          (fun z => gridWeight β e p R c0 N k.1 z * φ z) :=
        gridWeight_mul_regularTest (β := β) (e := e) (p := p) (R := R) (c0 := c0)
          hR hc0 hφ k.1
      have hB := (Bk k).hess_pairing i j
        (fun z => gridWeight β e p R c0 N k.1 z * φ z) hψO
      have hInt : (∫ y, (gridWeight β e p R c0 N k.1 y * (Bk k).H i j y) * φ y) =
          ∫ y, (Bk k).H i j y * (gridWeight β e p R c0 N k.1 y * φ y) := by
        apply integral_congr_ae
        filter_upwards with y
        ring
      rw [hInt]
      rw [hB]
    -- integrability of the summands in the adjoint-frame term
    have hAdj_int : ∀ k ∈ S.attach,
        Integrable (fun y => G j y * adjFrame β i
          (fun z => gridWeight β e p R c0 N k.1 z * φ z) y) := by
      intro k _
      have hψG : RegularTest ΩRmodel
          (fun z => gridWeight β e p R c0 N k.1 z * φ z) :=
        gridWeight_mul_regularTest_global (β := β) (e := e) (p := p) (R := R)
          (c0 := c0) hR hc0 hφ k.1
      have hAdjReg := regularTest_adjFrame hψG β i
      have hint : Integrable
          ((fun y => G j y) * adjFrame β i
            (fun z => gridWeight β e p R c0 N k.1 z * φ z))
          (volume.restrict ΩRmodel) :=
        (hWFG_R.G_mem j).integrable_mul hAdjReg.memLp
      have hsub : tsupport (fun y => G j y * adjFrame β i
          (fun z => gridWeight β e p R c0 N k.1 z * φ z) y) ⊆ ΩRmodel := by
        refine tsupport_mul_subset_right.trans ?_
        exact hAdjReg.2.2.trans inter_subset_left
      exact integrable_of_integrable_restrict_of_tsupport_subset hΩRmeas hint hsub
    -- pointwise sum of adjoint frame operators
    have hsum_adj_ae : (fun y => ∑ k ∈ S.attach, adjFrame β i
          (fun z => gridWeight β e p R c0 N k.1 z * φ z) y)
        =ᵐ[volume] adjFrame β i φ := by
      filter_upwards [ae_mem_regularModel (κ := κ) (ι := ι)] with y hyreg
      by_cases hySupp : y ∈ tsupport φ
      · have hyΩ : y ∈ ΩRmodel := (hφ.2.2 hySupp).1
        have h := sum_adjFrame_weight_mul_eq (β := β) (e := e) (p := p) (R := R)
          (c0 := c0) hR hc0 hcle hφ i hyΩ hyreg
        have h' : ∑ k ∈ S.attach, adjFrame β i
            (fun z => gridWeight β e p R c0 N k.1 z * φ z) y =
            adjFrame β i φ y := by
          calc ∑ k ∈ S.attach, adjFrame β i
                (fun z => gridWeight β e p R c0 N k.1 z * φ z) y
              = ∑ k ∈ S, adjFrame β i
                  (fun z => gridWeight β e p R c0 N k z * φ z) y :=
                Finset.sum_attach S (fun k =>
                  adjFrame β i (fun z => gridWeight β e p R c0 N k z * φ z) y)
            _ = adjFrame β i φ y := h
        exact h'
      · have hzero0 : adjFrame β i φ y = 0 :=
          adjFrame_eq_zero_of_notMem_tsupport β i hySupp
        rw [hzero0]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hψsupp : tsupport
            (fun z => gridWeight β e p R c0 N k.1 z * φ z) ⊆ tsupport φ :=
          tsupport_mul_subset_right
        exact adjFrame_eq_zero_of_notMem_tsupport β i
          (fun hmem => hySupp (hψsupp hmem))
    have hsum_adj_int : (∑ k ∈ S.attach, ∫ y, G j y * adjFrame β i
          (fun z => gridWeight β e p R c0 N k.1 z * φ z) y) =
        ∫ y, G j y * adjFrame β i φ y := by
      rw [← integral_finsetSum _ hAdj_int]
      refine integral_congr_ae ?_
      filter_upwards [hsum_adj_ae] with y hy
      rw [← Finset.mul_sum, hy]
    -- integrability of the connection term
    have hConn_int : ∀ k ∈ S.attach,
        Integrable (fun y => (gridWeight β e p R c0 N k.1 y * φ y) *
          connAction β i j G y) := by
      intro k _
      have hψG : RegularTest ΩRmodel
          (fun z => gridWeight β e p R c0 N k.1 z * φ z) :=
        gridWeight_mul_regularTest_global (β := β) (e := e) (p := p) (R := R)
          (c0 := c0) hR hc0 hφ k.1
      exact integrable_regularTest_mul_connAction hψG hWFG_R.G_mem hΩRmeas i j
    have hsum_weight_phi : (fun y => ∑ k ∈ S.attach,
          gridWeight β e p R c0 N k.1 y * φ y) = φ := by
      funext y
      by_cases hySupp : y ∈ tsupport φ
      · have hyΩ : y ∈ ΩRmodel := (hφ.2.2 hySupp).1
        have hsum1 := gridWeight_sum_eq_one_of_mem_coneBall (β := β) (e := e)
          (p := p) (R := R) (c0 := c0) hR hc0 hcle hyΩ
        rw [← Finset.sum_mul]
        rw [Finset.sum_attach S (fun k => gridWeight β e p R c0 N k y)]
        rw [hsum1, one_mul]
      · have hzero : φ y = 0 := image_eq_zero_of_notMem_tsupport hySupp
        rw [hzero]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp
    have hsum_conn_int : (∑ k ∈ S.attach, ∫ y,
          (gridWeight β e p R c0 N k.1 y * φ y) * connAction β i j G y) =
        ∫ y, φ y * connAction β i j G y := by
      rw [← integral_finsetSum _ hConn_int]
      refine integral_congr_ae ?_
      have hEq : (fun y => ∑ k ∈ S.attach,
            (gridWeight β e p R c0 N k.1 y * φ y) * connAction β i j G y) =
          fun y => φ y * connAction β i j G y := by
        funext y
        rw [← Finset.sum_mul]
        congr 1
        exact congrFun hsum_weight_phi y
      rw [hEq]
    calc
      (∫ y, Hglob i j y * φ y)
          = ∑ k ∈ S.attach, ∫ y,
              (gridWeight β e p R c0 N k.1 y * (Bk k).H i j y) * φ y := hLHS_split
      _ = ∑ k ∈ S.attach,
            (-(∫ y, G j y * adjFrame β i
                (fun z => gridWeight β e p R c0 N k.1 z * φ z) y) -
              ∫ y, (gridWeight β e p R c0 N k.1 y * φ y) *
                connAction β i j G y) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            exact hpair_k k
      _ = - (∑ k ∈ S.attach, ∫ y, G j y * adjFrame β i
              (fun z => gridWeight β e p R c0 N k.1 z * φ z) y) -
            ∑ k ∈ S.attach, ∫ y, (gridWeight β e p R c0 N k.1 y * φ y) *
              connAction β i j G y := by
            rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      _ = -(∫ y, G j y * adjFrame β i φ y) -
            ∫ y, φ y * connAction β i j G y := by
            rw [hsum_adj_int, hsum_conn_int]
  refine ⟨G, Aglob, ?_⟩
  intro i j
  let BF : ℝ := ∫ x in coneBall β e p (2 * R), (F x) ^ 2
  let BV : ℝ := ∫ x in coneBall β e p (2 * R), (v.fst x) ^ 2
  have hHglob_sq_int : Integrable (fun y => (Hglob i j y) ^ 2)
      (volume.restrict ΩRmodel) :=
    (hHglob_mem i j).integrable_sq
  have hterm_sq_int : ∀ k ∈ S.attach, Integrable
      (fun y => gridWeight β e p R c0 N k.1 y * ((Bk k).H i j y) ^ 2)
      (volume.restrict ΩRmodel) := by
    intro k _
    have hmemB : MemLp ((Bk k).H i j) 2
        (volume.restrict (Metric.ball (gridCenter β e p R c0 N k.1) (gridOut β R c0))) := by
      simpa [O] using (Bk k).H_mem i j
    simpa [ΩRmodel] using
      integrable_gridWeight_mul_sq_local (β := β) (e := e) (p := p) (R := R)
        (c0 := c0) hR hc0 N k.2 hmemB
  have hsum_sq_int : Integrable
      (fun y => ∑ k ∈ S.attach,
        gridWeight β e p R c0 N k.1 y * ((Bk k).H i j y) ^ 2)
      (volume.restrict ΩRmodel) :=
    integrable_finset_sum_generic hterm_sq_int
  have hCS_ae : (fun y => (Hglob i j y) ^ 2) ≤ᵐ[volume.restrict ΩRmodel]
      fun y => ∑ k ∈ S.attach,
        gridWeight β e p R c0 N k.1 y * ((Bk k).H i j y) ^ 2 := by
    filter_upwards [ae_restrict_mem hΩRmeas] with y hyΩ
    have hsum1 : ∑ k ∈ S.attach, gridWeight β e p R c0 N k.1 y = 1 := by
      have h := gridWeight_sum_eq_one_of_mem_coneBall (β := β) (e := e)
        (p := p) (R := R) (c0 := c0) hR hc0 hcle hyΩ
      simpa [Finset.sum_attach S (fun k => gridWeight β e p R c0 N k y)] using h
    have hw_nn : ∀ k ∈ S.attach, 0 ≤ gridWeight β e p R c0 N k.1 y :=
      fun k _ => gridWeight_nonneg β e p R c0 N k.1 y
    have hcs := sq_sum_weight_mul_le_sum_weight_mul_sq (s := S.attach)
      (w := fun k : {k // k ∈ S} => gridWeight β e p R c0 N k.1 y)
      (h := fun k : {k // k ∈ S} => (Bk k).H i j y) hw_nn hsum1
    simpa [Hglob] using hcs
  have hInt1 : (∫ y in ΩRmodel, (Hglob i j y) ^ 2) ≤
      ∫ y in ΩRmodel, ∑ k ∈ S.attach,
        gridWeight β e p R c0 N k.1 y * ((Bk k).H i j y) ^ 2 :=
    setIntegral_mono_ae_restrict hHglob_sq_int hsum_sq_int hCS_ae
  have hInt2 : (∫ y in ΩRmodel, ∑ k ∈ S.attach,
        gridWeight β e p R c0 N k.1 y * ((Bk k).H i j y) ^ 2) =
      ∑ k ∈ S.attach, ∫ y in ΩRmodel,
        gridWeight β e p R c0 N k.1 y * ((Bk k).H i j y) ^ 2 := by
    exact integral_finsetSum (μ := volume.restrict ΩRmodel) _ hterm_sq_int
  have hInt3 : ∀ k ∈ S.attach,
      (∫ y in ΩRmodel, gridWeight β e p R c0 N k.1 y * ((Bk k).H i j y) ^ 2) ≤
        C0 * (‖restrictLp (hsub k) F‖ ^ 2 +
          ri⁻¹ ^ 4 * ‖(L2Pair.restrict (hsub k) v).fst‖ ^ 2) := by
    intro k _
    have hmemB : MemLp ((Bk k).H i j) 2
        (volume.restrict (Metric.ball (gridCenter β e p R c0 N k.1) (gridOut β R c0))) := by
      simpa [O] using (Bk k).H_mem i j
    have hstep1 := integral_gridWeight_mul_sq_le_local (β := β) (e := e)
      (p := p) (R := R) (c0 := c0) hR hc0 N k.2 hmemB
    have hAk_eq : (∫ y in O k, ((Bk k).H i j y) ^ 2) =
        ∫ y in O k, ((Ak k).H i j y) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball (fun y _ => ?_)
      rw [hBkH k i j]
    have hloc_bound := hboundk k i j
    have hloc_O : (∫ y in O k, ((Ak k).H i j y) ^ 2) =
        ∫ y in Metric.ball (gridCenter β e p R c0 N k.1) (gridOut β R c0),
          ((Ak k).H i j y) ^ 2 := rfl
    have hstep2 : (∫ y in O k, ((Ak k).H i j y) ^ 2) ≤
        C0 * (‖restrictLp (hsub k) F‖ ^ 2 +
          ri⁻¹ ^ 4 * ‖(L2Pair.restrict (hsub k) v).fst‖ ^ 2) := by
      simpa [O] using hloc_bound
    calc (∫ y in ΩRmodel, gridWeight β e p R c0 N k.1 y * ((Bk k).H i j y) ^ 2)
        ≤ ∫ y in O k, ((Bk k).H i j y) ^ 2 := by simpa [ΩRmodel] using hstep1
      _ = ∫ y in O k, ((Ak k).H i j y) ^ 2 := hAk_eq
      _ ≤ C0 * (‖restrictLp (hsub k) F‖ ^ 2 +
          ri⁻¹ ^ 4 * ‖(L2Pair.restrict (hsub k) v).fst‖ ^ 2) := hstep2
  have hsum_bound1 : (∑ k ∈ S.attach, ∫ y in ΩRmodel,
        gridWeight β e p R c0 N k.1 y * ((Bk k).H i j y) ^ 2) ≤
      ∑ k ∈ S.attach, C0 * (‖restrictLp (hsub k) F‖ ^ 2 +
        ri⁻¹ ^ 4 * ‖(L2Pair.restrict (hsub k) v).fst‖ ^ 2) :=
    Finset.sum_le_sum hInt3
  have hri_inv : ri⁻¹ = (2 * up) * R⁻¹ := by
    simp only [ri, up]
    have hupper : ConeProduct.upperConst β ≠ 0 := hup.ne'
    field_simp [hR.ne', hupper]
  have hlocal_to_global : ∀ k : {k // k ∈ S},
      C0 * (‖restrictLp (hsub k) F‖ ^ 2 +
        ri⁻¹ ^ 4 * ‖(L2Pair.restrict (hsub k) v).fst‖ ^ 2) ≤
      C0 * max 1 ((2 * up) ^ 4) *
        (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
    intro k
    have hFn : ‖restrictLp (hsub k) F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_restrictLp_le (hsub k) F) 2
    have hVn : ‖(L2Pair.restrict (hsub k) v).fst‖ ^ 2 ≤ ‖v.fst‖ ^ 2 := by
      have h : ‖(L2Pair.restrict (hsub k) v).fst‖ ≤ ‖v.fst‖ := by
        simpa [L2Pair.restrict_fst] using norm_restrictLp_le (hsub k) v.fst
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have hri4 : ri⁻¹ ^ 4 = (2 * up) ^ 4 * R⁻¹ ^ 4 := by
      rw [hri_inv]
      ring
    have hri4_nn : 0 ≤ ri⁻¹ ^ 4 := by positivity
    have hA_nn : 0 ≤ (2 * up) ^ 4 := by positivity
    have hRinv4_nn : 0 ≤ R⁻¹ ^ 4 := by positivity
    have hmax1 : (1 : ℝ) ≤ max 1 ((2 * up) ^ 4) := le_max_left _ _
    have hmaxA : (2 * up) ^ 4 ≤ max 1 ((2 * up) ^ 4) := le_max_right _ _
    have hstep : ‖restrictLp (hsub k) F‖ ^ 2 +
        ri⁻¹ ^ 4 * ‖(L2Pair.restrict (hsub k) v).fst‖ ^ 2 ≤
        ‖F‖ ^ 2 + (2 * up) ^ 4 * (R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
      calc ‖restrictLp (hsub k) F‖ ^ 2 +
            ri⁻¹ ^ 4 * ‖(L2Pair.restrict (hsub k) v).fst‖ ^ 2
          ≤ ‖F‖ ^ 2 + ri⁻¹ ^ 4 * ‖v.fst‖ ^ 2 :=
            add_le_add hFn (mul_le_mul_of_nonneg_left hVn hri4_nn)
        _ = ‖F‖ ^ 2 + (2 * up) ^ 4 * (R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
            rw [hri4]
            ring
    calc C0 * (‖restrictLp (hsub k) F‖ ^ 2 +
          ri⁻¹ ^ 4 * ‖(L2Pair.restrict (hsub k) v).fst‖ ^ 2)
        ≤ C0 * (‖F‖ ^ 2 + (2 * up) ^ 4 * (R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hstep hC0
      _ ≤ C0 * (max 1 ((2 * up) ^ 4) *
            (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ hC0
          have hx0 : 0 ≤ R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 :=
            mul_nonneg hRinv4_nn (sq_nonneg _)
          have hf0 : 0 ≤ ‖F‖ ^ 2 := sq_nonneg _
          calc ‖F‖ ^ 2 + (2 * up) ^ 4 * (R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)
              ≤ max 1 ((2 * up) ^ 4) * ‖F‖ ^ 2 +
                max 1 ((2 * up) ^ 4) * (R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
                refine add_le_add ?_ ?_
                · have := mul_le_mul_of_nonneg_right hmax1 hf0
                  simpa using this
                · exact mul_le_mul_of_nonneg_right hmaxA hx0
            _ = max 1 ((2 * up) ^ 4) *
                (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by ring
      _ = C0 * max 1 ((2 * up) ^ 4) *
            (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by ring
  let Gfac : ℝ := ‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2
  have hGfac_nonneg : 0 ≤ Gfac := by
    dsimp [Gfac]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _))
  let Kfac : ℝ := C0 * max 1 ((2 * up) ^ 4) * Gfac
  have hKfac_nonneg : 0 ≤ Kfac := by
    dsimp [Kfac]
    have hmax : 0 ≤ max 1 ((2 * up) ^ 4) := le_trans zero_le_one (le_max_left _ _)
    exact mul_nonneg (mul_nonneg hC0 hmax) hGfac_nonneg
  have hcard : (S.attach.card : ℝ) ≤ M := by
    have h := gridGoodFinset_card_le (β := β) (e := e) p R c0 N
    have hattach : S.attach.card = S.card := Finset.card_attach
    dsimp [M]
    rw [hattach]
    exact_mod_cast h
  have hsum_const : (∑ k ∈ S.attach, Kfac) =
      (S.attach.card : ℝ) * Kfac := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hfinal : (∫ y in ΩRmodel, (Hglob i j y) ^ 2) ≤
      Cglob * (BF + R⁻¹ ^ 4 * BV) := by
    calc (∫ y in ΩRmodel, (Hglob i j y) ^ 2)
        ≤ ∫ y in ΩRmodel, ∑ k ∈ S.attach,
            gridWeight β e p R c0 N k.1 y * ((Bk k).H i j y) ^ 2 := hInt1
      _ = ∑ k ∈ S.attach, ∫ y in ΩRmodel,
            gridWeight β e p R c0 N k.1 y * ((Bk k).H i j y) ^ 2 := hInt2
      _ ≤ ∑ k ∈ S.attach, C0 * (‖restrictLp (hsub k) F‖ ^ 2 +
            ri⁻¹ ^ 4 * ‖(L2Pair.restrict (hsub k) v).fst‖ ^ 2) := hsum_bound1
      _ ≤ ∑ k ∈ S.attach, Kfac := by
            refine Finset.sum_le_sum fun k hk => ?_
            have := hlocal_to_global k
            simpa [Kfac, Gfac] using this
      _ = (S.attach.card : ℝ) * Kfac := hsum_const
      _ ≤ M * Kfac := mul_le_mul_of_nonneg_right hcard hKfac_nonneg
      _ = Cglob * Gfac := by
            dsimp [Cglob, Kfac]
            ring
      _ = Cglob * (BF + R⁻¹ ^ 4 * BV) := by
            dsimp [Gfac, BF, BV]
            rw [norm_sq_eq_integral_real F, norm_sq_eq_integral_real v.fst]
  change (∫ y in ΩRmodel, (Hglob i j y) ^ 2) ≤
    Cglob * ((∫ x in coneBall β e p (2 * R), (F x) ^ 2) +
      R⁻¹ ^ 4 * (∫ x in coneBall β e p (2 * R), (v.fst x) ^ 2))
  simpa [BF, BV] using hfinal

/-- The squared norm of a weak covariant Hessian in the intrinsic orthonormal frame. -/
noncomputable def m4_hessNormSq {Ω : Set (RealConeModel κ ι)}
    {β : κ → ConeAngle} {u : RealConeModel κ ι → ℝ}
    {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (y : RealConeModel κ ι) : ℝ :=
  ∑ i : ConeVar κ ι, ∑ j : ConeVar κ ι, (A.H i j y) ^ 2

lemma m4_hessNormSq_nonneg {Ω : Set (RealConeModel κ ι)}
    {β : κ → ConeAngle} {u : RealConeModel κ ι → ℝ}
    {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (y : RealConeModel κ ι) :
    0 ≤ m4_hessNormSq A y := by
  unfold m4_hessNormSq
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

noncomputable def m4_hessNorm {Ω : Set (RealConeModel κ ι)}
    {β : κ → ConeAngle} {u : RealConeModel κ ι → ℝ}
    {G : ConeVar κ ι → RealConeModel κ ι → ℝ}
    (A : WeakCovariantHessian β Ω u G) (y : RealConeModel κ ι) : ℝ :=
  Real.sqrt (m4_hessNormSq A y)

/-- **Proposition 2.5 on cone balls, ratio-two unscaled form.**  A weak solution on the
cone ball `B(p, 2R)` has an intrinsic weak covariant Hessian on `B(p, R)`, with componentwise
and full-Hessian-norm `L²` estimates. -/
theorem m4_exists_weak_covariant_hessian_coneBall_ratio_two
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : RealConeModel κ ι) (R : ℝ)
        (F : Lp ℝ 2 (volume.restrict (coneBall β e p (2 * R))))
        (v : L2Pair volume (coneBall β e p (2 * R))),
        0 < R → (coneCoeff β e).IsWeakSolution F v →
        ∃ (G : ConeVar κ ι → RealConeModel κ ι → ℝ)
          (A : WeakCovariantHessian β ((coordIso e) ⁻¹' coneBall β e p R)
            (fun y => v.fst (coordIso e y)) G),
          (∀ i j, (∫ x in coneBall β e p R,
              (A.H i j ((coordIso e).symm x)) ^ 2) ≤
            C * ((∫ x in coneBall β e p (2 * R), (F x) ^ 2) +
              R⁻¹ ^ 4 * (∫ x in coneBall β e p (2 * R), (v.fst x) ^ 2))) ∧
          ((∫ x in coneBall β e p R,
              m4_hessNormSq A ((coordIso e).symm x)) ≤
            C * ((∫ x in coneBall β e p (2 * R), (F x) ^ 2) +
              R⁻¹ ^ 4 * (∫ x in coneBall β e p (2 * R), (v.fst x) ^ 2))) := by
  classical
  obtain ⟨C0, hC0, hmain⟩ :=
    m4_exists_weak_covariant_hessian_coneBall_ratio_two_model hd β hβ e
  let Vcard : ℝ := ((Fintype.card (ConeVar κ ι) : ℕ) : ℝ) ^ 2
  let Cfinal : ℝ := C0 * max 1 Vcard
  have hCfinal : 0 ≤ Cfinal := by
    have hmax : 0 ≤ max 1 Vcard := le_trans zero_le_one (le_max_left _ _)
    exact mul_nonneg hC0 hmax
  refine ⟨Cfinal, hCfinal, ?_⟩
  intro p R F v hR hv
  obtain ⟨G, A, hbound_model⟩ := hmain p R F v hR hv
  let BF : ℝ := ∫ x in coneBall β e p (2 * R), (F x) ^ 2
  let BV : ℝ := ∫ x in coneBall β e p (2 * R), (v.fst x) ^ 2
  let Gfac : ℝ := BF + R⁻¹ ^ 4 * BV
  have hGfac_nonneg : 0 ≤ Gfac := by
    dsimp [Gfac, BF, BV]
    exact add_nonneg (integral_nonneg fun x => sq_nonneg _)
      (mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _))
  have hVcard_nonneg : 0 ≤ Vcard := sq_nonneg _
  have hmax1 : (1 : ℝ) ≤ max 1 Vcard := le_max_left _ _
  have hmaxV : Vcard ≤ max 1 Vcard := le_max_right _ _
  have hcomp_cone : ∀ i j, (∫ x in coneBall β e p R,
        (A.H i j ((coordIso e).symm x)) ^ 2) ≤ Cfinal * Gfac := by
    intro i j
    have hconv := setIntegral_coneBall_coordIso β e p R
      (fun y => (A.H i j y) ^ 2)
    have hb : (∫ y in (coordIso e) ⁻¹' coneBall β e p R,
        (A.H i j y) ^ 2) ≤ C0 * Gfac := by
      simpa [Gfac, BF, BV] using hbound_model i j
    calc (∫ x in coneBall β e p R,
          (A.H i j ((coordIso e).symm x)) ^ 2)
        = ∫ y in (coordIso e) ⁻¹' coneBall β e p R,
            (A.H i j y) ^ 2 := hconv.symm
      _ ≤ C0 * Gfac := hb
      _ ≤ Cfinal * Gfac := by
          apply mul_le_mul_of_nonneg_right _ hGfac_nonneg
          dsimp [Cfinal]
          have hC0max := mul_le_mul_of_nonneg_left hmax1 hC0
          simpa using hC0max
  have hfull_model : (∫ y in (coordIso e) ⁻¹' coneBall β e p R,
        m4_hessNormSq A y) ≤ C0 * Vcard * Gfac := by
    unfold m4_hessNormSq
    let Ω := (coordIso e) ⁻¹' coneBall β e p R
    have houter_int : ∀ i ∈ (Finset.univ : Finset (ConeVar κ ι)),
        Integrable (fun y => ∑ j : ConeVar κ ι, (A.H i j y) ^ 2)
          (volume.restrict Ω) := by
      intro i _
      refine integrable_finset_sum_generic fun j _ => ?_
      exact (A.H_mem i j).integrable_sq
    rw [integral_finsetSum (μ := volume.restrict Ω) _ houter_int]
    have hinner : ∀ i : ConeVar κ ι,
        (∫ y in Ω, ∑ j : ConeVar κ ι, (A.H i j y) ^ 2) =
          ∑ j : ConeVar κ ι, ∫ y in Ω, (A.H i j y) ^ 2 := by
      intro i
      exact integral_finsetSum (μ := volume.restrict Ω) _
        (fun j _ => (A.H_mem i j).integrable_sq)
    simp_rw [hinner]
    have hcomp_bound : ∀ i j : ConeVar κ ι,
        (∫ y in Ω, (A.H i j y) ^ 2) ≤ C0 * Gfac := by
      intro i j
      simpa [Ω, Gfac, BF, BV] using hbound_model i j
    calc (∑ i : ConeVar κ ι, ∑ j : ConeVar κ ι,
          ∫ y in Ω, (A.H i j y) ^ 2)
        ≤ ∑ i : ConeVar κ ι, ∑ j : ConeVar κ ι, C0 * Gfac := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact hcomp_bound i j
      _ = (Fintype.card (ConeVar κ ι) : ℝ) *
            ((Fintype.card (ConeVar κ ι) : ℝ) * (C0 * Gfac)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = C0 * Vcard * Gfac := by
          dsimp [Vcard]
          ring
  have hfull_cone : (∫ x in coneBall β e p R,
        m4_hessNormSq A ((coordIso e).symm x)) ≤ Cfinal * Gfac := by
    have hconv := setIntegral_coneBall_coordIso β e p R
      (fun y => m4_hessNormSq A y)
    calc (∫ x in coneBall β e p R, m4_hessNormSq A ((coordIso e).symm x))
        = ∫ y in (coordIso e) ⁻¹' coneBall β e p R, m4_hessNormSq A y :=
          hconv.symm
      _ ≤ C0 * Vcard * Gfac := hfull_model
      _ ≤ Cfinal * Gfac := by
          apply mul_le_mul_of_nonneg_right _ hGfac_nonneg
          dsimp [Cfinal]
          have := mul_le_mul_of_nonneg_left hmaxV hC0
          simpa using this
  exact ⟨G, A, hcomp_cone, hfull_cone⟩

/-- **Scaled Proposition 2.5 corollary on cone balls.** -/
theorem m4_prop_2_5_coneBall_scaled
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : RealConeModel κ ι) (R : ℝ)
        (F : Lp ℝ 2 (volume.restrict (coneBall β e p (2 * R))))
        (v : L2Pair volume (coneBall β e p (2 * R))),
        0 < R → (coneCoeff β e).IsWeakSolution F v →
        ∃ (G : ConeVar κ ι → RealConeModel κ ι → ℝ)
          (A : WeakCovariantHessian β ((coordIso e) ⁻¹' coneBall β e p R)
            (fun y => v.fst (coordIso e y)) G),
          scaledNormSq (fun x => m4_hessNorm A ((coordIso e).symm x))
              (coneBall β e p R) R ≤
            C * (scaledNormSq (fun x => (F : 𝔼 → ℝ) x)
                (coneBall β e p (2 * R)) (2 * R) +
              R⁻¹ ^ 4 * scaledNormSq (fun x => (v.fst : 𝔼 → ℝ) x)
                (coneBall β e p (2 * R)) (2 * R)) := by
  classical
  obtain ⟨C0, hC0, hmain⟩ :=
    m4_exists_weak_covariant_hessian_coneBall_ratio_two hd β hβ e
  refine ⟨C0 * (2 : ℝ) ^ d, mul_nonneg hC0 (pow_nonneg (by norm_num) d), ?_⟩
  intro p R F v hR hv
  obtain ⟨G, A, hcomp, hfull⟩ := hmain p R F v hR hv
  refine ⟨G, A, ?_⟩
  have hRpow : 0 < R ^ d := pow_pos hR d
  have hRpow_inv_nn : 0 ≤ (R ^ d)⁻¹ := inv_nonneg.mpr hRpow.le
  let IH := ∫ x in coneBall β e p R,
    m4_hessNormSq A ((coordIso e).symm x)
  let IF := ∫ x in coneBall β e p (2 * R), (F : 𝔼 → ℝ) x ^ 2
  let IV := ∫ x in coneBall β e p (2 * R), (v.fst : 𝔼 → ℝ) x ^ 2
  let sF := scaledNormSq (fun x => (F : 𝔼 → ℝ) x)
    (coneBall β e p (2 * R)) (2 * R)
  let sV := scaledNormSq (fun x => (v.fst : 𝔼 → ℝ) x)
    (coneBall β e p (2 * R)) (2 * R)
  have hscaleF : (R ^ d)⁻¹ * IF = (2 : ℝ) ^ d * sF := by
    simp only [IF, sF, scaledNormSq]
    have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    have hRd : R ^ d ≠ 0 := hRpow.ne'
    rw [show (2 * R) ^ d = (2 : ℝ) ^ d * R ^ d by rw [mul_pow]]
    field_simp
  have hscaleV : (R ^ d)⁻¹ * IV = (2 : ℝ) ^ d * sV := by
    simp only [IV, sV, scaledNormSq]
    have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    have hRd : R ^ d ≠ 0 := hRpow.ne'
    rw [show (2 * R) ^ d = (2 : ℝ) ^ d * R ^ d by rw [mul_pow]]
    field_simp
  have hfull' : IH ≤ C0 * (IF + R⁻¹ ^ 4 * IV) := by
    simpa [IH, IF, IV] using hfull
  have hsqrt_sq : (∫ x in coneBall β e p R,
      (m4_hessNorm A ((coordIso e).symm x)) ^ 2) = IH := by
    apply setIntegral_congr_fun (isOpen_coneBall β e p R).measurableSet
    intro x _
    simp only [m4_hessNorm, Real.sq_sqrt (m4_hessNormSq_nonneg A _), IH]
  calc scaledNormSq (fun x => m4_hessNorm A ((coordIso e).symm x))
        (coneBall β e p R) R
      = (R ^ d)⁻¹ * ∫ x in coneBall β e p R,
          (m4_hessNorm A ((coordIso e).symm x)) ^ 2 := rfl
    _ = (R ^ d)⁻¹ * IH := by rw [hsqrt_sq]
    _ ≤ (R ^ d)⁻¹ * (C0 * (IF + R⁻¹ ^ 4 * IV)) :=
        mul_le_mul_of_nonneg_left hfull' hRpow_inv_nn
    _ = C0 * (R ^ d)⁻¹ * (IF + R⁻¹ ^ 4 * IV) := by ring
    _ = C0 * (R⁻¹ ^ 4 * ((R ^ d)⁻¹ * IV) + (R ^ d)⁻¹ * IF) := by ring
    _ = C0 * (R⁻¹ ^ 4 * ((2 : ℝ) ^ d * sV) + (2 : ℝ) ^ d * sF) := by
        rw [hscaleF, hscaleV]
    _ = C0 * (2 : ℝ) ^ d * (sF + R⁻¹ ^ 4 * sV) := by ring

/-- The unscaled Proposition 2.5 corollary (componentwise plus full Hessian norm). -/
theorem m4_prop_2_5_coneBall_unscaled
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : RealConeModel κ ι) (R : ℝ)
        (F : Lp ℝ 2 (volume.restrict (coneBall β e p (2 * R))))
        (v : L2Pair volume (coneBall β e p (2 * R))),
        0 < R → (coneCoeff β e).IsWeakSolution F v →
        ∃ (G : ConeVar κ ι → RealConeModel κ ι → ℝ)
          (A : WeakCovariantHessian β ((coordIso e) ⁻¹' coneBall β e p R)
            (fun y => v.fst (coordIso e y)) G),
          (∫ x in coneBall β e p R,
              m4_hessNormSq A ((coordIso e).symm x)) ≤
            C * ((∫ x in coneBall β e p (2 * R), (F x) ^ 2) +
              R⁻¹ ^ 4 * (∫ x in coneBall β e p (2 * R), (v.fst x) ^ 2)) := by
  obtain ⟨C, hC, h⟩ := m4_exists_weak_covariant_hessian_coneBall_ratio_two hd β hβ e
  exact ⟨C, hC, fun p R F v hR hv => by
    obtain ⟨G, A, _, hfull⟩ := h p R F v hR hv
    exact ⟨G, A, hfull⟩⟩

/-- Explicit distributional (formal-adjoint) pairing for the cone-ball weak Hessian. -/
theorem m4_exists_weak_covariant_hessian_coneBall_adjoint
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∀ (p : RealConeModel κ ι) (R : ℝ)
      (F : Lp ℝ 2 (volume.restrict (coneBall β e p (2 * R))))
      (v : L2Pair volume (coneBall β e p (2 * R))),
      0 < R → (coneCoeff β e).IsWeakSolution F v →
      ∃ (G : ConeVar κ ι → RealConeModel κ ι → ℝ)
        (A : WeakCovariantHessian β ((coordIso e) ⁻¹' coneBall β e p R)
          (fun y => v.fst (coordIso e y)) G),
        ∀ i j (φ : RealConeModel κ ι → ℝ),
          RegularTest ((coordIso e) ⁻¹' coneBall β e p R) φ →
          (∫ y in (coordIso e) ⁻¹' coneBall β e p R, A.H i j y * φ y) =
            ∫ y in (coordIso e) ⁻¹' coneBall β e p R,
              (fun z => v.fst (coordIso e z)) y * adjHess β i j φ y := by
  obtain ⟨C, hC, h⟩ :=
    m4_exists_weak_covariant_hessian_coneBall_ratio_two hd β hβ e
  intro p R F v hR hv
  obtain ⟨G, A, _⟩ := h p R F v hR hv
  refine ⟨G, A, ?_⟩
  intro i j φ hφ
  let ΩR := (coordIso e) ⁻¹' coneBall β e p R
  have hΩRmeas : MeasurableSet ΩR :=
    (isOpen_coneModelBall β e p R).measurableSet
  have hglobal := A.hess_pairing_eq_adjoint hΩRmeas i j φ hφ
  have hL : (∫ y in ΩR, A.H i j y * φ y) = ∫ y, A.H i j y * φ y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := ΩR) ?_
    intro y hy
    have hyφ : y ∉ tsupport φ := fun hmem => hy (hφ.2.2 hmem).1
    rw [image_eq_zero_of_notMem_tsupport hyφ, mul_zero]
  have hAdjReg : RegularTest ΩR (adjHess β i j φ) := regularTest_adjHess hφ β i j
  have hR : (∫ y in ΩR, (fun z => v.fst (coordIso e z)) y * adjHess β i j φ y) =
      ∫ y, (fun z => v.fst (coordIso e z)) y * adjHess β i j φ y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := ΩR) ?_
    intro y hy
    have hyadj : y ∉ tsupport (adjHess β i j φ) :=
      fun hmem => hy (hAdjReg.2.2 hmem).1
    rw [image_eq_zero_of_notMem_tsupport hyadj, mul_zero]
  rw [hL, hR]
  exact hglobal

end ConicalKahler.Sobolev.Prop25ConeBall
