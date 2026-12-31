module

public import ConicalKahler.Sobolev.Expansion
public import ConicalKahler.Sobolev.Elliptic
public import ConicalKahler.Sobolev.ExplicitHarmonic
public import ConicalKahler.Sobolev.ConeLink


/-!
# Converse spectral theorem on the link and explicit link eigenfunctions

This file (member `m1` of swarm `smyaxxzrh`) proves:

* `isLinkEigen_of_homogeneous_weakHarmonic`: the converse of `homogeneous_harmonic`. For a
  conical coefficient field `c` on `ℝ^d`, a link pair `v ∈ W^{1,2}(link)` and `δ : ℝ`, if the
  homogeneous extension `homP δ v` is weakly harmonic away from the vertex, then `v` is a link
  eigenfunction with eigenvalue `δ (δ + d - 2)`.
* `isLinkEigen_iff_homogeneous_weakHarmonic`: the resulting equivalence.
* `linkEigen_singleCone_cos`, `linkEigen_singleCone_sin`: on a single 2D cone with angle
  parameter `0 < b ≤ k`, the angular modes `cos kθ`, `sin kθ` are explicit link eigenfunctions
  with eigenvalue `(k / b)^2`.
* `linkEigen_euclCoord`: on any product of cones with Euclidean factors, a Euclidean coordinate
  `s_i` restricts to a link eigenfunction with eigenvalue `d - 1`.

All declarations use explicit binders and depend only on `propext`, `Classical.choice`,
`Quot.sound`.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open MeasureTheory Filter Topology InnerProductSpace Set
open scoped ContDiff
open ConicalKahler.Sobolev

namespace ConicalKahler.Sobolev.LinkEigenExplicit

variable {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma gradient_radial {χ : ℝ → ℝ} {x : 𝔼} (hx : x ≠ 0) (hχ : DifferentiableAt ℝ χ ‖x‖) :
    gradient (fun y : 𝔼 => χ ‖y‖) x = deriv χ ‖x‖ • (sphProj x : 𝔼) := by
  refine ext_inner_right ℝ fun e => ?_
  rw [inner_gradient]
  have hn : HasFDerivAt (fun y : 𝔼 => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := hasFDerivAt_norm_of_ne hx
  have hcomp : HasFDerivAt (fun y : 𝔼 => χ ‖y‖) ((deriv χ ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    hχ.hasDerivAt.comp_hasFDerivAt x hn
  rw [hcomp.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    sphProj_coe hx, real_inner_smul_left]

lemma exists_radial_cutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℝ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ∉ Ioo a b, χ r = 0) ∧
      tsupport χ ⊆ Ioo a b ∧
      0 < ∫ r in a..b, χ r * r ^ k := by
  let c : ℝ := (a + b) / 2
  have hc_mem : c ∈ Ioo a b := by
    constructor <;> dsimp [c] <;> linarith
  let b' : ContDiffBump c :=
    { rIn := (b - a) / 6
      rOut := (b - a) / 3
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let χ : ℝ → ℝ := b'
  have hχ_contdiff : ContDiff ℝ ∞ χ := b'.contDiff
  have hχ_cont : Continuous χ := hχ_contdiff.continuous
  have hχ_support : ∀ r ∉ Ioo a b, χ r = 0 := by
    intro r hr
    by_contra hne
    have hmem : r ∈ tsupport χ := subset_tsupport χ hne
    rw [show tsupport χ = Metric.closedBall c b'.rOut from b'.tsupport_eq] at hmem
    rw [Metric.mem_closedBall, Real.dist_eq] at hmem
    apply hr
    have hm1 := (abs_le.mp hmem).1
    have hm2 := (abs_le.mp hmem).2
    dsimp [b', c] at hm1 hm2 ⊢
    constructor <;> linarith
  have hχ_tsupp : tsupport χ ⊆ Ioo a b := by
    intro r hr
    rw [show tsupport χ = Metric.closedBall c b'.rOut from b'.tsupport_eq] at hr
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    have hm1 := (abs_le.mp hr).1
    have hm2 := (abs_le.mp hr).2
    dsimp [b', c] at hm1 hm2 ⊢
    constructor <;> linarith
  refine ⟨χ, hχ_contdiff, b'.hasCompactSupport, fun r => ⟨b'.nonneg, b'.le_one⟩, hχ_support,
    hχ_tsupp, ?_⟩
  have hcontOn : ContinuousOn (fun r : ℝ => χ r * r ^ k) (Icc a b) := by
    refine ContinuousOn.mul hχ_cont.continuousOn ?_
    exact continuousOn_id.rpow_const (fun r hr => Or.inl (ne_of_gt (ha.trans_le hr.1)))
  have hpos : ∃ c₀ ∈ Icc a b, 0 < χ c₀ * c₀ ^ k := by
    refine ⟨c, Ioo_subset_Icc_self hc_mem, ?_⟩
    have h1 : χ c = 1 := b'.one_of_mem_closedBall (by rw [Metric.mem_closedBall]; rw [dist_self]; dsimp [b']; linarith)
    rw [h1, one_mul]
    exact Real.rpow_pos_of_pos (ha.trans hc_mem.1) k
  exact intervalIntegral.integral_pos hab hcontOn
    (fun r hr => mul_nonneg (b'.nonneg) (Real.rpow_nonneg (ha.trans hr.1).le k)) hpos

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

variable {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma shell_subset_compl_zero {a b : ℝ} (ha : 0 < a) : shell d a b ⊆ ({0} : Set 𝔼)ᶜ := by
  intro x hx h0
  rw [mem_singleton_iff] at h0
  subst h0
  have h := hx.1
  rw [norm_zero] at h
  linarith

lemma isWeakSolution_homP_shell {c : CoeffField 𝔼 volume} (hc : c.IsConical)
    {δ : ℝ} {v : LinkPair d} (hv : v ∈ linkW12 d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hharm : ∀ ϑ : 𝔼 → ℝ, IsTestFn ({0} : Set 𝔼)ᶜ ϑ →
      ∫ x, ⟪c.A x (homG δ v x), gradient ϑ x⟫_ℝ = 0) :
    ∃ PΩ : L2Pair volume (shell d a b), PΩ ∈ W12 volume (shell d a b) ∧
      (PΩ.fst : 𝔼 → ℝ) =ᵐ[volume.restrict (shell d a b)] homP δ v ∧
      (PΩ.snd : 𝔼 → 𝔼) =ᵐ[volume.restrict (shell d a b)] homG δ v ∧
      c.IsWeakSolution (0 : Lp ℝ 2 (volume.restrict (shell d a b))) PΩ := by
  set Ω : Set 𝔼 := shell d a b
  have hΩmeas : MeasurableSet Ω := measurableSet_shell (d := d) a b
  have hPmem : MemLp (homP δ v) 2 (volume.restrict Ω) :=
    memLp_homFun δ (Lp.memLp v.fst) ha.le (subset_refl _) (shellWeight_ne_top ha b δ)
  have hGmem : MemLp (homG δ v) 2 (volume.restrict Ω) :=
    memLp_homFun (δ - 1) (memLp_homGradProfile δ v) ha.le (subset_refl _)
      (shellWeight_ne_top ha b (δ - 1))
  let PΩ : L2Pair volume Ω := WithLp.toLp 2 (hPmem.toLp _, hGmem.toLp _)
  have hfst : (PΩ.fst : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] homP δ v := hPmem.coeFn_toLp
  have hsnd : (PΩ.snd : 𝔼 → 𝔼) =ᵐ[volume.restrict Ω] homG δ v := hGmem.coeFn_toLp
  have hmem : PΩ ∈ W12 volume Ω := by
    refine mem_W12_of_integral fun φ hφ e => ?_
    have hφ0 : IsTestFn ({0} : Set 𝔼)ᶜ φ := hφ.mono (shell_subset_compl_zero ha)
    have hz1 : ∀ x ∉ Ω, homP δ v x * fderiv ℝ φ x e = 0 := fun x hx => by
      have hx' : x ∉ tsupport φ := fun h => hx (hφ.tsupport_subset h)
      rw [fderiv_eq_zero_of_notMem_tsupport hx', zero_apply, mul_zero]
    have hz2 : ∀ x ∉ Ω, φ x * ⟪homG δ v x, e⟫_ℝ = 0 := fun x hx => by
      have hx' : x ∉ tsupport φ := fun h => hx (hφ.tsupport_subset h)
      rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
    have e1 : ∫ x in Ω, PΩ.fst x * fderiv ℝ φ x e =
        ∫ x in Ω, homP δ v x * fderiv ℝ φ x e := by
      refine integral_congr_ae ?_
      filter_upwards [hfst] with x hx
      rw [hx]
    have e2 : ∫ x in Ω, φ x * ⟪PΩ.snd x, e⟫_ℝ =
        ∫ x in Ω, φ x * ⟪homG δ v x, e⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hsnd] with x hx
      rw [hx]
    rw [e1, e2, setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
      setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
    exact homP_integral hv δ hφ0 e
  refine ⟨PΩ, hmem, hfst, hsnd, ⟨hmem, fun φ hφ => ?_⟩⟩
  rw [CoeffField.dirichletForm_graph]
  have hzero : ⟪(0 : Lp ℝ 2 (volume.restrict Ω)), (graph volume Ω hφ).fst⟫_ℝ = 0 :=
    inner_zero_left _
  rw [hzero]
  have heq : ∫ x in Ω, ⟪c.A x (PΩ.snd x), gradient φ x⟫_ℝ =
      ∫ x in Ω, ⟪c.A x (homG δ v x), gradient φ x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hsnd] with x hx
    rw [hx]
  rw [heq]
  have hgradz : ∀ x ∉ Ω, ⟪c.A x (homG δ v x), gradient φ x⟫_ℝ = 0 := fun x hx => by
    have hx' : x ∉ tsupport φ := fun h => hx (hφ.tsupport_subset h)
    rw [gradient_eq_zero_of_notMem_tsupport hx', inner_zero_right]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hgradz]
  exact hharm φ (hφ.mono (shell_subset_compl_zero ha))

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

variable {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma radial_contDiff {a b : ℝ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hzero : ∀ r ∉ Ioo a b, χ r = 0) (ha : 0 < a) :
    ContDiff ℝ ∞ (fun x : 𝔼 => χ ‖x‖) := by
  refine contDiff_of_contDiffOn_compl_zero ?_ ?_
  · exact hχ.comp_contDiffOn contDiffOn_norm_compl
  · have hval : ∀ x : 𝔼, ‖x‖ < a → χ ‖x‖ = 0 := fun x hx =>
      hzero ‖x‖ (fun h => by linarith [h.1])
    filter_upwards [Metric.ball_mem_nhds (0 : 𝔼) ha] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [hval x hx, hval 0 (by simpa using ha)]

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

variable {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma isTestFn_radial {a b : ℝ} (ha : 0 < a)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcomp : HasCompactSupport χ)
    (hsupp : tsupport χ ⊆ Ioo a b) :
    IsTestFn (shell d a b) (fun x : 𝔼 => χ ‖x‖) := by
  have hzero : ∀ r ∉ Ioo a b, χ r = 0 := fun r hr =>
    image_eq_zero_of_notMem_tsupport (fun h => hr (hsupp h))
  refine ⟨radial_contDiff hχ hzero ha, ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : 𝔼) b) ?_
    intro x hx
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact hzero ‖x‖ (fun h => by linarith [h.2])
  · intro x hx
    have hx' : ‖x‖ ∈ tsupport χ := by
      have := tsupport_comp_subset_preimage (f := fun x : 𝔼 => ‖x‖)
        (g := χ) continuous_norm hx
      exact this
    exact hsupp hx'

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

variable {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma norm_smul_sph {r : ℝ} (hr : 0 < r) (q : Sph d) : ‖r • (q : 𝔼)‖ = r := by
  rw [norm_smul, norm_eq_of_mem_sphere q, mul_one, Real.norm_eq_abs, abs_of_pos hr]

lemma sphProj_smul_sph {r : ℝ} (hr : 0 < r) (q : Sph d) :
    sphProj (r • (q : 𝔼)) = q := by
  rw [show r • (q : 𝔼) = r • (q : 𝔼) from rfl, sphProj_smul hr]
  by_cases hq : (q : 𝔼) = 0
  · exfalso
    have := norm_eq_of_mem_sphere q
    rw [hq, norm_zero] at this
    norm_num at this
  · exact Subtype.ext (by rw [sphProj_coe hq, norm_eq_of_mem_sphere q]; simp)

lemma gradient_eta_smul_sph {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ)
    {r : ℝ} (hr : 0 < r) (q : Sph d) :
    gradient (fun x : 𝔼 => χ ‖x‖) (r • (q : 𝔼)) = deriv χ r • (q : 𝔼) := by
  have hx : r • (q : 𝔼) ≠ 0 := by
    intro h
    have hn := norm_smul_sph hr q
    rw [h, norm_zero] at hn
    linarith
  rw [gradient_radial hx (by rw [norm_smul_sph hr q]; exact hχ.differentiableAt),
    norm_smul_sph hr q, sphProj_smul_sph hr q]

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

variable {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

def hfun (c : CoeffField 𝔼 volume) (δ : ℝ) (v w : LinkPair d) (χ : ℝ → ℝ) (x : 𝔼) : ℝ :=
  ⟪c.A x (homG δ v x),
    (χ ‖x‖) • homFun (-1) w.snd x + (homFun 0 w.fst x) • gradient (fun y : 𝔼 => χ ‖y‖) x⟫_ℝ

lemma hfun_smul_sph {c : CoeffField 𝔼 volume} (hc : c.IsConical)
    {δ : ℝ} {v w : LinkPair d} {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ)
    {r : ℝ} (hr : 0 < r) (q : Sph d)
    (hνtan : ⟪v.snd q, (q : 𝔼)⟫_ℝ = 0) (hωtan : ⟪w.snd q, (q : 𝔼)⟫_ℝ = 0) :
    hfun c δ v w χ (r • (q : 𝔼)) =
      χ r * r ^ (δ - 2) * ⟪c.A q (v.snd q), w.snd q⟫_ℝ +
        (v.fst q * w.fst q) * (δ * deriv χ r * r ^ (δ - 1)) := by
  have hx : r • (q : 𝔼) ≠ 0 := by
    intro h
    have hn := norm_smul_sph hr q
    rw [h, norm_zero] at hn
    linarith
  have hη : ∀ y : 𝔼, (fun z : 𝔼 => χ ‖z‖) y = χ ‖y‖ := fun _ => rfl
  have hA : c.A (r • (q : 𝔼)) = c.A q := hc.smul hr (q : 𝔼)
  have hH : homG δ v (r • (q : 𝔼)) = r ^ (δ - 1) • homGradProfile δ v q :=
    homFun_smul_sph (δ - 1) (homGradProfile δ v) hr q
  have hG : homFun (-1) w.snd (r • (q : 𝔼)) = r ^ (-1 : ℝ) • w.snd q :=
    homFun_smul_sph (-1) w.snd hr q
  have hF : homFun 0 w.fst (r • (q : 𝔼)) = w.fst q := by
    rw [homFun_smul_sph 0 w.fst hr q, Real.rpow_zero, one_smul]
  have hgrad : gradient (fun y : 𝔼 => χ ‖y‖) (r • (q : 𝔼)) = deriv χ r • (q : 𝔼) :=
    gradient_eta_smul_sph hχ hr q
  have hηr : χ ‖r • (q : 𝔼)‖ = χ r := by
    rw [norm_smul_sph hr q]
  have hpow : r ^ (-1 : ℝ) = r⁻¹ := Real.rpow_neg_one r
  -- unfold
  unfold hfun
  rw [hA, hH, hG, hF, hgrad, hηr, hpow]
  simp only [smul_add, smul_smul]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  -- inner with Γ and q
  have hq1 : ⟪(q : 𝔼), (q : 𝔼)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q]; norm_num
  have hrad : c.A q (q : 𝔼) = (q : 𝔼) := hc.radial (q : 𝔼)
  have hAprop : ∀ x : 𝔼, ⟪c.A q x, (q : 𝔼)⟫_ℝ = ⟪x, (q : 𝔼)⟫_ℝ :=
    fun x => hc.inner_A_self (q : 𝔼) x
  -- evaluate inner with w.snd
  have hI1 : ⟪c.A q (r ^ (δ - 1) • homGradProfile δ v q), w.snd q⟫_ℝ =
      r ^ (δ - 1) * ⟪c.A q (v.snd q), w.snd q⟫_ℝ := by
    rw [map_smul, real_inner_smul_left]
    congr 1
    unfold homGradProfile
    rw [map_add, map_smul, hrad, inner_add_left, real_inner_smul_left]
    have hqΘ : ⟪(q : 𝔼), w.snd q⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact hωtan
    rw [hqΘ, mul_zero, zero_add]
  -- evaluate inner with q
  have hI2 : ⟪c.A q (r ^ (δ - 1) • homGradProfile δ v q), (q : 𝔼)⟫_ℝ =
      r ^ (δ - 1) * (δ * v.fst q) := by
    rw [map_smul, real_inner_smul_left]
    congr 1
    unfold homGradProfile
    rw [map_add, map_smul, hrad, inner_add_left, real_inner_smul_left, hAprop]
    have h1 : ⟪(q : 𝔼), (q : 𝔼)⟫_ℝ = 1 := hq1
    have h2 : ⟪v.snd q, (q : 𝔼)⟫_ℝ = 0 := hνtan
    rw [h1, h2]
    ring
  -- rewrite the two inner products using hI1 hI2
  have e1 : (χ r * r⁻¹) * ⟪c.A q (r ^ (δ - 1) • homGradProfile δ v q), w.snd q⟫_ℝ +
      (w.fst q * deriv χ r) * ⟪c.A q (r ^ (δ - 1) • homGradProfile δ v q), (q : 𝔼)⟫_ℝ =
      χ r * (r ^ (δ - 2)) * ⟪c.A q (v.snd q), w.snd q⟫_ℝ +
        (v.fst q * w.fst q) * (δ * deriv χ r * r ^ (δ - 1)) := by
    rw [hI1, hI2]
    have hrp : r ^ (δ - 2) = r ^ (δ - 1) * r⁻¹ := by
      have h := Real.rpow_sub_one hr.ne' (δ - 1)
      have hsub : δ - 1 - 1 = δ - 2 := by ring
      rw [hsub] at h
      rw [h, div_eq_mul_inv]
    rw [hrp]
    ring
  -- the smul coefficients in the goal are exact
  convert e1 using 2

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

lemma integral_deriv_mul_rpow {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hzero : ∀ r ∉ Ioo (1 : ℝ) 2, χ r = 0) (k : ℝ) :
    ∫ r in (1 : ℝ)..2, deriv χ r * r ^ (k + 1) =
      -((k + 1) * ∫ r in (1 : ℝ)..2, χ r * r ^ k) := by
  have hχdiff : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hderiv_cont : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hIcc : Set.uIcc (1 : ℝ) 2 = Icc 1 2 := uIcc_of_le (by norm_num)
  have hpos : ∀ r ∈ Set.uIcc (1 : ℝ) 2, 0 < r := by
    intro r hr
    rw [hIcc] at hr
    linarith [hr.1]
  have hu : ∀ r ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun x : ℝ => x ^ (k + 1)) ((k + 1) * r ^ k) r := by
    intro r hr
    have hp := Real.hasDerivAt_rpow_const (x := r) (p := k + 1) (Or.inl (hpos r hr).ne')
    convert hp using 1
    ring_nf
  have hv : ∀ r ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt χ (deriv χ r) r :=
    fun r _ => (hχdiff r).hasDerivAt
  have huint : IntervalIntegrable (fun r : ℝ => (k + 1) * r ^ k) volume 1 2 :=
    ContinuousOn.intervalIntegrable (by
      refine ContinuousOn.mul continuousOn_const ?_
      exact continuousOn_id.rpow_const (fun r hr => Or.inl (ne_of_gt (hpos r hr))))
  have hvint : IntervalIntegrable (deriv χ) volume 1 2 :=
    hderiv_cont.continuousOn.intervalIntegrable
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (1 : ℝ)) (b := 2) (u := fun x : ℝ => x ^ (k + 1)) (v := χ)
    (u' := fun x : ℝ => (k + 1) * x ^ k) (v' := deriv χ) hu hv huint hvint
  have hχ1 : χ 1 = 0 := hzero 1 (by simp)
  have hχ2 : χ 2 = 0 := hzero 2 (by simp)
  rw [hχ1, hχ2] at hip
  simp only [mul_zero, sub_zero, zero_sub] at hip
  calc ∫ r in (1 : ℝ)..2, deriv χ r * r ^ (k + 1)
      = ∫ r in (1 : ℝ)..2, r ^ (k + 1) * deriv χ r := by
        refine intervalIntegral.integral_congr fun r _ => by ring
    _ = -∫ r in (1 : ℝ)..2, (k + 1) * r ^ k * χ r := hip
    _ = -((k + 1) * ∫ r in (1 : ℝ)..2, χ r * r ^ k) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun r _ => by ring

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

variable {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma radial_weighted_hfun {c : CoeffField 𝔼 volume} (hc : c.IsConical)
    {δ : ℝ} {v w : LinkPair d} {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ)
    {r : ℝ} (hr : 0 < r) (q : Sph d)
    (hνtan : ⟪v.snd q, (q : 𝔼)⟫_ℝ = 0) (hωtan : ⟪w.snd q, (q : 𝔼)⟫_ℝ = 0) :
    r ^ (d - 1) * hfun c δ v w χ (r • (q : 𝔼)) =
      χ r * r ^ (δ + (d : ℝ) - 3) * ⟪c.A q (v.snd q), w.snd q⟫_ℝ +
        (v.fst q * w.fst q) * (δ * deriv χ r * r ^ (δ + (d : ℝ) - 2)) := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd1 : (((d - 1 : ℕ)) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hdpos)]
    norm_num
  rw [hfun_smul_sph hc hχ hr q hνtan hωtan]
  have hpow : r ^ (d - 1) = r ^ ((d : ℝ) - 1) := by
    rw [← Real.rpow_natCast r (d - 1), hd1]
  rw [hpow]
  have hr1 : r ^ ((d : ℝ) - 1) * r ^ (δ - 2) = r ^ (δ + (d : ℝ) - 3) := by
    rw [← Real.rpow_add hr]
    congr 1; ring
  have hr2 : r ^ ((d : ℝ) - 1) * r ^ (δ - 1) = r ^ (δ + (d : ℝ) - 2) := by
    rw [← Real.rpow_add hr]
    congr 1; ring
  calc r ^ ((d : ℝ) - 1) *
        (χ r * r ^ (δ - 2) * ⟪c.A q (v.snd q), w.snd q⟫_ℝ +
          v.fst q * w.fst q * (δ * deriv χ r * r ^ (δ - 1)))
      = χ r * (r ^ ((d : ℝ) - 1) * r ^ (δ - 2)) * ⟪c.A q (v.snd q), w.snd q⟫_ℝ +
          v.fst q * w.fst q * (δ * deriv χ r * (r ^ ((d : ℝ) - 1) * r ^ (δ - 1))) := by
        ring
    _ = _ := by rw [hr1, hr2]

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

variable {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma integral_radial_hfun {c : CoeffField 𝔼 volume} (hc : c.IsConical)
    {δ : ℝ} {v w : LinkPair d} {χ : ℝ → ℝ} (hχcd : ContDiff ℝ ∞ χ)
    (hχzero : ∀ r ∉ Ioo (1 : ℝ) 2, χ r = 0) (q : Sph d)
    (hνtan : ⟪v.snd q, (q : 𝔼)⟫_ℝ = 0) (hωtan : ⟪w.snd q, (q : 𝔼)⟫_ℝ = 0) :
    ∫ r in (1 : ℝ)..2, r ^ (d - 1) * hfun c δ v w χ (r • (q : 𝔼)) =
      (∫ r in (1 : ℝ)..2, χ r * r ^ (δ + (d : ℝ) - 3)) *
        (⟪c.A q (v.snd q), w.snd q⟫_ℝ -
          (δ * (δ + (d : ℝ) - 2)) * (v.fst q * w.fst q)) := by
  have hχdiff : Differentiable ℝ χ := hχcd.differentiable (by simp)
  have hχderiv_cont : Continuous (deriv χ) := hχcd.continuous_deriv (by simp)
  have hpos : ∀ r ∈ Set.uIcc (1 : ℝ) 2, 0 < r := by
    intro r hr
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hr
    linarith [hr.1]
  set A : ℝ := ⟪c.A q (v.snd q), w.snd q⟫_ℝ
  set B : ℝ := v.fst q * w.fst q
  set k : ℝ := δ + (d : ℝ) - 3
  have hcongr : ∫ r in (1 : ℝ)..2, r ^ (d - 1) * hfun c δ v w χ (r • (q : 𝔼)) =
      ∫ r in (1 : ℝ)..2,
        (χ r * r ^ k * A + (B * (δ * (deriv χ r * r ^ (k + 1))))) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hrpos : 0 < r := hpos r hr
    rw [radial_weighted_hfun hc hχdiff hrpos q hνtan hωtan]
    have hk1 : k + 1 = δ + (d : ℝ) - 2 := by simp only [k]; ring
    rw [hk1]
    simp only [A, B]
    ring
  rw [hcongr]
  have hcont1 : ContinuousOn (fun r : ℝ => χ r * r ^ k * A) (Set.uIcc (1 : ℝ) 2) := by
    refine ContinuousOn.mul (ContinuousOn.mul (hχcd.continuous.continuousOn) ?_) continuousOn_const
    exact continuousOn_id.rpow_const (fun r hr => Or.inl (ne_of_gt (hpos r hr)))
  have hcont2 : ContinuousOn (fun r : ℝ => B * (δ * (deriv χ r * r ^ (k + 1))))
      (Set.uIcc (1 : ℝ) 2) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
    refine ContinuousOn.mul hχderiv_cont.continuousOn ?_
    exact continuousOn_id.rpow_const (fun r hr => Or.inl (ne_of_gt (hpos r hr)))
  rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable]
  have hsplit1 : ∫ r in (1 : ℝ)..2, χ r * r ^ k * A =
      (∫ r in (1 : ℝ)..2, χ r * r ^ k) * A :=
    intervalIntegral.integral_mul_const A _
  have hsplit2 : ∫ r in (1 : ℝ)..2, B * (δ * (deriv χ r * r ^ (k + 1))) =
      (B * δ) * ∫ r in (1 : ℝ)..2, deriv χ r * r ^ (k + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => by ring
  rw [hsplit1, hsplit2]
  have hIBP := integral_deriv_mul_rpow hχcd hχzero k
  have hk1 : k + 1 = δ + (d : ℝ) - 2 := by simp only [k]; ring
  rw [hIBP]
  have hkexp : (k + 1) = δ + (d : ℝ) - 2 := by simp only [k]; ring
  rw [hkexp]
  have hC : ∫ r in (1 : ℝ)..2, χ r * r ^ k =
      ∫ r in (1 : ℝ)..2, χ r * r ^ (δ + (d : ℝ) - 3) := rfl
  simp only [A, B]
  ring

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

variable {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem isLinkEigen_of_homogeneous_weakHarmonic
    {c : CoeffField 𝔼 volume} (hc : c.IsConical)
    {δ : ℝ} {v : LinkPair d} (hv : v ∈ linkW12 d)
    (hharm : ∀ ϑ : 𝔼 → ℝ, IsTestFn ({0} : Set 𝔼)ᶜ ϑ →
      ∫ x, ⟪c.A x (homG δ v x), gradient ϑ x⟫_ℝ = 0) :
    IsLinkEigen hc (δ * (δ + (d : ℝ) - 2)) v := by
  classical
  refine ⟨hv, fun w hw => ?_⟩
  obtain ⟨χ, hχcd, hχcs, hχ01, hχzero, hχts, hCpos⟩ :=
    exists_radial_cutoff (a := (1 : ℝ)) (b := 2) (by norm_num) (by norm_num)
      (δ + (d : ℝ) - 3)
  have hχdiff : Differentiable ℝ χ := hχcd.differentiable (by simp)
  set Ω : Set 𝔼 := shell d 1 2 with hΩdef
  set η : 𝔼 → ℝ := fun x => χ ‖x‖ with hηdef
  have hηtest : IsTestFn Ω η :=
    isTestFn_radial (d := d) (a := (1 : ℝ)) (b := 2) (by norm_num) hχcd hχcs hχts
  have hΩopen : IsOpen Ω := isOpen_shell (d := d) 1 2
  -- weak solution on the shell
  obtain ⟨PΩ, hPΩW, hPΩfst, hPΩsnd, hPΩsol⟩ :=
    isWeakSolution_homP_shell (d := d) hc hv (a := (1 : ℝ)) (b := 2) (by norm_num) (by norm_num) hharm
  -- the test pair built from w
  let WΩ : L2Pair volume Ω :=
    linkEmb (d := d) (Ω := Ω) (a := (1 : ℝ)) (b := 2) (by norm_num) (subset_refl Ω) w
  have hWΩ : WΩ ∈ W12 volume Ω :=
    linkEmb_mem_W12 (d := d) (Ω := Ω) (a := (1 : ℝ)) (b := 2) hw (by norm_num) (subset_refl Ω)
  obtain ⟨ζ, hζH01, hζfst, hζsnd⟩ :=
    exists_smulPair_mem_H01 (d := d) (Ω := Ω) hΩopen hWΩ hηtest
  have hWΩfst : (WΩ.fst : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] homFun 0 w.fst :=
    linkEmb_fst_ae (d := d) (Ω := Ω) (a := (1 : ℝ)) (b := 2) (by norm_num) (subset_refl Ω) w
  have hWΩsnd : (WΩ.snd : 𝔼 → 𝔼) =ᵐ[volume.restrict Ω] homFun (-1) w.snd :=
    linkEmb_snd_ae (d := d) (Ω := Ω) (a := (1 : ℝ)) (b := 2) (by norm_num) (subset_refl Ω) w
  set Wfun : 𝔼 → 𝔼 := fun x => η x • homFun (-1) w.snd x + (homFun 0 w.fst x) • gradient η x
  have hζsnd' : (ζ.snd : 𝔼 → 𝔼) =ᵐ[volume.restrict Ω] Wfun := by
    filter_upwards [hζsnd, hWΩsnd, hWΩfst] with x hx hs hf
    rw [hx, hs, hf]
  -- the local integral vanishes by the weak equation
  have hzeroside : ∀ x ∉ Ω, hfun c δ v w χ x = 0 := by
    intro x hx
    have hxout : x ∉ tsupport η := fun h => hx (hηtest.tsupport_subset h)
    have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hxout
    have hgrad0 : gradient η x = 0 := gradient_eq_zero_of_notMem_tsupport hxout
    unfold hfun
    have hχ0 : χ ‖x‖ = 0 := hη0
    have hgrad : gradient (fun y : 𝔼 => χ ‖y‖) x = 0 := hgrad0
    rw [hχ0, hgrad]
    simp
  have h_int_Ω : ∫ x in Ω, hfun c δ v w χ x = 0 := by
    have hdir : c.dirichletForm Ω PΩ ζ = 0 := by
      have h0 := hPΩsol.forall_H01 hζH01
      simpa using h0
    rw [CoeffField.dirichletForm_apply, CoeffField.inner_mulOp] at hdir
    rw [← hdir]
    refine integral_congr_ae ?_
    filter_upwards [hPΩsnd, hζsnd'] with x hx1 hx2
    rw [hx1, hx2]
    rfl
  have h_int_all : ∫ x, hfun c δ v w χ x = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroside]
    exact h_int_Ω
  -- integrability of hfun on the shell (as an L² pairing), then globally
  have h_integrOn : IntegrableOn (hfun c δ v w χ) Ω := by
    have hLip : Integrable (fun x => ⟪(c.mulOp Ω PΩ.snd) x, ζ.snd x⟫_ℝ)
        (volume.restrict Ω) := L2.integrable_inner (c.mulOp Ω PΩ.snd) ζ.snd
    refine hLip.congr ?_
    filter_upwards [hPΩsnd, hζsnd', c.mulOp_ae Ω PΩ.snd] with x hx1 hx2 hx3
    unfold hfun
    rw [hx2, hx3, hx1]
  have h_integr : Integrable (hfun c δ v w χ) :=
    h_integrOn.integrable_of_forall_notMem_eq_zero hzeroside
  -- polar coordinates
  have h_polar := integral_eq_polar_shell (d := d) h_integr
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2) hzeroside
  set C : ℝ := ∫ r in (1 : ℝ)..2, χ r * r ^ (δ + (d : ℝ) - 3) with hCdef
  set lam : ℝ := δ * (δ + (d : ℝ) - 2) with hlamdef
  have h_ae_rad : ∀ᵐ q : Sph d ∂(sphMeasure d),
      ∫ r in (1 : ℝ)..2, r ^ (d - 1) * hfun c δ v w χ (r • (q : 𝔼)) =
        C * (⟪c.A q (v.snd q), w.snd q⟫_ℝ - lam * (v.fst q * w.fst q)) := by
    filter_upwards [ae_inner_linkSnd_eq_zero hv, ae_inner_linkSnd_eq_zero hw] with q hq1 hq2
    have h := integral_radial_hfun (d := d) (δ := δ) hc hχcd hχzero q hq1 hq2
    simpa [C, lam] using h
  have h_polarC : ∫ x, hfun c δ v w χ x =
      ∫ q : Sph d, C * (⟪c.A q (v.snd q), w.snd q⟫_ℝ - lam * (v.fst q * w.fst q))
        ∂(sphMeasure d) := by
    rw [h_polar]
    exact integral_congr_ae h_ae_rad
  -- integrability on the link
  have hAint : Integrable (fun q : Sph d => ⟪c.A q (v.snd q), w.snd q⟫_ℝ) (sphMeasure d) := by
    have h0 : Integrable (fun q : Sph d =>
        ⟪(CoeffField.sphMulOp hc v.snd) q, w.snd q⟫_ℝ) (sphMeasure d) :=
      L2.integrable_inner (CoeffField.sphMulOp hc v.snd) w.snd
    refine h0.congr ?_
    filter_upwards [CoeffField.sphMulOp_ae hc v.snd] with q hq
    rw [hq]
  have hBint : Integrable (fun q : Sph d => v.fst q * w.fst q) (sphMeasure d) := by
    have h0 : Integrable (fun q : Sph d => ⟪v.fst q, w.fst q⟫_ℝ) (sphMeasure d) :=
      L2.integrable_inner v.fst w.fst
    refine h0.congr ?_
    filter_upwards with q
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have h_constpull : ∫ q : Sph d,
        C * (⟪c.A q (v.snd q), w.snd q⟫_ℝ - lam * (v.fst q * w.fst q)) ∂(sphMeasure d) =
      C * ((∫ q : Sph d, ⟪c.A q (v.snd q), w.snd q⟫_ℝ ∂(sphMeasure d)) -
        lam * ∫ q : Sph d, v.fst q * w.fst q ∂(sphMeasure d)) := by
    rw [integral_const_mul]
    congr 1
    rw [integral_sub hAint (hBint.const_mul lam), integral_const_mul]
  have h_final0 : C * ((∫ q : Sph d, ⟪c.A q (v.snd q), w.snd q⟫_ℝ ∂(sphMeasure d)) -
      lam * ∫ q : Sph d, v.fst q * w.fst q ∂(sphMeasure d)) = 0 := by
    rw [← h_constpull, ← h_polarC]
    exact h_int_all
  have hCne : C ≠ 0 := hCpos.ne'
  have hzero2 : (∫ q : Sph d, ⟪c.A q (v.snd q), w.snd q⟫_ℝ ∂(sphMeasure d)) -
      lam * ∫ q : Sph d, v.fst q * w.fst q ∂(sphMeasure d) = 0 := by
    rcases mul_eq_zero.mp h_final0 with h | h
    · exact absurd h hCne
    · exact h
  have hAB : (∫ q : Sph d, ⟪c.A q (v.snd q), w.snd q⟫_ℝ ∂(sphMeasure d)) =
      lam * ∫ q : Sph d, v.fst q * w.fst q ∂(sphMeasure d) := sub_eq_zero.mp hzero2
  -- translate to inner products
  have hinnerB : (∫ q : Sph d, v.fst q * w.fst q ∂(sphMeasure d)) = ⟪v.fst, w.fst⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards with q
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [CoeffField.inner_sphMulOp, hAB, hinnerB]

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

variable {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma gradient_homP_smooth_pointwise {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ 1 ψ) (δ : ℝ)
    {x : 𝔼} (hx : x ≠ 0) :
    gradient (fun y : 𝔼 => ‖y‖ ^ δ * ψ (‖y‖⁻¹ • y)) x =
      ‖x‖ ^ (δ - 1) •
        ((δ * ψ (‖x‖⁻¹ • x)) • (‖x‖⁻¹ • x) + tangGrad ψ (‖x‖⁻¹ • x)) := by
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdiff_rpow : DifferentiableAt ℝ (fun y : 𝔼 => ‖y‖ ^ δ) x := by
    have h := (Real.hasDerivAt_rpow_const (x := ‖x‖) (p := δ) (Or.inl hxnorm)).comp_hasFDerivAt x
      (hasFDerivAt_norm_of_ne hx)
    exact h.differentiableAt
  have hdiff_comp : DifferentiableAt ℝ (fun y : 𝔼 => ψ (‖y‖⁻¹ • y)) x := by
    obtain ⟨L, hL, -⟩ := hasFDerivAt_normalize (d := d) hx
    have hψF : HasFDerivAt ψ (fderiv ℝ ψ (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) :=
      (hψ.differentiable one_ne_zero (‖x‖⁻¹ • x)).hasFDerivAt
    exact (HasFDerivAt.comp (f := fun y : 𝔼 => ‖y‖⁻¹ • y) x hψF hL).differentiableAt
  refine ext_inner_right ℝ fun e => ?_
  rw [inner_gradient]
  have hprod : HasFDerivAt (fun y : 𝔼 => ‖y‖ ^ δ * ψ (‖y‖⁻¹ • y))
      ((‖x‖ ^ δ) • fderiv ℝ (fun y : 𝔼 => ψ (‖y‖⁻¹ • y)) x +
        (ψ (‖x‖⁻¹ • x)) • fderiv ℝ (fun y : 𝔼 => ‖y‖ ^ δ) x) x := by
    have h1 := hdiff_rpow.hasFDerivAt
    have h2 := hdiff_comp.hasFDerivAt
    exact h1.mul h2
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hA : fderiv ℝ (fun y : 𝔼 => ‖y‖ ^ δ) x e = δ * ‖x‖ ^ (δ - 2) * ⟪x, e⟫_ℝ :=
    fderiv_norm_rpow hx δ e
  have hB : fderiv ℝ (fun y : 𝔼 => ψ (‖y‖⁻¹ • y)) x e =
      ⟪‖x‖⁻¹ • tangGrad ψ (‖x‖⁻¹ • x), e⟫_ℝ :=
    fderiv_comp_normalize (hψ.differentiable one_ne_zero) hx e
  rw [hA, hB]
  -- expand the RHS inner product
  rw [real_inner_smul_left]
  simp only [inner_add_left, real_inner_smul_left]
  have hpow1 : ‖x‖ ^ (δ - 1) * ‖x‖⁻¹ = ‖x‖ ^ (δ - 2) := by
    have h := Real.rpow_sub_one hxnorm (δ - 1)
    have hsub : δ - 1 - 1 = δ - 2 := by ring
    rw [hsub] at h
    rw [h, div_eq_mul_inv]
  have hpow2 : ‖x‖ ^ δ * ‖x‖⁻¹ = ‖x‖ ^ (δ - 1) := by
    have h := Real.rpow_sub_one hxnorm δ
    rw [h, div_eq_mul_inv]
  -- goal now a scalar identity
  linear_combination
    ⟪tangGrad ψ (‖x‖⁻¹ • x), e⟫_ℝ * hpow2 -
      (δ * ψ (‖x‖⁻¹ • x) * ⟪x, e⟫_ℝ) * hpow1

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

variable {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma gradient_homP_smooth_ae {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ 1 ψ) (δ : ℝ) :
    (fun x : 𝔼 => gradient (fun y : 𝔼 => ‖y‖ ^ δ * ψ (‖y‖⁻¹ • y)) x)
      =ᵐ[volume] homG δ (smoothLinkPair ψ hψ) := by
  set v : LinkPair d := smoothLinkPair ψ hψ
  have hfst : (v.fst : Sph d → ℝ) =ᵐ[sphMeasure d] fun w => ψ (w : 𝔼) := by
    rw [smoothLinkPair_fst]
    exact ContinuousMap.coeFn_toLp (p := 2) (μ := sphMeasure d) (𝕜 := ℝ) _
  have hsnd : (v.snd : Sph d → 𝔼) =ᵐ[sphMeasure d] fun w => tangGrad ψ (w : 𝔼) := by
    rw [smoothLinkPair_snd]
    exact ContinuousMap.coeFn_toLp (p := 2) (μ := sphMeasure d) (𝕜 := ℝ) _
  have hprof : homGradProfile δ v =ᵐ[sphMeasure d]
      fun w : Sph d => (δ * ψ (w : 𝔼)) • (w : 𝔼) + tangGrad ψ (w : 𝔼) := by
    filter_upwards [hfst, hsnd] with w hw1 hw2
    unfold homGradProfile
    rw [hw1, hw2]
  have hhom := homFun_congr_ae hprof (δ - 1)
  filter_upwards [hhom, ae_ne_zero (d := d)] with x hx hx0
  change gradient (fun y : 𝔼 => ‖y‖ ^ δ * ψ (‖y‖⁻¹ • y)) x =
    homFun (δ - 1) (homGradProfile δ v) x
  rw [hx]
  rw [gradient_homP_smooth_pointwise hψ δ hx0]
  simp only [homFun, sphProj_coe hx0]

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

open RealConeModel

/-- The index equivalence for a single 2D cone factor and no Euclidean factor. -/
def singleConeEquiv : RealConeIndex Unit Empty ≃ Fin 2 where
  toFun x := match x with
    | Sum.inl (i, _) => i
    | Sum.inr e => Empty.elim e
  invFun i := Sum.inl (i, ())
  left_inv := by
    rintro (⟨i, ⟨⟩⟩ | e)
    · rfl
    · exact Empty.elim e
  right_inv := fun i => rfl

/-- The complex coordinate of a point of `ℝ²` for the single cone factor. -/
noncomputable def singleConeW (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  RealConeModel.cone (κ := Unit) (ι := Empty) ((coordIso singleConeEquiv).symm x) ()

lemma norm_singleConeW (x : EuclideanSpace ℝ (Fin 2)) : ‖singleConeW x‖ = ‖x‖ := by
  set y : RealConeModel Unit Empty := (coordIso singleConeEquiv).symm x
  have hsq : ‖y.cone ()‖ ^ 2 = ‖y‖ ^ 2 := by
    have h := RealConeModel.norm_sq_eq y
    simpa using h.symm
  have hxy : ‖y‖ = ‖x‖ := (coordIso singleConeEquiv).symm.norm_map x
  have h1 : ‖singleConeW x‖ ^ 2 = ‖y.cone ()‖ ^ 2 := by
    change ‖y.cone ()‖ ^ 2 = ‖y.cone ()‖ ^ 2
    rfl
  have h2 : ‖singleConeW x‖ ^ 2 = ‖x‖ ^ 2 := by rw [h1, hsq, hxy]
  nlinarith [norm_nonneg (singleConeW x), norm_nonneg x]

lemma contDiff_singleConeW {n : WithTop ℕ∞} : ContDiff ℝ n singleConeW := by
  have hlin : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) =>
      (coordIso singleConeEquiv).symm x) := (coordIso singleConeEquiv).symm.contDiff
  have hfun : (fun y : RealConeModel Unit Empty =>
      RealConeModel.cone (κ := Unit) (ι := Empty) y ()) = (coneProj (ι := Empty) ()) := by
    funext y
    rw [coneProj_apply]
  have hcone : ContDiff ℝ n (fun y : RealConeModel Unit Empty =>
      RealConeModel.cone (κ := Unit) (ι := Empty) y ()) := by
    rw [hfun]
    exact (coneProj (ι := Empty) ()).contDiff
  exact hcone.comp hlin

lemma contDiff_singleConeW_pow (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) => singleConeW x ^ k) :=
  contDiff_singleConeW.pow k

lemma contDiff_psiCos (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) => (singleConeW x ^ k).re) :=
  Complex.reCLM.contDiff.comp (contDiff_singleConeW_pow k)

lemma contDiff_psiSin (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) => (singleConeW x ^ k).im) :=
  Complex.imCLM.contDiff.comp (contDiff_singleConeW_pow k)

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

variable {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma hharm_of_classical_homogeneous {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    {β : κ → ConeAngle} {P : RealConeModel κ ι → ℝ} (hP : IsClassicalHarmonic β P)
    (e : RealConeIndex κ ι ≃ Fin d)
    {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ 1 ψ) {δ : ℝ}
    (hP_eq : ∀ x : 𝔼, x ≠ 0 → P ((coordIso e).symm x) = ‖x‖ ^ δ * ψ (‖x‖⁻¹ • x)) :
    ∀ ϑ : 𝔼 → ℝ, IsTestFn ({0} : Set 𝔼)ᶜ ϑ →
      ∫ x, ⟪(coneCoeff β e).A x (homG δ (smoothLinkPair ψ hψ) x), gradient ϑ x⟫_ℝ = 0 := by
  set v : LinkPair d := smoothLinkPair ψ hψ
  set F : 𝔼 → ℝ := fun x => P ((coordIso e).symm x)
  have hgradP : (fun x : 𝔼 => gradient F x) =ᵐ[volume] homG δ v := by
    have h1 : (fun x : 𝔼 => gradient F x) =ᵐ[volume]
        (fun x : 𝔼 => gradient (fun y : 𝔼 => ‖y‖ ^ δ * ψ (‖y‖⁻¹ • y)) x) := by
      filter_upwards [ae_ne_zero (d := d)] with x hx
      have hevn : F =ᶠ[𝓝 x] fun y : 𝔼 => ‖y‖ ^ δ * ψ (‖y‖⁻¹ • y) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
        exact hP_eq y hy
      have hfd := hevn.fderiv_eq (𝕜 := ℝ)
      simp only [gradient, hfd]
    exact h1.trans (gradient_homP_smooth_ae (d := d) hψ δ)
  intro ϑ hϑ
  obtain ⟨a, b, ha, hab, hsupp⟩ := exists_shell_of_isTestFn hϑ
  have hbpos : 0 < b := ha.trans hab
  set Ω : Set 𝔼 := Metric.ball (0 : 𝔼) b
  have hΩopen : IsOpen Ω := Metric.isOpen_ball
  have hΩbdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hPmem : MemLp F 2 (volume.restrict Ω) := hP.memLp e hΩopen hΩbdd
  have hGmem : MemLp (gradient F) 2 (volume.restrict Ω) := hP.memLp_gradient e hΩopen hΩbdd
  have hweak := hP.isWeakSolution e hΩopen hΩbdd
  have hsuppΩ : tsupport ϑ ⊆ Ω := by
    intro x hx
    have hx' := hsupp hx
    rw [Metric.mem_ball, dist_zero_right]
    exact hx'.2
  have hϑΩ : IsTestFn Ω ϑ := ⟨hϑ.contDiff, hϑ.hasCompactSupport, hsuppΩ⟩
  have hweakφ := hweak.2 ϑ hϑΩ
  rw [CoeffField.dirichletForm_graph] at hweakφ
  rw [inner_zero_left] at hweakφ
  have hpair_snd : ((classicalPair (μ := volume) hPmem hGmem).snd : 𝔼 → 𝔼) =ᵐ[volume.restrict Ω]
      gradient F := by
    rw [classicalPair_snd]
    exact hGmem.coeFn_toLp
  have hball : ∫ x in Ω, ⟪(coneCoeff β e).A x (homG δ v x), gradient ϑ x⟫_ℝ = 0 := by
    rw [← hweakφ]
    refine integral_congr_ae ?_
    filter_upwards [hpair_snd, ae_restrict_of_ae hgradP] with x hx1 hx2
    rw [hx1, hx2]
  have hout : ∀ x ∉ Ω, ⟪(coneCoeff β e).A x (homG δ v x), gradient ϑ x⟫_ℝ = 0 := by
    intro x hx
    have hx' : x ∉ tsupport ϑ := fun h => hx (hsuppΩ h)
    rw [gradient_eq_zero_of_notMem_tsupport hx', inner_zero_right]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  exact hball

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

open RealConeModel

lemma singleConeW_smul (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    singleConeW (t • x) = t • singleConeW x := by
  unfold singleConeW
  rw [map_smul]
  exact RealConeModel.cone_smul t _ ()

lemma norm_singleConeW_sphProj (x : EuclideanSpace ℝ (Fin 2)) :
    ‖singleConeW (sphProj x)‖ = 1 := by
  rw [norm_singleConeW]
  simp

lemma harmCos_singleCone_eq (b : ℝ) (hb : 0 < b) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    harmCosC b k (singleConeW x) =
      ‖x‖ ^ ((k : ℝ) / b) * (singleConeW (sphProj x) ^ k).re := by
  set r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hw : singleConeW x = r • singleConeW (sphProj x) := by
    conv_lhs => rw [← norm_smul_sphProj (x := x)]
    exact singleConeW_smul _ _
  rw [hw, harmCosC_smul b k hr]
  simp [harmCosC, norm_singleConeW_sphProj]

lemma harmSin_singleCone_eq (b : ℝ) (hb : 0 < b) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    harmSinC b k (singleConeW x) =
      ‖x‖ ^ ((k : ℝ) / b) * (singleConeW (sphProj x) ^ k).im := by
  set r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hw : singleConeW x = r • singleConeW (sphProj x) := by
    conv_lhs => rw [← norm_smul_sphProj (x := x)]
    exact singleConeW_smul _ _
  rw [hw, harmSinC_smul b k hr]
  simp [harmSinC, norm_singleConeW_sphProj]

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

open RealConeModel

/-- **Explicit link eigenfunctions on a single 2D cone: the cosine modes.**
For a 2D cone with angle parameter `b > 0` and `k ≥ 1` with `b ≤ k`, the function
`w ↦ cos(kθ) = Re(w^k)` on the unit circle is a link eigenfunction of the cone Laplacian
`coneCoeff β e` with eigenvalue `(k/b)^2`. -/
theorem linkEigen_singleCone_cos (b : ℝ) (hb : 0 < b) (k : ℕ) (hk : 0 < k) (hbk : b ≤ k) :
    IsLinkEigen
      (coneCoeff_isConical (κ := Unit) (ι := Empty)
        (fun _ : Unit => (⟨b, hb⟩ : ConeAngle)) singleConeEquiv)
      (((k : ℝ) / b) ^ 2)
      (smoothLinkPair (d := 2)
        (fun x : EuclideanSpace ℝ (Fin 2) => (singleConeW x ^ k).re)
        ((contDiff_psiCos k).of_le le_top)) := by
  set β : Unit → ConeAngle := fun _ => ⟨b, hb⟩
  set e : RealConeIndex Unit Empty ≃ Fin 2 := singleConeEquiv
  set ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => (singleConeW x ^ k).re
  have hψ : ContDiff ℝ 1 ψ := (contDiff_psiCos k).of_le le_top
  set v : LinkPair 2 := smoothLinkPair (d := 2) ψ hψ
  have hv : v ∈ linkW12 2 := smoothLinkPair_mem hψ
  have hP : IsClassicalHarmonic β (harmCosFn (ι := Empty) b k ()) := by
    -- `β ()` is definitionally `⟨b,hb⟩`; use the explicit statement
    have h := isClassicalHarmonic_harmCos (κ := Unit) (ι := Empty) (β := β) (k := k) (a := ()) hbk
    simpa [β] using h
  have hP_eq : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      harmCosFn (ι := Empty) b k () ((coordIso e).symm x) =
        ‖x‖ ^ ((k : ℝ) / b) * ψ (‖x‖⁻¹ • x) := by
    intro x hx
    have h := harmCos_singleCone_eq b hb k hx
    simpa [ψ, e, singleConeW, harmCosFn, sphProj_coe hx] using h
  have hharm := hharm_of_classical_homogeneous (d := 2) (P := harmCosFn (ι := Empty) b k ())
    hP e hψ hP_eq
  have hE := isLinkEigen_of_homogeneous_weakHarmonic (d := 2)
    (coneCoeff_isConical (κ := Unit) (ι := Empty) β e) hv hharm
  have hlam : ((k : ℝ) / b) * ((k : ℝ) / b + (2 : ℝ) - 2) = ((k : ℝ) / b) ^ 2 := by ring
  convert hE using 1
  exact hlam.symm

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

open RealConeModel

/-- **Explicit link eigenfunctions on a single 2D cone: the sine modes.**
For a 2D cone with angle parameter `b > 0` and `k ≥ 1` with `b ≤ k`, the function
`w ↦ sin(kθ) = Im(w^k)` on the unit circle is a link eigenfunction of the cone Laplacian
`coneCoeff β e` with eigenvalue `(k/b)^2`. -/
theorem linkEigen_singleCone_sin (b : ℝ) (hb : 0 < b) (k : ℕ) (hk : 0 < k) (hbk : b ≤ k) :
    IsLinkEigen
      (coneCoeff_isConical (κ := Unit) (ι := Empty)
        (fun _ : Unit => (⟨b, hb⟩ : ConeAngle)) singleConeEquiv)
      (((k : ℝ) / b) ^ 2)
      (smoothLinkPair (d := 2)
        (fun x : EuclideanSpace ℝ (Fin 2) => (singleConeW x ^ k).im)
        ((contDiff_psiSin k).of_le le_top)) := by
  set β : Unit → ConeAngle := fun _ => ⟨b, hb⟩
  set e : RealConeIndex Unit Empty ≃ Fin 2 := singleConeEquiv
  set ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => (singleConeW x ^ k).im
  have hψ : ContDiff ℝ 1 ψ := (contDiff_psiSin k).of_le le_top
  set v : LinkPair 2 := smoothLinkPair (d := 2) ψ hψ
  have hv : v ∈ linkW12 2 := smoothLinkPair_mem hψ
  have hP : IsClassicalHarmonic β (harmSinFn (ι := Empty) b k ()) := by
    have h := isClassicalHarmonic_harmSin (κ := Unit) (ι := Empty) (β := β) (k := k) (a := ()) hbk
    simpa [β] using h
  have hP_eq : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      harmSinFn (ι := Empty) b k () ((coordIso e).symm x) =
        ‖x‖ ^ ((k : ℝ) / b) * ψ (‖x‖⁻¹ • x) := by
    intro x hx
    have h := harmSin_singleCone_eq b hb k hx
    simpa [ψ, e, singleConeW, harmSinFn, sphProj_coe hx] using h
  have hharm := hharm_of_classical_homogeneous (d := 2) (P := harmSinFn (ι := Empty) b k ())
    hP e hψ hP_eq
  have hE := isLinkEigen_of_homogeneous_weakHarmonic (d := 2)
    (coneCoeff_isConical (κ := Unit) (ι := Empty) β e) hv hharm
  have hlam : ((k : ℝ) / b) * ((k : ℝ) / b + (2 : ℝ) - 2) = ((k : ℝ) / b) ^ 2 := by ring
  convert hE using 1
  exact hlam.symm

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

open RealConeModel

/-- **Euclidean-coordinate join modes.** For any product of cones with Euclidean factors, the
restriction to the link of a Euclidean coordinate `s_i` is a link eigenfunction with eigenvalue
`d - 1`. -/
theorem linkEigen_euclCoord {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (i : ι) :
    IsLinkEigen (coneCoeff_isConical β e) ((d : ℝ) - 1)
      (smoothLinkPair (d := d)
        (fun x : EuclideanSpace ℝ (Fin d) => ((coordIso e).symm x).eucl i)
        (((contDiff_eucl (κ := κ) (ι := ι) (n := ∞) i).comp
          (coordIso e).symm.contDiff).of_le (by decide))) := by
  set ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ((coordIso e).symm x).eucl i
  have hψtop : ContDiff ℝ ∞ ψ :=
    (contDiff_eucl (κ := κ) (ι := ι) (n := ∞) i).comp (coordIso e).symm.contDiff
  have hψ : ContDiff ℝ 1 ψ := hψtop.of_le (by decide)
  set v : LinkPair d := smoothLinkPair (d := d) ψ hψ
  have hv : v ∈ linkW12 d := smoothLinkPair_mem hψ
  have hP : IsClassicalHarmonic β (fun y : RealConeModel κ ι => y.eucl i) :=
    isClassicalHarmonic_eucl (κ := κ) (ι := ι) β i
  have hlin : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), ψ (t • x) = t * ψ x := by
    intro t x
    simp [ψ, map_smul]
  have hP_eq : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      (fun y : RealConeModel κ ι => y.eucl i) ((coordIso e).symm x) =
        ‖x‖ ^ (1 : ℝ) * ψ (‖x‖⁻¹ • x) := by
    intro x hx
    rw [hlin, Real.rpow_one]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp [hn]
    rfl
  have hharm := hharm_of_classical_homogeneous (d := d)
    (P := fun y : RealConeModel κ ι => y.eucl i) hP e hψ hP_eq
  have hE := isLinkEigen_of_homogeneous_weakHarmonic (d := d)
    (coneCoeff_isConical β e) hv hharm
  have hlam : (1 : ℝ) * (1 + (d : ℝ) - 2) = (d : ℝ) - 1 := by ring
  convert hE using 1
  exact hlam.symm

end ConicalKahler.Sobolev.LinkEigenExplicit

namespace ConicalKahler.Sobolev.LinkEigenExplicit

variable {d : ℕ} [NeZero d]
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- **Converse and forward direction together**: for `v ∈ W^{1,2}(link)`, being a link
eigenfunction with eigenvalue `δ(δ+d-2)` is equivalent to the homogeneous extension
`|x|^δ φ(x/|x|)` being weakly harmonic away from the vertex. -/
theorem isLinkEigen_iff_homogeneous_weakHarmonic
    {c : CoeffField 𝔼 volume} (hc : c.IsConical)
    {δ : ℝ} {v : LinkPair d} (hv : v ∈ linkW12 d) :
    IsLinkEigen hc (δ * (δ + (d : ℝ) - 2)) v ↔
      ∀ ϑ : 𝔼 → ℝ, IsTestFn ({0} : Set 𝔼)ᶜ ϑ →
        ∫ x, ⟪c.A x (homG δ v x), gradient ϑ x⟫_ℝ = 0 := by
  constructor
  · intro hE ϑ hϑ
    exact homogeneous_harmonic hc hE rfl hϑ
  · intro hh
    exact isLinkEigen_of_homogeneous_weakHarmonic hc hv hh

end ConicalKahler.Sobolev.LinkEigenExplicit
