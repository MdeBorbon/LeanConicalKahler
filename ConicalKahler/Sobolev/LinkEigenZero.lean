module

public import ConicalKahler.Sobolev.Completeness

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.LinkEigenZero

open ConicalKahler.Sobolev

variable {d : ℕ} [NeZero d]

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem modeProd_zero_apply {κ ι : Type} [Fintype κ] [Fintype ι]
    (β : κ → ConeAngle) (ε : κ → Bool) (y : RealConeModel κ ι) :
    modeProd β 0 ε y = ∏ a, (if ε a then (1 : ℝ) else 0) := by
  rw [modeProd]
  refine Finset.prod_congr rfl fun a _ => ?_
  cases hε : ε a <;> simp [modeFn, harmCosC, harmSinC]

theorem linkPoly_zero_const {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (ε : κ → Bool) (c : ℝ) :
    linkPoly β e 0 ε (MvPolynomial.C c) =
      ContinuousMap.const (Sph d) (c * ∏ a, (if ε a then (1 : ℝ) else 0)) := by
  ext w
  rw [linkPoly_apply, ContinuousMap.const_apply]
  simp only [conePoly, MvPolynomial.eval_C, modeProd_zero_apply]
  ring

/-- The a.e. constant functions in `L²(S)` form a submodule. -/
def constSubmodule (d : ℕ) [NeZero d] : Submodule ℝ (Lp ℝ 2 (sphMeasure d)) where
  carrier := {x | ∃ r : ℝ, x =ᵐ[sphMeasure d] fun _ => r}
  zero_mem' := ⟨0, by
    have h := Lp.coeFn_zero (E := ℝ) (p := 2) (μ := sphMeasure d)
    filter_upwards [h] with w hw
    rw [hw]
    rfl⟩
  add_mem' := by
    rintro x y ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r + s, ?_⟩
    filter_upwards [hr, hs, Lp.coeFn_add x y] with w hw1 hw2 hw3
    rw [hw3, Pi.add_apply, hw1, hw2]
  smul_mem' := by
    rintro c x ⟨r, hr⟩
    refine ⟨c * r, ?_⟩
    filter_upwards [hr, Lp.coeFn_smul c x] with w hw1 hw2
    rw [hw2, Pi.smul_apply, hw1]
    simp

/-- **Multiplicity one of the link eigenvalue `0`** (paper, Lemma 3.1, `PAPER_REVIEW.md` S6):
for a product of cones with angles `β_a ≤ 1`, every link eigenfunction with eigenvalue `0` is a.e.
constant on the link (and its tangential gradient vanishes).

The proof uses the completeness of homogeneous harmonic functions (Milestone 13): the
`0`-homogeneous weakly harmonic extension of a `λ = 0` eigenfunction is homogeneous of degree `0`,
hence lies in the span of the degree-`0` harmonic cone polynomials, which are constants. -/
theorem cone_linkEigen_zero_ae_eq_const {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d) {v : LinkPair d}
    (hE : IsLinkEigen (coneCoeff_isConical β e) 0 v) :
    v.snd = 0 ∧ ∃ r : ℝ, v.fst =ᵐ[sphMeasure d] fun _ => r := by
  set hc := coneCoeff_isConical β e
  -- the tangential gradient of a `λ = 0` eigenfunction vanishes
  have hsnd : v.snd = 0 := hE.snd_eq_zero
  refine ⟨hsnd, ?_⟩
  -- the `0`-homogeneous extension is weakly harmonic on `B_1`
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
  have hP : MemLp (homP 0 v) 2 (volume.restrict (ball (0 : 𝔼) 1)) :=
    memLp_homFun_ball 0 (Lp.memLp v.fst) 1 (by simpa using hdpos)
  have hG : MemLp (homG 0 v) 2 (volume.restrict (ball (0 : 𝔼) 1)) := by
    have hzero : (v.snd : Sph d → 𝔼) =ᵐ[sphMeasure d] 0 := by
      rw [hsnd]
      exact Lp.coeFn_zero (E := 𝔼) (p := 2) (μ := sphMeasure d)
    have hprof : (fun w : Sph d => homGradProfile 0 v w) =ᵐ[sphMeasure d] 0 := by
      filter_upwards [hzero] with w hw
      simp [homGradProfile, hw]
    have haev : (fun x : 𝔼 => (fun w : Sph d => homGradProfile 0 v w) (sphProj x))
        =ᵐ[volume] 0 := ae_of_ae_sphere hprof
    have hGzero : homG 0 v =ᵐ[volume.restrict (ball (0 : 𝔼) 1)] 0 := by
      filter_upwards [ae_restrict_of_ae haev] with x hx
      simp [homG, homFun, hx]
    exact (MemLp.zero (μ := volume.restrict (ball (0 : 𝔼) 1))).ae_eq hGzero.symm
  have hu : (coneCoeff β e).IsWeakSolution 0 (homPair 0 v 1 hP hG) :=
    homPair_isWeakSolution (hd := hd) (hc := hc) (hE := hE) (hlam := by norm_num)
      (hP := hP) (hG := hG)
  have hφ : ((homPair 0 v 1 hP hG).fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      homFun 0 fun w => v.fst w := hP.coeFn_toLp
  have hmem : v.fst ∈ Submodule.span ℝ (harmConeLink β e 0) :=
    cone_link_mem_span hd β hβ e hu (le_refl (0 : ℝ)) hφ
  -- every element of `harmConeLink β e 0` is an a.e. constant
  have hspan : Submodule.span ℝ (harmConeLink β e 0) ≤ constSubmodule d := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨k, ε, h, m, hL, hh, hdeg, rfl⟩
    have hdeg0 : modeDeg β k = 0 := by
      have h1 := modeDeg_nonneg β k
      have h2 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hk0 : k = 0 := by
      funext a
      rw [modeDeg, Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => div_nonneg (Nat.cast_nonneg _) (β a).pos.le)] at hdeg0
      have ha := hdeg0 a (Finset.mem_univ a)
      have hb : (β a).beta ≠ 0 := (β a).pos.ne'
      have hka : ((k a : ℝ)) = 0 := by
        have h2 := congrArg (fun t : ℝ => t * (β a).beta) ha
        rw [div_mul_cancel₀ _ hb, zero_mul] at h2
        exact h2
      exact_mod_cast hka
    have hm0 : m = 0 := by
      have h1 := modeDeg_nonneg β k
      have h2 : (m : ℝ) = 0 := by linarith
      exact_mod_cast h2
    subst hk0
    subst hm0
    have hC : h = MvPolynomial.C (h.coeff 0) := eq_C_of_isWeightedHomogeneous_zero hh
    rw [hC, linkPoly_zero_const β e ε (h.coeff 0)]
    refine ⟨h.coeff 0 * ∏ a, (if ε a then (1 : ℝ) else 0), ?_⟩
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := sphMeasure d) (𝕜 := ℝ)
      (ContinuousMap.const (Sph d) (h.coeff 0 * ∏ a, (if ε a then (1 : ℝ) else 0)))]
      with w hw
    rw [hw, ContinuousMap.const_apply]
  obtain ⟨r, hr⟩ := hspan hmem
  exact ⟨r, hr⟩

/-- **Multiplicity one of the link eigenvalue `0`**: every link eigenfunction of the cone
Laplacian with eigenvalue `0` is a scalar multiple of the constant link pair `(1, 0)`. -/
theorem cone_linkEigen_zero_eq_smul_const {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d) {v : LinkPair d}
    (hE : IsLinkEigen (coneCoeff_isConical β e) 0 v) :
    ∃ r : ℝ, v = r • WithLp.toLp 2
      ((ContinuousMap.toLp 2 (sphMeasure d) ℝ (ContinuousMap.const (Sph d) (1 : ℝ)) :
          Lp ℝ 2 (sphMeasure d)),
       (0 : Lp 𝔼 2 (sphMeasure d))) := by
  obtain ⟨hsnd, r, hr⟩ := cone_linkEigen_zero_ae_eq_const hd β hβ e hE
  refine ⟨r, ?_⟩
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_smul]
  apply Prod.ext
  · show (v.fst : Lp ℝ 2 (sphMeasure d)) =
      r • (ContinuousMap.toLp 2 (sphMeasure d) ℝ (ContinuousMap.const (Sph d) (1 : ℝ)) :
        Lp ℝ 2 (sphMeasure d))
    apply Lp.ext
    filter_upwards [hr, Lp.coeFn_smul r
        (ContinuousMap.toLp 2 (sphMeasure d) ℝ (ContinuousMap.const (Sph d) (1 : ℝ)) :
          Lp ℝ 2 (sphMeasure d)),
      ContinuousMap.coeFn_toLp (p := 2) (μ := sphMeasure d) (𝕜 := ℝ)
        (ContinuousMap.const (Sph d) (1 : ℝ))] with w hw1 hw2 hw3
    rw [hw1, hw2, Pi.smul_apply, hw3, ContinuousMap.const_apply, smul_eq_mul, mul_one]
  · show (v.snd : Lp 𝔼 2 (sphMeasure d)) = r • (0 : Lp 𝔼 2 (sphMeasure d))
    rw [hsnd, smul_zero]

/-- **Multiplicity one of the link eigenvalue `0` for every conical coefficient field**:
if `c` is conical on `ℝ^d` (`d ≥ 2`) and `v` is a link eigenfunction with eigenvalue `0`, then
its tangential gradient vanishes and its function component is `σ`-a.e. constant.

This is the general form of `cone_linkEigen_zero_ae_eq_const`: the conclusion only uses the
definition of `linkW12`, so it is transported from the cone-coefficient case `coneCoeff`, where it
follows from the completeness of homogeneous harmonic functions. -/
theorem linkEigen_zero_ae_eq_const (hd : 2 ≤ d)
    {c : CoeffField (EuclideanSpace ℝ (Fin d)) volume}
    (hc : c.IsConical) {v : LinkPair d} (hv : IsLinkEigen hc 0 v) :
    v.snd = 0 ∧ ∃ r : ℝ, v.fst =ᵐ[sphMeasure d] fun _ => r := by
  have hsnd : v.snd = 0 := hv.snd_eq_zero
  have : IsEmpty (Fin 2 × Fin 0) := ⟨fun x => x.2.elim0⟩
  let e : RealConeIndex (Fin 0) (Fin d) ≃ Fin d := Equiv.emptySum (Fin 2 × Fin 0) (Fin d)
  let β : Fin 0 → ConeAngle := fun a => a.elim0
  have hβ : ∀ a : Fin 0, (β a).beta ≤ 1 := fun a => a.elim0
  have hcone : IsLinkEigen (coneCoeff_isConical β e) 0 v := by
    refine ⟨hv.1, fun w hw => ?_⟩
    rw [hsnd]
    simp
  exact cone_linkEigen_zero_ae_eq_const hd β hβ e hcone

/-- **Multiplicity one, general conical case**: every link eigenfunction of a conical coefficient
field with eigenvalue `0` is a scalar multiple of the constant link pair `(1, 0)`. -/
theorem linkEigen_zero_eq_smul_const (hd : 2 ≤ d)
    {c : CoeffField (EuclideanSpace ℝ (Fin d)) volume}
    (hc : c.IsConical) {v : LinkPair d} (hv : IsLinkEigen hc 0 v) :
    ∃ r : ℝ, v = r • WithLp.toLp 2
      ((ContinuousMap.toLp 2 (sphMeasure d) ℝ (ContinuousMap.const (Sph d) (1 : ℝ)) :
          Lp ℝ 2 (sphMeasure d)),
       (0 : Lp 𝔼 2 (sphMeasure d))) := by
  obtain ⟨hsnd, r, hr⟩ := linkEigen_zero_ae_eq_const hd hc hv
  refine ⟨r, ?_⟩
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_smul]
  apply Prod.ext
  · show (v.fst : Lp ℝ 2 (sphMeasure d)) =
      r • (ContinuousMap.toLp 2 (sphMeasure d) ℝ (ContinuousMap.const (Sph d) (1 : ℝ)) :
        Lp ℝ 2 (sphMeasure d))
    apply Lp.ext
    filter_upwards [hr, Lp.coeFn_smul r
        (ContinuousMap.toLp 2 (sphMeasure d) ℝ (ContinuousMap.const (Sph d) (1 : ℝ)) :
          Lp ℝ 2 (sphMeasure d)),
      ContinuousMap.coeFn_toLp (p := 2) (μ := sphMeasure d) (𝕜 := ℝ)
        (ContinuousMap.const (Sph d) (1 : ℝ))] with w hw1 hw2 hw3
    rw [hw1, hw2, Pi.smul_apply, hw3, ContinuousMap.const_apply, smul_eq_mul, mul_one]
  · show (v.snd : Lp 𝔼 2 (sphMeasure d)) = r • (0 : Lp 𝔼 2 (sphMeasure d))
    rw [hsnd, smul_zero]

/-- The space of first components of link eigenfunctions of the conical coefficient field `c`
with eigenvalue `0`, as a submodule of `L²(S)`. -/
def linkZeroSpace {c : CoeffField (EuclideanSpace ℝ (Fin d)) volume} (hc : c.IsConical) :
    Submodule ℝ (Lp ℝ 2 (sphMeasure d)) where
  carrier := {f | ∃ v : LinkPair d, IsLinkEigen hc 0 v ∧ v.fst = f}
  zero_mem' := by
    refine ⟨0, ⟨(linkW12 d).zero_mem, fun w hw => ?_⟩, rfl⟩
    simp
  add_mem' := by
    rintro f g ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    refine ⟨v + w, ⟨(linkW12 d).add_mem hv.1 hw.1, fun z hz => ?_⟩, rfl⟩
    rw [WithLp.add_snd, WithLp.add_fst, map_add, inner_add_left, hv.2 z hz, hw.2 z hz]
    simp
  smul_mem' := by
    rintro r f ⟨v, hv, rfl⟩
    refine ⟨r • v, ⟨(linkW12 d).smul_mem r hv.1, fun z hz => ?_⟩, rfl⟩
    rw [WithLp.smul_snd, map_smul, real_inner_smul_left, hv.2 z hz, WithLp.smul_fst,
      real_inner_smul_left]
    ring

/-- **The link eigenvalue `0` has multiplicity one:** the first components of the link
eigenfunctions with eigenvalue `0` form the one-dimensional space spanned by the constant
function `1`. -/
theorem linkZeroSpace_eq_span_one (hd : 2 ≤ d)
    {c : CoeffField (EuclideanSpace ℝ (Fin d)) volume} (hc : c.IsConical) :
    linkZeroSpace hc = Submodule.span ℝ
      {(ContinuousMap.toLp 2 (sphMeasure d) ℝ (ContinuousMap.const (Sph d) (1 : ℝ)) :
        Lp ℝ 2 (sphMeasure d))} := by
  refine le_antisymm ?_ ?_
  · rintro f ⟨v, hv, rfl⟩
    obtain ⟨_, r, hr⟩ := linkEigen_zero_ae_eq_const hd hc hv
    have hfeq : v.fst = r • (ContinuousMap.toLp 2 (sphMeasure d) ℝ
        (ContinuousMap.const (Sph d) (1 : ℝ)) : Lp ℝ 2 (sphMeasure d)) := by
      apply Lp.ext
      filter_upwards [hr, Lp.coeFn_smul r
          (ContinuousMap.toLp 2 (sphMeasure d) ℝ (ContinuousMap.const (Sph d) (1 : ℝ)) :
            Lp ℝ 2 (sphMeasure d)),
        ContinuousMap.coeFn_toLp (p := 2) (μ := sphMeasure d) (𝕜 := ℝ)
          (ContinuousMap.const (Sph d) (1 : ℝ))] with w hw1 hw2 hw3
      rw [hw1, hw2, Pi.smul_apply, hw3, ContinuousMap.const_apply, smul_eq_mul, mul_one]
    rw [hfeq]
    exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  · refine Submodule.span_le.mpr ?_
    rintro f rfl
    refine ⟨smoothLinkPair (fun _ : 𝔼 => (1 : ℝ)) contDiff_const, linkEigen_const hc, ?_⟩
    rw [smoothLinkPair_fst]
    congr 1

end ConicalKahler.Sobolev.LinkEigenZero
