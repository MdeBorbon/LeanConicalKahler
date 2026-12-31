module

public import ConicalKahler.Sobolev.Completeness
public import ConicalKahler.Sobolev.LinkEigenExplicit

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory Filter Topology InnerProductSpace Set MvPolynomial
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.SingleConeSpectrum

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)

/-- The angle function of the single 2D cone with parameter `b`. -/
abbrev singleConeAngle (b : ℝ) (hb : 0 < b) : Unit → ConeAngle := fun _ => ⟨b, hb⟩

/-- The explicit cosine link pair on the single 2D cone: `w ↦ cos(k θ)`. -/
def singleConeCosPair (k : ℕ) : LinkPair 2 :=
  smoothLinkPair (d := 2)
    (fun x : 𝔼₂ => (singleConeW x ^ k).re)
    ((contDiff_psiCos k).of_le le_top)

/-- The explicit sine link pair on the single 2D cone: `w ↦ sin(k θ)`. -/
def singleConeSinPair (k : ℕ) : LinkPair 2 :=
  smoothLinkPair (d := 2)
    (fun x : 𝔼₂ => (singleConeW x ^ k).im)
    ((contDiff_psiSin k).of_le le_top)

/-- First component of the explicit cosine mode. -/
def singleConeCosLp (k : ℕ) : Lp ℝ 2 (sphMeasure 2) := (singleConeCosPair k).fst

/-- First component of the explicit sine mode. -/
def singleConeSinLp (k : ℕ) : Lp ℝ 2 (sphMeasure 2) := (singleConeSinPair k).fst

/-- The continuous sphere function `w ↦ Re(w^k)`. -/
def singleConeCosCm (k : ℕ) : C(Sph 2, ℝ) :=
  let hψ : ContDiff ℝ 1 (fun x : 𝔼₂ => (singleConeW x ^ k).re) :=
    (contDiff_psiCos (n := ⊤) k).of_le le_top
  sphRestrict (fun x : 𝔼₂ => (singleConeW x ^ k).re) hψ.continuous

/-- The continuous sphere function `w ↦ Im(w^k)`. -/
def singleConeSinCm (k : ℕ) : C(Sph 2, ℝ) :=
  let hψ : ContDiff ℝ 1 (fun x : 𝔼₂ => (singleConeW x ^ k).im) :=
    (contDiff_psiSin (n := ⊤) k).of_le le_top
  sphRestrict (fun x : 𝔼₂ => (singleConeW x ^ k).im) hψ.continuous

/-- The explicit single-cone angular family (cosine and sine modes, all `k ≥ 0`). -/
def singleConeExplicitSet : Set (Lp ℝ 2 (sphMeasure 2)) :=
  Set.range singleConeCosLp ∪ Set.range singleConeSinLp

/-- **Distinct link eigenvalues give orthogonal first components.** -/
theorem isLinkEigen_inner_eq_zero_of_ne {d : ℕ} [NeZero d]
    {c : CoeffField (EuclideanSpace ℝ (Fin d)) volume} (hc : c.IsConical)
    {lam mu : ℝ} {v w : LinkPair d}
    (hv : IsLinkEigen hc lam v) (hw : IsLinkEigen hc mu w) (hne : lam ≠ mu) :
    ⟪v.fst, w.fst⟫_ℝ = 0 := by
  have h1 : lam * ⟪v.fst, w.fst⟫_ℝ =
      ⟪CoeffField.sphMulOp hc v.snd, w.snd⟫_ℝ := (hv.2 w hw.1).symm
  have h2 : mu * ⟪w.fst, v.fst⟫_ℝ =
      ⟪CoeffField.sphMulOp hc w.snd, v.snd⟫_ℝ := (hw.2 v hv.1).symm
  have h3 : ⟪CoeffField.sphMulOp hc v.snd, w.snd⟫_ℝ =
      ⟪CoeffField.sphMulOp hc w.snd, v.snd⟫_ℝ :=
    CoeffField.inner_sphMulOp_comm hc v.snd w.snd
  have h2' : mu * ⟪v.fst, w.fst⟫_ℝ =
      ⟪CoeffField.sphMulOp hc w.snd, v.snd⟫_ℝ := by
    rw [← h2, real_inner_comm]
  have hzero : (lam - mu) * ⟪v.fst, w.fst⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- Coordinate formula for `singleConeW` on `ℝ²`. -/
lemma singleConeW_eq_complex (x : 𝔼₂) : singleConeW x = ⟨x 0, x 1⟩ := by
  have hsymm0 : singleConeEquiv.symm (0 : Fin 2) = Sum.inl (0, ()) := rfl
  have hsymm1 : singleConeEquiv.symm (1 : Fin 2) = Sum.inl (1, ()) := rfl
  have h0 : ((coordIso singleConeEquiv).symm x) (Sum.inl (0, ())) = x 0 := by
    rw [← hsymm0, ← coordIso_apply singleConeEquiv ((coordIso singleConeEquiv).symm x) 0]
    rw [LinearIsometryEquiv.apply_symm_apply]
  have h1 : ((coordIso singleConeEquiv).symm x) (Sum.inl (1, ())) = x 1 := by
    rw [← hsymm1, ← coordIso_apply singleConeEquiv ((coordIso singleConeEquiv).symm x) 1]
    rw [LinearIsometryEquiv.apply_symm_apply]
  apply Complex.ext
  · simpa [singleConeW, RealConeModel.cone] using h0
  · simpa [singleConeW, RealConeModel.cone] using h1

end ConicalKahler.Sobolev.SingleConeSpectrum

namespace ConicalKahler.Sobolev.SingleConeSpectrum

local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

/-- The explicit cosine modes are link eigenfunctions of the single cone with eigenvalue
`(k / b)²` for `k ≥ 1` (assuming `0 < b ≤ 1`). -/
theorem isLinkEigen_singleCone_cos (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) (k : ℕ) (hk : 0 < k) :
    IsLinkEigen (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv)
      (((k : ℝ) / b) ^ 2) (singleConeCosPair k) := by
  have hk1 : (1 : ℝ) ≤ k := by
    rw [← Nat.cast_one]
    exact_mod_cast Nat.succ_le_of_lt hk
  have hbk : b ≤ (k : ℝ) := hb1.trans hk1
  simpa [singleConeCosPair, singleConeAngle] using
    (linkEigen_singleCone_cos b hb k hk hbk)

/-- The explicit sine modes are link eigenfunctions of the single cone with eigenvalue
`(k / b)²` for `k ≥ 1` (assuming `0 < b ≤ 1`). -/
theorem isLinkEigen_singleCone_sin (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) (k : ℕ) (hk : 0 < k) :
    IsLinkEigen (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv)
      (((k : ℝ) / b) ^ 2) (singleConeSinPair k) := by
  have hk1 : (1 : ℝ) ≤ k := by
    rw [← Nat.cast_one]
    exact_mod_cast Nat.succ_le_of_lt hk
  have hbk : b ≤ (k : ℝ) := hb1.trans hk1
  simpa [singleConeSinPair, singleConeAngle] using
    (linkEigen_singleCone_sin b hb k hk hbk)

lemma singleConeW_pow_zero (x : 𝔼₂) : singleConeW x ^ 0 = (1 : ℂ) := by simp

/-- The second component of the `k = 0` cosine pair vanishes. -/
lemma singleConeCosPair_zero_snd : (singleConeCosPair 0).snd = 0 := by
  have hgrad : ∀ w : Sph 2,
      tangGrad (fun x : 𝔼₂ => (singleConeW x ^ (0 : ℕ)).re) (w : 𝔼₂) = 0 := by
    intro w
    have h : (fun x : 𝔼₂ => (singleConeW x ^ (0 : ℕ)).re) = fun _ : 𝔼₂ => (1 : ℝ) := by
      funext x
      simp
    have hg : gradient (fun _ : 𝔼₂ => (1 : ℝ)) (w : 𝔼₂) = 0 := by
      simp
    rw [h]
    simp [tangGrad, hg]
  have hcm : sphRestrict
      (tangGrad (fun x : 𝔼₂ => (singleConeW x ^ (0 : ℕ)).re))
      (continuous_tangGrad ((contDiff_psiCos 0).of_le le_top)) = 0 := by
    apply ContinuousMap.ext
    intro w
    exact hgrad w
  simp only [singleConeCosPair, smoothLinkPair_snd, hcm, map_zero]

/-- The constant mode `k = 0` is a link eigenfunction with eigenvalue `0`. -/
theorem isLinkEigen_singleCone_cos_zero (b : ℝ) (hb : 0 < b) :
    IsLinkEigen (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv) 0
      (singleConeCosPair 0) := by
  refine ⟨smoothLinkPair_mem ((contDiff_psiCos 0).of_le le_top), fun w hw => ?_⟩
  rw [singleConeCosPair_zero_snd, map_zero, inner_zero_left, zero_mul]

lemma singleConeSinLp_zero_eq_zero : singleConeSinLp 0 = 0 := by
  have hψsin : ContDiff ℝ 1 (fun x : 𝔼₂ => (singleConeW x ^ (0 : ℕ)).im) :=
    (contDiff_psiSin (n := ∞) 0).of_le (by decide)
  have hcm : sphRestrict
      (fun x : 𝔼₂ => (singleConeW x ^ (0 : ℕ)).im)
      hψsin.continuous = 0 := by
    apply ContinuousMap.ext
    intro w
    simp [sphRestrict]
  simp only [singleConeSinLp, singleConeSinPair, smoothLinkPair_fst, hcm, map_zero]

end ConicalKahler.Sobolev.SingleConeSpectrum

namespace ConicalKahler.Sobolev.SingleConeSpectrum

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

/-- The weighted degree of an exponent in one cone variable. -/
lemma weight_polyWt_singleCone (d : Unit ⊕ Empty →₀ ℕ) :
    Finsupp.weight (polyWt (κ := Unit) (ι := Empty)) d = 2 * d (Sum.inl ()) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type]
  simp [polyWt, mul_comm]

lemma singleCone_finsupp_eq_single (d : Unit ⊕ Empty →₀ ℕ) :
    d = Finsupp.single (Sum.inl ()) (d (Sum.inl ())) := by
  ext y
  rcases y with u | e
  · cases u
    simp
  · exact e.elim

/-- **One-variable harmonic cone polynomials are constant.** On a single 2D cone with
`q > 0`, a weighted homogeneous polynomial factor `h` satisfying `formalLap q h = 0` is
constant. -/
lemma singleCone_harmonic_weightedHomogeneous_eq_C
    {q : Unit → ℝ} (hq : 0 < q ())
    {h : MvPolynomial (Unit ⊕ Empty) ℝ} {m : ℕ}
    (hh : IsWeightedHomogeneous (polyWt (κ := Unit) (ι := Empty)) h m)
    (hL : formalLap q h = 0) :
    ∃ c : ℝ, h = MvPolynomial.C c := by
  classical
  by_cases h0 : h = 0
  · exact ⟨0, by simp [h0]⟩
  obtain ⟨d, hd⟩ := MvPolynomial.exists_coeff_ne_zero h0
  have hw := hh hd
  rw [weight_polyWt_singleCone] at hw
  have huniq : ∀ d₁, Finsupp.weight (polyWt (κ := Unit) (ι := Empty)) d₁ = m → d₁ = d := by
    intro d₁ hd₁
    rw [weight_polyWt_singleCone] at hd₁
    rw [singleCone_finsupp_eq_single d₁, singleCone_finsupp_eq_single d]
    congr 1
    omega
  have hmono : h = MvPolynomial.monomial d (h.coeff d) :=
    IsWeightedHomogeneous.eq_monomial_of_unique_weight hh huniq
  set c := h.coeff d
  have hX : h = MvPolynomial.C c *
      (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Empty) ℝ) ^ (d (Sum.inl ())) := by
    rw [hmono, singleCone_finsupp_eq_single d, MvPolynomial.C_mul_X_pow_eq_monomial]
    simp
  by_cases hdv : d (Sum.inl ()) = 0
  · refine ⟨c, ?_⟩
    rw [hX, hdv]
    simp
  · obtain ⟨n', hn'⟩ : ∃ n' : ℕ, d (Sum.inl ()) = n' + 1 :=
      Nat.exists_eq_succ_of_ne_zero hdv
    have hrho : rhoSq (κ := Unit) (ι := Empty) = X (Sum.inl ()) := by simp [rhoSq]
    have hhX : h = MvPolynomial.C c * (rhoSq (κ := Unit) (ι := Empty)) ^ (n' + 1) := by
      rw [hX, hn', hrho]
    have hC_harm : formalLap q (MvPolynomial.C c : MvPolynomial (Unit ⊕ Empty) ℝ) = 0 := by
      simp [formalLap_apply]
    have hform := formalLap_rhoSq_pow_mul (κ := Unit) (ι := Empty) q
      (h := (MvPolynomial.C c : MvPolynomial (Unit ⊕ Empty) ℝ)) (m := 0)
      hC_harm (isWeightedHomogeneous_C _ _) n'
    have hL' : formalLap q ((rhoSq (κ := Unit) (ι := Empty)) ^ (n' + 1) * MvPolynomial.C c) = 0 := by
      rw [mul_comm, ← hhX, hL]
    rw [hL'] at hform
    have hfisch : 0 < fischerConst Empty q := by
      unfold fischerConst
      simp only [Fintype.sum_unique, Fintype.card_empty, Nat.cast_zero, mul_zero, add_zero]
      exact mul_pos (by norm_num) hq
    have hcoeff_ne : (((n' : ℝ) + 1) * (4 * (0 : ℕ) + fischerConst Empty q + 4 * (n' : ℝ))) ≠ 0 := by
      have hpos : 0 < ((n' : ℝ) + 1) * (4 * (0 : ℕ) + fischerConst Empty q + 4 * (n' : ℝ)) := by
        positivity
      exact ne_of_gt hpos
    have hCne : (MvPolynomial.C (((n' : ℝ) + 1) * (4 * (0 : ℕ) + fischerConst Empty q + 4 * (n' : ℝ))) :
        MvPolynomial (Unit ⊕ Empty) ℝ) ≠ 0 :=
      MvPolynomial.C_ne_zero.mpr hcoeff_ne
    have hprod0 : (rhoSq (κ := Unit) (ι := Empty)) ^ n' * MvPolynomial.C c = 0 := by
      exact (mul_eq_zero.mp hform.symm).resolve_left hCne
    have hC0 : (MvPolynomial.C c : MvPolynomial (Unit ⊕ Empty) ℝ) = 0 := by
      have hrho_ne : (rhoSq (κ := Unit) (ι := Empty)) ^ n' ≠ 0 := by
        have hr : rhoSq (κ := Unit) (ι := Empty) ≠ 0 := by
          rw [hrho]
          exact MvPolynomial.X_ne_zero _
        exact pow_ne_zero _ hr
      exact (mul_eq_zero.mp hprod0).resolve_left hrho_ne
    have hc0 : c = 0 := MvPolynomial.C_eq_zero.mp hC0
    refine ⟨0, ?_⟩
    rw [hhX, hc0]
    simp

end ConicalKahler.Sobolev.SingleConeSpectrum

namespace ConicalKahler.Sobolev.SingleConeSpectrum

local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

/-- The restriction to the link of a constant cone polynomial on a single cone is the
corresponding explicit cosine/sine mode. -/
lemma linkPoly_singleCone_const_apply (b : ℝ) (hb : 0 < b) (k : ℕ) (ε : Bool) (c : ℝ)
    (w : Sph 2) :
    linkPoly (singleConeAngle b hb) singleConeEquiv (fun _ : Unit => k) (fun _ : Unit => ε)
      (MvPolynomial.C c) w =
      c * (if ε then (singleConeW (w : 𝔼₂) ^ k).re else (singleConeW (w : 𝔼₂) ^ k).im) := by
  have hbase : singleConeW (w : 𝔼₂) =
      ((coordIso singleConeEquiv).symm (w : 𝔼₂)).cone () := rfl
  have hnorm : ‖singleConeW (w : 𝔼₂)‖ = 1 := by
    rw [norm_singleConeW]
    exact norm_eq_of_mem_sphere w
  have hnorm' : ‖((coordIso singleConeEquiv).symm (w : 𝔼₂)).cone ()‖ = 1 := by
    rw [← hbase]
    exact hnorm
  cases ε <;>
    simp [linkPoly_apply, conePoly, modeProd, modeFn, singleConeAngle, hbase, harmCosC, harmSinC,
      hnorm, hnorm'] <;> ring

end ConicalKahler.Sobolev.SingleConeSpectrum

namespace ConicalKahler.Sobolev.SingleConeSpectrum

local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

lemma singleConeCosLp_eq_toLp (k : ℕ) :
    singleConeCosLp k = ContinuousMap.toLp 2 (sphMeasure 2) ℝ (singleConeCosCm k) := rfl

lemma singleConeSinLp_eq_toLp (k : ℕ) :
    singleConeSinLp k = ContinuousMap.toLp 2 (sphMeasure 2) ℝ (singleConeSinCm k) := rfl

/-- Constant cone polynomials on a single cone give exactly the explicit modes, as `L²` link
functions. -/
lemma toLp_linkPoly_singleCone_const (b : ℝ) (hb : 0 < b) (k : ℕ) (ε : Bool) (c : ℝ) :
    (ContinuousMap.toLp 2 (sphMeasure 2) ℝ
      (linkPoly (singleConeAngle b hb) singleConeEquiv (fun _ : Unit => k) (fun _ : Unit => ε)
        (MvPolynomial.C c))) =
      c • (if ε then singleConeCosLp k else singleConeSinLp k) := by
  have hcm : linkPoly (singleConeAngle b hb) singleConeEquiv (fun _ : Unit => k)
        (fun _ : Unit => ε) (MvPolynomial.C c) =
      c • (if ε then singleConeCosCm k else singleConeSinCm k) := by
    apply ContinuousMap.ext
    intro w
    rw [linkPoly_singleCone_const_apply]
    cases ε <;> simp [singleConeCosCm, singleConeSinCm, sphRestrict, smul_eq_mul]
  rw [hcm, map_smul]
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [singleConeSinLp_eq_toLp]
  · simp only [↓reduceIte]
    rw [singleConeCosLp_eq_toLp]

end ConicalKahler.Sobolev.SingleConeSpectrum

namespace ConicalKahler.Sobolev.SingleConeSpectrum

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

/-- Every harmonic cone polynomial on the single cone has constant polynomial factor, hence its
link restriction is an explicit cosine/sine mode. -/
theorem harmConeLink_singleCone_subset_span (b : ℝ) (hb : 0 < b) (D : ℝ) :
    harmConeLink (singleConeAngle b hb) singleConeEquiv D ⊆
      (Submodule.span ℝ singleConeExplicitSet : Set (Lp ℝ 2 (sphMeasure 2))) := by
  rintro x ⟨k, ε, h, m, hL, hh, hD, hx⟩
  have hq : 0 < modeQ (singleConeAngle b hb) k () := by
    unfold modeQ
    have hkb : 0 ≤ (k () : ℝ) / b := div_nonneg (Nat.cast_nonneg _) hb.le
    linarith
  obtain ⟨c, hc⟩ := singleCone_harmonic_weightedHomogeneous_eq_C (q := modeQ (singleConeAngle b hb) k)
    hq hh hL
  have hk : (fun _ : Unit => k ()) = k := by funext u; cases u; rfl
  have hε : (fun _ : Unit => ε ()) = ε := by funext u; cases u; rfl
  rw [hx, hc, ← hk, ← hε, toLp_linkPoly_singleCone_const]
  by_cases he : ε () = true
  · simp only [he, ite_true]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Or.inl ⟨k (), rfl⟩))
  · have hfalse : ε () = false := Bool.eq_false_iff.mpr he
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Or.inr ⟨k (), rfl⟩))

/-- **Completeness of the explicit angular family on the single 2D cone**: the cosine and sine
modes `cos(kθ), sin(kθ)` (`k ≥ 0`) have dense span in `L²(S¹)`. -/
theorem dense_span_singleConeExplicit (b : ℝ) (hb : 0 < b) :
    Dense (Submodule.span ℝ singleConeExplicitSet : Set (Lp ℝ 2 (sphMeasure 2))) := by
  have hbase : Dense (Submodule.span ℝ
      (⋃ D, harmConeLink (singleConeAngle b hb) singleConeEquiv D) :
      Set (Lp ℝ 2 (sphMeasure 2))) :=
    dense_span_harmConeLink (singleConeAngle b hb) singleConeEquiv
  refine Dense.mono (SetLike.coe_subset_coe.mpr ?_) hbase
  refine Submodule.span_le.mpr ?_
  intro x hx
  rw [Set.mem_iUnion] at hx
  obtain ⟨D, hD⟩ := hx
  exact harmConeLink_singleCone_subset_span b hb D hD

end ConicalKahler.Sobolev.SingleConeSpectrum

namespace ConicalKahler.Sobolev.SingleConeSpectrum

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

/-- The map `k ↦ (k / b)²` is injective on `ℕ` for `b > 0`. -/
lemma singleCone_eigenvalue_injective (b : ℝ) (hb : 0 < b) {j k : ℕ}
    (h : ((j : ℝ) / b) ^ 2 = ((k : ℝ) / b) ^ 2) : j = k := by
  have hnj : 0 ≤ (j : ℝ) / b := div_nonneg (Nat.cast_nonneg _) hb.le
  have hnk : 0 ≤ (k : ℝ) / b := div_nonneg (Nat.cast_nonneg _) hb.le
  have hdiv : (j : ℝ) / b = (k : ℝ) / b := (sq_eq_sq₀ hnj hnk).mp h
  have hcast : (j : ℝ) = (k : ℝ) := by
    field_simp [hb.ne'] at hdiv
    exact hdiv
  exact_mod_cast hcast

/-- The mode pair associated with a parity bit `ε` and frequency `k`. -/
def singleConeModePair (ε : Bool) (k : ℕ) : LinkPair 2 :=
  if ε then singleConeCosPair k else singleConeSinPair k

lemma singleConeModePair_fst (ε : Bool) (k : ℕ) :
    (singleConeModePair ε k).fst = (if ε then singleConeCosLp k else singleConeSinLp k) := by
  cases ε <;> rfl

lemma singleConeModePair_isLinkEigen (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    {ε : Bool} {k : ℕ} (h : ε = true ∨ 0 < k) :
    IsLinkEigen (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv)
      (((k : ℝ) / b) ^ 2) (singleConeModePair ε k) := by
  cases ε with
  | false =>
      have hk : 0 < k := by simpa using h
      simpa [singleConeModePair] using isLinkEigen_singleCone_sin b hb hb1 k hk
  | true =>
      by_cases hk : k = 0
      · subst hk
        simpa [singleConeModePair] using isLinkEigen_singleCone_cos_zero b hb
      · simpa [singleConeModePair] using
          isLinkEigen_singleCone_cos b hb hb1 k (Nat.pos_of_ne_zero hk)

/-- Explicit modes of distinct frequencies are orthogonal. -/
lemma singleCone_explicit_orthogonal_of_ne (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    {j k : ℕ} (hjk : j ≠ k) (ε δ : Bool) :
    ⟪(if ε then singleConeCosLp j else singleConeSinLp j),
      (if δ then singleConeCosLp k else singleConeSinLp k)⟫_ℝ = 0 := by
  by_cases hε : ε = false ∧ j = 0
  · rcases hε with ⟨rfl, rfl⟩
    simp [singleConeSinLp_zero_eq_zero]
  by_cases hδ : δ = false ∧ k = 0
  · rcases hδ with ⟨rfl, rfl⟩
    simp [singleConeSinLp_zero_eq_zero]
  have hεeig : ε = true ∨ 0 < j := by
    cases ε
    · right
      exact Nat.pos_of_ne_zero (fun hj => hε ⟨rfl, hj⟩)
    · left; rfl
  have hδeig : δ = true ∨ 0 < k := by
    cases δ
    · right
      exact Nat.pos_of_ne_zero (fun hk => hδ ⟨rfl, hk⟩)
    · left; rfl
  have hEj := singleConeModePair_isLinkEigen b hb hb1 (ε := ε) (k := j) hεeig
  have hEk := singleConeModePair_isLinkEigen b hb hb1 (ε := δ) (k := k) hδeig
  have hne : ((j : ℝ) / b) ^ 2 ≠ ((k : ℝ) / b) ^ 2 := by
    intro heq
    exact hjk (singleCone_eigenvalue_injective b hb heq)
  have hzero := isLinkEigen_inner_eq_zero_of_ne
    (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv) hEj hEk hne
  rwa [singleConeModePair_fst, singleConeModePair_fst] at hzero

end ConicalKahler.Sobolev.SingleConeSpectrum

namespace ConicalKahler.Sobolev.SingleConeSpectrum

local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

/-- If a vector is orthogonal to the whole explicit angular family, it vanishes, by density. -/
lemma eq_zero_of_orthogonal_singleConeExplicit (b : ℝ) (hb : 0 < b)
    {x : Lp ℝ 2 (sphMeasure 2)}
    (hx : ∀ u ∈ singleConeExplicitSet, ⟪x, u⟫_ℝ = 0) : x = 0 := by
  have hspan : ∀ y ∈ Submodule.span ℝ singleConeExplicitSet, ⟪x, y⟫_ℝ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hx y hy
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
    | smul r y _ hy => rw [real_inner_smul_right, hy, mul_zero]
  exact Dense.eq_zero_of_inner_left ℝ (dense_span_singleConeExplicit b hb) hspan

lemma singleCone_explicit_inner_eq_zero_of_ne (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    {k j : ℕ} {v : LinkPair 2}
    (hv : IsLinkEigen (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv)
      (((k : ℝ) / b) ^ 2) v)
    (hjk : j ≠ k) (ε : Bool) (hε : ε = true ∨ 0 < j) :
    ⟪v.fst, (if ε then singleConeCosLp j else singleConeSinLp j)⟫_ℝ = 0 := by
  have hE := singleConeModePair_isLinkEigen b hb hb1 (ε := ε) (k := j) hε
  have hne : ((k : ℝ) / b) ^ 2 ≠ ((j : ℝ) / b) ^ 2 := by
    intro heq
    exact hjk (singleCone_eigenvalue_injective b hb heq).symm
  have h := isLinkEigen_inner_eq_zero_of_ne
    (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv) hv hE hne
  rwa [singleConeModePair_fst] at h

lemma singleCone_explicit_orthogonal_of_ne' (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    {j k : ℕ} (hjk : j ≠ k) (ε δ : Bool) :
    ⟪(if δ then singleConeCosLp k else singleConeSinLp k),
      (if ε then singleConeCosLp j else singleConeSinLp j)⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact singleCone_explicit_orthogonal_of_ne b hb hb1 hjk ε δ

/-- **Exact eigenspace statement for the single-cone eigenvalues.** For every `k : ℕ` (`k = 0`
included), any link eigenfunction with eigenvalue `(k / b)²` has first component in the span of
the explicit modes `cos(kθ), sin(kθ)` (at `k = 0`, `sin(0) = 0`). -/
theorem singleCone_IsLinkEigen_fst_mem_span (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    {k : ℕ} {v : LinkPair 2}
    (hv : IsLinkEigen (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv)
      (((k : ℝ) / b) ^ 2) v) :
    v.fst ∈ Submodule.span ℝ
      ({singleConeCosLp k, singleConeSinLp k} : Set (Lp ℝ 2 (sphMeasure 2))) := by
  classical
  set W : Submodule ℝ (Lp ℝ 2 (sphMeasure 2)) :=
    Submodule.span ℝ ({singleConeCosLp k, singleConeSinLp k} : Set (Lp ℝ 2 (sphMeasure 2)))
  have hfin : FiniteDimensional ℝ W := by
    refine FiniteDimensional.span_of_finite ℝ ?_
    exact (Set.finite_singleton (singleConeSinLp k)).insert (singleConeCosLp k)
  let P : Lp ℝ 2 (sphMeasure 2) := W.starProjection v.fst
  have hPmem : P ∈ W := W.starProjection_apply_mem v.fst
  have hw_orth : v.fst - P ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal v.fst
  have hw_zero : v.fst - P = 0 := by
    apply eq_zero_of_orthogonal_singleConeExplicit b hb
    intro u hu
    rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · -- u = cosLp j
      by_cases hjk : j = k
      · subst hjk
        have huW : singleConeCosLp j ∈ W := by
          apply Submodule.subset_span
          simp
        have := (Submodule.mem_orthogonal' W (v.fst - P)).mp hw_orth (singleConeCosLp j) huW
        simpa using this
      · have hvorth : ⟪v.fst, singleConeCosLp j⟫_ℝ = 0 := by
          have h := singleCone_explicit_inner_eq_zero_of_ne b hb hb1 hv hjk true (Or.inl rfl)
          simpa using h
        have hPorth : ⟪P, singleConeCosLp j⟫_ℝ = 0 := by
          refine Submodule.span_induction (p := fun y _ => ⟪y, singleConeCosLp j⟫_ℝ = 0)
            (fun y hy => ?_) ?_ ?_ ?_ hPmem
          · -- y generator
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
            rcases hy with rfl | rfl
            · -- y = cosLp k
              have h := singleCone_explicit_orthogonal_of_ne' b hb hb1 hjk true true
              simpa using h
            · -- y = sinLp k
              have h := singleCone_explicit_orthogonal_of_ne' b hb hb1 hjk true false
              simpa using h
          · simp
          · intro y z _ _ hy hz
            rw [inner_add_left, hy, hz, add_zero]
          · intro r y _ hy
            rw [real_inner_smul_left, hy, mul_zero]
        change ⟪v.fst - P, singleConeCosLp j⟫_ℝ = 0
        rw [inner_sub_left, hvorth, hPorth, sub_zero]
    · -- u = sinLp j
      by_cases hjk : j = k
      · subst hjk
        have huW : singleConeSinLp j ∈ W := by
          apply Submodule.subset_span
          simp
        have := (Submodule.mem_orthogonal' W (v.fst - P)).mp hw_orth (singleConeSinLp j) huW
        simpa using this
      · by_cases hj0 : j = 0
        · subst hj0
          simp [singleConeSinLp_zero_eq_zero]
        · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
          have hvorth : ⟪v.fst, singleConeSinLp j⟫_ℝ = 0 := by
            have h := singleCone_explicit_inner_eq_zero_of_ne b hb hb1 hv hjk false (Or.inr hjpos)
            simpa using h
          have hPorth : ⟪P, singleConeSinLp j⟫_ℝ = 0 := by
            refine Submodule.span_induction (p := fun y _ => ⟪y, singleConeSinLp j⟫_ℝ = 0)
              (fun y hy => ?_) ?_ ?_ ?_ hPmem
            · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
              rcases hy with rfl | rfl
              · have h := singleCone_explicit_orthogonal_of_ne' b hb hb1 hjk false true
                simpa using h
              · have h := singleCone_explicit_orthogonal_of_ne' b hb hb1 hjk false false
                simpa using h
            · simp
            · intro y z _ _ hy hz
              rw [inner_add_left, hy, hz, add_zero]
            · intro r y _ hy
              rw [real_inner_smul_left, hy, mul_zero]
          change ⟪v.fst - P, singleConeSinLp j⟫_ℝ = 0
          rw [inner_sub_left, hvorth, hPorth, sub_zero]
  have hvfst : v.fst = P := sub_eq_zero.mp hw_zero
  rw [hvfst]
  exact hPmem

end ConicalKahler.Sobolev.SingleConeSpectrum

namespace ConicalKahler.Sobolev.SingleConeSpectrum

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

/-- **No other single-cone eigenvalues.** If a link eigenfunction has an eigenvalue different
from every `(k / b)²` (`0 < b ≤ 1`), its first component vanishes. -/
theorem singleCone_IsLinkEigen_fst_eq_zero_of_not_eigenvalue (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    {lam : ℝ} {v : LinkPair 2}
    (hv : IsLinkEigen (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv) lam v)
    (hlam : ∀ k : ℕ, lam ≠ ((k : ℝ) / b) ^ 2) :
    v.fst = 0 := by
  apply eq_zero_of_orthogonal_singleConeExplicit b hb
  intro u hu
  have hc : IsLinkEigen (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv) lam v := hv
  rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · -- cosLp j
    have hE := singleConeModePair_isLinkEigen b hb hb1 (ε := true) (k := j) (Or.inl rfl)
    have hne : lam ≠ ((j : ℝ) / b) ^ 2 := hlam j
    have h := isLinkEigen_inner_eq_zero_of_ne
      (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv) hv hE hne
    simpa [singleConeModePair, singleConeModePair_fst, singleConeCosLp, singleConeSinLp] using h
  · -- sinLp j
    by_cases hj0 : j = 0
    · subst hj0
      simp [singleConeSinLp_zero_eq_zero]
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      have hE := singleConeModePair_isLinkEigen b hb hb1 (ε := false) (k := j) (Or.inr hjpos)
      have hne : lam ≠ ((j : ℝ) / b) ^ 2 := hlam j
      have h := isLinkEigen_inner_eq_zero_of_ne
        (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv) hv hE hne
      simpa [singleConeModePair, singleConeModePair_fst, singleConeCosLp, singleConeSinLp] using h

end ConicalKahler.Sobolev.SingleConeSpectrum

namespace ConicalKahler.Sobolev.SingleConeSpectrum

local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

/-- The point of the unit circle `S¹ ⊂ ℝ²` with angle `θ`. -/
def sphAt (θ : ℝ) : Sph 2 :=
  ⟨WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then Real.cos θ else Real.sin θ), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then Real.cos θ else Real.sin θ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    have hnn : 0 ≤ ‖WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then Real.cos θ else Real.sin θ)‖ := norm_nonneg _
    nlinarith⟩

lemma sphAt_zero_coord : (sphAt 0 : 𝔼₂) 0 = 1 := by
  simp [sphAt]

lemma sphAt_one_coord : (sphAt 0 : 𝔼₂) 1 = 0 := by
  simp [sphAt]

lemma singleConeW_sphAt (θ : ℝ) :
    singleConeW (sphAt θ : 𝔼₂) = Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [singleConeW_eq_complex, Complex.exp_ofReal_mul_I]
  apply Complex.ext <;> simp [sphAt, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma singleConeCosCm_sphAt (k : ℕ) (θ : ℝ) :
    singleConeCosCm k (sphAt θ) = Real.cos ((k : ℝ) * θ) := by
  change (singleConeW (sphAt θ : 𝔼₂) ^ k).re = _
  rw [singleConeW_sphAt]
  have hpow : (Complex.exp ((θ : ℂ) * Complex.I)) ^ k =
      Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow, Complex.exp_ofReal_mul_I_re]

lemma singleConeSinCm_sphAt (k : ℕ) (θ : ℝ) :
    singleConeSinCm k (sphAt θ) = Real.sin ((k : ℝ) * θ) := by
  change (singleConeW (sphAt θ : 𝔼₂) ^ k).im = _
  rw [singleConeW_sphAt]
  have hpow : (Complex.exp ((θ : ℂ) * Complex.I)) ^ k =
      Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow, Complex.exp_ofReal_mul_I_im]

end ConicalKahler.Sobolev.SingleConeSpectrum

namespace ConicalKahler.Sobolev.SingleConeSpectrum

local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

/-- The only linear combination of `cos(kθ), sin(kθ)` that vanishes in `L²(S¹)` is trivial. -/
lemma singleCone_combination_eq_zero {k : ℕ} (hk : 0 < k) {a b : ℝ}
    (h : a • singleConeCosLp k + b • singleConeSinLp k = 0) : a = 0 ∧ b = 0 := by
  have hcm : a • singleConeCosCm k + b • singleConeSinCm k = 0 := by
    apply ContinuousMap.toLp_injective (p := 2) (μ := sphMeasure 2) (𝕜 := ℝ)
    change (ContinuousMap.toLp 2 (sphMeasure 2) ℝ)
        (a • singleConeCosCm k + b • singleConeSinCm k) =
      (ContinuousMap.toLp 2 (sphMeasure 2) ℝ) 0
    rw [map_add, map_smul, map_smul, map_zero]
    rw [← singleConeCosLp_eq_toLp k, ← singleConeSinLp_eq_toLp k]
    exact h
  have h0 := congrArg (fun f : C(Sph 2, ℝ) => f (sphAt 0)) hcm
  have ha : a = 0 := by
    simpa [singleConeCosCm_sphAt, singleConeSinCm_sphAt] using h0
  refine ⟨ha, ?_⟩
  set θ : ℝ := Real.pi / (2 * (k : ℝ))
  have hθ : (k : ℝ) * θ = Real.pi / 2 := by
    dsimp [θ]
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp [hkR]
  have h1 := congrArg (fun f : C(Sph 2, ℝ) => f (sphAt θ)) hcm
  have hb : b = 0 := by
    simpa [singleConeCosCm_sphAt, singleConeSinCm_sphAt, hθ, ha, Real.cos_pi_div_two,
      Real.sin_pi_div_two] using h1
  exact hb

/-- The two explicit modes `cos(kθ), sin(kθ)` are linearly independent for `k ≥ 1`. -/
theorem singleConeCosSin_linearIndependent (k : ℕ) (hk : 0 < k) :
    LinearIndependent ℝ ![singleConeCosLp k, singleConeSinLp k] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • singleConeCosLp k + g 1 • singleConeSinLp k = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hzero := singleCone_combination_eq_zero hk hsum
  intro i
  fin_cases i
  · exact hzero.1
  · exact hzero.2

/-- The constant mode `cos(0 · θ) = 1` is nonzero in `L²(S¹)`. -/
lemma singleConeCosLp_zero_ne_zero : singleConeCosLp 0 ≠ 0 := by
  intro h
  have hcm : singleConeCosCm 0 = 0 := by
    apply ContinuousMap.toLp_injective (p := 2) (μ := sphMeasure 2) (𝕜 := ℝ)
    change (ContinuousMap.toLp 2 (sphMeasure 2) ℝ) (singleConeCosCm 0) =
      (ContinuousMap.toLp 2 (sphMeasure 2) ℝ) 0
    rw [← singleConeCosLp_eq_toLp 0]
    exact h
  have h0 := congrArg (fun f : C(Sph 2, ℝ) => f (sphAt 0)) hcm
  simp [singleConeCosCm_sphAt] at h0

end ConicalKahler.Sobolev.SingleConeSpectrum

namespace ConicalKahler.Sobolev.SingleConeSpectrum

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

/-- The single-cone eigenvalues `(k / b)²` are strictly increasing in `k`. -/
theorem singleCone_eigenvalue_strictMono (b : ℝ) (hb : 0 < b) :
    StrictMono (fun k : ℕ => ((k : ℝ) / b) ^ 2) := by
  intro j k hjk
  have hjkR : (j : ℝ) < k := by exact_mod_cast hjk
  have hjdiv : (j : ℝ) / b < (k : ℝ) / b := div_lt_div_of_pos_right hjkR hb
  have hnj : 0 ≤ (j : ℝ) / b := div_nonneg (Nat.cast_nonneg _) hb.le
  have hnk : 0 ≤ (k : ℝ) / b := div_nonneg (Nat.cast_nonneg _) hb.le
  exact (sq_lt_sq₀ hnj hnk).mpr hjdiv

/-- The span of the two explicit modes of frequency `k ≥ 1` has dimension `2`. -/
theorem singleCone_modeSpan_finrank_two (k : ℕ) (hk : 0 < k) :
    Module.finrank ℝ
      (Submodule.span ℝ
        ({singleConeCosLp k, singleConeSinLp k} : Set (Lp ℝ 2 (sphMeasure 2)))) = 2 := by
  have hlin := singleConeCosSin_linearIndependent k hk
  have hrange : Set.range (![singleConeCosLp k, singleConeSinLp k] :
      Fin 2 → Lp ℝ 2 (sphMeasure 2)) =
      {singleConeCosLp k, singleConeSinLp k} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hrange, finrank_span_eq_card hlin]
  simp

/-- The `k = 0` explicit mode span has dimension `1`. -/
theorem singleCone_modeSpan_finrank_one_zero :
    Module.finrank ℝ
      (Submodule.span ℝ ({singleConeCosLp 0} : Set (Lp ℝ 2 (sphMeasure 2)))) = 1 := by
  simpa using (finrank_span_singleton (K := ℝ) (v := singleConeCosLp 0)
    singleConeCosLp_zero_ne_zero)

/-- The zero-eigenvalue case of the exact eigenspace statement: all first components live in the
span of the constant mode. -/
theorem singleCone_IsLinkEigen_fst_mem_span_zero (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    {v : LinkPair 2}
    (hv : IsLinkEigen (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv) 0 v) :
    v.fst ∈ Submodule.span ℝ ({singleConeCosLp 0} : Set (Lp ℝ 2 (sphMeasure 2))) := by
  have hv0 : IsLinkEigen (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv)
      ((((0 : ℕ) : ℝ) / b) ^ 2) v := by
    simpa using hv
  have h := singleCone_IsLinkEigen_fst_mem_span b hb hb1 (k := 0) hv0
  have h' : v.fst ∈ Submodule.span ℝ
      ({singleConeCosLp 0, (0 : Lp ℝ 2 (sphMeasure 2))} : Set _) := by
    simpa [singleConeSinLp_zero_eq_zero] using h
  have hspan : Submodule.span ℝ
      ({singleConeCosLp 0, (0 : Lp ℝ 2 (sphMeasure 2))} : Set _) =
      Submodule.span ℝ ({singleConeCosLp 0} : Set _) := by
    refine le_antisymm ?_ (Submodule.span_mono ?_)
    · refine Submodule.span_le.mpr ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Submodule.subset_span (Set.mem_singleton _)
      · exact Submodule.zero_mem _
    · intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      exact Set.mem_insert _ _
  rwa [hspan] at h'

end ConicalKahler.Sobolev.SingleConeSpectrum

namespace ConicalKahler.Sobolev.SingleConeSpectrum

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

/-- The set of first components of link eigenfunctions of the single cone with eigenvalue
`lam`. -/
def singleConeEigenFirstComponentsSet (b : ℝ) (hb : 0 < b) (lam : ℝ) :
    Set (Lp ℝ 2 (sphMeasure 2)) :=
  {f | ∃ v : LinkPair 2,
    IsLinkEigen (coneCoeff_isConical (singleConeAngle b hb) singleConeEquiv) lam v ∧ v.fst = f}

/-- **Exact spectrum/multiplicity for positive single-cone frequencies**: the span of the first
components of all link eigenfunctions with eigenvalue `(k/b)²` (`k ≥ 1`) is exactly the span of
the explicit modes `cos(kθ), sin(kθ)`, and has dimension `2`. -/
theorem singleCone_eigen_firstComponents_span_eq (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    {k : ℕ} (hk : 0 < k) :
    Submodule.span ℝ (singleConeEigenFirstComponentsSet b hb (((k : ℝ) / b) ^ 2) :
        Set (Lp ℝ 2 (sphMeasure 2))) =
      Submodule.span ℝ
        ({singleConeCosLp k, singleConeSinLp k} : Set (Lp ℝ 2 (sphMeasure 2))) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨v, hv, rfl⟩
    exact singleCone_IsLinkEigen_fst_mem_span b hb hb1 hv
  · refine Submodule.span_le.mpr ?_
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact Submodule.subset_span ⟨singleConeCosPair k,
        isLinkEigen_singleCone_cos b hb hb1 k hk, rfl⟩
    · exact Submodule.subset_span ⟨singleConeSinPair k,
        isLinkEigen_singleCone_sin b hb hb1 k hk, rfl⟩

/-- The exact eigenspace span for positive frequencies has dimension `2`. -/
theorem singleCone_eigen_firstComponents_finrank_two (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    {k : ℕ} (hk : 0 < k) :
    Module.finrank ℝ
      (Submodule.span ℝ (singleConeEigenFirstComponentsSet b hb (((k : ℝ) / b) ^ 2) :
        Set (Lp ℝ 2 (sphMeasure 2)))) = 2 := by
  rw [singleCone_eigen_firstComponents_span_eq b hb hb1 hk]
  exact singleCone_modeSpan_finrank_two k hk

/-- **Multiplicity one for the zero eigenvalue**: the span of first components of zero-eigenvalue
link eigenfunctions is exactly the span of the constant mode. -/
theorem singleCone_eigen_firstComponents_span_eq_zero (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) :
    Submodule.span ℝ (singleConeEigenFirstComponentsSet b hb 0 :
        Set (Lp ℝ 2 (sphMeasure 2))) =
      Submodule.span ℝ ({singleConeCosLp 0} : Set (Lp ℝ 2 (sphMeasure 2))) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨v, hv, rfl⟩
    exact singleCone_IsLinkEigen_fst_mem_span_zero b hb hb1 hv
  · refine Submodule.span_le.mpr ?_
    intro f hf
    simp only [Set.mem_singleton_iff] at hf
    subst hf
    exact Submodule.subset_span ⟨singleConeCosPair 0,
      isLinkEigen_singleCone_cos_zero b hb, rfl⟩

/-- The zero eigenspace span has dimension `1`. -/
theorem singleCone_eigen_firstComponents_finrank_one_zero (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) :
    Module.finrank ℝ
      (Submodule.span ℝ (singleConeEigenFirstComponentsSet b hb 0 :
        Set (Lp ℝ 2 (sphMeasure 2)))) = 1 := by
  rw [singleCone_eigen_firstComponents_span_eq_zero b hb hb1]
  exact singleCone_modeSpan_finrank_one_zero

end ConicalKahler.Sobolev.SingleConeSpectrum

namespace ConicalKahler.Sobolev.SingleConeSpectrum

open ConicalKahler ConicalKahler.Sobolev ConicalKahler.Sobolev.LinkEigenExplicit

/-- **No other single-cone eigenvalues (subspace form)**: if `lam` is not `(k/b)²` for any
`k : ℕ`, the space spanned by first components of link eigenfunctions with eigenvalue `lam` is
zero. -/
theorem singleCone_eigen_firstComponents_span_eq_bot_of_not_eigenvalue
    (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) {lam : ℝ}
    (hlam : ∀ k : ℕ, lam ≠ ((k : ℝ) / b) ^ 2) :
    Submodule.span ℝ (singleConeEigenFirstComponentsSet b hb lam :
        Set (Lp ℝ 2 (sphMeasure 2))) = ⊥ := by
  refine le_antisymm ?_ bot_le
  refine Submodule.span_le.mpr ?_
  intro f hf
  change f = 0
  rcases hf with ⟨v, hv, rfl⟩
  exact singleCone_IsLinkEigen_fst_eq_zero_of_not_eigenvalue b hb hb1 hv hlam

end ConicalKahler.Sobolev.SingleConeSpectrum
