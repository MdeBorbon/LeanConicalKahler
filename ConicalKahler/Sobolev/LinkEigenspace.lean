module

public import ConicalKahler.Sobolev.HomogeneousLinkEigen
@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.LinkEigenspace

open ConicalKahler.Sobolev

variable {d : ℕ} [NeZero d]

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The first components of link eigenpairs with a fixed eigenvalue, as a submodule of `L²`.
This records only the function component; no uniqueness of the tangential gradient is assumed. -/
def linkEigenComponentSpace {c : CoeffField 𝔼 volume} (hc : c.IsConical) (lam : ℝ) :
    Submodule ℝ (Lp ℝ 2 (sphMeasure d)) where
  carrier := {f | ∃ v : LinkPair d, IsLinkEigen hc lam v ∧ v.fst = f}
  zero_mem' := by
    refine ⟨0, ⟨(linkW12 d).zero_mem, fun w _ => ?_⟩, rfl⟩
    simp
  add_mem' := by
    rintro f g ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    refine ⟨v + w, ⟨(linkW12 d).add_mem hv.1 hw.1, fun z hz => ?_⟩, rfl⟩
    rw [WithLp.add_snd, WithLp.add_fst, map_add, inner_add_left, hv.2 z hz, hw.2 z hz]
    rw [inner_add_left, mul_add]
  smul_mem' := by
    rintro r f ⟨v, hv, rfl⟩
    refine ⟨r • v, ⟨(linkW12 d).smul_mem r hv.1, fun z hz => ?_⟩, rfl⟩
    rw [WithLp.smul_snd, map_smul, real_inner_smul_left, hv.2 z hz, WithLp.smul_fst,
      real_inner_smul_left]
    ring

/-- If the function component of a link eigenpair vanishes, so does its tangential gradient.
Unlike the existing eigenvalue-zero lemma, this applies at every eigenvalue. -/
theorem isLinkEigen_snd_eq_zero_of_fst_eq_zero
    {c : CoeffField 𝔼 volume} {hc : c.IsConical} {lam : ℝ} {v : LinkPair d}
    (hv : IsLinkEigen hc lam v) (hfst : v.fst = 0) : v.snd = 0 := by
  have h1 := hv.2 v hv.1
  rw [hfst] at h1
  simp only [inner_zero_left, mul_zero] at h1
  have h2 := CoeffField.lam_mul_norm_sq_le_sphMulOp hc v.snd
  rw [h1] at h2
  have h3 : ‖v.snd‖ ^ 2 = 0 :=
    le_antisymm ((mul_le_mul_iff_of_pos_left c.lam_pos).mp (by simpa using h2)) (sq_nonneg _)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)

/-- The full link eigenpair space at a fixed eigenvalue. -/
def linkEigenPairSpace {c : CoeffField 𝔼 volume} (hc : c.IsConical) (lam : ℝ) :
    Submodule ℝ (LinkPair d) where
  carrier := {v | IsLinkEigen hc lam v}
  zero_mem' := by
    refine ⟨(linkW12 d).zero_mem, fun w _ => ?_⟩
    simp
  add_mem' := by
    rintro v w hv hw
    refine ⟨(linkW12 d).add_mem hv.1 hw.1, fun z hz => ?_⟩
    rw [WithLp.add_snd, WithLp.add_fst, map_add, inner_add_left, hv.2 z hz, hw.2 z hz]
    rw [inner_add_left, mul_add]
  smul_mem' := by
    rintro r v hv
    refine ⟨(linkW12 d).smul_mem r hv.1, fun z hz => ?_⟩
    rw [WithLp.smul_snd, map_smul, real_inner_smul_left, hv.2 z hz, WithLp.smul_fst,
      real_inner_smul_left]
    ring

/-- The linear first-component map from the full eigenpair space to its `L²` component space. -/
def linkEigenPairFst {c : CoeffField 𝔼 volume} (hc : c.IsConical) (lam : ℝ) :
    linkEigenPairSpace hc lam →ₗ[ℝ] linkEigenComponentSpace hc lam where
  toFun v := ⟨v.1.fst, ⟨v.1, v.2, rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The first-component map on a fixed-eigenvalue eigenpair space is injective. -/
theorem linkEigenPairFst_injective {c : CoeffField 𝔼 volume} (hc : c.IsConical) (lam : ℝ) :
    Function.Injective (linkEigenPairFst hc lam) := by
  intro x y hxy
  apply Subtype.ext
  have hfst : x.1.fst = y.1.fst := congrArg Subtype.val hxy
  have hsub : IsLinkEigen hc lam (x.1 - y.1) :=
    (linkEigenPairSpace hc lam).sub_mem x.2 y.2
  have hfstsub : (x.1 - y.1).fst = 0 := by
    rw [WithLp.sub_fst, hfst, sub_self]
  have hsndsub := isLinkEigen_snd_eq_zero_of_fst_eq_zero hsub hfstsub
  rw [WithLp.sub_snd] at hsndsub
  apply WithLp.ofLp_injective 2
  exact Prod.ext hfst (sub_eq_zero.mp hsndsub)

/-- Every fixed-eigenvalue link component space is finite-dimensional.  The proof expands a
component in the Hilbert basis supplied by `link_spectral`; symmetry of the link form shows that
all basis vectors with a different eigenvalue are orthogonal to it. -/
theorem finiteDimensional_linkEigenComponentSpace
    {c : CoeffField 𝔼 volume} (hc : c.IsConical) (lam : ℝ) :
    FiniteDimensional ℝ (linkEigenComponentSpace hc lam) := by
  classical
  obtain ⟨s, B, Γ, mu, hB, heig, hfin⟩ := link_spectral (d := d) hc
  have hF : {i : s | mu i = lam}.Finite :=
    (hfin lam).subset fun i hi => by
      simp only [mem_ofPred_eq] at hi ⊢
      exact hi.le
  have hle : linkEigenComponentSpace hc lam ≤
      Submodule.span ℝ (((↑) : s → Lp ℝ 2 (sphMeasure d)) '' {i | mu i = lam}) := by
    rintro f ⟨v, hv, rfl⟩
    have hzero : ∀ i : s, i ∉ {i | mu i = lam} →
        ⟪(i : Lp ℝ 2 (sphMeasure d)), v.fst⟫_ℝ = 0 := by
      intro i hi
      have hmu : mu i ≠ lam := by simpa using hi
      have h1 := hv.2 (WithLp.toLp 2 ((i : Lp ℝ 2 (sphMeasure d)), Γ i)) (heig i).2.1
      have h2 := (heig i).2.2 v hv.1
      simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h1 h2
      rw [CoeffField.inner_sphMulOp_comm hc v.snd (Γ i)] at h1
      have hEq := h1.symm.trans h2
      rw [real_inner_comm (i : Lp ℝ 2 (sphMeasure d)) v.fst] at hEq
      have hfactor : (lam - mu i) * ⟪(i : Lp ℝ 2 (sphMeasure d)), v.fst⟫_ℝ = 0 := by
        linarith [hEq]
      rcases mul_eq_zero.mp hfactor with h | h
      · exact (hmu (sub_eq_zero.mp h).symm).elim
      · exact h
    exact mem_span_of_inner_eq_zero B hB hF hzero
  have hfd : FiniteDimensional ℝ
      (Submodule.span ℝ (((↑) : s → Lp ℝ 2 (sphMeasure d)) '' {i | mu i = lam})) :=
    FiniteDimensional.span_of_finite ℝ
      (hF.image ((↑) : s → Lp ℝ 2 (sphMeasure d)))
  exact @Submodule.finiteDimensional_of_le ℝ _ _ _ _
    (linkEigenComponentSpace hc lam) _ hfd hle

/-- The full fixed-eigenvalue link eigenpair space is finite-dimensional. -/
theorem finiteDimensional_linkEigenPairSpace
    {c : CoeffField 𝔼 volume} (hc : c.IsConical) (lam : ℝ) :
    FiniteDimensional ℝ (linkEigenPairSpace hc lam) := by
  have hfd := finiteDimensional_linkEigenComponentSpace (d := d) hc lam
  exact @FiniteDimensional.of_injective ℝ (linkEigenPairSpace hc lam) _ _ _
    (linkEigenComponentSpace hc lam) _ _ (linkEigenPairFst hc lam)
    (linkEigenPairFst_injective hc lam) hfd

/-- On a product of cones with all angles at most one, the first-component eigenspace with
eigenvalue `D(D+d-2)` is exactly the span of the degree-`D` harmonic cone-polynomial link
restrictions. -/
theorem cone_linkEigenComponentSpace_eq_span_harmConeLink
    {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d) {D : ℝ} (hD : 0 ≤ D) :
    linkEigenComponentSpace (coneCoeff_isConical β e) (D * (D + (d : ℝ) - 2)) =
      Submodule.span ℝ (harmConeLink β e D) := by
  apply le_antisymm
  · rintro f ⟨v, hv, rfl⟩
    have hdpos : (0 : ℝ) < d := by
      exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
    have hP : MemLp (homP D v) 2 (volume.restrict (ball (0 : 𝔼) 1)) :=
      memLp_homFun_ball D (Lp.memLp v.fst) 1 (by linarith)
    have hG : MemLp (homG D v) 2 (volume.restrict (ball (0 : 𝔼) 1)) :=
      memLp_homG_of_isLinkEigen hd hv rfl hD
    have hu : (coneCoeff β e).IsWeakSolution 0 (homPair D v 1 hP hG) :=
      homPair_isWeakSolution hP hG hd (coneCoeff_isConical β e) hv rfl
    have hφ : ((homPair D v 1 hP hG).fst : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
        homFun D fun w => v.fst w := hP.coeFn_toLp
    exact cone_link_mem_span hd β hβ e hu hD hφ
  · refine Submodule.span_le.mpr ?_
    rintro x hx
    obtain ⟨_, u, hu, hφ⟩ := harmConeLink_spec β hβ e D x hx
    obtain ⟨Γ, hΓ⟩ := HomogeneousLinkEigen.exists_linkPair_isLinkEigen_of_homogeneous
      hd (coneCoeff_isConical β e) hu hD hφ
    exact ⟨WithLp.toLp 2 (x, Γ), hΓ, rfl⟩

/-- The degree-`D` harmonic cone-polynomial link span is finite-dimensional. -/
theorem finiteDimensional_span_harmConeLink
    {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d) {D : ℝ} (hD : 0 ≤ D) :
    FiniteDimensional ℝ (Submodule.span ℝ (harmConeLink β e D)) := by
  rw [← cone_linkEigenComponentSpace_eq_span_harmConeLink hd β hβ e hD]
  exact finiteDimensional_linkEigenComponentSpace (coneCoeff_isConical β e) _

/-- Every link eigenpair with eigenvalue `D(D+d-2)` has its function component in the span of
the explicit degree-`D` harmonic cone-polynomial link restrictions. -/
theorem IsLinkEigen.fst_mem_span_harmConeLink
    {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d) {D : ℝ} (hD : 0 ≤ D) {v : LinkPair d}
    (hv : IsLinkEigen (coneCoeff_isConical β e) (D * (D + (d : ℝ) - 2)) v) :
    v.fst ∈ Submodule.span ℝ (harmConeLink β e D) := by
  rw [← cone_linkEigenComponentSpace_eq_span_harmConeLink hd β hβ e hD]
  exact ⟨v, hv, rfl⟩

end ConicalKahler.Sobolev.LinkEigenspace
