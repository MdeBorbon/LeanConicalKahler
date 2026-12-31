module

public import ConicalKahler.Sobolev.Spectral
public import ConicalKahler.Sobolev.FormSpectral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Sequence form of the compact symmetric spectral theorem

The infinite-dimensional hypothesis for a Hilbert basis indexed by all of `ℕ` is necessary. For
the Dirichlet solution operator it is discharged by constructing an orthonormal `ℕ`-family of
normalized indicator functions on pairwise-disjoint balls inside every nonempty open `Ω`.
The resulting solution eigenvalues tend to zero, so their inverses (the Dirichlet eigenvalues)
tend to `+∞`. No ordering of the sequence is claimed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology InnerProductSpace Set Module
open scoped ENNReal

namespace ConicalKahler.Sobolev

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A compact symmetric operator on a separable infinite-dimensional real Hilbert space has a
Hilbert basis of eigenvectors indexed by `ℕ`. -/
theorem exists_nat_hilbertBasis_eigenvectors
    [TopologicalSpace.SeparableSpace H] {T : H →L[ℝ] H}
    (hT : IsCompactOperator T) (hsym : T.IsSymmetric)
    (hInf : ¬ FiniteDimensional ℝ H) :
    ∃ (μ : ℕ → ℝ) (B : HilbertBasis ℕ ℝ H), ∀ n, T (B n) = μ n • B n := by
  classical
  obtain ⟨s, B, hB, hBeig⟩ := exists_hilbertBasis_eigenvectors hT hsym
  have hBorth : Orthonormal ℝ ((↑) : s → H) := by
    rw [← hB]
    exact B.orthonormal
  have : Countable s := Orthonormal.countable_of_separable hBorth
  have : Infinite s := by
    rw [← not_finite_iff_infinite]
    intro hs
    have : Finite s := hs
    have : Fintype s := Fintype.ofFinite s
    exact hInf B.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  obtain ⟨σ⟩ := (inferInstance : Nonempty (ℕ ≃ s))
  let e : ℕ → H := fun n => B (σ n)
  have he : Orthonormal ℝ e := by
    simpa only [e, Function.comp_def] using B.orthonormal.comp σ σ.injective
  have hrange : Set.range e = Set.range B := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨σ n, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨n, rfl⟩ := σ.surjective i
      exact ⟨n, rfl⟩
  have hdense : ⊤ ≤ (Submodule.span ℝ (Set.range e)).topologicalClosure := by
    rw [hrange, B.dense_span]
  have hBeig' (i : s) : ∃ μ : ℝ, T (B i) = μ • B i := by
    obtain ⟨μ, hμ⟩ := hBeig (i : H) i.property
    exact ⟨μ, by simpa only [hB] using hμ⟩
  choose μ hμ using fun n => hBeig' (σ n)
  refine ⟨μ, HilbertBasis.mk he hdense, fun n => ?_⟩
  simpa only [HilbertBasis.coe_mk, e] using hμ n

omit [CompleteSpace H] in
/-- The eigenvalues attached to any orthonormal sequence of eigenvectors of a compact operator
tend to zero. No ordering of the eigenvalues is needed. -/
theorem tendsto_eigenvalues_zero_of_compact {T : H →L[ℝ] H}
    (hT : IsCompactOperator T) {e : ℕ → H} (he : Orthonormal ℝ e)
    {μ : ℕ → ℝ} (hμ : ∀ n, T (e n) = μ n • e n) :
    Tendsto μ atTop (𝓝 0) := by
  classical
  have hnormsq (i j : ℕ) (hij : i ≠ j) :
      ‖T (e i) - T (e j)‖ ^ 2 = μ i ^ 2 + μ j ^ 2 := by
    rw [hμ i, hμ j, norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, he.norm_eq_one, mul_one, sq_abs,
      real_inner_smul_left, real_inner_smul_right, he.2 hij, mul_zero, sub_zero]
  rw [tendsto_zero_iff_abs_tendsto_zero]
  by_contra hlim
  rw [Metric.tendsto_atTop] at hlim
  push Not at hlim
  simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_abs] at hlim
  obtain ⟨ε, hε, hfreq⟩ := hlim
  have hfreq' : ∃ᶠ n in atTop, ε ≤ |μ n| := by
    rw [frequently_atTop']
    intro N
    obtain ⟨n, hn, hμn⟩ := hfreq (N + 1)
    exact ⟨n, by omega, hμn⟩
  obtain ⟨φ, hφ, hφμ⟩ := extraction_of_frequently_atTop hfreq'
  let x : ℕ → H := fun n => T (e (φ n))
  obtain ⟨K, hK, hsubK⟩ := hT.image_closedBall_subset_compact 1
  have hxK : ∀ n, x n ∈ K := by
    intro n
    apply hsubK
    refine ⟨e (φ n), ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, he.norm_eq_one]
  obtain ⟨y, -, ψ, hψ, hy⟩ := hK.tendsto_subseq hxK
  have hyshift : Tendsto (fun n => (x ∘ ψ) (n + 1)) atTop (𝓝 y) :=
    hy.comp (tendsto_add_atTop_nat 1)
  have hdist : Tendsto (fun n => dist ((x ∘ ψ) n) ((x ∘ ψ) (n + 1))) atTop (𝓝 0) := by
    simpa using hy.dist hyshift
  have hdist_sq : Tendsto (fun n => (dist ((x ∘ ψ) n) ((x ∘ ψ) (n + 1))) ^ 2)
      atTop (𝓝 0) := by
    simpa using hdist.pow 2
  have hlower : ∀ n, 2 * ε ^ 2 ≤ (dist ((x ∘ ψ) n) ((x ∘ ψ) (n + 1))) ^ 2 := by
    intro n
    have hne : φ (ψ n) ≠ φ (ψ (n + 1)) := by
      apply (hφ.comp hψ).injective.ne
      omega
    have hi : ε ^ 2 ≤ μ (φ (ψ n)) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hε.le (hφμ (ψ n)) 2
    have hj : ε ^ 2 ≤ μ (φ (ψ (n + 1))) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hε.le (hφμ (ψ (n + 1))) 2
    have hdist' := hnormsq (φ (ψ n)) (φ (ψ (n + 1))) hne
    simp only [x, Function.comp_apply, dist_eq_norm]
    rw [hdist']
    linarith
  have := ge_of_tendsto' hdist_sq hlower
  nlinarith [sq_pos_of_pos hε]

/-- Sequence form of the spectral theorem, including convergence and finite multiplicity. -/
theorem exists_nat_eigenbasis_compact_symmetric
    [TopologicalSpace.SeparableSpace H] {T : H →L[ℝ] H}
    (hT : IsCompactOperator T) (hsym : T.IsSymmetric)
    (hInf : ¬ FiniteDimensional ℝ H) :
    ∃ (μ : ℕ → ℝ) (B : HilbertBasis ℕ ℝ H),
      (∀ n, T (B n) = μ n • B n) ∧ Tendsto μ atTop (𝓝 0) ∧
      ∀ {ν : ℝ}, ν ≠ 0 → FiniteDimensional ℝ (Module.End.eigenspace T.toLinearMap ν) := by
  obtain ⟨μ, B, hB⟩ := exists_nat_hilbertBasis_eigenvectors hT hsym hInf
  refine ⟨μ, B, hB, tendsto_eigenvalues_zero_of_compact hT B.orthonormal hB, ?_⟩
  intro ν hν
  exact ContinuousLinearMap.finite_dimensional_eigenspace hT ν hν

/-- The restricted Lebesgue `L²` space is separable. Instance search exceeds its default size
limit, so the second-countable instance is assembled explicitly. -/
theorem separableSpace_Lp_restrict {d : ℕ} [NeZero d]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume.restrict Ω)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have h₁ : IsSeparable (volume.restrict Ω) :=
    instIsSeparableOfCountablyGeneratedOfSFinite _
  have h₂ : SecondCountableTopology (Lp ℝ 2 (volume.restrict Ω)) :=
    MeasureTheory.Lp.SecondCountableTopology
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- Every nonempty open subset of a positive-dimensional Euclidean space contains a sequence of
pairwise-disjoint balls of positive radius. -/
theorem exists_pairwise_disjoint_balls_subset
    {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩo : IsOpen Ω) (hΩ : Ω.Nonempty) :
    ∃ (c : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ),
      (∀ n, 0 < r n) ∧ (∀ n, Metric.ball (c n) (r n) ⊆ Ω) ∧
      ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j)) := by
  obtain ⟨x, hx⟩ := hΩ
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩo x hx
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have hv : ‖v‖ = 1 := by simp [v]
  let A : ℝ := R / 4
  let a : ℕ → ℝ := fun n => A / 2 ^ n
  let c : ℕ → EuclideanSpace ℝ (Fin d) := fun n => x + a n • v
  let r : ℕ → ℝ := fun n => a n / 4
  have hA : 0 < A := by dsimp [A]; linarith
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha_zero : a 0 = A := by simp [a]
  have ha_succ (n : ℕ) : a (n + 1) = a n / 2 := by
    simp only [a, pow_succ]
    field_simp
  have ha_anti : Antitone a := by
    apply antitone_nat_of_succ_le
    intro n
    rw [ha_succ]
    have := ha n
    linarith
  have ha_le (n : ℕ) : a n ≤ A := by
    rw [← ha_zero]
    exact ha_anti (Nat.zero_le n)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hc_dist (n : ℕ) : dist (c n) x = a n := by
    rw [dist_eq_norm]
    have hsub : c n - x = a n • v := by dsimp [c]; abel
    rw [hsub, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (ha n)]
  have hcdist (i j : ℕ) : dist (c i) (c j) = |a i - a j| := by
    rw [dist_eq_norm]
    have hsub : c i - c j = (a i - a j) • v := by
      dsimp [c]
      rw [sub_smul]
      abel
    rw [hsub, norm_smul, hv, mul_one, Real.norm_eq_abs]
  refine ⟨c, r, hr, ?_, ?_⟩
  · intro n y hy
    apply hball
    rw [Metric.mem_ball] at hy ⊢
    calc
      dist y x ≤ dist y (c n) + dist (c n) x := dist_triangle _ _ _
      _ < r n + a n := by rw [hc_dist]; exact add_lt_add_of_lt_of_le hy (le_refl _)
      _ ≤ 5 * A / 4 := by dsimp [r]; have := ha_le n; linarith
      _ < R := by dsimp [A]; linarith
  · have key : ∀ {i j : ℕ}, i < j →
        Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j)) := by
      intro i j hij
      apply Metric.ball_disjoint_ball
      have haj : a j ≤ a (i + 1) := ha_anti (Nat.succ_le_of_lt hij)
      have haj' : a j ≤ a i / 2 := by rwa [ha_succ] at haj
      have haji : a j ≤ a i := ha_anti hij.le
      rw [hcdist, abs_of_nonneg (sub_nonneg.mpr haji)]
      dsimp [r]
      have := ha i
      linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key h
    · exact (key h).symm

/-- On every nonempty open subset of positive-dimensional Euclidean space, `L²` contains an
orthonormal family indexed by `ℕ`. -/
theorem exists_orthonormal_nat_Lp_restrict
    {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩo : IsOpen Ω) (hΩ : Ω.Nonempty) :
    ∃ f : ℕ → Lp ℝ 2 (volume.restrict Ω), Orthonormal ℝ f := by
  classical
  obtain ⟨c, r, hr, hsub, hdisj⟩ := exists_pairwise_disjoint_balls_subset hΩo hΩ
  let s : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n => Metric.ball (c n) (r n)
  have hmeas (n : ℕ) : MeasurableSet (s n) := measurableSet_ball
  have hrestrict (n : ℕ) : (volume.restrict Ω) (s n) = volume (s n) := by
    rw [Measure.restrict_apply (hmeas n), inter_eq_left.mpr (hsub n)]
  have hfin (n : ℕ) : (volume.restrict Ω) (s n) ≠ ∞ := by
    rw [hrestrict]
    exact measure_ball_lt_top.ne
  have hpos (n : ℕ) : 0 < (volume.restrict Ω) (s n) := by
    rw [hrestrict]
    exact Metric.measure_ball_pos volume (c n) (hr n)
  have hq (n : ℕ) : 0 < (volume.restrict Ω).real (s n) := by
    have hq0 : (volume.restrict Ω).real (s n) ≠ 0 :=
      (measureReal_ne_zero_iff (hfin n)).mpr (hpos n).ne'
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hq0)
  have hsqrt (n : ℕ) : 0 < Real.sqrt ((volume.restrict Ω).real (s n)) :=
    Real.sqrt_pos.mpr (hq n)
  let f : ℕ → Lp ℝ 2 (volume.restrict Ω) := fun n =>
    (Real.sqrt ((volume.restrict Ω).real (s n)))⁻¹ •
      indicatorConstLp 2 (hmeas n) (hfin n) (1 : ℝ)
  refine ⟨f, orthonormal_iff_ite.mpr fun i j => ?_⟩
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    simp only [f, real_inner_smul_left, real_inner_smul_right,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Set.inter_self]
    have hsquare := Real.sq_sqrt (hq i).le
    have hne := (hsqrt i).ne'
    field_simp [hne]
    nlinarith
  · rw [ite_eq_right hij]
    simp only [f, real_inner_smul_left, real_inner_smul_right,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
    have hd : Disjoint (s i) (s j) := hdisj i j hij
    rw [Set.disjoint_iff_inter_eq_empty.mp hd]
    simp

/-- `L²(Ω)` is infinite-dimensional for every nonempty open `Ω` in positive-dimensional
Euclidean space. -/
theorem not_finiteDimensional_Lp_restrict
    {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩo : IsOpen Ω) (hΩ : Ω.Nonempty) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict Ω)) := by
  obtain ⟨f, hf⟩ := exists_orthonormal_nat_Lp_restrict hΩo hΩ
  intro hfin
  have : FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict Ω)) := hfin
  exact (Module.Finite.not_linearIndependent_of_infinite f) hf.linearIndependent

/-- The Dirichlet solution operator has a `ℕ`-indexed Hilbert basis of positive eigenvectors.
The solution eigenvalues `μ n` tend to zero and the Dirichlet eigenvalues `(μ n)⁻¹` tend to
`+∞`; nonzero eigenspaces are finite-dimensional. The sequence is not claimed to be sorted. -/
theorem CoeffField.exists_nat_dirichletG_eigenbasis
    {d : ℕ} [NeZero d] (c : CoeffField (EuclideanSpace ℝ (Fin d)) volume)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 ≤ R) (hΩ : Ω ⊆ Metric.closedBall x₀ R) (hΩo : IsOpen Ω)
    (hΩne : Ω.Nonempty) :
    ∃ (μ : ℕ → ℝ) (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))),
      (∀ n, c.dirichletG hR hΩ (B n) = μ n • B n) ∧ (∀ n, 0 < μ n) ∧
      Tendsto μ atTop (𝓝 0) ∧ Tendsto (fun n => (μ n)⁻¹) atTop atTop ∧
      ∀ {ν : ℝ}, ν ≠ 0 → FiniteDimensional ℝ
        (Module.End.eigenspace (c.dirichletG hR hΩ).toLinearMap ν) := by
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume.restrict Ω)) :=
    separableSpace_Lp_restrict Ω
  obtain ⟨μ, B, hB, hμlim, hfinite⟩ :=
    exists_nat_eigenbasis_compact_symmetric
      (c.isCompactOperator_dirichletG hR hΩ hΩo) (c.isSymmetric_dirichletG hR hΩ)
      (not_finiteDimensional_Lp_restrict hΩo hΩne)
  have hpos : ∀ n, 0 < μ n := by
    intro n
    exact (c.dirichletG_eigen hR hΩ hΩo (B.orthonormal.ne_zero n) (hB n)).1
  have hμright : Tendsto μ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hμlim, Eventually.of_forall hpos⟩
  have hinv : Tendsto (fun n => (μ n)⁻¹) atTop atTop := by
    change Tendsto μ⁻¹ atTop atTop
    exact hμright.inv_tendsto_nhdsGT_zero
  exact ⟨μ, B, hB, hpos, hμlim, hinv, hfinite⟩

end ConicalKahler.Sobolev
