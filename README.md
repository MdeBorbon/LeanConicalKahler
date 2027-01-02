# ConicalKahlerLean

A Lean 4 formalisation of Kähler metrics with cone singularities along complex divisors,
built on top of the formal proof of the Calabi conjecture
[`wxkj99/calabi-yau`](https://github.com/wxkj99/calabi-yau).

The design document is [`CONICAL_KAHLER_LEAN_API.md`](CONICAL_KAHLER_LEAN_API.md); progress,
open proof obligations and blockers are tracked in [`STATUS.md`](STATUS.md). The plan towards the
Schauder estimates of de Borbon–Edwards is in [`ROADMAP.md`](ROADMAP.md). Issues found in that
paper are recorded in [`PAPER_REVIEW.md`](PAPER_REVIEW.md), with verified errors kept separate from
suspected gaps.

## Main result so far

For every `β > 0`, the standard cone metric with cone angle `2πβ` along `{z₀ = 0}`

```
ω_β = i β² |z₀|^(2β-2) dz₀ ∧ dz̄₀ + i ∑_{j ≥ 1} dz_j ∧ dz̄_j
```

is an (upstream) `KahlerForm` on the open complex manifold `{z₀ ≠ 0} ⊆ ℂⁿ`, and it is Ricci-flat
there:

```lean
ConicalKahler.standardConeForm (β : ConeAngle) :
  KahlerForm n (modelDomain (singleConeWeights β))
ConicalKahler.standardConeForm_coeffMatrix   -- g_{jk̄} = diag(β² |z₀|^(2β-2), 1, …, 1)
ConicalKahler.standardConeForm_ricciFlat     -- (standardConeForm β).IsRicciFlat
```

More generally `ModelConeForm θ` is the normal-crossings model with an independent cone angle
(or none) in each coordinate direction. Coordinates are 0-indexed (`Fin n`), so the singular
coordinate written `z₁` in the usual notation is `z 0` in Lean.

Along an arbitrary smooth divisor `D ⊆ X` (`SmoothDivisor`, given by adapted holomorphic charts),
a Kähler form on `X \ D` has *quasi-isometric* cone angle `2πβ` (`IsConeAlong D β ω₀`) if, in
some adapted chart near each point of `D`, its Hermitian quadratic form is uniformly equivalent to
that of `ω_β`. The form is pulled back to an arbitrary adapted chart by `metricInAdaptedChart`.

* For `0 < β ≤ 1` the condition does not depend on the adapted chart
  (`IsQuasiIsometricCone.forall_chart_of_le_one`).
* For `β > 1` it does: under the shear `(z₀, z₁) ↦ (z₀, z₁ + z₀)` the standard cone metric fails
  the comparison on every neighbourhood (`not_coneComparableIn_shear`). For `β > 1`,
  `IsConeAlong` is therefore an existence-of-compatible-chart condition.
  The smooth-divisor interface for chart changes that preserve the weighted model bounds is
  `ConeAdmissibleChange` (`Cone/AdmissibleChange.lean`): it is an equivalence relation compatible
  with chart restriction and comparison invariance, all changes are admissible for `β ≤ 1`, and
  the shear is not admissible for `β > 1`.
* `IsConeAlong` asserts quasi-isometry only: no tangent-cone uniqueness, asymptotic expansion
  or weighted regularity.

### The model is exactly a flat cone

Transversally, the metric tensor of `ω_β` is *exactly* that of the flat cone of angle `2πβ`, in
covering coordinates. This is an identity, not merely a quasi-isometry.
Write `z₀ = r e^{iθ}` and change variables radially, `ρ = r^β`, `φ = βθ`. Then the transverse
metric becomes `dρ² + ρ² dφ²` with `φ ~ φ + 2πβ` (`transverseConeMetric_polar`). The same holds
for the Riemannian metric `ω_β(·, J·)` of the upstream Kähler form with `ρ = √2 r^β`
(`standardConeForm_polar_riemannian`). The holonomy is the rotation by `2πβ`, and the
circumference is `2πβ` × radius (`coneCircleLength_eq_two_pi_mul_radialLength`).

**What exactly is proved.** These results are *tensor identities* plus *equivariance on covering
coordinates*. The metric tensor of `ω_β`, pulled back by the polar map `(r, θ) ↦ r e^{iθ}`
on `(0, ∞) × ℝ`, is equal to the flat cone tensor `dρ² + ρ² dφ²` pulled back by the radial
change of variables. That change of variables is a diffeomorphism of `(0, ∞) × ℝ` that turns the
deck translation `θ ↦ θ + 2π` into `φ ↦ φ + 2πβ`. The lengths are integrals along explicit curves.
Not formalised:

* the quotient `((0, ∞) × ℝ)/(φ ~ φ + 2πβ)` as a manifold or metric space;
* the induced path-length distance, or the minimality of radial segments;
* the metric completion of `(ℂ \ {0}, g_β)` or the cone vertex.

So there is no independently constructed metric-space isometry, and nothing is stated at the
vertex. Those statements are listed as outstanding in `STATUS.md`.

`perturbedConeForm_isConeAlong` and `perturbedConeForm_not_ricciFlat` give, for every `β`, a form
with quasi-isometric cone angle `2πβ` that is not Ricci-flat, so it is not locally isometric to
the model. Model geometry, strong asymptotic conditions (spec §3.5, not defined) and
quasi-isometry are kept as three separate levels.

### Agreement with upstream `metricInChart`

`metricInAdaptedChart` is the pullback along an arbitrary holomorphic chart. When the adapted
chart is the selected chart it equals the upstream `KahlerForm.metricInChart`
(`metricInAdaptedChart_eq_metricInChart`). In general the two are related by
`metricInChart x z = Aᵀ g^χ Ā` (`metricInChart_eq_metricInAdaptedChart_change`).

### SNC divisors

`SNCDivisor n X ι` has labelled components and SNC charts as in spec §4, and each component is a
`SmoothDivisor` (`SNCDivisor.component`). `IsSNCConeAlong Δ angle ω₀` assigns an arbitrary angle
`angle i > 0` to each label and compares with the *same* `ModelConeForm`, using the chart's local
weights. The smooth case is the one-label case (`isConeAlong_iff_isSNCConeAlong`).

**Chart invariance for `0 < β_i ≤ 1`.** If all cone angles satisfy `β_i ≤ 1`, the SNC condition
does not depend on the SNC charts used: a comparison in one SNC chart at `p` gives a comparison in
any other SNC chart at `p` after shrinking (`SNCConeComparableIn.exists_restrOpen_of_le_one`,
`IsQuasiIsometricSNCCone.forall_chart_of_le_one`).

* The two charts may list the components through `p` in different orders, and the matching goes
  by label (`SNCChart.weightsMatch`).
* The analytic core is one weighted comparison for arbitrary `ConeWeights`
  (`exists_weighted_model_comparison`). The smooth-divisor invariance theorems are now its
  one-label case.

### The Laplacian of the cone models

`laplaceBeltrami ω₀ f` is the Laplace–Beltrami operator of the Riemannian metric `g = ω₀(·, J·)`.
It is the upstream `CalabiYau.Riemannian.ΔG`, reused rather than redefined. For any product of
cones and Euclidean factors,

```
Δ_g f = ∑_j Δ_{z_j} f / (2 w_j),     Δ_{z_j} = ∂²_{x_j} + ∂²_{y_j}
```

(`laplaceBeltrami_modelConeFormOn`). On a cone factor in the coordinates `ρ = |z_j|^β`, `θ`,
the `j`-th term is `½ (F_ρρ + ρ⁻¹ F_ρ + (βρ)⁻² F_θθ)`
(`coordLaplacian_div_modelWeight_conePolar`, `laplaceBeltrami_standardCone_polar`). The factor `½`
is the normalisation `g = 2q`.

The following are harmonic:
- `ρ^{k/β} cos kθ` and `ρ^{k/β} sin kθ` (`coneHarmonicCos_polar_eq_zero`). These are `Re z^k`
  and `Im z^k`, which are harmonic for every Kähler form (`laplaceBeltrami_re_pow_eq_zero`).
- Differences of the squared radial coordinates `ρ_a² − ρ_b²` (`laplaceBeltrami_potentialTerm_sub`).
- `log |z_j|²` (`laplaceBeltrami_log_coordNormSq_eq_zero`).

Homogeneity, cone dilations and derivative estimates are in `ConicalKahler/Laplacian/ConeHarmonic`
and `ConicalKahler/Cone/Dilation`.

### Real cone models and the operators `𝒟₂`

The Schauder estimates are formulated in the paper's **real coordinates**. A cone factor point
is `w = r e^{iθ} ∈ ℝ²`, with `θ ∈ ℝ/2πℤ` the same angle as on the Kähler side. These coordinates
are globally defined, unlike the flat developing coordinates `r e^{iβθ}`
(`developing_add_two_pi_ne`).

* `RealConeModel κ ι = ℝ^{(Fin 2 × κ) ⊕ ι}`: cone factors indexed by `κ`, Euclidean coordinates by
  `ι`. Its dimension is `2#κ + #ι`, which can be odd.
* The model metric `g = ∑_a (dr_a² + β_a² r_a² dθ_a²) + ds²` (`productConeMetric`) satisfies
  `b²|v|² ≤ g(v) ≤ |v|²` when `b ≤ β_a ≤ 1`. Its Gram matrix has determinant `∏ β_a²`, and the
  Riemannian volume is `(∏ β_a)` times Lebesgue measure (`productConeVolume_eq`).
* **Cone distance.** `coneDist β` is the distance of the Euclidean cone over a circle of length
  `2πβ`: `d² = r² + s² − 2rs cos(min(β∠, π))`. `ConeTwo β` and `ConeProduct β ι` (the `L²`
  product, via Mathlib's `PiLp`) are metric spaces. We prove:
  - the comparison `b|p − q| ≤ d(p, q) ≤ |p − q|`, and ball inclusions;
  - that balls centred at the vertex are Euclidean balls;
  - that dilations scale `d`;
  - that `d` induces the Euclidean topology;
  - that locally `d` is the flat distance in developing coordinates;
  - that `d` is the infimum of `g`-lengths of `C¹` curves (`coneDist_eq_sInf_curveLength`;
    product version `coneProduct_dist_eq_sInf_prodLength`).

  **This distance is formally defined.** It is proved to be the infimum of `g`-lengths of `C¹`
  (respectively piecewise-`C¹`) curves in `Real/LengthDistance.lean`, and its restriction to the
  punctured cone / regular product part is the intrinsic length metric there, whose metric
  completion is `ConeTwo`/`ConeProduct` (`Real/PuncturedCompletion.lean`).
* **Bridge.** `ConeWeights.realChart` (`z ↦ |z|^{β-1} z` on cone directions) maps the Kähler
  model to the real model. Under this map the Hermitian form of the Kähler model is the pull-back
  of `g`. The Riemannian metric `ω(·, J·)` is **twice** that pull-back, and
  `laplaceBeltrami = ½ Δ_β` (`ConeWeights.modelConeForm_apply_I_smul_eq_two_mul`,
  `laplaceBeltrami_eq_half_coneLaplacian`).
* **`𝒟₂`** (`D2Op`) lists exactly the coordinate operators of the paper (p. 2). The pure conical
  ones are included only when `β_a < 1/2`.
  - For `β_a ≥ 1/2` every `D ∈ 𝒟₂` annihilates the harmonic functions of one factor
    (`D2Op.apply_factor_eq_zero`).
  - The examples on p. 3 are sharp (`sharp_holderExponent`). For `α` above `1/β − 1`
    (`β ≥ 1/2`) or `1/β − 2` (`β < 1/2`), some `D ∈ 𝒟₂` maps a harmonic function to a function
    that is not `α`-Hölder near the vertex.

### Sobolev spaces and weak solutions

`ConicalKahler/Sobolev/` sets up the `L²` theory that the Schauder estimates start from.
- `W^{1,2}(Ω)` and `W^{1,2}_0(Ω)` are Hilbert spaces of pairs `(u, ∇u)` (`W12`, `H01`).
- The Friedrichs–Poincaré inequality is `norm_fst_le_of_mem_H01`.
- For any symmetric, measurable, uniformly elliptic coefficient field (`CoeffField`):
  - weak solutions of `-div(A∇u) = f` exist and are unique in `W^{1,2}_0` (Lax–Milgram,
    `existsUnique_H01_isWeakSolution`);
  - the Caccioppoli inequality holds (`caccioppoli`).
- The cone Laplacian in the paper's real coordinates is the case `A = g⁻¹` (`coneCoeff`). In real
  coordinates `g⁻¹` is the paper's metric with angles `1/β_a`.
- The codimension-two singular set has zero capacity: test functions supported off it are dense
  in `W^{1,2}_0` (`dense_testSubmodule_regular`).

### Compactness, harmonic approximation, scaling and spectral theory

- **Bridges** with the geometric theory:
  - `div(g⁻¹∇u)` is the paper's Laplacian at regular points (`divergence_coneInvOp_gradient`);
  - the intrinsic `W^{1,2}` norm defined by `g` and `dV_g` is equivalent to the Euclidean one
    (`intrinsicNormSq_bounds`).
- **Rellich**: `W^{1,2}_0(Ω) ↪ L²(Ω)` is compact (`isCompactOperator_H01_fst`). This reuses
  upstream's Rellich–Kondrachov theorem through the bridge `memW01p_of_mem_H01`.
- **Harmonic approximation** (the paper's Lemma 2.4):
  - harmonic replacement gives an explicit `δ`, uniform in the centre, also on cone balls
    (`harmonic_approximation`, `cone_harmonic_approximation`);
  - the paper's compactness argument is `exists_tendsto_of_approx_solutions` and
    `harmonic_approximation_of_compactness`.
- **Scaling**:
  - dilations of weak solutions (`CoeffField.IsWeakSolution.dilate`);
  - the dilation invariance of `g⁻¹` and of the scaled norms;
  - the scaled Caccioppoli inequality (`exists_caccioppoli_ball_scaled`).
- **The spectral theorem for the Dirichlet problem**: the solution operator is compact, symmetric,
  positive and injective, and its eigenspaces span `L²(Ω)` (`CoeffField.dirichletG_eigenspaces_dense`);
  it has an `ℕ`-indexed Hilbert basis of eigenvectors with eigenvalues `μ_n → 0`
  (`CoeffField.exists_nat_dirichletG_eigenbasis`, `SpectralSequence.lean`), and the sequence can
  be rearranged to be antitone with finite upper level sets
  (`CoeffField.exists_sorted_dirichletG_eigenbasis`, `SortedSpectralSequence.lean`).

### Weak harmonic functions on the models

- **Classical and weak solutions.**
  - A function that is `C²` off the singular set `S`, with `u, ∇u ∈ L²`, and solves `-Δu = f`
    classically there is a weak solution on all of `Ω`, including near `S`
    (`cone_isWeakSolution_of_classical`).
  - Conversely, such a weak solution satisfies the equation pointwise
    (`cone_classical_of_isWeakSolution`).
  - `S` is removable for `W^{1,2}` (`mem_W12_of_regular`, `classicalPair_mem_W12`).
- **The explicit harmonic functions are weakly harmonic** on every bounded open set:
  - `r^{k/β} cos kθ` and `r^{k/β} sin kθ` (for `β ≤ k`), the coordinates `s_i`, and the harmonic
    quadratics (`IsClassicalHarmonic.isWeakSolution`);
  - in particular the span of the paper's list of `𝓗_{≤2}` (`explicitH2`).
- **Corollary 3.5** for the span of the paper's list: every `D ∈ 𝒟₂` maps it to constants `τ`
  with `|τ| ≤ C ‖P‖_{L²(B_1)}` (`corollary_3_5`). That this span is all of `𝓗_{≤2}` (Prop. 3.4) is
  not proved.
- **Energy uniqueness**, which replaces the maximum principle in Lemma 3.3: a weakly harmonic
  function in `W^{1,2}_0` vanishes (`eq_zero_of_isWeakSolution_zero_of_mem_H01`).
- **Rotations of the cone factors**:
  - they preserve the weak formulation (`cone_isWeakSolution_rot`);
  - the Dirichlet problem is rotation-symmetric (`cone_dirichlet_rot_invariant`);
  - the Dirichlet solution operator commutes with them (`dirichletG_isoLp`).
- **Fourier modes in `θ_a`**:
  - the modes of a weak solution are weak solutions (`isWeakSolution_angMode`);
  - they transform like `cos kθ` and `sin kθ` (`rotLp_cosCoeff`);
  - a function is determined by its modes (`eq_zero_of_modes_eq_zero`);
  - they are orthogonal and expand every `f ∈ L²(Ω)` (`fourierMode_parseval`,
    `fourierMode_expansion`).

### The link and Lemma 3.3

These results hold for every **conical** coefficient field on `ℝ^d` (`A(tx) = A(x)`,
`A(x) x = x`; `CoeffField.IsConical`), and in particular for the cone Laplacian
(`coneCoeff_isConical`).

- **Polar coordinates** on `ℝ^d` (`integral_polar_iter`), from Mathlib's
  `homeomorphUnitSphereProd`.
- **Lemma 3.1** (`link_spectral`, `cone_link_spectral`). `L²` of the link has a Hilbert basis of
  eigenfunctions of `-Δ_ḡ`, with eigenvalues `λ_i ≥ 0` and finitely many below any bound. The link
  is the unit sphere. Its Sobolev space `linkW12` is defined by homogeneous extension to shells,
  and it embeds compactly into `L²` (`isCompactOperator_linkFst`).
- **Homogeneous harmonic functions** (§3.2):
  - if `φ` is a link eigenfunction with `λ = δ(δ + d − 2)`, then `ρ^δ φ` is weakly harmonic off
    the vertex (`homogeneous_harmonic`);
  - for `δ ≥ 0` and `d ≥ 2` it is weakly harmonic on balls through the vertex
    (`homPair_isWeakSolution`, by vertex removability `isWeakSolution_of_punctured`).
- **Lemma 3.3** (`expansion`, `cone_expansion`). For `d ≥ 2`, every weakly harmonic
  `u ∈ W^{1,2}(B_1)` is the `L²(B_1)`-sum `∑ a_i ρ^{δ_i} φ_i` of mutually orthogonal, weakly
  harmonic, homogeneous functions of degrees `δ_i ≥ 0`.
  - The proof uses neither the maximum principle (`PAPER_REVIEW.md` S2) nor Frobenius theory.
  - Instead, the Wronskian identity (`wronskian`) tested with radial functions gives the radial
    ODE `u_φ(r) = C r^δ` (`rayCoeff_eq`), and Parseval on spheres gives convergence.
- **Also proved elsewhere:** multiplicity one of `λ = 0` (`Sobolev/LinkEigenZero.lean`);
  `L²` convergence and Parseval of the Fourier modes in `θ_a` (`Sobolev/FourierParseval.lean`).

### Completeness of `𝓗_{≤2+α}` (Proposition 3.4)

- **Harmonic cone polynomials.**
  - These are the functions `∏_a r_a^{k_a/β_a} (cos | sin)(k_a θ_a) · h(r², s)` with `h` killed by
    a formal Laplacian (`conePoly`, `formalLap`).
  - They are homogeneous (`conePoly_smul_point`) and weakly harmonic for `β_a ≤ 1`
    (`isClassicalHarmonic_conePoly`).
  - The identity `Δ conePoly(p) = conePoly(L_q p)` is proved from a product rule for the polar
    Laplacian (`paperLaplacian_conePoly`).
- **Fischer decomposition** `p = ∑ ρ^{2j} h_j` with `h_j` harmonic (`fischer`), from the identity
  `L_q(ρ² p) = ρ² L_q p + (4m + C₀) p`.
- **Density on the link.** Restrictions of cone polynomials are dense in `C(S)` and `L²(S)`
  (`dense_linkPolySpan`, `dense_span_linkPolyLp`). The proof is Stone–Weierstrass, with a product
  formula for angular modes and the univariate Weierstrass theorem.
- **Completeness.**
  - Homogeneous harmonic functions of different degrees have orthogonal link functions
    (`inner_eq_zero_of_degree_ne`, from the radial ODE of Lemma 3.3).
  - Hence every weakly harmonic `u ∈ W^{1,2}(B_1)` homogeneous of degree `δ` is a harmonic cone
    polynomial of degree `δ` (`cone_homogeneous_mem_span`).
- **Proposition 3.4** (`prop_3_4`, `0 < β_a < 1`).
  - Homogeneous harmonic functions of degree `≤ 2` lie in the span of the paper's list.
  - There are none of degree in `(2, 2 + μ)`.
  - Consequently every term of the Lemma 3.3 expansion has degree `≤ 2` or `≥ 2 + μ`
    (`cone_expansion_prop_3_4`).
  - Corollary 3.5 holds for `𝓗_{≤2}` (`corollary_3_5_homogeneous`).
- No Sturm–Liouville or Frobenius theory is used (`PAPER_REVIEW.md` S7).

### Decay at the vertex (Lemmas 4.2, 4.3, 2.7)

- **Lemma 4.2** (`vertex_monotone`, `cone_vertex_monotone`). A weakly harmonic function orthogonal
  to the homogeneous harmonic functions of degree `< D` satisfies
  `‖u‖_{B_{ρ₁}} ≤ (ρ₁/ρ₂)^D ‖u‖_{B_{ρ₂}}`. For the cone, orthogonality to `𝓗_{≤2}` gives
  `D = 2 + μ`.
- **Projection onto `𝓗_{≤2}`** (`cone_vertex_decay`): `‖h − Πh‖_{B_ρ} ≤ ρ^{2+μ} ‖h‖_{B_1}`.
- **Lemma 4.3** near the vertex (`cone_decay_near_vertex`), via dilation invariance of `𝓗_{≤2}`
  and vertex monotonicity on every `B_R`.
- **Lemma 2.7** for abstract ball families (`sum_increments`), instantiated for Euclidean balls.

### Schauder estimates on products of cones (Theorem 1.1)

The main theorem of M. de Borbon and G. Edwards, *Schauder estimates on products of cones*, is
proved as `ConicalKahler.Sobolev.theorem_1_1` (statement `SchauderEstimate` in
`ConicalKahler/Schauder/Statement.lean`):

```lean
ConicalKahler.Sobolev.theorem_1_1 :
  ∀ {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d],
  2 ≤ d → ∀ (β : κ → ConeAngle), (∀ a, (β a).beta < 1) →
  ∀ (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ},
  μ ≤ 1 → (∀ a, μ ≤ holderExponentBound (β a).beta) → 0 < α → α < μ →
  SchauderEstimate β e α
```

The estimate holds on every cone ball `B(x,ρ)` with `0 < ρ ≤ 1/2` for every
`D ∈ 𝒟₂`, in the Campanato form with the cone distance; the constants depend only on `β`, `d`,
`μ`, `α`. (Estimate (1.2) of the paper cannot hold uniformly for all `0 < ρ < 1`; the
counterexample is recorded in `PAPER_REVIEW.md` §C′. The corrected estimate for any fixed
`0 < ρStar < 1`, with constant depending on `ρStar`, is proved in
`ConicalKahler/Schauder/RadiusUpgrade.lean` as `theorem_1_1_upTo` with statement
`SchauderEstimateUpTo`; `schauderEstimateUpTo_half_iff` proves that at `ρStar = 1/2` it is
exactly the frozen `SchauderEstimate`.) The unrestricted statement with `0 < ρ < 1` is formally
refuted by `ConicalKahler.Sobolev.M9Radius.not_unrestrictedSchauderEstimate_betaHalf` in
`ConicalKahler/Schauder/RadiusCounterexample.lean` (on `C_{1/2} × ℝ²` with
`u_N = exp(N(s-2)) cos(Nt)` and `D = ∂_s²`). The pointwise version for the whole unit ball is
`ConicalKahler.Sobolev.M5Pointwise.pointwise_schauder_extension` in
`ConicalKahler/Schauder/PointwiseSchauder.lean`: for every `D ∈ 𝒟₂` it produces an
`α`-Hölder function on all of `B₁` that agrees with `D.eval U` on regular points and a.e.,
equals the unique Campanato constant at every centre (identified by shrinking Euclidean-ball
averages), and satisfies the local Campanato estimate with the pointwise Hölder coefficient of
`f`.

The proof is in `ConicalKahler/Schauder/` and uses none of the literature regularity inputs of
§5 of the paper. Its main steps are:
- **Vertex expansion and regularity**: `vertex_expansion`, `contDiffOn_of_expansion`,
  `explicitH2_bounds`; `exists_isRep` and `IsRep.contDiffOn_three` by induction on the number of
  cone factors (`Euclid.lean`, `Regularity.lean`), using rotations and flattening
  (`flatten_transport`, `flatten_ball`, `eval_flatten`); all-order bootstrap to `C^∞` off `S`
  (`InteriorSmooth.lean`).
- **Pointwise bounds**: `harmonic_bound` and `harmonic_holder` (`HarmonicBound.lean`,
  `HarmonicHolder.lean`), by induction: far from the singular set flatten a cone factor; near it
  subtract the degree-`≤2` vertex expansion and use `explicitH2_bounds`.
- **Bochner on products of cones**: `product_bochner` (`ProductBochner.lean`), a boundary-free
  Bochner inequality on the regular set (`integral_divergence_eq_zero`, `circle_inequality`).
- **Proposition 5.1 key step**: `Prop51.lean` proves `proposition_5_1_key_step` for a fixed
  product cone: for every `0 < α < μ` there are `λ ∈ (0,1)`, `δ, η₀ > 0` and `C ≥ 0` such that
  any weak solution on `B(x,1)` with `x` within `η₀` of the vertex, forcing scaled norm `< δ` and
  solution scaled norm `≤ 1`, is approximated on `B(x,λ)` to order `λ^(2+α)` by some
  `P ∈ explicitH2` with uniformly bounded scaled norm on `B(x,1)`.
- **Factorwise Bochner cutoff**: `DivergenceFactor.lean` proves for each cone factor the flux
  identity `div W = (Δ_a v)² − |H_a|²`, the pointwise bound `|W|_g ≤ |H_a| |∇_a v|`, and the
  integrated cutoff inequality
  `∫ ψ² |H_a|² ≤ 2 ∫ ψ² (Δ_a v)² + 4 ∫ |∇_a ψ|² |∇_a v|²`
  (`integrated_cutoff_inequality`, `integrated_cutoff_inequality_lap`).
- **Weak covariant Hessian object**: `WeakCovariantHessian.lean` defines `WeakFrameGradient`
  and `WeakCovariantHessian` through the orthonormal-frame/`adjFrame` pairing, and proves
  uniqueness, locality, symmetry, agreement with `orthHess` for classical representatives, and
  the trace identity. This is the weak object; existence and the `L²` estimate for arbitrary weak
  solutions are separate obligations.
- **W^{1,2} intrinsic weak Hessian**: `IntrinsicWeakHessian.lean` defines `IsWeakHessianOn`
  (with `IsWeakFrameGradOn` and `IsWeakHessianOn`), proves that `W^{1,2}` data induce weak frame
  derivatives, uniqueness and locality on open sets, symmetry, the trace identity with the
  weak-solution sign convention, agreement with `orthHess` for classical representatives, and
  local exactness on open regular subsets.
- **Approximation and weak `𝒟₂` derivatives**: `Approximation.lean` constructs smooth
  right-hand-side approximations `F_j → F` vanishing near the singular strata, the residual
  corrections `v_j = v − G(F − F_j) → v` in `W^{1,2}` with `C^∞` representatives off the
  singular set (`m4_exists_approx_data`), and proves that every `D ∈ 𝒟₂` has an `L²`
  representative satisfying the distributional pairing identity and the `hessian_bound` estimate
  without assuming an `IsRep` witness (`m4_exists_weak_D2Op`).
- **Local intrinsic Hessian estimate (Proposition 2.5, Euclidean-ball form)**: `Prop25.lean`
  proves `m4_exists_weak_covariant_hessian_structure`: for `2 ≤ d`, cone angles `β_a < 1` and
  every weak solution on `ball (coordIso e p) R` with `L²` right-hand side, there are
  `0 < c ≤ 1/4`, an `L²` weak frame gradient `G` and a genuine
  `WeakCovariantHessian β (ball p (c*R)) (fun y => v.fst (coordIso e y)) G`, with
  componentwise bound `∫_{ball p (c*R)} |H_ij|² ≤ C(‖F‖² + R⁻⁴‖v.fst‖²)` and the
  distributional adjoint pairing `∫ H_ij φ = ∫ u adjHess_ij φ` against every `RegularTest`.
  Supporting results are `m4_smooth_pair_hessian_bound`, `m4_integrated_cutoff_local`,
  `m4_factor_hessian_bound`, `m4_exists_weak_covariant_hessian`,
  `m4_exists_weak_frame_gradient_quarter` and `weakCovariantHessian_of_adjoint`.
- **Ratio-two cone-ball intrinsic Hessian estimate**: `Prop25ConeBall.lean` upgrades the local
  estimate to cone balls `B(p, R) ⊂ B(p, 2R)` for the same hypotheses.
  `m4_exists_weak_covariant_hessian_coneBall_ratio_two` gives a `WeakCovariantHessian` on
  `(coordIso e) ⁻¹' B(p, R)` from weak-solution data on `B(p, 2R)`, with componentwise and
  full-frame-norm `L²` bounds `C(∫_{B(p,2R)} F² + R⁻⁴∫_{B(p,2R)} v²)`, uniformly in the centre
  and radius. `m4_prop_2_5_coneBall_scaled` and `m4_prop_2_5_coneBall_unscaled` are the scaled
  and unscaled Proposition 2.5 corollaries, and
  `m4_exists_weak_covariant_hessian_coneBall_adjoint` the adjoint pairing on cone balls. The
  proof uses a uniform finite Euclidean grid cover, a smooth partition of unity, restriction of
  the local estimate and a.e. alignment of the patched weak Hessian.
- **Mixed-stratum vanishing (Remarks 5.2 and 5.3)**: `MixedStratumVanishing.lean` proves the
  mixed-derivative vanishing of Remark 5.2 on every partial stratum (`IsMixedD2`, `MixedAtCone`,
  `eval_flatten_mixed_noFirst`, `harmonic_partial_mixed_zeroBound`,
  `weak_partialStrata_campanatoConstant_eq_zero`, `weak_partialStrata_continuousRep_eq_zero`,
  and the cone-ball interface `schauder_partialStrata_mixed_campanatoConstant_eq_zero`). It also
  proves the Remark 5.3 partial first-order package: `D1Op`, `D1Op.IsNormalAt`,
  `NiceNormalFirstOrder`, `explicitH2_normalFirstOrder_bound_unit`,
  `explicitH2_normalFirstOrder_bound`, `explicitH2_normalFirstOrder_bound_center`,
  `explicitH2_normalFirstOrder_tendsto_zero_at_stratum` and
  `harmonic_commonVertex_firstOrder_zeroBound`. The full weak-solution first-order Schauder
  estimate for non-harmonic data with Hölder `f`, and normal first-derivative vanishing on
  partial strata for general weak solutions, are not formalised there.
- **Uniform `L²` Hessian bound**: `hessian_bound` (`HessianBound.lean`), for every `D ∈ 𝒟₂` and
  centre `p`, `∫_{B(p,cR)} |D U|² ≤ C(‖F‖² + R⁻⁴‖v‖²)`. At a vertex it applies
  `product_bochner` to a radial cut-off of `U`; the general `L²` right-hand side passes by smooth
  approximation and `H¹₀` residual solutions. Far and near points use flattening and
  `HessianBoundAt.of_subball`.
- **Small radii and Theorem 1.1**: `schauder_small_radii` and `integral_eval_sq_half_ball`
  (`Main.lean`, `SmallRadiiAssembly.lean`) use `telescope` after subtracting a quadratic
  correction, `hessian_bound` for the `H¹₀` pieces, `harmonic_holder` for the harmonic pieces, and
  a fixed finite net for the remaining radii up to `1/2`.
- **Fixed-radius correction**: `m7_integral_eval_sq_ball` (`RadiusUpgrade.lean`) generalises the
  finite-net `L²` bound to every fixed cone-ball radius `r < 1`; `theorem_1_1_upTo` proves
  `SchauderEstimateUpTo β e α ρStar` for every fixed `0 < ρStar < 1` (constant depending on
  `ρStar`), and `schauderEstimateUpTo_half_iff` identifies the case `ρStar = 1/2` with the frozen
  `SchauderEstimate`.
- **Pointwise whole-ball extension**: `pointwise_schauder_extension` (`PointwiseSchauder.lean`)
  gives, for every `D ∈ 𝒟₂`, an `α`-Hölder extension `g_D` on `B₁` agreeing with `D.eval U` on
  regular points and a.e., with uniform sup/Hölder bounds, unique Campanato constant at every
  centre via Euclidean-ball averages, and the local Campanato estimate with the pointwise Hölder
  coefficient of `f`.
- **Radius counterexample**: `not_unrestrictedSchauderEstimate_betaHalf` (`RadiusCounterexample.lean`)
  proves that the estimate cannot hold uniformly for all `0 < ρ < 1` on `C_{1/2} × ℝ²`, by the
  explicit harmonic family `u_N = exp(N(s-2)) cos(Nt)` with `D = ∂_s²` and
  `x_N = (0, 1-1/N, 0)`, `ρ_N = 1-1/N`.

`ConicalKahlerTest/Schauder.lean` instantiates `theorem_1_1` on `C(S¹_{4π/3}) × ℝ` with
`μ = 1/2` and `α = 1/4`. `ConicalKahlerTest/SchauderSpecialisations.lean` adds concrete
instances for `β = 2/3`, the borderline `β = 1/2`, `β = 1/3 < 1/2`, a two-cone product with
`β = (1/2, 1/3)` and intersecting strata, the purely Euclidean case, and explicit nonvertex and
intersection `HessianBoundAt` centres; `ConicalKahlerTest/IntrinsicHessianSpecialisations.lean`
checks the intrinsic-frame Hessian and `𝒟₂` dictionary values at `β = 2/3, 1/2, 1/3, 1` and the
divergent linear-coordinate Hessian integrals. `scripts/AxiomAudit.lean` verifies that all 6661
`ConicalKahler.*` declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
Issues of the paper and the new proof are described in `PAPER_REVIEW.md` (§C′).

## Normalisation conventions

We use the upstream conventions without change.

* A real `(1,1)`-form is written `ω = i ∑_{j,k} g_{jk̄} dz_j ∧ dz̄_k`, and
  `ContinuousAlternatingMap.coeffMatrix` returns the Hermitian matrix `(g_{jk̄})`.
  For example the Euclidean form `i ∑ dz_j ∧ dz̄_j = 2 ∑ dx_j ∧ dy_j` has coefficient matrix `1`
  (`complexHessian_normSq`).
* The Riemannian metric is `g(u, v) = ω(u, Jv)` with `J v = i v`. Hence
  (`IsOneOne.apply_I_smul`)

  ```
  g(v, v) = ω(v, Jv) = 2 ∑_{j,k} g_{jk̄} v_j v̄_k .
  ```

  The **Riemannian quadratic form is twice the Hermitian coefficient quadratic form.** The model
  quantity `modelConeQuadratic θ z v = ∑_j w_j(z) |v_j|²` is the *Hermitian* one, and
  `modelConeForm_apply_I_smul` states `ω_θ(v, Jv) = 2 · modelConeQuadratic θ z v`. All cone
  comparison conditions are formulated with the Hermitian quadratic forms on both sides, so the
  factor `2` cancels; mixing a Hermitian and a Riemannian quantity would be a factor-two error.
* `i∂∂̄|z|^(2β) = β² |z|^(2β-2) i dz ∧ dz̄` on `ℂ*` (`radialCoeff_rpow`). This is why the potential
  `|z₀|^(2β) + ∑_{j≥1} |z_j|²` produces exactly `ω_β`.

## Layout

| File | Content |
|---|---|
| `ConicalKahler/Analysis/DDBarLocal.lean` | germ locality and additivity of `ddbar` |
| `ConicalKahler/Analysis/RadialHessian.lean` | complex Hessian of `∑_j g_j(|z_j|²)` |
| `ConicalKahler/Manifold/OpenSubset.lean` | charts and `i∂∂̄` on open subsets of `ℂⁿ` |
| `ConicalKahler/Cone/Weights.lean` | `ConeAngle`, `ConeWeights`, model domain, weights, quadratic form, matrix |
| `ConicalKahler/Cone/Model.lean` | `ModelConeForm` and its coefficient matrix |
| `ConicalKahler/Cone/ModelRicci.lean` | Ricci-flatness of the model |
| `ConicalKahler/Cone/Standard.lean` | the standard cone metric `ω_β` along `{z₀ = 0}` |
| `ConicalKahler/Divisors/AdaptedChart.lean` | `DivisorChart`, `SmoothDivisor`, complement, coordinate hyperplane |
| `ConicalKahler/Cone/ChartMetric.lean` | metric in an arbitrary adapted chart; positivity; chart-change law |
| `ConicalKahler/Cone/Comparison.lean` | `IsQuasiIsometricCone` / `IsConeAlong`; shrinking; the model is conical |
| `ConicalKahler/Analysis/HyperplaneMaps.lean` | estimates for holomorphic maps sending `{ζ_a = 0}` into `{z_b = 0}` |
| `ConicalKahler/Cone/WeightedComparison.lean` | comparison of cone models under hyperplane-matching coordinate changes (angles `≤ 1`) |
| `ConicalKahler/Cone/SNCChartInvariance.lean` | SNC chart invariance for `0 < β_i ≤ 1`, with permuted components |
| `ConicalKahler/Cone/ChartInvariance.lean` | smooth-divisor chart invariance for `0 < β ≤ 1` (one-label case) |
| `ConicalKahler/Cone/AngleRestriction.lean` | the shear test: failure for `β > 1`, success for `β ≤ 1` |
| `ConicalKahler/Cone/AdmissibleChange.lean` | cone-admissible changes of adapted charts (`β > 1`): equivalence relation, restriction, `ConeComparableIn` invariance, `β ≤ 1` reduction, shear not admissible |
| `ConicalKahler/Cone/SNCAdmissibleChange.lean` | SNC cone-admissible chart changes, SNC restriction/transport, open-subset SNC cone condition |
| `ConicalKahler/Cone/Kahler.lean` | `ConeKahlerForm`, Kähler–Einstein equation on `X \ D` |
| `ConicalKahler/Cone/Restriction.lean` | restriction/transport: Ricci-form naturality, Kähler–Einstein restriction, open-subset cone condition `IsConeAlongOn`, `ConeKahlerFormOn` |
| `ConicalKahler/Cone/FlatCone.lean` | polar coordinates, radial change, isometry with the flat cone, holonomy, lengths |
| `ConicalKahler/Analysis/RadialCalculus.lean` | rules for computing `g' + s g''` |
| `ConicalKahler/Cone/Separable.lean` | Kähler forms `i∂∂̄ ∑ g_j(|z_j|²)` and their Ricci forms |
| `ConicalKahler/Cone/QuasiIsometricExample.lean` | a quasi-isometric cone metric that is not Ricci-flat |
| `ConicalKahler/Cone/Asymptotic.lean` | uniform asymptotic cone condition `IsAsymptoticCone`; model and perturbed form asymptotic; identity-chart strictness example |
| `ConicalKahler/Manifold/HolomorphicChart.lean` | `HolChart`: holomorphic charts outside the selected atlas |
| `ConicalKahler/Cone/SelectedChart.lean` | agreement with upstream `metricInChart`; transformation law |
| `ConicalKahler/Divisors/HolomorphicSection.lean` | holomorphic regular section → smooth divisor: local normal form `χ x 0 = F x`, `smoothDivisor_of_regularHolomorphicSection` |
| `ConicalKahler/Divisors/SNC.lean` | `SNCChart`, `SNCDivisor`, components, local weights, coordinate SNC |
| `ConicalKahler/Cone/SNCComparison.lean` | SNC cone condition, SNC model, smooth case as specialization |
| `ConicalKahler/Cone/Dilation.lean` | cone dilations; homothety `q ↦ λ² q` of every product of cones |
| `ConicalKahler/Laplacian/Polar.lean` | `Δ_{z_j}` in polar and cone coordinates; second-order chain rule |
| `ConicalKahler/Laplacian/Model.lean` | `laplaceBeltrami`; Laplacian of products of cones; harmonic functions |
| `ConicalKahler/Laplacian/ProductNormalization.lean` | `laplaceBeltrami = ½ paperLaplacian` for the full product in real coordinates |
| `ConicalKahler/Laplacian/IntrinsicHessian.lean` | polar/orthonormal-frame intrinsic Hessian: Christoffel symbols, symmetry, trace = `paperLaplacian`, formulas (4.1)–(4.2) for `Re y_a` |
| `ConicalKahler/Laplacian/IntrinsicHessianOps.lean` | dictionary `𝒟₂` ↔ orthonormal-frame intrinsic Hessian components, mixed terms, `C²` symmetric order, §S1 identities |
| `ConicalKahler/Laplacian/LocalisedBochner.lean` | pointwise localised Bochner divergence identity (audit (5.1)) on the regular part of a single 2D cone |
| `ConicalKahler/Laplacian/ConeHarmonic.lean` | `ρ^{k/β} cos kθ`, `ρ^{k/β} sin kθ`: harmonicity, homogeneity, derivative bounds |
| `ConicalKahler/Real/ConeFactor.lean` | one cone factor in the paper's real coordinates: metric, Gram determinant, `realConeChart` bridge |
| `ConicalKahler/Real/ConeDistance.lean` | hinges, the cone distance, `ConeTwo` metric space, Euclidean comparison |
| `ConicalKahler/Real/Product.lean` | `RealConeModel`, product metric, volume, `ConeProduct` metric space, balls |
| `ConicalKahler/Real/ConeCompletion.lean` | completeness and metric completion of the cone/product metrics |
| `ConicalKahler/Real/ConeBallGeometry.lean` | Appendix A.1 single-cone ball: opposite-ray threshold, developing bijection and centre-distance formula, isometry under `R < βd`, counterexample to pairwise isometry under `R < oppositeDist` |
| `ConicalKahler/Real/LengthDistance.lean` | `coneDist` and `ConeProduct` as infima of `g`-lengths of `C¹` / piecewise-`C¹` curves |
| `ConicalKahler/Real/RadialMinimizing.lean` | radial segments in the 2D cone are minimizing for `coneDist` |
| `ConicalKahler/Real/PuncturedCompletion.lean` | length metric on the punctured cone / regular product part and its metric completion |
| `ConicalKahler/Real/D2.lean` | polar coordinates, `pd`, `Δ_β`, `D2Op` (`𝒟₂`), harmonic examples, Hölder sharpness |
| `ConicalKahler/Real/RadialHolder.lean` | global `γ`-Hölder continuity of `r^γ cos θ` for the cone distance |
| `ConicalKahler/Real/Bridge.lean` | Kähler model → real model; `ω(v, Jv) = 2 g_paper` |
| `ConicalKahler/Real/BridgeWhole.lean` | whole-chart `fderiv` of `ConeWeights.realChart` |
| `ConicalKahler/Real/Normalisation.lean` | `laplaceBeltrami = ½ Δ_β` in the paper's coordinates |
| `ConicalKahler/Sobolev/H1.lean` | test functions, `W^{1,2}`, `W^{1,2}_0` as Hilbert spaces of pairs, Friedrichs–Poincaré |
| `ConicalKahler/Sobolev/Elliptic.lean` | coefficient fields, Dirichlet form, weak solutions, Lax–Milgram existence and uniqueness |
| `ConicalKahler/Sobolev/Caccioppoli.lean` | cut-offs in `W^{1,2}_0` (upstream mollification), Caccioppoli inequality |
| `ConicalKahler/Sobolev/ConeLaplacian.lean` | `g⁻¹` of the real cone models as a coefficient field; cone versions of the estimates |
| `ConicalKahler/Sobolev/Capacity.lean` | logarithmic cut-offs, zero capacity of the singular set, density |
| `ConicalKahler/Sobolev/LogCutoffEnergy.lean` | explicit `O(1/n)` energy bound for the all-strata logarithmic cut-off and small-energy limits on fixed balls |
| `ConicalKahler/Sobolev/LogCutoffLaplacian.lean` | Euclidean coordinate Laplacian and gradient of the product logarithmic cutoff: explicit `O(1/n)` L¹ bound and limits to 0 on fixed balls |
| `ConicalKahler/Sobolev/LogCutoffLaplacianFinset.lean` | the same L¹ Laplacian and gradient bounds/limits for an arbitrary `Finset κ` of cutoff factors |
| `ConicalKahler/Sobolev/ConeCutoffLaplacian.lean` | cone divergence-form Laplacian of the cutoff equals the Euclidean coordinate Laplacian at regular points; Lebesgue and `coneVolume` L¹ bounds and limits |
| `ConicalKahler/Sobolev/Restrict.lean` | restriction to subdomains, smooth cut-off functions |
| `ConicalKahler/Sobolev/Rellich.lean` | bridge to upstream `MemW01p`, Rellich compactness, compact embedding |
| `ConicalKahler/Sobolev/Intrinsic.lean` | metric gradient, `dV_g` on `ℝ^d`, intrinsic `W^{1,2}` norm and its equivalence |
| `ConicalKahler/Sobolev/HarmonicApprox.lean` | harmonic replacement, Lemma 2.4, compactness of approximate solutions |
| `ConicalKahler/Sobolev/ConeApprox.lean` | cone balls in `ℝ^d`, Lemma 2.4 uniformly in the centre |
| `ConicalKahler/Sobolev/Divergence.lean` | `div(g⁻¹∇u)` equals the paper's Laplacian at regular points |
| `ConicalKahler/Sobolev/Scaling.lean` | dilations, scaled norms, scaled Caccioppoli |
| `ConicalKahler/Sobolev/ConeBallCaccioppoli.lean` | ratio-2 Caccioppoli on geodesic balls via `d_g`-Lipschitz cut-offs |
| `ConicalKahler/Sobolev/Spectral.lean` | Dirichlet solution operator, spectral theorem |
| `ConicalKahler/Real/D2Linear.lean` | locality and linearity of `pd` and `𝒟₂`; quadratic monomials |
| `ConicalKahler/Real/BadScales.lean` | counting core of Lemma 4.1: finitely many bad scales with an explicit uniform bound |
| `ConicalKahler/Real/Lemma41.lean` | geometric Lemma 4.1: cut isometries (`product_ball_isometryEquiv`, `singleCone_cut_threshold`), `CloseToModelBall`, `goodScale_closeToModelBall`, `lemma_4_1_badScales`, `lemma_4_1` |
| `ConicalKahler/Sobolev/Classical.lean` | integration by parts off `S`, removability of `S`, classical ⇔ weak solutions, energy uniqueness |
| `ConicalKahler/Sobolev/ExplicitHarmonic.lean` | `IsClassicalHarmonic`; the explicit harmonic functions are weakly harmonic |
| `ConicalKahler/Sobolev/Corollary35.lean` | the paper's list of `𝓗_{≤2}`, Corollary 3.5 for its span |
| `ConicalKahler/Sobolev/Rotation.lean` | isometries and weak solutions, rotations of the cone factors, symmetric Dirichlet problem |
| `ConicalKahler/Sobolev/FourierModes.lean` | continuity of the rotation action, Fourier modes in `θ_a`, Fourier uniqueness |
| `ConicalKahler/Sobolev/FourierParseval.lean` | Fourier-mode Parseval and `L²` convergence in `θ_a` |
| `ConicalKahler/Sobolev/Polar.lean` | polar coordinates on `ℝ^d`, the radial projection, homogeneous extensions |
| `ConicalKahler/Sobolev/FormSpectral.lean` | spectral theorem for coercive symmetric forms with compact dense embedding |
| `ConicalKahler/Sobolev/SpectralSequence.lean` | `ℕ`-indexed eigenbasis and eigenvalue sequence for compact symmetric operators and `dirichletG` |
| `ConicalKahler/Sobolev/SortedSpectralSequence.lean` | antitone rearrangement of the Dirichlet eigenvalue sequence, finite upper level sets |
| `ConicalKahler/Sobolev/Link.lean` | conical coefficient fields, the link Sobolev space, the link form, Rellich on the link |
| `ConicalKahler/Sobolev/LinkSpectral.lean` | tangential gradients, density, link eigenfunctions, Lemma 3.1 |
| `ConicalKahler/Sobolev/LinkEigenZero.lean` | multiplicity one of link eigenvalue `0` |
| `ConicalKahler/Sobolev/Homogeneous.lean` | radial averages, tangentiality, product rule, `ρ^δ φ` weakly harmonic off the vertex |
| `ConicalKahler/Sobolev/HomogeneousLinkEigen.lean` | converse: homogeneous weak harmonic functions on `B₁` give link eigenfunctions |
| `ConicalKahler/Sobolev/LinkEigenExplicit.lean` | punctured converse and explicit link eigenfunctions (`cos kθ`, `sin kθ`, Euclidean coordinate) |
| `ConicalKahler/Sobolev/LinkEigenspace.lean` | finite-dimensional link eigenspaces; eigenspace at `D(D+d−2)` spanned by `harmConeLink` |
| `ConicalKahler/Sobolev/SingleConeSpectrum.lean` | exact single 2D cone link spectrum: eigenvalues `(k/b)²`, eigenspace dimensions 2 (k≥1) and 1 (k=0), no other eigenvalues |
| `ConicalKahler/Sobolev/Expansion.lean` | vertex removability, `ρ^δ φ` on balls, Wronskian identity, radial test functions, key identity |
| `ConicalKahler/Sobolev/HarmonicExpansion.lean` | ray coefficients, radial ODE, Parseval on spheres, Lemma 3.3 |
| `ConicalKahler/Sobolev/ConeLink.lean` | the cone Laplacian is conical; Lemmas 3.1 and 3.3 for products of cones |
| `ConicalKahler/Sobolev/ConePoly.lean` | formal cone polynomials, the formal Laplacian, the Fischer decomposition |
| `ConicalKahler/Sobolev/ConePolyFn.lean` | cone polynomials as functions: homogeneity, polar Laplacian of products, harmonicity |
| `ConicalKahler/Sobolev/ConePolyDense.lean` | products of angular modes, density of cone polynomials on the link (Stone–Weierstrass) |
| `ConicalKahler/Sobolev/Completeness.lean` | orthogonality of degrees, completeness, Proposition 3.4, Corollary 3.5 for `𝓗_{≤2}` |
| `ConicalKahler/Sobolev/Campanato.lean` | `L²` norms on sets, scaled norms, ball families, Lemma 2.7 |
| `ConicalKahler/Schauder/ConeCampanato.lean` | Campanato–Morrey for cone balls (Lemma 2.6), cone-ball volume bounds, `BallFamily` |
| `ConicalKahler/Schauder/ConeCampanatoAE.lean` | a.e. identification `g' = g` of the Campanato representative on the unit ball |
| `ConicalKahler/Schauder/ConeCampanatoLocalAE.lean` | `β_a ≤ 1`/single-cone and local-ball a.e. identification of the Campanato representative |
| `ConicalKahler/Sobolev/VertexDecay.lean` | Parseval on balls, Lemma 4.2, the projection onto `𝓗_{≤2}`, scaling, Lemma 4.3 |
| `ConicalKahlerTest/Model.lean` | the specification's concrete tests (`n = 1`, `β = 1`, `n = 2`, SNC) |
| `ConicalKahlerTest/Divisor.lean` | divisor and cone-condition tests; `z₀ ↦ z₀²` is not an adapted chart |
| `ConicalKahlerTest/Geometry.lean` | flat-cone isometry, angles `π`, `4π`, holonomy, QI ≠ model |
| `ConicalKahlerTest/SelectedChart.lean` | agreement with `metricInChart`, shear transformation law |
| `ConicalKahlerTest/SNC.lean` | two axes with angles `π`, `6π`; components; smooth case |
| `ConicalKahlerTest/Laplacian.lean` | polar formula, harmonic functions, cross-check of the two routes, dilation |
| `ConicalKahlerTest/SNCInvariance.lean` | crossing components with angles `π` and `2π/3`; swapped and mixed charts |
| `ConicalKahlerTest/RealCone.lean` | cone distances, area `πβρ²` of a cone disk, odd dimension, `𝒟₂` membership, sharpness |
| `ConicalKahlerTest/Sobolev.lean` | constants, existence, Poincaré, Caccioppoli and density on `C(S¹_π) × ℝ` |
| `ConicalKahlerTest/Compactness.lean` | Rellich, Lemma 2.4, divergence identity, scaling and the spectral theorem on `C(S¹_π) × ℝ` |
| `ConicalKahlerTest/WeakHarmonic.lean` | classical ⇔ weak, explicit harmonic functions, Corollary 3.5, rotations and Fourier modes on `C(S¹_{4π/3}) × ℝ` |
| `ConicalKahlerTest/LinkExpansion.lean` | polar coordinates, Lemma 3.1, indicial roots, homogeneous harmonic functions, radial ODE, Lemma 3.3 on `C(S¹_{4π/3}) × ℝ` |
| `ConicalKahlerTest/VertexDecay.lean` | decay at the vertex, Lemma 4.3 and Lemma 2.7 on `C(S¹_{4π/3}) × ℝ` |
| `ConicalKahlerTest/Completeness.lean` | Fischer identity, density, Proposition 3.4 with `μ = 1/2`, the expansion with the gap, Corollary 3.5 on `C(S¹_{4π/3}) × ℝ` |
| `ConicalKahlerTest/PaperChecks.lean` | Lean checks of the verified items of `PAPER_REVIEW.md` |
| `ConicalKahlerTest/Schauder.lean` | Theorem 1.1 on `C(S¹_{4π/3}) × ℝ` with `μ = 1/2`, `α = 1/4` |
| `ConicalKahler/Schauder/Statement.lean`, `Main.lean` | frozen statement `SchauderEstimate`; `schauder_small_radii` and `theorem_1_1` |
| `ConicalKahler/Schauder/{VertexAt,ExpansionC2,ExpansionC2Aux,Euclid,Glue,FlattenMap,Regularity,EvalContinuous}.lean` | vertex expansion, `C²` from expansion, local representatives, `exists_isRep`, `IsRep.contDiffOn_three` |
| `ConicalKahler/Schauder/InteriorSmooth.lean` | interior `C^∞` regularity off `S` for weak solutions with `C^∞` right-hand side |
| `ConicalKahler/Schauder/{Flatten,FlattenTransport,FlattenDeriv,FlattenTransportGeneral}.lean` | flattening map, transport of weak solutions, `eval_flatten` |
| `ConicalKahler/Schauder/{HarmonicBound,HarmonicHolder,ExplicitH2Bounds}.lean` | `harmonic_bound`, `harmonic_holder`, explicit degree-`≤2` bounds |
| `ConicalKahler/Schauder/ProductBochner*.lean` | Bochner identities on products of cones |
| `ConicalKahler/Schauder/{HessianBound,HessianVertex*,SmallRadiiAssembly}.lean` | vertex/far/near `hessian_bound`, small-radii assembly |
| `ConicalKahler/Schauder/HolderEstimate.lean` | post-Theorem-1.1: pointwise `α`-Hölder continuity of `D.eval U` on `ball 0 1 ∩ reg` |
| `ConicalKahler/Schauder/RadiusUpgrade.lean` | `m7_integral_eval_sq_ball`, `SchauderEstimateUpTo`, `theorem_1_1_upTo`, `schauderEstimateUpTo_half_iff` |
| `ConicalKahler/Schauder/PointwiseSchauder.lean` | `euclideanAvg_tendsto_of_coneDecay`, `campanatoConstant_unique`, `pointwise_schauder_extension` |
| `ConicalKahler/Schauder/RadiusCounterexample.lean` | `UnrestrictedSchauderEstimate`, `not_unrestrictedSchauderEstimate_betaHalf` and the explicit `C_{1/2} × ℝ²` harmonic family |
| `ConicalKahler/Schauder/DivergenceFactor.lean` | factorwise flux `factorW`, `divergence_factorW_eq`, `factorW_g_norm_le`, `integrated_cutoff_inequality` |
| `ConicalKahler/Schauder/Prop51.lean` | `Prop51KeyStep`, `proposition_5_1_key_step`, unique continuation and finite-dimensional integral comparison for `explicitH2` |
| `ConicalKahler/Laplacian/WeakCovariantHessian.lean` | `WeakFrameGradient`, `WeakCovariantHessian`, uniqueness, locality, symmetry, trace pairing, classical `orthHess` identification |
| `ConicalKahler/Schauder/Approximation.lean` | `m4_exists_approx_data`, `m4_integral_D2Op_eval_mul_eq_ball`, `m4_exists_weak_D2Op` |
| `ConicalKahler/Schauder/Prop25.lean` | local Euclidean-ball weak covariant Hessian existence and `L²` bound: `m4_smooth_pair_hessian_bound`, `m4_integrated_cutoff_local`, `m4_factor_hessian_bound`, `m4_exists_weak_covariant_hessian`, `m4_exists_weak_frame_gradient_quarter`, `m4_exists_weak_covariant_hessian_structure` |
| `ConicalKahler/Schauder/Prop25ConeBall.lean` | ratio-two cone-ball upgrade: `m4_exists_weak_covariant_hessian_coneBall_ratio_two`, `m4_prop_2_5_coneBall_scaled`, `m4_prop_2_5_coneBall_unscaled`, `m4_exists_weak_covariant_hessian_coneBall_adjoint` |
| `ConicalKahler/Schauder/MixedStratumVanishing.lean` | Remark 5.2 mixed-derivative vanishing on partial strata and cone-ball interface; Remark 5.3 partial first-order bounds (`explicitH2_normalFirstOrder_*`, `harmonic_commonVertex_firstOrder_zeroBound`) |
| `ConicalKahler/Laplacian/IntrinsicWeakHessian.lean` | `IsWeakFrameGradOn`, `IsWeakHessianOn`, `isWeakHessianOn_of_mem_W12`, uniqueness/locality/symmetry/trace, classical `orthHess` identity |
| `ConicalKahlerTest/SchauderSpecialisations.lean` | `β = 2/3`, `1/2`, `1/3`, mixed product, Euclidean and nonvertex/intersection specialisations |
| `ConicalKahlerTest/IntrinsicHessianSpecialisations.lean` | intrinsic-frame Hessian and `𝒟₂` dictionary tests at `β = 2/3, 1/2, 1/3, 1` and divergent linear-coordinate integrals |
| `ConicalKahlerTest/{RadiusCounterexampleTests,DivergenceApproximationTests,PointwiseTests,WeakHessianTests}.lean` | concrete tests for `theorem_1_1_upTo`, the radius counterexample, divergence/cutoff and weak `D2Op` results, whole-ball pointwise extension/Campanato constant uniqueness, and weak covariant Hessian uniqueness/symmetry |
| `ConicalKahlerTest/{Prop25Tests,MixedStratumTests}.lean` | concrete tests for the local intrinsic weak Hessian estimate and Remark 5.2/5.3 mixed-stratum package |
| `ConicalKahlerTest/Prop25ConeBallTests.lean` | concrete specialisations of the ratio-two cone-ball estimate and scaled Proposition 2.5 corollary |
| `scripts/AxiomAudit.lean` | fails unless every declaration uses only the standard axioms |

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (Lean `v4.34.1`), Mathlib
(`v4.34.1`) and the upstream commit
(`91b1ddf000c7028bc42ae6102eba0e2042eb37ff`) are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`. These are the same Lean and Mathlib versions as the upstream project.

```sh
lake exe cache get        # Mathlib build cache
lake build                # library and tests
lake env lean scripts/AxiomAudit.lean
```

CI (`.github/workflows/ci.yml`) runs all three steps on every push and also rejects `sorry`,
`admit`, `axiom` and `opaque` in the sources.
