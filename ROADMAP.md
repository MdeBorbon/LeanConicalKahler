# Roadmap: Schauder estimates on products of cones

Long-term target: a formal proof of the main theorem of

> M. de Borbon and G. Edwards, *Schauder estimates on products of cones*,
> Comment. Math. Helv. **96** (2021), 113–148; arXiv:2002.07668.

All references below are to **arXiv:2002.07668v1** (18 Feb 2020; the only arXiv version), with
its page numbers. The journal version was not consulted, and its numbering may differ.

**Status legend.**
- **Proved**: a kernel-checked Lean declaration exists in this repository. The name is given.
- **Planned**: not formalised. It is an intended application or a future milestone.

Only the Proved entries are theorems of this repository.

---

## 1. Dictionary between the paper and this project

The paper and this project normalise differently. Every entry below is backed by a Lean statement.

| Paper | This project | Lean evidence |
|---|---|---|
| cone factor `C(S¹_{2πβ})` with metric `dr² + β²r² dθ²`, `r` = distance to the apex | complex coordinate `z_j`, Hermitian form `q = β² \|z_j\|^{2β-2} \|dz_j\|²`, with `r = ρ = \|z_j\|^β` | `transverseConeMetric_polar` (`q = dρ² + β²ρ² dθ²`) |
| `g = ∑_a (dr_a² + β_a² r_a² dθ_a²) + ds²` | `q = modelConeQuadratic θ`, i.e. **half** the Riemannian metric `g = ω_θ(·, J·)` of `ModelConeForm θ` | `modelConeForm_apply_I_smul` (`ω(v, Jv) = 2q`); in the paper's real coordinates `ConeWeights.modelConeQuadratic_eq_productConeMetric`, `ConeWeights.modelConeForm_apply_I_smul_eq_two_mul` (`g = 2 Φ^* g_paper`), `transverseConeMetric_eq_paperConeMetric` |
| `Δ = ∑_a Δ_{β_a} + Δ_{ℝ^{m-2n}}`, `Δ_β = ∂_r² + r⁻¹∂_r + (βr)⁻²∂_θ²` | `laplaceBeltrami (ModelConeForm θ) = ½ Δ_paper` | `laplaceBeltrami_modelConeFormOn`, `coordLaplacian_div_modelWeight_conePolar`, `laplaceBeltrami_standardCone_polar`; `laplaceBeltrami_eq_half_coneLaplacian` (`Δ_g = ½ Δ_β` with `Δ_β` = `coneLaplacian` in the paper's coordinates) |
| `Δ_β r² = 4` | `Δ_g ρ_j² = 2` | `laplaceBeltrami_potentialTerm`; `Δ_β r² = 4` in `ConicalKahlerTest/PaperChecks.lean` |
| harmonic functions `r^{k/β} cos kθ`, `r^{k/β} sin kθ` | `coneHarmonicCos β k ρ θ`, `coneHarmonicSin` = `Re z^k`, `Im z^k` | `coneHarmonicCos_polar_eq_zero`, `re_pow_coordSlice_conePolar`, `laplaceBeltrami_re_pow_eq_zero` |
| dilations `λ(r_a, θ_a, s) = (λr_a, θ_a, λs)`, homothety of `g` | `coneDilation θ λ` (`z_j ↦ λ^{1/β_j} z_j` or `λ z_j`) | `modelConeQuadratic_coneDilation` (`q ↦ λ² q`) |
| Euclidean coordinates `s ∈ ℝ^{m-2n}` | complex Euclidean factors `z_j` (`θ_j = none`) | |
| the paper's **real coordinates**: `(r_a, θ_a)` read as Euclidean polar coordinates, `(x_a, y_a) = (r_a cos θ_a, r_a sin θ_a)` (eq. (2.1)); they **keep the angle `θ`** and are globally defined on the cone | `w = Φ_β(z) = \|z\|^{β-1} z` (`r = \|w\| = \|z\|^β`, `arg w = arg z`), a homeomorphism of `ℂ` | `realConeChart`, `realConeChart_polarMap`, `realConeChartHomeomorph`; product version `ConeWeights.realChart` into `RealConeModel` |
| the **flat developing coordinates** `ρ e^{iβθ}`, in which the metric is Euclidean; they use the angle `βθ`, so they are defined only locally or on the universal cover (the deck transformation `θ ↦ θ + 2π` acts by rotation through `2πβ`) | `coneRadialChange (r, θ) = (r^β, βθ)`, developing map `ζ ↦ e^{βζ}` | `coneRadialChange_add_two_pi`, `exp_mul_add_two_pi_I` (Milestone 3) |
| complex coordinate `z = (βr)^{1/β} e^{iθ}` (corrected; §5.1 and App. A.2 contain typos) | ours is `z_ours = β^{-1/β} z_paper`: `ρ = \|z_ours\|^β` and `q = β² \|z_ours\|^{2β-2}\|dz_ours\|²` | `transverseConeMetric_rescale` (`PaperChecks`); see `PAPER_REVIEW.md` V2 |
| polar coordinates `(r_a, θ_a, s_i)` of the real model, `θ_a ∈ ℝ/2πℤ` | `PolarPoint κ ι` (lifted angles), `PolarPoint.toModel` | `PolarPoint.toModel_update_theta_add_two_pi` |
| the cone distance `d_g` (the paper: geodesic distance of `g`) | `coneDist β` (one factor, formula of the Euclidean cone), `ConeTwo β`, `ConeProduct β ι` (`L²` product) — **formally defined**; proved equal to the infimum of `g`-lengths of `C¹` / piecewise-`C¹` curves (`Real/LengthDistance.lean`) | `coneDist_polarMap`, `coneDist_vertex`, `ConeProduct.dist_mk`, `coneDist_eq_sInf_curveLength`, `coneProduct_dist_eq_sInf_prodLength` |
| `dV_g = (∏ β_a) dx` (p. 5) | `productConeVolume β` (Lebesgue with density `√det g`); on `ℝ^d`: `coneVolume β e` | `productConeVolume_eq`, `det_productConeGram`, `coneVolume_eq` |
| `Δ` in divergence form, `div(g⁻¹ ∇u)` (§2.2 weak formulation) | `coneCoeff β e` (`A = g⁻¹`), `divergence` | `divergence_coneInvOp_gradient` (`div(g⁻¹∇u) = paperLaplacian` at regular points, `u ∈ C²`) |
| `W^{1,2}` norm defined by `g` and `dV_g` (§2.1) | `intrinsicNormSq β e` (built from `productConeMetric`, `coneInvOp`, `productConeVolume`) | `intrinsicNormSq_eq`, `intrinsicNormSq_bounds` (equivalent to the Euclidean norm) |
| `𝒟₂` (p. 2) | `D2Op β ι`, `D2Op.apply` (coordinate operators) | `D2Op.apply_factor_eq_zero`, `sharp_holderExponent`, `D2Op.apply_add` (linear on `C²` germs) |
| the list spanning `𝓗_{≤2}` (Prop. 3.4) | `explicitH2 β` (span of `h2Generators β`) on the real model | `corollary_3_5`, `isWeakSolution_of_mem_explicitH2` |
| rotations `θ_a ↦ θ_a + t` of a cone factor | `coneRot a t` (real model), `rotE e a t` (`ℝ^d`) | `coneInvOp_coneRot`, `coneCoeffA_rotE` |
| separation of variables in `θ_a` (§3.3) | Fourier modes `cosCoeff k`, `sinCoeff k` of `t ↦ u ∘ R_t` | `isWeakSolution_angMode`, `rotLp_cosCoeff`, `eq_zero_of_modes_eq_zero` |
| the link `(S, ḡ)` and `L²(S)` (§3.1) | the Euclidean unit sphere `Sph d` with surface measure `sphMeasure d`; `ḡ` enters through `A = g⁻¹` restricted to `S` | `integral_polar_iter`, `sphProj`, `CoeffField.sphMulOp` |
| `W^{1,2}(S)` and `-Δ_ḡ φ = λφ` (Lemma 3.1) | `linkW12 d` (pairs `(φ, Γ)`, `Γ` the tangential gradient, defined by homogeneous extension to shells), `IsLinkEigen hc λ (φ, Γ)` | `link_spectral`, `cone_link_spectral` |
| `ρ^δ φ`, homogeneous harmonic of degree `δ` (§3.2) | `homP δ (φ, Γ)`, gradient `homG δ (φ, Γ)`, pair `homPair` on `B_R` | `homogeneous_harmonic`, `homPair_isWeakSolution` |
| the expansion `u = ∑ a_i ρ^{δ_i} φ_i` (Lemma 3.3) | `HasSum (fun i => a i • P i) u.fst` in `L²(B_1)` | `expansion`, `cone_expansion` |
| homogeneous harmonic polynomials of the model (§3.4) | harmonic cone polynomials `conePoly β k ε h` with `formalLap (modeQ β k) h = 0`, degree `modeDeg β k + m` | `isClassicalHarmonic_conePoly`, `cone_homogeneous_mem_span` |
| `𝓗_{≤2}` and the gap `(2, 2 + μ)` (Prop. 3.4) | `explicitH2 β`; `μ` as a hypothesis `μ ≤ 1`, `μ ≤ holderExponentBound β_a` | `prop_3_4`, `cone_expansion_prop_3_4` |
| the terms of `μ` (eq. (1.1)) | `holderExponentBound β_a` (`1/β - 1` or `1/β - 2`) | `sharp_holderExponent` |
| angles `0 < β_a < 1` | models for all `β > 0`; chart invariance for `β ≤ 1` | `IsQuasiIsometricSNCCone.forall_chart_of_le_one` |

**Two scope differences that matter.**
1. **Dimension.** The paper allows any `m ≥ 3`, including odd `m` (e.g. `m = 3`, `C(S¹_{2πβ}) × ℝ`).
   The Kähler side of this project works on `ℂⁿ`, so `m = 2n` there. Since Milestone 8 the real
   model `RealConeModel κ ι = ℝ^{(Fin 2 × κ) ⊕ ι}` has dimension `2 #κ + #ι`, which can be odd, and
   the analysis towards Theorem 1.1 is set up there. `ConeWeights.realChart` identifies the Kähler
   models with the even-dimensional real models. The paper's alternative `m = 3` proof (§3.5.1,
   which needs De Giorgi–Nash–Moser) is not planned.
2. **Hölder spaces.** The paper's `C^α` is Hölder for the cone distance `d_g`. That is Euclidean
   Hölder in the coordinates `(r_a cos θ_a, r_a sin θ_a)`, **not** in the complex coordinate `z`
   (`ConeProduct.dist_bounds_uniform`). Function spaces are therefore set up in the real model
   `RealConeModel`.

---

## 2. The target theorem (paper, Theorem 1.1, p. 2)

**Exponent** (eq. (1.1)):

  `μ = min{ 1;  1/β_a − 1 for β_a ≥ 1/2;  1/β_a − 2 for β_a < 1/2 }`.

**Operators `𝒟₂`** (p. 2):
- pure Euclidean: `∂²_{s_i s_j}`;
- mixed conical–Euclidean: `∂²_{r_a s_i}` and `r_a⁻¹ ∂²_{θ_a s_i}`;
- mixed conical, `a ≠ b`: `∂²_{r_a r_b}`, `(r_a r_b)⁻¹ ∂²_{θ_a θ_b}` and `r_b⁻¹ ∂²_{r_a θ_b}`;
- the conical Laplacians `Δ_{β_a}`;
- pure conical, **only if `β_a < 1/2`**: `∂²_{r_a}`, `r_a⁻² ∂²_{θ_a}` and `r_a⁻¹ ∂²_{r_a θ_a}`.

**Theorem 1.1.** Let `0 < α < μ`. There is `C = C(α, β_a, m)` such that the following holds. Let
`u ∈ W^{1,2}(B_2)` be a weak solution of `Δu = f` with `f ∈ C^α(B_2)`. Then for every `x ∈ B_1`
and `D ∈ 𝒟₂` there are `τ ∈ ℝ` and `K > 0` with

  `(ρ^{-m} ∫_{B(x,ρ)} |Du − τ|²)^{1/2} ≤ K ρ^α`  for all `0 < ρ < 1`,

and `|τ| + K ≤ C (|f(x)| + |f|_{C^α(x)} + ‖u‖_{L²(B_2)})`.

Here `B_r` are balls centred at the vertex, `B(x, ρ)` is a `d_g`-ball, and integrals are taken
against `dV_g = (∏ β_a) · Lebesgue` in the paper's coordinates. The pointwise Hölder coefficient is
`|f|_{C^α(x)} = sup_{d(x,y)<1} |f(y) − f(x)| / d(x,y)^α`.

**Formalisation decisions:**
- **`𝒟₂` consists of coordinate differential operators** in `(r_a, θ_a, s_i)`, exactly as listed on
  p. 2, with the explicit weights `r_a⁻¹`, `(r_a r_b)⁻¹`, `r_a⁻²` and the conical Laplacian
  `Δ_{β_a} = ∂²_{r_a} + r_a⁻¹∂_{r_a} + (β_a r_a)⁻²∂²_{θ_a}`. They are **not** covariant Hessian
  components. (An earlier version of this roadmap suggested Hessian components. That was a
  misreading: p. 2 specifies the operators explicitly.) Formalised in Milestone 8 as `D2Op`.
- **Hölder exponent.** State the estimate in the Campanato form above, and derive Hölder
  continuity of `Du` separately (Lemma 2.6).
- **Coordinates.** Work in the paper's real coordinates, which keep `θ` (`realConeChart`). Do
  **not** use the flat developing coordinates `ρ e^{iβθ}` (`coneRadialChange`) for function
  spaces. They are not single-valued on the cone.

**Proved (Milestone 15).** The theorem is formalised as `ConicalKahler.Sobolev.theorem_1_1`
(statement `SchauderEstimate` in `ConicalKahler/Schauder/Statement.lean`), by a proof that does
not use Proposition 2.5 or the §5 iteration; see `PAPER_REVIEW.md` §C′. The estimate is stated for
`0 < ρ ≤ 1/2`: (1.2) cannot hold uniformly for all `0 < ρ < 1` (counterexample recorded in
`PAPER_REVIEW.md` §C′). For every fixed `0 < ρStar < 1`, `theorem_1_1_upTo` in
`ConicalKahler/Schauder/RadiusUpgrade.lean` proves the corrected statement
`SchauderEstimateUpTo β e α ρStar` with constant depending on `ρStar`;
`schauderEstimateUpTo_half_iff` identifies the case `ρStar = 1/2` with the frozen
`SchauderEstimate`. The unrestricted statement with `0 < ρ < 1` is refuted in
`ConicalKahler/Schauder/RadiusCounterexample.lean` (`not_unrestrictedSchauderEstimate_betaHalf`),
and the pointwise whole-ball extension is `pointwise_schauder_extension` in
`ConicalKahler/Schauder/PointwiseSchauder.lean`.

---

## 3. Ingredients of the proof and their status

Paper labels are given as `[P]` (proved in the paper), `[P*]` (proved with a gap), `[O]` (proof
omitted) and `[C]` (cited from the literature).

### 3.1 Elementary harmonic analysis on the model

| Ingredient (paper) | Status |
|---|---|
| Model metric, its Laplacian, product structure (§1.1, p. 2) | **Proved**: `laplaceBeltrami_modelConeFormOn`, `laplaceBeltrami_modelConeFormOn_split` |
| `Δ_β` in polar coordinates | **Proved**: `coordLaplacian_conePolar`, `laplaceBeltrami_standardCone_polar` |
| `r^{k/β} cos kθ`, `r^{k/β} sin kθ` harmonic (App. A.2, (A.1)) | **Proved**: `coneHarmonicCos_polar_eq_zero`, `coneHarmonicSin_polar_eq_zero`, `laplaceBeltrami_re_pow_eq_zero`, `laplaceBeltrami_im_pow_eq_zero` |
| homogeneity and dilations (§2.5) | **Proved**: `coneHarmonicCos_homogeneous`, `re_pow_coneDilate`, `modelConeQuadratic_coneDilation`; on weak solutions `CoeffField.IsWeakSolution.dilate`, `coneCoeffA_smul`, `scaledNormSq_dilate` (Milestone 10) |
| derivative bounds `|∂_r u| ≲ r^{k/β-1}` etc. (used for the optimality examples, p. 3) | **Proved**: `coneHarmonicCos_bounds`, `coneHarmonicSin_bounds`, `coneHarmonicCos_gradNormSq` |
| degree-2 functions `r_a² − r_b²`, `r_a² − (s_1² + s_2²)` harmonic (Prop. 3.4(3)) | **Proved**: `laplaceBeltrami_potentialTerm_sub` |
| `1`, `s_i`, `r_a^{1/β_a} cos θ_a` (Prop. 3.4(1)–(2)) harmonic | **Proved** as `Re`/`Im` of `z_j` (`k = 1`) |
| barrier `ε ∑_a log r_a` harmonic off `S` (Lemma 3.2) | **Proved**: `laplaceBeltrami_log_coordNormSq_eq_zero` |
| pluriharmonic functions are harmonic for every Kähler form | **Proved**: `laplaceBeltrami_eq_zero_of_ddbar_eq_zero`, `laplaceBeltrami_re_eq_zero` |
| the paper's list of Prop. 3.4 is weakly harmonic on every bounded open set | **Proved** (Milestone 11): `explicitH2`, `isWeakSolution_of_mem_explicitH2`; more generally `r^{k/β} cos kθ`, `r^{k/β} sin kθ` (`β ≤ k`) via `IsClassicalHarmonic.isWeakSolution` |
| **completeness**: `𝓗_{≤2}` is *exactly* the list of Prop. 3.4, and there is no homogeneous harmonic function of degree in `(2, 2+μ)` | **Proved** (Milestone 13, `0 < β_a < 1`): `prop_3_4`, `cone_expansion_prop_3_4`. No Sturm–Liouville or Frobenius theory is used. Every homogeneous weakly harmonic `u ∈ W^{1,2}(B_1)` is a harmonic cone polynomial `∏ r_a^{k_a/β_a} T(k_aθ_a) h(r², s)` (`cone_homogeneous_mem_span`). The proof combines the Fischer decomposition, Stone–Weierstrass density on the link, and the orthogonality of different degrees given by Lemma 3.3. |
| `𝒟₂` as coordinate operators (p. 2) | **Defined**: `D2Op`, `D2Op.apply`, `pd`, `coneLaplacian`, `paperLaplacian` |
| harmonic examples in the paper's coordinates, including `r^{1/β} s cos θ` (p. 3) | **Proved**: `paperLaplacian_harmonicCos`, `paperLaplacian_mixedExample` |
| optimality of the exponent (p. 3, items 1–2): `D u ~ r^{γ} cos θ` is not `α`-Hölder for `α > γ = holderExponentBound β` | **Proved**: `sharp_holderExponent`, `not_holderNearVertex_radialCosFn`; exclusion of pure conical operators for `β ≥ 1/2` (including `β = 1/2`): `not_holderNearVertex_pure_of_half_le` |
| Corollary 3.5: `DP` is constant for `D ∈ 𝒟₂`, `P ∈ 𝓗_{≤2}`, with `|τ| ≤ C ‖P‖_{L²(B_1)}` (3.3) | **Proved** for the span of the paper's list (Milestone 11: `corollary_3_5_const`, `corollary_3_5`), and for `𝓗_{≤2}` itself (Milestone 13: `corollary_3_5_homogeneous`, `0 < β_a < 1`). |
| Lemma 2.2: log cut-off with small Dirichlet energy | **Done on fixed balls centred at 0** (Milestone 15 follow-up, `Sobolev/LogCutoffEnergy.lean`): explicit `O(1/n)` Euclidean bound, `dV_g`/coordinate cone energies tend to 0, and `∃ n, energy n < ε`. No uniform-in-`R`/centre claim. |
| Laplacian of the log cut-off | **Partly proved** (`Sobolev/LogCutoffLaplacian.lean`, `LogCutoffLaplacianFinset.lean`, `ConeCutoffLaplacian.lean`): for the product logarithmic cut-off (any `Finset κ` of factors), the Euclidean coordinate Laplacian and the cone divergence-form Laplacian have explicit `O(1/n)` L¹ bounds on fixed balls and their L¹ norms (Lebesgue and `coneVolume`) tend to 0; the weighted L¹ Euclidean gradient norm also tends to 0. No intrinsic cone-gradient norm or Proposition 2.5 claim. |
| Lemma 4.2, monotonicity at the vertex | **Proved** (Milestone 14): `vertex_monotone` (any conical field), `cone_vertex_monotone`, `cone_vertex_monotone_ball`; the projection onto `𝓗_{≤2}` with decay `cone_vertex_decay` |

### 3.2 Metric geometry

| Ingredient | Status |
|---|---|
| `(min β)² g_ℝ^m ≤ g ≤ g_ℝ^m` (eq. (2.1)) | **Proved**: `productConeMetric_bounds_of_le_one` (and `productConeMetric_bounds` for any angles) |
| distance `d_g`, comparison with the Euclidean distance, ball inclusions | **Proved for the formal distance** `coneDist` / `ConeProduct`: `ConeProduct.dist_bounds_of_le_one`, `ConeProduct.ball_subset_of_le_one`, `ConeProduct.ball_of_cone_eq_zero` (balls centred at the vertex are Euclidean), `ConeProduct.dist_smul`, `ConeProduct.homeomorph`. **Length distance**: proved in `Real/LengthDistance.lean` (`coneDist_eq_sInf_curveLength`, `coneProduct_dist_eq_sInf_prodLength`), over `C¹` resp. piecewise-`C¹` curves. Radial segments are minimizing for one cone (`Real/RadialMinimizing.lean`). The punctured/regular length metrics restrict to `coneDist`/`ConeProduct` and have completion `ConeTwo`/`ConeProduct` (`Real/PuncturedCompletion.lean`). |
| geometry of balls in the 2D cone after cuts (App. A.1; the constant `c_β` has a typo, `PAPER_REVIEW.md` V6) | Partly: locally flat in developing coordinates (`coneDist_polarMap_eq_developing`); distance to the opposite ray (`PaperChecks`). `Real/ConeBallGeometry.lean`: opposite-ray threshold (`cone_ball_avoids_oppositeRay_iff`), developing bijection and centre-distance formula for `R < oppositeDist β d`, pairwise distance preservation and an `IsometryEquiv` under the stronger `R < βd`, and a checked counterexample to pairwise global isometry under `R < oppositeDist β d` alone |
| Lemma 4.1: finitely many bad scales | **Proved** (`Real/BadScales.lean`, `Real/Lemma41.lean`): the counting core gives an explicit uniform bound; `Real/Lemma41.lean` proves the geometric cut isometry (`product_ball_isometryEquiv`, `singleCone_cut_threshold` with sufficient threshold `c(β)=β⁻¹`), the `CloseToModelBall` predicate, `goodScale_closeToModelBall`, `lemma_4_1_badScales` and the uniform `lemma_4_1`. Corrected radii from `ConeBallGeometry` are used; no false `R < oppositeDist` isometry is claimed. |
| `dV_g = (∏ β_a) dx` | **Proved**: `productConeVolume_eq`, `map_ofLp_productConeVolume` |

### 3.3 Sobolev spaces and weak solutions

| Ingredient | Status | Possible source |
|---|---|---|
| `W^{1,2}`, `W^{1,2}_0` on balls, weak formulation (2.2) | **Done** (Milestone 9): `W12`, `H01` (Hilbert spaces of pairs `(u, ∇u)`), `CoeffField.IsWeakSolution`, `IsWeakSolution.forall_H01`; the cone Laplacian is `coneCoeff` (`A = g⁻¹`) | upstream `MemW1p`, `MemW01p` via `cutPair_mem_H01` |
| density of `C_c^∞(reg)` (codim-2 capacity) | **Done**: `dense_testSubmodule_regular`, `isWeakSolution_iff_regular` (logarithmic cut-offs) | Lemma 2.2 |
| Poincaré, existence by Riesz/Lax–Milgram, uniqueness | **Done**: `norm_fst_le_of_mem_H01` (Friedrichs, `‖u‖ ≤ 2R‖∇u‖`), `existsUnique_H01_isWeakSolution`, `cone_existsUnique_H01` | Mathlib Lax–Milgram |
| Lemma 2.3, Caccioppoli | **Done**: `caccioppoli` (any bounded measurable coefficients), `cone_caccioppoli` | upstream mollification for the cut-off test function |
| Rellich: `W^{1,2}_0(Ω) ↪ L²(Ω)` compact | **Done** (Milestone 10): `rellich_H01`, `isCompactOperator_H01_fst` (bridge `memW01p_of_mem_H01`) | upstream `rellich_kondrachov_W01p_seq` (reused) |
| norm equivalence (§2.1): Euclidean and intrinsic `W^{1,2}` | **Done**: `intrinsicNormSq_bounds` | |
| Lemma 2.4, harmonic approximation | **Done** (Milestone 10). Direct proof with explicit `δ = λε/(4R²+1)`, uniform in the centre: `harmonic_approximation`, `cone_harmonic_approximation` (cone balls). The paper's compactness argument: `exists_tendsto_of_approx_solutions` (strong `W^{1,2}` convergence), `harmonic_approximation_of_compactness` | |
| scaled estimates of §2.5.1 | **Done**: scaling of weak solutions, of the energy and of scaled norms; scaled Caccioppoli `exists_caccioppoli_ball_scaled` (Euclidean balls, any centre). The uniform `L²` Hessian bound is `hessian_bound` (Milestone 15), proved without Prop. 2.5 | |
| spectral theorem for the Dirichlet problem on bounded domains (needed for Prop. 2.5) | **Done** (Milestone 10): `CoeffField.dirichletG` compact, symmetric, positive, injective; `dirichletG_eigenspaces_dense`, `finiteDimensional_eigenspace_dirichletG`, `dirichletG_eigen` | Mathlib `orthogonalComplement_iSup_eigenspaces_eq_bot` |
| classical solutions off `S` in `W^{1,2}` are weak solutions, and conversely for `C²` weak solutions; `S` is removable for `W^{1,2}` | **Done** (Milestone 11): `cone_isWeakSolution_of_classical`, `cone_classical_of_isWeakSolution`, `mem_W12_of_regular` | `dense_testSubmodule_regular` (reused) |
| interior regularity off `S` for weak solutions with `C^∞` right-hand side (`β_a ≤ 1`) | **Proved**: `exists_isRep_contDiffOn_infty`, `IsRep.contDiffOn_infty`, weakly harmonic case `exists_isRep_contDiffOn_infty_of_isWeakSolution_zero` | `Schauder/InteriorSmooth` |
| rotation symmetry: weak solutions, the Dirichlet problem and the operator `G` commute with the rotations of each cone factor | **Done** (Milestone 11): `cone_isWeakSolution_rot`, `cone_dirichlet_rot_invariant`, `dirichletG_isoLp` | |
| Lemma 3.1, spectral theorem on the link | **Done** (Milestone 12) for every conical coefficient field: `link_spectral`, `cone_link_spectral`. Rellich on the link via a shell (`isCompactOperator_linkFst`), density by Stone–Weierstrass (`denseRange_linkFst`), abstract form spectral theorem (`exists_hilbertBasis_eigenvectors`). Without `λ₀ < λ₁` (`PAPER_REVIEW.md` S6) | Mathlib `homeomorphUnitSphereProd`, `orthogonalComplement_iSup_eigenspaces_eq_bot` |
| Lemma 3.2, maximum principle (used only in Lemma 3.3) | **Replaced** by energy uniqueness (Milestone 11): `eq_zero_of_isWeakSolution_zero_of_mem_H01` | `PAPER_REVIEW.md` S2 |
| Lemma 3.3, expansion of `W^{1,2}` harmonic functions (suspected gap: continuity up to the boundary, `PAPER_REVIEW.md` S2) | **Done** (Milestone 12): `expansion`, `cone_expansion` (`d ≥ 2`, `L²(B_1)` convergence, orthogonal weakly harmonic terms). Proof by the Wronskian identity with radial test functions and Parseval on spheres; no maximum principle (S2 resolved). Supporting: `homogeneous_harmonic`, `isWeakSolution_of_punctured`, `wronskian`, `rayCoeff_eq` | `PAPER_REVIEW.md` S2 |
| **Prop. 2.5**, interior `L²` Hessian bound; uses the cited Lipschitz bound for Dirichlet eigenfunctions [Mon17], [BKMR18, Prop. 5.4] | **Replaced** (Milestone 15) as an input to Theorem 1.1 by `hessian_bound` (`ConicalKahler/Schauder/HessianBound.lean`): for all `D ∈ 𝒟₂`, `∫_{B(p,cR)} |D U|² ≤ C(‖F‖² + R⁻⁴‖v‖²)`, by induction on the number of cone factors (vertex via `product_bochner` and a radial cut-off, far via flattening, general `L²` data by approximation and `H¹₀` residual solutions). The arXiv proof of Prop. 2.5 is not used (its equalities are false, `PAPER_REVIEW.md` V9); the intrinsic weak-Hessian form of Prop. 2.5 is now proved on Euclidean balls in `Schauder/Prop25.lean` (`m4_exists_weak_covariant_hessian_structure`: a genuine `WeakCovariantHessian` on `ball p (c*R)`, `0 < c ≤ 1/4`, with `L²` bound `C(‖F‖² + R⁻⁴‖v.fst‖²)` and adjoint pairing) and on ratio-two cone balls in `Schauder/Prop25ConeBall.lean` (`m4_exists_weak_covariant_hessian_coneBall_ratio_two`, `m4_prop_2_5_coneBall_scaled`, `m4_prop_2_5_coneBall_unscaled`, `m4_exists_weak_covariant_hessian_coneBall_adjoint`). This is the weak covariant Hessian statement; the false equalities V9 and the intrinsic/Euclidean `W^{2,2}` equivalence V10 are neither used nor claimed. Partial intrinsic-Hessian infrastructure: `Laplacian/IntrinsicHessian.lean`, the `𝒟₂` ↔ frame-Hessian dictionary in `Laplacian/IntrinsicHessianOps.lean`, the intrinsic weak covariant Hessian definition/uniqueness/locality/symmetry/classical identification/trace in `Laplacian/WeakCovariantHessian.lean`, and the factorwise divergence inequality `Schauder/DivergenceFactor.lean` (`integrated_cutoff_inequality`). The W^{1,2} weak-Hessian package (weak frame gradient from `W^{1,2}`, uniqueness, locality, symmetry, trace identity with the weak-solution sign, classical/local `orthHess` identification) is in `Laplacian/IntrinsicWeakHessian.lean`. Approximation data and weak `D2Op` representatives (including the distributional pairing and bound without `IsRep`) are in `Schauder/Approximation.lean` (`m4_exists_approx_data`, `m4_exists_weak_D2Op`). See `PAPER_REVIEW.md` C′ | |
| local `C^{2,α}` regularity off the singular set | **Done** (Milestone 15): `exists_isRep`, `IsRep.contDiffOn_three` (`ConicalKahler/Schauder/Regularity.lean`), by induction using rotation and flattening; no literature regularity input | |

### 3.4 Campanato theory and the iteration

| Ingredient | Status | Possible source |
|---|---|---|
| Lemma 2.6, Campanato ⇒ Hölder (uses doubling of `g`-balls) | **Proved** (post-FINISH, `Schauder/ConeCampanato.lean`): transported to `ConeProduct`/`ConeTwo` cone balls on the unit ball and locally on arbitrary Euclidean balls, with explicit constants, cone-ball Ahlfors volume bounds and a `BallFamily` instance. Not needed by the Milestone 15 proof of Theorem 1.1 (Campanato form only). A.e. identification `g' =ᵐ[volume.restrict (ball 0 1)] g` is proved in `Schauder/ConeCampanatoAE.lean`. | `m7_campanato_holder_unit`; `m2_coneProduct_campanato_holder`, `m2_coneProduct_campanato_holder_ball`, `m2_coneTwo_campanato_holder`; `m7_campanato_holder_of_comparable_ae`, `m7_coneProduct_campanato_holder_ae` |
| Lemma 2.7, summing increments over geometric scales | **Proved** (Milestone 14) for abstract ball families: `sum_increments`; Euclidean balls `ballFamily_euclidean` | |
| Lemma 4.3, monotonicity near the vertex | **Proved** (Milestone 14): `cone_decay_near_vertex`, for arbitrary `U ⊆ B_{q+ε}`, `Ω ⊇ B_{1−ε}` | |
| Prop. 5.1, key step; iteration of §5 | **Replaced** (Milestone 15) for Theorem 1.1 by `schauder_small_radii` (`ConicalKahler/Schauder/Main.lean`); the paper's key step itself is also formalised for a fixed model cone in `Schauder/Prop51.lean` (`Prop51KeyStep`, `proposition_5_1_key_step`), with unique continuation and `explicitH2` integral comparison. Uniform choices over a finite family of model cones and the §5 iteration are not claimed. | |
| Remarks 5.2 and 5.3: mixed-derivative vanishing on strata; first-order normal vanishing | **Remark 5.2 proved** on all partial strata in `Schauder/MixedStratumVanishing.lean` (`IsMixedD2`, `MixedAtCone`, `eval_flatten_mixed_noFirst`, `harmonic_partial_mixed_zeroBound`, `weak_partialStrata_campanatoConstant_eq_zero`, `weak_partialStrata_continuousRep_eq_zero`, and the cone-ball interface `schauder_partialStrata_mixed_campanatoConstant_eq_zero`). **Remark 5.3 partial**: `D1Op`, `D1Op.IsNormalAt`, `NiceNormalFirstOrder`, `explicitH2_normalFirstOrder_bound_unit`, `explicitH2_normalFirstOrder_bound`, `explicitH2_normalFirstOrder_bound_center`, `explicitH2_normalFirstOrder_tendsto_zero_at_stratum` and `harmonic_commonVertex_firstOrder_zeroBound`. The full weak-solution first-order estimate for non-harmonic data with Hölder `f` is not claimed. | |

---

## 4. Reuse of existing Lean libraries

**calabi-yau (our dependency, pinned).** Checked at the pinned commit, all usable now:
- Laplacian:
  - `CalabiYau.Riemannian.ΔG` (Laplace–Beltrami), already used here as `laplaceBeltrami`;
  - `KahlerForm.riemannian_laplacian_eq_two_mul_laplacian`.
- Euclidean Sobolev, vendored from DeGiorgi:
  - `Sobolev.Euclidean.MemW1p p f Ω μ` (with weights), `MemW01p`, `MemH01`;
  - `poincare_unitBall_W1p_public`, `sobolev_poincare_unitBall`, `rellich_kondrachov_W01p_seq`.
- Hölder spaces: `HolderBoundOn`.
- Interior Schauder on `ℂⁿ`: `InteriorSchauderEstimate`, proved as `interiorSchauderEstimate_all`.
- Coordinates: `complexToRealCoordinateEquiv : E n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin 2)`.
- Absent: Campanato spaces, Caccioppoli, De Giorgi–Nash–Moser, and the mean-value property.

**EllipticPDE** (github.com/alejandro-soto-franco/EllipticPDE, Apache-2.0, commit `0ccb4cf9`,
2026-10-28; surveyed, not built).

*Contents:*
- No `sorry` or axioms in the library.
- `H¹₀(μ)` for general measures.
- Lax–Milgram (`lax_milgram`), Gårding and Fredholm for bounded measurable coefficients.
- Caccioppoli (`Regularity.caccioppoli`).
- `L²` order-0 Campanato ⇔ Hölder (`Campanato.Haar.campanato_holderOnWith`, `campanatoOn_of_holderOnWith`).
- Interior `H²`/`C^∞` regularity, for Lipschitz or smooth coefficients only.
- **No** De Giorgi–Nash–Moser, Harnack, Schauder estimates or mean-value property.

*Compatibility:* **it cannot be added as a Lake dependency.*
- It pins Lean `v4.35.0-rc3` and Mathlib `c55e6e78`.
- Lake keeps a single Mathlib, so it would be compiled against our `v4.34.1` without ever having been tested there.
- Porting this project to v4.35 is blocked because calabi-yau has no v4.35 version.

*Options:*
- (a) vendor selected files under Apache-2.0 with a NOTICE, as calabi-yau did for DeGiorgi. The likely candidates are the Campanato files and the Lax–Milgram/Caccioppoli files;
- (b) fork and backport to v4.34.1. The name-level scan found only 3 call sites of lemmas newer than v4.34.1, but this is unverified without a build.

*Caveat for weighted spaces:* its `W12 μ` integrates by parts against `μ`, so it is not the
weighted Sobolev space. Upstream's `MemW1p … μ` is. In the paper's real coordinates the cone
Laplacian has bounded measurable, uniformly elliptic coefficients, so Lebesgue measure suffices.

No incompatible dependency has been added.

---

## 5. Proposed milestones

1. **Real cone geometry and `𝒟₂`** (Milestone 8, **done**): real coordinates, uniform equivalence,
   the formal cone distance, `dV_g`, `𝒟₂`, the optimality examples, normalisations. See
   `STATUS.md`.
2. **Sobolev spaces and weak solutions on the real models** (Milestone 9, **done**): `W^{1,2}`,
   `W^{1,2}_0` as Hilbert spaces; Friedrichs–Poincaré; existence and uniqueness (Lax–Milgram);
   Caccioppoli; density of `C_c^∞(Ω \ S)`. See `STATUS.md`.
3. **Compactness and harmonic approximation** (Milestone 10, **done**): Rellich via upstream; the
   intrinsic norm and `div(g⁻¹∇u) = Δ_paper`; Lemma 2.4 uniform in the centre (and the paper's
   compactness argument); dilations, scaled norms and the scaled Caccioppoli inequality; the
   spectral theorem for the Dirichlet problem. See `STATUS.md`.
4. **Weak harmonic functions on the models** (Milestone 11, **done**):
   classical ⇔ weak solutions off `S`; the explicit harmonic functions are weakly harmonic;
   Corollary 3.5 for the span of the paper's list; energy uniqueness; rotations, the symmetric
   Dirichlet problem and the Fourier modes in `θ_a`. Interior regularity off `S` (Weyl's lemma)
   was not attempted here; it is proved for `C^∞` right-hand sides in
   `Schauder/InteriorSmooth.lean`. See `STATUS.md`.
5. **The link and Lemma 3.3** (Milestone 12, **done** except the Fourier-mode item): polar
   coordinates; Lemma 3.1 on the link for conical coefficient fields (link functions on the
   Euclidean sphere, `W^{1,2}(link)` by homogeneous extension to shells, Rellich on a shell,
   Stone–Weierstrass, an abstract form spectral theorem); link eigenfunctions with
   `λ = δ(δ + d − 2)` give weakly harmonic `ρ^δ φ`, and the vertex is removable for `d ≥ 2`;
   Lemma 3.3 by the Wronskian identity, the radial ODE and Parseval. Orthogonality and `L²`
   convergence of the Fourier modes in `θ_a` (not needed for Lemma 3.3) are proved in
   `Sobolev/FourierParseval.lean`; the converse "homogeneous harmonic ⇒ link eigenfunction" is
   proved in `Sobolev/HomogeneousLinkEigen.lean` (`exists_linkPair_isLinkEigen_of_homogeneous`)
   and on the punctured space for `v ∈ W^{1,2}(link)` in `Sobolev/LinkEigenExplicit.lean`
   (`isLinkEigen_of_homogeneous_weakHarmonic`, with explicit angular modes `cos kθ`, `sin kθ` and
   Euclidean coordinate `s_i`). See `STATUS.md`.
6. **Completeness of `𝓗_{≤2+α}`** (Prop. 3.4) (Milestone 13, **done**).
   - The separation of variables on the join was replaced by a completeness argument for an
     explicit family. Harmonic cone polynomials are weakly harmonic, and by the Fischer
     decomposition and Stone–Weierstrass their link restrictions are dense.
   - Homogeneous harmonic functions of different degrees are orthogonal on the link (from the
     radial ODE of Lemma 3.3). So every homogeneous harmonic function is a harmonic cone
     polynomial, and their degrees `∑ k_a/β_a + m` are explicit.
   - Corollary 3.5 now holds for `𝓗_{≤2}`.
   - See `STATUS.md`.
6a. **Decay at the vertex** (Milestone 14, **done**: Lemmas 4.2, 4.3, 2.7, the projection onto
   `𝓗_{≤2}`; see `STATUS.md`). Originally planned as:
   - The `L²(B_1)` projection `Π` onto `𝓗_{≤2}` and the decay
     `‖u − Π u‖_{L²(B_ρ)} ≤ ρ^{2+μ} ‖u‖_{L²(B_1)}` (suitably normalised) for harmonic `u`, from
     `cone_expansion_prop_3_4`.
   - Lemma 4.2 (monotonicity at the vertex).
   - Lemma 2.7 (summing increments over geometric scales).
   - These are the vertex-centred inputs of the Campanato iteration. They do not need Prop. 2.5.
7. **The `L²` Hessian bound and Theorem 1.1** (Milestone 15, **done**): `hessian_bound` replaces
   Prop. 2.5 for the coordinate operators `𝒟₂`, and `schauder_small_radii` together with
   `integral_eval_sq_half_ball` proves `theorem_1_1`. The proof uses `product_bochner`,
   `harmonic_bound`/`harmonic_holder`, `telescope`, flattening and vertex expansion; it does not
   use Prop. 2.5 or the literature regularity results of §5. The intrinsic-Hessian statement of
   Prop. 2.5, the localised Bochner argument of `PAPER_REVIEW.md` §C, and the `β < 1/2` pure
   conical first-order control remain outside this proof.
8. **Outstanding after Theorem 1.1**: (a) `D U` is `α`-Hölder on `ball 0 1 ∩ reg` for the cone
   distance, with the full Hölder norm of `f` on the right-hand side — **proved** in
   `ConicalKahler/Schauder/HolderEstimate.lean` (`m7_holder_second_derivatives`); (b) `coneDist`
   and `ConeProduct` are the length distances of `g` — **proved** in `Real/LengthDistance.lean`
   (`coneDist_eq_sInf_curveLength`, `coneProduct_dist_eq_sInf_prodLength`, over `C¹` resp.
   piecewise-`C¹` curves); (c) the remaining obligations in
   `STATUS.md` (the remaining items under “Decisions affecting definitions”). Also completed:
   the fixed-radius correction (`Schauder/RadiusUpgrade.lean`: `theorem_1_1_upTo`), the formal
   negation of the unrestricted `0 < ρ < 1` estimate
   (`Schauder/RadiusCounterexample.lean`: `not_unrestrictedSchauderEstimate_betaHalf`), the
   whole-ball pointwise Hölder extension (`Schauder/PointwiseSchauder.lean`:
   `pointwise_schauder_extension`), Fourier-mode Parseval and `L²` convergence in `θ_a`
   (`Sobolev/FourierParseval.lean`),
   multiplicity one of the link eigenvalue `0`
   (`Sobolev/LinkEigenZero.lean`), the ratio-2 geodesic-ball Caccioppoli inequality
   (`Sobolev/ConeBallCaccioppoli.lean`), the metric completion of the formal cone models
   (`Real/ConeCompletion.lean`), the whole-chart `fderiv` (`Real/BridgeWhole.lean`), the product
   Laplacian normalisation (`Laplacian/ProductNormalization.lean`) and global `γ`-Hölder
   continuity of `r^γ cos θ` (`Real/RadialHolder.lean`).
9. **Geodesic properties of `d_g`** beyond the length-distance identification
   (`Real/LengthDistance.lean`), wherever a proof needs more than the formulas proved so far.

**Issues in the paper** are recorded separately in `PAPER_REVIEW.md`, which distinguishes errors
verified by computation from suspected ones. The target theorem is not altered.
