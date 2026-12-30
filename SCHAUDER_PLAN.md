Complete a Lean 4 formalization in my public GitHub repository MdeBorbon/LeanConicalKahler.

GOAL
Prove Theorem 1.1 of de Borbon–Edwards, "Schauder estimates on products of cones" (arXiv 2002.07668), as `theorem_1_1` below: no sorry, and no axioms except propext, Classical.choice, Quot.sound.
What is needed from Sections 2–4 of the paper is already proved in ConicalKahler/Sobolev. What is missing is Prop. 2.5, Lemmas 2.6 and 4.1, Prop. 5.1 and the iteration of Section 5. Do NOT follow the paper or items 7–8 of ROADMAP.md §5 there: the arXiv proof of Prop. 2.5 has a confirmed error (PAPER_REVIEW.md, V9). The plan below is a different proof. Its statement hessian_bound replaces Prop. 2.5, and the other missing statements are not needed. It uses no regularity theory from the literature.

SETUP
1. Clone the repository once. No second project, copy or fork. Lean, Mathlib and calabi-yau are pinned: never run `lake update`.
2. Create the branch `schauder` from main and merge origin/tangential-regularity into it. You need its Sobolev/Translation.lean. Its Sobolev/Tangential.lean is not used.
3. Read STATUS.md, including the technical notes under "Blockers". Run `lake exe cache get`, then `lake build ConicalKahler.Sobolev.VertexDecay ConicalKahler.Sobolev.Translation`. While you work build single modules, not the whole library.
4. Save this whole prompt as SCHAUDER_PLAN.md. Create SCHAUDER_PROGRESS.md (done, open, notes).
5. Create the two Lean files at the end of this prompt and compile them. They compile with the pinned versions. Then move the statements of Interface.lean, still with sorry, to the files 1–11 named in the plan (all in ConicalKahler/Schauder/, same header) and delete Interface.lean. Imports: 4 uses 1, 2, 3; 6 uses 4, 5; 7 uses 1, 5, 6; 8 uses 7; 10 uses 6, 7, 9; 11 uses 3, 6, 8, 10. Files 1, 2, 3, 5, 9 are independent and can be done in parallel.

RULES
- Statement.lean is frozen. If you think it is wrong, write the reason in SCHAUDER_PROGRESS.md and do not change it.
- If another statement is false or awkward, make the smallest change from which theorem_1_1 still follows, and record it in SCHAUDER_PROGRESS.md.
- `sorry` marks open statements, on this branch only. Put [skip ci] in the commit messages while one is left. No axiom, opaque, admit or native_decide.
- Helper lemmas and further files are welcome. Search ConicalKahler/ and Mathlib before you prove something again.
- Commit after every finished lemma, push often, and always push before the usage runs out. Never force push.
- Do not stop at checkpoints and do not ask me for confirmation. If one statement resists, go on with another one and come back.

PLAN
Notation. `IsWeakSolution F v` means −div(g⁻¹∇v) = F. Δ is the paper's Laplacian. The model is identified with ℝ^d by coordIso e. reg = regularModel, N(u;p,R) = √(scaledNormSq u (ball p R) R), ϱ(p) = max_a |p.cone a| (0 if κ is empty), p₀ = p with all cone components set to 0, n = card κ, K = 16√n. A vertex point is a p with p = p₀. C and c depend only on β, d, μ, α. Inductions on card κ are over all types κ, ι with the same d. Two C² representatives of the same v agree on reg. Polar coordinates of a point: polarOf, polarOf_toModel in Sobolev/Classical.lean. Linearity of the operators D: Real/D2Linear.lean.

1. VertexAt.lean: vertex_expansion. Translate and dilate cone_vertex_decay (IsWeakSolution.transPair, coneCoeffA_add_eucl, IsWeakSolution.dilate, coneCoeffA_smul, comp_smul_mem_explicitH2). N(P) ≤ N(h) because P is an orthogonal projection. Also prove
(1b) for P ∈ explicitH2 β, R > 0: |P| ≤ C N(P;0,R) and |fderiv P| ≤ C R⁻¹ N(P;0,R) on ball 0 R ∩ reg; DP is constant on reg with |DP| ≤ C R⁻² N(P;0,R) (corollary_3_5); N(P;0,tR) ≤ C t² N(P;0,R) for t ≥ 1. Use finiteDimensional_explicitH2 and dilation.

2. ExpansionC2.lean: contDiffOn_of_expansion. Compare the polynomials at y and y' on ball y |y−y'|. The coefficients of a quadratic polynomial are bounded by its L² norm on a ball. So a, L, Q satisfy Taylor estimates, which give the derivatives. Lebesgue differentiation gives u = a a.e.

3. Telescope.lean: telescope. On B_k = ball x (r/2^k) let w_k ∈ H01(B_k) solve the equation with right-hand side g (existsUnique_H01_isWeakSolution). Put h₀ = u − w₀ and G_k = w_(k+1) − w_k on B_(k+1). The bounds are lam_mul_norm_fst_le. No compactness and no small parameters.

4. Euclid.lean: the case κ empty of exists_isRep, contDiffOn_three, harmonic_bound and harmonic_holder (μ ≤ 1). Every point is a vertex point. Harmonic functions: apply 1 at every y ∈ ball p (R/2) with radius R/2, then 2. exists_isRep: at every y apply 3 to u + f(y)q, where q is a quadratic with Δq = 1, then 1 to h₀ and to every G_k. The sum of the resulting polynomials converges by (1b). Conclude with 2. contDiffOn_three: ∂_i U is a weak solution with right-hand side ∂_i f, so it is C².

5. Flatten.lean: flatten_transport, flatten_ball, eval_flatten.
flatten_transport: first prove transport for any injective C^∞ map Φ on an open Ω with DΦ and its inverse bounded, |det DΦ| = J constant and ⟨A'(Φx)ξ,η⟩ = ⟨A(x)DΦᵀξ, DΦᵀη⟩. φ ↦ φ∘Φ maps test functions on Φ(Ω) to test functions on Ω. The map (u,G) ↦ (u∘Φ⁻¹, (DΦᵀ)⁻¹G∘Φ⁻¹) is bounded and sends graphs of test functions to graphs, hence H01 to H01. Localise with cutPair_mem_H01 to get W12. Compare isoPair in Rotation.lean. For flatten, J = β_b, and develop t sends the unit frame e_r, e_θ at w to e_r', t e_θ' at develop t w.
eval_flatten: with r = |y_b|, φ = β_b arg y_b and X, Y the two new Euclidean coordinates,
∂_r = cosφ ∂_X + sinφ ∂_Y;  r⁻¹∂_θ = β(−sinφ ∂_X + cosφ ∂_Y);  Δ_β = ∂_XX + ∂_YY;
∂_r² = cos²φ ∂_XX + 2 sinφ cosφ ∂_XY + sin²φ ∂_YY;
r⁻²∂_θ² = β²(sin²φ ∂_XX − 2 sinφ cosφ ∂_XY + cos²φ ∂_YY) − β² r⁻¹(cosφ ∂_X + sinφ ∂_Y);
r⁻¹∂_r∂_θ = β(−sinφ cosφ ∂_XX + (cos²φ − sin²φ) ∂_XY + sinφ cosφ ∂_YY) + β r⁻¹(−sinφ ∂_X + cosφ ∂_Y).
To apply these at p, first rotate with rotE so that p.cone b > 0. The operators of 𝒟₂ commute with rotations.

6. Regularity.lean: exists_isRep and contDiffOn_three for all κ, by induction on card κ. Near y ∈ reg choose b, rotate, flatten b, use the induction hypothesis and pull back. For a global U take the limit of the averages of v over small balls.

7. HarmonicBound.lean: harmonic_bound, by induction on card κ. Let ϱ = ϱ(p) = |p.cone b|.
(far) R ≤ ϱ/2: flatten b on ball p R, use the induction hypothesis at flatten p, and eval_flatten with r⁻¹ ≤ 1/(2R).
ϱ/2 < R ≤ Kϱ: restrict to ball p (ϱ/2).
R > Kϱ: ball p₀ (R/2) ⊆ ball p R. Take P from 1 at p₀ (μ = 0 is enough) and w = h − P(· − p₀). Then N(w;p,ϱ/2) ≤ C (ϱ/R)² N(h;p,R). Apply (far) to w on ball p (ϱ/2) and (1b) to P.

8. HarmonicHolder.lean: harmonic_holder, by induction on card κ. Let y ∈ reg, δ = |y − p| < cR, N = N(h;p,R).
(far) R ≤ ϱ/2: flatten b. τ is the same combination, with coefficients taken at p, of the constants τ' at flatten p. The coefficients have Lipschitz constant C/ϱ in y.
ϱ/2 < R ≤ Kϱ: restrict to ball p (ϱ/2).
R > Kϱ: P and w as in 7, now with exponent 2+μ. Put τ = DP + τ_w with τ_w from (far) for w on ball p (ϱ/2), and τ_w = 0 if ϱ = 0. Then |τ_w| ≤ C (ϱ/R)^μ R⁻² N. If δ < c'ϱ use (far) for w. If δ ≥ c'ϱ use harmonic_bound for w on ball y δ: |Dw(y)| ≤ C δ⁻² (δ/R)^(2+μ) N.
For ∂_{s_i} argue in the same way; ∂_{s_i}P is affine in s.

9. ProductBochner.lean: integral_divergence_eq_zero, circle_inequality, product_bochner.
integral_divergence_eq_zero: multiply W by Π_a planeCut m (for the plane of the factor a), which vanishes near the singular set, and use integral_closedBall_norm_gradient_planeCut_le with Cauchy–Schwarz.
circle_inequality: integrate (e^{ibt}z)' and use e^{2πib} ≠ 1.
product_bochner: let X_a = ∂_{r_a}, Y_a = (β_a r_a)⁻¹∂_{θ_a}, S_i = ∂_{s_i}, L_a = X_a² + r_a⁻¹X_a + Y_a², L_i = S_i², ∇_a u = (X_a u)X_a + (Y_a u)Y_a, ∇_i u = (S_i u)S_i. Fields of different factors commute; div X_a = r_a⁻¹, div Y_a = div S_i = 0. On reg:
(i) for different factors j, k: L_j v · L_k v = |∇_j∇_k v|² + div(L_k v ∇_j v − Σ_Z Zv ∇_k(Zv)), where Z runs over the fields of j and |∇_j∇_k v|² is the sum of the squares (Z'Zv)²;
(ii) with p = X_a v, q = Y_a v, H_rr = X_a p, H_rθ = X_a q = Y_a p − q/r, H_θθ = Y_a q + p/r: H_rr H_θθ − H_rθ² = div((p Y_a q + (p²+q²)/(2r)) X_a − p X_a q Y_a).
By integral_divergence_eq_zero, ∫(Δv)² = Σ_j ∫(L_j v)² + Σ_{j≠k} ∫|∇_j∇_k v|², and ∫(H_rr² + 2H_rθ² + H_θθ²) = ∫(L_a v)² if β_a < 1/2. The field in (ii) is bounded if β_a < 1/2: |∂_θ v| ≤ 2π sup|∂_θ² v| on circles, because ∂_θ v has mean zero, and r⁻¹∂_r v = L_a v − ∂_r² v − (βr)⁻²∂_θ² v.
From H to 𝒟₂: r⁻²∂_θ² v = β²(H_θθ − p/r), r⁻¹∂_r∂_θ v = β(H_rθ + q/r), and z = p + iq satisfies ∂_θ z + iβz = βr(H_rθ + iH_θθ), so circle_inequality bounds ∫|z/r|² by C∫(H_rθ² + H_θθ²).

10. HessianBound.lean: hessian_bound. First let F be smooth on reg and zero near the singular set.
Vertex point p: let η = ψ(|y−p|²/R²) be smooth, 1 on ball p (R/4), supported in ball p (R/2). Apply product_bochner to v = ηU. It is C³ on reg by contDiffOn_three. The bounds it needs hold near the singular set by harmonic_bound on balls of a fixed radius, where U is harmonic, and elsewhere by compactness. Δ(ηU) = −ηF + 2⟨∇η,∇U⟩_g + UΔη, and exists_caccioppoli_ball_scaled bounds ∇U.
Any p, by induction on card κ, ϱ = ϱ(p): R ≤ ϱ/2 flatten b (first-order terms by Caccioppoli); ϱ/2 < R ≤ Kϱ restrict; R > Kϱ use the vertex point p₀ with radius R/2.
General F ∈ L²: take F_j smooth with compact support in the regular part of the ball, F_j → F in L². Let z_j ∈ H01 solve −Δz_j = F − F_j and apply the first part to v − z_j. Pass to the limit in ∫(DU)φ = ∫U D*φ for test functions φ on the regular part of ball p (cR).

11. Main.lean: theorem_1_1. Take U from exists_isRep. Fix x ∈ ball 0 1 and a quadFn q with Δq = 1 (paperLaplacian_quadFn). Then û = u − f(x)q solves −Δû = g = f(x) − f, and |g(y)| ≤ H|x−y|^α on ball x 1, because the cone distance is at most the Euclidean one (ConeProduct.dist_bounds_of_le_one). Apply telescope with r = 1. On ball x (c/2^m) ∩ reg the C² representatives satisfy DÛ = DW_m + DH₀ − Σ_{k<m} DG_k. By hessian_bound ∫(DW_m)² ≤ C H² 2^(−2mα−md). By harmonic_holder |DG_k(y) − τ_k| ≤ C (2^k|y−x|)^μ H 2^(−kα) and |τ_k| ≤ C H 2^(−kα), and similarly for h₀ with N(û;x,1). So τ = D(f(x)q) + τ(h₀) − Σ_k τ_k works for small radii. The cone ball B(x,ρ) lies in ball x (ρ/ConeProduct.lowerConst β) (ConeProduct.ball_subset). For the remaining radii up to 1/2 cover B(x,1/2) by small balls from one fixed finite net of ball 0 2 and use hessian_bound on each. They stay in B(x,1), where |f| ≤ |f(x)| + H.

FINISH
When no sorry is left: import the new modules in ConicalKahler.lean, add ConicalKahlerTest/Schauder.lean (theorem_1_1 on C(S¹_{4π/3}) × ℝ with μ = 1/2, α = 1/4), run `lake build` and `lake env lean scripts/AxiomAudit.lean`, update STATUS.md, ROADMAP.md, PAPER_REVIEW.md and README.md, delete the two SCHAUDER_*.md files, push without [skip ci], and when CI is green open a pull request into main. I merge it myself. In PAPER_REVIEW.md write the new proof in about one page (it resolves S1) and record that (1.2) cannot hold for all 0 < ρ < 1 with a uniform constant: on C(S¹_{2πβ}) × ℝ take u = R^N P_N(s/R), D = ∂_s², x → (0,1), ρ → 1 and N → ∞.
Then continue on a new branch made from `schauder`, in this order, until the usage is spent: (a) DU is α-Hölder on ball 0 1 ∩ reg for the cone distance, with the full Hölder norm of f on the right-hand side; (b) the distances coneDist and ConeProduct are the length distances of g; (c) the other outstanding obligations in STATUS.md.
At the end report only what compiled, every statement you changed, and every open statement with its obstruction.

