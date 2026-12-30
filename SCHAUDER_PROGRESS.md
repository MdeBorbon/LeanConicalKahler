# SCHAUDER_PROGRESS

Branch `schauder` (created from `main`, merged with `omm/tangential-regularity` at `426b132`).

## Done

- Branch `schauder` created; prompt saved as `SCHAUDER_PLAN.md`.
- `ConicalKahler/Schauder/Statement.lean` frozen, compiles.
- `Interface.lean` split into 11 modules (all compile with `sorry`):
  1. `VertexAt.lean` — `vertex_expansion` (plus room for (1b) helper bounds).
  2. `ExpansionC2.lean` — `contDiffOn_of_expansion`.
  3. `Telescope.lean` — `telescope`.
  4. `Euclid.lean` — empty-κ base cases `exists_isRep_empty`, `IsRep.contDiffOn_three_empty`,
     `harmonic_bound_empty`, `harmonic_holder_empty`.
  5. `Flatten.lean` — `develop`, `flatten`, `flatten_transport`, `flatten_ball`, `eval_flatten`.
  6. `Regularity.lean` — `exists_isRep`, `IsRep.contDiffOn_three`.
  7. `HarmonicBound.lean` — `harmonic_bound`.
  8. `HarmonicHolder.lean` — `harmonic_holder`.
  9. `ProductBochner.lean` — `integral_divergence_eq_zero`, `circle_inequality`, `product_bochner`.
  10. `HessianBound.lean` — `hessian_bound`.
  11. `Main.lean` — `theorem_1_1`.

## Swarm `smya5e4w4` (ended solved, 6 accepted)

Accepted: m7 (`circle_inequality`, Fourier proof), m2 (`circle_inequality`, ODE proof),
m8 (`vertex_expansion`), m1 (`telescope`), m9 (`telescope`), m10 (`integral_divergence_eq_zero`).
All accepted proofs were compiled and scanned by the coordinator; m8/m1/m10 (and the
elementary circle proof) are integrated.

## Notes

- Empty-κ base cases in `Euclid.lean` use the `_empty` suffix; the induction in
  `Regularity.lean`/`HarmonicBound.lean`/`HarmonicHolder.lean` will consume them instead of the
  general statements. This is a naming choice only; statement content is the κ-empty
  specialization of the Interface statements.

## Open


## Final state of this session (branch `schauder`, pushed)

All Schauder modules build (`lake build` targets through `Main`, exit 0). Twelve of the original
target theorems are fully proved with no `sorry` in their declarations:
`vertex_expansion`, `telescope`, `circle_inequality`, `integral_divergence_eq_zero`,
`flatten_ball`, `eval_flatten`, `harmonic_bound_empty`, `harmonic_holder_empty`,
`contDiffOn_of_expansion`, `IsRep.contDiffOn_three_empty`, `exists_isRep`, and
`IsRep.contDiffOn_three`.

Seven `sorry`s remain:
- `Euclid.exists_isRep_empty`: no completed construction; prior partial libraries
  (`smya80sv5/m3/RepProof.lean`, `smya5e4w4/m4/MainProof.lean`) stop before the representative.
- `Flatten.flatten_transport`: needs general change-of-variables weak-solution transport
  (openness/injectivity of `flatten`, test-function pullback, `W12`/`H01` transport and
  Jacobian `β_b` norm scaling); partial Jacobian/inverse libraries exist in
  `smya9kety/m9/FullTransport.lean`, `smya80sv5/m4/DevLog.lean`.
- `HarmonicBound.harmonic_bound`: general induction needs the general-angle explicitH2 bounds
  and far/intermediate/vertex assembly; empty case is proved in `Euclid.lean`, partial general
  libraries in `smya9kety/m5/HB_Explicit.lean`, `m10/HarmonicBoundProof.lean`.
- `HarmonicHolder.harmonic_holder`: needs the same general assembly; empty case is proved.
- `ProductBochner.product_bochner`: full pointwise Bochner identities, integrability, and the
  global integral estimate; partial vector-field/divergence libraries in
  `smya9kety/m8/ProductCombined.lean`.
- `HessianBound.hessian_bound`: general L² forcing approximation/cutoff/limit argument and
  general induction; harmonic (F = 0) case and cutoff libraries are partial.
- `Main.theorem_1_1`: assembling telescope + harmonic_holder + hessian_bound into the frozen
  `SchauderEstimate` (finite cone-ball net covering and summing). Partial assembly in
  `smya9kety/m3/Proof.lean` stops at the covering step (`sorry` at line 1194).
