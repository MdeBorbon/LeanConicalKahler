# SCHAUDER_PROGRESS

Branch `schauder` (from `main`, merged with `tangential-regularity` at `426b132`).
`ConicalKahler/Schauder/Statement.lean` is frozen.

## State on 30 December 2026

`lake build ConicalKahler.Schauder.Main` succeeds. `theorem_1_1` is proved from the 21 smaller
statements listed under "Open". Each of them has `**Open.**` and a proof sketch in its docstring.
They are independent of each other: every one uses only statements that are already in the files.

Free of `sorry`, also in everything they use (`#print axioms`): `vertex_expansion`,
`contDiffOn_of_expansion`, `telescope`, `flatten_ball`, `eval_flatten`,
`integral_divergence_eq_zero`, `circle_inequality`, `harmonic_bound_empty`,
`harmonic_holder_empty`, `continuousOn_eval`, `HessianBoundAt.of_subball`, `hessianBound_near`.

## Proved from the reduced list

- `FlattenTransport.fderiv_swarmPhi_facts`
- `HarmonicBound.explicitH2_bounds`
- `ProductBochner.contDiffOn_frameD`
- `ProductBochner.eval_eq_frameD`
- `ProductBochner.integral_frameDiv_eq_zero`
- `ProductBochner.integral_lap_sq`
- `ProductBochner.integral_lap_mul_lap`
- `ProductBochner.integral_lap_mul_ss`
- `ProductBochner.integral_ss_mul_ss`

## Open

| File | Statement | Used for |
|---|---|---|
| `FlattenTransport.lean` | `transport_isWeakSolution` | `flatten_transport` |
| `Euclid.lean` | `expansion_at_centre_empty`, `exists_local_rep_empty` | `exists_isRep_empty` |
| `ProductBochner.lean` | `exists_first_order_bound` | `product_bochner` |
| `HarmonicBound.lean` | `harmonicBound_far`, `harmonicBound_near` | `harmonic_bound` |
| `HarmonicHolder.lean` | `harmonicHolder_far`, `harmonicHolder_near` | `harmonic_holder` |
| `HessianBound.lean` | `hessianBound_vertex_smooth`, `hessianBound_vertex`, `hessianBound_far` | `hessian_bound` |
| `Main.lean` | `schauder_small_radii` | `theorem_1_1` |

`flatten_transport` and `exists_isRep_empty` come first: `exists_isRep` and `IsRep.contDiffOn_three`
rest on them, and with them almost everything else.

## Files added on 30 December

- `Glue.lean`: uniqueness and gluing of `C²` representatives (moved from `Regularity.lean`).
- `FlattenMap.lean`: smoothness and inverse of the flattening map (moved from `Regularity.lean`).
- `FlattenTransport.lean`: `flatten_transport` (moved from `Flatten.lean`) from its two steps.
- `EvalContinuous.lean`: `D U` is continuous off the singular set where `U` is `C²`.

## Partial proofs that are not in the repository

They are in the workspace of the first session and should be saved in `wip/` (not imported):
`smya80sv5/m3/RepProof.lean`, `smya5e4w4/m4/MainProof.lean` (`exists_isRep_empty`),
`smya9kety/m9/FullTransport.lean`, `smya80sv5/m4/DevLog.lean` (`flatten_transport`),
`smya9kety/m5/HB_Explicit.lean`, `m10/HarmonicBoundProof.lean` (`harmonic_bound`),
`smya9kety/m8/ProductCombined.lean` (`product_bochner`), `smya9kety/m3/Proof.lean` (`theorem_1_1`).
The covering step at which the last one stopped is now proved: `integral_eval_sq_half_ball`.

## Notes

- The case `κ` empty has the suffix `_empty` (`Euclid.lean`).
- No statement of the original interface was changed.
