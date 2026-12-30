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
