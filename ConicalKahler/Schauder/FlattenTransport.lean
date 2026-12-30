module

public import ConicalKahler.Schauder.FlattenMap
public import ConicalKahler.Schauder.FlattenDeriv
public import ConicalKahler.Schauder.FlattenTransportGeneral

/-!
# Weak solutions under flattening

`flatten_transport` follows from the transport of weak solutions under a diffeomorphism with
constant Jacobian and from the derivative of the flattening map.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### `flatten_transport` -/

/-- Weak solutions under a diffeomorphism `Φ : Ω → Ω'` with constant Jacobian `J`.

Put `F' = F ∘ Ψ` and `v' = (u ∘ Ψ, (DΨ)ᵀ (∇u ∘ Ψ))`. The change of variables is
`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`. `φ ↦ φ ∘ Φ`, extended by `0`, maps
test functions on `Ω'` to test functions on `Ω`, with `∇(φ ∘ Φ) = DΦᵀ (∇φ ∘ Φ)`. For the weak
gradient of `v'` against `φ`, cut `v` off near `supp (φ ∘ Φ)` (`cutPair_mem_H01`) and approximate it
by graphs of test functions `ψ`; for `ψ ∘ Ψ` use `integral_mul_fderiv_eq_neg`. -/
theorem transport_isWeakSolution [NeZero d] {c c' : CoeffField 𝔼 volume} {Ω Ω' : Set 𝔼}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') {Φ Ψ : 𝔼 → 𝔼} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hΨ : ContDiffOn ℝ ∞ Ψ Ω') (hΦm : MapsTo Φ Ω Ω') (hΨm : MapsTo Ψ Ω' Ω)
    (hl : ∀ x ∈ Ω, Ψ (Φ x) = x) (hr : ∀ z ∈ Ω', Φ (Ψ z) = z) {J M : ℝ} (hJ : 0 < J)
    (hdet : ∀ x ∈ Ω, |(fderiv ℝ Φ x).det| = J) (hM : ∀ x ∈ Ω, ‖fderiv ℝ Φ x‖ ≤ M)
    (hM' : ∀ z ∈ Ω', ‖fderiv ℝ Ψ z‖ ≤ M)
    (hA : ∀ x ∈ Ω, ∀ ξ η : 𝔼, ⟪c'.A (Φ x) ξ, η⟫_ℝ =
      ⟪c.A x (ContinuousLinearMap.adjoint (fderiv ℝ Φ x) ξ),
        ContinuousLinearMap.adjoint (fderiv ℝ Φ x) η⟫_ℝ)
    {F : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω} (hv : c.IsWeakSolution F v) :
    ∃ (F' : Lp ℝ 2 (volume.restrict Ω')) (v' : L2Pair volume Ω'), c'.IsWeakSolution F' v' ∧
      (∀ᵐ x ∂volume.restrict Ω, F' (Φ x) = F x) ∧
      (∀ᵐ x ∂volume.restrict Ω, v'.fst (Φ x) = v.fst x) ∧
      ‖F'‖ ^ 2 = J * ‖F‖ ^ 2 ∧ ‖v'.fst‖ ^ 2 = J * ‖v.fst‖ ^ 2 :=
  transport_isWeakSolution_m3 hΩ hΩ' hΦ hΨ hΦm hΨm hl hr hJ hdet hM hM' hA hv

/-- The derivative of the flattening map. At `w ≠ 0` with `u = w / ‖w‖` the derivative of
`develop t` sends `u` to `develop t u` and `I * u` to `t • (I * develop t u)`; the other directions
are kept. So the Jacobian is `β_b`, the norms are `≤ 1` and `≤ β_b⁻¹`, and `g⁻¹` goes to the
inverse metric of the flattened model. -/
theorem fderiv_swarmPhi_facts [NeZero d] {e : RealConeIndex κ ι ≃ Fin d} {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d} (hb : (β b).beta ≤ 1) {x : 𝔼}
    (hx : ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    |(fderiv ℝ (swarmPhi e β b e') x).det| = (β b).beta ∧
    ‖fderiv ℝ (swarmPhi e β b e') x‖ ≤ 1 ∧
    ‖fderiv ℝ (swarmPsi e β b e') (swarmPhi e β b e' x)‖ ≤ (β b).beta⁻¹ ∧
    ∀ ξ η : 𝔼, ⟪(coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').A (swarmPhi e β b e' x) ξ, η⟫_ℝ =
      ⟪(coneCoeff β e).A x (ContinuousLinearMap.adjoint (fderiv ℝ (swarmPhi e β b e') x) ξ),
        ContinuousLinearMap.adjoint (fderiv ℝ (swarmPhi e β b e') x) η⟫_ℝ :=
  fderiv_swarmPhi_facts_m7 hb hx

theorem flatten_transport [NeZero d] (β : κ → ConeAngle) (b : κ) (hb : (β b).beta ≤ 1)
    (e : RealConeIndex κ ι ≃ Fin d) (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ Ω, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {F : Lp ℝ 2 (volume.restrict Ω)} {v : L2Pair volume Ω}
    (hv : (coneCoeff β e).IsWeakSolution F v) (Φ : 𝔼 → 𝔼)
    (hΦ : ∀ x, Φ x = coordIso e' (flatten β b ((coordIso e).symm x))) :
    IsOpen (Φ '' Ω) ∧ InjOn Φ Ω ∧
      ∃ (F' : Lp ℝ 2 (volume.restrict (Φ '' Ω))) (v' : L2Pair volume (Φ '' Ω)),
        (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution F' v' ∧
        (∀ᵐ x ∂volume.restrict Ω, F' (Φ x) = F x) ∧
        (∀ᵐ x ∂volume.restrict Ω, v'.fst (Φ x) = v.fst x) ∧
        ‖F'‖ ^ 2 = (β b).beta * ‖F‖ ^ 2 ∧ ‖v'.fst‖ ^ 2 = (β b).beta * ‖v.fst‖ ^ 2 := by
  obtain rfl : Φ = swarmPhi e β b e' := funext hΦ
  have hl : ∀ x ∈ Ω, swarmPsi e β b e' (swarmPhi e β b e' x) = x :=
    fun x hx => swarmPsi_swarmPhi hb (hs x hx)
  have hopen : IsOpen (swarmPhi e β b e' '' Ω) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    have hstrict : HasStrictFDerivAt (swarmPhi e β b e') (fderiv ℝ (swarmPhi e β b e') x) x :=
      (swarm_contDiffAt_swarmPhi (n := 1) (hs x hx)).hasStrictFDerivAt (by norm_num)
    have hdet : (fderiv ℝ (swarmPhi e β b e') x).det ≠ 0 := by
      have := (fderiv_swarmPhi_facts (e := e) (e' := e') hb (hs x hx)).1
      intro h
      rw [h, abs_zero] at this
      exact (β b).pos.ne this
    have hsurj : (fderiv ℝ (swarmPhi e β b e') x).range = ⊤ := by
      have h2 := LinearMap.range_eq_top.mpr
        ((LinearMap.equivOfDetNeZero (fderiv ℝ (swarmPhi e β b e') x : 𝔼 →ₗ[ℝ] 𝔼) hdet).surjective)
      exact h2
    rw [← hstrict.map_nhds_eq_of_surj hsurj, mem_map]
    exact mem_of_superset (hΩ.mem_nhds hx) (subset_preimage_image _ _)
  have hinj : InjOn (swarmPhi e β b e') Ω := fun x hx y hy hxy => by
    rw [← hl x hx, ← hl y hy, hxy]
  refine ⟨hopen, hinj, ?_⟩
  refine transport_isWeakSolution (c := coneCoeff β e) hΩ hopen (Φ := swarmPhi e β b e')
    (Ψ := swarmPsi e β b e') (M := (β b).beta⁻¹)
    (fun x hx => (swarm_contDiffAt_swarmPhi (hs x hx)).contDiffWithinAt) ?_ (mapsTo_image _ _) ?_
    hl ?_ (β b).pos (fun x hx => (fderiv_swarmPhi_facts hb (hs x hx)).1)
    (fun x hx => (fderiv_swarmPhi_facts hb (hs x hx)).2.1.trans
      ((one_le_inv₀ (β b).pos).mpr hb)) ?_
    (fun x hx => (fderiv_swarmPhi_facts hb (hs x hx)).2.2.2) hv
  · rintro _ ⟨x, hx, rfl⟩
    refine (swarm_contDiffAt_swarmPsi ?_).contDiffWithinAt
    rw [swarm_coord_symm_swarmPhi]
    exact (swarm_planeComplex_flatten_inv_conditions hb (hs x hx)).1
  · rintro _ ⟨x, hx, rfl⟩
    rw [hl x hx]
    exact hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [hl x hx]
  · rintro _ ⟨x, hx, rfl⟩
    exact (fderiv_swarmPhi_facts hb (hs x hx)).2.2.1

end ConicalKahler.Sobolev
