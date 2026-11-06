module

public import ConicalKahler.Sobolev.Rotation

/-!
# Translations of Sobolev pairs and weak solutions

For a vector `v` and open sets with `(· + v)⁻¹(Ω) = Ω'`, the translation `u ↦ u(· + v)` maps
`L²(Ω)` isometrically to `L²(Ω')` (`transLp`), and maps pairs `(u, ∇u)` to `(u(· + v), (∇u)(· + v))`
(`transPair`). It preserves `W^{1,2}` (`transPair_mem_W12`). For coefficient fields invariant under
the translation, `A(x + v) = A(x)`, it maps weak solutions of `-div(A ∇u) = f` to weak solutions with
right-hand side `f(· + v)` (`CoeffField.IsWeakSolution.transPair`).

The cone Laplacian is invariant under translations in the Euclidean directions `s_i`
(`coneCoeffA_add_eucl`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

section Translation

variable [NeZero d] (v : EuclideanSpace ℝ (Fin d)) {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}

theorem measurePreserving_add_restrict (hΩ : MeasurableSet Ω) (hΩ' : (· + v) ⁻¹' Ω = Ω') :
    MeasurePreserving (· + v) (volume.restrict Ω') (volume.restrict Ω) := by
  subst hΩ'
  exact (measurePreserving_add_right volume v).restrict_preimage hΩ

/-- `u ↦ u(· + v)` from `L²(Ω)` to `L²(Ω')`, `Ω' = Ω − v`. -/
def transLp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (hΩ : MeasurableSet Ω)
    (hΩ' : (· + v) ⁻¹' Ω = Ω') : Lp E 2 (volume.restrict Ω) →ₗᵢ[ℝ] Lp E 2 (volume.restrict Ω') :=
  Lp.compMeasurePreservingₗᵢ ℝ (· + v) (measurePreserving_add_restrict v hΩ hΩ')

theorem transLp_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hΩ : MeasurableSet Ω)
    (hΩ' : (· + v) ⁻¹' Ω = Ω') (f : Lp E 2 (volume.restrict Ω)) :
    transLp v E hΩ hΩ' f =ᵐ[volume.restrict Ω'] fun x => f (x + v) :=
  Lp.coeFn_compMeasurePreserving f _

/-- The translation of pairs `(u, G) ↦ (u(· + v), G(· + v))`. -/
def transPair (hΩ : MeasurableSet Ω) (hΩ' : (· + v) ⁻¹' Ω = Ω') (u : L2Pair volume Ω) :
    L2Pair volume Ω' :=
  WithLp.toLp 2 (transLp v ℝ hΩ hΩ' u.fst, transLp v 𝔼 hΩ hΩ' u.snd)

@[simp] theorem transPair_fst (hΩ : MeasurableSet Ω) (hΩ' : (· + v) ⁻¹' Ω = Ω')
    (u : L2Pair volume Ω) : (transPair v hΩ hΩ' u).fst = transLp v ℝ hΩ hΩ' u.fst := rfl

@[simp] theorem transPair_snd (hΩ : MeasurableSet Ω) (hΩ' : (· + v) ⁻¹' Ω = Ω')
    (u : L2Pair volume Ω) : (transPair v hΩ hΩ' u).snd = transLp v 𝔼 hΩ hΩ' u.snd := rfl

/-- Change of variables `∫_{Ω'} g(x + v) dx = ∫_Ω g`. -/
theorem setIntegral_comp_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hΩ : MeasurableSet Ω) (hΩ' : (· + v) ⁻¹' Ω = Ω') (g : 𝔼 → E) :
    ∫ x in Ω', g (x + v) = ∫ y in Ω, g y :=
  (measurePreserving_add_restrict v hΩ hΩ').integral_comp
    (Homeomorph.addRight v).measurableEmbedding g

theorem IsTestFn.comp_sub {ψ : 𝔼 → ℝ} (hψ : IsTestFn Ω' ψ) (hΩ' : (· + v) ⁻¹' Ω = Ω') :
    IsTestFn Ω fun y => ψ (y - v) := by
  refine ⟨hψ.contDiff.comp (contDiff_id.sub contDiff_const),
    hψ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight v), ?_⟩
  intro y hy
  have h := hψ.tsupport_subset (tsupport_comp_subset_preimage ψ
    (continuous_id.sub continuous_const) hy)
  rw [← hΩ', mem_preimage] at h
  simpa using h

theorem IsTestFn.comp_add {φ : 𝔼 → ℝ} (hφ : IsTestFn Ω φ) (hΩ' : (· + v) ⁻¹' Ω = Ω') :
    IsTestFn Ω' fun x => φ (x + v) := by
  refine ⟨hφ.contDiff.comp (contDiff_id.add contDiff_const),
    hφ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight v), ?_⟩
  intro x hx
  rw [← hΩ']
  exact hφ.tsupport_subset (tsupport_comp_subset_preimage φ
    (continuous_id.add continuous_const) hx)

theorem fderiv_comp_sub_apply (ψ : 𝔼 → ℝ) (x : 𝔼) :
    fderiv ℝ (fun y => ψ (y - v)) (x + v) = fderiv ℝ ψ x := by
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := ψ) (x := x + v) (-v)
  simp only [← sub_eq_add_neg, add_sub_cancel_right] at h
  exact h

theorem gradient_comp_sub (ψ : 𝔼 → ℝ) (x : 𝔼) :
    gradient (fun y => ψ (y - v)) (x + v) = gradient ψ x := by
  simp only [gradient, fderiv_comp_sub_apply]

/-- **`W^{1,2}` is invariant under translations.** -/
theorem transPair_mem_W12 (hΩ : MeasurableSet Ω) (hΩ' : (· + v) ⁻¹' Ω = Ω')
    {u : L2Pair volume Ω} (hu : u ∈ W12 volume Ω) : transPair v hΩ hΩ' u ∈ W12 volume Ω' := by
  refine mem_W12_of_integral fun ψ hψ w => ?_
  have hψv := hψ.comp_sub v hΩ'
  have hW := integral_fst_mul_fderiv hu hψv w
  have e1 : ∫ x in Ω', (transPair v hΩ hΩ' u).fst x * fderiv ℝ ψ x w =
      ∫ y in Ω, u.fst y * fderiv ℝ (fun y => ψ (y - v)) y w := by
    rw [← setIntegral_comp_add v hΩ hΩ']
    refine integral_congr_ae ?_
    filter_upwards [transLp_ae v hΩ hΩ' u.fst] with x hx
    rw [transPair_fst, hx, fderiv_comp_sub_apply]
  have e2 : ∫ x in Ω', ψ x * ⟪(transPair v hΩ hΩ' u).snd x, w⟫_ℝ =
      ∫ y in Ω, ψ (y - v) * ⟪u.snd y, w⟫_ℝ := by
    rw [← setIntegral_comp_add v hΩ hΩ']
    refine integral_congr_ae ?_
    filter_upwards [transLp_ae v hΩ hΩ' u.snd] with x hx
    rw [transPair_snd, hx, add_sub_cancel_right]
  rw [e1, e2, hW]

/-- **Weak solutions are transported by invariant translations.** If `A(x + v) = A(x)` and
`-div(A ∇u) = f` weakly on `Ω`, then `-div(A ∇u(· + v)) = f(· + v)` weakly on `Ω − v`. -/
theorem CoeffField.IsWeakSolution.transPair {c : CoeffField 𝔼 volume}
    (hA : ∀ x, c.A (x + v) = c.A x) (hΩ : MeasurableSet Ω) (hΩ' : (· + v) ⁻¹' Ω = Ω')
    {f : Lp ℝ 2 (volume.restrict Ω)} {u : L2Pair volume Ω} (hu : c.IsWeakSolution f u) :
    c.IsWeakSolution (transLp v ℝ hΩ hΩ' f) (Sobolev.transPair v hΩ hΩ' u) := by
  rw [CoeffField.isWeakSolution_iff] at hu ⊢
  refine ⟨transPair_mem_W12 v hΩ hΩ' hu.1, fun ψ hψ => ?_⟩
  have hψv := hψ.comp_sub v hΩ'
  have hE := hu.2 _ hψv
  have e1 : ∫ x in Ω', ⟪c.A x ((Sobolev.transPair v hΩ hΩ' u).snd x), gradient ψ x⟫_ℝ =
      ∫ y in Ω, ⟪c.A y (u.snd y), gradient (fun y => ψ (y - v)) y⟫_ℝ := by
    rw [← setIntegral_comp_add v hΩ hΩ']
    refine integral_congr_ae ?_
    filter_upwards [transLp_ae v hΩ hΩ' u.snd] with x hx
    rw [transPair_snd, hx, gradient_comp_sub, hA]
  have e2 : ∫ x in Ω', (transLp v ℝ hΩ hΩ' f) x * ψ x = ∫ y in Ω, f y * ψ (y - v) := by
    rw [← setIntegral_comp_add v hΩ hΩ']
    refine integral_congr_ae ?_
    filter_upwards [transLp_ae v hΩ hΩ' f] with x hx
    rw [hx, add_sub_cancel_right]
  rw [e1, e2, hE]

end Translation

/-! ### The cone Laplacian is invariant under Euclidean translations -/

section Cone

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

open RealConeModel

theorem coneInvOp_add_eucl (β : κ → ConeAngle) (p : RealConeModel κ ι) (t : ℝ) (i : ι) :
    coneInvOp β (p + t • EuclideanSpace.single (Sum.inr i) 1) = coneInvOp β p := by
  have h : ∀ a, (p + t • EuclideanSpace.single (Sum.inr i) (1 : ℝ) : RealConeModel κ ι).cone a =
      p.cone a := fun a => by
    rw [cone_add, cone_smul, cone_single_inr, mul_zero, add_zero]
  ext q : 1
  refine ext_cone_eucl (fun a => ?_) (fun j => ?_)
  · simp [coneInvOp, coneInvOpₗ, h]
  · simp [coneInvOp, coneInvOpₗ]

variable {d : ℕ} [NeZero d]

/-- **The cone Laplacian is invariant under translations in the Euclidean directions `s_i`.** -/
theorem coneCoeffA_add_eucl (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) (i : ι) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coneCoeffA β e (x + t • EuclideanSpace.single (e (Sum.inr i)) 1) = coneCoeffA β e x := by
  have hsym : (coordIso e).symm (EuclideanSpace.single (e (Sum.inr i)) (1 : ℝ)) =
      EuclideanSpace.single (Sum.inr i) 1 := by
    rw [coordIso_symm_single, Equiv.symm_apply_apply]
  simp only [coneCoeffA, map_add, map_smul, hsym, coneInvOp_add_eucl]

end Cone

end ConicalKahler.Sobolev
