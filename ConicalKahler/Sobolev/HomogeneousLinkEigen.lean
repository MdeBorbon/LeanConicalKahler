module

public import ConicalKahler.Sobolev.Completeness

@[expose] public section

/-!
# The converse homogeneous-harmonic/link-eigenfunction implication

A weakly harmonic function on the unit ball which is homogeneous of nonnegative
degree `δ` has a link component in the eigenspace with eigenvalue
`δ * (δ + d - 2)`.  The proof uses the radial orthogonality already established
for Lemma 3.3 and finiteness of the link eigenspaces; it does not require an
explicit separation-of-variables basis.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.HomogeneousLinkEigen

open ConicalKahler.Sobolev

/-- **Homogeneous weak harmonic functions give link eigenfunctions.**
If `u` is weakly harmonic on `B₁` and agrees almost everywhere with
`|x|^δ φ(x/|x|)`, where `δ ≥ 0`, then `φ` has a link gradient `Γ` for which
`(φ, Γ)` is a link eigenfunction with eigenvalue `δ * (δ + d - 2)`.

This is the converse of `homogeneous_harmonic`, with the conclusion packaged as
an explicit link pair.  The weak-solution hypothesis is on the whole unit ball
(and includes `W^{1,2}` membership); no punctured-ball version, uniqueness or
canonicity of `Γ`, explicit angular basis, or join separation of variables is
claimed. -/
theorem exists_linkPair_isLinkEigen_of_homogeneous {d : ℕ} [NeZero d]
    {c : CoeffField (EuclideanSpace ℝ (Fin d)) volume}
    (hd : 2 ≤ d) (hc : c.IsConical)
    {u : L2Pair volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hu : c.IsWeakSolution (Ω := ball (0 : EuclideanSpace ℝ (Fin d)) 1) 0 u)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : Lp ℝ 2 (sphMeasure d)}
    (hφ : (u.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1)] homFun δ fun w => φ w) :
    ∃ Γ : Lp (EuclideanSpace ℝ (Fin d)) 2 (sphMeasure d),
      IsLinkEigen hc (δ * (δ + (d : ℝ) - 2)) (WithLp.toLp 2 (φ, Γ)) := by
  classical
  obtain ⟨s, B, Γ, lam, hB, heig, hfin⟩ := link_spectral (d := d) hc
  let δ' : s → ℝ := fun i => indicialRoot d (lam i)
  have hδ0 : ∀ i, 0 ≤ δ' i := fun i => indicialRoot_nonneg hd (heig i).1
  have hroot : ∀ i, lam i = δ' i * (δ' i + (d : ℝ) - 2) := fun i =>
    indicialRoot_spec _ (heig i).1
  have hF : {i : s | δ' i = δ}.Finite :=
    (hfin (δ * (δ + (d : ℝ) - 2))).subset fun i hi => by
      simp only [mem_ofPred_eq] at hi ⊢
      rw [hroot i, hi]
  have horth : ∀ i, δ' i ≠ δ →
      ⟪(i : Lp ℝ 2 (sphMeasure d)), φ⟫_ℝ = 0 := by
    intro i hi
    rw [real_inner_comm]
    exact inner_eq_zero_of_degree_ne hd hc hu hδ hφ (heig i).2 (hroot i)
      (hδ0 i) (Ne.symm hi)
  have hφF : φ ∈ Submodule.span ℝ
      (((↑) : s → Lp ℝ 2 (sphMeasure d)) '' {i | δ' i = δ}) :=
    mem_span_of_inner_eq_zero B hB hF fun i hi => horth i (by simpa using hi)
  have hlam : ∀ i, δ' i = δ → lam i = δ * (δ + (d : ℝ) - 2) := by
    intro i hi
    rw [hroot i, hi]
  clear hφ horth
  induction hφF using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      refine ⟨Γ i, ?_⟩
      simpa only [hlam i hi] using (heig i).2
  | zero =>
      refine ⟨0, ?_, ?_⟩
      · change (0 : LinkPair d) ∈ linkW12 d
        exact (linkW12 d).zero_mem
      · intro w hw
        simp
  | add x y hx hy ihx ihy =>
      obtain ⟨Γx, hΓx⟩ := ihx
      obtain ⟨Γy, hΓy⟩ := ihy
      refine ⟨Γx + Γy, ?_⟩
      have hpair : WithLp.toLp 2 (x + y, Γx + Γy) =
          WithLp.toLp 2 (x, Γx) + WithLp.toLp 2 (y, Γy) := by
        rw [← WithLp.toLp_add]
        rfl
      rw [hpair]
      refine ⟨(linkW12 d).add_mem hΓx.1 hΓy.1, ?_⟩
      intro w hw
      simp only [WithLp.add_snd, WithLp.add_fst, map_add, inner_add_left, mul_add]
      rw [hΓx.2 w hw, hΓy.2 w hw]
  | smul r x hx ih =>
      obtain ⟨Γx, hΓx⟩ := ih
      refine ⟨r • Γx, ?_⟩
      have hpair : WithLp.toLp 2 (r • x, r • Γx) =
          r • WithLp.toLp 2 (x, Γx) := by
        rw [← WithLp.toLp_smul]
        rfl
      rw [hpair]
      refine ⟨(linkW12 d).smul_mem r hΓx.1, ?_⟩
      intro w hw
      simp only [WithLp.smul_snd, WithLp.smul_fst, map_smul, real_inner_smul_left]
      rw [hΓx.2 w hw]
      ring

end ConicalKahler.Sobolev.HomogeneousLinkEigen
