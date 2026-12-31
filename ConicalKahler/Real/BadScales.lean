module

public import Mathlib

/-!
# The counting core of Lemma 4.1

For positive radial coordinates `r a`, rescaling at the integer scale `k` multiplies
`r a` by `lam ^ (-k)`.  A scale is called good when a subset `S` separates the
coordinates into those strictly above `c` and those strictly below `ε`.

The main results identify the bad scales exactly with the union, over the
coordinates, of the scales for which that coordinate lies in the closed
intermediate interval `[ε, c]`.  Each such set of integer scales is contained in
an interval whose length is independent of the coordinate.  Consequently the
bad scales are finite, with the explicit uniform bound

`Fintype.card ι * (⌊scaleWindow lam ε c⌋₊ + 1)`.

This module proves only the rearrangement/counting core.  It does not define
cone balls, Gromov--Hausdorff closeness, or prove any geometric conclusion about
good scales.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace ConicalKahler.BadScales

variable {ι : Type*} {lam ε c : ℝ} {r : ι → ℝ}

/-- The `a`-th radial coordinate after rescaling by `lam ^ (-k)`. -/
def rescaledRadius (lam ρ : ℝ) (k : ℤ) : ℝ := lam ^ (-k) * ρ

/-- A scale is good when some subset `S` contains exactly coordinates above `c`,
while every coordinate outside `S` is below `ε`.  Coordinates for which both
strict inequalities hold may be put on either side. -/
def IsGoodScale (lam ε c : ℝ) (r : ι → ℝ) (k : ℤ) : Prop :=
  ∃ S : Set ι,
    (∀ a ∈ S, c < rescaledRadius lam (r a) k) ∧
      (∀ a ∉ S, rescaledRadius lam (r a) k < ε)

/-- The integer scales which are not good. -/
def badScales (lam ε c : ℝ) (r : ι → ℝ) : Set ℤ :=
  {k | ¬ IsGoodScale lam ε c r k}

/-- Scales for which one fixed rescaled coordinate lies in `[ε, c]`. -/
def coordinateBadScales (lam ε c ρ : ℝ) : Set ℤ :=
  {k | ε ≤ rescaledRadius lam ρ k ∧ rescaledRadius lam ρ k ≤ c}

/-- The real lower endpoint of the logarithmic scale interval for one coordinate. -/
def scaleLower (lam ε ρ : ℝ) : ℝ :=
  (Real.log ε - Real.log ρ) / Real.log lam⁻¹

/-- The real upper endpoint of the logarithmic scale interval for one coordinate. -/
def scaleUpper (lam c ρ : ℝ) : ℝ :=
  (Real.log c - Real.log ρ) / Real.log lam⁻¹

/-- The common length of all the logarithmic coordinate intervals.  For positive
`ε` and `c`, this equals `(Real.log c - Real.log ε) / Real.log lam⁻¹`. -/
def scaleWindow (lam ε c : ℝ) : ℝ :=
  Real.log (c / ε) / Real.log lam⁻¹

/-- Good scales are exactly those for which every coordinate satisfies at least
one of the two strict inequalities. -/
theorem isGoodScale_iff (k : ℤ) :
    IsGoodScale lam ε c r k ↔
      ∀ a, rescaledRadius lam (r a) k < ε ∨ c < rescaledRadius lam (r a) k := by
  constructor
  · rintro ⟨S, hS, hT⟩ a
    by_cases ha : a ∈ S
    · exact Or.inr (hS a ha)
    · exact Or.inl (hT a ha)
  · intro h
    classical
    let S : Set ι := {a | c < rescaledRadius lam (r a) k}
    refine ⟨S, ?_, ?_⟩
    · intro a ha
      change c < rescaledRadius lam (r a) k at ha
      exact ha
    · intro a ha
      change ¬c < rescaledRadius lam (r a) k at ha
      rcases h a with hlow | hhigh
      · exact hlow
      · exact (ha hhigh).elim

/-- Exact rearrangement core: the bad scales are the union of the one-coordinate
closed intermediate-interval scale sets. -/
theorem badScales_eq_iUnion :
    badScales lam ε c r = ⋃ a, coordinateBadScales lam ε c (r a) := by
  ext k
  constructor
  · intro hk
    change ¬IsGoodScale lam ε c r k at hk
    rw [isGoodScale_iff] at hk
    push Not at hk
    rcases hk with ⟨a, ha⟩
    apply Set.mem_iUnion.mpr
    refine ⟨a, ?_⟩
    exact ha
  · intro hk
    rcases Set.mem_iUnion.mp hk with ⟨a, ha⟩
    change ε ≤ rescaledRadius lam (r a) k ∧ rescaledRadius lam (r a) k ≤ c at ha
    change ¬IsGoodScale lam ε c r k
    intro hgood
    rcases (isGoodScale_iff (lam := lam) (ε := ε) (c := c) (r := r) k).mp hgood a with
      hlow | hhigh
    · exact (not_lt_of_ge ha.1) hlow
    · exact (not_lt_of_ge ha.2) hhigh

/-- Logarithm of a rescaled positive coordinate. -/
theorem log_rescaledRadius {lam ρ : ℝ} (hlam : lam ≠ 0) (hρ : ρ ≠ 0) (k : ℤ) :
    Real.log (rescaledRadius lam ρ k) =
      (k : ℝ) * Real.log lam⁻¹ + Real.log ρ := by
  rw [rescaledRadius, Real.log_mul (zpow_ne_zero _ hlam) hρ, Real.log_zpow, Real.log_inv]
  push_cast
  ring

/-- A bad coordinate scale lies between the two explicit real logarithmic
endpoints. -/
theorem mem_coordinateBadScales_endpoints {lam ε c ρ : ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hε : 0 < ε) (hρ : 0 < ρ)
    {k : ℤ} (hk : k ∈ coordinateBadScales lam ε c ρ) :
    scaleLower lam ε ρ ≤ (k : ℝ) ∧ (k : ℝ) ≤ scaleUpper lam c ρ := by
  change ε ≤ rescaledRadius lam ρ k ∧ rescaledRadius lam ρ k ≤ c at hk
  have hq : 0 < rescaledRadius lam ρ k := hε.trans_le hk.1
  have hloglow := Real.log_le_log hε hk.1
  have hloghigh := Real.log_le_log hq hk.2
  rw [log_rescaledRadius hlam.ne' hρ.ne'] at hloglow hloghigh
  have hL : 0 < Real.log lam⁻¹ := Real.log_pos ((one_lt_inv₀ hlam).mpr hlam1)
  constructor
  · dsimp [scaleLower]
    rw [div_le_iff₀ hL]
    linarith
  · dsimp [scaleUpper]
    rw [le_div_iff₀ hL]
    linarith

/-- The one-coordinate bad scales are contained in the integer interval between
the ceiling of the lower endpoint and the floor of the upper endpoint. -/
theorem coordinateBadScales_subset_Icc {lam ε c ρ : ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hε : 0 < ε) (hρ : 0 < ρ) :
    coordinateBadScales lam ε c ρ ⊆
      Set.Icc (⌈scaleLower lam ε ρ⌉ : ℤ) (⌊scaleUpper lam c ρ⌋ : ℤ) := by
  intro k hk
  rcases mem_coordinateBadScales_endpoints hlam hlam1 hε hρ hk with ⟨hlow, hhigh⟩
  exact ⟨Int.ceil_le.mpr hlow, Int.le_floor.mpr hhigh⟩

/-- An integer interval whose real endpoints differ by `D` has at most
`⌊D⌋₊ + 1` elements. -/
theorem ncard_int_Icc_ceil_floor_le (l u : ℝ) :
    (Set.Icc (⌈l⌉ : ℤ) (⌊u⌋ : ℤ)).ncard ≤ ⌊u - l⌋₊ + 1 := by
  rw [Set.ncard_Icc, Int.card_Icc]
  have hreal : ((⌊u⌋ + 1 - ⌈l⌉ : ℤ) : ℝ) < ((⌊u - l⌋₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Int.floor_le u, Int.le_ceil l, Nat.lt_floor_add_one (u - l)]
  have hint : ⌊u⌋ + 1 - ⌈l⌉ < ((⌊u - l⌋₊ + 2 : ℕ) : ℤ) := by
    exact_mod_cast hreal
  omega

/-- Finiteness of the bad scales for one positive coordinate. -/
theorem coordinateBadScales_finite {lam ε c ρ : ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hε : 0 < ε) (hρ : 0 < ρ) :
    (coordinateBadScales lam ε c ρ).Finite := by
  exact (Set.finite_Icc _ _).subset
    (coordinateBadScales_subset_Icc hlam hlam1 hε hρ)

/-- Explicit uniform cardinality bound for one coordinate. -/
theorem coordinateBadScales_ncard_le {lam ε c ρ : ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hε : 0 < ε) (hc : 0 < c) (hρ : 0 < ρ) :
    (coordinateBadScales lam ε c ρ).ncard ≤ ⌊scaleWindow lam ε c⌋₊ + 1 := by
  calc
    (coordinateBadScales lam ε c ρ).ncard ≤
        (Set.Icc (⌈scaleLower lam ε ρ⌉ : ℤ) (⌊scaleUpper lam c ρ⌋ : ℤ)).ncard :=
      Set.ncard_le_ncard (coordinateBadScales_subset_Icc hlam hlam1 hε hρ)
        (Set.finite_Icc _ _)
    _ ≤ ⌊scaleUpper lam c ρ - scaleLower lam ε ρ⌋₊ + 1 :=
      ncard_int_Icc_ceil_floor_le _ _
    _ = ⌊scaleWindow lam ε c⌋₊ + 1 := by
      have hwindow : scaleUpper lam c ρ - scaleLower lam ε ρ = scaleWindow lam ε c := by
        dsimp [scaleUpper, scaleLower, scaleWindow]
        rw [Real.log_div hc.ne' hε.ne']
        ring
      rw [hwindow]

/-- All bad scales are finite, uniformly in the positive radial coordinates. -/
theorem badScales_finite [Fintype ι]
    (hlam : 0 < lam) (hlam1 : lam < 1) (hε : 0 < ε)
    (hr : ∀ a, 0 < r a) : (badScales lam ε c r).Finite := by
  rw [badScales_eq_iUnion]
  exact Set.finite_iUnion fun a =>
    coordinateBadScales_finite hlam hlam1 hε (hr a)

/-- **Lemma 4.1 counting core, with an explicit bound.**  The number of bad
integer scales is at most `Fintype.card ι * (⌊scaleWindow lam ε c⌋₊ + 1)`,
independently of the positive radii. -/
theorem badScales_ncard_le [Fintype ι]
    (hlam : 0 < lam) (hlam1 : lam < 1) (hε : 0 < ε) (hc : 0 < c)
    (hr : ∀ a, 0 < r a) :
    (badScales lam ε c r).ncard ≤
      Fintype.card ι * (⌊scaleWindow lam ε c⌋₊ + 1) := by
  rw [badScales_eq_iUnion]
  calc
    (⋃ a, coordinateBadScales lam ε c (r a)).ncard ≤
        ∑ a, (coordinateBadScales lam ε c (r a)).ncard :=
      Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _a : ι, (⌊scaleWindow lam ε c⌋₊ + 1) := by
      apply Finset.sum_le_sum
      intro a _ha
      exact coordinateBadScales_ncard_le hlam hlam1 hε hc (hr a)
    _ = Fintype.card ι * (⌊scaleWindow lam ε c⌋₊ + 1) := by
      simp

/-- Specialisation to `n` cone factors. -/
theorem badScales_ncard_le_fin {n : ℕ} {r : Fin n → ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hε : 0 < ε) (hc : 0 < c)
    (hr : ∀ a, 0 < r a) :
    (badScales lam ε c r).ncard ≤ n * (⌊scaleWindow lam ε c⌋₊ + 1) := by
  simpa using
    (badScales_ncard_le (ι := Fin n) (lam := lam) (ε := ε) (c := c) (r := r)
      hlam hlam1 hε hc hr)

/-- The good-scale predicate is nonvacuous: under the same positivity
hypotheses, at least one integer scale is good (indeed, all but finitely many
are good by `badScales_finite`). -/
theorem exists_goodScale [Fintype ι]
    (hlam : 0 < lam) (hlam1 : lam < 1) (hε : 0 < ε)
    (hr : ∀ a, 0 < r a) : ∃ k, IsGoodScale lam ε c r k := by
  by_contra h
  have h' : ∀ k, ¬IsGoodScale lam ε c r k := not_exists.mp h
  have hu : badScales lam ε c r = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro k
    exact h' k
  have hf : (Set.univ : Set ℤ).Finite := by
    rw [← hu]
    exact badScales_finite hlam hlam1 hε hr
  exact Set.infinite_univ hf

end ConicalKahler.BadScales
