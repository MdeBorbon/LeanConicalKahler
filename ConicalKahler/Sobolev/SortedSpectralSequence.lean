module

public import ConicalKahler.Sobolev.SpectralSequence

/-!
# Sorted Dirichlet eigenvalue sequence

This file proves a reusable rearrangement lemma for positive null sequences and applies it to the
sequence form of the spectral theorem for the Dirichlet solution operator in
`ConicalKahler.Sobolev.SpectralSequence`.

## Results

* `ConicalKahler.Sobolev.finite_upperLevel_of_tendsto_zero`: for any sequence tending to `0`,
  every upper level set `{n | ε ≤ a n}` (`ε > 0`) is finite.
* `ConicalKahler.Sobolev.exists_antitone_rearrangement`: a sequence `a : ℕ → ℝ` with `0 < a n`
  and `a n → 0` can be rearranged by an equivalence `σ : ℕ ≃ ℕ` into an antitone sequence
  `ν n = a (σ n)`, still satisfying `0 < ν n`, `ν n → 0` and finite upper level sets.
* `ConicalKahler.Sobolev.CoeffField.exists_sorted_dirichletG_eigenbasis`: the Dirichlet solution
  operator has a Hilbert basis `B` of eigenvectors whose eigenvalues `ν : ℕ → ℝ` are antitone,
  positive, tend to `0`, have finite upper level sets, and all nonzero eigenspaces are
  finite-dimensional.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory InnerProductSpace Set Module
open scoped ENNReal

namespace ConicalKahler.Sobolev

open ConicalKahler.Sobolev

/-! ### Elementary sequence lemmas -/

lemma finite_upperLevel_of_tendsto_zero {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | ε ≤ a n}.Finite := by
  rw [Metric.tendsto_atTop] at ha
  obtain ⟨N, hN⟩ := ha ε hε
  refine (Set.finite_lt_nat N).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  by_contra hlt
  have hge : N ≤ n := Nat.le_of_not_gt hlt
  have hdist := hN n hge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε.le.trans hn)] at hdist
  linarith

/-- Composing a sequence tending to `0` with a bijection of `ℕ` preserves the limit `0`. -/
lemma tendsto_zero_comp_equiv {a ν : ℕ → ℝ} (σ : ℕ ≃ ℕ) (hν : ∀ n, ν n = a (σ n))
    (ha : Tendsto a atTop (𝓝 0)) : Tendsto ν atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  let F : Set ℕ := {m : ℕ | m < N}
  have hFfin : F.Finite := Set.finite_lt_nat N
  have hpre : (σ ⁻¹' F).Finite := hFfin.preimage σ.injective.injOn
  have hev : ∀ᶠ n in atTop, n ∉ (σ ⁻¹' F) := by
    have h := hpre.eventually_cofinite_notMem
    rwa [Nat.cofinite_eq_atTop] at h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨M, fun n hn => ?_⟩
  have hnpre : n ∉ σ ⁻¹' F := hM n hn
  have hge : N ≤ σ n := by
    have : σ n ∉ F := by simpa using hnpre
    simpa [F] using this
  rw [hν n]
  exact hN (σ n) hge

/-! ### Rearrangement of a positive null sequence -/

private lemma exists_nextPick (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) (s : Finset ℕ) :
    ∃ m : ℕ, m ∉ s ∧ ∀ n : ℕ, n ∉ s → a n ≤ a m := by
  classical
  obtain ⟨n₀, hn₀⟩ := Finset.exists_notMem s
  have hfin : {n : ℕ | a n₀ ≤ a n}.Finite :=
    finite_upperLevel_of_tendsto_zero ha_lim (ha_pos n₀)
  let T : Set ℕ := {n : ℕ | n ∉ s ∧ a n₀ ≤ a n}
  have hTfin : T.Finite := by
    refine hfin.subset ?_
    intro n hn
    exact hn.2
  have hTne : T.Nonempty := ⟨n₀, hn₀, le_refl _⟩
  obtain ⟨m, hmT, hmax⟩ := Set.exists_max_image T a hTfin hTne
  refine ⟨m, hmT.1, ?_⟩
  intro n hn
  by_cases hle : a n₀ ≤ a n
  · exact hmax n ⟨hn, hle⟩
  · exact le_trans (le_of_not_ge hle) (hmax n₀ ⟨hn₀, le_refl _⟩)

private noncomputable def nextPick (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) (s : Finset ℕ) : ℕ :=
  Classical.choose (exists_nextPick a ha_pos ha_lim s)

private lemma nextPick_not_mem (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) (s : Finset ℕ) :
    nextPick a ha_pos ha_lim s ∉ s :=
  (Classical.choose_spec (exists_nextPick a ha_pos ha_lim s)).1

private lemma le_nextPick (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) (s : Finset ℕ) {n : ℕ} (hn : n ∉ s) :
    a n ≤ a (nextPick a ha_pos ha_lim s) :=
  (Classical.choose_spec (exists_nextPick a ha_pos ha_lim s)).2 n hn

private noncomputable def pickedSet (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) : ℕ → Finset ℕ :=
  Nat.rec (motive := fun _ => Finset ℕ) ∅
    (fun _ s => insert (nextPick a ha_pos ha_lim s) s)

private noncomputable def pick (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) (k : ℕ) : ℕ :=
  nextPick a ha_pos ha_lim (pickedSet a ha_pos ha_lim k)

private lemma pickedSet_succ (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) (k : ℕ) :
    pickedSet a ha_pos ha_lim (k + 1) =
      insert (pick a ha_pos ha_lim k) (pickedSet a ha_pos ha_lim k) := rfl

private lemma pickedSet_eq_image_range (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) (k : ℕ) :
    pickedSet a ha_pos ha_lim k =
      (Finset.range k).image (pick a ha_pos ha_lim) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pickedSet_succ, ih, Finset.range_add_one, Finset.image_insert]

private lemma pick_not_mem_pickedSet (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) (k : ℕ) :
    pick a ha_pos ha_lim k ∉ pickedSet a ha_pos ha_lim k :=
  nextPick_not_mem a ha_pos ha_lim (pickedSet a ha_pos ha_lim k)

private lemma pickedSet_subset_succ (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) (k : ℕ) :
    pickedSet a ha_pos ha_lim k ⊆ pickedSet a ha_pos ha_lim (k + 1) := by
  intro x hx
  rw [pickedSet_succ]
  exact Finset.mem_insert_of_mem hx

private lemma pickedSet_mono (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) :
    Monotone (pickedSet a ha_pos ha_lim) :=
  monotone_nat_of_le_succ (pickedSet_subset_succ a ha_pos ha_lim)

private lemma pick_mem_pickedSet (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) {i j : ℕ} (hij : i < j) :
    pick a ha_pos ha_lim i ∈ pickedSet a ha_pos ha_lim j := by
  rw [pickedSet_eq_image_range]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hij, rfl⟩

private lemma pick_injective (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) :
    Function.Injective (pick a ha_pos ha_lim) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hmem : pick a ha_pos ha_lim i ∈ pickedSet a ha_pos ha_lim j :=
      pick_mem_pickedSet a ha_pos ha_lim h
    rw [hij] at hmem
    exact pick_not_mem_pickedSet a ha_pos ha_lim j hmem
  · have hmem : pick a ha_pos ha_lim j ∈ pickedSet a ha_pos ha_lim i :=
      pick_mem_pickedSet a ha_pos ha_lim h
    rw [← hij] at hmem
    exact pick_not_mem_pickedSet a ha_pos ha_lim i hmem

private lemma pick_value_antitone (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) :
    Antitone (fun k => a (pick a ha_pos ha_lim k)) := by
  apply antitone_nat_of_succ_le
  intro k
  have hnot : pick a ha_pos ha_lim (k + 1) ∉ pickedSet a ha_pos ha_lim k := by
    intro hmem
    exact pick_not_mem_pickedSet a ha_pos ha_lim (k + 1)
      (pickedSet_subset_succ a ha_pos ha_lim k hmem)
  have h := le_nextPick a ha_pos ha_lim (pickedSet a ha_pos ha_lim k) hnot
  simpa only [pick] using h

private lemma pick_surjective (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) :
    Function.Surjective (pick a ha_pos ha_lim) := by
  classical
  intro m
  let T : Set ℕ := {n : ℕ | a m ≤ a n}
  have hTfin : T.Finite := finite_upperLevel_of_tendsto_zero ha_lim (ha_pos m)
  let K : ℕ := hTfin.toFinset.card
  have hstate := pickedSet_eq_image_range a ha_pos ha_lim K
  by_cases hm : m ∈ pickedSet a ha_pos ha_lim K
  · rw [hstate] at hm
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
    exact ⟨j, hj⟩
  · exfalso
    let S : Finset ℕ := (Finset.range K).image (pick a ha_pos ha_lim)
    have hSsub : S ⊆ hTfin.toFinset := by
      intro x hx
      obtain ⟨j, hjrange, rfl⟩ := Finset.mem_image.mp hx
      have hjlt : j < K := Finset.mem_range.mp hjrange
      have hmnotj : m ∉ pickedSet a ha_pos ha_lim j := by
        intro hmem
        exact hm (pickedSet_mono a ha_pos ha_lim hjlt.le hmem)
      have hle : a m ≤ a (pick a ha_pos ha_lim j) :=
        le_nextPick a ha_pos ha_lim (pickedSet a ha_pos ha_lim j) hmnotj
      exact hTfin.mem_toFinset.mpr hle
    have hScard : S.card = K := by
      dsimp [S]
      rw [Finset.card_image_of_injective _ (pick_injective a ha_pos ha_lim)]
      simp
    have hTcard : hTfin.toFinset.card = K := rfl
    have hSeq : S = hTfin.toFinset :=
      Finset.eq_of_subset_of_card_le hSsub (le_of_eq (hTcard.trans hScard.symm))
    have hmT : m ∈ hTfin.toFinset := hTfin.mem_toFinset.mpr (le_refl (a m))
    have hmS : m ∈ S := by rwa [hSeq]
    have hmstate : m ∈ pickedSet a ha_pos ha_lim K := by rwa [hstate]
    exact hm hmstate

private noncomputable def sortEquiv (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto a atTop (𝓝 0)) : ℕ ≃ ℕ :=
  Equiv.ofBijective (pick a ha_pos ha_lim)
    ⟨pick_injective a ha_pos ha_lim, pick_surjective a ha_pos ha_lim⟩

/-- A positive sequence tending to `0` can be rearranged into an antitone sequence. -/
theorem exists_antitone_rearrangement {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto a atTop (𝓝 0)) :
    ∃ (ν : ℕ → ℝ) (σ : ℕ ≃ ℕ),
      Antitone ν ∧ (∀ n, 0 < ν n) ∧ Tendsto ν atTop (𝓝 0) ∧
      (∀ ε > 0, {n : ℕ | ε ≤ ν n}.Finite) ∧
      (∀ n, ν n = a (σ n)) := by
  let σ : ℕ ≃ ℕ := sortEquiv a ha_pos ha_lim
  let ν : ℕ → ℝ := fun n => a (σ n)
  have hσ : (σ : ℕ → ℕ) = pick a ha_pos ha_lim := rfl
  have hanti : Antitone ν := by
    simpa only [ν, hσ] using pick_value_antitone a ha_pos ha_lim
  have hpos : ∀ n, 0 < ν n := fun n => ha_pos (σ n)
  have heq : ∀ n, ν n = a (σ n) := fun _ => rfl
  have hlim : Tendsto ν atTop (𝓝 0) :=
    tendsto_zero_comp_equiv σ heq ha_lim
  have hupper : ∀ ε > 0, {n : ℕ | ε ≤ ν n}.Finite :=
    fun _ hε => finite_upperLevel_of_tendsto_zero hlim hε
  exact ⟨ν, σ, hanti, hpos, hlim, hupper, heq⟩

/-! ### Sorted eigenbasis for the Dirichlet solution operator -/

/-- The Dirichlet solution operator on a bounded open set has a Hilbert basis of eigenvectors
whose eigenvalues form an antitone positive null sequence with finite upper level sets. -/
theorem CoeffField.exists_sorted_dirichletG_eigenbasis
    {d : ℕ} [NeZero d] (c : CoeffField (EuclideanSpace ℝ (Fin d)) volume)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 ≤ R) (hΩ : Ω ⊆ Metric.closedBall x₀ R) (hΩo : IsOpen Ω)
    (hΩne : Ω.Nonempty) :
    ∃ (ν : ℕ → ℝ) (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))),
      Antitone ν ∧ (∀ n, 0 < ν n) ∧ Tendsto ν atTop (𝓝 0) ∧
      Tendsto (fun n => (ν n)⁻¹) atTop atTop ∧
      (∀ n, c.dirichletG hR hΩ (B n) = ν n • B n) ∧
      (∀ ε > 0, {n : ℕ | ε ≤ ν n}.Finite) ∧
      ∀ {ξ : ℝ}, ξ ≠ 0 → FiniteDimensional ℝ
        (Module.End.eigenspace (c.dirichletG hR hΩ).toLinearMap ξ) := by
  obtain ⟨μ, B₀, hB₀, hμpos, hμlim, _, hfinite⟩ :=
    c.exists_nat_dirichletG_eigenbasis hR hΩ hΩo hΩne
  obtain ⟨ν, σ, hanti, hνpos, hνlim, hupper, hνeq⟩ :=
    exists_antitone_rearrangement hμpos hμlim
  let v : ℕ → Lp ℝ 2 (volume.restrict Ω) := fun n => B₀ (σ n)
  have hv_ortho : Orthonormal ℝ v := B₀.orthonormal.comp σ σ.injective
  have hrange : Set.range v = Set.range B₀ := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨σ n, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨n, rfl⟩ := σ.surjective i
      exact ⟨n, rfl⟩
  have hv_dense : ⊤ ≤ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
    rw [hrange, B₀.dense_span]
  let B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω)) :=
    HilbertBasis.mk hv_ortho hv_dense
  have hBcoe : ∀ n, B n = B₀ (σ n) := fun n => by simp [B, v]
  have hBeig : ∀ n, c.dirichletG hR hΩ (B n) = ν n • B n := by
    intro n
    rw [hBcoe n, hB₀ (σ n), ← hνeq n, ← hBcoe n]
  have hνright : Tendsto ν atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hνlim, Eventually.of_forall hνpos⟩
  have hνinv : Tendsto (fun n => (ν n)⁻¹) atTop atTop := by
    change Tendsto ν⁻¹ atTop atTop
    exact hνright.inv_tendsto_nhdsGT_zero
  exact ⟨ν, B, hanti, hνpos, hνlim, hνinv, hBeig, hupper, hfinite⟩

end ConicalKahler.Sobolev
