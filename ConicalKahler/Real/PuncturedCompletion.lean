module

public import ConicalKahler.Real.LengthDistance
public import ConicalKahler.Real.ConeCompletion

/-!
# The length metric on the punctured cone and its completion

Member `m6` of swarm `smyaxxzrh`, priority (D). Under fresh names in
`ConicalKahler.LengthDistance.PuncturedCompletion`:

* `puncturedLength`: the infimum of `g_β`-lengths of admissible curves in `ℂ \ {0}` (curves
  that avoid `0` on `[0, 1]`).
* `puncturedLength_eq_coneDist`: for `p, q ≠ 0`, this intrinsic length distance equals
  `coneDist β p q` (the admissible curves with nonzero endpoints already avoid `0`).
* `puncturedLength_eq_dist`: on the subtype `PuncturedCone β` of the formal cone, the metric
  distance is `puncturedLength`.
* `exists_isometryEquiv_completion_puncturedLength`: consequently, the Hausdorff metric
  completion of `(ℂ \ {0}, g_β)` (with this length metric) is isometric to `ConeTwo β`,
  extending the inclusion `p ↦ ConeTwo.mk p`. This combines the length-distance theorem
  `coneDist_eq_sInf_curveLength` with the completion identification
  `exists_isometryEquiv_completion_puncturedCone` of `Real/ConeCompletion.lean`.

The product analogue is stated for the regular part of a product of cones with the
piecewise-`C¹` product length (`AdmissibleProdPw`), combining
`coneProduct_dist_eq_sInf_prodLength` with `exists_isometryEquiv_completion_regularProduct`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open ConicalKahler
open ConicalKahler.LengthDistance
open ConicalKahler.CompletionM2

namespace ConicalKahler.LengthDistance.PuncturedCompletion

/-! ### The intrinsic length metric on the punctured cone `ℂ \ {0}` -/

/-- Admissible curves that avoid the vertex everywhere on `[0, 1]`. -/
def PuncturedAdmissible (β : ℝ) (p q : ℂ) (γ : ℝ → ℂ) : Prop :=
  Admissible β p q γ ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0

/-- Lengths of admissible curves in the punctured cone. -/
def PuncturedLengths (β : ℝ) (p q : ℂ) : Set ℝ :=
  { L : ℝ | ∃ γ : ℝ → ℂ, PuncturedAdmissible β p q γ ∧ L = curveLength β γ 0 1 }

/-- The intrinsic length distance of `g_β` on `ℂ \ {0}`: the infimum of `g_β`-lengths of
admissible curves that avoid `0`. -/
noncomputable def puncturedLength (β : ℝ) (p q : ℂ) : ℝ :=
  sInf (PuncturedLengths β p q)

theorem puncturedAdmissible_iff {β : ℝ} {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (γ : ℝ → ℂ) :
    PuncturedAdmissible β p q γ ↔ Admissible β p q γ := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases h with ⟨hcont, hdiff, hne, h0, h1, hint⟩
    intro t ht
    rcases eq_or_lt_of_le ht.1 with ht0 | ht0pos
    · rw [← ht0, h0]
      exact hp
    · rcases eq_or_lt_of_le ht.2 with ht1 | htlt
      · rw [ht1, h1]
        exact hq
      · exact hne t ⟨ht0pos, htlt⟩

theorem puncturedLengths_eq {β : ℝ} {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    PuncturedLengths β p q = AdmissibleLengths β p q := by
  ext L
  constructor
  · rintro ⟨γ, ⟨hγ, -⟩, rfl⟩
    exact ⟨γ, hγ, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, (puncturedAdmissible_iff hp hq γ).mpr hγ, rfl⟩

/-- For nonzero endpoints, the intrinsic length distance of `g_β` on `ℂ \ {0}` equals the
cone distance `coneDist β`. -/
theorem puncturedLength_eq_coneDist {β : ℝ} (hβ : 0 < β) {p q : ℂ} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    puncturedLength β p q = coneDist β p q := by
  unfold puncturedLength
  rw [puncturedLengths_eq hp hq, coneDist_eq_sInf_curveLength hβ]

theorem puncturedLength_nonneg {β : ℝ} (hβ : 0 < β) {p q : ℂ} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    0 ≤ puncturedLength β p q := by
  rw [puncturedLength_eq_coneDist hβ hp hq]
  exact coneDist_nonneg _ _ _

theorem puncturedLength_eq_zero_iff {β : ℝ} (hβ : 0 < β) {p q : ℂ} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    puncturedLength β p q = 0 ↔ p = q := by
  rw [puncturedLength_eq_coneDist hβ hp hq]
  constructor
  · exact eq_of_coneDist_eq_zero hβ
  · rintro rfl
    exact coneDist_self β p

theorem puncturedLength_triangle {β : ℝ} (hβ : 0 < β) {p q r : ℂ} (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) :
    puncturedLength β p r ≤ puncturedLength β p q + puncturedLength β q r := by
  rw [puncturedLength_eq_coneDist hβ hp hr, puncturedLength_eq_coneDist hβ hp hq,
    puncturedLength_eq_coneDist hβ hq hr]
  exact coneDist_triangle hβ.le p q r

theorem puncturedLength_comm {β : ℝ} (hβ : 0 < β) {p q : ℂ} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    puncturedLength β p q = puncturedLength β q p := by
  rw [puncturedLength_eq_coneDist hβ hp hq, puncturedLength_eq_coneDist hβ hq hp]
  exact coneDist_comm β p q

/-! ### Identification with the metric on `PuncturedCone` and the completion -/

/-- Coordinates of a point of the punctured cone are nonzero. -/
theorem puncturedCone_coord_ne_zero (β : ConeAngle) (p : PuncturedCone β) :
    ConeTwo.coord p.val ≠ 0 := by
  intro h0
  apply p.2
  have hval : p.val = ConeTwo.mk (ConeTwo.coord p.val) := (ConeTwo.mk_coord p.val).symm
  rw [hval, h0]
  rfl

/-- For nonzero points, `puncturedLength` is the restriction of `coneDist` (and hence the
distance of `ConeTwo`). -/
theorem puncturedLength_eq_coneTwo_dist (β : ConeAngle) {w z : ℂ} (hw : w ≠ 0)
    (hz : z ≠ 0) :
    puncturedLength β.beta w z = dist (ConeTwo.mk w : ConeTwo β) (ConeTwo.mk z) := by
  rw [puncturedLength_eq_coneDist β.pos hw hz, ConeTwo.dist_mk]

/-- On `PuncturedCone β`, the metric distance is the intrinsic length distance
`puncturedLength`. -/
theorem puncturedLength_eq_dist (β : ConeAngle) (p q : PuncturedCone β) :
    puncturedLength β.beta (ConeTwo.coord p.val) (ConeTwo.coord q.val) = dist p q := by
  rw [puncturedLength_eq_coneDist β.pos (puncturedCone_coord_ne_zero β p)
      (puncturedCone_coord_ne_zero β q),
    Subtype.dist_eq, ConeTwo.dist_eq]

/-- **The metric completion of the punctured cone with the length metric of `g_β` is
`ConeTwo β`.** The isometry equivalence extends the inclusion, and the second component
identifies the metric on `PuncturedCone β` with `puncturedLength`. -/
theorem exists_isometryEquiv_completion_puncturedLength (β : ConeAngle) :
    ∃ e : UniformSpace.Completion (PuncturedCone β) ≃ᵢ ConeTwo β,
      (∀ p : PuncturedCone β,
        e (p : UniformSpace.Completion (PuncturedCone β)) = p.val) ∧
      (∀ p q : PuncturedCone β,
        dist p q = puncturedLength β.beta (ConeTwo.coord p.val) (ConeTwo.coord q.val)) := by
  obtain ⟨e, he⟩ := CompletionM2.exists_isometryEquiv_completion_puncturedCone β
  exact ⟨e, he, fun p q => (puncturedLength_eq_dist β p q).symm⟩

/-! ### Products of cones: the regular part -/

section RegularProduct

variable {κ ι : Type} [Fintype κ] [Fintype ι]

/-- Product admissible curves (piecewise `C¹` class `AdmissibleProdPw`) that avoid every singular
cone coordinate on `[0, 1]`. -/
def RegularProdAdmissible (β : κ → ConeAngle) (p q : RealConeModel κ ι)
    (P : ℝ → RealConeModel κ ι) : Prop :=
  AdmissibleProdPw β p q P ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, (P t).cone a ≠ 0

def RegularProdLengths (β : κ → ConeAngle) (p q : RealConeModel κ ι) : Set ℝ :=
  { L : ℝ | ∃ P : ℝ → RealConeModel κ ι,
      RegularProdAdmissible β p q P ∧ L = prodLength β P 0 1 }

noncomputable def regularProdLength (β : κ → ConeAngle) (p q : RealConeModel κ ι) : ℝ :=
  sInf (RegularProdLengths β p q)

theorem regularProdAdmissible_iff (β : κ → ConeAngle) {p q : RealConeModel κ ι}
    (hp : ∀ a, p.cone a ≠ 0) (hq : ∀ a, q.cone a ≠ 0)
    (P : ℝ → RealConeModel κ ι) :
    RegularProdAdmissible β p q P ↔ AdmissibleProdPw β p q P := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases h with ⟨hcont, S, hdiff, hne, hP0, hP1, hcone, heucl, hprod⟩
    intro a t ht
    rcases eq_or_lt_of_le ht.1 with ht0 | ht0pos
    · rw [← ht0, hP0]
      exact hp a
    · rcases eq_or_lt_of_le ht.2 with ht1 | htlt
      · rw [ht1, hP1]
        exact hq a
      · exact hne a t ⟨ht0pos, htlt⟩

theorem regularProdLengths_eq (β : κ → ConeAngle) {p q : RealConeModel κ ι}
    (hp : ∀ a, p.cone a ≠ 0) (hq : ∀ a, q.cone a ≠ 0) :
    RegularProdLengths β p q = AdmissibleProdLengthsPw β p q := by
  ext L
  constructor
  · rintro ⟨P, ⟨hP, -⟩, rfl⟩
    exact ⟨P, hP, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, (regularProdAdmissible_iff β hp hq P).mpr hP, rfl⟩

/-- The intrinsic length distance on the regular part of a product of cones equals the product
cone distance. -/
theorem regularProdLength_eq_dist (β : κ → ConeAngle) {p q : RealConeModel κ ι}
    (hp : ∀ a, p.cone a ≠ 0) (hq : ∀ a, q.cone a ≠ 0) :
    regularProdLength β p q =
      dist (ConeProduct.mk (β := β) p) (ConeProduct.mk (β := β) q) := by
  unfold regularProdLength
  rw [regularProdLengths_eq β hp hq, ← coneProduct_dist_eq_sInf_prodLength]

theorem regularProdLength_eq_dist_subtype (β : κ → ConeAngle) (p q : RegularProduct β ι) :
    regularProdLength β (ConeProduct.coord p.val) (ConeProduct.coord q.val) = dist p q := by
  rw [regularProdLength_eq_dist β p.2 q.2, Subtype.dist_eq]
  rfl

theorem regularProdLength_nonneg (β : κ → ConeAngle) {p q : RealConeModel κ ι}
    (hp : ∀ a, p.cone a ≠ 0) (hq : ∀ a, q.cone a ≠ 0) :
    0 ≤ regularProdLength β p q := by
  rw [regularProdLength_eq_dist β hp hq]
  exact dist_nonneg

theorem regularProdLength_comm (β : κ → ConeAngle) {p q : RealConeModel κ ι}
    (hp : ∀ a, p.cone a ≠ 0) (hq : ∀ a, q.cone a ≠ 0) :
    regularProdLength β p q = regularProdLength β q p := by
  rw [regularProdLength_eq_dist β hp hq, regularProdLength_eq_dist β hq hp, dist_comm]

theorem regularProdLength_eq_zero_iff (β : κ → ConeAngle) {p q : RealConeModel κ ι}
    (hp : ∀ a, p.cone a ≠ 0) (hq : ∀ a, q.cone a ≠ 0) :
    regularProdLength β p q = 0 ↔ p = q := by
  rw [regularProdLength_eq_dist β hp hq]
  constructor
  · intro h
    have h' : (ConeProduct.mk (β := β) p) = (ConeProduct.mk (β := β) q) :=
      eq_of_dist_eq_zero h
    exact congrArg ConeProduct.coord h' 
  · rintro rfl
    simp

theorem regularProdLength_triangle (β : κ → ConeAngle) {p q r : RealConeModel κ ι}
    (hp : ∀ a, p.cone a ≠ 0) (hq : ∀ a, q.cone a ≠ 0) (hr : ∀ a, r.cone a ≠ 0) :
    regularProdLength β p r ≤ regularProdLength β p q + regularProdLength β q r := by
  rw [regularProdLength_eq_dist β hp hr, regularProdLength_eq_dist β hp hq,
    regularProdLength_eq_dist β hq hr]
  exact dist_triangle _ _ _

/-- **The metric completion of the regular part of a product of cones with its intrinsic length
metric is `ConeProduct β ι`.** -/
theorem exists_isometryEquiv_completion_regularProdLength (β : κ → ConeAngle) :
    ∃ e : UniformSpace.Completion (RegularProduct β ι) ≃ᵢ ConeProduct β ι,
      (∀ p : RegularProduct β ι,
        e (p : UniformSpace.Completion (RegularProduct β ι)) = p.val) ∧
      (∀ p q : RegularProduct β ι,
        dist p q = regularProdLength β (ConeProduct.coord p.val) (ConeProduct.coord q.val)) := by
  obtain ⟨e, he⟩ := CompletionM2.exists_isometryEquiv_completion_regularProduct
    (κ := κ) (ι := ι) β
  exact ⟨e, he, fun p q => (regularProdLength_eq_dist_subtype β p q).symm⟩

end RegularProduct

end ConicalKahler.LengthDistance.PuncturedCompletion
