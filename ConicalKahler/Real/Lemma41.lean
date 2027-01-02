module

public import ConicalKahler.Real.ConeBallGeometry
public import ConicalKahler.Real.BadScales

/-!
# Lemma 4.1: geometry of good scales

This file completes the geometric part of Lemma 4.1 of de Borbon--Edwards.

The counting core (`ConicalKahler.BadScales`) shows that, for fixed `0 < λ < 1` and
thresholds `ε, c > 0`, all but at most `card ι * (⌊log (c/ε) / log λ⁻¹⌋₊ + 1)` integer
scales `k` satisfy `IsGoodScale`.

Here we prove that a good scale gives the paper's geometric conclusion: after cutting
the cone factors whose rescaled radius is `> c` (replacing their cone metric by the
Euclidean metric via the developing map), the rescaled ball `B(x, λ^k)` is isometric to
a ball of radius `λ^k` in a model cone of the family `C(β)`, with centre at vertex
distance `< ε₀ λ^k`.

Main results:
* `singleFactor_coneDist_eq`, `singleFactor_exists`: the cut isometry in one cone factor
  above the threshold `R < β * d` (all of `ConeBallGeometry` reused).
* `product_ball_isometryEquiv`: the product statement for a good configuration.
* `CloseToModelBall`: the paper's `ε`-closeness predicate.
* `goodScale_closeToModelBall`: a good scale is `ε₀`-close, with
  `ε = ε₀ / (card κ + 1)`.
* `lemma_4_1_badScales`: finitely many bad scales, with the uniform explicit bound.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Real
open scoped Real

namespace ConicalKahler.Lemma41

open ConicalKahler ConeBallGeometry
open ConicalKahler.BadScales

/-! ### Rotation of one cone factor -/

/-- Rotate `w` onto the positive real axis: `conj w / ‖w‖` (an isometry of the cone). -/
noncomputable def unitRot (w : ℂ) : ℂ := (starRingEnd ℂ w) / (‖w‖ : ℂ)

theorem norm_unitRot {w : ℂ} (hw : w ≠ 0) : ‖unitRot w‖ = 1 := by
  have hd : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [unitRot, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (norm_pos_iff.mpr hw), div_self hd]

theorem unitRot_ne_zero {w : ℂ} (hw : w ≠ 0) : unitRot w ≠ 0 := by
  intro h
  have h1 := norm_unitRot hw
  rw [h, norm_zero] at h1
  norm_num at h1

theorem unitRot_mul {w : ℂ} (hw : w ≠ 0) : unitRot w * w = (‖w‖ : ℂ) := by
  have hd : (‖w‖ : ℂ) ≠ 0 := by
    simpa [Complex.ofReal_eq_zero] using norm_ne_zero_iff.mpr hw
  have hnorm : (‖w‖ : ℝ) ^ 2 = Complex.normSq w := (Complex.normSq_eq_norm_sq w).symm
  rw [unitRot, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, hnorm.symm]
  rw [Complex.ofReal_pow]
  field_simp [hd]

theorem mul_conj_eq_one_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) :
    z * (starRingEnd ℂ z) = 1 := by
  have h1 := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq, h] at h1
  simpa using h1

theorem conj_mul_eq_one_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) :
    (starRingEnd ℂ z) * z = 1 := by
  rw [mul_comm]
  exact mul_conj_eq_one_of_norm_eq_one h

/-! ### The single-factor ball isometry -/

/-- **Pairwise distance preservation of the cut developing map.** If `0 < R < β d`, then for
points `y, y'` at cone distance `< R` from `x` (with `‖x‖ = d`), the rotated developing map
`y ↦ developingMap β (unitRot x * y)` preserves the cone distance. -/
theorem singleFactor_coneDist_eq {β : ConeAngle} (hβ1 : β.beta < 1) {x : ℂ} {R : ℝ}
    (hR : 0 < R) (hx : R < β.beta * ‖x‖) {y y' : ℂ}
    (hy : coneDist β.beta y x < R) (hy' : coneDist β.beta y' x < R) :
    coneDist β.beta y y' =
      ‖developingMap β.beta (unitRot x * y) - developingMap β.beta (unitRot x * y')‖ := by
  have hdpos : 0 < ‖x‖ := (mul_pos_iff_of_pos_left β.pos).mp (lt_trans hR hx)
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hdpos.ne'
  have hu : ‖unitRot x‖ = 1 := norm_unitRot hx0
  have hux : unitRot x * x = (‖x‖ : ℂ) := unitRot_mul hx0
  have hun : unitRot x ≠ 0 := unitRot_ne_zero hx0
  have hrot : coneDist β.beta y y' = coneDist β.beta (unitRot x * y) (unitRot x * y') := by
    have h := coneDist_mul_left β.beta hun y y'
    rw [hu, one_mul] at h
    exact h.symm
  have hpy : coneDist β.beta ((‖x‖ : ℝ) : ℂ) (unitRot x * y) < R := by
    rw [← hux, coneDist_mul_left β.beta hun x y, hu, one_mul]
    simpa [coneDist_comm] using hy
  have hpy' : coneDist β.beta ((‖x‖ : ℝ) : ℂ) (unitRot x * y') < R := by
    rw [← hux, coneDist_mul_left β.beta hun x y', hu, one_mul]
    simpa [coneDist_comm] using hy'
  rw [hrot]
  exact coneDist_eq_norm_developingMap_sub_of_radius_lt_mul β.pos hβ1 hx hpy hpy'

/-- **Surjectivity of the cut developing map on the ball.** Every point of the Euclidean
ball of radius `R` about `‖x‖` is the rotated developing image of a point in the cone
ball of radius `R` about `x` (under `R < β ‖x‖`). -/
theorem singleFactor_exists {β : ConeAngle} (hβ1 : β.beta < 1) {x : ℂ} {R : ℝ}
    (hR : 0 < R) (hx : R < β.beta * ‖x‖) {w : ℂ} (hw : ‖w - (‖x‖ : ℂ)‖ < R) :
    ∃ y : ℂ, coneDist β.beta y x < R ∧ developingMap β.beta (unitRot x * y) = w := by
  have hdpos : 0 < ‖x‖ := (mul_pos_iff_of_pos_left β.pos).mp (lt_trans hR hx)
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hdpos.ne'
  have hRopp : R < oppositeDist β.beta ‖x‖ :=
    hx.trans_le (mul_le_oppositeDist β.pos hβ1 hdpos)
  have hbij := developingMap_bijOn_coneBall β.pos hβ1 hdpos hRopp
  have hwmem : w ∈ Metric.ball ((‖x‖ : ℝ) : ℂ) R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hw
  obtain ⟨p, hp, hpw⟩ := hbij.2.2 hwmem
  have hu : ‖unitRot x‖ = 1 := norm_unitRot hx0
  have huc : unitRot x * (starRingEnd ℂ (unitRot x)) = 1 :=
    mul_conj_eq_one_of_norm_eq_one hu
  have hcu : (starRingEnd ℂ (unitRot x)) * unitRot x = 1 :=
    conj_mul_eq_one_of_norm_eq_one hu
  have hun : unitRot x ≠ 0 := unitRot_ne_zero hx0
  have hux : unitRot x * x = (‖x‖ : ℂ) := unitRot_mul hx0
  refine ⟨(starRingEnd ℂ (unitRot x)) * p, ?_, ?_⟩
  · have h1 := coneDist_mul_left β.beta hun ((starRingEnd ℂ (unitRot x)) * p) x
    rw [hu, one_mul] at h1
    rw [← h1]
    have h2 : unitRot x * ((starRingEnd ℂ (unitRot x)) * p) = p := by
      rw [← mul_assoc, huc, one_mul]
    rw [h2, hux, coneDist_comm]
    exact hp
  · have h2 : unitRot x * ((starRingEnd ℂ (unitRot x)) * p) = p := by
      rw [← mul_assoc, huc, one_mul]
    rw [h2]
    exact hpw


/-! ### Pairwise distance preservation: centre-to-point form -/

/-- The distance from `x` to a point `y` in the ball equals the Euclidean distance between
their rotated developing images, the reference point `‖x‖` being on the positive real axis. -/
theorem singleFactor_coneDist_eq_norm {β : ConeAngle} (hβ1 : β.beta < 1) {x : ℂ} {R : ℝ}
    (hR : 0 < R) (hx : R < β.beta * ‖x‖) {y : ℂ} (hy : coneDist β.beta y x < R) :
    coneDist β.beta y x = ‖developingMap β.beta (unitRot x * y) - (‖x‖ : ℂ)‖ := by
  have hdpos : 0 < ‖x‖ := (mul_pos_iff_of_pos_left β.pos).mp (lt_trans hR hx)
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hdpos.ne'
  have hu : ‖unitRot x‖ = 1 := norm_unitRot hx0
  have hun : unitRot x ≠ 0 := unitRot_ne_zero hx0
  have hux : unitRot x * x = (‖x‖ : ℂ) := unitRot_mul hx0
  have hrot : coneDist β.beta y x = coneDist β.beta (unitRot x * y) ((‖x‖ : ℝ) : ℂ) := by
    have h := coneDist_mul_left β.beta hun y x
    rw [hu, one_mul, hux] at h
    exact h.symm
  have hpy : coneDist β.beta ((‖x‖ : ℝ) : ℂ) (unitRot x * y) < R := by
    rw [coneDist_comm, ← hrot]
    exact hy
  have hself : coneDist β.beta ((‖x‖ : ℝ) : ℂ) ((‖x‖ : ℝ) : ℂ) < R := by
    rw [coneDist_self]
    exact hR
  have hpair := coneDist_eq_norm_developingMap_sub_of_radius_lt_mul β.pos hβ1 hx hself hpy
  rw [developingMap_real hdpos.le, norm_sub_rev] at hpair
  rw [hrot, coneDist_comm]
  exact hpair

/-! ### Product cone factor bounds -/

section ProductFacts

variable {κ ι : Type}

/-- Each cone factor distance is at most the product distance. -/
theorem coneDist_factor_le_dist [Fintype κ] [Fintype ι] {β : κ → ConeAngle}
    (p q : RealConeModel κ ι) (a : κ) :
    coneDist (β a).beta (p.cone a) (q.cone a) ≤
      dist (ConeProduct.mk p : ConeProduct β ι) (ConeProduct.mk q) := by
  rw [ConeProduct.dist_mk]
  apply Real.le_sqrt_of_sq_le
  have h1 := Finset.single_le_sum
    (f := fun b => coneDist (β b).beta (p.cone b) (q.cone b) ^ 2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  have h2 : 0 ≤ ∑ i, (p.eucl i - q.eucl i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- Each Euclidean factor distance is at most the product distance. -/
theorem eucl_factor_le_dist [Fintype κ] [Fintype ι] {β : κ → ConeAngle}
    (p q : RealConeModel κ ι) (i : ι) :
    |p.eucl i - q.eucl i| ≤ dist (ConeProduct.mk p : ConeProduct β ι) (ConeProduct.mk q) := by
  rw [ConeProduct.dist_mk]
  apply Real.le_sqrt_of_sq_le
  have h1 := Finset.single_le_sum
    (f := fun j => (p.eucl j - q.eucl j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ a, coneDist (β a).beta (p.cone a) (q.cone a) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  rw [sq_abs]
  linarith

/-- Distance from a point of the model cone to the vertex (the origin). -/
noncomputable def vertexDist [Fintype κ] [Fintype ι] {β : κ → ConeAngle}
    (x : ConeProduct β ι) : ℝ :=
  dist x (ConeProduct.mk 0)

theorem vertexDist_eq [Fintype κ] [Fintype ι] {β : κ → ConeAngle} (x : ConeProduct β ι) :
    vertexDist x = Real.sqrt (∑ a, ‖x.coord.cone a‖ ^ 2 + ∑ i, x.coord.eucl i ^ 2) := by
  rw [vertexDist]
  change dist (ConeProduct.mk x.coord) (ConeProduct.mk (0 : RealConeModel κ ι)) = _
  rw [ConeProduct.dist_mk]
  simp only [RealConeModel.cone_zero, coneDist_vertex]
  simp [RealConeModel.eucl]

/-! ### Cutting cone factors -/

/-- Cone angles of the model cone where the factors in `S` are cut: cut factors carry
angle `1` (a Euclidean plane). -/
noncomputable def cutAngles (β : κ → ConeAngle) (S : κ → Prop) [DecidablePred S] :
    κ → ConeAngle :=
  fun a => if S a then ConeAngle.one else β a

theorem cutAngles_of_mem {β : κ → ConeAngle} {S : κ → Prop} [DecidablePred S] {a : κ}
    (ha : S a) : cutAngles β S a = ConeAngle.one := by
  simp [cutAngles, ha]

theorem cutAngles_of_not_mem {β : κ → ConeAngle} {S : κ → Prop} [DecidablePred S] {a : κ}
    (ha : ¬ S a) : cutAngles β S a = β a := by
  simp [cutAngles, ha]

/-- The cut coordinate in one cone factor: the rotated developing map shifted by `‖x_a‖`
for cut factors, the identity otherwise. -/
noncomputable def cutCoord (β : κ → ConeAngle) (S : κ → Prop) [DecidablePred S]
    (x : RealConeModel κ ι) (a : κ) (w : ℂ) : ℂ :=
  if S a then developingMap (β a).beta (unitRot (x.cone a) * w) - (‖x.cone a‖ : ℂ) else w

/-- The cut map on the model cone. -/
noncomputable def cutMap (β : κ → ConeAngle) (S : κ → Prop) [DecidablePred S]
    (x : RealConeModel κ ι) (y : RealConeModel κ ι) : RealConeModel κ ι :=
  RealConeModel.ofCones (fun a => cutCoord β S x a (y.cone a))
    (fun i => y.eucl i - x.eucl i)

/-- The image of the centre under the cut map. -/
noncomputable def cutCentre (S : κ → Prop) [DecidablePred S]
    (x : RealConeModel κ ι) : RealConeModel κ ι :=
  RealConeModel.ofCones (fun a => if S a then 0 else x.cone a) (fun _ => 0)

@[simp] theorem cone_cutMap (β : κ → ConeAngle) (S : κ → Prop) [DecidablePred S]
    (x y : RealConeModel κ ι) (a : κ) :
    (cutMap β S x y).cone a = cutCoord β S x a (y.cone a) := by
  simp [cutMap]

@[simp] theorem eucl_cutMap (β : κ → ConeAngle) (S : κ → Prop) [DecidablePred S]
    (x y : RealConeModel κ ι) (i : ι) :
    (cutMap β S x y).eucl i = y.eucl i - x.eucl i := by
  simp [cutMap]

theorem cone_cutCentre (S : κ → Prop) [DecidablePred S]
    (x : RealConeModel κ ι) (a : κ) :
    (cutCentre S x).cone a = if S a then 0 else x.cone a := by
  simp [cutCentre]

theorem cone_cutCentre_of_mem (S : κ → Prop) [DecidablePred S]
    (x : RealConeModel κ ι) {a : κ} (ha : S a) : (cutCentre S x).cone a = 0 := by
  simp [cone_cutCentre, ha]

theorem cone_cutCentre_of_not_mem (S : κ → Prop) [DecidablePred S]
    (x : RealConeModel κ ι) {a : κ} (ha : ¬ S a) : (cutCentre S x).cone a = x.cone a := by
  simp [cone_cutCentre, ha]

@[simp] theorem eucl_cutCentre (S : κ → Prop) [DecidablePred S]
    (x : RealConeModel κ ι) (i : ι) : (cutCentre S x).eucl i = 0 := by
  simp [cutCentre]

theorem cone_cutMap_of_mem (β : κ → ConeAngle) (S : κ → Prop) [DecidablePred S]
    (x y : RealConeModel κ ι) {a : κ} (ha : S a) :
    (cutMap β S x y).cone a =
      developingMap (β a).beta (unitRot (x.cone a) * y.cone a) - (‖x.cone a‖ : ℂ) := by
  simp [cutMap, cutCoord, ha]

theorem cone_cutMap_of_not_mem (β : κ → ConeAngle) (S : κ → Prop) [DecidablePred S]
    (x y : RealConeModel κ ι) {a : κ} (ha : ¬ S a) :
    (cutMap β S x y).cone a = y.cone a := by
  simp [cutMap, cutCoord, ha]

/-- The cut map fixes the centre up to the normalisation of the cut coordinates. -/
theorem cutMap_self (β : κ → ConeAngle) (S : κ → Prop) [DecidablePred S]
    (x : RealConeModel κ ι) {R : ℝ} (hR : 0 < R)
    (hfar : ∀ a, S a → R < (β a).beta * ‖x.cone a‖) :
    cutMap β S x x = cutCentre S x := by
  apply RealConeModel.ext_cone_eucl
  · intro a
    by_cases ha : S a
    · have hdpos : 0 < ‖x.cone a‖ := by
        have h := hfar a ha
        exact (mul_pos_iff_of_pos_left (β a).pos).mp (lt_trans hR h)
      have hx0 : x.cone a ≠ 0 := norm_ne_zero_iff.mp hdpos.ne'
      rw [cone_cutMap_of_mem β S x x ha, unitRot_mul hx0, developingMap_real hdpos.le,
        cone_cutCentre_of_mem S x ha]
      simp
    · rw [cone_cutMap_of_not_mem β S x x ha, cone_cutCentre_of_not_mem S x ha]
  · intro i
    simp


/-- **The cut map preserves all distances inside the ball of radius `R`.** -/
theorem dist_cutMap [Fintype κ] [Fintype ι] (β : κ → ConeAngle) (S : κ → Prop)
    [DecidablePred S] (hβ1 : ∀ a, (β a).beta < 1) (x : RealConeModel κ ι) {R : ℝ} (hR : 0 < R)
    (hfar : ∀ a, S a → R < (β a).beta * ‖x.cone a‖) {y y' : RealConeModel κ ι}
    (hy : dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk x) < R)
    (hy' : dist (ConeProduct.mk y' : ConeProduct β ι) (ConeProduct.mk x) < R) :
    dist (ConeProduct.mk (cutMap β S x y) : ConeProduct (cutAngles β S) ι)
        (ConeProduct.mk (cutMap β S x y')) =
      dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk y') := by
  rw [ConeProduct.dist_mk, ConeProduct.dist_mk]
  have hA : ∑ a, coneDist (cutAngles β S a).beta ((cutMap β S x y).cone a)
        ((cutMap β S x y').cone a) ^ 2 =
      ∑ a, coneDist (β a).beta (y.cone a) (y'.cone a) ^ 2 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : S a
    · have hya : coneDist (β a).beta (y.cone a) (x.cone a) < R :=
        lt_of_le_of_lt (coneDist_factor_le_dist (β := β) y x a) hy
      have hya' : coneDist (β a).beta (y'.cone a) (x.cone a) < R :=
        lt_of_le_of_lt (coneDist_factor_le_dist (β := β) y' x a) hy'
      have hpair := singleFactor_coneDist_eq (β := β a) (hβ1 a) hR (hfar a ha) hya hya'
      rw [cutAngles_of_mem ha, cone_cutMap_of_mem β S x y ha, cone_cutMap_of_mem β S x y' ha]
      simp only [ConeAngle.one, coneDist_one]
      have hsub :
          (developingMap (β a).beta (unitRot (x.cone a) * y.cone a) - (‖x.cone a‖ : ℂ)) -
            (developingMap (β a).beta (unitRot (x.cone a) * y'.cone a) -
              (‖x.cone a‖ : ℂ)) =
          developingMap (β a).beta (unitRot (x.cone a) * y.cone a) -
            developingMap (β a).beta (unitRot (x.cone a) * y'.cone a) := by ring
      rw [hsub, ← hpair]
    · rw [cutAngles_of_not_mem ha, cone_cutMap_of_not_mem β S x y ha,
        cone_cutMap_of_not_mem β S x y' ha]
  have hB : ∑ i, ((cutMap β S x y).eucl i - (cutMap β S x y').eucl i) ^ 2 =
      ∑ i, (y.eucl i - y'.eucl i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [eucl_cutMap, eucl_cutMap]
    ring_nf
  rw [hA, hB]

/-- The cut map sends the unit ball about `x` into the unit ball about the cut centre. -/
theorem dist_cutMap_centre [Fintype κ] [Fintype ι] (β : κ → ConeAngle) (S : κ → Prop)
    [DecidablePred S] (hβ1 : ∀ a, (β a).beta < 1) (x : RealConeModel κ ι) {R : ℝ} (hR : 0 < R)
    (hfar : ∀ a, S a → R < (β a).beta * ‖x.cone a‖) {y : RealConeModel κ ι}
    (hy : dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk x) < R) :
    dist (ConeProduct.mk (cutMap β S x y) : ConeProduct (cutAngles β S) ι)
        (ConeProduct.mk (cutCentre S x) : ConeProduct (cutAngles β S) ι) < R := by
  have h0 : dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk x) < R := by
    rw [dist_self]
    exact hR
  have h := dist_cutMap β S hβ1 x hR hfar hy h0
  rw [cutMap_self β S x hR hfar] at h
  rw [h]
  exact hy

/-- The cut map is injective on the unit ball. -/
theorem cutMap_injective [Fintype κ] [Fintype ι] (β : κ → ConeAngle) (S : κ → Prop)
    [DecidablePred S] (hβ1 : ∀ a, (β a).beta < 1) (x : RealConeModel κ ι) {R : ℝ} (hR : 0 < R)
    (hfar : ∀ a, S a → R < (β a).beta * ‖x.cone a‖) {y y' : RealConeModel κ ι}
    (hy : dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk x) < R)
    (hy' : dist (ConeProduct.mk y' : ConeProduct β ι) (ConeProduct.mk x) < R)
    (h : cutMap β S x y = cutMap β S x y') : y = y' := by
  have hd := dist_cutMap β S hβ1 x hR hfar hy hy'
  rw [h, dist_self] at hd
  have h2 : (ConeProduct.mk y : ConeProduct β ι) = ConeProduct.mk y' :=
    eq_of_dist_eq_zero hd.symm
  simpa using congrArg (fun z : ConeProduct β ι => ConeProduct.coord z) h2

/-- **The cut map is surjective onto the unit ball.** -/
theorem cutMap_surjective [Fintype κ] [Fintype ι] (β : κ → ConeAngle) (S : κ → Prop)
    [DecidablePred S] (hβ1 : ∀ a, (β a).beta < 1) (x : RealConeModel κ ι) {R : ℝ} (hR : 0 < R)
    (hfar : ∀ a, S a → R < (β a).beta * ‖x.cone a‖) {w : RealConeModel κ ι}
    (hw : dist (ConeProduct.mk w : ConeProduct (cutAngles β S) ι)
        (ConeProduct.mk (cutCentre S x) : ConeProduct (cutAngles β S) ι) < R) :
    ∃ y : RealConeModel κ ι,
      dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk x) < R ∧
        cutMap β S x y = w := by
  classical
  have hfac : ∀ a, S a → ‖w.cone a‖ < R := by
    intro a ha
    have h1 := coneDist_factor_le_dist (β := cutAngles β S) w (cutCentre S x) a
    rw [cutAngles_of_mem ha, cone_cutCentre_of_mem S x ha] at h1
    simp only [ConeAngle.one, coneDist_one, sub_zero] at h1
    exact lt_of_le_of_lt h1 hw
  have hex : ∀ a (ha : S a), ∃ y : ℂ, coneDist (β a).beta y (x.cone a) < R ∧
      developingMap (β a).beta (unitRot (x.cone a) * y) =
        w.cone a + (‖x.cone a‖ : ℂ) := by
    intro a ha
    apply singleFactor_exists (β := β a) (hβ1 a) hR (hfar a ha)
    simpa using hfac a ha
  let ycone : κ → ℂ := fun a => if ha : S a then (hex a ha).choose else w.cone a
  let y : RealConeModel κ ι := RealConeModel.ofCones ycone (fun i => w.eucl i + x.eucl i)
  refine ⟨y, ?_, ?_⟩
  · have hsum :
        (∑ a, coneDist (β a).beta (y.cone a) (x.cone a) ^ 2 +
            ∑ i, (y.eucl i - x.eucl i) ^ 2) =
          (∑ a, coneDist (cutAngles β S a).beta (w.cone a) ((cutCentre S x).cone a) ^ 2 +
            ∑ i, (w.eucl i - (cutCentre S x).eucl i) ^ 2) := by
      have hA : ∑ a, coneDist (β a).beta (y.cone a) (x.cone a) ^ 2 =
          ∑ a, coneDist (cutAngles β S a).beta (w.cone a) ((cutCentre S x).cone a) ^ 2 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : S a
        · have hspec := (hex a ha).choose_spec
          have hyc : y.cone a = (hex a ha).choose := by simp [y, ycone, ha]
          rw [hyc, cutAngles_of_mem ha, cone_cutCentre_of_mem S x ha]
          simp only [ConeAngle.one, coneDist_one, sub_zero]
          have hnorm := singleFactor_coneDist_eq_norm (β := β a) (hβ1 a) hR (hfar a ha)
            hspec.1
          rw [hspec.2] at hnorm
          rw [show (w.cone a + (‖x.cone a‖ : ℂ)) - (‖x.cone a‖ : ℂ) = w.cone a from by ring]
            at hnorm
          rw [hnorm]
        · have hyc : y.cone a = w.cone a := by simp [y, ycone, ha]
          rw [hyc, cutAngles_of_not_mem ha, cone_cutCentre_of_not_mem S x ha]
      have hB : ∑ i, (y.eucl i - x.eucl i) ^ 2 =
          ∑ i, (w.eucl i - (cutCentre S x).eucl i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [eucl_cutCentre]
        simp only [y, RealConeModel.eucl_ofCones]
        ring
      rw [hA, hB]
    rw [ConeProduct.dist_mk, hsum, ← ConeProduct.dist_mk]
    exact hw
  · apply RealConeModel.ext_cone_eucl
    · intro a
      by_cases ha : S a
      · have hspec := (hex a ha).choose_spec
        have hyc : y.cone a = (hex a ha).choose := by simp [y, ycone, ha]
        rw [cone_cutMap_of_mem β S x y ha, hyc, hspec.2]
        ring
      · have hyc : y.cone a = w.cone a := by simp [y, ycone, ha]
        rw [cone_cutMap_of_not_mem β S x y ha, hyc]
    · intro i
      rw [eucl_cutMap]
      simp only [y, RealConeModel.eucl_ofCones]
      ring


/-- **Product ball isometry.** If every cone factor in `S` has radius above the cut
threshold `R/β_a` at `x` (i.e. `R < β_a r_a(x)`), then, after cutting the factors in `S`,
the ball of radius `R` about `x` is isometric to the ball of radius `R` about the cut
centre in the cut model cone. -/
theorem product_ball_isometryEquiv [Fintype κ] [Fintype ι] (β : κ → ConeAngle)
    (S : κ → Prop) [DecidablePred S] (hβ1 : ∀ a, (β a).beta < 1)
    (x : RealConeModel κ ι) {R : ℝ} (hR : 0 < R)
    (hfar : ∀ a, S a → R < (β a).beta * ‖x.cone a‖) :
    Nonempty ((Metric.ball (ConeProduct.mk x : ConeProduct β ι) R) ≃ᵢ
      (Metric.ball (ConeProduct.mk (cutCentre S x) : ConeProduct (cutAngles β S) ι) R)) := by
  let f : ConeProduct β ι → ConeProduct (cutAngles β S) ι :=
    fun y => ConeProduct.mk (cutMap β S x (ConeProduct.coord y))
  have hbij : Set.BijOn f (Metric.ball (ConeProduct.mk x) R)
      (Metric.ball (ConeProduct.mk (cutCentre S x)) R) := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rw [Metric.mem_ball] at hy ⊢
      have hy' : dist (ConeProduct.mk (ConeProduct.coord y) : ConeProduct β ι)
          (ConeProduct.mk x) < R := hy
      exact dist_cutMap_centre β S hβ1 x hR hfar hy'
    · intro y hy y' hy' h
      rw [Metric.mem_ball] at hy hy'
      have h' : ConeProduct.mk (cutMap β S x (ConeProduct.coord y)) =
          ConeProduct.mk (cutMap β S x (ConeProduct.coord y')) := h
      have hcoord := congrArg ConeProduct.coord h'
      exact cutMap_injective β S hβ1 x hR hfar hy hy' hcoord
    · intro w hw
      rw [Metric.mem_ball] at hw
      obtain ⟨y, hy, hyw⟩ := cutMap_surjective β S hβ1 x hR hfar
        (w := ConeProduct.coord w) hw
      refine ⟨ConeProduct.mk y, ?_, ?_⟩
      · rw [Metric.mem_ball]
        exact hy
      · show ConeProduct.mk (cutMap β S x (ConeProduct.coord (ConeProduct.mk y))) = w
        rw [ConeProduct.coord_mk, hyw]
        rfl
  let e := hbij.equiv f
  refine ⟨{ toEquiv := e, isometry_toFun := ?_ }⟩
  apply Isometry.of_dist_eq
  intro p q
  simp only [e, Set.BijOn.equiv, Set.MapsTo.restrict, Subtype.dist_eq]
  exact dist_cutMap β S hβ1 x hR hfar p.2 q.2

end ProductFacts


/-! ### The closeness predicate and Lemma 4.1 -/

variable {κ ι : Type}

/-- **The paper's `ε`-closeness to a model cone ball** (§4.1).  `B(x, ρ)` in the model cone
`C(β)` is `ε`-close to a ball of radius `ρ` in a model cone of the family `C(β)` if, after
cutting some cone factors (each factor is either kept with angle `β_a`, or replaced by a
Euclidean plane, encoded as `ConeAngle.one`), `B(x, ρ)` is isometric to a ball of radius `ρ`
about a point `z` with vertex distance `< ε ρ`. -/
noncomputable def CloseToModelBall [Fintype κ] [Fintype ι] (β : κ → ConeAngle)
    (x : ConeProduct β ι) (ρ ε : ℝ) : Prop :=
  ∃ (β' : κ → ConeAngle) (z : ConeProduct β' ι),
    (∀ a, β' a = β a ∨ β' a = ConeAngle.one) ∧
      vertexDist z < ε * ρ ∧
        Nonempty ((Metric.ball x ρ) ≃ᵢ (Metric.ball z ρ))

/-- The concrete cut threshold `c(β) = 1 + ∑_a β_a⁻¹`: it satisfies `1 < β_a c(β)` for
every `a`. -/
noncomputable def cβ [Fintype κ] (β : κ → ConeAngle) : ℝ :=
  1 + ∑ a, ((β a).beta)⁻¹

theorem one_lt_beta_mul_cβ [Fintype κ] (β : κ → ConeAngle) (a : κ) :
    1 < (β a).beta * cβ β := by
  have hmem := Finset.single_le_sum (f := fun b => ((β b).beta)⁻¹)
    (fun b _ => inv_nonneg.mpr (β b).pos.le) (Finset.mem_univ a)
  have hlt : ((β a).beta)⁻¹ < cβ β := by
    dsimp [cβ]
    linarith
  calc (1 : ℝ) = (β a).beta * ((β a).beta)⁻¹ := (mul_inv_cancel₀ (β a).pos.ne').symm
    _ < (β a).beta * cβ β := mul_lt_mul_of_pos_left hlt (β a).pos

theorem cβ_pos [Fintype κ] (β : κ → ConeAngle) : 0 < cβ β := by
  have h : 0 ≤ ∑ a, ((β a).beta)⁻¹ :=
    Finset.sum_nonneg fun a _ => inv_nonneg.mpr (β a).pos.le
  dsimp [cβ]
  linarith

/-- **A good scale is `ε₀`-close to a model cone ball.**  With `ε = ε₀ / (card κ + 1)` and
cut constant `c = c(β)`, every good scale `k` of `x` gives the paper's geometric conclusion
at radius `lam^k`. -/
theorem goodScale_closeToModelBall [Fintype κ] [Fintype ι] (β : κ → ConeAngle)
    (hβ1 : ∀ a, (β a).beta < 1) {lam ε₀ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hε0 : 0 < ε₀)
    (x : ConeProduct β ι) (k : ℤ)
    (hgood : IsGoodScale lam (ε₀ / (Fintype.card κ + 1)) (cβ β)
      (fun a => ‖x.coord.cone a‖) k) :
    CloseToModelBall β x (lam ^ k) ε₀ := by
  classical
  unfold IsGoodScale at hgood
  obtain ⟨S, hSfar, hSnear⟩ := hgood
  let Sf : κ → Prop := fun a => a ∈ S
  let _ : DecidablePred Sf := Classical.decPred Sf
  set ρ : ℝ := lam ^ k with hρdef
  have hρ : 0 < ρ := zpow_pos hlam0 k
  set εg : ℝ := ε₀ / (Fintype.card κ + 1) with hεgdef
  have hεg : 0 < εg := div_pos hε0 (by positivity)
  have hρinv : ρ * lam ^ (-k) = 1 := by
    rw [hρdef, ← zpow_add₀ hlam0.ne']
    simp
  have hfar : ∀ a, Sf a → ρ < (β a).beta * ‖x.coord.cone a‖ := by
    intro a ha
    have h1 : cβ β < lam ^ (-k) * ‖x.coord.cone a‖ := by
      simpa [rescaledRadius] using hSfar a ha
    have h2 : 1 < (β a).beta * (lam ^ (-k) * ‖x.coord.cone a‖) :=
      (one_lt_beta_mul_cβ β a).trans_le (mul_le_mul_of_nonneg_left h1.le (β a).pos.le)
    have h3 : ρ * 1 < ρ * ((β a).beta * (lam ^ (-k) * ‖x.coord.cone a‖)) :=
      mul_lt_mul_of_pos_left h2 hρ
    calc ρ = ρ * 1 := (mul_one ρ).symm
      _ < ρ * ((β a).beta * (lam ^ (-k) * ‖x.coord.cone a‖)) := h3
      _ = (β a).beta * (ρ * lam ^ (-k)) * ‖x.coord.cone a‖ := by ring
      _ = (β a).beta * ‖x.coord.cone a‖ := by rw [hρinv, mul_one]
  have hnear : ∀ a, ¬ Sf a → ‖x.coord.cone a‖ < εg * ρ := by
    intro a ha
    have h1 : lam ^ (-k) * ‖x.coord.cone a‖ < εg := by
      simpa [rescaledRadius] using hSnear a ha
    calc ‖x.coord.cone a‖ = ρ * (lam ^ (-k) * ‖x.coord.cone a‖) := by
          rw [← mul_assoc, hρinv, one_mul]
      _ < ρ * εg := mul_lt_mul_of_pos_left h1 hρ
      _ = εg * ρ := by ring
  have hiso := product_ball_isometryEquiv β Sf hβ1 x.coord hρ hfar
  have hvert : vertexDist (ConeProduct.mk (cutCentre Sf x.coord) :
      ConeProduct (cutAngles β Sf) ι) < ε₀ * ρ := by
    rw [vertexDist_eq, ConeProduct.coord_mk]
    have hEu : ∑ i, (cutCentre Sf x.coord).eucl i ^ 2 = 0 := by
      simp [eucl_cutCentre]
    rw [hEu, add_zero]
    have hterm : ∀ a, ‖(cutCentre Sf x.coord).cone a‖ ^ 2 ≤ (εg * ρ) ^ 2 := by
      intro a
      rw [cone_cutCentre]
      by_cases ha : Sf a
      · simp [ha]
        positivity
      · simp only [ha, ite_false]
        exact pow_le_pow_left₀ (norm_nonneg _) (hnear a ha).le 2
    have hsum : ∑ a, ‖(cutCentre Sf x.coord).cone a‖ ^ 2 ≤
        ((Fintype.card κ : ℕ) : ℝ) * (εg * ρ) ^ 2 := by
      calc ∑ a, ‖(cutCentre Sf x.coord).cone a‖ ^ 2
          ≤ ∑ _a : κ, (εg * ρ) ^ 2 := Finset.sum_le_sum fun a _ => hterm a
        _ = ((Fintype.card κ : ℕ) : ℝ) * (εg * ρ) ^ 2 := by simp
    have hsqrt : Real.sqrt ((Fintype.card κ : ℕ) : ℝ) <
        ((Fintype.card κ : ℕ) : ℝ) + 1 := by
      have hnn : (0 : ℝ) ≤ ((Fintype.card κ : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [Real.sqrt_lt hnn (by positivity)]
      nlinarith
    have hεgρ : 0 < εg * ρ := mul_pos hεg hρ
    calc Real.sqrt (∑ a, ‖(cutCentre Sf x.coord).cone a‖ ^ 2)
        ≤ Real.sqrt (((Fintype.card κ : ℕ) : ℝ) * (εg * ρ) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt ((Fintype.card κ : ℕ) : ℝ) * (εg * ρ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hεgρ.le]
      _ < (((Fintype.card κ : ℕ) : ℝ) + 1) * (εg * ρ) :=
          mul_lt_mul_of_pos_right hsqrt hεgρ
      _ = ε₀ * ρ := by
          rw [hεgdef]
          field_simp
  refine ⟨cutAngles β Sf, ConeProduct.mk (cutCentre Sf x.coord), ?_, hvert, ?_⟩
  · intro a
    by_cases ha : Sf a
    · exact Or.inr (cutAngles_of_mem ha)
    · exact Or.inl (cutAngles_of_not_mem ha)
  · exact hiso

/-- The BadScales counting core, strengthened to nonnegative radial coordinates
(points of the singular stratum have `r_a = 0`). -/
theorem badScales_ncard_le_nonneg [Fintype κ] {lam ε c : ℝ} (hlam : 0 < lam)
    (hlam1 : lam < 1) (hε : 0 < ε) (hc : 0 < c) (r : κ → ℝ) (hr : ∀ a, 0 ≤ r a) :
    (badScales lam ε c r).Finite ∧
      (badScales lam ε c r).ncard ≤
        Fintype.card κ * (⌊scaleWindow lam ε c⌋₊ + 1) := by
  have hzero : coordinateBadScales lam ε c 0 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro k hk
    have h1 : ε ≤ rescaledRadius lam 0 k := hk.1
    rw [rescaledRadius, mul_zero] at h1
    linarith
  have hcoord_fin : ∀ a, (coordinateBadScales lam ε c (r a)).Finite := by
    intro a
    rcases (hr a).eq_or_lt with h0 | hpos
    · have hz : coordinateBadScales lam ε c (r a) = ∅ := by
        rw [← h0]
        exact hzero
      rw [hz]
      exact Set.finite_empty
    · exact coordinateBadScales_finite hlam hlam1 hε hpos
  have hfin : (badScales lam ε c r).Finite := by
    rw [badScales_eq_iUnion]
    exact Set.finite_iUnion hcoord_fin
  refine ⟨hfin, ?_⟩
  rw [badScales_eq_iUnion]
  calc (⋃ a, coordinateBadScales lam ε c (r a)).ncard
      ≤ ∑ a, (coordinateBadScales lam ε c (r a)).ncard :=
        Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _a : κ, (⌊scaleWindow lam ε c⌋₊ + 1) := by
        apply Finset.sum_le_sum
        intro a _
        rcases (hr a).eq_or_lt with h0 | hpos
        · have hz : coordinateBadScales lam ε c (r a) = ∅ := by
            rw [← h0]
            exact hzero
          rw [hz, Set.ncard_empty]
          exact Nat.zero_le _
        · exact coordinateBadScales_ncard_le hlam hlam1 hε hc hpos
    _ = Fintype.card κ * (⌊scaleWindow lam ε c⌋₊ + 1) := by simp

/-- **Lemma 4.1 (finitely many bad scales), geometric form.**  For `0 < lam < 1`, `ε₀ > 0`
and cone angles `0 < β_a < 1`, all but at most
`card κ * (⌊log(c(β)/(ε₀/(card κ + 1))) / log lam⁻¹⌋₊ + 1)` integer scales `k` are such that
`B(x, lam^k)` is `ε₀`-close to a ball of radius `lam^k` in a model cone of the family `C(β)`. -/
theorem lemma_4_1_badScales [Fintype κ] [Fintype ι] (β : κ → ConeAngle)
    (hβ1 : ∀ a, (β a).beta < 1) {lam ε₀ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hε0 : 0 < ε₀) :
    ∀ x : ConeProduct β ι,
      {k : ℤ | ¬ CloseToModelBall β x (lam ^ k) ε₀}.Finite ∧
        {k : ℤ | ¬ CloseToModelBall β x (lam ^ k) ε₀}.ncard ≤
          Fintype.card κ *
            (⌊scaleWindow lam (ε₀ / (Fintype.card κ + 1)) (cβ β)⌋₊ + 1) := by
  intro x
  set εg : ℝ := ε₀ / (Fintype.card κ + 1) with hεgdef
  have hεg : 0 < εg := div_pos hε0 (by positivity)
  have hsub : {k : ℤ | ¬ CloseToModelBall β x (lam ^ k) ε₀} ⊆
      badScales lam εg (cβ β) (fun a => ‖x.coord.cone a‖) := by
    intro k hk
    change ¬ CloseToModelBall β x (lam ^ k) ε₀ at hk
    exact fun hgood => hk (goodScale_closeToModelBall β hβ1 hlam0 hlam1 hε0 x k hgood)
  have hbc := badScales_ncard_le_nonneg hlam0 hlam1 hεg (cβ_pos β)
    (fun a => ‖x.coord.cone a‖) (fun a => norm_nonneg _)
  exact ⟨hbc.1.subset hsub, le_trans (Set.ncard_le_ncard hsub hbc.1) hbc.2⟩


/-- **Lemma 4.1 (finitely many bad scales), uniform form.**  There is a uniform
`N = N(β, λ, ε₀)` such that for every point `x` of the model cone `C(β)`, all but at most
`N` integer scales `k` satisfy `CloseToModelBall β x (λ^k) ε₀`. -/
theorem lemma_4_1 [Fintype κ] [Fintype ι] (β : κ → ConeAngle)
    (hβ1 : ∀ a, (β a).beta < 1) {lam ε₀ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hε0 : 0 < ε₀) :
    ∃ N : ℕ, ∀ x : ConeProduct β ι, ∃ B : Finset ℤ,
      B.card ≤ N ∧ ∀ k : ℤ, k ∉ B → CloseToModelBall β x (lam ^ k) ε₀ := by
  refine ⟨Fintype.card κ * (⌊scaleWindow lam (ε₀ / (Fintype.card κ + 1)) (cβ β)⌋₊ + 1), ?_⟩
  intro x
  have h := lemma_4_1_badScales β hβ1 hlam0 hlam1 hε0 x
  refine ⟨h.1.toFinset, ?_, ?_⟩
  · rw [(Set.ncard_eq_toFinset_card _ h.1).symm]
    exact h.2
  · intro k hk
    by_contra hnot
    exact hk ((h.1.mem_toFinset).mpr hnot)

/-! ### The single-cone unit-ball isometry -/

/-- **Lemma 4.1 geometric input (single cone factor).**  For `0 < β < 1`, if a unit cone
ball `B(x, 1) ⊂ C(S¹_{2πβ})` has centre at distance `> 1/β` from the vertex, then it is
isometric (after the cut) to the Euclidean unit disc. -/
theorem singleCone_unitBall_isometry (β : ConeAngle) (hβ1 : β.beta < 1) (x : ℂ)
    (hx : 1 < β.beta * ‖x‖) :
    Nonempty ((Metric.ball (ConeTwo.mk (β := β) x) 1) ≃ᵢ Metric.ball ((‖x‖ : ℝ) : ℂ) 1) := by
  have hdpos : 0 < ‖x‖ := (mul_pos_iff_of_pos_left β.pos).mp (lt_trans one_pos hx)
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hdpos.ne'
  have hu : ‖unitRot x‖ = 1 := norm_unitRot hx0
  have hun : unitRot x ≠ 0 := unitRot_ne_zero hx0
  have hux : unitRot x * x = (‖x‖ : ℂ) := unitRot_mul hx0
  -- rotation equivalence from the ball about `x` to the ball about `‖x‖` on the axis
  let f : ConeTwo β → ConeTwo β := fun p => ConeTwo.mk (unitRot x * p.coord)
  have hf : ∀ p q, dist (f p) (f q) = dist p q := by
    intro p q
    rw [ConeTwo.dist_eq, ConeTwo.dist_eq]
    change coneDist β.beta (unitRot x * p.coord) (unitRot x * q.coord) =
      coneDist β.beta p.coord q.coord
    rw [coneDist_mul_left β.beta hun p.coord q.coord, hu, one_mul]
  have hfx : f (ConeTwo.mk (β := β) x) = ConeTwo.mk ((‖x‖ : ℝ) : ℂ) := by
    apply congrArg ConeTwo.mk
    exact hux
  have hmem : ∀ p : ConeTwo β, p ∈ coneBallConeTwo β ‖x‖ 1 ↔
      dist p (ConeTwo.mk ((‖x‖ : ℝ) : ℂ)) < 1 := by
    intro p
    change coneDist β.beta ((‖x‖ : ℝ) : ℂ) p.coord < 1 ↔
      coneDist β.beta p.coord ((‖x‖ : ℝ) : ℂ) < 1
    exact ⟨fun h => by rwa [coneDist_comm], fun h => by rwa [coneDist_comm]⟩
  have hmemball : ∀ p : ConeTwo β, p ∈ Metric.ball (ConeTwo.mk (β := β) x) 1 ↔
      dist p (ConeTwo.mk (β := β) x) < 1 := fun p => Iff.rfl
  have hbij : Set.BijOn f (Metric.ball (ConeTwo.mk (β := β) x) 1) (coneBallConeTwo β ‖x‖ 1) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [hmemball] at hp
      rw [hmem, ← hfx, hf]
      exact hp
    · intro p _ q _ hpq
      have hd : dist p q = 0 := by
        rw [← hf p q, hpq, dist_self]
      exact eq_of_dist_eq_zero hd
    · intro w hw
      rw [hmem] at hw
      have hgw : f (ConeTwo.mk ((starRingEnd ℂ (unitRot x)) * w.coord)) = w := by
        show ConeTwo.mk (unitRot x * ((starRingEnd ℂ (unitRot x)) * w.coord)) = w
        rw [← mul_assoc, mul_conj_eq_one_of_norm_eq_one hu, one_mul]
        exact ConeTwo.mk_coord w
      refine ⟨ConeTwo.mk ((starRingEnd ℂ (unitRot x)) * w.coord), ?_, hgw⟩
      rw [hmemball, ← hf, hfx, hgw]
      exact hw
  let e := hbij.equiv f
  have hiso : (Metric.ball (ConeTwo.mk (β := β) x) 1) ≃ᵢ (coneBallConeTwo β ‖x‖ 1) :=
    { toEquiv := e
      isometry_toFun := by
        apply Isometry.of_dist_eq
        intro p q
        simp only [e, Set.BijOn.equiv, Set.MapsTo.restrict, Subtype.dist_eq]
        exact hf p.val q.val }
  exact ⟨hiso.trans (developingMapConeBallIsometryEquiv β hβ1 hdpos hx)⟩


/-- **Existence of the single-cone cut constant.**  For `0 < β < 1` there is `c > 1` such
that every unit cone ball `B(x, 1) ⊂ C(S¹_{2πβ})` whose centre is at distance `> c` from
the vertex is isometric (after the cut) to the Euclidean unit disc.  We take `c = β⁻¹`. -/
theorem singleCone_cut_threshold (β : ConeAngle) (hβ1 : β.beta < 1) :
    ∃ c : ℝ, 1 < c ∧ ∀ x : ℂ, c < ‖x‖ →
      Nonempty ((Metric.ball (ConeTwo.mk (β := β) x) 1) ≃ᵢ
        Metric.ball ((‖x‖ : ℝ) : ℂ) 1) := by
  refine ⟨β.beta⁻¹, (one_lt_inv₀ β.pos).mpr hβ1, ?_⟩
  intro x hx
  apply singleCone_unitBall_isometry β hβ1 x
  have h := mul_lt_mul_of_pos_left hx β.pos
  rwa [mul_inv_cancel₀ β.pos.ne'] at h

end ConicalKahler.Lemma41
