module

public import ConicalKahler.Real.D2
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

namespace ConicalKahler.RadialHolder

open ConicalKahler

/-- Subadditivity of `x ^ γ` for `0 ≤ γ ≤ 1`, in difference form. -/
theorem rpow_sub_le_sub_rpow {r s γ : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : s ^ γ - r ^ γ ≤ (s - r) ^ γ := by
  have h := Real.rpow_add_le_add_rpow hr (sub_nonneg.mpr hrs) hγ0 hγ1
  have heq : r + (s - r) = s := by ring
  rw [heq] at h
  linarith

/-- The radial power map `w ↦ ‖w‖^(γ-1) w`. -/
noncomputable def radialPower (γ : ℝ) (w : ℂ) : ℂ :=
  ((‖w‖ ^ (γ - 1) : ℝ) : ℂ) * w

/-- A unit vector in the direction of a nonzero complex number. -/
noncomputable def unit (w : ℂ) : ℂ :=
  ((‖w‖⁻¹ : ℝ) : ℂ) * w

@[simp] theorem norm_unit {w : ℂ} (hw : w ≠ 0) : ‖unit w‖ = 1 := by
  rw [unit, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

theorem scale_unit {w : ℂ} (hw : w ≠ 0) : (‖w‖ : ℂ) * unit w = w := by
  rw [unit, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), Complex.ofReal_one, one_mul]

/-- In polar form, the radial power map multiplies the unit direction by `‖w‖^γ`. -/
theorem radialPower_eq_unit {γ : ℝ} {w : ℂ} (hw : w ≠ 0) :
    radialPower γ w = ((‖w‖ ^ γ : ℝ) : ℂ) * unit w := by
  calc
    radialPower γ w = ((‖w‖ ^ (γ - 1) : ℝ) : ℂ) * ((‖w‖ : ℂ) * unit w) := by
      rw [scale_unit hw]
      rfl
    _ = ((‖w‖ ^ γ : ℝ) : ℂ) * unit w := by
      rw [← mul_assoc, ← Complex.ofReal_mul,
        Real.rpow_sub_one (norm_ne_zero_iff.mpr hw) γ]
      field_simp

@[simp] theorem norm_radialPower {γ : ℝ} (hγ : 0 < γ) (w : ℂ) :
    ‖radialPower γ w‖ = ‖w‖ ^ γ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [radialPower, Real.zero_rpow hγ.ne']
  · rw [radialPower_eq_unit hw, norm_mul, norm_unit hw, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) γ)]

/-- The angular part of the radial power map is `2`-Hölder in the ordered-radius case. -/
theorem unit_angular_bound {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {γ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hrs : ‖x‖ ≤ ‖y‖) :
    ‖y‖ ^ γ * ‖unit x - unit y‖ ≤ 2 * ‖x - y‖ ^ γ := by
  let r : ℝ := ‖x‖
  let s : ℝ := ‖y‖
  let u : ℂ := unit x
  let v : ℂ := unit y
  let δ : ℝ := ‖x - y‖
  change s ^ γ * ‖u - v‖ ≤ 2 * δ ^ γ
  have hrpos : 0 < r := by exact norm_pos_iff.mpr hx
  have hspos : 0 < s := by exact norm_pos_iff.mpr hy
  have hrs' : r ≤ s := hrs
  have hδ0le : 0 ≤ δ := norm_nonneg _
  have hx' : x = (r : ℂ) * u := by
    dsimp [r, u]
    exact (scale_unit hx).symm
  have hy' : y = (s : ℂ) * v := by
    dsimp [s, v]
    exact (scale_unit hy).symm
  have hu_norm : ‖u‖ = 1 := norm_unit hx
  have hv_norm : ‖v‖ = 1 := norm_unit hy
  have hrad : s - r ≤ δ := by
    have h := norm_sub_norm_le y x
    rw [norm_sub_rev y x] at h
    exact h
  have hid : (s : ℂ) * (u - v) = (x - y) + ((s - r : ℝ) : ℂ) * u := by
    rw [hx', hy']
    push_cast
    ring
  have hsu : s * ‖u - v‖ ≤ 2 * δ := by
    calc
      s * ‖u - v‖ = ‖(s : ℂ) * (u - v)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hspos.le]
      _ = ‖(x - y) + ((s - r : ℝ) : ℂ) * u‖ := by rw [hid]
      _ ≤ ‖x - y‖ + ‖((s - r : ℝ) : ℂ) * u‖ := norm_add_le _ _
      _ = δ + (s - r) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hrs'), hu_norm, mul_one]
      _ ≤ 2 * δ := by linarith
  rcases eq_or_ne δ 0 with hδzero | hδne
  · have hprod : s * ‖u - v‖ = 0 := by
      apply le_antisymm
      · simpa [hδzero] using hsu
      · exact mul_nonneg hspos.le (norm_nonneg _)
    have huv : ‖u - v‖ = 0 := (mul_eq_zero.mp hprod).resolve_left hspos.ne'
    simp [hδzero, huv, Real.zero_rpow hγ.ne']
  · have hδpos : 0 < δ := lt_of_le_of_ne hδ0le (Ne.symm hδne)
    rcases le_total s δ with hsδ | hδs
    · have huv : ‖u - v‖ ≤ 2 := by
        calc
          ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
          _ = 2 := by rw [hu_norm, hv_norm]; norm_num
      have hpow : s ^ γ ≤ δ ^ γ := Real.rpow_le_rpow hspos.le hsδ hγ.le
      calc
        s ^ γ * ‖u - v‖ ≤ s ^ γ * 2 :=
          mul_le_mul_of_nonneg_left huv (Real.rpow_nonneg hspos.le _)
        _ ≤ δ ^ γ * 2 := mul_le_mul_of_nonneg_right hpow (by norm_num)
        _ = 2 * δ ^ γ := by ring
    · have hpow : s ^ (γ - 1) ≤ δ ^ (γ - 1) :=
        Real.rpow_le_rpow_of_nonpos hδpos hδs (sub_nonpos.mpr hγ1)
      have hidpow : s ^ γ * ‖u - v‖ = s ^ (γ - 1) * (s * ‖u - v‖) := by
        rw [Real.rpow_sub_one hspos.ne' γ]
        field_simp
      calc
        s ^ γ * ‖u - v‖ = s ^ (γ - 1) * (s * ‖u - v‖) := hidpow
        _ ≤ s ^ (γ - 1) * (2 * δ) :=
          mul_le_mul_of_nonneg_left hsu (Real.rpow_nonneg hspos.le _)
        _ ≤ δ ^ (γ - 1) * (2 * δ) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = 2 * δ ^ γ := by
          rw [Real.rpow_sub_one hδne γ]
          field_simp

/-- The radial power map is `3`-Hölder when `‖x‖ ≤ ‖y‖`. -/
theorem radialPower_norm_sub_le_ordered {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {γ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hrs : ‖x‖ ≤ ‖y‖) :
    ‖radialPower γ x - radialPower γ y‖ ≤ 3 * ‖x - y‖ ^ γ := by
  let r : ℝ := ‖x‖
  let s : ℝ := ‖y‖
  let u : ℂ := unit x
  let v : ℂ := unit y
  let δ : ℝ := ‖x - y‖
  change ‖radialPower γ x - radialPower γ y‖ ≤ 3 * δ ^ γ
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrs' : r ≤ s := hrs
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hv_norm : ‖v‖ = 1 := norm_unit hy
  have hFx : radialPower γ x = ((r ^ γ : ℝ) : ℂ) * u := radialPower_eq_unit hx
  have hFy : radialPower γ y = ((s ^ γ : ℝ) : ℂ) * v := radialPower_eq_unit hy
  have hang : s ^ γ * ‖u - v‖ ≤ 2 * δ ^ γ := unit_angular_bound hx hy hγ hγ1 hrs
  have hrad : s - r ≤ δ := by
    have h := norm_sub_norm_le y x
    rw [norm_sub_rev y x] at h
    exact h
  have hrpow : r ^ γ ≤ s ^ γ := Real.rpow_le_rpow hr0 hrs' hγ.le
  have hradpow : s ^ γ - r ^ γ ≤ δ ^ γ :=
    (rpow_sub_le_sub_rpow hr0 hrs' hγ.le hγ1).trans
      (Real.rpow_le_rpow (sub_nonneg.mpr hrs') hrad hγ.le)
  have hdecomp : radialPower γ x - radialPower γ y =
      ((r ^ γ : ℝ) : ℂ) * (u - v) + ((r ^ γ - s ^ γ : ℝ) : ℂ) * v := by
    rw [hFx, hFy]
    push_cast
    ring
  have hfirst : ‖((r ^ γ : ℝ) : ℂ) * (u - v)‖ = r ^ γ * ‖u - v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hr0 γ)]
  have hsecond : ‖((r ^ γ - s ^ γ : ℝ) : ℂ) * v‖ = s ^ γ - r ^ γ := by
    rw [norm_mul, hv_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hrpow)]
    ring
  calc
    ‖radialPower γ x - radialPower γ y‖ =
        ‖((r ^ γ : ℝ) : ℂ) * (u - v) + ((r ^ γ - s ^ γ : ℝ) : ℂ) * v‖ := by rw [hdecomp]
    _ ≤ ‖((r ^ γ : ℝ) : ℂ) * (u - v)‖ + ‖((r ^ γ - s ^ γ : ℝ) : ℂ) * v‖ :=
      norm_add_le _ _
    _ = r ^ γ * ‖u - v‖ + (s ^ γ - r ^ γ) := by rw [hfirst, hsecond]
    _ ≤ s ^ γ * ‖u - v‖ + (s ^ γ - r ^ γ) := by
      exact add_le_add (mul_le_mul_of_nonneg_right hrpow (norm_nonneg _)) le_rfl
    _ ≤ 2 * δ ^ γ + δ ^ γ := add_le_add hang hradpow
    _ = 3 * δ ^ γ := by ring

/-- Global Euclidean `γ`-Hölder continuity of the radial power map, `0 < γ ≤ 1`. -/
theorem radialPower_norm_sub_le {x y : ℂ} {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ‖radialPower γ x - radialPower γ y‖ ≤ 3 * ‖x - y‖ ^ γ := by
  have hF0 : radialPower γ 0 = 0 := by simp [radialPower]
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne y 0 with rfl | hy
    · simp [hF0, Real.zero_rpow hγ.ne']
    · rw [hF0, zero_sub, norm_neg, norm_radialPower hγ, zero_sub, norm_neg]
      have hn := Real.rpow_nonneg (norm_nonneg y) γ
      nlinarith
  · rcases eq_or_ne y 0 with rfl | hy
    · rw [hF0, sub_zero, norm_radialPower hγ, sub_zero]
      have hn := Real.rpow_nonneg (norm_nonneg x) γ
      nlinarith
    · rcases le_total ‖x‖ ‖y‖ with hrs | hrs
      · exact radialPower_norm_sub_le_ordered hx hy hγ hγ1 hrs
      · have h := radialPower_norm_sub_le_ordered hy hx hγ hγ1 hrs
        rw [norm_sub_rev (radialPower γ y) (radialPower γ x), norm_sub_rev y x] at h
        exact h

@[simp] theorem radialCosFn_eq_mul_re (C γ : ℝ) (w : ℂ) :
    radialCosFn C γ w = C * (radialPower γ w).re := by
  simp [radialCosFn, radialPower, Complex.mul_re]
  ring

/-- Euclidean `γ`-Hölder continuity of `radialCosFn`, with an explicit constant. -/
theorem abs_radialCosFn_sub_le_euclidean {C γ : ℝ} {x y : ℂ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    |radialCosFn C γ x - radialCosFn C γ y| ≤ 3 * |C| * ‖x - y‖ ^ γ := by
  rw [radialCosFn_eq_mul_re, radialCosFn_eq_mul_re, ← mul_sub, abs_mul]
  have hre : |(radialPower γ x).re - (radialPower γ y).re| ≤
      ‖radialPower γ x - radialPower γ y‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  calc
    |C| * |(radialPower γ x).re - (radialPower γ y).re| ≤
        |C| * ‖radialPower γ x - radialPower γ y‖ :=
      mul_le_mul_of_nonneg_left hre (abs_nonneg C)
    _ ≤ |C| * (3 * ‖x - y‖ ^ γ) :=
      mul_le_mul_of_nonneg_left (radialPower_norm_sub_le hγ hγ1) (abs_nonneg C)
    _ = 3 * |C| * ‖x - y‖ ^ γ := by ring

/-- Global `γ`-Hölder continuity of `radialCosFn` for the formal cone distance. -/
theorem radialCosFn_coneDist_holder (β : ConeAngle) (C γ : ℝ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (w z : ℂ) :
    |radialCosFn C γ w - radialCosFn C γ z| ≤
      (3 * |C| * ((min 1 β.beta)⁻¹ ^ γ)) * (coneDist β.beta w z) ^ γ := by
  let m : ℝ := min 1 β.beta
  change |radialCosFn C γ w - radialCosFn C γ z| ≤
    (3 * |C| * (m⁻¹ ^ γ)) * (coneDist β.beta w z) ^ γ
  have hmpos : 0 < m := lt_min zero_lt_one β.pos
  have hd : ‖w - z‖ ≤ (coneDist β.beta w z) / m := by
    apply (le_div_iff₀ hmpos).2
    simpa [mul_comm] using (coneDist_bounds β.pos w z).1
  have hd' : ‖w - z‖ ≤ m⁻¹ * coneDist β.beta w z := by
    simpa [div_eq_mul_inv, mul_comm] using hd
  have hpow : ‖w - z‖ ^ γ ≤ (m⁻¹ * coneDist β.beta w z) ^ γ :=
    Real.rpow_le_rpow (norm_nonneg _) hd' hγ.le
  calc
    |radialCosFn C γ w - radialCosFn C γ z| ≤ 3 * |C| * ‖w - z‖ ^ γ :=
      abs_radialCosFn_sub_le_euclidean hγ hγ1
    _ ≤ 3 * |C| * (m⁻¹ * coneDist β.beta w z) ^ γ :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (3 * |C| * (m⁻¹ ^ γ)) * (coneDist β.beta w z) ^ γ := by
      rw [Real.mul_rpow (inv_nonneg.mpr hmpos.le) (coneDist_nonneg β.beta w z)]
      ring

/-- The positive counterpart of `not_holderNearVertex_radialCosFn`: for `0 < γ ≤ 1`,
`radialCosFn` is `γ`-Hölder near the vertex, with a constant independent of the radius. -/
theorem holderNearVertex_radialCosFn (β : ConeAngle) (C γ : ℝ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (ε : ℝ) :
    HolderNearVertex β γ ε (radialCosFn C γ) := by
  refine ⟨3 * |C| * ((min 1 β.beta)⁻¹ ^ γ), ?_⟩
  intro p q _hp _hq _hεp _hεq
  have h := radialCosFn_coneDist_holder β C γ hγ hγ1 p.coord q.coord
  simpa only [ConeTwo.dist_eq] using h

end ConicalKahler.RadialHolder
