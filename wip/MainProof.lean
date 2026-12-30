import ConicalKahler.Schauder.Main
import ConicalKahler.Sobolev.Corollary35
import ConicalKahler.Sobolev.Classical

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### Basic distance and norm helpers -/

theorem cone_dist_le_norm {β : κ → ConeAngle} (hβ : ∀ a, (β a).beta < 1)
    (p q : RealConeModel κ ι) :
    dist (ConeProduct.mk p : ConeProduct β ι) (ConeProduct.mk q) ≤ ‖p - q‖ := by
  have hβ1 : ∀ a, (β a).beta ≤ 1 := fun a => (hβ a).le
  have h := (ConeProduct.dist_bounds_of_le_one (β := β) hβ1 le_rfl zero_le_one (fun a => by
    have := (β a).pos; linarith) p q).2
  simpa using h

theorem norm_sq_eq_radius_mul_scaledNormSq {f : 𝔼 → ℝ} {B : Set 𝔼} {r : ℝ} (hr : r ≠ 0) :
    ∫ x in B, f x ^ 2 = r ^ d * scaledNormSq f B r := by
  rw [scaledNormSq]
  field_simp [pow_ne_zero d hr]

theorem scaledNormSq_nonneg {f : 𝔼 → ℝ} {B : Set 𝔼} {r : ℝ} (hr : 0 < r) :
    0 ≤ scaledNormSq f B r := by
  rw [scaledNormSq]
  positivity

theorem sqrt_scaledNormSq_sq {f : 𝔼 → ℝ} {B : Set 𝔼} {r : ℝ} (hr : 0 < r) :
    Real.sqrt (scaledNormSq f B r) ^ 2 = scaledNormSq f B r :=
  Real.sq_sqrt (scaledNormSq_nonneg hr)

/-- For `L = coordIso e`, a.e. equality of representatives transfers to equality on the regular part. -/
theorem eqOn_regular_of_ae_comp {e : RealConeIndex κ ι ≃ Fin d} [NeZero d]
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {U V : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι))
    (hV : ContDiffOn ℝ 2 V ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι))
    (hae : (fun x : 𝔼 => U ((coordIso e).symm x)) =ᵐ[volume.restrict Ω]
      (fun x : 𝔼 => V ((coordIso e).symm x))) :
    ∀ y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι, U y = V y := by
  set L := coordIso e
  set Ωreg : Set 𝔼 := Ω \ coneSingular e
  have hΩreg : IsOpen Ωreg := (isOpen_regularPart e hΩ)
  have hUreg : ContDiffOn ℝ 2 (fun x : 𝔼 => U (L.symm x)) Ωreg := by
    refine (hU.comp L.symm.contDiff.contDiffOn ?_)
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
      exact hx.1
    · intro a
      exact regular_of_mem_regularPart e hx a
  have hVreg : ContDiffOn ℝ 2 (fun x : 𝔼 => V (L.symm x)) Ωreg := by
    refine (hV.comp L.symm.contDiff.contDiffOn ?_)
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
      exact hx.1
    · intro a
      exact regular_of_mem_regularPart e hx a
  have hae' : (fun x : 𝔼 => U (L.symm x)) =ᵐ[volume.restrict Ωreg]
      (fun x : 𝔼 => V (L.symm x)) :=
    ae_restrict_of_ae_restrict_of_subset (fun x hx => hx.1) hae
  have heq := Measure.eqOn_open_of_ae_eq hae' hΩreg hUreg.continuousOn hVreg.continuousOn
  intro y hy
  have hx : L y ∈ Ωreg := by
    refine ⟨?_, ?_⟩
    · show L y ∈ Ω
      rw [← Set.mem_preimage]
      exact hy.1
    · rw [coneSingular_eq]
      rintro ⟨a, ha⟩
      have hya : y.cone a = 0 := by
        simpa [L] using ha
      exact hy.2 a hya
  have := heq hx
  simpa [L] using this

/-- Uniqueness of two representatives of the same pair. -/
theorem IsRep.eqOn {e : RealConeIndex κ ι ≃ Fin d} [NeZero d] {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {v : L2Pair volume Ω} {U V : RealConeModel κ ι → ℝ}
    (hU : IsRep e v U) (hV : IsRep e v V) :
    ∀ y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι, U y = V y := by
  refine eqOn_regular_of_ae_comp hΩ hU.contDiffOn hV.contDiffOn ?_
  filter_upwards [hU.ae_eq, hV.ae_eq] with x h1 h2
  rw [← h1, h2]

/-- Restriction of a representative to a smaller domain. -/
theorem IsRep.restrict {e : RealConeIndex κ ι ≃ Fin d} {Ω Ω' : Set 𝔼} (hΩ'Ω : Ω' ⊆ Ω)
    {v : L2Pair volume Ω} {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    IsRep e (L2Pair.restrict hΩ'Ω v) U where
  ae_eq := by
    filter_upwards [restrictLp_ae hΩ'Ω v.fst,
      ae_restrict_of_ae_restrict_of_subset hΩ'Ω hU.ae_eq] with x h1 h2
    change (restrictLp hΩ'Ω v.fst : 𝔼 → ℝ) x = _
    rw [h1, h2]
  contDiffOn := hU.contDiffOn.mono (fun y hy =>
    ⟨hΩ'Ω hy.1, hy.2⟩)


/-! ### Properties of `D2Op.eval` on representatives -/

theorem IsRep.contDiffAt_comp_polar {e : RealConeIndex κ ι ≃ Fin d} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {v : L2Pair volume Ω} {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U)
    {y : RealConeModel κ ι} (hy : y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι) :
    ContDiffAt ℝ 2 (fun c : PolarPoint κ ι => U c.toModel) (polarOf y) := by
  have hopen : IsOpen ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι) :=
    (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel
  have hUy : ContDiffAt ℝ 2 U y := hU.contDiffOn.contDiffAt (hopen.mem_nhds hy)
  have hUy' : ContDiffAt ℝ 2 U ((polarOf y).toModel) := by
    simpa [polarOf_toModel] using hUy
  exact hUy'.comp (polarOf y) (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffAt

theorem d2Op_eval_congr_nhds {β : κ → ConeAngle} (D : D2Op β ι)
    {U V : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (h : U =ᶠ[𝓝 y] V) :
    D.eval U y = D.eval V y := by
  unfold D2Op.eval
  refine D.apply_congr ?_
  have hcont : ContinuousAt (fun c : PolarPoint κ ι => c.toModel) (polarOf y) :=
    (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 0)).continuous.continuousAt
  have h' : (fun c : PolarPoint κ ι => U c.toModel) =ᶠ[𝓝 (polarOf y)]
      (fun c => V c.toModel) := by
    have h2 : U =ᶠ[𝓝 ((fun c : PolarPoint κ ι => c.toModel) (polarOf y))] V := by
      have hcent : ((fun c : PolarPoint κ ι => c.toModel) (polarOf y)) = y := polarOf_toModel y
      rw [hcent]; exact h
    exact h2.comp_tendsto hcont.tendsto
  exact h'

theorem d2Op_eval_add {β : κ → ConeAngle} (D : D2Op β ι) {U V : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hU : ContDiffAt ℝ 2 U y) (hV : ContDiffAt ℝ 2 V y) :
    D.eval (U + V) y = D.eval U y + D.eval V y := by
  have hp : ContDiffAt ℝ 2 (fun c : PolarPoint κ ι => U c.toModel) (polarOf y) := by
    have hUy' : ContDiffAt ℝ 2 U ((polarOf y).toModel) := by
      simpa [polarOf_toModel] using hU
    exact hUy'.comp (polarOf y) (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffAt
  have hq : ContDiffAt ℝ 2 (fun c : PolarPoint κ ι => V c.toModel) (polarOf y) := by
    have hVy' : ContDiffAt ℝ 2 V ((polarOf y).toModel) := by
      simpa [polarOf_toModel] using hV
    exact hVy'.comp (polarOf y) (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffAt
  unfold D2Op.eval
  have hfun : (fun c : PolarPoint κ ι => (U + V) c.toModel) =
      (fun c => U c.toModel) + fun c => V c.toModel := rfl
  rw [hfun]
  exact D.apply_add hp hq

theorem d2Op_eval_sub {β : κ → ConeAngle} (D : D2Op β ι) {U V : RealConeModel κ ι → ℝ}
    {y : RealConeModel κ ι} (hU : ContDiffAt ℝ 2 U y) (hV : ContDiffAt ℝ 2 V y) :
    D.eval (U - V) y = D.eval U y - D.eval V y := by
  have h := d2Op_eval_add D (U := U) (V := -V) hU hV.neg
  have hneg : D.eval (-V) y = -D.eval V y := by
    unfold D2Op.eval
    have hp : ContDiffAt ℝ 2 (fun c : PolarPoint κ ι => V c.toModel) (polarOf y) := by
      have hVy' : ContDiffAt ℝ 2 V ((polarOf y).toModel) := by
        simpa [polarOf_toModel] using hV
      exact hVy'.comp (polarOf y) (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffAt
    have hfun : (fun c : PolarPoint κ ι => (-V) c.toModel) =
        (-1 : ℝ) • (fun c => V c.toModel) := by
      funext c; simp
    rw [hfun, D.apply_const_smul hp (-1)]
    ring
  rw [sub_eq_add_neg, h, hneg]
  ring

theorem d2Op_eval_const_mul {β : κ → ConeAngle} (D : D2Op β ι) (a : ℝ)
    {U : RealConeModel κ ι → ℝ} {y : RealConeModel κ ι} (hU : ContDiffAt ℝ 2 U y) :
    D.eval (fun z => a * U z) y = a * D.eval U y := by
  unfold D2Op.eval
  have hp : ContDiffAt ℝ 2 (fun c : PolarPoint κ ι => U c.toModel) (polarOf y) := by
    have hUy' : ContDiffAt ℝ 2 U ((polarOf y).toModel) := by
      simpa [polarOf_toModel] using hU
    exact hUy'.comp (polarOf y) (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffAt
  have hfun : (fun c : PolarPoint κ ι => (fun z => a * U z) c.toModel) = a • (fun c => U c.toModel) := by
    funext c; simp [Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  exact D.apply_const_smul hp a

theorem coneLaplacian_r_sq {β : κ → ConeAngle} (a b : κ) (c : PolarPoint κ ι)
    (hc : 0 < c (.r a)) :
    coneLaplacian (β a).beta a (fun c' : PolarPoint κ ι => c' (.r b) ^ 2) c =
      if a = b then 4 else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [coneLaplacian_factor (F := fun t _ : ℝ => t ^ 2) a c (β a).beta]
    have hd1 : deriv (fun t : ℝ => t ^ 2) = fun t : ℝ => 2 * t := by
      funext t; simpa using (hasDerivAt_pow 2 t).deriv
    have hd2 : deriv (fun t : ℝ => 2 * t) = fun _ : ℝ => 2 := by
      funext t; simp
    have hθ : deriv (deriv fun t : ℝ => t ^ 2) = fun _ : ℝ => 2 := by
      rw [hd1]; exact hd2
    have hthird : deriv (deriv fun t : ℝ => (fun _ : ℝ => c (.r a) ^ 2) t) (c (.θ a)) = 0 := by
      simp
    rw [hthird, hθ, hd1]
    simp only [deriv_const_mul, deriv_id'', mul_one]
    simp only [ConeVar.r.injEq, ↓reduceIte]
    field_simp [hc.ne']
    ring
  · rw [coneLaplacian_factor_of_ne (F := fun t _ : ℝ => t ^ 2) (a := b) (c := c)
      (b := (β a).beta) (a' := a) hab]
    simp [hab]

theorem d2Op_apply_coord_r_sq_const {β : κ → ConeAngle} (D : D2Op β ι) (b : κ) :
    ∃ τ, |τ| ≤ 4 ∧ ∀ c ∈ regularPolar κ ι,
      D.apply (fun c' : PolarPoint κ ι => c' (.r b) ^ 2) c = τ := by
  classical
  cases D with
  | ss i j =>
      refine ⟨0, by norm_num, fun c hc => ?_⟩
      rw [D2Op.apply, pd_pd_coord_sq]; norm_num
  | rs a i =>
      refine ⟨0, by norm_num, fun c hc => ?_⟩
      rw [D2Op.apply, pd_pd_coord_sq]; norm_num
  | θs a i =>
      refine ⟨0, by norm_num, fun c hc => ?_⟩
      rw [D2Op.apply, pd_pd_coord_sq]; norm_num
  | rr a a' ha =>
      refine ⟨0, by norm_num, fun c hc => ?_⟩
      rw [D2Op.apply, pd_pd_coord_sq]
      split_ifs with hcon
      · simp only [ConeVar.r.injEq] at hcon
        exact absurd (hcon.2.symm.trans hcon.1) ha
      · ring
  | θθ a a' ha =>
      refine ⟨0, by norm_num, fun c hc => ?_⟩
      rw [D2Op.apply, pd_pd_coord_sq]; norm_num
  | rθ a a' ha =>
      refine ⟨0, by norm_num, fun c hc => ?_⟩
      rw [D2Op.apply, pd_pd_coord_sq]; norm_num
  | lap a =>
      refine ⟨if a = b then 4 else 0, by split_ifs <;> norm_num, fun c hc => ?_⟩
      exact coneLaplacian_r_sq a b c (hc a)
  | rrPure a ha =>
      refine ⟨if a = b then 2 else 0, by split_ifs <;> norm_num, fun c hc => ?_⟩
      rw [D2Op.apply, pd_pd_coord_sq]
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]
  | θθPure a ha =>
      refine ⟨0, by norm_num, fun c hc => ?_⟩
      rw [D2Op.apply, pd_pd_coord_sq]; norm_num
  | rθPure a ha =>
      refine ⟨0, by norm_num, fun c hc => ?_⟩
      rw [D2Op.apply, pd_pd_coord_sq]; norm_num

theorem d2Op_apply_coord_s_mul_const {β : κ → ConeAngle} (D : D2Op β ι) (i j : ι) :
    ∃ τ, |τ| ≤ 2 ∧ ∀ c : PolarPoint κ ι, D.apply (fun c' : PolarPoint κ ι => c' (.s i) * c' (.s j)) c = τ := by
  classical
  cases D with
  | ss a b =>
      refine ⟨(if i = b ∧ j = a then 1 else 0) + (if j = b ∧ i = a then 1 else 0), by split_ifs <;> norm_num, fun c => ?_⟩
      rw [D2Op.apply, pd_pd_coord_mul]
      simp only [ConeVar.s.injEq]
  | rs a i' =>
      refine ⟨0, by norm_num, fun c => ?_⟩
      rw [D2Op.apply, pd_pd_coord_mul]; norm_num
  | θs a i' =>
      refine ⟨0, by norm_num, fun c => ?_⟩
      rw [D2Op.apply, pd_pd_coord_mul]; norm_num
  | rr a a' ha =>
      refine ⟨0, by norm_num, fun c => ?_⟩
      rw [D2Op.apply, pd_pd_coord_mul]; norm_num
  | θθ a a' ha =>
      refine ⟨0, by norm_num, fun c => ?_⟩
      rw [D2Op.apply, pd_pd_coord_mul]; norm_num
  | rθ a a' ha =>
      refine ⟨0, by norm_num, fun c => ?_⟩
      rw [D2Op.apply, pd_pd_coord_mul]; norm_num
  | lap a =>
      refine ⟨0, by norm_num, fun c => ?_⟩
      rw [D2Op.apply, coneLaplacian]
      simp only [pd_pd_coord_mul, pd_coord_mul]
      norm_num
  | rrPure a ha =>
      refine ⟨0, by norm_num, fun c => ?_⟩
      rw [D2Op.apply, pd_pd_coord_mul]; norm_num
  | θθPure a ha =>
      refine ⟨0, by norm_num, fun c => ?_⟩
      rw [D2Op.apply, pd_pd_coord_mul]; norm_num
  | rθPure a ha =>
      refine ⟨0, by norm_num, fun c => ?_⟩
      rw [D2Op.apply, pd_pd_coord_mul]; norm_num

theorem contDiffAt_coord_r_sq (a : κ) (c : PolarPoint κ ι) :
    ContDiffAt ℝ 2 (fun c' : PolarPoint κ ι => c' (.r a) ^ 2) c :=
  ((contDiff_apply ℝ ℝ (ConeVar.r a)).pow 2).contDiffAt

theorem contDiffAt_coord_s_mul (i j : ι) (c : PolarPoint κ ι) :
    ContDiffAt ℝ 2 (fun c' : PolarPoint κ ι => c' (.s i) * c' (.s j)) c :=
  ((contDiff_apply ℝ ℝ (ConeVar.s i)).mul (contDiff_apply ℝ ℝ (ConeVar.s j))).contDiffAt

set_option maxHeartbeats 300000 in
theorem d2Op_apply_quadFn_const {β : κ → ConeAngle} (cc : κ → ℝ) (Q : ι → ι → ℝ)
    (D : D2Op β ι) :
    ∃ τ, |τ| ≤ 4 * ∑ a, |cc a| + 2 * ∑ i, ∑ j, |Q i j| ∧
      ∀ c ∈ regularPolar κ ι, D.apply (fun c' => quadFn cc Q c'.toModel) c = τ := by
  classical
  choose τr hτr using fun a => d2Op_apply_coord_r_sq_const (β := β) D a
  choose τs hτs using fun p : ι × ι => d2Op_apply_coord_s_mul_const (β := β) D p.1 p.2
  refine ⟨∑ a, cc a * τr a + ∑ i, ∑ j, Q i j * τs (i, j), ?_, fun c hc => ?_⟩
  · have hb1 : |∑ a, cc a * τr a| ≤ 4 * ∑ a, |cc a| := by
      calc |∑ a, cc a * τr a| ≤ ∑ a, |cc a * τr a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, 4 * |cc a| := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul]
          nlinarith [(hτr a).1, abs_nonneg (cc a), abs_nonneg (τr a)]
        _ = 4 * ∑ a, |cc a| := by rw [Finset.mul_sum]
    have hb2 : |∑ i, ∑ j, Q i j * τs (i, j)| ≤ 2 * ∑ i, ∑ j, |Q i j| := by
      calc |∑ i, ∑ j, Q i j * τs (i, j)|
          ≤ ∑ i, |∑ j, Q i j * τs (i, j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, |Q i j * τs (i, j)| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, 2 * |Q i j| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            nlinarith [(hτs (i, j)).1, abs_nonneg (Q i j), abs_nonneg (τs (i, j))]
        _ = 2 * ∑ i, ∑ j, |Q i j| := by
            calc ∑ i, ∑ j, 2 * |Q i j| = ∑ i, 2 * ∑ j, |Q i j| := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
              _ = 2 * ∑ i, ∑ j, |Q i j| := by rw [← Finset.mul_sum]
    calc |∑ a, cc a * τr a + ∑ i, ∑ j, Q i j * τs (i, j)|
        ≤ |∑ a, cc a * τr a| + |∑ i, ∑ j, Q i j * τs (i, j)| := abs_add_le _ _
      _ ≤ _ := add_le_add hb1 hb2
  rw [quadFn_toModel cc Q]
  have hcd1 : ContDiffAt ℝ 2 (fun c' : PolarPoint κ ι => ∑ a, cc a * c' (.r a) ^ 2) c :=
    ContDiffAt.sum fun a _ => contDiffAt_const.mul (contDiffAt_coord_r_sq a c)
  have hcd2 : ContDiffAt ℝ 2 (fun c' : PolarPoint κ ι => ∑ i, ∑ j, Q i j * (c' (.s i) * c' (.s j))) c :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => contDiffAt_const.mul (contDiffAt_coord_s_mul i j c)
  have happly : D.apply (fun c' : PolarPoint κ ι => ∑ a, cc a * c' (.r a) ^ 2 +
      ∑ i, ∑ j, Q i j * (c' (.s i) * c' (.s j))) c =
      D.apply ((fun c' : PolarPoint κ ι => ∑ a, cc a * c' (.r a) ^ 2) +
        fun c' => ∑ i, ∑ j, Q i j * (c' (.s i) * c' (.s j))) c := rfl
  rw [happly, D2Op.apply_add hcd1 hcd2 D]
  -- first sum
  have h1 : D.apply (fun c' : PolarPoint κ ι => ∑ a, cc a * c' (.r a) ^ 2) c =
      ∑ a, cc a * τr a := by
    have := D2Op.apply_sum D Finset.univ (U := fun a (c' : PolarPoint κ ι) => cc a * c' (.r a) ^ 2)
      (fun a _ => contDiffAt_const.mul (contDiffAt_coord_r_sq a c))
    rw [this]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hfun : (fun c' : PolarPoint κ ι => cc a * c' (.r a) ^ 2) =
        cc a • (fun c' : PolarPoint κ ι => c' (.r a) ^ 2) := by
      funext c'; simp
    rw [hfun, D2Op.apply_const_smul (contDiffAt_coord_r_sq a c) (cc a) D]
    rw [(hτr a).2 c hc]
  -- second double sum
  have h2 : D.apply (fun c' : PolarPoint κ ι => ∑ i, ∑ j, Q i j * (c' (.s i) * c' (.s j))) c =
      ∑ i, ∑ j, Q i j * τs (i, j) := by
    have hin : ∀ i, ContDiffAt ℝ 2
        (fun c' : PolarPoint κ ι => ∑ j, Q i j * (c' (.s i) * c' (.s j))) c := fun i =>
      ContDiffAt.sum fun j _ => contDiffAt_const.mul (contDiffAt_coord_s_mul i j c)
    have := D2Op.apply_sum D Finset.univ
      (U := fun i (c' : PolarPoint κ ι) => ∑ j, Q i j * (c' (.s i) * c' (.s j))) (fun i _ => hin i)
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := D2Op.apply_sum D Finset.univ
      (U := fun j (c' : PolarPoint κ ι) => Q i j * (c' (.s i) * c' (.s j)))
      (fun j _ => contDiffAt_const.mul (contDiffAt_coord_s_mul i j c))
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfun : (fun c' : PolarPoint κ ι => Q i j * (c' (.s i) * c' (.s j))) =
        Q i j • (fun c' : PolarPoint κ ι => c' (.s i) * c' (.s j)) := by
      funext c'; simp
    rw [hfun, D2Op.apply_const_smul (contDiffAt_coord_s_mul i j c) (Q i j) D]
    rw [(hτs (i, j)).2]
  rw [h1, h2]


/-- A normalized quadratic with `paperLaplacian = 1`. -/
theorem exists_quadFn_laplacian_one {d : ℕ} (hd : 2 ≤ d) (β : κ → ConeAngle)
    (e : RealConeIndex κ ι ≃ Fin d) :
    ∃ (cc : κ → ℝ) (Q : ι → ι → ℝ),
      ∀ c ∈ regularPolar κ ι, paperLaplacian β (fun c' => quadFn cc Q c'.toModel) c = 1 := by
  classical
  by_cases hκ : Nonempty κ
  · obtain ⟨a⟩ := hκ
    refine ⟨Pi.single a (1 / 4), fun _ _ => 0, fun c hc => ?_⟩
    rw [paperLaplacian_quadFn β _ _ hc]
    have hsum : ∑ b : κ, (Pi.single a (1 / 4) : κ → ℝ) b = 1 / 4 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro ha; simp at ha
    simp only [hsum, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ]
    norm_num
  · haveI : IsEmpty κ := not_nonempty_iff.mp hκ
    have hcard : Fintype.card (RealConeIndex κ ι) = d := by
      rw [← Fintype.card_fin d]
      exact Fintype.card_congr e
    have hcardι : Fintype.card ι = d := by
      simpa [RealConeIndex] using hcard
    haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i⟩ := this
    let Q : ι → ι → ℝ := fun i' j' => if i' = i ∧ j' = i then (1 / 2 : ℝ) else 0
    refine ⟨fun _ => 0, Q, fun c hc => ?_⟩
    rw [paperLaplacian_quadFn β _ _ hc]
    have hsum : ∑ j : ι, Q j j = 1 / 2 := by
      have hQ : ∀ j, Q j j = if j = i then (1 / 2 : ℝ) else 0 := by
        intro j; simp only [Q, and_self]
      simp_rw [hQ]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; simp at hi
    simp only [Finset.sum_const_zero, zero_add, hsum]
    norm_num

theorem polarOf_mem_regularPolar {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    polarOf y ∈ regularPolar κ ι := fun a => polarOf_r_pos hy a


/-! ### `L²` elements from continuous functions on balls -/

theorem memLp_of_continuous_ball {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {g : 𝔼 → E}
    (hg : Continuous g) (c : 𝔼) (R : ℝ) : MemLp g 2 (volume.restrict (Metric.ball c R)) := by
  have hcomp : IsCompact (Metric.closedBall c R) := isCompact_closedBall c R
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hg.continuousOn.mono (Set.subset_univ _))
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball c R)) := by
    have : volume (Metric.ball c R) ≠ ⊤ := measure_ball_lt_top.ne
    exact MeasureTheory.isFiniteMeasure_restrict.mpr this
  refine MemLp.of_bound hg.measurable.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

theorem contDiff_gradient_continuous {g : 𝔼 → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (gradient g) := by
  have hfd : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  unfold gradient
  exact (InnerProductSpace.toDual ℝ 𝔼).symm.continuous.comp hfd

/-- The weak solution associated to the quadratic `quadFn cc Q` on the ball of radius 2. -/
theorem quadFn_weakSolution [NeZero d] {β : κ → ConeAngle}
    (e : RealConeIndex κ ι ≃ Fin d) (cc : κ → ℝ) (Q : ι → ι → ℝ)
    (hlap : ∀ c ∈ regularPolar κ ι, paperLaplacian β (fun c' => quadFn cc Q c'.toModel) c = 1) :
    ∃ (p : L2Pair volume (Metric.ball (0 : 𝔼) 2))
      (r : Lp ℝ 2 (volume.restrict (Metric.ball (0 : 𝔼) 2))),
      (coneCoeff β e).IsWeakSolution r p ∧
      (r : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : 𝔼) 2)] (fun _ => -1) ∧
      IsRep e p (quadFn cc Q) := by
  set L := coordIso e
  set qE : 𝔼 → ℝ := fun x => quadFn cc Q (L.symm x)
  have hq_cont : Continuous qE :=
    (contDiff_quadFn (n := 1) cc Q).continuous.comp L.symm.continuous
  have hq_mem : MemLp qE 2 (volume.restrict (Metric.ball (0 : 𝔼) 2)) :=
    memLp_of_continuous_ball hq_cont 0 2
  have hqg_cont : Continuous (gradient qE) := by
    have hdiff : ContDiff ℝ 1 qE := (contDiff_quadFn (n := 1) cc Q).comp L.symm.contDiff
    exact contDiff_gradient_continuous hdiff
  have hqg_mem : MemLp (gradient qE) 2 (volume.restrict (Metric.ball (0 : 𝔼) 2)) :=
    memLp_of_continuous_ball hqg_cont 0 2
  have hneg_mem : MemLp (fun _ : 𝔼 => (-1 : ℝ)) 2 (volume.restrict (Metric.ball (0 : 𝔼) 2)) :=
    memLp_of_continuous_ball continuous_const 0 2
  have hΔ : ∀ c : PolarPoint κ ι, (∀ a, 0 < c (.r a)) →
      L c.toModel ∈ Metric.ball (0 : 𝔼) 2 →
      -paperLaplacian β (fun c' => qE (L c'.toModel)) c = (-1 : ℝ) := by
    intro c hc _
    have hc' : c ∈ regularPolar κ ι := hc
    have hfun : (fun c' : PolarPoint κ ι => qE (L c'.toModel)) =
        fun c' => quadFn cc Q c'.toModel := by
      funext c'; simp [qE, L]
    rw [hfun, hlap c hc']
  have hweak := cone_isWeakSolution_of_classical β e Metric.isOpen_ball
    (u := qE) (f := fun _ : 𝔼 => (-1 : ℝ))
    (by
      have hdiff : ContDiff ℝ 2 qE := (contDiff_quadFn (n := 2) cc Q).comp L.symm.contDiff
      exact hdiff.contDiffOn)
    hq_mem hqg_mem hneg_mem hΔ
  refine ⟨classicalPair hq_mem hqg_mem, hneg_mem.toLp (fun _ : 𝔼 => (-1 : ℝ)), hweak, ?_, ?_⟩
  · exact hneg_mem.coeFn_toLp
  · refine ⟨?_, ?_⟩
    · exact hq_mem.coeFn_toLp
    · -- ContDiffOn of quadFn cc Q on L^{-1}(ball 0 2) ∩ regularModel
      have hdiff : ContDiff ℝ 2 (quadFn cc Q) := contDiff_quadFn (n := 2) cc Q
      exact hdiff.contDiffOn


/-! ### Radial projection and cone-ball Euclidean bounds -/

/-- The vector of cone radii and Euclidean coordinates of a point. -/
def radialLengths (y : RealConeModel κ ι) : EuclideanSpace ℝ (κ ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim (fun a => ‖y.cone a‖) y.eucl)

theorem norm_radialLengths (y : RealConeModel κ ι) : ‖radialLengths y‖ = ‖y‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp only [radialLengths, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, norm_norm,
    Real.norm_eq_abs, sq_abs]
  exact (norm_sq_eq y).symm

theorem norm_radialLengths_sub_le {β : κ → ConeAngle} (x y : RealConeModel κ ι) :
    ‖radialLengths y - radialLengths x‖ ≤ dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) dist_nonneg two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ConeProduct.dist_mk, Real.sq_sqrt (by positivity)]
  simp only [radialLengths, WithLp.ofLp_sub, WithLp.ofLp_toLp, PiLp.sub_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, norm_norm, Real.norm_eq_abs]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun a _ => ?_
    have h1 : |‖y.cone a‖ - ‖x.cone a‖| ≤ dist (ConeTwo.mk (y.cone a) : ConeTwo (β a))
        (ConeTwo.mk (x.cone a)) := by
      have hx1 : dist (ConeTwo.mk (x.cone a) : ConeTwo (β a)) ConeTwo.vertex = ‖x.cone a‖ := by
        simpa using ConeTwo.dist_vertex (ConeTwo.mk (x.cone a) : ConeTwo (β a))
      have hy1 : dist (ConeTwo.mk (y.cone a) : ConeTwo (β a)) ConeTwo.vertex = ‖y.cone a‖ := by
        simpa using ConeTwo.dist_vertex (ConeTwo.mk (y.cone a) : ConeTwo (β a))
      have hd1 : ‖x.cone a‖ - ‖y.cone a‖ ≤ dist (ConeTwo.mk (y.cone a) : ConeTwo (β a))
          (ConeTwo.mk (x.cone a)) := by
        have htri := dist_triangle (ConeTwo.mk (x.cone a) : ConeTwo (β a))
          (ConeTwo.mk (y.cone a)) ConeTwo.vertex
        rw [hx1, hy1] at htri
        rw [dist_comm]
        linarith
      have hd2 : ‖y.cone a‖ - ‖x.cone a‖ ≤ dist (ConeTwo.mk (y.cone a) : ConeTwo (β a))
          (ConeTwo.mk (x.cone a)) := by
        have htri := dist_triangle (ConeTwo.mk (y.cone a) : ConeTwo (β a))
          (ConeTwo.mk (x.cone a)) ConeTwo.vertex
        rw [hx1, hy1] at htri
        linarith
      exact abs_sub_le_iff.mpr ⟨hd2, hd1⟩
    have h2 : dist (ConeTwo.mk (x.cone a) : ConeTwo (β a)) (ConeTwo.mk (y.cone a)) =
        coneDist (β a).beta (x.cone a) (y.cone a) := rfl
    calc |‖y.cone a‖ - ‖x.cone a‖| ^ 2
        ≤ dist (ConeTwo.mk (y.cone a) : ConeTwo (β a)) (ConeTwo.mk (x.cone a)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = coneDist (β a).beta (x.cone a) (y.cone a) ^ 2 := by rw [dist_comm, h2]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [sq_abs]
    exact le_of_eq (by ring)

theorem cone_ball_norm_le {β : κ → ConeAngle} {x : RealConeModel κ ι} (hx : ‖x‖ < 1)
    {ρ : ℝ} (hρ : ρ ≤ 1 / 2) {y : RealConeModel κ ι}
    (hy : dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk x) < ρ) :
    ‖y‖ < 3 / 2 := by
  have h1 : ‖radialLengths y - radialLengths x‖ ≤ dist (ConeProduct.mk x : ConeProduct β ι)
      (ConeProduct.mk y) := norm_radialLengths_sub_le x y
  have h2 : dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < ρ := by
    rwa [dist_comm]
  have h3 : ‖radialLengths y‖ ≤ ‖radialLengths x‖ + ‖radialLengths y - radialLengths x‖ := by
    have := norm_add_le (radialLengths x) (radialLengths y - radialLengths x)
    rwa [add_sub_cancel] at this
  rw [norm_radialLengths, norm_radialLengths] at h3
  linarith


theorem IsRep.sub_smul {e : RealConeIndex κ ι ≃ Fin d} {Ω : Set 𝔼}
    {v w : L2Pair volume Ω} {U V : RealConeModel κ ι → ℝ}
    (hU : IsRep e v U) (hV : IsRep e w V) (a : ℝ) :
    IsRep e (v - a • w) (fun y => U y - a * V y) where
  ae_eq := by
    filter_upwards [hU.ae_eq, hV.ae_eq, Lp.coeFn_sub v.fst (a • w.fst),
      Lp.coeFn_smul a w.fst] with x h1 h2 h3 h4
    rw [WithLp.sub_fst, WithLp.smul_fst, h3, Pi.sub_apply, h1, h4, Pi.smul_apply,
      smul_eq_mul, h2]
  contDiffOn := by
    have hVa : ContDiffOn ℝ 2 (fun y => a * V y) ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι) :=
      hV.contDiffOn.const_smul a
    exact hU.contDiffOn.sub hVa

theorem IsRep.eval_sub_smul {e : RealConeIndex κ ι ≃ Fin d} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {v w : L2Pair volume Ω} {U V : RealConeModel κ ι → ℝ}
    (hU : IsRep e v U) (hV : IsRep e w V) (a : ℝ) {y : RealConeModel κ ι}
    (hy : y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι) (D : D2Op β ι) :
    D.eval (fun z => U z - a * V z) y = D.eval U y - a * D.eval V y := by
  have hopen : IsOpen ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι) :=
    (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel
  have hUy : ContDiffAt ℝ 2 U y := hU.contDiffOn.contDiffAt (hopen.mem_nhds hy)
  have hVy : ContDiffAt ℝ 2 V y := hV.contDiffOn.contDiffAt (hopen.mem_nhds hy)
  have haVy : ContDiffAt ℝ 2 (fun z => a * V z) y := by
    have h := hVy.const_smul a
    simpa [Pi.smul_apply, smul_eq_mul] using h
  have hsub := d2Op_eval_sub D hUy haVy
  have hmul := d2Op_eval_const_mul D a hVy
  change D.eval (U - fun z => a * V z) y = D.eval U y - a * D.eval V y
  exact hsub.trans (by rw [hmul])


theorem d2Op_eval_quadFn_bound {β : κ → ConeAngle} (cc : κ → ℝ) (Q : ι → ι → ℝ)
    (D : D2Op β ι) :
    ∃ τq, |τq| ≤ 4 * ∑ a, |cc a| + 2 * ∑ i, ∑ j, |Q i j| ∧
      ∀ y ∈ regularModel κ ι, D.eval (quadFn cc Q) y = τq := by
  obtain ⟨τ, hbound, hτ⟩ := d2Op_apply_quadFn_const (β := β) cc Q D
  refine ⟨τ, hbound, fun y hy => ?_⟩
  unfold D2Op.eval
  exact hτ (polarOf y) (polarOf_mem_regularPolar hy)

theorem volume_ball_model [NeZero d] (e : RealConeIndex κ ι ≃ Fin d)
    (x : RealConeModel κ ι) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) =
      ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : RealConeModel κ ι) 1) := by
  haveI : Nonempty (RealConeIndex κ ι) := by
    have hc : Fintype.card (RealConeIndex κ ι) = d := by
      rw [← Fintype.card_fin d]; exact Fintype.card_congr e
    exact Fintype.card_pos_iff.mp (by rw [hc]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  haveI : Nontrivial (RealConeModel κ ι) := inferInstance
  rw [Measure.addHaar_ball volume x hr]
  have hfin : Module.finrank ℝ (RealConeModel κ ι) = d := by
    rw [finrank_euclideanSpace, Fintype.card_congr e, Fintype.card_fin]
  rw [hfin]

end ConicalKahler.Sobolev
