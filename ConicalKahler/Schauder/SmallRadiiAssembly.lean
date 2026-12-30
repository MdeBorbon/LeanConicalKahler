module

public import ConicalKahler.Schauder.Telescope
public import ConicalKahler.Schauder.Glue
public import ConicalKahler.Schauder.EvalContinuous
public import ConicalKahler.Schauder.Regularity
public import ConicalKahler.Schauder.HarmonicHolder
public import ConicalKahler.Sobolev.Corollary35
public import ConicalKahler.Sobolev.Classical
public import ConicalKahler.Sobolev.ConeApprox
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import ConicalKahler.Schauder.HessianBound

/- Assembly helpers adapted from .ultramath/smyahvgtk/m8; namespaced and prefixed for m9. -/
@[expose] public section


/- ===== adapted QuadHelpers (open namespace balance 1) ===== -/



noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Classical

namespace ConicalKahler.Sobolev.M9Assembly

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
    (hy : y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι) {β : κ → ConeAngle} (D : D2Op β ι) :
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

end ConicalKahler.Sobolev.M9Assembly

namespace ConicalKahler.Sobolev.M9Assembly
open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal
open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

section BasicMeasure

theorem model_preimage_ball_coordIso (e : RealConeIndex κ ι ≃ Fin d) (p : RealConeModel κ ι) (R : ℝ) :
    (coordIso e) ⁻¹' Metric.ball (coordIso e p) R = Metric.ball p R := by
  ext y
  simp only [Set.mem_preimage, Metric.mem_ball]
  rw [← (coordIso e).dist_map y p]

theorem model_image_ball_coordIso (e : RealConeIndex κ ι ≃ Fin d) (p : RealConeModel κ ι) (R : ℝ) :
    (coordIso e) '' Metric.ball p R = Metric.ball (coordIso e p) R :=
  (coordIso e).image_ball p R

theorem volume_ball_model_real [NeZero d] (e : RealConeIndex κ ι ≃ Fin d)
    (x : RealConeModel κ ι) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball x r)).toReal =
      r ^ d * (volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal := by
  haveI : Nonempty (RealConeIndex κ ι) := by
    have hc : Fintype.card (RealConeIndex κ ι) = d := by
      rw [← Fintype.card_fin d]; exact Fintype.card_congr e
    exact Fintype.card_pos_iff.mp (by rw [hc]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  haveI : Nontrivial (RealConeModel κ ι) := inferInstance
  have h := Measure.addHaar_ball volume x hr.le
  have hfin : Module.finrank ℝ (RealConeModel κ ι) = d := by
    rw [finrank_euclideanSpace, Fintype.card_congr e, Fintype.card_fin]
  rw [hfin] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]

theorem coneBall_subset_model_ball {β : κ → ConeAngle} (x : RealConeModel κ ι) (ρ : ℝ) :
    (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) ⊆
      Metric.ball x (ρ / ConeProduct.lowerConst β) := by
  have hupper : 0 < ConeProduct.upperConst β :=
    zero_lt_one.trans_le (ConeProduct.one_le_upperConst β)
  exact (ConeProduct.ball_subset (ConeProduct.lowerConst_pos β) hupper
    ConeProduct.dist_bounds_uniform x ρ).2

theorem eucl_ball_subset_coneBall {β : κ → ConeAngle} (x : RealConeModel κ ι) (ρ : ℝ) :
    Metric.ball x (ρ / ConeProduct.upperConst β) ⊆
      (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) := by
  have hupper : 0 < ConeProduct.upperConst β :=
    zero_lt_one.trans_le (ConeProduct.one_le_upperConst β)
  exact (ConeProduct.ball_subset (ConeProduct.lowerConst_pos β) hupper
    ConeProduct.dist_bounds_uniform x ρ).1

theorem volume_coneBall_real_le [NeZero d] (e : RealConeIndex κ ι ≃ Fin d)
    (β : κ → ConeAngle) (x : RealConeModel κ ι) {ρ : ℝ} (hρ : 0 < ρ) :
    (volume (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ)).toReal ≤
      (ρ / ConeProduct.lowerConst β) ^ d *
        (volume (Metric.ball (0 : RealConeModel κ ι) 1)).toReal := by
  set L := ConeProduct.lowerConst β
  have hL : 0 < L := ConeProduct.lowerConst_pos β
  have hsub := coneBall_subset_model_ball (β := β) x ρ
  have hfin : volume (Metric.ball x (ρ / L)) ≠ ⊤ := measure_ball_lt_top.ne
  have hle : volume (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) ≤
      volume (Metric.ball x (ρ / L)) := measure_mono hsub
  have hle' := ENNReal.toReal_mono hfin hle
  rw [volume_ball_model_real e x (div_pos hρ hL)] at hle'
  exact hle'

theorem m9_ae_mem_regularModel [NeZero d] (e : RealConeIndex κ ι ≃ Fin d) :
    ∀ᵐ y ∂(volume : Measure (RealConeModel κ ι)), y ∈ regularModel κ ι := by
  have h := (coordIso e).measurePreserving.quasiMeasurePreserving.ae (ae_notMem_coneSingular e)
  filter_upwards [h] with y hy
  have hy' : (coordIso e).symm (coordIso e y) ∈ regularModel κ ι :=
    IsClassicalHarmonic.coordIso_symm_mem_regularModel e hy
  simpa using hy'

theorem m9_measurable_polarOf : Measurable (polarOf (κ := κ) (ι := ι)) := by
  refine Measurable.of_eval fun v => ?_
  cases v with
  | r a =>
      change Measurable fun y : RealConeModel κ ι => ‖y.cone a‖
      exact (continuous_norm.comp (RealConeModel.continuous_cone a)).measurable
  | θ a =>
      change Measurable fun y : RealConeModel κ ι => Complex.arg (y.cone a)
      exact Measurable.carg (RealConeModel.continuous_cone a).measurable
  | s i =>
      change Measurable fun y : RealConeModel κ ι => y.eucl i
      exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i : RealConeIndex κ ι)).continuous.measurable

end BasicMeasure

end ConicalKahler.Sobolev.M9Assembly

namespace ConicalKahler.Sobolev.M9Assembly
open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal
open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin d)

section D2Continuity

theorem continuousOn_pd {O : Set (PolarPoint κ ι)} (hO : IsOpen O)
    {V : PolarPoint κ ι → ℝ} (hV : ContDiffOn ℝ 2 V O) (k : ConeVar κ ι) :
    ContinuousOn (fun c => pd k V c) O := by
  have hV1 : ContDiffOn ℝ 1 (fderiv ℝ V) O := by
    have := hV.fderiv_of_isOpen hO (m := 1) (n := 2) (by norm_num)
    simpa using this
  have hcont : ContinuousOn (fun c => fderiv ℝ V c (Pi.single k 1)) O :=
    hV1.continuousOn.clm_apply continuousOn_const
  refine hcont.congr ?_
  intro c hc
  have hcV : ContDiffAt ℝ 2 V c := hV.contDiffAt (hO.mem_nhds hc)
  exact pd_eq_fderiv (hcV.differentiableAt (by norm_num)) k

theorem continuousOn_pd_pd {O : Set (PolarPoint κ ι)} (hO : IsOpen O)
    {V : PolarPoint κ ι → ℝ} (hV : ContDiffOn ℝ 2 V O) (k l : ConeVar κ ι) :
    ContinuousOn (fun c => pd k (pd l V) c) O := by
  have hV1 : ContDiffOn ℝ 1 (fderiv ℝ V) O := by
    have := hV.fderiv_of_isOpen hO (m := 1) (n := 2) (by norm_num)
    simpa using this
  have hV2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ V)) O := by
    have := hV1.fderiv_of_isOpen hO (m := 0) (n := 1) (by norm_num)
    simpa using this
  have hcont : ContinuousOn (fun c => fderiv ℝ (fderiv ℝ V) c (Pi.single k 1) (Pi.single l 1)) O := by
    have hf : ContinuousOn (fun c => fderiv ℝ (fderiv ℝ V) c) O := hV2.continuousOn
    have h1 : ContinuousOn (fun c => fderiv ℝ (fderiv ℝ V) c (Pi.single k 1)) O :=
      hf.clm_apply continuousOn_const
    exact h1.clm_apply continuousOn_const
  refine hcont.congr ?_
  intro c hc
  have hcV : ContDiffAt ℝ 2 V c := hV.contDiffAt (hO.mem_nhds hc)
  exact pd_pd_eq_fderiv hcV k l

theorem continuousOn_inv_coord_r {O : Set (PolarPoint κ ι)} (hOreg : O ⊆ regularPolar κ ι)
    (a : κ) : ContinuousOn (fun c : PolarPoint κ ι => (c (ConeVar.r a))⁻¹) O := by
  have hc : ContinuousOn (fun c : PolarPoint κ ι => c (.r a)) O :=
    (continuous_apply (ConeVar.r a)).continuousOn
  exact hc.inv₀ (fun c hc => ne_of_gt (hOreg hc a))

theorem continuousOn_D2Op_apply {β : κ → ConeAngle} {O : Set (PolarPoint κ ι)}
    (hO : IsOpen O) (hOreg : O ⊆ regularPolar κ ι)
    {V : PolarPoint κ ι → ℝ} (hV : ContDiffOn ℝ 2 V O) (D : D2Op β ι) :
    ContinuousOn (fun c => D.apply V c) O := by
  cases D with
  | ss i j =>
      simpa [D2Op.apply] using continuousOn_pd_pd hO hV (ConeVar.s i) (ConeVar.s j)
  | rs a i =>
      simpa [D2Op.apply] using continuousOn_pd_pd hO hV (ConeVar.r a) (ConeVar.s i)
  | θs a i =>
      simp only [D2Op.apply]
      exact (continuousOn_inv_coord_r hOreg a).mul
        (continuousOn_pd_pd hO hV (ConeVar.θ a) (ConeVar.s i))
  | rr a b hab =>
      simpa [D2Op.apply] using continuousOn_pd_pd hO hV (ConeVar.r a) (ConeVar.r b)
  | θθ a b hab =>
      simp only [D2Op.apply]
      have hcoef : ContinuousOn (fun c : PolarPoint κ ι => (c (.r a) * c (.r b))⁻¹) O := by
        have hr : ContinuousOn (fun c : PolarPoint κ ι => c (.r a) * c (.r b)) O :=
          ((continuous_apply (ConeVar.r a)).continuousOn).mul ((continuous_apply (ConeVar.r b)).continuousOn)
        exact hr.inv₀ (fun c hc => mul_ne_zero (ne_of_gt (hOreg hc a)) (ne_of_gt (hOreg hc b)))
      exact hcoef.mul (continuousOn_pd_pd hO hV (ConeVar.θ a) (ConeVar.θ b))
  | rθ a b hab =>
      simp only [D2Op.apply]
      exact (continuousOn_inv_coord_r hOreg b).mul
        (continuousOn_pd_pd hO hV (ConeVar.r a) (ConeVar.θ b))
  | lap a =>
      simp only [D2Op.apply, coneLaplacian]
      have h1 : ContinuousOn (fun c : PolarPoint κ ι => pd (.r a) (pd (.r a) V) c) O :=
        continuousOn_pd_pd hO hV (ConeVar.r a) (ConeVar.r a)
      have h2 : ContinuousOn (fun c : PolarPoint κ ι => (c (ConeVar.r a))⁻¹ * pd (.r a) V c) O :=
        (continuousOn_inv_coord_r hOreg a).mul (continuousOn_pd hO hV (ConeVar.r a))
      have h3 : ContinuousOn (fun c : PolarPoint κ ι =>
          ((β a).beta * c (.r a))⁻¹ ^ 2 * pd (.θ a) (pd (.θ a) V) c) O := by
        have hr : ContinuousOn (fun c : PolarPoint κ ι => ((β a).beta * c (.r a))⁻¹) O := by
          have hmul : ContinuousOn (fun c : PolarPoint κ ι => (β a).beta * c (.r a)) O :=
            continuousOn_const.mul ((continuous_apply (ConeVar.r a)).continuousOn)
          exact hmul.inv₀ (fun c hc => mul_ne_zero (β a).pos.ne' (ne_of_gt (hOreg hc a)))
        have hp := hr.pow 2
        exact hp.mul (continuousOn_pd_pd hO hV (ConeVar.θ a) (ConeVar.θ a))
      exact (h1.add h2).add h3
  | rrPure a ha =>
      simpa [D2Op.apply] using continuousOn_pd_pd hO hV (ConeVar.r a) (ConeVar.r a)
  | θθPure a ha =>
      simp only [D2Op.apply]
      have hr : ContinuousOn (fun c : PolarPoint κ ι => (c (ConeVar.r a))⁻¹) O :=
        continuousOn_inv_coord_r hOreg a
      exact (hr.pow 2).mul (continuousOn_pd_pd hO hV (ConeVar.θ a) (ConeVar.θ a))
  | rθPure a ha =>
      simp only [D2Op.apply]
      exact (continuousOn_inv_coord_r hOreg a).mul
        (continuousOn_pd_pd hO hV (.r a) (.θ a))

end D2Continuity

section D2Measurability

theorem measurable_ite_continuousOn {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {O : Set α} (hO : IsOpen O) {g : α → ℝ} (hg : ContinuousOn g O) :
    Measurable (fun x => if x ∈ O then g x else (0 : ℝ)) := by
  classical
  apply measurable_of_Iio
  intro a
  change MeasurableSet {x : α | (if x ∈ O then g x else (0 : ℝ)) < a}
  by_cases ha : (0 : ℝ) < a
  · have hset : {x | (if x ∈ O then g x else (0 : ℝ)) < a} =
        Oᶜ ∪ {x | x ∈ O ∧ g x < a} := by
      ext x
      by_cases hx : x ∈ O
      · simp [hx]
      · simp [hx, ha]
    rw [hset]
    exact hO.measurableSet.compl.union
      (hg.isOpen_inter_preimage hO isOpen_Iio).measurableSet
  · have hset : {x | (if x ∈ O then g x else (0 : ℝ)) < a} =
        {x | x ∈ O ∧ g x < a} := by
      ext x
      by_cases hx : x ∈ O <;> simp [hx, ha]
    rw [hset]
    exact (hg.isOpen_inter_preimage hO isOpen_Iio).measurableSet

theorem aemeasurable_D2Op_eval [NeZero d] {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {U : RealConeModel κ ι → ℝ}
    (hU : ContDiffOn ℝ 2 U ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι)) (D : D2Op β ι) :
    AEMeasurable (fun y : RealConeModel κ ι => D.eval U y)
      (volume.restrict ((coordIso e) ⁻¹' Ω)) := by
  let O : Set (RealConeModel κ ι) := (coordIso e) ⁻¹' Ω ∩ regularModel κ ι
  let S : Set (PolarPoint κ ι) := {c | c ∈ regularPolar κ ι ∧ c.toModel ∈ O}
  have hO : IsOpen O := (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel
  have hS_open : IsOpen S := by
    have hcont_toModel : Continuous (PolarPoint.toModel (κ := κ) (ι := ι)) :=
      (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 0)).continuous
    exact isOpen_regularPolar.inter (hO.preimage hcont_toModel)
  have hSreg : S ⊆ regularPolar κ ι := fun c hc => hc.1
  let V : PolarPoint κ ι → ℝ := fun c => U c.toModel
  have hV : ContDiffOn ℝ 2 V S := by
    refine hU.comp ?_ ?_
    · exact (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 2)).contDiffOn
    · intro c hc
      exact hc.2
  have hcont : ContinuousOn (fun c => D.apply V c) S :=
    continuousOn_D2Op_apply hS_open hSreg hV D
  have hmeas_g : Measurable (fun c : PolarPoint κ ι =>
      if c ∈ S then D.apply V c else (0 : ℝ)) := by
    convert measurable_ite_continuousOn hS_open hcont using 1
    funext c
    by_cases h : c ∈ S <;> simp [h]
  have hmeas_comp : Measurable (fun y : RealConeModel κ ι =>
      (fun c : PolarPoint κ ι => if c ∈ S then D.apply V c else (0 : ℝ)) (polarOf y)) :=
    hmeas_g.comp m9_measurable_polarOf
  have hae : (fun y : RealConeModel κ ι => D.eval U y) =ᵐ[volume.restrict ((coordIso e) ⁻¹' Ω)]
      (fun y : RealConeModel κ ι =>
        (fun c : PolarPoint κ ι => if c ∈ S then D.apply V c else (0 : ℝ)) (polarOf y)) := by
    filter_upwards [ae_restrict_of_ae (m9_ae_mem_regularModel e),
      ae_restrict_mem (hΩ.preimage (coordIso e).continuous).measurableSet] with y hyreg hyΩ
    have hpreg : polarOf y ∈ regularPolar κ ι := polarOf_mem_regularPolar hyreg
    have hto : (polarOf y).toModel = y := polarOf_toModel y
    have hS : polarOf y ∈ S := ⟨hpreg, by show (polarOf y).toModel ∈ O; simp [O, hto, hyΩ, hyreg]⟩
    simp only [hS, if_pos]
    rfl
  exact hmeas_comp.aemeasurable.congr hae.symm

end D2Measurability

section NormAndIntegralUtils

theorem sqrt_scaledNormSq_eq_of_Lp [NeZero d] {B : Set 𝔼} {R : ℝ} (hR : 0 < R)
    (f : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq (f : 𝔼 → ℝ) B R) = √((R ^ d)⁻¹) * ‖f‖ := by
  have h1 : scaledNormSq (f : 𝔼 → ℝ) B R = (R ^ d)⁻¹ * ‖f‖ ^ 2 := by
    rw [scaledNormSq, norm_sq_eq_integral_real]
  rw [h1]
  have ha : 0 ≤ (R ^ d)⁻¹ := by positivity
  rw [Real.sqrt_mul ha, Real.sqrt_sq (norm_nonneg f)]

theorem sqrt_scaledNormSq_nonneg {f : 𝔼 → ℝ} {B : Set 𝔼} {R : ℝ} :
    0 ≤ √(scaledNormSq f B R) := Real.sqrt_nonneg _

theorem sqrt_scaledNormSq_sub_le_Lp [NeZero d] {B : Set 𝔼} {R : ℝ} (hR : 0 < R)
    (f g : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq ((f - g : Lp ℝ 2 (volume.restrict B)) : 𝔼 → ℝ) B R) ≤
      √(scaledNormSq (f : 𝔼 → ℝ) B R) + √(scaledNormSq (g : 𝔼 → ℝ) B R) := by
  rw [sqrt_scaledNormSq_eq_of_Lp hR, sqrt_scaledNormSq_eq_of_Lp hR, sqrt_scaledNormSq_eq_of_Lp hR]
  have ha : 0 ≤ √((R ^ d)⁻¹) := Real.sqrt_nonneg _
  calc √((R ^ d)⁻¹) * ‖f - g‖
      ≤ √((R ^ d)⁻¹) * (‖f‖ + ‖g‖) := mul_le_mul_of_nonneg_left (norm_sub_le f g) ha
    _ = √((R ^ d)⁻¹) * ‖f‖ + √((R ^ d)⁻¹) * ‖g‖ := by ring

theorem sqrt_scaledNormSq_smul_Lp [NeZero d] {B : Set 𝔼} {R : ℝ} (hR : 0 < R)
    (c : ℝ) (f : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq ((c • f : Lp ℝ 2 (volume.restrict B)) : 𝔼 → ℝ) B R) =
      |c| * √(scaledNormSq (f : 𝔼 → ℝ) B R) := by
  rw [sqrt_scaledNormSq_eq_of_Lp hR, sqrt_scaledNormSq_eq_of_Lp hR, norm_smul, Real.norm_eq_abs]
  ring

theorem sqrt_scaledNormSq_restrict_same_le [NeZero d] {B Cset : Set 𝔼} {R : ℝ}
    (hsub : Cset ⊆ B) (hR : 0 < R) (f : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq ((restrictLp hsub f : Lp ℝ 2 (volume.restrict Cset)) : 𝔼 → ℝ) Cset R) ≤
      √(scaledNormSq (f : 𝔼 → ℝ) B R) := by
  rw [sqrt_scaledNormSq_eq_of_Lp hR, sqrt_scaledNormSq_eq_of_Lp hR]
  exact mul_le_mul_of_nonneg_left (norm_restrictLp_le hsub f) (Real.sqrt_nonneg _)

theorem volume_coneBall_ne_top (β : κ → ConeAngle) (x : RealConeModel κ ι) (ρ : ℝ) :
    volume (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) ≠ ⊤ := by
  have hsub := coneBall_subset_model_ball (β := β) x ρ
  exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub)

theorem integral_sq_le_const_mul_volume {f : RealConeModel κ ι → ℝ}
    {T : Set (RealConeModel κ ι)} {C : ℝ}
    (hint : IntegrableOn (fun y => f y ^ 2) T volume)
    (hC : 0 ≤ C) (hne : volume T ≠ ⊤)
    (hbound : ∀ᵐ y ∂volume.restrict T, f y ^ 2 ≤ C) :
    ∫ y in T, f y ^ 2 ≤ C * (volume T).toReal := by
  haveI : IsFiniteMeasure (volume.restrict T) := MeasureTheory.isFiniteMeasure_restrict.mpr hne
  have hconst_int : IntegrableOn (fun _ : RealConeModel κ ι => C) T volume :=
    integrable_const C
  have hle : ∫ y in T, f y ^ 2 ≤ ∫ y in T, C :=
    integral_mono_ae hint hconst_int hbound
  have hconst : ∫ y in T, C = C * (volume T).toReal := by
    rw [setIntegral_const, smul_eq_mul]
    rw [Measure.real_def, mul_comm]
  rwa [hconst] at hle

theorem integrableOn_const_of_coneBall (β : κ → ConeAngle) (x : RealConeModel κ ι) (ρ C : ℝ) :
    IntegrableOn (fun _ : RealConeModel κ ι => C)
      (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) volume := by
  haveI : IsFiniteMeasure (volume.restrict
      (ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (volume_coneBall_ne_top β x ρ)
  exact integrable_const C

theorem ball02_of_norm_lt_one {β : κ → ConeAngle} {x : RealConeModel κ ι} (hx : ‖x‖ < 1) (ρ : ℝ) (hρ : ρ ≤ 1 / 2)
    {y : RealConeModel κ ι}
    (hy : y ∈ ConeProduct.mk ⁻¹' Metric.ball (ConeProduct.mk x : ConeProduct β ι) ρ) :
    y ∈ Metric.ball (0 : RealConeModel κ ι) 2 := by
  have hy' : dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk x) < ρ := by
    have h := hy
    rw [Set.mem_preimage, Metric.mem_ball] at h
    rwa [dist_comm] at h
  have hnorm := cone_ball_norm_le (β := β) hx hρ hy'
  rw [Metric.mem_ball, dist_zero_right]
  linarith

end NormAndIntegralUtils

section IsRepExtra

theorem IsRep.eqOn_of_ae_fst {e : RealConeIndex κ ι ≃ Fin d} [NeZero d] {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) {v w : L2Pair volume Ω} {U V : RealConeModel κ ι → ℝ}
    (hU : IsRep e v U) (hV : IsRep e w V)
    (hae : (v.fst : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] (w.fst : 𝔼 → ℝ)) :
    ∀ y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι, U y = V y := by
  refine eqOn_regular_of_ae_comp hΩ hU.contDiffOn hV.contDiffOn ?_
  filter_upwards [hU.ae_eq, hV.ae_eq, hae] with x hxU hxV hvw
  rw [← hxU, hvw, hxV]

theorem IsRep.eval_eq_of_ae_fst {e : RealConeIndex κ ι ≃ Fin d} [NeZero d] {Ω : Set 𝔼}
    {β : κ → ConeAngle} (hΩ : IsOpen Ω) {v w : L2Pair volume Ω} {U V : RealConeModel κ ι → ℝ}
    (hU : IsRep e v U) (hV : IsRep e w V)
    (hae : (v.fst : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] (w.fst : 𝔼 → ℝ))
    {y : RealConeModel κ ι} (hy : y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι)
    (D : D2Op β ι) : D.eval U y = D.eval V y := by
  have hopen : IsOpen ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι) :=
    (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel
  have hUy : ContDiffAt ℝ 2 U y := hU.contDiffOn.contDiffAt (hopen.mem_nhds hy)
  have hVy : ContDiffAt ℝ 2 V y := hV.contDiffOn.contDiffAt (hopen.mem_nhds hy)
  have hcongr : U =ᶠ[𝓝 y] V := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact IsRep.eqOn_of_ae_fst hΩ hU hV hae z hz
  unfold D2Op.eval
  exact D.apply_congr (by
    have hcont : ContinuousAt (fun c : PolarPoint κ ι => c.toModel) (polarOf y) :=
      (PolarPoint.contDiff_toModel (κ := κ) (ι := ι) (n := 0)).continuous.continuousAt
    have hy' : (polarOf y).toModel = y := polarOf_toModel y
    have h2 : U =ᶠ[𝓝 ((fun c : PolarPoint κ ι => c.toModel) (polarOf y))] V := by
      change U =ᶠ[𝓝 ((polarOf y).toModel)] V
      rw [hy']
      exact hcongr
    exact h2.comp_tendsto hcont.tendsto)

end IsRepExtra

end ConicalKahler.Sobolev.M9Assembly

/- ===== adapted CampanatoHelpers (open namespace balance 0) ===== -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.M9Assembly

open RealConeModel

/-- On any measure space, the Lemma 2.7 scaled norm is the square root of the normalized
second moment. -/
theorem m9_scaledL2_eq_sqrt_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (B : ℝ → Set X) {m : ℕ} {r : ℝ} (hr : 0 < r)
    (f : X → ℝ) (hf : AEStronglyMeasurable f (μ.restrict (B r))) :
    scaledL2 μ B m r f =
      Real.sqrt ((r ^ m)⁻¹ * ∫ x in B r, f x ^ 2 ∂μ) := by
  have hInt : (∫ x in B r, f x ^ 2 ∂μ) =
      (∫⁻ x in B r, ‖f x‖ₑ ^ 2 ∂μ).toReal := by
    simp_rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (f x))
      (hf.pow 2)
  have he := eLpNorm_two_eq (μ := μ.restrict (B r)) hf
  rw [scaledL2, l2On, he, ← ENNReal.toReal_rpow]
  rw [← hInt]
  rw [Real.sqrt_mul (inv_nonneg.mpr (pow_nonneg hr.le m)), Real.sqrt_inv]
  simp only [Real.sqrt_eq_rpow]

/-- Triangle inequality for a finite sum in the Lemma 2.7 scaled norm. -/
theorem m9_scaledL2_finset_sum_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : ℝ → Set X} {m : ℕ} {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} {ρ : ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 (μ.restrict (B ρ))) :
    scaledL2 μ B m ρ (fun x => ∑ i ∈ s, f i x) ≤
      ∑ i ∈ s, scaledL2 μ B m ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scaledL2, l2On]
  | insert a s ha ih =>
      have hfa : MemLp (f a) 2 (μ.restrict (B ρ)) := hf a (Finset.mem_insert_self _ _)
      have hfs : ∀ i ∈ s, MemLp (f i) 2 (μ.restrict (B ρ)) :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsum : MemLp (fun x => ∑ i ∈ s, f i x) 2 (μ.restrict (B ρ)) :=
        memLp_finsetSum s hfs
      have hfun : (fun x => ∑ i ∈ insert a s, f i x) =
          fun x => f a x + ∑ i ∈ s, f i x := by
        funext x
        rw [Finset.sum_insert ha]
      rw [hfun, Finset.sum_insert ha]
      calc
        scaledL2 μ B m ρ (fun x => f a x + ∑ i ∈ s, f i x) ≤
            scaledL2 μ B m ρ (f a) + scaledL2 μ B m ρ (fun x => ∑ i ∈ s, f i x) :=
          scaledL2_add_le hfa hsum
        _ ≤ scaledL2 μ B m ρ (f a) + ∑ i ∈ s, scaledL2 μ B m ρ (f i) := by
          gcongr
          exact ih hfs

/-- An a.e. pointwise bound by a constant bounds the scaled norm by that constant times
`√v₁`. -/
theorem m9_scaledL2_le_const_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : ℝ → Set X} {m : ℕ} {v₀ v₁ : ℝ} (hB : BallFamily μ B m v₀ v₁)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {f : X → ℝ} {K : ℝ}
    (hf : AEStronglyMeasurable f (μ.restrict (B ρ))) (hK : 0 ≤ K)
    (hbound : ∀ᵐ x ∂μ.restrict (B ρ), |f x| ≤ K) :
    scaledL2 μ B m ρ f ≤ K * Real.sqrt v₁ := by
  have hconst : MemLp (fun _ : X => K) 2 (μ.restrict (B ρ)) :=
    hB.memLp_const hρ0 hρ1 K
  have hnorm : ∀ᵐ x ∂μ.restrict (B ρ), ‖f x‖ ≤ ‖(fun _ : X => K) x‖ := by
    filter_upwards [hbound] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hK] using hx
  have hmono : scaledL2 μ B m ρ f ≤ scaledL2 μ B m ρ (fun _ : X => K) := by
    unfold scaledL2 l2On
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact ENNReal.toReal_mono hconst.eLpNorm_ne_top (eLpNorm_mono_ae hf hnorm)
  refine hmono.trans ?_
  simpa [abs_of_nonneg hK] using (hB.scaledL2_const hρ0 hρ1 K).2

/-- Real volume of a model ball, with the dimension identified through `e`. -/
theorem m9_volume_ball_model_real {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
    (e : RealConeIndex κ ι ≃ Fin d) (x : RealConeModel κ ι) {r : ℝ} (hr : 0 < r) :
    (volume (ball x r)).toReal =
      r ^ d * (volume (ball (0 : RealConeModel κ ι) 1)).toReal := by
  haveI : Nonempty (RealConeIndex κ ι) := by
    have hc : Fintype.card (RealConeIndex κ ι) = d := by
      rw [← Fintype.card_fin d]
      exact Fintype.card_congr e
    exact Fintype.card_pos_iff.mp (by rw [hc]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  haveI : Nontrivial (RealConeModel κ ι) := inferInstance
  have h := Measure.addHaar_ball volume x hr.le
  have hfin : Module.finrank ℝ (RealConeModel κ ι) = d := by
    rw [finrank_euclideanSpace, Fintype.card_congr e, Fintype.card_fin]
  rw [hfin] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]

/-- Euclidean-model balls form the ball family required by `sum_increments`. -/
theorem m9_ballFamily_model {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
    (e : RealConeIndex κ ι ≃ Fin d) (x : RealConeModel κ ι) :
    BallFamily (volume : Measure (RealConeModel κ ι)) (fun ρ => ball x ρ) d
      (volume (ball (0 : RealConeModel κ ι) 1)).toReal
      (volume (ball (0 : RealConeModel κ ι) 1)).toReal := by
  have hpos : 0 < (volume (ball (0 : RealConeModel κ ι) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine {
    mono := fun ρ ρ' _ h => ball_subset_ball h
    lt_top := fun ρ _ _ => measure_ball_lt_top
    lower := ?_
    upper := ?_
    pos := hpos }
  · intro ρ hρ _
    rw [m9_volume_ball_model_real e x hρ, mul_comm]
  · intro ρ hρ _
    rw [m9_volume_ball_model_real e x hρ, mul_comm]

/-- Model balls dilated by a fixed positive `c` again form a ball family. -/
theorem m9_ballFamily_model_scaled {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
    (e : RealConeIndex κ ι ≃ Fin d) (x : RealConeModel κ ι) {c : ℝ} (hc : 0 < c) :
    BallFamily (volume : Measure (RealConeModel κ ι)) (fun ρ => ball x (c * ρ)) d
      ((volume (ball (0 : RealConeModel κ ι) 1)).toReal * c ^ d)
      ((volume (ball (0 : RealConeModel κ ι) 1)).toReal * c ^ d) := by
  have hV : 0 < (volume (ball (0 : RealConeModel κ ι) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine {
    mono := ?_
    lt_top := fun ρ _ _ => measure_ball_lt_top
    lower := ?_
    upper := ?_
    pos := mul_pos hV (pow_pos hc d) }
  · intro ρ ρ' hρ hρ'
    exact ball_subset_ball (mul_le_mul_of_nonneg_left hρ' hc.le)
  · intro ρ hρ _
    rw [m9_volume_ball_model_real e x (mul_pos hc hρ), mul_pow]
    ring_nf
    exact le_rfl
  · intro ρ hρ _
    rw [m9_volume_ball_model_real e x (mul_pos hc hρ), mul_pow]
    ring_nf
    exact le_rfl


end ConicalKahler.Sobolev.M9Assembly

/- ===== adapted Providers (open namespace balance 0) ===== -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.M9Assembly

open RealConeModel

/-- The representative existence needed by the small-radii assembly, isolated from the
still-open regularity theorem. -/
structure M9RepProvider {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) {α : ℝ} : Prop where
  exists_rep : ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsOpen Ω →
    ∀ {f : RealConeModel κ ι → ℝ},
      (∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
        ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α) →
      ∀ {F : Lp ℝ 2 (volume.restrict Ω)},
        (F : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] (fun x => f ((coordIso e).symm x)) →
        ∀ {v : L2Pair volume Ω}, (coneCoeff β e).IsWeakSolution F v →
          ∃ U : RealConeModel κ ι → ℝ, IsRep e v U

/-- The second-derivative part of `harmonic_holder` used by the assembly. -/
structure M9HolderProvider {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) {μ : ℝ} : Prop where
  exists_holder : ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ)
    (h : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
    0 < R → (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
    ∀ D : D2Op β ι, ∃ τ : ℝ,
      |τ| ≤ C * R⁻¹ ^ 2 * √(scaledNormSq h.fst (ball (coordIso e p) R) R) ∧
      ∀ y ∈ regularModel κ ι, ‖y - p‖ < c * R → |D.eval U y - τ| ≤
        C * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
          √(scaledNormSq h.fst (ball (coordIso e p) R) R)

/-- The uniform Hessian estimate used by the assembly. -/
structure M9HessianProvider {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
    (β : κ → ConeAngle) (e : RealConeIndex κ ι ≃ Fin d) : Prop where
  exists_hessian : ∃ C c : ℝ, 0 < c ∧ ∀ (p : RealConeModel κ ι) (R : ℝ)
    (F : Lp ℝ 2 (volume.restrict (ball (coordIso e p) R)))
    (v : L2Pair volume (ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
    0 < R → (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) (ball p (c * R)) ∧
      ∫ y in ball p (c * R), D.eval U y ^ 2 ≤
        C * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2)

end ConicalKahler.Sobolev.M9Assembly

/- ===== adapted RepHelpers (open namespace balance 0) ===== -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.M9Assembly

open RealConeModel

/-- Addition of representatives. -/
theorem m9_isRep_add {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} {e : RealConeIndex κ ι ≃ Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v w : L2Pair volume Ω}
    {U V : RealConeModel κ ι → ℝ} (hU : IsRep e v U) (hV : IsRep e w V) :
    IsRep e (v + w) (fun y => U y + V y) := by
  refine ⟨?_, hU.contDiffOn.add hV.contDiffOn⟩
  filter_upwards [hU.ae_eq, hV.ae_eq, Lp.coeFn_add v.fst w.fst] with x h1 h2 h3
  rw [WithLp.add_fst, h3, Pi.add_apply, h1, h2]

/-- Subtraction of representatives. -/
theorem m9_isRep_sub {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} {e : RealConeIndex κ ι ≃ Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v w : L2Pair volume Ω}
    {U V : RealConeModel κ ι → ℝ} (hU : IsRep e v U) (hV : IsRep e w V) :
    IsRep e (v - w) (fun y => U y - V y) := by
  refine ⟨?_, hU.contDiffOn.sub hV.contDiffOn⟩
  filter_upwards [hU.ae_eq, hV.ae_eq, Lp.coeFn_sub v.fst w.fst] with x h1 h2 h3
  rw [WithLp.sub_fst, h3, Pi.sub_apply, h1, h2]

/-- A representative is `C²` at every regular point of its open domain. -/
theorem m9_isRep_contDiffAt {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} {e : RealConeIndex κ ι ≃ Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : L2Pair volume Ω} {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U)
    {y : RealConeModel κ ι} (hy : y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι) :
    ContDiffAt ℝ 2 U y := by
  apply hU.contDiffOn.contDiffAt
  exact (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel |>.mem_nhds hy

/-- `D.eval U` is a.e. strongly measurable on every subset of the representative's domain. -/
theorem m9_aestronglyMeasurable_eval {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} [NeZero d]
    {e : RealConeIndex κ ι ≃ Fin d} {β : κ → ConeAngle}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : L2Pair volume Ω} {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U)
    (D : D2Op β ι) {B : Set (RealConeModel κ ι)}
    (hB : B ⊆ coordIso e ⁻¹' Ω) :
    AEStronglyMeasurable (D.eval U) (volume.restrict B) := by
  have hae : ∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι := by
    rw [show (∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι) ↔
      ∀ᵐ y : RealConeModel κ ι, ∀ a, y.cone a ≠ 0 from Iff.rfl, ae_all_iff]
    exact fun a => ae_cone_ne_zero a
  have hcont : ContinuousOn (D.eval U) (coordIso e ⁻¹' Ω ∩ regularModel κ ι) :=
    continuousOn_eval D (hΩ.preimage (coordIso e).continuous) hU.contDiffOn
  have hmeas := hcont.aestronglyMeasurable (μ := volume)
    ((hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel).measurableSet
  have hset : volume.restrict (coordIso e ⁻¹' Ω ∩ regularModel κ ι) =
      volume.restrict (coordIso e ⁻¹' Ω) :=
    Measure.restrict_congr_set (inter_ae_eq_left_of_ae_eq_univ
      (eventuallyEqSet_univ.mpr hae))
  rw [hset] at hmeas
  exact hmeas.mono_measure (Measure.restrict_mono hB le_rfl)

/-- An a.e. absolute-value bound gives `MemLp` on a finite-measure restriction. -/
theorem m9_memLp_of_ae_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : Set X} [IsFiniteMeasure (μ.restrict B)] {f : X → ℝ} {K : ℝ}
    (hf : AEStronglyMeasurable f (μ.restrict B))
    (hbound : ∀ᵐ x ∂μ.restrict B, |f x| ≤ K) :
    MemLp f 2 (μ.restrict B) := by
  apply MemLp.of_bound hf K
  filter_upwards [hbound] with x hx
  simpa [Real.norm_eq_abs] using hx


end ConicalKahler.Sobolev.M9Assembly

/- ===== adapted NormHelpers (open namespace balance 0) ===== -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.M9Assembly

/-- Explicit name for the Euclidean model space used in member-local signatures. -/
abbrev M9E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The squared `Lp` norm is the radius power times the scaled second moment. -/
theorem m9_norm_sq_eq_radius_mul_scaledNormSq {d : ℕ} [NeZero d]
    {B : Set (M9E d)} {R : ℝ} (hR : R ≠ 0) (f : Lp ℝ 2 (volume.restrict B)) :
    ‖f‖ ^ 2 = R ^ d * scaledNormSq (f : M9E d → ℝ) B R := by
  rw [norm_sq_eq_integral_real]
  rw [scaledNormSq]
  field_simp [pow_ne_zero d hR]

/-- The square root of a scaled second moment of an `Lp` function. -/
theorem m9_sqrt_scaledNormSq_eq_Lp {d : ℕ} [NeZero d]
    {B : Set (M9E d)} {R : ℝ} (hR : 0 < R) (f : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq (f : M9E d → ℝ) B R) = √((R ^ d)⁻¹) * ‖f‖ := by
  have h1 : scaledNormSq (f : M9E d → ℝ) B R = (R ^ d)⁻¹ * ‖f‖ ^ 2 := by
    rw [scaledNormSq, norm_sq_eq_integral_real]
  rw [h1]
  have ha : 0 ≤ (R ^ d)⁻¹ := by positivity
  rw [Real.sqrt_mul ha, Real.sqrt_sq (norm_nonneg f)]

/-- Scaled second moments are unchanged by a.e. equality on their domain. -/
theorem m9_scaledNormSq_congr_ae {d : ℕ} {B : Set (M9E d)} {R : ℝ}
    {f g : M9E d → ℝ} (h : f =ᵐ[volume.restrict B] g) :
    scaledNormSq f B R = scaledNormSq g B R := by
  unfold scaledNormSq
  congr 1
  exact integral_congr_ae (h.mono fun x hx => by simp [hx])

/-- Nonnegativity of a scaled second moment at a positive radius. -/
theorem m9_scaledNormSq_nonneg {d : ℕ} {B : Set (M9E d)} {R : ℝ} (hR : 0 < R)
    (f : M9E d → ℝ) : 0 ≤ scaledNormSq f B R := by
  unfold scaledNormSq
  exact mul_nonneg (inv_nonneg.mpr (pow_pos hR d).le)
    (integral_nonneg fun x => sq_nonneg (f x))

/-- Triangle inequality for scaled `Lp` norms. -/
theorem m9_sqrt_scaledNormSq_sub_le_Lp {d : ℕ} [NeZero d]
    {B : Set (M9E d)} {R : ℝ} (hR : 0 < R)
    (f g : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq ((f - g : Lp ℝ 2 (volume.restrict B)) : M9E d → ℝ) B R) ≤
      √(scaledNormSq (f : M9E d → ℝ) B R) +
        √(scaledNormSq (g : M9E d → ℝ) B R) := by
  rw [m9_sqrt_scaledNormSq_eq_Lp hR f, m9_sqrt_scaledNormSq_eq_Lp hR g,
    m9_sqrt_scaledNormSq_eq_Lp hR (f - g)]
  have ha : 0 ≤ √((R ^ d)⁻¹) := Real.sqrt_nonneg _
  calc
    √((R ^ d)⁻¹) * ‖f - g‖ ≤ √((R ^ d)⁻¹) * (‖f‖ + ‖g‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le f g) ha
    _ = √((R ^ d)⁻¹) * ‖f‖ + √((R ^ d)⁻¹) * ‖g‖ := by ring

/-- Scalar multiplication in the scaled `Lp` norm. -/
theorem m9_sqrt_scaledNormSq_smul_Lp {d : ℕ} [NeZero d]
    {B : Set (M9E d)} {R : ℝ} (hR : 0 < R) (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq ((c • f : Lp ℝ 2 (volume.restrict B)) : M9E d → ℝ) B R) =
      |c| * √(scaledNormSq (f : M9E d → ℝ) B R) := by
  rw [m9_sqrt_scaledNormSq_eq_Lp hR (c • f), m9_sqrt_scaledNormSq_eq_Lp hR f,
    norm_smul, Real.norm_eq_abs]
  ring

/-- Restriction does not increase the scaled `Lp` norm at the same radius. -/
theorem m9_sqrt_scaledNormSq_restrict_same_le {d : ℕ} [NeZero d]
    {B Cset : Set (M9E d)} {R : ℝ} (hsub : Cset ⊆ B) (hR : 0 < R)
    (f : Lp ℝ 2 (volume.restrict B)) :
    √(scaledNormSq ((restrictLp hsub f : Lp ℝ 2 (volume.restrict Cset)) : M9E d → ℝ)
      Cset R) ≤ √(scaledNormSq (f : M9E d → ℝ) B R) := by
  rw [m9_sqrt_scaledNormSq_eq_Lp hR (restrictLp hsub f), m9_sqrt_scaledNormSq_eq_Lp hR f]
  exact mul_le_mul_of_nonneg_left (norm_restrictLp_le hsub f) (Real.sqrt_nonneg _)

/-- A pointwise Hölder bound on a ball gives the scaled-norm bound, including the
unit-ball volume factor. -/
theorem m9_sqrt_scaledNormSq_le_of_ae_bound {d : ℕ} [NeZero d]
    {X : M9E d} {s H α : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hH : 0 ≤ H) (hα : 0 < α)
    (f : M9E d → ℝ) (hf : MemLp f 2 (volume.restrict (ball X s)))
    (hbound : ∀ᵐ z ∂volume.restrict (ball X s), |f z| ≤ H * ‖z - X‖ ^ α) :
    √(scaledNormSq f (ball X s) s) ≤
      H * s ^ α * √((volume (ball (0 : M9E d) 1)).toReal) := by
  have hpoint : ∀ᵐ z ∂volume.restrict (ball X s), |f z| ≤ H * s ^ α := by
    filter_upwards [hbound, ae_restrict_mem isOpen_ball.measurableSet] with z hz hzs
    have hzs' : ‖z - X‖ < s := by
      simpa [Metric.mem_ball, dist_eq_norm] using hzs
    calc
      |f z| ≤ H * ‖z - X‖ ^ α := hz
      _ ≤ H * s ^ α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hzs'.le hα.le) hH
  have hmeas : AEStronglyMeasurable f (volume.restrict (ball X s)) :=
    hf.aestronglyMeasurable
  have hscale := m9_scaledL2_le_const_of_ae (ballFamily_euclidean X) hs hs1 hmeas
    (mul_nonneg hH (Real.rpow_nonneg hs.le α)) hpoint
  rw [m9_scaledL2_eq_sqrt_integral volume (fun ρ => ball X ρ) hs f hmeas] at hscale
  simpa [scaledNormSq] using hscale


end ConicalKahler.Sobolev.M9Assembly

/- ===== adapted SumRepHelpers (open namespace balance 0) ===== -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.M9Assembly

/-- The first projection commutes with finite sums in `WithLp`. -/
theorem m9_withLp_finsetSum_fst {p : ℝ≥0∞} {α β : Type*}
    [AddCommGroup α] [AddCommGroup β] {ι : Type*} (s : Finset ι)
    (v : ι → WithLp p (α × β)) :
    (∑ i ∈ s, v i).fst = ∑ i ∈ s, (v i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, WithLp.add_fst, ih]

/-- The zero pair has the zero representative. -/
theorem m9_isRep_zero {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} {e : RealConeIndex κ ι ≃ Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsRep e (0 : L2Pair volume Ω) (fun _ : RealConeModel κ ι => (0 : ℝ)) := by
  refine ⟨?_, by exact contDiffOn_const⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz
  simpa only [WithLp.zero_fst, Pi.zero_apply] using hz

/-- Finite sums of representatives. -/
theorem m9_isRep_finset_sum {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} {e : RealConeIndex κ ι ≃ Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {j : Type*} (s : Finset j)
    (v : j → L2Pair volume Ω) (V : j → RealConeModel κ ι → ℝ)
    (h : ∀ i ∈ s, IsRep e (v i) (V i)) :
    IsRep e (∑ i ∈ s, v i) (fun y => ∑ i ∈ s, V i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (m9_isRep_zero (e := e) (Ω := Ω))
  | insert a s ha ih =>
      have ha' : IsRep e (v a) (V a) := h a (Finset.mem_insert_self _ _)
      have hs' : ∀ i ∈ s, IsRep e (v i) (V i) :=
        fun i hi => h i (Finset.mem_insert_of_mem hi)
      have hsum := m9_isRep_add ha' (ih hs')
      simpa [Finset.sum_insert ha] using hsum

/-- Evaluation of a sum of representatives. -/
theorem m9_eval_add {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v w : L2Pair volume Ω} {U V : RealConeModel κ ι → ℝ}
    (hU : IsRep e v U) (hV : IsRep e w V) {y : RealConeModel κ ι}
    (hy : y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι) (D : D2Op β ι) :
    D.eval (fun z => U z + V z) y = D.eval U y + D.eval V y := by
  exact d2Op_eval_add D (m9_isRep_contDiffAt hΩ hU hy) (m9_isRep_contDiffAt hΩ hV hy)

/-- Evaluation of a difference of representatives. -/
theorem m9_eval_sub {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v w : L2Pair volume Ω} {U V : RealConeModel κ ι → ℝ}
    (hU : IsRep e v U) (hV : IsRep e w V) {y : RealConeModel κ ι}
    (hy : y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι) (D : D2Op β ι) :
    D.eval (fun z => U z - V z) y = D.eval U y - D.eval V y := by
  exact d2Op_eval_sub D (m9_isRep_contDiffAt hΩ hU hy) (m9_isRep_contDiffAt hΩ hV hy)

/-- Evaluation commutes with finite sums of representatives. -/
theorem m9_eval_finset_sum {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {j : Type*} (s : Finset j) (v : j → L2Pair volume Ω)
    (V : j → RealConeModel κ ι → ℝ) (h : ∀ i ∈ s, IsRep e (v i) (V i))
    {y : RealConeModel κ ι} (hy : y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι)
    (D : D2Op β ι) :
    D.eval (fun z => ∑ i ∈ s, V i z) y = ∑ i ∈ s, D.eval (V i) y := by
  unfold D2Op.eval
  exact D2Op.apply_sum D s fun i hi => IsRep.contDiffAt_comp_polar hΩ (h i hi) hy


end ConicalKahler.Sobolev.M9Assembly

/- ===== adapted RadiusAlgebra (open namespace balance 0) ===== -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.M9Assembly

/-- The radius algebra for the harmonic constants. -/
theorem m9_radius_inv_sq_mul_rpow {R S α : ℝ} (hR : 0 < R) (hS : S = R / 2) :
    S⁻¹ ^ 2 * R ^ (2 + α) = 4 * R ^ α := by
  have hSpos : 0 < S := by rw [hS]; positivity
  have hpow : R ^ (2 + α) = R ^ 2 * R ^ α := by
    rw [Real.rpow_add hR, Real.rpow_two]
  rw [hpow, hS]
  field_simp [hR.ne']
  ring

/-- The radius algebra for the harmonic Hölder errors. -/
theorem m9_error_algebra {a R S α μ : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hS : S = R / 2) :
    (a / S) ^ μ * S⁻¹ ^ 2 * R ^ (2 + α) =
      4 * (2 : ℝ) ^ α * a ^ μ * S ^ (α - μ) := by
  have hSpos : 0 < S := by rw [hS]; positivity
  have hR_eq : R = 2 * S := by rw [hS]; ring
  have h2pow : (2 : ℝ) ^ (2 + α) = 4 * (2 : ℝ) ^ α := by
    rw [Real.rpow_add (by norm_num), Real.rpow_two]
    norm_num
  have hSpow : S ^ (2 + α) = S ^ 2 * S ^ α := by
    rw [Real.rpow_add hSpos, Real.rpow_two]
  rw [hR_eq, Real.mul_rpow (by norm_num) hSpos.le, h2pow, hSpow,
    Real.div_rpow ha hSpos.le, Real.rpow_sub hSpos]
  field_simp [hSpos.ne']

/-- Splitting the dimension and Hölder exponents. -/
theorem m9_rpow_dimension_add {d : ℕ} {R α : ℝ} (hR : 0 < R) :
    R ^ (d + 2 * α) = R ^ d * (R ^ α) ^ 2 := by
  have hdexp : d + 2 * α = (d : ℝ) + α + α := by
    push_cast
    ring
  rw [hdexp]
  calc
    R ^ ((d : ℝ) + α + α) = R ^ ((d : ℝ) + α) * R ^ α := Real.rpow_add hR _ _
    _ = (R ^ (d : ℝ) * R ^ α) * R ^ α := by rw [Real.rpow_add hR]
    _ = R ^ d * (R ^ α) ^ 2 := by rw [Real.rpow_natCast]; ring

/-- The radius algebra for the Hessian right-hand side. -/
theorem m9_hessian_algebra {d : ℕ} {R H T α : ℝ} (hR : 0 < R) :
    R ^ d * (H * R ^ α) ^ 2 + R⁻¹ ^ 4 * (R ^ d * (T * H * R ^ (2 + α)) ^ 2) =
      (H ^ 2 + (T * H) ^ 2) * R ^ (d + 2 * α) := by
  have h2 : R ^ (2 + α) = R ^ 2 * R ^ α := by
    rw [Real.rpow_add hR, Real.rpow_two]
  rw [h2, m9_rpow_dimension_add hR]
  field_simp [hR.ne']


end ConicalKahler.Sobolev.M9Assembly

/- ===== adapted SmallRadii (open namespace balance 0) ===== -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev.M9Assembly

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/- ===== scale, series, and integration helpers ===== -/
/-- Real powers of dyadic radii become ordinary powers of a real-power base. -/
theorem m9_rpow_half_pow (γ : ℝ) (k : ℕ) :
    ((1 / 2 : ℝ) ^ k) ^ γ = ((1 / 2 : ℝ) ^ γ) ^ k := by
  rw [← Real.rpow_natCast ((1 / 2 : ℝ)) k]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) (k : ℝ) γ]
  rw [mul_comm (k : ℝ) γ]
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) γ (k : ℝ)]
  rw [Real.rpow_natCast ((1 / 2 : ℝ) ^ γ) k]

/-- The ratio of two dyadic radii, with the larger index in the numerator. -/
theorem m9_half_pow_div_half_pow {j k : ℕ} (hjk : j < k) :
    (1 / 2 : ℝ) ^ k / (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ (k - 1 - j) := by
  have hle : j + 1 ≤ k := by omega
  have hkexpr : k = (j + 1) + (k - 1 - j) := by omega
  calc
    (1 / 2 : ℝ) ^ k / (1 / 2 : ℝ) ^ (j + 1) =
        (1 / 2 : ℝ) ^ ((j + 1) + (k - 1 - j)) / (1 / 2 : ℝ) ^ (j + 1) := by
      rw [← hkexpr]
    _ = (1 / 2 : ℝ) ^ (k - 1 - j) := by
      rw [pow_add]
      field_simp [pow_ne_zero]

/-- A finite geometric sum is bounded by the sum of the infinite series. -/
theorem m9_sum_geometric_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    (∑ i ∈ Finset.range k, q ^ i) ≤ (1 - q)⁻¹ := by
  have h := (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (Finset.range k)
    (fun i _ => pow_nonneg hq0 i)
  rwa [tsum_geometric_of_lt_one hq0 hq1] at h

/-- The reversed finite geometric sum has the same bound. -/
theorem m9_sum_range_reflect_geometric_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    (∑ j ∈ Finset.range k, q ^ (k - 1 - j)) ≤ (1 - q)⁻¹ := by
  rw [Finset.sum_range_reflect]
  exact m9_sum_geometric_le hq0 hq1 k

/-- Choose a dyadic scale comparable to a given radius. -/
theorem m9_exists_half_pow_scale {ρ C0 : ℝ} (hρ : 0 < ρ) (hC0 : 0 < C0)
    (hle : ρ ≤ C0) :
    ∃ m : ℕ, ρ ≤ C0 * (1 / 2 : ℝ) ^ m ∧ (1 / 2 : ℝ) ^ m < 2 * ρ / C0 := by
  have hx0 : 0 < ρ / C0 := div_pos hρ hC0
  have hx1 : ρ / C0 ≤ 1 := (div_le_one hC0).mpr hle
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (K := ℝ) hx0 hx1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, ?_, ?_⟩
  · rw [div_le_iff₀ hC0] at hn2
    simpa [mul_comm] using hn2
  · have h2 : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]
      ring
    have hlt : (1 / 2 : ℝ) ^ n < 2 * (ρ / C0) := by
      rw [h2]
      nlinarith
    calc
      (1 / 2 : ℝ) ^ n < 2 * (ρ / C0) := hlt
      _ = 2 * ρ / C0 := by ring

/-- A geometric bound gives summability. -/
theorem m9_summable_of_geometric_bound {a : ℕ → ℝ} {A q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hbound : ∀ n, |a n| ≤ A * q ^ n) : Summable a := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hq0 hq1).mul_left A)
  intro n
  simpa only [Real.norm_eq_abs] using hbound n

/-- The tail after `k` terms inherits the geometric bound, including the factor `q ^ k`. -/
theorem m9_abs_tsum_tail_le {a : ℕ → ℝ} {A q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hbound : ∀ n, |a n| ≤ A * q ^ n) (k : ℕ) :
    |∑' n, a (n + k)| ≤ A * q ^ k * (1 - q)⁻¹ := by
  have hg : HasSum (fun n => A * q ^ (n + k)) (A * q ^ k * (1 - q)⁻¹) := by
    simpa [pow_add, mul_assoc, mul_comm, mul_left_comm] using
      (hasSum_geometric_of_lt_one hq0.le hq1).mul_left (A * q ^ k)
  have h := tsum_of_norm_bounded (f := fun n => a (n + k))
    (g := fun n => A * q ^ (n + k)) hg (fun n => by
      simpa only [Real.norm_eq_abs] using hbound (n + k))
  simpa only [Real.norm_eq_abs] using h

/-- Rewrite a harmonic error using the ratio of the current and earlier radii. -/
theorem m9_error_ratio_algebra {a b α μ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ μ * b ^ (α - μ) = a ^ α * (a / b) ^ (μ - α) := by
  have ha_pow : a ^ μ = a ^ α * a ^ (μ - α) := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  rw [ha_pow, Real.div_rpow ha.le hb.le, Real.rpow_sub hb α μ, Real.rpow_sub hb μ α]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos ha _), ne_of_gt (Real.rpow_pos_of_pos hb _)]
  <;> ring

/-- A dyadic radius ratio raised to a real power is a reversed geometric term. -/
theorem m9_ratio_rpow_half {j k : ℕ} (hjk : j < k) (δ : ℝ) :
    ((1 / 2 : ℝ) ^ k / (1 / 2 : ℝ) ^ (j + 1)) ^ δ =
      ((1 / 2 : ℝ) ^ δ) ^ (k - 1 - j) := by
  rw [m9_half_pow_div_half_pow hjk, m9_rpow_half_pow]

/-- A nonnegative constant is bounded by the square of `1 + A + K`. -/
theorem m9_le_sq_one_add {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) :
    K ≤ (1 + A + K) ^ 2 := by
  have hK' : K ≤ 1 + A + K := by linarith
  have hbase : 1 ≤ 1 + A + K := by linarith
  exact hK'.trans (le_self_pow₀ hbase (by norm_num : 2 ≠ 0))

/-- Convert an a.e. pointwise bound by `|w| + E` into an `L²` bound. -/
theorem m9_integrableOn_sq_and_integral_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {B : Set X} {g w : X → ℝ} {E : ℝ}
    (hg : AEStronglyMeasurable g (μ.restrict B))
    (hw : IntegrableOn (fun x => w x ^ 2) B μ) (hfin : μ B ≠ ⊤) (hE : 0 ≤ E)
    (hbound : ∀ᵐ x ∂μ.restrict B, |g x| ≤ |w x| + E) :
    IntegrableOn (fun x => g x ^ 2) B μ ∧
      ∫ x in B, g x ^ 2 ∂μ ≤
        2 * (∫ x in B, w x ^ 2 ∂μ) + 2 * E ^ 2 * (μ B).toReal := by
  have hpoint : ∀ᵐ x ∂μ.restrict B, g x ^ 2 ≤ 2 * w x ^ 2 + 2 * E ^ 2 := by
    filter_upwards [hbound] with x hx
    have hsquare : |g x| ^ 2 ≤ (|w x| + E) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hsquare
    nlinarith [sq_nonneg (|w x| - E), sq_abs (w x)]
  have hconst : IntegrableOn (fun _ : X => 2 * E ^ 2) B μ := integrableOn_const hfin
  have hdom : IntegrableOn (fun x => 2 * w x ^ 2 + 2 * E ^ 2) B μ :=
    (hw.const_mul 2).add hconst
  have hint : IntegrableOn (fun x => g x ^ 2) B μ := by
    refine Integrable.mono' hdom (hg.pow 2) (hpoint.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hint, ?_⟩
  calc
    ∫ x in B, g x ^ 2 ∂μ ≤ ∫ x in B, (2 * w x ^ 2 + 2 * E ^ 2) ∂μ :=
      integral_mono_ae hint hdom hpoint
    _ = 2 * (∫ x in B, w x ^ 2 ∂μ) + (μ B).toReal * (2 * E ^ 2) := by
      rw [integral_add (hw.const_mul 2) hconst, integral_const_mul, setIntegral_const,
        smul_eq_mul, Measure.real]
    _ = 2 * (∫ x in B, w x ^ 2 ∂μ) + 2 * E ^ 2 * (μ B).toReal := by ring


set_option maxHeartbeats 8000000 in
/-- Conditional form of `schauder_small_radii`, with the general Hessian input made explicit. -/
theorem m9_schauder_small_radii_of_hessian [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (hα0 : 0 < α) (hαμ : α < μ)
    (hHessian : M9HessianProvider β e) :
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧
      ∀ (f : RealConeModel κ ι → ℝ) (F : Lp ℝ 2 (volume.restrict (ball (0 : 𝔼) 2)))
      (u : L2Pair volume (ball (0 : 𝔼) 2)) (U : RealConeModel κ ι → ℝ),
      (∃ H₀ : ℝ, ∀ y ∈ ball (0 : RealConeModel κ ι) 2, ∀ z ∈ ball (0 : RealConeModel κ ι) 2,
        |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk z) ^ α) →
      (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 2)] (fun x => f ((coordIso e).symm x)) →
      (coneCoeff β e).IsWeakSolution (-F) u → IsRep e u U →
      ∀ x ∈ ball (0 : RealConeModel κ ι) 1, ∀ H : ℝ, 0 ≤ H →
        (∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
          |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α) →
        ∀ D : D2Op β ι, ∃ τ : ℝ, |τ| ≤ C * (|f x| + H + ‖u.fst‖) ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
            IntegrableOn (fun y => (D.eval U y - τ) ^ 2) (ball x ρ) ∧
            ∫ y in ball x ρ, (D.eval U y - τ) ^ 2 ≤
              (C * (|f x| + H + ‖u.fst‖) * ρ ^ α) ^ 2 * ρ ^ d := by
  classical
  have hμ0 : 0 < μ := lt_trans hα0 hαμ
  have hα1 : α < 1 := hαμ.trans_le hμ1
  obtain ⟨C_T_raw, hT_raw⟩ := telescope (coneCoeff β e) hα0
  let hHolder : M9HolderProvider β e (μ := μ) :=
    ⟨by
      obtain ⟨C, c, hc, hC⟩ := harmonic_holder hd β hβ e hμ0 hμ1 hμ
      refine ⟨C, c, hc, ?_⟩
      intro p R h U hR hh hU D
      exact (hC p R h U hR hh hU).1 D⟩
  obtain ⟨C_HH_raw, c_HH, hc_HH_pos, hHH_raw⟩ := hHolder.exists_holder
  obtain ⟨C_H_raw, c_H, hc_H_pos, hHess_raw⟩ := hHessian.exists_hessian
  let CT : ℝ := |C_T_raw|
  let CHH : ℝ := |C_HH_raw|
  let CH : ℝ := |C_H_raw|
  have hCT : 0 ≤ CT := abs_nonneg _
  have hCHH : 0 ≤ CHH := abs_nonneg _
  have hCH : 0 ≤ CH := abs_nonneg _
  -- adjusted telescope constant
  have hT : ∀ (x : 𝔼) (r H : ℝ) (g : Lp ℝ 2 (volume.restrict (Metric.ball x r)))
      (u : L2Pair volume (Metric.ball x r)), 0 < r → 0 ≤ H →
      (coneCoeff β e).IsWeakSolution g u →
      (∀ s : ℝ, 0 < s → s ≤ r → √(scaledNormSq (g : 𝔼 → ℝ) (Metric.ball x s) s) ≤ H * s ^ α) →
      ∃ (h₀ : L2Pair volume (Metric.ball x r))
        (w : ∀ k : ℕ, L2Pair volume (Metric.ball x (r / 2 ^ k)))
        (G : ∀ k : ℕ, L2Pair volume (Metric.ball x (r / 2 ^ (k + 1)))),
        (coneCoeff β e).IsWeakSolution 0 h₀ ∧
        √(scaledNormSq (h₀.fst : 𝔼 → ℝ) (Metric.ball x r) r) ≤
          √(scaledNormSq (u.fst : 𝔼 → ℝ) (Metric.ball x r) r) + CT * H * r ^ (2 + α) ∧
        (∀ k, (coneCoeff β e).IsWeakSolution 0 (G k) ∧
          √(scaledNormSq ((G k).fst : 𝔼 → ℝ) (Metric.ball x (r / 2 ^ (k + 1)))
              (r / 2 ^ (k + 1))) ≤
            CT * H * (r / 2 ^ k) ^ (2 + α)) ∧
        (∀ k, (∃ gk : Lp ℝ 2 (volume.restrict (Metric.ball x (r / 2 ^ k))),
            (gk : 𝔼 → ℝ) =ᵐ[volume.restrict (Metric.ball x (r / 2 ^ k))] (g : 𝔼 → ℝ) ∧
            (coneCoeff β e).IsWeakSolution gk (w k)) ∧
          √(scaledNormSq ((w k).fst : 𝔼 → ℝ) (Metric.ball x (r / 2 ^ k)) (r / 2 ^ k)) ≤
            CT * H * (r / 2 ^ k) ^ (2 + α)) ∧
        ∀ m : ℕ, ∀ᵐ y ∂volume.restrict (Metric.ball x (r / 2 ^ m)),
          (u.fst : 𝔼 → ℝ) y = ((w m).fst : 𝔼 → ℝ) y + (h₀.fst : 𝔼 → ℝ) y -
            ∑ k ∈ Finset.range m, ((G k).fst : 𝔼 → ℝ) y := by
    intro x r H g u hr hH hsol hg
    obtain ⟨h0, w, G, hh0, h0n, hG, hw, hId⟩ := hT_raw x r H g u hr hH hsol hg
    refine ⟨h0, w, G, hh0, ?_, ?_, ?_, hId⟩
    · have hA : 0 ≤ H * r ^ (2 + α) :=
        mul_nonneg hH (Real.rpow_nonneg hr.le _)
      calc √(scaledNormSq (h0.fst : 𝔼 → ℝ) (Metric.ball x r) r)
          ≤ √(scaledNormSq (u.fst : 𝔼 → ℝ) (Metric.ball x r) r) + C_T_raw * H * r ^ (2 + α) := h0n
        _ ≤ √(scaledNormSq (u.fst : 𝔼 → ℝ) (Metric.ball x r) r) + CT * H * r ^ (2 + α) := by
            apply add_le_add_right
            calc C_T_raw * H * r ^ (2 + α) = C_T_raw * (H * r ^ (2 + α)) := by ring
              _ ≤ CT * (H * r ^ (2 + α)) := mul_le_mul_of_nonneg_right (le_abs_self C_T_raw) hA
              _ = CT * H * r ^ (2 + α) := by ring
    · intro k
      refine ⟨(hG k).1, ?_⟩
      have hA : 0 ≤ H * (r / 2 ^ k) ^ (2 + α) :=
        mul_nonneg hH (Real.rpow_nonneg (div_nonneg hr.le (pow_nonneg (by norm_num) k)) _)
      calc √(scaledNormSq ((G k).fst : 𝔼 → ℝ) (Metric.ball x (r / 2 ^ (k + 1)))
              (r / 2 ^ (k + 1)))
          ≤ C_T_raw * H * (r / 2 ^ k) ^ (2 + α) := (hG k).2
        _ ≤ CT * H * (r / 2 ^ k) ^ (2 + α) := by
            calc C_T_raw * H * (r / 2 ^ k) ^ (2 + α)
                = C_T_raw * (H * (r / 2 ^ k) ^ (2 + α)) := by ring
              _ ≤ CT * (H * (r / 2 ^ k) ^ (2 + α)) :=
                  mul_le_mul_of_nonneg_right (le_abs_self C_T_raw) hA
              _ = CT * H * (r / 2 ^ k) ^ (2 + α) := by ring
    · intro k
      refine ⟨(hw k).1, ?_⟩
      have hA : 0 ≤ H * (r / 2 ^ k) ^ (2 + α) :=
        mul_nonneg hH (Real.rpow_nonneg (div_nonneg hr.le (pow_nonneg (by norm_num) k)) _)
      calc √(scaledNormSq ((w k).fst : 𝔼 → ℝ) (Metric.ball x (r / 2 ^ k)) (r / 2 ^ k))
          ≤ C_T_raw * H * (r / 2 ^ k) ^ (2 + α) := (hw k).2
        _ ≤ CT * H * (r / 2 ^ k) ^ (2 + α) := by
            calc C_T_raw * H * (r / 2 ^ k) ^ (2 + α)
                = C_T_raw * (H * (r / 2 ^ k) ^ (2 + α)) := by ring
              _ ≤ CT * (H * (r / 2 ^ k) ^ (2 + α)) :=
                  mul_le_mul_of_nonneg_right (le_abs_self C_T_raw) hA
              _ = CT * H * (r / 2 ^ k) ^ (2 + α) := by ring
  -- adjusted harmonic holder constant
  have hHH : ∀ (p : RealConeModel κ ι) (R : ℝ)
      (h : L2Pair volume (Metric.ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
      0 < R → (coneCoeff β e).IsWeakSolution 0 h → IsRep e h U →
      (∀ D : D2Op β ι, ∃ τ : ℝ,
        |τ| ≤ CHH * R⁻¹ ^ 2 * √(scaledNormSq (h.fst : 𝔼 → ℝ)
          (Metric.ball (coordIso e p) R) R) ∧
        ∀ y ∈ regularModel κ ι, ‖y - p‖ < c_HH * R → |D.eval U y - τ| ≤
          CHH * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
            √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R)) := by
    intro p R h U hR hsol hrep D
    obtain ⟨τ, hτ, hpt⟩ := hHH_raw p R h U hR hsol hrep D
    have hN : 0 ≤ √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R) :=
      Real.sqrt_nonneg _
    have hA1 : 0 ≤ R⁻¹ ^ 2 * √(scaledNormSq (h.fst : 𝔼 → ℝ)
        (Metric.ball (coordIso e p) R) R) :=
      mul_nonneg (sq_nonneg _) hN
    refine ⟨τ, ?_, ?_⟩
    · calc |τ| ≤ C_HH_raw * R⁻¹ ^ 2 *
            √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R) := hτ
        _ ≤ CHH * R⁻¹ ^ 2 *
            √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R) := by
            calc C_HH_raw * R⁻¹ ^ 2 *
                √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R)
                = C_HH_raw * (R⁻¹ ^ 2 *
                  √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R)) := by ring
              _ ≤ CHH * (R⁻¹ ^ 2 *
                  √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R)) :=
                  mul_le_mul_of_nonneg_right (le_abs_self C_HH_raw) hA1
              _ = CHH * R⁻¹ ^ 2 *
                  √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R) := by ring
    · intro y hy hdist
      refine le_trans (hpt y hy hdist) ?_
      have hdiv : 0 ≤ ‖y - p‖ / R := div_nonneg (norm_nonneg _) hR.le
      have hA : 0 ≤ (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
          √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R) := by
        have h1 : 0 ≤ (‖y - p‖ / R) ^ μ := Real.rpow_nonneg hdiv μ
        have h2 : 0 ≤ R⁻¹ ^ 2 := sq_nonneg _
        exact mul_nonneg (mul_nonneg h1 h2) hN
      calc C_HH_raw * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
            √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R)
          = C_HH_raw * ((‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
            √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R)) := by ring
        _ ≤ CHH * ((‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
            √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C_HH_raw) hA
        _ = CHH * (‖y - p‖ / R) ^ μ * R⁻¹ ^ 2 *
            √(scaledNormSq (h.fst : 𝔼 → ℝ) (Metric.ball (coordIso e p) R) R) := by ring
  -- adjusted hessian bound constant
  have hHess : ∀ (p : RealConeModel κ ι) (R : ℝ)
      (F : Lp ℝ 2 (volume.restrict (Metric.ball (coordIso e p) R)))
      (v : L2Pair volume (Metric.ball (coordIso e p) R)) (U : RealConeModel κ ι → ℝ),
      0 < R → (coneCoeff β e).IsWeakSolution F v → IsRep e v U → ∀ D : D2Op β ι,
      IntegrableOn (fun y => D.eval U y ^ 2) (Metric.ball p (c_H * R)) ∧
      ∫ y in Metric.ball p (c_H * R), D.eval U y ^ 2 ≤
        CH * (‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2) := by
    intro p R F v U hR hsol hrep D
    obtain ⟨hint, hbound⟩ := hHess_raw p R F v U hR hsol hrep D
    refine ⟨hint, le_trans hbound ?_⟩
    have hA : 0 ≤ ‖F‖ ^ 2 + R⁻¹ ^ 4 * ‖v.fst‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_abs_self C_H_raw) hA
  -- normalized quadratic and its weak solution
  obtain ⟨cc, Q, hlap⟩ := exists_quadFn_laplacian_one (d := d) hd β e
  obtain ⟨pq, rq, hpq_sol, hrq_ae, hpq_rep⟩ := quadFn_weakSolution (β := β) e cc Q hlap
  let qfun : RealConeModel κ ι → ℝ := quadFn cc Q
  let Pnorm : ℝ := ‖pq.fst‖
  let Bq : ℝ := 4 * ∑ a, |cc a| + 2 * ∑ i, ∑ j, |Q i j|
  have hBq_nonneg : 0 ≤ Bq := by
    have h1 : 0 ≤ ∑ a, |cc a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    have h2 : 0 ≤ ∑ i, ∑ j, |Q i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    dsimp [Bq]; positivity
  have hPnorm_nonneg : 0 ≤ Pnorm := norm_nonneg _
  let c : ℝ := min 1 (min c_H c_HH)
  have hc : 0 < c := lt_min zero_lt_one (lt_min hc_H_pos hc_HH_pos)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcH : c ≤ c_H := (min_le_right _ _).trans (min_le_left _ _)
  have hcHH : c ≤ c_HH := (min_le_right _ _).trans (min_le_right _ _)
  let qα : ℝ := (1 / 2 : ℝ) ^ α
  let qδ : ℝ := (1 / 2 : ℝ) ^ (μ - α)
  have hqα0 : 0 < qα := by dsimp [qα]; positivity
  have hqα1 : qα < 1 := by
    dsimp [qα]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hα0
  have hqδ0 : 0 < qδ := by dsimp [qδ]; positivity
  have hqδ1 : qδ < 1 := by
    dsimp [qδ]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hαμ)
  have hinvα : 0 ≤ (1 - qα)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hqα1.le)
  have hinvδ : 0 ≤ (1 - qδ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hqδ1.le)
  let V1 : ℝ := (volume (ball (0 : 𝔼) 1)).toReal
  let Vm : ℝ := (volume (ball (0 : RealConeModel κ ι) 1)).toReal
  let K0 : ℝ := 1 + Pnorm + CT * √V1
  let KT : ℝ := 4 * CHH * CT * √V1 * (1 - qα)⁻¹
  let KE : ℝ := CHH * K0 +
    (4 * CHH * CT * (2 : ℝ) ^ α) * √V1 * (1 - qδ)⁻¹
  let Econst : ℝ := KE + KT
  let KW : ℝ := CH * (V1 + CT ^ 2 * V1)
  let KI : ℝ := 2 * Econst ^ 2 * Vm
  let Kscale : ℝ := (2 / c) ^ (d + 2 * α)
  let Kint : ℝ := (2 * KW + KI) * Kscale
  let Cτ : ℝ := Bq + CHH * K0 + KT
  let Cstar : ℝ := 1 + Cτ + Kint
  have hV10 : 0 ≤ V1 := ENNReal.toReal_nonneg
  have hVm0 : 0 ≤ Vm := ENNReal.toReal_nonneg
  have hK0 : 0 ≤ K0 := by dsimp [K0]; positivity
  have hKT : 0 ≤ KT := by dsimp [KT]; positivity
  have hKE : 0 ≤ KE := by dsimp [KE]; positivity
  have hEconst : 0 ≤ Econst := add_nonneg hKE hKT
  have hKW : 0 ≤ KW := by dsimp [KW]; positivity
  have hKI : 0 ≤ KI := by dsimp [KI]; positivity
  have hKscale : 0 ≤ Kscale := Real.rpow_nonneg (by positivity) _
  have hKint : 0 ≤ Kint := mul_nonneg
    (add_nonneg (mul_nonneg (by norm_num) hKW) hKI) hKscale
  have hCτ : 0 ≤ Cτ := by dsimp [Cτ]; positivity
  have hCstar : 0 ≤ Cstar := by dsimp [Cstar]; positivity
  refine ⟨Cstar, c, hCstar, hc, ?_⟩
  intro f F u U hf hF hu hU x hx H hH hfx D
  obtain ⟨H₀, hH₀⟩ := hf
  let X : 𝔼 := coordIso e x
  have hxnorm : ‖x‖ < 1 := by simpa using hx
  have hXnorm : ‖X‖ < 1 := by
    dsimp [X]
    rw [(coordIso e).norm_map]
    exact hxnorm
  have hballX : ball X 1 ⊆ ball (0 : 𝔼) 2 := by
    intro y hy
    have htri := norm_add_le (y - X) X
    rw [sub_add_cancel] at htri
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  let û : L2Pair volume (ball X 1) :=
    L2Pair.restrict hballX u - (f x) • L2Pair.restrict hballX pq
  let g : Lp ℝ 2 (volume.restrict (ball X 1)) :=
    restrictLp hballX (-F) - (f x) • restrictLp hballX rq
  have husol : (coneCoeff β e).IsWeakSolution g û := by
    dsimp [û, g]
    exact (hu.restrict hballX).sub
      (CoeffField.IsWeakSolution.smul (coneCoeff β e) (hpq_sol.restrict hballX) (f x))
  have hV : IsRep e û (fun y => U y - f x * qfun y) := by
    dsimp [û, qfun]
    exact IsRep.sub_smul (swarm_IsRep_restrict hballX hU)
      (swarm_IsRep_restrict hballX hpq_rep) (f x)
  have hg_ae : (g : 𝔼 → ℝ) =ᵐ[volume.restrict (ball X 1)]
      (fun z => f x - f ((coordIso e).symm z)) := by
    change (((restrictLp hballX (-F) - (f x) • restrictLp hballX rq :
      Lp ℝ 2 (volume.restrict (ball X 1))) : 𝔼 → ℝ) =ᵐ[volume.restrict (ball X 1)]
      (fun z => f x - f ((coordIso e).symm z)))
    filter_upwards [Lp.coeFn_sub (restrictLp hballX (-F))
        ((f x) • restrictLp hballX rq),
      Lp.coeFn_smul (f x) (restrictLp hballX rq),
      restrictLp_ae hballX (-F), restrictLp_ae hballX rq,
      ae_restrict_of_ae_restrict_of_subset hballX hF,
      ae_restrict_of_ae_restrict_of_subset hballX hrq_ae,
      ae_restrict_of_ae_restrict_of_subset hballX (Lp.coeFn_neg F)] with z h1 h2 h3 h4 h5 h6 h7
    rw [h1]
    simp only [Pi.sub_apply]
    rw [h2]
    simp only [Pi.smul_apply]
    rw [h3, h4, h7]
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [h5, h6]
    ring
  have hg_bound : ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ᵐ z ∂volume.restrict (ball X s), |(g : 𝔼 → ℝ) z| ≤ H * ‖z - X‖ ^ α := by
    intro s hs hs1
    have hsub1 : ball X s ⊆ ball X 1 := ball_subset_ball hs1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub1 hg_ae,
      ae_restrict_mem isOpen_ball.measurableSet] with z hz hzs
    rw [hz]
    have hzs' : ‖z - X‖ < s := by
      simpa [Metric.mem_ball, dist_eq_norm] using hzs
    have hnorm : ‖(coordIso e).symm z - x‖ = ‖z - X‖ := by
      simpa [X] using ((coordIso e).symm.norm_map (z - X))
    have hcone : dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk ((coordIso e).symm z)) ≤ ‖z - X‖ := by
      rw [dist_comm]
      calc
        dist (ConeProduct.mk ((coordIso e).symm z) : ConeProduct β ι)
            (ConeProduct.mk x) ≤ ‖(coordIso e).symm z - x‖ :=
          cone_dist_le_norm hβ _ _
        _ = ‖z - X‖ := hnorm
    have hcone1 : dist (ConeProduct.mk x : ConeProduct β ι)
        (ConeProduct.mk ((coordIso e).symm z)) < 1 :=
      hcone.trans_lt (hzs'.trans_le hs1)
    have hh := hfx ((coordIso e).symm z) hcone1
    calc
      |f x - f ((coordIso e).symm z)| = |f ((coordIso e).symm z) - f x| :=
        abs_sub_comm _ _
      _ ≤ H * dist (ConeProduct.mk x : ConeProduct β ι)
          (ConeProduct.mk ((coordIso e).symm z)) ^ α := hh
      _ ≤ H * ‖z - X‖ ^ α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hcone hα0.le) hH
  let Htel : ℝ := H * √V1
  have hV1pos : 0 < V1 := by
    dsimp [V1]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hHtel : 0 ≤ Htel := mul_nonneg hH (Real.sqrt_nonneg _)
  have hgtel : ∀ s : ℝ, 0 < s → s ≤ 1 →
      √(scaledNormSq (g : 𝔼 → ℝ) (ball X s) s) ≤ Htel * s ^ α := by
    intro s hs hs1
    have hsub1 : ball X s ⊆ ball X 1 := ball_subset_ball hs1
    have hmem : MemLp (g : 𝔼 → ℝ) 2 (volume.restrict (ball X s)) :=
      (Lp.memLp g).mono_measure (Measure.restrict_mono hsub1 le_rfl)
    calc
      √(scaledNormSq (g : 𝔼 → ℝ) (ball X s) s) ≤
          H * s ^ α * √((volume (ball (0 : 𝔼) 1)).toReal) :=
        m9_sqrt_scaledNormSq_le_of_ae_bound hs hs1 hH hα0 (g : 𝔼 → ℝ) hmem
          (hg_bound s hs hs1)
      _ = Htel * s ^ α := by dsimp [Htel, V1]; ring
  obtain ⟨h0, w, G, hh0, h0n, hG, hw, hId⟩ :=
    hT X 1 Htel g û zero_lt_one hHtel husol hgtel
  have hballx : ball x 1 ⊆ ball (0 : RealConeModel κ ι) 2 := by
    intro y hy
    have hyE : coordIso e y ∈ ball X 1 := by
      simpa [X, Metric.mem_ball] using hy
    have hy2E := hballX hyE
    rw [Metric.mem_ball, dist_zero_right] at hy2E ⊢
    rwa [(coordIso e).norm_map] at hy2E
  have hpow_le (k : ℕ) : 1 / (2 : ℝ) ^ k ≤ 1 := by
    exact (div_le_one (pow_pos (by norm_num) k)).mpr (one_le_pow₀ (by norm_num))
  have hrep_zero : ∀ {Ω : Set 𝔼}, IsOpen Ω → ∀ {v : L2Pair volume Ω},
      (coneCoeff β e).IsWeakSolution 0 v → ∃ V : RealConeModel κ ι → ℝ, IsRep e v V := by
    intro Ω hΩ v hv
    refine exists_isRep hd β hβ e (Ω := Ω) hΩ hα0 hα1 (f := fun _ => 0) ?_ (F := 0) ?_ (v := v) hv
    · intro y hy
      refine ⟨1, zero_lt_one, 0, ?_⟩
      intro z hz z' hz'
      simp
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz
      simpa only [Pi.zero_apply] using hz
  let gfun : RealConeModel κ ι → ℝ := fun y => f x - f y
  have hlocal_gfun : ∀ {Ω : Set 𝔼}, IsOpen Ω → Ω ⊆ ball X 1 →
      ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H' : ℝ,
        ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |gfun z - gfun z'| ≤ H' * ‖z - z'‖ ^ α := by
    intro Ω hΩ hΩsub y hy
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp
      (hΩ.preimage (coordIso e).continuous) y hy.1
    refine ⟨r, hr, |H₀|, ?_⟩
    intro z hz z' hz'
    have hzE := hΩsub (hrsub hz)
    have hz'E := hΩsub (hrsub hz')
    have hz1 : z ∈ ball x 1 := by
      rw [← swarm_preimage_ball_coordIso e x 1]
      simpa [X] using hzE
    have hz'1 : z' ∈ ball x 1 := by
      rw [← swarm_preimage_ball_coordIso e x 1]
      simpa [X] using hz'E
    have hbound := hH₀ z (hballx hz1) z' (hballx hz'1)
    have harg : gfun z - gfun z' = f z' - f z := by
      dsimp [gfun]
      ring
    calc
      |gfun z - gfun z'| = |f z - f z'| := by rw [harg, abs_sub_comm]
      _ ≤ H₀ * dist (ConeProduct.mk z : ConeProduct β ι) (ConeProduct.mk z') ^ α := hbound
      _ ≤ |H₀| * dist (ConeProduct.mk z : ConeProduct β ι) (ConeProduct.mk z') ^ α :=
        mul_le_mul_of_nonneg_right (le_abs_self H₀) (Real.rpow_nonneg dist_nonneg _)
      _ ≤ |H₀| * ‖z - z'‖ ^ α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (cone_dist_le_norm hβ z z') hα0.le) (abs_nonneg _)
  obtain ⟨H0fun, hH0fun⟩ := hrep_zero isOpen_ball hh0
  have hGrep : ∀ k : ℕ, ∃ V : RealConeModel κ ι → ℝ, IsRep e (G k) V := by
    intro k
    exact hrep_zero isOpen_ball (hG k).1
  choose Gfun hGfun using hGrep
  have hgw : ∀ k : ℕ, ∃ gk : Lp ℝ 2 (volume.restrict (ball X (1 / 2 ^ k))),
      (gk : 𝔼 → ℝ) =ᵐ[volume.restrict (ball X (1 / 2 ^ k))] (g : 𝔼 → ℝ) ∧
      (coneCoeff β e).IsWeakSolution gk (w k) := fun k => (hw k).1
  choose gk hgk using hgw
  have hWrep : ∀ k : ℕ, ∃ V : RealConeModel κ ι → ℝ, IsRep e (w k) V := by
    intro k
    have hΩsub : ball X (1 / 2 ^ k) ⊆ ball X 1 := ball_subset_ball (hpow_le k)
    refine exists_isRep hd β hβ e (Ω := ball X (1 / 2 ^ k)) isOpen_ball hα0 hα1
      (f := gfun) (hlocal_gfun isOpen_ball hΩsub) (F := gk k) ?_ (v := w k) (hgk k).2
    exact (hgk k).1.trans (ae_restrict_of_ae_restrict_of_subset hΩsub hg_ae)
  choose Wfun hWfun using hWrep
  let R : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k
  have hRpos (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have hRle1 (k : ℕ) : R k ≤ 1 := by
    simpa [R, one_div_pow] using hpow_le k
  have hR0 : R 0 = 1 := by simp [R]
  have hRsucc (k : ℕ) : R (k + 1) = R k / 2 := by
    dsimp [R]
    rw [pow_succ]
    ring
  obtain ⟨τ0, hτ0, hτ0pt⟩ := hHH x 1 h0 H0fun zero_lt_one hh0 hH0fun D
  have hGconst : ∀ k : ℕ, ∃ τ : ℝ,
      |τ| ≤ CHH * (R (k + 1))⁻¹ ^ 2 *
          √(scaledNormSq (G k).fst (ball (coordIso e x) (R (k + 1))) (R (k + 1))) ∧
        ∀ y ∈ regularModel κ ι, ‖y - x‖ < c_HH * R (k + 1) → |D.eval (Gfun k) y - τ| ≤
          CHH * (‖y - x‖ / R (k + 1)) ^ μ * (R (k + 1))⁻¹ ^ 2 *
            √(scaledNormSq (G k).fst (ball (coordIso e x) (R (k + 1))) (R (k + 1))) := by
    intro k
    simpa [R, one_div_pow] using
      hHH x (1 / 2 ^ (k + 1)) (G k) (Gfun k) (by positivity) (hG k).1 (hGfun k) D
  choose τG hτG using hGconst
  let Ω : ℕ → Set 𝔼 := fun k => ball X (1 / 2 ^ k)
  have hΩsub0 (k : ℕ) : Ω k ⊆ ball X 1 := by
    exact ball_subset_ball (hpow_le k)
  have hR_eq (k : ℕ) : R k = 1 / (2 : ℝ) ^ k := by simp [R, one_div_pow]
  have hRanti : ∀ {a b : ℕ}, a ≤ b → R b ≤ R a := by
    intro a b hab
    dsimp [R]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  have hΩsubG : ∀ {k j : ℕ}, j < k → Ω k ⊆ ball X (1 / 2 ^ (j + 1)) := by
    intro k j hj
    dsimp [Ω]
    rw [← hR_eq k, ← hR_eq (j + 1)]
    exact ball_subset_ball (hRanti (Nat.succ_le_of_lt hj))
  let Gres (k j : ℕ) : L2Pair volume (Ω k) :=
    if hj : j < k then L2Pair.restrict (hΩsubG hj) (G j) else 0
  let CGres (k j : ℕ) : RealConeModel κ ι → ℝ := if j < k then Gfun j else 0
  have hGres_rep (k j : ℕ) : IsRep e (Gres k j) (CGres k j) := by
    dsimp [Gres, CGres]
    split_ifs with hj
    · exact swarm_IsRep_restrict (hΩsubG hj) (hGfun j)
    · exact m9_isRep_zero
  have h0res_rep (k : ℕ) : IsRep e (L2Pair.restrict (hΩsub0 k) h0) H0fun :=
    swarm_IsRep_restrict (hΩsub0 k) hH0fun
  have hsum_rep (k : ℕ) : IsRep e (∑ j ∈ Finset.range k, Gres k j)
      (fun y => ∑ j ∈ Finset.range k, CGres k j y) :=
    m9_isRep_finset_sum (Finset.range k) (Gres k) (CGres k) (fun j _ => hGres_rep k j)
  have hadd_rep (k : ℕ) : IsRep e (w k + L2Pair.restrict (hΩsub0 k) h0)
      (fun y => Wfun k y + H0fun y) :=
    m9_isRep_add (hWfun k) (h0res_rep k)
  let cp (k : ℕ) : L2Pair volume (Ω k) :=
    w k + L2Pair.restrict (hΩsub0 k) h0 - ∑ j ∈ Finset.range k, Gres k j
  let Cfun (k : ℕ) : RealConeModel κ ι → ℝ :=
    fun y => Wfun k y + H0fun y - ∑ j ∈ Finset.range k, CGres k j y
  have hcp_rep (k : ℕ) : IsRep e (cp k) (Cfun k) := by
    exact m9_isRep_sub (hadd_rep k) (hsum_rep k)
  have hCfun_eval (k : ℕ) {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' Ω k ∩ regularModel κ ι) :
      D.eval (Cfun k) y = D.eval (Wfun k) y + D.eval H0fun y -
        ∑ j ∈ Finset.range k, D.eval (CGres k j) y := by
    dsimp [Cfun]
    rw [m9_eval_sub isOpen_ball (hadd_rep k) (hsum_rep k) hy D,
      m9_eval_add isOpen_ball (hWfun k) (h0res_rep k) hy D,
      m9_eval_finset_sum isOpen_ball (Finset.range k) (Gres k) (CGres k)
        (fun j _ => hGres_rep k j) hy D]
  have hGres_ae (k j : ℕ) : (Gres k j).fst =ᵐ[volume.restrict (Ω k)]
      (fun z => if j < k then (G j).fst z else 0) := by
    dsimp [Gres]
    split_ifs with hj
    · exact restrictLp_ae (hΩsubG hj) (G j).fst
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω k))] with z hz
      simpa only [WithLp.zero_fst, Pi.zero_apply] using hz
  have hcp_ae (k : ℕ) :
      (L2Pair.restrict (hΩsub0 k) û).fst =ᵐ[volume.restrict (Ω k)] (cp k).fst := by
    simp only [cp, WithLp.sub_fst, WithLp.add_fst, L2Pair.restrict_fst,
      m9_withLp_finsetSum_fst]
    filter_upwards [restrictLp_ae (hΩsub0 k) û.fst,
      restrictLp_ae (hΩsub0 k) h0.fst,
      Lp.coeFn_add (w k).fst (restrictLp (hΩsub0 k) h0.fst),
      Lp.coeFn_sub ((w k).fst + restrictLp (hΩsub0 k) h0.fst)
        (∑ j ∈ Finset.range k, (Gres k j).fst),
      Lp.coeFn_fun_finsetSum (Finset.range k) (fun j => (Gres k j).fst),
      ae_all_iff.mpr (hGres_ae k), hId k] with z hures h0res hadd hsub hsum hall hid
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hadd]
    simp only [Pi.add_apply]
    rw [hsum]
    rw [hures, h0res]
    have hGsum : (∑ j ∈ Finset.range k, (Gres k j).fst z) =
        ∑ j ∈ Finset.range k, (G j).fst z := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hall j]
      simp [Finset.mem_range.mp hj]
    rw [hGsum]
    exact hid
  let Vfun : RealConeModel κ ι → ℝ := fun y => U y - f x * qfun y
  let sconst : ℕ → ℝ := fun j => -τG j
  let fscale : RealConeModel κ ι → ℝ := fun y => D.eval Vfun y - τ0
  have hVres_rep (k : ℕ) : IsRep e (L2Pair.restrict (hΩsub0 k) û) Vfun := by
    simpa [Vfun] using swarm_IsRep_restrict (hΩsub0 k) hV
  have hdecomp (k : ℕ) {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' Ω k ∩ regularModel κ ι) :
      fscale y - (∑ j ∈ Finset.range k, sconst j) =
        D.eval (Wfun k) y + (D.eval H0fun y - τ0) -
          ∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j) := by
    have heq := IsRep.eval_eq_of_ae_fst isOpen_ball (hVres_rep k) (hcp_rep k)
      (hcp_ae k) hy D
    dsimp [fscale, sconst]
    rw [heq, hCfun_eval k hy]
    have hDsum : (∑ j ∈ Finset.range k, D.eval (CGres k j) y) =
        ∑ j ∈ Finset.range k, D.eval (Gfun j) y := by
      apply Finset.sum_congr rfl
      intro j hj
      have hCG : CGres k j = Gfun j := by
        simp [CGres, Finset.mem_range.mp hj]
      rw [hCG]
    rw [hDsum]
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  let N : ℝ := |f x| + H + ‖u.fst‖
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hfxN : |f x| ≤ N := by
    dsimp [N]
    linarith [norm_nonneg u.fst]
  have hHN : H ≤ N := by
    dsimp [N]
    linarith [abs_nonneg (f x), norm_nonneg u.fst]
  have huN : ‖u.fst‖ ≤ N := by
    dsimp [N]
    linarith [abs_nonneg (f x)]
  have hûr : √(scaledNormSq û.fst (ball X 1) 1) ≤
      √(scaledNormSq (restrictLp hballX u.fst) (ball X 1) 1) +
        √(scaledNormSq ((f x) • restrictLp hballX pq.fst) (ball X 1) 1) := by
    simpa [û, WithLp.sub_fst, WithLp.smul_fst, L2Pair.restrict_fst] using
      (m9_sqrt_scaledNormSq_sub_le_Lp (B := ball X 1) (R := 1) zero_lt_one
        (restrictLp hballX u.fst) ((f x) • restrictLp hballX pq.fst))
  have hu_res : √(scaledNormSq (restrictLp hballX u.fst) (ball X 1) 1) ≤ ‖u.fst‖ := by
    calc
      _ ≤ √(scaledNormSq (u.fst : 𝔼 → ℝ) (ball (0 : 𝔼) 2) 1) :=
        m9_sqrt_scaledNormSq_restrict_same_le hballX zero_lt_one u.fst
      _ = ‖u.fst‖ := by rw [m9_sqrt_scaledNormSq_eq_Lp zero_lt_one]; simp
  have hq_res : √(scaledNormSq (restrictLp hballX pq.fst) (ball X 1) 1) ≤ Pnorm := by
    calc
      _ ≤ √(scaledNormSq (pq.fst : 𝔼 → ℝ) (ball (0 : 𝔼) 2) 1) :=
        m9_sqrt_scaledNormSq_restrict_same_le hballX zero_lt_one pq.fst
      _ = Pnorm := by rw [m9_sqrt_scaledNormSq_eq_Lp zero_lt_one]; simp [Pnorm]
  have hq_smul : √(scaledNormSq ((f x) • restrictLp hballX pq.fst) (ball X 1) 1) ≤
      |f x| * Pnorm := by
    calc
      _ = |f x| * √(scaledNormSq (restrictLp hballX pq.fst) (ball X 1) 1) :=
        m9_sqrt_scaledNormSq_smul_Lp zero_lt_one (f x) _
      _ ≤ |f x| * Pnorm := mul_le_mul_of_nonneg_left hq_res (abs_nonneg _)
  have hûnorm : √(scaledNormSq û.fst (ball X 1) 1) ≤ ‖u.fst‖ + |f x| * Pnorm :=
    hûr.trans (add_le_add hu_res hq_smul)
  have h0n' : √(scaledNormSq h0.fst (ball X 1) 1) ≤
      √(scaledNormSq û.fst (ball X 1) 1) + CT * Htel := by
    simpa using h0n
  have h0normN : √(scaledNormSq h0.fst (ball X 1) 1) ≤ K0 * N := by
    calc
      _ ≤ ‖u.fst‖ + |f x| * Pnorm + CT * Htel := h0n'.trans (add_le_add hûnorm le_rfl)
      _ ≤ K0 * N := by
        dsimp [K0, Htel]
        have h1 := mul_le_mul_of_nonneg_left hfxN hPnorm_nonneg
        have h2 := mul_le_mul_of_nonneg_left hHN
          (mul_nonneg hCT (Real.sqrt_nonneg V1))
        nlinarith
  have hτ0N : |τ0| ≤ (CHH * K0) * N := by
    calc
      |τ0| ≤ CHH * √(scaledNormSq h0.fst (ball X 1) 1) := by simpa using hτ0
      _ ≤ CHH * (K0 * N) := mul_le_mul_of_nonneg_left h0normN hCHH
      _ = (CHH * K0) * N := by ring
  have hGnorm (k : ℕ) :
      √(scaledNormSq (G k).fst (ball (coordIso e x) (R (k + 1))) (R (k + 1))) ≤
        CT * Htel * (R k) ^ (2 + α) := by
    simpa [R, one_div_pow] using (hG k).2
  have hτG_bound (k : ℕ) : |τG k| ≤ (4 * CHH * CT) * Htel * (R k) ^ α := by
    calc
      |τG k| ≤ CHH * (R (k + 1))⁻¹ ^ 2 *
          √(scaledNormSq (G k).fst (ball (coordIso e x) (R (k + 1))) (R (k + 1))) :=
        (hτG k).1
      _ ≤ CHH * (R (k + 1))⁻¹ ^ 2 * (CT * Htel * (R k) ^ (2 + α)) := by
        gcongr
        exact hGnorm k
      _ = (4 * CHH * CT) * Htel * (R k) ^ α := by
        calc
          _ = CHH * CT * Htel * ((R (k + 1))⁻¹ ^ 2 * (R k) ^ (2 + α)) := by ring
          _ = _ := by rw [m9_radius_inv_sq_mul_rpow (hRpos k) (hRsucc k)]; ring
  have hG_error : ∀ {k j : ℕ}, j < k → ∀ {y : RealConeModel κ ι},
      y ∈ regularModel κ ι → y ∈ ball x (c * R k) →
      |D.eval (Gfun j) y - τG j| ≤
        (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ μ * (R (j + 1)) ^ (α - μ) := by
    intro k j hj y hyreg hyball
    have hy_norm : ‖y - x‖ < c * R k := by
      simpa [Metric.mem_ball, dist_eq_norm] using hyball
    have hRle : R k ≤ R (j + 1) := hRanti (Nat.succ_le_of_lt hj)
    have hdist : ‖y - x‖ < c_HH * R (j + 1) := hy_norm.trans_le (calc
      c * R k ≤ c_HH * R k := mul_le_mul_of_nonneg_right hcHH (hRpos k).le
      _ ≤ c_HH * R (j + 1) := mul_le_mul_of_nonneg_left hRle hc_HH_pos.le)
    have hraw := (hτG j).2 y hyreg hdist
    have hraw2 : |D.eval (Gfun j) y - τG j| ≤ CHH * (‖y - x‖ / R (j + 1)) ^ μ *
        (R (j + 1))⁻¹ ^ 2 * (CT * Htel * (R j) ^ (2 + α)) := by
      apply hraw.trans
      exact mul_le_mul_of_nonneg_left (hGnorm j) (by positivity)
    have hpow : ‖y - x‖ ^ μ ≤ (c * R k) ^ μ :=
      Real.rpow_le_rpow (norm_nonneg _) hy_norm.le hμ0.le
    calc
      |D.eval (Gfun j) y - τG j| ≤ CHH * (‖y - x‖ / R (j + 1)) ^ μ *
          (R (j + 1))⁻¹ ^ 2 * (CT * Htel * (R j) ^ (2 + α)) := hraw2
      _ = CHH * CT * Htel * ((‖y - x‖ / R (j + 1)) ^ μ *
          (R (j + 1))⁻¹ ^ 2 * (R j) ^ (2 + α)) := by ring
      _ = CHH * CT * Htel * (4 * (2 : ℝ) ^ α * ‖y - x‖ ^ μ *
          (R (j + 1)) ^ (α - μ)) := by
        rw [m9_error_algebra (norm_nonneg _) (hRpos j) (hRsucc j)]
      _ = (4 * CHH * CT * (2 : ℝ) ^ α * Htel * (R (j + 1)) ^ (α - μ)) *
          ‖y - x‖ ^ μ := by ring
      _ ≤ (4 * CHH * CT * (2 : ℝ) ^ α * Htel * (R (j + 1)) ^ (α - μ)) *
          (c * R k) ^ μ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ μ *
          (R (j + 1)) ^ (α - μ) := by ring
  have h0_error (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |D.eval H0fun y - τ0| ≤ (CHH * K0) * N * (c * R k) ^ α := by
    have hy_norm : ‖y - x‖ < c * R k := by
      simpa [Metric.mem_ball, dist_eq_norm] using hyball
    have hs0 : 0 < c * R k := mul_pos hc (hRpos k)
    have hs1 : c * R k ≤ 1 := by
      calc
        c * R k ≤ 1 * R k := mul_le_mul_of_nonneg_right hc1 (hRpos k).le
        _ = R k := one_mul _
        _ ≤ 1 := hRle1 k
    have hdist : ‖y - x‖ < c_HH * 1 := hy_norm.trans_le (by
      calc
        c * R k ≤ c * 1 := mul_le_mul_of_nonneg_left (hRle1 k) hc.le
        _ = c := mul_one _
        _ ≤ c_HH := hcHH
        _ = c_HH * 1 := (mul_one _).symm)
    have hraw := hτ0pt y hyreg hdist
    have hraw2 : |D.eval H0fun y - τ0| ≤ CHH * ‖y - x‖ ^ μ * (K0 * N) := by
      calc
        |D.eval H0fun y - τ0| ≤ CHH * (‖y - x‖ / 1) ^ μ * 1⁻¹ ^ 2 *
            √(scaledNormSq h0.fst (ball (coordIso e x) 1) 1) := hraw
        _ = CHH * ‖y - x‖ ^ μ * √(scaledNormSq h0.fst (ball (coordIso e x) 1) 1) := by
          simp
        _ ≤ CHH * ‖y - x‖ ^ μ * (K0 * N) :=
          mul_le_mul_of_nonneg_left h0normN (by positivity)
    have hpowμ : ‖y - x‖ ^ μ ≤ (c * R k) ^ μ :=
      Real.rpow_le_rpow (norm_nonneg _) hy_norm.le hμ0.le
    have hpowα : (c * R k) ^ μ ≤ (c * R k) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hαμ.le
    calc
      |D.eval H0fun y - τ0| ≤ CHH * ‖y - x‖ ^ μ * (K0 * N) := hraw2
      _ = (CHH * (K0 * N)) * ‖y - x‖ ^ μ := by ring
      _ ≤ (CHH * (K0 * N)) * (c * R k) ^ α :=
        mul_le_mul_of_nonneg_left (hpowμ.trans hpowα) (by positivity)
      _ = (CHH * K0) * N * (c * R k) ^ α := by ring

  have hHtelN : Htel ≤ √V1 * N := by
    dsimp [Htel]
    calc
      H * √V1 ≤ N * √V1 := mul_le_mul_of_nonneg_right hHN (Real.sqrt_nonneg _)
      _ = √V1 * N := mul_comm _ _
  have hRpow (k : ℕ) (γ : ℝ) : (R k) ^ γ = ((1 / 2 : ℝ) ^ γ) ^ k := by
    dsimp [R]
    exact m9_rpow_half_pow γ k
  have hτG_geom (k : ℕ) : |τG k| ≤ (4 * CHH * CT * Htel) * qα ^ k := by
    have h := hRpow k α
    change (R k) ^ α = qα ^ k at h
    rw [← h]
    exact hτG_bound k
  have hsumτG : Summable τG :=
    m9_summable_of_geometric_bound hqα0.le hqα1 hτG_geom
  have htail (k : ℕ) : |∑' n, τG (n + k)| ≤ KT * N * (R k) ^ α := by
    calc
      |∑' n, τG (n + k)| ≤ (4 * CHH * CT * Htel) * qα ^ k * (1 - qα)⁻¹ :=
        m9_abs_tsum_tail_le hqα0 hqα1 hτG_geom k
      _ ≤ (4 * CHH * CT * (√V1 * N)) * qα ^ k * (1 - qα)⁻¹ := by
        gcongr
      _ = KT * N * (R k) ^ α := by
        have h := hRpow k α
        change (R k) ^ α = qα ^ k at h
        dsimp [KT]
        rw [← h]
        ring
  have htail_total : |∑' j, τG j| ≤ KT * N := by
    have h := htail 0
    simpa [hR0] using h
  have hsplit (k : ℕ) :
      (∑ j ∈ Finset.range k, τG j) + (∑' n, τG (n + k)) = ∑' j, τG j :=
    Summable.sum_add_tsum_nat_add k hsumτG
  obtain ⟨τq, hτq, hτqpt⟩ := d2Op_eval_quadFn_bound cc Q D
  let τstar : ℝ := f x * τq + τ0 - ∑' j, τG j

  have hgk_norm_sq (k : ℕ) :
      ‖gk k‖ ^ 2 ≤ (R k) ^ d * (Htel * (R k) ^ α) ^ 2 := by
    rw [m9_norm_sq_eq_radius_mul_scaledNormSq (hRpos k).ne' (gk k)]
    simp only [hR_eq k]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hgk_ae : (gk k : 𝔼 → ℝ) =ᵐ[volume.restrict (ball X (1 / 2 ^ k))] (g : 𝔼 → ℝ) :=
      (hgk k).1
    rw [m9_scaledNormSq_congr_ae hgk_ae]
    have hsqrt := hgtel (1 / 2 ^ k) (by positivity) (hpow_le k)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt (m9_scaledNormSq_nonneg (by positivity : (0 : ℝ) < 1 / 2 ^ k) _)] at hsq
  have hw_norm_sq (k : ℕ) :
      ‖(w k).fst‖ ^ 2 ≤ (R k) ^ d * (CT * Htel * (R k) ^ (2 + α)) ^ 2 := by
    rw [m9_norm_sq_eq_radius_mul_scaledNormSq (hRpos k).ne' (w k).fst]
    simp only [hR_eq k]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsqrt : √(scaledNormSq (w k).fst (ball X (1 / 2 ^ k)) (1 / 2 ^ k)) ≤
        CT * Htel * (1 / 2 ^ k) ^ (2 + α) := by
      exact (hw k).2
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt (m9_scaledNormSq_nonneg (by positivity : (0 : ℝ) < 1 / 2 ^ k) _)] at hsq
  have hWraw (k : ℕ) :
      IntegrableOn (fun y => D.eval (Wfun k) y ^ 2) (ball x (c_H * R k)) ∧
        ∫ y in ball x (c_H * R k), D.eval (Wfun k) y ^ 2 ≤
          CH * (‖gk k‖ ^ 2 + (R k)⁻¹ ^ 4 * ‖(w k).fst‖ ^ 2) := by
    have h := hHess x (1 / 2 ^ k) (gk k) (w k) (Wfun k) (by positivity)
      (hgk k).2 (hWfun k) D
    simpa only [hR_eq k] using h
  have hWint (k : ℕ) : IntegrableOn (fun y => D.eval (Wfun k) y ^ 2) (ball x (c * R k)) := by
    have hraw := hWraw k
    apply hraw.1.mono_set
    exact ball_subset_ball (mul_le_mul_of_nonneg_right hcH (hRpos k).le)
  have hWboundN (k : ℕ) :
      ∫ y in ball x (c * R k), D.eval (Wfun k) y ^ 2 ≤
        KW * N ^ 2 * (R k) ^ (d + 2 * α) := by
    have hraw := hWraw k
    have hsubc : ball x (c * R k) ⊆ ball x (c_H * R k) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right hcH (hRpos k).le)
    have hfirst : ∫ y in ball x (c * R k), D.eval (Wfun k) y ^ 2 ≤
        CH * (‖gk k‖ ^ 2 + (R k)⁻¹ ^ 4 * ‖(w k).fst‖ ^ 2) :=
      (setIntegral_mono_set hraw.1 (Eventually.of_forall fun y => sq_nonneg _)
        (Eventually.of_forall hsubc)).trans hraw.2
    have hsecond : ∫ y in ball x (c * R k), D.eval (Wfun k) y ^ 2 ≤
        CH * ((R k) ^ d * (Htel * (R k) ^ α) ^ 2 +
          (R k)⁻¹ ^ 4 * ((R k) ^ d * (CT * Htel * (R k) ^ (2 + α)) ^ 2)) := by
      apply hfirst.trans
      gcongr
      · exact hgk_norm_sq k
      · exact hw_norm_sq k
    have halgebra : ∫ y in ball x (c * R k), D.eval (Wfun k) y ^ 2 ≤
        CH * (Htel ^ 2 + (CT * Htel) ^ 2) * (R k) ^ (d + 2 * α) := by
      apply hsecond.trans
      rw [m9_hessian_algebra (hRpos k)]
      ring_nf
      exact le_rfl
    have hHtel_sq : Htel ^ 2 ≤ V1 * N ^ 2 := by
      calc
        Htel ^ 2 ≤ (√V1 * N) ^ 2 := pow_le_pow_left₀ (by positivity) hHtelN 2
        _ = V1 * N ^ 2 := by rw [mul_pow, Real.sq_sqrt hV10]
    have hCTH_sq : (CT * Htel) ^ 2 ≤ CT ^ 2 * V1 * N ^ 2 := by
      calc
        (CT * Htel) ^ 2 = CT ^ 2 * Htel ^ 2 := by ring
        _ ≤ CT ^ 2 * (V1 * N ^ 2) := mul_le_mul_of_nonneg_left hHtel_sq (sq_nonneg _)
        _ = CT ^ 2 * V1 * N ^ 2 := by ring
    apply halgebra.trans
    have hcoef : CH * (Htel ^ 2 + (CT * Htel) ^ 2) ≤
        CH * (V1 + CT ^ 2 * V1) * N ^ 2 := by
      calc
        CH * (Htel ^ 2 + (CT * Htel) ^ 2) ≤
            CH * ((V1 + CT ^ 2 * V1) * N ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hCH
          calc
            Htel ^ 2 + (CT * Htel) ^ 2 ≤ V1 * N ^ 2 + CT ^ 2 * V1 * N ^ 2 :=
              add_le_add hHtel_sq hCTH_sq
            _ = (V1 + CT ^ 2 * V1) * N ^ 2 := by ring
        _ = CH * (V1 + CT ^ 2 * V1) * N ^ 2 := by ring
    calc
      CH * (Htel ^ 2 + (CT * Htel) ^ 2) * (R k) ^ (d + 2 * α)
          ≤ (CH * (V1 + CT ^ 2 * V1) * N ^ 2) * (R k) ^ (d + 2 * α) := by
            gcongr
      _ = KW * N ^ 2 * (R k) ^ (d + 2 * α) := by dsimp [KW]

  have hG_error_ratio : ∀ {k j : ℕ}, j < k → ∀ {y : RealConeModel κ ι},
      y ∈ regularModel κ ι → y ∈ ball x (c * R k) →
      |D.eval (Gfun j) y - τG j| ≤
        (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α *
          ((R k) / (R (j + 1))) ^ (μ - α) := by
    intro k j hj y hyreg hyball
    calc
      |D.eval (Gfun j) y - τG j| ≤
          (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ μ *
            (R (j + 1)) ^ (α - μ) := hG_error hj hyreg hyball
      _ = (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α *
            ((c * R k) / (R (j + 1))) ^ (μ - α) := by
        have hidentity := m9_error_ratio_algebra (a := c * R k) (b := R (j + 1))
          (α := α) (μ := μ) (mul_pos hc (hRpos k)) (hRpos (j + 1))
        linear_combination (4 * CHH * CT * (2 : ℝ) ^ α * Htel) * hidentity
      _ ≤ (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α *
            ((R k) / (R (j + 1))) ^ (μ - α) := by
        have hratio : (c * R k) / (R (j + 1)) ≤ (R k) / (R (j + 1)) := by
          apply div_le_div_of_nonneg_right _ (hRpos (j + 1)).le
          simpa using mul_le_mul_of_nonneg_right hc1 (hRpos k).le
        have hpow := Real.rpow_le_rpow (by positivity) hratio (sub_nonneg.mpr hαμ.le)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hcRpow (k : ℕ) : (c * R k) ^ α ≤ (R k) ^ α := by
    apply Real.rpow_le_rpow (by positivity) _ hα0.le
    simpa using mul_le_mul_of_nonneg_right hc1 (hRpos k).le
  have hG_sum_raw (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j)| ≤
        (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α * (1 - qδ)⁻¹ := by
    calc
      |∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j)| ≤
          ∑ j ∈ Finset.range k, |D.eval (Gfun j) y - τG j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k, (4 * CHH * CT * (2 : ℝ) ^ α) * Htel *
            (c * R k) ^ α * ((R k) / (R (j + 1))) ^ (μ - α) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hG_error_ratio (Finset.mem_range.mp hj) hyreg hyball
      _ = (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α *
            ∑ j ∈ Finset.range k, qδ ^ (k - 1 - j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hr : ((R k) / (R (j + 1))) ^ (μ - α) = qδ ^ (k - 1 - j) :=
          m9_ratio_rpow_half (Finset.mem_range.mp hj) (μ - α)
        rw [hr]
      _ ≤ (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α * (1 - qδ)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (m9_sum_range_reflect_geometric_le hqδ0.le hqδ1 k) (by positivity)
  have hG_sum_N (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j)| ≤
        ((4 * CHH * CT * (2 : ℝ) ^ α) * √V1 * (1 - qδ)⁻¹) * N * (R k) ^ α := by
    calc
      |∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j)| ≤
          (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α * (1 - qδ)⁻¹ :=
        hG_sum_raw k hyreg hyball
      _ ≤ (4 * CHH * CT * (2 : ℝ) ^ α) * (√V1 * N) * (R k) ^ α * (1 - qδ)⁻¹ := by
        have hmul := mul_le_mul hHtelN (hcRpow k) (by positivity) (by positivity)
        have hA : 0 ≤ (4 * CHH * CT * (2 : ℝ) ^ α) * (1 - qδ)⁻¹ := by positivity
        calc
          (4 * CHH * CT * (2 : ℝ) ^ α) * Htel * (c * R k) ^ α * (1 - qδ)⁻¹ =
              ((4 * CHH * CT * (2 : ℝ) ^ α) * (1 - qδ)⁻¹) *
                (Htel * (c * R k) ^ α) := by ring
          _ ≤ ((4 * CHH * CT * (2 : ℝ) ^ α) * (1 - qδ)⁻¹) *
                ((√V1 * N) * (R k) ^ α) := mul_le_mul_of_nonneg_left hmul hA
          _ = (4 * CHH * CT * (2 : ℝ) ^ α) * (√V1 * N) * (R k) ^ α * (1 - qδ)⁻¹ := by
            ring
      _ = ((4 * CHH * CT * (2 : ℝ) ^ α) * √V1 * (1 - qδ)⁻¹) * N * (R k) ^ α := by
        ring
  have h0_error_N (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |D.eval H0fun y - τ0| ≤ (CHH * K0) * N * (R k) ^ α := by
    calc
      |D.eval H0fun y - τ0| ≤ (CHH * K0) * N * (c * R k) ^ α :=
        h0_error k hyreg hyball
      _ ≤ (CHH * K0) * N * (R k) ^ α :=
        mul_le_mul_of_nonneg_left (hcRpow k) (by positivity)
  have hharm_error (k : ℕ) {y : RealConeModel κ ι}
      (hyreg : y ∈ regularModel κ ι) (hyball : y ∈ ball x (c * R k)) :
      |(D.eval H0fun y - τ0) - (∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j)) +
        (∑' n, τG (n + k))| ≤ Econst * N * (R k) ^ α := by
    calc
      |(D.eval H0fun y - τ0) - (∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j)) +
          (∑' n, τG (n + k))| ≤
          |D.eval H0fun y - τ0| + |∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j)| +
            |∑' n, τG (n + k)| := by
        calc
          _ ≤ |(D.eval H0fun y - τ0) -
                (∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j))|
              + |∑' n, τG (n + k)| := abs_add_le _ _
          _ ≤ (|D.eval H0fun y - τ0| +
                |∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j)|) +
              |∑' n, τG (n + k)| := by
            apply add_le_add _ (le_refl _)
            simpa [sub_eq_add_neg] using
              (abs_add_le (D.eval H0fun y - τ0)
                (-∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j)))
          _ = _ := by ring
      _ ≤ (CHH * K0) * N * (R k) ^ α +
            ((4 * CHH * CT * (2 : ℝ) ^ α) * √V1 * (1 - qδ)⁻¹) * N * (R k) ^ α +
            KT * N * (R k) ^ α :=
        add_le_add (add_le_add (h0_error_N k hyreg hyball) (hG_sum_N k hyreg hyball)) (htail k)
      _ = Econst * N * (R k) ^ α := by dsimp [Econst, KE]; ring

  have hV_eval {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' ball X 1 ∩ regularModel κ ι) :
      D.eval Vfun y = D.eval U y - f x * D.eval qfun y := by
    dsimp [Vfun, qfun]
    exact IsRep.eval_sub_smul isOpen_ball (swarm_IsRep_restrict hballX hU)
      (swarm_IsRep_restrict hballX hpq_rep) (f x) hy D
  have hq_eval {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
      D.eval qfun y = τq := by
    simpa [qfun] using hτqpt y hy
  have hpoint_eq (k : ℕ) {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' Ω k ∩ regularModel κ ι)
      (hyball : y ∈ ball x (c * R k)) :
      D.eval U y - τstar = D.eval (Wfun k) y +
        ((D.eval H0fun y - τ0) - (∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j)) +
          (∑' n, τG (n + k))) := by
    have hd := hdecomp k hy
    have hy1 : y ∈ coordIso e ⁻¹' ball X 1 ∩ regularModel κ ι :=
      ⟨hΩsub0 k hy.1, hy.2⟩
    dsimp [fscale, sconst] at hd
    rw [hV_eval hy1, hq_eval hy.2] at hd
    simp only [Finset.sum_neg_distrib] at hd
    dsimp [τstar]
    linear_combination hd - hsplit k
  have hpoint_bound (k : ℕ) {y : RealConeModel κ ι}
      (hy : y ∈ coordIso e ⁻¹' Ω k ∩ regularModel κ ι)
      (hyball : y ∈ ball x (c * R k)) :
      |D.eval U y - τstar| ≤ |D.eval (Wfun k) y| + Econst * N * (R k) ^ α := by
    rw [hpoint_eq k hy hyball]
    calc
      |D.eval (Wfun k) y +
          ((D.eval H0fun y - τ0) - (∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j)) +
            (∑' n, τG (n + k)))| ≤ |D.eval (Wfun k) y| +
          |(D.eval H0fun y - τ0) - (∑ j ∈ Finset.range k, (D.eval (Gfun j) y - τG j)) +
            (∑' n, τG (n + k))| := abs_add_le _ _
      _ ≤ |D.eval (Wfun k) y| + Econst * N * (R k) ^ α :=
        add_le_add (le_refl _) (hharm_error k hy.2 hyball)

  have hτstar : |τstar| ≤ Cstar * N := by
    have hfxq : |f x * τq| ≤ Bq * N := by
      calc
        |f x * τq| = |f x| * |τq| := abs_mul _ _
        _ ≤ |f x| * Bq := mul_le_mul_of_nonneg_left hτq (abs_nonneg _)
        _ ≤ N * Bq := mul_le_mul_of_nonneg_right hfxN hBq_nonneg
        _ = Bq * N := mul_comm _ _
    dsimp [τstar]
    calc
      |f x * τq + τ0 - ∑' j, τG j| ≤ |f x * τq + τ0| + |∑' j, τG j| := by
        rw [sub_eq_add_neg]
        simpa using abs_add_le (f x * τq + τ0) (-∑' j, τG j)
      _ ≤ (Bq * N + CHH * K0 * N) + KT * N := by
        have hadd := (abs_add_le (f x * τq) τ0).trans (add_le_add hfxq hτ0N)
        exact add_le_add hadd htail_total
      _ = Cτ * N := by dsimp [Cτ]; ring
      _ ≤ Cstar * N := by
        apply mul_le_mul_of_nonneg_right _ hN
        dsimp [Cstar]
        linarith
  refine ⟨τstar, hτstar, ?_⟩
  intro ρ hρ0 hρc
  obtain ⟨k, hkρ, hkcompare⟩ := m9_exists_half_pow_scale hρ0 hc hρc
  change ρ ≤ c * R k at hkρ
  change R k < 2 * ρ / c at hkcompare
  have hball : ball x ρ ⊆ ball x (c * R k) := ball_subset_ball hkρ
  have hρR : ρ ≤ R k := by
    calc
      ρ ≤ c * R k := hkρ
      _ ≤ 1 * R k := mul_le_mul_of_nonneg_right hc1 (hRpos k).le
      _ = R k := one_mul _
  have hρ1 : ρ ≤ 1 := hρR.trans (hRle1 k)
  have hscale : R k ≤ (2 / c) * ρ := by
    calc
      R k ≤ 2 * ρ / c := hkcompare.le
      _ = (2 / c) * ρ := by ring
  have hscalepow : (R k) ^ (d + 2 * α) ≤ Kscale * ρ ^ (d + 2 * α) := by
    dsimp [Kscale]
    rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / c) (by positivity : (0 : ℝ) ≤ ρ)]
    exact Real.rpow_le_rpow (hRpos k).le hscale (by positivity)
  have hvol : (volume (ball x ρ)).toReal ≤ Vm * (R k) ^ d := by
    calc
      (volume (ball x ρ)).toReal ≤ (volume (ball x (R k))).toReal :=
        ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball hρR))
      _ = (R k) ^ d * (volume (ball (0 : RealConeModel κ ι) 1)).toReal :=
        volume_ball_model_real e x (hRpos k)
      _ = Vm * (R k) ^ d := by dsimp [Vm]; ring
  have hρsubset : ball x ρ ⊆ coordIso e ⁻¹' ball (0 : 𝔼) 2 := by
    intro y hy
    have hy' : ‖y - x‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have htri := norm_add_le (y - x) x
    rw [sub_add_cancel] at htri
    have hynorm : ‖y‖ < 2 := by linarith
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, (coordIso e).norm_map]
    exact hynorm
  have hmeas : AEStronglyMeasurable (D.eval U) (volume.restrict (ball x ρ)) :=
    m9_aestronglyMeasurable_eval (Ω := ball (0 : 𝔼) 2) isOpen_ball hU D hρsubset
  have hmeasSub : AEStronglyMeasurable (fun y => D.eval U y - τstar)
      (volume.restrict (ball x ρ)) := hmeas.sub aestronglyMeasurable_const
  have hWρ : IntegrableOn (fun y => D.eval (Wfun k) y ^ 2) (ball x ρ) :=
    (hWint k).mono_set hball
  have hae : ∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι := by
    rw [show (∀ᵐ y : RealConeModel κ ι, y ∈ regularModel κ ι) ↔
      ∀ᵐ y : RealConeModel κ ι, ∀ a, y.cone a ≠ 0 from Iff.rfl, ae_all_iff]
    exact fun a => ae_cone_ne_zero a
  have hnae : ∀ᵐ y ∂volume.restrict (ball x ρ),
      |D.eval U y - τstar| ≤ |D.eval (Wfun k) y| + Econst * N * (R k) ^ α := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem isOpen_ball.measurableSet]
      with y hyreg hyρ
    have hyR : y ∈ ball x (R k) := (ball_subset_ball hρR) hyρ
    have hyE : coordIso e y ∈ ball X (R k) := by
      simpa [X, Metric.mem_ball] using hyR
    have hyΩ : y ∈ coordIso e ⁻¹' Ω k := by
      change coordIso e y ∈ ball X (1 / 2 ^ k)
      simpa only [hR_eq k] using hyE
    exact hpoint_bound k ⟨hyΩ, hyreg⟩ (hball hyρ)
  obtain ⟨hint, hintbound⟩ := m9_integrableOn_sq_and_integral_le hmeasSub hWρ
    measure_ball_lt_top.ne (by positivity) hnae
  refine ⟨hint, ?_⟩
  have hWρbound : ∫ y in ball x ρ, D.eval (Wfun k) y ^ 2 ≤
      KW * N ^ 2 * (R k) ^ (d + 2 * α) :=
    (setIntegral_mono_set (hWint k) (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hball)).trans (hWboundN k)
  have hE_sq : 2 * (Econst * N * (R k) ^ α) ^ 2 * (Vm * (R k) ^ d) =
      KI * N ^ 2 * (R k) ^ (d + 2 * α) := by
    dsimp [KI]
    rw [m9_rpow_dimension_add (hRpos k)]
    ring
  calc
    ∫ y in ball x ρ, (D.eval U y - τstar) ^ 2 ≤
        2 * (∫ y in ball x ρ, D.eval (Wfun k) y ^ 2) +
          2 * (Econst * N * (R k) ^ α) ^ 2 * (volume (ball x ρ)).toReal := hintbound
    _ ≤ 2 * (KW * N ^ 2 * (R k) ^ (d + 2 * α)) +
          2 * (Econst * N * (R k) ^ α) ^ 2 * (Vm * (R k) ^ d) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hWρbound (by norm_num)
      · exact mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = 2 * (KW * N ^ 2 * (R k) ^ (d + 2 * α)) +
          KI * N ^ 2 * (R k) ^ (d + 2 * α) := by rw [hE_sq]
    _ = (2 * KW + KI) * N ^ 2 * (R k) ^ (d + 2 * α) := by ring
    _ ≤ (2 * KW + KI) * N ^ 2 * (Kscale * ρ ^ (d + 2 * α)) :=
      mul_le_mul_of_nonneg_left hscalepow (by positivity)
    _ = Kint * N ^ 2 * ρ ^ (d + 2 * α) := by dsimp [Kint]; ring
    _ ≤ Cstar ^ 2 * N ^ 2 * ρ ^ (d + 2 * α) := by
      have hK_C : Kint ≤ Cstar ^ 2 := by
        dsimp [Cstar]
        exact m9_le_sq_one_add hKint hCτ
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK_C (sq_nonneg N)) (Real.rpow_nonneg hρ0.le _)
    _ = (Cstar * N * ρ ^ α) ^ 2 * ρ ^ d := by
      rw [m9_rpow_dimension_add hρ0]
      ring

end ConicalKahler.Sobolev.M9Assembly


namespace ConicalKahler.Sobolev

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Exact tracked `schauder_small_radii` obtained from the provider assembly and `hessian_bound`. -/
theorem m9_schauder_small_radii [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {μ α : ℝ} (hμ1 : μ ≤ 1)
    (hμ : ∀ a, μ ≤ holderExponentBound (β a).beta) (hα0 : 0 < α) (hαμ : α < μ) :
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧
      ∀ (f : RealConeModel κ ι → ℝ) (F : Lp ℝ 2 (volume.restrict (ball (0 : 𝔼) 2)))
      (u : L2Pair volume (ball (0 : 𝔼) 2)) (U : RealConeModel κ ι → ℝ),
      (∃ H₀ : ℝ, ∀ y ∈ ball (0 : RealConeModel κ ι) 2, ∀ z ∈ ball (0 : RealConeModel κ ι) 2,
        |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct β ι) (ConeProduct.mk z) ^ α) →
      (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 2)] (fun x => f ((coordIso e).symm x)) →
      (coneCoeff β e).IsWeakSolution (-F) u → IsRep e u U →
      ∀ x ∈ ball (0 : RealConeModel κ ι) 1, ∀ H : ℝ, 0 ≤ H →
        (∀ y, dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) < 1 →
          |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct β ι) (ConeProduct.mk y) ^ α) →
        ∀ D : D2Op β ι, ∃ τ : ℝ, |τ| ≤ C * (|f x| + H + ‖u.fst‖) ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
            IntegrableOn (fun y => (D.eval U y - τ) ^ 2) (ball x ρ) ∧
            ∫ y in ball x ρ, (D.eval U y - τ) ^ 2 ≤
              (C * (|f x| + H + ‖u.fst‖) * ρ ^ α) ^ 2 * ρ ^ d := by
  have hH : M9Assembly.M9HessianProvider β e :=
    ⟨hessian_bound hd β hβ e⟩
  exact M9Assembly.m9_schauder_small_radii_of_hessian hd β hβ e hμ1 hμ hα0 hαμ hH

end ConicalKahler.Sobolev

