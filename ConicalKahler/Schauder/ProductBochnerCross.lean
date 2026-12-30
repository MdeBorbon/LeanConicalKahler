module

public import ConicalKahler.Schauder.ProductBochnerAux

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real

namespace ConicalKahler.Sobolev

open RealConeModel
open SwarmM2 SwarmM6

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma integral_factorField_cross_m5 (β : κ → ConeAngle)
    {v : RealConeModel κ ι → ℝ} (hv : BochnerFn β v)
    {f g : κ ⊕ ι} (hfg : f ≠ g) :
    ∫ y, LapF (factorField β f) (factorDiv β f) v y *
        LapF (factorField β g) (factorDiv β g) v y =
      ∫ y, ∑ j : Fin 2, ∑ k : Fin 2,
        (dir (factorField β g k) (dir (factorField β f j) v) y) ^ 2 := by
  obtain ⟨M₀, hM₀⟩ := hv.bounded
  set M : ℝ := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ y ∈ regularModel κ ι,
      |v y| ≤ M ∧ ‖fderiv ℝ v y‖ ≤ M ∧
        ∀ D : D2Op β ι, |D.eval v y| ≤ M := fun y hy =>
    ⟨(hM₀ y hy).1.trans (le_max_left _ _),
      (hM₀ y hy).2.1.trans (le_max_left _ _),
      fun D => ((hM₀ y hy).2.2 D).trans (le_max_left _ _)⟩
  have hB0 : 0 ≤ coneB β := SwarmM6.coneB_nonneg β
  apply SwarmM6.integral_crossField_eq
    (V := factorField β f) (W := factorField β g)
    (dV := factorDiv β f) (dW := factorDiv β g)
    (v := v)
    hv.contDiffOn hv.hasCompactSupport
    (SwarmM6.contDiffOn_factorField β f)
    (SwarmM6.contDiffOn_factorField β g)
    (SwarmM6.contDiffOn_factorDiv β f)
    (SwarmM6.contDiffOn_factorDiv β g)
    (fun j y hy => SwarmM6.divergence_factorField β f j hy)
    (fun k y hy => SwarmM6.divergence_factorField β g k hy)
    (fun j k h hh x hx => SwarmM6.comm_factorField β hfg hx hh j k)
    (fun j k x hx => SwarmM6.dir_factorDiv_eq_zero β hfg hx j k)
    (fun k j x hx => SwarmM6.dir_factorDiv_eq_zero β hfg.symm hx k j)
    (ML := M) (MW := M) (MV := M * coneB β) (Mmix := M * (coneB β) ^ 2)
    (MfV := coneB β) (MfW := coneB β)
    hM0 hM0 (mul_nonneg hM0 hB0) (mul_nonneg hM0 (sq_nonneg _)) hB0 hB0
    (fun y hy => by
      have hv2 : ContDiffAt ℝ 2 v y :=
        (hv.contDiffOn.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
      rw [SwarmM6.LapF_factorField_eq_val β f hv2 hy]
      exact SwarmM6.abs_factorLapVal_le β f hy hv2 (fun D => (hM y hy).2.2 D))
    (fun y hy => by
      have hv2 : ContDiffAt ℝ 2 v y :=
        (hv.contDiffOn.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
      rw [SwarmM6.LapF_factorField_eq_val β g hv2 hy]
      exact SwarmM6.abs_factorLapVal_le β g hy hv2 (fun D => (hM y hy).2.2 D))
    (fun y hy j => SwarmM6.abs_dir_factorField_le β hy hM0 (hM y hy).2.1 f j)
    (fun y hy j k =>
      SwarmM6.abs_mixed_factorField_le β hfg hy hv.contDiffOn hM0
        (fun D => (hM y hy).2.2 D) j k)
    (fun y hy j => SwarmM6.norm_factorField_le β f j hy)
    (fun y hy k => SwarmM6.norm_factorField_le β g k hy)


theorem integral_lap_mul_lap_m5 (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    {v : RealConeModel κ ι → ℝ} (hv : BochnerFn β v) {a b : κ} (hab : a ≠ b) :
    ∫ y, (D2Op.lap a : D2Op β ι).eval v y * (D2Op.lap b : D2Op β ι).eval v y =
      ∫ y, ((D2Op.rr a b hab : D2Op β ι).eval v y ^ 2 +
        ((β a).beta⁻¹ * (D2Op.rθ b a hab.symm : D2Op β ι).eval v y) ^ 2 +
        ((β b).beta⁻¹ * (D2Op.rθ a b hab : D2Op β ι).eval v y) ^ 2 +
        (((β a).beta * (β b).beta)⁻¹ * (D2Op.θθ a b hab : D2Op β ι).eval v y) ^ 2) := by
  have hmain := integral_factorField_cross_m5 β hv
    (f := (Sum.inl a : κ ⊕ ι)) (g := (Sum.inl b : κ ⊕ ι)) (by simp [hab])
  have hL : (∫ y, (D2Op.lap a : D2Op β ι).eval v y * (D2Op.lap b : D2Op β ι).eval v y) =
      ∫ y, LapF (factorField β (.inl a)) (factorDiv β (.inl a)) v y *
        LapF (factorField β (.inl b)) (factorDiv β (.inl b)) v y := by
    refine integral_congr_ae ?_
    filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    have hv2 : ContDiffAt ℝ 2 v y :=
      (hv.contDiffOn.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
    have ha : LapF (factorField β (.inl a)) (factorDiv β (.inl a)) v y =
        (D2Op.lap a : D2Op β ι).eval v y := by
      simpa [factorLapVal] using SwarmM6.LapF_factorField_eq_val β (.inl a) hv2 hy
    have hb : LapF (factorField β (.inl b)) (factorDiv β (.inl b)) v y =
        (D2Op.lap b : D2Op β ι).eval v y := by
      simpa [factorLapVal] using SwarmM6.LapF_factorField_eq_val β (.inl b) hv2 hy
    rw [ha, hb]
  rw [hL, hmain]
  refine integral_congr_ae ?_
  filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
  have hv2 : ContDiffAt ℝ 2 v y :=
    (hv.contDiffOn.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
  have hv2on : ContDiffOn ℝ 2 v (regularModel κ ι) := hv.contDiffOn.of_le (by norm_num)
  have h00 : dir (vfX b) (dir (vfX a) v) y =
      (D2Op.rr a b hab : D2Op β ι).eval v y := by
    have hcomm := SwarmM2.comm_cone_cone β hab hy hv2on (0 : Fin 2) (0 : Fin 2)
    simp only [coneField_zero] at hcomm
    rw [SwarmM6.rr_eval_eq_dir β hab hy hv2]
    exact hcomm.symm
  have h01 : dir (vfY β b) (dir (vfX a) v) y =
      (β b).beta⁻¹ * (D2Op.rθ a b hab : D2Op β ι).eval v y := by
    have hcomm := SwarmM2.comm_cone_cone β hab hy hv2on (0 : Fin 2) (1 : Fin 2)
    simp only [coneField_zero, coneField_one] at hcomm
    rw [SwarmM6.rθ_eval_eq_dir β hab hy hv2, hcomm]
    have hb : (β b).beta ≠ 0 := (β b).pos.ne'
    field_simp [hb]
  have h10 : dir (vfX b) (dir (vfY β a) v) y =
      (β a).beta⁻¹ * (D2Op.rθ b a hab.symm : D2Op β ι).eval v y := by
    rw [SwarmM6.rθ_eval_eq_dir β hab.symm hy hv2]
    have ha : (β a).beta ≠ 0 := (β a).pos.ne'
    field_simp [ha]
  have h11 : dir (vfY β b) (dir (vfY β a) v) y =
      ((β a).beta * (β b).beta)⁻¹ * (D2Op.θθ a b hab : D2Op β ι).eval v y := by
    have hcomm := SwarmM2.comm_cone_cone β hab hy hv2on (1 : Fin 2) (1 : Fin 2)
    simp only [coneField_one] at hcomm
    rw [SwarmM6.θθ_eval_eq_dir β hab hy hv2, hcomm]
    have ha : (β a).beta ≠ 0 := (β a).pos.ne'
    have hb : (β b).beta ≠ 0 := (β b).pos.ne'
    field_simp [ha, hb]
  simp only [Fin.sum_univ_two, factorField_inl, coneField_zero, coneField_one]
  rw [h00, h01, h10, h11]
  ring

theorem integral_lap_mul_ss_m5 (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    {v : RealConeModel κ ι → ℝ} (hv : BochnerFn β v) (a : κ) (i : ι) :
    ∫ y, (D2Op.lap a : D2Op β ι).eval v y * (D2Op.ss i i : D2Op β ι).eval v y =
      ∫ y, ((D2Op.rs a i : D2Op β ι).eval v y ^ 2 +
        ((β a).beta⁻¹ * (D2Op.θs a i : D2Op β ι).eval v y) ^ 2) := by
  have hmain := integral_factorField_cross_m5 β hv
    (f := (Sum.inl a : κ ⊕ ι)) (g := (Sum.inr i : κ ⊕ ι)) (by simp)
  have hL : (∫ y, (D2Op.lap a : D2Op β ι).eval v y * (D2Op.ss i i : D2Op β ι).eval v y) =
      ∫ y, LapF (factorField β (.inl a)) (factorDiv β (.inl a)) v y *
        LapF (factorField β (.inr i)) (factorDiv β (.inr i)) v y := by
    refine integral_congr_ae ?_
    filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    have hv2 : ContDiffAt ℝ 2 v y :=
      (hv.contDiffOn.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
    have ha : LapF (factorField β (.inl a)) (factorDiv β (.inl a)) v y =
        (D2Op.lap a : D2Op β ι).eval v y := by
      simpa [factorLapVal] using SwarmM6.LapF_factorField_eq_val β (.inl a) hv2 hy
    have hi : LapF (factorField β (.inr i)) (factorDiv β (.inr i)) v y =
        (D2Op.ss i i : D2Op β ι).eval v y := by
      simpa [factorLapVal] using SwarmM6.LapF_factorField_eq_val β (.inr i) hv2 hy
    rw [ha, hi]
  rw [hL, hmain]
  refine integral_congr_ae ?_
  filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
  have hv2 : ContDiffAt ℝ 2 v y :=
    (hv.contDiffOn.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
  have hv2on : ContDiffOn ℝ 2 v (regularModel κ ι) := hv.contDiffOn.of_le (by norm_num)
  have h0 : dir (fun _ : RealConeModel κ ι => vfS (κ := κ) i) (dir (vfX a) v) y =
      (D2Op.rs a i : D2Op β ι).eval v y := by
    have hcomm := SwarmM2.comm_cone_eucl β a i hy hv2on (0 : Fin 2) ()
    simp only [coneField_zero, euclField_unit] at hcomm
    rw [SwarmM6.rs_eval_eq_dir β a i hy hv2]
    exact hcomm.symm
  have h1 : dir (fun _ : RealConeModel κ ι => vfS (κ := κ) i) (dir (vfY β a) v) y =
      (β a).beta⁻¹ * (D2Op.θs a i : D2Op β ι).eval v y := by
    have hcomm := SwarmM2.comm_cone_eucl β a i hy hv2on (1 : Fin 2) ()
    simp only [coneField_one, euclField_unit] at hcomm
    rw [SwarmM6.θs_eval_eq_dir β a i hy hv2]
    simp only [vfOfVar] at hcomm ⊢
    rw [hcomm]
    have ha : (β a).beta ≠ 0 := (β a).pos.ne'
    field_simp [ha]
  simp only [Fin.sum_univ_two, factorField_inl, factorField_inr, coneField_zero, coneField_one,
    euclField2_zero, euclField2_one, euclField_unit, SwarmM6.dir_zero_field_fun, Pi.zero_apply]
  rw [h0, h1]
  ring

theorem integral_ss_mul_ss_m5 (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    {v : RealConeModel κ ι → ℝ} (hv : BochnerFn β v) {i j : ι} (hij : i ≠ j) :
    ∫ y, (D2Op.ss i i : D2Op β ι).eval v y * (D2Op.ss j j : D2Op β ι).eval v y =
      ∫ y, (D2Op.ss i j : D2Op β ι).eval v y ^ 2 := by
  have hmain := integral_factorField_cross_m5 β hv
    (f := (Sum.inr i : κ ⊕ ι)) (g := (Sum.inr j : κ ⊕ ι)) (by simp [hij])
  have hL : (∫ y, (D2Op.ss i i : D2Op β ι).eval v y * (D2Op.ss j j : D2Op β ι).eval v y) =
      ∫ y, LapF (factorField β (.inr i)) (factorDiv β (.inr i)) v y *
        LapF (factorField β (.inr j)) (factorDiv β (.inr j)) v y := by
    refine integral_congr_ae ?_
    filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
    have hv2 : ContDiffAt ℝ 2 v y :=
      (hv.contDiffOn.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
    have hi : LapF (factorField β (.inr i)) (factorDiv β (.inr i)) v y =
        (D2Op.ss i i : D2Op β ι).eval v y := by
      simpa [factorLapVal] using SwarmM6.LapF_factorField_eq_val β (.inr i) hv2 hy
    have hj : LapF (factorField β (.inr j)) (factorDiv β (.inr j)) v y =
        (D2Op.ss j j : D2Op β ι).eval v y := by
      simpa [factorLapVal] using SwarmM6.LapF_factorField_eq_val β (.inr j) hv2 hy
    rw [hi, hj]
  rw [hL, hmain]
  refine integral_congr_ae ?_
  filter_upwards [SwarmM6.ae_mem_regularModel (κ := κ) (ι := ι)] with y hy
  have hv2 : ContDiffAt ℝ 2 v y :=
    (hv.contDiffOn.contDiffAt (isOpen_regularModel.mem_nhds hy)).of_le (by norm_num)
  have hv2on : ContDiffOn ℝ 2 v (regularModel κ ι) := hv.contDiffOn.of_le (by norm_num)
  have hss : dir (fun _ : RealConeModel κ ι => vfS (κ := κ) j)
      (dir (fun _ : RealConeModel κ ι => vfS (κ := κ) i) v) y =
      (D2Op.ss i j : D2Op β ι).eval v y := by
    have hcomm := SwarmM2.comm_eucl_eucl β i j hy hv2on () ()
    simp only [euclField_unit] at hcomm
    rw [SwarmM6.ss_eval_eq_dir β i j hy hv2]
    exact hcomm.symm
  simp only [Fin.sum_univ_two, factorField_inr, euclField2_zero, euclField2_one,
    euclField_unit, SwarmM6.dir_zero_field_fun, Pi.zero_apply]
  rw [hss]
  norm_num


end ConicalKahler.Sobolev
