module

public import ConicalKahler.Schauder.Euclid
public import ConicalKahler.Schauder.FlattenTransport
public import ConicalKahler.Schauder.Glue
public import ConicalKahler.Sobolev.FourierModes
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### The pulled-back right-hand side and its local Hölder property -/

def swarmFlatRhs (β : κ → ConeAngle) (b : κ) {ι : Type} [DecidableEq ι] [Fintype ι]
    (f : RealConeModel κ ι → ℝ)
    (z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) : ℝ :=
  f (swarmFlattenInv β b z)

lemma swarmFlatRhs_local_holder {e : RealConeIndex κ ι ≃ Fin d} {β : κ → ConeAngle} {b : κ} (hb : (β b).beta ≤ 1)
    {Ω : Set 𝔼} {α : ℝ} (hα0 : 0 < α) {f : RealConeModel κ ι → ℝ}
    (hf : ∀ y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α)
    {y0 : RealConeModel κ ι} (hy0Ω : y0 ∈ (coordIso e) ⁻¹' Ω)
    (hy0reg : y0 ∈ regularModel κ ι) (hslit : y0.cone b ∈ Complex.slitPlane) :
    ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball (flatten β b y0) r, ∀ z' ∈ ball (flatten β b y0) r,
        |swarmFlatRhs β b f z - swarmFlatRhs β b f z'| ≤ H * ‖z - z'‖ ^ α := by
  obtain ⟨r0, hr0, H0, hH0⟩ := hf y0 ⟨hy0Ω, hy0reg⟩
  obtain ⟨hη, harg⟩ := swarm_planeComplex_flatten_inv_conditions (κ := κ) (ι := ι) (β := β) (b := b) hb hslit
  set z0 : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := flatten β b y0
  have hinv_at : ContDiffAt ℝ 1 (swarmFlattenInv β b) z0 :=
    swarm_contDiffAt_flattenInv (κ := κ) (ι := ι) (β := β) (b := b) hη
  obtain ⟨K, t, ht, hLip⟩ := hinv_at.exists_lipschitzOnWith
  obtain ⟨rK, hrK, hball_t⟩ := Metric.mem_nhds_iff.mp ht
  have hinv_z0 : swarmFlattenInv β b z0 = y0 :=
    swarm_flattenInv_flatten (β := β) (b := b) hb hslit
  have hcont : ContinuousAt (swarmFlattenInv β b) z0 := hinv_at.continuousAt
  have hpre : ∀ᶠ z in 𝓝 z0, swarmFlattenInv β b z ∈ Metric.ball y0 r0 := by
    have hbase : swarmFlattenInv β b z0 ∈ Metric.ball y0 r0 := by
      rw [hinv_z0]; simpa [Metric.mem_ball] using hr0
    exact hcont.tendsto.eventually (Metric.isOpen_ball.mem_nhds hbase)
  obtain ⟨rIn, hrIn, hball_in⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨min rK rIn, lt_min hrK hrIn, ?_⟩
  set H : ℝ := max H0 0 * max 1 ((K : ℝ) ^ α)
  refine ⟨H, ?_⟩
  intro z hz z' hz'
  have hz_t : z ∈ t := hball_t (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hz'_t : z' ∈ t := hball_t (Metric.ball_subset_ball (min_le_left _ _) hz')
  have hz_in : swarmFlattenInv β b z ∈ Metric.ball y0 r0 :=
    hball_in (Metric.ball_subset_ball (min_le_right _ _) hz)
  have hz'_in : swarmFlattenInv β b z' ∈ Metric.ball y0 r0 :=
    hball_in (Metric.ball_subset_ball (min_le_right _ _) hz')
  have hhold := hH0 _ hz_in _ hz'_in
  change |f (swarmFlattenInv β b z) - f (swarmFlattenInv β b z')| ≤
    H * ‖z - z'‖ ^ α
  have hlip : ‖swarmFlattenInv β b z - swarmFlattenInv β b z'‖ ≤
      (K : ℝ) * ‖z - z'‖ := by
    have h := hLip.dist_le_mul z hz_t z' hz'_t
    simpa [dist_eq_norm] using h
  have hlip_pow : ‖swarmFlattenInv β b z - swarmFlattenInv β b z'‖ ^ α ≤
      ((K : ℝ) ^ α) * ‖z - z'‖ ^ α := by
    have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
    have h1 : ‖swarmFlattenInv β b z - swarmFlattenInv β b z'‖ ^ α ≤
        ((K : ℝ) * ‖z - z'‖) ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) hlip hα0.le
    have h2 : ((K : ℝ) * ‖z - z'‖) ^ α = (K : ℝ) ^ α * ‖z - z'‖ ^ α :=
      Real.mul_rpow hK0 (norm_nonneg _)
    exact h1.trans_eq h2
  have hHnonneg : 0 ≤ max H0 0 := le_max_right _ _
  have hH0le : H0 ≤ max H0 0 := le_max_left _ _
  have hmax1 : (0 : ℝ) ≤ max 1 ((K : ℝ) ^ α) := le_trans zero_le_one (le_max_left _ _)
  have hpow_nonneg : 0 ≤ ‖z - z'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
  calc |f (swarmFlattenInv β b z) - f (swarmFlattenInv β b z')|
      ≤ H0 * ‖swarmFlattenInv β b z - swarmFlattenInv β b z'‖ ^ α := hhold
    _ ≤ (max H0 0) * (((K : ℝ) ^ α) * ‖z - z'‖ ^ α) := by
        refine mul_le_mul ?_ hlip_pow (Real.rpow_nonneg (norm_nonneg _) α) hHnonneg
        exact hH0le
    _ ≤ (max H0 0) * (max 1 ((K : ℝ) ^ α) * ‖z - z'‖ ^ α) := by
        refine mul_le_mul_of_nonneg_left ?_ hHnonneg
        exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg (norm_nonneg _) α)
    _ = H * ‖z - z'‖ ^ α := by ring


/-! ### Local quasi-measure-preservation and pullback of a representative -/

lemma swarm_quasiMeasurePreserving_swarmPhi {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1) {O : Set 𝔼} (hO : IsOpen O)
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    (hO' : IsOpen (swarmPhi e β b e' '' O)) :
    MeasureTheory.Measure.QuasiMeasurePreserving (swarmPhi e β b e')
      (volume.restrict O) (volume.restrict (swarmPhi e β b e' '' O)) := by
  set O' : Set 𝔼 := swarmPhi e β b e' '' O
  have hfmeas : Measurable (swarmPhi e β b e') := swarm_measurable_swarmPhi β b e'
  have hfdiff : ∀ x ∈ O, DifferentiableAt ℝ (swarmPhi e β b e') x := by
    intro x hx
    exact (swarm_contDiffAt_swarmPhi (e := e) (e' := e') (β := β) (b := b)
      (hsO x hx) (n := 1)).differentiableAt (by norm_num)
  have hgdiff : ∀ z ∈ O', DifferentiableAt ℝ (swarmPsi e β b e') z := by
    intro z hz
    rcases hz with ⟨x, hxO, rfl⟩
    have hy : ((coordIso e).symm x).cone b ∈ Complex.slitPlane := hsO x hxO
    have hη : swarmPlaneComplex (κ := κ) (ι := ι) b
        ((coordIso e').symm (swarmPhi e β b e' x)) ∈ Complex.slitPlane := by
      rw [swarm_coord_symm_swarmPhi]
      exact (swarm_planeComplex_flatten_inv_conditions (κ := κ) (ι := ι) hb hy).1
    exact (swarm_contDiffAt_swarmPsi (e := e) (e' := e') (β := β) (b := b)
      hη (n := 1)).differentiableAt (by norm_num)
  have hleft : ∀ x ∈ O, swarmPsi e β b e' (swarmPhi e β b e' x) = x := by
    intro x hx
    exact swarmPsi_swarmPhi (e := e) (β := β) (b := b) (e' := e') hb (hsO x hx)
  have hgO : MapsTo (swarmPsi e β b e') O' O := by
    intro z hz
    rcases hz with ⟨x, hxO, rfl⟩
    rw [hleft x hxO]
    exact hxO
  have hfO : MapsTo (swarmPhi e β b e') O O' := by
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hfg : ∀ y ∈ O', swarmPhi e β b e' (swarmPsi e β b e' y) = y := by
    intro y hy
    rcases hy with ⟨x, hxO, rfl⟩
    rw [hleft x hxO]
  have hginj : InjOn (swarmPsi e β b e') O' := by
    intro y1 hy1 y2 hy2 heq
    rw [← hfg y1 hy1, ← hfg y2 hy2, heq]
  have hgf : ∀ x ∈ O, swarmPsi e β b e' (swarmPhi e β b e' x) = x := hleft
  exact swarm_quasiMeasurePreserving_of_inv hO hO' hfmeas hfdiff hgdiff hginj hfO hgO hfg hgf

lemma swarm_local_pullback {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    {O : Set 𝔼} (hO : IsOpen O) (hO' : IsOpen (swarmPhi e β b e' '' O))
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {v : L2Pair volume O} {v' : L2Pair volume (swarmPhi e β b e' '' O)}
    (hv'ae : ∀ᵐ x ∂volume.restrict O, v'.fst (swarmPhi e β b e' x) = v.fst x)
    {U' : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) → ℝ}
    (hU' : IsRep e' v' U')
    {n : WithTop ℕ∞}
    (hU'reg : ContDiffOn ℝ n U' ((coordIso e') ⁻¹' (swarmPhi e β b e' '' O) ∩
      regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)))
    (hQMP : MeasureTheory.Measure.QuasiMeasurePreserving (swarmPhi e β b e')
      (volume.restrict O) (volume.restrict (swarmPhi e β b e' '' O))) :
    ContDiffOn ℝ n (fun z => U' (flatten β b z))
        ((coordIso e) ⁻¹' O ∩ regularModel κ ι) ∧
      (fun x : 𝔼 => U' (flatten β b ((coordIso e).symm x))) =ᵐ[volume.restrict O]
        v.fst := by
  constructor
  · intro z hz
    rcases hz with ⟨hzO, hzreg⟩
    have hxO : coordIso e z ∈ O := hzO
    have hsymm : (coordIso e).symm (coordIso e z) = z :=
      LinearIsometryEquiv.symm_apply_apply (coordIso e) z
    have hsz : z.cone b ∈ Complex.slitPlane := by
      have := hsO (coordIso e z) hxO
      rwa [hsymm] at this
    have hflat_at : ContDiffAt ℝ n (flatten β b) z := swarm_contDiffAt_flatten hsz
    have hmemO' : flatten β b z ∈ (coordIso e') ⁻¹' (swarmPhi e β b e' '' O) ∩
        regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2) := by
      refine ⟨?_, swarm_flatten_mem_regularModel hzreg⟩
      change coordIso e' (flatten β b z) ∈ swarmPhi e β b e' '' O
      refine ⟨coordIso e z, hxO, ?_⟩
      simp [swarmPhi]
    have hopen' : IsOpen ((coordIso e') ⁻¹' (swarmPhi e β b e' '' O) ∩
        regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) :=
      (hO'.preimage (coordIso e').continuous).inter isOpen_regularModel
    have hUat : ContDiffAt ℝ n U' (flatten β b z) :=
      hU'reg.contDiffAt (hopen'.mem_nhds hmemO')
    exact (hUat.comp z hflat_at).contDiffWithinAt
  · have h1 := hQMP.ae_eq_comp hU'.ae_eq
    filter_upwards [h1, hv'ae] with x hx1 hx2
    have hcx := swarm_coord_symm_swarmPhi (e := e) (β := β) (b := b) (e' := e') x
    -- hx1 : v'.fst (Φ x) = U' ((coordIso e').symm (Φ x))
    change U' (flatten β b ((coordIso e).symm x)) = v.fst x
    rw [← hcx]
    exact hx1.symm.trans (by
      -- hx2 has v'.fst (Φ x) = v.fst x
      exact hx2)


lemma swarm_measurable_planeComplex (b : κ) :
    Measurable (swarmPlaneComplex (κ := κ) (ι := ι) b) := by
  have h0 : Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      z.eucl (Sum.inr (0 : Fin 2))) := swarm_measurable_eucl (Sum.inr (0 : Fin 2))
  have h1 : Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      z.eucl (Sum.inr (1 : Fin 2))) := swarm_measurable_eucl (Sum.inr (1 : Fin 2))
  have hpair : Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      (z.eucl (Sum.inr (0 : Fin 2)), z.eucl (Sum.inr (1 : Fin 2)))) := h0.prodMk h1
  have hlin : Measurable (fun p : ℝ × ℝ => Complex.equivRealProdCLM.symm p) :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap).continuous.measurable
  have hcomp := hlin.comp hpair
  convert hcomp using 1
  funext z
  apply Complex.ext <;> simp [swarmPlaneComplex, Complex.equivRealProdCLM_symm_apply]

lemma swarm_measurable_flattenInv (β : κ → ConeAngle) (b : κ) :
    Measurable (swarmFlattenInv (ι := ι) β b) := by
  let e := MeasurableEquiv.toLp 2 (RealConeIndex κ ι → ℝ)
  have hcomp : Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      (WithLp.ofLp (swarmFlattenInv β b z) : RealConeIndex κ ι → ℝ)) := by
    refine measurable_pi_iff.mpr fun q => ?_
    rcases q with ⟨k, a⟩ | j
    · fin_cases k
      · change Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
            ((swarmFlattenInv β b z).cone a).re)
        by_cases ha : a = b
        · subst a
          have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((swarmFlattenInv β b z).cone b).re) =
              fun z => (develop ((β b).beta)⁻¹
                (swarmPlaneComplex (κ := κ) (ι := ι) b z)).re := by
            funext z; simp
          rw [hcongr]
          exact Complex.measurable_re.comp
            ((swarm_measurable_develop ((β b).beta)⁻¹).comp
              (swarm_measurable_planeComplex (κ := κ) (ι := ι) b))
        · have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((swarmFlattenInv β b z).cone a).re) =
              fun z => (z.cone ⟨a, ha⟩).re := by
            funext z; simp [swarmFlattenInv, ha]
          rw [hcongr]
          exact Complex.measurable_re.comp (swarm_measurable_cone (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2) ⟨a, ha⟩)
      · change Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
            ((swarmFlattenInv β b z).cone a).im)
        by_cases ha : a = b
        · subst a
          have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((swarmFlattenInv β b z).cone b).im) =
              fun z => (develop ((β b).beta)⁻¹
                (swarmPlaneComplex (κ := κ) (ι := ι) b z)).im := by
            funext z; simp
          rw [hcongr]
          exact Complex.measurable_im.comp
            ((swarm_measurable_develop ((β b).beta)⁻¹).comp
              (swarm_measurable_planeComplex (κ := κ) (ι := ι) b))
        · have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
                ((swarmFlattenInv β b z).cone a).im) =
              fun z => (z.cone ⟨a, ha⟩).im := by
            funext z; simp [swarmFlattenInv, ha]
          rw [hcongr]
          exact Complex.measurable_im.comp (swarm_measurable_cone (κ := {a : κ // a ≠ b}) (ι := ι ⊕ Fin 2) ⟨a, ha⟩)
    · change Measurable (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
          (swarmFlattenInv β b z).eucl j)
      have hcongr : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
            (swarmFlattenInv β b z).eucl j) = fun z => z.eucl (Sum.inl j) := by
        funext z; simp
      rw [hcongr]
      exact swarm_measurable_eucl (Sum.inl j)
  have hEq : (fun z : RealConeModel {a : κ // a ≠ b} (ι ⊕ Fin 2) =>
      e (WithLp.ofLp (swarmFlattenInv β b z))) = swarmFlattenInv β b := by
    funext z; rfl
  rw [← hEq]
  exact e.measurable.comp hcomp

lemma swarm_measurable_swarmPsi {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d} :
    Measurable (swarmPsi e β b e') := by
  have hL1 : Measurable (coordIso e').symm := (coordIso e').symm.continuous.measurable
  have hL2 : Measurable (coordIso e) := (coordIso e).continuous.measurable
  exact hL2.comp ((swarm_measurable_flattenInv (κ := κ) (ι := ι) β b).comp hL1)

lemma swarm_quasiMeasurePreserving_swarmPsi {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ}
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    (hb : (β b).beta ≤ 1) {O : Set 𝔼} (hO : IsOpen O)
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    (hO' : IsOpen (swarmPhi e β b e' '' O)) :
    MeasureTheory.Measure.QuasiMeasurePreserving (swarmPsi e β b e')
      (volume.restrict (swarmPhi e β b e' '' O)) (volume.restrict O) := by
  set O' : Set 𝔼 := swarmPhi e β b e' '' O
  have hfmeas : Measurable (swarmPsi e β b e') := swarm_measurable_swarmPsi
  have hfdiff : ∀ z ∈ O', DifferentiableAt ℝ (swarmPsi e β b e') z := by
    intro z hz
    rcases hz with ⟨x, hxO, rfl⟩
    have hy : ((coordIso e).symm x).cone b ∈ Complex.slitPlane := hsO x hxO
    have hη : swarmPlaneComplex (κ := κ) (ι := ι) b
        ((coordIso e').symm (swarmPhi e β b e' x)) ∈ Complex.slitPlane := by
      rw [swarm_coord_symm_swarmPhi]
      exact (swarm_planeComplex_flatten_inv_conditions (κ := κ) (ι := ι) hb hy).1
    exact (swarm_contDiffAt_swarmPsi (e := e) (e' := e') (β := β) (b := b)
      hη (n := 1)).differentiableAt (by norm_num)
  have hgdiff : ∀ x ∈ O, DifferentiableAt ℝ (swarmPhi e β b e') x := by
    intro x hx
    exact (swarm_contDiffAt_swarmPhi (e := e) (e' := e') (β := β) (b := b)
      (hsO x hx) (n := 1)).differentiableAt (by norm_num)
  have hleft : ∀ x ∈ O, swarmPsi e β b e' (swarmPhi e β b e' x) = x := by
    intro x hx
    exact swarmPsi_swarmPhi (e := e) (β := β) (b := b) (e' := e') hb (hsO x hx)
  have hginj : InjOn (swarmPhi e β b e') O := by
    intro x1 hx1 x2 hx2 heq
    rw [← hleft x1 hx1, ← hleft x2 hx2, heq]
  have hfO : MapsTo (swarmPsi e β b e') O' O := by
    intro z hz
    rcases hz with ⟨x, hxO, rfl⟩
    rw [hleft x hxO]
    exact hxO
  have hgO : MapsTo (swarmPhi e β b e') O O' := by
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hfg : ∀ y ∈ O, swarmPsi e β b e' (swarmPhi e β b e' y) = y := hleft
  have hgf : ∀ z ∈ O', swarmPhi e β b e' (swarmPsi e β b e' z) = z := by
    intro z hz
    rcases hz with ⟨x, hxO, rfl⟩
    rw [hleft x hxO]
  exact swarm_quasiMeasurePreserving_of_inv hO' hO hfmeas hfdiff hgdiff hginj hfO hgO
    hfg hgf


set_option maxHeartbeats 1000000 in
lemma swarm_flatRhs_holder_on_image {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ} (hb : (β b).beta ≤ 1)
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    {Ω : Set 𝔼} {O : Set 𝔼} (hOΩ : O ⊆ Ω)
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {α : ℝ} (hα0 : 0 < α) {f : RealConeModel κ ι → ℝ}
    (hf : ∀ y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α) :
    ∀ z ∈ (coordIso e') ⁻¹' (swarmPhi e β b e' '' O) ∩
        regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2),
      ∃ r > 0, ∃ H : ℝ,
        ∀ z₁ ∈ ball z r, ∀ z₂ ∈ ball z r,
          |swarmFlatRhs β b f z₁ - swarmFlatRhs β b f z₂| ≤ H * ‖z₁ - z₂‖ ^ α := by
  intro z hz
  rcases hz with ⟨hzO', hzreg'⟩
  rcases hzO' with ⟨xE, hxO, hxeq⟩
  set y0 : RealConeModel κ ι := (coordIso e).symm xE
  have hzflat : flatten β b y0 = z := by
    have := congrArg (coordIso e').symm hxeq
    simpa [swarm_coord_symm_swarmPhi, y0] using this
  have hy0Ω : y0 ∈ (coordIso e) ⁻¹' Ω := by
    rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
    exact hOΩ hxO
  have hslit : y0.cone b ∈ Complex.slitPlane := hsO xE hxO
  have hy0reg : y0 ∈ regularModel κ ι := by
    intro a
    by_cases ha : a = b
    · subst a
      exact Complex.slitPlane_ne_zero hslit
    · have hne : z.cone ⟨a, ha⟩ ≠ 0 := hzreg' ⟨a, ha⟩
      have hrewrite : y0.cone a = z.cone ⟨a, ha⟩ := by
        rw [← hzflat, flatten_cone]
      rw [hrewrite]
      exact hne
  obtain ⟨r, hr, H, hH⟩ :=
    swarmFlatRhs_local_holder (e := e) (κ := κ) (ι := ι) (β := β) (b := b) hb hα0 hf
      hy0Ω hy0reg hslit
  refine ⟨r, hr, H, ?_⟩
  intro z₁ hz₁ z₂ hz₂
  have hz₁' : z₁ ∈ ball (flatten β b y0) r := by rwa [hzflat]
  have hz₂' : z₂ ∈ ball (flatten β b y0) r := by rwa [hzflat]
  exact hH z₁ hz₁' z₂ hz₂' 

lemma swarm_flatRhs_ae {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ} (hb : (β b).beta ≤ 1)
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : RealConeModel κ ι → ℝ}
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {O : Set 𝔼} (hO : IsOpen O) (hO' : IsOpen (swarmPhi e β b e' '' O))
    (hOΩ : O ⊆ Ω)
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {F' : Lp ℝ 2 (volume.restrict (swarmPhi e β b e' '' O))}
    (hF'ae : ∀ᵐ x ∂volume.restrict O, F' (swarmPhi e β b e' x) = F x) :
    (F' : 𝔼 → ℝ) =ᵐ[volume.restrict (swarmPhi e β b e' '' O)]
      fun z => swarmFlatRhs β b f ((coordIso e').symm z) := by
  have hQMP := swarm_quasiMeasurePreserving_swarmPsi (e := e) (β := β) (b := b)
    (e' := e') hb hO hsO hO'
  have hgood : ∀ᵐ x ∂volume.restrict O,
      (F' (swarmPhi e β b e' x) = F x ∧
        F x = f ((coordIso e).symm x)) := by
    filter_upwards [hF'ae, ae_restrict_of_ae_restrict_of_subset hOΩ hF] with x h1 h2
    exact ⟨h1, h2⟩
  have hpull := hQMP.ae hgood
  filter_upwards [hpull, ae_restrict_mem hO'.measurableSet] with z hz hzO'
  rcases hzO' with ⟨x, hxO, hxeq⟩
  have hleftx : swarmPsi e β b e' (swarmPhi e β b e' x) = x :=
    swarmPsi_swarmPhi (e := e) (β := β) (b := b) (e' := e') hb (hsO x hxO)
  have hright : swarmPhi e β b e' (swarmPsi e β b e' z) = z := by
    rw [← hxeq, hleftx]
  have hFpz : (F' : 𝔼 → ℝ) z = (F : 𝔼 → ℝ) (swarmPsi e β b e' z) := by
    calc (F' : 𝔼 → ℝ) z
        = (F' : 𝔼 → ℝ) (swarmPhi e β b e' (swarmPsi e β b e' z)) := by
            rw [hright]
      _ = (F : 𝔼 → ℝ) (swarmPsi e β b e' z) := hz.1
  rw [hFpz, hz.2]
  simp [swarmFlatRhs, swarmPsi]


lemma swarm_flatten_prepare [NeZero d] {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ} (hb : (β b).beta ≤ 1)
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {F : Lp ℝ 2 (volume.restrict Ω)}
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    {y : RealConeModel κ ι} (hyΩ : y ∈ (coordIso e) ⁻¹' Ω)
    (hyslit : y.cone b ∈ Complex.slitPlane) :
    ∃ r : ℝ, 0 < r ∧
      ∃ (F' : Lp ℝ 2 (volume.restrict
          (swarmPhi e β b e' '' Metric.ball (coordIso e y) r)))
        (v' : L2Pair volume
          (swarmPhi e β b e' '' Metric.ball (coordIso e y) r)),
        Metric.ball (coordIso e y) r ⊆ Ω ∧
        (∀ x ∈ Metric.ball (coordIso e y) r,
          ((coordIso e).symm x).cone b ∈ Complex.slitPlane) ∧
        IsOpen (swarmPhi e β b e' '' Metric.ball (coordIso e y) r) ∧
        (coneCoeff (fun a : {a : κ // a ≠ b} => β a.1) e').IsWeakSolution F' v' ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball (coordIso e y) r),
          F' (swarmPhi e β b e' x) = F x) ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball (coordIso e y) r),
          v'.fst (swarmPhi e β b e' x) = v.fst x) ∧
        MeasureTheory.Measure.QuasiMeasurePreserving (swarmPhi e β b e')
          (volume.restrict (Metric.ball (coordIso e y) r))
          (volume.restrict (swarmPhi e β b e' '' Metric.ball (coordIso e y) r)) ∧
        MeasureTheory.Measure.QuasiMeasurePreserving (swarmPsi e β b e')
          (volume.restrict (swarmPhi e β b e' '' Metric.ball (coordIso e y) r))
          (volume.restrict (Metric.ball (coordIso e y) r)) := by
  have hopen : IsOpen ((coordIso e) ⁻¹' Ω ∩ {z : RealConeModel κ ι | z.cone b ∈ Complex.slitPlane}) :=
    (hΩ.preimage (coordIso e).continuous).inter
      (Complex.isOpen_slitPlane.preimage (RealConeModel.continuous_cone b))
  have hmem : y ∈ (coordIso e) ⁻¹' Ω ∩ {z : RealConeModel κ ι | z.cone b ∈ Complex.slitPlane} :=
    ⟨hyΩ, hyslit⟩
  obtain ⟨r, hr, hballsub⟩ := Metric.isOpen_iff.mp hopen y hmem
  set O : Set 𝔼 := Metric.ball (coordIso e y) r with hOdef
  have hO : IsOpen O := Metric.isOpen_ball
  have hpreO : (coordIso e) ⁻¹' O = Metric.ball y r := by
    rw [hOdef]
    exact swarm_preimage_ball_coordIso e y r
  have hOΩ : O ⊆ Ω := by
    intro x hx
    have hx'm : (coordIso e).symm x ∈ Metric.ball y r := by
      have hxpre : (coordIso e).symm x ∈ (coordIso e) ⁻¹' O := by
        simp [LinearIsometryEquiv.symm_apply_apply, hx]
      rwa [hpreO] at hxpre
    have hsub := hballsub hx'm
    have h := hsub.1
    rwa [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply] at h
  have hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane := by
    intro x hx
    have hx'm : (coordIso e).symm x ∈ Metric.ball y r := by
      have hxpre : (coordIso e).symm x ∈ (coordIso e) ⁻¹' O := by
        simp [LinearIsometryEquiv.symm_apply_apply, hx]
      rwa [hpreO] at hxpre
    exact (hballsub hx'm).2
  let vO : L2Pair volume O := L2Pair.restrict hOΩ v
  let FO : Lp ℝ 2 (volume.restrict O) := restrictLp hOΩ F
  have hvO : (coneCoeff β e).IsWeakSolution FO vO := hv.restrict hOΩ
  obtain ⟨hO', hinj, F', v', hv', hF'ae, hv'ae, hFnorm, hvnorm⟩ :=
    flatten_transport (Ω := O) β b hb e e' hO hsO hvO (swarmPhi e β b e') (fun x => rfl)
  -- adjust a.e. equalities to global F and v
  have hFae : ∀ᵐ x ∂volume.restrict O, F' (swarmPhi e β b e' x) = F x := by
    filter_upwards [hF'ae, restrictLp_ae hOΩ F] with x h1 h2
    exact h1.trans h2
  have hvae : ∀ᵐ x ∂volume.restrict O, v'.fst (swarmPhi e β b e' x) = v.fst x := by
    filter_upwards [hv'ae, restrictLp_ae hOΩ v.fst] with x h1 h2
    exact h1.trans h2
  have hQΦ := swarm_quasiMeasurePreserving_swarmPhi (e := e) (β := β) (b := b)
    (e' := e') hb hO hsO hO'
  have hQΨ := swarm_quasiMeasurePreserving_swarmPsi (e := e) (β := β) (b := b)
    (e' := e') hb hO hsO hO'
  exact ⟨r, hr, F', v', by simpa [O] using hOΩ, by simpa [O] using hsO,
    by simpa [O] using hO', hv', hFae, hvae, by simpa [O] using hQΦ,
    by simpa [O] using hQΨ⟩

lemma swarm_flatRhs_smooth_on_image {e : RealConeIndex κ ι ≃ Fin d}
    {β : κ → ConeAngle} {b : κ} (hb : (β b).beta ≤ 1)
    {e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d}
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : RealConeModel κ ι → ℝ}
    (hf : ContDiffOn ℝ ∞ f ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι))
    {O : Set 𝔼} (hOΩ : O ⊆ Ω)
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane) :
    ContDiffOn ℝ ∞ (swarmFlatRhs β b f)
      ((coordIso e') ⁻¹' (swarmPhi e β b e' '' O) ∩
        regularModel {a : κ // a ≠ b} (ι ⊕ Fin 2)) := by
  intro z hz
  rcases hz with ⟨hzO', hzreg'⟩
  rcases hzO' with ⟨xE, hxO, hxeq⟩
  set y0 : RealConeModel κ ι := (coordIso e).symm xE
  have hzflat : flatten β b y0 = z := by
    have := congrArg (coordIso e').symm hxeq
    simpa [swarm_coord_symm_swarmPhi, y0] using this
  have hy0Ω : y0 ∈ (coordIso e) ⁻¹' Ω := by
    rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
    exact hOΩ hxO
  have hslit : y0.cone b ∈ Complex.slitPlane := hsO xE hxO
  have hy0reg : y0 ∈ regularModel κ ι := by
    intro a
    by_cases ha : a = b
    · subst a
      exact Complex.slitPlane_ne_zero hslit
    · have hne : z.cone ⟨a, ha⟩ ≠ 0 := hzreg' ⟨a, ha⟩
      have hrewrite : y0.cone a = z.cone ⟨a, ha⟩ := by
        rw [← hzflat, flatten_cone]
      rw [hrewrite]
      exact hne
  have hη : swarmPlaneComplex (κ := κ) (ι := ι) b z ∈ Complex.slitPlane := by
    rw [← hzflat]
    exact (swarm_planeComplex_flatten_inv_conditions (κ := κ) (ι := ι) hb hslit).1
  have hflat_inv_at : ContDiffAt ℝ ∞ (swarmFlattenInv β b) z :=
    swarm_contDiffAt_flattenInv (κ := κ) (ι := ι) (β := β) (b := b) hη
  have hflatval : swarmFlattenInv β b z = y0 := by
    rw [← hzflat]
    exact swarm_flattenInv_flatten (β := β) (b := b) hb hslit
  have hopen : IsOpen ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι) :=
    (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel
  have hfat : ContDiffAt ℝ ∞ f (swarmFlattenInv β b z) := by
    rw [hflatval]
    exact hf.contDiffAt (hopen.mem_nhds ⟨hy0Ω, hy0reg⟩)
  have hcomp : ContDiffAt ℝ ∞ (fun z' => f (swarmFlattenInv β b z')) z :=
    hfat.comp z hflat_inv_at
  exact hcomp.contDiffWithinAt

/-! ### Coordinate and rotation helpers for the induction (added by m8). -/

lemma swarm_card_cone_ne {κ : Type} [Fintype κ] [DecidableEq κ] (b : κ) :
    Fintype.card {a : κ // a ≠ b} = Fintype.card κ - 1 := by
  classical
  rw [Fintype.card_subtype_compl (fun a => a = b)]
  simp

lemma swarm_flattenIndexEquiv {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ} (b : κ)
    (e : RealConeIndex κ ι ≃ Fin d) :
    Nonempty (RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d) := by
  classical
  have hecard := Fintype.card_congr e
  have hκ : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨b⟩
  have hsub : Fintype.card {a : κ // a ≠ b} = Fintype.card κ - 1 :=
    swarm_card_cone_ne b
  have hnew : Fintype.card (RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2)) = d := by
    simp only [RealConeIndex, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin] at hecard ⊢
    rw [hsub] at *
    simp only [Fintype.card_sum, Fintype.card_fin] at *
    omega
  exact ⟨Fintype.equivFinOfCardEq hnew⟩

lemma swarm_exp_neg_arg_mul (w : ℂ) :
    Complex.exp ((-Complex.arg w : ℝ) * Complex.I) * w = (‖w‖ : ℂ) := by
  have h : Complex.exp ((-Complex.arg w : ℝ) * Complex.I) *
      Complex.exp ((Complex.arg w : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hz : (-Complex.arg w : ℝ) * Complex.I + (Complex.arg w : ℝ) * Complex.I = 0 := by
      push_cast
      ring
    rw [hz, Complex.exp_zero]
  calc
    Complex.exp ((-Complex.arg w : ℝ) * Complex.I) * w =
        Complex.exp ((-Complex.arg w : ℝ) * Complex.I) *
          ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℝ) * Complex.I)) := by
      rw [Complex.norm_mul_exp_arg_mul_I]
    _ = (‖w‖ : ℂ) * (Complex.exp ((-Complex.arg w : ℝ) * Complex.I) *
          Complex.exp ((Complex.arg w : ℝ) * Complex.I)) := by ring
    _ = (‖w‖ : ℂ) := by rw [h, mul_one]

lemma swarm_coneRot_neg_arg_mem_slitPlane {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (b : κ) {y : RealConeModel κ ι}
    (hy : y.cone b ≠ 0) :
    (coneRot b (-Complex.arg (y.cone b)) y).cone b ∈ Complex.slitPlane := by
  rw [coneRot_apply, cone_coneRotₗ]
  simp only
  rw [swarm_exp_neg_arg_mul]
  exact Complex.ofReal_mem_slitPlane.mpr (norm_pos_iff.mpr hy)

lemma swarm_coordIso_symm_rotE {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ}
    (e : RealConeIndex κ ι ≃ Fin d) (a : κ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (coordIso e).symm (rotE e a t x) = coneRot a t ((coordIso e).symm x) := by
  simp [rotE_apply]

lemma swarm_coordIso_symm_rotE_symm {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {d : ℕ}
    (e : RealConeIndex κ ι ≃ Fin d) (a : κ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (coordIso e).symm ((rotE e a t).symm x) = coneRot a (-t) ((coordIso e).symm x) := by
  rw [rotE_symm]
  exact swarm_coordIso_symm_rotE e a (-t) x

lemma swarm_regularModel_coneRot {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {a : κ} (t : ℝ)
    {y : RealConeModel κ ι} (hy : y ∈ regularModel κ ι) :
    coneRot a t y ∈ regularModel κ ι := by
  intro b
  by_cases h : b = a
  · subst b
    simp [coneRot_apply, hy a]
  · simp [coneRot_apply, h, hy b]

lemma swarm_regularModel_coneRot_iff {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (a : κ) (t : ℝ) (y : RealConeModel κ ι) :
    coneRot a t y ∈ regularModel κ ι ↔ y ∈ regularModel κ ι := by
  constructor
  · intro h
    have h' := swarm_regularModel_coneRot (a := a) (-t) h
    rw [coneRot_add, neg_add_cancel] at h'
    simpa [coneRot_apply, coneRotₗ_zero] using h'
  · exact swarm_regularModel_coneRot t

/-! ### Transport of right-hand sides and representatives by cone rotations. -/

def SwarmLocalHolder {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (α : ℝ)
    (f : RealConeModel κ ι → ℝ) : Prop :=
  ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
    ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α

lemma swarmLocalHolder_coneRot {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} {α : ℝ}
    {f : RealConeModel κ ι → ℝ} (hf : SwarmLocalHolder e (Ω := Ω) α f) (a : κ) (t : ℝ) :
    SwarmLocalHolder e (Ω := rotE e a t ⁻¹' Ω) α (fun y => f (coneRot (ι := ι) a t y)) := by
  intro y hy
  have hyΩ : coneRot (ι := ι) a t y ∈ coordIso e ⁻¹' Ω := by
    change coordIso e (coneRot (ι := ι) a t y) ∈ Ω
    have hy' : rotE e a t (coordIso e y) ∈ Ω := hy.1
    simpa [rotE_apply] using hy'
  have hyreg : coneRot (ι := ι) a t y ∈ regularModel κ ι :=
    (swarm_regularModel_coneRot_iff a t y).mpr hy.2
  obtain ⟨r, hr, H, hH⟩ := hf (coneRot (ι := ι) a t y) ⟨hyΩ, hyreg⟩
  refine ⟨r, hr, H, ?_⟩
  intro z hz z' hz'
  have hzmap : coneRot (ι := ι) a t z ∈ Metric.ball (coneRot (ι := ι) a t y) r := by
    rw [Metric.mem_ball, (coneRot (ι := ι) a t).dist_map]
    exact Metric.mem_ball.mp hz
  have hz'map : coneRot (ι := ι) a t z' ∈ Metric.ball (coneRot (ι := ι) a t y) r := by
    rw [Metric.mem_ball, (coneRot (ι := ι) a t).dist_map]
    exact Metric.mem_ball.mp hz'
  have h := hH (coneRot (ι := ι) a t z) hzmap (coneRot (ι := ι) a t z') hz'map
  have hnorm : ‖coneRot (ι := ι) a t z - coneRot (ι := ι) a t z'‖ = ‖z - z'‖ := by
    rw [← (coneRot (ι := ι) a t).map_sub, (coneRot (ι := ι) a t).norm_map]
  rw [hnorm] at h
  exact h

set_option maxHeartbeats 1000000 in
lemma swarmContDiffOn_coneRot {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {n : WithTop ℕ∞}
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} {f : RealConeModel κ ι → ℝ}
    (hf : ContDiffOn ℝ n f (coordIso e ⁻¹' Ω ∩ regularModel κ ι)) (a : κ) (t : ℝ) :
    ContDiffOn ℝ n (fun y => f (coneRot (ι := ι) a t y))
      (coordIso e ⁻¹' (rotE e a t ⁻¹' Ω) ∩ regularModel κ ι) := by
  have hmaps : Set.MapsTo (coneRot (ι := ι) a t)
      (coordIso e ⁻¹' (rotE e a t ⁻¹' Ω) ∩ regularModel κ ι)
      (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
    intro y hy
    have hyΩ : coneRot (ι := ι) a t y ∈ coordIso e ⁻¹' Ω := by
      change coordIso e (coneRot (ι := ι) a t y) ∈ Ω
      have hy' : rotE e a t (coordIso e y) ∈ Ω := hy.1
      simpa [rotE_apply] using hy'
    exact ⟨hyΩ, (swarm_regularModel_coneRot_iff a t y).mpr hy.2⟩
  have h := ContDiffOn.comp (n := n)
    (s := coordIso e ⁻¹' (rotE e a t ⁻¹' Ω) ∩ regularModel κ ι)
    (t := coordIso e ⁻¹' Ω ∩ regularModel κ ι)
    (g := f) (f := coneRot (ι := ι) a t) hf
    (show ContDiffOn ℝ n (coneRot (ι := ι) a t)
      (coordIso e ⁻¹' (rotE e a t ⁻¹' Ω) ∩ regularModel κ ι) from
      (LinearIsometryEquiv.contDiff (n := n) (coneRot (ι := ι) a t)).contDiffOn) hmaps
  simpa only [Function.comp_def] using h

lemma swarm_isoLp_ae_rotE {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d]
    (e : RealConeIndex κ ι ≃ Fin d) {a : κ} {t : ℝ} {Ω Ω' : Set 𝔼} (hΩ : IsOpen Ω)
    (hΩ' : rotE e a t ⁻¹' Ω = Ω') {f : RealConeModel κ ι → ℝ}
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x)) :
    (isoLp (rotE e a t) ℝ hΩ.measurableSet hΩ' F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω']
      fun x => f (coneRot (ι := ι) a t ((coordIso e).symm x)) := by
  have hmp := measurePreserving_restrict_preimage (rotE e a t) hΩ.measurableSet hΩ'
  have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hF
  filter_upwards [isoLp_ae (rotE e a t) hΩ.measurableSet hΩ' F, hcomp] with x hx1 hx2
  rw [hx1]
  simpa only [Function.comp_apply, swarm_coordIso_symm_rotE] using hx2

set_option maxHeartbeats 1000000 in
lemma swarm_isRep_coneRot_pullback {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d]
    (e : RealConeIndex κ ι ≃ Fin d) {a : κ} {t : ℝ} {Ω Ω' : Set 𝔼}
    (hΩ : IsOpen Ω) (hΩ' : rotE e a t ⁻¹' Ω = Ω')
    {v : L2Pair volume Ω} {U' : RealConeModel κ ι → ℝ}
    (hU' : IsRep e (isoPair (rotE e a t) hΩ.measurableSet hΩ' v) U') :
    IsRep e v (fun y => U' (coneRot (ι := ι) a (-t) y)) := by
  let L := rotE e a t
  have hΩ'open : IsOpen Ω' := by
    rw [← hΩ']
    exact hΩ.preimage L.continuous
  have hmaps : Set.MapsTo (coneRot (ι := ι) a (-t))
      (coordIso e ⁻¹' Ω ∩ regularModel κ ι)
      (coordIso e ⁻¹' Ω' ∩ regularModel κ ι) := by
    intro y hy
    have hcoord : coordIso e (coneRot (ι := ι) a (-t) y) = L.symm (coordIso e y) := by
      have h := congrArg (coordIso e)
        (swarm_coordIso_symm_rotE_symm e a t (coordIso e y))
      simpa [L] using h.symm
    have hyΩ : coneRot (ι := ι) a (-t) y ∈ coordIso e ⁻¹' Ω' := by
      change coordIso e (coneRot (ι := ι) a (-t) y) ∈ Ω'
      rw [hcoord, ← hΩ']
      change L (L.symm (coordIso e y)) ∈ Ω
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hy.1
    exact ⟨hyΩ, (swarm_regularModel_coneRot_iff a (-t) y).mpr hy.2⟩
  have hcont := ContDiffOn.comp (n := 2)
    (s := coordIso e ⁻¹' Ω ∩ regularModel κ ι)
    (t := coordIso e ⁻¹' Ω' ∩ regularModel κ ι)
    (g := U') (f := coneRot (ι := ι) a (-t)) hU'.contDiffOn
    (show ContDiffOn ℝ 2 (coneRot (ι := ι) a (-t))
      (coordIso e ⁻¹' Ω ∩ regularModel κ ι) from
      (LinearIsometryEquiv.contDiff (n := 2) (coneRot (ι := ι) a (-t))).contDiffOn) hmaps
  have hpre : L.symm ⁻¹' Ω' = Ω := by
    ext x
    change L.symm x ∈ Ω' ↔ x ∈ Ω
    rw [← hΩ']
    change L (L.symm x) ∈ Ω ↔ x ∈ Ω
    simp
  have hmp : MeasurePreserving L.symm (volume.restrict Ω) (volume.restrict Ω') :=
    measurePreserving_restrict_preimage L.symm hΩ'open.measurableSet hpre
  have hUae := hmp.quasiMeasurePreserving.ae_eq_comp hU'.ae_eq
  have hvae := hmp.quasiMeasurePreserving.ae_eq_comp
    (isoLp_ae L hΩ.measurableSet hΩ' v.fst)
  refine ⟨?_, by simpa only [Function.comp_def] using hcont⟩
  filter_upwards [hUae, hvae] with x hxU hxv
  have hxv' : (isoLp L ℝ hΩ.measurableSet hΩ' v.fst : 𝔼 → ℝ) (L.symm x) = v.fst x := by
    simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using hxv
  calc
    v.fst x = (isoLp L ℝ hΩ.measurableSet hΩ' v.fst : 𝔼 → ℝ) (L.symm x) := hxv'.symm
    _ = U' ((coordIso e).symm (L.symm x)) := hxU
    _ = U' (coneRot (ι := ι) a (-t) ((coordIso e).symm x)) := by
      rw [show (coordIso e).symm (L.symm x) = coneRot (ι := ι) a (-t) ((coordIso e).symm x) by
        simpa [L] using swarm_coordIso_symm_rotE_symm e a t x]

set_option maxHeartbeats 1000000 in
lemma swarm_isRep_coneRot_pullback_general {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d] {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (e : RealConeIndex κ ι ≃ Fin d) {a : κ} {t : ℝ} {Ω Ω' : Set 𝔼}
    (hΩ : IsOpen Ω) (hΩ' : rotE e a t ⁻¹' Ω = Ω')
    {v : L2Pair volume Ω} {v' : L2Pair volume Ω'}
    (hv'ae : ∀ᵐ x ∂volume.restrict Ω', v'.fst x = v.fst (rotE e a t x))
    {U' : RealConeModel κ ι → ℝ} (hU' : IsRep e v' U')
    (hU'reg : ContDiffOn ℝ n U' (coordIso e ⁻¹' Ω' ∩ regularModel κ ι)) :
    IsRep e v (fun y => U' (coneRot (ι := ι) a (-t) y)) ∧
      ContDiffOn ℝ n (fun y => U' (coneRot (ι := ι) a (-t) y))
        (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
  let L := rotE e a t
  have hΩ'open : IsOpen Ω' := by
    rw [← hΩ']
    exact hΩ.preimage L.continuous
  have hmaps : Set.MapsTo (coneRot (ι := ι) a (-t))
      (coordIso e ⁻¹' Ω ∩ regularModel κ ι)
      (coordIso e ⁻¹' Ω' ∩ regularModel κ ι) := by
    intro y hy
    have hcoord : coordIso e (coneRot (ι := ι) a (-t) y) = L.symm (coordIso e y) := by
      have h := congrArg (coordIso e)
        (swarm_coordIso_symm_rotE_symm e a t (coordIso e y))
      simpa [L] using h.symm
    have hyΩ : coneRot (ι := ι) a (-t) y ∈ coordIso e ⁻¹' Ω' := by
      change coordIso e (coneRot (ι := ι) a (-t) y) ∈ Ω'
      rw [hcoord, ← hΩ']
      change L (L.symm (coordIso e y)) ∈ Ω
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hy.1
    exact ⟨hyΩ, (swarm_regularModel_coneRot_iff a (-t) y).mpr hy.2⟩
  have hcont := ContDiffOn.comp (n := n)
    (s := coordIso e ⁻¹' Ω ∩ regularModel κ ι)
    (t := coordIso e ⁻¹' Ω' ∩ regularModel κ ι)
    (g := U') (f := coneRot (ι := ι) a (-t)) hU'reg
    (show ContDiffOn ℝ n (coneRot (ι := ι) a (-t))
      (coordIso e ⁻¹' Ω ∩ regularModel κ ι) from
      (LinearIsometryEquiv.contDiff (n := n) (coneRot (ι := ι) a (-t))).contDiffOn) hmaps
  have hcont' : ContDiffOn ℝ n (fun y => U' (coneRot (ι := ι) a (-t) y))
      (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
    simpa only [Function.comp_def] using hcont
  have hpre : L.symm ⁻¹' Ω' = Ω := by
    ext x
    change L.symm x ∈ Ω' ↔ x ∈ Ω
    rw [← hΩ']
    change L (L.symm x) ∈ Ω ↔ x ∈ Ω
    simp
  have hmp : MeasurePreserving L.symm (volume.restrict Ω) (volume.restrict Ω') :=
    measurePreserving_restrict_preimage L.symm hΩ'open.measurableSet hpre
  have hUae := hmp.quasiMeasurePreserving.ae_eq_comp hU'.ae_eq
  have hvae := hmp.quasiMeasurePreserving.ae_eq_comp hv'ae
  refine ⟨⟨?_, hcont'.of_le hn⟩, hcont'⟩
  filter_upwards [hUae, hvae] with x hxU hxv
  have hxv' : v'.fst (L.symm x) = v.fst x := by
    simp only [Function.comp_apply] at hxv
    change v'.fst (L.symm x) = v.fst (L (L.symm x)) at hxv
    rwa [LinearIsometryEquiv.apply_symm_apply] at hxv
  calc
    v.fst x = v'.fst (L.symm x) := hxv'.symm
    _ = U' ((coordIso e).symm (L.symm x)) := hxU
    _ = U' (coneRot (ι := ι) a (-t) ((coordIso e).symm x)) := by
      rw [show (coordIso e).symm (L.symm x) =
        coneRot (ι := ι) a (-t) ((coordIso e).symm x) by
          simpa [L] using swarm_coordIso_symm_rotE_symm e a t x]

/-! ### Right-hand-side classes for the joint `C²`/`C³` induction. -/

lemma swarmLocalHolder_of_contDiff {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ}
    (hf : ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι)) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ SwarmLocalHolder e (Ω := Ω) α f := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro y hy
  have hopen : IsOpen (coordIso e ⁻¹' Ω ∩ regularModel κ ι) :=
    (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel
  have hfat : ContDiffAt ℝ 1 f y :=
    (hf.contDiffAt (hopen.mem_nhds hy)).of_le (by simp)
  obtain ⟨K, t, ht, hLip⟩ := hfat.exists_lipschitzOnWith
  obtain ⟨rK, hrK, hball_t⟩ := Metric.mem_nhds_iff.mp ht
  let r := min (rK / 2) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrK' : r ≤ rK := by
    dsimp [r]
    linarith [min_le_left (rK / 2) (1 / 2)]
  refine ⟨r, hr, (K : ℝ), ?_⟩
  intro z hz z' hz'
  have hzt : z ∈ t := hball_t (Metric.ball_subset_ball hrK' hz)
  have hz't : z' ∈ t := hball_t (Metric.ball_subset_ball hrK' hz')
  have hdist : ‖z - z'‖ ≤ 1 := by
    rw [← dist_eq_norm]
    calc
      dist z z' ≤ dist z y + dist y z' := dist_triangle _ _ _
      _ = dist z y + dist z' y := by rw [dist_comm y z']
      _ ≤ r + r := add_le_add (Metric.mem_ball.mp hz).le (Metric.mem_ball.mp hz').le
      _ ≤ 1 := by dsimp [r]; linarith [min_le_right (rK / 2) (1 / 2)]
  have hpow : ‖z - z'‖ ≤ ‖z - z'‖ ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge' (x := ‖z - z'‖) (y := (1 : ℝ))
      (z := (1 / 2 : ℝ)) (norm_nonneg _) hdist (by norm_num) (by norm_num)
    simpa only [Real.rpow_one] using h
  calc
    |f z - f z'| = ‖f z - f z'‖ := (Real.norm_eq_abs _).symm
    _ ≤ (K : ℝ) * ‖z - z'‖ := hLip.norm_sub_le hzt hz't
    _ ≤ (K : ℝ) * ‖z - z'‖ ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow K.coe_nonneg

def SwarmRhsClass {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (n : WithTop ℕ∞)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (f : RealConeModel κ ι → ℝ) : Prop :=
  (n = 2 ∧ ∃ α : ℝ, 0 < α ∧ α < 1 ∧ SwarmLocalHolder e (Ω := Ω) α f) ∨
    (n = 3 ∧ ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι))

lemma swarmRhsClass_rotate {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {n : WithTop ℕ∞}
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} {f : RealConeModel κ ι → ℝ}
    (hf : SwarmRhsClass n e (Ω := Ω) f) (a : κ) (t : ℝ) :
    SwarmRhsClass n e (Ω := rotE e a t ⁻¹' Ω) (fun y => f (coneRot (ι := ι) a t y)) := by
  rcases hf with ⟨rfl, α, hα0, hα1, hf⟩ | ⟨rfl, hf⟩
  · exact Or.inl ⟨rfl, α, hα0, hα1, swarmLocalHolder_coneRot e hf a t⟩
  · exact Or.inr ⟨rfl, swarmContDiffOn_coneRot e hf a t⟩

lemma swarmRhsClass_flatten {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {n : WithTop ℕ∞}
    (e : RealConeIndex κ ι ≃ Fin d) {Ω O : Set 𝔼} (hΩ : IsOpen Ω)
    (hOΩ : O ⊆ Ω) {β : κ → ConeAngle} {b : κ} (hb : (β b).beta ≤ 1)
    (e' : RealConeIndex {a : κ // a ≠ b} (ι ⊕ Fin 2) ≃ Fin d)
    (hsO : ∀ x ∈ O, ((coordIso e).symm x).cone b ∈ Complex.slitPlane)
    {f : RealConeModel κ ι → ℝ} (hf : SwarmRhsClass n e (Ω := Ω) f) :
    SwarmRhsClass n e'
      (Ω := swarmPhi e β b e' '' O) (swarmFlatRhs β b f) := by
  rcases hf with ⟨rfl, α, hα0, hα1, hf⟩ | ⟨rfl, hf⟩
  · exact Or.inl ⟨rfl, α, hα0, hα1,
      swarm_flatRhs_holder_on_image (e := e) hb hOΩ hsO hα0 hf⟩
  · exact Or.inr ⟨rfl, swarm_flatRhs_smooth_on_image (e := e) hb hΩ hf hOΩ hsO⟩

/-! ### One inductive local chart. -/

def SwarmRepStatement {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d] (n : WithTop ℕ∞) : Prop :=
  ∀ (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ} (hf : SwarmRhsClass n e (Ω := Ω) f)
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v),
    ∃ U, IsRep e v U ∧ ContDiffOn ℝ n U (coordIso e ⁻¹' Ω ∩ regularModel κ ι)

set_option maxHeartbeats 2000000 in
lemma swarm_local_rep_step {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d] [Nonempty κ] {n : WithTop ℕ∞}
    (hn : 2 ≤ n)
    (IH : ∀ {κ' ι' : Type} [Fintype κ'] [Fintype ι'] [DecidableEq κ'] [DecidableEq ι'],
      Fintype.card κ' < Fintype.card κ → SwarmRepStatement (d := d) n (κ := κ') (ι := ι'))
    (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ} (hfclass : SwarmRhsClass n e (Ω := Ω) f)
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) :
    ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι,
      ∃ r : ℝ, ∃ (_ : 0 < r), ∃ U : RealConeModel κ ι → ℝ,
        Metric.ball y r ⊆ coordIso e ⁻¹' Ω ∧
        ContDiffOn ℝ n U (Metric.ball y r ∩ regularModel κ ι) ∧
        (fun x : 𝔼 => U ((coordIso e).symm x)) =ᵐ[volume.restrict
          (Metric.ball (coordIso e y) r)] v.fst := by
  intro y hy
  let b : κ := Classical.choice (inferInstance : Nonempty κ)
  let t : ℝ := Complex.arg (y.cone b)
  let L := rotE e b t
  let Ω' : Set 𝔼 := L ⁻¹' Ω
  let y' : RealConeModel κ ι := coneRot (ι := ι) b (-t) y
  let f' : RealConeModel κ ι → ℝ := fun z => f (coneRot (ι := ι) b t z)
  let F' : Lp ℝ 2 (volume.restrict Ω') := isoLp L ℝ hΩ.measurableSet rfl F
  let v' : L2Pair volume Ω' := isoPair L hΩ.measurableSet rfl v
  have hΩ'open : IsOpen Ω' := hΩ.preimage L.continuous
  have hcoord : coordIso e y' = L.symm (coordIso e y) := by
    have h := congrArg (coordIso e)
      (swarm_coordIso_symm_rotE_symm e b t (coordIso e y))
    simpa [y', L] using h.symm
  have hy'Ω : y' ∈ coordIso e ⁻¹' Ω' := by
    change coordIso e y' ∈ L ⁻¹' Ω
    rw [hcoord]
    change L (L.symm (coordIso e y)) ∈ Ω
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hy.1
  have hy'reg : y' ∈ regularModel κ ι :=
    (swarm_regularModel_coneRot_iff b (-t) y).mpr hy.2
  have hyslit : y'.cone b ∈ Complex.slitPlane := by
    dsimp [y', t]
    exact swarm_coneRot_neg_arg_mem_slitPlane b (hy.2 b)
  have hv' : (coneCoeff β e).IsWeakSolution F' v' := by
    simpa [F', v', L, Ω'] using
      (cone_isWeakSolution_rot β e b t hΩ.measurableSet rfl hv)
  have hF' : (F' : 𝔼 → ℝ) =ᵐ[volume.restrict Ω']
      fun x => f' ((coordIso e).symm x) := by
    simpa [F', f', L, Ω'] using
      (swarm_isoLp_ae_rotE (a := b) (t := t) e hΩ (rfl : rotE e b t ⁻¹' Ω = Ω') hF)
  have hf'class : SwarmRhsClass n e (Ω := Ω') f' := by
    simpa [f', L, Ω'] using swarmRhsClass_rotate (n := n) e hfclass b t
  let e' := Classical.choice (swarm_flattenIndexEquiv b e)
  obtain ⟨r, hr, Fflat, vflat, hBsub, hsB, himageOpen, hvflat, hFflat_ae,
    hvflat_ae, hQΦ, hQΨ⟩ :=
    swarm_flatten_prepare (e := e) (e' := e') (β := β) (b := b) (hβ b).le
      hΩ'open hv' hy'Ω hyslit
  let B : Set 𝔼 := Metric.ball (coordIso e y') r
  change B ⊆ Ω' at hBsub
  change ∀ x ∈ B, ((coordIso e).symm x).cone b ∈ Complex.slitPlane at hsB
  change IsOpen (swarmPhi e β b e' '' B) at himageOpen
  have hFflat : (Fflat : 𝔼 → ℝ) =ᵐ[volume.restrict (swarmPhi e β b e' '' B)]
      fun z => swarmFlatRhs β b f' ((coordIso e').symm z) := by
    exact swarm_flatRhs_ae (e := e) (e' := e') (β := β) (b := b) (hβ b).le
      hΩ'open hF' Metric.isOpen_ball himageOpen hBsub hsB hFflat_ae
  have hfflatclass : SwarmRhsClass n e'
      (Ω := swarmPhi e β b e' '' B) (swarmFlatRhs β b f') :=
    swarmRhsClass_flatten e hΩ'open hBsub (hβ b).le e' hsB hf'class
  have hcardlt : Fintype.card {a : κ // a ≠ b} < Fintype.card κ := by
    rw [swarm_card_cone_ne]
    have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr inferInstance
    omega
  obtain ⟨Uflat, hUflat, hUflatreg⟩ :=
    (IH (κ' := {a : κ // a ≠ b}) (ι' := ι ⊕ Fin 2) hcardlt)
      (fun a => β a.1) (fun a => hβ a.1) e' himageOpen hfflatclass hFflat hvflat
  let vB : L2Pair volume B := L2Pair.restrict hBsub v'
  have hvflat_aeB : ∀ᵐ x ∂volume.restrict B,
      vflat.fst (swarmPhi e β b e' x) = vB.fst x := by
    filter_upwards [hvflat_ae, restrictLp_ae hBsub v'.fst] with x hx1 hx2
    exact hx1.trans hx2.symm
  obtain ⟨hcompReg, hcompAe⟩ :=
    swarm_local_pullback (e := e) (e' := e') (β := β) (b := b)
      Metric.isOpen_ball himageOpen hsB hvflat_aeB hUflat hUflatreg hQΦ
  have hUcomp : IsRep e vB (fun z => Uflat (flatten β b z)) :=
    ⟨hcompAe.symm, hcompReg.of_le hn⟩
  let Ω'' : Set 𝔼 := Metric.ball (coordIso e y) r
  have hcenter : L (coordIso e y') = coordIso e y := by
    rw [hcoord, LinearIsometryEquiv.apply_symm_apply]
  have himageBall : L '' B = Ω'' := by
    dsimp [B, Ω'']
    rw [L.image_ball, hcenter]
  have hΩ''pre : L ⁻¹' Ω'' = B := by
    dsimp [B, Ω'']
    rw [L.preimage_ball, ← hcoord]
  have hΩ''sub : Ω'' ⊆ Ω := by
    rw [← himageBall]
    rintro z ⟨x, hx, rfl⟩
    exact hBsub hx
  have hΩ''open : IsOpen Ω'' := Metric.isOpen_ball
  let v'' : L2Pair volume Ω'' := L2Pair.restrict hΩ''sub v
  have hglobal : ∀ᵐ x ∂volume.restrict Ω', v'.fst x = v.fst (L x) := by
    filter_upwards [isoLp_ae L hΩ.measurableSet (rfl : L ⁻¹' Ω = Ω') v.fst] with x hx
    simpa [v'] using hx
  have hmp : MeasurePreserving L (volume.restrict B) (volume.restrict Ω'') :=
    measurePreserving_restrict_preimage L hΩ''open.measurableSet hΩ''pre
  have himageAe := hmp.quasiMeasurePreserving.ae_eq_comp (restrictLp_ae hΩ''sub v.fst)
  have hv''ae : ∀ᵐ x ∂volume.restrict B, vB.fst x = v''.fst (L x) := by
    filter_upwards [restrictLp_ae hBsub v'.fst,
      ae_restrict_of_ae_restrict_of_subset hBsub hglobal, himageAe] with x hxB hxG hxI
    exact hxB.trans (hxG.trans hxI.symm)
  obtain ⟨hrep, hrepReg⟩ :=
    swarm_isRep_coneRot_pullback_general (a := b) (t := t) (n := n) hn e
      hΩ''open hΩ''pre hv''ae hUcomp hcompReg
  refine ⟨r, hr, fun z => Uflat (flatten β b (coneRot (ι := ι) b (-t) z)), ?_, ?_, ?_⟩
  · rw [← swarm_preimage_ball_coordIso e y r]
    exact Set.preimage_mono hΩ''sub
  · simpa only [Ω'', swarm_preimage_ball_coordIso] using hrepReg
  · change ∀ᵐ x ∂volume.restrict Ω'',
      Uflat (flatten β b (coneRot (ι := ι) b (-t) ((coordIso e).symm x))) = v.fst x
    filter_upwards [hrep.ae_eq, restrictLp_ae hΩ''sub v.fst] with x hxU hxv
    exact hxU.symm.trans hxv

set_option maxHeartbeats 2000000 in
theorem swarm_exists_rep_of_class {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [NeZero d] {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hd : 2 ≤ d) : SwarmRepStatement (d := d) n (κ := κ) (ι := ι) := by
  induction hcard : Fintype.card κ using Nat.strong_induction_on generalizing κ ι with
  | h m ih =>
    unfold SwarmRepStatement
    intro β hβ e Ω hΩ f hfclass F hF v hv
    cases isEmpty_or_nonempty κ with
    | inl hκ =>
      letI := hκ
      rcases hfclass with ⟨rfl, α, hα0, hα1, hf⟩ | ⟨rfl, hf⟩
      · obtain ⟨U, hU⟩ := exists_isRep_empty hd β hβ e hΩ hα0 hα1 hf hF hv
        exact ⟨U, hU, hU.contDiffOn⟩
      · obtain ⟨α, hα0, hα1, hfholder⟩ := swarmLocalHolder_of_contDiff e hΩ hf
        obtain ⟨U, hU⟩ := exists_isRep_empty hd β hβ e hΩ hα0 hα1 hfholder hF hv
        have hU3 := IsRep.contDiffOn_three_empty hd β hβ e hΩ hf hF hv hU
        exact ⟨U, hU, hU3⟩
    | inr hκ =>
      letI := hκ
      have IH : ∀ {κ' ι' : Type} [Fintype κ'] [Fintype ι']
          [DecidableEq κ'] [DecidableEq ι'],
          Fintype.card κ' < Fintype.card κ →
            SwarmRepStatement (d := d) n (κ := κ') (ι := ι') := by
        intro κ' ι' instκ' instι' instDκ' instDι' hlt
        exact ih (Fintype.card κ') (by rwa [← hcard]) (κ := κ') (ι := ι') rfl
      have hlocal := swarm_local_rep_step (n := n) hn IH β hβ e hΩ hfclass hF hv
      obtain ⟨U, hU, hUreg⟩ := swarm_glue_local hΩ hn (fun y => hlocal y.1 y.2)
      exact ⟨U, hU, hUreg⟩

/-! ### Exact-statement exports for `Regularity.lean`. -/

theorem swarm_exists_isRep [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : RealConeModel κ ι → ℝ}
    (hf : ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α)
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) :
    ∃ U, IsRep e v U := by
  have hclass : SwarmRhsClass 2 e (Ω := Ω) f :=
    Or.inl ⟨rfl, α, hα0, hα1, hf⟩
  obtain ⟨U, hU, -⟩ := swarm_exists_rep_of_class (n := 2) (by norm_num) hd
    β hβ e hΩ hclass hF hv
  exact ⟨U, hU⟩

theorem swarm_IsRep_contDiffOn_three [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : RealConeModel κ ι → ℝ}
    (hf : ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι))
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    ContDiffOn ℝ 3 U (coordIso e ⁻¹' Ω ∩ regularModel κ ι) := by
  have hclass : SwarmRhsClass 3 e (Ω := Ω) f := Or.inr ⟨rfl, hf⟩
  obtain ⟨V, hV, hV3⟩ := swarm_exists_rep_of_class (n := 3) (by norm_num) hd
    β hβ e hΩ hclass hF hv
  exact hV3.congr (fun y hy => swarm_IsRep_eqOn hΩ hU hV y hy)


theorem exists_isRep [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle) (hβ : ∀ a, (β a).beta < 1)
    (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {f : RealConeModel κ ι → ℝ}
    (hf : ∀ y ∈ coordIso e ⁻¹' Ω ∩ regularModel κ ι, ∃ r > 0, ∃ H : ℝ,
      ∀ z ∈ ball y r, ∀ z' ∈ ball y r, |f z - f z'| ≤ H * ‖z - z'‖ ^ α)
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v) : ∃ U, IsRep e v U :=
  swarm_exists_isRep hd β hβ e hΩ hα0 hα1 hf hF hv

theorem IsRep.contDiffOn_three [NeZero d] (hd : 2 ≤ d) (β : κ → ConeAngle)
    (hβ : ∀ a, (β a).beta < 1) (e : RealConeIndex κ ι ≃ Fin d) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {f : RealConeModel κ ι → ℝ} (hf : ContDiffOn ℝ ∞ f (coordIso e ⁻¹' Ω ∩ regularModel κ ι))
    {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : (F : 𝔼 → ℝ) =ᵐ[volume.restrict Ω] fun x => f ((coordIso e).symm x))
    {v : L2Pair volume Ω} (hv : (coneCoeff β e).IsWeakSolution F v)
    {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    ContDiffOn ℝ 3 U (coordIso e ⁻¹' Ω ∩ regularModel κ ι) :=
  swarm_IsRep_contDiffOn_three hd β hβ e hΩ hf hF hv hU

end ConicalKahler.Sobolev
