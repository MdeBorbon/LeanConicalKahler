module

public import ConicalKahler.Schauder.Statement

/-!
# Uniqueness and gluing of `C²` representatives

Two `C²` representatives of the same function agree off the singular set (`swarm_IsRep_eqOn`), and
local representatives glue to a global one (`swarm_glue_local`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal

namespace ConicalKahler.Sobolev

open RealConeModel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ### Basic helper lemmas copied/adapted from prior work -/

theorem swarm_eqOn_regular_of_ae_comp {e : RealConeIndex κ ι ≃ Fin d} [NeZero d]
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

theorem swarm_IsRep_eqOn {e : RealConeIndex κ ι ≃ Fin d} [NeZero d] {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {v : L2Pair volume Ω} {U V : RealConeModel κ ι → ℝ}
    (hU : IsRep e v U) (hV : IsRep e v V) :
    ∀ y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι, U y = V y := by
  refine swarm_eqOn_regular_of_ae_comp hΩ hU.contDiffOn hV.contDiffOn ?_
  filter_upwards [hU.ae_eq, hV.ae_eq] with x h1 h2
  rw [← h1, h2]

theorem swarm_IsRep_restrict {e : RealConeIndex κ ι ≃ Fin d} {Ω Ω' : Set 𝔼} (hΩ'Ω : Ω' ⊆ Ω)
    {v : L2Pair volume Ω} {U : RealConeModel κ ι → ℝ} (hU : IsRep e v U) :
    IsRep e (L2Pair.restrict hΩ'Ω v) U where
  ae_eq := by
    filter_upwards [restrictLp_ae hΩ'Ω v.fst,
      ae_restrict_of_ae_restrict_of_subset hΩ'Ω hU.ae_eq] with x h1 h2
    change (restrictLp hΩ'Ω v.fst : 𝔼 → ℝ) x = _
    rw [h1, h2]
  contDiffOn := hU.contDiffOn.mono (fun y hy => ⟨hΩ'Ω hy.1, hy.2⟩)

lemma swarm_preimage_ball_coordIso (e : RealConeIndex κ ι ≃ Fin d)
    (y : RealConeModel κ ι) (r : ℝ) :
    (coordIso e) ⁻¹' Metric.ball (coordIso e y) r = Metric.ball y r := by
  rw [LinearIsometryEquiv.preimage_ball, LinearIsometryEquiv.symm_apply_apply]

lemma swarm_local_ae_agree [NeZero d] {e : RealConeIndex κ ι ≃ Fin d} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {v : L2Pair volume Ω} {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {y1 y2 : RealConeModel κ ι} {r1 r2 : ℝ} {U1 U2 : RealConeModel κ ι → ℝ}
    (hDiff1 : ContDiffOn ℝ n U1 (Metric.ball y1 r1 ∩ regularModel κ ι))
    (hDiff2 : ContDiffOn ℝ n U2 (Metric.ball y2 r2 ∩ regularModel κ ι))
    (hAe1 : (fun x : 𝔼 => U1 ((coordIso e).symm x)) =ᵐ[volume.restrict (Metric.ball (coordIso e y1) r1)]
      v.fst)
    (hAe2 : (fun x : 𝔼 => U2 ((coordIso e).symm x)) =ᵐ[volume.restrict (Metric.ball (coordIso e y2) r2)]
      v.fst)
    {z : RealConeModel κ ι} (hz1 : z ∈ Metric.ball y1 r1) (hz2 : z ∈ Metric.ball y2 r2)
    (hzreg : z ∈ regularModel κ ι) : U1 z = U2 z := by
  set E : Set 𝔼 := Metric.ball (coordIso e y1) r1 ∩ Metric.ball (coordIso e y2) r2
  have hE : IsOpen E := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hpre : (coordIso e) ⁻¹' E = Metric.ball y1 r1 ∩ Metric.ball y2 r2 := by
    ext x
    have h1 : x ∈ (coordIso e) ⁻¹' Metric.ball (coordIso e y1) r1 ↔ x ∈ Metric.ball y1 r1 := by
      rw [swarm_preimage_ball_coordIso]
    have h2 : x ∈ (coordIso e) ⁻¹' Metric.ball (coordIso e y2) r2 ↔ x ∈ Metric.ball y2 r2 := by
      rw [swarm_preimage_ball_coordIso]
    simp only [E, Set.mem_preimage, Set.mem_inter_iff]
    exact and_congr (by simpa only [Set.mem_preimage] using h1)
      (by simpa only [Set.mem_preimage] using h2)
  have hDiff1' : ContDiffOn ℝ 2 U1 ((coordIso e) ⁻¹' E ∩ regularModel κ ι) := by
    refine (hDiff1.of_le hn).mono fun w hw => ?_
    rw [hpre] at hw
    exact ⟨hw.1.1, hw.2⟩
  have hDiff2' : ContDiffOn ℝ 2 U2 ((coordIso e) ⁻¹' E ∩ regularModel κ ι) := by
    refine (hDiff2.of_le hn).mono fun w hw => ?_
    rw [hpre] at hw
    exact ⟨hw.1.2, hw.2⟩
  have hAe : (fun x : 𝔼 => U1 ((coordIso e).symm x)) =ᵐ[volume.restrict E]
      (fun x : 𝔼 => U2 ((coordIso e).symm x)) := by
    have hsub1 : E ⊆ Metric.ball (coordIso e y1) r1 := fun x hx => hx.1
    have hsub2 : E ⊆ Metric.ball (coordIso e y2) r2 := fun x hx => hx.2
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub1 hAe1
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub2 hAe2
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
  have heq := swarm_eqOn_regular_of_ae_comp hE hDiff1' hDiff2' hAe
  apply heq
  refine ⟨?_, hzreg⟩
  change coordIso e z ∈ E
  have hz1E : coordIso e z ∈ Metric.ball (coordIso e y1) r1 := by
    rw [Metric.mem_ball, (coordIso e).dist_map]
    exact Metric.mem_ball.mp hz1
  have hz2E : coordIso e z ∈ Metric.ball (coordIso e y2) r2 := by
    rw [Metric.mem_ball, (coordIso e).dist_map]
    exact Metric.mem_ball.mp hz2
  exact ⟨hz1E, hz2E⟩


lemma swarm_glue_local [NeZero d] {e : RealConeIndex κ ι ≃ Fin d} {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) {v : L2Pair volume Ω} {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    (hlocal : ∀ y : {y : RealConeModel κ ι // y ∈ (coordIso e) ⁻¹' Ω ∩ regularModel κ ι},
      ∃ r : ℝ, ∃ (_ : 0 < r), ∃ U : RealConeModel κ ι → ℝ,
        Metric.ball y.1 r ⊆ (coordIso e) ⁻¹' Ω ∧
        ContDiffOn ℝ n U (Metric.ball y.1 r ∩ regularModel κ ι) ∧
        (fun x : 𝔼 => U ((coordIso e).symm x)) =ᵐ[volume.restrict
          (Metric.ball (coordIso e y.1) r)] v.fst) :
    ∃ U : RealConeModel κ ι → ℝ, IsRep e v U ∧
      ContDiffOn ℝ n U ((coordIso e) ⁻¹' Ω ∩ regularModel κ ι) := by
  classical
  let S : Set (RealConeModel κ ι) := (coordIso e) ⁻¹' Ω ∩ regularModel κ ι
  have hSopen : IsOpen S :=
    (hΩ.preimage (coordIso e).continuous).inter isOpen_regularModel
  choose rloc hrloc Uloc hballsub hUdiff hUae using hlocal
  let B : {y : RealConeModel κ ι // y ∈ S} → Set (RealConeModel κ ι) :=
    fun y => Metric.ball y.1 (rloc y)
  have hBopen : ∀ y, IsOpen (B y) := fun y => Metric.isOpen_ball
  obtain ⟨T, hTcount, hTunion⟩ :=
    TopologicalSpace.isOpen_iUnion_countable B hBopen
  have hcover_all : ∀ z ∈ S, ∃ y : {y : RealConeModel κ ι // y ∈ S}, z ∈ B y := by
    intro z hz
    refine ⟨⟨z, hz⟩, ?_⟩
    rw [Metric.mem_ball, dist_self]
    exact hrloc ⟨z, hz⟩
  have hcover_T : ∀ z ∈ S, ∃ y ∈ T, z ∈ B y := by
    intro z hz
    rcases hcover_all z hz with ⟨y, hy⟩
    have hmem : z ∈ ⋃ i : {y : RealConeModel κ ι // y ∈ S}, B i :=
      Set.mem_iUnion.mpr ⟨y, hy⟩
    rw [← hTunion] at hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨i, hiT, hzi⟩
    exact ⟨i, hiT, hzi⟩
  let U : RealConeModel κ ι → ℝ := fun z =>
    if h : ∃ y : {y : RealConeModel κ ι // y ∈ S}, z ∈ B y then
      Uloc (Classical.choose h) z
    else 0
  have hU_agree : ∀ (y : {y : RealConeModel κ ι // y ∈ S})
      {z : RealConeModel κ ι}, z ∈ B y → z ∈ regularModel κ ι → U z = Uloc y z := by
    intro y z hzB hzreg
    have hex : ∃ y' : {y : RealConeModel κ ι // y ∈ S}, z ∈ B y' := ⟨y, hzB⟩
    have hchoose : z ∈ B (Classical.choose hex) := Classical.choose_spec hex
    simp only [U, dif_pos hex]
    exact swarm_local_ae_agree (e := e) (Ω := Ω) hΩ (v := v) (n := n) hn
      (y1 := (Classical.choose hex).1) (y2 := y.1)
      (r1 := rloc (Classical.choose hex)) (r2 := rloc y)
      (U1 := Uloc (Classical.choose hex)) (U2 := Uloc y)
      (hUdiff (Classical.choose hex)) (hUdiff y)
      (by simpa [B] using hUae (Classical.choose hex))
      (by simpa [B] using hUae y)
      hchoose hzB hzreg
  have hU_diff : ContDiffOn ℝ n U S := by
    intro z hzS
    let yz : {y : RealConeModel κ ι // y ∈ S} := ⟨z, hzS⟩
    have hzB : z ∈ B yz := by
      rw [Metric.mem_ball, dist_self]
      exact hrloc yz
    have hopen_loc : IsOpen (Metric.ball yz.1 (rloc yz) ∩ regularModel κ ι) :=
      Metric.isOpen_ball.inter isOpen_regularModel
    have hzmem : z ∈ Metric.ball yz.1 (rloc yz) ∩ regularModel κ ι := ⟨hzB, hzS.2⟩
    have hUloc_at : ContDiffWithinAt ℝ n (Uloc yz) S z :=
      ((hUdiff yz).contDiffAt (hopen_loc.mem_nhds hzmem)).contDiffWithinAt
    have hev : U =ᶠ[𝓝[S] z] Uloc yz := by
      have hball_ev : ∀ᶠ w in 𝓝[S] z, w ∈ B yz :=
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hzB)
      filter_upwards [self_mem_nhdsWithin, hball_ev] with w hwS hwB
      exact hU_agree yz hwB hwS.2
    have hz_eq : U z = Uloc yz z := hU_agree yz hzB hzS.2
    exact hUloc_at.congr_of_eventuallyEq hev hz_eq
  let E : {y : RealConeModel κ ι // y ∈ S} → Set 𝔼 :=
    fun y => Metric.ball (coordIso e y.1) (rloc y)
  have hE_open : ∀ y, IsOpen (E y) := fun y => Metric.isOpen_ball
  have hE_eq_image : ∀ y, E y = coordIso e '' B y := by
    intro y
    rw [show E y = Metric.ball (coordIso e y.1) (rloc y) from rfl]
    rw [show B y = Metric.ball y.1 (rloc y) from rfl]
    exact ((coordIso e).image_ball y.1 (rloc y)).symm
  have hloc_ae : ∀ y : {y : RealConeModel κ ι // y ∈ S},
      (fun x : 𝔼 => U ((coordIso e).symm x)) =ᵐ[volume.restrict (E y)] v.fst := by
    intro y
    have hAe := hUae y
    have hsing : ∀ᵐ x ∂volume.restrict (E y), x ∉ coneSingular e :=
      ae_restrict_of_ae (ae_notMem_coneSingular e)
    have hmemE : ∀ᵐ x ∂volume.restrict (E y), x ∈ E y :=
      ae_restrict_mem (Metric.isOpen_ball.measurableSet)
    filter_upwards [hAe, hsing, hmemE] with x hxae hxsing hxE
    have hxball : x ∈ Metric.ball (coordIso e y.1) (rloc y) := hxE
    have hzb : (coordIso e).symm x ∈ Metric.ball y.1 (rloc y) := by
      have hdist : dist ((coordIso e).symm x) y.1 = dist x (coordIso e y.1) := by
        simpa using ((coordIso e).symm).dist_map x (coordIso e y.1)
      rw [Metric.mem_ball, hdist]
      exact Metric.mem_ball.mp hxball
    have hzreg : (coordIso e).symm x ∈ regularModel κ ι :=
      IsClassicalHarmonic.coordIso_symm_mem_regularModel e hxsing
    have hUeq := hU_agree y (by simpa [B] using hzb) hzreg
    have hxae' : Uloc y ((coordIso e).symm x) = v.fst x := hxae
    rw [show U ((coordIso e).symm x) = Uloc y ((coordIso e).symm x) from hUeq]
    exact hxae'
  have hae_union : ∀ᵐ x ∂volume.restrict (⋃ y ∈ T, E y),
      (fun x : 𝔼 => U ((coordIso e).symm x)) x = v.fst x := by
    rw [ae_restrict_biUnion_iff E hTcount]
    intro y _
    exact hloc_ae y
  -- cover Ω minus singular set
  let U_T : Set 𝔼 := ⋃ y ∈ T, E y
  have hU_T_subset : U_T ⊆ Ω := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨y, _, hxy⟩
    have hxB : (coordIso e).symm x ∈ B y := by
      have hdist : dist ((coordIso e).symm x) y.1 = dist x (coordIso e y.1) := by
        simpa using ((coordIso e).symm).dist_map x (coordIso e y.1)
      rw [show B y = Metric.ball y.1 (rloc y) from rfl, Metric.mem_ball, hdist]
      exact Metric.mem_ball.mp hxy
    have hsub := hballsub y hxB
    rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply] at hsub
    exact hsub
  have hcover_reg : Ω \ coneSingular e ⊆ U_T := by
    intro x hx
    rcases hx with ⟨hxΩ, hxsing⟩
    set z : RealConeModel κ ι := (coordIso e).symm x
    have hzS : z ∈ S := by
      refine ⟨?_, IsClassicalHarmonic.coordIso_symm_mem_regularModel e hxsing⟩
      rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
      exact hxΩ
    rcases hcover_T z hzS with ⟨y, hyT, hzy⟩
    have hxE : x ∈ E y := by
      have hzB : z ∈ B y := hzy
      have hzball : z ∈ Metric.ball y.1 (rloc y) := hzB
      have hxball : x ∈ Metric.ball (coordIso e y.1) (rloc y) := by
        rw [show x = coordIso e z by simp [z]]
        rw [Metric.mem_ball, (coordIso e).dist_map]
        exact Metric.mem_ball.mp hzball
      exact hxball
    exact Set.mem_iUnion₂.mpr ⟨y, hyT, hxE⟩
  have hdecomp : Ω = U_T ∪ (Ω ∩ coneSingular e) := by
    ext x
    constructor
    · intro hxΩ
      by_cases hxT : x ∈ U_T
      · exact Or.inl hxT
      · by_cases hxs : x ∈ coneSingular e
        · exact Or.inr ⟨hxΩ, hxs⟩
        · exact False.elim (hxT (hcover_reg ⟨hxΩ, hxs⟩))
    · intro hx
      rcases hx with hxT | hxS
      · exact hU_T_subset hxT
      · exact hxS.1
  have hsing_null : volume (Ω ∩ coneSingular e) = 0 := by
    have h1 : volume (coneSingular e) = 0 := by
      simpa using (ae_iff.mp (ae_notMem_coneSingular e))
    exact measure_mono_null Set.inter_subset_right h1
  have hae_union_plus : ∀ᵐ x ∂volume.restrict (U_T ∪ (Ω ∩ coneSingular e)),
      (fun x : 𝔼 => U ((coordIso e).symm x)) x = (v.fst : 𝔼 → ℝ) x := by
    rw [ae_restrict_union_iff]
    constructor
    · exact hae_union
    · have hzero : volume.restrict (Ω ∩ coneSingular e) = 0 :=
        Measure.restrict_eq_zero.mpr hsing_null
      rw [hzero, ae_zero]
      exact eventually_bot
  have hae_reg : ∀ᵐ x ∂volume.restrict Ω,
      (fun x : 𝔼 => U ((coordIso e).symm x)) x = (v.fst : 𝔼 → ℝ) x := by
    have hst : (U_T ∪ (Ω ∩ coneSingular e)) =ᵐ[volume] Ω :=
      Filter.EventuallyEq.of_eq hdecomp.symm
    exact ae_restrict_of_ae_eq_of_ae_restrict hst hae_union_plus
  refine ⟨U, ⟨?_, ?_⟩, hU_diff⟩
  · have hae_reg' : (fun x : 𝔼 => U ((coordIso e).symm x)) =ᵐ[volume.restrict Ω]
        (v.fst : 𝔼 → ℝ) := hae_reg
    exact Filter.EventuallyEq.symm hae_reg'
  · exact (hU_diff.of_le hn)

end ConicalKahler.Sobolev
