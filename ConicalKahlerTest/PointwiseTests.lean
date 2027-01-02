module

public import ConicalKahler.Schauder.PointwiseSchauder

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ContDiff ENNReal Real
open ConicalKahler ConicalKahler.RealConeModel ConicalKahler.Sobolev
open ConicalKahler.Sobolev.M5Pointwise
open ConicalKahler.Sobolev.M7Campanato

namespace ConicalKahler.Test.M3Pointwise

/-- One cone of angle `4π/3` and one Euclidean line. -/
noncomputable def angleTwoThirds : Fin 1 → ConeAngle :=
  fun _ => ⟨2 / 3, by norm_num⟩

/-- Coordinates `(x, y, s)` on the three-dimensional model. -/
noncomputable def coordsThree : RealConeIndex (Fin 1) (Fin 1) ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (by simp)

local notation "𝕄" => RealConeModel (Fin 1) (Fin 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The Campanato decay predicate at the fixed exponent `α = 1/4` and dimension `d = 3`. -/
def CampanatoDecayTwoThirds (g : 𝕄 → ℝ) (x : 𝕄) (τ K : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
    IntegrableOn (fun y => (g y - τ) ^ 2)
      (ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct angleTwoThirds (Fin 1)) ρ)
      volume ∧
    Real.sqrt ((ρ ^ 3)⁻¹ *
      ∫ y in ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct angleTwoThirds (Fin 1)) ρ,
        (g y - τ) ^ 2) ≤ K * ρ ^ (1 / 4 : ℝ)

/-- All pointwise conclusions at one centre, with the same constant and representative as the
whole-ball theorem. -/
def PointwiseAtProperties (C : ℝ) (f : 𝕄 → ℝ)
    (u : L2Pair volume (ball (0 : 𝔼) 2)) (H₀ : ℝ) (U : 𝕄 → ℝ)
    (D : D2Op angleTwoThirds (Fin 1)) (g : 𝕄 → ℝ) (x : 𝕄) : Prop :=
  |g x| ≤ C * (|f 0| + H₀ + ‖u.fst‖) ∧
  Tendsto (fun r : ℝ => m7Avg (D.eval U) (ball x r)) (𝓝[>] 0) (𝓝 (g x)) ∧
  (∀ τ : ℝ, (∃ K : ℝ, CampanatoDecayTwoThirds (D.eval U) x τ K) → τ = g x) ∧
  (∀ H : ℝ, 0 ≤ H →
    (∀ y, dist (ConeProduct.mk x : ConeProduct angleTwoThirds (Fin 1))
      (ConeProduct.mk y) < 1 →
      |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct angleTwoThirds (Fin 1))
        (ConeProduct.mk y) ^ (1 / 4 : ℝ)) →
    ∃ K : ℝ, 0 ≤ K ∧ |g x| + K ≤ C * (|f x| + H + ‖u.fst‖) ∧
      CampanatoDecayTwoThirds g x (g x) K)

/-- The regular-locus, almost-everywhere, and whole-unit-ball Hölder conclusions. -/
def PointwiseGlobalProperties (C : ℝ) (f : 𝕄 → ℝ)
    (u : L2Pair volume (ball (0 : 𝔼) 2)) (H₀ : ℝ) (U : 𝕄 → ℝ)
    (D : D2Op angleTwoThirds (Fin 1)) (g : 𝕄 → ℝ) : Prop :=
  (∀ y ∈ ball (0 : 𝕄) 1 ∩ regularModel (Fin 1) (Fin 1), g y = D.eval U y) ∧
  g =ᵐ[volume] D.eval U ∧
  (∀ x ∈ ball (0 : 𝕄) 1, ∀ y ∈ ball (0 : 𝕄) 1,
    |g x - g y| ≤ C * (|f 0| + H₀ + ‖u.fst‖) *
      dist (ConeProduct.mk x : ConeProduct angleTwoThirds (Fin 1))
        (ConeProduct.mk y) ^ (1 / 4 : ℝ))

/-- The pointwise theorem specialised to `C(S¹_{4π/3}) × ℝ`, `μ = 1/2`, `α = 1/4`.
The existential constant is outside all data, and `U` is chosen before `D`, as in the source
theorem. -/
theorem pointwise_schauder_extension_twoThirds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : 𝕄 → ℝ)
      (F : Lp ℝ 2 (volume.restrict (ball (0 : 𝔼) 2)))
      (u : L2Pair volume (ball (0 : 𝔼) 2)) (H₀ : ℝ),
      (∀ y ∈ ball (0 : 𝕄) 2, ∀ z ∈ ball (0 : 𝕄) 2,
        |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct angleTwoThirds (Fin 1))
          (ConeProduct.mk z) ^ (1 / 4 : ℝ)) →
      (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 2)]
        (fun x => f ((coordIso coordsThree).symm x)) →
      (coneCoeff angleTwoThirds coordsThree).IsWeakSolution (-F) u →
      ∃ U : 𝕄 → ℝ, IsRep coordsThree u U ∧
        ∀ D : D2Op angleTwoThirds (Fin 1), ∃ g : 𝕄 → ℝ,
          PointwiseGlobalProperties C f u H₀ U D g ∧
          ∀ x ∈ ball (0 : 𝕄) 1, PointwiseAtProperties C f u H₀ U D g x := by
  obtain ⟨C, hC, h⟩ := pointwise_schauder_extension (d := 3) (by norm_num)
    angleTwoThirds (fun a => by norm_num [angleTwoThirds]) coordsThree
    (μ := 1 / 2) (α := 1 / 4) (by norm_num)
    (fun a => by norm_num [angleTwoThirds, holderExponentBound])
    (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro f F u H₀ hH hF hu
  obtain ⟨U, hU, h⟩ := h f F u H₀ hH hF hu
  refine ⟨U, hU, ?_⟩
  intro D
  obtain ⟨g, hreg, hae, hsup, hholder, havg, hunique, hlocal⟩ := h D
  refine ⟨g, ?_, ?_⟩
  · exact ⟨hreg, hae, hholder⟩
  · intro x hx
    refine ⟨hsup x hx, havg x hx, ?_, ?_⟩
    · intro τ hτ
      exact hunique x hx τ hτ
    · intro H hH0 hfx
      obtain ⟨K, hK, hbound, hdec⟩ := hlocal x hx H hH0 hfx
      exact ⟨K, hK, hbound, hdec⟩

/-- A regular nonvertex point in the unit ball. -/
noncomputable def nonvertexPoint : 𝕄 :=
  RealConeModel.ofCones (fun _ => (1 / 2 : ℂ)) (fun _ => (0 : ℝ))

lemma nonvertexPoint_norm_sq : ‖nonvertexPoint‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
  rw [RealConeModel.norm_sq_eq]
  norm_num [nonvertexPoint, Fin.sum_univ_two]

lemma nonvertexPoint_mem_ball : nonvertexPoint ∈ ball (0 : 𝕄) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  have h := nonvertexPoint_norm_sq
  have hn := norm_nonneg nonvertexPoint
  nlinarith

lemma nonvertexPoint_regular : nonvertexPoint ∈ regularModel (Fin 1) (Fin 1) := by
  intro a
  simp [nonvertexPoint]

/-- The full specialised pointwise statement at one fixed centre. -/
def PointwiseAtStatement (x : 𝕄) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : 𝕄 → ℝ)
    (F : Lp ℝ 2 (volume.restrict (ball (0 : 𝔼) 2)))
    (u : L2Pair volume (ball (0 : 𝔼) 2)) (H₀ : ℝ),
    (∀ y ∈ ball (0 : 𝕄) 2, ∀ z ∈ ball (0 : 𝕄) 2,
      |f y - f z| ≤ H₀ * dist (ConeProduct.mk y : ConeProduct angleTwoThirds (Fin 1))
        (ConeProduct.mk z) ^ (1 / 4 : ℝ)) →
    (F : 𝔼 → ℝ) =ᵐ[volume.restrict (ball (0 : 𝔼) 2)]
      (fun x => f ((coordIso coordsThree).symm x)) →
    (coneCoeff angleTwoThirds coordsThree).IsWeakSolution (-F) u →
    ∃ U : 𝕄 → ℝ, IsRep coordsThree u U ∧
      ∀ D : D2Op angleTwoThirds (Fin 1), ∃ g : 𝕄 → ℝ,
        PointwiseGlobalProperties C f u H₀ U D g ∧
        PointwiseAtProperties C f u H₀ U D g x

/-- The specialised pointwise theorem at the vertex. -/
theorem pointwise_schauder_extension_twoThirds_vertex : PointwiseAtStatement 0 := by
  obtain ⟨C, hC, h⟩ := pointwise_schauder_extension_twoThirds
  refine ⟨C, hC, ?_⟩
  intro f F u H₀ hH hF hu
  obtain ⟨U, hU, h⟩ := h f F u H₀ hH hF hu
  refine ⟨U, hU, ?_⟩
  intro D
  obtain ⟨g, hg, hpoint⟩ := h D
  exact ⟨g, hg, hpoint 0 (by simp)⟩

/-- The specialised pointwise theorem at an explicit regular nonvertex point. -/
theorem pointwise_schauder_extension_twoThirds_nonvertex :
    PointwiseAtStatement nonvertexPoint := by
  obtain ⟨C, hC, h⟩ := pointwise_schauder_extension_twoThirds
  refine ⟨C, hC, ?_⟩
  intro f F u H₀ hH hF hu
  obtain ⟨U, hU, h⟩ := h f F u H₀ hH hF hu
  refine ⟨U, hU, ?_⟩
  intro D
  obtain ⟨g, hg, hpoint⟩ := h D
  exact ⟨g, hg, hpoint nonvertexPoint nonvertexPoint_mem_ball⟩

/-- Campanato decay is invariant under almost-everywhere replacement of the function. -/
lemma campanatoDecayTwoThirds_congr_ae {g h : 𝕄 → ℝ} {x : 𝕄} {τ K : ℝ}
    (hgh : g =ᵐ[volume] h) (hdec : CampanatoDecayTwoThirds g x τ K) :
    CampanatoDecayTwoThirds h x τ K := by
  intro ρ hρ hρle
  obtain ⟨hi, hb⟩ := hdec ρ hρ hρle
  have hae : (fun y => (g y - τ) ^ 2) =ᵐ[volume.restrict
      (ConeProduct.mk ⁻¹' ball (ConeProduct.mk x : ConeProduct angleTwoThirds (Fin 1)) ρ)]
      (fun y => (h y - τ) ^ 2) := by
    filter_upwards [ae_restrict_of_ae hgh] with y hy
    rw [hy]
  refine ⟨hi.congr_fun_ae hae, ?_⟩
  have heq : (∫ y in ConeProduct.mk ⁻¹' ball
      (ConeProduct.mk x : ConeProduct angleTwoThirds (Fin 1)) ρ, (g y - τ) ^ 2) =
      ∫ y in ConeProduct.mk ⁻¹' ball
        (ConeProduct.mk x : ConeProduct angleTwoThirds (Fin 1)) ρ, (h y - τ) ^ 2 :=
    integral_congr_ae hae
  rw [← heq]
  exact hb

/-- The pointwise properties give a literal unique Campanato constant once the local
estimate supplies decay for the extension itself. -/
theorem existsUnique_campanatoConstant_of_properties {C : ℝ} {f : 𝕄 → ℝ}
    {u : L2Pair volume (ball (0 : 𝔼) 2)} {H₀ : ℝ} {U : 𝕄 → ℝ}
    {D : D2Op angleTwoThirds (Fin 1)} {g : 𝕄 → ℝ} {x : 𝕄}
    (hglobal : PointwiseGlobalProperties C f u H₀ U D g)
    (hpoint : PointwiseAtProperties C f u H₀ U D g x)
    (hgdec : ∃ K : ℝ, CampanatoDecayTwoThirds g x (g x) K) :
    ∃! τ : ℝ, ∃ K : ℝ, CampanatoDecayTwoThirds (D.eval U) x τ K := by
  obtain ⟨K, hK⟩ := hgdec
  have hDdec : CampanatoDecayTwoThirds (D.eval U) x (g x) K :=
    campanatoDecayTwoThirds_congr_ae hglobal.2.1 hK
  refine ⟨g x, ⟨K, hDdec⟩, ?_⟩
  intro τ hτ
  exact hpoint.2.2.1 τ hτ

/-- In particular, the source theorem's local Hölder hypothesis is enough for the literal
existence-and-uniqueness formulation; no additional Campanato hypothesis is needed. -/
theorem existsUnique_campanatoConstant_of_local {C : ℝ} {f : 𝕄 → ℝ}
    {u : L2Pair volume (ball (0 : 𝔼) 2)} {H₀ : ℝ} {U : 𝕄 → ℝ}
    {D : D2Op angleTwoThirds (Fin 1)} {g : 𝕄 → ℝ} {x : 𝕄}
    (hglobal : PointwiseGlobalProperties C f u H₀ U D g)
    (hpoint : PointwiseAtProperties C f u H₀ U D g x)
    (H : ℝ) (hH : 0 ≤ H)
    (hfx : ∀ y, dist (ConeProduct.mk x : ConeProduct angleTwoThirds (Fin 1))
      (ConeProduct.mk y) < 1 →
      |f y - f x| ≤ H * dist (ConeProduct.mk x : ConeProduct angleTwoThirds (Fin 1))
        (ConeProduct.mk y) ^ (1 / 4 : ℝ)) :
    ∃! τ : ℝ, ∃ K : ℝ, CampanatoDecayTwoThirds (D.eval U) x τ K := by
  apply existsUnique_campanatoConstant_of_properties hglobal hpoint
  obtain ⟨K, hK, -, hdec⟩ := hpoint.2.2.2 H hH hfx
  exact ⟨K, hdec⟩

end ConicalKahler.Test.M3Pointwise
