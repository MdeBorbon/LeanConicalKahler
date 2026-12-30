module

public import ConicalKahler.Real.Product
public import Mathlib.Topology.UniformSpace.AbstractCompletion
public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.MetricSpace.Completion

@[expose] public section

/-!
# Metric completion of the real cone models

The milestone-8 real models `ConeTwo β` and `ConeProduct β ι` carry the formally defined
cone distance (`coneDist` and its `L²` product). The tracked files record as outstanding the
identification with the metric completion of the punctured cone `ℂ \ {0}`.

Under fresh names in the namespace `ConicalKahler.CompletionM2` we prove:

* `coneTwo_completeSpace`: `ConeTwo β` is complete for the cone distance.
* `coneProduct_completeSpace`: `ConeProduct β ι` is complete for the product cone distance.
* `denseRange_puncturedCone`: the punctured cone `{p | p ≠ vertex}` is dense in `ConeTwo β`.
* `completionPuncturedCone`: `ConeTwo β` with the inclusion of the punctured cone is an
  abstract completion of the punctured cone.
* `puncturedCone_not_completeSpace`: the punctured cone is not complete (the vertex is the
  point added by completion).
* `exists_uniformEquiv_completion_puncturedCone`,
  `exists_isometryEquiv_completion_puncturedCone`: the Hausdorff completion of the punctured
  cone is isometric to `ConeTwo β`, extending the inclusion.
* `denseRange_regularProduct`: the regular part `{p | ∀ a, p.cone a ≠ 0}` is dense in
  `ConeProduct β ι`.
* `completionRegularProduct`, `exists_uniformEquiv_completion_regularProduct`,
  `exists_isometryEquiv_completion_regularProduct`: the same identification for the regular
  part of a product of cones; `regularProduct_not_completeSpace` says that when `κ` is
  nonempty the completion adds the singular stratum.

These are statements for the formally defined cone distances `coneDist` and the `L²` product
`ConeProduct` (which are the metric spaces of Milestone 8). Combined with the separate
identification of `coneDist` with the Riemannian length distance of `g_β` (outstanding
item 4(b)), the first block is the identification of the metric completion of
`(ℂ \ {0}, g_β)` with the cone `ConeTwo β` including its vertex.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology
open ConicalKahler

namespace ConicalKahler.CompletionM2

/-! ### Completeness of the cone and product metrics -/

/-- `ConeTwo β` is complete: `coord` is Lipschitz and `ℂ` is complete. -/
theorem coneTwo_completeSpace (β : ConeAngle) : CompleteSpace (ConeTwo β) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have h1 : CauchySeq (fun n => ConeTwo.coord (u n)) :=
    (ConeTwo.lipschitzWith_coord (β := β)).uniformContinuous.comp_cauchySeq hu
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete h1
  refine ⟨ConeTwo.mk z, ?_⟩
  have h2 : Tendsto (fun n => ConeTwo.mk (ConeTwo.coord (u n))) atTop
      (𝓝 (ConeTwo.mk z)) :=
    ((ConeTwo.lipschitzWith_mk (β := β)).continuous.tendsto z).comp hz
  simpa using h2

/-- `ConeProduct β ι` is complete: `coord` is Lipschitz and the Euclidean model is complete. -/
theorem coneProduct_completeSpace {κ ι : Type} [Fintype κ] [Fintype ι]
    (β : κ → ConeAngle) : CompleteSpace (ConeProduct β ι) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have h1 : CauchySeq (fun n => ConeProduct.coord (u n)) :=
    (ConeProduct.lipschitzWith_coord (β := β) (ι := ι)).uniformContinuous.comp_cauchySeq hu
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h1
  refine ⟨ConeProduct.mk p, ?_⟩
  have h2 : Tendsto (fun n => ConeProduct.mk (ConeProduct.coord (u n))) atTop
      (𝓝 (ConeProduct.mk p)) :=
    ((ConeProduct.lipschitzWith_mk (β := β) (ι := ι)).continuous.tendsto p).comp hp
  simpa [ConeProduct.mk, ConeProduct.coord] using h2

/-! ### The punctured cone and its completion -/

/-- The punctured cone: `ConeTwo β` with the vertex removed. -/
abbrev PuncturedCone (β : ConeAngle) : Type := {p : ConeTwo β // p ≠ ConeTwo.vertex}

/-- The inclusion of the punctured cone into the cone has dense range. -/
theorem denseRange_puncturedCone (β : ConeAngle) :
    DenseRange (Subtype.val : PuncturedCone β → ConeTwo β) := by
  rw [Metric.denseRange_iff]
  intro x r hr
  by_cases hx : x = ConeTwo.vertex
  · refine ⟨⟨ConeTwo.mk ((r / 2 : ℝ) : ℂ), ?_⟩, ?_⟩
    · intro hp
      have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by
        have := congrArg ConeTwo.coord hp
        simpa [ConeTwo.vertex] using this
      have hreal : r / 2 = 0 := Complex.ofReal_eq_zero.mp h0
      linarith
    · rw [hx, ConeTwo.dist_eq]
      change coneDist β.beta 0 ((r / 2 : ℝ) : ℂ) < r
      rw [coneDist_vertex_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  · exact ⟨⟨x, hx⟩, by simpa using hr⟩

/-- The punctured cone is exactly `ConeTwo β` minus the vertex. -/
theorem range_puncturedCone (β : ConeAngle) :
    Set.range (Subtype.val : PuncturedCone β → ConeTwo β) = {ConeTwo.vertex}ᶜ := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    exact a.2
  · intro hp
    exact ⟨⟨p, hp⟩, rfl⟩

/-- The punctured cone is not complete: it misses its vertex. -/
theorem puncturedCone_not_completeSpace (β : ConeAngle) :
    ¬ CompleteSpace (PuncturedCone β) := by
  intro hcomp
  let f : ℕ → ConeTwo β := fun n =>
    ConeTwo.mk (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hf_ne : ∀ n, f n ≠ ConeTwo.vertex := by
    intro n hp
    have h0 : (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) = 0 := by
      have := congrArg ConeTwo.coord hp
      simpa [f, ConeTwo.vertex] using this
    have hreal : (1 : ℝ) / ((n : ℝ) + 1) = 0 := Complex.ofReal_eq_zero.mp h0
    have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith
  let u : ℕ → PuncturedCone β := fun n => ⟨f n, hf_ne n⟩
  have hf_tend : Tendsto f atTop (𝓝 (ConeTwo.vertex)) := by
    have hreal : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hcomplex : Tendsto
        (fun n : ℕ => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have hcomp := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
      simpa only [Function.comp_def, Complex.ofReal_zero] using hcomp
    have h2 := ((ConeTwo.lipschitzWith_mk (β := β)).continuous.tendsto (0 : ℂ)).comp hcomplex
    simpa only [Function.comp_def, f, ConeTwo.vertex] using h2
  have hf_cauchy : CauchySeq f := hf_tend.cauchySeq
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff] at hf_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf_cauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Subtype.dist_eq]
    simpa [u] using hN m hm n hn
  let : CompleteSpace (PuncturedCone β) := hcomp
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hu
  have hqval : Tendsto (fun n => (u n).val) atTop (𝓝 q.val) :=
    (continuous_subtype_val.tendsto q).comp hq
  have hqval' : Tendsto f atTop (𝓝 q.val) := by simpa [u] using hqval
  have huniq : ConeTwo.vertex = q.val := tendsto_nhds_unique hf_tend hqval'
  exact q.2 huniq.symm

/-- **The completion of the punctured cone is `ConeTwo β`:** `ConeTwo β` together with the
inclusion of the punctured cone is an abstract completion. -/
noncomputable def completionPuncturedCone (β : ConeAngle) :
    AbstractCompletion (PuncturedCone β) where
  space := ConeTwo β
  coe := Subtype.val
  uniformStruct := inferInstance
  complete := coneTwo_completeSpace β
  separation := inferInstance
  isUniformInducing := ⟨rfl⟩
  dense := denseRange_puncturedCone β

/-- The Hausdorff uniform completion of `α` as an abstract completion, with its
syntactically visible space type. -/
noncomputable def hausdorffCompletionPkg (α : Type) [UniformSpace α] :
    AbstractCompletion α where
  space := UniformSpace.Completion α
  coe := fun a => (a : UniformSpace.Completion α)
  uniformStruct := inferInstance
  complete := inferInstance
  separation := inferInstance
  isUniformInducing := UniformSpace.Completion.isUniformInducing_coe α
  dense := UniformSpace.Completion.denseRange_coe

/-- The Hausdorff completion of the punctured cone is uniformly equivalent to `ConeTwo β`,
extending the inclusion. -/
theorem exists_uniformEquiv_completion_puncturedCone (β : ConeAngle) :
    ∃ e : UniformSpace.Completion (PuncturedCone β) ≃ᵤ ConeTwo β,
      ∀ p : PuncturedCone β, e (p : UniformSpace.Completion (PuncturedCone β)) = p.val := by
  let : UniformSpace (hausdorffCompletionPkg (PuncturedCone β)).space :=
    (hausdorffCompletionPkg (PuncturedCone β)).uniformStruct
  let : UniformSpace (completionPuncturedCone β).space :=
    (completionPuncturedCone β).uniformStruct
  change ∃ e : (hausdorffCompletionPkg (PuncturedCone β)).space ≃ᵤ
      (completionPuncturedCone β).space,
    ∀ p : PuncturedCone β,
      e (p : UniformSpace.Completion (PuncturedCone β)) = p.val
  refine ⟨AbstractCompletion.compareEquiv (hausdorffCompletionPkg (PuncturedCone β))
    (completionPuncturedCone β), ?_⟩
  intro p
  exact AbstractCompletion.compare_coe (hausdorffCompletionPkg (PuncturedCone β))
    (completionPuncturedCone β) p

/-- **Universal property of the completion of the punctured cone:** a uniformly continuous map
from the punctured cone to a complete separated uniform space extends uniquely to `ConeTwo β`. -/
theorem completionPuncturedCone_universal (β : ConeAngle) {γ : Type} [UniformSpace γ]
    [CompleteSpace γ] [T2Space γ] (f : PuncturedCone β → γ) (hf : UniformContinuous f) :
    ∃! F : ConeTwo β → γ, UniformContinuous F ∧ ∀ p : PuncturedCone β, F p.val = f p := by
  let pkg := completionPuncturedCone β
  let : UniformSpace pkg.space := pkg.uniformStruct
  let : CompleteSpace pkg.space := pkg.complete
  have hF : UniformContinuous (pkg.extend f) := pkg.uniformContinuous_extend
  have hFe : ∀ p : PuncturedCone β, (pkg.extend f) p.val = f p := fun p =>
    pkg.extend_coe hf p
  refine ⟨pkg.extend f, ⟨hF, hFe⟩, ?_⟩
  rintro F ⟨hFuc, hFc⟩
  exact (pkg.extend_unique hf hFuc (fun p => (hFc p).symm)).symm

/-- A uniform equivalence of the completion with `ConeTwo β` that extends the inclusion of the
punctured cone is an isometry. -/
theorem isometry_of_uniformEquiv_completion_puncturedCone (β : ConeAngle)
    (e : UniformSpace.Completion (PuncturedCone β) ≃ᵤ ConeTwo β)
    (he : ∀ p : PuncturedCone β,
      e (p : UniformSpace.Completion (PuncturedCone β)) = p.val) :
    Isometry e := by
  refine Isometry.of_dist_eq fun x y => ?_
  refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
  · have hc : Continuous fun z : UniformSpace.Completion (PuncturedCone β) ×
        UniformSpace.Completion (PuncturedCone β) =>
        dist (e z.1) (e z.2) :=
      (e.continuous.comp continuous_fst).dist (e.continuous.comp continuous_snd)
    exact isClosed_eq hc continuous_dist
  · intro a b
    simp only [he a, he b]
    rw [UniformSpace.Completion.dist_eq]
    exact (Subtype.dist_eq a b).symm

/-- **Isometric identification of the metric completion of the punctured cone with
`ConeTwo β`:** there is an isometry equivalence extending the inclusion of the punctured cone. -/
theorem exists_isometryEquiv_completion_puncturedCone (β : ConeAngle) :
    ∃ e : UniformSpace.Completion (PuncturedCone β) ≃ᵢ ConeTwo β,
      ∀ p : PuncturedCone β, e (p : UniformSpace.Completion (PuncturedCone β)) = p.val := by
  obtain ⟨e, he⟩ := exists_uniformEquiv_completion_puncturedCone β
  refine ⟨IsometryEquiv.mk e.toEquiv
    (isometry_of_uniformEquiv_completion_puncturedCone β e he), ?_⟩
  simpa using he


/-! ### The regular part of a product of cones -/

/-- The regular part of the product cone: all cone coordinates are nonzero (the locus where the
Riemannian metric `productConeMetric` is non-degenerate). -/
abbrev RegularProduct {κ : Type} (β : κ → ConeAngle) (ι : Type) [Fintype κ] [Fintype ι] : Type :=
  {p : ConeProduct β ι // ∀ a, RealConeModel.cone (ConeProduct.coord p) a ≠ 0}

/-- **The regular part is dense in the product cone.** -/
theorem denseRange_regularProduct {κ ι : Type} [Fintype κ] [Fintype ι]
    (β : κ → ConeAngle) :
    DenseRange (Subtype.val : RegularProduct β ι → ConeProduct β ι) := by
  rw [Metric.denseRange_iff]
  intro x r hr
  set p : RealConeModel κ ι := ConeProduct.coord x with hp
  set U : ℝ := ConeProduct.upperConst β with hUdef
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (ConeProduct.one_le_upperConst β)
  set S : ℝ := Real.sqrt (Fintype.card κ : ℝ) with hSdef
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  set δ : ℝ := r / (U * (S + 1)) with hδdef
  have hδ : 0 < δ := by
    apply div_pos hr
    positivity
  let c : κ → ℂ := fun a => if RealConeModel.cone p a = 0 then (δ : ℂ) else RealConeModel.cone p a
  let q : RealConeModel κ ι := RealConeModel.ofCones c p.eucl
  have hqcone : ∀ a, RealConeModel.cone q a = c a := fun a =>
    RealConeModel.cone_ofCones c p.eucl a
  have hqeucl : ∀ i, RealConeModel.eucl q i = RealConeModel.eucl p i := fun i =>
    RealConeModel.eucl_ofCones c p.eucl i
  have hqreg : ∀ a, RealConeModel.cone q a ≠ 0 := by
    intro a
    rw [hqcone]
    by_cases h : RealConeModel.cone p a = 0
    · simp [c, h, hδ.ne']
    · simp [c, h]
  have hnorm_sq : ‖q - p‖ ^ 2 ≤ (Fintype.card κ : ℝ) * δ ^ 2 := by
    rw [RealConeModel.norm_sub_sq_eq]
    have heucl : ∑ i, (RealConeModel.eucl q i - RealConeModel.eucl p i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hqeucl i]
    rw [heucl, add_zero]
    calc ∑ a, ‖RealConeModel.cone q a - RealConeModel.cone p a‖ ^ 2
        ≤ ∑ a, δ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases h : RealConeModel.cone p a = 0
          · have hc : RealConeModel.cone q a - RealConeModel.cone p a = (δ : ℂ) := by
              rw [hqcone]
              simp [c, h]
            rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, sq]
          · have hc : RealConeModel.cone q a - RealConeModel.cone p a = 0 := by
              rw [hqcone]
              simp [c, h]
            rw [hc, norm_zero]
            simpa using sq_nonneg δ
      _ = (Fintype.card κ : ℝ) * δ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnorm : ‖q - p‖ ≤ S * δ := by
    rw [← Real.sqrt_sq (norm_nonneg (q - p))]
    calc Real.sqrt (‖q - p‖ ^ 2) ≤ Real.sqrt ((Fintype.card κ : ℝ) * δ ^ 2) :=
          Real.sqrt_le_sqrt hnorm_sq
      _ = S * δ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ.le]
  have hdist_le : dist (ConeProduct.mk q : ConeProduct β ι) x ≤ U * (S * δ) := by
    have hb := (ConeProduct.dist_bounds_uniform (β := β) q (ConeProduct.coord x)).2
    calc dist (ConeProduct.mk q : ConeProduct β ι) x
        = dist (ConeProduct.mk q : ConeProduct β ι) (ConeProduct.mk p) := rfl
      _ ≤ U * ‖q - p‖ := hb
      _ ≤ U * (S * δ) := by gcongr
  have hlt : U * (S * δ) < r := by
    rw [hδdef]
    calc U * (S * (r / (U * (S + 1))))
        = r * (S / (S + 1)) := by
          field_simp
      _ < r * 1 := by
          apply mul_lt_mul_of_pos_left _ hr
          rw [div_lt_one (by positivity)]
          linarith
      _ = r := mul_one r
  refine ⟨⟨ConeProduct.mk q, ?_⟩, ?_⟩
  · simpa [ConeProduct.coord, ConeProduct.mk] using hqreg
  · change dist x (ConeProduct.mk q : ConeProduct β ι) < r
    rw [dist_comm]
    exact lt_of_le_of_lt hdist_le hlt

/-- **The completion of the regular part of a product of cones is `ConeProduct β ι`:**
`ConeProduct β ι` together with the inclusion of its regular part is an abstract completion. -/
noncomputable def completionRegularProduct {κ ι : Type} [Fintype κ] [Fintype ι]
    (β : κ → ConeAngle) : AbstractCompletion (RegularProduct β ι) where
  space := ConeProduct β ι
  coe := Subtype.val
  uniformStruct := inferInstance
  complete := coneProduct_completeSpace β
  separation := inferInstance
  isUniformInducing := ⟨rfl⟩
  dense := denseRange_regularProduct β

/-- The Hausdorff completion of the regular part is uniformly equivalent to
`ConeProduct β ι`, extending the inclusion. -/
theorem exists_uniformEquiv_completion_regularProduct {κ ι : Type} [Fintype κ] [Fintype ι]
    (β : κ → ConeAngle) :
    ∃ e : UniformSpace.Completion (RegularProduct β ι) ≃ᵤ ConeProduct β ι,
      ∀ p : RegularProduct β ι,
        e (p : UniformSpace.Completion (RegularProduct β ι)) = p.val := by
  let : UniformSpace (hausdorffCompletionPkg (RegularProduct β ι)).space :=
    (hausdorffCompletionPkg (RegularProduct β ι)).uniformStruct
  let : UniformSpace (completionRegularProduct (ι := ι) β).space :=
    (completionRegularProduct (ι := ι) β).uniformStruct
  change ∃ e : (hausdorffCompletionPkg (RegularProduct β ι)).space ≃ᵤ
      (completionRegularProduct (ι := ι) β).space,
    ∀ p : RegularProduct β ι,
      e (p : UniformSpace.Completion (RegularProduct β ι)) = p.val
  refine ⟨AbstractCompletion.compareEquiv (hausdorffCompletionPkg (RegularProduct β ι))
    (completionRegularProduct (ι := ι) β), ?_⟩
  intro p
  exact AbstractCompletion.compare_coe (hausdorffCompletionPkg (RegularProduct β ι))
    (completionRegularProduct (ι := ι) β) p

/-- A uniform equivalence of the completion of the regular part with `ConeProduct β ι` that extends
the inclusion is an isometry. -/
theorem isometry_of_uniformEquiv_completion_regularProduct {κ ι : Type} [Fintype κ] [Fintype ι]
    (β : κ → ConeAngle)
    (e : UniformSpace.Completion (RegularProduct β ι) ≃ᵤ ConeProduct β ι)
    (he : ∀ p : RegularProduct β ι,
      e (p : UniformSpace.Completion (RegularProduct β ι)) = p.val) :
    Isometry e := by
  refine Isometry.of_dist_eq fun x y => ?_
  refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
  · have hc : Continuous fun z : UniformSpace.Completion (RegularProduct β ι) ×
        UniformSpace.Completion (RegularProduct β ι) =>
        dist (e z.1) (e z.2) :=
      (e.continuous.comp continuous_fst).dist (e.continuous.comp continuous_snd)
    exact isClosed_eq hc continuous_dist
  · intro a b
    simp only [he a, he b]
    rw [UniformSpace.Completion.dist_eq]
    exact (Subtype.dist_eq a b).symm

/-- **Isometric identification of the metric completion of the regular part with
`ConeProduct β ι`:** there is an isometry equivalence extending the inclusion. -/
theorem exists_isometryEquiv_completion_regularProduct {κ ι : Type} [Fintype κ] [Fintype ι]
    (β : κ → ConeAngle) :
    ∃ e : UniformSpace.Completion (RegularProduct β ι) ≃ᵢ ConeProduct β ι,
      ∀ p : RegularProduct β ι,
        e (p : UniformSpace.Completion (RegularProduct β ι)) = p.val := by
  obtain ⟨e, he⟩ := exists_uniformEquiv_completion_regularProduct (ι := ι) β
  refine ⟨IsometryEquiv.mk e.toEquiv
    (isometry_of_uniformEquiv_completion_regularProduct β e he), ?_⟩
  simpa using he


/-- The regular part of a product cone with at least one cone factor is not complete: the
singular stratum (some cone coordinate zero) lies in its closure. -/
theorem regularProduct_not_completeSpace {κ ι : Type} [Fintype κ] [Fintype ι] [Nonempty κ]
    (β : κ → ConeAngle) : ¬ CompleteSpace (RegularProduct β ι) := by
  intro hcomp
  classical
  let c : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
  have hc_pos : ∀ n, 0 < c n := fun n => by unfold c; positivity
  let q : ℕ → RealConeModel κ ι := fun n =>
    RealConeModel.ofCones (fun _ : κ => (c n : ℂ)) (fun _ : ι => (0 : ℝ))
  have hqcone : ∀ n (a : κ), RealConeModel.cone (q n) a = (c n : ℂ) := fun n a =>
    RealConeModel.cone_ofCones (fun _ : κ => (c n : ℂ)) (fun _ : ι => (0 : ℝ)) a
  have hqreg : ∀ n, ∀ a, RealConeModel.cone (q n) a ≠ 0 := by
    intro n a
    rw [hqcone n a]
    exact Complex.ofReal_ne_zero.mpr (hc_pos n).ne'
  let u : ℕ → RegularProduct β ι := fun n =>
    ⟨ConeProduct.mk (q n), by
      intro a
      exact hqreg n a⟩
  have hq_norm : ∀ n, ‖q n‖ = c n * Real.sqrt (Fintype.card κ : ℝ) := by
    intro n
    have hsq : ‖q n‖ ^ 2 = (Fintype.card κ : ℝ) * (c n) ^ 2 := by
      rw [RealConeModel.norm_sq_eq]
      have h1 : ∑ a : κ, ‖RealConeModel.cone (q n) a‖ ^ 2 =
          (Fintype.card κ : ℝ) * (c n) ^ 2 := by
        calc ∑ a : κ, ‖RealConeModel.cone (q n) a‖ ^ 2
            = ∑ _a : κ, ‖(c n : ℂ)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [hqcone n a]
          _ = (Fintype.card κ : ℝ) * ‖(c n : ℂ)‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (Fintype.card κ : ℝ) * (c n) ^ 2 := by
              rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h2 : ∑ i : ι, RealConeModel.eucl (q n) i ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [q]
      rw [h1, h2, add_zero]
    rw [← Real.sqrt_sq (norm_nonneg (q n)), hsq]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (hc_pos n).le]
    ring
  have hc_tend : Tendsto c atTop (𝓝 0) := by
    unfold c
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hnorm_tend : Tendsto (fun n => ‖q n‖) atTop (𝓝 0) := by
    have h := hc_tend.mul_const (Real.sqrt (Fintype.card κ : ℝ))
    simpa [hq_norm] using h
  have hq_tend0 : Tendsto (fun n => q n) atTop (𝓝 (0 : RealConeModel κ ι)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa using hnorm_tend
  have hq_tend : Tendsto (fun n => ConeProduct.mk (q n) : ℕ → ConeProduct β ι) atTop
      (𝓝 (ConeProduct.mk (0 : RealConeModel κ ι))) := by
    have hcont := (ConeProduct.lipschitzWith_mk (β := β) (ι := ι)).continuous.tendsto
      (0 : RealConeModel κ ι)
    exact hcont.comp hq_tend0
  have hu_cauchy : CauchySeq u := by
    have hcauchy : CauchySeq (fun n => ConeProduct.mk (q n) : ℕ → ConeProduct β ι) :=
      hq_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Subtype.dist_eq]
    simpa [u] using hN m hm n hn
  let : CompleteSpace (RegularProduct β ι) := hcomp
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hwval : Tendsto (fun n => (u n).val) atTop (𝓝 w.val) :=
    (continuous_subtype_val.tendsto w).comp hw
  have hwval' : Tendsto (fun n => ConeProduct.mk (q n) : ℕ → ConeProduct β ι) atTop
      (𝓝 w.val) := by
    simpa [u] using hwval
  have hlim : w.val = ConeProduct.mk (0 : RealConeModel κ ι) :=
    tendsto_nhds_unique hwval' hq_tend
  obtain ⟨a₀⟩ := ‹Nonempty κ›
  have hcone0 : RealConeModel.cone (ConeProduct.coord (β := β) (ConeProduct.mk (β := β)
      (0 : RealConeModel κ ι))) a₀ = 0 := by
    simp [ConeProduct.coord, ConeProduct.mk, RealConeModel.cone_zero]
  have hcongr := congrArg (fun x : ConeProduct β ι =>
    RealConeModel.cone (ConeProduct.coord (β := β) x) a₀) hlim
  rw [hcone0] at hcongr
  exact w.2 a₀ hcongr


/-- **Universal property of the completion of the regular part of a product cone.** -/
theorem completionRegularProduct_universal {κ ι : Type} [Fintype κ] [Fintype ι]
    (β : κ → ConeAngle) {γ : Type} [UniformSpace γ] [CompleteSpace γ] [T2Space γ]
    (f : RegularProduct β ι → γ) (hf : UniformContinuous f) :
    ∃! F : ConeProduct β ι → γ, UniformContinuous F ∧
      ∀ p : RegularProduct β ι, F p.val = f p := by
  let pkg := completionRegularProduct (ι := ι) β
  let : UniformSpace pkg.space := pkg.uniformStruct
  let : CompleteSpace pkg.space := pkg.complete
  have hF : UniformContinuous (pkg.extend f) := pkg.uniformContinuous_extend
  have hFe : ∀ p : RegularProduct β ι, (pkg.extend f) p.val = f p := fun p =>
    pkg.extend_coe hf p
  refine ⟨pkg.extend f, ⟨hF, hFe⟩, ?_⟩
  rintro F ⟨hFuc, hFc⟩
  exact (pkg.extend_unique hf hFuc (fun p => (hFc p).symm)).symm


end ConicalKahler.CompletionM2
