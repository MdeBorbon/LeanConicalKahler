module

public import ConicalKahler.Laplacian.WeakCovariantHessian

noncomputable section

open Filter Topology MeasureTheory Set Metric
open scoped ContDiff ENNReal Real
open ConicalKahler ConicalKahler.RealConeModel ConicalKahler.Sobolev
open ConicalKahler.Sobolev.WeakCovariant

namespace ConicalKahler.Test.M3WeakHessian

/-- One cone factor with `β = 2/3`. -/
noncomputable def oneAngle : Unit → ConeAngle :=
  fun _ => ⟨2 / 3, by norm_num⟩

/-- Two cone factors and one Euclidean line. -/
noncomputable def productAngles : Fin 2 → ConeAngle :=
  ![⟨1 / 2, by norm_num⟩, ⟨1 / 3, by norm_num⟩]

/-- Classical weak Hessians agree with the polar orthonormal Hessian on one cone. -/
theorem classicalWeakHessian_apply_eq_modelOrthHess_oneCone
    {Ω : Set (RealConeModel Unit Empty)} {U : RealConeModel Unit Empty → ℝ}
    (hU : ContDiffOn ℝ 2 U (regularModel Unit Empty))
    (hu_mem : MemLp U 2 (volume.restrict Ω))
    (hG_mem : ∀ k, MemLp (classicalGrad oneAngle U k) 2 (volume.restrict Ω))
    (hH_mem : ∀ i j, MemLp (classicalHess oneAngle U i j) 2 (volume.restrict Ω))
    {y : RealConeModel Unit Empty} (hy : y ∈ regularModel Unit Empty)
    (i j : ConeVar Unit Empty) :
    (classicalWeakHessian oneAngle Ω U hU hu_mem hG_mem hH_mem).H i j y =
      modelOrthHess oneAngle U i j y :=
  classicalWeakHessian_apply_eq_modelOrthHess oneAngle hU hu_mem hG_mem hH_mem hy i j

/-- Uniqueness of weak covariant Hessians on a bounded open product domain. -/
theorem weakCovariantHessian_eq_ae_all_product
    {Ω : Set (RealConeModel (Fin 2) (Fin 1))} (hΩopen : IsOpen Ω)
    (hΩfin : volume Ω < ⊤) {u : RealConeModel (Fin 2) (Fin 1) → ℝ}
    {G : ConeVar (Fin 2) (Fin 1) → RealConeModel (Fin 2) (Fin 1) → ℝ}
    (A B : WeakCovariantHessian productAngles Ω u G) (i j : ConeVar (Fin 2) (Fin 1)) :
    A.H i j =ᵐ[volume.restrict Ω] B.H i j :=
  A.eq_ae_all hΩopen hΩfin B i j

/-- Symmetry of a weak covariant Hessian on a bounded open product domain. -/
theorem weakCovariantHessian_symm_ae_all_product
    {Ω : Set (RealConeModel (Fin 2) (Fin 1))} (hΩopen : IsOpen Ω)
    (hΩfin : volume Ω < ⊤) {u : RealConeModel (Fin 2) (Fin 1) → ℝ}
    {G : ConeVar (Fin 2) (Fin 1) → RealConeModel (Fin 2) (Fin 1) → ℝ}
    (A : WeakCovariantHessian productAngles Ω u G) (i j : ConeVar (Fin 2) (Fin 1)) :
    A.H i j =ᵐ[volume.restrict Ω] A.H j i :=
  A.symm_ae_all hΩopen hΩfin i j

end ConicalKahler.Test.M3WeakHessian
