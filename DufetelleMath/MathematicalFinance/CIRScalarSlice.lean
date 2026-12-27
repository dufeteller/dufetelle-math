/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarRepresentativeDenominatorBounds
import DufetelleMath.MathematicalFinance.CIRStationaryCenterPureSource

/-! Classical price slices of physical scalar jets and their Bochner representatives. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async true
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local notation "B" => BoundedContinuousFunction ℝ ℝ

private theorem hasDerivAt_of_continuous_price_test {f g : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, g x * φ x) = -(∫ x, f x * deriv φ x))
    (F G : B) (hF : F =ᵐ[volume] f) (hG : G =ᵐ[volume] g) (x : ℝ) :
    HasDerivAt (fun y => F y) (G x) x := by
  obtain ⟨c,he,_,_⟩ := LSV.weak_derivative_has_ac_representative f g hf hg h
  have hc : Continuous (fun y => c + ∫ t in 0..y, G t) :=
    continuous_const.add (intervalIntegral.continuous_primitive G.continuous.intervalIntegrable 0)
  have heq : (fun y => F y) = (fun y => c + ∫ t in 0..y, G t) := by
    apply (F.continuous.ae_eq_iff_eq volume hc).mp
    filter_upwards [hF,he] with y hy hy'
    refine (hy.trans hy').trans (congrArg (c + ·) ?_)
    exact intervalIntegral.integral_congr_ae (hG.symm.mono fun _ ht _ => ht)
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (G.continuous.intervalIntegrable 0 x)
    G.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter G.continuous.continuousAt).const_add c

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "U" => cirScalarBochnerJetDomain hT s
local notation "C" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos
local notation "H[" j "]" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "F[" z "," t "]" => scalarPriceRepresentative hT hs z t
local notation "J[" z "," j "]" => cirScalarBochnerJet hT s z j

/-- Bounded continuous representative of the first price derivative. -/
noncomputable def scalarPriceDerivativeRepresentative (z : U) : Θ → B :=
  (exists_cirUniformScalarPriceTimeSpace_multiplier hT s z ⟨1,hs⟩).choose

local notation "G[" z "," t "]" => scalarPriceDerivativeRepresentative hT hs z t

theorem scalarPriceDerivativeRepresentative_ae (z : U) (j : ℤ) (t : Θ) :
    G[z,t] =ᵐ[volume] ((z.val j).val.1 t).val ⟨1,hs.trans (Nat.le_succ _)⟩ :=
  (exists_cirUniformScalarPriceTimeSpace_multiplier hT s z ⟨1,hs⟩).choose_spec.2.2 j t

/-- The uniform scalar trace has its classical price derivative at every date,
including both endpoints of the time interval. -/
theorem hasDerivAt_scalarPriceRepresentative (z : U) (t : Θ) (x : ℝ) :
    HasDerivAt (fun y => F[z,t] y) (G[z,t] x) x := by
  let i : Fin s := ⟨0,by omega⟩
  let u := ((z.val 0).val.1 t).val
  exact hasDerivAt_of_continuous_price_test
    (locallyIntegrable_of_memLp_priceDensity (hw 0) (hp 0) (Lp.memLp (u i.castSucc)))
    (locallyIntegrable_of_memLp_priceDensity (hw 0) (hp 0) (Lp.memLp (u i.succ)))
    (weightedScalarPriceTimeJet_trace_weakTest (hw 0) (hp 0) hT s (z.val 0) t i)
    F[z,t] G[z,t] (scalarPriceRepresentative_ae hT hs z 0 t)
      (scalarPriceDerivativeRepresentative_ae hT hs z 0 t) x

theorem deriv_scalarPriceRepresentative (z : U) (t : Θ) :
    deriv (F[z,t]) = (G[z,t] : ℝ → ℝ) :=
  funext fun x => (hasDerivAt_scalarPriceRepresentative hT hs z t x).deriv

theorem contDiff_scalarPriceRepresentative (z : U) (t : Θ) :
    ContDiff ℝ 1 (F[z,t]) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (hasDerivAt_scalarPriceRepresentative hT hs z t x).differentiableAt,?_⟩
  rw [deriv_scalarPriceRepresentative hT hs z t]
  exact (G[z,t]).continuous

/-- The value and price derivative have the same uniform budget. -/
theorem scalarPriceRepresentative_value_deriv_le (z : U) (t : Θ) (x : ℝ) :
    |F[z,t] x| ≤ C * cirScalarTimeJetNorm (s := s) hT z ∧
    |deriv (F[z,t]) x| ≤ C * cirScalarTimeJetNorm (s := s) hT z := by
  rw [deriv_scalarPriceRepresentative hT hs z t]
  exact ⟨((F[z,t]).norm_coe_le_norm x).trans (norm_scalarPriceRepresentative_le hT hs z t),
    ((G[z,t]).norm_coe_le_norm x).trans
      ((exists_cirUniformScalarPriceTimeSpace_multiplier hT s z ⟨1,hs⟩).choose_spec.1 t)⟩

private theorem scalarSlice_bochner_trace_ae (z : U) (j : ℤ) (i : Fin (s+1)) :
    ∀ᵐ t ∂τ, cirScalarBochnerJet hT s z j i.val t =
      weightedScalarPriceTimeJet_trace (hw j) (hp j) hT s (z.val j) i (clampTimeInterval hT t) := by
  filter_upwards [weightedScalarPriceTimeJet_trace_bochner_ae (hw j) (hp j) hT s (z.val j) i] with t ht
  have he := congrArg (fun f : Lp H[j] 2 τ => f t)
    (cirScalarBochnerJet_apply hT s z j (d := i.val) i.isLt.le)
  exact he.trans ht.symm

/-- The classical representative and its derivative realize the first two
Bochner coordinates as Lebesgue classes on the entire price line. -/
theorem scalarPriceRepresentative_bochner_ae (z : U) (j : ℤ) :
    ∀ᵐ t ∂τ, (J[z,j] 0 t =ᵐ[volume] F[z,clampTimeInterval hT t]) ∧
      (J[z,j] 1 t =ᵐ[volume] deriv (F[z,clampTimeInterval hT t])) := by
  have h₀ := scalarSlice_bochner_trace_ae hT (s := s) z j 0
  have h₁ := scalarSlice_bochner_trace_ae hT (s := s) z j ⟨1,hs.trans (Nat.le_succ _)⟩
  refine (h₀.and h₁).mono fun t ht => ?_
  let a := clampTimeInterval hT t
  refine ⟨?_,?_⟩
  · exact (scalarPriceRepresentative_ae hT hs z j a).mono fun x hx =>
      (congrArg (fun f : H[j] => f x) ht.1).trans hx.symm
  · exact (scalarPriceDerivativeRepresentative_ae hT hs z j a).mono fun x hx =>
      (congrArg (fun f : H[j] => f x) ht.2).trans
        (hx.symm.trans (congrFun (deriv_scalarPriceRepresentative hT hs z a).symm x))

variable {hT}

/-- The physical center has value one and zero first price derivative,
including when the latter is only a square-time coordinate. -/
theorem IsCIRScalarCenter.bochner_ae {z : U} (hz : IsCIRScalarCenter hT s z) (j : ℤ) :
    ∀ᵐ t ∂τ, (J[z,j] 0 t =ᵐ[volume] fun _ => (1 : ℝ)) ∧
      (J[z,j] 1 t =ᵐ[volume] fun _ => (0 : ℝ)) := by
  have h₀ := scalarSlice_bochner_trace_ae hT (s := s) z j 0
  refine (h₀.and (cirScalarBochnerJet_weakTest hT s z j)).mono fun t ht => ?_
  have hOne : J[z,j] 0 t =ᵐ[volume] fun _ => (1 : ℝ) :=
    (hz j (clampTimeInterval hT t)).mono fun x hx =>
      (congrArg (fun f : H[j] => f x) ht.1).trans hx
  refine ⟨hOne,?_⟩
  apply ae_eq_of_integral_contDiff_smul_eq (cirScalarBochnerJet_locallyIntegrable hT s z j 1 t)
    (continuous_const.locallyIntegrable)
  intro φ hφ hc
  have h := LSV.ac_weak_derivative_test (F := fun _ => (1 : ℝ)) (D := fun _ => 0)
    (fun _ _ => (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => (1 : ℝ)) _).absolutelyContinuousOnInterval)
    (ae_of_all _ fun x => (hasDerivAt_const x (1 : ℝ)).deriv) φ hφ hc
  have he := integral_congr_ae (hOne.mono fun x hx => congrArg (·*deriv φ x) hx)
  simpa only [smul_eq_mul,mul_comm (φ _)] using
    (ht.2 0 (Nat.zero_lt_succ s) φ hφ hc).trans ((congrArg Neg.neg he).trans h.symm)

end DufetelleMath.MathematicalFinance
