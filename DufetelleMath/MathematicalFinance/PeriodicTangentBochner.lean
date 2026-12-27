/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicNonlinearSourceAnalytic
import DufetelleMath.MathematicalFinance.PeriodicContinuousDataEmbedding
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import DufetelleMath.MathematicalFinance.PeriodicRenormalizedHigherEnergyGraph
import DufetelleMath.MathematicalFinance.TangentHigherPhysicalTimePath
import DufetelleMath.MathematicalFinance.PeriodicTangentMoment
import DufetelleMath.MathematicalFinance.PeriodicTangentSourceSpatial

/-! The density differential from the periodic time algebra to the physical
strong parabolic graph, including its identification by smooth coefficient jets. -/

open Filter MeasureTheory Set LSV LSV.CommonMarginal
open scoped Ring

namespace DufetelleMath.MathematicalFinance

local notation "H" => periodicSobolevHn 1 1
private noncomputable abbrev μ (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private abbrev Z := PeriodicSobolevTimeAlgebra hT s

/-- Write the strong Bochner coordinate of an algebra product as a pointwise Sobolev product. -/
theorem periodicSobolevTimeAlgebra_ae_value_mul (a b : Z (hT := hT) (s := s)) :
    (a*b).toGraph.val.2 =ᵐ[μ T] (fun t =>
      periodicUnitSobolevProduct (s+1) (by have hs : 4 ≤ s := Fact.out; omega)
        (a.toGraph.val.2 t) (b.toGraph.val.2 t)) :=
  (periodicSobolevTimeZProduct_spec hT s Fact.out a.toGraph b.toGraph).2.1

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
omit [Fact (4 ≤ s)] in
private theorem periodicSobolevTimeZFibreProjection_value (a : periodicSobolevTimeZ hT s) :
    (periodicSobolevTimeZFibreProjection hT s a).val.2 =
      (periodicHigherFibreProjection (s+2)).compLpL 2 (μ T) a.val.2 := rfl

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 110000 in
omit [Fact (4 ≤ s)] in
/-- The spatial Sobolev fibre projection represents the Bochner coordinate of the time average. -/
theorem periodicPriceFibreAverage_ae_value (a : Z (hT := hT) (s := s)) :
    (periodicPriceFibreAverage a).toGraph.val.2 =ᵐ[μ T]
      fun t => periodicHigherFibreProjection (s+2) (a.toGraph.val.2 t) := by
  cases a with
  | mk a =>
    let y := (periodicSobolevTimeZFibreProjection hT s a).val.2
    let P := periodicHigherFibreProjection (s+2)
    let w := P.compLpL 2 (μ T) a.val.2
    have e : y = w := periodicSobolevTimeZFibreProjection_value (hT := hT) (s := s) a
    have e₁ : (y : ℝ → H (s+2)) =ᵐ[μ T] w :=
      ae_of_all _ (fun t => congrArg (fun x : Lp (H (s+2)) 2 (μ T) => x t) e)
    have e₂ : (w : ℝ → H (s+2)) =ᵐ[μ T] fun t => P (a.val.2 t) := P.coeFn_compLpL a.val.2
    exact e₁.trans e₂

omit [Fact (4 ≤ s)] in
/-- Each source term has the expected Bochner representative. -/
theorem periodicTimeAlgebraSourceOperator_ae_value (a : Z (hT := hT) (s := s)) (i : Fin 4) :
    periodicTimeAlgebraSourceOperator i a =ᵐ[μ T]
      fun t => periodicSobolevTimeSourceOperators s i (a.toGraph.val.2 t) :=
  (periodicSobolevTimeSourceOperators s i).coeFn_compLpL a.toGraph.val.2

set_option maxHeartbeats 1200000 in
/-- A coefficient represented by a smooth jet acts by the classical multiplier
on an arbitrary trajectory at almost every time. -/
theorem periodicSobolevTimeAlgebra_ae_smooth_multiplier (a u : Z (hT := hT) (s := s))
    (g : ℝ → smoothPeriodicFunctions 1 1)
    (hg : a.toGraph.val.2 =ᵐ[μ T] fun t => smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) (g t)) :
    (a*u).toGraph.val.2 =ᵐ[μ T] fun t =>
      periodicUnitSobolevMultiplier (s+2) (g t) (u.toGraph.val.2 t) := by
  filter_upwards [periodicSobolevTimeAlgebra_ae_value_mul a u, hg] with t ht ht'
  exact ht.trans ((congrArg (fun z => periodicUnitSobolevProduct (s+1)
    (by have hs : 4 ≤ s := Fact.out; omega) z (u.toGraph.val.2 t)) ht').trans
    (DFunLike.congr_fun (periodicUnitSobolevProduct_smooth_left (s+1)
      (by have hs : 4 ≤ s := Fact.out; omega) (g t)) (u.toGraph.val.2 t)))

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 130000 in
omit [Fact (4 ≤ s)] in
private theorem periodicSourceFour_ae (w : Fin 4 → Z (hT := hT) (s := s)) :
    let D := periodicTimeAlgebraSourceOperator (hT := hT) (s := s)
    ⇑(D 0 (w 0) + D 1 (w 1) + D 2 (w 2) - D 3 (w 3)) =ᵐ[μ T] fun t =>
      let S := periodicSobolevTimeSourceOperators s
      S 0 ((w 0).toGraph.val.2 t) + S 1 ((w 1).toGraph.val.2 t) +
        S 2 ((w 2).toGraph.val.2 t) - S 3 ((w 3).toGraph.val.2 t) := by
  intro D
  let a := D 0 (w 0)
  let b := D 1 (w 1)
  let c := D 2 (w 2)
  let d := D 3 (w 3)
  have he : ⇑(a+b+c-d) =ᵐ[μ T] (((a : ℝ → H s)+b)+c)-d :=
    (Lp.coeFn_sub _ _).trans (((Lp.coeFn_add _ _).trans
      ((Lp.coeFn_add a b).add EventuallyEq.rfl)).sub EventuallyEq.rfl)
  exact he.trans (((periodicTimeAlgebraSourceOperator_ae_value (w 0) 0).add
     (periodicTimeAlgebraSourceOperator_ae_value (w 1) 1)).add
     (periodicTimeAlgebraSourceOperator_ae_value (w 2) 2) |>.sub
     (periodicTimeAlgebraSourceOperator_ae_value (w 3) 3))

private noncomputable def tangentSmoothFieldMultiplier
    (g : ℝ → Fin 6 → smoothPeriodicFunctions 1 1) (t : ℝ) (i : Fin 6) :
    H (s+2) →L[ℝ] H (s+2) :=
  periodicUnitSobolevMultiplier (s+2) (g t i)

private noncomputable def valueLp (z : Z (hT := hT) (s := s)) : Lp (H (s+2)) 2 (μ T) :=
  z.toGraph.val.2

private theorem valueLp_sub (a b : Z (hT := hT) (s := s)) :
    valueLp (a-b) = valueLp a - valueLp b := rfl

private theorem valueLp_smul (c : ℝ) (a : Z (hT := hT) (s := s)) :
    valueLp (c • a) = c • valueLp a := rfl

set_option maxHeartbeats 800000 in
private theorem value_ae_sub_smul (a b : Z (hT := hT) (s := s)) (c : ℝ) :
    valueLp (a-c • b) =ᵐ[μ T] fun t => valueLp a t - c • valueLp b t := by
  let f := valueLp a
  let g := valueLp b
  let b₁ := valueLp (c • b)
  have he : valueLp (a-c • b) = f - b₁ := valueLp_sub a (c • b)
  have hg : b₁ = c • g := valueLp_smul c b
  rw [he, hg]
  exact (Lp.coeFn_sub f (c • g)).trans (EventuallyEq.rfl.sub (Lp.coeFn_smul c g))

private abbrev Smooth := smoothPeriodicFunctions 1 1

private def SmoothRep (z : Z (hT := hT) (s := s)) (a : ℝ → Smooth) : Prop :=
  valueLp z =ᵐ[μ T] fun t => smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) (a t)

private noncomputable def strongMultiplier (g : ℝ → Smooth) (t : ℝ) :
    H (s+2) →L[ℝ] H (s+2) :=
  periodicUnitSobolevMultiplier (s+2) (g t)

set_option maxHeartbeats 850000 in
private theorem value_mul_of_smoothRep (a u : Z (hT := hT) (s := s))
    (g : ℝ → Smooth) (hg : SmoothRep a g) :
    valueLp (a*u) =ᵐ[μ T] fun t => strongMultiplier (s := s) g t (valueLp u t) :=
  periodicSobolevTimeAlgebra_ae_smooth_multiplier (hT := hT) (s := s) a u g hg

set_option maxHeartbeats 850000 in
private theorem value_ae_stateCorrection (p k u : Z (hT := hT) (s := s))
    (g j : ℝ → Smooth) (hg : SmoothRep p g) (hj : SmoothRep k j) :
    valueLp (p * periodicPriceFibreAverage (k*u)) =ᵐ[μ T] fun t =>
      strongMultiplier (s := s) g t (periodicHigherFibreProjection (s+2)
        (strongMultiplier (s := s) j t (valueLp u t))) := by
  let P := periodicHigherFibreProjection (s+2)
  let ell := periodicPriceFibreAverage (k*u)
  have hk := value_mul_of_smoothRep k u j hj
  have he : valueLp ell =ᵐ[μ T] fun t => P (valueLp (k*u) t) :=
    periodicPriceFibreAverage_ae_value (hT := hT) (s := s) (k*u)
  have hp := value_mul_of_smoothRep p ell g hg
  filter_upwards [hk, he, hp] with t ek ee ep
  exact ep.trans (congrArg (strongMultiplier (s := s) g t)
    (ee.trans (congrArg P ek)))

set_option maxHeartbeats 900000 in
private theorem value_ae_correctedFlux (a u d : Z (hT := hT) (s := s))
    (c : ℝ) (g : ℝ → Smooth) (hg : SmoothRep a g) (m : ℝ → H (s+2))
    (hm : valueLp d =ᵐ[μ T] m) :
    valueLp (a*(u-c • d)) =ᵐ[μ T] fun t =>
      strongMultiplier (s := s) g t (valueLp u t - c • m t) := by
  have ha := value_mul_of_smoothRep a (u-c • d) g hg
  have hu := value_ae_sub_smul u d c
  filter_upwards [ha, hu, hm] with t ea eu em
  exact ea.trans (congrArg (strongMultiplier (s := s) g t)
    (eu.trans (congrArg (fun w : H (s+2) => valueLp u t - c • w) em)))


set_option maxHeartbeats 950000 in
private theorem periodicTangentFluxes_ae_spatial (c p k C σ b u : Z (hT := hT) (s := s))
    (g : ℝ → Fin 6 → Smooth)
    (h₀ : SmoothRep c (fun t => g t 0)) (h₁ : SmoothRep p (fun t => g t 1))
    (h₂ : SmoothRep k (fun t => g t 2)) (h₃ : SmoothRep C (fun t => g t 3))
    (h₄ : SmoothRep σ (fun t => g t 4)) (h₅ : SmoothRep b (fun t => g t 5)) :
    let ell := periodicPriceFibreAverage (k*u)
    let w : Fin 4 → Z (hT := hT) (s := s) := ![c*(u-p*ell), C*(u-(1/2 : ℝ) • (p*ell)), σ*u, b*u]
    let D := periodicTimeAlgebraSourceOperator (hT := hT) (s := s)
    ⇑(D 0 (w 0) + D 1 (w 1) + D 2 (w 2) - D 3 (w 3)) =ᵐ[μ T] fun t =>
      -tangentHigherSpatialOperatorFromMultipliers s
        (tangentSmoothFieldMultiplier (s := s) g t) (u.toGraph.val.2 t) := by
  intro ell w D
  let M := tangentSmoothFieldMultiplier (s := s) g
  let d := p*ell
  let m t := M t 1 (periodicHigherFibreProjection (s+2) (M t 2 (valueLp u t)))
  have hm : valueLp d =ᵐ[μ T] m :=
    value_ae_stateCorrection (hT := hT) (s := s) p k u (fun t => g t 1) (fun t => g t 2) h₁ h₂
  have E₀ : valueLp (c*(u-d)) =ᵐ[μ T] fun t => M t 0 (valueLp u t - m t) := by
    simpa only [M, tangentSmoothFieldMultiplier, strongMultiplier, one_smul] using
      value_ae_correctedFlux c u d 1 (fun t => g t 0) h₀ m hm
  have E₁ : valueLp (C*(u-(1/2 : ℝ) • d)) =ᵐ[μ T]
      fun t => M t 3 (valueLp u t - (1/2 : ℝ) • m t) :=
    value_ae_correctedFlux C u d (1/2 : ℝ) (fun t => g t 3) h₃ m hm
  have E₂ : valueLp (σ*u) =ᵐ[μ T] fun t => M t 4 (valueLp u t) :=
    value_mul_of_smoothRep σ u (fun t => g t 4) h₄
  have E₃ : valueLp (b*u) =ᵐ[μ T] fun t => M t 5 (valueLp u t) :=
    value_mul_of_smoothRep b u (fun t => g t 5) h₅
  let S := periodicSobolevTimeSourceOperators s
  refine (periodicSourceFour_ae (hT := hT) (s := s) w).trans ?_
  filter_upwards [E₀, E₁, E₂, E₃] with t e₀ e₁ e₂ e₃
  have he : S 0 (valueLp (c*(u-d)) t) + S 1 (valueLp (C*(u-(1/2 : ℝ) • d)) t) +
      S 2 (valueLp (σ*u) t) - S 3 (valueLp (b*u) t) =
      S 0 (M t 0 (valueLp u t - m t)) + S 1 (M t 3 (valueLp u t - (1/2 : ℝ) • m t)) +
      S 2 (M t 4 (valueLp u t)) - S 3 (M t 5 (valueLp u t)) :=
    congrArg₂ (· - ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg (S 0) e₀) (congrArg (S 1) e₁)) (congrArg (S 2) e₂))
      (congrArg (S 3) e₃)
  have hsp := tangentHigherSpatialOperatorFromMultipliers_source s (M t) (valueLp u t)
  exact he.trans ((neg_neg _).symm.trans (congrArg Neg.neg hsp.symm))


set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- If the six reference fields are represented by smooth spatial jets,
the density differential is almost everywhere the negative of the spatial tangent. -/
theorem fderiv_periodicPhysicalNonlinearSource_state_ae_spatial
    (a v p ρ η b sqrtc u : Z (hT := hT) (s := s))
    (hq : IsUnit (periodicPriceFibreAverage p)) (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (g : ℝ → Fin 6 → Smooth)
    (hg : ∀ i, let w := (![periodicPhysicalPriceCoefficient a v p, p,
        v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ,
        ρ * η * sqrtc, η^2, b] : Fin 6 → Z (hT := hT) (s := s)) i
      w.toGraph.val.2 =ᵐ[μ T] fun t => smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) (g t i)) :
    ⇑(fderiv ℝ (fun z => periodicPhysicalNonlinearSource a v p ρ η b sqrtc 0 0 z 0 0 0) 0 u) =ᵐ[μ T]
      fun t => -tangentHigherSpatialOperatorFromMultipliers s
        (fun i => periodicUnitSobolevMultiplier (s+2) (g t i)) (u.toGraph.val.2 t) := by
  let c := periodicPhysicalPriceCoefficient a v p
  let k := v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ
  let ell := periodicPriceFibreAverage (k*u)
  let ell₀ := periodicRelativeFactorMomentDerivative v p u
  let N (z : Z (hT := hT) (s := s)) := periodicPhysicalNonlinearSource a v p ρ η b sqrtc 0 0 z 0 0 0
  let D := periodicTimeAlgebraSourceOperator (hT := hT) (s := s)
  let Φ (e : Z (hT := hT) (s := s)) :=
    D 0 (c*(u-p*e)) + D 1 (ρ*η*sqrtc*(u-(1/2 : ℝ) • (p*e))) + D 2 (η^2*u) - D 3 (b*u)
  have he : ell₀ = ell := periodicRelativeFactorMomentDerivative_eq_projection v p u hq hA
  have hder : fderiv ℝ N 0 u = Φ ell₀ :=
    fderiv_periodicPhysicalNonlinearSource_state_apply (hT := hT) (s := s) a v p ρ η b sqrtc u
  have hcongr : fderiv ℝ N 0 u = Φ ell := hder.trans (congrArg Φ he)
  have hc : SmoothRep c (fun t => g t 0) := hg 0
  have hp : SmoothRep p (fun t => g t 1) := hg 1
  have hk : SmoothRep k (fun t => g t 2) := hg 2
  have hC : SmoothRep (ρ*η*sqrtc) (fun t => g t 3) := hg 3
  have hσ : SmoothRep (η^2) (fun t => g t 4) := hg 4
  have hb : SmoothRep b (fun t => g t 5) := hg 5
  rw [show fderiv ℝ N 0 u = Φ ell from hcongr]
  exact periodicTangentFluxes_ae_spatial (hT := hT) (s := s) c p k (ρ*η*sqrtc) (η^2) b u
    g hc hp hk hC hσ hb


set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- On the renormalized zero-trace graph, the time rate minus the density
differential is the physical parabolic tangent for the same coefficients. -/
theorem periodicRenormalizedRate_sub_state_fderiv_eq_physical
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ q, (d q).Lx = 1) (hy : ∀ q, (d q).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d) (q : P)
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s))
    (hq : IsUnit (periodicPriceFibreAverage p)) (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (hg : ∀ i, let w := (![periodicPhysicalPriceCoefficient a v p, p,
        v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ,
        ρ * η * sqrtc, η^2, b] : Fin 6 → Z (hT := hT) (s := s)) i
      w.toGraph.val.2 =ᵐ[μ T] fun t =>
        let qt := (q, Analysis.clampTimeInterval hT t)
        smoothPeriodicHigherSobolevLinearMap 1 1 (s+2)
          (tangentHigherSmoothCoefficients (d qt) (hx qt) (hy qt) i))
    (u : periodicRenormalizedHigherEnergyGraph hT s) :
    let N (z : Z (hT := hT) (s := s)) := periodicPhysicalNonlinearSource a v p ρ η b sqrtc 0 0 z 0 0 0
    periodicRenormalizedRate hT s u - fderiv ℝ N 0 (periodicRenormalizedState hT s u) =
      tangentHigherPhysicalParabolicOperator hT s d hx hy hd q (periodicRenormalizedToOriginal hT s u) := by
  intro N
  let z := periodicRenormalizedState hT s u
  let r := periodicRenormalizedRate hT s u
  let A := tangentHigherPhysicalTimePath hT s d hx hy hd q
  let w := periodicRenormalizedToOriginal hT s u
  let L := tangentHigherPhysicalParabolicOperator hT s d hx hy hd q
  let g t i :=
    let qt := (q, Analysis.clampTimeInterval hT t)
    tangentHigherSmoothCoefficients (d qt) (hx qt) (hy qt) i
  have he (t : ℝ) : A t = tangentHigherSpatialOperatorFromMultipliers s
      (fun i => periodicUnitSobolevMultiplier (s+2) (g t i)) :=
    tangentHigherPhysicalTimePath_apply hT s d hx hy hd q t
  have hb : (fderiv ℝ N 0 z : ℝ → H s) =ᵐ[μ T] fun t => -A t (w.val.1 t) := by
    refine (fderiv_periodicPhysicalNonlinearSource_state_ae_spatial (hT := hT) (s := s)
      a v p ρ η b sqrtc z hq hA g hg).trans ?_
    exact ae_of_all _ fun t => congrArg (fun M : H (s+2) →L[ℝ] H s => -M (w.val.1 t)) (he t).symm
  have hL : (L w : ℝ → H s) =ᵐ[μ T] fun t => A t (w.val.1 t) + w.val.2 t :=
    Analysis.timeEnergyOperatorPath_coe (periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)) 0 A w
  have hr : ((r : ℝ → H s) - fun t => -A t (w.val.1 t)) =ᵐ[μ T]
      fun t => A t (w.val.1 t) + w.val.2 t := by
    refine ae_of_all _ fun t => ?_
    change r t - (-A t (w.val.1 t)) = A t (w.val.1 t) + w.val.2 t
    rw [sub_neg_eq_add, add_comm]
    rfl
  apply Lp.ext
  exact ((Lp.coeFn_sub r (fderiv ℝ N 0 z)).trans (EventuallyEq.rfl.sub hb)).trans
    (hr.trans hL.symm)

private theorem fderiv_rate_sub_state {X Z Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : X →L[ℝ] Y) (S : X →L[ℝ] Z) (N : Z → Y) (hN : DifferentiableAt ℝ N 0) :
    fderiv ℝ (fun u => R u - N (S u)) 0 = R - (fderiv ℝ N 0).comp S := by
  have hn : HasFDerivAt N (fderiv ℝ N 0) (S 0) := by
    rw [map_zero]
    exact hN.hasFDerivAt
  exact (R.hasFDerivAt.sub (hn.comp 0 S.hasFDerivAt)).fderiv

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The state Fréchet derivative of the actual periodic residual at zero is
the physical strong parabolic tangent on the renormalized graph. -/
theorem fderiv_periodicParabolicResidual_state_eq_physical
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ q, (d q).Lx = 1) (hy : ∀ q, (d q).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d) (q : P)
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s))
    (hq : IsUnit (periodicPriceFibreAverage p)) (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (hg : ∀ i, let w := (![periodicPhysicalPriceCoefficient a v p, p,
        v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ,
        ρ * η * sqrtc, η^2, b] : Fin 6 → Z (hT := hT) (s := s)) i
      w.toGraph.val.2 =ᵐ[μ T] fun t =>
        let qt := (q, Analysis.clampTimeInterval hT t)
        smoothPeriodicHigherSobolevLinearMap 1 1 (s+2)
          (tangentHigherSmoothCoefficients (d qt) (hx qt) (hy qt) i)) :
    let N (z : Z (hT := hT) (s := s)) := periodicPhysicalNonlinearSource a v p ρ η b sqrtc 0 0 z 0 0 0
    fderiv ℝ (fun u => periodicRenormalizedRate hT s u - N (periodicRenormalizedState hT s u)) 0 =
      (tangentHigherPhysicalParabolicOperator hT s d hx hy hd q).comp (periodicRenormalizedToOriginal hT s) := by
  intro N
  let X := periodicRenormalizedHigherEnergyGraph hT s
  let Y := Lp (H s) 2 (μ T)
  let S : X →L[ℝ] (Z (hT := hT) (s := s)) := periodicRenormalizedState hT s
  let R : X →L[ℝ] Y := periodicRenormalizedRate hT s
  let L : X →L[ℝ] Y :=
    (tangentHigherPhysicalParabolicOperator hT s d hx hy hd q).comp (periodicRenormalizedToOriginal hT s)
  have hn : DifferentiableAt ℝ N 0 :=
    (analyticAt_periodicPhysicalNonlinearSource_state_zero a v p ρ η b sqrtc).differentiableAt
  have hder : fderiv ℝ (fun u : X => R u - N (S u)) 0 = R - (fderiv ℝ N 0).comp S :=
    fderiv_rate_sub_state (X := X) (Z := Z (hT := hT) (s := s)) (Y := Y) R S N hn
  have h: R - (fderiv ℝ N 0).comp S = L := ContinuousLinearMap.ext fun u =>
    periodicRenormalizedRate_sub_state_fderiv_eq_physical (hT := hT) (s := s)
      d hx hy hd q a v p ρ η b sqrtc hq hA hg u
  exact hder.trans h

section SmoothData

private abbrev Time (T : ℝ) := ↥(Icc 0 T)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 110000 in
omit [Fact (4 ≤ s)] in
/-- The clamped Sobolev path represents the strong coordinate of continuous data. -/
theorem periodicContinuousDataToTimeAlgebra_ae_value
    (g : C(Time T, H (s+2))) :
    (periodicContinuousDataToTimeAlgebra hT s g).toGraph.val.2 =ᵐ[volume.restrict (Ioc 0 T)]
      fun t => g (Analysis.clampTimeInterval hT t) := by
  let L := Analysis.clampedContinuousTimeToLp (V := H (s+2)) hT
  change ⇑(L g) =ᵐ[volume.restrict (Ioc 0 T)] _
  exact Analysis.clampedContinuousTimeToLp_ae hT g

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- A continuous path of smooth jets evaluates to the underlying scalar field on the cylinder. -/
theorem eval_periodicContinuousDataToTimeAlgebra_smooth
    (g : C(Time T, H (s+2))) (f : Time T → Smooth)
    (hg : ∀ t, g t = smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) (f t))
    (tx : Time T × PeriodicUnitCell) :
    PeriodicSobolevTimeAlgebra.evalAlgHom tx (periodicContinuousDataToTimeAlgebra hT s g) =
      (f tx.1).val tx.2.val := by
  have hs : 4 ≤ s := Fact.out
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  let r : 2 ≤ s+1 := by omega
  change periodicUnitSobolevToContinuous r (R (g tx.1)) tx.2 = _
  rw [hg, show R (smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) (f tx.1)) = _ from
    periodicSobolevHnRestrict_on_smooth 1 1 (Nat.le_succ (s+1)) (f tx.1)]
  change periodicUnitSobolevH2ToContinuous
    (periodicSobolevHnRestrict 1 1 r (smoothPeriodicHigherSobolevLinearMap 1 1 (s+1) (f tx.1))) tx.2 = _
  rw [periodicSobolevHnRestrict_on_smooth, periodicUnitSobolevH2ToContinuous_on_smooth]


set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 110000 in
omit [Fact (4 ≤ s)] in
/-- Joint continuity of a smooth family's jets on the compact cell
gives continuity of its path in the strong Sobolev graph. -/
theorem continuous_smoothPeriodicJet_of_joint_derivatives {P : Type*} [TopologicalSpace P]
    (k : ℕ) (g : P → Smooth)
    (hg : ∀ i : PeriodicDerivativeIndex k, Continuous (fun w : P × PeriodicUnitCell =>
      mixedPartial (i.val.1.val, i.val.2.val) (g w.1).val w.2.val)) :
    Continuous (fun p => smoothPeriodicHigherSobolevLinearMap 1 1 k (g p)) := by
  let : IsProbabilityMeasure (cellMeasure 1) := ⟨by simp [cellMeasure]⟩
  let μ := (cellMeasure 1).prod (cellMeasure 1)
  have hc : ∀ᵐ z ∂cellMeasure 1, z ∈ Icc (0 : ℝ) 1 := by
    simpa only [cellMeasure, inv_one, ENNReal.ofReal_one, one_smul] using
      (ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc)
  have hcell : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
      (hc.mono fun x hx => hc.mono fun y hy => ⟨hx,hy⟩)
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  let D p := mixedPartial (i.val.1.val, i.val.2.val) (g p).val
  obtain ⟨a, ha, e⟩ := exists_continuous_unitRectangleExtension
    (P := P) ⟨fun w => D w.1 w.2.val, hg i⟩
  let L : BoundedContinuousFunction (ℝ × ℝ) ℝ →L[ℝ] PeriodicRectangleL2 1 1 :=
    BoundedContinuousFunction.toLp 2 μ ℝ
  have he (p : P) : L (a p) = (smoothPeriodicHigherSobolevLinearMap 1 1 k (g p)).val i := by
    apply Lp.ext
    have e₁ : L (a p) =ᵐ[μ] a p := BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (a p)
    have e₂ := smoothPeriodicHigherSobolevJet_coe 1 1 k (g p) i
    have em : (a p : ℝ × ℝ → ℝ) =ᵐ[μ] D p := hcell.mono fun z hz => e p z hz
    exact e₁.trans (em.trans e₂.symm)
  exact (funext he) ▸ L.continuous.comp ha

/-- Two pointwise equal smooth references define the same strong Bochner path. -/
theorem periodicSobolevTimeAlgebra_ae_smooth_of_eval_eq
    (z : PeriodicSobolevTimeAlgebra hT s) (f : Time T → Smooth)
    (hf : ∀ i : PeriodicDerivativeIndex (s+2), Continuous (fun w : Time T × PeriodicUnitCell =>
      mixedPartial (i.val.1.val, i.val.2.val) (f w.1).val w.2.val))
    (he : ∀ tx : Time T × PeriodicUnitCell, PeriodicSobolevTimeAlgebra.evalAlgHom tx z =
      (f tx.1).val tx.2.val) :
    z.toGraph.val.2 =ᵐ[volume.restrict (Ioc 0 T)]
      fun t => smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) (f (Analysis.clampTimeInterval hT t)) := by
  let g : C(Time T, H (s+2)) := ⟨fun t => smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) (f t),
    continuous_smoothPeriodicJet_of_joint_derivatives (s+2) f hf⟩
  let w := periodicContinuousDataToTimeAlgebra hT s g
  have hw : w = z := PeriodicSobolevTimeAlgebra.ext_eval fun tx =>
    (eval_periodicContinuousDataToTimeAlgebra_smooth (hT := hT) (s := s) g f (fun _ => rfl) tx).trans
      (he tx).symm
  have hv := periodicContinuousDataToTimeAlgebra_ae_value (hT := hT) (s := s) g
  exact hw ▸ hv


set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- Pointwise agreement with the six physical coefficient fields supplies
their strong representatives in the time algebra. -/
theorem periodicTangentCoefficients_ae_of_eval
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    (d : P × Time T → TorusLSVData) (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d) (p : P)
    (w : Fin 6 → PeriodicSobolevTimeAlgebra hT s)
    (he : ∀ i (tx : Time T × PeriodicUnitCell), PeriodicSobolevTimeAlgebra.evalAlgHom tx (w i) =
      let q := (p, tx.1)
      (tangentHigherSmoothCoefficients (d q) (hx q) (hy q) i).val tx.2.val) :
    ∀ i, (w i).toGraph.val.2 =ᵐ[volume.restrict (Ioc 0 T)] fun t =>
      let q := (p, Analysis.clampTimeInterval hT t)
      smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) (tangentHigherSmoothCoefficients (d q) (hx q) (hy q) i) := by
  intro i
  let f (t : Time T) := tangentHigherSmoothCoefficients (d (p,t)) (hx (p,t)) (hy (p,t)) i
  have hc (α : PeriodicDerivativeIndex (s+2)) :
      Continuous (fun x : Time T × PeriodicUnitCell =>
        mixedPartial (α.val.1.val, α.val.2.val) (f x.1).val x.2.val) :=
    (continuous_tangentHigherSmoothCoefficients (s+2) d hx hy hd i α.val.1.val α.val.2.val α.prop).comp
      ((continuous_const.prodMk continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  exact periodicSobolevTimeAlgebra_ae_smooth_of_eval_eq (hT := hT) (s := s) (w i) f hc (he i)

end SmoothData

end DufetelleMath.MathematicalFinance
