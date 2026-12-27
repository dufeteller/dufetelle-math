/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ActualGridEntropyTests

/-! The exact full conditional-entropy production on a positive Fourier step. -/

open MeasureTheory Set
open scoped ContDiff BigOperators
noncomputable section
namespace LSV.TorusLSVData

/-- Twice the dissipation in (15.36), retaining the mixed term. -/
def fullConditionalDissipation (d : TorusLSVData) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y =>
    d.p (x,y)*(d.A (x,y)^2+2*d.rho (x,y)*d.A (x,y)*d.B (x,y)+d.B (x,y)^2))

/-- The multiplier of the price score in (15.35), with the density
weight left outside. -/
def conditionalPriceSource (d : TorusLSVData) (z : ℝ × ℝ) : ℝ :=
  -d.k z - Real.sqrt (d.aw z)*(d.ellX z-d.n z.1)/2 +
    Real.sqrt (d.aw z)*(d.coeff z.1/d.a z.1)*((d.w z)⁻¹-1)/2

def fullConditionalSource (d : TorusLSVData) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y =>
    d.p (x,y)*(d.A (x,y)*d.conditionalPriceSource (x,y)+d.B (x,y)*d.driftRem y))

private theorem coefficient_correction (d : TorusLSVData) :
    rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)*d.A (x,y)*
      (Real.sqrt (d.aw (x,y))*(d.coeff x/d.a x)*((d.w (x,y))⁻¹-1)/2)) =
      -(1/2:ℝ)*(∫ x in Icc 0 d.Lx, d.coeff x*d.q x*d.m x) := by
  unfold rectIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  have he (y : ℝ) : d.p (x,y)*d.A (x,y)*
      (√(d.aw (x,y))*(d.coeff x/d.a x)*((d.w (x,y))⁻¹-1)/2) =
      (d.coeff x/2)*((d.w (x,y)*d.p (x,y))*(d.f (x,y)-d.m x)*((d.w (x,y))⁻¹-1)) := by
    unfold A
    have hh := Real.mul_self_sqrt (d.aw_pos (x,y)).le
    calc
      _ = (√(d.aw (x,y))*√(d.aw (x,y)))*d.p (x,y)*(d.f (x,y)-d.m x)*
          (d.coeff x/d.a x)*((d.w (x,y))⁻¹-1)/2 := by ring
      _ = _ := by
        rw [hh]
        dsimp only [aw]
        field_simp [(d.pa x).ne']
  simp_rw [he,integral_const_mul,d.centered_reciprocal_pairing]
  ring

/-- Static identity (15.36) for the primitive Fourier density. Both
source pairings are retained before any Young inequality. -/
theorem full_conditional_entropy_identity (d : TorusLSVData) :
    rectIntegral d.Lx d.Ly (fun x y => d.zeta (x,y)*d.operator (x,y)) =
      -(1/2:ℝ)*d.fullConditionalDissipation+d.fullConditionalSource := by
  let Q := fun z : ℝ × ℝ => d.p z*(d.A z^2+2*d.rho z*d.A z*d.B z+d.B z^2)
  let G := fun z : ℝ × ℝ => d.p z*(d.A z*d.conditionalPriceSource z+d.B z*d.driftRem z.2)
  let C := fun z : ℝ × ℝ => d.p z*d.A z*
    (Real.sqrt (d.aw z)*(d.coeff z.1/d.a z.1)*((d.w z)⁻¹-1)/2)
  let I := rectFunctional d.Lx d.Ly
  have hc : Continuous C := by
    dsimp only [C]
    have h := d.smooth_aw.continuous.sqrt
    have ha : Continuous (fun z : ℝ × ℝ => d.coeff z.1/d.a z.1) :=
      (d.smooth_coeff.continuous.div d.sa.continuous (fun x => (d.pa x).ne')).comp continuous_fst
    have hw := d.smooth_w.continuous.inv₀ (fun z => (d.w_pos z).ne')
    exact (d.sp.continuous.mul d.smooth_A.continuous).mul (((h.mul ha).mul (hw.sub continuous_const)).div_const _)
  have cq : Continuous Q := by
    dsimp only [Q]
    have a := d.smooth_A.continuous
    have b := d.smooth_B.continuous
    exact d.sp.continuous.mul (((a.pow 2).add (((continuous_const.mul d.srho.continuous).mul a).mul b)).add (b.pow 2))
  have cc := d.smooth_centeredCore.continuous
  have e (z : ℝ × ℝ) : d.centeredCore z = -(1/2:ℝ)*Q z+G z-C z := by
    dsimp only [centeredCore, Q, G, C,conditionalPriceSource]
    have hh : d.A z*√(d.aw z) = d.aw z*(d.f z-d.m z.1) := by
      unfold A
      calc
        _ = (√(d.aw z)*√(d.aw z))*(d.f z-d.m z.1) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (d.aw_pos z).le]
    have h₁ : d.A z*(√(d.aw z)*(d.ellX z-d.n z.1)/2) =
        d.aw z*(d.f z-d.m z.1)*(d.ellX z-d.n z.1)/2 := by
      rw [← hh]
      ring
    rw [show d.A z*(-d.k z - √(d.aw z)*(d.ellX z-d.n z.1)/2 +
        √(d.aw z)*(d.coeff z.1/d.a z.1)*((d.w z)⁻¹-1)/2) =
      -d.A z*d.k z-d.A z*(√(d.aw z)*(d.ellX z-d.n z.1)/2)+
        d.A z*(√(d.aw z)*(d.coeff z.1/d.a z.1)*((d.w z)⁻¹-1)/2) by ring,h₁]
    ring
  have cg : Continuous G := by
    have e' : G = fun z => d.centeredCore z + (1/2:ℝ)*Q z+C z :=
      funext (fun z => by linarith only [e z])
    rw [e']
    exact (cc.add (cq.const_mul _)).add hc
  let fQ : C(ℝ × ℝ,ℝ) := ⟨Q,cq⟩
  let fG : C(ℝ × ℝ,ℝ) := ⟨G,cg⟩
  let fC : C(ℝ × ℝ,ℝ) := ⟨C,hc⟩
  have he : rectIntegral d.Lx d.Ly (fun x y => d.centeredCore (x,y)) = I ((-(1/2:ℝ)) • fQ+fG-fC) := by
    unfold I
    change rectIntegral d.Lx d.Ly (fun x y => d.centeredCore (x,y)) =
      rectIntegral d.Lx d.Ly (fun x y => -(1/2:ℝ)*Q (x,y)+G (x,y)-C (x,y))
    simp only [e]
  rw [d.centered_entropy_identity,he,map_sub,map_add,map_smul]
  change -(1/2:ℝ)*d.fullConditionalDissipation+d.fullConditionalSource-
    rectIntegral d.Lx d.Ly (fun x y => C (x,y))-
      (1/2:ℝ)*(∫ x in Icc 0 d.Lx, d.coeff x*d.q x*d.m x) = _
  rw [d.coefficient_correction]
  ring

end LSV.TorusLSVData

namespace LSV.PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- The actual solved Fourier trajectory satisfies the full entropy
inequality at each step, with its nonnegative penalty retained. -/
theorem full_entropy_increment (s : g.FiniteFourierTrajectory m κ) (i : Fin N) :
    (s.D i.succ).conditionalEntropy-(s.D i.castSucc).conditionalEntropy+
      g.tau*κ*h4Energy g.initial.Lx g.initial.Ly (finiteEntropyPotential (g.basisFunctions m) (s.c i))+
      g.tau/2*(s.D i.succ).fullConditionalDissipation ≤ g.tau*(s.D i.succ).fullConditionalSource := by
  let d := s.D i.succ
  let old := s.D i.castSucc
  have oldX : old.Lx = (g.coeff i).Lx := (s.profile i.castSucc).1.trans (g.coeffLx i).symm
  have oldY : old.Ly = (g.coeff i).Ly := (s.profile i.castSucc).2.1.trans (g.coeffLy i).symm
  have hp : Function.Periodic (g.q i.succ) (g.coeff i).Lx := by
    rw [g.coeffLx]; exact g.periodic_q _
  have hscalar : ∀ x, (g.q i.succ x-old.q x)/g.tau=scalarForward (g.coeff i).a (g.q i.succ) x := by
    rw [(s.profile i.castSucc).2.2]
    exact g.scalar_step i
  have h := (g.coeff i).finite_periodic_step_log_pairing old oldY (g.q i.succ) g.tau κ
    (g.smooth_q _) (g.positive_q _) hp hscalar _ (fun j => (g.basis_profile m j).1)
    (g.basis_periodic_coeff m i) (s.c i) (s.residual_eq i)
  change κ*h4Energy (g.coeff i).Lx (g.coeff i).Ly (finiteEntropyPotential (g.basisFunctions m) (s.c i))+
    rectIntegral (g.candidate m i (s.c i)).Lx (g.candidate m i (s.c i)).Ly
      (fun x y => (g.candidate m i (s.c i)).stepResidual old.p g.tau (x,y)*
        (g.candidate m i (s.c i)).zeta (x,y)) = 0 at h
  rw [← s.candidate_eq i, g.coeffLx i,g.coeffLy i] at h
  change _ + rectIntegral d.Lx d.Ly (fun x y => d.stepResidual old.p g.tau (x,y)*d.zeta (x,y)) = 0 at h
  rw [d.stepResidual_entropy_pairing old.p old.sp.continuous,d.full_conditional_entropy_identity] at h
  have e := torus_entropy_step old d (oldX.trans ((g.coeffLx i).trans (s.profile i.succ).1.symm))
    (oldY.trans ((g.coeffLy i).trans (s.profile i.succ).2.1.symm))
  have he := mul_le_mul_of_nonneg_left h.le g.positive_tau.le
  rw [mul_add,mul_sub,mul_div_cancel₀ _ g.positive_tau.ne',mul_zero] at he
  change d.conditionalEntropy-old.conditionalEntropy+_+g.tau/2*d.fullConditionalDissipation ≤
    g.tau*d.fullConditionalSource
  change d.conditionalEntropy-old.conditionalEntropy ≤ _ at e
  nlinarith only [he,e]

/-- Summation against a nonnegative test retains the initial conditional
entropy and the full, unabsorbed production. -/
theorem full_entropy_time_test (s : g.FiniteFourierTrajectory m κ) (hκ : 0 ≤ κ)
    (β β' : ℝ → ℝ) (hβ' : Continuous β') (hd : ∀ t, HasDerivAt β (β' t) t)
    (hβ : ∀ i : Fin N, 0 ≤ β ((i.val:ℝ)*g.tau)) :
    -(∫ t, β' t*s.gridEntropy t)+
      ∑ i : Fin N, β ((i.val:ℝ)*g.tau)*(g.tau/2*(s.D i.succ).fullConditionalDissipation) ≤
      (∑ i : Fin N, β ((i.val:ℝ)*g.tau)*(g.tau*(s.D i.succ).fullConditionalSource))+
      β 0*(s.D 0).conditionalEntropy-
      β ((N:ℝ)*g.tau)*(s.D (Fin.last N)).conditionalEntropy := by
  have step (i : Fin N) :
      (s.D i.succ).conditionalEntropy-(s.D i.castSucc).conditionalEntropy+
        g.tau/2*(s.D i.succ).fullConditionalDissipation ≤ g.tau*(s.D i.succ).fullConditionalSource := by
    have nonneg := mul_nonneg (mul_nonneg g.positive_tau.le hκ)
      (h4Energy_nonnegative g.initial.Lx g.initial.Ly (finiteEntropyPotential (g.basisFunctions m) (s.c i)))
    linarith only [s.full_entropy_increment i,nonneg]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (step i) (hβ i))
  have he := (finiteCellStep_time_integration_by_parts g.tau g.positive_tau.le
    (fun i => (s.D i).conditionalEntropy) β β' hβ' hd).2
  change (∫ t, β' t*s.gridEntropy t)=_ at he
  simp_rw [mul_add] at hh
  rw [Finset.sum_add_distrib] at hh
  linarith only [he,hh]

/-- The temporal inequality for tests which vanish before the terminal time,
with the entropy of the original initial density explicitly displayed. -/
theorem full_entropy_initial_test (s : g.FiniteFourierTrajectory m κ) (hκ : 0 ≤ κ)
    (β : scalarCompactTests) (hs : tsupport (β : ℝ → ℝ) ⊆ Iio ((N:ℝ)*g.tau))
    (hβ : ∀ i : Fin N, 0 ≤ β ((i.val:ℝ)*g.tau)) :
    -(∫ t, deriv (β : ℝ → ℝ) t*s.gridEntropy t)-g.initial.conditionalEntropy*β 0+
      ∑ i : Fin N, β ((i.val:ℝ)*g.tau)*(g.tau/2*(s.D i.succ).fullConditionalDissipation) ≤
      ∑ i : Fin N, β ((i.val:ℝ)*g.tau)*(g.tau*(s.D i.succ).fullConditionalSource) := by
  have h := s.full_entropy_time_test hκ β (deriv (β : ℝ → ℝ)) (β.property.1.continuous_deriv (by simp))
    (fun t => (β.property.1.differentiable (by simp) t).hasDerivAt) hβ
  have hend : β ((N:ℝ)*g.tau) = 0 := Function.notMem_support.mp
    (fun h => (lt_irrefl ((N:ℝ)*g.tau)) (show (N:ℝ)*g.tau < (N:ℝ)*g.tau from hs (subset_tsupport _ h)))
  rw [hend,zero_mul,sub_zero,s.initial_eq] at h
  linarith only [h]

end LSV.PeriodicScalarGrid.FiniteFourierTrajectory
