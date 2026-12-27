/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationWindow

/-!
# Localizing a weak balance and its endpoint traces
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

variable {T R t x y : ℝ}

open Tensor (Regular)
variable {η ψ u : ℝ → ℝ} {a b : ℝ}

namespace Window
variable (W : Window T R a) {E : ℕ → Equation T} (h : Controlled a E)


theorem regular (hu : ContDiff ℝ ∞ u) : Regular (fun x => W.space x*u x) :=
  ⟨W.hx.1.mul hu,W.hx.2.mul_right⟩

theorem product (hψ : ContDiff ℝ ∞ ψ) (hu : ContDiff ℝ ∞ u) :
    deriv (fun y => ψ y*u y) = fun y => deriv ψ y*u y + ψ y*deriv u y :=
  funext fun _ => deriv_fun_mul (hψ.differentiable (by simp) _) (hu.differentiable (by simp) _)

theorem second (hψ : ContDiff ℝ ∞ ψ) (hu : ContDiff ℝ ∞ u) (x : ℝ) :
    deriv (deriv (fun y => ψ y*u y)) x =
    (deriv (deriv ψ) x*u x + deriv ψ x*deriv u x) +
      (deriv ψ x * deriv u x + ψ x*deriv (deriv u) x) := by
  rw [product hψ hu,deriv_fun_add
    ((hψ.deriv'.mul hu).differentiable (by simp) x)
    ((hψ.mul hu.deriv').differentiable (by simp) x),
    product hψ.deriv' hu,product hψ hu.deriv']

theorem test (n : ℕ) (hu : ContDiff ℝ ∞ u) (z : Site) :
    (W.columns h n).test u z =
      deriv W.time z.1*((E n).U z*(W.space z.2*u z.2)) +
        W.time z.1*(E n).rate (fun x => W.space x*u x) z := by
  simp only [Columns.test,columns,Packet.atIndex,source,flux,diffusive,Packet.plus,cut,
    Equation.rate,row,second W.hx.1 hu]
  rw [product W.hx.1 hu]
  ring

theorem zero (n : ℕ) (u : ℝ → ℝ) (z : Site) (hz : z.2 ∉ Icc (-R) R) :
    (W.columns h n).test u z = 0 := by
  have hz₀ : z.2 ∉ tsupport W.space := mt (@W.sx z.2) hz
  have hz₁ : z.2 ∉ tsupport (deriv W.space) := fun h => hz₀ (tsupport_deriv_subset h)
  have hz₂ : z.2 ∉ tsupport (deriv (deriv W.space)) := fun h => hz₁ (tsupport_deriv_subset h)
  simp [Columns.test,columns,Packet.atIndex,source,flux,diffusive,Packet.plus,cut,
    image_eq_zero_of_notMem_tsupport hz₀,image_eq_zero_of_notMem_tsupport hz₁,
    image_eq_zero_of_notMem_tsupport hz₂]

theorem balance (n : ℕ) (hu : ContDiff ℝ ∞ u) (ht : t ∈ Icc 0 T) :
    W.time t*(E n).trace (fun x => W.space x*u x) t =
      ∫ z in past t, (W.columns h n).test u z ∂box T R := by
  have h₀ : W.time 0 = 0 := image_eq_zero_of_notMem_tsupport fun hx =>
    W.pos.not_ge (W.st hx).1.le
  have he := (E n).weighted W.horizon (W.regular hu) W.ht ht
  rw [h₀,zero_mul,sub_zero] at he
  have hm : MeasurableSet (past t) := measurable_fst measurableSet_Iic
  simp_rw [← W.test h n hu] at he
  rw [he,← integral_indicator hm,restrict_box,← integral_indicator hm,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro z hz
  have hn : z.2 ∉ Icc (-R) R := fun h => hz ⟨trivial,h⟩
  simp [indicator,W.zero h n u z hn]

theorem sections (n : ℕ) (hu : ContDiff ℝ ∞ u) :
    ∀ᵐ t ∂times T, (∫ y, (W.mass h).val n (t,y)*u y ∂Compensation.space R) =
      W.time t * (E n).trace (fun x => W.space x*u x) t := by
  filter_upwards [(E n).section_eq _ (W.regular hu)] with t ht
  rw [← ht,← integral_const_mul,Compensation.space,setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [mass,cut]
    ring
  · intro y hy
    simp [mass,cut,image_eq_zero_of_notMem_tsupport (show y ∉ tsupport W.space from
      fun hm => hy (W.sx hm))]

def localize (n : ℕ) : Layer T R where
  toColumns := W.columns h n
  U := (W.mass h).atIndex n
  balance u hu := by
    filter_upwards [W.sections h n hu,ae_restrict_mem measurableSet_Ioc] with t he ht
    exact he.trans (W.balance h n hu (Ioc_subset_Icc_self ht))
  terminal u hu := by
    have hh := W.balance h n hu (right_mem_Icc.mpr W.horizon.le)
    have hT : W.time T = 0 := image_eq_zero_of_notMem_tsupport fun hx =>
      lt_irrefl T (W.st hx).2
    rw [hT,zero_mul,Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ z ∂box T R, z ∈ past T from in_box.mono fun _ hz => hz.1.2)] at hh
    exact hh.symm

end Window


end Compensation

end
end LSV.Calibration.CIR
