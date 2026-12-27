/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualEvolution
import LSV.Calibration.CIR.DualYoung

/-!
# Spatial integration by parts on the half-period of the cosine forcing
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Dual

variable {a b v w : ℝ → ℝ} {k x y : ℝ}

variable {F G : Field} {n : ℤ}


theorem price_parts {u u' : Line} (V : Flow) (t : ℝ)
    (hu : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u') (h₀ : u 0 = 0)
    (h₁ : u (1/4) = 0) :
    (∫ x in half, u x*V.p (t,x)) = -(∫ x in half, u' x*V.v (t,x)) := by
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hu x) (fun x _ => V.dv t x)
    (hc.intervalIntegrable 0 (1/4)) ((V.cp t).intervalIntegrable _ _)
  rw [h₁,h₀,zero_mul,zero_mul,sub_zero,zero_sub,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/4),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/4),
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at he
  exact he

theorem Profile.power_space (h : Profile a U F) (hp : 2 < p)
    (hm : 0 < m) (ht : t ∈ time 1) (ha : m ≤ a t) :
    (∫ x in half, reaction U p (t,x)) ≤
      ∫ x in half, |U.u (t,x)|^p/2 + constant p m * |F (t,x)|^p := by
  let v (x : ℝ) := signed p (U.u (t,x))
  let v' (x : ℝ) := (p-1)*|U.u (t,x)|^(p-2)*U.g (t,x)
  have hc : Continuous (fun x => U.u (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (U.dx _ _).continuousAt
  have hg : Continuous (fun x => U.g (t,x)) := U.cg.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous v' := (continuous_const.mul
    (hc.abs.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p-2)))).mul hg
  have hi : ∀ x, HasDerivAt v (v' x) x := fun x => (signed_deriv hp _).comp x (U.dx t x)
  have he := price_parts U t hi hd (by simp [v,h.zero,signed])
    (by simp only [v,h.edge,signed,mul_zero])
  have hw : (∫ x in half, reaction U p (t,x)) =
      ∫ x in half, t*p*v' x*U.v (t,x) := by
    calc
      _ = (-t*p)*(∫ x in half, v x*U.p (t,x)) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by unfold reaction v; ring)
      _ = _ := by
        rw [he,neg_mul,neg_mul_neg,← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [hw]
  have hv : Continuous (fun x => U.v (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (U.dv _ _).continuousAt
  have : IsFiniteMeasure (volume.restrict half) := by unfold half; infer_instance
  have hc' : Continuous (fun x => t*p*v' x*U.v (t,x)) := (continuous_const.mul hd).mul hv
  have hj := (power_bdd U.bu (by linarith : 0 ≤ p)).integrable
    (μ := volume.restrict half) (p := fun s => (t,s)) (by fun_prop)
  have hk := (power_bdd h.bounded (by linarith : 0 ≤ p)).integrable
    (μ := volume.restrict half) (p := fun s => (t,s)) (by fun_prop)
  refine integral_mono (hc'.continuousOn.integrableOn_compact isCompact_Icc)
    ((hj.div_const 2).fun_add (hk.const_mul _)) fun x => ?_
  rw [h.flux _ ht]
  exact point_energy hp hm ha ht _ _ _

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
