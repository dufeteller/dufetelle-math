/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainTesting

/-!
# Convergence of both flux pairings on an interior space-time box
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}

open Flux (radius radius_pos radius_le)
variable {P Q B S E U F G R J ψ η : Field} {α β φ : ℝ → ℝ}


structure Budget (c d K : ℝ) (B S E F : Field) : Prop where
  localEnergy : ∀ᵐ t ∂spanTime c d, Energy K (row B t) (row S t) (row E t)
  integrable : Integrable E (area c d)
  fluxCost : Integrable (fun z => F z^2/S z) ((spanTime c d).prod (line K))

structure Terms (c d : ℝ) (P F R : Field) : Prop where
  pm : Measurable P
  fm : Measurable F
  rm : Measurable R
  pi : Integrable P (area c d)
  fi : Integrable F (area c d)
  ri : Integrable R (area c d)

theorem Data.flux_limit (H : Data a b c d P Q B) (V : Probe a b c d K L ψ α)
    (hK : 0 < K) (hm : Measurable F) (hi : Integrable F (area c d))
    (W : Budget c d K B S E F) :
    (∀ n, Integrable (flux ψ α P Q F n) (area c d)) ∧
    Tendsto (fun n => ∫ z, flux ψ α P Q F n z ∂area c d) atTop
      (𝓝 (gradient c d K ψ α B F)) := by
  have hc (n : ℕ) := (contDiff_infty_iff_deriv.mp (scalarScaledBump_smooth (radius n))).2.continuous
  have hh (n : ℕ) := H.commute V n (hc n).measurable
    ((hc n).integrable_of_hasCompactSupport (V5.bump_compact (radius_pos n)).deriv) hm hi
  refine ⟨fun n => (hh n).1,?_⟩
  have hw (n : ℕ) := integral_prod (flux ψ α P Q F n) (hh n).1
  simp_rw [hw]
  obtain ⟨C,hC,hc'⟩ := dx_bound
  have hj : Integrable (fun t => cost K L C (row E t)) (spanTime c d) :=
    ((integrable_const _).add (W.integrable.integral_prod_left.const_mul 8)).const_mul _
  refine tendsto_integral_of_dominated_convergence
    (fun t => cost K L C (row E t) + ∫ x, F (t,x)^2/S (t,x) ∂line K)
    (fun n => (hh n).1.integral_prod_left.aestronglyMeasurable)
    (hj.add W.fluxCost.integral_prod_left) ?_ ?_
  · intro n
    filter_upwards [(hh n).2,H.ratios,V.test,W.localEnergy,W.fluxCost.prod_right_ae]
      with t ht hr hv he ht'
    unfold flux
    rw [ht]
    exact flux_bound hr hv he (radius_pos n) (radius_le n) hC (hc' _ (radius_pos n))
      (row_meas hm t) ht'
  filter_upwards [ae_all_iff.mpr (fun n => (hh n).2),H.ratios,V.test,W.localEnergy,
    W.fluxCost.prod_right_ae] with t ht hr hv he ht'
  unfold flux
  simp_rw [ht]
  exact Chain.flux_limit hr hv he hK (row_meas hm t) ht'

def side (ψ η : Field) (α : ℝ → ℝ) (P Q U F R : Field) (n : ℕ) :=
  mass η α P Q U n + (mass ψ α P Q R n - flux ψ α P Q F n)

def action (c d K : ℝ) (ψ η : Field) (α : ℝ → ℝ) (B U F R : Field) :=
  value c d η α B U + (value c d ψ α B R - gradient c d K ψ α B F)

theorem Data.side_limit (H : Data a b c d P Q B) (V : Probe a b c d K L ψ α)
    (V' : Probe a b c d K L η α) (hK : 0 < K) (T : Terms c d U F R)
    (W : Budget c d K B S E F) :
    (∀ n, Integrable (side ψ η α P Q U F R n) (area c d)) ∧
    Tendsto (fun n => ∫ z, side ψ η α P Q U F R n z ∂area c d) atTop
      (𝓝 (action c d K ψ η α B U F R)) := by
  obtain ⟨hi,hl⟩ := H.mass_limit V' T.pm T.pi
  obtain ⟨hj,hm⟩ := H.mass_limit V T.rm T.ri
  obtain ⟨hk,hn⟩ := H.flux_limit V hK T.fm T.fi W
  refine ⟨fun n => (hi n).add ((hj n).sub (hk n)),(hl.add (hm.sub hn)).congr'
    (Eventually.of_forall fun n => ?_)⟩
  simp only [side,Pi.add_apply,Pi.sub_apply]
  rw [← integral_sub (hj n) (hk n)]
  exact (integral_add (hi n) ((hj n).sub (hk n))).symm

end Chain

end
end LSV.Calibration.CIR
