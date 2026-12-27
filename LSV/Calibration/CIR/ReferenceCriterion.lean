/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceRecovery

/-!
# A sufficient commutator criterion for the distributional time score
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)

open V5 (mesh mesh_pos mesh_limit weighted weighted_bdd weighted_dx weighted_eq)


include H hQ in
theorem time_score {b : Field} (hb : Multiplier d.T b) {B : ℝ} (hk : 0 < κ)
    (hc : ∀ δ > 0, Controlled κ B δ q b (rate H Q δ)) :
    ∃ β : Field, Score.TimeScore d.T Q β := by
  let p n := smoothed Q b (mesh n)
  let g n := scaled (p n) (rate H Q (mesh n)) (mesh n)
  let K := |bill κ B b q hQ.1 / (κ^3/4)| + 1
  have hp : 0 < K := by unfold K; positivity
  have hg (n : ℕ) : MemLp (g n) 2 (plane d.T) ∧ (∫ z, g n z^2 ∂plane d.T) ≤ K := by
    obtain ⟨hl,hu⟩ := uniform H q hQ hk hb.bound (mesh_pos n) (mesh_pos n)
      (rate_bdd H hQ (mesh_pos n)).meas (hc _ (mesh_pos n))
    exact ⟨hl,hu.trans ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))⟩
  obtain ⟨G,hm,hG,_,hw⟩ := square_limit hp hg
  refine ⟨recover q b G,weighted_time_score q hQ.1
    ((hm.mul ((q.measurable.mul hb.bound.meas).sqrt)).div
      (measurable_fst.mul q.measurable)) (recovered_budget q hb hG) ?_⟩
  intro φ θ hθ hθ' hs
  obtain ⟨A,_,ha⟩ := (tensor_bdd φ (divide_continuous hθ hs) (divide_compact hθ')).bound
  obtain ⟨hi,hl⟩ := testing_limit (p := p) hp
    (fun n => smooth_integrable hQ.1 hb (mesh_pos n)) (exact_integrable q hQ.1 hb)
    (fun n => ae_of_all _ (hb.positive (mesh_pos n) Q)) (exact_positive q hb)
    (smooth_convergence q hQ.1 hb) hg hG hw (test_square φ hθ hθ' hs) ha
  have he := recovered_pair (b := b) q φ θ G
  refine ⟨hi.congr he,?_⟩
  rw [← integral_congr_ae he]
  have ht := (bounded_test_limit q hQ.1 (tensor_bdd φ
    (contDiff_infty_iff_deriv.mp hθ).2.continuous hθ'.deriv)).neg
  apply tendsto_nhds_unique hl
  refine (ht.mono_left (Ultrafilter.of_le atTop)).congr' (Eventually.of_forall fun n => ?_)
  exact ((integral_congr_ae (scaled_pair (T := d.T) φ θ (hb.positive (mesh_pos n) Q)
    (rate H Q (mesh n)) (mesh_pos n))).trans (rate_test H hQ φ hθ hθ' hs (mesh_pos n))).symm

end Fisher

end
end LSV.Calibration.CIR
