/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ConfinementChoice
import LSV.Calibration.CIR.Sequence
import LSV.Calibration.CIR.ReferenceSpatial

/-!
# Construct the unweighted sequence with a fixed smooth superlinear confinement
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Quadratic
variable (P : Parameters) {μ : ProbabilityMeasure (ℝ × ℝ)}


open V5 (tests penalty penalty_pos)
variable (D : Market) {K : ℝ≥0} {α : ℝ} {m : ℕ}

theorem linear_sequence (S : Plain.Scales) {C : ℝ} (φ : ℕ → smoothCompactTests)
    (hr : D.Spatial K) (hm : 2 ≤ m)
    (hμ : S.potential.Initial μ) (hc' : ∀ y > 0, (S.barrier P).drift y ≤ C)
    (ha : 0 < α) (ha' : α < min P.ν (1/2)) (hs : Fisher.SpatialSecond D.T D.a) :
    ∃ (F : Sequence D P μ φ) (β : ℝ × ℝ → ℝ),
      F.U.mode = .plain ∧ F.U.U = S.potential.U ∧ F.B.drift = (S.barrier P).drift ∧
      F.m = m ∧ F.α = α ∧ Score.TimeScore D.T F.Z.Q β := by
  let Z := Classical.choose ((D.target P).coupling μ)
  have hQ : V5.PriceEquation D.a D.T Z.Q := Classical.choose_spec ((D.target P).coupling μ)
  obtain ⟨_,q,_⟩ := (D.target P).scalar_proposition μ
  obtain ⟨β,hβ⟩ := Fisher.spatial_score (D.target P) q hQ hs
  let δ := D.coercivity P / 4
  have hd : 0 < δ := div_pos (D.coercivity_pos P) (by norm_num)
  have hc : 4*δ ≤ D.coercivity P := by unfold δ;linarith
  let k := D.temporalFactor P m α δ
  let r := D.temporalSource P q β K m C α δ
  let L := D.ceiling P S.potential μ m k δ r
  let G : Frame D P μ φ :=
    ⟨Z,hQ,S.potential,hμ,S.superlinear,S.barrier P,S.polynomial P,m,hm,α,0,ha,
      (lt_min_iff.mp ha').1,(fun h => nomatch h),fun _ => (lt_min_iff.mp ha').2,
      |L|+1,by positivity⟩
  have hh (n : ℕ) : ∃ u, G.Valid n u := by
    obtain ⟨u,hu,h₀,he⟩ := (G.J n).global_evolution
    have hh := (G.J n).plain_horizon u (S.barrier P) q hQ hu he h₀ G.initial (S.polynomial P)
      rfl hr hd hc hm ha ha' hc' hβ
    exact ⟨u,hu,h₀,he,hh.1,fun t => (hh.2 t).trans
      ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))⟩
  choose u hu using hh
  exact ⟨⟨G,u,hu⟩,β,rfl,rfl,rfl,rfl,rfl,hβ⟩

end Quadratic
end
end LSV.Calibration.CIR
