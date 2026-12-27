/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ShiftedPower
import LSV.Calibration.CIR.CommonConfinement

/-!
# A witness for integrability of the positive factor moment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace Shifted
open Mode.Growth (const shifted)
variable (P : Parameters) {μ : ProbabilityMeasure (ℝ × ℝ)} {b y : ℝ} (hb : 1 < b)

open V5 (tests penalty penalty_pos)
variable (D : Market) {K : ℝ≥0} {α : ℝ} {m : ℕ}

theorem sequence {C : ℝ} (φ : ℕ → smoothCompactTests)
    (hr : D.Spatial K) (hm : 2 ≤ m)
    (hμ : (potential hb).Initial μ) (hc' : ∀ y > 0, (barrier P hb).drift y ≤ C)
    (ha : 0 < α) (ha' : α < min P.ν (1/2)) (hs : Fisher.SpatialSecond D.T D.a) :
    ∃ (F : Sequence D P μ φ) (β : ℝ × ℝ → ℝ),
      F.U.mode = .plain ∧ F.U.U = (potential hb).U ∧ F.B.drift = (barrier P hb).drift ∧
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
  let L := D.ceiling P (potential hb) μ m k δ r
  let G : Frame D P μ φ :=
    ⟨Z,hQ,(potential hb),hμ,superlinear hb,barrier P hb,polynomial P hb,m,hm,α,0,ha,
      (lt_min_iff.mp ha').1,(fun h => nomatch h),fun _ => (lt_min_iff.mp ha').2,
      |L|+1,by positivity⟩
  have hh (n : ℕ) : ∃ u, G.Valid n u := by
    obtain ⟨u,hu,h₀,he⟩ := (G.J n).global_evolution
    have hh := (G.J n).plain_horizon u (barrier P hb) q hQ hu he h₀ G.initial (polynomial P hb)
      rfl hr hd hc hm ha ha' hc' hβ
    exact ⟨u,hu,h₀,he,hh.1,fun t => (hh.2 t).trans
      ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))⟩
  choose u hu using hh
  exact ⟨⟨G,u,hu⟩,β,rfl,rfl,rfl,rfl,rfl,hβ⟩


open LSV.Interval.Clock (Paths)

theorem witness (hr : D.Spatial K) (hs : Fisher.SpatialSecond D.T D.a)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^b) (μ : Measure (ℝ × ℝ))) :
    ∃ (φ : ℕ → smoothCompactTests) (_ : V5.Tests.Core φ)
      (F : Sequence D P μ φ) (h : F.Limit) (L : ProbabilityMeasure (Paths D.T)),
      h.WeakSolution L ∧ F.U.U = (potential hb).U := by
  obtain ⟨C,hC⟩ := upper P hb
  obtain ⟨φ,hφ⟩ := V5.Tests.exists_core
  obtain ⟨α,hα,hα'⟩ := exists_between (lt_min P.positive (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨F,_,_,he,_⟩ := sequence P hb D φ hr (le_refl 2) (initial hb hy hi) hC hα hα' hs
  obtain ⟨h⟩ := F.limit_exists hφ
  obtain ⟨L,hL⟩ := h.weak_solution hφ hx
  exact ⟨φ,hφ,F,h,L,hL,he⟩

end Shifted
end
end LSV.Calibration.CIR
