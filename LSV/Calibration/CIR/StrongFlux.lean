/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxUniform
import LSV.Calibration.CIR.StrongTimeScore

/-!
# Strong calibration and unweighted root bounds from the dyadic flux criterion
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

theorem flux_exists (D : Market) (P : Parameters) (φ : ℕ → smoothCompactTests)
    {K : ℝ≥0} (hr : D.Spatial K) (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    {m : ℕ} (hm : 2 ≤ m) (hg : Flux.Criterion D P μ m) :
    ∃ F : Sequence D P μ φ, F.U.mode = .plain ∧ F.m = m := by
  obtain ⟨Z,S,_,hQ,hμ,ht,L,hL,h⟩ := flux_uniform D P hr hy hi hm hg
  obtain ⟨α,hα,ha⟩ := exists_between (lt_min P.positive (by norm_num : (0:ℝ) < 1/2))
  let G : Frame D P μ φ :=
    ⟨Z,hQ,S.potential,hμ,ht,S.barrier P,S.polynomial P,m,hm,α,0,hα,(lt_min_iff.mp ha).1,
      (fun h => nomatch h),fun _ => (lt_min_iff.mp ha).2,L,hL⟩
  have hh (n : ℕ) : ∃ u, G.Valid n u :=
    h (Fin (n+1)) (tests φ n) (penalty n) (penalty_pos n)
  choose u hu using hh
  exact ⟨⟨G,u,hu⟩,rfl,rfl⟩

end Sequence

theorem strong_flux.{u} (D : Market) (P : Parameters) {K : ℝ≥0} (hr : D.Spatial K)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    {m : ℕ} (hm : 2 ≤ m) (hg : Flux.Criterion D P μ m) :
    ∃ (φ : ℕ → smoothCompactTests), V5.Tests.Core φ ∧
      ∃ F : Sequence D P μ φ, F.U.mode = .plain ∧ F.m = m ∧
        ∃ h : F.Limit, ∃ Q, h.WeakSolution Q ∧
          RootEnergy D P F.q.q h.p m .plain F.K ∧ StripEnergy D P F.q.q h.p .plain ∧
          ∀ c : Convention D, Sequence.Limit.Unique.{u} h Q c ∧
            Sequence.Limit.StronglyRealizable.{u} h Q c := by
  obtain ⟨φ,hφ⟩ := V5.Tests.exists_core
  obtain ⟨F,hw,hm'⟩ := Sequence.flux_exists D P φ hr hy hi hm hg
  obtain ⟨h⟩ := F.limit_exists hφ
  obtain ⟨Q,hQ⟩ := h.weak_solution hφ hx
  have he := h.root_energy
  rw [hm',hw] at he
  exact ⟨φ,hφ,F,hw,hm',h,Q,hQ,he,he.strip,hQ.strong_plain hr he.strip⟩

end
end LSV.Calibration.CIR
