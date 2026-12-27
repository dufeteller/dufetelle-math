/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Budgets

/-!
# Selecting short initial slabs after solving on the whole horizon

Only the estimates and the zero extensions use a positive lower endpoint.
The mismatch of the initial moments at this endpoint tends to zero.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]
  {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d} {ε : ℝ}

namespace Direct

theorem sequence (B : Bounds P D) (Z : ScalarRealization A μ) (hμ : P.Initial μ)
    (φ : ℕ → PlaneTest d) {L : ℝ} (hL : 0 < L) (hd : Dissipates P A L) :
    ∃ S : PlaneSequence P μ Z.Q φ L, S.EnergyBalance ∧ S.Dissipative Z.density := by
  let F (n : ℕ) : Basis P (Fin (n+1)) := ⟨fun i => (planePrefix φ n i).bounded,L,hL⟩
  choose m hm h₀ hi he _ _ using fun n =>
    finite_system B Z hμ (planePrefix φ n) hL hd (penalty_pos n)
  have hs (n : ℕ) : (F n).Solves Z (planePrefix φ n) (penalty n) (m n) d.T := ⟨hi n,he n⟩
  have pick (n : ℕ) : ∃ k : ℕ,
      let W := (F n).start.window k
      W.τ < penalty n ∧ ‖m n W.τ - planeInitial μ (planePrefix φ n)‖ ≤ penalty n ∧
        (W.family W.τ).energy (Z.Q W.τ) (penalty n) (W.invPath Z (penalty n) (m n) W.τ) ≤
          L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + penalty n := by
    let T := (F n).start
    have hz : m n 0 = T.initial μ := h₀ n
    have hh : Tendsto (fun j => ‖m n (T.t j) - T.initial μ‖) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,hz,sub_self,norm_zero] using
        ((((hm n).tendsto 0).comp T.tends).sub_const (T.initial μ)).norm
    obtain ⟨j,hj,hj',he⟩ := ((T.tends.eventually (gt_mem_nhds (penalty_pos n))).and
      ((hh.eventually (gt_mem_nhds (penalty_pos n))).and
      (entry T Z hμ (penalty_pos n) (hm n) (h₀ n) (penalty_pos n)))).exists
    exact ⟨j,hj,hj'.le,he⟩
  choose k hk using pick
  let W (n) := (F n).start.window (k n)
  let θ (n) := (W n).invPath Z (penalty n) (m n)
  have hw (n) : (F n).Fits (W n) := ⟨rfl,rfl⟩
  have hc (n) : Continuous (θ n) := (W n).invPath_continuous Z (penalty_pos n) (hm n)
  have ht (n) : d.T ∈ Icc (W n).τ d.T := ⟨(W n).hτ.2,le_rfl⟩
  have hr (n) := (F n).restrict_solution Z _ (hs n) (hw n) (ht n) (penalty_pos n)
  let S : PlaneSequence P μ Z.Q φ L :=
    ⟨W,θ,fun _ => rfl,fun _ => rfl,fun n => (hk n).1,hc,fun n => (hk n).2.2,
      fun n => m n (W n).τ,fun n => (hk n).2.1,fun n => (hr n).1,fun n => (hr n).2⟩
  refine ⟨S,fun n => (F n).energy_balance Z _ B rfl (penalty_pos n) (hm n) (hs n)
    (hw n) (ht n),?_⟩
  intro n
  filter_upwards [hd μ Z _ (W n) (planePrefix φ n) rfl rfl (θ n) (hc n) _ (penalty_pos n),
    ae_restrict_mem measurableSet_Icc] with t h ht'
  refine ⟨h.1.const_mul (t^2),?_⟩
  have hg : S.gradientMass Z.density n t = t^2 * ∫ z,
      Model.slice ((W n).joint Z.density (θ n)) t z *
        Model.slice ((W n).plane_gradientCost (planePrefix φ n) (θ n)) t z ∂d.plane :=
    integral_const_mul (μ := d.plane) (t^2) (fun z =>
      Model.slice ((W n).joint Z.density (θ n)) t z *
      Model.slice ((W n).plane_gradientCost (planePrefix φ n) (θ n)) t z)
  rw [hg,← S.costR_eq Z.density n ht',← mul_assoc]
  exact h.2

end Direct

end
end LSV.Interval
