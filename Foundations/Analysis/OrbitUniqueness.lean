/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ForcedOrbitEquation
import Foundations.Analysis.TimeEnergyAveraging
import Foundations.Analysis.FixedPivotEmbedding

/-! Local uniqueness on the fixed time graph using just the pointwise
energy inequality. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ} (S : V →L[ℝ] H)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "J" => hilbertPivotMass S
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "Y" => (V →L[ℝ] ℝ)

theorem zeroTrace_eq_zero_of_orbit (A : ℝ → V →L[ℝ] Y) {k c : ℝ}
    (hk : 0 ≤ k) (hc : 0 < c)
    (ha : ∀ t u, c * ‖u‖^2 ≤ A t u u + k * ‖S u‖^2)
    (g : G) (hg : ∀ᵐ t ∂τ, g.val.2 t + A t (g.val.1 t) = 0) : g = 0 := by
  let f : Lp Y 2 τ := 0
  have he : ‖g.val.1‖ ≤ (Real.exp ((2*k)*T)/c)*‖f‖ := by
    refine norm_zeroTraceTimeGraph_value_le_of_coercive_pairing J
      (show 0 ≤ 2*k by positivity) hc (fun u v => real_inner_comm _ _)
      (fun u => real_inner_self_nonneg) g f ?_
    filter_upwards [hg,Lp.coeFn_zero Y 2 τ] with t ht hf
    change f t = 0 at hf
    have hu := eq_neg_of_add_eq_zero_left ht
    rw [hu,hf,zero_apply,neg_apply,zero_sub,neg_neg,hilbertPivotMass_apply,
      real_inner_self_eq_norm_sq,show 2*k/2 = k by ring]
    exact ha _ _
  have hx : g.val.1 = 0 := norm_le_zero_iff.mp (by simpa only [f,norm_zero,mul_zero] using he)
  have hy : g.val.2 = 0 := by
    apply Lp.ext
    filter_upwards [hg,Lp.coeFn_zero Y 2 τ,Lp.ext_iff.mp hx,Lp.coeFn_zero V 2 τ]
      with t ht hf he hv
    rw [he,hv,Pi.zero_apply,map_zero,add_zero] at ht
    exact ht.trans hf.symm
  exact Subtype.ext (Prod.ext hx hy)

theorem zeroTrace_orbit_unique (A : ℝ → V →L[ℝ] Y) {k c : ℝ}
    (hk : 0 ≤ k) (hc : 0 < c)
    (ha : ∀ t u, c * ‖u‖^2 ≤ A t u u + k * ‖S u‖^2)
    (g h : G) (he : ∀ᵐ t ∂τ,
      g.val.2 t + A t (g.val.1 t) = h.val.2 t + A t (h.val.1 t)) :
    g = h := by
  apply sub_eq_zero.mp
  apply zeroTrace_eq_zero_of_orbit S A hk hc ha
  filter_upwards [he,Lp.coeFn_sub g.val.1 h.val.1,Lp.coeFn_sub g.val.2 h.val.2]
    with t ht hv hw
  change (g.val.2-h.val.2 : Lp Y 2 τ) t + A t ((g.val.1-h.val.1 : Lp V 2 τ) t) = 0
  rw [hv,hw,Pi.sub_apply,Pi.sub_apply,map_sub,sub_add_sub_comm,sub_eq_zero]
  exact ht

theorem forcedOrbit_unique_of_shift (hT : 0 ≤ T)
    (A F U : Icc (0:ℝ) T → V →L[ℝ] Y) {k c : ℝ} (hk : 0 ≤ k) (hc : 0 < c)
    (ha : ∀ t u, c * ‖u‖^2 ≤ A t u u + k * ‖S u‖^2)
    (hs : ∀ t u, A t u = U t u + F t u)
    (f : Lp Y 2 τ) (u g : G)
    (hu : f =ᵐ[τ] fun t => u.val.2 t + U (projIcc 0 T hT t) (u.val.1 t)) :
    IsForcedOrbitSolution hT J A F f u.val.1 g ↔ g = u := by
  have he : IsForcedOrbitSolution hT J A F f u.val.1 u := by
    filter_upwards [hu] with t ht
    rw [ht,hs,add_assoc]
  constructor
  · intro hg
    apply zeroTrace_orbit_unique S (fun t => A (projIcc 0 T hT t)) hk hc
      (fun t => ha _) g u
    filter_upwards [hg,he] with t ht ht'
    exact ht.symm.trans ht'
  · rintro rfl
    exact he

end DufetelleMath.Analysis
