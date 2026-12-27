/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointVarianceDirections
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Recover smooth joint variance directions from the closure of their horizontal jets. -/

open Filter Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

private theorem jointJet_tendstoUniformly {I J : Type*}
    {f : ℕ → lp (fun _ : I => ℝ) ⊤} {b : lp (fun _ : I => ℝ) ⊤}
    (h : Tendsto f atTop (𝓝 b)) (p : J → I) :
    TendstoUniformly (fun n y => f n (p y)) (fun y => b (p y)) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn y
  rw [dist_eq_norm] at hn
  rw [dist_comm, dist_eq_norm]
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (f n - b) (p y)).trans_lt hn

variable {T : ℝ} {s : ℕ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Pos" => {z : State | 0 < z.2}
local notation "D" => cirJointVarianceDirections T s

/-- Uniform convergence of the jet coordinates preserves the full chain of horizontal
derivatives, time continuity and the zero extension. Only interior smoothness of the
zeroth coordinate needs to be checked separately. -/
theorem mem_cirJointVarianceDirections_of_closure (b : (D).topologicalClosure)
    (hs : ∀ t, ContDiffOn ℝ ∞ (fun z => b.val (0,t,z)) Pos) :
    b.val ∈ D := by
  have hb : b.val ∈ closure (D : Set _) := b.property
  obtain ⟨f,hf,hlim⟩ := mem_closure_iff_seq_limit.mp hb
  have hm (n : ℕ) : f n ∈ D := hf n
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro i z
    exact (jointJet_tendstoUniformly hlim (fun t : Θ => (i,t,z))).continuous
      (Frequently.of_forall fun n => (hm n).2.1 i z)
  · intro i t x y hy
    have hu := jointJet_tendstoUniformly hlim (fun r : ℝ => (i.castSucc,t,(r,y)))
    have hv := jointJet_tendstoUniformly hlim (fun r : ℝ => (i.succ,t,(r,y)))
    exact hasDerivAt_of_tendstoUniformly (f := fun n r => f n (i.castSucc,t,(r,y))) hv
      (Eventually.of_forall fun n r => (hm n).2.2.1 i t r y hy) hu.tendsto_at x
  · intro i t z hz
    have h := (jointJet_tendstoUniformly hlim id).tendsto_at (i,t,z)
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((hm n).2.2.2 i t z hz).symm))

/-- The smooth profile of a point in the completed space is represented by an
original direction, including the prescribed extension outside the positive half-plane. -/
theorem exists_cirJointVarianceDirection_of_closure (b : (D).topologicalClosure)
    (hs : ∀ t, ContDiffOn ℝ ∞ (fun z => b.val (0,t,z)) Pos) :
    ∃ p : D, ∀ t z, cirJointVarianceValue p t z = b.val (0,t,z) :=
  ⟨⟨b.val, mem_cirJointVarianceDirections_of_closure b hs⟩, fun _ _ => rfl⟩

end DufetelleMath.MathematicalFinance
