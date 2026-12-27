/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualWindow

/-!
# Local divergence equations and a common window for all exponents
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

variable {S : Set Pt} {D F : Field} {δ C : ℝ}


/-- Spatial regularity of the flow with the time identity only on the chosen strip. -/
structure Strip (S : Set Pt) where
  u : Field
  g : Field
  v : Field
  p : Field
  bu : Bdd u
  bg : Bdd g
  bv : Bdd v
  bp : Bdd p
  cg : Continuous g
  cp : ∀ t, Continuous (fun x => p (t,x))
  dx : ∀ t x, HasDerivAt (fun y => u (t,y)) (g (t,x)) x
  dv : ∀ t x, HasDerivAt (fun y => v (t,y)) (p (t,x)) x
  dt : ∀ a ∈ Prod.fst '' S, ∀ b ∈ Prod.fst '' S, ∀ x,
    u (b,x)-u (a,x) = ∫ s in a..b, p (s,x)

structure Local (m M L K : ℝ) (W : Strip S) (A D F : Field) : Prop where
  pos : 0 < m
  lip_nonneg : 0 ≤ L
  coeff : Bdd A
  force : Bdd F
  diffusion : ∀ z ∈ S, A z ∈ Icc m M
  lip : ∀ t x, (t,x) ∈ S → ∀ y, (t,y) ∈ S → |A (t,x)-A (t,y)| ≤ L*|x-y|
  flux : ∀ z ∈ S, |D z| ≤ K ∧ W.v z = A z*W.g z + D z*W.u z + F z

def unitStrip (U : Flow) : Strip (box 1) where
  u := U.u
  g := U.g
  v := U.v
  p := U.p
  bu := U.bu
  bg := U.bg
  bv := U.bv
  bp := U.bp
  cg := U.cg
  cp := U.cp
  dx := U.dx
  dv := U.dv
  dt _ ha _ hb := by
    obtain ⟨a,ha,rfl⟩ := ha
    obtain ⟨b,hb,rfl⟩ := hb
    exact U.dt _ ha.1 _ hb.1

theorem Regular.localize (h : Regular m M L U A) (hf : Bdd F) (he : Equation K U A D F) :
    Local m M L K (unitStrip U) A D F :=
  ⟨h.positive,h.lip_nonneg,h.measurable,hf,h.diffusion,
    fun t x hx y hy => h.lip t hx.1 x hx.2 y hy.2,he⟩

def WindowBound (m M K p δ C : ℝ) : Prop :=
  ∀ {L U A D F}, Regular m M L U A → L ≤ δ → Bdd F → Equation K U A D F →
    moment Dual.window U.g p ≤ C*(moment (box 1) U.u p + moment (box 1) F p)

theorem window_bound (hm : 0 < m) (M : ℝ) (hk : 0 ≤ K) (hp : 1 < p) :
    ∃ δ > 0, ∃ C > 0, WindowBound m M K p δ C := by
  rcases lt_or_ge p 2 with hu|hu
  · obtain ⟨δ,hδ,C,hC,h⟩ := Dual.local_power hm M hp hu
    refine ⟨δ,hδ,C*(2+K)^p,by positivity,?_⟩
    intro L U A D F H hl hf he
    rw [mul_assoc]
    exact (h H hl).trans (mul_le_mul_of_nonneg_left (data_control hk (by linarith) H hf he) hC.le)
  obtain ⟨C,hC,h⟩ := interior_ge_two hm M 1 hk hu
  refine ⟨1,one_pos,C,hC,?_⟩
  intro L U A D F H hl hf he
  have H' : Regular m M 1 U A := ⟨hm,zero_le_one,H.measurable,H.diffusion,fun t ht x hx y hy =>
    (H.lip t ht x hx y hy).trans (mul_le_mul_of_nonneg_right hl (abs_nonneg _))⟩
  refine le_trans ?_ (h H' hf he)
  exact setIntegral_mono_set (on_compact (power_bdd U.bg (by linarith : 0 ≤ p)) (cylinder_compact _))
    (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun _ hz => Dual.domain_sub (Dual.inside hz))

end InteriorLp

end
end LSV.Calibration.CIR
