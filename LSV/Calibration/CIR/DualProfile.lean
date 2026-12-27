/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualTime

/-!
# Periodic adjoint solutions supported in the last time interval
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


def dates := time (1/16)
def half := Icc (0:ℝ) (1/4)
def domain := dates ×ˢ half

theorem domain_compact : IsCompact domain := isCompact_Icc.prod isCompact_Icc

instance : CompactSpace domain := isCompact_iff_compactSpace.mp domain_compact

def early (F : Field) := ∀ t ∈ time 1, t < -(1/16:ℝ) → ∀ x, F (t,x) = 0

def even (F : Field) := ∀ t x : ℝ, F (t,-x) = F (t,x)
def odd (F : Field) := ∀ t x : ℝ, F (t,-x) = -F (t,x)
def repeats (F : Field) := ∀ t, Function.Periodic (fun x => F (t,x)) (1/2)

structure Profile (a : Line) (U : Flow) (F : Field) : Prop where
  bounded : Bdd F
  flux : ∀ t ∈ time 1, ∀ x : ℝ, U.v (t,x) = a t*U.g (t,x)+F (t,x)
  start : early U.u
  slope : early U.g
  force : early F
  zero : ∀ t, U.u (t,0) = 0
  edge : ∀ t, U.u (t,1/4) = 0
  symm : odd U.u
  mirrored : even U.g
  source : even F
  pu : repeats U.u
  pg : repeats U.g
  pf : repeats F

theorem bounded_add (hf : Bdd f) (hg : Bdd g) : Bdd (fun z => f z+g z) := by
  obtain ⟨C,hC,hc⟩ := hf.bound
  obtain ⟨B,hB,hb⟩ := hg.bound
  exact ⟨hf.meas.add hg.meas,C+B,by positivity,fun z =>
    (abs_add_le ..).trans (add_le_add (hc _) (hb _))⟩

def addFlow (U V : Flow) : Flow where
  u z := U.u z + V.u z
  g z := U.g z + V.g z
  v z := U.v z + V.v z
  p z := U.p z + V.p z
  bu := bounded_add U.bu V.bu
  bg := bounded_add U.bg V.bg
  bv := bounded_add U.bv V.bv
  bp := bounded_add U.bp V.bp
  cg := U.cg.add V.cg
  cp t := (U.cp t).add (V.cp t)
  dx t x := (U.dx t x).add (V.dx t x)
  dv t x := (U.dv t x).add (V.dv t x)
  dt s hs t ht x := by
    rw [intervalIntegral.integral_add (U.bp.vertical x _ _) (V.bp.vertical x _ _),
      ← U.dt s hs t ht,← V.dt s hs t ht]
    ring

theorem Profile.add {V : Flow} (h : Profile a U F) (i : Profile a V G) :
    Profile a (addFlow U V) (fun z => F z+G z) := by
  refine ⟨bounded_add h.bounded i.bounded,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht x
    simp [addFlow,h.flux t ht,i.flux t ht]; ring
  · intro t ht he x; simp [addFlow,h.start t ht he,i.start t ht he]
  · intro t ht he x; simp [addFlow,h.slope t ht he,i.slope t ht he]
  · intro t ht he x; simp [h.force t ht he,i.force t ht he]
  · intro t; simp [addFlow,h.zero,i.zero]
  · intro t; simp only [addFlow,h.edge,i.edge,add_zero]
  · intro t x; simp [addFlow,h.symm t x,i.symm t x]; ring
  · intro t x; simp [addFlow,h.mirrored t x,i.mirrored t x]
  · intro t x; simp [h.source t x,i.source t x]
  · exact fun t => (h.pu t).add (i.pu t)
  · exact fun t => (h.pg t).add (i.pg t)
  · exact fun t => (h.pf t).add (i.pf t)

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
