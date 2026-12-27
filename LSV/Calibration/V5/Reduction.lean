/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Normalization

/-!
# Reduction to the earlier interval class after normalization

This identifies the extra hypotheses used by the existing construction.
The bounds at the anchor are proved for the normalized field. No bound
on the original variance at any price-independent anchor is assumed.
-/

open MeasureTheory Set Real
open LSV.Interval (SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d}

structure AdditionalBounds (P : Potential d) where
  rhoStar : ℝ
  lt : rhoStar < 1
  bound : ∀ t ∈ Icc 0 d.T, ∀ x : ℝ, ∀ y ∈ d.I, |d.rho (t,x,y)| ≤ rhoStar
  c : ℝ
  positive : 0 < c
  lower : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, 1 + c*y^2 ≤ P.U (t,y)
  envelope : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
    P.R (t,y) + |P.Ut (t,y)| + |P.Uy (t,y)| + |P.Uyy (t,y)| ≤ A*exp (ε*P.U (t,y))

/-- The extra scalar hypothesis used by the 2.3 construction. -/
structure SecondDerivative (d : Data) where
  ax : ℝ × ℝ → ℝ
  axx : ℝ × ℝ → ℝ
  mx : Measurable ax
  mxx : Measurable axx
  K : ℝ
  sections : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    SectionDerivative univ (fun x => d.a (t,x)) (fun x => ax (t,x)) ∧
    SectionDerivative univ (fun x => ax (t,x)) (fun x => axx (t,x)) ∧
    ∀ᵐ x ∂volume, |ax (t,x)| + |axx (t,x)| ≤ K

variable (B : Bounds P D)
include B in
theorem Bounds.anchor :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc 0 d.T, ∀ x : ℝ,
      d.normalized (t,x,d.left) ≤ L ∧ (d.normalized (t,x,d.left))⁻¹ ≤ L := by
  obtain ⟨C,hC,h⟩ := B.normalized_powers B.one_lt B.lt_max
  obtain ⟨K,hK,hk⟩ := P.segment_bound
  refine ⟨1+C*K,by positivity,fun t ht x => ?_⟩
  have ha := left_mem_Icc.mpr d.lt.le
  have hv : 0 < d.normalized (t,x,d.left) :=
    div_pos (d.V_pos _ ht _ _ (d.segment ha)) (d.scale.positive _)
  have he := (h t ht x _ (d.segment ha)).trans (mul_le_mul_of_nonneg_left (hk t ht _ ha) hC.le)
  have aux {a : ℝ} (hb : a^B.h ≤ C*K) : a ≤ 1+C*K := by
    rcases le_total a 1 with hu|hu
    · exact hu.trans (le_add_of_nonneg_right (by positivity))
    exact ((Real.self_le_rpow_of_one_le hu B.one_lt.le).trans hb).trans
      (le_add_of_nonneg_left zero_le_one)
  exact ⟨aux ((le_add_of_nonneg_right (rpow_nonneg (inv_nonneg.mpr hv.le) _)).trans he),
    aux ((le_add_of_nonneg_left (rpow_nonneg hv.le _)).trans he)⟩

def Bounds.model (B : Bounds P D) (E : AdditionalBounds P) : Interval.Model where
  T := d.T
  T_pos := d.T_pos
  I := d.I
  isOpen := d.isOpen
  interval := d.interval
  anchor := d.left
  anchor_mem := d.segment (left_mem_Icc.mpr d.lt.le)
  a := d.a
  b := d.b
  eta := d.eta
  V := d.normalized
  rho := d.rho
  ma := d.ma
  mb := d.mb
  meta' := d.meta'
  mV := d.measurable_normalized
  mrho := d.mrho
  eta_pos := d.eta_pos
  V_pos := fun t ht x y hy => div_pos (d.V_pos t ht x y hy) (d.scale.positive _)
  normalized := B.anchor
  rhoStar := E.rhoStar
  rho_lt := E.lt
  correlation := E.bound

def Bounds.potential (B : Bounds P D) (E : AdditionalBounds P) :
    Interval.Potential (B.model E) :=
  ⟨P.U,P.Ut,P.Uy,P.Uyy,P.R,P.mU,P.mt,P.my,P.myy,P.mR,P.continuous,P.dt,P.dy,P.dyy,
    E.c,P.C,E.positive,P.C_pos,E.lower,P.upper,P.drift,P.proper,E.envelope⟩

def Bounds.directions (B : Bounds P D) (E : AdditionalBounds P) :
    Interval.Directions (B.model E) :=
  ⟨D.l,D.aY,D.kY,D.ml,D.maY,D.mkY,D.logV,D.factor⟩

def Bounds.target (B : Bounds P D) (E : AdditionalBounds P)
    (A : Target d) (J : SecondDerivative d) : Interval.Target (B.model E) where
  amin := A.amin
  amax := A.amax
  K := J.K
  amin_pos := A.amin_pos
  bounds := A.bounds
  ax := J.ax
  axx := J.axx
  mx := J.mx
  mxx := J.mxx
  sections := by
    filter_upwards [J.sections,ae_restrict_mem measurableSet_Icc] with t hs ht
    refine ⟨?_,hs⟩
    have hl : LipschitzWith (Real.toNNReal A.K) (fun x => d.a (t,x)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq,Real.dist_eq]
      exact (A.lip t ht x y).trans (mul_le_mul_of_nonneg_right
        (Real.le_coe_toNNReal _) (abs_nonneg _))
    exact hl.continuous

/-- Drop the weights using 0 < gap ≤ 1, without lowering the upper exponent. -/
def Bounds.intervalBounds (B : Bounds P D) (E : AdditionalBounds P) :
    Interval.Bounds (B.potential E) (B.directions E) where
  h := B.h
  betaMax := B.betaMax
  one_lt := B.one_lt
  lt_max := B.lt_max
  C := B.C
  positive := B.positive
  growth := fun t ht x y hy => B.growth (t,x,y) ⟨ht,hy⟩
  entropy := by
    have hd : MeasurableSet d.domain :=
      (measurable_fst measurableSet_Icc).inter
        ((measurable_snd.comp measurable_snd) d.isOpen.measurableSet)
    filter_upwards [B.entropy,ae_restrict_mem hd] with w he hw
    intro z hz
    change (|d.b w| + d.eta w^2)^B.h + D.drift w^2 + D.mixed w^2 +
      d.normalized w / d.normalized (w.1,w.2.1,z)*D.l w^2 ≤ _
    rw [d.normalized_ratio,add_assoc,add_assoc,← add_assoc (D.drift w^2)]
    have hg := d.gap_bounds hw
    have hp : 0 < d.ratio w z :=
      div_pos (d.V_pos _ hw.1 _ _ hw.2) (d.V_pos _ hw.1 _ _ hz)
    exact (add_le_add_right (le_div_self (by positivity) hg.1 hg.2) _).trans (he z hz)
  powers := by
    intro β hb htop
    obtain ⟨C,hC,h⟩ := B.powers β hb htop
    refine ⟨C,hC,fun t ht x y hy z hz => ?_⟩
    let w : Interval.Point := (t,x,y)
    have hw : w ∈ d.domain := ⟨ht,hy⟩
    have hg := d.gap_bounds hw
    have hg' := d.gap_bounds (w := (t,x,z)) ⟨ht,hz⟩
    have hv := d.eta_pos t ht x y hy
    have hp : 0 < d.ratio w z := div_pos (d.V_pos _ ht _ _ hy) (d.V_pos _ ht _ _ hz)
    change (d.eta w)^(-2*β) + (d.normalized w / d.normalized (w.1,w.2.1,z))^β ≤ _
    rw [d.normalized_ratio,show -2*β = 2*(-β) by ring, rpow_mul hv.le, Real.rpow_two]
    exact (add_le_add (rpow_le_rpow_of_nonpos (mul_pos hg.1 (sq_pos_of_pos hv))
      (mul_le_of_le_one_left (sq_nonneg _) hg.2) (by linarith : -β ≤ 0))
      (rpow_le_rpow hp.le (le_div_self hp.le hg'.1 hg'.2) (by linarith : 0 ≤ β))).trans
        (h w hw z hz)

end
end LSV.Calibration.V5
