/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Model
import LSV.Calibration.V5.Restoration
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Data of the relative-variance criterion (sections 2.1–2.2)

The interval, reference point segment and coefficients are primitive.
The scale and all normalized fields are functions of these data.
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
namespace LSV.Calibration.V5
noncomputable section

structure Data where
  T : ℝ
  T_pos : 0 < T
  I : Set ℝ
  isOpen : IsOpen I
  interval : I.OrdConnected
  left : ℝ
  right : ℝ
  lt : left < right
  segment : Icc left right ⊆ I
  a : ℝ × ℝ → ℝ
  b : Point → ℝ
  eta : Point → ℝ
  V : Point → ℝ
  rho : Point → ℝ
  ma : Measurable a
  mb : Measurable b
  meta' : Measurable eta
  mV : Measurable V
  mrho : Measurable rho
  eta_pos : ∀ t ∈ Icc 0 T, ∀ x : ℝ, ∀ y ∈ I, 0 < eta (t,x,y)
  V_pos : ∀ t ∈ Icc 0 T, ∀ x : ℝ, ∀ y ∈ I, 0 < V (t,x,y)
  correlation : ∀ t ∈ Icc 0 T, ∀ x : ℝ, ∀ y ∈ I, |rho (t,x,y)| < 1

variable (d : Data)

def Data.domain : Set Point := {w | w.1 ∈ Icc 0 d.T ∧ w.2.2 ∈ d.I}
def Data.gap (w : Point) := 1 - |d.rho w|
def Data.ratio (w : Point) (z : ℝ) := d.V w / d.V (w.1,w.2.1,z)

theorem Data.gap_bounds {w : Point} (hw : w ∈ d.domain) : d.gap w ∈ Ioc 0 1 :=
  ⟨sub_pos.mpr (d.correlation _ hw.1 _ _ hw.2), sub_le_self _ (abs_nonneg _)⟩

/-- (8). Integrability of the logarithm on the segment follows from (7). -/
def Data.scale : Scale where
  c := fun tx => exp (⨍ y in Icc d.left d.right, log (d.V (tx.1,tx.2,y)))
  positive := fun _ => exp_pos _
  borel := by
    have hm : Measurable (fun z : (ℝ × ℝ) × ℝ => log (d.V (z.1.1,z.1.2,z.2))) :=
      (d.mV.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).log
    simp only [setAverage_eq,smul_eq_mul]
    exact (measurable_const.mul (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Icc d.left d.right))).measurable).exp

def Data.normalized (w : Point) := d.V w / d.scale.c (w.1,w.2.1)

theorem Data.measurable_normalized : Measurable d.normalized :=
  d.mV.div (d.scale.borel.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

theorem Data.restore_normalized : d.scale.variance d.normalized = d.V := by
  funext w
  exact mul_div_cancel₀ _ (d.scale.positive (w.1,w.2.1)).ne'

theorem Data.normalized_ratio (w : Point) (z : ℝ) :
    d.normalized w / d.normalized (w.1,w.2.1,z) = d.ratio w z :=
  div_div_div_cancel_right₀ (d.scale.positive (w.1,w.2.1)).ne' _ _

/-- (H) needs no second derivative in the price variable. -/
structure Target where
  amin : ℝ
  amax : ℝ
  K : ℝ
  amin_pos : 0 < amin
  bounds : ∀ t ∈ Icc 0 d.T, ∀ x, d.a (t,x) ∈ Icc amin amax
  lip : ∀ t ∈ Icc 0 d.T, ∀ x x', |d.a (t,x) - d.a (t,x')| ≤ K * |x - x'|

/-- (L). A common integrable majorant is equivalent to the condition
on the exponential of the time minimum, by continuity and compactness. -/
structure Potential where
  U : ℝ × ℝ → ℝ
  Ut : ℝ × ℝ → ℝ
  Uy : ℝ × ℝ → ℝ
  Uyy : ℝ × ℝ → ℝ
  R : ℝ × ℝ → ℝ
  mU : Measurable U
  mt : Measurable Ut
  my : Measurable Uy
  myy : Measurable Uyy
  mR : Measurable R
  continuous : ∀ f ∈ ({U,Ut,Uy,Uyy} : Set (ℝ × ℝ → ℝ)),
    ContinuousOn f ((Icc 0 d.T) ×ˢ d.I)
  dt : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
    HasDerivWithinAt (fun s => U (s,y)) (Ut (t,y)) (Icc 0 d.T) t
  dy : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
    HasDerivAt (fun v => U (t,v)) (Uy (t,y)) y
  dyy : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
    HasDerivAt (fun v => Uy (t,v)) (Uyy (t,y)) y
  C : ℝ
  C_pos : 0 < C
  lower : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, 1 ≤ U (t,y)
  upper : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, U (t,y) ≤ R (t,y)
  drift : ∀ t ∈ Icc 0 d.T, ∀ x : ℝ, ∀ y ∈ d.I,
    Ut (t,y) + d.b (t,x,y)*Uy (t,y) + d.eta (t,x,y)^2/2*Uyy (t,y) +
      R (t,y) ≤ C*U (t,y)
  proper : ∀ N : ℝ, ∃ K : Set ℝ, IsCompact K ∧ K ⊆ d.I ∧
    ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, U (t,y) ≤ N → y ∈ K
  rate : ℝ
  rate_pos : 0 < rate
  G : ℝ → ℝ
  integrable : IntegrableOn G d.I
  majorant : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, exp (-rate * U (t,y)) ≤ G y
  alpha : ℝ
  alpha_pos : 0 < alpha
  envelope : ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
    1 + R (t,y) + U (t,y) + |Ut (t,y)| + |Uy (t,y)| + |Uyy (t,y)| ≤ A*exp (alpha*U (t,y))

variable {d}

def Potential.Initial (P : Potential d) (μ : ProbabilityMeasure (ℝ × ℝ)) : Prop :=
  (∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), w.2 ∈ d.I) ∧
  Integrable (fun w => exp w.1) (μ : Measure (ℝ × ℝ)) ∧
  Integrable (fun w => P.U (0,w.2)) (μ : Measure (ℝ × ℝ))

structure Directions (d : Data) where
  l : Point → ℝ
  aY : Point → ℝ
  kY : Point → ℝ
  ml : Measurable l
  maY : Measurable aY
  mkY : Measurable kY
  logV : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ y ∂volume.restrict d.I,
    SectionDerivative univ (fun x => log (d.normalized (t,x,y))) (fun x => l (t,x,y))
  factor : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ x ∂volume,
    SectionDerivative d.I (fun y => d.eta (t,x,y)^2) (fun y => aY (t,x,y)) ∧
    SectionDerivative d.I (fun y => d.rho (t,x,y)*d.eta (t,x,y)*sqrt (d.normalized (t,x,y)))
      (fun y => kY (t,x,y))

def Directions.drift (D : Directions d) (w : Point) := (d.b w - D.aY w/2)/d.eta w
def Directions.mixed (D : Directions d) (w : Point) := D.kY w / sqrt (d.normalized w)

/-- (7) and (10) place the gap on different draws of the factor.
The exceptional set in (10) precedes the second draw. -/
structure Bounds (P : Potential d) (D : Directions d) where
  h : ℝ
  betaMax : WithTop ℝ
  one_lt : 1 < h
  lt_max : (h : WithTop ℝ) < betaMax
  C : ℝ
  positive : 0 < C
  growth : ∀ w ∈ d.domain, ∀ z ∈ d.I,
    (|d.b w| + d.eta w^2)^h ≤ C*(P.R (w.1,w.2.2) + P.R (w.1,z))
  entropy : ∀ᵐ w ∂volume.restrict d.domain, ∀ z ∈ d.I,
    (|d.b w| + d.eta w^2)^h +
      (D.drift w^2 + D.mixed w^2 + d.ratio w z * D.l w^2) / d.gap w ≤
        C*(P.R (w.1,w.2.2) + P.R (w.1,z))
  powers : ∀ β : ℝ, 1 < β → (β : WithTop ℝ) < betaMax →
    ∃ B : ℝ, 0 < B ∧ ∀ w ∈ d.domain, ∀ z ∈ d.I,
      (d.gap w * d.eta w^2)^(-β) + (d.ratio w z / d.gap (w.1,w.2.1,z))^β ≤
        B*(P.R (w.1,w.2.2) + P.R (w.1,z))

variable {P : Potential d} {D : Directions d}

/-- (9) is imposed only on the scalar marginal, separately at almost every time. -/
def Bounds.ScaleIntegrable (B : Bounds P D) (Q : ℝ → ProbabilityMeasure ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    Integrable (fun x => |d.scale.c (t,x)| ^ Real.conjExponent B.h) (Q t : Measure ℝ)

def Bounds.Allows (B : Bounds P D) (r : ℝ) : Prop :=
  1 < r ∧ r < 2 ∧ ((r / (2-r) : ℝ) : WithTop ℝ) < B.betaMax


variable {B : Bounds P D}

/-- The range in Theorem 1, expressed using a finite or infinite endpoint. -/
theorem Bounds.allows_finite {b r : ℝ} (hb : B.betaMax = (b : WithTop ℝ)) :
    B.Allows r ↔ 1 < r ∧ r < 2*b/(1+b) := by
  have hh := B.lt_max
  rw [hb,WithTop.coe_lt_coe] at hh
  have hpos : 0 < 1+b := by linarith [B.one_lt]
  unfold Allows
  rw [hb,WithTop.coe_lt_coe]
  constructor
  · rintro ⟨hr,hr',he⟩
    rw [div_lt_iff₀ (by linarith : 0 < 2-r)] at he
    exact ⟨hr,(lt_div_iff₀ hpos).mpr (by nlinarith)⟩
  · rintro ⟨hr,he⟩
    have hr' : r < 2 := he.trans ((div_lt_iff₀ hpos).mpr (by linarith))
    rw [lt_div_iff₀ hpos] at he
    exact ⟨hr,hr',(div_lt_iff₀ (by linarith : 0 < 2-r)).mpr (by nlinarith)⟩

theorem Bounds.allows_infinite {r : ℝ} (hb : B.betaMax = ⊤) :
    B.Allows r ↔ 1 < r ∧ r < 2 := by simp [Bounds.Allows, hb]

theorem Bounds.Allows.one_lt_ratio {r : ℝ} (hr : B.Allows r) : 1 < r/(2-r) :=
  (lt_div_iff₀ (sub_pos.mpr hr.2.1)).mpr (by linarith [hr.1])

theorem Bounds.scaleIntegrable_of_bounded (B : Bounds P D) (Q : ℝ → ProbabilityMeasure ℝ)
    {C : ℝ} (hc : ∀ z, d.scale.c z ≤ C) : B.ScaleIntegrable Q :=
  ae_of_all _ fun s => d.scale.integrable_of_bounded hc (Q s : Measure ℝ) s
    (Real.HolderConjugate.conjExponent B.one_lt).symm.pos.le

end
end LSV.Calibration.V5
