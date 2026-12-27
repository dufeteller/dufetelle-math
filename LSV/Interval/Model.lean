/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Coefficients and Lyapunov hypothesis on an open interval

The fields are Borel extensions to Euclidean space. All mathematical bounds
and differentiability requirements are restricted to the physical domain.
The second component of a space-time point is the pair (log price, factor).
No curve of laws, approximation scheme, or solution is part of these data.
-/

open MeasureTheory Set
set_option autoImplicit false

namespace LSV.Interval
noncomputable section

abbrev Point := ℝ × ℝ × ℝ

/-- An absolutely continuous representative on each compact subinterval,
with the specified almost everywhere derivative. -/
def SectionDerivative (J : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, F =ᵐ[volume.restrict J] f ∧
    (∀ a ∈ J, ∀ b ∈ J, AbsolutelyContinuousOnInterval F a b) ∧
    ∀ᵐ x ∂volume.restrict J, HasDerivAt F (g x) x

/-- The factor drift, diffusion, variance multiplier and correlation
all have three inputs. -/
structure Model where
  T : ℝ
  T_pos : 0 < T
  I : Set ℝ
  isOpen : IsOpen I
  interval : I.OrdConnected
  anchor : ℝ
  anchor_mem : anchor ∈ I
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
  normalized : ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc 0 T, ∀ x : ℝ,
    V (t,x,anchor) ≤ K ∧ (V (t,x,anchor))⁻¹ ≤ K
  rhoStar : ℝ
  rho_lt : rhoStar < 1
  correlation : ∀ t ∈ Icc 0 T, ∀ x : ℝ, ∀ y ∈ I, |rho (t,x,y)| ≤ rhoStar

def Model.domain (d : Model) : Set Point :=
  {z | z.1 ∈ Icc 0 d.T ∧ z.2.2 ∈ d.I}

/-- (H). Only the given representative of the variance needs to be
continuous in price at almost every time. -/
structure Target (d : Model) where
  amin : ℝ
  amax : ℝ
  K : ℝ
  amin_pos : 0 < amin
  bounds : ∀ t ∈ Icc 0 d.T, ∀ x, d.a (t,x) ∈ Icc amin amax
  ax : ℝ × ℝ → ℝ
  axx : ℝ × ℝ → ℝ
  mx : Measurable ax
  mxx : Measurable axx
  sections : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    Continuous (fun x => d.a (t,x)) ∧
    SectionDerivative univ (fun x => d.a (t,x)) (fun x => ax (t,x)) ∧
    SectionDerivative univ (fun x => ax (t,x)) (fun x => axx (t,x)) ∧
    ∀ᵐ x ∂volume, |ax (t,x)| + |axx (t,x)| ≤ K

/-- (L). The potential depends on time and factor. Its drift bound is
pointwise and uniform in price, including at the endpoints in time. -/
structure Potential (d : Model) where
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
  c : ℝ
  C : ℝ
  c_pos : 0 < c
  C_pos : 0 < C
  lower : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, 1 + c*y^2 ≤ U (t,y)
  upper : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, U (t,y) ≤ R (t,y)
  drift : ∀ t ∈ Icc 0 d.T, ∀ x : ℝ, ∀ y ∈ d.I,
    Ut (t,y) + d.b (t,x,y)*Uy (t,y) + d.eta (t,x,y)^2/2*Uyy (t,y) +
      R (t,y) ≤ C*U (t,y)
  proper : ∀ N : ℝ, ∃ K : Set ℝ, IsCompact K ∧ K ⊆ d.I ∧
    ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, U (t,y) ≤ N → y ∈ K
  envelope : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
    R (t,y) + |Ut (t,y)| + |Uy (t,y)| + |Uyy (t,y)| ≤ A*Real.exp (ε*U (t,y))

variable {d : Model}

/-- General joint initial distribution. There is no density or independence
hypothesis and no moment of the negative part of the log price. -/
def Potential.Initial (P : Potential d) (μ : ProbabilityMeasure (ℝ × ℝ)) : Prop :=
  (∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), w.2 ∈ d.I) ∧
  Integrable (fun w => Real.exp w.1) (μ : Measure (ℝ × ℝ)) ∧
  Integrable (fun w => P.U (0,w.2)) (μ : Measure (ℝ × ℝ))

/-- The only three directional derivatives used by the entropy estimate. -/
structure Directions (d : Model) where
  l : Point → ℝ
  aY : Point → ℝ
  kY : Point → ℝ
  ml : Measurable l
  maY : Measurable aY
  mkY : Measurable kY
  logV : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ y ∂volume.restrict d.I,
    SectionDerivative univ (fun x => Real.log (d.V (t,x,y))) (fun x => l (t,x,y))
  factor : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ x ∂volume,
    SectionDerivative d.I (fun y => d.eta (t,x,y)^2) (fun y => aY (t,x,y)) ∧
    SectionDerivative d.I (fun y => d.rho (t,x,y)*d.eta (t,x,y)*Real.sqrt (d.V (t,x,y)))
      (fun y => kY (t,x,y))

def Directions.drift (D : Directions d) (z : Point) : ℝ :=
  (d.b z - D.aY z / 2) / d.eta z

def Directions.mixed (D : Directions d) (z : Point) : ℝ :=
  D.kY z / Real.sqrt (d.V z)

/-- (C). The same potential and the same fields work for the whole open
range of powers. The value estimates are pointwise. Only the inequality
involving derivatives allows exceptional null sets. -/
structure Bounds (P : Potential d) (D : Directions d) where
  h : ℝ
  betaMax : WithTop ℝ
  one_lt : 1 < h
  lt_max : (h : WithTop ℝ) < betaMax
  C : ℝ
  positive : 0 < C
  growth : ∀ t ∈ Icc 0 d.T, ∀ x : ℝ, ∀ y ∈ d.I, ∀ z ∈ d.I,
    (|d.b (t,x,y)| + d.eta (t,x,y)^2)^h ≤ C*(P.R (t,y) + P.R (t,z))
  entropy : ∀ᵐ w ∂volume.restrict d.domain, ∀ z ∈ d.I,
    (|d.b w| + d.eta w^2)^h + D.drift w^2 + D.mixed w^2 +
      d.V w / d.V (w.1,w.2.1,z)*D.l w^2 ≤ C*(P.R (w.1,w.2.2) + P.R (w.1,z))
  powers : ∀ β : ℝ, 1 < β → (β : WithTop ℝ) < betaMax →
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc 0 d.T, ∀ x : ℝ, ∀ y ∈ d.I, ∀ z ∈ d.I,
      (d.eta (t,x,y))^(-2*β) + (d.V (t,x,y) / d.V (t,x,z))^β ≤
        B*(P.R (t,y) + P.R (t,z))

theorem Potential.one_le (P : Potential d) {t y : ℝ} (ht : t ∈ Icc 0 d.T)
    (hy : y ∈ d.I) : 1 ≤ P.U (t,y) :=
  (le_add_of_nonneg_right (mul_nonneg P.c_pos.le (sq_nonneg y))).trans (P.lower t ht y hy)

theorem Potential.pos (P : Potential d) {t y : ℝ} (ht : t ∈ Icc 0 d.T)
    (hy : y ∈ d.I) : 0 < P.U (t,y) := zero_lt_one.trans_le (P.one_le ht hy)

theorem Potential.R_pos (P : Potential d) {t y : ℝ} (ht : t ∈ Icc 0 d.T)
    (hy : y ∈ d.I) : 0 < P.R (t,y) := (P.pos ht hy).trans_le (P.upper t ht y hy)

/-- Express the allowable Sobolev range without dividing extended reals. -/
def Bounds.Allows {P : Potential d} {D : Directions d} (B : Bounds P D) (r : ℝ) : Prop :=
  1 < r ∧ r < 2 ∧ ((r / (2-r) : ℝ) : WithTop ℝ) < B.betaMax

end
end LSV.Interval
