/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeSquareRootFibreCenter
import DufetelleMath.MathematicalFinance.CIRWeakEnergyJetSquareRootFibre

/-! The square-root fibre jet is independent of the price center up to the extra horizontal order. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformTimeEnergyGraphGroup cirUniformTimeEnergyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y[" n "]" => cirWeakEnergyJet hν hr hT heavy n
local notation "J" => cirWeakEnergyJetSquareRootFibre hν hr hT heavy

private theorem agreeByFibreObservations {H : Type} [NormedAddCommGroup H] {μ η : Measure ℝ}
    {x u : Lp H 2 μ} {y v : Lp H 2 η}
    (hx : x = u) (hy : y = v) (huv : u =ᵐ[volume] v) : x =ᵐ[volume] y := by
  subst x y
  exact huv

/-- All square-root fibre coordinates through the extra horizontal derivative
agree as physical functions of price, at almost every date. -/
theorem cirWeakEnergyJetSquareRootFibre_center_ae (s : ℕ) (u : Y[s]) (i j : ℤ) (d : Fin (s+2)) :
    ∀ᵐ t ∂τ, J s u i d t =ᵐ[volume] J s u j d t := by
  have he (k : Fin (s+1)) :=
    cirUniformTimeEnergyFamily_squareRootFibre_center_ae hν hr hT heavy (u.val.val k) i j
  filter_upwards [cirWeakEnergyJetSquareRootFibre_ae hν hr hT heavy s u,ae_all_iff.2 he] with t hj ht
  induction d using Fin.lastCases with
  | last =>
    exact agreeByFibreObservations (hj i (Fin.last s)).2 (hj j (Fin.last s)).2
      (ht (Fin.last s)).2
  | cast k =>
    exact agreeByFibreObservations (hj i k).1 (hj j k).1 (ht k).1

/-- A common set of times for the countable set of price centers and all orders. -/
theorem cirWeakEnergyJetSquareRootFibre_centers_ae (s : ℕ) (u : Y[s]) :
    ∀ᵐ t ∂τ, ∀ (i j : ℤ) (d : Fin (s+2)), J s u i d t =ᵐ[volume] J s u j d t :=
  ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun d =>
    cirWeakEnergyJetSquareRootFibre_center_ae hν hr hT heavy s u i j d

end DufetelleMath.MathematicalFinance
