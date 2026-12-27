/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRClosedPriceAdjoint
import DufetelleMath.MathematicalFinance.CIRClosedFactorAdjoint
import DufetelleMath.MathematicalFinance.CIRPhysicalGeneratorTest

/-! Integrable adjoint identities on the closed light graph. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "Z" => (ℝ × ℝ)
local notation "X" => (Z → ℝ)
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i

/-- The price integration by parts before its two terms are separated. -/
noncomputable def cirPriceAdjointSum (u : V) (f g : X) (z : Z) :=
  S[0] u z * ((rate*z.2/ν) * (g z + cirPriceBandScore j z.1 * f z)) +
  S[1] u z * (Real.sqrt (rate*z.2/ν) * f z)

/-- The vertical integration by parts includes the gamma score. -/
noncomputable def cirFactorAdjointSum (u : V) (f g : X) (z : Z) :=
  S[0] u z * ((ν - rate*z.2) * f z + z.2 * g z) +
  S[2] u z * (Real.sqrt z.2 * f z)

include hν hr

theorem cirPriceAdjointSum_integral (u : V) (f g : X)
    (hf : Continuous f) (hg : Continuous g) (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (hd : ∀ x y, HasDerivAt (fun r => f (r,y)) (g (x,y)) x) :
    Integrable (cirPriceAdjointSum j u f g) μ ∧ (∫ z, cirPriceAdjointSum j u f g z ∂μ) = 0 := by
  have hm : Continuous (fun z : Z => rate*z.2/ν) := by fun_prop
  have hscore := (cirPriceBandScore_lipschitz j).continuous.comp (continuous_fst (Y := ℝ))
  have hp : MemLp (fun z : Z => (rate*z.2/ν) * (g z + cirPriceBandScore j z.1 * f z)) 2 μ :=
    (hm.mul (hg.add (hscore.mul hf))).memLp_of_hasCompactSupport (cg.add cf.mul_left).mul_left
  have hq : MemLp (fun z : Z => Real.sqrt (rate*z.2/ν) * f z) 2 μ :=
    ((Real.continuous_sqrt.comp hm).mul hf).memLp_of_hasCompactSupport cf.mul_left
  have hi := (Lp.memLp (S[0] u)).integrable_mul hp
  have hj := (Lp.memLp (S[1] u)).integrable_mul hq
  refine ⟨hi.add hj,?_⟩
  exact (integral_add hi hj).trans (eq_neg_iff_add_eq_zero.mp
    (integral_cirClosedPriceAdjoint_eq_flux hν hr j u f g hf hg cf cg hd))

theorem cirFactorAdjointSum_integral (u : V) (f g : X)
    (hf : Continuous f) (hg : Continuous g) (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (hs : ∀ x, ContDiff ℝ ∞ (fun y => f (x,y)))
    (hd : ∀ x y, HasDerivAt (fun r => f (x,r)) (g (x,y)) y) :
    Integrable (cirFactorAdjointSum j u f g) μ ∧ (∫ z, cirFactorAdjointSum j u f g z ∂μ) = 0 := by
  have hm : Continuous (fun z : Z => ν - rate*z.2) := by fun_prop
  have hp : MemLp (fun z : Z => (ν-rate*z.2)*f z + z.2*g z) 2 μ :=
    ((hm.mul hf).add (continuous_snd.mul hg)).memLp_of_hasCompactSupport
      (cf.mul_left.add cg.mul_left)
  have hq : MemLp (fun z : Z => Real.sqrt z.2 * f z) 2 μ :=
    ((Real.continuous_sqrt.comp continuous_snd).mul hf).memLp_of_hasCompactSupport cf.mul_left
  have hi := (Lp.memLp (S[0] u)).integrable_mul hp
  have hj := (Lp.memLp (S[2] u)).integrable_mul hq
  refine ⟨hi.add hj,?_⟩
  exact (integral_add hi hj).trans (eq_neg_iff_add_eq_zero.mp
    (integral_cirClosedFactorAdjoint_eq_flux hν hr j u f g hf hg cf cg hs hd))

end DufetelleMath.MathematicalFinance
