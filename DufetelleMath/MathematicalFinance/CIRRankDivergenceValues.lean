/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalDivergenceValues

/-! The pure flux at a moment and its half is precisely the projected rank pair. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "J" => cirLocalDivergencePair hν hr j

local notation "P" => (ℝ → ℝ)
local notation "A[" a "]" => cirNormalizedPriceFactor ν rate a

private theorem rankPriceValue {y : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (a q x v : ℝ) :
    (A[a]*v+A[a]*(1+q)*x)*Real.sqrt y =
      a/2*(Real.sqrt (rate*y/ν)*v) + a/2*(1+q)*Real.sqrt (rate*y/ν)*x := by
  unfold cirNormalizedPriceFactor
  rw [show rate*y/ν = rate/ν*y by ring,Real.sqrt_mul (div_nonneg hr.le hν.le)]
  ring

private theorem rankCovarianceValue {y : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (c d x v : ℝ) :
    (c*((1/2 : ℝ)*v) + d*((1/2 : ℝ)*x))*Real.sqrt y =
      ((1/2 : ℝ)*c)/Real.sqrt (rate/ν)*(Real.sqrt (rate*y/ν)*v) +
        ((1/2 : ℝ)*d)*Real.sqrt y*x := by
  have hd := (Real.sqrt_pos.mpr (div_pos hr hν)).ne'
  rw [show rate*y/ν = rate/ν*y by ring,Real.sqrt_mul (div_nonneg hr.le hν.le)]
  field_simp [hd]

/-- Only the value and the first price coordinate of the projected profile
are needed. The vertical derivative of the state does not occur in the pair. -/
theorem IsCIRPureCurrent.eq_rankPair (a : ℝ) (q c d w w' p p' x x' : P)
    (b e k l : B) (v : V) (f : H × H)
    (hf : IsCIRPureCurrent (ν := ν) (rate := rate) j a q c d w w' p p' f)
    (hcoeff : ∀ᵐ z ∂μ, b z = a ∧ e z = a/2*(1+q z.1) ∧ k z = c z.1 ∧ l z = (1/2 : ℝ)*d z.1)
    (hz : ∀ᵐ z ∂μ, w z.1 = x z.1 ∧ w' z.1 = x' z.1 ∧
        p z.1 = (1/2 : ℝ)*x z.1 ∧ p' z.1 = (1/2 : ℝ)*x' z.1)
    (hv : S[0] v =ᵐ[μ] fun z => x z.1)
    (hv' : S[1] v =ᵐ[μ] fun z => Real.sqrt (rate*z.2/ν)*x' z.1) :
    f = J b e ((1/2 : ℝ) • k) l v := by
  let g := J b e ((1/2 : ℝ) • k) l v
  have he : ∀ᵐ z ∂μ, f.1 z = g.1 z ∧ f.2 z = g.2 z := by
    filter_upwards [hf,hcoeff,hz,hv,hv',Lp.coeFn_smul (1/2 : ℝ) k,
      cirLocalDivergencePair_ae hν hr j b e ((1/2 : ℝ) • k) l v]
      with z h r t hu hu' hs hg
    obtain ⟨hb,he,hk,hl⟩ := r
    obtain ⟨hw,hw',hp,hp'⟩ := t
    unfold g
    rw [h.1,h.2,hw,hw',hp,hp',hg.1,hg.2,hs,Pi.smul_apply,smul_eq_mul,hb,he,hk,hl,hu,hu']
    exact ⟨rankPriceValue (zero_lt_one.trans hν) hr _ _ _ _,
      rankCovarianceValue (zero_lt_one.trans hν) hr _ _ _ _⟩
  exact Prod.ext (Lp.ext (he.mono fun _ h => h.1)) (Lp.ext (he.mono fun _ h => h.2))

end DufetelleMath.MathematicalFinance
