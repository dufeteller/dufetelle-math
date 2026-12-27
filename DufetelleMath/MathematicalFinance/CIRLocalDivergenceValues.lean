/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalDivergencePair
import DufetelleMath.MathematicalFinance.CIRSourceCoefficients

/-! Values of the two channels at physical coefficients. -/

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

private theorem priceAlgebra {m : ℝ} (hm : 0 < m) (b x : ℝ) :
    b*m*x/Real.sqrt m = b*Real.sqrt m*x := by
  apply (div_eq_iff (Real.sqrt_pos.mpr hm).ne').mpr
  rw [show b*Real.sqrt m*x*Real.sqrt m = b*(Real.sqrt m)^2*x by ring,Real.sq_sqrt hm.le]

/-- Joint representatives of the price and covariance channels. -/
theorem cirLocalDivergencePair_ae (a b c d : B) (u : V) :
    ∀ᵐ z ∂μ,
      (J a b c d u).1 z = a z/2 * S[1] u z + b z * Real.sqrt (rate*z.2/ν) * S[0] u z ∧
      (J a b c d u).2 z = c z / Real.sqrt (rate/ν) * S[1] u z +
        d z * Real.sqrt z.2 * S[0] u z := by
  filter_upwards [cirLocalHorizontalFlux_ae hν hr j false a b 0 u,
    cirMixedVerticalFlux_ae hν hr j c d u,Lp.coeFn_zero ℝ ⊤ μ,
    cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false] with z hf hg hz hy
  refine ⟨hf.trans ?_,hg⟩
  change (0 : B) z = 0 at hz
  rw [hz,zero_div,zero_mul,add_zero,zero_mul,add_zero,
    priceAlgebra (div_pos (mul_pos hr hy) (zero_lt_one.trans hν))]

/-- The factor-square-root observation of a first-order scalar multiplier
acting on a state with value u and horizontal energy coordinate v. -/
noncomputable def cirFibreCurrentValue (ν rate b d w w' y u v : ℝ) : ℝ :=
  b * (w * (Real.sqrt (ν/rate) * v) + w' * (Real.sqrt y * u)) + d * (w * (Real.sqrt y * u))

private theorem sqrtRatio (ν rate : ℝ) :
    Real.sqrt (ν/rate) = (Real.sqrt (rate/ν))⁻¹ := by
  rw [← Real.sqrt_inv,inv_div]

private theorem sqrtMass (hν : 0 < ν) (hr : 0 < rate) (y : ℝ) :
    Real.sqrt (rate*y/ν) = Real.sqrt (rate/ν)*Real.sqrt y := by
  rw [show rate*y/ν = rate/ν*y by ring,Real.sqrt_mul (div_nonneg hr.le hν.le)]

local notation "A[" a "]" => cirNormalizedPriceFactor ν rate a

include hν hr in
private theorem priceCurrentValue (a q w w' y u v : ℝ) :
    a*w/2*v + (a/2*(1+q)*w + a/2*w')*Real.sqrt (rate*y/ν)*u =
      cirFibreCurrentValue ν rate A[a] (A[a]*(1+q)) w w' y u v := by
  have hn := zero_lt_one.trans hν
  have hd := (Real.sqrt_pos.mpr (div_pos hr hn)).ne'
  unfold cirFibreCurrentValue cirNormalizedPriceFactor
  rw [sqrtMass hn hr,sqrtRatio ν rate]
  field_simp [hd]
  ring

private theorem mixedCurrentValue (c d w w' y u v : ℝ) :
    c*w/Real.sqrt (rate/ν)*v + (c*w'+d*w)*Real.sqrt y*u =
      cirFibreCurrentValue ν rate c d w w' y u v := by
  unfold cirFibreCurrentValue
  rw [sqrtRatio ν rate]
  ring

local notation "P" => (ℝ → ℝ)
local notation "Φ" => cirFibreCurrentValue ν rate

/-- Price and covariance values for the product of a scalar pair with a state. -/
def IsCIRProductCurrent (a : ℝ) (q c d w w' p p' : P) (u : V) (f : H × H) : Prop :=
  ∀ᵐ z ∂μ, f.1 z = Φ A[a] (A[a]*(1+q z.1)) (w z.1) (w' z.1) z.2 (S[0] u z) (S[1] u z) ∧
    f.2 z = Φ (c z.1) (d z.1) (p z.1) (p' z.1) z.2 (S[0] u z) (S[1] u z)

/-- The same channels applied to the unit state. -/
def IsCIRPureCurrent (a : ℝ) (q c d w w' p p' : P) (f : H × H) : Prop :=
  ∀ᵐ z ∂μ, f.1 z = (A[a]*w' z.1 + A[a]*(1+q z.1)*w z.1) * Real.sqrt z.2 ∧
    f.2 z = (c z.1*p' z.1 + d z.1*p z.1) * Real.sqrt z.2

/-- The coefficient classes of an increment pair expressed in the two
scalar profiles and their first price derivatives. -/
def IsCIRCurrentIncrement (a : ℝ) (q c d w w' p p' : P) (b e k l : B) : Prop :=
  ∀ᵐ z ∂μ, b z = a*w z.1 ∧ e z = a/2*(1+q z.1)*w z.1 + a/2*w' z.1 ∧
    k z = c z.1*p z.1 ∧ l z = c z.1*p' z.1 + d z.1*p z.1

variable {a : ℝ} {q c d w w' p p' : P}
    {b e k l : Lp ℝ ⊤ (cirEnergyMeasure ν rate j false)}
    {u U : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)}
    {f g : Lp ℝ 2 (cirEnergyMeasure ν rate j false) × Lp ℝ 2 (cirEnergyMeasure ν rate j false)}

theorem IsCIRProductCurrent.eq_pair
    (hf : IsCIRProductCurrent (ν := ν) (rate := rate) j a q c d w w' p p' u f)
    (hi : IsCIRCurrentIncrement (ν := ν) (rate := rate) j a q c d w w' p p' b e k l) :
    f = J b e k l u := by
  have he : ∀ᵐ z ∂μ, f.1 z = (J b e k l u).1 z ∧ f.2 z = (J b e k l u).2 z := by
    filter_upwards [hf,hi,cirLocalDivergencePair_ae hν hr j b e k l u] with z h r t
    obtain ⟨hb,he,hk,hl⟩ := r
    rw [t.1,t.2,hb,he,hk,hl]
    exact ⟨h.1.trans (priceCurrentValue hν hr _ _ _ _ _ _ _).symm,
      h.2.trans (mixedCurrentValue (ν := ν) (rate := rate) _ _ _ _ _ _ _).symm⟩
  exact Prod.ext (Lp.ext (he.mono fun _ h => h.1)) (Lp.ext (he.mono fun _ h => h.2))

theorem IsCIRPureCurrent.on_one
    (hf : IsCIRPureCurrent (ν := ν) (rate := rate) j a q c d w w' p p' f)
    (hU : ∀ᵐ z ∂μ, S[0] U z = 1) (hx : S[1] U = 0) :
    IsCIRProductCurrent (ν := ν) (rate := rate) j a q c d w w' p p' U f := by
  filter_upwards [hf,hU,Lp.coeFn_zero ℝ 2 μ] with z h hz hzero
  rw [hx,hz,hzero,Pi.zero_apply,h.1,h.2]
  unfold cirFibreCurrentValue
  constructor <;> ring

private theorem currentValue_add (b d p r y u v s t : ℝ) :
    Φ b d p r y (u+s) (v+t) = Φ b d p r y u v + Φ b d p r y s t := by
  unfold cirFibreCurrentValue
  ring

theorem IsCIRProductCurrent.add
    (hf : IsCIRProductCurrent (ν := ν) (rate := rate) j a q c d w w' p p' U f)
    (hg : IsCIRProductCurrent (ν := ν) (rate := rate) j a q c d w w' p p' u g) :
    IsCIRProductCurrent (ν := ν) (rate := rate) j a q c d w w' p p' (U+u) (f+g) := by
  filter_upwards [hf,hg,Lp.coeFn_add f.1 g.1,Lp.coeFn_add f.2 g.2,
    Lp.coeFn_add (S[0] U) (S[0] u),Lp.coeFn_add (S[1] U) (S[1] u)] with z h h' hf hg h₀ h₁
  rw [Prod.fst_add,Prod.snd_add,hf,hg,map_add,map_add,h₀,h₁]
  simp only [Pi.add_apply,h.1,h.2,h'.1,h'.2,currentValue_add,and_self]

end DufetelleMath.MathematicalFinance
