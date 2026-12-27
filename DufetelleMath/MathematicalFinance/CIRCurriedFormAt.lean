/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeFormSource
import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorEquation
import DufetelleMath.MathematicalFinance.CIRBandGeneratorData

/-! Reconstruction of the perturbed generator at a single date. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {T : ℝ} {s : ℕ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "R" => (ℝ → ℝ)
local notation "U" => (Θ × ℝ → ℝ)
local notation "W[" w "," i "]" => (fun x : ℝ => (w) ((i),x))
local notation "Val[" w "," i "]" => (fun x : ℝ => 1 + (w) ((i),x))
local notation "J[" d "," i "]" => cirJointVarianceValue d i
local notation "Dx[" d "," i "]" =>
  (fun z : ℝ × ℝ => deriv (fun x => cirJointVarianceValue d i (x,z.2)) z.1)

private theorem horizontal_multiplier (b : Dir) (i : Θ) :
    cirJointMultiplier true b i = Dx[b,i] := by
  funext z
  rcases lt_or_ge 0 z.2 with hz | hz
  · exact cirJointMultiplier_derivative b i z.1 z.2 hz
  have he : (fun x => cirJointVarianceValue b i (x,z.2)) = fun _ => 0 :=
    funext fun x => b.property.2.2.2 0 i (x,z.2) hz
  rw [he,deriv_const]
  exact b.property.2.2.2 (0 : Fin (s+1)).succ i z hz

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [iF : IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Src[" L "]" => cirPhysicalFluxPairSource hν hr 0 false L 0

/-- A horizontal form with the prescribed score gives a physical current
for every state. The bounded score representative can be shared. -/
theorem IsCIRJointTimeForm.horizontalSource (a : ℝ) (q c d : R) (w p : U)
    (m : Dir × Dir) (i : Θ) (A : Y)
    (h : IsCIRJointTimeForm hν hr 0 a q c d
      Val[w,i] (deriv W[w,i]) Val[p,i] (deriv W[p,i])
      J[m.1,i] Dx[m.1,i] J[m.2,i] Dx[m.2,i] A)
    (hc : ∀ x, d x = deriv c x + c x * q x)
    (u : V) (L : B) (hL : ∀ᵐ z ∂μ, L z = cirPriceBandScore 0 z.1 - q z.1) :
    ∃ f : H × H, IsCIRHorizontalCorrection 0 a q c w p m i u f ∧ A u = Src[L] f := by
  refine (@IsCIRJointTimeForm.pairSource ν rate hν hr 0 iF a q c d
    Val[w,i] (deriv W[w,i]) Val[p,i] (deriv W[p,i])
    J[m.1,i] Dx[m.1,i] J[m.2,i] Dx[m.2,i] A h u L hL).elim fun f hf => ⟨f,?_,hf.2⟩
  unfold IsCIRHorizontalCorrection
  rw [← funext hc,deriv_const_add',deriv_const_add',horizontal_multiplier,horizontal_multiplier]
  exact hf.1

/-- Recover the common multiplier from the scalar band, including the
logarithmic spatial derivative of the moving density ratio. -/
theorem IsCIRBandTimeForm.scoreAt (a ξ : ℝ) (q c r w d p f : R) (A : Y)
    (h : IsCIRBandTimeForm hν hr ξ 0 a q c r w d p A)
    (hf : ∀ x, deriv f x = -(cirPriceBandScore 0 x - q x) * f x) :
    ∃ L : B, ∀ᵐ z ∂μ, L z = cirPriceBandScore 0 z.1 - q z.1 ∧
      deriv f z.1 = -L z * f z.1 := by
  refine h.elim fun v hv => hv.elim fun L hL => hL.elim fun r hr₀ => ?_
  refine ⟨L,hr₀.2.mono fun z hz => ⟨hz.2.2.2.1,?_⟩⟩
  rw [hz.2.2.2.1,hf]

private theorem regroup_sources {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : G →L[ℝ] F) (A P Q G₀ : E →L[ℝ] F) (x : E) (y : F) (b c d : G)
    (hp : P x = M b) (hq : Q x = M c) (hr : G₀ x = M d)
    (h : y + (A + ((P+Q)+G₀)) x = 0) : (y + M (b+c+d)) + A x = 0 := by
  rw [add_apply, add_apply,
    add_apply, hp, hq, hr] at h
  rw [map_add, map_add, add_assoc, add_comm _ (A x)]
  exact h

local notation "K[" a "]" => IsCIRJointTimeForm hν hr 0 a
local notation "b₀[" a "," ξ "]" => (ξ * Real.sqrt (a * rate / ν))

/-- The four terms reconstruct the physical equation for arbitrary signed
data. Both horizontal corrections and the vertical correction act on the
same state. -/
theorem cirFourTermGeneratorAt (hT : 0 < T) (a ξ : ℝ) (q r f g : R) (c : ℝ → ℝ → ℝ)
    (w p : Θ → R) (e : Param) (m n : Dir × Dir) (i : Θ)
    (A P Q G : Y) (u : V) (du : V →L[ℝ] ℝ)
    (hc : ContDiff ℝ 1 (c i.val)) (hw : ContDiff ℝ 1 (w i)) (hp : ContDiff ℝ 1 (p i))
    (hf : ∀ x, deriv f x = -(cirPriceBandScore 0 x - q x) * f x)
    (hg : ∀ x, g x = r x * f x)
    (hm : IsCIRJointCorrectionProfile e m n)
    (hA : IsCIRBandTimeForm hν hr ξ 0 a q (c i.val) r (w i) (deriv (w i)) (p i) A)
    (hP : K[a] q (c i.val) (fun x => deriv (c i.val) x + c i.val x * q x)
      (fun x => 1+w i x) (deriv (w i)) (fun x => 1+p i x) (deriv (p i))
      J[m.1,i] Dx[m.1,i] J[m.2,i] Dx[m.2,i] P)
    (hQ : K[a] q (fun _ => b₀[a,ξ]) (fun x => b₀[a,ξ] * q x)
      (fun x => 1+w i x) (deriv (w i)) (fun x => 1+p i x) (deriv (p i))
      J[n.1,i] Dx[n.1,i] J[n.2,i] Dx[n.2,i] Q)
    (hG : IsCIRVerticalTimeForm hν hr ξ 0 e.1 i G)
    (he : du + (A+((P+Q)+G)) u = 0) :
    IsCIRPerturbedEquationAt hν hr hT a ξ c (fun z => w z.1 z.2) (fun z => p z.1 z.2) e i f g u du := by
  refine (IsCIRBandTimeForm.scoreAt hν hr a ξ q (c i.val) r (w i) (deriv (w i))
    (p i) f A hA hf).elim fun L hL => ?_
  have hL₀ : ∀ᵐ z ∂μ, L z = cirPriceBandScore 0 z.1 - q z.1 := hL.mono fun _ hz => hz.1
  refine (IsCIRJointTimeForm.horizontalSource hν hr a q (c i.val)
    (fun x => deriv (c i.val) x + c i.val x * q x) (fun z => w z.1 z.2) (fun z => p z.1 z.2) m i P hP
    (fun _ => rfl) u L hL₀).elim fun α hα => ?_
  have hc₀ (x : ℝ) :
      b₀[a,ξ] * q x = deriv (fun _ : ℝ => b₀[a,ξ]) x + b₀[a,ξ] * q x := by
    rw [deriv_const,zero_add]
  refine (IsCIRJointTimeForm.horizontalSource hν hr a q (fun _ => b₀[a,ξ])
    (fun x => b₀[a,ξ] * q x) (fun z => w z.1 z.2) (fun z => p z.1 z.2) n i Q hQ hc₀ u L hL₀).elim fun β hβ => ?_
  refine (IsCIRVerticalTimeForm.pairSource hν hr ξ 0 hT.le hG u L).elim fun γ hγ => ?_
  refine ⟨hc,contDiff_const.add hw,contDiff_const.add hp,q,L,α+β+γ,hL,
    ⟨m,n,α,β,γ,hm,hα.1,hβ.1,hγ.1,rfl⟩,?_⟩
  exact @IsCIRBandTimeForm.generator ν rate hν hr ξ iF a q (c i.val) r (w i)
    (deriv (w i)) (p i) f g A hA hw (fun _ => rfl) hc.continuous hp.continuous
    hf hg u (du + Src[L] (α+β+γ))
    (regroup_sources Src[L] A P Q G u du α β γ hα.2 hβ.2 hγ.2 he)

end DufetelleMath.MathematicalFinance
