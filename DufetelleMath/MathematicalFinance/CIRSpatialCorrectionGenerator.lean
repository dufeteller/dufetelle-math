/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointCurrentGenerator
import DufetelleMath.MathematicalFinance.CIRPerturbedSpatialGenerator

/-! The three contributions of the perturbation on a single light graph. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {s : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "X" => (Z → ℝ)
local notation "P" => (ℝ → ℝ)
local notation "U" => (Θ × ℝ)
local notation "D" => (cirJointVarianceDirections T s : Type)
local notation "Param" => (cirFactorDirections T × D × D)
local notation "V" => cirJointVarianceValue
local notation "dx" => cirPricePartial
local notation "dy" => cirFactorPartial
variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "G" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "W[" w "," t "]" => (fun x : ℝ => 1+(w) ((t),x))
local notation "M[" d "," t "]" => cirJointMultiplier true d t
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr j false l 0

/-- Current contributed by one diagonal pair. The scalar factors are the
full relative variance and its positive root. -/
def IsCIRHorizontalCorrection (a : ℝ) (q c : P) (w p : U → ℝ) (d : D × D) (t : Θ)
    (u : G) (f : H × H) : Prop :=
  IsCIRJointCurrent (ν := ν) (rate := rate) j a q c (fun x => deriv c x + c x * q x)
    W[w,t] (deriv W[w,t]) W[p,t] (deriv W[p,t])
    (V d.1 t) M[d.1,t] (V d.2 t) M[d.2,t] u f

/-- All three components act on the total state, including its initial trace. -/
def HasCIRSpatialCorrection (hT : 0 ≤ T) (a ξ : ℝ) (q : P) (c : ℝ → ℝ → ℝ)
    (w p : U → ℝ) (d : Param) (t : Θ) (u : G) (f : H × H) : Prop :=
  ∃ (m n : D × D) (α β γ : H × H),
    IsCIRJointCorrectionProfile d m n ∧
    IsCIRHorizontalCorrection j a q (c t.val) w p m t u α ∧
    IsCIRHorizontalCorrection j a q (fun _ => ξ*Real.sqrt (a*rate/ν)) w p n t u β ∧
    (γ.1 = 0 ∧ γ.2 =ᵐ[μ] fun z => cirVerticalCurrentValue ν rate hT ξ
      (cirFactorDirectionE d.1) (cirFactorDirectionB d.1) t.val z (S[0] u z) (S[2] u z)) ∧
    f = α + β + γ

theorem IsCIRHorizontalCorrection.generator (a : ℝ) (q c : P) (w p : U → ℝ) (d : D × D) (t : Θ)
    (u v : G) (L : B) (f : H × H) {F : P} {φ : X}
    (hc : ContDiff ℝ 1 c) (hw : ContDiff ℝ 1 W[w,t]) (hp : ContDiff ℝ 1 W[p,t])
    (hF : ContDiff ℝ ∞ F) (hφ : IsCIRGeneratorTest φ)
    (hL : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1 ∧ deriv F z.1 = -L z * F z.1)
    (hv : IsCIRGeneratorProbe j F φ v)
    (hf : IsCIRHorizontalCorrection j a q c w p d t u f) :
    let A := fun z => S[0] u z * (F z.1 *
      cirJointGeneratorIncrement ν rate a c W[w,t] W[p,t] (V d.1 t) (V d.2 t) φ z)
    Integrable A μ ∧ R[L] f v = -(∫ z, A z ∂μ) :=
  cirJointCurrent_generator hν hr j a q c _ W[w,t] W[p,t] F _ _ _ _ φ L u v f
    hc hw hp (fun _ => rfl) hF hφ hL hv (cirJointMultiplier_priceFibre d.1 t)
      (cirJointMultiplier_priceFibre d.2 t) hf

/-- Addition of the three increments retains absolute integrability. -/
private theorem correction_integral {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω}
    {a b d e g : Ω → ℝ} {x y z : ℝ}
    (h : ∀ i, a i + (b i + d i + e i) = g i) (ha : Integrable a m)
    (hb : Integrable b m ∧ x = -(∫ i, b i ∂m))
    (hd : Integrable d m ∧ y = -(∫ i, d i ∂m))
    (he : Integrable e m ∧ z = -(∫ i, e i ∂m)) :
    Integrable g m ∧ (∫ i, g i ∂m) = (∫ i, a i ∂m) - (x+y+z) := by
  have hi : Integrable (fun i => b i + d i) m := hb.1.add hd.1
  have hj : Integrable (fun i => (b i + d i) + e i) m := hi.add he.1
  have eq : g = fun i => a i + ((b i + d i) + e i) := (funext h).symm
  rw [eq]
  refine ⟨ha.add hj,?_⟩
  dsimp only
  rw [integral_add ha hj,integral_add hi he.1,integral_add hb.1 hd.1,hb.2,hd.2,he.2]
  ring

theorem HasCIRSpatialCorrection.generator (hT : 0 ≤ T) (a ξ : ℝ) (q : P) (c : ℝ → ℝ → ℝ)
    (w p : U → ℝ) (d : Param) (t : Θ) (u v : G) (L : B) (f : H × H) {F : P} {φ : X}
    (hc : ContDiff ℝ 1 (c t.val)) (hw : ContDiff ℝ 1 W[w,t]) (hp : ContDiff ℝ 1 W[p,t])
    (hF : ContDiff ℝ ∞ F) (hφ : IsCIRGeneratorTest φ)
    (hL : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1 ∧ deriv F z.1 = -L z * F z.1)
    (hv : IsCIRGeneratorProbe j F φ v)
    (hf : HasCIRSpatialCorrection j hT a ξ q c w p d t u f) :
    let A := fun z => S[0] u z * (F z.1 * cirPhysicalSpatialGenerator ν rate ξ
      (fun x => a*W[w,t] x) (fun x => c t.val x*W[p,t] x) φ z)
    let G₀ := fun z => S[0] u z * (F z.1 * cirPerturbedSpatialGenerator ν rate a ξ c w p d t φ z)
    Integrable G₀ μ ∧ (∫ z, G₀ z ∂μ) = (∫ z, A z ∂μ) - R[L] f v := by
  intro A G₀
  obtain ⟨m,n,α,β,γ,h,hα,hβ,hγ,rfl⟩ := hf
  have h₁ := IsCIRHorizontalCorrection.generator hν hr j a q (c t.val) w p m t u v L α
    hc hw hp hF hφ hL hv hα
  have h₂ := IsCIRHorizontalCorrection.generator hν hr j a q (fun _ => ξ*Real.sqrt (a*rate/ν))
    w p n t u v L β contDiff_const hw hp hF hφ hL hv hβ
  have h₃ := cirVerticalCurrent_generator hν hr j hT ξ d.1 t.val u v L γ hF hφ hv hγ
  have hg := hφ.generator ν rate ξ (A := fun x => a*W[w,t] x) (C := fun x => c t.val x*W[p,t] x)
    (continuous_const.mul hw.continuous) (hc.continuous.mul hp.continuous)
  have hi : MemLp (fun z : Z => F z.1 * cirPhysicalSpatialGenerator ν rate ξ
      (fun x => a*W[w,t] x) (fun x => c t.val x*W[p,t] x) φ z) 2 μ :=
    ((hF.continuous.comp continuous_fst).mul hg.1).memLp_of_hasCompactSupport hg.2.mul_left
  have hA : Integrable A μ := (Lp.memLp (S[0] u)).integrable_mul hi
  rw [map_add,map_add,add_apply,add_apply]
  refine correction_integral ?_ hA h₁ h₂ h₃
  intro z
  dsimp only [A,G₀]
  simp only [← mul_add]
  exact congrArg (fun r => S[0] u z * (F z.1 * r)) (h.generator hT ν rate a ξ c w p t φ z)

end DufetelleMath.MathematicalFinance
