/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalRelativeCurrentIdentity

/-! The exact relative entropy balance on each factor fibre. -/

open MeasureTheory Set

noncomputable section

namespace LSV

/-- Centering the price score leaves one term with zero conditional
mean, which is tracked explicitly before integration over the fibre. -/
theorem relative_fibre_balance_pointwise (A C η h g c e δ δr L₂ J : ℝ) :
    -(A*(h-(c+e))/2 + A*δ*L₂/2 + C*g+δr*J)*h-η^2*g^2/2 =
      -(A*(h-c)^2+2*C*(h-c)*g+η^2*g^2)/2+
        A*e*c/2 + A*(e-c)*(h-c)/2 - A*δ*h*L₂/2-C*c*g-δr*h*J := by
  ring

/-- The factor-fibre calculation uses integrability of the weighted
scores. It also applies when the first density has zeros. -/
theorem relative_fibre_balance_integrable {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (a q e δ δr : ℝ) (π κ A C η h g L₂ J : Y → ℝ)
    (iκ : Integrable κ ν)
    (ih : Integrable (fun y => κ y*h y) ν)
    (iQ : Integrable (fun y => q*π y*(A y*(h y-(∫ z, κ z*h z ∂ν))^2+
      2*C y*(h y-(∫ z, κ z*h z ∂ν))*g y+(η y)^2*(g y)^2)) ν)
    (iL : Integrable (fun y => κ y*h y*L₂ y) ν)
    (iC : Integrable (fun y => π y*C y*g y) ν)
    (iJ : Integrable (fun y => π y*h y*J y) ν)
    (hκ : (∫ y, κ y ∂ν)=1)
    (hweight : ∀ᵐ y ∂ν, q*π y*A y=a*q*κ y) :
    let c := ∫ y, κ y*h y ∂ν
    (∫ y, q*π y*(-(A y*(h y-(c+e))/2 + A y*δ*L₂ y/2 +
      C y*g y+δr*J y)*h y-(η y)^2*(g y)^2/2) ∂ν) =
      -(∫ y, q*π y*(A y*(h y-c)^2+2*C y*(h y-c)*g y+(η y)^2*(g y)^2) ∂ν)/2+
        a*q*e*c/2-
        a*q*δ/2*(∫ y, κ y*h y*L₂ y ∂ν)-
        q*c*(∫ y, π y*C y*g y ∂ν)-
        q*δr*(∫ y, π y*h y*J y ∂ν) := by
  intro c
  let Q := fun y => q*π y*(A y*(h y-c)^2+2*C y*(h y-c)*g y+(η y)^2*(g y)^2)
  let R₁ := fun y => (a*q*e*c/2)*κ y
  let Z := fun y => (a*q*(e-c)/2)*(κ y*(h y-c))
  let R₂ := fun y => (a*q*δ/2)*(κ y*h y*L₂ y)
  let R₃ := fun y => (q*c)*(π y*C y*g y)
  let R₄ := fun y => (q*δr)*(π y*h y*J y)
  have ikc : Integrable (fun y => κ y*(h y-c)) ν := by
    convert ih.sub (iκ.mul_const c) using 1
    funext y
    simp only [Pi.sub_apply,mul_sub]
  have hcenter : (∫ y, κ y*(h y-c) ∂ν)=0 := by
    simp_rw [mul_sub]
    rw [integral_sub ih (iκ.mul_const c),integral_mul_const,hκ,one_mul]
    exact sub_self c
  have hZ : (∫ y, Z y ∂ν)=0 := by
    dsimp only [Z]
    rw [integral_const_mul,hcenter,mul_zero]
  have h₁ : (∫ y, R₁ y ∂ν)=a*q*e*c/2 := by
    dsimp only [R₁]
    rw [integral_const_mul,hκ,mul_one]
  calc
    _ = ∫ y, -Q y/2+R₁ y+Z y-R₂ y-R₃ y-R₄ y ∂ν := by
      apply integral_congr_ae
      filter_upwards [hweight] with y hw
      change q*π y*(-(A y*(h y-(c+e))/2 + A y*δ*L₂ y/2 +
        C y*g y+δr*J y)*h y-(η y)^2*(g y)^2/2) = -Q y/2+R₁ y+Z y-R₂ y-R₃ y-R₄ y
      rw [relative_fibre_balance_pointwise]
      dsimp only [Q,R₁,Z,R₂,R₃,R₄]
      linear_combination (e*c/2+(e-c)*(h y-c)/2-δ*h y*L₂ y/2)*hw
    _ = _ := by
      have i₀ : Integrable (fun y => -Q y/2) ν := iQ.neg.div_const _
      have i₁ : Integrable R₁ ν := iκ.const_mul _
      have iz : Integrable Z ν := ikc.const_mul _
      have i₂ : Integrable R₂ ν := iL.const_mul _
      have i₃ : Integrable R₃ ν := iC.const_mul _
      have i₄ : Integrable R₄ ν := iJ.const_mul _
      have ha : Integrable (fun y => -Q y/2+R₁ y) ν := i₀.add i₁
      have hb : Integrable (fun y => -Q y/2+R₁ y+Z y) ν := ha.add iz
      have hc : Integrable (fun y => -Q y/2+R₁ y+Z y-R₂ y) ν := hb.sub i₂
      have hd : Integrable (fun y => -Q y/2+R₁ y+Z y-R₂ y-R₃ y) ν := hc.sub i₃
      rw [integral_sub hd i₄,integral_sub hc i₃,integral_sub hb i₂,integral_add ha iz,
        integral_add i₀ i₁,hZ,h₁,integral_div,integral_neg]
      dsimp only [R₂,R₃,R₄,Q]
      rw [integral_const_mul,integral_const_mul,integral_const_mul,add_zero]

/-- Integration of the relative current identity with its four
remainders. The two energy fields retain the correlation term. -/
theorem relative_fibre_balance (L a q e δ δr : ℝ)
    (π κ A C η h g L₂ J : ℝ → ℝ)
    (cπ : Continuous π) (cκ : Continuous κ) (cA : Continuous A) (cC : Continuous C)
    (cη : Continuous η) (ch : Continuous h) (cg : Continuous g) (cL : Continuous L₂)
    (cJ : Continuous J)
    (hκ : (∫ y in Icc 0 L, κ y)=1)
    (hweight : ∀ y, q*π y*A y=a*q*κ y) :
    let c := ∫ y in Icc 0 L, κ y*h y
    (∫ y in Icc 0 L, q*π y*(-(A y*(h y-(c+e))/2 + A y*δ*L₂ y/2 +
      C y*g y+δr*J y)*h y-(η y)^2*(g y)^2/2)) =
      -(∫ y in Icc 0 L, q*π y*(A y*(h y-c)^2+2*C y*(h y-c)*g y+(η y)^2*(g y)^2))/2+
        a*q*e*c/2-
        a*q*δ/2*(∫ y in Icc 0 L, κ y*h y*L₂ y)-
        q*c*(∫ y in Icc 0 L, π y*C y*g y)-
        q*δr*(∫ y in Icc 0 L, π y*h y*J y) := by
  intro c
  have hQ : Continuous (fun y => q*π y*(A y*(h y-c)^2+
      2*C y*(h y-c)*g y+(η y)^2*(g y)^2)) := by fun_prop
  exact relative_fibre_balance_integrable a q e δ δr π κ A C η h g L₂ J
    cκ.integrableOn_Icc (cκ.mul ch).integrableOn_Icc hQ.integrableOn_Icc
    ((cκ.mul ch).mul cL).integrableOn_Icc ((cπ.mul cC).mul cg).integrableOn_Icc
    ((cπ.mul ch).mul cJ).integrableOn_Icc hκ (ae_of_all _ hweight)

end LSV
