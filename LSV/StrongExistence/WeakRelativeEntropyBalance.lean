/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.RelativeFibreBalance

/-! Pairing the full entropy sources with the original calibrated currents
uses square-root weighted scores, which are defined at zeros of the density. -/

open MeasureTheory Set

noncomputable section

namespace LSV

/-- The two divergence currents expressed through the fields of (15.34)
and the two source fields of (15.35). The input (r) is the square root of
the density and `rx, ry` are its two weak spatial derivatives. -/
theorem conditional_entropy_currents_weighted
    (r rx ry σ η ρ a w S ax L n mLog k b ηy : ℝ)
    (hσ : σ^2=a*w) (hw : w≠0) (hη : η≠0) :
    let c := S+ax+1
    let m := mLog-n
    let U := σ*(2*rx-(S+m)*r)
    let V := 2*η*ry
    let F := r*(-k-σ*(L-n)/2+σ*c*(w⁻¹-1)/2)
    let G := r*(b/η-ηy)
    let J := σ*(U/2+ρ*V-F)+r*a*c/2
    let K := η*(V/2-G)
    r*J = σ^2*(2*r*rx)/2+σ^2*(ax+L+1-mLog)*r^2/2+
      ρ*η*σ*(2*r*ry)+σ*k*r^2 ∧
    r*K = η^2*(2*r*ry)/2+(η*ηy-b)*r^2 := by
  intro c m U V F G J K
  constructor
  · have ha : a = σ^2/w := (eq_div_iff hw).2 hσ.symm
    dsimp only [J,F,U,V,m,c]
    rw [ha]
    field_simp
    ring
  · dsimp only [K,G,V]
    field_simp
    ring

/-- Subtracting the classical logarithmic test leaves the relative
current pairing and two scalar-marginal contributions. The relative
gradients H and G are multiplied by the square root of the weak density. -/
theorem relative_entropy_weighted_pairing
    (r σ η ρ a c m U V F Z fx gy j₂ k₂ : ℝ) (hσ : σ≠0) (hη : η≠0) :
    let J := σ*(U/2+ρ*V-F)+r*a*c/2
    let K := η*(V/2-Z)
    let H := U/σ+m*r-r*fx
    let G := V/η-r*gy
    (-(U^2+2*ρ*U*V+V^2)/2+U*F+V*Z+
      r*(J*fx+K*gy)+r*(H*j₂+G*k₂) =
      -(J-r*j₂)*H-(K-r*k₂)*G+m*r*J+a*c*r*(U/σ)/2) := by
  intro J K H G
  dsimp only [J,K,H,G]
  field_simp
  ring

/-- The two additional terms above cancel on each factor fibre. The
first moment follows from the calibrated price current and the second from
the weak derivative of the common marginal. -/
theorem relative_entropy_scalar_correction_zero {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (a c m q : ℝ) (r J U σ : Y → ℝ)
    (iJ : Integrable (fun y => r y*J y) ν)
    (iU : Integrable (fun y => r y*(U y/σ y)) ν)
    (hJ : (∫ y, r y*J y ∂ν)=a*c*q/2)
    (hU : (∫ y, r y*(U y/σ y) ∂ν)= -(m*q)) :
    (∫ y, m*(r y*J y)+(a*c/2)*(r y*(U y/σ y)) ∂ν)=0 := by
  rw [integral_add (iJ.const_mul _) (iU.const_mul _),integral_const_mul,
    integral_const_mul,hJ,hU]
  ring

/-- A relative score recovered from its square-root weighted version. The
weighted score vanishes on the zero set because the weak gradient of the
square root vanishes there. -/
theorem sqrt_weighted_relative_score {p G f : ℝ} (hp : 0 ≤ p)
    (hG : p=0 → G=0) :
    let H := 2*G-Real.sqrt p*f
    let h := H/Real.sqrt p
    Real.sqrt p*h=H ∧ p*h=2*Real.sqrt p*G-p*f ∧ p*h^2=H^2 := by
  intro H h
  have hh : Real.sqrt p*h=H := by
    rcases eq_or_lt_of_le hp with rfl | hpos
    · simp [H,h,hG rfl]
    · dsimp only [h]
      field_simp [(Real.sqrt_pos.2 hpos).ne']
  have hs := Real.sq_sqrt hp
  refine ⟨hh,?_,?_⟩
  · calc
      p*h = Real.sqrt p*H := by
        rw [← hh]
        linear_combination -h*hs
      _ = _ := by dsimp [H]; linear_combination -f*hs
  · calc
      p*h^2 = (Real.sqrt p*h)^2 := by rw [mul_pow,hs]
      _ = H^2 := by rw [hh]

end LSV
