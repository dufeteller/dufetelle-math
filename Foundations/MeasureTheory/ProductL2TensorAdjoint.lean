/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ProductL2Mean

/-! Fibre integration is the Hilbert adjoint of the corresponding tensor lift. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- Pairing with a tensor-lifted test is exactly pairing the scalar test
with the fibre mean against the same factor profile. -/
theorem inner_productL2TensorRight_eq_factorPairing
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] {γ : Measure Y} [SFinite γ]
    {ψ : Y → ℝ} (hψ : MemLp ψ 2 γ)
    (F : Lp ℝ 2 (μ.prod γ)) (v : Lp ℝ 2 μ) :
    inner ℝ F (productL2TensorRight μ hψ v) = inner ℝ (productL2FactorPairing μ hψ F) v := by
  let V := productL2TensorRight μ hψ v
  let M := productL2FactorPairing μ hψ F
  let G (z : X × Y) := F z*(v z.1*ψ z.2)
  have he : (fun z => F z*V z) =ᵐ[μ.prod γ] G :=
    (productL2TensorRight_ae μ hψ v).mono fun z hz => by
      change F z*V z = G z
      rw [show V z = _ from hz]
  have hI : Integrable G (μ.prod γ) :=
    ((Lp.memLp F).integrable_mul (Lp.memLp V)).congr he
  rw [L2.inner_def,L2.inner_def]
  simp only [Real.inner_apply]
  calc
    _ = ∫ z, G z ∂μ.prod γ := integral_congr_ae he
    _ = ∫ x, ∫ y, G (x,y) ∂γ ∂μ := integral_prod G hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [productL2FactorPairing_ae μ hψ F] with x hx
      change M x = _ at hx
      change (∫ y, G (x,y) ∂γ) = M x*v x
      rw [hx,← integral_mul_const]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by dsimp only [G]; ring

end DufetelleMath.MeasureTheory
