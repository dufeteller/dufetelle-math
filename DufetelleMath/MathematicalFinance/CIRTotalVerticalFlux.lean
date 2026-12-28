/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedVerticalJet
import DufetelleMath.MathematicalFinance.CIRVerticalReferenceCurrent
import DufetelleMath.MathematicalFinance.CIRPivotJetOperations

/-! The vertical source on the total physical density and every weak price coordinate. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "," w "]" => cirEnergyMeasure ν rate (i : ℝ) w
local notation "H[" i "," w "]" => (Lp ℝ 2 μ[i,w] : Type)
local notation "A[" i "," w "," d "]" => cirClosedEnergyGraph_component ν rate μ[i,w] d
local notation "Field" => (ℝ → ℝ × ℝ → ℝ → ℝ → ℝ)
local notation "Profile" => (Θ → ℝ → ℝ)
local notation "Data[" w "]" => (∀ i : ℤ, ℕ → Lp H[i,w] 2 τ)
local notation "X[" n "]" => cirPairedEnergyJet hν hr hT n
local notation "Y[" n "]" => cirPairedFluxJet (T := T) hν hr n
local notation "Z[" w "," n "," j "," k "," u "]" => (cirEnergyJetCoord hν hr hT w n k j u).val.2
local notation "N[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u
local notation "M[" ξ "," e "," b "]" => cirVerticalCurrentValue ν rate hT ξ e b
local notation "R[" w "," n "]" => RealizesCIRFluxPair (T := T) hν hr w n
local notation "J[" w "," n "]" => IsCIRVerticalJet hν hr hT w n

local notation "K[" ξ "," ε "]" => cirFactorCurrentBound ν rate ξ ε
local notation "C[" w "]" => (∀ i : ℤ, Lp H[i,w] 2 τ)

section Values

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

private theorem totalField_values {μ : Measure (ℝ × ℝ)} (v f : Lp (Lp ℝ 2 μ) 2 τ)
    (u w : ℝ → ℝ × ℝ → ℝ) (a : Field) (d : ℕ)
    (ha : ∀ t z x y r, a t z (r+x) y = r*a t z 1 0 + a t z x y)
    (hv : ∀ᵐ t ∂τ, v t =ᵐ[μ] fun z => a t z 1 0)
    (hf : ∀ᵐ t ∂τ, f t =ᵐ[μ] fun z => a t z (u t z) (w t z)) :
    ∀ᵐ t ∂τ, ((if d = 0 then v else 0)+f) t =ᵐ[μ] fun z =>
      a t z ((if d = 0 then 1 else 0) + u t z) (w t z) := by
  by_cases hd : d = 0
  · rw [ite_eq_left hd]
    filter_upwards [Lp.coeFn_add v f,hv,hf] with t ht he hg
    rw [ht,Pi.add_apply]
    filter_upwards [Lp.coeFn_add (v t) (f t),he,hg] with z hz hv' hf'
    rw [hz,Pi.add_apply,hv',hf',ha,ite_eq_left hd,one_mul]
  · rw [ite_eq_right hd,zero_add]
    refine hf.mono fun t ht => ht.mono fun z hz => ?_
    simpa only [ite_eq_right hd,zero_add] using hz

private theorem current_values (ξ : ℝ) (e b : Profile) (t : ℝ) (z : ℝ × ℝ) (x y r : ℝ) :
    M[ξ,e,b] t z (r+x) y = r*M[ξ,e,b] t z 1 0 + M[ξ,e,b] t z x y := by
  unfold cirVerticalCurrentValue
  dsimp only
  ring

variable (heavy : Bool) [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

/-- The order-zero input is the full density. Positive orders differentiate
only the fluctuation. The vertical derivative of the reference is zero. -/
def IsCIRTotalVerticalJet (n : ℕ) (u : cirWeakEnergyJet hν hr hT heavy n)
    (f : Data[heavy]) (a : Field) : Prop :=
  ∀ (i : ℤ) (k : Fin (n+1)), ∀ᵐ t ∂τ, f i k.val t =ᵐ[μ[i,heavy]] fun z =>
    a t z ((if k.val = 0 then 1 else 0) + A[i,heavy,0] (Z[heavy,n,i,k,u] t) z)
      (A[i,heavy,2] (Z[heavy,n,i,k,u] t) z)

private theorem totalField_jet (n : ℕ) (u : cirWeakEnergyJet hν hr hT heavy n)
    (v : C[heavy]) (f : Data[heavy]) (ξ : ℝ) (e b : Profile)
    (hv : ∀ i : ℤ, ∀ᵐ t ∂τ, v i t =ᵐ[μ[i,heavy]] fun z => M[ξ,e,b] t z 1 0)
    (hf : J[heavy,n] u f M[ξ,e,b]) :
    IsCIRTotalVerticalJet hν hr hT heavy n u (cirConstantPricePivotJet heavy v + f) M[ξ,e,b] :=
  fun i k => totalField_values (v i) (f i k.val)
    (fun t => A[i,heavy,0] (Z[heavy,n,i,k,u] t)) (fun t => A[i,heavy,2] (Z[heavy,n,i,k,u] t))
    M[ξ,e,b] k.val (current_values hT ξ e b) (hv i) (hf i k)

end Values

/-- The factor-marginal masses are fixed by the reference parameters. -/
noncomputable def cirFactorReferenceSize (ν rate : ℝ) : ℝ :=
  max (Real.sqrt ((cirEnergyMeasure ν rate 0 false).real univ))
    (Real.sqrt ((cirEnergyMeasure ν rate 0 true).real univ))

local notation "S₀" => cirFactorReferenceSize ν rate

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)] in
private theorem currentBound_add {B K x y t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) :
    max (0+(K*(t*x)+K*B)) (0+(K*(t*y)+K*B)) ≤ K*(t*max x y+B) := by
  rw [zero_add,zero_add,mul_add]
  exact max_le
    (budget (le_max_left x y))
    (budget (le_max_right x y))
  where
    budget {z : ℝ} (hz : z ≤ max x y) :
        K*(t*z)+K*B ≤ K*(t*max x y)+K*B :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz ht) hK) le_rfl

local notation "I[" w "," n "]" => IsCIRTotalVerticalJet hν hr hT w n

/-- Exact full vertical source on the two-weight domain. The horizontal
component vanishes at every order and the physical representatives on both
weights use the same normalized current. -/
def HasCIRTotalVerticalFlux (n : ℕ) (u : X[n]) (a : Field) (B : ℝ) : Prop :=
  ∃ (U : Y[n]) (f : Data[false]) (g : Data[true]), cirPairedFluxJetNorm hν hr n U ≤ B ∧
    R[false,n+1] U.val.1 0 f ∧ R[true,n] U.val.2 0 g ∧
    I[false,n+1] u.val.1 f a ∧ I[true,n] u.val.2 g a

/-- The extra normalized flux of Corollary 19.2, with its precise small-time
cost and a constant independent of price localization and derivative order. -/
theorem exists_cirTotalVerticalFlux (n : ℕ) (u : X[n]) (ξ : ℝ) {e b : Profile} {ε : ℝ}
    (he : IsCIRFactorCoefficient e ε) (hb : IsCIRFactorCoefficient b ε)
    (hd : ∀ t y, 0 < y → ‖y*deriv (e t) y‖ ≤ ε)
    (hc : ∀ y, 0 < y → Continuous (fun t => y*deriv (e t) y)) :
    HasCIRTotalVerticalFlux hν hr hT n u M[ξ,e,b] (K[ξ,ε]*(Real.sqrt T*S₀+N[n,u])) := by
  have v₀ (i : ℤ) := exists_cirVerticalReferenceCurrent hν hr (i : ℝ) false hT ξ he hb hd hc
  have v₁ (i : ℤ) := exists_cirVerticalReferenceCurrent hν hr (i : ℝ) true hT ξ he hb hd hc
  let f₀ (i : ℤ) := (v₀ i).choose
  let f₁ (i : ℤ) := (v₁ i).choose
  have h := IsCIRTwoWeightPivotJet.of_constant_price hν hr n f₀ f₁
    (fun t z => M[ξ,e,b] t z 1 0)
    (fun i => (v₀ i).choose_spec.1) (fun i => (v₁ i).choose_spec.1)
    (fun i => (v₀ i).choose_spec.2.1) (fun i => (v₁ i).choose_spec.2.1)
    (fun i => (v₀ i).choose_spec.2.2) (fun i => (v₁ i).choose_spec.2.2)
  have p := exists_cirTwoWeightVerticalJet hν hr hT n u ξ he hb hd hc
  let g₀ := p.choose
  let g₁ := p.choose_spec.choose
  have hg := p.choose_spec.choose_spec
  have hp := exists_cirPairedFluxJet_of_pivots hν hr n
    (IsCIRTwoWeightPivotJet.zero hν hr («τ» := τ) n)
    (IsCIRTwoWeightPivotJet.add hν hr h hg.1)
  have hk := cirFactorCurrentBound_nonneg hν hr ξ he.nonneg
  exact ⟨hp.choose,cirConstantPricePivotJet false f₀ + g₀,cirConstantPricePivotJet true f₁ + g₁,
    hp.choose_spec.1.trans (currentBound_add hk (Real.sqrt_nonneg T)),hp.choose_spec.2.1,
    hp.choose_spec.2.2,
    totalField_jet hν hr hT false (n+1) u.val.1 f₀ g₀ ξ e b
      (fun i => (v₀ i).choose_spec.2.1) hg.2.1,
    totalField_jet hν hr hT true n u.val.2 f₁ g₁ ξ e b
      (fun i => (v₁ i).choose_spec.2.1) hg.2.2⟩

end DufetelleMath.MathematicalFinance
