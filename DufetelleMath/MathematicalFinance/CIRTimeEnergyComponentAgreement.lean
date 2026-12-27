/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetAgreement
import DufetelleMath.MathematicalFinance.CIRPairedMomentExistence

/-! Agreement of the spatial energy components on different weighted bands. -/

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

local notation "ν₀" => zero_lt_one.trans hν
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate (j : ℝ) w
local notation "V[" j "," w "]" => (cirClosedEnergyGraph ν rate μ[j,w] : Type)
local notation "A[" j "," w "," d "]" => cirClosedEnergyGraph_component ν rate μ[j,w] d
local notation "G[" j "," w "]" => timeContinuousImageGraph hT A[j,w,0]

section Centers

variable (heavy : Bool) [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

/-- The state and both gradients of a compatible energy family agree almost
everywhere in time and space under a change of price center. -/
theorem cirUniformTimeEnergyFamily_component_changeCenter
    (g : cirUniformTimeEnergyFamily ν₀ hr hT heavy) (i j : ℤ) (d : Fin 3) :
    ∀ᵐ t ∂τ, A[i,heavy,d] ((g.val i).val.2 t) =ᵐ[μ[i,heavy]] A[j,heavy,d] ((g.val j).val.2 t) := by
  let L := cirClosedEnergyGraph_changeCenter ν₀ hr (j : ℝ) (i : ℝ) heavy
  have hc : cirTimeEnergy_changeCenter ν₀ hr hT heavy j i (g.val j) = g.val i :=
    sub_eq_zero.mp (Set.mem_iInter₂.mp (Set.mem_iInter₂.mp g.prop _ ⟨j,rfl⟩) _ ⟨i,rfl⟩)
  have he : (g.val i).val.2 = L.compLpL 2 τ (g.val j).val.2 :=
    congrArg (fun z : G[i,heavy] => z.val.2) hc.symm
  refine (L.coeFn_compLpL (g.val j).val.2).mono fun t ht => ?_
  have h : (g.val i).val.2 t = L ((g.val j).val.2 t) :=
    (congrArg (fun f : Lp V[i,heavy] 2 τ => f t) he).trans ht
  exact (congrArg (fun v => ⇑(A[i,heavy,d] v)) h).eventuallyEq.trans
    (cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr (j : ℝ) (i : ℝ) heavy d _)

end Centers

variable [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

/-- Restriction to the light measure preserves each of the three spatial
integrands of the heavy energy graph. -/
theorem cirTimeEnergy_component_restrictHeavy (i : ℤ)
    (u : G[i,false]) (v : G[i,true]) (hu : u = cirTimeEnergy_restrictHeavy hν hr (i : ℝ) hT v)
    (d : Fin 3) : ∀ᵐ t ∂τ, A[i,false,d] (u.val.2 t) =ᵐ[μ[i,false]] A[i,true,d] (v.val.2 t) := by
  have hμ : μ[i,false] ≤ (1 : ℝ≥0∞) • μ[i,true] := by
    rw [cirLightEnergyMeasure_eq_prod,one_smul]
    exact cirLightMeasure_le hν hr (i : ℝ) true
  let L := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ
  have he : u.val.2 = L.compLpL 2 τ v.val.2 :=
    (congrArg (fun z : G[i,false] => z.val.2) hu).trans
      (cirTimeEnergy_restrictHeavy_state hν hr (i : ℝ) hT v)
  refine (L.coeFn_compLpL v.val.2).mono fun t ht => ?_
  have h : u.val.2 t = L (v.val.2 t) :=
    (congrArg (fun f : Lp V[i,false] 2 τ => f t) he).trans ht
  exact (congrArg (fun w => ⇑(A[i,false,d] w)) h).eventuallyEq.trans
    (cirClosedEnergyGraph_restrictMeasure_component_ae ν rate ENNReal.one_ne_top hμ d _)

end DufetelleMath.MathematicalFinance
