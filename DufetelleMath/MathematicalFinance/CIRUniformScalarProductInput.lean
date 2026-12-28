/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarBochnerJet
import DufetelleMath.MathematicalFinance.CIRTwoWeightFibreProduct

/-! The scalar factor space supplies all the uniform inputs to both fibre products. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
variable (z : cirScalarBochnerJetDomain hT s)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "I[" i "]" => Icc (i : ℝ) ((i : ℝ)+1)
local notation "ν[" i "]" => volume.comap (Subtype.val : I[i] → ℝ)
local notation "U" => cirScalarBochnerJet hT s z
local notation "B" => (cirScalarBandJetBudget * cirScalarTimeJetNorm (s := s) hT z)

private theorem scalarBandJet_ae_center (i j : ℤ) (d : ℕ) (hd : d ≤ s+1) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂ν[i], cirScalarBandJetValue hT s z i d t x = U j d t x := by
  have mp := measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (s := I[i]) measurableSet_Icc
  filter_upwards [cirScalarBochnerJet_ae hT s z i j] with t ht
  filter_upwards [mp.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae (ht d hd))] with x hx
  exact (cirScalarBandJetValue_eq_bochner hT s z i hd t x).trans hx

/-- At every smooth center the scalar jet admits all three band descriptions
needed by the mixed estimates, with the original uniform norm. -/
theorem hasCIRScalarBandInputs_of_uniform (j : ℤ) :
    HasCIRScalarBandInputs j s (U j) B := by
  intro i
  obtain ⟨b,b₂,q,hb,hb₂,hq,eb,eb₂,eq⟩ := exists_cirScalarBandJetInputs hT s z i
  refine ⟨b,b₂,q,hb,hb₂,hq,?_,?_,?_⟩
  · intro d hd
    filter_upwards [eb d hd,scalarBandJet_ae_center hT s z i j d (by omega)] with t ht he
    exact EventuallyEq.trans ht he
  · intro d hd
    filter_upwards [eb₂ d hd,scalarBandJet_ae_center hT s z i j d hd] with t ht he
    exact EventuallyEq.trans ht he
  · filter_upwards [eq,scalarBandJet_ae_center hT s z i j s (Nat.le_succ s)] with t ht he
    exact EventuallyEq.trans ht he

/-- The uniform scalar time space maps to compatible product inputs. -/
theorem isCIRScalarProductInput_of_uniform : IsCIRScalarProductInput U s B :=
  ⟨hasCIRScalarBandInputs_of_uniform hT s z,fun i j =>
    (cirScalarBochnerJet_ae hT s z i j).mono fun _ ht => ht 0 (Nat.zero_le _),
    cirScalarBochnerJet_weakTest hT s z⟩

end DufetelleMath.MathematicalFinance
