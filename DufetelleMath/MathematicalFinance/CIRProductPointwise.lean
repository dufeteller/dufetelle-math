/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalPairedCombination
import DufetelleMath.MathematicalFinance.CIRPurePointwise

/-! Reconstruction of the light first-order normalized sources at almost
every price and factor, from the factor-valued weak product rule. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {ν rate T : ℝ} {hν : 1 < ν} {hr : 0 < rate} {hT : 0 ≤ T} {heavy : Bool}
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "γ" => (gammaMeasure ν rate).withDensity
  (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate (j : ℝ) w
local notation "S[" j "]" => cirProductPivotSections hν hr (j : ℝ) heavy
local notation "C[" j "," w "]" => cirClosedEnergyGraph_component ν rate μ[j,w]
local notation "Y[" w "]" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 μ[i,w]) 2 τ)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)

private theorem fibreLeibnizValue {η : Measure ℝ}
    (b c z₀ z₁ : ℝ) (u v : Lp ℝ 2 η) :
    ∀ᵐ y ∂η, (b • (z₀ • v + z₁ • u) + c • (z₀ • u) : Lp ℝ 2 η) y =
      b * (z₀ * v y + z₁ * u y) + c * (z₀ * u y) := by
  let p := z₀ • v + z₁ • u
  filter_upwards [Lp.coeFn_add (b • p) (c • (z₀ • u)),Lp.coeFn_smul b p,Lp.coeFn_smul c (z₀ • u),
    Lp.coeFn_add (z₀ • v) (z₁ • u),Lp.coeFn_smul z₀ v,Lp.coeFn_smul z₁ u,Lp.coeFn_smul z₀ u]
    with y he hb hc hp hv hu h₀
  change (b • p + c • (z₀ • u) : Lp ℝ 2 η) y = _
  change p y = _ at hp
  rw [he,Pi.add_apply,hb,hc,Pi.smul_apply,Pi.smul_apply,hp,Pi.add_apply,hv,hu,h₀]
  rfl

private theorem jointLeibnizValue (j : ℤ) (b c : ℝ → ℝ) (hb : Measurable b) (hc : Measurable c)
    (z₀ z₁ : Lp ℝ 2 ω[j]) (f u v : Lp ℝ 2 μ[j,heavy])
    (hf : ∀ᵐ x ∂volume,
      S[j] f x = b x • (z₀ x • S[j] v x + z₁ x • S[j] u x) + c x • (z₀ x • S[j] u x)) :
    ∀ᵐ θ ∂μ[j,heavy],
      f θ = b θ.1 * (z₀ θ.1 * v θ + z₁ θ.1 * u θ) + c θ.1 * (z₀ θ.1 * u θ) := by
  let _ : IsFiniteMeasure γ := cirFactorEnergyMeasure_finite hν hr heavy
  have hac : ω[j] ≪ volume := withDensity_absolutelyContinuous _ _
  have h₀ := (Lp.stronglyMeasurable z₀).measurable.comp
    (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
  have h₁ := (Lp.stronglyMeasurable z₁).measurable.comp
    (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
  have hu := (Lp.stronglyMeasurable u).measurable
  have hv := (Lp.stronglyMeasurable v).measurable
  have hm := ((hb.comp measurable_fst).mul ((h₀.mul hv).add (h₁.mul hu))).add
    ((hc.comp measurable_fst).mul (h₀.mul hu))
  refine (Measure.ae_prod_iff_ae_ae (μ := ω[j]) (ν := γ)
    (measurableSet_eq_fun (Lp.stronglyMeasurable f).measurable hm)).mpr ?_
  filter_upwards [hac.ae_le hf,cirProductPivotSections_apply_ae hν hr (j : ℝ) heavy f,
    cirProductPivotSections_apply_ae hν hr (j : ℝ) heavy u,
    cirProductPivotSections_apply_ae hν hr (j : ℝ) heavy v] with x hx hf' hu' hv'
  filter_upwards [hf',hu',hv',fibreLeibnizValue (b x) (c x) (z₀ x) (z₁ x) (S[j] u x) (S[j] v x)]
    with y hy hyu hyv hprod
  change f (x,y) = b x * (z₀ x * v (x,y) + z₁ x * u (x,y)) + c x * (z₀ x * u (x,y))
  rw [← hy,hx,hprod,hyu,hyv]

private theorem bochnerLeibnizValue {η ω : Measure ℝ}
    (z : ℕ → Lp (Lp ℝ 2 ω) 2 τ) (v : ℕ → Lp (Lp (Lp ℝ 2 η) 2 ω) 2 τ)
    (t x : ℝ) (b c : ℝ) :
    b • bochnerPriceJetProduct z v 1 t x + c • bochnerPriceJetProduct z v 0 t x =
      b • (z 0 t x • v 1 t x + z 1 t x • v 0 t x) + c • (z 0 t x • v 0 t x) := by
  simp [bochnerPriceJetProduct,vectorPriceJetProduct,Finset.sum_range_succ]

section Single

variable [ι : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]
  {s : ℕ} {u : @cirWeakEnergyJet ν rate T hν hr hT heavy ι s}

local notation "V" => cirEnergyFibreSeq hν hr hT heavy s u
local notation "U[" j "]" => (cirEnergyJetCoord hν hr hT heavy s 0 j u).val.2
local notation "H[" j "]" => cirClosedEnergyGraph_hardyMul hν hr (j : ℝ) heavy false
local notation "Z" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 ω[i]) 2 τ)

private theorem energyValues (j : ℤ) :
    ∀ᵐ t ∂τ, V j 0 t = S[j] (H[j] (U[j] t)) ∧
      V j 1 t = S[j] (Real.sqrt (ν/rate) • C[j,heavy] 1 (U[j] t)) := by
  let J := cirWeakEnergyJetSquareRootFibre hν hr hT heavy s u
  have h₀ : V j 0 = J j (0 : Fin (s+1)).castSucc :=
    cirFibreJetSeq_apply (n := s+1) J j (Nat.zero_le _)
  have h₁ : V j 1 = J j (0 : Fin (s+1)).succ :=
    cirFibreJetSeq_apply (n := s+1) J j (Nat.succ_le_succ (Nat.zero_le s))
  filter_upwards [cirWeakEnergyJetSquareRootFibre_ae hν hr hT heavy s u] with t ht
  let ev (v : Lp (Lp (Lp ℝ 2 γ) 2 ω[j]) 2 τ) := v t
  exact ⟨(congrArg ev h₀).trans (ht j 0).1,(congrArg ev h₁).trans (ht j 0).2⟩

/-- At either weight, the zeroth physical pivot of the first-order
source is the product rule evaluated on the actual energy coordinates.
The first spatial component already includes the factor √(rate*y/ν). -/
theorem IsCIRPivotSource.energy_ae {z : Z} {b c : B} {f : Y[heavy]}
    (hf : IsCIRPivotSource hν hr heavy z V b c f)
    (hb : ∀ t, Measurable (b 0 t)) (hc : ∀ t, Measurable (c 0 t)) (j : ℤ) :
    ∀ᵐ t ∂τ, ∀ᵐ θ ∂μ[j,heavy],
      let x := U[j] t
      let z₀ := z j 0 t θ.1
      let z₁ := z j 1 t θ.1
      f j 0 t θ = b 0 t θ.1 * (z₀ * (Real.sqrt (ν/rate) * C[j,heavy] 1 x θ) +
        z₁ * (Real.sqrt θ.2 * C[j,heavy] 0 x θ)) +
        c 0 t θ.1 * (z₀ * (Real.sqrt θ.2 * C[j,heavy] 0 x θ)) := by
  filter_upwards [hf j,energyValues (u := u) j] with t ht hv
  let x := U[j] t
  let p := H[j] x
  let q := Real.sqrt (ν/rate) • C[j,heavy] 1 x
  have Hf : ∀ᵐ y ∂volume,
      S[j] (f j 0 t) y = b 0 t y • (z j 0 t y • S[j] q y + z j 1 t y • S[j] p y) +
        c 0 t y • (z j 0 t y • S[j] p y) := by
    filter_upwards [ht] with y hy
    refine hy.trans ((bochnerLeibnizValue (z j) (V j) t y _ _).trans ?_)
    let R (p' q' : Lp (Lp ℝ 2 γ) 2 ω[j]) :=
      b 0 t y • (z j 0 t y • q' y + z j 1 t y • p' y) + c 0 t y • (z j 0 t y • p' y)
    exact congrArg₂ R hv.1 hv.2
  have h := jointLeibnizValue j (b 0 t) (c 0 t) (hb t) (hc t) (z j 0 t) (z j 1 t) (f j 0 t) p q Hf
  have hp : p =ᵐ[μ[j,heavy]] fun θ => Real.sqrt θ.2 * C[j,heavy] 0 x θ :=
    cirClosedEnergyGraph_hardyMul_ae hν hr (j : ℝ) heavy false x
  have hq : q =ᵐ[μ[j,heavy]] fun θ => Real.sqrt (ν/rate) * C[j,heavy] 1 x θ :=
    Lp.coeFn_smul (Real.sqrt (ν/rate)) (C[j,heavy] 1 x)
  filter_upwards [h,hp,hq] with θ hf' hp' hq'
  let R (p' q' : ℝ) :=
    b 0 t θ.1 * (z j 0 t θ.1 * q' + z j 1 t θ.1 * p') + c 0 t θ.1 * (z j 0 t θ.1 * p')
  exact hf'.trans (congrArg₂ R hp' hq')

end Single

section Paired

variable [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  {n : ℕ}

local notation "Z" => cirScalarBochnerJetDomain hT (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "R" => @IsCIRPairedProductSource ν rate T hν hr hT ι₀ ι₁ n
local notation "A[" z "]" => cirScalarBochnerJet hT (n+1) z
local notation "F[" U "," j "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 j
local notation "W[" x "," j "]" => (cirEnergyJetCoord hν hr hT false (n+1) 0 j (x).val.1).val.2

/-- Both components of the order-zero light source hold on a common
full-measure set of dates and joint price-factor coordinates. -/
theorem IsCIRPairedProductSource.light_ae {z p : Z} {x : X} {b c d e : B} {U : J}
    (hu : R z p x b c d e U)
    (hb : ∀ t, Measurable (b 0 t)) (hc : ∀ t, Measurable (c 0 t))
    (hd : ∀ t, Measurable (d 0 t)) (he : ∀ t, Measurable (e 0 t)) (j : ℤ) :
    ∀ᵐ t ∂τ, ∀ᵐ θ ∂μ[j,false],
      let f := F[U,j] t
      let u := W[x,j] t
      let v := Real.sqrt θ.2 * C[j,false] 0 u θ
      let w := Real.sqrt (ν/rate) * C[j,false] 1 u θ
      let z₀ := A[z] j 0 t θ.1
      let z₁ := A[z] j 1 t θ.1
      let p₀ := A[p] j 0 t θ.1
      let p₁ := A[p] j 1 t θ.1
      f.1 θ = b 0 t θ.1 * (z₀ * w + z₁ * v) + c 0 t θ.1 * (z₀ * v) ∧
        f.2 θ = d 0 t θ.1 * (p₀ * w + p₁ * v) + e 0 t θ.1 * (p₀ * v) := by
  obtain ⟨f,g,_,_,hp,_,hf,_,hg,_⟩ := hu
  have hf' := hf.energy_ae hb hc j
  have hg' := hg.energy_ae hd he j
  exact hp.pointwise_ae j hf' hg'

private theorem measurableSlice {b : B} {k : ℕ} {D : ℝ}
    (hb : IsCIRBoundedPriceJet τ b k D) (t : ℝ) : Measurable (b 0 t) :=
  (hb.measurable 0 (Nat.zero_le _)).comp (measurable_const.prodMk measurable_id)

/-- Slice measurability of all four coefficients in the paired product,
obtained from the reference score and covariance jets alone. -/
theorem measurable_cirPriceCovarianceSource (a : ℝ) {k : ℕ} {q c : B} {Q D : ℝ}
    (hq : IsCIRBoundedPriceJet τ q k Q) (hc : IsCIRBoundedPriceJet τ c (k+1) D) :
    (∀ t, Measurable (cirConstantCoefficientJet a 0 t)) ∧
    (∀ t, Measurable (cirPriceSourceValueJet a q 0 t)) ∧
    (∀ t, Measurable (c 0 t)) ∧
    (∀ t, Measurable (cirCovarianceSourceValueJet c q 0 t)) :=
  ⟨measurableSlice (isCIRBoundedPriceJet_const τ k a),
    measurableSlice (isCIRBoundedPriceJet_priceValue a hq),measurableSlice hc,
    measurableSlice (isCIRBoundedPriceJet_covarianceValue hc hq)⟩

end Paired

end DufetelleMath.MathematicalFinance
