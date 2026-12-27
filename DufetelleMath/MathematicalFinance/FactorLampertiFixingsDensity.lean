/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.FactorVarianceClockCellReserves
import DufetelleMath.MathematicalFinance.GlobalLampertiFixingsDensity

/-! The fixing density of a Lamperti path driven by a factor and an independent Gaussian driver. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

open LSV DufetelleMath.Probability

/-- The actual Lamperti fixings on a factor-driver product have the
conditional density of their Gaussian terminal transitions. The
factor-correlated additive path is part of the background. -/
theorem exists_factor_lamperti_fixings_density
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (n : ℕ) (a b : Fin (n+1) → Icc (0 : ℝ) d.T) (hab : ∀ k, a k < b k)
    (hAdj : ∀ i : Fin n, b i.castSucc = a i.succ)
    (hCells : ∀ j k, j ≠ k → Disjoint (Ioc (a j) (b j)) (Ioc (a k) (b k)))
    (q w : A → C(Icc (0 : ℝ) d.T,ℝ)) (hqm : Measurable q) (hwm : Measurable w)
    (hq : ∀ x t, 0 < q x t)
    (u : C(Icc (0 : ℝ) d.T,ℝ)) (N Z : A × Ω → C(Icc (0 : ℝ) d.T,ℝ))
    (corr : A → C(Icc (0 : ℝ) d.T,ℝ)) (hCorr : Measurable corr)
    (z₀ : A → ℝ) (hz₀ : Measurable z₀)
    (hStart : ∀ᵐ z ∂ν.prod μ, Z z (a 0) = z₀ z.1)
    {drift drift' : ℝ → ℝ} (hD : ∀ z, HasDerivAt drift (drift' z) z) (hD' : Continuous drift')
    {L K B S C lo hi : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hSign : ∀ z, 0 ≤ drift' z ∧ drift' z ≤ S)
    (hLip : ∀ x y, |drift x-drift y| ≤ L*|x-y|)
    (hLip' : ∀ x y, |drift' x-drift' y| ≤ K*|x-y|)
    (hBound : ∀ x, |drift x| ≤ B) (hu : ∀ t, lo ≤ u t ∧ u t ≤ hi)
    (hw : ∀ e t, 0 ≤ w e t) (hDamp : ∀ e t, w e t*S ≤ C*q e t)
    (hFlow : ∀ᵐ z ∂ν.prod μ, ∀ t, Z z t = z₀ z.1+(N z t+corr z.1 t)-
      ∫ s in (0 : ℝ)..t.val,w z.1 (projIcc 0 d.T hT.le s)*drift (Z z (projIcc 0 d.T hT.le s))) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let 𝒢 := revealedFactorFiltration (A := A) ℱ
    let Wp := fun t (z : A × Ω) => W t z.2
    let f := fun t (x : A) => u t*Real.sqrt (q x t)
    let V := fun k t x => (Ioc (a k) (b k)).indicator (fun s => Real.sqrt (q x s)) t
    let U := fun k t x => (Ioc (a k) (b k)).indicator (fun s => f s x) t
    let F : (Unit × Fin (n+1) ⊕ Fin (n+1)) → I → A → ℝ := Sum.elim (fun i => U i.2) V
    (d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) 𝒢 Wp
      (fun s z => f (cl s) z.1) (fun t z => N z t)) →
    (Martingale (fun t z => N z t) 𝒢 (ν.prod μ)) →
    ∀ J : (Unit × Fin (n+1) ⊕ Fin (n+1)) → I → A × Ω → ℝ,
    (∀ i t, Measurable (J i t)) → (∀ i, ∀ᵐ z ∂ν.prod μ, Continuous (J i · z)) →
    (∀ i, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) 𝒢 Wp
      (fun s z => F i (cl s) z.1) (J i)) →
    (∀ i, Martingale (J i) 𝒢 (ν.prod μ)) →
    let E := A × (Fin (n+1) → C(I,ℝ))
    ∃ (ξ : A × Ω → E) (p : E → (k : ℕ) → (Fin k → ℝ) × ℝ → ℝ≥0∞), Measurable ξ ∧
      (∀ z, (ξ z).1 = z.1) ∧
      (ν.prod μ).map (fun z => (ξ z,fun i => Z z (b i))) =
        (((ν.prod μ).map ξ).prod volume).withDensity
          (fun x : E × (Fin (n+1) → ℝ) => gaussianTerminalFixingsDensity (p x.1) (n+1) x.2) := by
  intro I cl 𝒢 Wp f V U F hN hNM J hJm hJc hJ hJM E
  obtain ⟨G,R,hG,hR,hLaw,hInd,hNoise⟩ := exists_actual_varianceClock_cell_noise_decomposition
    d hT ν μ ℱ W hW hQ hWg hWc a b hab hCells q hqm hq u N hN hNM J hJm hJc hJ hJM
  let ξ : A × Ω → E := fun z => (z.1,R z)
  have hξ : Measurable ξ := measurable_fst.prodMk hR
  let Ntotal := fun z : A × Ω => N z+corr z.1
  let residual := fun (e : E) k => e.2 k+corr e.1-ContinuousMap.const I (corr e.1 (a k))
  have hmR (k : Fin (n+1)) : Measurable (fun e => residual e k) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((((ContinuousMap.measurable_eval t).comp
      ((measurable_pi_apply k).comp measurable_snd)).add
      ((ContinuousMap.measurable_eval t).comp (hCorr.comp measurable_fst))).sub
      ((ContinuousMap.measurable_eval (a k)).comp (hCorr.comp measurable_fst)))
  have hDensity := exists_global_lamperti_fixings_density (ν.prod μ) hT.le n ξ G hξ hG hInd.symm hLaw
    a b hab hAdj Z Ntotal residual hmR (z₀ ∘ Prod.fst) (hz₀.comp measurable_fst) hStart
    u (q ∘ Prod.fst) (w ∘ Prod.fst) (hqm.comp measurable_fst) (hwm.comp measurable_fst)
    hD hD' hL hK hB hC hlo hhi hSign hLip hLip' hBound hu (fun e t => hq e.1 t)
    (fun e t => hw e.1 t) (fun e t => hDamp e.1 t) hFlow
  obtain ⟨p,h⟩ := hDensity (by
    filter_upwards [hNoise] with z hz
    intro i t
    let s := varianceClockCellShift (a i) (b i) t
    have hs : s ∈ Icc (a i) (b i) := by
      change (a i).val ≤ (a i).val+t.val ∧ (a i).val+t.val ≤ (b i).val
      exact ⟨by linarith only [t.2.1],by linarith only [t.2.2]⟩
    have he := hz i s hs
    change N z s-N z (a i) = _ at he
    change N z s+corr z.1 s-(N z (a i)+corr z.1 (a i)) =
      R z i s+corr z.1 s-corr z.1 (a i)+_
    rw [show N z s+corr z.1 s-(N z (a i)+corr z.1 (a i)) =
      (N z s-N z (a i))+(corr z.1 s-corr z.1 (a i)) from by ring,he]
    simp only [Function.comp_apply,ξ]
    ring)
  exact ⟨ξ,p,hξ,fun _ => rfl,h⟩

end DufetelleMath.MathematicalFinance
