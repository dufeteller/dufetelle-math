/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.GaussianFixingTerminalJetPrice
import DufetelleMath.MathematicalFinance.VarianceClockFixingCellOccupation
import DufetelleMath.MathematicalFinance.VarianceClockPhysicalScoreEnvelopes

/-! Borel prices for reserved variance-clock fixing cells. -/

open Filter LSV MeasureTheory ProbabilityTheory Set DufetelleMath.Probability
open scoped BigOperators ContDiff ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace DufetelleMath.MathematicalFinance

/-- Conditional reserved cell equations and the moments of the physical
factor give a uniform Borel price remainder. Each direction may use its
own residual background on the common reserve space. -/
theorem abs_varianceClock_fixing_price_taylor_of_reserved_cells
    {Ω E K : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : K → Ω → E) (Z : Ω → Fin n → ℝ)
    (hξ : ∀ k, Measurable (ξ k)) (hZ : Measurable Z) (hInd : ∀ k, IndepFun (ξ k) Z μ)
    (hLaw : μ.map Z = Measure.pi (fun _ => gaussianReal 0 1))
    (F : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ ≃o ℝ)
    (J : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
    (hF : ∀ k t e j x z, HasDerivAt (F k t e j x) (J k t e j x z) z)
    (hJ : ∀ k t e j x z, 0 < J k t e j x z)
    (hm : ∀ k j, Measurable (fun z : (ℝ × E × (Fin j → ℝ)) × ℝ =>
      F k z.1.1 z.1.2.1 j z.1.2.2 z.2))
    (hC : ∀ k e j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => F k z.1 e j x z.2))
    {Tend : ℝ} (hTend : 0 ≤ Tend) (a b : Fin n → Icc (0 : ℝ) Tend) (hab : ∀ i, a i < b i)
    (u k : K → C(Icc (0 : ℝ) Tend,ℝ)) (q V : Ω → C(Icc (0 : ℝ) Tend,ℝ))
    (hqM : Measurable q) (hVM : Measurable V) (hq₀ : ∀ w s, 0 ≤ q w s) (hV₀ : ∀ w s, 0 ≤ V w s)
    (χ : K → ℝ → ℝ) (hχ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, χ k =ᶠ[𝓝 t] id)
    (N : K → Ω → C(Icc (0 : ℝ) Tend,ℝ)) (hNM : ∀ k, Measurable (N k))
    {drift : ℝ → ℝ} (hDrvC : ContDiff ℝ 3 drift) (hSign : ∀ x, 0 ≤ deriv drift x)
    {U A₀ L₀ K₀ M₀ lo C v m Cnoise : ℝ}
    (hU : 0 ≤ U) (hA₀ : 0 ≤ A₀) (hL₀ : 0 ≤ L₀) (hK₀ : 0 ≤ K₀) (hM₀ : 0 ≤ M₀)
    (hlo : 0 < lo) (hDamp₀ : 0 ≤ C) (hv : 0 ≤ v) (hCnoise : 0 ≤ Cnoise)
    (hu : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, |(u e+t • k e) r| ≤ U)
    (hLip : ∀ x y, |drift x-drift y| ≤ L₀*|x-y|)
    (hDrv : ∀ x, |drift x| ≤ A₀ ∧ |deriv drift x| ≤ L₀ ∧
      |deriv (deriv drift) x| ≤ K₀ ∧ |deriv (deriv (deriv drift)) x| ≤ M₀)
    (hOccV : ∀ r : ℝ, 1 ≤ r → ∃ M : ℝ, ∀ t,
      Integrable (fun w => (V w t)^r) μ ∧ (∫ w,(V w t)^r ∂μ) ≤ M)
    (hOccQ : ∀ r : ℝ, 1 ≤ r → ∃ M : ℝ, ∀ t,
      Integrable (fun w => (q w t)^r) μ ∧ (∫ w,(q w t)^r ∂μ) ≤ M)
    (hMean : ∀ t, Integrable (fun w => V w t) μ ∧ (∫ w,V w t ∂μ) ≤ m)
    (hV₂ : ∀ t, Integrable (fun w => (V w t)^2) μ ∧ (∫ w,(V w t)^2 ∂μ) ≤ v^2)
    {payoff : E × (Fin n → ℝ) → ℝ} (hPay : Measurable payoff) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B) :
    let T := ↥(Icc (0 : ℝ) 1)
    let Y := fun k t w => (ξ k w,gaussianTerminalFixings (F k t (ξ k w)) n (Z w))
    let f := fun (i : Fin n) (k : K × T) w (z : ℝ × ℝ) =>
      F k.1 z.1 (ξ k.1 w) i.val (fun j => (Y k.1 k.2.val w).2 ⟨j.val,j.isLt.trans i.isLt⟩) z.2
    let jac := fun (i : Fin n) (k : K × T) w (z : ℝ × ℝ) =>
      J k.1 z.1 (ξ k.1 w) i.val (fun j => (Y k.1 k.2.val w).2 ⟨j.val,j.isLt.trans i.isLt⟩) z.2
    let dh := fun (H : ℝ × ℝ → ℝ) p => fderiv ℝ H p ((1 : ℝ),0)
    let dg := fun (H : ℝ × ℝ → ℝ) p => fderiv ℝ H p ((0 : ℝ),1)
    let pt := fun (i : Fin n) (k : K × T) w => (k.2.val,Z w i)
    let i₀ := fun i k w => (jac i k w (pt i k w))⁻¹
    let j₁ := fun i k w => dg (jac i k w) (pt i k w)
    let P := fun i k w => dh (f i k w) (pt i k w)
    let P₁ := fun i k w => dh (jac i k w) (pt i k w)
    let I := Icc (0 : ℝ) Tend
    let cl := scalarTimeClamp Tend hTend
    let elapsed := fun i => (b i).val-(a i).val
    let shift := fun i => varianceClockCellShift (a i) (b i)
    let clamp := fun i => projIcc 0 (elapsed i) (sub_nonneg.mpr (hab i).le)
    let clock := fun i w => ∫ s in (0 : ℝ)..elapsed i,q w (shift i (clamp i s))
    let κ := fun e => Real.sqrt (∫ s in (0 : ℝ)..Tend,(k e (cl s))^2)
    let centered := fun i e w => N e w-ContinuousMap.const I (N e w (a i))
    (∀ i, ∀ᵐ w ∂μ, 0 < clock i w) →
    (∀ i, HasAllFiniteMoments μ (fun w => (Real.sqrt (clock i w))⁻¹)) →
    (∀ i e, MemLp (fun w => ‖centered i e w‖) 4 μ ∧
      lpNorm (fun w => ‖centered i e w‖) 4 μ ≤ Cnoise*κ e) →
    (∀ i e, ∀ᵐ w ∂μ, lo*Real.sqrt (clock i w)/(1+C*clock i w) ≤ jac i e w (pt i e w)) →
    ∀ (input noise : (i : Fin n) → K × T → Ω → C(Icc (0 : ℝ) (elapsed i),ℝ)),
    (∀ i e, ∀ᵐ w ∂μ,
      let qt := (q w).comp (shift i)
      let kt := (k e.1).comp (shift i)
      let impulse := (Real.sqrt (clock i w))⁻¹ • timePrimitiveContinuousMap
        (sub_nonneg.mpr (hab i).le) (qt*kt)
      noise i e w+Z w i • impulse = (centered i e.1 w).comp (shift i)) →
    (∀ i e, ∀ᵐ w ∂μ, ∃ X : ℝ × ℝ → C(Icc (0 : ℝ) (elapsed i),ℝ),
      ContDiff ℝ 3 X ∧
      (∀ (t z : ℝ) (r : Icc (0 : ℝ) (elapsed i)),
        let height := fun s => (u e.1+χ e.1 t • k e.1) (shift i (clamp i s))
        let factor := fun s => V w (shift i (clamp i s))
        X (t,z) r = input i e w r+χ e.1 t*noise i e w r+
          z*((∫ s in (0 : ℝ)..r.val,height s*q w (shift i (clamp i s)))/Real.sqrt (clock i w))-
          ∫ s in (0 : ℝ)..r.val,(height s)^2*factor s*drift (X (t,z) (clamp i s))) ∧
      (∀ t z, f i e w (t,z) = X (t,z) ⟨elapsed i,sub_nonneg.mpr (hab i).le,le_rfl⟩)) →
    let t₀ : T := ⟨0,le_rfl,by norm_num⟩
    let weights := fun k w => ∑ i,gaussianIntegrationByPartsWeight (Z w i) (P i (k,t₀) w*i₀ i (k,t₀) w)
      (P₁ i (k,t₀) w*i₀ i (k,t₀) w-P i (k,t₀) w*j₁ i (k,t₀) w*(i₀ i (k,t₀) w)^2)
    ∃ L ≥ 0, ∃ M ≥ 0, ∀ k,
      Integrable (weights k) μ ∧ (∫ w,|weights k w| ∂μ) ≤ L*κ k ∧
      |(∫ w,payoff (Y k 1 w) ∂μ)-(∫ w,payoff (Y k 0 w) ∂μ)-
        (∫ w,payoff (Y k 0 w)*weights k w ∂μ)| ≤ B*M*(κ k)^2/2 := by
  intro T Y f jac dh dg pt i₀ j₁ P P₁ I cl elapsed shift clamp clock κ centered
    hMass hInv hNoiseB hLower input noise hNoise hPath t₀ weights
  let j₂ := fun i e w => dg (dg (jac i e w)) (pt i e w)
  let P₂ := fun i e w => dh (dg (jac i e w)) (pt i e w)
  let Q := fun i e w => dh (dh (f i e w)) (pt i e w)
  let R := fun i e w => dh (dh (jac i e w)) (pt i e w)
  let κcell := fun i e => Real.sqrt (∫ s in (0 : ℝ)..elapsed i,(k e (shift i (clamp i s)))^2)
  let Ak := fun i e w => ∫ s in (0 : ℝ)..elapsed i,(k e (shift i (clamp i s)))^2*V w (shift i (clamp i s))
  let d := fun i (e : K × T) w => ‖(centered i e.1 w).comp (shift i)‖+κcell i e.1+Real.sqrt (Ak i e.1 w)
  have hd i (e : K × T) := varianceClock_cell_physical_direction_size_L4 μ hTend (a i) (b i) (hab i).le
    (k e.1) V (N e.1) hVM (hNM e.1) hV₀ hv hMean hV₂ (hNoiseB i e.1).1 (hNoiseB i e.1).2
  apply abs_smooth_gaussian_fixing_price_taylor_of_cell_terminal_jet_envelopes_with_background_family
    μ n ξ Z hξ hZ hInd hLaw F J hF hJ hm hC d (fun i e => ae_of_all _ (hd i e).1)
    (fun i e => (hd i e).2.1) κ (fun _ => Cnoise+1+Real.sqrt v) (fun _ => by positivity)
    (fun i e => (hd i e).2.2) hPay hB₀ hB
  intro i
  let Bg := E × (Fin i.val → ℝ)
  let hist := fun (e : K × T) w => (ξ e.1 w,fun j : Fin i.val =>
    (Y e.1 e.2.val w).2 ⟨j.val,j.isLt.trans i.isLt⟩)
  have hHist (e : K × T) : Measurable (hist e) := by
    have hY : Measurable (fun w => (Y e.1 e.2.val w).2) := by
      have hmeas (j : ℕ) : Measurable (fun z : E × ((Fin j → ℝ) × ℝ) =>
          F e.1 e.2.val z.1 j z.2.1 z.2.2) := by
        let map := fun z : E × ((Fin j → ℝ) × ℝ) => ((e.2.val,z.1,z.2.1),z.2.2)
        have hmap : Measurable map :=
          (measurable_const.prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp measurable_snd)
        exact (hm e.1 j).comp hmap
      exact (measurable_gaussianTerminalFixings_background n (F e.1 e.2.val) hmeas).comp
        ((hξ e.1).prodMk hZ)
    exact (hξ e.1).prodMk (Measurable.of_eval (fun j => (measurable_pi_apply _).comp hY))
  let Fcell := fun (e : K × T) (x : Bg) t z => F e.1 t x.1 i.val x.2 z
  let Jcell := fun (e : K × T) (x : Bg) t z => J e.1 t x.1 i.val x.2 z
  have hmJets (e : K × T) := measurable_gaussian_terminal_score_jets (Fcell e) (Jcell e)
    (by
      let map := fun z : Bg × (ℝ × ℝ) => ((z.2.1,z.1.1,z.1.2),z.2.2)
      have hmap : Measurable map := ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)
      exact (hm e.1 i.val).comp hmap)
    (fun x => hC e.1 x.1 i.val x.2) (fun x t z => hF e.1 t x.1 i.val x.2 z)
  let freeze := fun (e : K × T) w => (hist e w,pt i e w)
  have hFreeze (e : K × T) : Measurable (freeze e) := (hHist e).prodMk
    (measurable_const.prodMk ((measurable_pi_apply i).comp hZ))
  have hjAdm (e : K × T) :
      AEStronglyMeasurable (fun w => jac i e w (pt i e w)) μ ∧
      AEStronglyMeasurable (j₁ i e) μ ∧ AEStronglyMeasurable (j₂ i e) μ ∧
      AEStronglyMeasurable (P i e) μ ∧ AEStronglyMeasurable (P₁ i e) μ ∧
      AEStronglyMeasurable (P₂ i e) μ ∧ AEStronglyMeasurable (Q i e) μ ∧ AEStronglyMeasurable (R i e) μ := by
    obtain ⟨hJ,hJ₁,hJ₂,hP,hP₁,hP₂,hQ,hR⟩ := hmJets e
    exact ⟨(hJ.comp (hFreeze e)).aestronglyMeasurable,(hJ₁.comp (hFreeze e)).aestronglyMeasurable,
      (hJ₂.comp (hFreeze e)).aestronglyMeasurable,(hP.comp (hFreeze e)).aestronglyMeasurable,
      (hP₁.comp (hFreeze e)).aestronglyMeasurable,(hP₂.comp (hFreeze e)).aestronglyMeasurable,
      (hQ.comp (hFreeze e)).aestronglyMeasurable,(hR.comp (hFreeze e)).aestronglyMeasurable⟩
  have hqOcc := varianceClock_cell_occupation_moments_of_uniform_slices μ (a i) (b i) (hab i) q hqM hq₀ hOccQ
  have hVOcc := varianceClock_cell_occupation_moments_of_uniform_slices μ (a i) (b i) (hab i) V hVM hV₀ hOccV
  have hjet := varianceClock_smooth_reserved_cell_terminal_jet_envelopes μ (sub_nonneg.mpr (hab i).le)
    (fun e _ => (u e.1).comp (shift i)) (input i) (noise i) (fun e => (k e.1).comp (shift i))
    (fun w => (q w).comp (shift i)) (fun w => (V w).comp (shift i)) (fun w => Z w i)
    (fun (e : K × T) => e.2.val) (fun e => χ e.1) (fun e => hχ e.1 e.2.val e.2.2)
    (fun e w => Fcell e (hist e w)) (fun e w => Jcell e (hist e w))
    (fun e w t z => hF e.1 t (hist e w).1 i.val (hist e w).2 z)
    (fun w r => hq₀ w (shift i r)) (fun w r => hV₀ w (shift i r))
    hDrvC hSign hU hA₀ hL₀ hK₀ hM₀ hlo hDamp₀ (fun e _ r => hu e.1 e.2.val e.2.2 (shift i r))
    hLip hDrv (hMass i) hqOcc.1 (hInv i) hVOcc.1 hVOcc.2 hqOcc.2 hjAdm (hLower i) (fun e => by
      filter_upwards [hPath i e] with w hw
      obtain ⟨X,hXC,hXE,hXF⟩ := hw
      refine ⟨X,hXC,fun t z r => ?_,hXF⟩
      simpa only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.comp_apply] using hXE t z r)
  obtain ⟨hj,hj₁,hj₂,hP,hP₁,hP₂,hQ,hR⟩ := hjet
  let restored := fun (e : K × T) w =>
    ‖noise i e w+Z w i • ((Real.sqrt (clock i w))⁻¹ • timePrimitiveContinuousMap
      (sub_nonneg.mpr (hab i).le) (((q w).comp (shift i))*((k e.1).comp (shift i))))‖ +
      κcell i e.1+Real.sqrt (Ak i e.1 w)
  have hReplace (e : K × T) : ∀ᵐ w ∂μ, restored e w = d i e w := by
    filter_upwards [hNoise i e] with w hw
    dsimp only [restored]
    rw [hw]
  refine ⟨hj,hj₁,hj₂,hP.mono_size (fun e => (hReplace e).mono (fun _ hw => hw ▸ le_rfl)),
    hP₁.mono_size (fun e => (hReplace e).mono (fun _ hw => hw ▸ le_rfl)),
    hP₂.mono_size (fun e => (hReplace e).mono (fun _ hw => hw ▸ le_rfl)),?_,?_⟩
  · refine hQ.mono_size (fun e => (hReplace e).mono (fun w hw => ?_))
    change |restored e w*restored e w| ≤ |d i e w*d i e w|
    rw [hw]
  · refine hR.mono_size (fun e => (hReplace e).mono (fun w hw => ?_))
    change |restored e w*restored e w| ≤ |d i e w*d i e w|
    rw [hw]

end DufetelleMath.MathematicalFinance
