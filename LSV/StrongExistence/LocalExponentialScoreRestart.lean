import LSV.StrongExistence.LocalExponentialProgressiveEnergy
import LSV.StrongExistence.LocalItoRestart

/-! Self-normalized exponential estimates for actual deterministic increments. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The restarted energy equals the occupation integral on the original cell. -/
theorem progressiveEnergy_restart_eq {Ω : Type*} (k : Icc (0 : ℝ) d.T → Ω → ℝ)
    (r : ℝ) (hr : 0 ≤ r) (hrT : r < d.T) (w : Ω) (t : Icc (0 : ℝ) (d.T-r)) :
    let e := d.scalarRestart r ⟨hr,hrT.le⟩
    e.progressiveEnergy (sub_nonneg.mpr hrT.le) (k ∘ restartTime hr) t w =
      ∫ s in Ioc r (r+t.val),(d.progressiveRealExtension hT.le k s w)^2 := by
  intro e
  let heT : 0 ≤ e.T := sub_nonneg.mpr hrT.le
  have hShift : ∀ s ∈ Ioc (0 : ℝ) t.val,
      (e.progressiveRealExtension heT (k ∘ restartTime hr) s w)^2 =
        (d.progressiveRealExtension hT.le k (r+s) w)^2 := by
    intro s hs
    have hsE : s ∈ Icc 0 e.T := ⟨hs.1.le,hs.2.trans t.prop.2⟩
    have hsUpper : s ≤ d.T-r := hsE.2
    have hsT : r+s ∈ Icc 0 d.T := ⟨add_nonneg hr hs.1.le,by linarith only [hsUpper]⟩
    have he : restartTime hr (scalarTimeClamp e.T heT s) = scalarTimeClamp d.T hT.le (r+s) := by
      apply Subtype.ext
      change r+(scalarTimeClamp e.T heT s).val = (scalarTimeClamp d.T hT.le (r+s)).val
      rw [scalarTimeClamp_value _ _ _ hsE,scalarTimeClamp_value _ _ _ hsT]
    change (k (restartTime hr (scalarTimeClamp e.T heT s)) w)^2 =
      (k (scalarTimeClamp d.T hT.le (r+s)) w)^2
    rw [he]
  calc
    _ = ∫ s in Ioc 0 t.val,(d.progressiveRealExtension hT.le k (r+s) w)^2 :=
      setIntegral_congr_fun measurableSet_Ioc hShift
    _ = ∫ s in (0 : ℝ)..t.val,(d.progressiveRealExtension hT.le k (r+s) w)^2 :=
      (intervalIntegral.integral_of_le t.prop.1).symm
    _ = ∫ s in r..(r+t.val),(d.progressiveRealExtension hT.le k s w)^2 := by
      simpa only [add_zero] using intervalIntegral.integral_comp_add_left
        (f := fun s => (d.progressiveRealExtension hT.le k s w)^2) (a := 0) (b := t.val) r
    _ = _ := intervalIntegral.integral_of_le (le_add_of_nonneg_right t.prop.1)

/-- Deterministic cell increments of a genuine continuous local integral
have the unit exponential budget with their actual accumulated energy. -/
theorem IsContinuousLocalUnitClockItoIntegral.lintegral_exponential_cell_score_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W k : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (hk : IsStronglyProgressive ℱ k) (hkc : ∀ w, Continuous (k · w))
    {I : Ω → C(Icc (0 : ℝ) d.T,ℝ)}
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le k) I)
    (r : ℝ) (hr : 0 ≤ r) (hrT : r < d.T) (t : Icc (0 : ℝ) (d.T-r)) (c : ℝ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (c*(I w (restartTime hr t)-I w ⟨r,hr,hrT.le⟩)-
      c^2*(∫ s in Ioc r (r+t.val),(d.progressiveRealExtension hT.le k s w)^2)/2)) ∂μ) ≤ 1 := by
  let e := d.scalarRestart r ⟨hr,hrT.le⟩
  let ℱc := relativeCompletedFiltration μ ℱ
  let ℱ' := restartFiltration hr ℱc
  let k' := k ∘ restartTime hr
  let W' := restartDisplacement hr hrT.le W
  let heT : 0 < e.T := sub_pos.mpr hrT
  have hkC : IsStronglyProgressive ℱc k := fun u =>
    (hk u).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ u)))
  have hk' : IsStronglyProgressive ℱ' k' := LSV.IsStronglyProgressive.restartTime hr hkC
  have hW' : FiniteHorizonBrownian e.T heT.le μ ℱ' W' :=
    DufetelleMath.StochasticCalculus.brownian_restart hr hrT.le hW.relativeCompleted
  have hW'c (w : Ω) : Continuous (W' · w) :=
    ((hWc w).comp (continuous_restartTime hr)).sub continuous_const
  have hI' := hI.restart (hT := hT) hW hWc hk r hr hrT
  have hPath (w : Ω) : IntegrableOn
      (fun s => (e.progressiveRealExtension heT.le k' s w)^2) (Ioc 0 e.T) := by
    have hc : Continuous (fun s => (e.progressiveRealExtension heT.le k' s w)^2) :=
      (((hkc w).comp (continuous_restartTime hr)).comp (scalarTimeClamp e.T heT.le).continuous).pow 2
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h := hI'.lintegral_exponential_progressiveEnergy_le_one (hT := heT) hW' hW'c hk' hPath t c
  convert h using 1
  apply lintegral_congr
  intro w
  rw [progressiveEnergy_restart_eq (hT := hT) k r hr hrT w t]
  rfl

end LSV.OriginalLSVCoefficientValues
