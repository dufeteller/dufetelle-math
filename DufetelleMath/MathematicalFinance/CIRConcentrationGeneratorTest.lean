import DufetelleMath.MathematicalFinance.CIRConcentrationCoefficientLimit

/-! Passage from the concentrated plateau to a residual norm on the time band. -/

open MeasureTheory Set Filter
open scoped Topology

namespace DufetelleMath.MathematicalFinance

/-- The lower bound on the concentrated time plateau persists in the
square-integrable dual norm on any enclosing time band. -/
theorem cirConcentration_band_dualEnergy_ge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ → V →L[ℝ] ℝ) {a b t₀ ℓ C : ℝ} (hℓ : 0 < ℓ) (hC : 0 ≤ C)
    (ha : a ≤ t₀-ℓ^2/2) (hb : t₀+ℓ^2/2 ≤ b)
    (hI : IntervalIntegrable (fun t => ‖F t‖^2) volume a b)
    (hBound : ∀ t ∈ Icc (t₀-ℓ^2/2) (t₀+ℓ^2/2), C/Real.sqrt ℓ ≤ ‖F t‖) :
    C*Real.sqrt ℓ ≤ Real.sqrt (∫ t in a..b, ‖F t‖^2) := by
  let left := t₀-ℓ^2/2
  let right := t₀+ℓ^2/2
  have hLR : left ≤ right := by dsimp only [left,right]; nlinarith only [sq_nonneg ℓ]
  have he : left+ℓ^2 = right := by dsimp only [left,right]; ring
  have hSub : uIoc left right ⊆ uIoc a b := by
    rw [uIoc_of_le hLR,uIoc_of_le (ha.trans (hLR.trans hb))]
    exact Ioc_subset_Ioc ha hb
  have hi : IntervalIntegrable (fun t => ‖F t‖^2) volume left right := hI.mono_set' hSub
  have hLow := cirConcentration_plateau_dualEnergy_ge F left hℓ hC (by rwa [he]) (by rwa [he])
  rw [he] at hLow
  have hBand : (∫ t in left..right, ‖F t‖^2) ≤ ∫ t in a..b, ‖F t‖^2 :=
    intervalIntegral.integral_mono_interval ha hLR hb (ae_of_all _ fun t => sq_nonneg _) hI
  have h := Real.sqrt_le_sqrt (hLow.trans hBand)
  rw [Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC] at h
  exact h

/-- Combine the tested lower bound on the physical diagonal contribution,
bounded lower-order pairings and the upper energy bound of the
perturbation. Under the weak pairing and residual norm identities, the
candidate linearization fails the Fréchet condition on the time band. -/
theorem not_hasFDerivAt_of_cirConcentration_bandTest {E V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : E} (D : E →L[ℝ] F) (u : ℝ → E) (P R : ℝ → ℝ → ℝ)
    (test : ℝ → ℝ → V) (Q : ℝ → ℝ → V →L[ℝ] ℝ)
    {t₁ t₂ t₀ C M B K : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (hB : 0 < B) (hK : 0 < K)
    (hu : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hUpper : ∀ᶠ ℓ in 𝓝[>] 0, ‖u ℓ‖ ≤ K*Real.sqrt ℓ)
    (hLead : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (t₀-ℓ^2/2) (t₀+ℓ^2/2), C/ℓ ≤ |P ℓ t|)
    (hRest : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (t₀-ℓ^2/2) (t₀+ℓ^2/2), |R ℓ t| ≤ M)
    (hTest : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (t₀-ℓ^2/2) (t₀+ℓ^2/2), ‖test ℓ t‖ ≤ B/Real.sqrt ℓ)
    (hPair : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (t₀-ℓ^2/2) (t₀+ℓ^2/2), Q ℓ t (test ℓ t) = P ℓ t+R ℓ t)
    (hBand : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, t₁ ≤ t₀-ℓ^2/2 ∧ t₀+ℓ^2/2 ≤ t₂)
    (hInt : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, IntervalIntegrable (fun t => ‖Q ℓ t‖^2) volume t₁ t₂)
    (hResidual : ∀ᶠ ℓ : ℝ in 𝓝[>] 0,
      Real.sqrt (∫ t in t₁..t₂, ‖Q ℓ t‖^2) ≤ ‖f (a+u ℓ)-f a-D (u ℓ)‖) : ¬ HasFDerivAt f D a := by
  have hPositive : 0 < C/2/B := div_pos (half_pos hC) hB
  apply not_hasFDerivAt_of_cirConcentration D u hK hPositive hu hUpper
  let scale := fun ℓ t => t₀+ℓ^2*t
  let plateau := Icc (-1/2:ℝ) (1/2)
  have hInto {ℓ t : ℝ} (ht : t ∈ plateau) : scale ℓ t ∈ Icc (t₀-ℓ^2/2) (t₀+ℓ^2/2) := by
    constructor
    · have h := mul_le_mul_of_nonneg_left ht.1 (sq_nonneg ℓ)
      dsimp only [scale]
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg ℓ)
      dsimp only [scale]
      linarith only [h]
  have hl := eventually_cirConcentration_wholeDualNorm_ge (S := plateau)
    (fun ℓ t => P ℓ (scale ℓ t)) (fun ℓ t => R ℓ (scale ℓ t))
    (fun ℓ t => Q ℓ (scale ℓ t)) (fun ℓ t => test ℓ (scale ℓ t)) hC hM hB
    (hLead.mono fun _ h t ht => h _ (hInto ht)) (hRest.mono fun _ h t ht => h _ (hInto ht))
    (hTest.mono fun _ h t ht => h _ (hInto ht)) (hPair.mono fun _ h t ht => h _ (hInto ht))
  have hPos : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, 0 < ℓ := self_mem_nhdsWithin
  filter_upwards [hPos,hl,hBand,hInt,hResidual] with ℓ hℓ hLow hContain hi hNorm
  have hPlateau (t : ℝ) (ht : t ∈ Icc (t₀-ℓ^2/2) (t₀+ℓ^2/2)) : C/2/B/Real.sqrt ℓ ≤ ‖Q ℓ t‖ := by
    have hs : (t-t₀)/ℓ^2 ∈ plateau := by
      refine ⟨(le_div_iff₀ (sq_pos_of_pos hℓ)).mpr ?_, (div_le_iff₀ (sq_pos_of_pos hℓ)).mpr ?_⟩
      · linarith only [ht.1]
      · linarith only [ht.2]
    have he : scale ℓ ((t-t₀)/ℓ^2) = t := by dsimp only [scale]; field_simp; ring
    simpa only [he,div_div,mul_assoc] using hLow ((t-t₀)/ℓ^2) hs
  exact (cirConcentration_band_dualEnergy_ge (Q ℓ) hℓ hPositive.le hContain.1 hContain.2 hi hPlateau).trans hNorm

end DufetelleMath.MathematicalFinance
