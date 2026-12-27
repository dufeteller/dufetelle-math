/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyNegativeSobolev
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import LSV.StrongExistence.EnergyRectanglePolynomials
import DufetelleMath.MathematicalFinance.PeriodicHigherSobolev

/-! Fourier gradient identities identify the closed real Sobolev graph. -/

open MeasureTheory Filter LSV LSV.CommonMarginal
open scoped InnerProductSpace ContDiff Topology

namespace DufetelleMath.MathematicalFinance

/-- The diagonal Fourier identities for the two derivatives put the real
parts of their L² representatives in the actual periodic Sobolev graph. -/
theorem real_fourier_gradients_mem_periodicSobolevH1 {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (U X Y : RectangleState Lx Ly)
    (hX : ∀ n : Fin 2 → ℤ, ⟪rectangleFourierBasis hx hy n,X⟫_ℂ =
      (((2 * Real.pi) * (n 0 : ℝ) / Lx : ℝ) : ℂ) * Complex.I * ⟪rectangleFourierBasis hx hy n,U⟫_ℂ)
    (hY : ∀ n : Fin 2 → ℤ, ⟪rectangleFourierBasis hx hy n,Y⟫_ℂ =
      (((2 * Real.pi) * (n 1 : ℝ) / Ly : ℝ) : ℂ) * Complex.I * ⟪rectangleFourierBasis hx hy n,U⟫_ℂ) :
    let R := Complex.reCLM.compLpL 2 ((cellMeasure Lx).prod (cellMeasure Ly))
    (R U,R X,R Y) ∈ periodicSobolevH1 Lx Ly := by
  intro R
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let b := rectangleFourierBasis hx hy
  let c (n : Fin 2 → ℤ) := ⟪b n,U⟫_ℂ
  let q (s : Finset (Fin 2 → ℤ)) (V : RectangleState Lx Ly) := R (hilbertPartialSum b s V)
  let Q (s : Finset (Fin 2 → ℤ)) := (q s U, q s X, q s Y)
  have conv (V : RectangleState Lx Ly) : Tendsto (fun s => q s V) atTop (𝓝 (R V)) := by
    apply (R.continuous.tendsto V).comp
    have hp : Tendsto (fun s : Finset (Fin 2 → ℤ) => ∑ i ∈ s, ⟪b i,V⟫_ℂ • b i) atTop (𝓝 V) :=
      by simpa only [HasSum, SummationFilter.unconditional_filter, HilbertBasis.repr_apply_apply]
        using b.hasSum_repr V
    simpa only [hilbertPartialSum_apply] using hp
  have convQ : Tendsto Q atTop (𝓝 (R U,R X,R Y)) :=
    (conv U).prodMk_nhds ((conv X).prodMk_nhds (conv Y))
  let E := PeriodicRectangleL2 Lx Ly
  have hclosed : IsClosed (periodicSobolevH1 Lx Ly : Set (E × E × E)) :=
    Submodule.isClosed_topologicalClosure _
  apply hclosed.mem_of_tendsto convQ
  refine Filter.Eventually.of_forall (fun s => ?_)
  let P (z : ℝ × ℝ) := (rectanglePolynomial Lx Ly s c z).re
  obtain ⟨sP,pP⟩ := rectanglePolynomial_real_smooth_periodic hx hy s c
  let jet := smoothPeriodicSobolevTest P sP pP
  have hP (z : ℝ × ℝ) := rectanglePolynomial_real_derivatives hx hy s c z
  have eu : (q s U : ℝ × ℝ → ℝ) =ᵐ[ν] P :=
    rectangle_real_projection_represents_polynomial hx hy s U
  have ex : (q s X : ℝ × ℝ → ℝ) =ᵐ[ν] partialX P := by
    refine (rectangle_real_projection_represents_polynomial hx hy s X).mono (fun z hz => ?_)
    exact hz.trans ((congrArg (fun a => (rectanglePolynomial Lx Ly s a z).re) (funext hX)).trans (hP z).1.symm)
  have ey : (q s Y : ℝ × ℝ → ℝ) =ᵐ[ν] partialY P := by
    refine (rectangle_real_projection_represents_polynomial hx hy s Y).mono (fun z hz => ?_)
    exact hz.trans ((congrArg (fun a => (rectanglePolynomial Lx Ly s a z).re) (funext hY)).trans (hP z).2.symm)
  have ejet : Q s = jet.val := by
    apply Prod.ext
    · apply Lp.ext
      refine eu.trans ?_
      exact (MemLp.coeFn_toLp (MemLp.ae_eq eu (Lp.memLp (q s U)))).symm
    · apply Prod.ext
      · apply Lp.ext
        refine ex.trans ?_
        exact (MemLp.coeFn_toLp (MemLp.ae_eq ex (Lp.memLp (q s X)))).symm
      · apply Lp.ext
        refine ey.trans ?_
        exact (MemLp.coeFn_toLp (MemLp.ae_eq ey (Lp.memLp (q s Y)))).symm
  rw [ejet]
  exact jet.property

/-- Real Fourier gradient triples in Bochner L² lift to a single Bochner
curve in the periodic H¹ submodule. The lift keeps all three coordinates
on the common almost-everywhere set of the modal equations. -/
theorem exists_memLp_periodicSobolevH1_of_fourier {S : Type*} [MeasurableSpace S]
    (μ : Measure S) {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (U X Y : S → RectangleState Lx Ly)
    (iU : MemLp U 2 μ) (iX : MemLp X 2 μ) (iY : MemLp Y 2 μ)
    (he : ∀ᵐ s ∂μ, ∀ n : Fin 2 → ℤ,
      ⟪rectangleFourierBasis hx hy n,X s⟫_ℂ =
        (((2 * Real.pi) * (n 0 : ℝ) / Lx : ℝ) : ℂ) * Complex.I * ⟪rectangleFourierBasis hx hy n,U s⟫_ℂ ∧
      ⟪rectangleFourierBasis hx hy n,Y s⟫_ℂ =
        (((2 * Real.pi) * (n 1 : ℝ) / Ly : ℝ) : ℂ) * Complex.I * ⟪rectangleFourierBasis hx hy n,U s⟫_ℂ) :
    let R := Complex.reCLM.compLpL 2 ((cellMeasure Lx).prod (cellMeasure Ly))
    ∃ G : S → periodicSobolevH1 Lx Ly, MemLp G 2 μ ∧ ∀ᵐ s ∂μ, (G s).val = (R (U s),R (X s),R (Y s)) := by
  classical
  intro R
  let E := PeriodicRectangleL2 Lx Ly
  let V := periodicSobolevH1 Lx Ly
  let J (s : S) := (R (U s),R (X s),R (Y s))
  have iJ : MemLp J 2 μ := by
    have iu : MemLp (fun s => R (U s)) 2 μ := R.comp_memLp' iU
    have ix : MemLp (fun s => R (X s)) 2 μ := R.comp_memLp' iX
    have iy : MemLp (fun s => R (Y s)) 2 μ := R.comp_memLp' iY
    refine ((iu.norm.add ix.norm).add iy.norm).mono'
      (iu.aestronglyMeasurable.prodMk (ix.aestronglyMeasurable.prodMk iy.aestronglyMeasurable)) ?_
    exact ae_of_all _ (fun s => by
      change max ‖R (U s)‖ (max ‖R (X s)‖ ‖R (Y s)‖) ≤ ‖R (U s)‖ + ‖R (X s)‖ + ‖R (Y s)‖
      rw [max_le_iff, max_le_iff]
      refine ⟨?_, ?_, ?_⟩ <;>
        linarith [norm_nonneg (R (U s)), norm_nonneg (R (X s)), norm_nonneg (R (Y s))])
  let G (s : S) : V := if hs : J s ∈ V then ⟨J s,hs⟩ else 0
  have eg : ∀ᵐ s ∂μ, (G s).val = J s := by
    filter_upwards [he] with s hs
    have hg : J s ∈ V := real_fourier_gradients_mem_periodicSobolevH1 hx hy (U s) (X s) (Y s)
      (fun i => (hs i).1) (fun i => (hs i).2)
    simp [G, hg]
  have mG : AEStronglyMeasurable G μ := by
    have emb : Topology.IsEmbedding (fun v : V => (v : E × E × E)) :=
      Topology.IsEmbedding.subtypeVal
    exact emb.aestronglyMeasurable_comp_iff.mp
      (iJ.aestronglyMeasurable.congr (Filter.EventuallyEq.symm eg))
  have en : (fun s => ‖G s‖ₑ) =ᵐ[μ] fun s => ‖J s‖ₑ := eg.mono (fun s hs => by
    change ‖(G s).val‖ₑ = ‖J s‖ₑ
    rw [hs])
  have hnorm : eLpNorm G 2 μ = eLpNorm J 2 μ :=
    eLpNorm_congr_enorm_ae mG iJ.aestronglyMeasurable en
  have hfin : eLpNorm G 2 μ < ⊤ := by
    rw [hnorm]
    exact iJ.eLpNorm_lt_top
  exact ⟨G, hfin, eg⟩

/-- Fourier multiplier for a derivative of a one-dimensional mode. -/
noncomputable def rectangleDerivativeMultiplier (L : ℝ) (i : ℤ) : ℂ :=
  (((2 * Real.pi) * (i : ℝ) / L : ℝ) : ℂ) * Complex.I

/-- The derivative of any order of a real periodic Fourier polynomial
is the polynomial whose coefficients carry the corresponding frequency powers. -/
theorem rectanglePolynomial_real_mixedPartial {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (S : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ) (α : ℕ × ℕ) :
    mixedPartial α (fun z => (rectanglePolynomial Lx Ly S c z).re) =
      fun z => (rectanglePolynomial Lx Ly S (fun n =>
        rectangleDerivativeMultiplier Lx (n 0)^α.1 * (rectangleDerivativeMultiplier Ly (n 1)^α.2 * c n)) z).re := by
  let P (c : (Fin 2 → ℤ) → ℂ) (z : ℝ × ℝ) := (rectanglePolynomial Lx Ly S c z).re
  let f (n : Fin 2 → ℤ) := rectangleDerivativeMultiplier Lx (n 0)
  let g (n : Fin 2 → ℤ) := rectangleDerivativeMultiplier Ly (n 1)
  have Dx (c : (Fin 2 → ℤ) → ℂ) : partialX (P c) = P (fun n => f n * c n) :=
    funext fun z => (rectanglePolynomial_real_derivatives hx hy S c z).1
  have Dy (c : (Fin 2 → ℤ) → ℂ) : partialY (P c) = P (fun n => g n * c n) :=
    funext fun z => (rectanglePolynomial_real_derivatives hx hy S c z).2
  have dx (j : ℕ) (c : (Fin 2 → ℤ) → ℂ) : repeatedPartialX j (P c) = P (fun n => f n ^ j * c n) := by
    induction j with
    | zero => simp [repeatedPartialX]
    | succ j ih => rw [repeatedPartialX, ih, Dx]; simp only [pow_succ', mul_assoc]
  have dy (j : ℕ) (c : (Fin 2 → ℤ) → ℂ) : repeatedPartialY j (P c) = P (fun n => g n ^ j * c n) := by
    induction j with
    | zero => simp [repeatedPartialY]
    | succ j ih => rw [repeatedPartialY, ih, Dy]; simp only [pow_succ', mul_assoc]
  change repeatedPartialX α.1 (repeatedPartialY α.2 (P c)) = P _
  rw [dy, dx]

/-- Modal derivative identities at any integer order realize the actual
periodic Sobolev graph by Fourier truncation of the original field. -/
theorem real_fourier_derivatives_mem_periodicSobolevHn {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (s : ℕ) (U : RectangleState Lx Ly) (D : PeriodicDerivativeIndex s → RectangleState Lx Ly)
    (hD : ∀ (α : PeriodicDerivativeIndex s) (n : Fin 2 → ℤ), ⟪rectangleFourierBasis hx hy n, D α⟫_ℂ =
      rectangleDerivativeMultiplier Lx (n 0)^(α.val.1 : ℕ) *
        (rectangleDerivativeMultiplier Ly (n 1)^(α.val.2 : ℕ) * ⟪rectangleFourierBasis hx hy n, U⟫_ℂ)) :
    let R := Complex.reCLM.compLpL 2 ((cellMeasure Lx).prod (cellMeasure Ly))
    (fun α => R (D α)) ∈ periodicSobolevHn Lx Ly s := by
  intro R
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let b := rectangleFourierBasis hx hy
  let c (n : Fin 2 → ℤ) := ⟪b n,U⟫_ℂ
  let F (S : Finset (Fin 2 → ℤ)) (α : PeriodicDerivativeIndex s) := R (hilbertPartialSum b S (D α))
  have conv : Tendsto F atTop (𝓝 (fun α => R (D α))) := by
    apply tendsto_pi_nhds.mpr
    intro α
    apply (R.continuous.tendsto (D α)).comp
    have hp : Tendsto (fun S : Finset (Fin 2 → ℤ) => ∑ n ∈ S, ⟪b n,D α⟫_ℂ • b n) atTop (𝓝 (D α)) :=
      by simpa only [HasSum, SummationFilter.unconditional_filter, HilbertBasis.repr_apply_apply]
        using b.hasSum_repr (D α)
    simpa only [hilbertPartialSum_apply] using hp
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto conv
  refine Filter.Eventually.of_forall (fun S => ?_)
  let P (z : ℝ × ℝ) := (rectanglePolynomial Lx Ly S c z).re
  let u : smoothPeriodicFunctions Lx Ly := ⟨P, rectanglePolynomial_real_smooth_periodic hx hy S c⟩
  have e (α : PeriodicDerivativeIndex s) : (F S α : ℝ × ℝ → ℝ) =ᵐ[ν]
      mixedPartial ((α.val.1 : ℕ),(α.val.2 : ℕ)) P := by
    refine (rectangle_real_projection_represents_polynomial hx hy S (D α)).mono fun z hz => ?_
    exact hz.trans ((congrArg (fun c' => (rectanglePolynomial Lx Ly S c' z).re) (funext (hD α))).trans
      (congrFun (rectanglePolynomial_real_mixedPartial hx hy S c ((α.val.1 : ℕ),(α.val.2 : ℕ))) z).symm)
  have eqJet : F S = smoothPeriodicHigherSobolevJet Lx Ly s u := by
    funext α
    exact Lp.ext ((e α).trans (smoothPeriodicHigherSobolevJet_coe Lx Ly s u α).symm)
  rw [eqJet]
  exact subset_closure (LinearMap.mem_range_self _ u)

/-- The Fourier derivative identities lift finite derivative tuples of L²
coefficient fields to a single Bochner L² field in the real Sobolev graph.
Each coordinate agrees almost everywhere with the real projection of the
supplied spectral derivative. -/
theorem exists_memLp_periodicSobolevHn_of_fourier {S : Type*} [MeasurableSpace S]
    (μ : Measure S) {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (s : ℕ)
    (U : S → RectangleState Lx Ly) (D : PeriodicDerivativeIndex s → S → RectangleState Lx Ly)
    (iD : ∀ α, MemLp (D α) 2 μ)
    (he : ∀ᵐ t ∂μ, ∀ (α : PeriodicDerivativeIndex s) (n : Fin 2 → ℤ),
      ⟪rectangleFourierBasis hx hy n, D α t⟫_ℂ = rectangleDerivativeMultiplier Lx (n 0) ^ α.val.1.val *
        (rectangleDerivativeMultiplier Ly (n 1) ^ α.val.2.val * ⟪rectangleFourierBasis hx hy n, U t⟫_ℂ)) :
    let R := Complex.reCLM.compLpL 2 ((cellMeasure Lx).prod (cellMeasure Ly))
    ∃ G : S → periodicSobolevHn Lx Ly s, MemLp G 2 μ ∧ ∀ᵐ t ∂μ, ∀ α, (G t).val α = R (D α t) := by
  classical
  intro R
  let E := PeriodicDerivativeIndex s → PeriodicRectangleL2 Lx Ly
  let V := periodicSobolevHn Lx Ly s
  let J (t : S) (α : PeriodicDerivativeIndex s) := R (D α t)
  have iJ : MemLp J 2 μ := MemLp.of_eval (fun α => R.comp_memLp' (iD α))
  let G (t : S) : V := if ht : J t ∈ V then ⟨J t, ht⟩ else 0
  have eg : ∀ᵐ t ∂μ, (G t).val = J t := by
    filter_upwards [he] with t ht
    have hg : J t ∈ V := real_fourier_derivatives_mem_periodicSobolevHn hx hy s (U t) (fun α => D α t) ht
    dsimp only [G]
    rw [dite_eq_left hg]
  have emb : Topology.IsEmbedding (fun v : V => (v : E)) := Topology.IsEmbedding.subtypeVal
  have mG : AEStronglyMeasurable G μ := emb.aestronglyMeasurable_comp_iff.mp
    (iJ.aestronglyMeasurable.congr (Filter.EventuallyEq.symm eg))
  have eN : (fun t => ‖G t‖ₑ) =ᵐ[μ] fun t => ‖J t‖ₑ := eg.mono (fun t ht => by
    change ‖(G t).val‖ₑ = ‖J t‖ₑ
    rw [ht])
  have nG : eLpNorm G 2 μ = eLpNorm J 2 μ := eLpNorm_congr_enorm_ae mG iJ.aestronglyMeasurable eN
  have hfin : eLpNorm G 2 μ < ⊤ := by
    rw [nG]
    exact iJ.eLpNorm_lt_top
  exact ⟨G, hfin, eg.mono (fun _ ht α => congrFun ht α)⟩


end DufetelleMath.MathematicalFinance
