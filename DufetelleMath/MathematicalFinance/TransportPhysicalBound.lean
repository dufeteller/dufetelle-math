import DufetelleMath.MathematicalFinance.TransportProgram
import DufetelleMath.MathematicalFinance.TwoTimeCellExtraction

/-! Lift a rational outer transport bound to genuine probability laws on continuous fixings. -/

open MeasureTheory
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Optimization TwoTimeCellMoments

/-- View an instrument given by affine pieces at the two fixings as a path payoff. -/
def MarginalPieces.toPayoff {R I J : Type*} (p : MarginalPieces R I J) : PayoffPieces R I J :=
  ⟨p.firstConstant, p.firstSlope, fun _ => p.lastConstant, fun _ => p.lastSlope⟩

namespace TransportProgram

variable {B H I J Q S : Type*} [Fintype B] [Fintype H] [Fintype I] [Fintype J]
  [DecidableEq B] [DecidableEq H] [DecidableEq I] [DecidableEq J] [Fintype Q] [Fintype S]

omit [Fintype H] [DecidableEq H] [DecidableEq I] [DecidableEq J] in
private theorem modelPrice_toPayoff (D : TwoTimeCellMoments ℝ H I J)
    (p : MarginalPieces ℝ I J) (h : H) :
    modelPrice D p.toPayoff h = marginalPrice D p h := by
  simp only [modelPrice, marginalPrice, MarginalPieces.toPayoff, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm (f := fun i j => p.lastConstant j * D.mass h i j),
    Finset.sum_comm (f := fun i j => p.lastSlope j * D.moment h i j)]
  simp only [Finset.mul_sum]

/-- Compatibility records the physical values, so that a right-hand endpoint belongs to
its own half-open cell even when the payoff jumps there. -/
def Compatible (first : HalfOpenPartition I) (last : HalfOpenPartition J)
    (p : PayoffPieces ℝ I J) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ i j x y, x ∈ first.cell i → y ∈ last.cell j →
    f x y = p.constant i + p.initialSlope i * x + (p.terminalConstant i j + p.terminalSlope i j * y)

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Real weak duality applies to all physical laws satisfying the quotes and signals.
Common blocks preserve equality of the initial and terminal marginal measures. -/
theorem exists_feasible_of_laws (T : TransportProgram ℝ B H I J Q S)
    (first : HalfOpenPartition I) (last : HalfOpenPartition J)
    (hfirst : T.initialCell = first.cell) (hlast : T.terminalCell = last.cell)
    (rep : B → H) (μ : H → Measure Ω) [∀ h, IsProbabilityMeasure (μ h)] (X Y : H → Ω → ℝ)
    (hx : ∀ h, Measurable (X h)) (hy : ∀ h, Measurable (Y h))
    (hiX : ∀ h, Integrable (X h) (μ h)) (hiY : ∀ h, Integrable (Y h) (μ h))
    (hnX : ∀ h, 0 ≤ᵐ[μ h] X h) (hnY : ∀ h, 0 ≤ᵐ[μ h] Y h)
    (hmean : ∀ h, ∫ ω, Y h ω ∂μ h = 1)
    (hM : ∀ h, (μ h)[Y h | MeasurableSpace.comap (X h) inferInstance] =ᵐ[μ h] X h)
    (hcommon : ∀ h, let k := rep (T.block h)
      (μ h).map (X h) = (μ k).map (X k) ∧ (μ h).map (Y h) = (μ k).map (Y k))
    (quote : Q → ℝ → ℝ → ℝ) (signal : S → H → ℝ → ℝ → ℝ) (payoff : H → ℝ → ℝ → ℝ)
    (hq : ∀ q, Compatible first last (T.quote q).toPayoff (quote q))
    (hs : ∀ s h, Compatible first last (T.signal s h) (signal s h))
    (hp : ∀ h, Compatible first last (T.payoff h) (payoff h))
    (hband : ∀ b q, let h := rep b
      (T.quoteBand b q).Contains (∫ ω, quote q (X h ω) (Y h ω) ∂μ h))
    (hobs : ∀ s, (T.signalBand s).Contains (∑ h, ∫ ω, signal s h (X h ω) (Y h ω) ∂μ h)) :
    ∃ v, T.linearProblem.Feasible v ∧
      dot T.linearProblem.objective v = ∑ h, ∫ ω, payoff h (X h ω) (Y h ω) ∂μ h := by
  let D := ofLaws first.cell last.cell first.index last.index X Y μ
  have hcX (h : H) : ∀ᵐ ω ∂μ h, X h ω ∈ first.cell (first.index (X h ω)) :=
    (hnX h).mono fun _ hω => first.mem_index hω
  have hcY (h : H) : ∀ᵐ ω ∂μ h, Y h ω ∈ last.cell (last.index (Y h ω)) :=
    (hnY h).mono fun _ hω => last.mem_index hω
  have hD : D.Valid := ofLaws_valid _ _ _ _ _ _ _ hx hy first.measurable_index last.measurable_index
    hiX hiY hcX hcY hmean hM
  have hc (h : H) := ofLaws_common_moments first.cell last.cell first.index last.index X Y μ
    h (rep (T.block h)) (hx h) (hx _) (hy h) (hy _) first.measurable_index last.measurable_index
    (hiY h) (hiY _) (hM h) (hM _) (hcommon h).1 (hcommon h).2
  have hint (h : H) (p : PayoffPieces ℝ I J) (f : ℝ → ℝ → ℝ)
      (hf : Compatible first last p f) :
      ∫ ω, f (X h ω) (Y h ω) ∂μ h = modelPrice D p h :=
    ofLaws_integral_payoff _ _ _ _ _ _ _ h (hx h) (hy h)
      first.measurable_index last.measurable_index (hiX h) (hiY h) (hcX h) (hcY h) (hM h) p f hf
  have hf (b : B) (q : Q) :
      (T.quoteBand b q).Contains (marginalPrice D (T.quote q) (rep b)) := by
    rw [← modelPrice_toPayoff, ← hint _ _ _ (hq q)]
    exact hband b q
  have hg (s : S) : (T.signalBand s).Contains (∑ h, modelPrice D (T.signal s h) h) := by
    simp_rw [← hint _ _ _ (hs s _)]
    exact hobs s
  refine ⟨D.transportVector rep, feasible_transportVector rep hD hfirst hlast first.nonnegative
    last.nonnegative
    (fun h => (hc h).1) (fun h => (hc h).2.1) (fun h => (hc h).2.2.1)
    (fun h => (hc h).2.2.2) hf hg, ?_⟩
  rw [objective_transportVector rep hD hlast]
  exact Finset.sum_congr rfl fun h _ => (hint h _ _ (hp h)).symm

omit [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- An accepted rational dual bounds the signed price on every represented family of
physical laws. The feasibility witness is produced by `exists_feasible_of_laws`. -/
theorem verifyUpper_sound_for_laws (T : TransportProgram ℚ B H I J Q S)
    {certificate : UpperCertificate (TransportRows B H I J Q S) ℚ} {bound : ℚ}
    (hcert : T.linearProblem.verifyUpper certificate bound = true)
    (μ : H → Measure Ω) (X Y : H → Ω → ℝ) (payoff : H → ℝ → ℝ → ℝ)
    (hphysical : ∃ v, T.toReal.linearProblem.Feasible v ∧
      dot T.toReal.linearProblem.objective v = ∑ h, ∫ ω, payoff h (X h ω) (Y h ω) ∂μ h) :
    (∑ h, ∫ ω, payoff h (X h ω) (Y h ω) ∂μ h) ≤ (bound : ℝ) := by
  obtain ⟨v, hv, he⟩ := hphysical
  rw [← he, ← T.linearProblem_toReal]
  rw [← T.linearProblem_toReal] at hv
  exact T.linearProblem.verifyUpper_sound_real hcert hv

end TransportProgram

end DufetelleMath.MathematicalFinance
