import DufetelleMath.StochasticCalculus

open MeasureTheory Set Lean Elab Command
open DufetelleMath.Probability DufetelleMath.StochasticCalculus

run_cmd do
  let models := (← getEnv).allImportedModuleNames.filter fun name => (`LSV).isPrefixOf name
  unless models.isEmpty do
    throwError m!"The drift product client loaded LSV modules: {models.toList}"

-- The integrated square rule also works from the right endpoint to the left.
example (m g : ℝ → ℝ) (hg : IntervalIntegrable g volume 3 2)
    (hm : ∀ t ∈ uIcc (3 : ℝ) 2, m t = m 3 + ∫ s in (3 : ℝ)..t, g s) :
    m 2 ^ 2 - m 3 ^ 2 = ∫ s in (3 : ℝ)..2, 2 * m s * g s :=
  DufetelleMath.Analysis.integrated_square_identity hg hm

-- Pathwise compensation uses the cross-term integrals on each sample path.
example {a b : ℝ} (hab : a ≤ b) {Ω : Type*}
    (M N U V c : Icc a b → Ω → ℝ) (u : Ω) (t : Icc a b)
    (hU : IntegrableOn (fun s => progressiveRealExtension hab U s u) (Ioc a b))
    (hV : IntegrableOn (fun s => progressiveRealExtension hab V s u) (Ioc a b))
    (hc : IntegrableOn (fun s => progressiveRealExtension hab c s u) (Ioc a b))
    (hUN : IntegrableOn (fun s => progressiveRealExtension hab U s u *
      progressiveRealExtension hab N s u) (Ioc a t.1))
    (hVM : IntegrableOn (fun s => progressiveRealExtension hab V s u *
      progressiveRealExtension hab M s u) (Ioc a t.1)) :
    M t u * N t u - progressivePrimitive hab c t u =
      driftAddedRawProduct hab M N U V c t u -
        martingalePrimitiveProduct hab N U t u - martingalePrimitiveProduct hab M V t u :=
  driftCorrectedProduct_eq hab M N U V c u t hU hV hc hUN hVM

#check @DufetelleMath.Analysis.integrated_equation_absolutelyContinuous
#check @DufetelleMath.Analysis.integrated_product_identity
#check @DufetelleMath.Analysis.setIntegral_primitive_product
#check @progressivePrimitive_continuous
#check @progressivePrimitive_product
#check @driftCorrectedProduct_martingale
