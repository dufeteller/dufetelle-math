# Couverture des quatre textes de calibration LSV

Les quatre versions totalisent **49 résultats numérotés reliés à des preuves Lean**. Les deux articles anglais en comptent 25. Chaque théorème, corollaire, proposition et lemme est compté une fois par texte, même si sa preuve est commune aux deux versions. Les parties (i) et (ii) sont regroupées dans le décompte.

| Texte | Théorèmes | Corollaires | Propositions | Lemmes | Résultats reliés |
| --- | ---: | ---: | ---: | ---: | ---: |
| Calibration LSV, existence faible et forte, V5 | 1 | 1 | 2 | 4 | 8/8 |
| Calibration LSV avec facteur CIR sans condition de Feller | 4 | 1 | 4 | 7 | 16/16 |
| Exact Calibration of Local Stochastic Volatility Models | 1 | 1 | 2 | 4 | 8/8 |
| Exact Calibration of Local Stochastic Volatility Models with a CIR Factor | 3 | 2 | 6 | 6 | 17/17 |
| **Total** | **9** | **5** | **14** | **21** | **49/49** |

Ce pourcentage mesure la couverture des énoncés numérotés. Les remarques, les exemples et les équations intermédiaires sont hors décompte. La correspondance avec les articles est une lecture mathématique. Lean vérifie les énoncés formels avec leurs hypothèses. Certaines preuves passent par des versions conditionnelles, intégrées ou plus générales, et un résultat peut mobiliser plusieurs déclarations.

## Citer les résultats

Les numéros anglais renvoient à [l’article général, version 1.1](https://doi.org/10.5281/zenodo.25661614)
et à [l’article CIR, version 1.0](https://doi.org/10.5281/zenodo.25671893).
Les résultats propres au texte français gardent leur numérotation distincte.
Pour retrouver la référence à partir d’un nom Lean complet, voir le
[guide de citation](../science/BIBLIOGRAPHY.md).

## Modèle général

La numérotation est commune à la V5 et à la version anglaise. Les noms ci-dessous sont relatifs à `LSV.Calibration.V5`. Le [guide V5](CALIBRATION_V5.md) détaille les hypothèses (H), (L) et (C), les conditions d’autonomie et d’unicité du facteur, ainsi que les applications ajoutées dans le texte anglais.

| Deux versions | Résultat | Entrées Lean |
| --- | --- | --- |
| Théorème 1 | Existence faible et calibration exacte | [`weak_existence`](../LSV/Calibration/V5/Theorem.lean) |
| Corollaire 1 | Réalisation forte pour un facteur autonome | [`strong_existence`](../LSV/Calibration/V5/Theorem.lean) |
| Proposition 1 | Loi cible et contrôle du score | [`Target.price_density`](../LSV/Calibration/V5/JointDensity.lean), [`Target.scalar_proposition`](../LSV/Calibration/V5/ScalarProposition.lean) |
| Proposition 2 | Optimalité, unicité et énergie | [`Stage.optimality`](../LSV/Calibration/V5/Gibbs.lean), [`Stage.continuous_solution`](../LSV/Calibration/V5/Continuity.lean) |
| Lemme 1 | Comparaison à plusieurs échelles | [`multiscale_comparison`](../LSV/Calibration/V5/Multiscale.lean) |
| Lemme 2 | Estimation des coefficients, sous forme conditionnelle | [`Bounds.coefficient_control`](../LSV/Calibration/V5/Coefficients.lean) |
| Lemme 3 | Contrôle de la valeur optimale à l’origine | [`Start.entry`](../LSV/Calibration/V5/InitialEnergy.lean) |
| Lemme 4 | Régularité logarithmique pour la loi sélectionnée | [`Sequence.Limit.log_regular`](../LSV/Calibration/V5/LogRegularity.lean) |

## Facteur CIR

Les noms sont relatifs à `LSV.Calibration.CIR`. Un tiret indique qu’une ligne est propre à une version. Le [guide CIR](CALIBRATION_CIR.md) détaille les hypothèses de moment, les conditions sur la corrélation et les seuils de régularité. La comparaison et l’unicité en anglais portent sur un **champ de moyenne conditionnelle fixé**. La question de l’unicité entre deux champs différents reste ouverte dans cette formalisation.

| Français | Anglais | Résultat | Entrées Lean |
| --- | --- | --- | --- |
| Théorème 1 | Théorème 1(ii) | Existence faible et énergie pondérée | [`weak_existence`](../LSV/Calibration/CIR/WeakEnergy.lean) |
| — | Théorème 1(i) | Existence faible avec premier moment du facteur | [`FirstMoment.theorem_one_i`](../LSV/Calibration/CIR/FirstDensity.lean) |
| Théorème 2(i) | Théorème 2(i) | Réalisation forte sous (T) | [`strong_time_score`](../LSV/Calibration/CIR/StrongTimeScore.lean), [`Extension.theorem_two_i`](../LSV/Calibration/CIR/FixedExistence.lean) |
| Théorème 2(ii) | Théorème 2(ii) | Régularité spatiale, seuil amélioré en anglais | [`strong_holder`](../LSV/Calibration/CIR/StrongHolder.lean), [`Extension.theorem_two_ii`](../LSV/Calibration/CIR/GainExistence.lean) |
| Théorème 3 | — | Critères pour une loi pondérée | [`Reference.Curve.theorem_three`](../LSV/Calibration/CIR/CurveWeightedCriteria.lean) |
| Théorème 4 | — | Construction sous le critère dynamique (M) | [`Regularization.theorem_four`](../LSV/Calibration/CIR/TheoremFour.lean) |
| — | Théorème 3 | Existence forte sous une condition de moment positif | [`Extension.theorem_three`](../LSV/Calibration/CIR/MassExistence.lean) |
| Corollaire 1 | Corollaire 1 | Dérivée bornée en temps ou seconde en espace | [`strong_regular`](../LSV/Calibration/CIR/Corollary.lean), [`Extension.corollary_one`](../LSV/Calibration/CIR/FixedExistence.lean) |
| — | Corollaire 2 | Critère direct de moment | [`Extension.corollary_two`](../LSV/Calibration/CIR/DirectCriterion.lean) |
| Proposition 1 | Proposition 1 | Obstruction à la trace nulle | [`FactorEquation.trace`](../LSV/Calibration/CIR/SmallBall.lean) |
| Proposition 2 | Proposition 5 | Dérivée temporelle de la densité qui n’est pas une mesure | [`Wave.proposition_two`](../LSV/Calibration/CIR/WaveObstruction.lean) |
| Proposition 3 | Proposition 6 | Divergence à énergie bornée et extension höldérienne | [`Wave.proposition_three`](../LSV/Calibration/CIR/LayerObstruction.lean), [`Wave.proposition_six`](../LSV/Calibration/CIR/HolderObstruction.lean) |
| Proposition 4 | — | Deux marginales exactes, trois critères en défaut | [`Coupling.proposition_four`](../LSV/Calibration/CIR/CouplingTheorem.lean) |
| — | Proposition 2 | Normalisation unique et optimalité | [`Slice.root`](../LSV/Calibration/CIR/Partition.lean), [`Slice.optimality`](../LSV/Calibration/CIR/Optimality.lean), [`Stage.maximum`](../LSV/Calibration/CIR/Projection.lean) |
| — | Proposition 3 | Gain issu de la marginale du facteur | [`Regularization.Family.proposition_three`](../LSV/Calibration/CIR/GainExistence.lean) |
| — | Proposition 4 | Unicité pour un champ de moyenne conditionnelle prescrit | [`Reference.Curve.proposition_four`](../LSV/Calibration/CIR/PrescribedMean.lean) |
| Lemme 1 | Lemme 1 | Compensation au bord et contrôle de la moyenne inverse | [`Profile.inverse_mean_bound`](../LSV/Calibration/CIR/Profile.lean), [`Profile.compensation`](../LSV/Calibration/CIR/Compensation.lean), [`Profile.integrated_error`](../LSV/Calibration/CIR/EdgeLimit.lean) |
| Lemme 2 | Lemme 2 | Recouvrement et estimation intérieure pour tout $1<p<\infty$ | [`DensityWindow.estimate_fifteen`](../LSV/Calibration/CIR/DensityCover.lean), [`InteriorLp.estimate_sixteen`](../LSV/Calibration/CIR/InteriorLp.lean) |
| Lemme 3 | — | Conditions suffisantes pour (T) | [`Fisher.lemma_three`](../LSV/Calibration/CIR/TemporalTransport.lean) |
| — | Lemme 3 | Flux lissé à toute échelle réelle | [`Morrey.lemma_three_all`](../LSV/Calibration/CIR/FluxAllScales.lean) |
| Lemme 4 | — | Estimation sous le critère de flux (6.3) | [`Flux.lemma_four`](../LSV/Calibration/CIR/FluxEstimate.lean) |
| Lemme 5 | Lemme 6 | Comparaison par approximation | [`Reference.Curve.comparison`](../LSV/Calibration/CIR/CurveCriterion.lean), [`Reference.Curve.lemma_six`](../LSV/Calibration/CIR/PrescribedMean.lean) |
| Lemme 6 | Lemme 4 | Règle de chaîne homogène, puis extension à plusieurs masses | [`Chain.lemma_six`](../LSV/Calibration/CIR/ChainLog.lean), [`Quadratic.Construction.lemma_four`](../LSV/Calibration/CIR/HomogeneousChain.lean) |
| Lemme 7 | Lemme 5 | Approximation du logarithme de la densité | [`LogApprox.lemma_seven`](../LSV/Calibration/CIR/LogApproximation.lean), [`LogApprox.lemma_five`](../LSV/Calibration/CIR/LogLemmaFive.lean) |

Le lemme 2 CIR associe deux preuves. La première traite le recouvrement et les rapports de densités. La seconde donne l’estimation intérieure (3.4) et (16) pour tout réel $1<p<\infty$ sur la classe de flux réguliers des textes. Les constantes sont uniformes à tailles et marges fixées. Le client [gradient_three_halves](../verification/CIRAxioms.lean) en teste l’application sous l’exposant d’énergie.

## Vérification

Les clients [V5Axioms](../verification/V5Axioms.lean) et [CIRAxioms](../verification/CIRAxioms.lean) parcourent les déclarations importées des deux familles et contrôlent leurs dépendances axiomatiques transitives. L’audit admet seulement `propext`, `Classical.choice` et `Quot.sound`.

~~~sh
lake build VerificationImports
lake env lean verification/V5Axioms.lean
lake env lean verification/CIRAxioms.lean
~~~
