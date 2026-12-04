# Existence forte calibrée — chapitre 15

Branche locale `strong-existence-ch15`, fondée sur le commit public
`ff2d52d71f5edb9b86afe3f438263cc272e57ca6`, qui correspond au kit v0.7.
Lean `4.34.0` et Mathlib `5ed2965256430c3649e86755f9576b54eca72435`.
La cible `LSV.StrongExistence` rassemble les résultats du chapitre.
Le lemme 15.3 est démontré à partir des identités faibles et des
estimations conditionnelles de fibre. La réalisation forte du témoin
canonique à facteur OU est démontrée sous les hypothèses locales
de comparaison de la proposition 15.4. L'application aux familles
sélectionnées par les théorèmes d'existence des chapitres précédents
reste à établir.

## Résultats intégrés

| Partie | Modules | Portée établie |
| --- | --- | --- |
| Désintégration | `Foundations/Probability/ConditionalDuplication.lean`, `ConditionalDuplicationMarginals.lean`, `ConditionalPastKernel.lean`, `ConditionalJointPast.lean` | Loi jointe de chaque projection, égalité presque sûre des deux inputs avec l'input commun, noyau du passé indépendant du futur, concentration sur un graphe si le couplage est diagonal. |
| Compatibilité | `ConditionalDuplicationTransport.lean`, `ContinuousPathPastFuture.lean`, `VectorFutureIndependence.lean`, `VectorPathConditionalCoupling.lean`, `RelativeCompletionPullback.lean`, `LSV/StrongExistence/CanonicalCoupling.lean` | Coordonnées inversibles sur les sous-espaces de chemins, indépendance de tout le futur vectoriel à partir des incréments successifs, même loi de couplage pour chaque temps, adaptation des projections et indépendance dans la filtration jointe relativement complétée. |
| Décodeur | `Foundations/Probability/ConditionalPastFactor.lean` | Sous diagonalité et compatibilité source, le même décodeur borélien a des facteurs qui n'utilisent que les coordonnées du passé, à chaque temps modulo les ensembles négligeables. |
| Bruits « facteur d'abord » | `LSV/StrongExistence/OrthogonalBrownianIncrements.lean`, `FactorFirstRotation.lean`, `CanonicalFactorFirstNoise.lean` | Rotation par deux intégrales bornées construites sur le même espace. Le facteur conserve son conducteur original. Les accroissements du vecteur ont une loi gaussienne produit et sont indépendants du passé commun de la filtration source. Les compensateurs mixtes avec les deux conducteurs originaux sont établis. |
| Équations canoniques « facteur d'abord » | `LSV/StrongExistence/StoppedCrossCompensator.lean`, `BracketIntegralDecomposition.lean`, `FactorFirstStoppedPrice.lean`, `FactorFirstPrice.lean`, `CanonicalFactorFirstSDE.lean` | Les intégrales du log-prix contre les deux bruits sont construites sur les arrêts du témoin et recollées. Leur somme égale l'intégrale du log-prix originale simultanément à tout temps. L'équation du facteur garde son intégrale d'origine. Le théorème prend le même `OriginalSDEPathLaw`, avec sa densité et son moment conditionnel. |
| Prix exponentiel | `LSV/StrongExistence/CanonicalExponentialPriceBracket.lean`, `CanonicalExponentialPriceCross.lean`, `CanonicalExponentialPriceIntegral.lean`, `CanonicalExponentialFactorFirst.lean` | Le prix centré satisfait l'équation d'Itô effective sans moment initial. Le crochet a pour densité `exp(2X) a_eff`. Le produit avec la martingale du log-prix a pour compensateur la primitive de `exp(X) a_eff`. Après rotation, le prix est la somme des intégrales contre les deux bruits du même témoin. |
| Couplage des deux EDS | `LSV/StrongExistence/CanonicalCouplingBrownian.lean`, `CanonicalFactorFirstCoupling.lean`, `CanonicalExponentialFactorFirstCoupling.lean` | Les deux projections satisfont les équations du log-prix, du prix exponentiel et du facteur avec les mêmes bruits browniens et le même état initial, dans la filtration jointe relativement complétée. Le produit des deux bruits y est une martingale. Chaque projection garde la loi faible d'origine et donc ses marginales. |
| Décodeur et réalisation sur une base prescrite | `LSV/StrongExistence/CanonicalCouplingDecoder.lean`, `CanonicalFactorFirstRealization.lean` | Sous diagonalité, un seul décodeur borélien réalise la loi complète et admet des facteurs du passé. Sur une base portant la même loi des entrées, il transporte les trois intégrales, les équations et l'identité des bruits prescrits. |
| Loi des entrées | `LSV/StrongExistence/VectorBrownianInputLaw.lean` | Le même état initial en loi et les mêmes lois des accroissements vectoriels déterminent la loi jointe d'entrée sur les espaces de chemins. L'indépendance de l'état initial et du chemin bruit est déduite des filtrations. |
| Transport d'Itô | `LSV/StrongExistence/FiniteEnergyPullback.lean`, `BracketEnergyPullback.lean`, `StoppedBracketPullback.lean`, `BracketIntegralMartingale.lean`, `LocalUnitClockPullback.lean` | Transport des limites et de la mesure de crochet sous une application adaptée qui préserve la loi. Le certificat local complet, avec ses arrêts, est reconstruit dans la filtration cible dès que le conducteur brownien prescrit y coïncide avec le conducteur transporté. |
| Lemme 15.3 | `LSV/StrongExistence/ConditionalMomentSobolev.lean`, `ConditionalMomentSections.lean`, `ReciprocalMomentBudget.lean`, `Foundations/Analysis/MixedSobolevPrimitiveClosure.lean` | Le moment à dérivée faible donne des sections absolument continues de son inverse-racine. Les bornes pondérées et le minorant de la marginale donnent les deux estimations de (15.10) avec `s = 2β/(1+β)`. La convergence presque partout des moments suffit à construire un représentant conjointement mesurable de la limite et de sa dérivée et à conserver les estimations. La preuve utilise le liminf de l'énergie par les quotients de différences. |
| Moment et marginale de la famille sélectionnée | `LSV/StrongExistence/CanonicalConditionalMomentConvergence.lean`, `ConditionalMomentLocalQuotient.lean`, `CanonicalPriceMarginal.lean` | La convergence forte des moments non normalisés et des marginales produit une sous-suite commune. Le quotient converge presque partout vers le moment complété de la même loi. Un minorant local de la marginale fournit toutes les intégrabilités de l'identité faible du moment. Le mélange gaussien du prix limite donne une borne supérieure sur chaque tranche de temps strictement positifs. |
| Représentants et intégrales | `LSV/StrongExistence/PriceMarginalRepresentative.lean` | Une modification borélienne sur un ensemble négligeable en temps et prix conserve les coefficients le long des trajectoires sous des marginales absolument continues. Les intégrales effectives, les arrêts et les compensateurs sont préservés dans la filtration relativement complétée. |
| Différence des prix arrêtés | `LSV/StrongExistence/LocalPriceDifference.lean`, `ExponentialPriceDifference.lean` | Sur une seule suite d'arrêts, la différence des prix est une martingale. Son crochet exact est la somme des carrés des différences de coefficients contre les deux conducteurs. |
| Domination de (15.11) | `LSV/StrongExistence/FactorFirstPricePrefactor.lean`, `MaximalPriceBracketBudget.lean`, `SobolevPriceBracket.lean`, `CanonicalSobolevPriceBracket.lean` | Les hypothèses sur les coefficients bornent le préfacteur et sa pente spatiale. L'amplitude des sections est dans `L²` en temps et le maximal de la pente fournit la borne intégrable le long d'un prix. Les deux coefficients de départ coïncident avec ceux construits à partir du représentant Sobolev sur l'occupation des deux prix. |
| Contraction et diagonalité | `LSV/StrongExistence/StoppedPriceContraction.lean`, `PricePathDiagonal.lean`, `CanonicalSobolevPriceDiagonal.lean` | La formule d'Itô en espérance donne la contraction de la différence bornée. Pour un facteur réel commun, la diagonalité suit des hypothèses locales du livre, avec les arrêts communs construits par sorties successives. Le passage au temps zéro intervient après la régularisation de la valeur absolue. |
| Sommes et reste de Taylor | `LSV/StrongExistence/ContinuousMartingaleTaylorRemainder.lean`, `ContinuousMartingaleExpectedTaylor.lean`, `ContinuousClockDensitySums.lean` | Le reste cubique tend vers zéro en espérance. Les termes pondérés convergent en espérance contre la densité du crochet sans majoration uniforme de sa vitesse par une constante. |
| Réalisation à facteur OU | `LSV/StrongExistence/FactorFirstOrnsteinUhlenbeck.lean`, `CanonicalOrnsteinUhlenbeckRealization.lean` | L'unicité de l'intégrale à coefficient constant et celle de l'équation intégrale scalaires donnent un facteur commun. La marginale du prix vient de la densité jointe sélectionnée. Le couplage diagonal donne une réalisation adaptée sur une base prescrite, avec les deux intégrales de prix, l'intégrale du facteur et la loi de chemins d'origine. Le contrôle local (15.10) du même moment est requis. |
| Entrées de la branche Zhang | `LSV/StrongExistence/RealFactorZhangBounds.lean` | Les coefficients réels d'origine fournissent les bornes locales `L⁴ₜL⁴ᵧ` de la dérive et de la dérivée faible de la diffusion, un représentant spatial uniformément lipschitzien et localement elliptique, la condition sous-critique et la borne du générateur de `1+y²`. |

Le calcul de reconstruction par sommes cumulées et l'indépendance successive
ont été généralisés au cas vectoriel dans `Foundations/Probability`. Les
fichiers `LSV/FiniteIncrementReconstruction.lean` et
`LSV/InitialIndependentIncrements.lean` conservent leurs imports historiques.
Les résultats génériques sur les incréments quadratiques et leur orthogonalité
sont désormais dans `Foundations/Probability`. Les anciens chemins
`LSV/MartingaleQuadraticIncrement.lean` et `LSV/QuadraticPartitionOrthogonality.lean`
restent utilisables.

## Contrôles et réutilisation

- V07 `build.py` et `triage.py` ont produit les diagnostics initiaux. Les
  corrections d'inférence des espaces mesurables, de signatures Mathlib et de
  dépliage des applications de noyaux sont consignées dans `v07-y2-initial`
  et `v07-coupling-05` dans le dossier voisin `strong-existence-work`.
- `condDistrib_ae_eq_of_measure_eq_compProd` et `condDistrib_comp` fournissent
  l'unicité de la désintégration et l'image des noyaux conditionnels.
  Le transport du bruit réutilise la caractérisation de Lévy scalaire et
  l'unicité de la loi par ses fonctions caractéristiques.
- `LSV.actual_conditional_moment_weak_derivative` donne déjà la formule du
  moment conditionnel original, avec des intégrabilités explicites à déduire
  des estimations du témoin sélectionné. Les preuves de section réutilisent
  `centered_dissipation`, `weighted_cauchy_schwarz` et le Hölder de Mathlib.
- Le transport réutilise `IsUniformGridItoIntegral.pullback` et le certificat
  `IsFiniteEnergyItoIntegral` en complétant le cas de densité de crochet
  variable.
- La compilation ciblée des modules intégrés est dans
  `ch15-sobolev-ou-final-checked.log`. L'audit `ch15-sobolev-ou-final-axioms.log`
  contrôle 187 énoncés avec les seuls axiomes standards `propext`,
  `Classical.choice` et `Quot.sound`.

## Obligations scientifiques et reprise

1. Instancier le lemme 15.3 sur les approximations sélectionnées du livre.
   Obtenir le minorant uniforme de `qₙ` sur les intervalles intérieurs.
   Relier l'identité faible locale et les estimations d'énergie à la
   sous-suite de `pₙ, qₙ, Mₙ` dont la convergence des moments est déjà
   démontrée. Produire ainsi (15.10) pour la loi sélectionnée.
2. Étendre le raccord d'Itô et la réalisation de 15.4 de la loi canonique
   au témoin faible spécifié dans le livre. Pour le profil positif, construire
   les arrêts qui épuisent l'intérieur du domaine du facteur, puis appliquer
   la comparaison avec le même moment et la même marginale.
3. Déduire l'application exp–OU aux données des chapitres d'existence en
   instanciant le lemme 15.3 et les bornes locales. Compléter la branche Zhang
   avec la régularité parabolique mixte, les estimations de Krylov, la formule
   d'Itô–Krylov et la transformation de Zvonkin. Assembler ensuite les profils
   réel et positif de la proposition 15.5.

Les interfaces et les obligations restantes sont consignées dans
`strong-existence-work/obstacles/Chapitre15-obligations.md`.
