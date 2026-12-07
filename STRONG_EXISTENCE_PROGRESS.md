# Existence forte calibrée — chapitre 15

Historique de la certification conservée au commit `7395b5d`.
Le [registre scientifique](science/CATALOGUE.md) et le [suivi 2.0](V2_PROGRESS.md)
documentent l’état de préparation actuel.

La branche locale `strong-existence-ch15-general` poursuit le travail
d’existence forte commencé sur `strong-existence-ch15`. Le commit
`f797d39` certifie le lemme 15.3, la proposition 15.4 en log-prix sur
une base faible arbitraire et les deux profils généraux de la proposition
15.5. Le commit `73cf405` ajoute la proposition 15.7 et son audit de
535 déclarations. La présente reprise couvre aussi les propositions
15.1 et 15.2, les résultats entropiques et leurs conséquences
stochastiques au §15.9.

Lean `4.34.0` et Mathlib `5ed2965256430c3649e86755f9576b54eca72435`
sont les versions épinglées utilisées pour la validation.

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

## Dépendances certifiées de la proposition 15.5 du livre v0.21

Les deux classes ont la même structure de preuve. Les branches
analytiques en parallèle portent sur le coefficient de prix et le
facteur scalaire, puis se rejoignent dans la réalisation de 15.4.

| Dépendance | Profil réel (H1)–(H5) | Profil positif (P1)–(P4) |
| --- | --- | --- |
| Loi faible sélectionnée | `calibrated_weak_existence` et le même `OriginalSDEPathLaw`, avec la loi initiale (11.8). | `positive_factor_calibrated_weak_existence_core` et le même `PositiveFactorWeakSolution`, avec la loi de (14.7) ou un point positif et le seuil $\nu>\max(1,\gamma+\omega)$. |
| Intégrales pour 15.4 | `OriginalSDEPathLaw.exists_specified_factor_first` donne les équations de prix exponentiel et de facteur sur le même espace canonique. | `PositiveFactorWeakSolution.exists_specified_factor_first` donne les deux intégrales de prix après rotation en gardant la loi physique et le conducteur du facteur. |
| Marginales approchées pour 15.3 | `scalarClassicalDensity_centered_strip_lower` combine le budget du score scalaire et la convergence uniforme des intégrales contre un nombre fini de tests continus. `periodicEntropyFamily_marginal_lower_of_scalar` identifie le minorant à la marginale de la densité jointe recentrée réellement sélectionnée. | `periodicScalarPriceDensity_common` identifie les données scalaires périodiques entre les troncatures extérieures. `periodic_price_marginal_uniform_tail` donne un minorant commun à la queue intérieure pour tous ces indices. |
| Moments et sous-suite de 15.3 | `exists_conditional_moment_strip_extraction` conserve le minorant, le moment inverse et la dissipation sur le même raffinement où le vrai quotient converge vers le moment de la loi sélectionnée. | `exists_periodic_conditional_moment_diagonal` combine les deux étages avec les mêmes budgets et la convergence du vrai quotient normalisé. Les troncatures concernent le facteur et préservent la marginale initiale de prix. |
| Dérivée et énergie de 15.3 | `conditional_moment_reciprocal_strip_sobolev` donne les sections absolument continues et les deux estimations de (15.10). La preuve applique (15.9) à ces mêmes densités via `reciprocalPriceSourceFibre_periodic_budget` et les moments primitifs de (13.47). | `normalized_moment_reciprocal_strip_sobolev` donne les mêmes conclusions pour tout $\beta>1$ tel que $\beta\gamma<\nu$. `periodic_variance_interior_partialX_zero` annule le terme (15.9) sur l’intervalle de test dès que la cellule est assez grande. Le moment normalisé est celui qui intervient dans le quotient de prix. |
| Unicité scalaire du facteur | `real_factor_pathwiseUnique` applique l’unicité sur les compacts au représentant lipschitzien de la diffusion. `scalar_factor_occupation_ae_before_interval_exit` établit l’accord de ce représentant le long de chaque solution d’origine. Les intégrales d’Itô restent celles des solutions comparées. | `PositiveFactorWeakSolution.positive_factor_pathwiseUnique` utilise directement les bornes de (P1)–(P2) et l’exhaustion de $(0,+∞)$ par les intervalles réciproques. |
| Préfacteur de prix et réalisation | `real_logVariance_price_lipschitz` transmet les bornes de la dérivée de (H4) depuis les approximations vers les sections continues d’origine. `real_factor_calibrated_strong_realization` assemble ce préfacteur, le moment sélectionné et les conclusions de l’existence faible. | `normalized_price_prefactor_local_bounds` utilise (P3) pour la borne variancielle locale. `positive_factor_calibrated_strong_realization` utilise la loi faible positive, le seuil original $\nu>\max\{1,\gamma+\omega\}$ et conserve la régularité de la même densité. |
| Unicité de la solution calibrée | `HasPathwiseUniquenessIn` compare deux solutions du même coefficient, à donnée initiale et bruits communs, dans la classe à marginale de prix prescrite. | Même conclusion sur le domaine strictement positif. |

### Lemme 15.3 et temps initial

Sur $J=[-R-1,R+1]$ avec $R>0$ et pour tout $0<s\le t\le T$,
il faut obtenir un représentant conjointement borélien $F$ de
$M^{-1/2}$, absolument continu en espace presque partout en temps, et
sa dérivée borélienne $D$. Pour $p=2\beta/(1+\beta)>1$, établir

$$
\mathop{\rm ess\,sup}_{u\in(s,t]}\int_J |F(u,x)|^p\,dx < \infty,
\qquad
\int_s^t \left(\int_J |D(u,x)|^p\,dx\right)^{2/p}du < \infty.
$$

Cette fermeture est établie sur $(\delta,T]$ pour tout $\delta>0$
et se restreint à chaque $(s,t]$ avec $0<s<t\le T$. Les
représentants et leur dérivée sont conjointement boréliens et les
sections sont absolument continues presque partout en temps.
Le minorant porte sur la queue des densités approchées utilisées
dans la preuve, tandis que le budget de dissipation et la convergence
du moment portent sur les mêmes indices. Pour le profil positif,
le changement de coordonnées préserve le moment normalisé calculé
avec la densité sélectionnée. La normalisation déterministe s’annule
dans le coefficient du prix.

Une Dirac initiale peut rendre la marginale singulière en $t=0$.
La comparaison s'applique d'abord entre deux temps positifs, puis
l'égalité initiale et la continuité des prix arrêtés donnent le
passage à zéro. L'entrée du décodeur conserve la loi du couple
initial complet, y compris si ses composantes sont dépendantes.

### Unicité scalaire et choix de preuve

Le seuil du théorème 1.3 de Zhang est strictement vérifié pour
$p=q=4$, car en dimension un $1/4 + 2/4 < 1$. Son application demande
de formaliser les estimations de Krylov, la régularité parabolique en
normes mixtes, le changement de variable de Zvonkin et la formule
d'Itô–Krylov. La version multidimensionnelle ne sert pas au chapitre.

La voie scalaire à tester en priorité combine le maximum de deux
solutions avec l'unicité des marginales pour l'équation de
Fokker–Planck à dérive bornée. Elle traite les troncatures elliptiques
nécessaires aux deux profils et utilise l'arsenal de résolvante déjà
formalisé. La particularité du chapitre est une diffusion localement
lipschitzienne et elliptique, plus forte que la seule hypothèse
d'intégrabilité de sa dérivée dans Zhang. Cette voie ne requiert
aucune dérivée spatiale de la dérive.

1. `scalar_fokkerPlanck_with_drift_probability_curve_unique`
   certifie l’unicité de la courbe des marginales pour une variance
   borélienne bornée et uniformément elliptique et une dérive
   borélienne bornée. `scalar_curve_occupation_with_drift_exists_L2_density`
   déduit de l’équation une densité d’occupation borélienne $L^2$ sur
   tout $(0,T]$, sous une loi initiale arbitraire. Le contrôle
   est indépendant du lissage de la loi. Les tests de résolvante,
   l’identité de l’énergie et Gronwall sont certifiés.
2. `scalar_maximum_generator_integral_tendsto` passe à la limite
   dans le générateur du maximum lissé. Le terme de courbure
   est majoré par $L^2\varepsilon$ lorsque $L$ est la constante de
   Lipschitz de la diffusion. Aux points d’égalité des chemins,
   les évaluations de la dérive coïncident. Cette étape accepte une
   dérive borélienne. `scalar_maximum_weak_equation_of_smooth_tests`
   déduit l’équation faible du maximum des identités d’Itô en
   espérance pour les tests lissés. `scalar_paths_ae_eq_of_maximum_forward_equation`
   déduit alors l’égalité presque sûre des chemins.
   `smoothScalarMaximum_expected_ito_bounded_pair` certifie Itô
   en espérance pour les tests du maximum lissé, avec le
   compensateur croisé. `scalarMaximum_expected_ito_bounded_pair`
   passe au maximum. `local_scalar_pair_compensator_at_common_stop`
   dérive le produit des amplitudes arrêtées à partir des intégrales
   locales contre le même brownien. `scalar_maximum_expected_ito_common_stop`
   identifie le générateur du maximum avant l’arrêt commun.
3. `finite_scalar_integral_at_bounded_stop` récupère les deux intégrales
   d’origine et leur compensateur à un arrêt borné où les amplitudes
   sont bornées. L’arrêt peut être choisi indépendamment de la suite
   de localisation du certificat initial.
4. `scalar_interior_occupation_exists_L2_density` récupère une densité
   $L^2$ sur l’intervalle ouvert. Les lois absorbées peuvent avoir
   des atomes aux extrémités. `scalar_absorbing_forward_laws_equal`
   ferme l’identité d’énergie du cumul spatial et applique Gronwall
   sous ellipticité intérieure.
5. `scalar_absorbing_maximum_expected_test` raccorde le maximum après
   le premier arrêt. Si une trajectoire sort au bord inférieur, le
   maximum peut suivre l’autre. Au bord supérieur, il est absorbé.
   Les prolongements sont sélectionnés par des événements observables
   au premier arrêt. L’unicité des marginales absorbées identifie
   les trajectoires jusqu’à leur sortie commune.
6. `scalar_factor_ae_eq_until_interval_exit` accepte une loi initiale
   arbitraire. Sur les événements où le point initial est hors du
   compact, l’arrêt vaut zéro et les valeurs initiales coïncident.
   `scalarFactorPathwiseUniqueIn_of_compact_bounds` passe à l’horizon
   par exhaustion du domaine. Les bornes des coefficients peuvent
   être formulées sur un ensemble de temps de mesure pleine.

Cette preuve scalaire établit les unicités du facteur utilisées
pour la proposition 15.5 par les équations en avant avec absorption.
Les résultats analytiques de Zhang restent disponibles dans la
bibliothèque.

### Portée des résultats

Le passage canonique de 15.4 est certifié sur
`JointFactorPaths T = VectorPath T × VectorPath T`. Le premier chemin
porte l’état et le second porte la paire brownienne. La filtration
observe leurs deux passés. La preuve reconstruit les intégrales à partir
de leur énergie finie le long des trajectoires et les identifie sur la
base faible par unicité. Chaque copie conditionnelle conserve la loi
jointe avec les entrées. Le décodeur réalise cette même loi sur la base
demandée, à partir de la loi initiale jointe et des entrées browniennes.

`specified_scalar_price_density` déduit la majoration de la marginale
prescrite sur chaque bande de temps positif par (H1) et unicité de
l’équation scalaire en avant. La loi initiale jointe peut être
arbitraire. `proposition154_exponential` combine cette majoration,
(15.10), les bornes locales du préfacteur et l’unicité scalaire pour la
réalisation et l’unicité restreinte à cette marginale. La rotation
`arbitrary_exponential_factor_first_rotation` accepte les deux bruits
corrélés sur la base faible d’origine.

La rotation scinde aussi l’intégrale d’origine du log-prix contre
le brownien de prix en deux intégrales dans la représentation facteur
d’abord. `HasFactorFirstLogPriceEquation.transport` transfère ces
intégrales, leur dérive et l’identité en log-prix jusqu’à la base forte
pour le même couple état et bruits. `proposition154_exponential`
fournit cette conclusion de transport dès que la source possède
l’équation en log-prix.

La formule d’Itô exponentielle est certifiée par
`IsContinuousLocalUnitClockItoIntegral.exponential_price`. Le certificat
local du log-prix donne l’énergie finie presque sûrement. Sur chaque
arrêt, les sommes martingales convergent en moyenne quadratique,
les écarts entre les carrés des accroissements et le crochet tendent
vers zéro en moyenne, et la continuité avec variation bornée du
crochet arrêté suffit pour l’erreur de Taylor. Si
$X_t=X_0+J_t-\frac12\int_0^t k_s^2\,ds$ avec $J=\int k\,dW$,
l’intégrale d’Itô de $e^X k$ est $e^{X_t}-e^{X_0}$ simultanément
sur l’horizon presque sûrement.

La déclaration `OriginalLSVCoefficientValues.proposition154` part de
l’équation faible d’origine en log-prix et de l’identité de calibration
conditionnelle sur la même base. Le lemme `conditional_ratio_of_positive`
établit l’intégrabilité et la moyenne conditionnelle du quotient par
troncature de l’inverse du moment. Les tests d’Itô compacts de
`expected_log_price_test` permettent de projeter l’équation en avant
depuis le temps zéro. `calibrated_log_price_marginal` identifie ainsi
la marginale scalaire à partir du processus faible.

La rotation conserve le brownien du facteur et le décodeur réalise
l’équation (15.6) sur la base prescrite. L’unicité trajectorielle est
certifiée parmi les solutions en log-prix qui ont le même état initial,
les mêmes bruits et cette marginale scalaire, avec le moment conditionnel
fixé. La borne de corrélation concerne le domaine du facteur, et la
complétion relative de la filtration est construite dans la preuve.

Le transport du décodeur préserve la loi jointe des chemins, le
moment conditionnel sélectionné, la calibration, le caractère
martingale du prix et la régularité fournie par le théorème faible.
L’unicité non linéaire entre lois qui sélectionnent des moments
différents constitue une question distincte. Les corollaires
`exp_ou_calibrated_strong_realization` et
`heston_calibrated_strong_realization` appliquent les deux profils
sans reprendre la preuve de comparaison. Le corollaire Heston
garde la signature initiale faible et la loi physique issue du noyau
positif. Le profil positif inclut aussi le départ ponctuel
`positive_factor_calibrated_strong_realization_point`.

### Validation du jalon local

La compilation ciblée inclut `LSV.StrongExistence`,
`LSV.MainTheorems.CalibratedWeakExistence` et
`LSV.MainTheorems.HestonCalibratedWeakExistence` sur les versions épinglées.
Le fichier [Chapter15Axioms.lean](verification/Chapter15Axioms.lean),
exécutable avec `lake env lean verification/Chapter15Axioms.lean`,
audite 535 déclarations distinctes, dont les 500 du jalon de (15.26)
et les 446 du jalon du lemme 15.6,
les 439 de `f797d39`, les 419 de `0a86cb5`,
les 406 de `e20dbdf`, les 388 de `2f991f8`, les 345 de `7ba9046`
et les 187 du jalon historique incluses dans ce total.
Les seuls axiomes affichés sont `propext`, `Classical.choice` et `Quot.sound`.

Le contrôle `PriceInverseRootLocalSobolev` de la réalisation
générique est certifié pour le moment de chaque loi sélectionnée.
`price_inverse_root_local_sobolev` utilise le minorant des
approximations pour la fermeture et la majoration de la marginale
limite pour la comparaison réelle.
`exists_normalized_price_inverse_root_local_sobolev` donne un
exposant strictement supérieur à un et une densité qui représente
la marginale de prix de la même loi physique dans le profil positif.

#### Lemme 15.3 générique

`conditional_moment_sobolev_of_centered_energies` prend les identités
faibles centrées et les trois budgets de la bande, sur les mêmes fibres
conditionnelles et marginales. Les inégalités de Cauchy–Schwarz et de
Jensen établissent les majorations intermédiaires. Le lemme
`exists_normalized_conditional_density_kernel` identifie le noyau
à $p_n/q_n$ sur les fibres de masse finie et strictement positive et
établit le passage du budget joint au budget conditionnel.

Le minorant commun et le budget inverse impliquent par Fatou que le
moment limite est strictement positif presque partout sur la même
sous-suite. Les deux profils utilisent cette fermeture sur leurs
approximations déjà sélectionnées. La clause de la densité limite
directe est formalisée par
`conditional_moment_sobolev_of_limiting_density`.

#### Proposition 15.5 en log-prix

Les déclarations terminales sont
`LSV.OriginalLSVCoefficientValues.real_factor_calibrated_strong_log_realization`
et `LSV.PositiveFactor.positive_factor_calibrated_strong_log_realization`.
Le profil positif couvre la loi initiale jointe originale et, via
`positive_factor_calibrated_strong_log_realization_point`, le départ
ponctuel. Le témoin, la calibration et la régularité restent ceux de
l'existence faible. La rotation utilise les mêmes bruits pour les
équations en prix et en log-prix. Le décodeur conserve la loi des
chemins et les entrées browniennes. Dans le profil positif, l'équation
en log-prix utilise le moment conditionnel original du témoin et
l'identité qui annule la normalisation déterministe dans le quotient.

L'unicité en log-prix est certifiée pour le moment fixé dans la classe des
solutions à marginale de prix prescrite. Les résultats publics antérieurs
en prix exponentiel restent disponibles.

#### Unicité en loi à moment fixé

`fixed_moment_weak_uniqueness_at_price_curve` établit l’égalité des lois du
couple de trajectoires continues (log-prix, facteur) sur deux bases faibles
quelconques. La première solution fournit le moment calibré $M$. La seconde
résout les équations corrélées avec ce même $M$. Leur loi initiale jointe est
commune et leurs marginales de log-prix coïncident avec la courbe prescrite
$q$ pour presque tout temps de $(0,T]$.

La continuité des deux courbes de marginales prolonge leur égalité à
$[0,T]$. La rotation sur la première base fournit un espace canonique
portant les entrées communes. La proposition 15.4 y réalise les deux lois
et son unicité trajectorielle identifie les chemins presque sûrement.

#### Lemme 15.6 et comparaison de deux moments

Les équations (15.13) à (15.17) du livre v0.21, pages 169–170, sont
formalisées dans [Lemma156.lean](LSV/StrongExistence/Lemma156.lean). La
fibre périodique est représentée par $(0,L_y]$ avec la mesure de Lebesgue
non normalisée. Les fonctions de $L^2$ et la variance bornée sont prises
modulo l’égalité presque partout. Le théorème `hasFDerivAt_flux` identifie
la dérivée du quotient exact à $q$ fixé sur tout $L^2$. La coercivité de
`lemma156_coercivity` porte sur les directions d’intégrale nulle, avec la
constante signée du livre.

Pour $p_i=qπ_i$, `lemma156_comparison` établit (15.15)–(15.17) et la borne
$|M_1-M_2|\le (1+δ)\sqrt{L_y}\,\|p_1-p_2\|_2/q_*$.
La constante de (15.16) est uniforme sur toutes les variances vérifiant
(15.12) et tous les $q\ge q_*>0$. L’identité supplémentaire
`flux_difference_eq_tangent` donne exactement
$\Phi_q(p_1)-\Phi_q(p_2)=(M_2/M_1)T_{p_2}(p_1-p_2)$.

#### Proposition 15.7 — unicité des densités

`LSV.CommonMarginal.proposition157_on_cylinder` certifie la proposition
15.7 du livre v0.21 sur le rectangle périodique avec $ρ=0$. Les deux
solutions de (15.18) portent la même densité initiale $p_0$. Chaque
équation conserve son flux calibré et son moment conditionnel $M_i$.
La conclusion est l’égalité presque partout des densités et l’égalité
des courbes de lois à chacun des temps de $[0,T]$. L’ellipticité en prix
est requise sur le cylindre fermé. Le prolongement lisse qui sert à
construire la solution scalaire coïncide avec le coefficient original
sur ce cylindre. Voir [l’énoncé final](LSV/StrongExistence/Proposition157.lean).

`scalar_marginal_from_forward` projette (15.18) sur le cercle des prix.
`projected_marginal_eq_classical` identifie ensuite, pour toute solution
de la classe du livre, sa marginale et sa dérivée faible en prix aux
deux jets de la solution classique du lemme 13.4. La preuve réutilise
l’identité d’énergie périodique pour l’équation scalaire linéaire et
obtient la trace initiale par les moments des lois étroitement
continues. La minoration de la marginale et la borne de
$|\partial_x q/q|$ sont uniformes sur tout $[0,T]$, temps initial
inclus. Voir [l’identification scalaire](LSV/StrongExistence/Proposition157Scalar.lean).

`calibrated_flux_weak_H1_price` prouve (15.23) en $L^2$ pour une variance
borélienne. La différence donne (15.24). La borne du reste utilise
seulement la régularité supplémentaire de $p_2$. La condition (15.21)
est représentée par un majorant $g\in L^2(0,T)$, qui peut être le
supremum essentiel du livre. Les courants sont dans $L^2$ par la borne
uniforme des densités conditionnelles et les dérivées faibles de
(15.19). Voir [le flux](LSV/StrongExistence/Proposition157Marginal.lean).

`forward_difference_zero_trace` soustrait les équations de départ
après intégration par parties périodique. Les moments des courbes de
lois donnent la trace nulle de la différence à $t=0$.
`real_divergence_to_rectangle` transporte (15.25) aux mêmes représentants
$L^2$ que ceux des gradients et des courants calibrés.
`uniqueness_of_calibrated_divergence` applique alors le lemme 15.6 pour
obtenir (15.26). L’énergie absolument continue s’annule sur $[0,T]$
par Gronwall. La continuité étroite donne l’égalité des lois à chaque
temps, y compris les deux extrémités. Voir
[l’équation de différence](LSV/StrongExistence/Proposition157Assembly.lean),
[le passage au rectangle](LSV/StrongExistence/Proposition157Bridge.lean) et
[l’énergie](LSV/StrongExistence/Proposition157Divergence.lean).


### Suite du chapitre 15 — entropie relative

La base de ce chantier est le commit `73cf405`, avec la proposition 15.7
complète et 535 déclarations auditées. L’import complet de
`LSV.StrongExistence` compile sur la version Lean épinglée. L’audit
transitif du chapitre couvre 1156 déclarations distinctes et relève
uniquement `propext`, `Classical.choice` et `Quot.sound`. La preuve $L^2$
de 15.7 mutualise le passage entre les tests distributionnels, les flux
et l’identité d’énergie. La comparaison par entropie relative traite
aussi les corrélations non nulles et les grandes variations de variance.

La vérification de non-régression `scripts/verify.sh` a réussi sur Lean
`v4.34.0` et Mathlib `5ed2965256430c3649e86755f9576b54eca72435`.
Le rapport local de vérification est `verification/local/summary.json`.
La compilation et l’audit de `LSV.StrongExistence` sont contrôlés
séparément avec `VerificationImports` et `verification/Chapter15Axioms.lean`.

Le contrôle des déclarations publiées a détecté des écarts dus au
déplacement antérieur de lemmes probabilistes et à la généralisation des
lemmes de reconstruction et d’indépendance. Les déclarations historiques
sur $\mathbb R$ sont rétablies par spécialisation des preuves génériques.
Les neuf signatures qui avaient déclenché le contrôle concordent de nouveau
avec les empreintes historiques, sans changer le référentiel.

| Résultat | Dépendances et état |
| --- | --- |
| 15.10, solutions classiques positives | `LSV.ClassicalCalibratedPeriodicSolution.proposition1510` certifie l’unicité sur le cylindre fermé sous les hypothèses du livre. Les deux moments conditionnels sont calculés séparément. La projection identifie la marginale commune par l’unicité scalaire, puis l’identité de courants donne (15.30). La compacité fournit les bornes comparatives à partir des coefficients lisses et des jets classiques. Pinsker, la coercivité et Gronwall donnent l’égalité ponctuelle des deux densités sur le tore à tout temps. Voir [Proposition1510.lean](LSV/StrongExistence/Proposition1510.lean). |
| 15.12, limites de Fourier | [Le lemme](LSV/StrongExistence/Lemma1512.lean) certifie les conditions de la définition 15.11 sur chaque limite de la construction périodique du chapitre 13. `lemma1512` donne les bornes $L^2$ de la densité et des dérivées faibles de sa racine, la borne $L^\infty$ de l’entropie et (15.35), avec le terme initial. `lemma1512_law` identifie la même courbe de probabilité étroitement continue, la loi initiale, la marginale prescrite à chaque temps et l’équation faible avec son moment conditionnel. |
| 15.13, unicité faible–forte | [`proposition1513`](LSV/StrongExistence/Proposition1513General.lean) donne (15.37) avec le coefficient $B(t)$ du livre pour une solution admissible arbitraire dont la marginale initiale coïncide avec celle du comparateur. La projection de l’équation calibrée donne la marginale classique, y compris si certaines fibres de la version faible ont une masse nulle. Avec égalité des densités initiales, `proposition1513_weak_strong_uniqueness` donne l’égalité presque partout des densités et celle des lois à chaque temps. Le [corollaire Fourier](LSV/StrongExistence/Proposition1513Fourier.lean) identifie chaque limite et donne la convergence forte $L^1$ de la suite interne entière. |
| 15.14, classe énergétique | [L’identité sur le cylindre fermé](LSV/StrongExistence/EnergyLemma1514.lean) construit l’entrée de 13.4 à partir du coefficient du livre. Le [prolongement](LSV/StrongExistence/SmoothPeriodicCylinderExtension.lean) conserve exactement les tranches de prix, y compris aux bords, ainsi que la positivité et la périodicité. Pour la même marginale et le même moment $M$, Lean déduit $m=\partial_x\log M\in L^2$, $\partial_t p\in L^2_t H^{-1}$ par le [courant de divergence](LSV/StrongExistence/EnergyNegativeSobolev.lean), la continuité $L^2$ avec trace $p_0$, (15.40), (15.41) et l’identité conditionnelle. L’[identité centrée](LSV/StrongExistence/EnergyEntropyAdmissibility.lean) donne l’égalité dans (15.35), avec le terme initial. Elle implique l’admissibilité et l’égalité des densités et des lois à chaque temps par 15.13 en présence du comparateur classique et de la même densité initiale. La variante $mp\in L^2$ de la remarque 15.15 alimente le même calcul. Le [critère de redémarrage](LSV/StrongExistence/EntropyInitialGronwall.lean) formalise la condition suffisante de la remarque 15.16 le long d’une suite de temps décroissant vers zéro. |
| 15.2, réalisation triangulaire | [L’estimation (15.7)](LSV/StrongExistence/TriangularSobolevPriceModulus.lean) vient de Cauchy–Schwarz sur les sections de $\log M$, des minorants locaux de $a,v,M$ et du module carré de la corrélation (15.5). La [comparaison arrêtée](LSV/StrongExistence/TriangularHalfHolderComparison.lean) donne l’unicité trajectorielle dès le temps zéro par le même test lisse de la valeur absolue, sans imposer une marginale de prix aux solutions comparées. [L’énoncé en log-prix](LSV/StrongExistence/TriangularLogRealization.lean) part de la loi faible sur sa base d’origine, construit les entrées browniennes indépendantes et transporte ses intégrales, sa loi jointe et son état initial. Il couvre le cas où le facteur ne permet pas de reconstruire le bruit à partir des états seuls grâce au [couplage état–bruits](LSV/StrongExistence/TriangularStrongRealization.lean). Le [budget de redémarrage (15.8)](LSV/StrongExistence/TriangularRestartEnergy.lean) donne les deux estimations de fibre, l’estimation optimale sans dépendance de $v$ en prix et la version borélienne $H^1$ sur l’intervalle translaté. Le [redémarrage stochastique](LSV/StrongExistence/TriangularEquationRestart.lean) transporte l’état, les deux intégrales locales et le crochet croisé sur la base de départ. Le [théorème de réalisation à temps positif](LSV/StrongExistence/TriangularRestartRealization.lean) applique (15.8) à ce même processus et conserve la loi jointe au temps de redémarrage, la loi des trajectoires et le moment conditionnel. |
| 15.1, moment fixé et drift unilatéral | [La proposition sur le plan](LSV/StrongExistence/Proposition151.lean) donne la réalisation forte à partir d’une base faible arbitraire, l’unicité trajectorielle sur une base commune et l’unicité en loi à état initial joint prescrit. La [rotation prix-en-premier](LSV/StrongExistence/FixedMomentPriceFirstRotation.lean) préserve la loi faible. Les [bornes compactes](LSV/StrongExistence/FixedMomentPlanarCoefficients.lean) découlent de (15.2) et (15.3). L’[identité quadratique](LSV/StrongExistence/OneSidedPlanarComparison.lean) garde le produit signé avec le drift et le [crochet](LSV/StrongExistence/StoppedTwoDriverComparison.lean) des deux bruits après le même arrêt. La réalisation conserve le même moment conditionnel. Sur le tore, le [relèvement adapté](LSV/StrongExistence/PeriodicPathLift.lean) préserve l’état initial dans le rectangle fondamental et les [équations des deux coordonnées](LSV/StrongExistence/PeriodicTwoDriverEquation.lean). La [réalisation périodique calibrée](LSV/StrongExistence/PeriodicCalibratedLawUniqueness.lean) conserve la loi et le moment sur une base prescrite. La [rotation périodique](LSV/StrongExistence/PeriodicCorrelatedRotation.lean) construit les deux bruits indépendants de (15.1) à partir des bruits corrélés originaux. |
| 15.7, régularité sur le cylindre fermé | [`proposition157_closed_cylinder`](LSV/StrongExistence/Proposition157.lean) construit l’entrée de 13.4 avec les coefficients d’origine. La régularité de $a,\eta,b$ est requise sur $[0,T]$. Les prolongements utilisés dans la preuve y coïncident avec ces trois coefficients et préservent les densités, leurs dérivées faibles et leurs lois. |
| Unicité en loi à moment fixé | `fixed_moment_weak_uniqueness_at_price_curve` donne l’égalité des lois des trajectoires (log-prix, facteur) à moment fixé et courbe de prix prescrite, sous les entrées de 15.4. La [proposition 15.1](LSV/StrongExistence/Proposition151.lean) donne l’unicité en loi à état initial joint prescrit sous (15.2) et (15.3). |
| §15.9, passage de l’unicité des densités aux lois stochastiques | Le [raccord des lois normalisées](LSV/StrongExistence/PeriodicNormalizedLaw.lean) transfère leur égalité aux observations toriques des solutions stochastiques. Le [raccord des moments](LSV/StrongExistence/PeriodicConditionalLaw.lean) conserve les mêmes intégrales sur l’occupation commune. Les [conclusions stochastiques](LSV/StrongExistence/PeriodicCalibratedLawUniqueness.lean) donnent l’égalité des lois de trajectoires et l’indistinguabilité à état initial et bruits communs. |
| §15.9, comparateur classique positif | Le [moment du comparateur](LSV/StrongExistence/ClassicalMomentFixedRegularity.lean) satisfait (15.3). La [superposition](LSV/StrongExistence/PeriodicClassicalWeakLaw.lean) construit une loi sur chemins dont chaque loi à un temps est celle de la densité classique. Le [calcul de la moyenne conditionnelle](LSV/StrongExistence/PeriodicClassicalCalibration.lean) identifie exactement le quotient de (15.27). La [réalisation forte](LSV/StrongExistence/PeriodicClassicalStrongLaw.lean) conserve le même moment et ces mêmes lois sur une base brownienne prescrite. L’[unicité de la loi sur chemins](LSV/StrongExistence/PeriodicEntropyCorrelatedUniqueness.lean) applique 15.13 à un compétiteur entropique de même densité initiale, puis raccorde ses intégrales stochastiques en utilisant l’égalité des moments sur l’occupation commune. |

La [quadrature temporelle](LSV/StrongExistence/ActualFullEntropyDiscreteLimit.lean)
conserve la trace exacte à $t=0$. La
[semi-continuité](LSV/StrongExistence/ActualEntropyQuadraticLimit.lean)
garde le terme mixte de corrélation. Les champs signés convergent
faiblement sur la même limite et sont identifiés là où la densité est
positive. Les deux sources convergent fortement en $L^2$ et s’annulent
aux zéros de la densité. Les [identités de champs](LSV/StrongExistence/ActualEntropyBookFields.lean)
raccordent les représentants de la preuve aux expressions du livre.
Les tests de temps doivent être non négatifs sur $[0,T]$, ce qui autorise
les tests de bord à dérivée non nulle en zéro. Le moment et son logarithme
ont les dérivées faibles périodiques de (15.34) pour la même densité.
Le terme de source de (15.33) est absorbé avec les coefficients $\alpha/4$
et $\alpha/2$ une fois les quatre restes contrôlés. Voir
[l’inégalité d’absorption](LSV/StrongExistence/RelativeEntropyAbsorption.lean).
L’[exemple périodique 15.9](LSV/StrongExistence/PeriodicUniquenessExample.lean)
est certifié. La densité uniforme est stationnaire, sa marginale et son
moment conditionnel valent un, et son gradient de prix est nul. La
proposition 15.7 donne l’unicité dans la classe $P=2$ pour cette loi
initiale, avec la constante de coercivité du livre strictement supérieure
à $0{,}78$.

[Les estimations de fibre](LSV/StrongExistence/WeakRelativeFibreRate.lean)
contrôlent les quatre restes de (15.30) à partir des hypothèses
primitives. Les [contrôles des courants](LSV/StrongExistence/WeakRelativeEntropyControls.lean)
fournissent les intégrabilités à partir de la classe de Fisher et de la
marginale. Le [bilan initial](LSV/StrongExistence/WeakRelativeEntropyRate.lean)
conduit à l’estimation de Gronwall après intégration en $x$ et en temps.

L’[unicité scalaire distributionnelle en $L^2$](LSV/StrongExistence/PeriodicScalarDistributionUniqueness.lean)
s’applique avec la seule trace initiale faible de la densité. Pour la
différence $r$ des marginales, l’[inverse périodique
du premier ordre](LSV/StrongExistence/PeriodicFirstOrderInverse.lean) pose
$w_x+w=2r$. Les moments spatiaux du flux intégré en temps satisfont
l’équation de divergence avec la trace initiale de $r$. L’identité
d’énergie périodique et l’ellipticité annulent $r$. Le passage conserve
le flux calibré et la marginale de la solution de départ.


Les [jets temporels aux bords](LSV/StrongExistence/SmoothBoundaryTimeJets.lean)
sont les dérivées unilatérales du coefficient sur le cylindre. Leurs
sections restent lisses et périodiques en prix. Les [estimations de
dilatation](LSV/StrongExistence/SmoothTimeScaledSeries.lean) permettent de
choisir une même suite de supports temporels décroissants pour assurer
la convergence de la série de prolongement à tout ordre. Les jets sont identifiés aux deux bords et le prolongement positif et
périodique coïncide avec $a$ sur tout $[0,T]$.

Le point de contrôle comprenant le lemme 15.14 et la formulation en log-prix
de la proposition 15.2 a compilé en 6 217 tâches. Les 1 199 déclarations
auditées dépendent exclusivement de `propext`, `Classical.choice` et
`Quot.sound`. `scripts/verify.sh` a validé les contrôles de non-régression
sur ce point.

La version plane de la proposition 15.1 a été vérifiée sur un point de
contrôle de 6 228 tâches. L’audit y couvre 1 224 déclarations, exclusivement
avec `propext`, `Classical.choice` et `Quot.sound`. `scripts/verify.sh`
a validé les contrôles historiques sur ce point.

Le point de contrôle avec le redémarrage de la proposition 15.2 et la
rotation périodique a compilé en 6 265 tâches. L’audit des 1 285
déclarations relève exclusivement `propext`, `Classical.choice` et
`Quot.sound`. Le contrôle `scripts/verify.sh` s’est terminé sans anomalie.


La superposition périodique utilise une seule sous-suite des lois
d’Euler gaussiennes. Le [défaut adjoint par pas](LSV/StrongExistence/PeriodicLinearEulerDefects.lean)
est $o(h)$ avec deux dérivées spatiales continues. L’estimation tient
compte du terme d’ordre $h^2$ du second moment de l’incrément. La
[même limite](LSV/StrongExistence/PeriodicLinearSuperposition.lean)
porte les marginales prescrites sur le tore et les cinq martingales
du générateur figé, dont les crochets reconstruisent les intégrales
d’Itô des coefficients du livre.

Les conclusions d’unicité non linéaire concernent les classes de
comparaison périodiques de 15.7, 15.10, 15.13 et 15.14, avec le
comparateur qui figure dans leur énoncé. L’unicité non linéaire générale
sur l’espace entier reste ouverte.

## Validation finale du chapitre 15

`lake build +LSV.StrongExistence VerificationImports` a terminé les
6 286 tâches sur les versions épinglées. L’audit transitif de
[`Chapter15Axioms.lean`](verification/Chapter15Axioms.lean) couvre
1 435 déclarations. Les seules dépendances axiomatiques sont
`propext`, `Classical.choice` et `Quot.sound`.

`scripts/verify.sh` a validé les contrôles historiques, les
signatures de G0, les exemples et la documentation. Le contrôle
de compatibilité retrouve les 8 654 déclarations publiques et les
1 627 modules du référentiel historique.
