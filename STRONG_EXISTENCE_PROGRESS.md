# Existence forte calibrée — chapitre 15

La branche locale `strong-existence-ch15-general` conserve le
chapitre 15 validé dans le commit `0bbdf57`, issu de
`strong-existence-ch15` (`ff2d52d`). Le merge local `2a2d146` intègre
`codex/positive-factor-heston` à `5f265a9`. La PR #1 était ouverte
au moment de la récupération. Lean `4.34.0` et Mathlib
`5ed2965256430c3649e86755f9576b54eca72435` restent épinglés.

La reprise part de `0a86cb5`. La cible `LSV.StrongExistence`
rassemble le lemme 15.3 générique, la proposition 15.4 en log-prix
sur une base faible arbitraire et les deux profils généraux de la
proposition 15.5 avec les équations (15.6).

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
audite 439 déclarations distinctes, dont les 419 de `0a86cb5`,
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
