# Existence forte calibrée — chapitre 15

La branche locale `strong-existence-ch15-general` conserve le
chapitre 15 validé dans le commit `0bbdf57`, issu de
`strong-existence-ch15` (`ff2d52d`). Le merge local `2a2d146` intègre
`codex/positive-factor-heston` à `5f265a9`. La PR #1 était ouverte
au moment de la récupération. Lean `4.34.0` et Mathlib
`5ed2965256430c3649e86755f9576b54eca72435` restent épinglés.

La cible `LSV.StrongExistence` rassemble les résultats du chapitre.
Le lemme 15.3 déduit les estimations de fermeture Sobolev des
identités faibles et des budgets de fibre. L'instanciation complète dans les deux classes de la proposition 15.5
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

## Chemin critique vers la proposition 15.5 du livre v0.21

Les deux classes ont la même structure de preuve. Les branches
analytiques en parallèle portent sur le coefficient de prix et le
facteur scalaire, puis se rejoignent dans la réalisation de 15.4.

| Dépendance | Profil réel (H1)–(H5) | Profil positif (P1)–(P4) |
| --- | --- | --- |
| Loi faible sélectionnée | `calibrated_weak_existence` et le même `OriginalSDEPathLaw`, avec la loi initiale (11.8). | `positive_factor_calibrated_weak_existence_core` et le même `PositiveFactorWeakSolution`, avec la loi de (14.7) ou un point positif et le seuil $\nu>\max(1,\gamma+\omega)$. |
| Intégrales pour 15.4 | `OriginalSDEPathLaw.exists_specified_factor_first` donne les équations de prix exponentiel et de facteur sur le même espace canonique. | `PositiveFactorWeakSolution.exists_specified_factor_first` donne les deux intégrales de prix après rotation en gardant la loi physique et le conducteur du facteur. |
| Marginales approchées pour 15.3 | Les noyaux ayant les budgets H1 communs ont un minorant uniforme par `scalarSignedParametrix_family_compact_lower`. `scalar_kernel_mixtures_uniform_compact_lower` fournit le minorant uniforme du mélange sur une queue dès que les lois initiales convergent étroitement. `centeredDensity_price_marginal` identifie la marginale de la densité jointe réellement sélectionnée sur la cellule physique au même $q_n$ périodique. Il reste à identifier ce $q_n$ au projeté du mélange relevé. | `PositiveInput.selected_price_marginals_local_bounds` donne le minorant uniforme aux **approximations extérieures**. Elles ont exactement la même marginale scalaire, par `PositiveInput.selected_common_scalar_marginal`. Pour les niveaux intérieurs, `centeredDensity_price_marginal` identifie leur marginale au $q_{n,k}$ périodique de la construction. Le minorant commun à la queue intérieure reste à établir. |
| Moments et sous-suite de 15.3 | `exists_conditional_moment_ae_subsequence` donne la convergence du vrai quotient le long d'un raffinement de l'extraction. `periodicEntropyFamily_inverse_variance_timewise` fournit le budget inverse. `conditional_price_source_squared_le` et `conditional_price_source_lintegral_le` donnent le contrôle de (15.9) à partir des deux moments primitifs. | `selected_inverse_variance_timewise` fournit le budget pour $\beta\gamma<\nu$. `selected_inverse_fibre_timewise` le transmet au budget conditionnel pondéré. `exists_selected_conditional_moment_subsequence` identifie la limite presque partout au moment normalisé de la même loi. Le facteur déterministe `exp (F.c0 t)` relie ce moment au moment original et s'annule dans le quotient de prix. |
| Dérivée et énergie de 15.3 | Relier la dérivée faible locale, le score centré, le budget (15.9) et le minorant des marginales au même raffinement. Les lemmes `conditional_moment_sobolev_of_local_fibre_bounds` et `mixed_inverse_root_closure_of_weak_moments` effectuent alors la fermeture. | Faire coïncider la dérivée faible et le budget centré avec le minorant et les moments primitifs sur une seule diagonale intérieure/extérieure. `periodic_energy_tail` et `actual_centered_price_score_energy` sont les entrées disponibles sur ces queues. Le profil de variance est indépendant du prix et le terme (15.9) vaut zéro. |
| Unicité scalaire du facteur | Les bornes locales en $L^4_tL^4_y$, l'ellipticité, le représentant spatial lipschitzien et la borne de $1+y^2$ sont dans `RealFactorZhangBounds.lean`. L’unicité des marginales globalement elliptiques est certifiée sous dérive borélienne bornée. L’identité stochastique du maximum et la localisation restent à démontrer. | `PositiveInput.local_scalar_factor_bounds` dérive de (P1)–(P2) les bornes, l’ellipticité et le contrôle lipschitzien de la diffusion sur les compacts de $(0,\infty)$. La preuve scalaire commune doit s'appliquer après localisation. Les inégalités de Lyapunov positives déjà prouvées et la positivité du témoin sélectionné fournissent les contrôles de bord. |
| Réalisation de 15.4, commune aux deux profils | Même construction. | `SpecifiedCanonicalFactorFirstWeakLaw.realization_on_open_factor` prend un domaine factoriel ouvert, l'unicité scalaire dans ce domaine et les estimations de prix pour la loi prescrite. `exists_open_factor_localizers`, `ae_eq_of_local_factor_sobolev` et `factorFirstPricePrefactor_open_factor_bounds` fournissent la localisation, la comparaison et le passage des hypothèses spatiales. La reconstruction est conditionnelle à l'unicité scalaire et à (15.10). |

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

Le chemin le plus court consiste à choisir, pour chaque indice
extérieur, un indice intérieur dans les queues communes de dissipation
et de moments, avec une erreur en $L^1$ tendant vers zéro pour la
densité et le flux de variance. Une fois le minorant uniforme établi
sur ces mêmes indices, la fermeture s’applique directement à la
diagonale. Les lemmes déjà certifiés évitent alors une seconde
fermeture de l’énergie centrée au niveau extérieur. En particulier, pour
chaque bande $[\delta,T]$ et chaque intervalle intérieur $J$, un
minorant strictement positif doit tenir uniformément pour les
marginales approchées utilisées. Dans le profil positif, le contrôle
extérieur du moment inverse et celui du quotient limite sont
disponibles. L'estimation qui demeure est le budget centré extérieur
$\sup_n\int_\delta^T\int_J q_nD_{x,n}\,dx\,du$ avec l'identité faible
de $M_n$ pour ces mêmes densités. La preuve réelle requiert en plus
le contrôle du terme source pondéré avec les moments de (13.47).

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
   déduit alors l’égalité presque sûre des chemins. Il reste à obtenir l’identité du générateur
   **avant** le passage à la limite, par Itô sur la paire conduite
   par le même brownien, avec le crochet croisé, ou par une
   construction équivalente de l’équation d’Itô du maximum.
3. Il faut relocaliser la preuve scalaire aux équations originales.
   Le même arrêt doit être appliqué au couple. La localisation doit
   passer par le problème de martingale arrêté ou par un
   prolongement justifié des solutions tronquées.
   `HasScalarWeakEquationWithDrift.occupation_absolutelyContinuous`
   et `congr_of_occupation_absolutelyContinuous` justifient le
   changement de représentants de coefficients pour les courbes du
   problème global uniformément elliptique.
4. Si le raccord scalaire devient plus coûteux que l’autre voie,
   les entrées de Zhang restent disponibles. La régularité parabolique
   en normes mixtes, l’approximation d’Itô–Krylov et la transformation
   de Zvonkin restent ouvertes sous cette approche.

### Portée des résultats

La preuve pour un domaine ouvert est certifiée pour une loi faible
munie de ses certificats canoniques facteur d'abord. Les deux lois
sélectionnées du chapitre disposent de ces certificats. Pour
l'énoncé de 15.4 portant sur une loi faible arbitraire, il reste
à expliciter le passage à l'espace canonique lorsqu'on ne part pas
déjà de tels certificats, ainsi que l'origine de la majoration de
$q$ sur les bandes positives. Pour 15.5, cette majoration provient
du mélange gaussien de la marginale scalaire. Le préfacteur normalisé
du prix a la décomposition voulue et ses bornes locales dans le
profil positif, par `normalized_price_prefactor_local_bounds`.

Le transport du décodeur préserve la loi jointe des chemins, le
moment conditionnel sélectionné, la calibration, le caractère
martingale du prix et la régularité fournie par le théorème faible.
L'unicité non linéaire entre lois qui sélectionnent des moments
différents est une autre question. Les cas exp–OU et Heston seront
déduits de la proposition générale. Les brouillons Heston laissés
hors de cette branche sont conservés dans
`strong-existence-work/heston-raccord-draft`.

### Validation du jalon local

La compilation ciblée inclut `LSV.StrongExistence`,
`LSV.MainTheorems.CalibratedWeakExistence` et
`LSV.MainTheorems.HestonCalibratedWeakExistence` sur les versions épinglées.
Le fichier [Chapter15Axioms.lean](verification/Chapter15Axioms.lean),
exécutable avec `lake env lean verification/Chapter15Axioms.lean`,
audite les 187 déclarations du jalon historique et 117 déclarations
supplémentaires. Les seuls axiomes affichés sont `propext`,
`Classical.choice` et `Quot.sound`.

Les deux entrées encore requises par la réalisation générique sont
`huniq : ScalarFactorPathwiseUniqueIn …` et
`hSob : PriceInverseRootLocalSobolev …`, pour les coefficients et
le moment de chaque loi faible sélectionnée. L’unicité des marginales
du facteur est certifiée, ainsi que l’implication de ses identités
d’Itô lissées vers l’égalité presque sûre des chemins. Le raccord de
ces identités avec les intégrales de la paire, la localisation et
l’instanciation complète du lemme 15.3 restent ouverts. La proposition
15.5 n’est pas encore certifiée.
