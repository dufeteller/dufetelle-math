# Recalibration LSV V13

La branche `recalibration-lsv-v13` part de `7d820b4`, le `main` public
au début du chantier. Le tag `v2.0.0` désigne le commit
`f3dac839554be5f49c8a8a6a1ead6a9a7c5f63a2`. Les deux commits diffèrent
dans le README et les métadonnées de citation. Le compilateur est Lean
4.34.0 et Mathlib est épinglé à `5ed2965256430c3649e86755f9576b54eca72435`.

## Sources et inventaire

Le PDF V13 de 191 pages a pour SHA-256
`d0306764d485a184200512981cf08f6f02e5390abb912dcb35db3d1175ceb188`.
Le PDF du projet de rédaction correspond octet pour octet au PDF transmis.
La source TeX correspond à celle de l'archive de calcul V13. Le SHA-256
de la source est `5ebc093bc21dbb6727fefad99c170637545e2891624044321872703b5c6f4a36`.

L'[inventaire TSV](RECALIBRATION_V13_INVENTORY.tsv) recense les 58 sections,
l'annexe A, les 85 énoncés déclarés dans les environnements de théorème,
proposition, lemme ou corollaire et les 18 formules de la série (1) à (18).
Les 19 formules portant un numéro de section figurent dans cet inventaire
pour huit d’entre elles et dans les [compléments](RECALIBRATION_V13_COMPLEMENTS.tsv)
pour les onze autres. Les parenthèses distinguent par exemple l’inégalité
(50.1) du théorème 50.1. Une formule rattachée à une preuve ne vaut pas
un résultat supplémentaire dans le suivi d’avancement.

Le [contrôle des références](../scripts/check_v13_manuscript.py) requiert
le PDF identifié ci-dessus et `pdftotext`. Il vérifie l’empreinte, la suite
des sections dans l’inventaire et les pages des 85 énoncés et des 37
formules. L’option `--graph` exporte les renvois explicites entre lignes.
Les dépendances implicites des preuves et la correspondance mathématique
avec les déclarations Lean exigent une analyse distincte.

```sh
python3 scripts/check_v13_manuscript.py Recalibration_LSV_V13.pdf --graph renvois-v13.json
```

Les renvois entre labels viennent de la source TeX. Le recensement des
algorithmes, contre-exemples et identités non numérotés et leur analyse
mathématique restent en cours. Les entrées en prose prioritaires sont
suivies explicitement ci-dessous.

Les archives `Sources_et_calculs_V12.zip` et `Sources_et_calculs_V13.zip`
ont servi aux vérifications locales précédentes. Elles sont absentes
du dépôt, des actifs des versions GitHub et des fichiers fournis à
l’environnement Codex Cloud. La V12 contient notamment
`cotations_rfq.json`, `resultats_rfq.json` et `repli_rfq.json`. La V13 contient
`experiences_v13.json`, `marches_v13.json`, `arbre_v13.json`,
`acquisition_v13.json`, `couvertures_v13.json` et `ruban_v13.json`.
Les fractions des témoins, leur marché et la portée des certificats
seront vérifiés séparément de la logique du solveur.

Le rejeu des §§31–32 demande les entrées et sorties d’origine des
campagnes sur la note à deux constats, notamment la liste des 1 024
chocs, les deux lots de la graine 517443, et les intervalles des
contrôles indépendants aux coupures 403 et 680. Le manuscrit décrit
les paramètres et les résultats agrégés. Les traces et le moteur
original de la procédure `direct_target` ne figurent pas dans les
fichiers disponibles sur Cloud.

Le rejeu du §35.3 demande les scénarios de cotations, les coefficients
proposés, le préconditionneur dyadique et les intervalles nodaux de prix
et de jacobien des campagnes. Leur provenance est suivie dans
`Sources_et_calculs_V13.zip`. Les grilles de 11 et 19 nœuds et le
paramètre d’ellipse 8 figurent dans le manuscrit.

Le rejeu des §§40–42 demande les intervalles des quatre lignes physiques
du jacobien et du gradient du put sur ratio, les traces des six chocs du
§40, les coefficients et intervalles nodaux de la table déplacée, puis
les traces des 129 chocs et des résolutions aux précisions annoncées.
Le fichier horaire avec calculs et intérêt ouvert est disponible dans
l’échantillon public Cboe. Le fichier
`UnderlyingOptionsIntervals_3600sec_calcs_oi_2023-09-21.csv`
utilisé ici a pour SHA-256
`3d49bf4f9551c0f3ac84d546acc56c5b94d4bb768540c6fb36b5c194ca125eb3`.
Le script sélectionne SPX ordinaire, échéance du 16 février 2024, filtre
les bids et asks et leurs tailles, et reconstruit les sept régressions
sur neuf strikes en fractions exactes. Il fournit les fourchettes
interpolées du §42, les 21 entrées normalisées des trois puts du §44,
les 126 fourchettes de contrôle et les fractions de temps ACT/365F.
[Page de l’échantillon Cboe](https://datashop.cboe.com/option-quote-intervals)

```sh
python3 scripts/replay_v13_cboe_quotes.py OptionQuotes_Sample.zip
python3 scripts/replay_v13_cboe_quotes.py OptionQuotes_Sample.zip --lean Examples/V13CboeQuoteInputs.lean
```

Lean vérifie les deux équations normales et les 63 contraintes de parité,
les encadrements des strikes interpolés, la normalisation des puts listés
et l’arrondi de 13 des 14 déplacements de prime publiés. Au relevé de
12 h 30, la colonne du put à 110 % du forward donne `+0,566074` point de
base avec le fichier public. Le tableau du §42.2 imprime `−0,566`.
Le rejeu indépendant des prix par intégration affine encadre les sept
coupons aux arrondis publiés. À 12 h 30, il donne un intervalle de centre
`0,490813662756` et de rayon inférieur à `3,3 × 10⁻¹³` avec le choc Cboe.
Le choc imprimé donne un intervalle de centre `0,490311881275`.
Les journaux d’origine restent nécessaires pour identifier la cause de
l’écart dans le tableau. Les certificats de continuation et de couverture du §42 restent à rejouer. [Script](../scripts/replay_v13_cboe_quotes.py) · [Certificat Lean](../Examples/V13CboeQuoteInputs.lean)

Le rejeu du coupon déplacé utilise Python et `python-flint 0.9.0`. L’intégration complexe à 100 bits
utilise une coupure de 512. Elle vérifie les branches de racine puis borne
la queue du prix et de sa dérivée sur des domaines complexes autour des
candidats. Des carrés réels de rayon `2 × 10⁻⁹` certifient les racines,
avec un facteur de contraction inférieur à `0,00038` et un rayon résiduel
inférieur à `1,51 × 10⁻¹¹` pour chacun des sept milieux. Le rayon de chaque
prix est inférieur à `7 × 10⁻¹³` dans l’affichage Arb. Le test utilise
les formules affines du manuscrit et la correction contractante des
sections 40 et 41. [Script](../scripts/replay_v13_displaced_coupon.py)

```sh
python3 scripts/replay_v13_displaced_coupon.py OptionQuotes_Sample.zip
```

Pour le §42.3, le même oracle encadre les 28 prix aux coins des sept
rectangles. À 10 h 30, les coins ask–bid et bid–ask donnent respectivement
`0,48833862072772` et `0,49241808521042`, avec des rayons inférieurs à
`6,1 × 10⁻¹⁵`. Les deux intervalles sont inclus dans la fourchette de
coupon publiée `[0,48833860, 0,49241810]`. La couverture de l’intérieur
et les raccords à la branche centrale demandent encore les certificats
de cellules et d’arêtes. [Script](../scripts/replay_v13_displaced_coupon.py)

```sh
python3 scripts/replay_v13_displaced_coupon.py OptionQuotes_Sample.zip --quote-corners coins.json
```

Le même oracle enclôt les 121 chocs indépendants du §42.1 et les deux
chocs parallèles extrêmes de `−20` et `+20` points de base. Le manuscrit
ne détaille pas les six autres chocs parallèles. Le contrôle à haute
précision du choc `(+1, −1)` point de base donne
`0,4894960298772170505929495661` avec un rayon affiché inférieur à
`6,4 × 10⁻²⁹`. La coupure passe à 1 024 et la précision à 180 bits.
Les décisions et les temps du moteur d’origine restent tributaires de
ses traces. [Script](../scripts/replay_v13_displaced_coupon.py)

```sh
python3 scripts/replay_v13_displaced_coupon.py --synthetic-grid enclosures.json
python3 scripts/replay_v13_displaced_coupon.py --high-precision
```

Pour le §44, le rejeu indépendant des sept calibrations à trois puts
encadre les coupons A et les portefeuilles calendaires à leurs arrondis
publiés. Il vérifie les trois risques de prime du coupon A à 10 h 30.
Les 126 puts de contrôle donnent 55 prix dans leur fourchette, dont 34
des 70 prix hors grille de parité. L’écart maximal est borné par
`0,784800` point d’indice. Les rayons de racine du rejeu indépendant
sont inférieurs à `6,15 × 10⁻¹¹`. Au premier relevé, les encadrements
Arb sur les deux droites d’amortissement `1/4` et `1/8` se recoupent
pour les trois puts, le coupon A et ses trois risques. La quadrature
indépendante emploie les intégrales certifiées d’Arb. Le rejeu de
la règle d’ordre 42 demande les journaux de la quadrature d’origine.
[Script](../scripts/replay_v13_three_puts.py)

```sh
python3 scripts/replay_v13_three_puts.py OptionQuotes_Sample.zip --report trois-puts.json
python3 scripts/replay_v13_three_puts.py OptionQuotes_Sample.zip --check-second-contour --report deux-droites.json
```

Pour le §47.3, les six cibles reprennent aussi le put SPX de strike
4 400 du 20 octobre et celui de strike 4 000 du 15 décembre. Les primes
de 10 h 30 valent exactement 78,40 et 32,50 points d’indice. Chaque
échéance conserve sa régression de parité sur neuf strikes et sa
normalisation propres. Le rejeu fixe la corrélation à `−0,78`, utilise
les quatre blocs imprimés et coupe les cellules à l’échéance de chaque
contrat. Le calcul utilise Python et `python-flint 0.9.0`. Les tests
contrôlent notamment le rejet d’un multiplicateur négatif et d’une cible
extérieure au cube contractant. [Script](../scripts/replay_v13_piecewise_spx.py) · [Tests](../scripts/test_replay_v13_piecewise_spx.py)

```sh
python3 scripts/replay_v13_piecewise_spx.py OptionQuotes_Sample.zip --report quatre-cibles.json
python3 scripts/replay_v13_piecewise_spx.py OptionQuotes_Sample.zip --six-targets --report six-cibles.json
python3 scripts/replay_v13_piecewise_spx.py OptionQuotes_Sample.zip --time 10:30 --check-second-contour --report quatre-cibles-deux-droites.json
```

Les huit ajustements indépendants à quatre cibles couvrent les sept
relevés et les deux choix à 10 h 30. Les trois ajustements indépendants
à six cibles comprennent deux choix à 10 h 30 et un à 11 h 30. Chaque
ajustement réalise exactement les milieux visés dans un cube
contractant, retrouve l’arrondi du coupon annoncé et passe les 21
fourchettes de février. Pour la paire de 10 h 30, la borne de
demi-écart dépasse 21,86 points de base du nominal avant actualisation
à quatre cibles et 13,36 points de base à six cibles. Les deux choix à
quatre cibles donnent des signes opposés au risque du put 3 900. Le
demi-écart certifié du risque actualisé dépasse 320,85 points de base
du nominal par point d’indice, au-dessus de la borne publiée de 305,79.

Les décimaux libres sont des propositions indépendantes choisies en
visant le coupon imprimé et, pour la paire à quatre cibles, une
séparation des risques. Arb certifie ensuite la racine de marché,
les intervalles du prix et du risque pour ces choix. Pour le premier
témoin à quatre cibles de 10 h 30, la droite d’amortissement `1/16`
retrouve les quatre milieux exacts dans le cube déjà certifié sur la
droite `1/8`. Les deux droites donnent des encadrements qui se
recoupent pour le coupon et le risque du put 3 900. Au second contour,
le coupon vaut `0,4131354109999899125772 ± 2,38 × 10⁻¹³` et le risque
normalisé avant actualisation vaut `−143,3632197456099675037 ± 0,00460`.
Le rejeu complet `--time 10:30 --check-second-contour` a recalculé les
deux racines à quatre cibles et leurs 42 contrôles de fourchette avant
le second contour. Le rapport JSON a pour SHA-256
`523e2a6d71fdbeac6858958e2d75679606732fe5a5e1206187313c26c60de3c4`.
Les niveaux et les contrôles numériques d’origine, les traces de
chronométrage et les recherches à six cibles aux cinq autres heures
restent à comparer aux données et aux multiplicateurs de l’archive.

Le §49.1 donne les paramètres synthétiques nécessaires pour rejouer
les jets du carré du levier. Le rejeu Arb contrôle les branches affines,
borne la queue de Fourier et calcule les moments de fibre de degrés
zéro à trois. Au centre, les trois jets retrouvent les arrondis
`1,5620843`, `1,0477227` et `63,4177601`. À `x = 0,10`, le jet d’ordre deux
est encadré autour de `−530,649794615466494`. Les 25 centres et 22 566
sous-intervalles du rejeu couvrent toute la bande `[-0,12, 0,12]` et
vérifient les cinq bornes publiées pour `q₀`, `q₁`, `v₀`, `v₁` et `v₂`.
L’enveloppe globale de densité est inférieure à `4,004`. Le découpage
et la quadrature d’origine restent à comparer à leurs traces.
[Script](../scripts/replay_v13_surface_jets.py)

```sh
python3 scripts/replay_v13_surface_jets.py --strike-band --report jets.json
```

Pour le §49.2, la quadrature spatiale indépendante retrouve le coefficient
de court terme `0,00893586` et les risques `0,00229431`, `0,00042191`
et `−0,00031166` aux arrondis publiés. Elle encadre aussi les six entrées
de la matrice du terme quadratique. Pour le §49.3, le développement de
Dynkin avec reste borné donne un coupon de centre `0,000065307428`
et de rayon affiché inférieur à `2,2 × 10⁻¹³`. Les deux sensibilités
retrouvent les arrondis publiés et recoupent les différences centrales
certifiées, de rayons inférieurs à `2,30 × 10⁻⁸` et `9,75 × 10⁻⁸`.
Sur le contrôle affine, les deux valorisations se recoupent. Les listes
de 257 et 2 049 chocs et les décisions d’origine restent à rejouer.
[Script](../scripts/replay_v13_reset_risk.py)

```sh
python3 scripts/replay_v13_reset_risk.py --report risques-reset.json
```

## Résultats compilés

| Source V13 | Déclaration ou module | Garantie |
| --- | --- | --- |
| Équation (1), générateur recalibré | [Source physique périodique](../DufetelleMath/MathematicalFinance/PeriodicPhysicalNonlinearSource.lean) · [Projection marginale](../DufetelleMath/MathematicalFinance/PeriodicNonlinearMarginal.lean) · [Masse](../DufetelleMath/MathematicalFinance/PeriodicNonlinearMass.lean) | Les quatre flux et le quotient exact `a v q / A` sont assemblés dans l’algèbre de Sobolev temporelle. L’évaluation continue identifie le coefficient diagonal et la racine positive du terme corrélé. La projection du générateur donne `B* (a q)` et son mode constant vaut zéro. |
| §2, formule (2) et reste relatif | [`RelativeFlux.hasDerivAt_flux`](../DufetelleMath/MathematicalFinance/RelativeCalibrationFlux.lean), `densityMomentVariation_eq`, `varianceVariation_eq` et `integral_relativeRemainder` | Les dérivées sont celles du flux défini par les intégrales de masse et de moment. La dérivée conserve la variation marginale, la variance est centrée sous le poids prescrit et le changement d’échelle se simplifie. La norme intégrée du reste sur une fibre est majorée par `32 e² q` sous `e ≤ 1/16`, sans minorant uniforme du moment moyen. |
| Lemme 2.1, restes sur le produit | [`RelativeFlux.integral_product_remainders`](../DufetelleMath/MathematicalFinance/RelativeFluxProduct.lean) | Les restes diagonal et croisé sont intégrables sur le produit et majorés respectivement par `32 e² ∫ q` et `40 e² ∫ q`. Les fibres de masse nulle contribuent zéro. Le moment pondéré n’a besoin d’être intégrable que sur presque chaque fibre. |
| Lemme 2.1, analyticité | [`RelativeFlux.exists_analytic_productFluxChart`](../DufetelleMath/MathematicalFinance/AnalyticFluxChart.lean) | Sur un produit de mesures s-finies, la carte des deux flux est analytique de `L∞ × L∞` vers `L¹ × L¹` près du point de référence. Elle représente presque partout les deux flux physiques sur toute la boule de rayon `1/16`, sans minorant uniforme du moment moyen. |
| Proposition 2.2 | [`MassObstruction.not_differentiable_fixed_marginal`](../DufetelleMath/MathematicalFinance/FibreMassObstruction.lean) | Sur le carré unité, à marginale de prix uniforme et variance fixée entre 1 et 2, le flux n’admet pas de dérivée de Fréchet en norme de masse, même relativement aux densités comprises entre 1/2 et 3/2. Le rapport entre le reste et la perturbation vaut exactement 8/45 sur chaque bande de la suite. |
| Lemme 4.1, moyenne supprimée | [`LSV.centered_dissipation`](../LSV/Centering.lean) et [`LSV.centered_raw_fisher_bound`](../LSV/CenteredRawFisherCoercivity.lean) | Les résultats de la branche publique donnent les deux bornes du lemme pour `w = v/M`, avec `J = ∫ w⁻¹`. L’intégrabilité du carré brut découle de celle du carré centré. |
| Théorème 4.2, projection du générateur tangent | [`tangentSpatialGenerator_marginal`](../DufetelleMath/MathematicalFinance/TangentMarginalProjection.lean) | Pour des champs spatiaux réguliers, la variation du flux diagonal a pour marginale `a ∫ r`. Les dérivées mixte et verticale s’annulent par périodicité. Le générateur spatial projeté est donc l’opérateur scalaire de la V13. |
| Théorème 4.2, forme principale sur une fibre | [`tangent_periodic_principal_energy`](../DufetelleMath/MathematicalFinance/TangentPrincipalEnergy.lean) | Sur la cellule unité, le centrage diagonal laisse le seul produit mixte avec la moyenne retirée. L’intégration par parties transfère la dérivée de la perturbation à celle du coefficient mixte. L’absorption conserve un quart du coefficient horizontal et la moitié du coefficient vertical, multipliés par `1 − ρmax`. |
| Théorème 4.2, gradients physiques | [`tangent_normalized_fibre_coercive`](../DufetelleMath/MathematicalFinance/TangentFibreCoercivity.lean) | La densité `π = p/q` et le poids `m = v/M` donnent une probabilité et une masse tiltée égale à un. Sur une fibre normalisée à marginale nulle, la forme principale contrôle les deux gradients non pondérés avec une constante explicite, strictement positive lorsque `ρmax < 1`. Une borne uniforme de `1/m` contrôle également le terme mixte transféré sur la dérivée du coefficient. |
| Équation (3), coercivité sur le tore | [`tangent_physical_principal_torus`](../DufetelleMath/MathematicalFinance/TangentTorusPrincipal.lean) | Pour un instant régulier, le test des courants principaux réels par le gradient pondéré contrôle l’intégrale des deux carrés du gradient en mesure de Lebesgue. La moyenne retirée est celle du coefficient calibré de référence. Les constantes uniformes en espace sont explicites en fonction des bornes de `a`, `m`, `η`, `π`, de la dérivée du coefficient mixte et de `1 − ρmax`. |
| Équation (3), courants spatiaux | [`tangent_horizontal_current_decomposition`](../DufetelleMath/MathematicalFinance/TangentSpatialCurrents.lean) et `tangent_horizontal_remainder_sq_torus` | La dérivée du flux croisé contient exactement la demi-variation du logarithme du moment. Le courant horizontal se décompose en la partie principale, où la moyenne est celle du score sous la loi tiltée, et trois termes qui portent sur la perturbation sans dérivée. Le reste est borné dans `L²` sur le tore unité. Le courant vertical se décompose en terme diffusif et multiplication par un coefficient. |
| Équation (3), normes physiques | [`tangent_horizontal_remainder_norm_torus`](../DufetelleMath/MathematicalFinance/TangentSpatialNorms.lean), `tangent_vertical_remainder_norm_rectangle` et `tangent_dual_source_le_spatial_norm` | Les deux restes des courants sont bornés par la norme physique `L²` de la perturbation. Le contrôle dual de la source s’exprime dans ces mêmes normes, avec la somme de la norme de la perturbation et de la norme euclidienne des deux dérivées. La mesure de Lebesgue du tore unité coïncide avec la mesure normalisée du graphe Sobolev. |
| Équation (3), courants entiers | [`tangent_torus_current_norms`](../DufetelleMath/MathematicalFinance/TangentTorusCurrents.lean) | Les deux courants physiques sont exactement la somme de leur partie principale et du reste. Dans la norme physique, chaque reste est borné par `K ‖u‖₂` et chaque courant entier par `K (‖u‖₂ + ‖∇u‖₂)`. La continuité jointe des coefficients de ces formules donne une seule borne sur le cylindre. |
| Équation (3), terme temporel | [`hasDerivAt_weighted_tangent_energy`](../DufetelleMath/MathematicalFinance/TangentTimeEnergy.lean) et `weighted_tangent_energy_time_error` | Sur le rectangle compact, la dérivée de l’énergie de poids `g = 1/π` est l’intégrale de `2g u u_t + g_t u²`. L’erreur par rapport au test temporel est majorée par `‖g_t‖∞ ∫ u²`. |
| Équation (3), bilan pondéré | [`hasDerivAt_tangent_weighted_balance`](../DufetelleMath/MathematicalFinance/TangentWeightedBalance.lean) | Pour un instant régulier, le bilan dans la mesure de Lebesgue du rectangle relie la dérivée de l’énergie à la source évaluée dans le dual, aux deux courants testés contre les dérivées spatiales de `g u`, et à l’intégrale de `g_t u²`. Le signe des flux découle des intégrations par parties périodiques. |
| Équation (3), gradient du poids | [`tangent_test_current_error_le`](../DufetelleMath/MathematicalFinance/TangentCurrentError.lean) | Pour chaque courant, l’écart entre le test pondéré et la partie principale est borné par `B (‖u‖₂ ‖X‖₂ + ‖∂u‖₂ ‖R‖₂)`, où `X` est le courant entier, `R` son reste et `B` borne le poids et sa dérivée. L’estimation s’applique aux deux directions. |
| Équation (3), source et absorption | [`tangent_dual_source_le`](../DufetelleMath/MathematicalFinance/TangentDualSource.lean) et `tangent_energy_of_test_balance` | La multiplication du test par `g = 1/π` agit dans le véritable espace périodique `H¹`, avec une norme au plus `2B` si `g` et ses deux dérivées spatiales sont bornés par `B`. Le test de la source est contrôlé par sa norme duale `H⁻¹`. Les inégalités de Young absorbent les produits élémentaires du bilan et conservent une constante de dissipation strictement positive. |
| Équation (3), estimation sur le cylindre | [`tangent_energy_on_cylinder`](../DufetelleMath/MathematicalFinance/TangentEnergyEstimate.lean) et `hasDerivAt_tangent_energy_estimate` | Pour une perturbation lisse à marginale nulle satisfaisant l’équation tangentielle testée dans le dual périodique, Lean établit la dérivée de `∫ u²/π` et une borne uniforme de la forme `E′ + γ ‖∇u‖₂² ≤ K (‖u‖₂² + ‖f‖_{H⁻¹}²)`. Les constantes utilisent les bornes communes des coefficients et les dérivées du poids. Le passage au graphe d’énergie est détaillé ci-dessous avec la multiplication par le poids et le test temporel. |
| Équation (3), bilan intégré | [`tangent_integrated_energy_on_cylinder`](../DufetelleMath/MathematicalFinance/TangentIntegratedEnergy.lean) | Pour les champs lisses du bilan, avec gradients et source continus sur l’intervalle fermé, la trace initiale et le carré de la norme duale intégrée contrôlent l’énergie à tout instant ainsi que le carré du gradient intégré en temps. Le facteur est `exp(K P (t − l))`, où `P` majore la densité conditionnelle. |
| Théorème 4.2, générateur spatial dans le dual | [`exists_tangent_currents_H1` et `exists_tangent_spatial_operator_H1`](../DufetelleMath/MathematicalFinance/TangentSobolevCurrents.lean) | À coefficients fixés sur le tore unité, les courants du prix et du facteur se prolongent en un opérateur borné de `H¹` vers `L² × L²`. Leur divergence négative définit un opérateur borné de `H¹` vers `H⁻¹`, dont l’action sur les tests lisses coïncide avec celle du générateur spatial physique de signe opposé. |
| Théorème 4.2, dépendance aux coefficients | [`exists_continuous_tangentSpatialOperator`](../DufetelleMath/MathematicalFinance/TangentCoefficientOperators.lean) | Pour tout espace de paramètres et des champs conjointement continus sur le rectangle unité, Lean construit une famille continue en norme d’opérateur de `H¹` vers `H⁻¹`. L’assemblage fait intervenir les multiplications et la projection contractive par moyenne de fibre. Son action sur les fonctions lisses est exactement la divergence négative des courants physiques. |
| Théorème 4.2, commutateurs en fibre | [`fibreKernel_hasDerivAt_x` et `fibreKernel_deriv_y_sub`](../Foundations/Analysis/PeriodicFibreKernel.lean) | La dérivée en prix se distribue sur les deux coefficients du noyau et sur l’entrée. Le commutateur en facteur transfère la dérivée de l’entrée au coefficient intérieur par périodicité. La borne quadratique du même noyau dépend du produit des carrés des normes uniformes de ses deux coefficients sur la cellule unité. |
| Théorème 4.2, commutateurs spatiaux | [`tangent_mixedPartial_zero_marginal`, `tangent_fibre_commutator_x` et `tangent_fibre_commutator_y`](../DufetelleMath/MathematicalFinance/TangentSpatialCommutators.lean) | Toutes les dérivées mixtes préservent la marginale nulle. Dans les deux commutateurs de premier ordre, le noyau en forme marginale réelle porte une dérivée sur l’un des coefficients et garde son entrée indemne de dérivation. |
| Théorème 4.2, source dans le dual | [`exists_periodicSobolevHminusOne_representation`](../DufetelleMath/MathematicalFinance/PeriodicDualRepresentation.lean) | Un seul opérateur linéaire continu relève le dual périodique en trois champs réels (L²), qui agissent sur la valeur et les deux gradients dans le produit scalaire du graphe Sobolev. Le relèvement s’applique à une source de Bochner sur tout l’intervalle. |
| Théorème 4.2, séparation de la marginale | [`bijective_of_marginal_and_kernel` et `norm_le_of_marginal_and_kernel`](../Foundations/Analysis/LinearContinuation.lean) | Un opérateur qui commute avec la projection se résout en combinant l’équation marginale et l’équation à marginale nulle. Lorsque le relèvement et la projection de la source sont contractifs, la borne d’inversion est `C + D(1 + ‖A‖C)`, comme dans l’annexe. |
| Théorème 4.2, continuation | [`isInvertible_of_uniform_bound`](../Foundations/Analysis/LinearContinuation.lean) et `norm_inverse_le_of_uniform_bound` | Pour une famille continue en norme d’opérateur entre Banach, une estimation a priori uniforme et l’inversibilité en un point donnent l’inversibilité sur tout l’espace de paramètres préconnexe, avec la même borne pour l’inverse. L’application au chemin physique et aux ordres Sobolev supérieurs est détaillée ci-dessous. |
| Théorème 4.2, formes dépendant du temps | [`timeEnergyOperatorPath` et `timeEnergyOperatorPath_isInvertible_of_uniform_bound`](../Foundations/Analysis/TimeEnergyOperator.lean) | Une forme spatiale continue et bornée en temps relève par multiplication ponctuelle au même graphe de Bochner à trace nulle. L’application du chemin de formes vers l’opérateur parabolique est non expansive pour les normes uniformes. Le chemin constant redonne l’opérateur fixe et la continuation s’applique sous l’estimation inférieure uniforme. |
| Théorème 4.2, projection au niveau énergie | [`periodicSobolevFibreProjection`](../DufetelleMath/MathematicalFinance/PeriodicFibreProjection.lean), `periodicEnergyFibreProjection` et `periodicEnergyFibreProjection_eq_zero_iff_value` | La moyenne de fibre est contractive sur `H¹`, commute avec la dérivée de prix et annule la dérivée du facteur. L’identité `J P = P* J` préserve la relation de trace initiale. La nullité de la valeur projetée entraîne celle de la dérivée projetée. |
| Théorème 4.2, fermeture de l’équation marginale | [`tangentPriceCurrent_marginal`](../DufetelleMath/MathematicalFinance/TangentTorusCurrents.lean), [`tangentSpatialOperator_comp_fibreProjection`](../DufetelleMath/MathematicalFinance/TangentMarginalWeakForm.lean) et [`interpolatedTangentParabolicFamily_preserves_zero_fibre`](../DufetelleMath/MathematicalFinance/TangentTimeContinuation.lean) | Sur les perturbations lisses, le courant marginal vaut `((aℓ)ₓ + aℓ)/2`, où `ℓ` est la marginale de la perturbation. Sur `H¹` et le graphe en temps, l’opérateur projeté dépend seulement de l’entrée projetée. Les opérateurs du chemin physique envoient les perturbations de marginale nulle sur des sources dont la projection est nulle. |
| Théorème 4.2, interpolation des champs de référence | [`interpolateTangentReference`](../DufetelleMath/MathematicalFinance/TangentReferenceInterpolation.lean) et [`continuous_tangentCurrentCoefficientVector`](../DufetelleMath/MathematicalFinance/TangentCoefficientContinuity.lean) | La densité, la variance du facteur, la variance locale et la volatilité du facteur sont interpolées depuis un, la corrélation et la dérive depuis zéro. Les quantités conditionnelles sont recalculées. Un minorant `m > 0` reste minoré par `min 1 m` et la borne de corrélation est conservée. La continuité jointe des champs et de leurs jets spatiaux donne celle des neuf coefficients après recomposition et intégration sur les fibres. Sur un chemin compact, une seule borne s’applique aux neuf coefficients. |
| Théorème 4.2, homotopie physique sur le graphe d’énergie | [`continuous_interpolatedTangentParabolicFamily`](../DufetelleMath/MathematicalFinance/TangentTimeContinuation.lean), `interpolatedTangentParabolicFamily_zero` et `interpolatedTangentSpatialTimePath_one_on_smooth` | Le chemin est continu en norme d’opérateur sur le même graphe de Bochner à trace nulle. Il retrouve exactement l’isomorphisme de référence en zéro et le générateur du manuscrit sur les tests lisses en un. Le raccord de l’estimation inférieure uniforme à ce chemin est détaillé ci-dessous. |
| Théorème 4.2, modes de Fourier forcés | [`forcedFourierMode_evolution`, `forcedFourierMode_integral_evolution` et `damped_forcedFourierMode_energy`](../Foundations/Analysis/ForcedFourierMode.lean), [`exists_forcedFourier_reconstruction`](../Foundations/Analysis/ForcedFourierSuperposition.lean) | La convolution de Duhamel résout chaque mode pour une source intégrable, avec une identité intégrale à tous les instants. Aux taux strictement amortis, elle satisfait une estimation d’énergie pour une source de carré intégrable. Un budget pondéré sommable reconstruit une courbe hilbertienne continue de trace nulle et contrôle l’énergie spectrale intégrée. |
| Théorème 4.2, tests de Fourier | [`periodicSobolevH1_fourier_tests`](../DufetelleMath/MathematicalFinance/PeriodicSobolevFourierTests.lean) et [`exists_memLp_periodicSobolevH1_of_fourier`](../DufetelleMath/MathematicalFinance/TangentFourierSobolev.lean) | Les deux relations de gradient sont valables sur tout le graphe réel (H¹). L’intégration par parties périodique les donne pour les fonctions lisses, puis les noyaux de deux opérateurs linéaires continus transmettent ces relations par fermeture. |
| Théorème 4.2, diffusion périodique à l’ordre énergie | [`exists_periodic_diffusion_energy` et `periodic_diffusion_energy_unique`](../DufetelleMath/MathematicalFinance/PeriodicHeatEnergy.lean) | Pour tout coefficient diffusif constant `κ > 0`, toute dérive horizontale constante `β` et toute source Bochner (L²(H⁻¹)), l’équation `uₜ − κ Δu − β ∂ₓu = f` possède une unique solution d’énergie à trace nulle. L’équation est testée contre tout le graphe réel (H¹) et la dérivée temporelle est dans (L²(H⁻¹)). Par périodicité, la dérive ne contribue pas au test d’énergie. |
| Théorème 4.2, référence de la continuation | [`tangentContinuationAnchorForm_on_smooth` et `tangentContinuationAnchorOperator_isInvertible`](../DufetelleMath/MathematicalFinance/TangentContinuationAnchor.lean) | Pour `(p,a,η,v,ρ,b) = (1,1,1,1,0,0)`, le générateur du manuscrit est `(Δ + ∂ₓ)/2`. Sur les tests lisses, sa divergence physique coïncide exactement, au signe de la forme faible près, avec l’instance `κ = β = 1/2`. Le point initial est un isomorphisme borné sur tout le graphe d’énergie à trace nulle. |
| Théorème 4.2, espace de Bochner à trace nulle | [`timePrimitiveLp` et `completeSpace_zeroTraceTimeGraph`](../Foundations/Analysis/TimePrimitiveLp.lean), [`periodicEnergyOperator`](../DufetelleMath/MathematicalFinance/PeriodicEnergyOperator.lean) | La primitive est bornée en `L²` par la masse totale de la mesure de temps. La relation primitive entre la valeur dans `H¹` et sa dérivée dans `H⁻¹` définit un graphe fermé et complet. Toute solution faible intégrée fournit une préimage par l’opérateur parabolique borné sur ce graphe. Une identité d’énergie pour les primitives de Bochner donne l’injectivité à forme constante sans imposer de représentant continu dans `L²` au préalable. La diffusion avec dérive constante est [bijective sur le graphe entier](../DufetelleMath/MathematicalFinance/PeriodicDiffusionEnergyGraph.lean). |
| §5, étape de contraction | [`exists_zero_of_preconditioned_residual`](../Foundations/Analysis/PreconditionedResidual.lean) | Dans un espace de Banach réel, une borne `q < 1` sur la dérivée de l’itération et un résidu préconditionné au centre d’au plus `(1 − q)r` donnent un unique zéro dans la boule fermée de rayon `r`. La distance à ce zéro est majorée par le résidu préconditionné divisé par `1 − q` en tout point de la boule. Le lemme compile sous Linux depuis `DufetelleMath.Analysis`. |
| §5, équation (4) | [`preconditioned_radii_bounds` et `exists_zero_of_preconditioned_radii`](../Foundations/Analysis/PreconditionedResidualRadii.lean) | Les rayons `Rp` et `Rd` du manuscrit vérifient les trois bornes sur le déplacement total, la variation de la dérivée préconditionnée et le résidu au centre. Sous les majorations `B`, `H₁`, `H₂` de la carte, chaque donnée admissible donne un unique zéro dans la boule fermée. La distance d’un état essayé à ce zéro est au plus le double de son résidu préconditionné. |
| Théorème 53.1 et §57 | [`MarketInformation.worstDiameter_eq_supremum_boxes`](../DufetelleMath/MathematicalFinance/MarketInformation.lean) et `midpoint_minimax` | Le supremum des diamètres après réponse est le supremum sur les couples de modèles compatibles. Le milieu conditionnel atteint l'erreur uniforme minimale, égale à la moitié du pire diamètre. La monotonie et le critère non adaptatif de séparation sont formalisés. |
| §53, lois à un fixing | [`OneFixingMarket.martingale`](../DufetelleMath/MathematicalFinance/OneFixingMarket.lean) et `convex_profiles` | L'univers contient les mesures de probabilité de support non négatif, de moyenne et de prix de puts prescrits. Chacune donne la martingale à un pas du manuscrit. Les mélanges admissibles réalisent les combinaisons convexes de tous les prix. |
| Lemme 53.2, fermeture réelle | [`OneFixingClosedProgram.exists_closed_max_isLUB_physical`](../DufetelleMath/MathematicalFinance/OneFixingClosedExtrema.lean) | La compression conserve les valeurs ponctuelles, les paiements affines et le moment de queue. Pour une ancre stricte et des largeurs positives, le maximum du programme fini est le supremum physique. Des couples de lois approchent la valeur maximale tout en conservant exactement le forward et en respectant toutes les bandes et largeurs. |
| Lemme 53.2, données rationnelles | [`RationalData.exists_rational_max_with_physical_approximation`](../DufetelleMath/MathematicalFinance/OneFixingRationalProgram.lean) | Pour des données rationnelles et une ancre stricte finie rationnelle, la matrice rationnelle a un maximiseur rationnel. Pour toute précision positive, des couples de lois admissibles à masses et supports rationnels approchent son objectif. La réserve est corrigée exactement et toutes les bandes et largeurs sont satisfaites. |
| Équations (14) et (15) | [`OneFixingMarket.worstDiameter_le_hedge`](../DufetelleMath/MathematicalFinance/OneFixingHedge.lean), `price_mem_hedge_box` | Les dominations point par point impliquent la borne avant réponse et l’intervalle après réponse. Les extrema du terme linéaire sont obtenus aux coins selon le signe de chaque position. |
| Équation (14), portefeuille optimal et marque affine | [`OneFixingClosedProgram.exists_optimal_signed_hedge`](../DufetelleMath/MathematicalFinance/OneFixingOptimalHedge.lean), `exists_affine_mark_at_minimax_risk` | Pour les données réelles et sous l’ancre stricte du lemme 53.2, le minimum du coût signé est atteint et égale le supremum physique. La marque affine garantit une erreur uniforme égale à la moitié de ce diamètre. |
| Lemme 14.1 et §14.1, référence produit CIR | [`compensatedProductReference_fluxBalance`](../DufetelleMath/MathematicalFinance/CIRProductCompensation.lean), `integral_cirGammaPDF_compensation`, `hasDerivAt_cirStationaryFibreFlux` et `cirCompensatingCorrelation_eq` | La dérivée du flux croisé compense la partie du courant scalaire manquante dans le flux diagonal. La primitive de `(1−m)π` vaut `y π(y)/ν`, s’annule à zéro et tend vers zéro à l’infini. La stationnarité donne le courant de facteur nul pour les paramètres CIR annoncés, et la corrélation compensatrice est indépendante de `y` à l’intérieur. La vérification distributionnelle dans le graphe non compact et la réalisation par une loi restent à établir. |
| §14.1 et théorème 19.1, référence de prix compensée | [Dérivées relatives](../DufetelleMath/MathematicalFinance/CIRStationaryPriceConvolutionRelativeJets.lean) · [Borne de corrélation](../DufetelleMath/MathematicalFinance/CIRCompensatedPriceCorrelationBound.lean) · [Convolution gaussienne](../DufetelleMath/MathematicalFinance/CIRCompensatedPriceGaussianLaw.lean) | La convolution du profil initial par une probabilité conserve la positivité et la masse. Chaque dérivée en prix se calcule sous l’intégrale et conserve une borne relative uniforme, à tout ordre fini. La borne `b` sur le score donne le seuil explicite `√a √θ (1+b)/(2νξ)` pour la corrélation compensatrice. Pour le noyau gaussien de moyenne égale à la moitié de sa variance, le spot initial reste intégrable et son espérance est conservée. La [dérivée en variance des jets](../DufetelleMath/MathematicalFinance/CIRCompensatedPriceGaussianHeat.lean) donne l’équation en temps aux dates strictement positives. Le [courant compensé](../DufetelleMath/MathematicalFinance/CIRCompensatedPriceGaussianCurrent.lean) fournit une borne uniforme de `Qₜ/Q`. L’[identité de flux produit](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianProductCurrent.lean) retrouve ce courant en combinant les termes de prix et le terme croisé pour un facteur intérieur. |
| Lemme 14.1, équation faible de la référence compensée | [Tests produits](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianTensorWeakEquation.lean) · [Loi produit](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianProductLaw.lean) | Les intégrations par parties du courant de prix, de la partie stationnaire gamma et du terme croisé donnent l’équation faible sur les tests produits lisses à support compact, avec le test de facteur supporté dans l’intérieur positif. La loi produit normalisée préserve l’espérance du spot et retrouve la trace initiale à variance nulle. |
| Théorème 19.1, coefficients de la référence compensée | [Rapports des jets](../DufetelleMath/MathematicalFinance/CIRCompensatedPriceGaussianRelativeRatios.lean) · [Formes de Gårding](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianGarding.lean) · [Trace en L¹](../DufetelleMath/MathematicalFinance/CIRCompensatedPriceGaussianTraceContinuity.lean) | Les rapports aux densités sont lipschitziens en variance dans la norme uniforme en prix depuis la trace initiale. Ils donnent les chemins continus de dérive, de corrélation, de correction du test et de réaction. Le même seuil positif de variance s’applique à la forme centrée légère et aux deux formes locales, pour tout centre et toute durée. La densité est continue en L¹ lorsque la variance varie, y compris avec le poids du spot. |
| Théorème 14.2, équations (9)–(10) et bord CIR | [`compensatedProduct_centeredTangentCurrents`](../DufetelleMath/MathematicalFinance/CompensatedTangentCurrents.lean), `compensatedProduct_tangentEnergy_le` et [`tendsto_integral_cirGamma_cutoff_strip_zero`](../DufetelleMath/MathematicalFinance/CIRGammaEnergy.lean) | Lean calcule les courants de la tangente centrée, du relèvement scalaire et de la source résiduelle. L’intégration par parties donne le moment croisé et le terme diagonal en dérivée du courant de prix sur des intervalles avec termes de bord contrôlés. Le bilan testé et les bornes de coercivité et de source donnent les constantes exactes de (9). Pour la référence gamma, l’estimation de `∫ y u² π` et la borne en `ε^(ν−1)` du coût des coupures près de zéro sont vérifiées. Le [transport de la marginale](../DufetelleMath/MathematicalFinance/CompensatedPriceTransport.lean) conserve la densité fois le jacobien lorsque la caractéristique et sa dérivée satisfont leurs équations. Les bornes du jacobien, le déplacement de prix borné et le changement de variable sur `ℝ` donnent l’égalité des normes intégrales du pivot. L’[estimée intégrée en temps](../DufetelleMath/MathematicalFinance/CompensatedTangentTimeEnergy.lean) conserve la dissipation et donne l’énergie finale nulle dans le cas homogène de trace nulle. Restent la construction du flot différentiable à partir des hypothèses du manuscrit, la fermeture sur la bande entière et l’inverse variationnel. |
| Théorème 13.1, projection et carte du quotient | [Projection pondérée et carte localisée](../DufetelleMath/MathematicalFinance/NoncompactLocalizedVarianceChart.lean) | L’inverse du poids polynomial de facteur est dans L² au-delà de la demi-dimension. L’intégration en fibre est bornée en L² sur une bande de prix, ou de temps et de prix. La coupure prolonge le dénominateur par un hors de sa zone active, conserve le vrai quotient sur la zone active et borne le retour par le contraste de variance. Le multiplicateur recalibré a moyenne conditionnelle un sur toute fibre de masse positive. Les estimations uniformément locales d’ordre supérieur et l’inversion parabolique restent ouvertes. |
| Théorème 13.1, localisation en prix | [Bandes entières et poids exponentiels](../DufetelleMath/MathematicalFinance/NoncompactUniformLocalWindow.lean) | Le carré du poids exponentiel a un minorant sur sa bande entière et une majoration géométrique sur les autres bandes. Cela donne l’équivalence des bornes uniformes d’ordre zéro par intégration sur les bandes, y compris avec temps et facteur auxiliaires. Sa première dérivée relative est bornée uniformément dans l’indice de translation. |
| Corollaire 13.2, relèvement radial CIR | [Générateur et projection radiale](../DufetelleMath/MathematicalFinance/CIRRadialLift.lean) | La projection par le rayon carré donne le générateur CIR sur les tests scalaires et le coefficient quadratique exact. La dimension au moins trois place la forme CIR au-dessus du seuil un. Le profil exponentiel reste strictement positif avec dérivée pondérée bornée, et la projection conserve la marginale de prix et les moments de variance sur tous les boréliens de prix. La réalisation brownienne radiale et la branche recalibrée restent à construire. |
| §13.2, paiement de deux prix | [Covariance gaussienne et test scalaire](../DufetelleMath/MathematicalFinance/TwoFixingGaussianStructuralSensitivity.lean) | Le complément de Schur donne la covariance conditionnelle positive et la variance du pont. Une régression affine de pente positive préserve la croissance stricte des facteurs du paiement. L’identité de covariance à deux copies donne alors la positivité sous la représentation conditionnelle par un pont gaussien et un résidu indépendant. La propagation gaussienne du générateur du cosinus garde une amplitude strictement positive et vaut strictement plus que zéro à la phase π. La loi d’Itô centrée et le signe du test figurent dans les résultats suivants. |
| §13.2, loi conditionnelle du paiement | [Loi conditionnelle gaussienne](../DufetelleMath/MathematicalFinance/TwoFixingGaussianConditionalLaw.lean) | L’orthogonalisation d’un triplet gaussien donne la loi produit de l’observation, du pont de prix et du résidu de régression. L’unicité de la désintégration identifie la vraie loi conditionnelle. Sous les covariances de la phase de corrélation du manuscrit, les deux facteurs croissants ont une covariance conditionnelle strictement positive presque partout. Le raccord au modèle d’Itô centré suit. |
| §13.2, construction d’Itô et signe du test | [Phase de corrélation et loi centrée](../DufetelleMath/MathematicalFinance/TwoFixingEarlyCorrelatedIto.lean) | La covariance des intégrales déterministes utilise le préfixe commun. Sur deux copies indépendantes du conducteur, Lean construit le prix centré et les deux composantes du facteur, identifie les covariances du manuscrit et obtient la covariance conditionnelle positive sous la loi d’Itô construite. Sous une formule marquée testée, un cutoff de masse positive porté dans la zone de signe positif préserve la positivité de l’intégrale. L’identification de la variation des lois exactement calibrées reste ouverte. |
| Théorème 17.1, poids de test et dissipation de fibre | [Poids de test](../DufetelleMath/MathematicalFinance/FiniteContrastTestWeight.lean) · [Énergie centrée](../DufetelleMath/MathematicalFinance/FiniteContrastFibreEnergy.lean) | Le mélange de la densité de référence et d’une densité de test strictement positive donne le coût exact du retour au flux physique. Un même paramètre de mélange rend ce coût absorbable sur toute la bande de contraste. L’inégalité de Fisher centrée et le contrôle de la corrélation vectorielle donnent la coercivité intégrée en fibre. Les termes d’ordre inférieur, les commutateurs d’ordre supérieur, l’inversion parabolique et la branche analytique restent à assembler. |
| Théorème 17.1, régularité des poids | [Poids polynomial et mélange](../DufetelleMath/MathematicalFinance/FiniteContrastPolynomialTestDensity.lean) | Le poids polynomial est lisse, positif et normalisé au-delà de la demi-dimension. Ses dérivées relatives sont bornées à tout ordre. Une enveloppe polynomiale gaussienne à centre borné et précision minorée est dominée uniformément par ce poids. Lorsqu’une telle enveloppe borne les dérivées de la référence, Lean contrôle les dérivées spatiales relatives du mélange et sa dérivée temporelle relative. |
| Théorème 17.1, noyaux séparés | [Commutateurs non compacts](../Foundations/Analysis/NoncompactFibreKernel.lean) | La différentiation dominée en prix et l’intégration par parties sur un axe réel du facteur donnent les deux premiers commutateurs. La borne L² dans le poids inverse est le produit des normes du noyau extérieur divisé par la racine du poids et du noyau intérieur multiplié par elle. Le passage à l’énergie localisée exige aussi les commutateurs mixtes et les estimations des termes inférieurs. |
| Théorème 17.1, dérivées d’ordre supérieur | [Commutateurs à tout ordre dans une coordonnée](../Foundations/Analysis/NoncompactFibreKernelHigher.lean) | La différentiation dominée d’une famille de jets permet de développer la dérivée en prix par deux règles de Leibniz. Après soustraction du noyau appliqué à la dérivée de l’entrée, chaque terme dérive au moins un coefficient. Sur un axe du facteur, l’intégration par parties répétée reporte toutes les dérivées sur le coefficient intérieur. L’assemblage des dérivées mixtes et des estimations fortes reste ouvert. |
| Corollaire 34.3, bord de puissance négative | [Moments inverses et occupation](../DufetelleMath/MathematicalFinance/NegativePowerBoundaryMoments.lean) | La comparaison affine donne une queue de Laplace uniforme, même lorsque son échelle temporelle s’annule. L’identité de Mellin donne tous les moments inverses d’ordre strictement inférieur au paramètre de forme. Pour un indice de singularité ω sous ce seuil, Lean sélectionne un exposant extérieur strictement supérieur à un. Pour 0 < ω < 1, Hölder donne la borne d’occupation quadratique avec q = 2/(1−ω). Le passage à l’inversion de marché et à la convergence des adjoints reste à établir. |
| Proposition 14.3, deux obstructions pour exp–OU | [`not_expOUCompensatingFactor_bounded`](../DufetelleMath/MathematicalFinance/ExponentialOUProductObstruction.lean) | La pondération exponentielle translate exactement la moyenne gaussienne et conserve la variance. L’intégrale de queue sur `[y,y+1/y]` donne un minorant exponentiel divisé par `y` pour le rapport de compensation. La réflexion traite les deux signes de la pente, ce qui exclut la borne uniforme (8) pour un courant de prix non nul. Dans [l’espace d’énergie gaussien](../DufetelleMath/MathematicalFinance/ExponentialOUEnergyObstruction.lean), une bosse lisse translatée de largeur fixe inférieure à la pente absolue fois la variance donne un rapport non borné. Lean vérifie l’échec pour les deux signes de la pente et pour une moyenne gaussienne quelconque, ainsi que l’invariance de l’obstruction de compensation par changement de moyenne. |
| Proposition 15.1 et équations (11)–(12) | [`calibratedWeakPrice_defect_eq`](../DufetelleMath/MathematicalFinance/ExactDualFluxDefect.lean), [`lpNorm_relativeCalibratedVarianceChange_remainder_le`](../DufetelleMath/MathematicalFinance/WeakFluxHolder.lean) et [`integral_markedVarianceDefect_abs_le`](../DufetelleMath/MathematicalFinance/WeakFluxTestBound.lean) | Les deux coefficients physiques ont les variations relatives annoncées, y compris quand le coefficient croisé est nul. Les restes du quotient et de la racine sont exacts. À partir du bilan faible testé et des paires intégrables, Lean obtient le défaut de prix avec les contributions directe, linéaire et non linéaire. Les exposants 8, 8 et 4 contrôlent le reste du quotient dans `L²`. Un contrôle `L²` des incréments et de la variation relative borne la paire faible avec constantes explicites. Le raccord aux formulations faibles des lois marquées et la convergence des coupures restent ouverts. |
| Proposition 18.1, masses en fibre | [`normalizedMarkedFibreFlux_integral_bounds`](../DufetelleMath/MathematicalFinance/FibreMassFluxDefect.lean) et [`physicalMarkedFibreFlux_integral_bounds`](../DufetelleMath/MathematicalFinance/PhysicalMarkedFibreFlux.lean) | Les trois écarts de masse sont bornés par le déplacement pondéré de la loi totale. Les identités ponctuelles donnent ensuite les bornes de variation totale `q z (zᵢ + 3 Gᵢ z)`, `q z (zᵢ / 2 + 5 Gᵢ z)` et `ξ √θ q z (zᵢ + 5 Gᵢ z)`, avec le facteur CIR physique `ξ √y`. Les incréments normalisés des trois flux sont aussi bornés. Les marques peuvent être signées et le facteur peut être non borné. Le [contrôle dans le pivot gamma](../DufetelleMath/MathematicalFinance/CIRNormalizedGammaMoments.lean) donne `√(4 + 1/ν)` par Cauchy–Schwarz. Lean calcule `J = ν/(ν−1)` et `Kₘ = 1+1/ν` sous la loi gamma de la référence. Le [reste de prix testé](../DufetelleMath/MathematicalFinance/MarkedFibrePriceRemainder.lean) sépare le déplacement de surface, contrôle les paires par intégration au facteur puis dans `L²(q dt dx)`, et donne la différentiabilité de Fréchet avec des taux d’ordre `α > 1/2` après annulation du défaut faible linéaire. Les bornes de déplacement pour les branches sélectionnées et le passage aux coupures non compactes restent à établir. |
| Proposition 18.2, construction de concentration | [`cirConcentratingProduct_marginals_eq`](../DufetelleMath/MathematicalFinance/CIRConcentrationProfile.lean), `exists_cirConcentratingGammaProfile` et [`integral_cirConcentratingDiagonalPairing_eq`](../DufetelleMath/MathematicalFinance/CIRConcentrationScaling.lean) | Les profils lisses de prix, de facteur gamma et de temps existent. La perturbation positive conserve ses deux marginales, avec trace commune à amplitude nulle, et le reste diagonal exact est calculé. Le changement d’échelle parabolique donne les identités de norme carrée et une primitive spatiale de la dérivée temporelle. À coefficients gelés, le terme diagonal testé est l’énergie du profil affectée du signe moins et divisée par la largeur. Lean vérifie la comparaison de la norme duale au test et le critère abstrait de non-différentiabilité. Le [passage aux coefficients variables](../DufetelleMath/MathematicalFinance/CIRConcentrationCoefficientLimit.lean) conserve ce minorant inversement proportionnel à la largeur, uniformément sur le plateau. Les tests à une dérivée en prix sont bornés, et une correction bornée conserve le minorant. L’[énergie du test séparé](../DufetelleMath/MathematicalFinance/CIRConcentrationTestNorm.lean) a une borne inversement proportionnelle à la largeur, avec coefficient de Dirichlet strictement positif pour un profil non constant. Les [estimations de la perturbation physique](../DufetelleMath/MathematicalFinance/CIRConcentrationScoreEnergy.lean) calculent les dérivées, majorent l’énergie spatiale intégrée en temps par l’ordre `ℓ` et contrôlent le taux temporel dans le dual via sa primitive en prix. Les [courants croisés du générateur](../DufetelleMath/MathematicalFinance/CIRConcentrationGeneratorCurrents.lean) ont la dérivée de `yπ(y)` et le moment correctif exact `1/(ν−1)`. Le [critère assemblé sur la bande de temps](../DufetelleMath/MathematicalFinance/CIRConcentrationGeneratorTest.lean) donne l’échec de la différentiabilité quand le bilan faible et les identités de norme relient les estimations. Reste à établir ces identifications pour le générateur complet dans le graphe transporté. |
| §22 et lemme 22.1, réplication par vanilles et noyaux ordonnés | [`integral_logSquared_eq_vanillaPriceStrip`](../DufetelleMath/MathematicalFinance/LogSquaredVanillaReplication.lean), [`sq_norm_markedForwardRate_eq_market_kernels`](../DufetelleMath/MathematicalFinance/OrderedSquarePriceKernels.lean), `sum_markedForwardRate_eq_portfolio_kernels` et `ae_hasDerivAt_logSquareMaturity_eq_volterra` | L’intégration par parties donne la réplication trajectorielle du carré du log. Le premier moment du cours contrôle la queue des calls et le carré du log contrôle l’intégrabilité des puts près de zéro. Fubini donne la réplication du prix aux taux nuls. La diagonale temporelle de mesure nulle donne le facteur deux du demi-moment ordonné, et la somme finie conserve les poids signés. Sous l’isométrie et la covariance chronologique spécifiées, le calcul donne les noyaux de prix. Pour les noyaux intégrables sur la bande des maturités, le prix est absolument continu et sa dérivée vaut `b f_b` presque partout. Le [raccord d’Itô](../DufetelleMath/MathematicalFinance/MarkedItoChronologicalCovariance.lean) vérifie séparément le terme diagonal et la covariance ordonnée pour les deux jambes stochastiques. L’orthogonalité des intégrales en énergie finie découle de la martingalité du produit des browniens. La covariance avec le facteur à la date `t` utilise sa représentation d’Itô sur le préfixe et annule la donnée initiale aléatoire. Le prix de la trajectoire se raccorde au calcul hilbertien via l’intégrale de Bochner. L’existence et l’identification de la représentation pour les facteurs particuliers du §22.1 restent à établir. |
| Théorème 22.2, existence et unicité de la branche de moments | [`LogSquareVolterraData.update_mem`](../DufetelleMath/MathematicalFinance/LogSquareVolterraBand.lean), [`LogSquareVolterraData.abs_iterate_bandUpdate_sub_le`](../DufetelleMath/MathematicalFinance/LogSquareVolterraPicard.lean), [`exists_logSquareVolterra_leverage_ae`](../DufetelleMath/MathematicalFinance/LogSquareVolterraAEData.lean) et [`exists_logSquareVolterra_maturity_calibration`](../DufetelleMath/MathematicalFinance/LogSquareVolterraMaturity.lean) | La mise à jour conserve les bornes exactes de `b` du manuscrit. La comparaison des itérés a le facteur `(L t)^n/n!`. La convergence donne une fonction mesurable et la même borne impose l’unicité. Les versions bornées des données conservent les intégrales de préfixe presque partout par Fubini, et toute solution non négative presque partout admet un représentant dans la bande. La primitive du taux calibré reproduit la courbe absolument continue à chaque maturité. Le [résolvant en norme](../Foundations/Analysis/BoundedVolterraOperator.lean) somme les puissances factorielles du noyau normalisé sur `L∞`. Le [jacobien effectif](../DufetelleMath/MathematicalFinance/LogSquareVolterraAnalytic.lean) est inversible avec la constante exponentielle du manuscrit. La branche locale positive est analytique et a pour dérivée cet inverse. Le [reste du taux](../DufetelleMath/MathematicalFinance/LogSquareVolterraLinearization.lean) a la constante quadratique `H/2` sur la bande. Le [prix du portefeuille](../DufetelleMath/MathematicalFinance/LogSquareVolterraPrice.lean) est analytique en levier et en taux calibré, avec les poids signés, et son terme dérivé transpose le noyau par Fubini. Le [résolvant rétrograde](../Foundations/Analysis/BackwardVolterraOperator.lean) se déduit par réflexion du temps. L’[adjoint de prix](../DufetelleMath/MathematicalFinance/LogSquareVolterraAdjoint.lean) résout l’équation rétrograde avec la source exacte et est unique dans `L²`. La dérivée du prix calibré est l’intégrale de l’adjoint contre le choc de taux. Le [noyau sécant normalisé](../DufetelleMath/MathematicalFinance/LogSquareVolterraQuantitative.lean) donne la stabilité inverse de constante `L₀` pour deux leviers quelconques de la bande et le reste d’inversion `L₀³ H/2`. Le [reste du portefeuille signé](../DufetelleMath/MathematicalFinance/LogSquareVolterraPriceBounds.lean) a la constante `(T M_W H L₀² + D_W L₀³ H)/2` dans les coordonnées de taux. Le calcul inclut le poids diagonal dans `M_W`. La construction de la loi de prix et de facteur reste ouverte. |
| Théorème 22.2, projection de la variance de la loi | [`exists_logPriceTime_conditionalVariance`](../DufetelleMath/MathematicalFinance/LogPriceTimeProjection.lean) | Pour un facteur positif intégrable et un levier de temps déterministe, Lean construit un représentant mesurable et strictement positif du moment conditionnel sachant le temps et le log-prix. La variance locale est le produit du levier par ce moment. La substitution préserve exactement la variance LSV sur les trajectoires et le bilan scalaire contre les tests bornés. Cette identification s’applique à une loi de trajectoires donnée. |
| Théorème 19.1, estimation de l’inverse triangulaire | [Projection physique](../DufetelleMath/MathematicalFinance/CIRLightProjectionFromPricePaths.lean) · [Budget de l’inverse](../Foundations/Analysis/TriangularEvolutionUniformBudget.lean) · [Rang un au poids lourd](../DufetelleMath/MathematicalFinance/CIRHeavyRankOrbitFromFullGraph.lean) | Pour les chemins continus de coefficients de prix, l’équation marginale scalaire est la projection exacte de l’équation légère complète. Le budget des deux inverses diagonaux, des changements de coordonnées et de l’opérateur complet donne un budget de l’inverse triangulaire. Le coût des dérivées en prix du forçage de rang un au poids lourd est contrôlé à partir de l’état léger complet. |
| Théorème 19.1, espaces des dérivées faibles en prix | [États par poids](../DufetelleMath/MathematicalFinance/CIRUniformTimeEnergyPriceSpace.lean) · [Données aux deux poids](../DufetelleMath/MathematicalFinance/CIRTwoWeightFluxPriceSpace.lean) | À chaque poids, des équations distributionnelles fermées relient les dérivées faibles successives dans les bandes et imposent les mêmes traces continues. Pour une paire de flux normalisés, les normes de données comprennent une dérivée de prix de plus au poids léger. La restriction des deux courants du poids lourd au poids léger est contractante. Leur compatibilité définit un espace complet de données. |
| Théorème 19.1, changement de centre et essais au bord | [Transport de l’équation locale](../DufetelleMath/MathematicalFinance/CIRLocalEvolutionCenterTransport.lean) · [Transport de la trace continue](../DufetelleMath/MathematicalFinance/CIRTimeGraphCenterTransport.lean) · [Essais compacts au bord](../DufetelleMath/MathematicalFinance/CIRJointTestMultiplier.lean) | Le rapport des deux poids définit l’adjoint de transport des tests. La correction exacte du score de prix rend la forme locale et la dérivée temporelle compatibles avec le changement de centre. La trace continue se transporte avec l’état de Bochner. Un essai lisse à support compact peut toucher ou traverser zéro et conserve son jet pondéré usuel dans le graphe fermé. Le [générateur vertical](../DufetelleMath/MathematicalFinance/CIRClosedVerticalGenerator.lean) se retrouve par l’identité faible du flux sur tout le graphe léger, par intégration sur les fibres puis densité. Les [sources de Bochner](../DufetelleMath/MathematicalFinance/CIRBochnerLoadCenterTransport.lean) suivent aussi le changement de centre lorsque leurs courants normalisés représentent la même paire physique. La [compatibilité aux deux poids](../DufetelleMath/MathematicalFinance/CIRBochnerLoadWeightAgreement.lean) donne le même forçage sur un essai léger et sur son relèvement divisé au poids lourd. Par [unicité de la résolution](../DufetelleMath/MathematicalFinance/CIRTimeGraphCenterUniqueSolve.lean), les états et les traces locales coïncident après transport. Cet accord vaut pour la [résolution légère complète](../DufetelleMath/MathematicalFinance/CIRLightPhysicalSolveCenter.lean) et pour la [résolution lourde avec le rang un](../DufetelleMath/MathematicalFinance/CIRHeavyPhysicalSolveCenter.lean) lorsque les représentants physiques concordent. Les translations en prix commutent avec le changement de centre et la restriction du poids. |
| Théorème 19.1, loi physique et calibration conditionnelle | [Moment relatif](../DufetelleMath/MathematicalFinance/CIRCenteredFactorMomentFormula.lean) · [Calibration](../DufetelleMath/MathematicalFinance/CIRCenteredLawIntegrableCalibration.lean) · [Moments globaux](../DufetelleMath/MathematicalFinance/CIRPhysicalDensityMomentBudget.lean) | Pour tout état relatif centré, de carré intégrable et dont la densité est non négative, le moment conditionnel du facteur est strictement positif. Il vaut la moyenne gamma de référence multipliée par la correction relative du flux. La variance obtenue en divisant par ce moment a la même intégrale absolue que la cible et son espérance conditionnelle en prix est cette cible. Les moments globaux se calculent dans le pivot de densité et leur budget dépend du moment gamma de référence et de la norme de la densité. |
| Théorème 19.1, poids gamma et dissipation centrée | [Inégalités de Hardy gamma](../Foundations/Probability/GammaHardy.lean) · [Énergie centrée du CIR stationnaire](../DufetelleMath/MathematicalFinance/CIRStationaryCenteredEnergy.lean) | Sur le noyau d’essais à support compact intérieur, l’intégration par parties donne les deux constantes de Hardy publiées. Le poids `1+y` combine les gammas de formes `ν` et `ν+1`. Le courant gamma annule exactement la partie croisée intégrée dans la fibre. Le moment inverse du facteur normalisé vaut `ν/(ν−1)`, d’où le coefficient `(ν−1)/ν` dans la comparaison d’énergie centrée. Les bornes d’intégrales quadratiques pondérées passent à la limite sous convergence en mesure et convergence des majorants. Les deux intégrales locales d’énergie impliquent aussi la trace nulle du courant yπf au bord pour les profils dérivables. Les [coupures lisses aux deux extrémités](../DufetelleMath/MathematicalFinance/CIRGammaEnergyCutoffs.lean) approchent les tests constants en facteur dans les deux normes pondérées, y compris après relèvement par un profil de prix. La moyenne du courant horizontal linéarisé est exactement nulle et les moments du noyau de rang un sont explicites aux deux niveaux. La moyenne et la projection d’énergie horizontale sont bornées par le moment inverse de la gamma. Le [poids lisse de localisation](../DufetelleMath/MathematicalFinance/CIRPriceLocalization.lean) a un score borné par un, contrôle les translations et relie la masse pondérée aux masses par bande. L’[inclusion de l’évolution à trace nulle](../Foundations/Analysis/ZeroTraceTimeEnergyEmbedding.lean) réalise conjointement la trace continue et l’état de Bochner, avec norme au plus `√2`. L’[accord entre les deux poids](../DufetelleMath/MathematicalFinance/CIRTimeEnergyWeightAgreement.lean) déduit l’égalité des traces de l’égalité des états restreints au poids léger. L’[espace complet à deux poids](../DufetelleMath/MathematicalFinance/CIRTwoWeightTimeEnergyPriceSpace.lean) impose cet accord à tous les ordres communs et conserve un ordre de prix supplémentaire au poids léger. La [restriction des chemins de coefficients](../DufetelleMath/MathematicalFinance/CIRLocalClassInitialInterval.lean) retrouve le représentant de la même forme locale sur tout sous-intervalle initial. L’[inverse de cette forme](../DufetelleMath/MathematicalFinance/CIRLocalClassInitialInverse.lean) commute avec la restriction. Les [charges brutes et projetées](../DufetelleMath/MathematicalFinance/CIRPhysicalLoadInitialInterval.lean) gardent leurs représentants sur le sous-intervalle lorsque ceux des coefficients, courants et états coïncident. Les [jets de la charge lourde totale](../DufetelleMath/MathematicalFinance/CIRHeavyPhysicalFluxJet.lean) combinent le budget de la source initiale et celui du rang un calculé sur l’état centré léger. Les [deux profils relatifs de flux](../DufetelleMath/MathematicalFinance/CIRRelativeFluxProfiles.lean) sont analytiques à la référence dans une algèbre de Banach commutative. Leurs dérivées contiennent la correction entière du quotient dans le courant horizontal et la demi-correction dans la covariance. Une évaluation réelle retrouve le quotient physique et sa racine positive. La [correction de relèvement marginal](../DufetelleMath/MathematicalFinance/CIRCenteredFluxBounds.lean) rend le courant source centré et a les coûts quadratiques exacts `1/(ν−1)` et `1/(ν−1)+1/rate` pour les deux poids, multipliés par le carré du coefficient scalaire. Le terme horizontal de rang un consomme une fraction arbitraire de l’énergie du gradient avec un reste explicite d’ordre zéro. Le [graphe d’énergie pondéré](../DufetelleMath/MathematicalFinance/CIRWeightedEnergyGraph.lean) complète les tests intérieurs dans les trois composantes de la norme physique. Les deux dérivées faibles passent à la fermeture et la densité détermine le jet. Le [projecteur de moyenne](../DufetelleMath/MathematicalFinance/CIRMeanEnergyProjection.lean) prolonge le relèvement compact. Sur les essais la moyenne commute avec la dérivée en prix et son énergie de gradient est bornée avec le coefficient ν/(ν−1). Le noyau du projecteur est la marginale nulle sous la gamma originale, aux deux poids. Les [multiplicateurs de Hardy](../DufetelleMath/MathematicalFinance/CIRWeightedHardy.lean) prolongent les deux inégalités au graphe fermé avec leurs constantes de masse et de gradient. Les produits par √y et par 1/√y définissent des applications linéaires bornées vers le pivot. Les [applications de flux physiques](../DufetelleMath/MathematicalFinance/CIRPhysicalFluxMaps.lean) réalisent les moments de la densité et du gradient sous la gamma originale. Elles vérifient leur relation de dérivée faible en prix ainsi que le courant affine divisé par √m dans le pivot. La [forme spatiale linéarisée](../DufetelleMath/MathematicalFinance/CIRLinearizedSpatialForm.lean) assemble les flux locaux, les termes de rang un, les corrections de poids des tests et la réaction scalaire. Elle est bilinéaire continue sur le graphe et réalise les courants physiques sous les deux poids. La [coercivité principale fermée](../DufetelleMath/MathematicalFinance/CIRClosedPrincipalEnergy.lean) utilise l’annulation du moment inverse du gradient à marginale nulle. Au poids léger elle conserve la marge (1−r)/2 et le coefficient horizontal exact (ν−1)/ν. Une inégalité de Gårding vérifiée sur les essais compacts centrés passe à toute la fermeture. Les [identités de transport du graphe fermé](../DufetelleMath/MathematicalFinance/CIRClosedTransportEnergy.lean) donnent les coûts de masse et de queue du courant affine, l’orthogonalité du gradient centré et le budget du terme croisé de covariance par transport du premier moment. Les [budgets stationnaires](../DufetelleMath/MathematicalFinance/CIRStationaryEnergyBudgets.lean) raccordent la coercivité principale au test gradient du courant physique. Ils contrôlent les deux moments, les deux relèvements ainsi que les corrections par le score du prix. Un [seuil explicite de variance](../DufetelleMath/MathematicalFinance/CIRGardingBudgetClosure.lean) absorbe le coût de queue proportionnel à a+√a. Sur le [graphe temporel à trace nulle](../DufetelleMath/MathematicalFinance/CIRCenteredTimeEnergy.lean), une borne uniforme de Gårding contrôle l’état et sa dérivée duale. Dans le cadre hilbertien général, l’[inverse à pivot positif fixe](../Foundations/Analysis/FixedPivotGalerkinExistence.lean) donne une solution unique pour chaque source duale sous ce même bilan et la continuité de la forme. L’estimation de Galerkin indépendante de la dimension passe à la limite faible sur les essais d’espace et de temps. Au poids léger, le [bilan diagonal exact](../DufetelleMath/MathematicalFinance/CIRLightSpatialEnergy.lean) décompose la forme physique en termes principaux, courants affines, corrections de rang un, score du prix et réaction. Les [estimations des courants d’ordre inférieur](../DufetelleMath/MathematicalFinance/CIRLowerFluxBudgets.lean) contrôlent les deux corrections de score et le rang un contre le gradient. Le [bilan combiné](../DufetelleMath/MathematicalFinance/CIRStationaryEnergyCombination.lean) absorbe le reste dans la dissipation sous le seuil de variance. L’[inverse centré à pivot fixe](../DufetelleMath/MathematicalFinance/CIRCenteredTimeInverse.lean) s’applique au graphe CIR sous un bilan uniforme de Gårding et une famille continue de formes. La [borne physique au poids léger](../DufetelleMath/MathematicalFinance/CIRStationaryPhysicalGarding.lean) vérifie l’inégalité uniforme de Gårding sous les enveloppes de dérivées en prix et un seuil explicite de variance. Les constantes ne dépendent pas de la bande de prix. Au poids lourd, la [restriction du graphe spatial](../DufetelleMath/MathematicalFinance/CIREnergyWeightRestriction.lean) conserve les trois coordonnées et la marginale gamma au poids léger. Les [moments exacts du noyau de rang un](../DufetelleMath/MathematicalFinance/CIRHeavyRankMoments.lean) donnent un [forçage au poids lourd](../DufetelleMath/MathematicalFinance/CIRLightHeavyRankForcing.lean) borné par l’état et le gradient au poids léger. Le [score vertical](../DufetelleMath/MathematicalFinance/CIRHeavyVerticalScore.lean) consomme une fraction arbitraire de l’énergie verticale avec un coût de masse. La [forme locale](../DufetelleMath/MathematicalFinance/CIRLocalSpatialDiagonal.lean) garde la diffusion, le transport affine et les scores des poids. Son [estimation de Gårding](../DufetelleMath/MathematicalFinance/CIRLocalPhysicalGarding.lean) vaut aux poids léger et lourd sous un seuil explicite de variance. Les moments de rang un interviennent alors comme source connue. Les [enveloppes communes en temps](../DufetelleMath/MathematicalFinance/CIRStationaryPhysicalUniform.lean) donnent les mêmes constantes de Gårding à chaque instant. Une famille continue admet alors l’inverse à pivot fixe dans le [graphe centré](../DufetelleMath/MathematicalFinance/CIRStationarySpatialRestriction.lean) sous le bilan centré, ou dans le [graphe complet](../DufetelleMath/MathematicalFinance/CIRUncenteredTimeInverse.lean) sous le bilan local. Dans l’[identité entre essais faibles](../DufetelleMath/MathematicalFinance/CIRHeavyWeakTestWeight.lean), diviser l’essai lourd par 1+y annule le terme de score vertical et restitue le test léger. Après restriction de l’état, le test divisé conserve les [appariements de masse](../DufetelleMath/MathematicalFinance/CIRHeavyLightMassTransfer.lean) et les [appariements de forme locale](../DufetelleMath/MathematicalFinance/CIRHeavyLightLocalForm.lean) aux deux poids. Le [transfert temporel par essais denses](../Foundations/Analysis/EvolutionDenseTestTransfer.lean) reconstruit la dérivée duale à partir de l’équation restreinte lorsque la forme, la masse et le forçage coïncident sur les essais. Le [théorème de trace au pivot](../Foundations/Analysis/ZeroTracePivotContinuity.lean) donne un représentant continu unique à valeur initiale nulle. Le carré de sa norme à tout instant est borné par deux fois le produit des normes de Bochner de l’état et de sa dérivée duale. La preuve utilise la convergence forte des [moyennes temporelles rétrogrades](../Foundations/Analysis/BochnerBackwardMeanPointwise.lean) et l’identité d’énergie pour les primitives vectorielles. Les [translations en prix du graphe fermé](../DufetelleMath/MathematicalFinance/CIRPriceShiftGraph.lean) ont un coût au plus `exp(|h|/2)` aux deux poids, uniformément en la bande. Elles transportent les trois coordonnées du jet et commutent avec les [moments sous la gamma originale](../DufetelleMath/MathematicalFinance/CIRPriceShiftMoments.lean). Le sous-espace à marginale nulle est donc stable par translation. Les [sources physiques normalisées](../DufetelleMath/MathematicalFinance/CIRFluxSourceTransfer.lean) sont des formes duales bornées et coïncident sur les essais divisés pour deux représentants compatibles du courant. La [source de rang un](../DufetelleMath/MathematicalFinance/CIRHeavyRankForcingCompatibility.lean) issue de l’état léger garde son représentant dans le poids léger après relèvement au poids lourd. Le [transfert temporel CIR](../DufetelleMath/MathematicalFinance/CIRHeavyLightEvolutionTests.lean) identifie l’état lourd restreint à une solution légère quand les formes et les sources vérifient ces identités sur les essais intérieurs. La [continuité des formes](../DufetelleMath/MathematicalFinance/CIRSpatialFormContinuity.lean) relie la continuité des coefficients en norme essentielle à celle des opérateurs sur les graphes fermés. Le [bilan local uniforme](../DufetelleMath/MathematicalFinance/CIRLocalPhysicalUniform.lean) donne des constantes communes à tous les instants aux deux poids sous les enveloppes physiques. Pour les [évolutions locales](../DufetelleMath/MathematicalFinance/CIRHeavyLightLocalEvolution.lean), l’accord des représentants des coefficients et des sources identifie par injectivité la restriction de l’état lourd à l’unique solution légère. Les [inverses pour des coefficients continus](../DufetelleMath/MathematicalFinance/CIRContinuousCoefficientEvolution.lean) construisent l’évolution centrée et l’évolution locale directement à partir des six coefficients et de leur bilan de Gårding. Un [changement de centre](../DufetelleMath/MathematicalFinance/CIRPriceCenterEquivalence.lean) préserve les trois coordonnées physiques et donne une équivalence bornée, avec un coût au plus `exp(|j−k|/2)` pour les centres `j` et `k`. Dans les [appariements de tests](../DufetelleMath/MathematicalFinance/CIRPriceShiftWeakPairings.lean), la translation du champ passe au test avec le pas opposé. Le [relèvement constant en facteur](../DufetelleMath/MathematicalFinance/CIRConstantPriceGraph.lean) appartient au graphe fermé par convergence des coupures à zéro et à l’infini. Le [projecteur de marginale](../DufetelleMath/MathematicalFinance/CIRConstantMeanOrthogonality.lean) restitue la moyenne gamma originale et son image est orthogonale aux états centrés dans le pivot léger. Le [courant horizontal fermé](../DufetelleMath/MathematicalFinance/CIRLightFluxMarginalZero.lean) a une moyenne physique nulle. La [forme linéarisée légère](../DufetelleMath/MathematicalFinance/CIRCenteredFormConstantTest.lean) d’un état centré s’annule ainsi sur les essais constants en facteur. La [trace au pivot](../Foundations/Analysis/ZeroTracePivotTraceMap.lean) est une application linéaire bornée par `√2` sur le graphe temporel. L’[extension de l’évolution centrée](../DufetelleMath/MathematicalFinance/CIRPhysicalCenteredFullEvolution.lean) satisfait l’équation linéarisée complète au poids léger avec la source évaluée sur la projection centrée des essais. La [décomposition du rang un](../DufetelleMath/MathematicalFinance/CIRPhysicalRankOneSource.lean) transforme cette équation en équation locale avec un forçage connu. Le [forçage physique lourd](../DufetelleMath/MathematicalFinance/CIRHeavyRankSourcePairing.lean), calculé à partir de l’état léger, retrouve ce forçage sur les essais divisés. Le [relèvement temporel abstrait](../Foundations/Analysis/EvolutionHeavyLift.lean) résout l’équation lourde à partir de son inverse local et identifie l’état restreint sous les identités de tests. Le [relèvement physique à deux poids](../DufetelleMath/MathematicalFinance/CIRPhysicalTwoWeightEvolution.lean) résout l’équation lourde locale avec le rang un évalué sur la solution légère. La restriction de l’état lourd est l’état léger lorsque les sources de base sont compatibles et l’opérateur local léger est injectif. Le [passage à la limite des différences](../DufetelleMath/MathematicalFinance/CIRWeakPriceDifference.lean) donne la dérivée faible contre les essais intérieurs. Une borne des quotients en norme d’énergie construit le jet dérivé sur le [graphe spatial](../DufetelleMath/MathematicalFinance/CIRPriceDerivativeClosure.lean) et dans le [graphe de Bochner](../DufetelleMath/MathematicalFinance/CIRBochnerPriceDerivative.lean) par compacité faible et convergence des appariements de tests. La [translation adjointe](../DufetelleMath/MathematicalFinance/CIRPriceAdjointGraph.lean) échange les arguments du pivot pondéré par translation opposée et multiplication par le rapport exact des poids. La borne de ce [multiplicateur](../DufetelleMath/MathematicalFinance/CIRPriceMultiplier.lean) utilise l’inégalité de Hardy. Le [commutateur d’évolution](../Foundations/Analysis/EvolutionGraphCommutator.lean) ramène la différence des graphes temporels au défaut de la source transposée et au commutateur de la forme spatiale. Les [sources de rang un](../DufetelleMath/MathematicalFinance/CIRRankSourceContinuity.lean) dépendent continûment des coefficients en norme essentielle dans les deux constructions, y compris quand l’état léger fournit la source lourde. La [transposition des formes physiques](../DufetelleMath/MathematicalFinance/CIRPriceShiftSpatialForm.lean) translate les courants et les moments gamma et ajoute au score de prix la différence des dérivées logarithmiques du poids. Elle donne une [borne du commutateur spatial](../DufetelleMath/MathematicalFinance/CIRSpatialPriceCommutator.lean) en norme d’opérateur à partir des défauts de translation des coefficients. La restriction à marginale nulle conserve cette borne, grâce à la [translation adjointe centrée](../DufetelleMath/MathematicalFinance/CIRCenteredPriceAdjoint.lean). Un [bilan de la coordonnée de Bochner](../Foundations/Analysis/EvolutionSpatialDifferenceBound.lean) transmet une borne d’ordre un du commutateur et de la source aux différences de l’état. Des [coefficients lipschitziens en prix](../DufetelleMath/MathematicalFinance/CIRPhysicalPriceIncrement.lean) donnent un commutateur d’ordre un pour les deux formes. La [différence de la source de Bochner](../DufetelleMath/MathematicalFinance/CIRPhysicalBochnerFluxIncrement.lean) est contrôlée par la différence de la paire de flux normalisés et par les variations des scores. Pour l’évolution sur le graphe entier, [les deux bornes d’ordre un et l’estimation de l’inverse](../DufetelleMath/MathematicalFinance/CIRUncenteredEvolutionPriceDerivative.lean) donnent une première dérivée faible dans l’espace de Bochner. L’[évolution locale avec source de flux](../DufetelleMath/MathematicalFinance/CIRLocalPriceRegularity.lean) assemble ces estimations pour les coefficients physiques et donne le jet de dérivée avec une borne explicite à partir des incréments des données. Un [résultat de compacité faible du graphe temporel](../Foundations/Analysis/ZeroTraceSpatialDerivative.lean) conserve aussi la coordonnée dérivée en temps et la trace initiale nulle quand les différences sont bornées dans le graphe entier. La [borne obtenue par le commutateur](../Foundations/Analysis/EvolutionSpatialDifferenceBound.lean) vaut dans ce graphe entier. Les [translations physiques](../DufetelleMath/MathematicalFinance/CIRTimeGraphPriceDerivative.lean) réalisent cette fermeture aux deux poids, y compris sur le graphe à marginale nulle. L’[estimation centrée](../DufetelleMath/MathematicalFinance/CIRPriceEvolutionGraphRegularity.lean) conserve la trace initiale, et la [restriction de la source](../DufetelleMath/MathematicalFinance/CIRCenteredFluxPriceRestriction.lean) conserve la borne de son incrément. L’[équation locale à source de flux](../DufetelleMath/MathematicalFinance/CIRLocalZeroTracePriceRegularity.lean) donne la première dérivée avec sa coordonnée temporelle. La [forme complète sur le graphe centré](../DufetelleMath/MathematicalFinance/CIRCenteredZeroTracePriceRegularity.lean) donne aussi cette dérivée avec la source physique restreinte. Si les charges des quotients convergent fortement, leur limite vérifie [l’équation d’évolution différenciée](../Foundations/Analysis/ZeroTraceSpatialDerivativeLoadLimit.lean). Les [translations en prix de l’état](../DufetelleMath/MathematicalFinance/CIRPriceGraphStrongContinuity.lean) convergent fortement dans les graphes physiques et dans la coordonnée de Bochner. Une [dérivée faible de la paire de flux normalisés](../DufetelleMath/MathematicalFinance/CIRBochnerFluxPriceDerivative.lean) donne une dérivée forte de sa translation dans le pivot de Bochner. Sa norme contrôle l’incrément des données avec un facteur indépendant du centre de prix. Une chaîne finie de telles dérivées donne une famille translatée de même régularité, avec identification des dérivées successives. Le [reste de Taylor des coefficients dans la norme essentielle](../DufetelleMath/MathematicalFinance/CIRBochnerCoefficientDerivative.lean) donne une dérivée forte de l’orbite translatée, uniforme en temps. Une chaîne de dérivées donne la régularité d’ordre fini. La [dérivée de la forme translatée](../DufetelleMath/MathematicalFinance/CIRShiftedFormDerivative.lean) tient compte du courant complet au poids choisi et de la dérivée du score de localisation. Une [famille translatée de formes et de charges](../Foundations/Analysis/SmoothTransportedEvolution.lean) de classe donnée transmet cette régularité au graphe temporel entier sous l’inversibilité de l’opérateur au point de base. Les [budgets de perturbation et de charge](../DufetelleMath/MathematicalFinance/CIRUniformSpatialCoefficientBudget.lean) sont uniformes en centre aux deux poids. Le [score de localisation](../DufetelleMath/MathematicalFinance/CIRPriceBandScoreSmooth.lean) a des bornes uniformes à tout ordre fini. La [loi de groupe des translations](../DufetelleMath/MathematicalFinance/CIRTimeGraphTranslationGroup.lean) vaut pour les deux coordonnées des graphes local et centré. La [forme d’énergie en classe de Bochner](../Foundations/Analysis/BochnerEnergyFormClass.lean) dépend polynomialement de ses champs. Pour les [évolutions translatées](../Foundations/Analysis/SmoothClassEvolutionTransport.lean) en classes bornées, les dérivées successives de l’orbite s’obtiennent en translatant leur valeur à l’origine. Une [borne binomiale](../Foundations/Analysis/SmoothLinearEvolutionDerivativeBound.lean) contrôle leur norme à partir de l’estimation de l’inverse d’ordre zéro. Les [dérivées fortes des translations temporelles](../DufetelleMath/MathematicalFinance/CIRTimeGraphShiftWeakDerivative.lean) vérifient les identités de dérivée faible en prix sur les graphes entier et centré. La [correction du score dans la norme de Bochner](../DufetelleMath/MathematicalFinance/CIRTranslatedBoundedFields.lean) est régulière à tout ordre fini. La [charge de flux](../DufetelleMath/MathematicalFinance/CIRBochnerAffineFluxSource.lean) dépend continûment des classes de scores via une application affine et reprend la régularité des chemins de scores et de flux. Une [récurrence uniforme](../Foundations/Analysis/UniformEvolutionDerivativeRecurrence.lean) transmet les bornes d’ordre zéro à tous les ordres finis. Une [estimation sur une bande unitaire](../Foundations/Analysis/UnitIntervalPrimitiveBound.lean) contrôle une primitive à valeurs dans un espace de Banach par deux normes quadratiques. Les [produits scalaires et vectoriels](../Foundations/Analysis/BochnerScalarMultiplication.lean) conservent leurs constantes dans les [normes mixtes en temps](../Foundations/Analysis/BochnerBilinearMixed.lean). La [forme physique translatée](../DufetelleMath/MathematicalFinance/CIRTranslatedBochnerForm.lean) rassemble les six champs en norme essentielle et respecte la transposition exacte du test pour les courants local et complet. La [charge physique translatée](../DufetelleMath/MathematicalFinance/CIRTranslatedBochnerLoad.lean) est la translation duale de sa valeur à l’origine. Pour l’[équation locale aux deux poids](../DufetelleMath/MathematicalFinance/CIRLocalTranslatedEvolutionRegularity.lean), la régularité des chemins des coefficients et des flux passe au graphe entier et donne les dérivées faibles successives en prix, sous l’inversibilité à l’origine. Un [jet borné de champs](../DufetelleMath/MathematicalFinance/CIRBochnerCoefficientJetRegularity.lean) suffit à la régularité en norme essentielle. L’[inverse de Gårding](../Foundations/Analysis/BoundedFormClassGardingInverse.lean) s’applique à la classe de la forme dès qu’elle admet le représentant continu requis. La [charge constante en temps](../Foundations/Analysis/ConstantBochnerTimeNorm.lean) a pour norme la norme spatiale multipliée par la racine carrée de la durée. L’[inverse local pour les coefficients continus](../DufetelleMath/MathematicalFinance/CIRLocalClassInverse.lean) agit sur la forme physique de base avec la borne de Gårding. Le [courant de rang un porté par le poids lourd](../DufetelleMath/MathematicalFinance/CIRHeavyRankPriceShift.lean) translate exactement les moments de l’état léger sous la gamma d’origine. Sa [paire de flux en classe de Bochner](../DufetelleMath/MathematicalFinance/CIRHeavyRankFluxOrbit.lean) reprend la régularité des champs lourds et de l’orbite de l’état léger. La [norme duale de la charge](../DufetelleMath/MathematicalFinance/CIRUniformBochnerFluxLoad.lean) est contrôlée aux deux poids par la norme du flux, avec une constante indépendante du centre. Le défaut porté par un flux stationnaire a ainsi une borne en racine carrée de la durée. La [restriction centrée des classes translatées](../DufetelleMath/MathematicalFinance/CIRCenteredTranslatedClasses.lean) conserve exactement les appariements du courant complet et de la charge aux tests adjoints. L’[inverse centré de Gårding](../DufetelleMath/MathematicalFinance/CIRCenteredClassInverse.lean) porte sur l’opérateur de base de cette orbite. La [composante d’état de l’orbite centrée](../DufetelleMath/MathematicalFinance/CIRHeavyEvolutionPriceRegularity.lean) conserve sa régularité dans le graphe spatial léger de Bochner. Elle fournit au rang un lourd la régularité requise pour la solution locale lourde, sous son équation et l’inversibilité de sa forme de base. La [solution centrée](../DufetelleMath/MathematicalFinance/CIRCenteredTranslatedEvolutionRegularity.lean) hérite de la régularité finie des champs et des flux dans le graphe à trace nulle. Chacune de ses dérivées successives satisfait l’identité faible en prix. L’[inverse local de Gårding](../DufetelleMath/MathematicalFinance/CIRLocalPhysicalPriceJetGarding.lean) donne une solution régulière à partir des orbites des coefficients et d’un jet faible du flux. Les [jets du score de localisation](../DufetelleMath/MathematicalFinance/CIRBochnerScoreTranslation.lean) ont des bornes uniformes à déplacement nul en norme essentielle. Les dérivées de la [forme polynomiale en classes de Bochner](../Foundations/Analysis/BochnerEnergyFormJetNorm.lean) sont bornées par les budgets des jets de ses quatre entrées et les normes des applications spatiales. La [forme physique translatée différentiée](../DufetelleMath/MathematicalFinance/CIRTranslatedSpatialFormJetBudget.lean) est contrôlée par les jets bruts et la correction du score, avec le budget du courant normalisé. Les [normes des familles continues](../DufetelleMath/MathematicalFinance/CIRUniformContinuousFormNorm.lean) et les [constantes de Gårding explicites](../DufetelleMath/MathematicalFinance/CIRStationaryCommonGarding.lean) dépendent des enveloppes physiques communes. Le [moment gamma normalisé](../DufetelleMath/MathematicalFinance/CIRMomentUnitInterval.lean) a un représentant absolument continu dont la borne sur la bande unitaire est indépendante du centre, avec le facteur `exp(√2/2)` pour la conversion de mesure. Le [produit scalaire](../Foundations/Analysis/UnitIntervalScalarSobolevProduct.lean) satisfait le budget de Sobolev sur ces bandes. Les [inverses physiques locaux et centrés](../DufetelleMath/MathematicalFinance/CIRUniformPhysicalClassInverse.lean) ont une borne commune sur les sous-intervalles initiaux sous les enveloppes d’énergie et de coefficients. La [restriction de l’inverse](../Foundations/Analysis/InitialIntervalClassEvolution.lean) commute avec celle de la charge lorsque les formes concordent. Les [jets de la charge translatée](../DufetelleMath/MathematicalFinance/CIRTranslatedFluxLoadJetBudget.lean) sont bornés par les jets du flux et des scores, avec le budget de Hardy uniforme indépendant du centre. Le [moment gamma dans le pivot de prix](../DufetelleMath/MathematicalFinance/CIRPivotFactorMomentTrace.lean) a une trace temporelle continue de valeur initiale nulle et une borne indépendante du centre. La [restriction du moment à une bande](../DufetelleMath/MathematicalFinance/CIRMomentBandOperator.lean) définit une application linéaire bornée vers les fonctions continues. Le [moment gamma sur une bande en temps quadratique](../DufetelleMath/MathematicalFinance/CIRBochnerMomentBandOperator.lean) conserve la borne de l’observation linéaire et représente le moment physique presque partout. Les [tests du moment à trace continue](../Foundations/Analysis/MomentTraceWeakPriceDerivative.lean) donnent l’identité faible en prix à toute date pour une observation qui commute avec les translations. La [récurrence finie en norme](../Foundations/Analysis/UniformAffineEvolutionDerivative.lean) propage une borne d’inverse et les budgets des jets de la forme et du forçage vers les dérivées de l’état. Le [terme spatial de l’opérateur](../Foundations/Analysis/ZeroTraceSpatialClassNorm.lean) a pour budget la norme essentielle de sa forme. Les [orbites physiques aux deux poids](../DufetelleMath/MathematicalFinance/CIRTwoWeightPhysicalPriceOrbits.lean) conjuguent l’inversion centrée légère et l’inversion locale lourde alimentée par le rang un. Sous leurs hypothèses d’inversion et les jets faibles des flux, leurs ordres de régularité peuvent différer. L’[identité de la section centrée](../DufetelleMath/MathematicalFinance/CIRLightSectionFromPricePaths.lean) complète la projection scalaire pour les chemins physiques continus. Les [deux inverses diagonaux](../DufetelleMath/MathematicalFinance/CIRLightInverseFromPricePathBlocks.lean) donnent ensemble l’inverse léger complet. La différence avec la forme locale est le [rang un appliqué à l’état recentré](../DufetelleMath/MathematicalFinance/CIRFullProjectedRankSource.lean). Les [classes temporelles du rang un](../DufetelleMath/MathematicalFinance/CIRFullProjectedBochnerRank.lean) représentent cette correction aux deux poids. Le [transfert d’équation sur des essais denses](../Foundations/Analysis/EvolutionDenseClassTransfer.lean) reconstruit une trajectoire à trace nulle à partir de la restriction de l’état et de la charge. Les jets dans les graphes d’énergie à pivot continu se transportent [entre poids](../DufetelleMath/MathematicalFinance/CIRTimeEnergyWeightPriceJets.lean) et [entre centres](../DufetelleMath/MathematicalFinance/CIRTimeEnergyCenterPriceJets.lean). Le [centrage sous la gamma originale](../DufetelleMath/MathematicalFinance/CIRCenteredProjectionPriceShift.lean) commute avec la translation en prix. Les [moments et le centrage](../DufetelleMath/MathematicalFinance/CIRCenteredProjectionPriceCenter.lean) commutent aussi avec le changement de centre. Les [flux normalisés du rang un](../DufetelleMath/MathematicalFinance/CIRRankFluxPriceCenters.lean) représentent le même champ physique aux deux centres. Les [charges projetées](../DufetelleMath/MathematicalFinance/CIRProjectedRankLoadPriceCenters.lean) et la [charge lourde de Bochner](../DufetelleMath/MathematicalFinance/CIRHeavyProjectedBochnerLoadCenters.lean) se transportent par le transposé sur les essais. L’[équation légère complète](../DufetelleMath/MathematicalFinance/CIRFullLightEvolutionPriceCenters.lean) vérifie ainsi le même transport. Le [relèvement des chemins de prix](../DufetelleMath/MathematicalFinance/CIRPhysicalPriceCoefficientWeights.lean) donne des coefficients concordants aux deux poids. La [forme locale](../DufetelleMath/MathematicalFinance/CIRLocalBochnerFormWeightAgreement.lean) et les [charges projetées de Bochner](../DufetelleMath/MathematicalFinance/CIRFullProjectedBochnerRankAgreement.lean) s’accordent sur les essais divisés. Le [passage à l’équation locale légère](../DufetelleMath/MathematicalFinance/CIRFullLightLocalEquation.lean) ajoute exactement cette correction à la charge. La [paire de traces physiques du moment et de sa dérivée](../DufetelleMath/MathematicalFinance/CIRFactorMomentTracePriceDerivative.lean) vérifie la dérivée faible en prix à toute date. Une [paire faible pondérée](../Foundations/Analysis/WeightedPriceSobolevBand.lean) fournit une observation continue sur la bande unitaire, avec une borne qui dépend seulement de la minoration du poids. Cette observation [conserve la continuité temporelle](../Foundations/Analysis/WeightedPriceBandTrace.lean) en norme uniforme sur la bande. La [primitive à valeurs banachiques](../Foundations/Analysis/WeakBanachUnitInterval.lean) donne le contrôle de bande pour un jet faible de champs vectoriels. Trois [produits mixtes](../Foundations/Analysis/ContinuousBandMixedProducts.lean) placent les normes de prix et de temps quadratiques ou uniformes sur les deux facteurs selon l’ordre considéré. Sur une bande, les [jets scalaires absolument continus](../Foundations/Analysis/WeakScalarPriceJetLeibniz.lean) satisfont la règle faible de Leibniz à tout ordre fini. Le [produit scalaire](../Foundations/Analysis/WeakScalarPriceJetProductNorm.lean) garde le même budget quadratique multiplié par `2^k` à l’ordre `k` lorsque seul le dernier ordre utilise L². Le [produit par un état vectoriel](../Foundations/Analysis/WeakVectorPriceJetLeibniz.lean) vérifie la même règle faible. L’[isométrie par sections](../Foundations/MeasureTheory/ProductL2SectionIsometry.lean) réalise le passage du pivot produit L² aux fibres de Bochner L² et identifie presque partout les sections des représentants. Le [produit des traces continues en temps](../Foundations/Analysis/ContinuousTimeBandProducts.lean) est borné par le produit des normes uniformes et coïncide avec le produit de Bochner. L’[identité de multiplication dans les fibres](../Foundations/Analysis/ProductL2SectionBandMultiplier.lean) donne le même produit dans le pivot conjoint et dans le pivot à valeurs dans L² du facteur. Cette identité vaut pour les [traces temporelles continues](../Foundations/Analysis/ProductL2SectionTimeMultiplier.lean) et pour les [coefficients physiques des deux pivots CIR](../DufetelleMath/MathematicalFinance/CIRProductPivotSections.lean). La [primitive faible à valeurs dans un espace de Hilbert](../Foundations/Analysis/WeakHilbertPricePrimitive.lean) donne un représentant continu et son majorant sur les bandes unitaires. Le [graphe de Sobolev pondéré à fibres hilbertiennes](../Foundations/Analysis/WeightedHilbertPriceSobolevBand.lean) est fermé et se restreint linéairement au représentant continu sur chaque bande. Les [essais faibles sur les sections](../Foundations/Analysis/ProductL2WeakPricePairing.lean) retrouvent par Fubini les appariements des champs conjoints. Les [jets lisses conjoints](../Foundations/Analysis/ProductL2SmoothPriceJet.lean) donnent ainsi des jets faibles après passage aux fibres. La [fermeture du graphe CIR](../DufetelleMath/MathematicalFinance/CIRSquareRootFibrePriceGraph.lean) relie les fibres de `√y u` et `√y uₓ` par cette dérivée faible. Le [raccord en temps](../Foundations/Analysis/ContinuousWeightedHilbertPriceBand.lean) donne une trace continue sur la bande lorsque les deux coordonnées sont continues en temps et satisfont la relation faible presque partout. La [trace de bande du CIR](../DufetelleMath/MathematicalFinance/CIRSquareRootFibrePriceBand.lean) a une borne uniforme en centre sous les deux poids. L’[observation du pivot lourd vers le pivot léger](../DufetelleMath/MathematicalFinance/CIRHeavyPivotSqrtFactor.lean) multiplie l’état par `√y` avec norme au plus un. Elle commute avec les [translations et changements de centre](../DufetelleMath/MathematicalFinance/CIRHeavyPivotSqrtFactorTransport.lean). La restriction des classes centrées conserve les bornes des jets de la forme et de la charge. L’estimation finie porte aussi sur les [équations à trace nulle](../Foundations/Analysis/UniformZeroTraceEvolutionDerivative.lean). Le [moment scalaire physique](../DufetelleMath/MathematicalFinance/CIRContinuousFactorMomentBand.lean) est continu en temps à valeurs dans les fonctions continues de la bande, avec une borne indépendante du centre à partir de deux normes de graphe successives. Les [familles d’énergie CIR compatibles](../DufetelleMath/MathematicalFinance/CIRUniformTimeEnergyFamily.lean) sont complètes sous la norme uniforme des graphes d’énergie à pivots continus. Les [jets faibles finis](../Foundations/Analysis/WeakFiniteJetGraph.lean) sont fermés sous les contraintes linéaires de tests. Les [équations des orbites physiques](../DufetelleMath/MathematicalFinance/CIRPhysicalEvolutionOrbitEquation.lean) transportent la forme et la charge aux deux poids. Le [rang un lourd différentié](../DufetelleMath/MathematicalFinance/CIRHeavyRankOrbitJetBudget.lean) conserve une borne uniforme issue du jet de l’état léger et des champs lourds. L’[observation contractive du graphe temporel léger](../DufetelleMath/MathematicalFinance/CIRCenteredTimeGraphStateObservation.lean) commute avec les translations. Les [jets du courant lourd issu du graphe centré](../DufetelleMath/MathematicalFinance/CIRHeavyRankOrbitFromGraph.lean) héritent directement de cette borne, avec le facteur de Leibniz `2^n`. La [source normalisée au centre stationnaire](../DufetelleMath/MathematicalFinance/CIRStationaryCenterFluxBudget.lean) a les profils `√m` et `√y` presque partout et sa norme de Bochner est bornée par `√T` fois le budget de la source en prix, aux deux poids. Les [budgets scalaires élémentaires](../DufetelleMath/MathematicalFinance/CIRScalarPricePathBudgets.lean) contrôlent le principal, les dérives et la réaction collectés à partir des coefficients de prix. La [norme de la forme scalaire](../DufetelleMath/MathematicalFinance/CIRScalarMarginalSpatialPathNorm.lean) donne une [borne d’inverse uniforme](../DufetelleMath/MathematicalFinance/CIRScalarMarginalUniformInverse.lean) sur tous les centres et intervalles initiaux couverts par la même enveloppe. Les [chemins de prix physiques](../DufetelleMath/MathematicalFinance/CIRCollectedScalarEvolutionInverse.lean) donnent l’inversion scalaire sous la minoration du principal et les budgets des coefficients. La [borne scalaire physique](../DufetelleMath/MathematicalFinance/CIRCollectedScalarUniformInverse.lean) donne une norme commune de l’inverse sur les bandes et sous-intervalles initiaux. Les deux blocs diagonaux et les bornes des formes physiques donnent aussi une [borne uniforme de l’inverse léger complet](../DufetelleMath/MathematicalFinance/CIRFullLightPricePathUniformInverse.lean). Le [bloc centré](../DufetelleMath/MathematicalFinance/CIRLightCenteredPricePathInverse.lean) donne son inverse de Gårding sur le chemin continu relevé, avec la classe du chemin vertical nul. La [classe verticale effectivement nulle](../DufetelleMath/MathematicalFinance/CIRLightCenteredEvolutionFromPricePaths.lean) donne ce même inverse sur le bloc centré de l’équation physique. L’[inverse léger complet](../DufetelleMath/MathematicalFinance/CIRLightPhysicalGardingInverse.lean) assemble les deux blocs sous l’ellipticité scalaire, les bornes des coefficients de prix et le bilan centré. La [borne de l’inverse léger complet](../DufetelleMath/MathematicalFinance/CIRLightEvolutionPricePathBudgets.lean) combine les majorants diagonaux, la norme des formes spatiales et la constante de reconstruction gamma. Le [passage à la classe de Bochner](../DufetelleMath/MathematicalFinance/CIRBochnerContinuousFormNorm.lean) conserve l’identité de la forme physique et son majorant. Le [relèvement léger](../DufetelleMath/MathematicalFinance/CIRLightPricePathFormNorm.lean) préserve les normes des coefficients de prix et donne les deux budgets spatiaux. La [charge physique et le rang lourd projeté](../DufetelleMath/MathematicalFinance/CIRProjectedBochnerLoadMap.lean) sont réalisés par des applications linéaires continues du flux et de l’état léger complet respectivement. Ces deux applications admettent des [normes uniformes](../DufetelleMath/MathematicalFinance/CIRProjectedBochnerLoadBudget.lean) sous les enveloppes physiques du score et du rang un. Le [relèvement de prix](../DufetelleMath/MathematicalFinance/CIRHeavyPricePathCoefficientBudget.lean) est contractant aux deux poids. L’[inverse local](../DufetelleMath/MathematicalFinance/CIRStationaryLocalPricePathUniformInverse.lean) a une borne commune sur le chemin physique muni du score vertical stationnaire. La [résolution linéaire aux deux poids](../DufetelleMath/MathematicalFinance/CIRPhysicalPairedSolveMap.lean) applique d’abord l’inverse léger puis l’inverse local lourd au flux brut corrigé par le rang projeté. La [restriction des charges](../DufetelleMath/MathematicalFinance/CIRLightComplementaryGraphNorms.lean) est contractante et le relèvement conjoint a une borne qui dépend seulement de la forme gamma. La [charge totale sur les essais divisés](../DufetelleMath/MathematicalFinance/CIRCombinedPhysicalLoadAgreement.lean) conserve à la fois le courant fourni et le rang un projeté. La [restriction temporelle de la solution lourde](../DufetelleMath/MathematicalFinance/CIRHeavyLocalRestriction.lean) reconstruit l’équation locale légère si la forme et la charge concordent sur les essais divisés. L’[unicité au poids léger](../DufetelleMath/MathematicalFinance/CIRHeavyLocalMatchesKnownLight.lean) identifie alors cette restriction à la solution légère donnée. Le [raccord au courant léger complet](../DufetelleMath/MathematicalFinance/CIRHeavyEvolutionFromFullLightMatched.lean) donne cet accord après ajout du rang un. Les [deux solutions sur le chemin physique](../DufetelleMath/MathematicalFinance/CIRStationaryCoupledPathSolve.lean) satisfont cet accord avec les coefficients communs et le score vertical stationnaire. La [résolution linéaire](../DufetelleMath/MathematicalFinance/CIRMatchedPhysicalPairedSolveMap.lean) choisit exactement ces états compatibles. Les projections légère et centrée ont une [borne commune en fonction de la forme gamma](../DufetelleMath/MathematicalFinance/CIRUniformMarginalProjectionNorm.lean). La [forme translatée complète](../DufetelleMath/MathematicalFinance/CIRFullTranslatedBochnerForm.lean) conserve ses deux composantes et commute avec les translations physiques. Sous l’inverse à l’origine et les jets des coefficients et des flux, [la solution légère entière](../DufetelleMath/MathematicalFinance/CIRFullLightOrbitRegularity.lean) possède tous les jets en prix correspondants. Les [estimations uniformes de ces jets](../DufetelleMath/MathematicalFinance/CIRUniformFullLightPhysicalPriceJet.lean) portent sur le graphe léger complet sous des budgets communs de forme, de charge et d’inverse. Les [enveloppes des coefficients et des flux](../DufetelleMath/MathematicalFinance/CIRUniformFullLightRawPriceJet.lean) donnent directement les budgets de forme et de charge de tous les jets légers. Le [bloc centré](../DufetelleMath/MathematicalFinance/CIRCenteredPricePathUniformInverse.lean) conserve le budget de Gårding avec un score vertical exactement nul. Les [jets de la solution lourde](../DufetelleMath/MathematicalFinance/CIRUniformRankedHeavyPhysicalPriceJet.lean) héritent des mêmes enveloppes locales après ajout du budget du rang projeté. Les [jets du rang un lourd projeté](../DufetelleMath/MathematicalFinance/CIRProjectedHeavyRankFluxJets.lean) utilisent ce graphe complet et la norme du centrage sous la gamma originale. Le [courant lourd total](../DufetelleMath/MathematicalFinance/CIRHeavyTotalRankedFluxOrbit.lean) additionne cette correction différentiée et la source brute. La [restriction à un intervalle initial](../DufetelleMath/MathematicalFinance/CIRFullLightInitialInterval.lean) commute avec l’inverse léger complet et conserve son budget lorsqu’elle porte sur les mêmes coefficients. Une famille de problèmes compatibles et estimés assemble une [résolution linéaire bornée](../Foundations/Analysis/UniformCompatibleSolve.lean) par unicité. La [partie négative](../DufetelleMath/MathematicalFinance/CIRNegativePartGraph.lean) conserve le graphe fermé et contracte sa norme. Les coordonnées de gradient sont l’opposé des gradients sur la région strictement négative, et nulles ailleurs. La preuve passe par des troncatures lisses et des limites fortes. Le [lemme de Grönwall pour la partie négative](../Foundations/Analysis/NegativePartEnergyGronwall.lean) déduit la positivité du pivot de son inégalité d’énergie à budget initial nul. Les [jets uniformes de l’orbite centrée](../DufetelleMath/MathematicalFinance/CIRUniformCenteredPhysicalPriceJet.lean) et de [l’orbite locale](../DufetelleMath/MathematicalFinance/CIRUniformLocalPhysicalPriceJet.lean) sont estimés simultanément en centre et en durée sous les budgets communs de l’inverse, des coefficients et des flux. La seconde borne accepte un flux dont l’orbite translatée est lisse, ce qui inclut les sources construites par addition et multiplication. Les jets du [score de localisation](../DufetelleMath/MathematicalFinance/CIRBochnerScoreTranslation.lean) sont bornés par la même constante pour toutes les durées et aux deux poids. La [dérivée de l’énergie négative](../Foundations/Analysis/NegativePartEnergyDerivative.lean) dans le pivot est le couplage avec l’opposé de la partie négative, avec un reste borné par la demi-norme quadratique de l’incrément. L’[état constant](../DufetelleMath/MathematicalFinance/CIRConstantStateGraph.lean) appartient aux deux graphes physiques et ses dérivées sont nulles. La [localité de la forme](../DufetelleMath/MathematicalFinance/CIRNegativePartLocality.lean) donne l’opposé de sa forme diagonale lorsqu’on teste l’état contre sa partie négative. Le [bilan faible en temps](../Foundations/Analysis/WeakNegativePartTimeEnergy.lean) majore l’incrément de cette énergie par le couplage de la dérivée duale avec le test négatif. La [mesurabilité du test](../DufetelleMath/MathematicalFinance/CIRNegativePartMeasurability.lean) donne une trajectoire Bochner de norme contrôlée. Le [principe de positivité](../DufetelleMath/MathematicalFinance/CIRLocalPivotPositivity.lean) applique ce bilan à l’équation locale homogène sous le bilan de Gårding, avec une trace initiale positive. Une [densité relative positive centrée](../DufetelleMath/MathematicalFinance/CIRCenteredProbabilityDensity.lean) conserve exactement la marginale de prix. La [sommation par bandes](../DufetelleMath/MathematicalFinance/CIRGlobalPricePivot.lean) contrôle le pivot global sous le poids physique lorsque son logarithme est lipschitzien. On obtient une [mesure de probabilité pour l’état centré fermé](../DufetelleMath/MathematicalFinance/CIRCenteredGraphProbability.lean). La [densité relative dans le pivot global](../DufetelleMath/MathematicalFinance/CIRPhysicalDensityFactorMoments.lean) possède tous les moments de facteur d’ordre entier positif. Le [bilan faible d’énergie convexe](../Foundations/Analysis/WeakConvexTimeEnergy.lean) contient le test négatif et le test par l’état lui-même. Une [correction à trace nulle](../Foundations/Analysis/AffineInitialEvolution.lean) résout l’équation à trace initiale dans le domaine d’énergie en compensant la charge spatiale de la trace. Sur ce graphe, le [bilan affine de Gårding](../Foundations/Analysis/AffineTimeGraphPivotBudget.lean) contrôle la trace continue et l’énergie intégrée par la seule norme initiale dans le pivot et le budget de la source. L’[extension de la trace homogène](../Foundations/Analysis/DenseInitialPivotTrace.lean) envoie toute donnée initiale du pivot dans les trajectoires continues avec la même valeur à l’origine. L’[extension de l’état de Bochner](../Foundations/Analysis/DenseInitialPivotState.lean) conserve la borne d’énergie et réalise cette trace presque partout. L’[équation faible dans le pivot dense](../Foundations/Analysis/DenseInitialPivotEquation.lean) conserve exactement la donnée initiale dans le dual et caractérise l’état de Bochner de façon unique. La [correction de trace](../Foundations/Analysis/InitialPivotTracePerturbation.lean) est analytique en forme bornée près d’une référence inversible. Elle retranche le problème à trace nulle dont la source est la différence des formes appliquée à l’état de référence. L’[identité de correction](../Foundations/Analysis/InitialPivotTraceCorrectionIdentity.lean) retrouve l’état faible et la trace continue à partir de cette réponse. Le [propagateur terminal](../Foundations/Analysis/AnalyticDensePivotPropagation.lean) est donc analytique pour une famille analytique de formes quand les inverses à trace nulle et le bilan de Gårding sont disponibles localement. La [stabilité locale](../Foundations/Analysis/OpenGardingPivotPropagation.lean) construit les inverses voisins par préconditionnement de Neumann et garde au moins la demi-marge du bilan de Gårding. La [forme CIR de Bochner](../DufetelleMath/MathematicalFinance/CIRAnalyticTranslatedBochnerForm.lean) dépend analytiquement des six champs de coefficients bornés aux deux poids stationnaires, pour tout décalage de prix fixé. L’[intervalle CIR gelé](../DufetelleMath/MathematicalFinance/CIRAnalyticLocalPivotTerminal.lean) donne ainsi un propagateur terminal analytique à partir des chemins physiques analytiques et d’un seul inverse de référence avec son bilan d’énergie. Les [marques boréliennes bornées et positives](../Foundations/Analysis/DensePivotMarking.lean) préservent la positivité du pivot, avec la norme de la marque comme budget. La [propagation faible CIR gelée](../DufetelleMath/MathematicalFinance/CIRLocalPositivePivotEvolution.lean) donne, à chacun des deux poids stationnaires, la trace positive et l’état faible unique pour les chemins physiques continus qui vérifient le bilan de Gårding. Leur composition avec les propagations positives conserve cette propriété à toutes les dates. Les [essais intérieurs du CIR](../DufetelleMath/MathematicalFinance/CIRPhysicalPivotDensity.lean) ont une image dense dans chacun des deux pivots stationnaires. Un [relèvement de la partie positive](../Foundations/Analysis/DensePivotPositiveTrace.lean) permet de transmettre une propriété de positivité des traces depuis le domaine dense vers tout le pivot. Le [principe de positivité à trace initiale dans le pivot](../DufetelleMath/MathematicalFinance/CIRLocalDensePivotPositivity.lean) applique ce passage à l’inverse CIR local gelé sous le bilan de Gårding. Une [correction affine centrée](../DufetelleMath/MathematicalFinance/CIRAffinePositiveProbability.lean) dans le graphe temporel qui vérifie l’équation homogène gelée conserve la positivité du pivot à chaque date. Avec une trace relative initiale égale à un, elle donne une probabilité de marginale prescrite presque partout en temps. La [marginale originale du pivot](../DufetelleMath/MathematicalFinance/CIREnergyPivotMarginal.lean) s’étend à toutes les valeurs L² et coïncide avec l’observation sur le graphe d’énergie. Le [flux horizontal centré](../DufetelleMath/MathematicalFinance/CIRCenteredPhysicalFluxLoad.lean) donne une charge scalaire nulle et la composante verticale s’annule sur les essais constants en facteur. La [solution légère sous une source centrée](../DufetelleMath/MathematicalFinance/CIRFullLightCenteredSolution.lean) garde une marginale gamma nulle presque partout en temps par injectivité du bloc scalaire. L’[équation légère à flux physique centré](../DufetelleMath/MathematicalFinance/CIRFullLightCenteredPhysicalSolve.lean) donne ce centrage dans l’état d’énergie et à chaque date dans le pivot continu. Le [centrage dans les traces continues](../DufetelleMath/MathematicalFinance/CIRTimePivotMarginal.lean) se déduit du centrage de l’état de Bochner presque partout. La [densité relative positive dans le pivot continu](../DufetelleMath/MathematicalFinance/CIRTimePivotProbability.lean) a sa marginale prescrite et sa masse un à chaque date. Le [raccord affine](../DufetelleMath/MathematicalFinance/CIRAffineProbabilityEveryDate.lean) déduit cette propriété en tout temps de l’équation locale gelée et de la trace initiale. Le [bilan de Gårding sous perturbation des multiplicateurs physiques](../DufetelleMath/MathematicalFinance/CIRFrozenRelativeGarding.lean) conserve la moitié de la marge avec le budget coefficientiel `M (5 ε + 7 δ/2)`. Le terme supplémentaire du courant de prix est `a Rₓ/2`. Le [profil recalibré](../DufetelleMath/MathematicalFinance/CIRFrozenCalibrationProfileGarding.lean) vérifie ce bilan à partir des budgets des trois champs scalaires du quotient. Le [couplage avec les payoffs de carré intégrable](../Foundations/Analysis/DensityPivotLawContinuity.lean) donne la continuité de leurs espérances lorsque la probabilité de référence est dominée par le poids du pivot. La [loi CIR au pivot continu](../DufetelleMath/MathematicalFinance/CIRTimePivotLawContinuity.lean) applique ce résultat sous cette domination, avec une marginale stationnaire prescrite. Le [même principe avec une référence mobile](../Foundations/Analysis/WeightedDensityPivotLawContinuity.lean) admet un rapport de référence continu en temps à valeurs dans L∞. L’[identité verticale du générateur](../DufetelleMath/MathematicalFinance/CIRVerticalBoundaryGenerator.lean) teste le profil dérivable au bord de facteur nul. Sous les hypothèses d’énergie et d’intégrabilité, la limite nulle du courant `yπf` annule le terme de bord même lorsque la dérivée de l’essai y est non nulle.
| Théorème 19.1, constantes et jets lisses de marché | [Constantes](../Foundations/Analysis/WeightedScalarPriceTimeConstant.lean) · [Jets lisses](../Foundations/Analysis/WeightedScalarSmoothPriceTimeJet.lean) · [Norme d’algèbre](../Foundations/Analysis/PointwiseBanachAlgebra.lean) · [Observations communes](../Foundations/Analysis/UniformCommonObservations.lean) | Les profils scalaires constants et les jets lisses de marché entrent dans le graphe complet à poids fixé, avec un coût contrôlé par la masse du poids et la racine de l’horizon. Une norme redimensionnée porte le produit borné en algèbre de Banach lorsque l’évaluation est injective. L’accord des observations bornées définit un sous-espace complet. Le raccord concret des graphes scalaires entre centres de prix reste à établir. |
| Théorème 19.1, moment gamma du jet physique faible | [Limite des coupures](../DufetelleMath/MathematicalFinance/CIRGammaMomentCutoff.lean) · [Tests du moment](../DufetelleMath/MathematicalFinance/CIRTimeFactorMomentWeakTests.lean) · [Jet résultant](../DufetelleMath/MathematicalFinance/CIRTimeEnergyScalarMomentJet.lean) · [Changement de centre du moment](../DufetelleMath/MathematicalFinance/CIRTimeFactorMomentCenters.lean) | Les tests compacts par produit avec la densité gamma donnent la dérivation en prix du moment faible. La coupure en facteur disparaît dans L² de la gamma. Les tests tiennent ensemble presque partout en temps et sur les traces à chaque date. L’assemblage du jet scalaire local vaut pour un état physique faiblement dérivable et utilise la composante d’énergie horizontale pour l’ordre supérieur en temps carré. Le moment du pivot conserve son représentant physique lors du changement de poids de prix. |
| Théorème 19.1, résolution stationnaire d’ordre zéro aux deux poids | [Compatibilité et norme](../DufetelleMath/MathematicalFinance/CIRStationaryMatchedPairedBudget.lean) · [Inverse local](../DufetelleMath/MathematicalFinance/CIRStationaryLocalPricePathEquiv.lean) | Les relèvements des coefficients et le score vertical ont des bornes communes. Les solutions léger et lourd coïncident après restriction à la mesure légère pour le même chemin stationnaire de prix. Les deux normes des inverses diagonaux et la charge projetée donnent une borne du résolvant sur la paire de flux physique. |
| Théorème 19.1, espace scalaire uniforme en prix | [Compatibilité des traces](../DufetelleMath/MathematicalFinance/CIRUniformScalarPriceTimePhysicalAgreement.lean) · [Représentants des jets](../DufetelleMath/MathematicalFinance/CIRUniformScalarPriceTimeRepresentatives.lean) · [Dénominateur de variance](../DufetelleMath/MathematicalFinance/CIRUniformVarianceDenominatorOfReference.lean) | Les familles de jets de prix qui représentent le même champ forment un espace complet. Les dérivées sous le dernier ordre fort ont un représentant uniformément borné et continu en temps à chaque point de prix. Les constantes, les champs purement temporels et les jets lisses de marché satisfont la compatibilité. La somme des trois contributions au dénominateur a sa trace physique et sa borne dès que le terme de référence satisfait son budget scalaire. |
| Théorème 19.1, référence stationnaire en prix | [Densité initiale](../DufetelleMath/MathematicalFinance/CIRStationaryInitialPriceDensity.lean) · [Formes de Gårding](../DufetelleMath/MathematicalFinance/CIRStationaryInitialPriceGarding.lean) · [Enveloppe](../DufetelleMath/MathematicalFinance/CIRStationaryInitialPriceEnvelope.lean) | La densité de prix publiée est strictement positive et normalisée. Sa dérivée logarithmique fixe le courant affine. Dans chaque bande, le coefficient de test de la forme vaut le score du poids moins celui de la densité. Le même seuil positif de variance s’applique à la forme centrée légère et aux deux formes locales. Les classes de coefficients qui entrent dans le solveur partagent une borne indépendante du centre et de l’horizon. Des chemins continus de dérivées bornées donnent les jets des translations de coefficients. Les profils affines et les corrections des tests satisfont ces bornes à tout ordre fini. |
| Théorème 19.1, loi de référence et densité physique | [Trace produit](../DufetelleMath/MathematicalFinance/CIRStationaryInitialTraceLaw.lean) · [Calibration](../DufetelleMath/MathematicalFinance/CIRStationaryPhysicalDensityCalibration.lean) · [Intégrabilité des coefficients](../DufetelleMath/MathematicalFinance/CIRStationaryPhysicalCoefficientIntegrability.lean) | Le profil initial donne une loi produit de masse un et un prix spot intégrable. Le pivot léger contrôle la densité relative dans la mesure physique. Un état positif et centré donne la marginale prescrite, la variance calibrée et les moments du facteur. Le budget linéaire en facteur contrôle les entrées de dérive et de covariance. |
| Théorème 19.1, dénominateur de variance perturbé | [Moment de référence et dénominateur](../DufetelleMath/MathematicalFinance/CIRUniformPhysicalVarianceDenominator.lean) | La correction de variance qui dépend du facteur se relève dans la famille scalaire uniforme par un chemin constant en prix. À chaque centre et à chaque date, la trace est le moment gamma physique. La somme avec les deux jets de moment de l’état donne la correction totale du dénominateur avec une borne en fonction des deux jets et de la perturbation. |
| Théorème 19.1, dérivées des coefficients compensés | [Orbites des coefficients](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPolynomialOrbits.lean) · [Orbite du test localisé](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianTestScoreOrbits.lean) | La règle du quotient ferme les polynômes en jets relatifs par dérivation en prix. Elle donne à tout ordre fini les chemins bornés pour la dérive, la corrélation et la réaction. Les jets du coefficient de test de la forme soustraient les dérivées du score de la densité à celles du score de bande. Les translations de ces coefficients ont leurs dérivées fortes dans les deux classes de Bochner, avec des bornes indépendantes du centre et de l’horizon. Sous le seuil commun, les [évolutions locales à trace nulle](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianLocalInverse.lean) d’ordre zéro sont inversibles dans les deux bandes. |
| Théorème 19.1, loi physique autour de la référence compensée | [Domination](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianProductDominance.lean) · [Calibration](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPhysicalCalibration.lean) · [Moments](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPhysicalMoments.lean) | Sur un intervalle borné de variance, le poids léger domine la loi produit avec un facteur gaussien explicite. Pour un état relatif positif et centré sous le budget quadratique léger, la marginale prescrite donne la variance conditionnelle calibrée, le moment spot initial et les moments polynomiaux du facteur. |
| Théorème 19.1, évolution légère de la référence compensée | [Coefficients physiques](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPhysicalCoefficientIdentities.lean) · [Inverse léger complet](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianFullLightInverse.lean) | La dérive est le courant divisé par la densité. La forme Lean ajoute au gradient du test le score du poids moins celui de la densité, soit `−L` dans la notation du manuscrit. Le changement de centre ajoute exactement la différence des scores des poids. Le coefficient devant le facteur dans la covariance croisée vaut exactement `D/ν`. Sous un seuil de variance commun aux centres et aux horizons, l’évolution linéaire légère à trace nulle est inversible, y compris pour la marginale de prix. |
| Théorème 19.1, évaluation et multiplicateurs scalaires | [Multiplicateurs des jets](../DufetelleMath/MathematicalFinance/CIRUniformScalarMultiplierSequence.lean) · [Évaluation linéaire](../DufetelleMath/MathematicalFinance/CIRUniformScalarBoundedEvaluation.lean) | Les dérivées sous l’ordre fort maximal ont des multiplicateurs bornés communs à tous les centres, continus en temps à chaque prix et compatibles avec les traces faibles. L’évaluation en une date et un prix est linéaire continue. L’ensemble de ces évaluations détermine le jet scalaire uniforme. |
| Théorème 19.1, équation faible de la référence compensée | [Intégration des sections](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianWeakEquation.lean) · [Loi directe](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPhysicalForwardLaw.lean) | À toute date strictement positive, l’espérance sous la loi produit compensée est dérivable pour tout test conjoint lisse à support compact intérieur. Sa dérivée est l’espérance du générateur physique avec dérive CIR, diffusion facteur et covariance mixte `y J/(ν Q)`. |
| Théorème 19.1, résolution compensée d’ordre zéro aux deux poids | [Constantes de Gårding](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianUniformGardingBudgets.lean) · [Résolution appariée](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianUniformPairedBudget.lean) | Les constantes de Gårding sont fixées avant le centre de prix et l’horizon. Sous le seuil de variance commun, les solutions légère et lourde issues des données de flux lourdes coïncident après restriction à la bande légère. La norme de cette application linéaire a une borne commune à tous les centres et à tous les sous-intervalles initiaux d’un horizon maximal fixé. |
| Théorème 19.1, changement de centre des solutions compensées | [Classes de coefficients](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianLiftedScoreCenters.lean) · [Raccord des solutions](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPhysicalSolveCenters.lean) | Les coefficients physiques gardent leurs représentants dans les nouvelles bandes et le coefficient horizontal de test absorbe le changement de poids. À flux physique commun, les solutions légères coïncident après transport. Le même résultat vaut pour les solutions lourdes avec leur source de rang un. |
| Théorème 19.1, moment gamma uniformément localisé | [Compatibilité des traces](../DufetelleMath/MathematicalFinance/CIRUniformGammaMomentTraceAssembly.lean) · [Jet scalaire du moment](../DufetelleMath/MathematicalFinance/CIRUniformTimeEnergyScalarMomentJet.lean) | Lorsque les états dans les bandes représentent la même trace physique, leurs moments sous la gamma originale s’assemblent dans un jet scalaire uniforme. Toutes les coordonnées du jet s’identifient aux moments des dérivées correspondantes, avec une borne explicite en fonction du budget d’énergie et des profils du moment. |
| Théorème 19.1, translations fortes des données de flux | [Tests faibles simultanés](../DufetelleMath/MathematicalFinance/CIRJointBochnerFluxWeakTests.lean) · [Orbite du jet de flux](../DufetelleMath/MathematicalFinance/CIRUniformFluxPhysicalOrbits.lean) · [Représentants entre bandes](../DufetelleMath/MathematicalFinance/CIRUniformFluxCenterRepresentatives.lean) | Les tests compacts des deux composantes de flux valent simultanément à presque toute date. Les dérivées faibles du jet compatible donnent les dérivées fortes des translations dans chaque bande. Leur norme locale est bornée par la norme uniforme des données. |
| Théorème 19.1, corrélation fixée à la référence stationnaire | [Continuité en norme uniforme](../Foundations/Analysis/BoundedPriceDerivativePaths.lean) · [Constantes de Gårding](../DufetelleMath/MathematicalFinance/CIRStationaryInitialPriceUniformGardingBudgets.lean) · [Orbites des coefficients](../DufetelleMath/MathematicalFinance/CIRStationaryInitialPriceOrbitEnvelope.lean) | Les différences divisées donnent la continuité temporelle en norme uniforme des dérivées de prix. Pour une corrélation fixée satisfaisant les bornes spatiales communes, le courant affine, la covariance et le score de test signé ont des jets forts aux deux poids. Les constantes de Gårding associées sont communes aux bandes et aux horizons. |
| Théorème 19.1, identification des équations du solveur à deux poids | [Équations physiques du solveur](../DufetelleMath/MathematicalFinance/CIRPhysicalPairedSolveEquations.lean) | La solution légère satisfait l’équation complète avec les flux physiques restreints au poids léger. Dans l’équation lourde, le flux brut et le rang un calculé sur l’état léger se combinent en une seule paire de flux normalisés. Les budgets des inverses diagonaux donnent les estimations de graphe correspondantes. |
| Théorème 19.1, localisation des produits en temps et prix | [Représentants des produits par bande](../Foundations/Analysis/ContinuousBandMixedProductRepresentatives.lean) · [Somme géométrique des bandes](../DufetelleMath/MathematicalFinance/CIRTimePriceLocalization.lean) | Les deux répartitions des normes de temps dans les produits scalaire–vecteur donnent le produit physique à presque tout couple date–prix. Une borne quadratique sur les cylindres de prix unitaires contrôle ensuite la norme quadratique sous le poids lisse à chaque centre, avec la même constante géométrique. |
| Théorème 19.1, restriction au cylindre de prix unitaire | [Restriction linéaire](../DufetelleMath/MathematicalFinance/CIRUnitPriceBandRestriction.lean) · [Représentants temporels](../DufetelleMath/MathematicalFinance/CIRUnitPriceBandRestrictionRepresentatives.lean) · [Somme de Leibniz](../Foundations/Analysis/BinomialPriceProductBudget.lean) | La restriction d’une classe quadratique pondérée à sa bande unitaire non pondérée est bornée par `exp(√2/2)`. Elle conserve le champ physique, y compris dans les classes de Bochner. Une borne commune sur les termes de Leibniz se combine avec le facteur binomial exact `2^k`. |
| Théorème 19.1, résolution stationnaire d’ordre zéro à corrélation fixée | [Inverse apparié](../DufetelleMath/MathematicalFinance/CIRStationaryInitialPriceUniformPairedBudget.lean) | Un seuil positif de variance vaut pour toute corrélation fixée dans les mêmes bornes. Les inverses léger complet et lourd local ont des normes bornées uniformément selon le centre et les sous-intervalles initiaux d’un horizon fixé. Les deux états du solveur coïncident après restriction au poids léger. |
| Théorème 19.1, assemblage des normes de produit | [Normes de Bochner](../Foundations/Analysis/BochnerSquareSectionNorm.lean) · [Reconstruction temps-prix-facteur](../Foundations/MeasureTheory/ProductL2ThreeSections.lean) · [Localisation pondérée](../DufetelleMath/MathematicalFinance/CIRTimePriceFactorLocalization.lean) | La reconstruction conserve la norme des trois coordonnées de Bochner et leurs représentants presque partout. Une borne commune sur les bandes unitaires majore la norme jointe sous chaque poids lisse de prix. |
| Théorème 19.1, unicité des équations appariées | [Unicité](../DufetelleMath/MathematicalFinance/CIRPhysicalPairedSolveUnique.lean) · [Transport du score stationnaire](../DufetelleMath/MathematicalFinance/CIRStationaryInitialPriceLiftedScoreCenters.lean) | Les deux équations de flux à trace nulle déterminent le solveur apparié. Dans chaque espace de Bochner, recentrer le score stationnaire ajoute exactement la différence des scores de bande. |
| Théorème 19.1, dérivée faible et normes des produits mixtes | [Leibniz faible](../Foundations/Analysis/WeakVectorPriceJetProductTests.lean) · [Bornes de produit en fibre](../DufetelleMath/MathematicalFinance/CIRHeavyMixedFibreBandProducts.lean) | Les observations linéaires continues du produit scalaire-vectoriel vérifient les identités faibles de Leibniz. Aux ordres supérieurs, les deux bornes de produit utilisent les normes complémentaires de temps et de prix dans les pivots de fibre léger et lourd. |
| Théorème 19.1, produit avec la trace de fibre du graphe lourd | [Identité faible physique](../DufetelleMath/MathematicalFinance/CIRHeavyFibreOrbitProductWeakTests.lean) | Les dérivées successives de l’orbite de prix du graphe lourd donnent les identités faibles du produit avec un jet scalaire pour la trace de fibre pondérée par la racine du facteur. Les identités valent à chaque date et pour tout test hilbertien de la fibre. |
| Théorème 19.1, transport du solveur stationnaire | [Résolutions physique légère et lourde](../DufetelleMath/MathematicalFinance/CIRStationaryInitialPricePhysicalSolveCenters.lean) | À corrélation fixée, les solutions légères complètes se transportent d’un centre à l’autre pour les mêmes flux. La compatibilité des états légers entraîne celle des solutions lourdes avec leur charge de rang un. |
| Théorème 19.1, causalité des équations physiques | [Restriction des deux états](../DufetelleMath/MathematicalFinance/CIRPhysicalPairedSolveInitialInterval.lean) · [Extension de la source](../DufetelleMath/MathematicalFinance/CIRUniformFluxInitialIntervalExtension.lean) | La restriction à un sous-intervalle initial conserve la solution pour les mêmes coefficients et flux. Le prolongement par zéro des familles de flux conserve leur borne uniforme et leurs identités de centre. |
| Théorème 19.1, tests faibles des flux prolongés | [Commutation des observations](../DufetelleMath/MathematicalFinance/CIRFluxInitialIntervalTestExtension.lean) | Le prolongement par zéro commute avec les tests de valeur et de dérivée en prix ainsi qu’avec la restriction du poids lourd au poids léger. |
| Théorème 19.1, produit mixte à entrée scalaire pondérée | [Bornes sur la bande unitaire](../DufetelleMath/MathematicalFinance/CIRWeightedBandMixedProducts.lean) | La restriction bornée du pivot scalaire pondéré se compose avec chacun des deux produits de Bochner. Le facteur de restriction est commun à toutes les bandes. |
| Théorème 19.1, famille des résolutions compensées d’ordre zéro | [États compatibles](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianOrderZeroSolutions.lean) | Pour une famille de flux compatibles aux deux poids, chaque état résout son équation physique. Les résolutions légère et lourde se transportent entre tous les centres et coïncident avec le solveur apparié. |
| Théorème 19.1, jets des coefficients physiques compensés | [Bornes communes](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPhysicalOrbitEnvelope.lean) · [Translation sur un intervalle initial](../DufetelleMath/MathematicalFinance/CIRTimeGraphInitialPriceOrbit.lean) | Les six coefficients de la forme physique ont des orbites de translation de prix fortement différentiables à tout ordre fini. La borne est commune aux centres, aux horizons et aux deux poids. La restriction à un sous-intervalle initial commute avec la translation et ses dérivées, sans augmenter leur norme. |
| Théorème 19.1, restriction des coefficients compensés | [Coefficients sur un intervalle initial](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPhysicalInitialIntervalPaths.lean) | La variance de référence, la dérive, la covariance, les deux scores et la réaction définis sur deux horizons coïncident presque partout sur leur intervalle initial commun, pour chacun des deux poids. |
| Théorème 19.1, linéarité des jets observés | [Combinaisons linéaires](../Foundations/Analysis/ObservedOrbitJetLinearity.lean) | À tout ordre commun de différentiabilité forte, observer une combinaison linéaire des orbites donne la même combinaison des dérivées observées. |
| Théorème 19.1, marge du dénominateur relatif | [Bornes ponctuelles du représentant](../DufetelleMath/MathematicalFinance/CIRUniformScalarRepresentativeDenominatorBounds.lean) | La norme uniforme du jet contrôle le représentant à toute date. Si le produit de la norme par la constante d’évaluation est au plus `1/2`, le dénominateur relatif reste entre `1/2` et `3/2` à tout prix. |
| Théorème 19.1, quotient du levier sur les jets scalaires | [Bornes physiques du quotient](../DufetelleMath/MathematicalFinance/CIRRelativeScalarPriceTimeMultiplierBounds.lean) | Si le budget uniforme commun des jets du marché, de la marginale et du moment de facteur est au plus `1/4`, le quotient appartient à `[9/20,25/12]` à chaque date et prix. Le quotient et sa racine s’écartent de un d’au plus cinq fois ce budget. |
| Théorème 19.1, restriction de la trace et de l’énergie | [Restriction du graphe continu](../Foundations/Analysis/TimeContinuousImageGraphInitialInterval.lean) | La restriction d’un état au temps initial conserve la trace continue et la coordonnée de Bochner. Elle est contractante et commute avec le plongement du graphe d’évolution à trace initiale nulle. Les [changements de pivot compatibles](../Foundations/Analysis/TimeContinuousImageGraphInitialTransport.lean) commutent aussi avec la restriction, notamment le [passage du poids lourd au poids léger](../DufetelleMath/MathematicalFinance/CIRTimeEnergyWeightRestrictionInitialInterval.lean) et le changement de centre de bande. |
| Théorème 19.1, transport des familles et des jets faibles | [Familles localisées](../Foundations/Analysis/UniformCompatibleFamilyMap.lean) · [Dérivées faibles](../Foundations/Analysis/WeakFiniteJetGraphMap.lean) · [Paire d’observations](../Foundations/Analysis/CompatibleObservationPairsMap.lean) | Une application bornée qui commute avec les changements de centre ou les tests induit une application sur les coordonnées compatibles. Le jet garde la borne de l’application sans facteur dépendant de l’ordre. Le même principe conserve les deux poids si leurs observations se transportent par la même application. |
| Théorème 19.1, prolongement linéaire des familles de flux | [Application de prolongement](../DufetelleMath/MathematicalFinance/CIRUniformFluxInitialIntervalExtension.lean) | Le prolongement par zéro est une application linéaire contractante sur les familles de flux. À chaque centre il est le prolongement de Bochner de la paire normalisée. |
| Théorème 19.1, estimations à deux poids | [Référence compensée](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPairedPriceJets.lean) et [référence stationnaire](../DufetelleMath/MathematicalFinance/CIRStationaryInitialPairedPriceJets.lean) | À partir des équations physiques et des bornes des deux inverses diagonaux, un même majorant contrôle les dérivées fortes en prix aux ordres 0 à n + 1 au poids léger et 0 à n au poids lourd. Le second membre lourd inclut la projection de la solution légère. La constante est commune aux centres, aux durées et aux sources de la famille. |
| Théorème 19.1, seuil et restriction temporelle | [Inverses diagonaux](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianBandEquivalences.lean) et [restriction des solutions](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPhysicalSolveInitialInterval.lean) | Dans le cas compensé, le seuil positif précède le choix de l’ordre et de l’horizon. Les [résolutions locales](../DufetelleMath/MathematicalFinance/CIRCompensatedJetResolution.lean) respectent les [changements de centre](../DufetelleMath/MathematicalFinance/CIRPhysicalJetCenters.lean). Les solutions à trace nulle des deux équations coïncident sur tout intervalle initial où les flux coïncident presque partout. |
| Théorème 19.1, équations stationnaires par bande | [Seuil commun](../DufetelleMath/MathematicalFinance/CIRStationaryInitialBandEquivalences.lean), [estimations](../DufetelleMath/MathematicalFinance/CIRStationaryInitialJetEstimates.lean) et [compatibilités](../DufetelleMath/MathematicalFinance/CIRStationaryInitialJetCenters.lean) | Pour un chemin de corrélation continu en temps à valeurs dans les fonctions continues bornées munies de la norme uniforme, les résolutions locales coïncident après changement de centre et restriction en temps. Le [seuil stationnaire](../DufetelleMath/MathematicalFinance/CIRStationaryInitialJetPriceOrder.lean) dépend des bornes de corrélation et de première dérivée. Il est fixé avant le choix de s ≥ 4, avec les ordres s et s − 1 pour les deux poids. Les bornes de dérivées supérieures interviennent dans la constante de résolution. La continuité temporelle seulement ponctuelle en prix reste distincte. |
| Théorème 19.1, assemblage des états | [Jets faibles à deux poids](../DufetelleMath/MathematicalFinance/CIRPairedEnergyJetAssembly.lean) et [restriction aux intervalles initiaux](../DufetelleMath/MathematicalFinance/CIRWeakEnergyJetInitialInterval.lean) | Les solutions locales compatibles dont les orbites satisfont les bornes en prix donnent un état de l’espace physique à deux poids. Chaque coordonnée comprend la trace continue dans le pivot. La restriction des solutions à l’ordre zéro entraîne celle de toutes ces coordonnées. |
| Théorème 19.1, espace des flux et linéarité | [Flux compatibles](../DufetelleMath/MathematicalFinance/CIRPairedFluxJetSources.lean) · [Reconstruction linéaire](../DufetelleMath/MathematicalFinance/CIRPairedEnergyJetLinear.lean) | La restriction du poids lourd donne le flux léger à chaque ordre commun. Les deux familles de coordonnées déterminent un unique état avec ses traces. Leurs bornes uniformes donnent la continuité de la résolution pour la norme maximale des deux poids. |
| Théorème 19.1, inverse physique à deux poids | [Deux références](../DufetelleMath/MathematicalFinance/CIRHigherPhysicalInverse.lean) · [Famille causale](../DufetelleMath/MathematicalFinance/CIRPhysicalJetInverseFamily.lean) · [Unicité](../DufetelleMath/MathematicalFinance/CIRPhysicalJetUniqueness.lean) | Le terme de rang un de l’équation lourde utilise la solution légère complète. Le même majorant de la norme de l’opérateur vaut sur tous les intervalles initiaux. L’égalité presque partout des flux sur le passé entraîne l’égalité des états restreints, dérivées et traces comprises. Le seuil positif est indépendant de l’ordre. Les ordres léger et lourd sont n + 1 et n pour toute référence compensée et s et s − 1 dans le cas stationnaire, avec s ≥ 4. |
| Théorème 19.1, continuité en temps à prix fixé | [Inverse stationnaire](../DufetelleMath/MathematicalFinance/CIRPointwisePhysicalInverse.lean) · [Seuil positif](../DufetelleMath/MathematicalFinance/CIRPointwiseCorrelationBudget.lean) · [Identification du multiplicateur](../DufetelleMath/MathematicalFinance/CIRStationaryCovarianceMultiplier.lean) | La continuité à chaque prix suffit. Le multiplicateur de covariance agit presque partout par la corrélation donnée. La limite retrouve les équations précédentes lorsque le chemin est continu en norme uniforme. |
| Théorème 19.1, stabilité de l’inverse par approximation | [Approximation en temps](../Foundations/Analysis/PointwisePriceProfileApproximation.lean) · [Inversion à la limite](../Foundations/Analysis/StrongLimitInverses.lean) · [Dérivées à la limite faible](../Foundations/Analysis/TranslationOrbitWeakLimit.lean) | Les moyennes convexes préservent les bornes sur la corrélation et ses dérivées. La convergence forte des opérateurs et des transposées conserve les bornes des inverses. La compacité faible sur le graphe temporel et la fermeture du graphe des dérivées conservent les estimations de prix à chaque ordre. |
| Théorème 19.1, prolongement du jet de flux | [Prolongement des dérivées faibles](../DufetelleMath/MathematicalFinance/CIRUniformFluxPriceInitialIntervalMap.lean) | Au poids choisi, le prolongement temporel par zéro agit linéairement sur le jet complet. Chaque dérivée faible en prix est prolongée à chaque centre et la norme uniforme du jet ne croît pas. |
| Théorème 19.1, trace de Bochner sur une bande de prix | [Représentant de bande](../Foundations/Analysis/WeightedPriceBochnerBandTrace.lean) | Une trace continue et sa dérivée faible fournissent une classe de Bochner bornée à valeurs continues en prix. Elle conserve le budget de Sobolev et le représentant presque partout sur la bande. |
| §19, put à réinitialisation sous un seuil | [Décomposition en deux marques](../DufetelleMath/MathematicalFinance/ThresholdResetPutMarks.lean) | L’intégrale du produit de la marque de réinitialisation et de la digitale terminale redonne exactement le paiement. Pour toute loi jointe finie, Fubini identifie son prix à l’intégrale des prix des deux marques. Le [majorant intégrable des couches](../DufetelleMath/MathematicalFinance/ThresholdResetPutHolomorphicMarks.lean) conserve l’holomorphie des prix intégrés sur une ligne complexe de marché. Un [moment exponentiel à gauche du pivot](../DufetelleMath/MathematicalFinance/ThresholdResetPutTiltedPivot.lean) contrôle la première marque avec un facteur exponentiel en la couche. Pour la référence stationnaire, la [sommation des bandes inclinées](../DufetelleMath/MathematicalFinance/CIRStationaryTiltedGlobalPivot.lean) établit ce moment à partir d’un budget uniforme des bandes, avec une constante explicite pour tout tilt de vitesse inférieure à la moitié du taux de décroissance en prix. La [borne de la première marque](../DufetelleMath/MathematicalFinance/CIRStationaryResetPutLayerBudget.lean) hérite du facteur exponentiel dans la couche, y compris pour un état à valeurs complexes. Sous le même majorant intégrable des prix marqués, la [dérivée et le reste quadratique](../DufetelleMath/MathematicalFinance/ThresholdResetPutMarkSensitivity.lean) s’intègrent avec la constante de Cauchy exacte sur le demi-disque. |

La projection sur les fonctions constantes en facteur donne une [décomposition bornée du graphe temporel léger](../DufetelleMath/MathematicalFinance/CIRTimeGraphMarginalSplit.lean). La normalisation de la gamma identifie la masse sur ce sous-espace au pivot scalaire en prix. Le [courant horizontal de la marginale relevée](../DufetelleMath/MathematicalFinance/CIRMarginalLiftSpatialFlux.lean) se décompose en un courant scalaire et un reste de moyenne gamma nulle. Le [second membre marginal](../DufetelleMath/MathematicalFinance/CIRScalarMarginalSource.lean) est le moment gamma du courant horizontal normalisé, testé par le gradient corrigé par le score. La [restriction exacte de la forme physique](../DufetelleMath/MathematicalFinance/CIRCollectedMarginalForm.lean) rassemble diffusion, dérive, score et réaction en quatre coefficients. L’[inverse du bloc scalaire](../DufetelleMath/MathematicalFinance/CIRScalarMarginalInverse.lean) a une borne explicite sous ellipticité et budgets uniformes de ces coefficients. La [construction abstraite de l’inverse triangulaire](../Foundations/Analysis/TriangularEvolutionOfSplits.lean) combine deux inverses diagonaux sous une identité de projection. Le [graphe temporel léger et son espace de sources](../DufetelleMath/MathematicalFinance/CIRLightComplementaryGraphs.lean) se décomposent en deux coordonnées physiques, scalaire et centrée. Les [projections de masse](../DufetelleMath/MathematicalFinance/CIRLightMarginalMassMaps.lean) commutent avec les inclusions des sections correspondantes. Tester la [forme complète](../DufetelleMath/MathematicalFinance/CIRMarginalFormProjection.lean) contre un état constant en facteur isole exactement la marginale du champ d’essai, pour tout champ du graphe. La [forme de Bochner complète](../DufetelleMath/MathematicalFinance/CIRFullLinearizedBochnerForm.lean) assemble les deux courants sur ces sous-espaces. Le [relèvement isométrique des coefficients de prix](../DufetelleMath/MathematicalFinance/CIRLightPriceCoefficientLift.lean) préserve leurs représentants pour presque tout instant. Le [raccord abstrait de l’évolution](../Foundations/Analysis/ZeroTraceEvolutionIntertwining.lean) transmet les identités de projection des formes aux opérateurs temporels. Les [identités des deux équations diagonales](../DufetelleMath/MathematicalFinance/CIRLightEvolutionDiagonal.lean) vérifient ce raccord sur l’opérateur CIR complet. La restriction des sources aux essais constants en facteur commute avec le bloc scalaire. Le relèvement temporel du bloc centré commute avec l’évolution complète et avec l’extension duale centrée. L’[assemblage de l’inverse léger](../DufetelleMath/MathematicalFinance/CIRLightEvolutionFromDiagonals.lean) vérifie que ces identités d’entrelacement et les deux inverses diagonaux suffisent pour inverser l’opérateur complet. Les quatre identités de coordonnées du [graphe et de son dual](../DufetelleMath/MathematicalFinance/CIRLightComplementaryGraphs.lean) relient la projection marginale et le relèvement centré à la décomposition. La [borne triangulaire générale](../Foundations/Analysis/TriangularEvolutionIntertwining.lean) garde les normes des diagonales, du couplage et des changements de coordonnées.

**Algèbre scalaire du §19.1.** Pour tout entier s ≥ 2, le [produit des jets scalaires uniformes](../DufetelleMath/MathematicalFinance/CIRUniformScalarPriceTimeProduct.lean) conserve la trace continue jusqu’à l’ordre s et la dérivée d’ordre s + 1 intégrable au carré en temps. La [borne locale](../Foundations/Analysis/UniformLocalPriceTimeProduct.lean) ne dépend que de l’ordre après [spécialisation aux poids de prix CIR](../DufetelleMath/MathematicalFinance/CIRLocalScalarPriceTimeProduct.lean). Les produits concordent entre centres pour chaque date. Dans la norme équivalente de [l’algèbre réelle](../DufetelleMath/MathematicalFinance/CIRScalarPriceTimeAlgebra.lean), les [séries à l’unité](../Foundations/Analysis/PointwiseUnitSeries.lean) donnent le réciproque et la racine positive de 1 + u pour ‖u‖ < 1 à chaque date et à chaque prix. Le [développement conjoint](../DufetelleMath/MathematicalFinance/CIRScalarRelativeExpansion.lean) donne, pour trois entrées scalaires indépendantes h, p et k, le quotient R = (1 + h)(1 + p)/(1 + k) et sa racine positive. Leurs variations premières sont h + p − k et la moitié de cette expression. Le [reste dans la norme de l’algèbre](../DufetelleMath/MathematicalFinance/CIRRelativePriceExpansion.lean) est quadratique. Sa différence entre deux points se majore par leur distance multipliée par la plus grande de leurs normes et une constante locale. Pour les [produits avec les fibres CIR](../DufetelleMath/MathematicalFinance/CIRScalarJetFibreProducts.lean), une même norme scalaire contrôle les coordonnées jusqu’à s au poids lourd et jusqu’à s + 1 au poids léger. La [restriction au poids de bande](../DufetelleMath/MathematicalFinance/CIRWeightedScalarFibreBandProducts.lean) conserve une constante commune aux centres et aux durées. Au poids léger, cette estimation utilise une trace lourde et sa première dérivée par translation. Les [trois estimations scalaires sur les bandes](../DufetelleMath/MathematicalFinance/CIRScalarBandJetInputs.lean) utilisent le même budget pour les deux poids.

**Produits faibles du §19.1.** Pour un état physique d’ordre n, le [jet de √y u](../DufetelleMath/MathematicalFinance/CIREnergyFibreSeq.lean) possède n + 1 dérivées faibles en prix dans la norme de temps L². La dernière vient de la composante horizontale du graphe d’énergie. Les représentants [coïncident à tous les centres](../DufetelleMath/MathematicalFinance/CIRWeakEnergyJetFibreCenter.lean). Le [théorème de produit à deux poids](../DufetelleMath/MathematicalFinance/CIRTwoWeightFibreProduct.lean) assemble les sommes de Leibniz jusqu’à s + 1 au poids léger et s au poids lourd à partir des hypothèses sur les deux facteurs. Il reconstruit les sections dans chaque poids lisse à partir des bandes unité. L’[identité à l’ordre zéro](../DufetelleMath/MathematicalFinance/CIRWeakProductMap.lean) suffit à identifier toutes les dérivées communes après restriction du poids. Pour une paire physique d’ordre n ≥ 2 et un multiplicateur scalaire D d’ordre s = n + 1, [la spécialisation au modèle CIR](../DufetelleMath/MathematicalFinance/CIRPhysicalFibreProduct.lean) donne ainsi les dérivées de √y D u aux deux poids. La [trace lourde](../DufetelleMath/MathematicalFinance/CIRPairedLightFibreBound.lean) borne en temps les coordonnées légères jusqu’à n avec constante un. Les [jets scalaires](../DufetelleMath/MathematicalFinance/CIRUniformScalarProductInput.lean) et [l’accord des observations aux deux poids](../DufetelleMath/MathematicalFinance/CIRPairedFibreJetRestriction.lean) fournissent les autres hypothèses. Le [retour aux pivots joints](../DufetelleMath/MathematicalFinance/CIRPhysicalPivotProduct.lean) conserve exactement les normes des sections. La [dérivée forte des translations en prix](../DufetelleMath/MathematicalFinance/CIRFibrePivotWeakTest.lean) fournit l’identité pour tout test compact intérieur en prix et en facteur.

**Sources du premier ordre.** L’opérateur b ∂x + c appliqué au produit possède des [jets de sections compatibles](../DufetelleMath/MathematicalFinance/CIRFirstOrderProductSource.lean) jusqu’à s au poids léger et s − 1 au poids lourd. Les coefficients sont mesurables en temps, avec les dérivées classiques en prix bornées jusqu’à s. Le [recollement des deux composantes à poids fixé](../DufetelleMath/MathematicalFinance/CIRUniformFluxAssembly.lean) conserve la borne commune sur les bandes. L’[assemblage à deux poids](../DufetelleMath/MathematicalFinance/CIRPairedFluxAssembly.lean) donne une source commune dans le domaine de l’inverse, avec la plus grande des deux sommes de bornes.

Pour deux multiplicateurs D et E, poser Z = √y D u et P = √y E u. Le [théorème sur les flux normalisés](../DufetelleMath/MathematicalFinance/CIRPriceCovarianceSource.lean) fournit simultanément a₀ √(λ/ν) [Zₓ + (1 + q) Z] / 2 et c Pₓ + (cₓ + c q) P. Ici q = Qₓ/Q est le score de prix et c le coefficient de covariance. Les [jets des coefficients](../DufetelleMath/MathematicalFinance/CIRSourceCoefficients.lean) utilisent les dérivées de q jusqu’à s et de c jusqu’à s + 1. Pour les [termes sans u](../DufetelleMath/MathematicalFinance/CIRPairedPureSource.lean), on remplace Z et P par √y D et √y E. Les normes au carré de √y sont ν/λ au poids léger et (ν/λ)(1 + (ν + 1)/λ) au poids lourd. Ce calcul évite de placer l’état constant dans le graphe d’énergie à trace nulle.

Les [deux références](../DufetelleMath/MathematicalFinance/CIRReferenceSources.lean) vérifient ces bornes avec les mêmes budgets pour les termes avec et sans u. À la référence stationnaire, la corrélation peut être seulement continue en temps à chaque prix, sous les bornes spatiales prescrites. À la référence gaussienne compensée, les budgets sont choisis avant les horizons. L’[unicité des jets de flux](../DufetelleMath/MathematicalFinance/CIRWeakFluxJetExt.lean) se ramène à l’égalité à l’ordre zéro au poids lourd.

Sur chaque intervalle de longueur positive, le [moment gamma de l’état](../DufetelleMath/MathematicalFinance/CIRPairedMomentExistence.lean) appartient au graphe scalaire uniforme d’ordre s. Toutes ses traces jusqu’à s sont les projections des pivots légers correspondants. Si A et D sont les normes du profil et de son test horizontal, la borne est max(A, (s + 2) max(A,D)) fois la norme de l’état. Le [lemme de composition](../DufetelleMath/MathematicalFinance/CIRRelativeMomentExpansion.lean) transporte l’analyticité et les deux estimations du reste le long de deux applications linéaires continues. Les [projections de l’état](../DufetelleMath/MathematicalFinance/CIRPhysicalMomentCoordinates.lean) donnent πu et π(mu) par deux applications linéaires continues. Elles prennent leurs valeurs dans le graphe scalaire uniforme d’ordre s, avec dérivée en prix d’ordre s + 1 de carré intégrable en espace et en temps. Pour les profils 1 et m, les couples de normes gamma du profil et de son test horizontal valent respectivement (1, √(ν/(ν−1))) et (√(1 + 1/ν), 1). La borne max(A, (s + 2) max(A,D)) pour un couple (A,D) ne dépend ni du centre ni de la durée.

Le [développement en marché et état](../DufetelleMath/MathematicalFinance/CIRPhysicalMomentExpansion.lean) compose la série scalaire avec ces projections. Sur une même boule, R = (1 + h)(1 + πu)/(1 + π(mu)) est positif. Les parties linéaires de R et √R valent h + πu − π(mu) et sa moitié. Le reste admet une borne quadratique et une estimation de différence à deux points dans la norme d’algèbre. Si la norme de l’état multipliée par la plus grande des deux bornes de projection et par le facteur de renormalisation de l’algèbre ne dépasse pas 1/2, les deux moments relatifs appartiennent à [1/2, 3/2] en tout point. Les [sources sans u](../DufetelleMath/MathematicalFinance/CIRPureSourceLinearObservation.lean) respectent les combinaisons linéaires des multiplicateurs à l’ordre zéro aux deux poids. La [partie pure](../DufetelleMath/MathematicalFinance/CIRPureSourceOperator.lean) est linéaire continue en la paire des multiplicateurs. La [partie avec état](../DufetelleMath/MathematicalFinance/CIRProductSourceOperator.lean) dépend bilinéairement de cette paire et de u. Il suffit de vérifier ces identités sur les deux observations d’ordre zéro au poids lourd, car elles déterminent toutes les dérivées faibles du jet compatible.

Le [développement des flux physiques](../DufetelleMath/MathematicalFinance/CIRPhysicalFluxExpansion.lean) porte sur les deux composantes normalisées dans l’espace source de l’inverse. Avec f = (R, √R), J le retour à la norme scalaire initiale, L la partie pure et B la partie bilinéaire, le flux vaut L(Jf) + B(Jf)u. Sa différentielle en zéro est L(J df) + B(J(1,1))u. La borne quadratique et la borne de différence à deux points du reste valent sur une même boule. Au [centre stationnaire](../DufetelleMath/MathematicalFinance/CIRStationaryCenterPureSource.lean), la norme du flux est majorée par C√T, avec C indépendant de T et de T₀. Le [point fixe des sources normalisées](../DufetelleMath/MathematicalFinance/CIRPhysicalSourceBranches.lean) est certifié pour les deux références. Dans le [système quadratique](../DufetelleMath/MathematicalFinance/CIRQuadraticSystem.lean), on adjoint à l’état u les incréments z = R − 1 et w = √R − 1. Pour p = πu et k = π(mu), les équations scalaires sont z = h + p − k + hp − zk et 2w = z − w². La petite boule sélectionne les valeurs physiques positives. La partie linéaire en u étant déjà traitée par l’inverse, la substitution des variations scalaires laisse un terme linéaire en h et une application bilinéaire évaluée deux fois sur les mêmes données.

Les [rayons](../DufetelleMath/MathematicalFinance/CIRPhysicalBranchRadius.lean) dépendent des bornes communes des projections, des flux et de l’inverse. Pour la référence compensée, le point fixe à défaut central nul est analytique sur toute la durée fixée. Pour la référence stationnaire, la majoration en √T donne une durée positive τ et des rayons communs à tous les sous-intervalles initiaux jusqu’à τ. L’[unicité locale](../DufetelleMath/MathematicalFinance/CIRPositiveFixedPoint.lean) porte sur l’état seul. À état fixé, on résout les deux équations scalaires sans rétroaction, puis l’injectivité de l’évaluation identifie tout autre couple positif. Le seuil en variance reste celui de l’inverse, indépendant de l’ordre.

Le [domaine de marché](../Foundations/Analysis/WeakMarketSpace.lean) est le graphe fermé des dérivées faibles dans le produit des espaces L∞ jusqu’à l’ordre s + 2. Sa norme est le maximum des normes essentielles. Les [représentants continus](../Foundations/Analysis/WeakMarketJets.lean) sont construits jusqu’à l’ordre s + 1. La dérivée d’ordre s + 2 reste faible. Pour les chemins continus en temps dans ce graphe, l’[application linéaire vers l’algèbre](../DufetelleMath/MathematicalFinance/CIRWeakMarketDomain.lean) conserve les valeurs des représentants et sa borne est majorée par celle à l’horizon fixé.

Les [deux branches](../DufetelleMath/MathematicalFinance/CIRWeakMarketBranches.lean) de l’équation normalisée sont donc analytiques pour h dans `C([0,T], W^{s+2,∞}(ℝ))`, avec un rayon positif commun aux sous-intervalles initiaux admissibles. L’unicité vaut dans la boule fermée des états. La différentielle en zéro est continue. Sur une boule de marché plus petite, le reste après linéarisation est majoré par C‖h‖² et son écart entre h et k par C max(‖h‖, ‖k‖) ‖h − k‖.

L’[annulation au centre compensé](../DufetelleMath/MathematicalFinance/CIRZeroCenter.lean) est une égalité dans le dual d’énergie aux deux poids. La forme locale appliquée à la constante un vaut zéro à toute date. L’identité de dérivation de la dérive localisée tient compte du terme de réaction et du score du test. La version légère vaut aussi pour les représentants de Bochner de l’équation.

L’[échange de divergence](../DufetelleMath/MathematicalFinance/CIRMixedGraphExchange.lean) identifie les deux formes du terme de covariance sur le graphe léger fermé. Pour un incrément c de covariance et q = Qₓ/Q, le flux vertical normalisé vaut √y (c uₓ + (cₓ + c q)u). L’[intégration par parties](../Foundations/Analysis/MixedTestCorrection.lean) transporte la correction w′/w − q du test en prix. Elle ne demande aucune dérivée de q. Les bornes de Hardy et la densité du cœur compact donnent l’égalité pour tous les états et tests du graphe.

Les [inégalités de Gårding locales](../DufetelleMath/MathematicalFinance/CIRLocalBaseGarding.lean) sans rang un sont certifiées aux deux références. On prend le minimum des seuils de l’inverse et de la forme locale pour disposer des deux estimations. Ce seuil est strictement positif et indépendant de l’ordre. Le seuil de l’inverse seul reste inchangé.

Le [signe de la divergence](../DufetelleMath/MathematicalFinance/CIRObservedSourceBranch.lean) est explicite. Le second membre du solveur variationnel est le couplage positif des flux normalisés avec les coordonnées du test. La divergence du manuscrit agit par l’opposé de ce couplage. Les deux branches emploient donc −T lorsque T est le solveur variationnel. Le signe porte sur toute la somme, défaut au centre inclus. Le lemme `BanachLSV.isCIRSourceFixedPoint_neg_iff` transporte le signe sur les données du solveur.

Les équations légères [compensée](../DufetelleMath/MathematicalFinance/CIRCompensatedLightEquation.lean) et [stationnaire](../DufetelleMath/MathematicalFinance/CIRPointwiseLightEquation.lean) sont identifiées presque partout en temps dans le dual spatial. La seconde utilise la continuité en temps à chaque prix. Le [profil projeté](../DufetelleMath/MathematicalFinance/CIRRankProfileLift.lean) vaut π(mu) − π(u) pour toute perturbation u. Son flux local à demi-covariance restitue le rang un. Sous la décomposition explicite de la paire en défaut, incrément et rang, [l’équation gelée](../DufetelleMath/MathematicalFinance/CIRFrozenLightEquation.lean) suit par annulation dans le dual. Pour une telle équation vérifiant Gårding, le [test par partie négative](../DufetelleMath/MathematicalFinance/CIRShiftedPivot.lean) donne 1 + u ≥ 0 dans le pivot à chaque date.

Les [représentants scalaires](../DufetelleMath/MathematicalFinance/CIRScalarSlice.lean) sont C¹ en prix à toute date pour s ≥ 2. La valeur et sa dérivée représentent les deux premières coordonnées de Bochner. À chaque centre, sous les identités de moments et de sources, la [décomposition de la charge signée](../DufetelleMath/MathematicalFinance/CIRLightFluxDecomposition.lean) vaut presque partout en temps. Elle réunit le défaut de référence, l’incrément sur 1 + u et le rang projeté. Le [centre stationnaire](../DufetelleMath/MathematicalFinance/CIRStationaryCenterEquation.lean) est identifié dans le dual.

La [reconstruction](../DufetelleMath/MathematicalFinance/CIRFrozenReconstruction.lean) donne l’équation homogène et conserve la moitié de la marge de Gårding sous une borne explicite sur R − 1, sa dérivée et √R − 1. Le [critère de positivité](../DufetelleMath/MathematicalFinance/CIRFrozenPivotCriterion.lean) s’applique même si les classes de coefficients ne sont choisies que date par date. Le [contrôle des incréments](../DufetelleMath/MathematicalFinance/CIRSmallIncrement.lean) fournit un rayon suffisant dans l’algèbre scalaire.

Les [deux branches de marché](../DufetelleMath/MathematicalFinance/CIRPositiveMarketBranches.lean) vérifient désormais **1 + u ≥ 0** à chaque date, presque partout en espace dans chaque bande et aux deux poids. Les théorèmes `cirPointwiseStationary_positiveMarketBranch` et `cirCompensatedGaussian_positiveMarketBranch` conservent la relation de point fixe, l’unicité dans la boule d’état et les estimations analytiques. Les [observations physiques](../DufetelleMath/MathematicalFinance/CIRSignedWitnesses.lean) identifient sur cette même solution les moments m₀ = π(u) et m₁ = π(mu), ainsi que R = (1 + h)(1 + m₀)/(1 + m₁) et sa racine positive. Les deux moments relatifs 1 + mᵢ restent entre 1/2 et 3/2.

La [tolérance de perturbation](../DufetelleMath/MathematicalFinance/CIRLightTolerance.lean) est choisie sur la bande de centre zéro avant les rayons, puis la durée. Le [transport des traces](../DufetelleMath/MathematicalFinance/CIRPivotTransfer.lean) étend la conclusion aux autres bandes et au poids lourd. Les seuils de variance sont les minima des seuils de l’inverse et de la forme locale, indépendants de l’ordre. Le cas stationnaire conserve la continuité temporelle à chaque prix et une durée initiale positive. Le cas compensé couvre tout l’horizon fixé. Les rayons sont communs aux sous-intervalles initiaux de durée positive.

Les [lois physiques des deux branches](../DufetelleMath/MathematicalFinance/CIRMassMarketBranches.lean) sont des probabilités à chaque date, y compris aux deux extrémités. La [trace initiale](../DufetelleMath/MathematicalFinance/CIRPhysicalProbability.lean) restitue le produit de référence. La perturbation u est intégrable et d’intégrale nulle sous le produit à la date considérée. La preuve ne suppose aucune annulation de la marginale en prix.

Le [test de masse](../DufetelleMath/MathematicalFinance/CIRMassReferences.lean) est le quotient de la densité de prix par le poids central. Les flux s’annulent contre ce test. Dans le cas compensé, sa dérivée temporelle annule la réaction. La [règle de dérivation du couplage](../Foundations/Analysis/PivotConservation.lean) donne la conservation sur la trace continue. Les rayons, les durées et les seuils des branches positives restent inchangés.

La [projection physique de la variance](../DufetelleMath/MathematicalFinance/CIRCalibratedMarketBranches.lean) vaut à chaque date sur les deux branches. La marginale effective en log-prix est Q(t,x)(1 + m₀(t,x)) dx. Pour toute fonction borélienne bornée φ du log-prix, la [formule de calibration](../DufetelleMath/MathematicalFinance/CIRCalibratedPhysicalSlice.lean) donne ∫ φ V dpₜ = ∫ φ a₀(1 + h) dpₜ, où V = a₀(rate y/ν)R. Les moments m₀ et m₁ sont obtenus par intégration de la trace physique contre la gamma. Le dénominateur 1 + m₁ se simplifie dans le calcul de la variance projetée.

La [courbe de lois](../DufetelleMath/MathematicalFinance/CIRSpaceTimeLaw.lean) est continue au sens faible et sur tout ensemble borélien. Ses moments absolus du facteur de chaque ordre entier sont continus, y compris aux extrémités. Le [noyau de probabilités](../DufetelleMath/MathematicalFinance/CIRPhysicalLawKernel.lean) associe à une date la loi à cette date. Les [deux dérives et trois entrées de covariance](../DufetelleMath/MathematicalFinance/CIRSpaceTimeCoefficients.lean) sont intégrables à chaque date et en espace-temps pour toute mesure de temps finie.

Le [calcul de l’adjoint spatial](../DufetelleMath/MathematicalFinance/CIRLocalSpatialGenerator.lean) sur le graphe léger fermé accepte les tests lisses à support compact du plan entier, y compris ceux qui rencontrent y = 0. Dans le [bilan temporel](../DufetelleMath/MathematicalFinance/CIRGeneratorBalance.lean), la dérivée du rapport de référence compense le terme de réaction. Pour une évolution normalisée vérifiant ces identités et ayant la trace physique requise, [l’équation faible du générateur](../DufetelleMath/MathematicalFinance/CIRGeneratorForward.lean) vaut à chaque date de l’intervalle fermé.

Les [deux branches de marché](../DufetelleMath/MathematicalFinance/CIRForwardMarketBranches.lean) satisfont maintenant les équations faibles jointe et marginale. Pour la référence stationnaire, la réaction est nulle et le terme de centre entre dans le flux. Pour la gaussienne compensée, la réaction est la dérivée logarithmique temporelle du rapport de référence. Ces [identités sur les intervalles initiaux](../DufetelleMath/MathematicalFinance/CIRMovingLightFamilies.lean) conduisent à l’équation jointe avec les [mêmes profils](../DufetelleMath/MathematicalFinance/CIRForwardState.lean) que pour la calibration. Les seuils de variance et les durées de validité sont inchangés.

Pour passer au prix seul, les [coupures en facteur](../DufetelleMath/MathematicalFinance/CIRPriceTestCutoff.lean) ont des dérivées uniformément bornées. Le premier moment absolu du facteur est continu sur l’intervalle compact. Il domine l’intégrale du générateur et permet le [passage à la limite](../DufetelleMath/MathematicalFinance/CIRForwardPriceTest.lean). Pour chaque test lisse à support compact φ, la variation de son intégrale sous la [marginale effective du log-prix](../DufetelleMath/MathematicalFinance/CIRPriceForwardEquation.lean) est l’intégrale en temps de celle de a₀(1+h)(φ″−φ′)/2 sous cette même marginale.

Pour les observations marquées, un [inverse par continuation](../Foundations/Analysis/PivotActionInverse.lean) s’applique aux opérateurs bornés de L² en temps à valeurs dans l’espace d’énergie vers L² en temps à valeurs dans son dual. L’inégalité de Gårding est requise pour chaque état presque partout en temps. Cette formulation évite d’exiger la continuité en norme de la corrélation. La [correction à trace nulle](../Foundations/Analysis/AnalyticPivotAction.lean) fournit un état et une trace continus par rapport à la donnée initiale et analytiques par rapport à l’opérateur sur le domaine d’inversibilité.

Le [résultat sur le pivot CIR](../DufetelleMath/MathematicalFinance/CIRMarkedActionAdjoint.lean) s’applique à une liste finie de marques boréliennes bornées, y compris signées, lorsque les opérateurs d’intervalle sont analytiques et satisfont l’estimation d’énergie à la référence. La [récurrence adjointe](../Foundations/Analysis/MarkedPropagationAdjoint.lean) transporte le paiement terminal vers l’état initial et additionne les contributions des dérivées de marché. Le reste est localement quadratique. La constante explicite sur une boule complexe doit encore être justifiée pour les prix de ces marchés.

Le théorème `exists_cirMeasurablePivotAction` construit l’opérateur sur les espaces de Bochner à partir de représentants conjointement mesurables des six champs bornés de la forme locale, pour chaque bande et chaque poids. La mesurabilité des évaluations scalaires suffit. Sous l’inégalité de Gårding uniforme presque partout, `exists_cirPositiveMeasurablePropagation` donne l’état d’énergie et la trace continue pour toute donnée du pivot. À chaque date la trace est positive pour une donnée positive. La construction est analytique en l’opérateur d’espace-temps et la positivité se transmet à travers une suite finie de marques positives. Le passage des incréments scalaires à l’opérateur d’évolution est désormais vérifié. Pour le triplet horizontal de référence `(a,b,c)`, la forme utilise exactement `(a(1+w), b(1+w)+(a/2)∂ₓw, c(1+p))`. Le résultat `cirScalarFrozenData` donne les hypothèses sur les champs pour les jets physiques à partir de l’ordre deux, avec une constante indépendante des dates sélectionnées. Le théorème `exists_cirFrozenJetPropagation` conserve la moitié de la marge de Gårding dans le budget prescrit et donne des propagateurs positifs analytiques. Les résultats `cirCompensatedGaussian_frozenBands` et `cirPointwiseStationary_frozenBands` réalisent les champs de référence sur toutes les bandes, avec les seuils de variance déjà fixés. Les temps sélectionnés peuvent couvrir chaque intervalle entre deux marques. `exists_cirBandMarkedAdjoint` livre l’adjoint du prix variationnel à marques signées pour des incréments analytiques et un reste quadratique local. Le lemme `BanachLSV.exists_analytic_cirSourcePair` retrouve les deux incréments analytiques sur la boule du problème préconditionné et les identifie pour tout point fixe admissible.

Les théorèmes `cirCompensatedGaussian_forwardIncrements` et `cirPointwiseStationary_forwardIncrements` donnent une même branche pour l’état physique et les deux incréments analytiques. Les observations des moments déterminent les jets scalaires. La positivité de la racine identifie alors les incréments de chaque profil calibré de cet état. Une tolérance positive prescrite à l’avance est compatible avec les équations directes jointe et marginale sur tous les sous-intervalles initiaux. Le cas compensé conserve tout l’horizon. Le défaut stationnaire est contrôlé en racine du temps sur une durée commune positive. Les deux seuils de variance restent indépendants de l’ordre.

Les théorèmes `cirCompensatedGaussian_markedForwardBranch` et `cirPointwiseStationary_markedForwardBranch` appliquent l’adjoint variationnel aux incréments des deux solutions directes. La bande légère centrale accepte une suite finie de marques boréliennes bornées signées, avec des dates sélectionnées de façon mesurable. Pour une donnée initiale analytique et une observation terminale linéaire continue, la réponse est analytique au voisinage de chaque marché de la boule ouverte. La dérivation en sens inverse donne la différentielle et un reste quadratique local. Les marques positives préservent les données positives. Les champs gelés proviennent des moments du même état calibré.

`HasCIRBandPriceAdjoint.physicalPrice` prend la densité initiale unité et intègre la densité finale signée contre la référence produit à la date choisie. Le fonctionnel terminal est borné uniformément en temps. Les intervalles peuvent commencer à une date quelconque et avoir une durée nulle. `IsFixedMarkedPriceAt.cauchy` donne pour ce prix la borne `2P‖h‖²/r²` lorsque `‖h‖ ≤ r/2`. Les séries directionnelles complexes ont un rayon et une majoration communs à toutes les directions réelles de norme au plus un. Ces constantes restent existentielles.

`IsPivotActionPropagation.restrict` identifie les traces après redémarrage quand les formes décalées coïncident presque partout. Pour une donnée signée du pivot léger, `cirPivotAction_generatorBalance` et `cirPivotAction_massBalance` donnent les identités intégrées du générateur et de la masse sous l’équation locale. Une multiplication par une marque peut modifier la masse.

`HasCIRBandPriceAdjoint.evolution` fournit à chaque marché une famille unique d’opérateurs linéaires continus sur la bande légère. Les opérateurs préservent les densités positives et vérifient `Z(t,u) ∘ Z(s,t) = Z(s,u)` pour `s ≤ t ≤ u`, avec l’identité sur la diagonale. Un opérateur obtenu pour un calendrier particulier coïncide avec celui de cette famille. Les traces varient continûment avec la date finale.

Dans la bande centrale, `IsCIRBandStep.mass` et `cirBandSteps_generator` appliquent les bilans au propagateur entre deux dates pour toute densité initiale signée du pivot. Ils utilisent les identités logarithmiques de la référence et la régularité des champs scalaires. La masse est celle de la référence produit à chaque extrémité. L’intégrale temporelle du générateur s’écrit dans la coordonnée décalée de l’intervalle. Les tests lisses à support compact peuvent toucher le bord en facteur.

Les théorèmes `cirCompensatedGaussian_pricingBranch` et `cirPointwiseStationary_pricingBranch` appliquent ces bilans aux deux branches analytiques. La référence compensée conserve tout l’horizon et la référence stationnaire garde une durée commune positive. Sur chaque intervalle admissible, le même couple d’incréments observés donne l’adjoint signé et la famille positive des opérateurs. La densité relative initiale peut être signée et de carré intégrable. La masse physique se conserve entre les dates et le générateur utilise les coefficients recalibrés. La preuve stationnaire utilise la continuité ponctuelle en temps de la corrélation.

**Noyaux de transition du §19.1.** Le [théorème de représentation dans L²](../Foundations/MeasureTheory/L2KernelFlow.lean) construit les noyaux à partir des opérateurs positifs et de la conservation de la masse. Sur les indicatrices, la représentation de Riesz fournit des mesures. Les dérivées de Radon–Nikodym sur les demi-droites rationnelles donnent alors une fonction de répartition mesurable. Un même noyau transporte toutes les densités positives du pivot, sans normalisation.

[IsCIRPricingEvolution.transitionKernels](../DufetelleMath/MathematicalFinance/CIRPriceKernel.lean) applique ce résultat à la référence physique du prix et du facteur. Pour chaque triplet de dates ordonnées, la composition est vraie presque partout pour la référence de départ. Le noyau transporte celle-ci vers une mesure absolument continue par rapport à la référence d’arrivée. La diagonale est l’identité. Le choix du noyau ne suppose aucune régularité commune en temps.

**Loi des coordonnées du §19.1.** Pour toute grille finie, la mesure obtenue après restriction aux observations passées est dominée par la marginale au même instant. Cela permet d’éliminer les dates intermédiaires sans imposer de version ponctuelle de l’identité de composition. Le [théorème d’extension](../Foundations/MeasureTheory/ProjectiveExtension.lean) construit ensuite une probabilité sur la tribu produit. La [loi des coordonnées du prix et du facteur](../DufetelleMath/MathematicalFinance/CIRCoordinateLaw.lean) part de la loi produit prescrite. Après toute suite finie d’observations boréliennes jusqu’à s inclus, une seule densité positive du pivot donne toutes les marginales futures par la propagation physique. Ces mesures restreintes satisfont [l’identité intégrée du générateur](../DufetelleMath/MathematicalFinance/CIRHistoryGenerator.lean) contre chaque test lisse à support compact.

**Trajectoires continues du §19.1.** La continuité de la densité dans le pivot donne une borne uniforme du quatrième moment du facteur. Pour une observation lisse à support compact, on applique le générateur à la puissance quatrième centrée en une constante, corrigée pour garder le support compact. La [sommation sur les événements initiaux](../Foundations/MeasureTheory/FourthEventEstimate.lean) précède la majoration du moment au cours du temps. Le centrage passe ainsi à la valeur aléatoire initiale par convergence dominée, sans faire intervenir la taille de l’observation dans la constante finale.

Sous la borne uniforme et la continuité spatiale des deux coefficients, le [retrait des coupures](../DufetelleMath/MathematicalFinance/CIRFourthProjection.lean) donne une borne C |t − s|² du quatrième moment des incréments de chaque coordonnée. On applique le [critère de modification continue](../Foundations/MeasureTheory/MomentContinuity.lean). La [loi sur les trajectoires continues](../DufetelleMath/MathematicalFinance/CIRContinuousPhysicalLaw.lean) redonne la loi sur la tribu produit et conserve donc les identités du générateur après chaque histoire finie.

Les [deux branches physiques](../DufetelleMath/MathematicalFinance/CIRPathBranches.lean) vérifient les hypothèses de cette construction. Les représentants continus des incréments observés et la covariance de référence ont les bornes uniformes requises. Pour chaque marché de la boule ouverte, la loi continue part de la loi produit prescrite. Elle réalise les transitions de l’adjoint et les identités intégrées sur toute histoire finie. Le cas gaussien compensé garde l’horizon entier. Le cas stationnaire garde une durée commune positive sous la seule continuité ponctuelle en temps de la corrélation. Les seuils de variance restent ceux de l’inverse.

Pour les [deux marchés](../DufetelleMath/MathematicalFinance/CIRExpectedBranches.lean), on peut choisir une loi continue par perturbation qui sert à toutes les grilles finies ordonnées, y compris les dates répétées. Le [calcul sur les histoires signées](../Foundations/MeasureTheory/SignedExpectation.lean) identifie l’espérance du produit de marques boréliennes essentiellement bornées au prix variationnel. Cette égalité vaut localement autour de chaque point de la boule ouverte. L’[adjoint](../DufetelleMath/MathematicalFinance/CIRPathPriceAdjoint.lean) donne donc la dérivée de l’espérance. Pour une grille et un marché fixés, un rayon r et une borne P communs aux directions donnent un reste majoré par 2P‖h‖²/r² dès que ‖h‖ ≤ r/2.

Pour les [deux branches](../DufetelleMath/MathematicalFinance/CIRInteriorBranches.lean), la loi utilisée pour les prix est solution du problème de martingale. Les [identités sur les histoires finies](../DufetelleMath/MathematicalFinance/CIRHistoryMartingale.lean) donnent pour chaque test lisse compact une martingale continue dans la filtration naturelle. Le facteur reste [strictement positif à toutes les dates](../DufetelleMath/MathematicalFinance/CIRHistoryFactorPositive.lean) sur un même événement de probabilité un. La [barrière logarithmique](../Foundations/Analysis/FactorBarrier.lean) vaut un à zéro et sa dérive est majorée par une constante divisée par n+1. Une coupure en prix élimine les termes mixtes à la limite. Le contrôle du premier franchissement sur chaque grille finie passe au temps continu par densité. Aucun moment inverse initial supplémentaire n’est requis.

Les [deux branches calibrées](../DufetelleMath/MathematicalFinance/CIRJointBranches.lean) ont la même loi jointe au temps t que la mesure physique de densité Q(t,x)π(y)(1+u(t,x,y)), pour chaque t de l’intervalle fermé. Les dérivées logarithmiques du rapport de référence strictement positif déterminent la forme du propagateur. L’[unicité de la trace décalée](../Foundations/Analysis/PivotShiftTrace.lean) identifie l’évolution de la densité initiale égale à un avec la trace de 1+u. Le transport par les noyaux donne ensuite l’[égalité des marginales](../DufetelleMath/MathematicalFinance/CIRTotalMarginal.lean). La projection calibrée, le problème de martingale et les prix des produits de marques concernent ainsi une même loi continue.

Sur les [deux branches](../DufetelleMath/MathematicalFinance/CIRFrozenBranches.lean), la corrélation reste fixe sur toute la boule de marché. La loi utilisée pour les prix porte deux browniens corrélés et les intégrales d’Itô des équations du logarithme du prix et du facteur CIR. La [reconstruction](../DufetelleMath/MathematicalFinance/CIRFrozenSolution.lean) utilise le premier moment de la mesure d’occupation physique. Le prolongement des variances hors du demi-plan positif disparaît des deux équations sur un événement de probabilité un. Le théorème [`IsCIRFrozenLaw.unique`](../DufetelleMath/MathematicalFinance/CIRFrozenLaw.lean) identifie la loi des trajectoires de toute autre solution faible à facteur strictement positif avec les mêmes coefficients et la même loi initiale jointe. Il ne prescrit aucune marginale après la date initiale.

Dans le cas gaussien, [`cirCompensatedGaussianFrozenCap`](../DufetelleMath/MathematicalFinance/CIRFrozenReferenceCorrelation.lean) est le minimum du seuil local et du seuil qui garantit une corrélation de valeur absolue au plus 1/2. Tous deux sont indépendants de l’ordre. Le cas stationnaire conserve son seuil local.

**Théorème 19.1.** Les [énoncés des deux branches](../DufetelleMath/MathematicalFinance/CIRDiffusionBranches.lean) rassemblent les conclusions sur un même état. Pour un ordre s ≥ 4, prendre n = s − 1. Les ordres des deux jets sont alors s et s − 1. Les marchés sont les chemins continus en temps à valeurs dans W^{s+2,∞} en prix. Les paramètres de la loi gamma sont ν = 2κθ/ξ² et rate = 2κ/ξ², de sorte que ξ²(ν − rate·y)/2 = κ(θ − y). Les deux déclarations utilisent cette paramétrisation équivalente.

- `cirPointwiseStationary_calibratedDiffusions` fournit une durée strictement positive pour la corrélation prescrite, continue en temps à chaque prix.
- `cirCompensatedGaussian_calibratedDiffusions` conserve tout l’horizon fini avec la corrélation compensatrice fixée. La déclaration couvre aussi n = 2.

Dans [`HasCIRCalibratedDiffusions`](../DufetelleMath/MathematicalFinance/CIRCalibratedDiffusions.lean), les rayons de l’état et du marché précèdent le choix du sous-intervalle initial. Le [même témoin](../DufetelleMath/MathematicalFinance/CIRLinkedState.lean) identifie, sur la boule fermée des perturbations, tout point fixe de la boule d’énergie et l’état analytique utilisé pour les prix. Sa loi physique réalise la projection exacte de variance contre chaque test borélien borné en prix. L’unicité locale concerne le point fixe. L’unicité en loi concerne séparément les coefficients gelés.

Pour chaque perturbation de la boule ouverte, les produits finis de marques boréliennes bornées, y compris signées, sont intégrés sous cette loi. La preuve calcule l’adjoint continu [par propagation en sens inverse](../Foundations/Analysis/LocalMarkedPrice.lean). La borne `2P‖v‖²/r²` pour `‖v‖ ≤ r/2` découle de disques complexes directionnels uniformes. Cette démonstration évite la construction explicite du jacobien par blocs du manuscrit. Elle donne l’existence de P et r pour le prix considéré. Leur évaluation numérique sur une surface observée est une question distincte.

#### Put à réinitialisation sous seuil, page 41

Les deux théorèmes [`cirCompensatedGaussian_calibratedReset` et `cirPointwiseStationary_calibratedReset`](../DufetelleMath/MathematicalFinance/CIRResetBranches.lean) ajoutent au résultat précédent le prix de `1{Xₛ ≤ B} (1 − exp(Xₜ − Xₛ))⁺`, pour tout seuil réel et toutes dates `0 ≤ s ≤ t` de l’intervalle. La loi calibrée, la corrélation, les rayons de la contraction et les restrictions de durée sont conservés. Une même paire d’[opérateurs de propagation analytiques](../DufetelleMath/MathematicalFinance/CIRResetPairOperators.lean) sert pour tous les seuils au voisinage d’un marché donné.

Pour intégrer les couches `u ≤ B`, la preuve utilise la [digitale terminale](../DufetelleMath/MathematicalFinance/CIRResetTerminalTail.lean). La mesure de la région `x ≤ u` dans le pivot léger centré en zéro est au plus `exp(u)`. La norme de la forme d’intégration restreinte y est donc au plus `K exp(u/2)`, uniformément en temps. La première marque est contractante. Ce choix donne une [forme bilinéaire continue F](../DufetelleMath/MathematicalFinance/CIRResetLayerForm.lean) directement sur le pivot et l’espace des opérateurs. Il évite d’utiliser la sommation des bandes de la première trace complexe proposée dans le manuscrit.

Avec `x` la propagation de la densité unité jusqu’au reset et `Z` la propagation restante, [l’espérance sur les trajectoires](../DufetelleMath/MathematicalFinance/CIRResetPriceAdjoint.lean) coïncide localement avec `F(x,Z)`. La [dérivée](../Foundations/Analysis/BilinearPriceAdjoint.lean) dans la direction `v` vaut `F(Dx[v],Z) + F(x,DZ[v])`. Les deux termes sont des intégrales absolument convergentes par la même formule pour F. Le reste est majoré par `2P‖v‖²/r²` sur la demi-boule. L’encadrement numérique pour un départ ponctuel relève du §20.3.

**Portée du §19.1.** La continuité en temps à chaque prix suffit dans la version stationnaire de l’inverse. Elle couvre par exemple la corrélation sin(tx)/2 sur tout horizon fini. Pour t positif, sa distance uniforme au profil nul vaut 1/2, ce qui exclut la continuité à l’origine en norme uniforme. Les résultats d’inversion concernent le linéarisé à trace nulle. La construction non linéaire et les conclusions financières sont réunies dans les deux énoncés ci-dessus.

L’[équation de l’orbite légère complète](../DufetelleMath/MathematicalFinance/CIRFullLightOrbitEquation.lean) conserve le forçage translaté et la marginale. La [norme de son opérateur](../DufetelleMath/MathematicalFinance/CIRFullLightOperatorNorm.lean) et les [normes des jets de la forme](../DufetelleMath/MathematicalFinance/CIRFullTranslatedFormJetNorm.lean) se contrôlent par les deux composantes et les bornes du centrage gamma. Chaque [jet du moment scalaire](../DufetelleMath/MathematicalFinance/CIRFactorMomentJetBand.lean) possède une trace continue sur la bande dès que le jet d’état suivant est disponible. Le [défaut stationnaire différentié](../DufetelleMath/MathematicalFinance/CIRStationaryCenterFluxPriceJets.lean) conserve le facteur `√T` à tous les ordres dans les deux poids. Le [score vertical stationnaire](../DufetelleMath/MathematicalFinance/CIRStationaryVerticalScoreClass.lean) reste constant sous la translation en prix. Une [résolution lourde à essais compatibles](../Foundations/Analysis/EvolutionMatchedHeavyClass.lean) reconstitue le même état après restriction par unicité de l’équation locale légère.

Les [budgets mixtes par bandes](../Foundations/Analysis/MixedPriceJetFluxBudget.lean) estiment tous les termes de Leibniz des flux en prix aux deux poids. Les [représentants](../Foundations/Analysis/MixedPriceJetFluxRepresentatives.lean) retrouvent les mêmes produits presque partout en temps et en prix. Au poids léger, les deux derniers ordres du multiplicateur sont appariés avec la trace forte des fibres obtenue à partir du poids lourd. Au poids lourd, le dernier ordre scalaire utilise la [norme des fibres continue en prix et quadratique en temps](../DufetelleMath/MathematicalFinance/CIRSquareRootFibreBochnerBand.lean). Le [bilan marginal exact du reste](../DufetelleMath/MathematicalFinance/CIRRelativePriceMomentCancellation.lean) se réduit au courant de la perturbation conjointe de la surface et de la marginale. L’[espace scalaire des dérivées faibles](../Foundations/Analysis/WeightedScalarPriceJet.lean) est complet pour les deux normes. L’[assemblage des coordonnées](../Foundations/Analysis/WeightedScalarPriceTimeAssembly.lean) met en accord la trace continue et le jet qui possède une dérivée supplémentaire intégrable au carré en temps. Les [représentants scalaires par bandes](../Foundations/Analysis/UniformScalarPriceTimeRepresentative.lean) définissent un multiplicateur globalement borné et continu en temps à chaque prix. Sa [multiplication sur le pivot](../Foundations/Analysis/PointwiseScalarTimeProductPair.lean) respecte l’accord entre trace continue et représentant de Bochner. Pour les produits de jets, les [tests faibles](../Foundations/Analysis/WeakScalarPriceJetProductTests.lean) donnent la formule de Leibniz ordinaire. Les [translations de l’état lourd](../DufetelleMath/MathematicalFinance/CIRHeavyPriceOrbitFibreBand.lean) donnent l’identité faible exigée par la trace forte des fibres. Le [produit des jets scalaires](../Foundations/Analysis/WeightedScalarPriceTimeProduct.lean) appartient au même graphe complet sous les bornes des multiplicateurs des ordres inférieurs. Le [jet scalaire d’un moment gamma](../DufetelleMath/MathematicalFinance/CIRFactorMomentTimeJet.lean) obtient la dérivée de prix supplémentaire dans la norme quadratique en temps à partir du gradient horizontal de l’état. Les [profils de la marginale et du facteur normalisé](../DufetelleMath/MathematicalFinance/CIRRelativeScalarMomentProfiles.lean) vérifient l’appariement avec ce gradient et donnent les quatre normes gamma exactes. Le [produit des états scalaires pondérés](../Foundations/Analysis/WeightedScalarPriceTimeProductFromJets.lean) utilise les coordonnées de leurs jets pour fournir la trace du produit ponctuel et le budget de la norme mixte. Les [bornes des multiplicateurs relatifs](../DufetelleMath/MathematicalFinance/CIRRelativeScalarMultiplierBounds.lean) contrôlent le quotient et sa racine dans une boule ponctuelle explicite, ainsi que leurs premières dérivées en prix. Les [bornes essentielles par bandes](../Foundations/Analysis/UniformPriceBandEssentialBound.lean) donnent les bornes globales et la positivité des deux moments relatifs à partir d’une enveloppe locale commune. La [permutation de la divergence mixte](../Foundations/Analysis/WeakMixedDivergence.lean) identifie les deux positions du flux de covariance contre les essais compacts, pour un courant de classe C¹ et un test de classe C². La [perturbation du bilan local](../DufetelleMath/MathematicalFinance/CIRLocalGardingPerturbation.lean) conserve la moitié de la marge énergétique dès que le déplacement des coefficients consomme au plus l’autre moitié. Une [section bornée](../Foundations/Analysis/BoundedSectionSplit.lean) sépare l’état en marginale et partie centrée. L’[inverse triangulaire](../Foundations/Analysis/TriangularEvolutionInverse.lean) compose les deux inverses diagonaux avec la correction de relèvement. Les [jets de l’inverse](../Foundations/Analysis/CausalEvolutionPriceJet.lean) commutent avec la restriction initiale lorsque les formes concordent. Les [sommes de Leibniz](../Foundations/Analysis/TwoWeightLeibnizBudget.lean) placent les dérivées supérieures selon les deux indices du manuscrit. Les [profils de flux mixtes](../DufetelleMath/MathematicalFinance/CIRMixedRelativeFluxProfiles.lean) sont analytiques sous une action bilinéaire bornée du multiplicateur sur l’état. Le reste vérifie une borne quadratique et une borne à deux points qui décroît avec le rayon. Les [courants physiques normalisés](../DufetelleMath/MathematicalFinance/CIRNonlinearRelativeCurrents.lean) donnent exactement les coefficients de prix de la diagonale et de la covariance. Les produits avec les états à deux poids interviennent dans la construction de la branche calibrée.
La [branche locale des profils mixtes](../DufetelleMath/MathematicalFinance/CIRLocalMixedFluxBranch.lean) est analytique pour les défauts de référence et les perturbations assez petits. Elle utilise les produits mixtes bornés et l’inverse du véritable linéarisé, dans lequel la correction de covariance a le facteur `1/2`. Les rayons sont obtenus à partir de la continuité locale des dérivées de la source.

| Corollaire 19.2, perturbations de facteurs positifs | [Coefficients et test gamma perturbé](../DufetelleMath/MathematicalFinance/PerturbedCIRBoundary.lean) · [Contrôle des sorties basses](../Foundations/Probability/StoppedInversePowerExit.lean) | Un rayon explicite conserve au moins la moitié de la marge de Feller et encadre les coefficients avec le même facteur. Le dénominateur de fibre a son terme marqué exact. Le courant gamma et la covariance structurelle conservent les formes annoncées jusque pour une corrélation de référence nulle. Le test inverse pondéré en temps a un terme de dérive total négatif ou nul. Une borne d’espérance uniforme aux arrêts contrôle la sortie basse et annule sa probabilité à la limite. Le [test linéaire actualisé](../DufetelleMath/MathematicalFinance/PerturbedCIRUpperBoundary.lean) donne une dérive totale négative ou nulle sous la majoration affine de la dérive. Une borne uniforme des tests arrêtés annule la probabilité de sortie haute à la limite par le [contrôle du premier moment](../Foundations/Probability/StoppedFirstMomentExit.lean). Les [estimations d’Itô arrêtées](../LSV/StrongExistence/ScalarStoppedItoLyapunovBound.lean) donnent une borne exponentielle à partir de la majoration du générateur. Les [moments initiaux](../DufetelleMath/MathematicalFinance/CIRInitialLyapunovMoments.lean) admettent un exposant inverse compatible avec la marge stricte. Les [tests de sortie compacts](../DufetelleMath/MathematicalFinance/CIRStoppedCompactLyapunovExit.lean) passent à la limite sur les événements où ils prennent la valeur du test original. L’[exhaustion de la solution locale](../DufetelleMath/MathematicalFinance/PerturbedCIRGammaEntrancePositivity.lean) obtient la positivité à toutes les dates avec l’entrée gamma. Le [courant vertical perturbé](../DufetelleMath/MathematicalFinance/CIRPerturbedVerticalFluxTime.lean) est borné dans le pivot et en temps carré par les deux estimations de Hardy. Sa [charge affine duale](../DufetelleMath/MathematicalFinance/CIRPerturbedVerticalDualLoad.lean) a une borne uniforme en centre aux deux poids. La [trace au bord](../DufetelleMath/MathematicalFinance/CIRPerturbedVerticalBoundaryTrace.lean) reste nulle pour une perturbation bornée. La branche analytique normalisée est établie ci-dessous. Les lois continues, leurs marginales et le problème de martingale sont établis dans les lignes finales du corollaire. |
| Corollaire 19.2, moment de variance à profil variable | [Profil de variance](../DufetelleMath/MathematicalFinance/FactorVarianceGammaTimeProfiles.lean) · [Jet du moment](../DufetelleMath/MathematicalFinance/CIRVariableGammaScalarMomentJet.lean) · [Correction sur la référence](../DufetelleMath/MathematicalFinance/CIRVariancePerturbationMomentConstant.lean) | Une perturbation de variance qui dépend du facteur et du temps détermine deux profils sous la gamma originale. La projection commute avec les dérivées faibles en prix, et le dernier ordre utilise le profil horizontal dans le graphe d’énergie. Le jet garde sa trace continue en temps et le moment représente le même champ à chaque centre de prix. Le terme de référence est la moyenne gamma de la variance relative perturbée. |
| Corollaire 19.2, profils gamma de la variance perturbée | [Profils temporels](../DufetelleMath/MathematicalFinance/CIRVarianceMarkedGammaTimePaths.lean) · [Raccord des traces variables](../DufetelleMath/MathematicalFinance/CIRUniformGammaMomentTraceAssemblyVariable.lean) | La perturbation de variance détermine deux chemins de profils sous la gamma originale. Le profil horizontal multiplié par la racine du facteur normalisé restitue le profil de moment. Les normes des deux chemins sont bornées par la norme de la perturbation avec les constantes gamma explicites. Les traces scalaires compatibles se raccordent lorsque le profil choisi varie avec le temps. |
| Corollaire 19.2, passage du moment marqué aux jets de prix | [Moment gamma variable](../DufetelleMath/MathematicalFinance/CIRUniformVariableTimeEnergyGammaMoment.lean) | Les jets locaux d’état donnent un jet scalaire uniforme pour un profil gamma variable en temps. Chaque trace conserve le moment original et la dernière dérivée intégrable en temps utilise le profil horizontal assorti. |
| Corollaire 19.2, perturbation dépendant du prix et du facteur | [Règle de Leibniz faible](../DufetelleMath/MathematicalFinance/CIRMarkedFactorLeibniz.lean) · [Jet scalaire uniforme](../DufetelleMath/MathematicalFinance/CIRUniformMarkedFactorJet.lean) · [Terme du dénominateur](../DufetelleMath/MathematicalFinance/CIRJointVarianceDenominator.lean) | Pour `m = λy/ν`, le terme `π[m eᵥ(1+u)]` appartient à l’espace scalaire aux deux poids. La trace d’ordre zéro vaut l’intégrale gamma à chaque date pour presque tout prix, sur chaque bande. Le jet atteint l’ordre s en temps continu et s+1 en temps carré grâce à l’énergie horizontale. Pour des bornes C des dérivées de prix du multiplicateur et B des coordonnées de l’état, poser `A = √(1+1/ν) C (R+B)`. Le coût R de l’[état constant](../DufetelleMath/MathematicalFinance/CIRConstantMomentTimeJet.lean) vaut `max(1,√T₀) √μ₀(univ)` au poids choisi. La norme est au plus `max(2^s A, (s+2) 2^(s+1) A)` pour tout horizon inférieur à T₀. Seules les dérivées de prix jusqu’à s+1 interviennent dans cette borne. La restriction au profil indépendant du prix pour (P3) demeure. |
| Corollaire 19.2, quotient perturbé | [Directions de variance](../DufetelleMath/MathematicalFinance/CIRJointVarianceDirections.lean) · [Moment physique](../DufetelleMath/MathematicalFinance/CIRPairedMarkedMoment.lean) · [Développement](../DufetelleMath/MathematicalFinance/CIRPhysicalMarkedExpansion.lean) | Pour `s = n+1 ≥ 2`, le moment supplémentaire vaut `L eᵥ + B eᵥ u`. Les normes de L et B sont majorées par MR et M, avec `M = cirMarkedMomentBudget ν s` et R pris au poids léger. La [borne explicite](../DufetelleMath/MathematicalFinance/CIRMarkedDenominatorBounds.lean) place le dénominateur entre ½ et 3/2. Le quotient `(1+h)(1+πu)/(1+π(mu)+π[m eᵥ(1+u)])` et sa racine sont analytiques sur un voisinage commun où les trois facteurs sont positifs. Leurs différentielles à zéro sont `h+πu−π(mu)−π(m eᵥ)` et sa moitié. Les restes vérifient les estimations quadratique et de différence à deux points. Le rayon de ce voisinage reste existentiel. La construction de la branche perturbée demande encore la fermeture des flux. |
| Corollaire 19.2, dérivation du courant vertical | [Gradient vertical](../DufetelleMath/MathematicalFinance/CIRVerticalGradientWeakPrice.lean) · [Multiplicateurs](../DufetelleMath/MathematicalFinance/CIRBochnerFactorComponent.lean) · [Courant sur les trajectoires](../DufetelleMath/MathematicalFinance/CIRBochnerVerticalCurrent.lean) | Pour les coefficients a, b et c des trois termes `√y ∂y u`, `u/√y` et `√y u`, des bornes A, B et C donnent la majoration `A + B K₁ + C K₀`, où K₁ et K₀ sont les deux constantes de Hardy. À chaque poids, le même opérateur borné s’applique à la dérivée faible en prix. Les coefficients lisses sur le demi-axe positif peuvent être seulement continus ponctuellement en temps. Pour [les coefficients physiques](../DufetelleMath/MathematicalFinance/CIRPhysicalPerturbedVerticalCurrent.lean), une borne commune ε sur eᵦ, eₛ et y ∂ᵧeₛ donne le coût `cirPerturbedVerticalFluxConstant ν rate × max(ε, ξ²(2+ε)ε)`. L’identité utilise la [dérivée pondérée exacte](../DufetelleMath/MathematicalFinance/CIRFactorDiffusionIncrement.lean) de `Jₛ = ξ²((1+eₛ)²−1)`. |
| Corollaire 19.2, flux vertical à deux poids | [Compatibilité](../DufetelleMath/MathematicalFinance/CIRTimeEnergyComponentAgreement.lean) · [Jets physiques](../DufetelleMath/MathematicalFinance/CIRPairedVerticalJet.lean) · [État total](../DufetelleMath/MathematicalFinance/CIRTotalVerticalFlux.lean) · [Borne](../DufetelleMath/MathematicalFinance/CIRSmallVerticalFlux.lean) | Pour tout ordre n et T ≥ 0, les courants de la fluctuation coïncident entre centres et entre poids aux ordres communs. Le poids léger porte l’ordre n+1 et le poids lourd l’ordre n. La [référence constante](../DufetelleMath/MathematicalFinance/CIRVerticalReferenceCurrent.lean) coûte √T fois une constante de la mesure. Pour ε ≤ 1, le flux supplémentaire sur `1+u` appartient à Y et sa norme est au plus `C ε (√T + ‖u‖)`. La constante explicite `cirTotalVerticalFluxConstant ν rate ξ` est indépendante de T, de n et des centres. |
| Corollaire 19.2, analyticité du courant vertical | [Directions](../DufetelleMath/MathematicalFinance/CIRFactorDirections.lean) · [Transformation quadratique](../DufetelleMath/MathematicalFinance/CIRFactorSquare.lean) · [Reconstruction](../Foundations/Analysis/AnalyticVerticalFamily.lean) · [Flux analytique](../DufetelleMath/MathematicalFinance/CIRAnalyticVerticalFlux.lean) | La norme de la direction p contrôle eₛ, eᵦ et y ∂ᵧeₛ. Toute paire admissible a un représentant qui conserve ses valeurs pour y > 0. La transformation Φξ envoie (eₛ,eᵦ) sur (ξ²(eₛ+eₛ²/2),eᵦ). Le flux vertical complet vaut `L(Φξ p) + F(Φξ p,u)`. Les normes des opérateurs sont au plus C√T et C, avec `C = cirTotalVerticalFluxConstant ν rate 1`. Cette représentation analytique conserve toutes les dérivées faibles et la borne précédente. |
| Corollaire 19.2, multiplicateurs et covariance | [Produits faibles](../DufetelleMath/MathematicalFinance/CIRPairedJointPivotProduct.lean) · [Opérateur sur les flux](../DufetelleMath/MathematicalFinance/CIRJointFluxOperator.lean) · [Racine positive](../DufetelleMath/MathematicalFinance/CIRJointPositiveRoot.lean) · [Covariance](../DufetelleMath/MathematicalFinance/CIRJointCovarianceProfile.lean) | Deux multiplicateurs dépendant de (t,x,y), ou leurs dérivées en prix, agissent sur les deux composantes du flux par une application bilinéaire continue de norme au plus 2^(n+2). Les jets d’ordre n+1 au poids léger et n au poids lourd conservent leurs accords. La racine positive de 1+eᵥ, diminuée de 1, est analytique près de zéro dans la norme initiale. Deux incréments analytiques d et b donnent ρd+b = (ρ+eρ)(1+eₛ)√(1+eᵥ)−ρ pour tout ρ réel, y compris zéro. |
| Corollaire 19.2, correction des deux flux et système perturbé | [Flux normalisés](../DufetelleMath/MathematicalFinance/CIRJointCoefficientCorrection.lean) · [Paramètre normé](../Foundations/Analysis/IncompleteParameterBranch.lean) · [Système](../DufetelleMath/MathematicalFinance/CIRQuadraticPerturbationSystem.lean) · [Prolongement](../DufetelleMath/MathematicalFinance/CIRQuadraticPerturbationBranch.lean) | Pour tout couple scalaire et tout état, la correction analytique des flux de prix et de covariance s’annule à perturbation nulle. La dérivée en prix se répartit entre le multiplicateur conjoint et la source de référence. Dans le système abstrait, le terme m du dénominateur modifie la composante linéaire de marché de −(1+z)m. La branche locale en (état,z,w) est analytique et localement unique, avec les conditions de rayon initiales et un voisinage des paramètres éventuellement réduit. |
| Corollaire 19.2, branches analytiques normalisées | [Sélection positive](../Foundations/Analysis/PositivePairContinuation.lean) · [Unicité](../DufetelleMath/MathematicalFinance/CIRMarkedStateUniqueness.lean) · [Trois flux](../DufetelleMath/MathematicalFinance/CIRTotalSourceCorrection.lean) · [Inverse et moments](../DufetelleMath/MathematicalFinance/CIRPerturbedPhysicalBranch.lean) · [Deux références](../DufetelleMath/MathematicalFinance/CIRPerturbedPhysicalBranches.lean) | L’inverse à deux poids agit avec le signe négatif sur les sources normalisées. La solution analytique et les identités de moments utilisent les mêmes opérateurs. La positivité du dénominateur, du quotient et de sa racine permet de déduire l’unicité locale de l’état sans borne additionnelle sur les profils scalaires concurrents. Le rayon d’état est commun aux intervalles initiaux du régime compensé et, dans le régime stationnaire, jusqu’à une durée strictement positive. Les seuils de variance du §19.1 sont inchangés. Le voisinage des perturbations peut dépendre de l’intervalle. |
| Corollaire 19.2, marché et marges des coefficients | [Boule de coefficients](../DufetelleMath/MathematicalFinance/CIRPerturbedCoefficientBall.lean) · [Reste de Taylor](../Foundations/Analysis/AnalyticRealization.lean) · [Flux et moments](../DufetelleMath/MathematicalFinance/CIRPerturbedSignedWitnesses.lean) · [Deux branches](../DufetelleMath/MathematicalFinance/CIRPerturbedMarketBranches.lean) | Un rayon indépendant de la durée et de l’ordre préserve au moins la moitié de la marge de Feller et une corrélation strictement sous-unitaire. Il contrôle la dérive, la diffusion, la variance et le générateur des puissances inverses. Sur chaque intervalle retenu, une même boule du marché faible et des quatre perturbations porte la solution analytique, les deux profils, les témoins signés et les bornes quadratique et de différence du reste. Le terme de rang un utilise les deux moments de référence. Les corrections utilisent les profils complets. La taille de cette boule commune peut dépendre de l’intervalle. |
| Corollaire 19.2, courants et critère de positivité | [Équation](../DufetelleMath/MathematicalFinance/CIRFrozenExtraCurrent.lean) · [Lecture sur bande](../DufetelleMath/MathematicalFinance/CIRJointCurrentTrace.lean) · [Petitesse](../DufetelleMath/MathematicalFinance/CIRCorrectionProfileSmall.lean) · [Borne](../DufetelleMath/MathematicalFinance/CIRJointCurrentGarding.lean) · [Critère](../DufetelleMath/MathematicalFinance/CIRPerturbedEvolutionCriterion.lean) | L’ajout de la correction au chargement signé retrouve la décomposition de référence. Sur la densité totale, les profils conjoints obéissent à la règle de Leibniz et sont déterminés par deux valeurs tests de la corrélation. Les normes des formes sont contrôlées indépendamment du centre. Sous les bornes indiquées, les deux corrections conjointes préservent la moitié de la marge de Gårding. Avec le courant vertical il en reste un quart. L’identité de partie négative donne un critère de positivité de la trace à chaque date. |
| Corollaire 19.2, positivité et masse des branches perturbées | [Courants conjoints](../DufetelleMath/MathematicalFinance/CIRSmallJointAction.lean) · [Champ vertical](../DufetelleMath/MathematicalFinance/CIRVerticalField.lean) · [Somme](../DufetelleMath/MathematicalFinance/CIRTotalActionField.lean) · [Positivité](../DufetelleMath/MathematicalFinance/CIRSignedPerturbedPositivity.lean) · [Masse](../DufetelleMath/MathematicalFinance/CIRPerturbedMass.lean) · [Deux branches](../DufetelleMath/MathematicalFinance/CIRProbabilityPerturbedBranches.lean) | Les coefficients physiques des trois courants se réalisent sur la même densité totale. La forme complète conserve un huitième de la marge initiale de Gårding. La densité est positive au sens large à toute date aux deux poids et dans chaque bande. Le rayon d’état est commun aux sous-intervalles initiaux, sur tout l’horizon compensé et jusqu’à une durée positive pour la référence stationnaire. Le voisinage des paramètres peut dépendre de l’intervalle. Les seuils de variance du §19.1 restent indépendants de l’ordre. Les traces initiales de la perturbation s’annulent à tout ordre. La loi initiale est le produit de la loi de prix et de la loi gamma. La masse vaut un à chaque date. |
| Corollaire 19.2, projection de la variance perturbée | [Moments](../DufetelleMath/MathematicalFinance/CIRMarkedPhysicalFiber.lean) · [Identité](../DufetelleMath/MathematicalFinance/CIRMarkedPhysicalSlice.lean) · [État](../DufetelleMath/MathematicalFinance/CIRMarkedProjection.lean) · [Branches](../DufetelleMath/MathematicalFinance/CIRProjectedPerturbedBranches.lean) | À toute date, le troisième moment observé intègre la perturbation de variance contre la densité totale. La variance physique, avec le facteur $1+e_v$, est intégrable. Son intégrale contre tout test borélien borné du prix est celle de la cible sous la marginale effective de prix. La même branche donne une courbe continue de probabilités dont tous les moments entiers du facteur sont finis. |
| Corollaire 19.2, coefficients du générateur perturbé | [Mesurabilité](../DufetelleMath/MathematicalFinance/CIRPerturbedDirectionRead.lean) · [Intégrabilité](../DufetelleMath/MathematicalFinance/CIRPerturbedSpaceTimeCoefficients.lean) · [Identités](../DufetelleMath/MathematicalFinance/CIRPerturbedRateIdentity.lean) · [Branches](../DufetelleMath/MathematicalFinance/CIRGeneratorPerturbedBranches.lean) | Pour les deux branches, les deux dérives, les deux variances et la covariance sont intégrables sous la loi physique de chaque date et pour toute mesure de temps finie. Les formules de diffusion concordent jusqu’au bord, y compris si la corrélation de référence s’annule. Les deux volatilités et le déterminant de covariance sont strictement positifs pour $y>0$. |
| Corollaire 19.2, équation faible perturbée | [Adjoint en prix](../DufetelleMath/MathematicalFinance/CIRJointCurrentGenerator.lean) · [Adjoint vertical](../DufetelleMath/MathematicalFinance/CIRVerticalCurrentGenerator.lean) · [Corrections](../DufetelleMath/MathematicalFinance/CIRSpatialCorrectionGenerator.lean) · [Équation](../DufetelleMath/MathematicalFinance/CIRPerturbedGeneratorForward.lean) · [Branches](../DufetelleMath/MathematicalFinance/CIRForwardPerturbedBranches.lean) | Pour les deux références, la courbe de probabilités de la solution analytique satisfait l’équation de Fokker–Planck avec les coefficients physiques perturbés. À toute date, la variation de l’intégrale d’un test lisse à support compact est l’intégrale en temps de son générateur. Le test peut être non nul au bord. L’adjoint vertical utilise la borne sur $y\partial_y e_s$. La projection sur le prix est précisée ci-dessous. |
| §19.2, équation marginale perturbée | [Domination en temps](../DufetelleMath/MathematicalFinance/CIRPerturbedTimeBound.lean) · [Test en prix](../DufetelleMath/MathematicalFinance/CIRPerturbedPriceTest.lean) · [Projection](../DufetelleMath/MathematicalFinance/CIRPerturbedPriceMarginal.lean) · [Branches](../DufetelleMath/MathematicalFinance/CIRMarginalPerturbedBranches.lean) | Pour les deux références, la loi du log-prix extraite de la même solution analytique satisfait à toute date l’équation scalaire de Fokker–Planck avec la variance prescrite $a(1+h)$. La somme des valeurs absolues des coefficients assure la domination dans les deux intégrales. Le passage à la limite admet les multiplicateurs de variance dépendant du prix et du facteur. Le critère variationnel de prix est précisé ci-dessous. |
| §19.2, propagation perturbée et adjoint | [Action linéaire](../Foundations/Analysis/LinearPivotFamily.lean) · [Courants joints](../DufetelleMath/MathematicalFinance/CIRJointCurrentAction.lean) · [Courant vertical](../DufetelleMath/MathematicalFinance/CIRVerticalCurrentAction.lean) · [Adjoint](../DufetelleMath/MathematicalFinance/CIRPerturbedMarkedAdjoint.lean) | Les coefficients mesurables bornés engendrent des actions linéaires sur les chemins d’énergie. Si les corrections analytiques locales consomment moins que la marge de Gårding commune, la propagation admet un adjoint pour des marques boréliennes bornées signées. Au marché, des marques positives préservent la positivité. Les corrections physiques sont précisées ci-dessous. |
| §19.2, courants de prix aux dates sélectionnées | [Champs bornés](../Foundations/Analysis/BoundedMeasurableFields.lean) · [Action verticale](../DufetelleMath/MathematicalFinance/CIRAnalyticVerticalAction.lean) · [Produits](../DufetelleMath/MathematicalFinance/CIRJointIncrementAction.lean) · [Profils physiques](../DufetelleMath/MathematicalFinance/CIRPhysicalJointAction.lean) | Pour tout choix mesurable des dates, les trois champs verticaux proviennent d’une même action analytique. Les quatre coefficients de chaque courant conjoint satisfont la règle de Leibniz dans la variable de prix. Le voisinage qui assure leur petitesse est choisi avant la grille. Les profils scalaires peuvent être non centrés. L’assemblage est détaillé ci-dessous. |
| §19.2, adjoint des prix perturbés | [Évolution](../DufetelleMath/MathematicalFinance/CIRFormEvolution.lean) · [Somme des formes](../DufetelleMath/MathematicalFinance/CIRFourTermAdjoint.lean) · [Adjoint physique](../DufetelleMath/MathematicalFinance/CIRPhysicalPerturbedAdjoint.lean) | Pour des incréments scalaires analytiques dans la tolérance de la référence, les deux corrections conjointes et le courant vertical donnent un adjoint variationnel sur un voisinage commun à toutes les grilles finies de marques boréliennes bornées signées. La décomposition de la covariance vaut aussi lorsque la corrélation de référence s’annule. L’unicité des formes à chaque date assure la composition exacte des propagateurs positifs. Le raccord aux branches est précisé ci-dessous. |
| §19.2, adjoint des deux branches positives | [Observations](../Foundations/Analysis/ObservedAnalyticPair.lean) · [Bornes de référence](../DufetelleMath/MathematicalFinance/CIRReferencePriceBounds.lean) · [Transfert](../DufetelleMath/MathematicalFinance/CIRPricedJetTransfer.lean) · [Deux branches](../DufetelleMath/MathematicalFinance/CIRPricedPerturbedBranches.lean) | L’état positif et l’adjoint variationnel utilisent les deux mêmes fonctions scalaires analytiques. Le rayon d’état commun est fixé avant la durée. Toutes les grilles sont admises sur chaque intervalle initial, jusqu’à T₀ dans le cas compensé et sur la durée locale dans le cas stationnaire. La continuité temporelle ponctuelle suffit et les seuils de variance ne changent pas. Les équations directes associées sont précisées ci-dessous. |
| §19.2, équations directes et adjoint | [Marchés](../DufetelleMath/MathematicalFinance/CIRPricedForwardMarkets.lean) · [Branches](../DufetelleMath/MathematicalFinance/CIRPricedForwardBranches.lean) | Les équations jointes et marginales, la projection marquée et les propagateurs variationnels utilisent le même état de probabilité sur les deux branches. |
| §19.2, évolution signée | [Courants](../DufetelleMath/MathematicalFinance/CIRTimeFormSource.lean) · [Traces](../DufetelleMath/MathematicalFinance/CIRFormStepTrace.lean) · [Masse](../DufetelleMath/MathematicalFinance/CIRPerturbedEquationMass.lean) · [Bilans](../DufetelleMath/MathematicalFinance/CIRPerturbedPivotBalance.lean) · [Profil](../DufetelleMath/MathematicalFinance/CIRPerturbedFormProfile.lean) · [Générateur](../DufetelleMath/MathematicalFinance/CIRPerturbedFormStepsGenerator.lean) · [Évolution](../DufetelleMath/MathematicalFinance/CIRPerturbedPricingEvolution.lean) | Sous l’hypothèse d’identification de la forme à chaque date intérieure, les opérateurs d’intervalle sont uniques, positifs et compatibles par composition. Pour toute donnée signée du pivot, la trace est continue, la masse mobile est conservée et l’identité intégrée du générateur perturbé vaut sur tout sous-intervalle. |
| §19.2, équation à date fixe | [Quatre formes](../DufetelleMath/MathematicalFinance/CIRCurriedFormAt.lean) · [Régularité](../DufetelleMath/MathematicalFinance/CIRPricingDateRegularity.lean) | À date fixée, la somme des quatre formes donne l’équation perturbée sous les identités de rapport et de correction. Les jets du prix de référence fournissent la régularité spatiale de la covariance. |
| §19.2, loi des coordonnées | [Noyaux et générateur](../DufetelleMath/MathematicalFinance/CIRPerturbedCoordinateLaw.lean) · [Moment](../DufetelleMath/MathematicalFinance/CIRPerturbedFactorFourth.lean) | Sous les hypothèses d’évolution et de régularité de la référence, les noyaux donnent une loi sur les coordonnées, avec identité du générateur après restriction à tout cylindre passé fini. Le quatrième moment du facteur est uniformément borné en temps. |
| §19.2, accroissements | [Croissance](../DufetelleMath/MathematicalFinance/CIRPerturbedEnvelopeGrowth.lean) · [Événement initial](../DufetelleMath/MathematicalFinance/CIRPerturbedGeneratorInitialEvent.lean) · [Générateur](../DufetelleMath/MathematicalFinance/CIRPerturbedFourthGeneratorBound.lean) · [Observables](../DufetelleMath/MathematicalFinance/CIRPerturbedFourthObservable.lean) · [Projections](../DufetelleMath/MathematicalFinance/CIRPerturbedFourthProjection.lean) | Pour une covariance de référence et deux champs de prix mesurables bornés, la croissance du générateur est linéaire en valeur absolue du facteur. Le quatrième moment des accroissements de chaque projection linéaire est majoré par une constante fois le carré de la durée. |
| §19.2, trajectoires continues | [Loi continue](../DufetelleMath/MathematicalFinance/CIRPerturbedContinuousPhysicalLaw.lean) | Sous les hypothèses d’évolution et de référence régulière, il existe une probabilité sur les trajectoires continues qui conserve la loi des coordonnées, les transitions et les identités du générateur après tout passé cylindrique fini. |
| §19.2, profil physique | [Identification](../DufetelleMath/MathematicalFinance/CIRTimeFormIdentification.lean) · [Évolution](../DufetelleMath/MathematicalFinance/CIRPhysicalPricingEvolution.lean) | La référence de prix, sa covariance de classe C¹ en prix, les corrections compatibles et l’adjoint des quatre formes donnent le profil physique et l’évolution signée, avec unicité des opérateurs pour ces formes. |
| §19.2, prix sur les trajectoires | [Espérances](../DufetelleMath/MathematicalFinance/CIRPerturbedRealizedPath.lean) · [Adjoint](../DufetelleMath/MathematicalFinance/CIRPerturbedPathPriceAdjoint.lean) · [Famille](../DufetelleMath/MathematicalFinance/CIRPerturbedPathFamily.lean) | Sur un voisinage muni de ces adjoints et de leurs évolutions, avec multiplicateurs mesurables bornés et référence régulière, une même famille de lois continues réalise toutes les grilles. Les espérances des produits finis de marques signées bornées sont analytiques avec adjoint et reste quadratique. |
| §19.2, transfert des prix | [Corrections](../DufetelleMath/MathematicalFinance/CIRPricingPathsOfCorrections.lean) · [Observations](../DufetelleMath/MathematicalFinance/CIRPricingPathTransfer.lean) · [Jets](../DufetelleMath/MathematicalFinance/CIRPathJetTransfer.lean) | Le transfert aux prix sur les trajectoires conserve la réalisation analytique des jets, les deux champs scalaires et les corrections du marché perturbé. Il utilise la référence de prix et les identités de jets de covariance pour toute mesure en temps. |
| §19.2, identification des marginales | [Dérivée](../DufetelleMath/MathematicalFinance/CIRPerturbedDerivativeUnique.lean) · [Trace totale](../DufetelleMath/MathematicalFinance/CIRPerturbedTotalMarginal.lean) | Sous positivité du rapport, l’équation physique détermine la dérivée duale de l’état total. Pour un profil de formes unique et une solution faible de cette équation, les marginales coïncident à chaque date avec la mesure de référence pondérée par la trace totale positive, extrémités comprises. |
| §19.2, prix des deux marchés | [Marchés](../DufetelleMath/MathematicalFinance/CIRPathForwardMarkets.lean) · [Branches](../DufetelleMath/MathematicalFinance/CIRPathForwardBranches.lean) | Les branches gaussienne compensée et stationnaire ponctuelle portent chacune des lois continues qui réalisent les prix analytiques de toutes les grilles finies de marques bornées signées avec les champs du même état forward. |
| §19.2, état signé et marginales | [Poids léger](../DufetelleMath/MathematicalFinance/CIRPerturbedLightTrace.lean) · [État](../DufetelleMath/MathematicalFinance/CIRPerturbedStateTrace.lean) · [État signé](../DufetelleMath/MathematicalFinance/CIRSignedPerturbedTrace.lean) · [Marginales](../DufetelleMath/MathematicalFinance/CIRPerturbedMarketMarginal.lean) | L’état physique signé fournit les témoins de l’équation de trace totale. Pour une référence positive et un profil de corrections réalisant les formes de prix, cette équation identifie les marginales à toutes les dates. |
| §19.2, choix commun de la loi | [Loi](../DufetelleMath/MathematicalFinance/CIRCalibratedPathObservation.lean) · [État analytique](../DufetelleMath/MathematicalFinance/CIRCalibratedJetTransfer.lean) | La réalisation analytique conserve l’état complet et les deux observations. Sur un même voisinage, la loi de trajectoires qui fournit tous les prix a pour marginale à chaque date la mesure de cet état. |
| §19.2, marginales calibrées | [Transfert](../DufetelleMath/MathematicalFinance/CIRCalibratedForwardMarkets.lean) · [Deux branches](../DufetelleMath/MathematicalFinance/CIRCalibratedForwardBranches.lean) | Cette égalité vaut aux deux extrémités et à toute date intermédiaire pour les branches gaussienne compensée et stationnaire ponctuelle. Le rayon des états est commun aux intervalles. Le voisinage des perturbations peut dépendre de l’intervalle. |
| §19.2, barrière uniforme | [Barrière](../Foundations/Analysis/UniformFactorBarrier.lean) · [Boule](../DufetelleMath/MathematicalFinance/CIRPerturbedBarrier.lean) · [Coupure](../DufetelleMath/MathematicalFinance/CIRPerturbedFactorProbe.lean) | La marge de Feller fournit une même suite de tests logarithmiques pour tous les ordres et toutes les directions de la boule. La coupure en prix disparaît grâce à la croissance linéaire en facteur et au support compact des tests. |
| §19.2, non-atteinte de zéro | [Histoires](../DufetelleMath/MathematicalFinance/CIRPerturbedHistoryDrift.lean) · [Positivité](../DufetelleMath/MathematicalFinance/CIRPerturbedFactorPositive.lean) | Les identités sur les histoires finies et la continuité excluent l’atteinte de zéro sur tout l’intervalle pour la loi de prix perturbée. La positivité vaut simultanément à toutes les dates sur un seul événement de probabilité un. |
| §19.2, martingales physiques | [Champ](../DufetelleMath/MathematicalFinance/CIRPerturbedPlanarField.lean) · [Borne](../DufetelleMath/MathematicalFinance/CIRPerturbedPlanarBound.lean) · [Martingales](../DufetelleMath/MathematicalFinance/CIRPerturbedMartingale.lean) · [Loi](../DufetelleMath/MathematicalFinance/CIRPerturbedInteriorLaw.lean) | Le champ borélien utilise les quatre coefficients physiques. Pour chaque test lisse à support compact, le processus compensé est une martingale continue dans la filtration naturelle. Le facteur reste strictement positif sur le même espace de trajectoires. |
| §19.2, prix et facteurs positifs | [Prix](../DufetelleMath/MathematicalFinance/CIRInteriorPathTransfer.lean) · [Jets](../DufetelleMath/MathematicalFinance/CIRInteriorJetTransfer.lean) · [Marchés](../DufetelleMath/MathematicalFinance/CIRInteriorForwardMarkets.lean) · [Deux branches](../DufetelleMath/MathematicalFinance/CIRInteriorForwardBranches.lean) | Les branches gaussienne compensée et stationnaire ponctuelle réalisent ensemble, pour chaque paramètre assez petit, les prix analytiques de marques bornées signées, leur adjoint et reste quadratique, les marginales calibrées et le problème de martingale sur une seule loi par branche et par paramètre. |
| §19.2, profil positif | [Paramètres](../DufetelleMath/MathematicalFinance/CIRPerturbedPositiveParameters.lean) · [Dérivées](../DufetelleMath/MathematicalFinance/CIRPerturbedProfileDerivatives.lean) · [P1 à P4](../DufetelleMath/MathematicalFinance/CIRPerturbedPositiveInput.lean) · [Entrée gamma](../DufetelleMath/MathematicalFinance/CIRPerturbedGammaEntrance.lean) · [Identification](../DufetelleMath/MathematicalFinance/CIRPerturbedPositiveProfile.lean) | La même boule de coefficients vérifie P1 à P4 avec marge de Feller stricte et trace gamma inchangée. Pour P3 la variance est indépendante du prix. Les bornes des dérivées premières en facteur de la variance relative et de la corrélation viennent des hypothèses spatiales du manuscrit. La norme des jets horizontaux ne les impose pas. |
| **Corollaire 19.2** | [Champs physiques](../DufetelleMath/MathematicalFinance/CIRPositiveProfileDirections.lean) · [Deux branches](../DufetelleMath/MathematicalFinance/CIRPositiveFactorMarkets.lean) | Les quatre champs physiques entrent dans les espaces de directions sans augmenter leur borne. Les deux théorèmes finaux réunissent la branche analytique, les marginales calibrées, les lois continues à facteur positif, les martingales physiques, les prix et leur adjoint avec reste quadratique, et le profil positif au même rayon de coefficients. L’unicité locale porte sur l’état de l’équation normalisée. Aucune unicité en loi générale n’est déduite. La durée est locale pour la référence stationnaire, et fixée pour la référence gaussienne compensée. |
| Théorème 19.3, gamma incliné et poids mobile | [Moments et passage entre les moyennes](../DufetelleMath/MathematicalFinance/TiltedGammaMoments.lean) · [Coercivité de centrage](../Foundations/MeasureTheory/CenteredDensityEnergy.lean) · [Énergie mobile du CIR](../DufetelleMath/MathematicalFinance/CIRMovingGammaEnergy.lean) | Lean calcule le rapport quadratique Jα et donne sa borne uniforme sur la plage de tilts. La moyenne reste centrée sous la loi originale, tandis que l’énergie utilise la loi inclinée. La correction entre les deux moyennes devient uniformément petite. Le terme vertical du noyau d’essais est contrôlé par le moment exact ν et une inégalité de Young. La dérivée du poids donne le terme positif L/2. Sous le bilan différentiel, l’intégration conserve la trace et les deux intégrales dissipatives. La [matrice de masse de Galerkin](../Foundations/Analysis/MovingMassGalerkin.lean) est définie positive pour des essais linéairement indépendants. La résolution factorielle du système accepte une source intégrable et restitue la trace initiale. Le bilan fini contient le terme de masse exact L/2. L’énergie de la courbe finie est absolument continue. Sous le budget de Gårding, le bilan presque partout donne l’estimation intégrée de la trace et de la dissipation avec une source intégrable. La [limite faible](../Foundations/Analysis/GalerkinStrongConvergence.lean) préserve chaque équation de test vérifiée aux niveaux assez fins sous un budget hilbertien uniforme. Les spans croissants d’un noyau dense projeté par une section bornée remplissent l’espace centré. Les équations variationnelles continues passent à toute la fermeture de ces spans. Un [relèvement par test gamma compact](../DufetelleMath/MathematicalFinance/CIRCompactMeanLift.lean) a une moyenne exactement un sous la loi originale. Les trois énergies du relèvement tensoriel se séparent en intégrales de prix et de facteur. Les moments de la fonction de facteur et de sa dérivée sont finis aux deux niveaux. Les [essais de Galerkin centrés sous la loi gamma originale](../DufetelleMath/MathematicalFinance/CIRMovingGammaTests.lean) ont les enveloppes du manuscrit aux deux premiers moments et à tout ordre entier. Un résidu intégrable sous les deux poids est nul si sa moyenne originale et ses intégrales contre les indicatrices centrées sont nulles. Le terme principal couplé à corrélation bornée par r conserve la marge 1−r. Le terme de transport affine intégré en prix coûte les deux masses annoncées avec le facteur 1/2. Le [passage au pivot fixe](../DufetelleMath/MathematicalFinance/CIRFixedPivotConjugation.lean) donne exactement le potentiel Ly/2, la correction du courant vertical et le centrage conjugué. Les deux énergies verticales se contrôlent mutuellement sur le noyau. La forme du potentiel est bornée par Hardy et la source à enveloppe polynomiale a un budget quadratique proportionnel à la durée. Le graphe physique fermé est construit au théorème 19.1. Les [spans de Galerkin physiques](../DufetelleMath/MathematicalFinance/CIRCenteredEnergyGraph.lean) sont engendrés par des essais compacts centrés sous la gamma originale et remplissent le noyau fermé de la marginale. Le [potentiel sur le graphe fixe](../DufetelleMath/MathematicalFinance/CIRMovingTailPotential.lean) est exactement la masse de facteur sur la diagonale et a le budget bilinéaire uniforme de Hardy. Une pente dont la moitié couvre le coût de queue ferme l’inégalité de Gårding correspondante. Le [multiplicateur de facteur](../DufetelleMath/MathematicalFinance/CIRFactorMultiplier.lean) satisfait la règle de Leibniz dans le graphe fermé. Le [centrage dans le pivot conjugué](../DufetelleMath/MathematicalFinance/CIRMovingCenteredKernel.lean) s’obtient après multiplication par l’inverse du tilt. La normalisation de la section constante vaut exactement `(rate/(rate+α/2))^ν` et donne une équivalence linéaire bornée des deux noyaux, pour chacun des poids. Sur un intervalle de tilts strictement positifs, le [multiplicateur et sa dérivée verticale](../DufetelleMath/MathematicalFinance/CIRInverseTiltUniformTime.lean) sont lipschitziens en tilt uniformément en facteur. L’[inverse compensé du pivot fixe](../DufetelleMath/MathematicalFinance/CIRMovingTailInverse.lean) donne, à chacun des deux poids, une borne explicite sur le graphe à trace nulle dès que la demi-pente du tilt couvre le coût de queue de la forme. L’[observation marginale conjuguée](../DufetelleMath/MathematicalFinance/CIRMovingMarginalIncrement.lean) est lipschitzienne en tilt jusqu’à zéro, avec un budget proportionnel au second moment gamma et à la norme d’énergie. La [dérivée de la normalisation](../DufetelleMath/MathematicalFinance/CIRMovingSectionNormalizerDerivative.lean) a pour pente logarithmique `−ν/(2rate+α)`, et la règle de chaîne donne sa dérivée temporelle. Restent les budgets uniformes des courants mobiles et le passage à la branche de calibration. Sur le graphe fermé, les [gradients verticaux opposés](../DufetelleMath/MathematicalFinance/CIRMovingVerticalFormDiagonal.lean) soustraient exactement le potentiel quadratique en tilt. Le [score du poids lourd](../DufetelleMath/MathematicalFinance/CIRMovingHeavyVerticalScore.lean) a une borne d’énergie avec fraction arbitraire du gradient et terme d’ordre zéro explicite. Le [tilt inverse](../DufetelleMath/MathematicalFinance/CIRInverseTiltStrongContinuity.lean) agit continûment en norme forte sur tout état d’énergie fixé, y compris au tilt nul. Le [développement quadratique dans le pivot gamma](../DufetelleMath/MathematicalFinance/CIRInverseTiltGammaTaylor.lean) est contrôlé par le quatrième moment du facteur. Pour la [marginale originale](../DufetelleMath/MathematicalFinance/CIRMovingMarginalTaylor.lean), la dérivée à droite au tilt nul vaut exactement l’opposé de la moitié du premier moment. Le reste est quadratique en norme d’opérateur vers le pivot de prix, aux deux poids. La [tangente d’une courbe centrée](../DufetelleMath/MathematicalFinance/CIRMovingKernelTangent.lean) a pour marginale au tilt nul la moitié du premier moment de son état initial. |
| Théorème 19.3, tangente de la marginale mobile | [Profil dérivé](../DufetelleMath/MathematicalFinance/CIRInverseTiltGammaDerivativeAt.lean) · [Dérivée du centrage](../DufetelleMath/MathematicalFinance/CIRMovingMarginalDerivativeAt.lean) | À tout tilt non négatif, le reste quadratique du profil inverse est borné dans le pivot gamma original. La dérivée s’applique en norme d’opérateur aux deux poids. Le long d’une courbe différentiable dans le noyau mobile, la marginale de la tangente est déterminée par le premier moment incliné et la vitesse du tilt. La [normalisation gamma](../DufetelleMath/MathematicalFinance/CIRNormalizedMovingMarginalDerivative.lean) ajoute la pente logarithmique exacte. Le [retour au poids fixe](../DufetelleMath/MathematicalFinance/CIRInverseTiltEnergyOperatorNorm.lean) est lipschitzien en norme d’opérateur sur les intervalles compacts de tilts positifs. |
| Théorème 19.3, carré principal mobile | [Gradient fermé](../DufetelleMath/MathematicalFinance/CIRMovingHorizontalGradient.lean) · [Moment de la section](../DufetelleMath/MathematicalFinance/CIRMovingRankPair.lean) · [Marge uniforme](../DufetelleMath/MathematicalFinance/CIRMovingHorizontalCoercivity.lean) · [Surface variable](../DufetelleMath/MathematicalFinance/CIRMovingPrincipalSurface.lean) | Aux deux poids, le centrage par la loi gamma initiale annule le moment inverse du gradient après retrait du demi-poids exponentiel. Pour tout centre entier, la norme du gradient est contrôlée par celle du résidu après soustraction d’une section en racine du facteur. La constante est uniforme sur la bande des inclinaisons. Le carré corrélé de ce résidu conserve une marge pour une surface elliptique variable. |
| §19.3, flux de rang un | [Profils](../DufetelleMath/MathematicalFinance/CIRMovingRankProfile.lean) · [Section](../DufetelleMath/MathematicalFinance/CIRMovingRankSection.lean) · [Observation](../DufetelleMath/MathematicalFinance/CIRMovingRankObservation.lean) · [Flux](../DufetelleMath/MathematicalFinance/CIRMovingRankFlux.lean) · [Annulation](../DufetelleMath/MathematicalFinance/CIRMovingRankTest.lean) · [Covariance](../DufetelleMath/MathematicalFinance/CIRMovingCovarianceMoment.lean) | La section et la moyenne portent des demi-exponentielles de signes opposés. La norme de la correction du flux de rang un est au plus proportionnelle à l’inclinaison, uniformément en centre. Le terme croisé ne coûte que le produit des normes de masse et de gradient en prix, même lorsque la marginale stationnaire du champ conjugué est non nulle. |
| §19.3, énergie principale aux deux poids | [Décomposition](../DufetelleMath/MathematicalFinance/CIRMovingPrincipalSplit.lean) · [Borne](../DufetelleMath/MathematicalFinance/CIRMovingPrincipalBound.lean) · [Rayon](../DufetelleMath/MathematicalFinance/CIRMovingPrincipalMargin.lean) · [Surface](../DufetelleMath/MathematicalFinance/CIRMovingSurfaceAt.lean) · [Forme](../DufetelleMath/MathematicalFinance/CIRMovingPrincipalForm.lean) · [Queue](../DufetelleMath/MathematicalFinance/CIRMovingPrincipalTail.lean) · [Deux niveaux](../DufetelleMath/MathematicalFinance/CIRMovingPrincipalBase.lean) · [Compensation](../DufetelleMath/MathematicalFinance/CIRMovingPrincipalEnergy.lean) | Une bande explicite d’inclinaisons de largeur strictement positive conserve la coercivité de la partie principale, sans petitesse de la surface. Les deux formes bilinéaires continues incluent les décalages verticaux opposés. Un même potentiel temporel absorbe leur coût de queue sur un intervalle initial de durée explicite, uniforme en centre et en poids. Le niveau léger impose le centrage par la loi gamma initiale. La forme locale lourde laisse le terme de rang un issu du premier niveau au second membre. |
| §19.3, terme de rang un en valeur | [Profil inverse](../DufetelleMath/MathematicalFinance/CIRMovingInverseRankProfile.lean) · [Relèvement](../DufetelleMath/MathematicalFinance/CIRMovingInverseRankSection.lean) · [Moment](../DufetelleMath/MathematicalFinance/CIRMovingStateMoment.lean) · [Coefficients](../DufetelleMath/MathematicalFinance/CIRMovingDriftAt.lean) · [Rang un](../DufetelleMath/MathematicalFinance/CIRMovingStateRank.lean) | Le terme de rang un en valeur passe du poids source à chacun des deux poids par observation de la marginale et relèvement sur deux profils. La borne reste uniforme en centre et en inclinaison, sous la seule condition de forme gamma strictement supérieure à un. |
| §19.3, durée commune aux deux formes corrigées | [Transport](../DufetelleMath/MathematicalFinance/CIRMovingAffineDrift.lean) · [Corrections](../DufetelleMath/MathematicalFinance/CIRMovingTestCorrections.lean) · [Courant](../DufetelleMath/MathematicalFinance/CIRMovingHorizontalCurrent.lean) · [Forme](../DufetelleMath/MathematicalFinance/CIRMovingCorrectedForm.lean) · [Bornes](../DufetelleMath/MathematicalFinance/CIRMovingCorrectionBounds.lean) · [Énergie](../DufetelleMath/MathematicalFinance/CIRMovingCorrectedEnergy.lean) · [Durée](../DufetelleMath/MathematicalFinance/CIRMovingTimeWindow.lean) | Les formes corrigées incluent le transport affine et les deux corrections de poids sur les courants complets, sous les bornes indiquées sur la surface, la corrélation, les coefficients de transport et le score en prix. Une même vitesse absorbe les coûts de queue et conserve la moitié de la marge principale pendant une durée explicite strictement positive, commune aux deux poids et à tous les centres. |
| §19.3, résolution par prolongement | [Action mesurable](../Foundations/Analysis/LpOrbitFamily.lean) · [Énergie](../Foundations/Analysis/TimeSpatialGarding.lean) · [Segment](../Foundations/Analysis/TimeSpatialContinuation.lean) · [Forme figée](../Foundations/Analysis/FrozenGarding.lean) · [Inverse](../Foundations/Analysis/OrbitGardingInverse.lean) · [Restriction](../Foundations/Analysis/OrbitEvolutionRestriction.lean) | Une borne commune et la mesurabilité forte après application à chaque vecteur suffisent pour la résolution dans le graphe à trace nulle. Le prolongement depuis la forme figée conserve la borne sur tout intervalle initial. |
| §19.3, inverse local lourd | [Norme](../DufetelleMath/MathematicalFinance/CIRMovingFormNorm.lean) · [Multiplicateurs](../DufetelleMath/MathematicalFinance/CIRMovingPricePath.lean) · [Transport](../DufetelleMath/MathematicalFinance/CIRMovingCurrentPath.lean) · [Courants](../DufetelleMath/MathematicalFinance/CIRMovingHeavyPath.lean) · [Forme compensée](../DufetelleMath/MathematicalFinance/CIRMovingHeavyCombined.lean) · [Résolution](../DufetelleMath/MathematicalFinance/CIRMovingHeavyInverse.lean) · [Causalité](../DufetelleMath/MathematicalFinance/CIRMovingHeavyCausal.lean) | L’équation locale lourde conjuguée, potentiel temporel inclus, possède un inverse linéaire continu pour les seconds membres du dual de carré intégrable. La continuité temporelle de la corrélation à prix fixé suffit. La norme des deux coordonnées restreintes est contrôlée par celle de la source restreinte avec une constante commune aux centres et aux durées, ce qui donne la causalité. |
| §19.3, prolongement depuis le noyau | [Pénalité](../Foundations/Analysis/KernelPenalty.lean) · [Norme](../Foundations/Analysis/KernelPenaltyNorm.lean) · [Section](../Foundations/Analysis/SubmodulePenalty.lean) · [Observation](../DufetelleMath/MathematicalFinance/CIRMovingObservationNorm.lean) | Une pénalité explicite sur l’observation prolonge au graphe entier une inégalité de Gårding donnée sur le noyau. La section peut être non orthogonale. L’opérateur ajouté s’annule sur les états centrés. |
| §19.3, équation légère auxiliaire | [Profils](../DufetelleMath/MathematicalFinance/CIRMovingRankPath.lean) · [Rang un](../DufetelleMath/MathematicalFinance/CIRMovingFeedbackPath.lean) · [Énergie](../DufetelleMath/MathematicalFinance/CIRMovingLightPenalty.lean) · [Courants](../DufetelleMath/MathematicalFinance/CIRMovingLightPath.lean) · [Forme prolongée](../DufetelleMath/MathematicalFinance/CIRMovingLightCombined.lean) · [Inverse auxiliaire](../DufetelleMath/MathematicalFinance/CIRMovingExtendedInverse.lean) | La forme légère pénalisée possède un inverse linéaire continu au poids mobile. Sa borne est uniforme pour les centres et intervalles admissibles. Les deux courants de rang un sont continus sur chaque vecteur fixé, y compris entre poids distincts. |
| §19.3, retour au courant physique | [Coordonnées](../DufetelleMath/MathematicalFinance/CIRMovingTiltCoordinates.lean) · [Moments](../DufetelleMath/MathematicalFinance/CIRMovingTiltMoments.lean) · [Rang un](../DufetelleMath/MathematicalFinance/CIRMovingTiltRanks.lean) · [Courant](../DufetelleMath/MathematicalFinance/CIRMovingTiltCurrent.lean) · [Moyenne](../DufetelleMath/MathematicalFinance/CIRMovingTiltMean.lean) | Le retour au poids physique identifie le courant horizontal léger complet, y compris les deux corrections de rang un. Sa moyenne gamma normalisée est nulle sans condition de centrage de l’état. |
| §19.3, tests constants mobiles | [Orthogonalité](../DufetelleMath/MathematicalFinance/CIRMovingMeanTest.lean) · [Annulation](../DufetelleMath/MathematicalFinance/CIRMovingConstantTest.lean) · [Dualité](../DufetelleMath/MathematicalFinance/CIRMovingObservationPair.lean) · [Pénalité](../DufetelleMath/MathematicalFinance/CIRMovingPenaltyTest.lean) | La forme spatiale corrigée s’annule sur les tests constants en variance après transformation. Dans la forme prolongée subsistent le potentiel temporel et un amortissement marginal explicite de signe positif ou nul. |
| §19.3, propagation du noyau | [Primitive](../Foundations/Analysis/DampedPrimitive.lean) · [Bilan](../Foundations/Analysis/DampedObservation.lean) · [Amortissement](../Foundations/Analysis/CompactDamping.lean) · [Noyau](../Foundations/Analysis/MovingKernelEvolution.lean) · [Sous-espace](../Foundations/Analysis/MovingSubmoduleKernel.lean) | La dérivée scalaire du test mobile compense le potentiel temporel. Un bilan sur la trace et une identité d’énergie sur la primitive de la moyenne prouvent la conservation du centrage sous la loi gamma initiale. |
| §19.3, centrage dans le poids mobile | [Intégrale](../Foundations/Analysis/TiltIntegralDerivative.lean) · [Dérivée](../DufetelleMath/MathematicalFinance/CIRMovingTestDerivative.lean) · [Tests](../DufetelleMath/MathematicalFinance/CIRMovingTestPath.lean) · [Centrage](../DufetelleMath/MathematicalFinance/CIRMovingCenterPropagation.lean) | La conservation porte sur la moyenne d’origine. La mesure inclinée intervient dans les normes. |
| §19.3, inverse léger centré | [Retrait](../Foundations/Analysis/KernelSolution.lean) · [Causalité](../DufetelleMath/MathematicalFinance/CIRMovingExtendedCausal.lean) · [Équation](../DufetelleMath/MathematicalFinance/CIRMovingLightSolution.lean) · [Inverse](../DufetelleMath/MathematicalFinance/CIRMovingLightInverse.lean) | Au poids léger et à l’ordre zéro, les sources centrées admettent une solution centrée unique de l’équation sans pénalité. Le prolongement linéaire continu est causal, avec une borne uniforme sur les sous-intervalles initiaux et les centres. |
| §19.3, forçage du poids lourd | [Équation](../Foundations/Analysis/ForcedOrbitEquation.lean) · [Résolution](../Foundations/Analysis/ForcedOrbitInverse.lean) · [Transfert](../DufetelleMath/MathematicalFinance/CIRMovingRankTransfer.lean) · [Source](../DufetelleMath/MathematicalFinance/CIRMovingRankLoad.lean) · [Inverse lourd](../DufetelleMath/MathematicalFinance/CIRMovingHeavyForced.lean) | Les moments du champ léger et de sa dérivée en prix fournissent le forçage de rang un au poids lourd. L’inverse lourd obtenu est unique, linéaire et causal, avec une borne uniforme sur les sous-intervalles initiaux. |
| §19.3, unicité locale au poids léger | [Unicité](../Foundations/Analysis/OrbitUniqueness.lean) · [Forme locale](../DufetelleMath/MathematicalFinance/CIRMovingLocalForm.lean) · [Partie principale](../DufetelleMath/MathematicalFinance/CIRMovingLocalPrincipal.lean) · [Énergie](../DufetelleMath/MathematicalFinance/CIRMovingLocalEnergy.lean) · [Comparaison](../DufetelleMath/MathematicalFinance/CIRMovingLightLocal.lean) | La forme légère locale sans rétroaction garde la même fenêtre temporelle. Pour les moments prescrits par la solution légère, celle-ci est l’unique solution locale même parmi les champs de comparaison non centrés. |
| §19.3, transport entre poids | [Tests denses](../Foundations/Analysis/ForcedOrbitRestriction.lean) · [Division](../DufetelleMath/MathematicalFinance/CIRMovingDividedTest.lean) · [Gradients](../DufetelleMath/MathematicalFinance/CIRMovingDividedGradient.lean) · [Courants](../DufetelleMath/MathematicalFinance/CIRMovingCurrentRestriction.lean) · [Rang un](../DufetelleMath/MathematicalFinance/CIRMovingRankRestriction.lean) · [Formes](../DufetelleMath/MathematicalFinance/CIRMovingFormRestriction.lean) | La division du test par 1 + y annule la correction verticale du poids lourd. Les formes locales, le potentiel et les deux termes de rang un se transportent sur les tests intérieurs. Une famille dense reconstruit la dérivée temporelle dans le dual léger. |
| §19.3, inverse centré à deux poids | [Composition](../Foundations/Analysis/TriangularOrbitInverse.lean) · [Bornes](../DufetelleMath/MathematicalFinance/CIRMovingLightLocalBounds.lean) · [Restriction](../DufetelleMath/MathematicalFinance/CIRMovingWeightRestriction.lean) · [Accord](../DufetelleMath/MathematicalFinance/CIRMovingWeightAgreement.lean) · [Inverse](../DufetelleMath/MathematicalFinance/CIRMovingTwoWeightInverse.lean) | Les états et les deux dérivées faibles coïncident après restriction. À l’ordre zéro dans une bande, un seul opérateur linéaire continu et causal résout les deux équations pour des sources compatibles dont la composante légère est centrée. Les bornes sont uniformes sur les intervalles initiaux et les centres. |
| §19.3, tests et moments entre centres | [Tests](../DufetelleMath/MathematicalFinance/CIRMovingCenterTest.lean) · [Gradients](../DufetelleMath/MathematicalFinance/CIRMovingCenterGradient.lean) · [Courants](../DufetelleMath/MathematicalFinance/CIRMovingCenterCurrent.lean) · [Centrage](../DufetelleMath/MathematicalFinance/CIRMovingCenterState.lean) · [Moments](../DufetelleMath/MathematicalFinance/CIRMovingCenterMoments.lean) · [Rang un](../DufetelleMath/MathematicalFinance/CIRMovingCenterRank.lean) | Le rapport des densités de prix transporte les tests et sa dérivée compense exactement la différence des scores. Le centrage, les deux moments sous la loi gamma initiale et le potentiel temporel sont préservés. |
| §19.3, accord entre centres à l’ordre zéro | [Formes](../DufetelleMath/MathematicalFinance/CIRMovingCenterForms.lean) · [Poids léger](../DufetelleMath/MathematicalFinance/CIRMovingCenterLight.lean) · [Poids lourd](../DufetelleMath/MathematicalFinance/CIRMovingCenterHeavy.lean) · [Unicité](../DufetelleMath/MathematicalFinance/CIRMovingCenterAgreement.lean) | Si les sources se correspondent par dualité dans chaque poids, les solutions légères centrées et les solutions lourdes associées se correspondent entre centres dans les graphes à trace nulle, dérivées temporelles faibles comprises. |
| §19.3, graphe de la marginale | [Tests mobiles](../Foundations/Analysis/MovingTestGraph.lean) · [Observation](../Foundations/Analysis/MovingObservationGraph.lean) · [Sous-espace](../Foundations/Analysis/MovingSubmoduleGraph.lean) · [Unicité](../Foundations/Analysis/DampedGraphUniqueness.lean) · [Graphe](../DufetelleMath/MathematicalFinance/CIRMovingMarginalGraph.lean) · [Marginale prescrite](../DufetelleMath/MathematicalFinance/CIRMovingPrescribedMarginal.lean) | Les tests mobiles donnent un opérateur linéaire continu du graphe léger vers le graphe scalaire de la marginale sous la loi gamma initiale. La dérivée faible comporte le terme de compensation temporelle. L’équation amortie identifie toute marginale prescrite satisfaisant cette ligne. |
| §19.3, forme scalaire | [Correction](../DufetelleMath/MathematicalFinance/CIRMovingPhysicalRank.lean) · [Charge](../DufetelleMath/MathematicalFinance/CIRMovingPhysicalRankLoad.lean) · [Entrée](../DufetelleMath/MathematicalFinance/CIRMovingPhysicalRankInput.lean) · [Sortie](../DufetelleMath/MathematicalFinance/CIRMovingPhysicalRankOutput.lean) · [Courant](../DufetelleMath/MathematicalFinance/CIRMovingScalarCurrent.lean) · [Forme](../DufetelleMath/MathematicalFinance/CIRMovingScalarRow.lean) | La correction de rang un agit sur le champ physique après retrait du poids mobile. Sur les tests constants transformés, sa contribution pour la marginale est exactement la forme scalaire en prix du §19.1 avec réaction nulle. |
| §19.3, résolution scalaire | [Chemins](../Foundations/Analysis/CompactPathInverse.lean) · [Formes](../Foundations/Analysis/BoundedCompactPath.lean) · [Projection](../Foundations/Analysis/ProjectedOrbitInverse.lean) · [Tests](../Foundations/Analysis/ProjectedTestMaps.lean) · [Bilan](../Foundations/Analysis/ProjectedBalance.lean) · [Classes](../DufetelleMath/MathematicalFinance/CIRMovingPriceClasses.lean) · [Inverse](../DufetelleMath/MathematicalFinance/CIRMovingScalarInverse.lean) | La marginale scalaire de réaction nulle admet un inverse borné sur chaque intervalle initial. Les classes de prix se construisent à partir des chemins continus de variance et de dérive à valeurs dans les fonctions continues bornées. |
| §19.3, source légère générale | [Observation](../DufetelleMath/MathematicalFinance/CIRMovingSourceProjection.lean) · [Charge](../DufetelleMath/MathematicalFinance/CIRMovingMarginalSource.lean) · [Équation](../DufetelleMath/MathematicalFinance/CIRMovingFullLightEquation.lean) · [Correction](../DufetelleMath/MathematicalFinance/CIRMovingProjectedSource.lean) · [Ligne](../DufetelleMath/MathematicalFinance/CIRMovingProjectedRow.lean) · [Forçage](../DufetelleMath/MathematicalFinance/CIRMovingMarginalForced.lean) · [Équivalence](../DufetelleMath/MathematicalFinance/CIRMovingProjectedEquivalence.lean) · [Inverse léger](../DufetelleMath/MathematicalFinance/CIRMovingFullLightInverse.lean) | Au poids léger et à l’ordre zéro, toute source duale admet une unique solution dans le graphe conjugué à trace nulle. Le retour de rang un porte sur le champ physique privé de sa marginale gamma initiale. La carte est linéaire continue et causale, avec borne uniforme en centre et sur les intervalles initiaux. |
| §19.3, résolution à deux poids | [Continuité](../Foundations/Analysis/ContinuousOrbitAction.lean) · [Équivalence](../Foundations/Analysis/DiagonalOrbitEquivalence.lean) · [Tests divisés](../DufetelleMath/MathematicalFinance/CIRMovingPhysicalRestriction.lean) · [Rang un](../DufetelleMath/MathematicalFinance/CIRMovingFullRank.lean) · [Poids lourd](../DufetelleMath/MathematicalFinance/CIRMovingFullHeavyForced.lean) · [Restriction](../DufetelleMath/MathematicalFinance/CIRMovingFullWeightRestriction.lean) · [Accord](../DufetelleMath/MathematicalFinance/CIRMovingFullWeightAgreement.lean) · [Inverse](../DufetelleMath/MathematicalFinance/CIRMovingFullTwoWeightInverse.lean) | Pour toute paire de sources duales compatibles sur les tests intérieurs, l’inverse à deux poids est linéaire continu et causal à l’ordre zéro. Les champs et leurs deux dérivées spatiales faibles coïncident après restriction. Les estimations sur les sous-intervalles initiaux sont uniformes en centre. |
| §19.3, résolution sur toutes les bandes | [Moments](../DufetelleMath/MathematicalFinance/CIRMovingFullCenterRank.lean) · [Formes](../DufetelleMath/MathematicalFinance/CIRMovingFullCenterForms.lean) · [Léger](../DufetelleMath/MathematicalFinance/CIRMovingFullCenterLight.lean) · [Lourd](../DufetelleMath/MathematicalFinance/CIRMovingFullCenterHeavy.lean) · [Centres](../DufetelleMath/MathematicalFinance/CIRMovingFullCenterAgreement.lean) · [Diagonale](../DufetelleMath/MathematicalFinance/CIRMovingLightDiagonal.lean) · [Résolution](../DufetelleMath/MathematicalFinance/CIRMovingFullResolution.lean) | Le changement de centre transporte les deux graphes à trace nulle, dérivées temporelles comprises. La variance et la dérive de prix continues en temps à valeurs dans les fonctions continues bornées fournissent les représentants scalaires. La diagonale légère définit une équivalence linéaire continue. |
| §19.3, flux physiques | [Normes](../Foundations/Analysis/OrbitControl.lean) · [Paire](../DufetelleMath/MathematicalFinance/CIRPairedOrbitResolution.lean) · [Solution](../DufetelleMath/MathematicalFinance/CIRPairedOrbitSolution.lean) · [Restriction](../DufetelleMath/MathematicalFinance/CIRPairedOrbitRestriction.lean) · [Causalité](../DufetelleMath/MathematicalFinance/CIRPairedOrbitCausal.lean) · [Charge](../DufetelleMath/MathematicalFinance/CIRMovingFluxLoad.lean) · [Tests](../DufetelleMath/MathematicalFinance/CIRMovingFluxTests.lean) · [Chemins](../DufetelleMath/MathematicalFinance/CIRMovingFluxPath.lean) · [Compatibilité](../DufetelleMath/MathematicalFinance/CIRMovingFluxCompatibility.lean) | Les deux courants normalisés définissent une charge continue sur chaque graphe avec correction verticale due au poids mobile. Les tests divisés et les changements de centre respectent cette charge. |
| §19.3, famille des équations physiques | [Accord](../DufetelleMath/MathematicalFinance/CIRMovingPairedAgreement.lean) · [Résolution](../DufetelleMath/MathematicalFinance/CIRMovingJetResolution.lean) · [Identification](../DufetelleMath/MathematicalFinance/CIRMovingJetSolution.lean) · [Transport](../DufetelleMath/MathematicalFinance/CIRMovingJetTransport.lean) · [Centres](../DufetelleMath/MathematicalFinance/CIRMovingJetCenters.lean) · [Passé](../DufetelleMath/MathematicalFinance/CIRMovingJetCausal.lean) · [Famille](../DufetelleMath/MathematicalFinance/CIRMovingJetFamily.lean) · [Assemblage](../DufetelleMath/MathematicalFinance/CIRMovingJetBase.lean) | Une famille d’équations réalise les deux diagonales et les charges physiques à toutes les dates et sur toutes les bandes. Les inverses diagonaux sont uniformément bornés. Toute résolution respecte les centres et les restrictions aux intervalles initiaux. |
| §19.3, translations en prix | [Coefficients](../DufetelleMath/MathematicalFinance/CIRMovingShiftCoefficients.lean) · [Tests](../DufetelleMath/MathematicalFinance/CIRMovingShiftTest.lean) · [États](../DufetelleMath/MathematicalFinance/CIRMovingShiftState.lean) · [Flux](../DufetelleMath/MathematicalFinance/CIRMovingShiftLoad.lean) · [Forme locale](../DufetelleMath/MathematicalFinance/CIRMovingShiftLocal.lean) · [Moments](../DufetelleMath/MathematicalFinance/CIRMovingShiftMoments.lean) · [Rang un](../DufetelleMath/MathematicalFinance/CIRMovingShiftRank.lean) | La translation en prix transporte les deux charges de flux, avec correction du score de la bande dans le test. Elle commute avec les observations sous la loi gamma initiale et transporte le terme de rang un vers les deux poids. |
| §19.3, équations translatées | [Diagonale](../DufetelleMath/MathematicalFinance/CIRMovingShiftDiagonal.lean) · [Couplage](../DufetelleMath/MathematicalFinance/CIRMovingShiftFeedback.lean) · [Graphes](../DufetelleMath/MathematicalFinance/CIRPairedOrbitShift.lean) · [Chemins](../DufetelleMath/MathematicalFinance/CIRMovingShiftPaths.lean) · [Équations](../DufetelleMath/MathematicalFinance/CIRMovingShiftEquation.lean) | Les graphes translatés satisfont les deux équations avec les courants et les coefficients translatés. La vitesse, le poids mobile et la durée restent ceux du problème initial. |
| §19.3, estimation conditionnelle des dérivées | [Familles](../Foundations/Analysis/UniformRealJets.lean) · [Produit](../Foundations/Analysis/UniformRealJetProduct.lean) · [Évolution](../Foundations/Analysis/UniformRealJetSolution.lean) · [Chemins](../DufetelleMath/MathematicalFinance/CIRPairedGraphPaths.lean) · [Couplage](../DufetelleMath/MathematicalFinance/CIRPairedGraphJetSolution.lean) · [Données](../DufetelleMath/MathematicalFinance/CIRPairedGraphJetEstimates.lean) | La récurrence des dérivées des solutions utilise seulement la variation de chaque diagonale et la borne de son inverse en zéro. Sous les bornes sur les chemins des opérateurs, une constante commune contrôle les solutions aux ordres n+1 au poids léger et n au poids lourd. |
| §19.3, réduction aux cinq opérateurs | [Transfert](../DufetelleMath/MathematicalFinance/CIRPhysicalJetOfGraphPaths.lean) · [Dual](../DufetelleMath/MathematicalFinance/CIRPriceShiftDualZero.lean) · [Origine](../DufetelleMath/MathematicalFinance/CIRMovingShiftOrigin.lean) · [Diagonales](../DufetelleMath/MathematicalFinance/CIRPairedOrbitOrigin.lean) · [Évaluation](../DufetelleMath/MathematicalFinance/CIRPairedGraphPathEvaluation.lean) · [Transport](../DufetelleMath/MathematicalFinance/CIRPairedOrbitTranslation.lean) · [Translation](../DufetelleMath/MathematicalFinance/CIRMovingGraphTranslation.lean) · [Opérateurs](../DufetelleMath/MathematicalFinance/CIRPhysicalOperatorJets.lean) · [Système](../DufetelleMath/MathematicalFinance/CIRMovingJetSystem.lean) | Cette estimation se transfère aux graphes physiques sur toutes les bandes et tous les intervalles initiaux dès que les cinq chemins réalisent les formes translatées et ont les bornes demandées. |
| §19.3, actions sur les graphes | [Paramètre](../Foundations/Analysis/LpOrbitParameter.lean) · [Actions](../Foundations/Analysis/TimeOperatorJets.lean) · [Différences](../Foundations/Analysis/TimeOperatorJetAlgebra.lean) · [Graphes](../Foundations/Analysis/TimeGraphOperatorJets.lean) · [Assemblage](../DufetelleMath/MathematicalFinance/CIRPairedTimeOperatorJets.lean) | Les actions dans les espaces de Bochner donnent les cinq chemins sur les graphes à trace nulle. Pour chaque diagonale, il suffit de borner sa différence avec la valeur à déplacement nul. |
| §19.3, multiplicateurs de prix | [Multiplication](../DufetelleMath/MathematicalFinance/CIRMovingPriceAction.lean) · [Transfert](../DufetelleMath/MathematicalFinance/CIRMovingPriceJets.lean) · [Translation](../DufetelleMath/MathematicalFinance/CIRBoundedSurfaceShift.lean) · [Dérivées](../DufetelleMath/MathematicalFinance/CIRBoundedSurfaceJets.lean) · [Régularité](../DufetelleMath/MathematicalFinance/CIRBoundedSurfaceRegularity.lean) · [Bornes](../DufetelleMath/MathematicalFinance/CIRMovingMultiplierEstimates.lean) · [Score](../DufetelleMath/MathematicalFinance/CIRMovingScoreEstimates.lean) | Les translations des multiplicateurs de prix et la correction du score de bande ont des bornes de dérivées communes. Une dérivée spatiale bornée de plus et la continuité temporelle à chaque prix suffisent pour ce transfert. |
| §19.3, dérivées des charges et formes locales | [Coefficients](../DufetelleMath/MathematicalFinance/CIRMovingJetData.lean) · [Test horizontal](../DufetelleMath/MathematicalFinance/CIRMovingHorizontalJets.lean) · [Test vertical](../DufetelleMath/MathematicalFinance/CIRMovingVerticalJets.lean) · [Flux](../DufetelleMath/MathematicalFinance/CIRMovingFluxJets.lean) · [Transport](../DufetelleMath/MathematicalFinance/CIRMovingAffineJets.lean) · [Courant](../DufetelleMath/MathematicalFinance/CIRMovingCurrentJets.lean) · [Différence](../DufetelleMath/MathematicalFinance/CIRMovingLocalOperatorJets.lean) | Les bornes spatiales des coefficients et du score donnent des estimations uniformes pour les charges de flux et les variations des formes locales aux deux poids. La partie verticale fixe et le potentiel disparaissent par différence. |
| §19.3, dérivées du terme de rang un | [Sections](../DufetelleMath/MathematicalFinance/CIRMovingLiftJets.lean) · [Relèvement](../DufetelleMath/MathematicalFinance/CIRMovingStateLiftJets.lean) · [Charge](../DufetelleMath/MathematicalFinance/CIRMovingPhysicalRankJets.lean) · [Projection](../DufetelleMath/MathematicalFinance/CIRMovingDeviationJets.lean) · [Couplage](../DufetelleMath/MathematicalFinance/CIRMovingFeedbackJets.lean) | Les deux moments gamma, les sections inclinées et la projection physique donnent les estimations de la charge de rang un vers chaque poids et de la variation de la diagonale légère. La condition de forme reste ν > 1. |
| §19.3, dérivées sur les intervalles initiaux | [Inclinaison](../DufetelleMath/MathematicalFinance/CIRMovingInitialTiltJets.lean) · [Flux](../DufetelleMath/MathematicalFinance/CIRMovingInitialFluxJets.lean) · [Formes](../DufetelleMath/MathematicalFinance/CIRMovingInitialFormJets.lean) · [Opérateurs temporels](../DufetelleMath/MathematicalFinance/CIRMovingInitialTimeJets.lean) | Les cinq familles d’opérateurs temporels ont les dérivées requises sur toutes les bandes et tous les intervalles initiaux, avec le même poids mobile. |
| §19.3, inverse physique à deux poids | [Diagonales](../DufetelleMath/MathematicalFinance/CIRMovingInitialDiagonals.lean) · [Équations](../DufetelleMath/MathematicalFinance/CIRMovingInitialEquations.lean) · [Translations](../DufetelleMath/MathematicalFinance/CIRMovingOperatorJets.lean) · [Inverse physique](../DufetelleMath/MathematicalFinance/CIRMovingHigherPhysicalInverse.lean) | Sous les bornes spatiales des sept coefficients jusqu’à l’ordre n+1 avec dernière dérivée lipschitzienne et sous les conditions de compatibilité des chemins, la résolution de base donne l’inverse physique sur les flux faibles à l’ordre n. La causalité, les accords et les bornes uniformes passent à cet ordre sans relever le seuil ν > 1. |
| §19.3, régularité de la surface | [Représentants](../Foundations/Analysis/WeakMarketJetBounds.lean) · [Dérivées](../DufetelleMath/MathematicalFinance/CIRMovingScalarRegularity.lean) · [Bornes](../DufetelleMath/MathematicalFinance/CIRMovingScalarBounds.lean) · [Algèbre](../DufetelleMath/MathematicalFinance/CIRMovingScalarAlgebra.lean) · [Racine inverse](../DufetelleMath/MathematicalFinance/CIRMovingScalarRoot.lean) · [Racine](../DufetelleMath/MathematicalFinance/CIRMovingScalarSquareRoot.lean) · [Coefficients](../DufetelleMath/MathematicalFinance/CIRMovingScalarCoefficients.lean) · [Marché faible](../DufetelleMath/MathematicalFinance/CIRMovingWeakMarketJets.lean) · [Régularité](../DufetelleMath/MathematicalFinance/CIRMovingScalarSmoothness.lean) | Le représentant continu de chaque coordonnée sous le dernier ordre faible est lipschitzien en prix. Les bornes de la racine carrée et des produits utilisent la minoration de la variance. |
| §19.3, inverse au marché de référence | [Dérive](../DufetelleMath/MathematicalFinance/CIRMovingMarketCoefficients.lean) · [Estimations](../DufetelleMath/MathematicalFinance/CIRMovingMarketEstimates.lean) · [Durée](../DufetelleMath/MathematicalFinance/CIRMovingMarketData.lean) · [Chemins](../DufetelleMath/MathematicalFinance/CIRMovingMarketPaths.lean) · [Continuité](../DufetelleMath/MathematicalFinance/CIRMovingMarketContinuity.lean) · [Restriction](../DufetelleMath/MathematicalFinance/CIRMovingMarketInterval.lean) · [Intervalle positif](../DufetelleMath/MathematicalFinance/CIRMovingMarketDuration.lean) · [Inverse au marché](../DufetelleMath/MathematicalFinance/CIRMovingWeakMarketInverse.lean) | Avec s = n+1, la surface dans Cₜ Wₓ^{s+3,∞} et la corrélation à dérivées bornées jusqu’à s+3 donnent l’inverse aux ordres s et s−1 sur une durée positive. Les formules de la dérive, du transport et du score sont vérifiées. La durée du linéarisé utilise seulement les bornes de bas ordre, sans petitesse de la variance. |
| §19.3, profils des moments | [Tests](../DufetelleMath/MathematicalFinance/CIRMovingGammaTest.lean) · [Continuité](../DufetelleMath/MathematicalFinance/CIRMovingGammaPath.lean) · [Identification](../DufetelleMath/MathematicalFinance/CIRMovingMatchedProfiles.lean) · [Reconstruction](../DufetelleMath/MathematicalFinance/CIRMovingMomentReconstruction.lean) · [Bornes](../DufetelleMath/MathematicalFinance/CIRMovingMomentBudget.lean) · [Développement](../DufetelleMath/MathematicalFinance/CIRMovingObservedExpansion.lean) | Le facteur exponentiel inverse conserve la relation entre le profil gamma et son test horizontal. Les bornes restent celles du poids fixe. |
| §19.3, développement des moments | [Traces](../DufetelleMath/MathematicalFinance/CIRMovingPairedObservation.lean) · [Linéarité](../DufetelleMath/MathematicalFinance/CIRMovingMomentLinear.lean) · [Opérateur](../DufetelleMath/MathematicalFinance/CIRMovingObservationReconstruction.lean) · [Moments](../DufetelleMath/MathematicalFinance/CIRMovingPhysicalMoments.lean) · [Profils analytiques](../DufetelleMath/MathematicalFinance/CIRMovingMomentExpansion.lean) · [Intervalles initiaux](../DufetelleMath/MathematicalFinance/CIRMovingInitialExpansion.lean) | La marginale et le moment normalisé sont linéaires continus aux ordres requis sur l’état conjugué. Le rapport relatif et sa racine admettent un développement analytique avec reste quadratique et estimation des différences dans l’algèbre scalaire. |
| §19.3, courants purs | [Facteur](../DufetelleMath/MathematicalFinance/CIRMovingGammaFibre.lean) · [Trajectoire](../DufetelleMath/MathematicalFinance/CIRMovingGammaFibrePath.lean) · [Jets](../DufetelleMath/MathematicalFinance/CIRMovingFibreJet.lean) · [Dérivées](../DufetelleMath/MathematicalFinance/CIRMovingFibreJetChain.lean) · [Paire](../DufetelleMath/MathematicalFinance/CIRMovingPureScalarFibre.lean) · [Pivots](../DufetelleMath/MathematicalFinance/CIRMovingPurePivotSource.lean) · [Flux](../DufetelleMath/MathematicalFinance/CIRMovingPairedPureSource.lean) · [Observations](../DufetelleMath/MathematicalFinance/CIRMovingPureObservation.lean) · [Combinaisons](../DufetelleMath/MathematicalFinance/CIRMovingPairedCombination.lean) · [Bornes](../DufetelleMath/MathematicalFinance/CIRMovingPureBudget.lean) · [Opérateur](../DufetelleMath/MathematicalFinance/CIRMovingPureOperator.lean) | Le facteur racine multiplié par l’exponentielle mobile fournit les deux flux purs compatibles. Leur estimation utilise seulement les coordonnées intégrées en temps de la donnée scalaire. |
| §19.3, développement des flux | [Coefficients](../DufetelleMath/MathematicalFinance/CIRMovingSourceJet.lean) · [Borne commune](../DufetelleMath/MathematicalFinance/CIRMovingSourceCoefficients.lean) · [Restriction](../DufetelleMath/MathematicalFinance/CIRMovingSourceInterval.lean) · [Marché faible](../DufetelleMath/MathematicalFinance/CIRMovingWeakSources.lean) · [Produits](../DufetelleMath/MathematicalFinance/CIRMovingProductSource.lean) · [Opérateur bilinéaire](../DufetelleMath/MathematicalFinance/CIRMovingProductOperator.lean) · [Trace unité](../DufetelleMath/MathematicalFinance/CIRMovingCenterSource.lean) · [Développement](../DufetelleMath/MathematicalFinance/CIRMovingFluxExpansion.lean) · [Marché](../DufetelleMath/MathematicalFinance/CIRMovingMarketFlux.lean) | Les quatre coefficients du marché gardent une borne commune sur chaque intervalle initial. Le flux de référence décroît en racine du temps. Les moments et les deux opérateurs de flux donnent un développement analytique conjoint avec reste quadratique et estimation des différences. |
| §19.3, point fixe relatif | [Rayons](../DufetelleMath/MathematicalFinance/CIRMovingBranchRadius.lean) · [Point fixe](../DufetelleMath/MathematicalFinance/CIRMovingSourceBranch.lean) · [Marché](../DufetelleMath/MathematicalFinance/CIRMovingMarketBranch.lean) · [Intervalles](../DufetelleMath/MathematicalFinance/CIRMovingInitialBranches.lean) · [Branche relative](../DufetelleMath/MathematicalFinance/CIRMovingRelativeBranch.lean) · [Surface faible](../DufetelleMath/MathematicalFinance/CIRMovingWeakRelative.lean) | Le terme de référence du marché à trace stationnaire entre dans la boule de contraction sur un intervalle positif. Le point fixe dépend analytiquement de la perturbation relative avec des rayons communs et unicité locale. |
| §19.3, perturbations additives | [Réciproque](../DufetelleMath/MathematicalFinance/CIRMovingReciprocal.lean) · [Dérivées](../DufetelleMath/MathematicalFinance/CIRMovingUniformPricePath.lean) · [Produits](../DufetelleMath/MathematicalFinance/CIRMovingUniformPriceAlgebra.lean) · [Inversion](../DufetelleMath/MathematicalFinance/CIRMovingUniformReciprocal.lean) · [Restrictions](../DufetelleMath/MathematicalFinance/CIRMovingUniformMarketJets.lean) · [Normalisation](../DufetelleMath/MathematicalFinance/CIRMovingRelativeEmbedding.lean) · [Réalisation](../DufetelleMath/MathematicalFinance/CIRMovingMarketElement.lean) · [Multiplicateur](../DufetelleMath/MathematicalFinance/CIRMovingMarketMultiplier.lean) · [Borne uniforme](../DufetelleMath/MathematicalFinance/CIRMovingUniformEmbedding.lean) · [Composition](../DufetelleMath/MathematicalFinance/CIRMovingAdditiveBranch.lean) · [Marché](../DufetelleMath/MathematicalFinance/CIRMovingAdditiveMarket.lean) · [Intervalles](../DufetelleMath/MathematicalFinance/CIRMovingAdditiveIntervals.lean) · [Branche locale](../DufetelleMath/MathematicalFinance/CIRMovingLocalAdditive.lean) · [Surface faible](../DufetelleMath/MathematicalFinance/CIRMovingWeakAdditive.lean) | Le quotient de la perturbation additive par la référence se réalise linéairement dans l’algèbre scalaire. Le point fixe analytique est obtenu dans la topologie faible du manuscrit, avec un rayon commun sur les intervalles initiaux et un reste quadratique. |
| §19.3, courant à coefficients figés | [Partie négative](../DufetelleMath/MathematicalFinance/CIRMovingNegativeMask.lean) · [Composantes](../DufetelleMath/MathematicalFinance/CIRMovingNegativeComponents.lean) · [Forme locale](../DufetelleMath/MathematicalFinance/CIRMovingNegativeForm.lean) · [Prix](../DufetelleMath/MathematicalFinance/CIRMovingFrozenPrice.lean) · [Bornes](../DufetelleMath/MathematicalFinance/CIRMovingFrozenPriceBounds.lean) · [Incrément](../DufetelleMath/MathematicalFinance/CIRMovingCurrentIncrement.lean) · [Budget](../DufetelleMath/MathematicalFinance/CIRMovingIncrementBudget.lean) · [Tolérance](../DufetelleMath/MathematicalFinance/CIRMovingFrozenTolerance.lean) · [Algèbre scalaire](../DufetelleMath/MathematicalFinance/CIRMovingScalarIncrement.lean) | Le courant perturbé se décompose en trois termes dont les normes donnent une tolérance positive commune aux deux poids et à tous les centres. |
| §19.3, positivité de l’équation homogène | [Forme figée](../DufetelleMath/MathematicalFinance/CIRMovingFrozenForm.lean) · [Trace positive](../DufetelleMath/MathematicalFinance/CIRMovingFrozenPositivity.lean) | La forme figée vérifie une inégalité de Gårding et une identité de partie négative. Toute évolution homogène admissible à trace initiale positive conserve la positivité à chaque date. |
| §19.3, référence exponentielle | [Troncatures](../DufetelleMath/MathematicalFinance/CIRMovingClippedTilt.lean) · [Moments](../DufetelleMath/MathematicalFinance/CIRMovingReferenceTilt.lean) · [Limite](../DufetelleMath/MathematicalFinance/CIRMovingFactorPairLimit.lean) · [Multiplicateurs](../DufetelleMath/MathematicalFinance/CIRMovingBoundedFactor.lean) · [Graphe](../DufetelleMath/MathematicalFinance/CIRMovingCenterGraph.lean) · [Orbite](../DufetelleMath/MathematicalFinance/CIRMovingReferenceOrbit.lean) · [Primitive](../DufetelleMath/MathematicalFinance/CIRMovingReferencePrimitive.lean) | La référence conjuguée appartient aux deux graphes fermés. Sa courbe est continue et sa dérivée dans le dual compense exactement le potentiel sur la référence. |
| §19.3, positivité de la trace totale | [Prolongement](../Foundations/Analysis/WholeVolumeMovingTimeGraph.lean) · [Transfert](../Foundations/Analysis/MovingPivotPositivity.lean) · [Équation totale](../DufetelleMath/MathematicalFinance/CIRMovingTotalEquation.lean) · [Positivité](../DufetelleMath/MathematicalFinance/CIRMovingTotalPositivity.lean) | Sous le bilan figé de la perturbation à trace initiale nulle et la borne commune sur les incréments, la trace totale est positive presque partout à chaque date, dans chacun des deux poids. |
| §19.3, courant mixte | [Densité des tests](../DufetelleMath/MathematicalFinance/CIRMovingDenseTilt.lean) · [Coordonnées](../DufetelleMath/MathematicalFinance/CIRMovingMixedCoordinates.lean) · [Identité faible](../DufetelleMath/MathematicalFinance/CIRMovingMixedExchange.lean) · [Forme ponctuelle](../DufetelleMath/MathematicalFinance/CIRMovingMixedPointwise.lean) · [Covariance](../DufetelleMath/MathematicalFinance/CIRMovingCovarianceCurrent.lean) · [Produit](../DufetelleMath/MathematicalFinance/CIRMovingCovarianceProduct.lean) | Le changement de poids inverse a une image dense dans les deux graphes. La symétrie du multiplicateur transporte l’identité de courant mixte au poids léger avec les deux corrections opposées en facteur. |
| §19.3, passage au bilan figé | [Prix](../DufetelleMath/MathematicalFinance/CIRMovingPricePair.lean) · [Paire mixte](../DufetelleMath/MathematicalFinance/CIRMovingMixedPair.lean) · [Incréments](../DufetelleMath/MathematicalFinance/CIRMovingIncrementExchange.lean) · [Référence](../DufetelleMath/MathematicalFinance/CIRMovingReferenceExchange.lean) · [Bilan signé](../DufetelleMath/MathematicalFinance/CIRMovingSignedBalance.lean) | Le courant à deux composantes donne la variation horizontale exacte de la forme locale. Après compensation des termes de rang un, le bilan signé de la perturbation entraîne le bilan figé. |
| §19.3, compensation du rang un | [Poids initial](../DufetelleMath/MathematicalFinance/CIRMovingRankZeroPair.lean) · [Demi-covariance](../DufetelleMath/MathematicalFinance/CIRMovingRankRemainder.lean) · [Paire initiale](../DufetelleMath/MathematicalFinance/CIRMovingRankPairZero.lean) · [Changement de poids](../DufetelleMath/MathematicalFinance/CIRMovingRankPairExchange.lean) · [Valeurs](../DufetelleMath/MathematicalFinance/CIRMovingRankValues.lean) · [Compensation](../DufetelleMath/MathematicalFinance/CIRMovingRankCancellation.lean) | Le terme de rang un se compense exactement avec la paire de flux des moments dans le bilan faible. Le facteur un demi intervient dans le courant de covariance. |
| §19.3, moments et flux purs | [Lecture](../DufetelleMath/MathematicalFinance/CIRMovingReadUntilt.lean) · [Dérivée faible](../DufetelleMath/MathematicalFinance/CIRMovingReadSlope.lean) · [Graphe](../DufetelleMath/MathematicalFinance/CIRMovingReadGraph.lean) · [Projection](../DufetelleMath/MathematicalFinance/CIRMovingReadProjection.lean) · [Fibre](../DufetelleMath/MathematicalFinance/CIRMovingPurePointwise.lean) · [Paire](../DufetelleMath/MathematicalFinance/CIRMovingPurePointwisePair.lean) | Le moment de la déviation physique et sa dérivée en prix sont les différences des observations scalaires correspondantes. Les deux flux purs admettent la représentation ponctuelle conjuguée. |
| §19.3, flux en prix et en facteur | [Valeurs](../DufetelleMath/MathematicalFinance/CIRMovingFluxValues.lean) · [Flux pur](../DufetelleMath/MathematicalFinance/CIRMovingPureFluxMatch.lean) · [Produit](../DufetelleMath/MathematicalFinance/CIRMovingProductFluxMatch.lean) · [Somme](../DufetelleMath/MathematicalFinance/CIRMovingFluxSum.lean) · [Rang](../DufetelleMath/MathematicalFinance/CIRMovingRankFluxMatch.lean) · [Centre](../DufetelleMath/MathematicalFinance/CIRMovingCenterFlux.lean) | Les deux composantes des flux purs et produits se lisent sur les représentants scalaires avec leurs dérivées en prix. Le centre porte la référence exponentielle. |
| §19.3, décomposition du courant signé | [Incrément](../DufetelleMath/MathematicalFinance/CIRMovingIncrementFlux.lean) · [Projection](../DufetelleMath/MathematicalFinance/CIRMovingRankSourceFlux.lean) · [Décomposition](../DufetelleMath/MathematicalFinance/CIRMovingFluxDecomposition.lean) · [Assemblage](../DufetelleMath/MathematicalFinance/CIRMovingFluxAssembly.lean) · [Bilan figé](../DufetelleMath/MathematicalFinance/CIRMovingFluxFreeze.lean) · [Marché](../DufetelleMath/MathematicalFinance/CIRMovingMarketFluxPath.lean) | Le flux de rang un agit sur la déviation physique. Les incréments agissent sur la densité totale. La décomposition du flux signé et l’équation avec rang donnent le bilan figé à date fixée. Les quatre coefficients du marché satisfont les identités requises. |
| §19.3, bilan du graphe résolu | [Diagonale](../DufetelleMath/MathematicalFinance/CIRMovingDiagonalBalance.lean) · [Équation](../DufetelleMath/MathematicalFinance/CIRMovingGraphBalance.lean) · [Gel](../DufetelleMath/MathematicalFinance/CIRMovingGraphFreeze.lean) · [Trace](../DufetelleMath/MathematicalFinance/CIRMovingGraphNonneg.lean) · [Relèvement](../DufetelleMath/MathematicalFinance/CIRMovingResolvedPositivity.lean) · [Tolérance](../DufetelleMath/MathematicalFinance/CIRMovingScalarPositivity.lean) | L’équation physique au poids léger fournit le bilan avec rang. Le bilan figé et le contrôle des incréments donnent la positivité de la trace totale à chaque date. |
| §19.3, positivité de la solution signée | [Témoins](../DufetelleMath/MathematicalFinance/CIRMovingSignedWitnesses.lean) · [État](../DufetelleMath/MathematicalFinance/CIRMovingStatePositivity.lean) · [Source](../DufetelleMath/MathematicalFinance/CIRMovingSignedInput.lean) · [Signe](../DufetelleMath/MathematicalFinance/CIRMovingSignedPositivity.lean) · [Trace signée](../DufetelleMath/MathematicalFinance/CIRMovingSignedTrace.lean) · [Marché](../DufetelleMath/MathematicalFinance/CIRMovingMarketSigned.lean) | Les observations et les quatre flux signés correspondent au même état physique. Sous la borne sur les deux incréments, la trace totale du marché est positive ou nulle presque partout dans chaque bande de prix. |
| §19.3, branche analytique signée | [Données signées](../DufetelleMath/MathematicalFinance/CIRMovingSignedBranch.lean) · [Propriété](../DufetelleMath/MathematicalFinance/CIRMovingBranchProperty.lean) · [Branche positive](../DufetelleMath/MathematicalFinance/CIRMovingPositiveBranch.lean) | Le paramètre relatif est le quotient de la perturbation additive par la variance de référence. Les identités signées et la positivité concernent les mêmes solutions. |
| §19.3, intervalle commun de positivité | [Marché](../DufetelleMath/MathematicalFinance/CIRMovingPositiveMarket.lean) · [Sous-intervalles](../DufetelleMath/MathematicalFinance/CIRMovingPositiveIntervals.lean) · [Fenêtre locale](../DufetelleMath/MathematicalFinance/CIRMovingLocalPositive.lean) · [Référence faible](../DufetelleMath/MathematicalFinance/CIRMovingWeakPositive.lean) | Le rayon est choisi avant la durée pour imposer la petite variation des deux coefficients. La positivité des traces vaut dans chaque bande de prix, pour toute date et pour tout intervalle initial plus court. Restent à retirer la conjugaison dans le graphe temporel, à identifier la loi forward et la réalisation probabiliste, puis à traiter les prix, les marques et les perturbations structurelles. |
| Corollaire 19.4, prix corrigé par l’adjoint | [Boule invariante du résidu](../Foundations/Analysis/PreconditionedResidual.lean) · [Certificat de prix non linéaire](../Foundations/Analysis/NonlinearResidualPayoff.lean) | Le résidu préconditionné borne la distance à l’unique zéro dans la boule. Lean établit le signe du prix corrigé et conserve la constante exacte du reste `δℓ e + ‖ψ‖ H e²/2`. L’inversion d’un bloc triangulaire se fait par substitution. L’identité du résidu donne la dérivée du prix par l’adjoint de référence. Sur la demi-boule de marché, le majorant complexe donne le reste tangent `2P ‖h‖²/r²`. Le raccord aux jacobiens et aux branches physiques de chacune des classes reste à établir. |
| §22.1, martingalité du sous-jacent | [Critère de sortie pour les densités arrêtées](../Foundations/Probability/StoppedDensityMartingale.lean) et [générateurs des facteurs sous le changement de mesure](../DufetelleMath/MathematicalFinance/EquityTiltedFactorLyapunov.lean) | Un moment de Lyapunov uniforme sous les densités arrêtées borne leur masse de sortie et donne la vraie martingalité par convergence dominée. Sous corrélation non positive, les générateurs modifiés ont une borne supérieure uniforme sur `1+y` pour le CIR et sur `1+y²` pour exp–OU. La parité call-put suit pour la martingale normalisée. Il reste à établir le changement de mesure et les bilans d’Itô pour les lois arrêtées des deux facteurs. |
| Théorème 23.1, scores conditionnels | [Densité et scores gaussiens multidates](../DufetelleMath/MathematicalFinance/ConditionalGaussianPathScores.lean) | Lean identifie la densité à la gaussienne de variance `σ²`. Pour le produit conditionnel de lois gaussiennes, il calcule les deux variations de densité en coordonnées de rendement fixes. Les scores centrés ont pour variance totale la somme des `αᵢ² + 2βᵢ²`. La valeur absolue de la seconde variation intégrée satisfait la borne `(S)` sous la loi gaussienne produit, après changement de coordonnées. Les [bornes des coefficients du score](../DufetelleMath/MathematicalFinance/ConditionalGaussianMomentBudgets.lean) reproduisent les constantes de la note à partir des budgets de quotients. L’argument de Hölder et une [inégalité différentielle absolument continue](../Foundations/Analysis/SublinearMomentGrowth.lean) donnent le facteur `(2n−1) Mₙ` sous le bilan d’Itô en espérance. La [loi conditionnelle produit](../DufetelleMath/MathematicalFinance/ConditionalGaussianJointLaw.lean) restitue les prix de tout paiement borélien borné en coordonnées de rendement. Pour des trajectoires paramétrées absolument continues, la [seconde variation intégrable](../DufetelleMath/MathematicalFinance/ConditionalGaussianSegment.lean) donne le reste de leurs prix. La [preuve sur le segment](../Foundations/Analysis/IntegratedTaylorRemainder.lean) conserve le facteur `1/2`. Le [représentant de Riesz](../DufetelleMath/MathematicalFinance/LogSquareVolterraL2Adjoint.lean) existe dès que la dérivée en levier est bornée par la norme `L²` du choc. La correction construite par le [résolvant rétrograde](../Foundations/Analysis/BackwardVolterraIntegrable.lean) donne l’adjoint unique dans `L²`, même pour une source non bornée. La dérivée après recalibration est la paire de cet adjoint avec le choc de taux. Le raccord des hypothèses aux intégrales stochastiques du modèle reste à établir. |
| §23, moments inverses de la variance intégrée CIR | [Test arrière affine](../DufetelleMath/MathematicalFinance/CIRIntegratedVarianceLaplace.lean) et [intégration de Mellin](../Foundations/Probability/InverseMomentsStretchedLaplace.lean) | Lean vérifie l’équation de Riccati, l’annulation du générateur sur le facteur et son intégrale cumulée, et la décroissance de la transformée en `exp(−c √s)` à distance positive du temps initial. Le bilan d’Itô en espérance donne l’identité de Laplace, puis l’intégrale Gamma donne tous les moments inverses de la variance intégrée avec borne explicite. Le bilan doit encore être obtenu pour la loi CIR construite. |
| §23, moments de la variance exp–OU | [Moments lognormaux](../DufetelleMath/MathematicalFinance/ExpOUFactorPowerMoments.lean) et [moyennes temporelles et moments inverses](../Foundations/Probability/InverseMomentAveraging.lean) | Lean calcule les moments réels d’ordre positif ou négatif du facteur normalisé sous sa marginale gaussienne. Hölder donne l’inégalité de Jensen pour les puissances inverses de la moyenne temporelle, puis Fubini donne une borne uniforme sous la loi de trajectoires. L’argument couvre les variances marginales de départ ponctuel et stationnaire. |
| Théorème 24.1, cartes de levier et rang | [Déformation du spot](../DufetelleMath/MathematicalFinance/LocalSmileDeformation.lean), [blocs de cotations](../DufetelleMath/MathematicalFinance/SmileQuoteBlocks.lean) et [inversion quantitative](../Foundations/Analysis/PreconditionedTaylorInverse.lean) | Un paiement compact non nul donne un test non nul `ϕ″−ϕ′` de support contenu dans celui du paiement. Ses primitives bornées donnent un rayon explicite dans lequel la carte spatiale est bijective et le multiplicateur appartient à `[1/2, 3/2]`. Les observations sont préservées lorsque les coupures s’annulent. Les blocs sont inversibles par dominance stricte et la causalité assure le rang du système entier. Avec les bornes de dérivées du marché, la contraction donne l’unicité dans la boule, `‖θ‖ ≤ 2 L ‖d‖` et le reste dual chiffré. La construction de la loi choquée, les dérivées sous changement de mesure et la limite des blocs de prix restent à établir. |
| Théorème 24.1 et corollaire 24.2, minoration constructive | [Densité gaussienne pondérée](../DufetelleMath/MathematicalFinance/SmileGaussianMinorant.lean) et [inclinaison du bruit orthogonal](../DufetelleMath/MathematicalFinance/SmileLocalTilt.lean) | Les trois seuils explicites donnent une probabilité d’exclusion au plus `ε = (m/(2 M))²` et conservent un poids moyen au moins `m/2`. Le seuil de déplacement couvre aussi le cas de budget quadratique nul. La densité pondérée est intégrable et minorée sur la fenêtre de log-strikes par la formule gaussienne. Les rapports de variance acceptent la corrélation constante et l’intervalle du corollaire 24.2. Les moments directs et inverses de la variance intégrée se déduisent de ceux du facteur sur les tranches de temps. La dérive transformée et ses deux variations directionnelles sont calculées, et leur énergie est contrôlée par `V + 2 + 1/V`. L’identification de la loi conditionnelle issue de l’EDS et le changement de mesure restent à établir. |
| Corollaire 24.3, représentation et sélection | [Réplication](../DufetelleMath/MathematicalFinance/SmilePutSelection.lean) · [Continuité en strike](../DufetelleMath/MathematicalFinance/PutStrikeScoreContinuity.lean) · [Sélection sur la grille](../DufetelleMath/MathematicalFinance/CompactSmileQuoteGrid.lean) | Pour un jacobien scoré inversible de paiements compacts, Fubini l’identifie à la moyenne pondérée des lignes de puts. La norme intégrale du score borne leur variation en strike. Un arrondi mesurable par zone donne une erreur spectrale inférieure ou égale à `d L √(∑ᵢ ‖wᵢ‖₁²)`. Si son produit par `‖J⁻¹‖` est inférieur à un, on obtient un put de la grille dans chaque zone et un jacobien de rang plein. La continuité du déterminant donne un voisinage admissible. Un [réseau fini interne](../DufetelleMath/MathematicalFinance/CompactSmileIndividualPuts.lean) donne aussi la sélection sans grille imposée dans des zones bornées non vides. Si les prix de puts ont la dérivée scorée, le système choisi donne une [carte locale différentiable](../DufetelleMath/MathematicalFinance/CompactSmileSelectedQuoteChart.lean). La sensibilité recalibrée compose la différentielle du prix avec l’inverse du jacobien de puts. Les [restes locaux centrés](../DufetelleMath/MathematicalFinance/FullRankPutQuoteRemainder.lean) se transfèrent au prix recalibré avec une borne quadratique explicite. Reste à établir ces dérivées et leurs budgets sous la loi physique. |
| Théorème 24.4, rang aux strikes prescrits et volatilité implicite | [Rang à strikes fixés](../DufetelleMath/MathematicalFinance/FixedStrikeSmileRank.lean), [prix strictement intérieur](../DufetelleMath/MathematicalFinance/PutImpliedQuoteInterior.lean) et [vega de Black–Scholes](../DufetelleMath/MathematicalFinance/BlackScholesVega.lean) | Des profils lisses et compacts interpolent exactement les valeurs de Kronecker aux log-strikes distincts. La minoration intégrée du terme principal diagonal et une erreur par entrée bornée par `C δ^(3/2)` donnent un seuil explicite de rang. Le prix d’un put sur un spot positif intégrable avec de la masse des deux côtés du strike appartient à l’intervalle strict entre l’intrinsèque au forward et le strike. La formule de Black–Scholes donne une volatilité totale implicite finie et positive unique sur cet intervalle. Le vega, l’inverse local et le facteur de conversion de la sensibilité sont calculés. Le contrôle stochastique du reste de rang, uniforme dans le lissage du put, reste ouvert. |
| §22.1, noyaux Heston et exp–OU | [`cir_mild_priceKernels`](../DufetelleMath/MathematicalFinance/CIRTimeMomentKernels.lean), [`expOU_priceKernels_at_times`](../DufetelleMath/MathematicalFinance/ExpOUMomentPriceKernels.lean) et [`conditionalFactor_not_ae_const_of_centered_pair`](../DufetelleMath/MathematicalFinance/LogPriceTimeProjection.lean) | Pour le CIR, la représentation avec facteur intégrant donne la moyenne, la covariance et les deux noyaux imprimés grâce à l’isométrie en énergie finie. Pour exp–OU, la loi gaussienne de la transition donne la moyenne conditionnelle et les moments exponentiels qui produisent les deux noyaux, au départ ponctuel et stationnaire. Une covariance non nulle exclut un moment conditionnel constant. Le signe strict résulte d’une contribution de dérive positive et d’un terme croisé non négatif. Restent la construction des représentations à partir des deux dynamiques, le raccord complet du signe à la surface et la propriété de vraie martingale du sous-jacent exponentiel. |
| §25 et proposition 25.1, calibration et certificat du choc observé | [Substitution positive](../DufetelleMath/MathematicalFinance/AdaptiveDiffusionCalendar.lean), [défaut signé](../DufetelleMath/MathematicalFinance/ObservedShockCertificate.lean) et [comparaison triangulaire](../DufetelleMath/MathematicalFinance/ObservedShockRadius.lean) | Les lignes à coefficients positifs se résolvent dans l’ordre des échéances avec unicité et continuité de la branche. La carte physique donne exactement les poids relatifs, et la différentiation de ses lignes à l’origine donne la jacobienne normalisée. Après annulation du terme linéaire par l’adjoint, le défaut de prix est la somme des termes quadratique et de racine. La majoration uniforme en rayon, la borne de non-sortie et la substitution positive pour la comparaison directionnelle sont formalisées. L’inégalité de Cauchy donne les poids `Uᵀ(e ⊙ U1)` sous domination composante par composante. Le raccord aux intégrales des noyaux, la convergence de la discrétisation et l’identification de la diagonale de comparaison pour la borne directionnelle restent à établir. |
| Proposition 26.2, pas de constatation | [Borne de calendrier et de risque](../DufetelleMath/MathematicalFinance/DenseRealizedCalendar.lean) | L’enveloppe causale d’une source marquée sur chaque cellule donne une erreur de prix au plus proportionnelle au pas maximal après sommation des intégrales, avec constante `C √T H` sous un budget temporel `L²` de norme `H`. La restriction de l’erreur à chaque droite complexe unitaire donne une borne de Cauchy pour la norme de son différentiel. L’identité de la loi marquée et les estimations uniformes des propagateurs et de la source sur les branches du manuscrit restent ouvertes. |
| Proposition 26.1, encadrement du rendement au carré | [`integral_sq_realizedReturn_envelope`](../DufetelleMath/MathematicalFinance/RealizedSquaredReturnInequalities.lean), [`integral_normalized_condVar_le_fourth_moments`](../DufetelleMath/MathematicalFinance/NormalizedConditionalFactorVariance.lean) et [`verifySquaredReturnCalendar_sum_variance_process`](../DufetelleMath/MathematicalFinance/RealizedSquaredReturnCalendar.lean) | Un incrément centré dans `L²`, avec le second moment donné par la variance moyenne, et la variance accumulée par intégrale de Bochner donnent les deux extrémités de la proposition. La variance instantanée se sépare en variance du niveau calibré et contribution du facteur. Une borne d’intervalle positif ou les moments direct centré et inverse d’ordre quatre contrôlent la contribution normalisée. Pour une famille de constats satisfaisant les hypothèses, les certificats donnent un intervalle pour l’espérance de la somme des carrés. Le [raccord stochastique](../DufetelleMath/MathematicalFinance/RealizedItoIncrement.lean) identifie la variance de l’incrément d’Itô à l’énergie sur l’intervalle et applique la borne au rendement réel lorsqu’il a la dérive prescrite. L’intégrale de Bochner représente alors l’intégrale trajectorielle presque partout. |
| §26, exemple à 252 constats | [`verifyPublishedSquaredReturnCalendar_all`](../DufetelleMath/MathematicalFinance/PublishedSquaredReturnCalendar.lean) et `squaredReturnPrintedFactorBudget_le_verified` | Les douze rayons, en unités de paiement, sont vérifiés par fractions exactes à partir des paramètres du PDF. Les certificats comprennent les effectifs 21, 105 et 126, les bornes des exponentielles et les témoins des racines carrées. Les [budgets des quatre facteurs](../DufetelleMath/MathematicalFinance/SquaredReturnMomentLaws.lean) se déduisent du profil borné, des lois gaussiennes prescrites en logarithme et de la loi gamma de forme 12. Les deux moments de chaque facteur sont calculés sous sa loi réelle et raccordés à la variance conditionnelle pour tout couplage avec le prix. Le [mélange de prix prescrit](../DufetelleMath/MathematicalFinance/PrescribedLognormalMixture.lean) a la densité annoncée aux temps de variance positive et la trace de Dirac à variance nulle. Il satisfait l’équation scalaire aux instants de dérivabilité des deux variances cumulées. Son niveau moyen et le majorant de sa variance locale sont exacts. La [régularité spatiale](../DufetelleMath/MathematicalFinance/PrescribedMixtureRegularity.lean) est vérifiée par les dérivées de la fonction logistique. Les deux dérivées sont uniformément bornées lorsque les variances cumulées sont ordonnées et restent dans un intervalle compact strictement positif. Les niveaux des trois marchés et de leurs trois blocs ont le même intervalle d’ellipticité. Le [calendrier continu](../DufetelleMath/MathematicalFinance/PrescribedMixtureCalendar.lean) utilise les deux primitives aux trois niveaux publiés, avec trace de Dirac et équation entre les deux sauts. La variance locale est spatialement constante le premier mois et ses deux dérivées restent uniformément bornées sur l’année. Le raccord de la loi LSV calibrée à ces marginales et la vérification des budgets sur ses trajectoires restent ouverts. |
| Théorème 28.1, trace ATM et jacobienne de temps court | [Trace de référence](../DufetelleMath/MathematicalFinance/AtmFlatTrace.lean), [densité pondérée](../DufetelleMath/MathematicalFinance/WeightedDensityContinuity.lean), [moyenne de Hardy](../Foundations/Analysis/HardyTimeAverage.lean) et [obstruction dans L²](../Foundations/Analysis/HardyThresholdObstruction.lean) | La trace du facteur constant et sa dérivée relative donnent le coefficient exact `−(1/2+v t b̄/8)`. La densité gaussienne pondérée est continue en log-strike et majorée par les moments direct d’ordre deux et inverse intégré d’ordre un. La moyenne pondérée est une contraction causale dans le véritable espace `L∞` et fixe la constante un sous un poids minoré. L’inverse de `I−H/2+E` a la borne `(1/2−ε)⁻¹` si `‖E‖ ≤ ε < 1/2`. Les tests de puissance excluent une borne inférieure dans `L²`. La vitesse ATM en volatilité implicite et sa variation sont calculées. Restent l’identification de la loi conditionnelle effective, le contrôle de l’écart au facteur constant et le raccord dans les espaces `Lᵖ`. |
| Lemme 28.2, occupation à petite maturité | [Moments inverses CIR à temps court](../DufetelleMath/MathematicalFinance/ShortTimeIntegratedCIR.lean) | Le résidu du test affine d’occupation est non positif sous les inégalités de comparaison de dérive et de variance. La décroissance en racine de la fréquence, après division de l’occupation par `h²`, est uniforme jusqu’à `h ↓ 0`. Sous la majoration de Laplace correspondante, tout ordre inverse est intégrable. Un contrôle de la probabilité de sortie précoce transmet le budget à la moyenne `h⁻¹∫V`. Restent le passage stochastique conditionnel depuis le résidu et la borne de sortie pour les trajectoires de facteur. |
| Théorème 29.1, géométrie et inversion du marché mixte | [Densité sous déformation](../DufetelleMath/MathematicalFinance/MixedStrikeDensity.lean), [complément de Schur](../Foundations/Analysis/MixedSchurComplement.lean) et [inverse à dérivée lipschitzienne](../Foundations/Analysis/LipschitzInverseDerivative.lean) | Les profils d’aile sont lisses et à supports disjoints qui évitent le log-spot initial. Les primitives bornées fixent la valeur et le jet spatial à la monnaie. Le changement de variable et Fubini donnent la densité pondérée évaluée en l’inverse du spot, décalée par l’incrément terminal. L’évaluation ponctuelle d’un profil peut se borner par la norme intégrale de sa dérivée. L’inversion par complément de Schur donne la compensation de courbe et les deux composantes de l’adjoint. Sous les bornes de dérivée préconditionnée, l’inverse local a une dérivée de constante de Lipschitz au plus `8 L³ H` sur la boule de marché explicite. Le calcul stochastique du rang et les bornes de dérivées de la densité mixte restent à établir. |
| Théorème 29.1 et corollaire 29.2, scores et potentiel inverse | [Variations de vraisemblance](../Foundations/Probability/LikelihoodVariations.lean) et [test de Lyapunov](../DufetelleMath/MathematicalFinance/FactorInverseExponentialLyapunov.lean) | Les deux variations de l’exponentielle d’une intégrale et de son énergie quadratique sont calculées dans un espace de Hilbert réel. Les scores d’un produit fini s’additionnent au premier ordre, et leur carré total s’ajoute à la somme des dérivées au second ordre. Pour le facteur positif, le générateur augmenté du potentiel `η/y` est dominé par un multiple de `1+y⁻ʳ` sous la marge stricte de dérive. La réalisation de la densité de Girsanov, le passage à la limite des tests arrêtés et les moments sous la loi changée restent ouverts. |
| Proposition 30.1 et corollaire 30.2, adjoint terminal et choix de section | [Adjoint au strike](../DufetelleMath/MathematicalFinance/TerminalStrikeAdjoint.lean) et [risque de la note](../DufetelleMath/MathematicalFinance/AutocallUnspannedRisk.lean) | La paire distributionnelle s’écrit comme une intégrale du paiement contre les dérivées du profil pondéré. Un put lit la valeur de ce profil et une digitale lit sa valeur et sa pente. Une direction à pente unitaire au seuil annule les puts de la liste même si l’un partage le seuil. Le changement de variable temporel donne l’erreur de la moyenne de fenêtre sous le module de continuité. Le complément de Schur préserve le rang de la colonne de note avec les majorants de fenêtre prescrits. Sur un voisinage muni de l’inverse augmenté, la même cotation admet deux prix de note et les sections peuvent réaliser tout risque linéaire continu. Le calcul du reste marqué uniforme pour l’EDS et le rang effectif de la jacobienne augmentée restent ouverts. |
| §31.1, transformée affine et queues | [Riccati de Heston](../DufetelleMath/MathematicalFinance/HestonAffineCharacteristic.lean) et [queues de Fourier](../Foundations/Analysis/FourierIncrementTail.lean) | La solution de Riccati conserve le demi-plan gauche et satisfait une borne de carré de la norme sur son intervalle d’existence. Le quotient projectif et son amplitude à puissance entière satisfont les équations différentielles publiées. La queue chiffrée est certifiée pour le carré des fréquences d’accroissement `(n+m,m)`. Pour le carré des fréquences de constat `(n,m)`, Lean donne une autre borne au rayon double et une minoration de l’enveloppe par une diagonale entière, ce qui explique la dépendance au choix des coordonnées. L’exponentielle du système projectif donne un [coefficient global](../DufetelleMath/MathematicalFinance/GlobalHestonRiccati.lean) sans pôle. Les martingales pour la loi de la campagne et les prix Fourier restent à vérifier. |
| §31.1, identité stochastique sous arrêt | [Test affine arrêté](../DufetelleMath/MathematicalFinance/HestonAffineCharacteristicStopped.lean) · [Transformée marginale CIR](../DufetelleMath/MathematicalFinance/CIRMarginalLaplaceStopped.lean) | Le [couple affine global](../DufetelleMath/MathematicalFinance/GlobalHestonAffinePair.lean) donne l’exposant d’immigration et borne le module du test par un. La convergence dominée le long des arrêts donne l’identité conditionnelle dès que les tests arrêtés sont des martingales. |
| §31.1, prix Fourier aux deux fixings | [Noyau de Fejér](../Foundations/Analysis/FejerKernelBudget.lean) · [Sommes caractéristiques](../Foundations/Analysis/FejerTensorCharacteristicConvergence.lean) · [Coordonnées d’accroissement](../Foundations/Analysis/TwoFixingFourierCoordinates.lean) | Les noyaux positifs de masse un se concentrent en zéro. Les prix des paiements boréliens bornés, continus presque partout sous la loi des fixings, sont les limites des sommes caractéristiques finies. Les caractéristiques identifient la loi enroulée. Le passage aux accroissements envoie exactement les fréquences `(n,m)` sur `(n+m,m)`. Lorsque la densité a des coefficients absolument sommables, la [queue géométrique](../Foundations/Analysis/TwoFixingFourierGeometricPriceTail.lean) borne l’erreur sur le carré des fréquences d’accroissement sous l’enveloppe publiée. L’[équation rétrograde](../DufetelleMath/MathematicalFinance/HestonBackwardAffinePDE.lean) vérifie l’annulation du générateur sur le test. La [tour des espérances conditionnelles](../DufetelleMath/MathematicalFinance/HestonTwoFixingAffineTower.lean) assemble les deux transformées cellulaires. Le raccord des martingales à la loi de la campagne et les arrondis des prix restent à vérifier. |
| §31.1–31.2, marginale du facteur CIR issue de l’équation locale | [Test de Laplace aux sorties](../DufetelleMath/MathematicalFinance/CIRAffineLaplaceAtIntervalExit.lean) · [Moment inverse](../DufetelleMath/MathematicalFinance/HestonCIRActualInverseMoment.lean) | Les compensateurs quadratiques et croisés de l’intégrale d’Itô construisent le produit avec le coefficient temporel. La dérive du test affine logarithmique vaut moins la moitié de sa densité de crochet avant la sortie. L’exponentielle est une martingale pour chaque sortie. La positivité et la continuité exhaustent les arrêts et donnent la finitude du moment inverse et sa borne 50 aux paramètres publiés. |
| §31.2, domaine d’interpolation | [Noyau gaussien complexe](../DufetelleMath/MathematicalFinance/ComplexVolatilityGaussian.lean) | La complétion réelle donne la norme intégrée exacte. Le disque garantit la positivité du coefficient réel et majore l’exponentielle avec la variance intégrée et le score. Les inégalités de moments aux paramètres publiés et la comparaison de la constante de Hölder avec 16 sont certifiées. Les estimations stochastiques et l’holomorphie conditionnelle sont détaillées dans la ligne suivante. |
| §31.2, moments dyadiques et holomorphie conditionnelle | [Mélange exponentiel](../Foundations/Probability/GaussianExponentialMomentMixture.lean) · [Somme dyadique](../Foundations/Probability/GaussianMixedScoreDyadicBound.lean) · [Prix conditionnel](../DufetelleMath/MathematicalFinance/ComplexGaussianProductPayoff.lean) · [Prix après espérance](../DufetelleMath/MathematicalFinance/HestonTwoCellPayoffs.lean) · [Accroissements d’Itô](../LSV/StrongExistence/LocalExponentialScoreRestart.lean) · [Borne de la variance intégrée](../DufetelleMath/MathematicalFinance/CIRIntegratedVariancePositiveExponential.lean) · [Moment inverse de la marginale CIR](../DufetelleMath/MathematicalFinance/HestonCIRShapeFourMarginal.lean) · [Moments sur une cellule](../DufetelleMath/MathematicalFinance/CIRCellVarianceMoments.lean) · [Raccord au prix réel depuis les intégrales d’Itô](../DufetelleMath/MathematicalFinance/HestonRealPriceFromCellIto.lean) | Tonelli et la complétion du carré donnent le mélange gaussien. Markov, Cauchy et la somme géométrique donnent la constante du score. Les trois moments annoncés entraînent une borne du prix strictement inférieure à seize. L’enveloppe intégrable conserve après espérance l’holomorphie en chaque paramètre du prix à deux accroissements pour un paiement borélien borné. Chaque accroissement du certificat d’Itô local a un budget exponentiel normalisé au plus un. Le bilan CIR donne la borne de variance intégrée. La transformée marginale affine sous arrêt donne le seuil 50 pour le moment inverse. Les intégrales d’Itô des cellules dans un espace produit donnent les réserves gaussiennes indépendantes et l’identité avec le prix réel. |
| §31.3, interpolation et terminaison | [Repli de Lobatto](../Foundations/Analysis/ChebyshevLobattoAliasing.lean) et [itération à précision croissante](../Foundations/Analysis/ContractiveIterationPrecision.lean) | Les polynômes d’indices repliés ou d’origine coïncident à tous les nœuds. Les indices du degré courant sont préservés. Le rayon numérique résout l’équation quadratique de confinement, y compris si le coefficient de courbure est nul. La récurrence contractante converge pour toute suite d’erreurs additives qui tend vers zéro. La queue pour les profils holomorphes est vérifiée au §35.3. Les bornes de dérivées sont détaillées dans la ligne suivante. |
| §31.3, coefficients et erreur de Lobatto | [Coefficients de Cauchy](../Foundations/Analysis/ChebyshevTensorBernsteinEllipse.lean) · [Polynôme interpolant](../Foundations/Analysis/ChebyshevLobattoTensorPolynomial.lean) · [Queues géométriques](../Foundations/Analysis/ChebyshevLobattoTensorGeometricTail.lean) · [Dérivées physiques](../Foundations/Analysis/ChebyshevLobattoPhysicalTensorTail.lean) · [Grilles de prix](../DufetelleMath/MathematicalFinance/HestonLobattoCampaignParameters.lean) | La série à deux variables reconstruit le prix sur le carré réel et le polynôme replié reproduit toutes les valeurs aux nœuds. La borne des coefficients est 4M β^(−k−l), et celle des dérivées emploie la queue rectangulaire et le facteur 8M/d^(i+j). Les deux grilles publiées vérifient les contraintes de rayon et de ratio. Restent le calcul certifié des intervalles de prix et leur raccord à la boucle à précision croissante. |
| §32.2, contrôle de l’exponentielle matricielle | [Queue dans une algèbre de Banach](../Foundations/Analysis/BanachExponentialTail.lean) | Pour une norme inférieure à un demi, la queue après `k` termes est majorée par deux fois le premier majorant factoriel omis. La mise à l’échelle dyadique est exacte, et les carrés successifs propagent le rayon par une borne explicite. Le contrôle numérique publié requiert encore les matrices, intervalles et résultats de calcul d’origine des campagnes Fourier. |
| §33.1 et équation (13), occupation | [Potentiel du log-spot](../DufetelleMath/MathematicalFinance/LogSpotOccupationPotential.lean) et [moments factoriels](../Foundations/Probability/FactorialMomentExponential.lean) | Le potentiel sur la droite résout l’équation génératrice de dérive moins un demi pour un poids continu compact et se majore par deux fois la masse du poids. Une suite de moments factoriels donne le budget exponentiel géométrique par Tonelli. Pour une occupation continue adaptée, le budget conditionnel du premier moment donne les moments factoriels par intégration ordonnée. La majoration continue traite aussi l’indicatrice d’un intervalle fermé sous compensation martingale. Restent l’identification stochastique du potentiel et l’extension aux poids intégrables généraux. |
| Théorème 33.2, courbes de puts à plusieurs strikes | [Carte et inverse du ruban](../DufetelleMath/MathematicalFinance/PutRibbonCalibration.lean) · [Inversion causale L∞](../Foundations/Analysis/SquareCausalVolterra.lean) · [Reste quadratique à facteur un demi](../Foundations/Analysis/LipschitzDerivativeTaylor.lean) | Les profils d’ailes à supports disjoints évitent le strike ATM. La carte vérifie les valeurs prescrites et reste strictement positive sous les bornes des paramètres. La compensation ATM conserve le budget en √δ, et l’erreur des primes en δ√δ se compare à la diagonale d’ordre δ. Le bloc tardif est inversible sous la borne causale en racine d’intégrale, par itération factorielle dans L∞ sur tout l’horizon fini. Les trois blocs donnent l’inverse C¹,¹ et le reste de prix sous les budgets de dérivée du marché et du payoff. La vérification de ces budgets pour les lois du manuscrit reste ouverte. |
| Lemme 33.1 et corollaire 33.3, fixings et seuil terminal | [Poids par cellule](../DufetelleMath/MathematicalFinance/FixingMalliavinWeights.lean) et [adjoint au strike](../DufetelleMath/MathematicalFinance/TerminalStrikeAdjoint.lean) | La covariance diagonale de chaque cellule a l’inverse majoré par le carré du majorant du jacobien de flot divisé par la variance intégrée et les minorants de réserve et de levier. Les différences des poids normalisés inversent exactement la partie triangulaire aux fixings. Les directions physiques séparent le paiement digital de la liste de puts également lorsque le saut est à la monnaie. Les bornes de flot et de dérivées de Malliavin, la régularité des lois, et l’inverse augmenté pour toute la courbe restent ouverts. |
| Théorème 34.1 et corollaire 34.2, pivot et projection du marché | [Mesure des primes](../DufetelleMath/MathematicalFinance/MarketCellMeasure.lean), [moyennes causales pondérées](../Foundations/Analysis/WeightedCausalAverages.lean) et [convergence de Galerkin](../Foundations/Analysis/GalerkinStrongConvergence.lean) | La moyenne selon la mesure de Stieltjes du prix de référence est exactement la variation relative de prime sur la cellule. Son écart à des données continues suit leur module de continuité. Tonelli donne le facteur deux pour la moyenne quadratique pondérée, et Cauchy–Schwarz donne le carré du facteur de Hardy `(4/3)²`. Un inverse projeté uniformément borné donne la convergence forte depuis la convergence de la projection. La compression orthogonale commute avec la transposition, et une estimation de résidu couvre les équations déplacées. Restent la stabilité uniforme des inverses dans le modèle financier et les raccords du théorème 33.2. |
| §34.1, densification des strikes | [Obstruction par convexité des puts](../DufetelleMath/MathematicalFinance/StrikeDensificationObstruction.lean) | Le papillon en unités de prix est la fonction triangulaire, d’aire exacte `δ²`. Un majorant de la densité de la loi sur la bande majore le papillon de référence. La faisabilité par des lois de probabilité de tout choc central positif dans le rayon impose la borne publiée `M δ²/(2D)`. Le contre-exemple de flux oscillant ci-dessous concerne le contrôle de la densité à partir d’un flux de vanilles. |
| §34.1, instabilité du flux oscillant | [Flux de strike et réponse de densité](../Foundations/Analysis/OscillatoryStrikeFlux.lean) | Le flux de fréquence `N` est uniformément majoré à l’ordre `N⁻²`. L’opérateur `∂xx+∂x` donne une réponse uniformément bornée, égale à moins un au centre d’un plateau spatial. La réponse a une intégrale nulle. Une amplitude fixe préserve la positivité des profils de flux et de densité au temps considéré si leurs références sont minorées sur le support. Pour un choc séparable en temps, Lean vérifie la dérivée calendaire induite et la valeur centrale, indépendante de la fréquence. |
| §35.1, oracle affine et périodisation | [Amortissement CIR](../DufetelleMath/MathematicalFinance/CIRHighFrequencyBound.lean) et [budget de périodisation](../Foundations/Probability/FourierPeriodizationBudget.lean) | La demi-vie fournit le minorant du coefficient de Laplace `s/(2d)`, puis la minoration publiée linéaire en fréquence. Cauchy–Schwarz donne le moment à demi-ordre du log-ratio sous dépendance quelconque. Les deux moments donnent la borne de queue et l’erreur d’espérance de paiements qui coïncident dans la période. Le produit affine des cellules et le calcul des prix doivent encore être raccordés à leur loi. |
| §35.2, calendrier complexe, extrapolation et risque de grille | [Variance complexe agrégée](../DufetelleMath/MathematicalFinance/ComplexVarianceAggregation.lean), [borne gaussienne](../DufetelleMath/MathematicalFinance/ComplexVolatilityGaussian.lean), [Richardson](../Foundations/Analysis/RichardsonPowerSeries.lean) et [primes cumulées](../DufetelleMath/MathematicalFinance/CumulativePriceAdjoint.lean) | L’agrégation de variance préserve le minorant réel et la majoration de norme indépendamment du nombre de cellules. La comparaison numérique qui donne 8 pour la borne à deux facteurs est certifiée. La différence centrée sélectionne les coefficients impairs d’une série convergente et Richardson annule exactement le terme d’ordre deux du biais, avec la queue publiée. Le risque en accroissements est la somme suffixe des risques en primes cumulées, et sa pondération par l’accroissement de référence donne le risque relatif exact. Restent les bornes stochastiques et holomorphes uniformes des prix. |
| §35.3, chemin elliptique et certificat de résidu | [Interpolation de Lobatto sur une ellipse de Bernstein](../Foundations/Analysis/ChebyshevBernsteinEllipse.lean) · [Résolution dans un tube complexe](../Foundations/Analysis/ComplexResidualTube.lean) | Les bornes de Cauchy des coefficients et le repli de Lobatto donnent l’erreur uniforme publiée en norme d’opérateur. Lean reconstruit le profil holomorphe sur l’intervalle et identifie l’interpolant à la formule de Lagrange sur les échantillons nodaux. La borne de jacobien vaut dans tout le tube. Le résidu après choc transversal donne une racine unique et un budget de prix avec la distance vérifiée à la proposition. L’inclusion stricte relie les racines en une courbe continue et l’unicité préserve la tranche réelle sous conjugaison. Restent les vérifications dépendantes des oracles de prix et des arrondis des scénarios d’origine. |
| §36.1, tangente de Fourier du sourire | [Insertion affine](../DufetelleMath/MathematicalFinance/MarkedAffineTransform.lean), [coefficient de Fourier](../DufetelleMath/MathematicalFinance/PutSlopeFourier.lean) et [pente du put](../DufetelleMath/MathematicalFinance/PutLogSlopeStability.lean) | L’insertion du facteur entre deux matrices donne la dérivée de quotient avec le carré de l’entrée de continuation, par le déterminant unitaire. Sa contribution à l’amplitude inclut la dérivée de la puissance entière. Le coefficient de Fourier de la pente du put est calculé exactement, y compris le facteur `(-1)^n` de la borne inférieure. Le raccord de la tangente à l’EDS et sa quadrature restent ouverts. |
| §36.2, marge non linéaire et changement de pente | [Profils trigonométriques](../DufetelleMath/MathematicalFinance/SpotSmileProfileBounds.lean), [franchissement du strike](../DufetelleMath/MathematicalFinance/PutLogSlopeStability.lean), [équilibre des erreurs](../Foundations/Analysis/KinkCrossingBalance.lean) et [reste dual](../Foundations/Analysis/PreconditionedDualModulus.lean) | Les constantes de profil, son gradient et le quotient exact de changement de volatilité sont certifiés. Le budget de bande et le moment d’ordre quatre donnent une borne de franchissement, puis l’exposant `3/5` après Hölder. Un préconditionneur qui satisfait le test de contraction donne un rayon de racine et un reste de prix contrôlé par le module de la dérivée du défaut dual, avec somme pondérée des bornes par cotation. Les budgets stochastiques et les matrices numériques de l’expérience restent à raccorder. |
| §37.1, référence à variance déterministe | [Risque du put à départ différé](../DufetelleMath/MathematicalFinance/DeterministicForwardStartRisk.lean) | La dérivée du prix composé de deux inverses ATM est calculée. Les variations des primes cumulées, écrites comme intégrales de chocs relatifs, donnent les deux constantes de la densité de risque de part et d’autre du premier constat. Les mesures Heston de 4 à 64 échéances restent à rejouer sur les données et intervalles d’origine. |
| Théorème 38.1, poids du marché dès zéro | [Poids exponentiel](../Foundations/Analysis/InitialVolterraWeight.lean), [contractions projetées](../Foundations/Analysis/ProjectedContraction.lean) et [primes pondérées](../DufetelleMath/MathematicalFinance/WeightedMarketSpeed.lean) | Un majorant local fournit un taux antitone et une version continue antitone par moyenne sur la demi-échelle précédente. Le poids construit croît et tend vers zéro. Le rapport des poids, la primitive de colonne et les deux faibles budgets de mémoire sont certifiés. Les cotations de grille sont les moyennes sous la mesure de prime pondérée. Les points fixes projetés convergent quand la même contraction s’applique. Restent les estimations de densité du marché physique qui produisent les majorants et l’inversion concrète de ce marché. |
| Lemme 39.1 et corollaire 39.2, occupation inverse au bord critique | [Interpolation des moments](../Foundations/Probability/InverseOccupationInterpolation.lean) | Hölder en temps et Cauchy–Schwarz en probabilité donnent un ordre prescrit de moment pour une puissance au-dessus de un, à partir des budgets de premier ordre et des moments de l’occupation de puissance un. Le choix de l’exposant réflexif est réalisé sur une marge strictement positive. Les budgets sous l’EDS et leur application au lissage restent à relier. |
| Proposition 39.3, échelle au bord singulier | [Densité d’échelle CIR](../DufetelleMath/MathematicalFinance/CIRSingularScale.lean) | La densité d’échelle s’étend continûment en zéro. L’Hôpital donne le rapport exact entre le cumul d’échelle et la densité remise à l’échelle. Le terme du test inférieur de Feller est intégrable sur chaque intervalle borné. Restent l’application du critère à la diffusion auxiliaire et l’identification de la perte de masse sous changement de mesure. |
| Lemme 40.1, fenêtre active et bruit réservé | [Coordonnée de Lamperti](../DufetelleMath/MathematicalFinance/LampertiWindow.lean) et [densité du bruit réservé](../Foundations/Probability/ReservedNoiseKinkBound.lean) | Lean calcule le générateur transformé, le facteur de retour au log et les bornes du quatrième mode trigonométrique. L’identité de dérive sur la fenêtre donne le budget de variation publié. La somme conserve ce budget sur les fenêtres actives. Une gaussienne de référence conditionnelle donne la borne de franchissement même si le rendement perturbé dépend du bruit réservé. Restent l’identité d’Itô dans la loi, la condition gaussienne et le budget directionnel du modèle. |
| Proposition 40.2 et §41.3, capacité et résidu | [Capacité radiale](../Foundations/Analysis/RadialCalibrationCapacity.lean) | La plus petite racine de l’inégalité de capacité définit une boule invariante. La contraction donne une solution unique dans la boule initiale et borne la distance à tout candidat par son résidu préconditionné divisé par la marge. Le défaut dual centré a le rayon quadratique annoncé. Les constantes du marché Heston exigent encore les budgets physiques et les données numériques d’origine. La [borne ligne par ligne](../Foundations/Analysis/RadialCapacityFromPriceRows.lean) donne maintenant `‖ |B| L ‖∞` pour le préconditionneur, et les coefficients absolus du risque pour le rayon dual. Les deux majorants donnent l’inclusion radiale et le reste quadratique du même certificat. |
| §§41.1–41.2, put et coupon déplacés | [Dérivées du put déplacé](../DufetelleMath/MathematicalFinance/DisplacedPutDerivatives.lean) | La transformation affine préserve la décision stricte du coupon et ramène le payoff à un put au strike redimensionné. Pour une loi intégrable sans atome au strike, la dérivée du prix en déplacement vaut le moment tronqué publié et la dérivée en strike vaut la probabilité digitale. La règle de chaîne donne la courbure à partir de la pente du digital et retrouve le dénominateur de la formule en densité logarithmique. Restent la densité Heston, l’oracle de prix et les contrôles de la table d’interpolation. |
| §41.3, correction d’un candidat | [Enclosure du prix compensé](../Foundations/Analysis/CompensatedPriceEnclosure.lean) | Le prix du candidat corrigé par le résidu de cotation a une erreur au plus `H (‖x−x₀‖ + η/2) η` si la racine se trouve à distance au plus `η`. La preuve intègre le gradient du portefeuille compensé sur le segment. L’oracle et les changements de carré restent à raccorder. |
| §42.3, extrêmes sur une fourchette | [Signes et rectangle de primes](../DufetelleMath/MathematicalFinance/DisplacedQuoteRectangle.lean) | Le moment centré tronqué est négatif sous les hypothèses de masse et de moyenne. La résolution des deux équations adjointes fournit les signes opposés de risque. Une branche différentiable portant ces signes sur un rectangle entier réalise ses deux extrêmes aux coins prescrits. Restent le signe du coupon en échelle et la couture effective des cellules. |
| §42.3, raccord des cellules | [Unicité sur une arête](../Foundations/Analysis/MarketBranchGluing.lean) | Deux branches continues qui réalisent la même demande le long d’une arête préconnexe coïncident si elles s’accordent en un point et que la carte est localement injective au voisinage de la première branche. Le domaine peut être le sous-espace de l’arête. |
| Théorème 43.1, dérivée gaussienne mixte | [Score en moyenne et variance](../DufetelleMath/MathematicalFinance/ConditionalGaussianMixedScore.lean) | Deux variations de moyenne et de variance donnent les quatre polynômes d’Hermite avec leurs coefficients exacts. Restent les budgets autorégularisés des intégrales stochastiques, les produits sur la grille et la différentiation en norme de variation totale. |
| Théorème 43.3, signe à corrélation fixée | [Noyau et minoration de la réserve gaussienne](../DufetelleMath/MathematicalFinance/FixedCorrelationReserveKernel.lean) · [Annulations et reste de fenêtre](../DufetelleMath/MathematicalFinance/FixedCorrelationWindowDerivative.lean) | L’opérateur en déplacement `∂zz−∂z` du put lissé donne la densité gaussienne au strike. La minoration de probabilité et les trois troncatures donnent la constante positive du terme principal. Les identités conditionnelles annulent les termes de martingale. Hölder donne la constante exacte en normes L², L⁴ et L⁶, d’ordre `h^(3/2)` sous les budgets de fenêtre, et la borne `h C₀/2` pour une fenêtre assez courte. Restent le raccord du conditionnement à la loi physique, les budgets des dérivées lissées et la construction de la branche à partir du jacobien physique. |
| Théorème 43.2, signe du rang en variance indépendante | [Vega Black conditionnel](../DufetelleMath/MathematicalFinance/ConditionalBlackVariance.lean) | Le vega en variance est strictement positif après intégration. Lean justifie la dérivation par un majorant en racine de l’occupation, puis obtient les zéros causaux, les diagonales positives et le déterminant positif pour le jacobien de la courbe conditionnelle dès que sa dérivée de Fréchet est disponible. Restent l’identification à la diffusion, la dérivée jointe et le minorant quantitatif de l’inverse. |
| Corollaire 43.4, budgets par cellule | [Occupation inverse de calendrier](../DufetelleMath/MathematicalFinance/CalendarInverseOccupation.lean) | Jensen sur une cellule de masse `h` donne le facteur exact `h^(−p−1)` devant l’intégrale des inverses instantanés. Restent les raccords aux profils de la monographie et aux résultats stochastiques de la section. |
| §44.2, oracle amorti | [Transformées de payoff](../DufetelleMath/MathematicalFinance/DisplacedPayoffLaplace.lean) et [erreur de quadrature](../Foundations/Analysis/PositiveQuadratureError.lean) | Lean calcule les transformées du put et de la digitale sur le demi-plan amorti. Les signes des composantes du discriminant impliquent que le quotient affine a un module inférieur à un. Une enveloppe exponentielle s’intègre exactement à la coupure. Les poids positifs et l’exactitude sur le polynôme approchant donnent le facteur 8 du panneau, et Cauchy donne les constantes 2 et 8 sur le demi-disque. Restent l’identification du transformé à la loi et les budgets complexes et numériques du moteur. |
| Proposition 45.1, correction quadratique signée | [Enclosure directionnelle](../Foundations/Analysis/DirectionalPriceEnclosure.lean) | La contraction donne la taille du déplacement entre deux calibrations. Taylor intègre les bornes signées de chaque terme mixte du Hessien avec la masse un demi. Le même calcul appliqué à une composante du marché préconditionné donne son intervalle de paramètres. La règle de chaîne pour la dérivée du gradient composé fait agir deux fois la dérivée de la carte inverse sur le Hessien compensé. Restent le raccord aux matrices et la validation numérique du repli. |
| §§47.2 et 49.1, cellule affine et charge terminale | [Cellule de Riccati](../DufetelleMath/MathematicalFinance/AffineRiccatiCell.lean) | La charge terminale et le logarithme du terme d’immigration résolvent les équations affines de la cellule. Le déterminant `4 m` donne les dérivées terminales et factorise la différence entre deux charges. Les coordonnées homogènes et le quotient de racines donnent la même propagation. Le balayage adjoint donne la dérivée terminale de la composition et la contribution d’un paramètre de cellule. Sous la condition de branche, le transformé marqué se factorise par le transformé de charge nulle et l’exponentielle utilisée pour les moments. |
| §47.4, différence centrée à six valeurs | [Séries et différences centrées](../Foundations/Analysis/RichardsonPowerSeries.lean) | La combinaison publiée est exacte jusqu’au degré six. L’annulation des termes cubique et quintique laisse les trois queues géométriques impaires, avec la constante `M/(30v)` et les dénominateurs `1−(jv/r)²`. Le résultat suppose une série convergente avec le budget de Cauchy des coefficients. Les huit risques et leurs temps de calcul d’origine restent à rejouer. |
| Proposition 47.1, borne d’identification | [Deux témoins compatibles](../DufetelleMath/MathematicalFinance/ModelRiskLowerBound.lean) | Pour deux modèles qui ont les mêmes observations, la demi-distance entre les bornes certifiées sépare le prix ou la composante de risque de tout estimateur dépendant de ces seules observations, sur au moins un des deux modèles. L’écart numérique de chaque expérience exige les valeurs certifiées de ses deux témoins. |
| Théorème 46.1, raccordement gaussien | [Loi du bruit libre translaté](../DufetelleMath/MathematicalFinance/GaussianWindowSplice.lean) | La densité pondérée coïncide exactement avec la gaussienne de moyenne déplacée. Le changement s’applique aux intégrales de tout paiement mesurable. Restent le changement de mesure actif et son assemblage avec la loi des fixings. |
| Théorème 46.2, minorant diagonal | [Densité et occupation sur un événement](../DufetelleMath/MathematicalFinance/WindowGaussianRankBound.lean) | Un encadrement strictement positif de la variance et une borne de la moyenne donnent le minorant de densité publié. L’intégration sur un événement d’occupation minorée apporte sa probabilité au coefficient. Restent le calcul de cette probabilité dans la diffusion, l’erreur stochastique et la branche. |
| Corollaire 46.3, limite uniforme du sourire terminal | [Densité de variance terminale](../DufetelleMath/MathematicalFinance/TerminalSmileDensityLimit.lean) · [Variations de prix](../DufetelleMath/MathematicalFinance/TerminalSmileWindowLimit.lean) | La moyenne de variance sur la fenêtre terminale converge en Lᵖ. La réserve de variance et la convergence des paramètres gaussiens donnent, par convergence dominée et Hölder, la limite de densité pondérée uniformément sur le compact de strikes. Le quotient par la densité marginale positive est une version de la variance conditionnelle sous l’identité de loi pondérée. Le reste quadratique s’efface pour les chocs finis lorsque `|u| C(h)/h → 0`. L’estimation uniforme du premier jet de prix sur la fenêtre est une hypothèse issue du travail restant sur les théorèmes 46.1 et 46.2. |
| Proposition 46.4, réponse fréquentielle | [Multiplicateur de fenêtre terminale](../DufetelleMath/MathematicalFinance/TerminalSmileMultiplier.lean) · [Équivalence sur les cartes de Fourier](../DufetelleMath/MathematicalFinance/TerminalSmileFourierChart.lean) | Les deux bornes d’ordre `(1+ξ²)⁻¹` donnent l’équivalence des énergies de Sobolev d’ordres `a` et `a+2` pour tout `a` réel, et une équivalence linéaire continue avec bornes explicites sur les cartes L² pondérées. Avant le fixing, la majoration exponentielle exclut un inverse uniforme sur les modes du multiplicateur. Les résultats suivants traitent le noyau de Duhamel et l’obstruction pour les profils spatiaux. |
| Proposition 46.4, pont gaussien et instabilité spatiale | [Réponse intégrale du pont](../DufetelleMath/MathematicalFinance/TerminalSmileBridgeResponse.lean) · [Directions spatiales à support compact](../DufetelleMath/MathematicalFinance/TerminalSmileEarlySpatialObstruction.lean) | La densité du pont annule la dérive déterministe dans sa moyenne. L’identité distributionnelle du générateur du put et la réduction de l’intégrale de Duhamel au noyau de pontage sont exactes. Sur une fenêtre qui s’arrête avant le fixing, des directions lisses à support compact valent un au point intérieur choisi alors que la réponse normalisée décroît uniformément en strike. La différentiation stochastique du prix perturbé qui justifie la formule intégrale reste à établir. |
| Théorème 46.5, occupation et scores jusqu’au fixing | [Récurrence d’occupation](../Foundations/Probability/OccupationKacRecursion.lean) · [Budget polynomial-exponentiel](../Foundations/Probability/OccupationFactorialBudget.lean) · [Scores gaussiens](../DufetelleMath/MathematicalFinance/TerminalSmileOccupationScores.lean) | Le potentiel martingale donne un premier budget futur sur chaque événement passé. Pour une vitesse continue adaptée, l’intégration ordonnée itère ce budget en moments factoriels. La série binomiale donne le facteur exact du budget polynomial-exponentiel, valable avec tout multiplicateur mesurable avant la fenêtre. Les deux bornes de score suivent du budget conditionnel de l’enveloppe et de la seule intégrabilité de la variance libre inverse. Restent la dérivation des enveloppes du flot physique, la vérification de l’occupation du compact physique et le reste en variation totale. |
| Théorème 46.5, occupation de l’intervalle de strikes | [Moments sur un intervalle fermé](../Foundations/Probability/OccupationClosedInterval.lean) · [Comparaison d’horloges du log-prix](../DufetelleMath/MathematicalFinance/TerminalSmileCompactOccupation.lean) | Des majorants continus à support compact donnent la même borne conditionnelle factorielle pour l’indicatrice de l’intervalle, avec sa longueur exacte. Sous la compensation martingale du potentiel du log-prix, la comparaison des vitesses donne `O = 2 d (b−a)`, où le levier réciproque permet de prendre `d = (1+r)²`. Le budget d’une enveloppe polynomiale-exponentielle finie s’obtient par sommation des constantes de chaque monôme. |
| Théorème 46.5 et équation (46.2), dérive et différentiation des tests | [Dérive de Lamperti et scores transportés](../DufetelleMath/MathematicalFinance/TerminalSmileTransportScores.lean) | Les deux premières dérivées du levier réciproque donnent la borne `16r` de la dérivée de la dérive en horloge additive. Une et deux intégrations par parties donnent les deux numérateurs de (46.2) sur des tests lisses dont le tiré en arrière a un support compact. Leibniz isole les trois coefficients de la densité et de ses deux dérivées. Pour la réserve gaussienne, les deux dérivées relatives sont le score linéaire et le carré standardisé centré. |
| Théorème 48.1, densité de la fenêtre à amplitude finie | [Budget de transport de Lamperti](../DufetelleMath/MathematicalFinance/LampertiDensityBudget.lean) | Les coefficients du flot inverse donnent l’enveloppe du jacobien, son écart à un et le module de densité explicite du manuscrit. Restent l’obtention de ces coefficients dans la diffusion arrêtée, la formule de prix et les moments du reste uniforme. |
| Équation (48.1), hiérarchie faible de Heston | [Générateur et mesures de fibre](../DufetelleMath/MathematicalFinance/HestonFibreHierarchy.lean) · [Retrait de la localisation](../DufetelleMath/MathematicalFinance/PlanarDominatedDynkin.lean) | Lean calcule les quatre termes du générateur sur le test réel `φ(x)yⁿ`, jusque sur le bord `y = 0`. La mesure marquée se projette sur le log-strike. Sous le problème de martingale à tests compacts et le moment d’ordre `n+1` du supremum du facteur, les arrêts s’épuisent, la convergence dominée conserve la même loi et Fubini donne l’évolution intégrale des mesures de fibre. Cette forme faible utilise les mesures directement. Restent leur réalisation régulière en densité et le calcul de leurs dérivées calendaires pour la branche du théorème 48.2. |
| Équation (48.2), jets calendaires | [Coefficients factoriels](../Foundations/Analysis/CalendarVarianceJets.lean) | La multiplication des séries produit exactement Leibniz en coordonnées dérivées. Un premier moment initial non nul donne une unique variance formelle qui satisfait la récurrence triangulaire à tout ordre. Le coefficient initial est positif sous les signes des données physiques. Le carré formel détermine ensuite l’unique jet de levier à terme constant positif. Lean prouve la récurrence binomiale de cette racine et l’unicité du couple variance et levier. Les budgets de régularité et la réalisation des jets dans la loi restent à établir. |
| §48.2, prolongement positif des jets | [Réalisation calendaire](../Foundations/Analysis/CalendarVarianceRealization.lean) | La dérivée logarithmique de la série fixe les coefficients du polynôme temporel à factorielles. Avec la coupure, l’exponentielle et celle de demi-exposant sont positives, valent un sur les ailes et gardent la régularité commune des coefficients. Là où la coupure vaut un, les dérivées de la variance et du levier retrouvent les deux séries formelles jusqu’à l’ordre prescrit. Sur tout compact, le carré du levier est minoré strictement et majoré. La construction prend les jets de variance en entrée. |
| Équation (48.3), coordonnée et flot additif | [Lamperti en temps et en espace](../DufetelleMath/MathematicalFinance/TimeDependentLamperti.lean) · [Flot intégral](../DufetelleMath/MathematicalFinance/LampertiIntegralFlow.lean) | La dérivée temporelle s’obtient en intégrant celle de l’inverse du levier. L’inverse spatial est conjointement continu et sa constante de Lipschitz est majorée par le levier. La coordonnée est une translation sur chaque aile où le levier vaut un. Sous les bornes spatiales, tout facteur fixé continu et toute entrée additive continue donnent un unique chemin sur la bande, avec résidu pondéré pour le flot général. L’identité de générateur reproduit la dérive affichée. Restent l’application d’Itô, les variations d’ordre supérieur et le transport de la loi. |
| §48.2, variation spatiale du flot | [Flot croissant et jacobien](../DufetelleMath/MathematicalFinance/LampertiFlowVariation.lean) · [Dérivées de la coordonnée](../DufetelleMath/MathematicalFinance/TimeDependentLamperti.lean) | La différence de deux trajectoires à bruit additif commun est la différence des données initiales multipliée par l’exponentielle d’une dérivée spatiale moyennée. L’intégrale d’un majorant de dérivée contrôle les deux constantes de Lipschitz du flot global et de son inverse. Le flot est conjointement continu. Le passage à la limite du quotient différentiel donne le jacobien direct et la dérivée de l’inverse. Lean calcule aussi la dérivée spatiale exacte de la dérive de (48.3). |
| Corollaire 48.3 et équation (48.4), moments de fibre exp–OU | [Arbre des poids](../DufetelleMath/MathematicalFinance/ExpOUMomentTree.lean) · [Évolution faible](../DufetelleMath/MathematicalFinance/ExpOUFibreHierarchy.lean) · [Moments inverses d’horloge](../DufetelleMath/MathematicalFinance/VarianceClockJacobianMoments.lean) | Chaque opérateur conserve la forme polynôme–exponentielle. L’arbre contient exactement deux fois trois à la puissance de la profondeur avant identification. Tous ses poids ont des moments de tout ordre fixé sous une enveloppe gaussienne du supremum du facteur. Le générateur reproduit la dérive et les deux autres termes du flux. La localisation donne l’identité faible intégrale sur la loi canonique sous le problème de martingale à tests compacts et l’enveloppe gaussienne. Restent les variations d’ordre supérieur, les scores de densité, la branche calendaire et les critères pour les facteurs plus généraux. |
| Corollaire 48.4, construction de Borel | [Prolongement à paramètre spatial](../Foundations/Analysis/ParametricBorelExtension.lean) | Pour une suite de jets définis et lisses sur un voisinage ouvert du compact d’observation, une coupure lisse y vaut un et s’annule hors d’un compact inclus dans ce voisinage. Des échelles temporelles donnent des majorants sommables pour chaque ordre. La série réalise tous les jets du logarithme du carré d’un seul levier. Ce levier est lisse, uniformément minoré et majoré, égal à un hors de la bande, et vaut initialement un là où le jet d’ordre zéro est nul. Toutes les dérivées du levier moins un sont bornées. Une perturbation plate localisée change le prolongement à des temps positifs arbitrairement proches en conservant tous les jets. Lorsque deux surfaces lisses ont les mêmes jets jusqu’à l’ordre `n`, Taylor donne la borne uniforme `C h^(n+1)` sur le compact. Reste à établir cette égalité de jets pour la variance locale du modèle physique. |
| Proposition 48.5, perturbation plate et séparation des primes | [Profil et intégration du flux](../DufetelleMath/MathematicalFinance/FlatCalendarAsymptotic.lean) · [Tests couplés](../DufetelleMath/MathematicalFinance/FlatCalendarCoupledFlux.lean) | Le profil nul avant activation et égal à `exp(−1/h²)` ensuite est lisse et tous ses jets initiaux s’annulent. Lorsque le flux pondéré divisé par ce profil tend vers `c`, sa primitive divisée par `h³ exp(−1/h²)/2` tend vers `c`. Pour `c > 0`, elle est strictement positive à tout horizon assez court. Les erreurs de test sont bornées par Cauchy–Schwarz sur les spots couplés et par le reste quadratique uniforme de l’exponentielle. Restent le budget stochastique du couplage et l’identification de la limite du flux physique. |
| Théorème 48.6 et équation (48.8), courbes de paniers | [Factorisation des flux](../DufetelleMath/MathematicalFinance/BasketFluxFactorization.lean) · [Correction continue et défaut de résolution](../DufetelleMath/MathematicalFinance/BasketFluxPicard.lean) | Les supports séparés donnent le flux exact. La minoration des moments et les modules lipschitziens appliquent le quotient à la boule fermée des courbes continues et le rendent contractant. Le point fixe est unique, et le défaut de contrôle est majoré par le défaut de flux divisé par le produit du minorant et de la marge de contraction. Les prix coïncident partout sur la bande dès que les flux et les valeurs à l’activation coïncident. Le défaut plat du flux de base se transmet à la norme du contrôle sous le budget uniforme sur les sous-fenêtres. Restent les budgets de stabilité des trajectoires, l’adjoint à valeurs mesures et le contact de la variance physique. |
| Corollaire 48.7, multiplicateurs exp–OU | [Moments par occupation](../Foundations/Probability/OccupationStochasticExponential.lean) · [Budget d’occupation fermée](../Foundations/Probability/OccupationClosedInterval.lean) | La dérive corrigée et le crochet utilisent le même spot et la même occupation de bande. Les budgets lisses donnent le vrai moment factoriel de l’intégrale d’occupation. Une factorisation de l’exponentielle et Cauchy–Schwarz donnent le majorant géométrique à puissance un demi pour le multiplicateur direct et inverse, sous l’espérance au plus un de l’exponentielle locale correspondante. Fatou transmet les bornes uniformes des arrêts à la limite. L’identification stochastique des variations et l’estimation de leurs sources restent ouvertes. |
| §49.1, moments de fibre affine | [Séries des moments marqués](../DufetelleMath/MathematicalFinance/AffineFibreMomentJets.lean) | Le logarithme formel a les deux termes factoriels d’immigration et de variance initiale publiés. La dérivation de l’exponentielle et la règle binomiale donnent la récurrence de tous les moments marqués. Restent l’identification à la transformée stochastique, les queues de Fourier et les séries spatiales de l’expérience. |
| §48.7, inégalité (48.9) | [Interpolation de strikes](../DufetelleMath/MathematicalFinance/BasketStrikeInterpolation.lean) | La moyenne pondérée sélectionne un point dans chaque support. Deux points de chaque côté suffisent pour borner l’erreur entre les paniers. La corde donne le terme supérieur `B Δ²/8`. Le prolongement de la sécante du côté le plus proche donne le budget absolu `E(1 + Δ/dmin) + 3 B Δ²/8` sous la borne de courbure de la cible. |
| §49.2, coefficient de court terme | [Dérivée fonctionnelle](../DufetelleMath/MathematicalFinance/ShortResetQuadratic.lean) · [Écart de moments](../DufetelleMath/MathematicalFinance/ShortResetFourthMoment.lean) | La dérivée de Fréchet est la densité pondérée `6 W a` et le reste est exactement `3 ∫ W (δa)²`. Hölder donne le budget `h^(9/4)` sous les bornes de moments et d’erreur forte du manuscrit. La troncature du quatrième moment coûte au plus le sixième moment. Restent la dérivation des bornes stochastiques et le raccord de la loi de la réserve au coefficient. |
| Théorème 50.1, payoff et horloge globale | [Potentiel de log-spot](../DufetelleMath/MathematicalFinance/LogSpotOccupationPotential.lean) · [Bornes d’horloge](../DufetelleMath/MathematicalFinance/WeightedVarianceClock.lean) · [Courbe calibrée](../DufetelleMath/MathematicalFinance/CausalVarianceCurve.lean) | Le payoff européen a une croissance au plus linéaire et le générateur vaut la vitesse pondérée. Si l’application des moments est continue en temps, uniformément minorée et vérifie le budget causal, la carte racine admet une unique calibration positive sur l’horizon entier. La contraction conjugue le point fixe par la pondération exponentielle et le résidu donne une borne d’erreur. L’horloge réservée donne les deux bornes de (50.2) sous les budgets déterministes de l’intégrale. Restent le contrôle de la variation stochastique, le caractère `C¹,¹` et l’adjoint. |
| Théorème 50.1, coordonnée et dissipation | [Lamperti global](../DufetelleMath/MathematicalFinance/VarianceClockLamperti.lean) · [Réponse dissipative](../Foundations/Analysis/DampedVolterraResponse.lean) | La coordonnée du levier strictement positif et borné est un isomorphisme croissant de la droite. Son inverse est lipschitzien avec la constante `sup h`. Le générateur transformé donne la dérive prescrite, et `h′ + h′′ ≥ 0` rend le coefficient dissipatif croissant. Les deux premières dérivées de l’inverse valent `h ∘ F⁻¹` et `(h′h) ∘ F⁻¹`. Deux dérivées continues du profil donnent un inverse `C³`. La combinaison des dérivées dans la dérive inverse donne `−u²Vh²/2`. Pour une trajectoire d’entrée continue et un coefficient dissipatif continu, la formule de variation des constantes donne directement `sup |D| ≤ 2 sup |J|`. |
| Théorème 50.1, différence des trajectoires et moments occupés | [Facteur dissipatif le long des chemins](../DufetelleMath/MathematicalFinance/LampertiIntegralFlow.lean) · [Espérance occupée](../DufetelleMath/MathematicalFinance/VarianceClockOccupation.lean) | Le quotient différentiel intégré donne un coefficient dissipatif continu lorsque le profil est croissant. Le poids de temps peut varier entre les deux trajectoires, son écart entre dans la source de la borne de facteur deux. Les bornes de contraste donnent le plancher et le plafond du moment. La continuité en temps suit de la continuité du facteur dans L¹ et des trajectoires du spot. Pour un poids lipschitzien, Cauchy–Schwarz transfère un budget de couplage en L² au budget causal des moments. La carte de solution dissipative est continue en ses deux entrées et causale. L’arrêt déterministe des entrées donne l’adaptation des trajectoires. |
| Théorème 50.1, constante causale | [Comparaison du bruit et de la dérive](../DufetelleMath/MathematicalFinance/VarianceClockCoupling.lean) · [Calibration et couplage](../DufetelleMath/MathematicalFinance/VarianceClockOccupation.lean) | La différence des carrés de hauteur se factorise et Cauchy–Schwarz fournit le coefficient `2 u₊ ‖a‖∞` de la dérive. La comparaison dissipative donne le facteur deux sur toute la bande. Doob contrôle le supremum du bruit à partir de son moment terminal, et Fubini donne le budget du facteur intégré. L’inégalité triangulaire dans L² rassemble les termes avec la constante de (50.1) sous le budget terminal du bruit. Une famille de chemins mesurables couplés donne alors une unique hauteur positive. L’intégrale d’Itô de `u√V` existe sur la filtration complétée. Son isométrie et l’inégalité de Doob appliquée au bruit arrêté donnent le budget causal jusqu’à toute date. La construction produit une trajectoire continue mesurable et adaptée dans la coordonnée de Lamperti. Le transfert de (50.1) aux images par la coordonnée inverse contrôle le supremum L² jusqu’à chaque date. Restent les secondes variations et l’adjoint. |
| Théorème 50.1, construction du bruit et des chemins | [Flot dissipatif adapté](../DufetelleMath/MathematicalFinance/DissipativeLampertiFlow.lean) · [Bruit d’Itô](../DufetelleMath/MathematicalFinance/VarianceClockItoNoise.lean) · [Réalisation transformée](../DufetelleMath/MathematicalFinance/VarianceClockTransformedFlow.lean) | La domination de la moyenne du facteur assure l’énergie finie de l’intégrande. L’isométrie de la différence de deux intégrales sur un même driver borne son énergie à chaque date, et l’arrêt déterministe en déduit le supremum causal en L². Le poids de la dérive est le carré de la hauteur fois le facteur. Son intégrale est aussi le compensateur quadratique continu croissant du bruit sur la filtration complétée. |
| Théorème 50.1, couplage et calibration avec un driver commun | [Couplage L² par la coordonnée inverse](../DufetelleMath/MathematicalFinance/VarianceClockPhysicalCoupling.lean) · [Calibration sur le facteur autonome](../DufetelleMath/MathematicalFinance/VarianceClockCalibratedLamperti.lean) | Le coefficient de (50.1) est obtenu pour le supremum des chemins inverses, avec `√t` à la place de `√T` dans le terme de dérive. Le budget d’occupation découle du second moment du facteur. La famille construite sur un même facteur et un même driver admet une unique hauteur continue positive qui réalise la cible après application de la coordonnée inverse. Cette construction s’applique au profil physique avec `a = (h + h′) ∘ F⁻¹ / 2`. |
| Théorème 50.1, outils pour l’Itô inverse | [Sommes de l’horloge](../LSV/StrongExistence/ContinuousClockDensitySums.lean) · [Variation des accroissements](../LSV/StrongExistence/SemimartingaleMeshVariation.lean) · [Compensateur croisé](../LSV/LocalizedItoActualBracket.lean) | Les sommes pondérées convergent en moyenne absolue vers l’intégrale temporelle sur chaque sous-intervalle. Pour des chemins bornés et une dérive lipschitzienne en temps, le remplacement des produits des accroissements par les produits martingales a une erreur qui tend vers zéro en L¹. Le compensateur croisé de deux intégrales sur le même driver est l’intégrale temporelle du produit de leurs intégrandes, sur la filtration complétée. |
| Théorème 50.1, EDS physique et calibration | [Itô sous arrêt borné](../LSV/StrongExistence/BoundedScalarItoTransform.lean) · [Passage à l’horizon entier](../LSV/StrongExistence/FiniteScalarItoTransform.lean) · [EDS du log-spot](../DufetelleMath/MathematicalFinance/VarianceClockPhysicalIto.lean) · [Famille physique calibrée](../DufetelleMath/MathematicalFinance/VarianceClockCalibratedLamperti.lean) | Pour un départ essentiellement borné, y compris ponctuel, les arrêts planaires du facteur et du chemin transformé atteignent presque sûrement l’horizon. L’Itô inverse donne l’intégrande de bruit `u h(X)√V` et la dérive `−u²h(X)²V/2` sur le driver commun. La famille de solutions physiques admet une unique hauteur continue positive qui réalise la variance occupée cible. Les variations de la hauteur calibrée et l’adjoint de prix restent à établir. |
| Théorème 50.1, première variation du flot déterministe | [Réponse linéaire](../DufetelleMath/MathematicalFinance/DissipativeLampertiLinearVariation.lean) · [Dérivée de Fréchet et stabilité](../DufetelleMath/MathematicalFinance/DissipativeLampertiFlowDerivative.lean) | La variation jointe de l’entrée additive et du poids satisfait une équation de Volterra linéaire. Son reste est quadratique et la dérivée de Fréchet est localement lipschitzienne en norme d’opérateur sur le domaine des poids non négatifs. L’estimation est uniforme lorsque les poids de base sont bornés. Le passage aux budgets de moments et à la dérivée de la courbe calibrée reste à établir. |
| Théorème 50.1, variation du point fixe | [Différentiation du point fixe contractif](../Foundations/Analysis/ContractiveFixedPointDerivative.lean) | Une branche lipschitzienne et un reste quadratique de la mise à jour donnent la dérivée de la branche après inversion du terme linéaire contractif. Le reste se propage avec l’inverse de la marge de contraction. La variation de la réponse linéaire est contrôlée par les écarts de forçage et de couplage. Reste à établir le reste quadratique de la mise à jour de la courbe pour la loi stochastique. |
| Théorème 50.1, quatrième moment du bruit et reste pondéré | [Horloge et bruit commun](../DufetelleMath/MathematicalFinance/VarianceClockItoFourthNoise.lean) · [Budget maximal](../LSV/StrongExistence/ScalarMartingaleFourthClockBudget.lean) · [Couplage des chemins en L⁴](../DufetelleMath/MathematicalFinance/VarianceClockFourthCoupling.lean) · [Reste déterministe](../DufetelleMath/MathematicalFinance/DissipativeLampertiLinearVariation.lean) | L’Itô scalaire sous arrêt et l’inégalité de Doob donnent `E sup |J|⁴ ≤ 576 E A_T²`. Le passage à l’horizon utilise Fatou. L’horloge `A_T = ∫ (u − v)² V` est contrôlée en `L²` par les seconds moments du facteur à dates fixes. Le couplage après la coordonnée inverse est borné en `L⁴` par l’écart des hauteurs en `L²(dt)`, lorsque le facteur a des quatrièmes moments uniformes à dates fixes. Le reste de la variation déterministe est borné en fonction des intégrales temporelles du poids et de son écart. |
| Théorème 50.1, variation de la trajectoire et reste d’occupation | [Réponse linéaire mesurable](../DufetelleMath/MathematicalFinance/VarianceClockHeightVariation.lean) · [Reste de la trajectoire](../DufetelleMath/MathematicalFinance/DissipativeLampertiWeightResidual.lean) · [Reste de l’espérance](../DufetelleMath/MathematicalFinance/VarianceClockOccupationVariation.lean) | La réponse linéaire a l’amortissement `u² V a′(Z)` et les sources `J[k]` et `−2 u k V a(Z)`. Elle est mesurable et linéaire presque sûrement en chaque combinaison de directions. Le reste trajectoriel traite le défaut `k²V` par l’intégrale du facteur. Les moments d’ordre quatre à dates fixes contrôlent `V_t ∫₀ᵗ V` en `L²`. Sous le budget `L⁴` du couplage, le développement de l’espérance occupée identifie un terme linéaire intégrable et borne son reste. |
| Théorème 50.1, dérivée de la courbe d’occupation | [Budget uniforme](../DufetelleMath/MathematicalFinance/VarianceClockOccupationUniformBudget.lean) · [Dérivée d’occupation](../DufetelleMath/MathematicalFinance/VarianceClockOccupationFrechet.lean) · [Passage à la norme uniforme](../Foundations/Analysis/ContinuousCurveDifferentiation.lean) | Sur une bande de hauteurs positives, le bruit d’Itô et la dissipation donnent le budget des quatrième et deuxième moments des écarts de chemins. Les quotients de l’espérance convergent uniformément vers `DM[u]k(t) = E[V_t f′(Z_t) J_k(t)]`, où `f` est le poids d’observation dans la coordonnée de Lamperti. Le reste est borné par une constante explicite fois `‖k‖∞²`. Un reste quadratique uniforme aux points de base d’une boule donne aussi une borne lipschitzienne pour la dérivée sur la boule concentrique de rayon quart. |
| Théorème 50.1, courbe calibrée localement C¹,¹ | [Mise à jour racine](../DufetelleMath/MathematicalFinance/VarianceClockRootCurveDerivative.lean) · [Contraction dans la norme exponentielle](../DufetelleMath/MathematicalFinance/VarianceClockExponentialFeedback.lean) · [Branche calibrée](../DufetelleMath/MathematicalFinance/VarianceClockCausalCalibrationC11.lean) | La racine positive a pour dérivée ponctuelle `(δg − u² DM[δu])/(2 u M)` et un reste quadratique explicite. La borne causale contrôle la norme de la dérivée de retour après pondération exponentielle. Sous un budget quadratique uniforme de l’occupation sur une bande de hauteurs, la branche positive unique est `C¹,¹` localement en norme uniforme. |
| Théorème 50.1, raccord au flot du facteur autonome | [Calibrage depuis le driver](../DufetelleMath/MathematicalFinance/VarianceClockCommonDriverCalibrationC11.lean) | Le couplage causal et le reste quadratique uniforme s’appliquent à la même famille de chemins de Lamperti construite avec le facteur et le driver communs. Chaque cible continue strictement positive admet un voisinage de cibles avec une hauteur positive unique et une dérivée localement lipschitzienne. Le poids d’observation et la dérive sont donnés dans la coordonnée de Lamperti. |
| Théorème 50.1, courbe calibrée pour le log-spot physique | [Profils transformés et calibration](../DufetelleMath/MathematicalFinance/VarianceClockPhysicalCalibrationC11.lean) | Les bornes sur les dérivées du profil physique contrôlent le terme dissipatif et la variation du poids transporté par l’inverse de Lamperti. Pour un départ essentiellement borné, la famille de log-spots vérifie l’EDS physique, avec un bruit d’Itô certifié. La hauteur positive qui réalise la cible au voisinage de toute courbe strictement positive dépend de la cible de façon localement `C¹,¹`. Le [calibrage de variance réalisée pondérée](../DufetelleMath/MathematicalFinance/VarianceClockWeightedVarianceCalibrationC11.lean) construit directement `w h²` à partir du poids de marché et du levier. Lean vérifie ses contrastes et ses deux premières dérivées. |
| Théorème 50.1, noyau causal et inverse dans L² | [Différentiel causal](../DufetelleMath/MathematicalFinance/VarianceClockCausalL2Extension.lean) · [Noyau mesurable](../DufetelleMath/MathematicalFinance/VarianceClockCausalKernel.lean) · [Inverse du retour normalisé](../DufetelleMath/MathematicalFinance/VarianceClockCausalL2Inverse.lean) | La borne de couplage sur le préfixe se transmet au différentiel, puis à son extension de L² vers les courbes continues. Le noyau de Riesz est conjointement mesurable, uniformément borné par section en L² et nul pour une perturbation postérieure à la date de mesure. L’inverse borné du retour normalisé sur L² s’obtient à partir de l’inverse en coordonnées exponentielles sur les courbes continues et coïncide avec celui-ci sur les courbes continues. |
| Théorème 50.1, équation rétrograde et risque recalibré | [Jacobiens en normes uniforme et L²](../DufetelleMath/MathematicalFinance/VarianceClockJacobian.lean) · [Adjoint de prix](../DufetelleMath/MathematicalFinance/VarianceClockBackwardAdjoint.lean) · [Taylor en espérance](../Foundations/MeasureTheory/ExpectedPayoffTaylor.lean) | Le jacobien complet de la cible de variance a pour diagonale `2uM`. La transposition de la partie intégrale, à noyau conjointement mesurable, donne l’équation rétrograde avec l’intégrale sur `[e,T]` et une unique solution L² pour chaque second membre L². Un différentiel de prix en hauteur borné dans L² et les deux restes quadratiques locaux donnent l’adjoint du prix recalibré et son reste quadratique en norme uniforme. Le passage du développement des chemins à celui de l’espérance est prouvé sous les budgets pondérés. |
| Théorème 50.1, variation du prix lisse sur le driver commun | [Reste de trajectoire](../DufetelleMath/MathematicalFinance/VarianceClockHeightPathRemainder.lean) · [Différentiel du prix](../DufetelleMath/MathematicalFinance/VarianceClockSmoothPathPrice.lean) | Le reste de la réponse du flot de Lamperti est contrôlé dans la norme du supremum par l’occupation totale du facteur. Pour un paiement borné sur les chemins de Lamperti, de différentielle continue et uniformément bornée et de reste quadratique uniforme, le prix a pour dérivée l’espérance de l’action du différentiel du paiement sur la réponse linéaire. Sa norme est contrôlée par la norme L² du choc en hauteur et le reste est quadratique en norme uniforme. Les seconds et quatrièmes moments du facteur aux dates fixes fournissent les budgets utilisés ici. |
| Théorème 50.1, prix lisse recalibré sur les fixings physiques | [Fixings et Taylor](../DufetelleMath/MathematicalFinance/VarianceClockGridPayoff.lean) · [Raccord sur driver commun](../DufetelleMath/MathematicalFinance/VarianceClockCalibratedSmoothPathPrice.lean) · [Adjoint du prix physique](../DufetelleMath/MathematicalFinance/VarianceClockPhysicalGridPriceAdjoint.lean) | La composition de l’inverse de Lamperti avec les évaluations aux dates de fixing conserve les budgets de Taylor d’un paiement lisse borné. Pour la famille vérifiant l’EDS du log-spot avec un départ essentiellement borné, le prix du paiement sur toute grille finie a un adjoint L² pour la cible de variance réalisée pondérée. Son terme source est le différentiel du prix en hauteur, son risque est l’unique solution de l’équation rétrograde et le reste est quadratique en norme uniforme. |
| Théorème 50.1, scores du transport gaussien non linéaire | [Densité et premier score](../DufetelleMath/MathematicalFinance/NonlinearGaussianTransportScores.lean) · [Inverse à terminal fixé](../DufetelleMath/MathematicalFinance/GaussianTerminalParameterInverse.lean) · [Score mixte](../DufetelleMath/MathematicalFinance/GaussianTransportMixedDerivative.lean) | Une borne strictement positive sur le jacobien terminal donne un isomorphisme croissant de la droite et un changement de variable pour le paiement. Le déplacement de l’inverse à terminal fixé est `−Zₖ/J`. Les dérivées ponctuelles de densité sont le premier poids `I(Zₖ/J)` et le poids mixte `I((Zₖₗ+I(Zₖ Zₗ/J))/J)`, sous les identités de dérivées terminales correspondantes. |
| Théorème 50.1, direction gaussienne réservée sur une cellule | [Source cumulée](../Foundations/Analysis/DampedVolterraIntegratedSource.lean) · [Minorant en temps physique](../DufetelleMath/MathematicalFinance/VarianceClockReservedGaussianBound.lean) · [Flot de cellule](../DufetelleMath/MathematicalFinance/VarianceClockReservedGaussianFlow.lean) · [Budget L¹](../DufetelleMath/MathematicalFinance/GaussianTransportScoreL1.lean) | Le flot dissipatif de cellule, avec la direction gaussienne injectée sous forme d’une primitive du taux d’horloge, donne un isomorphisme croissant au terminal. Son jacobien satisfait les deux bornes de (50.2) par changement de variable dans l’horloge, y compris si sa vitesse s’annule. Le poids gaussien `I(b)` est borné en L¹ par la norme L² de `b` et la norme L¹ de sa pente. |
| Théorème 50.1, projection gaussienne et prix borélien sur une cellule | [Réserve gaussienne](../Foundations/Probability/GaussianTerminalProjection.lean) · [Limite de lois gaussiennes](../Foundations/Probability/GaussianLawConvergence.lean) · [Scores du produit](../DufetelleMath/MathematicalFinance/RelativeProductScores.lean) · [Reste de prix borélien](../DufetelleMath/MathematicalFinance/GaussianTransportBorelRemainder.lean) | La projection de chaque coordonnée d’un processus gaussien sur une coordonnée terminale centrée fournit une gaussienne standard indépendante du résidu entier, avec spécialisation au brownien sur une horloge déterministe. Les lois gaussiennes scalaires passent à la limite dans L². Pour un produit fini de densités, les premiers scores relatifs s’additionnent et le second score inclut les termes croisés. Sur un segment normalisé, deux variations absolument continues et un budget L¹ uniforme sur la seconde variation de densité donnent le reste de prix `‖paiement‖∞ · budget / 2` pour tout paiement borélien borné. |
| Théorème 50.1, décomposition des intégrales d’Itô à coefficients gelés | [Limite conjointe dans L²](../Foundations/Probability/GaussianProcessL2Convergence.lean) · [Famille gaussienne d’Itô](../DufetelleMath/MathematicalFinance/DeterministicItoGaussianProcess.lean) · [Gaussienne réservée et chemins continus](../DufetelleMath/MathematicalFinance/DeterministicItoGaussianReserve.lean) | Les intégrales à coefficients déterministes, mesurables et bornés, sont conjointement gaussiennes pour toute famille de coefficients et de dates. Les approximations par moyennes de cellule sont des combinaisons linéaires du driver, et la convergence L² préserve leurs lois gaussiennes. La covariance de la réserve terminale avec une date intermédiaire est l’intégrale du produit des deux coefficients jusqu’à cette date. Le résidu possède une version à chemins continus mesurable et indépendante de la réserve standard. |
| Théorème 50.1, réserves gaussiennes sur une grille de cellules | [Projection orthogonale finie](../Foundations/Probability/GaussianOrthogonalReserves.lean) · [Réserves de la famille d’Itô](../DufetelleMath/MathematicalFinance/DeterministicItoGaussianReserves.lean) · [Chargements de l’horloge par cellule](../DufetelleMath/MathematicalFinance/VarianceClockCellGaussianReserves.lean) | Sur des cellules disjointes d’une horloge déterministe de masse strictement positive par cellule, le vecteur des réserves a la loi produit des gaussiennes standard et est indépendant des chemins résiduels. Chaque bruit d’Itô cellulaire ne contient que sa propre coordonnée réservée. Son coefficient à la date considérée est l’intégrale du produit de la hauteur et de la vitesse de l’horloge sur le préfixe de la cellule, divisée par la racine de la masse de la cellule. |
| Théorème 50.1, densité des fixings conditionnels | [Transition d’une cellule](../DufetelleMath/MathematicalFinance/GaussianTransportTransitionDensity.lean) · [Produit sur la grille](../DufetelleMath/MathematicalFinance/GaussianTerminalGridDensity.lean) · [Loi jointe avec les données gelées](../DufetelleMath/MathematicalFinance/GaussianFixingsBackgroundDensity.lean) | La mesure image d’une réserve standard a la densité terminale obtenue par changement de variable. Lean compose les transitions dépendant des fixings précédents et vérifie le produit de leurs densités sur la grille entière. Lorsque le vecteur standard est indépendant des données gelées, la même formule donne la densité jointe relativement au produit de la loi de ces données et de la mesure de Lebesgue des fixings. |
| Théorème 50.1, reste de prix borélien sur la grille | [Taylor sous densité](../Foundations/Analysis/IntegratedDensityTaylor.lean) · [Prix borélien des fixings](../DufetelleMath/MathematicalFinance/GaussianGridBorelPrice.lean) | Le prix d’un paiement borélien borné, qui peut aussi dépendre des données gelées, se développe en intégrant le premier score total du produit des densités. Le second terme relatif inclut les produits des premiers scores des cellules distinctes. L’absolue continuité des deux chemins de densité et une borne L¹ sur la seconde variation donnent un reste au plus égal à la moitié du budget multipliée par la borne du paiement. |
| Théorème 50.1, moments du jacobien terminal inverse | [Moyenne temporelle et moments positifs](../Foundations/Probability/PositiveOccupationAverage.lean) · [Horloge et jacobien inverse](../DufetelleMath/MathematicalFinance/VarianceClockJacobianMoments.lean) | Le minorant polynomial (50.2) contrôle le jacobien inverse par la somme de la racine de la masse de l’horloge et de son inverse, avec les coefficients de la borne. Jensen et Fubini transmettent les moments positifs et négatifs des tranches à la masse. Pour des tranches exp–OU à variance logarithmique uniformément bornée, une pondération de corrélation mesurable bornée et minorée transmet ainsi tous les moments positifs finis au jacobien inverse. |
| Théorème 50.1, gel du facteur sur l’espace produit | [Martingale et indépendance sur le produit](../Foundations/Probability/IndependentProductFactor.lean) · [Limites sur les fibres](../Foundations/MeasureTheory/ProductFiberConvergence.lean) · [Itô effectif à énergie finie](../DufetelleMath/MathematicalFinance/FrozenFactorItoFiberLaw.lean) | Révéler le facteur indépendant au temps zéro préserve les identités martingales du driver. Les limites des sommes canoniques et des troncatures identifient les véritables intégrales effectives aux intégrales à coefficients déterministes pour presque toute fibre du facteur, simultanément sur tous les temps pour une famille dénombrable de contrôles. La borne des intégrandes peut dépendre de la fibre. Si la loi d’une réserve est constante sur les fibres et qu’elle est indépendante de son résidu sur chacune, elle est indépendante du couple formé par le facteur et le résidu. |
| Théorème 50.1, réserves conditionnelles de l’Itô effectif et transport mesurable | [Décomposition sur le produit](../DufetelleMath/MathematicalFinance/FactorItoConditionalReserves.lean) · [Flot terminal mesurable](../DufetelleMath/MathematicalFinance/VarianceClockConditionalTerminalFlow.lean) | Pour des coefficients réservés orthogonaux après gel du facteur, les réserves des intégrales effectives sont indépendantes du couple facteur et chemins résiduels. Chaque chargement est la covariance conditionnelle calculée par l’isométrie bilinéaire. Pour une famille mesurable de données continues de cellule, le flot de Lamperti donne des transports terminaux, inverses, jacobiens et densités conjointement mesurables, avec le minorant (50.2). |
| Théorème 50.1, densité des fixings du flot et moments des scores | [Équations cellulaires de Lamperti](../DufetelleMath/MathematicalFinance/LampertiFixingsConditionalDensity.lean) · [Moments des scores non linéaires](../DufetelleMath/MathematicalFinance/GaussianTransportScoreMoments.lean) | Une trajectoire qui satisfait les équations de cellule avec un vecteur de réserves indépendant du fond a la densité produit des transports de Lamperti. L’identification suit de l’unicité dissipative sur chaque cellule et de la récurrence des fixings. Les expressions exactes des premier et second scores mixtes préservent les moments de tout ordre fini lorsque les jets terminaux requis et le jacobien inverse ont ces moments. |
| Théorème 50.1, loi conditionnelle des fixings effectifs | [Incréments d’Itô](../DufetelleMath/MathematicalFinance/FiniteEnergyItoCellIncrements.lean) · [Réserves sur les cellules](../DufetelleMath/MathematicalFinance/FactorVarianceClockCellReserves.lean) · [Restriction de l’équation globale](../DufetelleMath/MathematicalFinance/GlobalLampertiFixingsDensity.lean) · [Loi des fixings sur le produit](../DufetelleMath/MathematicalFinance/FactorLampertiFixingsDensity.lean) | L’intégrale à énergie finie portée par une cellule égale l’incrément du bruit global sur cette cellule. Le gel du facteur donne à cet incrément un chargement unique, calculé avec l’horloge partielle pondérée. La réserve vectorielle est indépendante du facteur et des résidus continus joints. Après changement d’origine du temps dans l’équation globale de Lamperti, l’unicité dissipative identifie la loi jointe du fond et des fixings au produit des densités terminales. Le bruit corrélé mesurable en le facteur est inclus dans le fond. La preuve suppose les certificats d’Itô des intégrandes de cellule, une horloge continue strictement positive et un état initial mesurable en le facteur. Les budgets de dérivation en hauteur restent à établir pour le prix borélien. |
| Théorème 50.1, réserves communes aux directions | [Famille de bruits d’Itô sur les cellules](../DufetelleMath/MathematicalFinance/FactorVarianceClockCellReserves.lean) | Une même réserve terminale normalisée sert à une famille dénombrable de hauteurs, avec indépendance jointe du facteur et de tous les résidus. Les égalités d’incrément valent simultanément sur chaque cellule. Pour une famille finie, toute combinaison réelle conserve la réserve, et son chargement est l’intégrale de la hauteur combinée contre l’horloge partielle. Les certificats des intégrales de base sont des entrées. |
| Théorème 50.1, différentiabilité jointe du transport réservé | [Composition sur les chemins](../Foundations/Analysis/ContinuousPathComposition.lean) · [Flot et équations de variation](../DufetelleMath/MathematicalFinance/DissipativeLampertiSmoothFlow.lean) · [Horloge réservée](../DufetelleMath/MathematicalFinance/VarianceClockReservedGaussianSmooth.lean) | La composition par un profil scalaire de classe `Cⁿ` conserve cet ordre en norme uniforme sur les chemins. La linéarisation de l’équation intégrale en l’état est inversible pour tout coefficient continu. Le théorème implicite donne la régularité jointe en la hauteur et en la gaussienne réservée, y compris pour une entrée additive qui dépend de la hauteur. La première variation et la dérivée d’une réponse linéaire satisfont des équations à dissipation commune. Pour une source continue intégrée en temps, la variation est bornée par la variation totale de cette source. Les bornes probabilistes des jets et la dérivation du prix borélien restent à établir. |
| Théorème 50.1, jets du flot réservé | [Variations du flot](../DufetelleMath/MathematicalFinance/DissipativeLampertiSmoothFlow.lean) · [Choc affine de hauteur](../DufetelleMath/MathematicalFinance/VarianceClockReservedGaussianSmooth.lean) · [Budgets et moments spatiaux](../DufetelleMath/MathematicalFinance/VarianceClockReservedSpatialJets.lean) | Les trois dérivées effectives en la réserve satisfont le même bloc de Volterra dissipatif. La première est bornée par `u₊√A`. Les deux suivantes sont bornées par des polynômes en `√A` et en l’occupation du facteur, uniformes en l’état entrant et la réserve. Les moments finis de ces horloges se transmettent aux jets spatiaux. Les moments positifs et inverses de l’horloge contrôlent le jacobien inverse. Pour un choc affine, les équations des jets effectifs en hauteur et de sa première dérivée gaussienne ont les forçages explicites du manuscrit. Restent les enveloppes stochastiques des jets comprenant deux dérivées en hauteur et le passage à la dérivation du prix. |
| Théorème 50.1, budgets directionnels des scores | [Équation mixte](../DufetelleMath/MathematicalFinance/DissipativeLampertiSmoothFlow.lean) · [Budgets calendaires](../DufetelleMath/MathematicalFinance/LampertiDirectionalBudgets.lean) · [Scores et enveloppes](../DufetelleMath/MathematicalFinance/GaussianTransportDirectionalScores.lean) | Un profil physique de classe `C⁴` donne une dérive transformée de classe `C³`. La variation mixte vérifie l’équation obtenue par dérivation de la première réponse et conserve sa dissipation. Cauchy–Schwarz en temps sépare la norme `L²(dt)` de la direction dans les sources de la variation en hauteur et de sa dérivée gaussienne. Le premier score a un budget `L¹` linéaire en la norme `L²` d’une enveloppe des jets. Le score mixte a un budget proportionnel au produit des normes `L⁴` des enveloppes directionnelles. Les coefficients des enveloppes ont tous les moments finis et peuvent dépendre des bruits directionnels. Les enveloppes uniformes des jets du flot effectif et leur passage par les densités de la grille restent à certifier. |
| Théorème 50.1, reste sous la loi effective | [Régularité des densités terminales](../DufetelleMath/MathematicalFinance/GaussianTerminalSmoothInverse.lean) · [Reste intégré](../Foundations/Analysis/IntegratedDensityTaylor.lean) · [Grille gaussienne](../DufetelleMath/MathematicalFinance/SmoothGaussianFixingPrice.lean) | Un transport terminal conjointement C³ à jacobien positif donne une densité C² en les paramètres et le terminal. Pour les fixings successifs, la densité produit est conjointement mesurable et ses profils en le paramètre sont C² à fixings fixés. Le changement de mesure identifie le premier terme et le budget de seconde variation par les scores relatifs sous la loi effective de chaque paramètre. Le reste de prix d’un payoff borélien borné est contrôlé par la moitié de ce budget multipliée par la borne du payoff. Le budget uniforme des scores effectifs du modèle reste à certifier. |
| Théorème 50.1, scores exacts et norme des directions | [Dérivées de densité](../DufetelleMath/MathematicalFinance/GaussianTerminalSmoothScores.lean) · [Bruit d’Itô](../DufetelleMath/MathematicalFinance/VarianceClockItoNoise.lean) · [Budgets des jets](../DufetelleMath/MathematicalFinance/LampertiDirectionalBudgets.lean) · [Enveloppes de grille](../DufetelleMath/MathematicalFinance/GaussianTransportDirectionalScores.lean) | Sur une droite de contrôles, les deux dérivées de densité s’expriment par les dérivées partielles effectives du transport terminal. Le premier jet de hauteur et sa dérivée gaussienne ont une enveloppe commune formée du supremum du choc additif et de son énergie calendaire. Le vrai bruit d’Itô recentré au début d’une cellule a une norme `L²` bornée par `4√m` fois la norme calendaire du choc, sous une borne uniforme `m` de l’espérance du facteur. La grille conserve les enveloppes de premier et second ordre en incorporant les produits croisés. L’identification stochastique uniforme des coefficients de ces enveloppes reste à établir pour le flot du modèle. |
| Théorème 50.1, dérivées mixtes supérieures | [Équations des jets](../DufetelleMath/MathematicalFinance/VarianceClockHigherHeightJets.lean) · [Moments d’occupation pondérée](../Foundations/Probability/PositiveOccupationAverage.lean) · [Premier score](../DufetelleMath/MathematicalFinance/VarianceClockFirstScoreBudget.lean) | Les dérivées effectives de types hauteur–hauteur, hauteur–hauteur–réserve et hauteur–réserve–réserve ont la même dissipation que les premières variations. Les sources utilisent `2ukV` et `2k²V`, et les deux ordres du premier jet mixte coïncident. Pour un poids calendaire non négatif, les moments uniformes des tranches contrôlent l’occupation pondérée avec la masse du poids comme échelle. En particulier, la norme `L⁴` de la racine de l’occupation `k²V` est linéaire en `‖k‖L²(dt)` sous une borne uniforme du second moment du facteur. Des budgets de jets de premier ordre satisfaisant ces conditions donnent la borne `L¹` du premier score, uniforme dans la direction. Restent le contrôle des sources des jets mixtes puis l’assemblage pour les scores des fixings effectifs. |
| Théorème 50.1, budgets des jets supérieurs | [Jets du flot effectif](../DufetelleMath/MathematicalFinance/VarianceClockHigherHeightJets.lean) · [Bruit L⁴ recentré](../DufetelleMath/MathematicalFinance/VarianceClockItoFourthNoise.lean) · [Enveloppe L⁴](../DufetelleMath/MathematicalFinance/VarianceClockFirstScoreBudget.lean) | Les trois jets calculés sur le flot sont bornés sur toute la cellule par des polynômes explicites en occupation et en budgets de variations inférieures. Le regroupement des produits donne des bornes quadratiques pour `Zₖₖ` et `ZₖₖG` et linéaire pour `ZₖGG`. Le supremum recentré du vrai bruit admet une borne `L⁴` linéaire en `‖k‖L²(dt)`. Le bruit, la norme calendaire et la racine de l’occupation pondérée donnent ensemble une enveloppe `L⁴` de même ordre. Le raccord conjoint aux transports conditionnels de la grille reste à certifier. |
| Théorème 50.1, prix borélien sous enveloppes communes | [Enveloppes uniformes](../Foundations/Probability/UniformFiniteMomentEnvelope.lean) · [Scores tirés en arrière](../DufetelleMath/MathematicalFinance/GaussianTerminalSmoothScores.lean) · [Prix borélien de la grille](../DufetelleMath/MathematicalFinance/SmoothGaussianFixingUniformPrice.lean) | Une enveloppe commune sur les cellules et les directions donne un budget intégré linéaire pour le premier score et quadratique pour le second. La dérivée de la densité produit intègre les termes croisés. Sur l’espace qui engendre les fixings, l’inverse de la carte terminale retrouve la réserve de la cellule. Les scores se calculent alors sur les jets de la carte en cette réserve et à historique fixé. Pour un payoff borélien borné, les budgets des scores transportés donnent un reste quadratique uniforme pour la famille. Restent la vérification uniforme de toutes les enveloppes pour la grille du modèle et le raccord à l’adjoint de recalibration. |
| Théorème 50.1, famille physique de fixings | [Droite de hauteurs](../DufetelleMath/MathematicalFinance/ActualVarianceClockFixingLine.lean) · [Cartes terminales lisses](../DufetelleMath/MathematicalFinance/SmoothVarianceClockConditionalTerminalFlow.lean) · [Horloges positives](../DufetelleMath/MathematicalFinance/FactorVarianceClockCellReserves.lean) | Les deux bruits effectifs de la base engendrent les bruits de tout le segment affine avec la même réserve standard indépendante du fond, par linéarité. La densité instantanée de l’horloge peut s’annuler pourvu que l’occupation de chaque cellule soit positive. Une extension lisse du paramètre préserve une bande positive et coïncide localement aux extrémités avec la droite physique. Les cartes terminales conjointement mesurables et C³ représentent les fixings des vrais chemins sur le segment par restriction et unicité de l’équation. Les certificats d’Itô des intégrales de base sont fournis. Les enveloppes de leurs scores et l’adjoint borélien restent à établir. |
| Théorème 50.1, enveloppes des jets terminaux | [Référence affine locale](../DufetelleMath/MathematicalFinance/VarianceClockTerminalJetTransfer.lean) · [Enveloppes en moments](../DufetelleMath/MathematicalFinance/VarianceClockPhysicalScoreEnvelopes.lean) · [Linéarité du premier score](../DufetelleMath/MathematicalFinance/VarianceClockLinearCellScore.lean) | Les dérivées terminales utilisées dans les scores sont les évaluations des jets d’un flot affine local à la hauteur courante. Les cinq réponses directionnelles satisfont les budgets communs issus de l’occupation et du bruit. Les coefficients polynomiaux ont tous les moments finis sous les budgets du facteur, et le jacobien inverse est contrôlé par le minorant positif de la réserve. À prix entrant et flot de base fixés, le premier score est linéaire en la hauteur et en son bruit additif. La borne de prix du segment utilise les scores seulement entre les deux contrôles physiques. L’assemblage de toutes les cellules sous le fond commun et la linéarité du prix intégré restent à certifier. |
| Théorème 50.1, prix à partir des jets par cellule | [Chemins conditionnels effectifs](../DufetelleMath/MathematicalFinance/ActualVarianceClockFixingLine.lean) · [Enveloppes des huit jets](../DufetelleMath/MathematicalFinance/VarianceClockPhysicalScoreEnvelopes.lean) · [Prix borélien](../DufetelleMath/MathematicalFinance/GaussianFixingTerminalJetPrice.lean) | Le chemin de cellule conserve l’intégrale de référence normalisée et les deux bases de bruit recentré. Le facteur, l’occupation et le bruit se transportent entre le calendrier et le temps écoulé de la cellule. Les jets des transports mesurables sont conjointement mesurables. Les huit enveloppes d’une cellule réservée découlent de son équation affine locale et des moments d’occupation indiqués. Des budgets de taille L⁴ propres à chaque cellule suffisent au reste quadratique sous la loi de grille. Les hypothèses stochastiques doivent encore être assemblées pour toutes les directions du modèle. |
| Théorème 50.1, reste borélien sur les fixings effectifs | [Prix du modèle](../DufetelleMath/MathematicalFinance/ActualVarianceClockFixingPrice.lean) · [Moments et bruit de cellule](../DufetelleMath/MathematicalFinance/VarianceClockFixingCellOccupation.lean) | Sous les certificats des intégrales d’Itô, les moments uniformes des tranches du facteur, les moments inverses de l’horloge et le budget L⁴ du choc total recentré, le prix borélien des véritables fixings a un reste quadratique en la norme calendaire L² de la direction. Chaque direction a son propre fond conditionnel, construit avec les mêmes réserves normalisées. Restaurer le chargement d’une réserve au résidu du choc retrouve exactement le bruit physique de la cellule. La linéarité entre directions du terme intégré reste nécessaire à l’adjoint. |
| Théorème 50.1, linéarité des scores effectifs et adjoint | [Scores des fixings effectifs](../DufetelleMath/MathematicalFinance/ActualVarianceClockFixingPrice.lean) · [Dérivé de prix et adjoint](../DufetelleMath/MathematicalFinance/VarianceClockPriceScoreAdjoint.lean) | Des droites de même hauteur et de même bruit de base ont le même chemin à la référence. Leurs premiers scores respectent les combinaisons linéaires de hauteur et de bruit total sur la loi commune. Le score intégré sur une boule admissible se prolonge en une application linéaire bornée pour la norme calendaire L². L’équation rétrograde donne l’unique sensibilité L² du prix recalibré lorsque la calibration vérifie ses hypothèses de différentiabilité, de causalité et de reste. |
| Théorème 50.1, adjoint borélien des fixings effectifs | [Adjoint du modèle sur la grille](../DufetelleMath/MathematicalFinance/ActualVarianceClockCalibratedBorelAdjoint.lean) | Les chemins physiques certifiés et le payoff borélien borné alimentent directement l’équation rétrograde de la calibration. Chaque petite direction admissible choisit une droite physique, les réserves et le contrôle de base sont communs, et les chocs totaux vérifient les combinaisons linéaires requises presque partout. Le modèle ainsi certifié donne le différentiel de prix en hauteur et l’unique adjoint recalibré en L², avec reste quadratique. |
| Théorème 51.1 et §52.1, deux courbes trigonométriques | [Rang et coupon](../DufetelleMath/MathematicalFinance/TwoCurveFourierMarket.lean) | La carte réelle-linéaire de deux primes admet l’inverse explicite lorsque la moyenne du facteur dépasse le module de l’harmonique doublée. Lean vérifie son minorant en norme, les trois termes harmoniques du coupon et sa constante de Lipschitz. La borne d’énergie, la loi et la calibration sur la courbe entière restent à assembler. |
| §52.1, récurrence de Picard finie | [Budget par ligne](../Foundations/Analysis/MomentPicardBudget.lean) | L’équation de moments de type Volterra donne une borne d’ordre `tⁿ` avec le facteur `H/n` et les sommes par ligne. L’erreur porte sur la troncature finie et suit le moment sous la dernière intégrale. Le générateur différentiel agit exactement sur les tests Fourier–CIR, et sa table de décalages est certifiée pour tout support fini des coefficients du levier. L’identité faible d’Itô et le calcul complet à coefficients intervalles restent à relier. |
| §52.1, polynômes rationnels et résidu | [Picard rationnel](../Foundations/Analysis/RationalMomentPicard.lean) · [Erreur de coupon](../DufetelleMath/MathematicalFinance/CertifiedSkeletonBounds.lean) | Évaluer les polynômes de Picard rationnels donne les itérés de l’équation intégrale. La primitive des coefficients est exécutable. La borne de prix cumule l’erreur d’oracle et le résidu de courbe multiplié par les constantes de stabilité et de Lipschitz. |
| §§52.1–52.2, générateur et résidu de Bernstein | [Table du générateur](../DufetelleMath/MathematicalFinance/FourierMomentGenerator.lean) · [Budget de Bernstein](../Foundations/Analysis/BernsteinResidualBudget.lean) | Les dérivées du test complexe donnent les quatre contributions du générateur, y compris le coefficient nul du moment inférieur à l’ordre zéro. Lean prouve la conversion par rapports binomiaux et contrôle uniformément le résidu en norme sur l’intervalle unité. Le vérificateur à coefficients rationnels est exécutable et ses exemples acceptent le budget exact puis rejettent un seuil inférieur au plus grand coefficient. [Tests Lean](../Examples/V13FallbackSearch.lean) |
| §§52.2 et 52.6, contrôle du repli | [Squelette](../DufetelleMath/MathematicalFinance/CertifiedSkeletonBounds.lean) · [Queue de Poisson](../Foundations/Probability/PoissonMixtureTail.lean) · [Résidu uniforme](../Foundations/Analysis/TimeGridResidual.lean) · [Recherche finie](../Foundations/Analysis/DenseResidualSearch.lean) | L’incrément exact CIR annule le terme de moyenne constant et expose la correction de dérive. La racine carrée garde son module jusqu’à zéro. Les deux absorptions quartiques donnent les constantes du manuscrit. La CDF de tout mélange positif à poids de Poisson est encadrée par troncature, avec une queue géométrique explicite. Les modules de continuité propagent le résidu des nœuds à toute la bande. La recherche rationnelle est saine et finit par accepter sous la densité des essais et la convergence des oracles supérieurs. Le couplage stochastique, la densité physique et la cubature restent à formaliser. [Tests Lean](../Examples/V13FallbackSearch.lean) |
| §53.3, paiement résiduel | [`OneFixingClosedProgram.residualWidth_minimum`](../DufetelleMath/MathematicalFinance/OneFixingResidualWidth.lean) | Le minimum de l’oscillation des prix de `H - λ·f` augmentée du coût des largeurs est atteint et égale le pire diamètre. L’expression résiduelle est une véritable espérance sous la même loi de marché. |
| §53.3, certificat exact du programme fermé | [`RationalData.verifyExact_isLUB`](../DufetelleMath/MathematicalFinance/OneFixingExactCertificate.lean) et `exists_verified_exact` | La faisabilité primale, la domination duale et l’égalité des valeurs sont vérifiées par fractions exactes. Tout certificat accepté donne le supremum physique sous ancre stricte. Un couple de certificats existe pour les données rationnelles avec ancre stricte, même réelle. Les multiplicateurs réels donnent directement les positions du portefeuille signé de (14). |
| Proposition 53.3 | [`MarketInformation.oneFixing_witness_bound`](../DufetelleMath/MathematicalFinance/MarketWitnessReuse.lean) et `regret_le` | Le facteur calculable de mélange recycle deux lois physiques sur tout ensemble concurrent. Deux ensembles de bornes donnent le certificat déterministe de regret. |
| §§55 et 58, ajustement de parité | [`AffineLeastSquares.verify_sound`](../Foundations/Optimization/AffineLeastSquares.lean) et [`ArchivedSPXParity.optimal`](../Examples/ArchivedSPXParity.lean) | Les 36 estimations du forward et de l’actualisation satisfont exactement les deux équations normales sur les cinq strikes connus. La preuve compare l’ajustement à tous les coefficients affines réels. |
| Théorème 54.1, extrema à prix exacts | [`OneFixingMarket.exact_grid_butterfly_extrema`](../DufetelleMath/MathematicalFinance/ButterflyPricing.lean) | Pour une grille et une description affine vérifiée, Lean déduit l'infimum et le supremum physiques des deux LP compacts. La loi de référence et les capacités se déduisent des prix de puts et d'une loi admissible par projection. La génération de la description depuis tous les contrats reste ouverte. |
| Théorème 54.1, plusieurs cassures et sommets partagés | [`FragmentedButterflyGrid.exact_price_extrema`](../DufetelleMath/MathematicalFinance/FragmentedButterflyGrid.lean) et `exists_verified_optima` | Pour une grille de vanilles exactes et un spline de référence donné comme portefeuille, le sélecteur construit les fragments de tout résidu affine entre ses cassures. À chaque cassure, une colonne utilise la valeur ponctuelle et deux colonnes utilisent les limites latérales. Les charges consomment les mêmes masses de sommets dans toutes les cellules voisines. Lean identifie les deux extrema physiques et établit l’existence de certificats rationnels pour les données rationnelles. [`exact_price_extrema_of_putSpline`](../DufetelleMath/MathematicalFinance/ButterflySplineExtrema.lean) construit le portefeuille à partir du spline et utilise son prix intégral dans la formule. |
| Théorème 54.1, projection et réalisation | [`projectOpenCells_atom_eq_putButterfly`](../DufetelleMath/MathematicalFinance/OneFixingCellProjection.lean) et [`ButterflyColumns.exists_realization_close`](../DufetelleMath/MathematicalFinance/ButterflyColumns.lean) | La projection des cellules préserve les puts et restitue la masse de chaque butterfly au sommet. Toute allocation faisable des colonnes se réalise à une précision arbitraire sur de vraies lois admissibles, avec moyenne et puts conservés exactement. |
| Théorème 54.1, certificat du programme de masses | [`ButterflyBudget.verifyOptimum_sound_real`](../Foundations/Optimization/ButterflyBudget.lean) | Un certificat rationnel accepté donne un optimum pour les masses réelles. Les charges des cellules voisines sont cumulées sur les mêmes sommets. [Un couple rationnel primal-dual existe](../Foundations/Optimization/ButterflyRationalOptimum.lean) pour les données rationnelles avec capacités non négatives et colonnes normalisées. |
| Corollaire 54.2 et équation (16) | [`IndependentGrid.exact_price_diameter`](../DufetelleMath/MathematicalFinance/ButterflyIndependentGrid.lean) et `worst_revealed_diameter` | Lean construit les fragments d’un saut inclus et d’une cassure de put. À prix exacts, le diamètre est la somme des contributions de quatre strikes pour les cellules sans sommet partagé. Avec des fourchettes initiales compatibles, le pire diamètre après révélation exacte est le supremum du prix du paiement atomique pondéré. |
| §56.1, équation (16) | [`measure_eq_of_put_curve`](../DufetelleMath/MathematicalFinance/PutCurveDeterminesLaw.lean) et `sameMarginalDiameter_eq_supremum_exact_quotes` | Les différences à droite des prix de puts restituent la fonction de répartition, y compris les atomes aux strikes. La révélation exacte des deux courbes de puts sélectionne exactement les couples à marginales communes et donne le diamètre de dépendance du manuscrit. |
| §56.4, équation (17) | [`TransportProgram.exists_feasible_of_laws`](../DufetelleMath/MathematicalFinance/TransportPhysicalBound.lean), `verifyUpper_sound_for_laws` et [`transport_objective_le_dual`](../DufetelleMath/MathematicalFinance/TransportDualBound.lean) | Les lois physiques compatibles fournissent un vecteur faisable. La matrice conserve les prix et les marginales communes et utilise le budget (4b+2h). Les certificats rationnels s'appliquent aux prix réels, y compris les limites latérales et les colonnes de pente des queues. |
| §56.4, vérificateur de bornes | [`verifyUpper_sound_real`](../Foundations/Optimization/RationalCertificate.lean) | Les tests rationnels de faisabilité et de borne supérieure sont exécutables. Une borne supérieure acceptée s'applique à tout vecteur réel admissible. Les intervalles peuvent avoir une borne infinie ou deux extrémités égales. |
| §56.2 et §58.6, lois discrètes | [`IsRationalLaw.toMeasure`](../Foundations/Probability/RationalFiniteLaw.lean), [`RationalTwoTimeLaw.martingale`](../Foundations/Probability/RationalTwoTimeLaw.lean) | Les masses rationnelles normalisées donnent une mesure de probabilité. Les équations de lignes donnent la véritable espérance conditionnelle et la martingale Mathlib. Les marginales sont des mesures images. |
| §56.4, contraintes de marché | [`RationalTwoTimeMarket.verify_sound`](../DufetelleMath/MathematicalFinance/RationalTwoTimeMarket.lean) et `verifyPriceBounds_sound` | Le témoin accepté est martingal et respecte les cotations sous sa mesure. Le double certificat borne uniformément les prix des arbres admissibles sur les grilles prescrites. |
| §§56 et 58, témoins sur listes de chemins | [`RationalPathTree.verifyNormalizedMarket_sound`](../DufetelleMath/MathematicalFinance/RationalPathTree.lean), `normalized_of_verifyNormalizedMarket` et `verifyCommonMarginals_sound` | Le vérificateur calcule la martingalité, les 22 puts et les prix sur les chemins fournis. Les lois associées sont non négatives presque sûrement, de moyenne un aux deux fixings. Les marginales sont comparées comme mesures images, après agrégation des chemins de même valeur terminale. |
| §56.4, compilation des contrats | [`RationalCutGrid.partition`](../Foundations/MeasureTheory/RationalCutGrid.lean), [`ThresholdPayoff.compatible_of_verifyPieces`](../DufetelleMath/MathematicalFinance/ThresholdPayoff.lean) et [coefficients des puts](../DufetelleMath/MathematicalFinance/TransportPutPieces.lean) | Une grille rationnelle croissante depuis zéro partitionne le demi-axe, y compris la queue. Lean vérifie que chaque branche des contrats conserve ses valeurs réelles sur les cellules physiques. |
| §56.4, vérification des colonnes | [`TransportProgram.verifyTransportUpper_eq`](../DufetelleMath/MathematicalFinance/TransportProgram.lean) | Pour les chemins, le calcul du résidu utilise les trois lignes de bilan concernées et les lignes de signaux. Lean prouve son identité avec le contrôle de toute la matrice. |
| §56.4, équation (18) | [`TwoFixingHedge.Instance.price_bound`](../DufetelleMath/MathematicalFinance/TwoFixingHedgeCertificate.lean) | Le vérificateur déduit les pièces affines des puts, de la stratégie et du contrat. Il vérifie la domination sur tous les rectangles, les deux côtés des seuils et les pentes des queues. L’intégration sous la martingale annule le gain de la position bornée. Le coût affiché est exactement celui des positions signées. |
| Théorème 56.1 | [`TwoTimeCellMoments.compress_partition_laws`](../DufetelleMath/MathematicalFinance/TwoTimeCellLaws.lean) | Pour un ou plusieurs modèles, les intégrales de masse et de premier moment satisfont les contraintes strictes, et tout tableau admissible se reconstruit en une martingale réelle finie. La compression préserve toutes les espérances compatibles et l'égalité des lois marginales entre modèles. |
| Théorème 56.1, reconstruction barycentrique | [`atomMass_sum` et `atomMass_moment`](../Foundations/MeasureTheory/BarycentricWeights.lean) | Deux points ordonnés conservent la masse et le premier moment avec des poids non négatifs. Le cas de deux points identiques et la linéarité de la masse haute sont couverts. |
| Lemme 56.2, réduction des faces | [`reduce_rationalPolyhedron_strictFaces`](../Foundations/Optimization/RationalFaceApproximation.lean), [`exists_rat_isMaxOn_rationalPolyhedron`](../Foundations/Optimization/RationalPolyhedronOptimum.lean) et [`verifyUpper_after_faces_sound_real`](../Foundations/Optimization/FaceCertificate.lean) | La fermeture des points physiques réels et rationnels est la face réduite. On peut produire des témoins rationnels physiques à toute précision positive. Un polytope rationnel compact non vide admet aussi un maximiseur rationnel de tout objectif linéaire. |
| §56.3, seuil verrouillé | [`strictDigital_price_eq_zero_of_zero_put`](../DufetelleMath/MathematicalFinance/ZeroPutBoundary.lean) | Des puts nuls au forward immobilisent les deux fixings pour toute loi intégrable du marché indiqué. La digitale stricte au seuil vaut zéro. |

| Proposition 57.1 | [`QuotePolicy.not_guarantees_of_common_box`](../DufetelleMath/MathematicalFinance/AdaptiveQuoteLowerBound.lean) | Dans le régime du manuscrit où le budget ne dépasse pas le nombre d'instruments, une même boîte réalisable fournit une branche sur laquelle deux modèles séparés restent compatibles. La preuve couvre les répétitions de demandes et une graine fixée. |
| Proposition 57.2 | [`ConvexEnvelope.bounds`](../Foundations/Optimization/ConvexEnvelope.lean), [`adaptiveSegments_sound`](../Foundations/Optimization/AdaptiveConvexEnvelope.lean) et [`Table.mark_sound`](../Foundations/Optimization/ConvexEnvelopeTable.lean) | La corde et deux témoins affines encadrent la valeur. Le test aux extrémités et au croisement couvre tout le segment réel. L’algorithme de subdivision produit une couverture vérifiée et termine si l’erreur des nœuds reste strictement inférieure à la tolérance et si les pentes des témoins sont uniformément bornées. |

## Instances effectivement vérifiées

- [Exemple indépendant de put–call](../Examples/CertifiedTwoFixingPrice.lean)
  avec une cotation exacte et un prix certifié de (1/2). Le témoin primal
  atteint ce prix sous sa mesure de probabilité. Le noyau vérifie les deux
  certificats duaux et les refus pour masse négative, masse non normalisée,
  moyenne de ligne incorrecte, cotation hors fourchette, signe dual invalide,
  prix supérieur trop optimiste et pente de queue incorrecte.
- [Exemple à six chemins de la V13, §56.2](../Examples/V13Dependence.lean).
  Les deux tableaux sont martingaux sous leurs mesures respectives. Le
  vérificateur et son théorème établissent l'égalité des deux marginales
  physiques. La différence des vraies espérances du paiement est (1/20).
- [Atome physique du dossier `faces_v13.json`](../Examples/CertifiedTwoFixingPrice.lean).
  L'atome ((1,1)) de masse un passe le contrôle des deux puts à prix nul et
  donne le prix zéro pour la digitale stricte. Le
  [rejeu des faces archivées](../Examples/ArchivedV13Faces.lean) contrôle
  le dual initial, les quatre certificats de suppression et le dual final.
  Une solution relâchée construite à la limite latérale atteint un et
  l'atome physique atteint zéro. Le rejeu Linux des certificats
  versionnés confirme ces deux valeurs, le rejet d’une activation
  préalable des faces et la borne réelle sur la face admissible. Les
  22 déclarations du module utilisent les axiomes standards de Lean.
  La comparaison avec l’archive originale requiert `faces_v13.json`.
- [Témoin SPX du 2 février 2022 à 09 h 39 New York](../Examples/ArchivedSPXWitness.lean),
  échéances du 18 mars et du 14 avril. Les 25 masses d'origine donnent
  une vraie martingale, vérifient les 22 fourchettes retenues et
  reproduisent exactement le prix (9905782283/9506875000).
  Le [certificat continu et la loi qui l’atteint](../Examples/ArchivedSPXDual/ExactFebruaryPrice.lean)
  donnent aussi un maximum physique égal à cette fraction.
- Les témoins primaux des 36 configurations SPX, pour les deux contrats,
  ont été vérifiés à partir de `experiences_v13.json` et de
  `marches_v13.json`. Les six dossiers sont ceux du
  [2 février à 09 h 39](../Examples/ArchivedSPXPrimal/February0939.lean),
  du [25 août à 15 h 45](../Examples/ArchivedSPXPrimal/August1545.lean)
  et [à la clôture](../Examples/ArchivedSPXPrimal/AugustClose.lean),
  puis du 21 septembre à
  [10 h 30](../Examples/ArchivedSPXPrimal/September1030.lean),
  [13 h 30](../Examples/ArchivedSPXPrimal/September1330.lean) et
  [15 h 30](../Examples/ArchivedSPXPrimal/September1530.lean).
  Lean valide 288 lois sur les 8 012 chemins d'origine, avec 144 prix
  individuels et 72 écarts de prix entre des couples aux deux marginales
  communes. Les 22 puts de chaque cas sont normalisés à partir des prix
  archivés. Le [script de rejeu](../scripts/import_v13_spx_witnesses.py)
  vérifie l'empreinte des deux fichiers sources et régénère les données
  Lean.
- Les 216 certificats duaux historiques sont vérifiés en fractions
  exactes. Pour chaque configuration et chaque contrat, ils couvrent
  le prix haut, le prix bas et le plus grand écart à marginales communes.
  Chaque borne s’écarte de son témoin physique d’au plus (1/100000) du
  nominal. Les bornes portent sur toutes les lois martingales
  normalisées compatibles avec les 22 puts de la configuration.
  [Contrats et correction continue](../Examples/ArchivedSPXDual/Common.lean) ·
  [dossiers Lean](../Examples/ArchivedSPXDual/February0939.lean) ·
  [script de rejeu](../scripts/import_v13_spx_duals.py).
- [Deux exemples de butterflies de la V13, §54](../Examples/ButterflyCertificates.lean).
  Les lois du graphique de seuil 4340 ont la moyenne et les prix de puts
  annoncés. Lean retrouve sous leurs mesures les prix digitaux (1) et
  (1/6). Le programme publié à sommet commun a un optimum rationnel
  certifié de (1/3) pour chacun des deux signes. Le vérificateur rejette
  l'allocation qui dépense séparément les deux capacités locales maximales.
- [Test du maximum intérieur d'une enveloppe](../Examples/CertifiedConvexEnvelope.lean).
  Le vérificateur accepte la largeur exacte de (1/2) et rejette (1/4)
  sur un exemple où l'écart vaut zéro aux deux extrémités. Il couvre aussi
  le cas parallèle et rejette un segment dégénéré.

Les 288 décisions V12 de classement des demandes de cotation sont
certifiées. L’inventaire suit les autres expériences V12 et V13.

Les tests numériques déclarés utilisent `decide +kernel`. La décision
exécutable et le théorème de correction restent utilisables séparément.

## Vérification du premier lot

La suite locale complète `scripts/verify.sh` a réussi. Le contrôle de
la bibliothèque compilée couvre 18 749 déclarations sur
2 427 modules. Les 12 193 déclarations protégées de la 2.0.0 conservent
leurs interfaces vérifiées. L'audit ciblé avec `scripts/CheckLeanProof.lean`
contrôle également les 289 déclarations Lean produites par les onze
nouveaux fichiers, y compris les exemples. Les seuls axiomes rencontrés
sont `propext`, `Classical.choice` et `Quot.sound`.

## Vérification de la compression

Les imports publics et les six modules de compression compilent. L'audit
ciblé couvre leurs 181 déclarations. L'inventaire de cette étape recense
18 930 déclarations sur 2 433 modules, maintient les 12 193 déclarations
protégées et retrouve uniquement les trois axiomes autorisés.

## Vérification de la réduction des faces

Le lot compile avec les exemples. L'inventaire associé recense 18 998
déclarations sur 2 436 modules et retrouve les 12 193 déclarations
protégées. L'audit ciblé couvre 68 déclarations supplémentaires, dont le
rejeu exact des quatre suppressions de l'archive. Les trois axiomes
standards sont les seuls figurant dans le contrôle.

## Vérification de l'acquisition et des enveloppes

Le lot compile avec les exemples. L'audit ciblé couvre 142 déclarations.
L'inventaire associé recense 19 140 déclarations sur 2 440 modules,
maintient les 12 193 déclarations protégées et retrouve uniquement
les trois axiomes standards.

## Vérification des bornes à un fixing

Les imports et exemples compilent. L'audit ciblé couvre 90 déclarations.
Les tests rationnels vérifient le facteur de mélange en présence de
signaux identiques, de largeur nulle et de catalogue vide. Les seuls
axiomes trouvés sont les trois axiomes standards.

Un rejeu ciblé sous Linux confirme les tests d’acceptation et de rejet des
[certificats à un fixing](../Examples/OneFixingCertificates.lean) et des
[enveloppes convexes](../Examples/CertifiedConvexEnvelope.lean).
Les exemples rationnels de [butterflies](../Examples/ButterflyCertificates.lean)
et de [prix à deux fixings](../Examples/CertifiedTwoFixingPrice.lean) compilent
également. Un rejeu Linux des données lisibles dans le PDF retrouve les
prix digitaux `1` et `1/6` au seuil `4340` du §54 et la valeur `1/3` de
l’exemple à sommet commun. Les deux martingales du §56.2 ont les mêmes
marginales et leurs prix digitaux diffèrent de `1/20`.
[Exemple à six chemins](../Examples/V13Dependence.lean).

## Vérification des projections à un fixing

La suite complète a réussi sur `89591b4`, avec 19 266 déclarations
sur 2 446 modules et 12 193 déclarations protégées compatibles. Le
lot de projection et de réalisation a ensuite compilé avec ses
exemples. L'audit ciblé de ce lot couvre 170 déclarations. Les seuls
axiomes utilisés sont les trois axiomes standards.

## Vérification des extrema sur une grille exacte

La compilation des imports et des exemples a réussi. Le contrôle
ciblé des cinq fichiers de ce raccord couvre 128 déclarations. La
preuve de `exact_grid_butterfly_extrema` utilise uniquement les trois
axiomes standards.

## Vérification des témoins historiques SPX

Les imports publics et les six dossiers compilent. La régénération
depuis l'archive reproduit chacun des six fichiers Lean à l'octet près.
L'audit des 1 988 déclarations des chemins et des dossiers retrouve
uniquement `propext`, `Classical.choice` et `Quot.sound`. La suite
complète `scripts/verify.sh` a réussi sur ce lot avec 21 513
déclarations sur 2 463 modules et 12 193 déclarations protégées
compatibles.

Sur `bc94929`, la compilation complète de `Examples` sous Linux a réussi
avec 5 940 tâches. La cible historique `SpreadScan.August1545` a été reprise
séparément après une interruption par manque de mémoire. Ce contrôle porte
sur les certificats versionnés et les exemples Lean. Les expériences qui
exigent les archives originales sont recensées ci-dessous.

## Vérification du programme continu de transport

La décomposition des cellules bornées et du rayon terminal, la
construction de la matrice, son transport de ℚ vers ℝ et le passage
des mesures de probabilité à une solution admissible compilent.
L’audit des 197 déclarations du lot retrouve uniquement les trois
axiomes standards. Le raccord s'applique dès que les partitions physiques et les
coefficients affines des contrats sont vérifiés. Les deux contrats du panel SPX historique ont été raccordés à ce
résultat. La couverture des dossiers de stress, des cotations ajoutées
et des portefeuilles semi-statiques reste ouverte.

Le compilateur des seuils et des puts vérifie aussi la séparation des
branches sur toute leur cellule. [La sélection de lignes](../Foundations/Optimization/CertificateRowSelection.lean)
permet de contrôler un dual creux en conservant la garantie sur tout
vecteur réel admissible du programme complet.
L’audit du compilateur et de la sélection couvre 285 déclarations
et retrouve uniquement les trois axiomes standards.

## Vérification de l’approximation rationnelle

Le lot sur les faces actives compile et ses 42 déclarations utilisent
uniquement `propext`, `Classical.choice` et `Quot.sound`. L’approximation
préserve les égalités rationnelles par élimination linéaire, puis les
inégalités actives et les implications strictes de la face physique.
Le supremum exact et son approche rationnelle sont donc établis pour
le lemme 56.2. Les multiplicateurs rationnels des contraintes actives
et les certificats exacts de butterfly sont aussi établis par existence.
Le producteur algorithmique de ces certificats reste ouvert.

Le lot suivant sur la réserve à un fixing, la fermeture des cônes de
type fini et les duaux rationnels compile. Ses 67 déclarations
n’utilisent que les trois axiomes standards.

## Vérification des bornes continues SPX

Les six dossiers des duaux historiques ont compilé. Pour chacun des
216 résultats, une preuve Lean contrôle les pièces des contrats, les
multiplicateurs et la distance au témoin primal. Le théorème de
correction est instancié à chaque résultat. Le premier autocall de
février est en outre certifié avec un maximiseur physique explicite.
La régénération reproduit les six fichiers à l’octet près. L’audit
porte sur 4 245 déclarations et ne trouve que les trois axiomes
standards. La vérification complète du dépôt sur ce lot est passée
avec 26 046 déclarations et 2 488 modules. Les 12 193 déclarations
protégées et les imports historiques sont conservés.

## Vérification de la fermeture à un fixing

Le module de fermeture, les points d’entrée de la bibliothèque et les
exemples compilent. L’audit des 459 déclarations du lot, qui couvre
la fermeture réelle et la construction rationnelle, trouve seulement les
trois axiomes standards. Les dix déclarations du vérificateur de
certificats exacts et de son raccord au supremum passent le même audit.
Un exemple exécutable accepte un optimum à variable libre négative et
rejette un témoin qui viole la borne supérieure.

La vérification complète du dépôt sur le lot des certificats à un fixing
est passée sur 26 519 déclarations et 2 499 modules. Les 12 193
références protégées sont conservées.

## Vérification de la formule à quatre strikes

La bibliothèque et les exemples compilent. L’audit des 198 déclarations
du lot trouve seulement les trois axiomes standards. Le
[contre-exemple des cellules à sommet commun](../Examples/SharedButterflyPrices.lean)
utilise les vrais prix sous les lois martingales à un fixing. Le supremum
est `4/3`, l’infimum `2/3` et le diamètre `2/3`. La somme des deux
diamètres calculés séparément vaut `4/3`.

## Vérification des couvertures semi-statiques SPX

Le [rejeu des portefeuilles](../scripts/import_v13_spx_hedges.py)
régénère six fichiers Lean à partir de `couvertures_v13.json`,
`marches_v13.json` et `experiences_v13.json`, dont les empreintes sont
vérifiées. Lean accepte les 204 portefeuilles des 102 cas d’origine,
en haut et en bas. Cela couvre les 72 cas historiques, 12 grilles de
strikes et 18 cas de stress. Les coûts sont à au plus 0,1 point de
base de leur valeur primale signée. Lean vérifie cette valeur sous
une loi martingale admissible pour chacune des 204 comparaisons.
Les 60 [témoins des variantes de strikes et de stress](../Examples/ArchivedSPXVariants/September1530.lean)
totalisent 1 549 chemins d’origine. Le
[rejeu des témoins des variantes](../scripts/import_v13_spx_variant_witnesses.py)
utilise les mêmes fourchettes de puts et les mêmes paiements signés
que les couvertures. Le calcul du prix est une espérance sous la
mesure de probabilité de chaque témoin.
L’audit des 556 déclarations des variantes retrouve les trois axiomes
standards.
L’audit des 2 734 déclarations trouve seulement les trois axiomes
standards. La vérification complète du dépôt sur ce lot est passée
avec 29 451 déclarations et 2 513 modules. Les 12 193 déclarations
protégées sont préservées.

## Vérification des réponses adverses du §57.1

Les six historiques du manuscrit vérifient en Lean les 42 lois
martingales, les 1 619 chemins, les centres exacts des trois réponses
et les 18 écarts de prix supérieurs à 20 points de base. Pour chaque
omission, les deux témoins satisfont les mêmes fourchettes de réponse
sur les deux jambes demandées. Chaque dossier applique la proposition
57.1 à toutes les politiques adaptatives de deux demandes. La
réplication des trois jambes fournit une politique à trois demandes
avec une erreur maximale de 7,5 points de base pour des spreads de
5 points de base. Le [script de rejeu](../scripts/import_v13_spx_replies.py)
régénère les six fichiers à l’octet près. L’audit des 452 déclarations
trouve seulement les trois axiomes standards.

## Vérification des régressions de parité SPX

Les 12 chaînes V12 suivies des 24 chaînes V13 utilisent leurs cinq
observations de parité d’origine. Pour chaque chaîne, Lean contrôle les
deux équations normales en fractions exactes et la positivité du forward
et du facteur d’actualisation. Une constante volontairement perturbée est
rejetée. Le [script de rejeu](../scripts/import_spx_parity.py) vérifie les
empreintes des deux archives de données. Les 90 déclarations compilées
sont auditées sur les trois axiomes standards. La compilation ciblée sous
Linux a rejoué les 36 ajustements à partir des 180 observations
versionnées. La comparaison aux archives d’origine a été effectuée lors
du rejeu antérieur consigné ci-dessus.
[Certificats des ajustements](../Examples/ArchivedSPXParity.lean).

## Vérification des décisions RFQ V12

Les douze relevés, les quatre paiements et les deux protocoles de
largeur donnent 96 configurations. Lean certifie les 288 choix aux
budgets de 1, 2 et 10 demandes. Pour chaque choix, la couverture
signée borne le diamètre sur le domaine continu. Les mélanges de
lois martingales donnent les minorants des 5 376 ensembles concurrents,
avec un regret d’au plus `1/10000000` en unités terminales. Les
1 104 lois des certificats portent sur 25 835 atomes d’origine.
Le [script de rejeu](../scripts/import_v12_rfq_ranking.py) régénère
les [dossiers Lean](../Examples/ArchivedRFQRanking/Row00.lean)
à partir des archives à empreintes fixées. L’audit de 10 554
déclarations retrouve les trois axiomes standards. Le rejeu Linux de
`Row00` confirme 24 certificats de regret, pour quatre paiements, deux
protocoles de largeur et trois budgets. Pour régénérer ce dossier,
le script lit `rows` dans `cotations_rfq.json` et `runs` dans
`resultats_rfq.json`.
[Premier dossier RFQ](../Examples/ArchivedRFQRanking/Row00.lean)

## Vérification des réponses RFQ V12

Lean certifie les 288 intervalles après les réponses du marché et
les 576 extrema signés. Les couvertures dominent les paiements sur
tout le demi-axe, y compris aux seuils. Les 576 lois d’origine
sur 17 251 atomes réalisent les bornes intérieures. La différence
entre les largeurs extérieure et intérieure est au plus
`2/10000000` en unités terminales. La marque calculée avec le
portefeuille initial est aussi évaluée en fractions exactes sous
les fourchettes révélées. Le [script de rejeu](../scripts/import_v12_rfq_replies.py)
régénère les [dossiers Lean](../Examples/ArchivedRFQReplies/Row00.lean)
à l’octet près. L’audit de 6 588 déclarations retrouve les trois
axiomes standards.
Le rejeu Linux de `Row00` confirme 24 intervalles, 48 extrema signés et
leurs témoins physiques. Le calcul de la marque après réponse est
identique à celui du portefeuille initial sur les fourchettes révélées.
La régénération lit `rows` dans `cotations_rfq.json` et `runs` dans
`resultats_rfq.json`.
[Réponses du premier dossier RFQ](../Examples/ArchivedRFQReplies/Row00.lean)

## Vérification du portefeuille optimal à un fixing

La dualité réelle identifie les multiplicateurs des masses, des moments et
des cotations. Une évaluation sur la mesure de Dirac à chaque prix physique
rétablit les deux dominations sur tout le demi-axe. La sous-additivité des
coûts signés et la borne faible donnent l’égalité avec le pire diamètre.
Les déclarations publiques du dual rationnel conservent leurs types et
réutilisent la preuve réelle des multiplicateurs actifs. Les 104 déclarations
du premier lot compilent et l’audit retrouve seulement les trois axiomes standards. Le raccord du paiement résiduel et le contrôle de stabilité en coupon compilent également. L’audit de ce second lot et de la preuve d’optimalité couvre 90 déclarations et retrouve les mêmes axiomes.

## Vérification des enveloppes de coupon du §57.2

Les six dossiers de `ruban_v13.json` fournissent 30 bornes supérieures
sur le domaine continu et 60 lois martingales sur 1 760 chemins. À chaque
nœud les deux lois du témoin ont les mêmes marginales physiques. Les
24 segments couvrent tous les coupons réels de 0 à 16 %, extrémités
incluses. Le test de largeur accepte une tolérance de 0,25 point de base
et la marque au milieu a une erreur uniforme d’au plus 0,125 point de
base. Le passage par la loi jointe des deux prix conserve les marginales,
la martingalité et le prix de chaque paiement. Il autorise la comparaison
de lois définies sur des espaces probabilisés distincts.
[Correction continue](../Examples/ArchivedSPXRibbons/Common.lean) ·
[loi canonique](../Examples/ArchivedSPXRibbons/CanonicalFixingLaw.lean) ·
[premier dossier](../Examples/ArchivedSPXRibbons/February0939.lean) ·
[script de rejeu](../scripts/import_v13_spx_ribbons.py).
Le rejeu reproduit les six fichiers à l’octet près. La bibliothèque et
les exemples compilent. Les 1 390 déclarations auditées dépendent
uniquement de `propext`, `Classical.choice` et `Quot.sound`.
Le [rejeu Linux de la clôture du 25 août](../Examples/ArchivedSPXRibbons/AugustClose.lean)
vérifie les cinq duaux et les cinq couples de lois de même marginale
ainsi que la largeur de 0,25 point de base sur les quatre segments.
La marque couvre tout coupon réel de 0 à 16 % avec une erreur d’au
plus 0,125 point de base. L’audit ciblé de 32 déclarations retrouve les
trois axiomes standards. La comparaison aux données originales du
ruban requiert `ruban_v13.json`.

## Vérification des sélections et des largeurs SPX

Les six relevés de la V13 couvrent les huit sous-ensembles des trois
jambes, soit 48 problèmes de diamètre avec une largeur de cotation de
5 points de base du nominal. Chaque encadrement du supremum combine un
dual applicable à toutes les lois de marché compatibles et un écart
réalisé par deux lois martingales. Lean vérifie les écarts de prix sur
chacune des jambes demandées. Le rejeu régénère les six fichiers à
l’octet près. L’audit de 1 712 déclarations retrouve les trois axiomes
standards.

Le [balayage des largeurs](../Examples/ArchivedSPXSignalDiameters/SpreadScan/September1330.lean)
certifie les 24 diamètres de `spreads_v13.json`. Les six relevés
donnent exactement 3, 15 et 30 points de base pour des largeurs
unitaires de 1, 5 et 10 points de base. Avec une largeur de 20 points
de base, cinq relevés donnent exactement 60 points de base. Le
diamètre du 21 septembre 2023 à 13 h 30 est compris entre 59,4063
et 59,4064 points de base. Les témoins et duaux d’origine sont
rejoués dans les 24 cas. L’audit de 889 déclarations utilise les
trois axiomes standards.
Le rejeu ciblé sous Linux confirme les quatre encadrements du
21 septembre 2023 à 13 h 30 et leur conversion exacte en points de
base. Dans le quatrième cas, la différence de prix des deux lois
réalise la borne inférieure rationnelle, et le dual accepté donne la
borne supérieure. Les quatre encadrements et ces deux justificatifs
utilisent les trois axiomes standards. La régénération des dossiers
requiert `spreads_v13.json` et les données de marché de
`Sources_et_calculs_V13.zip`.

## Vérification des diamètres à courbes communes

Les [douze certificats](../Examples/ArchivedSPXSignalDiameters/CommonCurves/February0939.lean)
encadrent le diamètre après demande du coupon ou de la perte sur
chacun des six relevés, avec une largeur de cinq points de base.
Les 24 lois martingales d’origine portent sur 724 chemins. Lean
vérifie l’égalité des mesures marginales complètes aux deux dates,
les écarts de prix des jambes et la borne supérieure sur toutes
les lois compatibles avec ces contraintes. L’audit couvre 668 déclarations
et retrouve uniquement les trois axiomes standards.

Les [six contrôles séparables](../Examples/ArchivedSPXSignalDiameters/Control/February0939.lean)
vérifient également les certificats et les 12 lois d’origine sur
360 chemins. Le paiement est la somme d’une digitale au premier
fixing et d’un terme affine par morceaux au second fixing. Lean
démontre que toute paire de modèles ayant les mêmes marginales
donne le même prix et que le diamètre du contrôle vaut exactement
zéro. L’audit de 341 déclarations retrouve les mêmes axiomes.

Le rejeu Linux du contrôle séparable du 2 février 2022 à 09 h 39 a
validé les témoins, leur égalité de marginales et le diamètre nul.
[Contrôle séparable](../Examples/ArchivedSPXSignalDiameters/Control/February0939.lean).
Pour le 21 septembre 2023 à 10 h 30, le rejeu Linux sur les données
versionnées a validé le certificat dual, l’égalité des marginales des
témoins et le diamètre nul. Les trois déclarations utilisent les
axiomes standards.
[Contrôle du 21 septembre](../Examples/ArchivedSPXSignalDiameters/Control/September1030.lean).

## Demande d’un put intercalaire au §58

Avant la réponse, le [programme de différence](../Examples/ArchivedSPXAcquisition/Common.lean)
calcule le signal en unités de nominal avec le facteur `Dᵢ Fᵢ / 4400`
pour un put sur le sous-jacent normalisé. Les deux lois ont chacune leur
bloc marginal. Un certificat dual accepté borne tous les écarts entre
lois compatibles avec la largeur promise. Un couple de martingales
admissibles donne la borne intérieure. Des bornes sur tous les
concurrents certifient le regret de la demande choisie.

Après la réponse, le [programme augmenté](../Examples/ArchivedSPXAcquisition/Reply.lean)
impose la bande brute observée, divisée par `Dᵢ Fᵢ`, à l’espérance sous
la même loi de marché. Deux certificats signés et leurs témoins bornent
le diamètre de l’ensemble des prix admissibles. Les 66 déclarations
de ces deux modules compilent et leur audit retrouve uniquement
`propext`, `Classical.choice` et `Quot.sound`.

L’[instance du 2 février 2022 à 09 h 39](../Examples/ArchivedSPXAcquisition/February0939.lean)
regroupe vingt demandes de cotation et la réponse observée pour le put choisi.
Le [script de rejeu](../scripts/import_v13_spx_acquisition.py) contrôle les
empreintes des deux entrées `marches_v13.json` et `acquisition_v13.json`
de `Sources_et_calculs_V13.zip`. Les fichiers Lean générés pour le
relevé de février sont présents. Les deux entrées sont requises pour
comparer ces fichiers aux données originales et générer les fichiers
des cinq autres relevés. Le module complet du 2 février compile sous
Linux. Lean certifie les vingt encadrements, le regret inférieur à
`10⁻⁶` point de base, l’absence d’un gain de cette taille dans le pire
cas et l’encadrement après la réponse observée. Les bornes exactes de
diamètre s’arrondissent à `346,64` points de base avant la demande et
à `343,86` après observation du put de strike `4350`.

## Rejeu indépendant du raffinement synthétique au §58.5

Les [données de référence](../Examples/V13SyntheticScale/Reference.lean)
donnent une vraie martingale avec 81 niveaux initiaux et 41 incréments
indépendants uniformes. Lean vérifie les deux forwards à 4400, les
milieux exacts des puts, la demi-largeur de 0,25 point d’indice et
l’inclusion des grilles. La formule de convolution entière à 121
niveaux réalise les mêmes espérances que la somme sur les 3 321 chemins.

Les [programmes extérieurs](../Examples/V13SyntheticScale/Program.lean)
comprennent les seuils contractuels et une seule famille d’agrégats
marginaux pour les deux lois. Les nombres de colonnes et de rangées
actives sont respectivement 674 et 147, 2 114 et 267, 7 394 et 507, puis
27 554 et 987. Lean identifie l’inégalité identiquement nulle de la
cellule initiale non bornée qui est omise par le solveur.

Le [rejeu Python](../scripts/replay_v13_synthetic_scale.py) utilise
SciPy et python-flint. Il résout chaque taille par simplexe dual et
par point intérieur, puis vérifie le résidu dual et reconstruit les
bases primales en rationnels. La comparaison des prix des chemins
avec l’objectif vérifie les valeurs inclusives aux seuils. Les écarts
exacts des huit rejeux tiennent dans les intervalles suivants, en
points de base du nominal.

| Strikes par date | Encadrement |
| --- | --- |
| 11 | [71,32773 ; 71,32806] |
| 21 | [71,32773 ; 71,32806] |
| 41 | [70,79259 ; 70,79288] |
| 81 | [70,72163 ; 70,72192] |

La largeur non arrondie est inférieure à 0,00032 point de base
dans chacun des huit calculs. Les bornes extérieures s’appliquent
aux vrais modèles à marginales communes via la
[preuve de compatibilité](../Examples/V13SyntheticScale/Physical.lean).
Le rejeu utilise SciPy 1.17.0 sur x86-64. Les bases d’origine et les
mesures de performance faites sur ARM restent à comparer.

Les [quatre clients Lean](../Examples/V13SyntheticScale/Certificates.lean)
vérifient les paires de martingales, l’égalité de leurs marginales,
l’admissibilité de leurs cotations et leurs écarts de prix. Les trois
premières tailles ont chacune un certificat dual propre.
À 81 strikes, le [certificat par raffinement](../Examples/V13SyntheticScale/Strikes81.lean)
applique le dual de la grille de 41 à la restriction de chaque modèle.
Il donne un encadrement de moins de 0,072 point de base avec le témoin
construit sur la grille de 81. Le rejeu rationnel Python donne aussi
la borne duale directe à cette taille. Le [générateur Lean](../scripts/render_v13_synthetic_scale_certificates.py)
reproduit les cinq clients à partir des JSON exacts du rejeu.
Le contrôle Lean complet se lance avec
`lake build +Examples.V13SyntheticScale.Certificates`.


## Vérification du contre-exemple du 25 août 2023

Pour le relevé SPX du 25 août 2023 à 15 h 45, Lean accepte les huit
couples de lois et les huit duaux des sous-ensembles de jambes. Chaque
borne extérieure s’applique à toutes les lois de marché compatibles
avec les largeurs des demandes. Le gain du coupon seul est strictement
compris entre 67,0908 et 67,0909 points de base. Après le rappel, il est
strictement compris entre 169,0554 et 169,0555 points de base. Les
314 déclarations auditées dépendent seulement des trois axiomes standards.
Le rejeu ciblé des certificats versionnés a réussi sous Linux. Sur ce
build, Lake rapporte 111 s pour les témoins primaux, 320 s pour les
encadrements et 3,6 s pour le contre-exemple. L’audit des deux
intervalles et du théorème de non-sous-modularité retrouve les trois
axiomes standards. La comparaison aux données originales requiert
`marches_v13.json` et le dossier `information` du relevé dans
`experiences_v13.json` de `Sources_et_calculs_V13.zip`.
[Contre-exemple](../Examples/ArchivedSPXSignalDiameters/DiminishingReturns.lean) ·
[script de rejeu](../scripts/import_v13_spx_signal_diameters.py).

## Prix tangent certifié de la chaîne du §20.1

[Proposition 20.1](../DufetelleMath/MathematicalFinance/CalibratedTreeLikelihood.lean)
formalise la variation du rapport de vraisemblance sur une fibre finie.
La moyenne normalisée de référence et la borne `|1 − m| ≤ d` donnent les
deux estimations sur la probabilité de déplacement. La récurrence du
tangent est la dérivée de la récurrence exacte. Les bornes `Dₙ` et `Rₙ`
se propagent sur les chemins et l’erreur du prix est bornée par
`Rₙ E₀|Φ|`. Pour le profil imprimé, le contraste `d = 2/31` et la
borne du multiplicateur de transition sont certifiés.

[Le vérificateur rationnel](../DufetelleMath/MathematicalFinance/CheckedCalibratedTreePrice.lean)
contrôle les dénominateurs stricts à chaque étape et produit la borne
utilisée par le théorème de prix. Les poids conditionnels normalisés de
référence et les budgets des chocs sont des entrées. Les [tests Lean](../Examples/CalibratedTreeLikelihood.lean)
couvrent les chocs nuls, une récurrence positive, l’égalité au seuil au
dernier pas, le refus si le pas suivant exige un dénominateur nul et les
budgets négatifs.

Le [rejeu rationnel à quatre pas](../scripts/replay_v13_tree_tangent.py)
emploie le modèle, le portefeuille et les dates entières imprimés avec
un choc choisi pour cette vérification. En unités de nominal, le prix
de référence vaut environ `0,3837596262976637` et le prix mis à jour
`0,3838654744810423`. L’erreur du prix tangent vaut environ
`1,2727341653 × 10⁻⁷` et la borne vaut `1,1338995727 × 10⁻⁵`.
La comparaison des fractions est exacte.

Le [certificat a posteriori](../DufetelleMath/MathematicalFinance/CalibratedTreeDefect.lean)
propage les défauts mesurés en réinjectant les lignes d’essai dans le
noyau recalibré, marquages compris. La contraction du noyau d’essai et
l’annulation dans chaque fibre donnent le facteur `1 + 2 aₙ,max d`.
Lorsque les bornes supérieures des deux paiements pondérés somment à un,
le budget final borne aussi l’erreur du prix. Avec `--posterior`, le rejeu
indépendant redistribue `1/10000` de la masse totale vers l’état central
à chaque pas. L’erreur de prix est voisine de `1,5352402457 × 10⁻⁴`
et la borne de `6,5492258025 × 10⁻⁴` du nominal. Les comparaisons sont
rationnelles. Les arrondis sortants du prototype demandent une
certification supplémentaire.

La régénération des tableaux de §20.2 requiert `recalibration.py` et le
journal JSON original de `Sources_et_calculs_V13.zip`, avec les
24 chocs à six composantes, gradients, prix, rayons et mesures de coût
pour chacune des tailles 8, 12 et 24.

## Vérification du calcul relatif en fibre

Le reste du flux diagonal est estimé par développement algébrique du
produit et minoration du dénominateur normalisé. Le reste du
[flux croisé](../DufetelleMath/MathematicalFinance/RelativeCrossFlux.lean)
se ramène à l’identité quadratique du reste de la racine carrée. La
moyenne géométrique de référence a une intégrale bornée par celle de la
densité. La preuve sur le produit intègre ces deux estimations sur le
prix et traite les fibres de masse nulle. Les opérations d’inversion
et de racine carrée sont analytiques sur les classes `L∞` près des
constantes de référence. Leur composition avec les moyennes pondérées
et la multiplication par les flux de référence donne la carte analytique
sur les produits de mesures s-finies. La
[`différentielle de Fréchet`](../DufetelleMath/MathematicalFinance/AnalyticFluxChart.lean)
est calculée sur ces mêmes espaces. Si `C = P u + j − A(u + j)`, où
`P` et `A` sont les moyennes normalisées de masse et de moment, les
multiplicateurs de premier ordre sont `u + C` et `u + C/2`.
L’audit de ce raccord couvre 126 déclarations et retrouve les trois
axiomes standards.
L’audit de 152 déclarations du calcul relatif, y compris le contre-exemple
ci-dessous, retrouve seulement `propext`, `Classical.choice` et `Quot.sound`.
Les [moyennes pondérées par fibre](../DufetelleMath/MathematicalFinance/FibreBoundedMean.lean)
sont des opérateurs linéaires de norme au plus un sur les classes
`L∞` du produit. Leurs représentants coïncident presque partout avec les
intégrales normalisées. La contraction reste valable avec un moment de
référence qui peut tendre vers zéro. Les 19 déclarations du module ont
été auditées sur les mêmes axiomes.

La proposition 2.2 utilise les classes `L¹` de la mesure de Lebesgue
restreinte au carré unité. Les perturbations conservent exactement la
marginale de prix. Leur norme tend vers zéro avec la largeur des bandes.
Le [lemme sur les directions concentrées](../Foundations/Analysis/ConcentratedRayObstruction.lean)
impose la dérivée de toute application compatible avec les valeurs du
flux sur ces directions. Le rapport exact de 8/45 contredit le reste
de Fréchet. L’audit des 73 déclarations retrouve les trois axiomes standards.

## Vérification des outils pour l’inverse parabolique

Les deux modules d’analyse compilent par l’import `DufetelleMath.Analysis`.
L’audit de leurs 13 déclarations retrouve uniquement `propext`,
`Classical.choice` et `Quot.sound`.
La projection marginale du générateur tangent et la forme principale
compilent par l’import `DufetelleMath.MathematicalFinance`. Leurs
26 déclarations vérifiées dépendent des mêmes axiomes.
Les deux déclarations sur l’énergie temporelle du tangent passent
le même audit et compilent par le même import.
Les courants spatiaux compilent par cet import et leurs 30 déclarations
auditées dépendent des mêmes axiomes.
Le bilan pondéré, le contrôle du gradient du poids et la borne duale
compilent par le même import. Leurs 11 nouvelles déclarations auditées
utilisent uniquement les trois axiomes standards.
La coercivité physique sur les fibres et le tore ainsi que les estimations
de normes des courants compilent également par cet import. L’audit de
leurs 54 déclarations retrouve les trois mêmes axiomes.
Le raccord des deux courants physiques au bilan sur le cylindre compile
par cet import. L’audit couvre 78 déclarations des trois modules de
courants et de normes, puis les six déclarations de l’estimation
d’énergie. Les quatre déclarations du module de Duhamel compilent par
`DufetelleMath.Analysis`. Ces audits retrouvent les trois mêmes axiomes.
Le bilan intégré, les commutateurs spatiaux, le relèvement du dual, la
diffusion amortie et le raccord au graphe Sobolev compilent par les
imports publics d’analyse et de finance. L’audit des treize modules du
lot couvre 34 déclarations et ne retrouve que les trois axiomes standards.
Le raccord à tous les tests du graphe réel et l’existence et l’unicité
pour la chaleur périodique de générateur `Δ` compilent aussi via l’import
public de finance. L’audit des quatre modules concernés couvre 84
déclarations et retrouve uniquement les trois axiomes standards.
Le prolongement des courants et du générateur spatial compile par le
même import. L’audit de ses 62 déclarations retrouve les mêmes axiomes.
La diffusion avec dérive constante et le raccord au générateur de
référence compilent via `DufetelleMath`. L’audit des cinq modules
concernés couvre 111 déclarations et retrouve uniquement les trois
axiomes standards. Les onze interfaces publiques préexistantes de ces
modules gardent les mêmes signatures.
La primitive de Bochner, la complétude du graphe à trace nulle et le
raccord générique d’une solution intégrée à une préimage compilent via
`DufetelleMath`. L’audit de ces deux modules couvre 78 déclarations et
retrouve uniquement les mêmes axiomes.
Le point initial est désormais un isomorphisme borné sur le graphe de
Bochner complet. La surjectivité vient de la résolution par Fourier et
l’injectivité de l’énergie de la primitive de la solution. Le lot et son
outil de multiplication par des opérateurs mesurables compilent via
`DufetelleMath`. L’audit de 113 déclarations retrouve les trois axiomes
standards.
L’assemblage des courants dépend continûment des coefficients en norme
uniforme et sa divergence coïncide avec le générateur physique sur les
tests lisses. Le raccord des formes temporelles au graphe, les opérateurs
de multiplication et la projection de fibre compilent via `DufetelleMath`.
L’audit de 180 déclarations des cinq modules concernés retrouve seulement
les trois axiomes standards.

L’interpolation, la reconstruction des coefficients et l’homotopie sur le
graphe compilent via `DufetelleMath`. Un client Lean vérifie la déclaration de
continuation avec `periodicEnergyGraph` comme domaine public. L’audit de
148 déclarations des quatre modules concernés retrouve seulement
`propext`, `Classical.choice` et `Quot.sound`.
La comparaison avec le commit précédent confirme les six signatures
existantes du module d’énergie en temps et le corps de ses deux définitions.

La projection de fibre et l’invariance du sous-espace à marginale nulle
compilent via `DufetelleMath`. Un client Lean vérifie l’invariance depuis
l’import public de finance. Les 258 déclarations des sept modules audités
dépendent seulement de `propext`, `Classical.choice` et `Quot.sound`.

La compilation de `DufetelleMath` a abouti sous Linux avec Lean 4.34.0
et la révision Mathlib épinglée. Le contrôle Linux des signatures
historiques, lancé avec les imports de qualification hors exemples,
retrouve 8 654 déclarations publiques et 1 627 modules historiques.
Un projet Lake indépendant a vérifié les imports publics d’analyse et
de finance ainsi que la contraction, l’inversibilité à l’ordre énergie
et la dérivation du graphe supérieur.

Sur Linux, le [test temporel pondéré](../Foundations/Analysis/TimeEnergyAveraging.lean)
est établi sur le graphe de Bochner à trace nulle. L’argument prolonge
les champs par zéro, polarise l’énergie entre deux instants et passe à
la limite dans le produit de dualité via la continuité forte des
translations dans les deux espaces L². Une décroissance exponentielle
du poids contrôle la contribution du terme temporel. Le lemme
`exp_clamped_weight_le` déduit cette décroissance d’une borne relative
sur la dérivée et traite le prolongement constant aux deux extrémités.
Un test coercif de la forme faible donne alors une borne de la composante valeur par la
norme du second membre. Ces lemmes sont indépendants des coefficients
de la tangente. L’audit Linux retrouve
uniquement `propext`, `Classical.choice` et `Quot.sound`.

Dans `H¹`, la [densité des tests lisses à marginale nulle](../DufetelleMath/MathematicalFinance/PeriodicFibreProjection.lean)
s’obtient en retranchant la moyenne de fibre au test approximant.
L’inégalité quadratique satisfaite sur ces tests s’étend par fermeture
à tout le noyau de la projection.
L’[opérateur de multiplication par le poids](../DufetelleMath/MathematicalFinance/PeriodicSobolevWeight.lean)
prolonge le produit et ses deux règles de Leibniz au graphe spatial.
Son action est continue en norme d’opérateur pour la convergence
uniforme du poids et de ses deux dérivées spatiales. La formule de
dualité dans `L²` reste valable sur `H¹`. La
[coercivité spatiale de la forme physique pondérée](../DufetelleMath/MathematicalFinance/TangentWeightedWeakForm.lean)
s’étend ainsi à tout `H¹` à marginale nulle, à coefficients fixés.
Le lemme `tangentInverseFibreDensity_jet_continuity` établit la
continuité jointe des trois coefficients du poids physique.
`exists_continuous_tangentInverseFibreWeightCoefficients` prolonge ces
coefficients par clampage, en norme uniforme, avec égalité presque
partout pour la mesure de la cellule. Le prolongement donne une famille
continue de multiplicateurs de `H¹`. Le poids amorti, avec prolongement
constant aux deux extrémités, satisfait la symétrie, la positivité et
la décroissance de la forme de masse utilisées par le test temporel.
`norm_tangent_zero_fibre_value_le_of_spatial` absorbe le terme de masse
de l’inégalité spatiale et en déduit une borne faible sur le graphe à
trace nulle, par le test de Bochner.
Ces modules compilent sous Linux et passent l’audit des axiomes.

L’[estimation scalaire](../DufetelleMath/MathematicalFinance/PeriodicScalarPriceEnergy.lean)
borne le champ marginal en `L²(H¹)` à partir de son équation faible et
de sa trace initiale nulle. Pour `a/2 ≥ m > 0` et
`|(aₓ + a)/2| ≤ K`, la constante est
`exp((m + K²/m)T)/(m/2)`. La
[forme faible projetée](../DufetelleMath/MathematicalFinance/TangentMarginalWeakForm.lean)
est identifiée sur tout `H¹` par le courant `((aℓ)ₓ + aℓ)/2`.
`norm_tangentParabolicFamily_marginal_value_le` raccorde cette borne à
l’opérateur tangent dépendant du temps et à la projection de sa source.
`norm_tangentParabolicFamily_marginal_le` borne aussi la dérivée
temporelle dans `L²(H⁻¹)` en réutilisant l’équation projetée. Le contrôle
du graphe marginal dépend du majorant de la forme spatiale sur le chemin
temporel considéré. `exists_uniform_interpolatedTangent_marginal_bound`
établit une borne commune à tout le chemin physique en prenant le
minimum des minorants elliptiques et le maximum des bornes de dérive
aux deux extrémités.

Le [raccord sur le chemin physique](../DufetelleMath/MathematicalFinance/TangentEnergyContinuation.lean)
applique la coercivité spatiale et le test temporel au même poids
`1/π` et à la même famille tangentielle. La compacité fournit les bornes
spatiales uniformes à partir de la continuité jointe des champs
primitifs et de leurs jets. La décomposition par la projection de fibre
combine les deux estimations et l’équation borne la dérivée faible en
temps. On obtient un même `C` tel que `‖u‖ ≤ C ‖Aθ u‖`.
Le théorème `interpolatedTangentParabolicFamily_isInvertible_of_primitive_derivatives`
donne l’inverse borné sur le tore unitaire à l’ordre énergie, sur toute
l’interpolation. Il utilise des prolongements temporels de `p` et `q`,
leurs minorants et des bornes uniformes de leurs dérivées, avec la
corrélation uniformément strictement intérieure. Pour l’étude de
l’inverse aux ordres Sobolev supérieurs, les identités des noyaux
séparés sont disponibles à tout ordre. Dans la coordonnée prix, la formule de Leibniz agit sur le
coefficient extérieur et la marginale du produit intérieur. Dans la
coordonnée facteur, la dérivation de la sortie agit uniquement sur le
coefficient extérieur et l’intégration périodique transfère les
dérivées de l’entrée au coefficient intérieur. Sur les champs lisses,
le commutateur en prix a une borne `L²` qui fait intervenir seulement
les dérivées de l’entrée d’ordre inférieur à celui du commutateur.
Le commutateur en facteur est borné en `L²` par la seule norme `L²`
de l’entrée. Les [espaces de Sobolev d’ordre entier](../DufetelleMath/MathematicalFinance/PeriodicHigherSobolev.lean)
sont définis par fermeture des jets lisses. Lean établit leur
complétude, le passage aux ordres inférieurs et à `H¹`, ainsi que les
applications linéaires bornées de dérivation en prix et en facteur. Le
graphe parabolique supérieur est complet, avec la composante spatiale
en `L²(H^(s+2))`, la dérivée en `L²(H^s)` et la trace initiale nulle
dans `H^s`. La restriction et les deux dérivations spatiales
préservent cette trace. Les [tests de Fourier](../DufetelleMath/MathematicalFinance/PeriodicSobolevFourierTests.lean)
identifient les multiplicateurs de dérivation sur tout `H^s`.
Réciproquement, les [troncatures de Fourier](../DufetelleMath/MathematicalFinance/TangentFourierSobolev.lean)
donnent l’appartenance au graphe spatial dès que les composantes `L²`
satisfont ces relations. La [trace continue dans `H^(s+1)`](../DufetelleMath/MathematicalFinance/PeriodicHigherEnergyTrace.lean)
est démontrée sur tout le graphe parabolique supérieur. Les termes
d’ordre `s + 1` sont reconstruits à partir des modes continus. Pour
chacun, une dérivée spatiale se transfère entre les deux facteurs de
la dérivée temporelle de son carré. Parseval donne un majorant
sommable des modes à partir des champs dans `L²(H^(s+2))` et
`L²(H^s)`. La courbe reconstruite représente le champ de valeur et
s’annule à l’instant initial. Son identification presque partout
avec la valeur du graphe donne une [application de trace bornée](../DufetelleMath/MathematicalFinance/PeriodicHigherEnergyTrace.lean).
Le graphe de cette application est fermé. Sa norme d’opérateur borne
la norme uniforme en temps dans `H^(s+1)` par la norme du graphe parabolique. Une constante borne également
la somme de cette norme, de `‖u‖_{L²(H^(s+2))}` et de `‖uₜ‖_{L²(H^s)}`.
Combinée à la borne d’inversion, elle donne l’estimation dans la norme `Xs` du manuscrit.

Pour préparer l’inverse à l’ordre supérieur au point initial,
[le problème diagonal amorti](../Foundations/Analysis/ForcedFourierEvolutionL2.lean)
avec source dans `L²` contrôle désormais le carré du poids dissipatif
dans l’intégrale d’énergie modale. Tout multiplicateur dominé par ce
poids définit alors un véritable champ de Bochner dans `L²`, avec une
borne explicite. Lorsque le générateur diagonal satisfait cette
domination, sa somme avec la source est la dérivée d’une primitive
de Bochner à trace nulle. La [diffusion avec dérive constante](../Foundations/Analysis/DampedFourierDiffusion.lean)
vérifie cette domination et fournit la dérivée temporelle dans `L²`.
Les relations entre champs modaux donnent aussi un unique champ de
Bochner dans le graphe réel `H^s`, en prenant la partie réelle de
chaque coordonnée. Lean établit la [surjectivité sur le graphe supérieur](../DufetelleMath/MathematicalFinance/PeriodicHigherConstantDiffusion.lean)
pour `∂t − κΔ − β∂ₓ + 1`, avec `κ > 0`, sur un rectangle périodique.
La reconstruction traite toutes les sources `L²(H^s)` et produit la
relation de primitive de Bochner dans `H^s`. La [repondération exponentielle](../Foundations/Analysis/TimeEnergyShift.lean)
préserve la trace nulle et retire l’amortissement, y compris au mode zéro.
Avec `κ = β = 1/2` sur le tore unitaire, l’opérateur constant du
point initial du manuscrit est donc surjectif à tout ordre entier.
L’[identification de l’ancre physique](../DufetelleMath/MathematicalFinance/TangentHigherContinuationAnchor.lean)
établit que cette diffusion avec dérive coïncide avec l’opérateur tangent
supérieur au paramètre zéro sur tout le graphe. Combinée à l’injectivité
issue de l’ordre énergie, elle donne l’inverse borné au point de départ.
La [multiplication sur `H^s`](../DufetelleMath/MathematicalFinance/PeriodicHigherSobolevWeight.lean)
est construite par la formule de Leibniz mixte. La différence de deux
multiplicateurs est bornée en norme d’opérateur par `2^s` fois la norme
uniforme maximale des différences de leurs dérivées jusqu’à l’ordre `s`.
Pour chacune des deux directions, le commutateur sur le graphe fermé
est exactement la multiplication par la dérivée du coefficient,
appliquée à la restriction de l’entrée à l’ordre inférieur. La multiplication
commute avec la restriction quand les deux niveaux utilisent le même poids.
La [projection de fibre sur `H^s`](../DufetelleMath/MathematicalFinance/PeriodicHigherFibreProjection.lean)
est contractive. Elle commute avec la restriction et la dérivée de prix,
et son image a une dérivée de facteur nulle. La moyenne de la dérivée
de facteur est aussi nulle. La projection préserve le graphe
parabolique à trace nulle. Les perturbations lisses de marginale nulle
sont denses dans son noyau spatial. Pour un opérateur de fibre composé
d’une moyenne entre deux multiplicateurs, chaque commutateur est la somme
des deux termes où la dérivée touche l’un des coefficients. Sa norme est
bornée par la norme de l’entrée à l’ordre inférieur multipliée par la somme
des produits des normes des multiplicateurs correspondants. Les
[commutateurs des courants assemblés](../DufetelleMath/MathematicalFinance/TangentHigherCurrentCommutators.lean)
sont exacts sur les graphes fermés. Ils utilisent la dérivée de chacun
des six coefficients et le commutateur du noyau en fibre. Leur divergence
donne le commutateur du générateur fort, qui se factorise par `H^(s+2)`
après restriction de l’entrée de `H^(s+3)`. La formule s’étend aux
courants `L²` d’un champ `H¹`, utilisés à l’ordre énergie.
Le [commutateur faible](../DufetelleMath/MathematicalFinance/TangentWeakCurrentCommutator.lean)
s’obtient en passant la divergence au dual d’énergie. Les dérivées
mixtes faibles commutent sur le graphe spatial d’ordre un. La différence
entre l’opérateur faible appliqué après dérivation et la dérivée faible
de l’opérateur fort se factorise ainsi par la restriction à `H¹`, avec
le signe opposé à celui du commutateur fort. Ces restes varient
continûment avec les multiplicateurs et leurs dérivées. Les
[commutateurs des coefficients physiques](../DufetelleMath/MathematicalFinance/TangentHigherPhysicalCommutators.lean)
satisfont par conséquent des bornes communes sur le cylindre compact.
Pour le dual d’énergie, deux ordres de jets des champs primitifs
suffisent et le reste est contrôlé par la norme `H¹` de la valeur.
Pour une source forte dans `H^s`, les jets jusqu’à l’ordre `s+3`
donnent une borne en norme `H^(s+2)` de la valeur.
L’[opérateur tangent fort](../DufetelleMath/MathematicalFinance/TangentHigherSobolevCurrents.lean)
combine ces deux constructions pour réaliser la divergence négative des
courants physiques de `H^(s+2)` vers `H^s`. Son action sur un champ lisse
restitue tout le jet d’ordre `s` de la divergence. Lorsque les jets
spatiaux jusqu’à l’ordre `s+2` des six champs de coefficient sont
conjointement continus sur le cylindre, les opérateurs paraboliques sur
le graphe supérieur varient continûment en norme. La continuité jointe des
jets des six champs primitifs au même ordre suffit. Le [recalcul des
coefficients](../DufetelleMath/MathematicalFinance/TangentHigherPrimitiveContinuity.lean)
préserve cette continuité le long de l’interpolation, y compris pour les
moments conditionnels, les quotients et la racine carrée de la variance.
Le [passage au graphe
d’énergie](../DufetelleMath/MathematicalFinance/PeriodicHigherEnergyEmbedding.lean)
conserve la trace nulle et injecte le graphe supérieur dans le graphe faible.
Il envoie la source supérieure dans le dual d’énergie par le produit scalaire
`L²` de la coordonnée de valeur. La [compatibilité des formes
spatiales](../DufetelleMath/MathematicalFinance/TangentHigherEnergyCompatibility.lean)
identifie les deux opérateurs sur les graphes de Bochner. Lean en déduit
l’injectivité de la famille supérieure sur tout le chemin physique lorsque
les jets des coefficients sont conjointement continus et que la famille
d’énergie est inversible. La [norme du graphe à l’ordre suivant](../DufetelleMath/MathematicalFinance/PeriodicHigherSobolev.lean)
est majorée par la somme des normes des trois graphes d’ordre inférieur
obtenus par restriction et par les deux dérivées spatiales. Au premier
passage vers le graphe fort, les [dérivées spatiales à valeurs dans
le graphe d’énergie](../DufetelleMath/MathematicalFinance/PeriodicHigherEnergyDerivative.lean)
préservent la trace nulle par intégration périodique par parties.
La norme `L²(H²)` du champ est majorée par les trois normes
`L²(H¹)` de sa valeur et de ses deux dérivées dans le graphe d’énergie.
Un [commutateur parabolique](../Foundations/Analysis/TimeEnergyOperator.lean)
hérite de la borne spatiale presque partout en temps, car les termes
de dérivée temporelle s’annulent. Le [passage de l’estimation à
l’ordre suivant](../Foundations/Analysis/TimeEnergyRegularity.lean)
donne une borne explicite pour tout le graphe à partir de l’estimation
inférieure, des normes des applications sur les sources et des
constantes des commutateurs spatiaux. À l’ordre zéro du graphe fort,
Lean déduit la borne du champ et de sa dérivée temporelle sous
les deux bornes de commutateur de `H¹` vers `H⁻¹`, établies pour
l’opérateur physique complet. Les [estimations uniformes par ordre](../DufetelleMath/MathematicalFinance/PeriodicHigherEnergyUniformEstimate.lean)
sont aussi formalisées pour le passage depuis le graphe d’énergie et pour
chaque passage entre deux ordres forts consécutifs. Elles donnent
l’[estimation uniforme pour le chemin physique](../DufetelleMath/MathematicalFinance/TangentHigherPhysicalRegularity.lean)
à partir d’une estimation uniforme au niveau énergie. La récurrence
utilise les bornes des commutateurs et le graphe fermé à chaque ordre.
La [continuation supérieure](../DufetelleMath/MathematicalFinance/TangentHigherPhysicalContinuation.lean)
donne l’isomorphisme borné sur le chemin physique pour toute source dans
`L²(H^s)`. L’ancre est la diffusion périodique avec dérive, y compris le
mode zéro. Une seule constante borne la norme de l’inverse sur
`[0,1]`. Le résultat utilise la continuité jointe des jets spatiaux
primitifs jusqu’à l’ordre `s+2` et les hypothèses du chemin d’énergie sur
la corrélation et les dérivées temporelles de `p` et `q`.
L’[identité entre les deux graphes](../DufetelleMath/MathematicalFinance/TangentHigherPhysicalInterpolation.lean)
montre que l’inverse fort, plongé dans le graphe d’énergie, donne
l’inverse faible pour la source plongée dans `L²(H⁻¹)`.

### Dépendance des constantes de continuation

Sur le chemin physique, posons
`qθ = (1 − θ) + θq` et `πθ = ((1 − θ) + θqπ) / qθ`.
Le lemme [`hasDerivAt_interpolatedConditionalDensity`](../DufetelleMath/MathematicalFinance/TangentReferenceInterpolation.lean)
établit la formule

    ∂t πθ = (θq / qθ) ∂t π + [θ(1 − θ)(π − 1) / qθ²] ∂t q.

Par exemple, fixons `q(t,x) = 1 + sin(nt) cos(2πx)/2` et
`π(y) = 1 + cos(2πy)/2`. La densité `p = qπ` reste minorée par
`1/4`, ses dérivées spatiales sont uniformément bornées à chaque ordre
fixé et `∂t π = 0`. Pour `θ = 1/2` en `(t,x,y) = (0,0,0)`,
`∂t πθ = n/16`. La borne uniforme du poids temporel le long de ce chemin
requiert donc un contrôle supplémentaire de `∂t q`. Lean établit la
formule de dérivation de `1/πθ` et majore sa croissance relative à
partir des dérivées temporelles de `p` et `q` et de leurs minorants. Le
lemme `exists_interpolatedTangent_time_weight_of_primitive_derivatives`
construit cette famille de poids et sa dérivée sur le chemin physique.
Au point `θ = 1`, la [normalisation par fibre](../DufetelleMath/MathematicalFinance/TangentConditionalReference.lean)
remplace `p` par `π = p/q`, laisse le moment conditionnel et les deux
courants tangents identiques, et fixe la marginale de référence à un.
Le chemin auxiliaire interpole alors les champs normalisés. Le
[théorème d’inversion au point final](../DufetelleMath/MathematicalFinance/TangentHigherConditionalEndpoint.lean)
donne l’inverse fort sous le seul contrôle temporel de `∂t π`.
La même réduction donne l’inverse à l’ordre énergie sous les hypothèses
spatiales de cet ordre.

### Estimations de l’annexe A

Pour un bilan pondéré de la forme `E′/2 + g₀ D² ≤ K[A² + AD + (A+D)F]`,
l’[absorption et l’intégration](../Foundations/Analysis/DissipativeEnergyBudget.lean)
donnent les constantes du manuscrit `L = 4(K + K²/g₀ + 1)` et
`S = L exp(L P₊ T)`. Sous `A² ≤ P₊ E` et à trace nulle, elles donnent
`A(t)² ≤ P₊ S ∫ F²` à tout instant et
`∫ D² ≤ L(1 + T P₊ S) ∫ F² / g₀`.
La [borne du courant principal](../DufetelleMath/MathematicalFinance/TangentPrincipalFluxBudget.lean)
utilise les normes uniformes sur la cellule unité et donne
`P₀ = ‖am/2‖∞ (1 + ‖π‖∞ ‖m‖∞) + ‖C‖∞ + ‖η²/2‖∞`.
Le courant ainsi borné agit sur les couples de gradients de carré
intégrable. Il coïncide avec le courant principal du générateur sur
les champs lisses à marginale nulle.
Si `Bᵢ` borne les dérivées spatiales jusqu’à l’ordre `s+2` du coefficient
`i` de la liste `(am, p, (m−1)/q, C, η², b)`, posons
`bᵢ = 2^(s+2) Bᵢ`. La [borne du générateur fort](../DufetelleMath/MathematicalFinance/TangentHigherPhysicalBudgets.lean)
donne `K_L = b₀ (1 + b₁ b₂) + b₃ (1 + b₁ b₂/2) + b₄/2 + b₅`.
Pour des bornes uniformes en temps, elle donne
`‖uₜ‖_{L²(Hˢ)} ≤ ‖Lu‖_{L²(Hˢ)} + K_L ‖u‖_{L²(Hˢ⁺²)}` sur le
graphe parabolique.
Les [commutateurs mixtes des termes de courant](../DufetelleMath/MathematicalFinance/TangentMixedFluxCommutators.lean)
donnent des bornes de `L²` par des sommes finies sur les indices de
Leibniz. Pour un produit local, la soustraction du terme principal
élimine l’indice nul du coefficient. Pour un noyau de fibre, les
intégrations par parties périodiques transfèrent les dérivées en facteur
sur les coefficients et le développement en prix élimine le terme de
plus haut ordre. Dans les deux cas, les normes de la perturbation
portent sur des dérivées d’ordre total strictement inférieur à celui
du commutateur. Le [reste du courant en facteur](../DufetelleMath/MathematicalFinance/TangentPhysicalFluxRemainders.lean)
combine le commutateur de `η²/2` sur `∂ᵧu` et la dérivée mixte du
terme de dérive `((η²)ᵧ/2 − b) u`. Lean vérifie la décomposition exacte
et la borne de `L²` par les jets des deux multiplicateurs. Le reste du
courant en prix comprend trois commutateurs sur les dérivées premières
et trois termes d’ordre inférieur agissant sur le champ. Lean borne la
somme des six termes par les jets des coefficients locaux et des noyaux
de fibre. Pour chaque multi-indice d’ordre au plus `k`, tous les
termes restants portent sur des dérivées d’ordre au plus `k` du champ.
La norme maximale du graphe Sobolev les majore. La somme des budgets
sur les deux courants et sur tous les multi-indices donne `R_k`, qui
ne dépend que des jets des coefficients. La [coercivité principale de l’annexe A](../DufetelleMath/MathematicalFinance/TangentAppendixPrincipal.lean)
utilise le coefficient `g₀ = (1 − ρmax)/(2P) · min(a₀ m₀/J₀, η₀²)`,
où `J₀` majore la moyenne pondérée de `1/m` sur les fibres. L’intégration
par parties en facteur donne le terme signé de la moyenne mixte. Sa
valeur absolue est majorée par `‖m‖∞ ‖Cᵧ‖∞ A D`, où `A` et `D` sont les
normes quadratiques du champ et de son gradient, sommées sur les
multi-indices. La borne s’applique aux deux courants physiques. Le
regroupement scalaire des termes donne la formule `K` du manuscrit,
avec les facteurs deux qui couvrent les deux courants et la source.
La [borne des erreurs de test](../DufetelleMath/MathematicalFinance/TangentAppendixCurrentBudget.lean)
utilise le produit de la norme du gradient du poids et du flux total,
puis le produit du poids et des restes de flux. Après sommation, la
borne est `W A (2 P₀ D + R_k A) + W R_k A D` dans les normes
quadratiques de l’annexe. Le [bilan temporel pondéré sur le cœur lisse](../DufetelleMath/MathematicalFinance/TangentAppendixWeightedEnergy.lean)
traite la dérivée de source d’ordre `s+1` par intégration par parties,
ce qui ne demande que sa norme `Hˢ`. La somme des tests introduit
`cₖ = √#{α : |α| ≤ k}` et le terme du poids ne requiert qu’une dérivée
temporelle. L’identité de la dérivée d’énergie de l’équation physique
et les bornes spatiales donnent `E′/2 + g₀ D² ≤ K[A² + AD + (A+D)F]`.
La comparaison `A² ≤ P E` permet d’appliquer `L` et `S` aux trajectoires
lisses à trace nulle sous un bilan uniforme en temps. La [conversion dans les normes maximales](../DufetelleMath/MathematicalFinance/TangentAppendixGraphComparison.lean)
donne les coefficients carrés `Cₜ = P S` pour la trace et
`Cᵤ = T P S + L(1+T P S)/g₀` pour la valeur spatiale intégrée.
Sur le graphe fort, sous les deux majorations correspondantes,
`K_L` donne la constante `1 + (1+K_L) √Cᵤ + √Cₜ` pour la somme
de la valeur, de la trace et de la dérivée temporelle. Sur le
[graphe Sobolev fermé](../DufetelleMath/MathematicalFinance/TangentAppendixClosedEnergy.lean),
les normes quadratiques sont continues et coïncident avec les normes
lisses. L’énergie multiplie chaque coordonnée de dérivée par le poids
physique, ce qui prolonge exactement l’énergie lisse et la comparaison
`A² ≤ P E`. L’approximation par les jets lisses de marginale nulle
passe par la projection complémentaire à tout ordre. La
[coercivité principale fermée](../DufetelleMath/MathematicalFinance/TangentAppendixClosedPrincipal.lean)
utilise le courant borné sur les paires de dérivées de chaque
coordonnée. Elle prolonge exactement la coercivité lisse avec le même
`g₀` sur le noyau de la projection. Le [test fermé des courants physiques](../DufetelleMath/MathematicalFinance/TangentAppendixClosedFluxTest.lean)
apparie leurs jets aux gradients pondérés avant de prendre la
divergence. Il coïncide avec le test lisse. Sur le graphe spatial de
marginale nulle, la différence entre le test complet et le test
principal garde la borne `W A (2 P₀ D + R_k A) + W R_k A D`. Le
[test de la source sur le graphe fermé](../DufetelleMath/MathematicalFinance/TangentAppendixClosedSourceTest.lean)
apparie directement les dérivées d’ordre au plus `s`. À l’ordre
`s+1`, il reporte une dérivée sur le champ pondéré. La continuité
jointe en l’état et la source conserve la borne
`2 cₖ W ‖f‖ₕˢ (A+D)`. Le [budget d’énergie spatial fermé](../DufetelleMath/MathematicalFinance/TangentAppendixClosedEnergyRate.lean)
assemble cette borne, les deux courants et la contribution de
la dérivée du poids avec les mêmes `g₀` et `K`. L’[identité d’incrément fermée](../DufetelleMath/MathematicalFinance/TangentAppendixClosedIncrements.lean)
décompose la variation d’énergie en une paire pondérée de jets et la
variation du poids. Le test faible de la source reproduit cette paire
quand la source est la restriction d’un jet fort. Appliqué à
l’opérateur spatial physique, il reproduit le test des deux courants.
Le taux spatial peut donc être écrit avec le résidu `f − A u`, la
dérivée faible en temps selon l’équation du graphe. La
[formulation bilinéaire bornée du test de la source](../DufetelleMath/MathematicalFinance/TangentAppendixClosedSourceTest.lean)
varie continûment en norme d’opérateur le long du chemin physique.
Sur un sous-intervalle intérieur, la
[formule d’incrément temporel](../DufetelleMath/MathematicalFinance/TangentAppendixClosedTimeIncrement.lean)
remplace la différence d’état par l’intégrale de la dérivée faible.
Les [quotients d’incrément intégrés](../Foundations/Analysis/TimeEnergyDifferenceQuotients.lean)
convergent pour les deux termes d’état en exploitant les translations
dans les espaces de Bochner de carré intégrable. Leur limite est deux
fois le test de la dérivée faible. Lorsque le poids a une dérivée
temporelle bornée en norme uniforme, la contribution du poids converge
par domination. Ces deux limites donnent l’identité intégrée exacte sur
les sous-intervalles intérieurs du graphe, avec la trace continue et la
dérivée faible en temps. Sur le tore unité, la [dérivée du poids physique](../DufetelleMath/MathematicalFinance/TangentAppendixClosedWeightTime.lean)
se déduit de la dérivée ponctuelle de `π` lorsqu’elle est continue
conjointement en temps et en espace. Si `π ≥ π₀ > 0` et
`|∂ₜπ| ≤ Dπ`, le poids prolongé a une dérivée en norme uniforme
bornée par `Dπ/π₀²`. Aucune dérivée spatiale de `∂ₜπ` n’intervient.
Le [raccord abstrait aux extrémités](../Foundations/Analysis/TimeEnergyDifferenceQuotients.lean)
utilise la continuité de la trace d’énergie et l’intégrabilité du
taux. Sur le [graphe parabolique fermé](../DufetelleMath/MathematicalFinance/TangentAppendixClosedGraphPath.lean),
le prolongement à la droite entière conserve la trace intermédiaire
et la relation de primitive sur l’intervalle physique. Le taux testé
est intégrable et l’identité d’énergie vaut jusqu’aux deux
extrémités, avec énergie initiale nulle. Les
[bornes intégrées](../Foundations/Analysis/DissipativeEnergyBudget.lean)
donnent `L` et `S` lorsque ce taux satisfait presque partout le
bilan de l’annexe A et que l’état est comparé à son énergie. Le
[graphe fort à marginale nulle](../DufetelleMath/MathematicalFinance/TangentAppendixClosedGraphBound.lean)
satisfait ce bilan avec la source égale à l’opérateur parabolique
physique appliqué à l’état. Des majorants uniformes sur l’intervalle
donnent `Cₜ = P S` pour la trace et `Cᵤ = T P S + L(1+T P S)/g₀`
pour la valeur, au carré. La norme somme de la valeur, de la trace et
de la dérivée temporelle est majorée par la norme de la source
multipliée par `1 + (1+K_L) √Cᵤ + √Cₜ`. Le
[graphe fermé de l’équation marginale](../DufetelleMath/MathematicalFinance/TangentAppendixHigherMarginal.lean)
projette le courant physique sur `((aℓ)ₓ + aℓ)/2` et la source sur
sa moyenne de fibre, de norme de Bochner au plus égale à celle de la
source initiale. La différence entre l’état et sa marginale relevée
appartient au graphe à marginale nulle. Sous les deux estimations de
constantes `Bₐ` et `Bᵤ`, la reconstruction de l’inverse donne la
borne `Bₐ + Bᵤ(1+‖L‖ Bₐ)` dans la norme somme. Les mêmes jets
donnent [le majorant `1+K_L` pour la norme du générateur parabolique](../DufetelleMath/MathematicalFinance/TangentHigherPhysicalBudgets.lean).
Dans l’[équation scalaire](../DufetelleMath/MathematicalFinance/TangentAppendixScalarEnergy.lean),
le poids vaut un et la dérivée de facteur du marginal relevé est
nulle. La [coercivité du courant principal et son reste de Leibniz](../DufetelleMath/MathematicalFinance/TangentAppendixScalarFlux.lean)
donnent `g₀ = a₀/2` et `K = Rₖ + 2 cₖ` pour `a ≥ a₀ > 0`.
L’identité d’énergie primitive permet d’intégrer ce bilan jusqu’aux
extrémités. La [constante scalaire explicite](../DufetelleMath/MathematicalFinance/TangentAppendixScalarBound.lean)
utilise `L = 4(K+K²/g₀+1)`, `S = L exp(L T)`,
`Cᵤ = TS + L(1+TS)/g₀` et `Kₗ = 2^(s+2) Bᵥ`, où `Bᵥ`
borne les jets de la variance locale. On obtient
`Bₐ = 1 + (1+Kₗ) √Cᵤ + √S` dans la norme somme. Cette borne
s’applique à la marginale du chemin physique et à sa source projetée.
Pour le passage à la norme de la section 5, Lean construit l’élément
de `Zˢ` à partir de la valeur forte et de sa trace. Le facteur
`4 · 2^(s+2)` multiplie la norme somme de ces deux composantes.
Il majore aussi, lorsqu’on l’applique à toute la norme somme, la norme
renormalisée complétée par la dérivée temporelle.

Pour la référence homogène, l’[identité d’énergie par mode](../Foundations/Analysis/ForcedFourierModalEstimates.lean)
est valable pour les sources de carré intégrable. La partie imaginaire
du taux disparaît du bilan de l’amplitude. Les trois normes d’un mode
amorti sont contrôlées par son taux réel, le rapport entre les deux
parties du taux et le poids spatial fourni. Le mode zéro a les bornes
`T` en norme de Bochner et `√T` en norme uniforme. Pour chaque mode
non nul du tore unité, les [bornes physiques](../DufetelleMath/MathematicalFinance/PeriodicHigherConstantDiffusion.lean)
emploient le poids spectral `1 + |ζ|²`. Avec `ω₀ = 2π`, le facteur
`2 + 2/ω₀²` borne le rapport poids-dissipation et `1/ω₀` borne le
rapport dérive-dissipation. La [sommation des budgets spectraux](../Foundations/Analysis/ForcedFourierSpectralEstimates.lean)
contrôle les trois sommes pondérées pour les solutions modales. Elle
couvre la trace à tout instant et traite le mode zéro avec ses constantes
propres. L’[identification de Duhamel sur le graphe fort](../DufetelleMath/MathematicalFinance/PeriodicHigherFourierModes.lean)
vaut pour toute trajectoire de diffusion périodique à coefficients
constants. La valeur de Bochner et sa dérivée temporelle coïncident
presque partout avec les coefficients modaux. Sur le tore unité, la trace
continue coïncide à chaque instant, y compris aux extrémités.
La [borne pour l’inverse homogène](../DufetelleMath/MathematicalFinance/PeriodicHomogeneousInverseBound.lean)
utilise les normes de Fourier de poids `(1 + |ζ|²)^s`. Le carré de la
norme de la source est fini par Parseval et il est majoré par
`3^(s+1)` fois le carré de sa norme de Bochner dans le graphe à norme
maximale. Après extraction des racines et prise du supremum de la trace,
la constante de la norme somme vaut
`KZ · (C + √C) + √(1 + ω₀⁻²)` avec `C = max(T, 2 + 2/ω₀²)`.
La [conversion vers les normes de graphe](../DufetelleMath/MathematicalFinance/PeriodicHomogeneousGraphBound.lean)
majore chaque dérivée par la norme de Fourier. En norme de Bochner,
le carré de la norme maximale est majoré par la somme des carrés des
coordonnées. Le nombre de dérivées d’ordre au plus `j` est au plus
`(j+1)²`. Le facteur global de conversion est donc
`(s+3) · √(3^(s+1))`. En multipliant la constante de Fourier par ce
facteur, on obtient une borne pour la somme physique avec trace. Pour
`KZ = 1`, elle majore la norme d’opérateur de l’inverse sur le graphe
parabolique public. La surjectivité vient de la résolution de Fourier,
et le même majorant donne l’injectivité.

### Représentant continu et produit spatial du §5

Le [représentant continu sur la cellule unité](../DufetelleMath/MathematicalFinance/PeriodicUnitSobolevContinuous.lean)
est un opérateur linéaire borné de `H²` vers `C⁰` de norme au plus
quatre pour le graphe à norme maximale. Sur les champs lisses,
l’estimation vient de quatre intégrales, portant sur la valeur, les
deux dérivées premières et la dérivée mixte. L’extension concorde
presque partout avec la coordonnée de valeur du graphe Sobolev.

La [multiplication Sobolev bornée](../DufetelleMath/MathematicalFinance/PeriodicUnitSobolevProduct.lean)
prolonge le produit ponctuel à partir des champs lisses. À l’ordre
`r+1`, avec `r ≥ 4`, le membre droit de l’estimation du §5 a pour
constante `4 · 2^(r+1)` dans les normes maximales des graphes.
La formule de Leibniz sépare les facteurs par ordre. Dans chaque
terme, l’un des deux facteurs possède les deux dérivées supplémentaires
nécessaires à la borne uniforme à l’ordre inférieur. Le produit
commute avec la restriction des graphes et donne la même estimation
pour les champs de Bochner de carré intégrable lorsque leurs
restrictions sont bornées en temps.
Le [graphe de l’intersection périodique en temps](../DufetelleMath/MathematicalFinance/PeriodicSobolevTimeProduct.lean)
est complet. Ses deux coordonnées représentent un même champ après
restriction spatiale. Le produit est déterminé par ses valeurs pour
chacune des deux coordonnées. La
[projection sur la marginale relevée](../DufetelleMath/MathematicalFinance/PeriodicSobolevTimeOperators.lean)
agit sur ces deux coordonnées, préserve leur relation et a norme au
plus un. Les quatre opérateurs de la source `B*`, `∂xy`, `∂yy/2`
et `∂y` ont également une norme au plus un de l’algèbre réelle
renormalisée vers `Yˢ`. Pour `s ≥ 4`, la norme somme du produit
est au plus `4 · 2^(s+2)` fois le produit des normes sommes. Le même
facteur donne la [norme sous-multiplicative de l’algèbre réelle](../DufetelleMath/MathematicalFinance/PeriodicSobolevTimeAlgebra.lean).
L’algèbre est unitaire et complète. Pour `‖x‖ < 1`, la série géométrique
alternée représente l’inverse de `1 + x`. Pour `‖x‖ ≤ 1/2`, cet inverse
a une norme au plus `‖1‖ + 2`. Les
[séries binomiales en algèbre de Banach](../Foundations/Analysis/BanachBinomial.lean)
sont analytiques sur la boule unité pour les exposants réels de valeur
absolue au plus un, sur les corps réel et complexe. L’identité de
Vandermonde donne le produit des séries. Pour les exposants `1/2`
et `−1/2`, elle identifie une racine dont le carré vaut `1+x` et
son inverse. Les [deux facteurs dans l’algèbre temporelle réelle](../DufetelleMath/MathematicalFinance/PeriodicSobolevTimeFractionalPowers.lean)
ont chacun une norme au plus `‖1‖ + 2` pour `‖x‖ ≤ 1/2`. Sur
la boule ouverte, l’évaluation en temps et en espace est contractante
et commute avec les séries. Les deux facteurs représentent donc la
racine carrée réelle positive de `1+x` et son inverse en chaque point.
La [source périodique normalisée](../DufetelleMath/MathematicalFinance/PeriodicNormalizedNonlinearSource.lean)
assemble les quatre termes de l’équation (1). Sous les conditions de
demi-boule pour les quatre perturbations relatives, le produit des
facteurs de prix est borné par `(‖1‖ + 2)^4`. La majoration `M_N`
en normes de référence en découle pour des perturbations de norme au
plus un et les opérateurs spatiaux contractants. Le
[raccord au rayon des données](../DufetelleMath/MathematicalFinance/PeriodicPhysicalNonlinearSource.lean)
contrôle les quatre variations relatives. Il utilise la contraction
de la projection de fibre pour `q'−q` et le développement du produit
pour `A'−A`. L’évaluation de la projection est l’intégrale du champ
continu en facteur à chaque temps. Si les quatre champs de référence
sont inversibles et que la racine de référence représente la branche
positive, les deux coefficients normalisés retrouvent le quotient
physique `a'v'q'/A'` et sa racine carrée positive. La majoration
`M_N` s’applique ainsi aux données du rayon réel. La [carte des six incréments](../DufetelleMath/MathematicalFinance/PeriodicNonlinearSourceAnalytic.lean)
est analytique réelle sur la boule ouverte de rayon `R`. Les quatre
variations relatives sont analytiques par continuité linéaire de la
projection et continuité bilinéaire du produit. Leurs normes sont au
plus `1/2`, dans le domaine des séries des facteurs de prix.
La [borne de Cauchy en norme d’opérateur](../Foundations/Analysis/ComplexCauchyBounds.lean)
donne `‖Dʲf‖ ≤ (2j/R)^j M` sur la demi-boule fermée pour toute carte
complexe analytique majorée par `M` sur la boule ouverte de rayon `R`.
On applique l’estimation de Cauchy d’ordre un le long de droites
complexes à chaque dérivée successive, puis on passe à la limite au
rayon `R/(2j)`. La [complexification projective](../Foundations/Analysis/ProjectiveComplexification.lean)
d’un espace de Banach réel est complète. L’inclusion réelle est
isométrique et le prolongement complexe d’un opérateur linéaire borné
conserve sa norme. La norme projective est sous-multiplicative pour une
algèbre commutative et l’inclusion préserve alors le produit et l’unité.
Le [prolongement holomorphe de la source périodique](../DufetelleMath/MathematicalFinance/PeriodicNonlinearSourceComplex.lean)
utilise les prolongements de la projection de fibre et des quatre
opérateurs de Bochner. Il satisfait la même majoration `M_N` sur la
boule complexe ouverte. Les séries binomiales convergentes et les
inverses d’éléments inversibles commutent avec l’inclusion réelle.
La restriction redonne donc la source réelle et la borne de Cauchy
`Hⱼ = (2j/R)^j M_N` s’applique aux dérivées réelles et complexes sur
la demi-boule fermée pour la norme maximale des six incréments.

Le [graphe renormalisé à trace nulle](../DufetelleMath/MathematicalFinance/PeriodicRenormalizedHigherEnergyGraph.lean)
est complet pour `‖u‖_Z + ‖uₜ‖_Y` et linéairement équivalent au graphe
parabolique de l’annexe A. Toute borne d’inverse exprimée dans cette
norme devient une borne d’opérateur sur le graphe renormalisé.
Sur le tore unité, l’[inclusion des données continues](../DufetelleMath/MathematicalFinance/PeriodicContinuousDataEmbedding.lean)
est bornée par `4 · 2^(s+2) (1 + √T)`. Le terme `1` vient de la
restriction spatiale de la trace et `√T` de la norme de Bochner du
chemin de données. La [norme des cinq chemins encodés](../DufetelleMath/MathematicalFinance/PeriodicContinuousDataEmbedding.lean)
est exactement la somme de leurs normes uniformes multipliée par cette
constante. Le passage du [produit en norme somme de l’état et des données](../DufetelleMath/MathematicalFinance/PeriodicSourceSumNorm.lean)
aux six incréments de l’algèbre est contractant. La composition est donc
analytique sur la boule ouverte de rayon `R` et garde les bornes `Hⱼ`
sur la demi-boule fermée pour les chemins continus de coefficients.

La [dérivée d’état de la source](../DufetelleMath/MathematicalFinance/PeriodicNonlinearSourceDerivative.lean)
fait apparaître `u − pℓ(u)` dans le flux diagonal et `u − pℓ(u)/2`
dans le flux mixte, avec `ℓ(u) = P(vu)/A − P(u)/q`. L’évaluation de
`ℓ(u)` donne les deux rapports des intégrales de fibre. Pour `q = Pp`
et `A = P(vp)` inversibles, la [règle d’extraction des facteurs constants sur la fibre](../DufetelleMath/MathematicalFinance/PeriodicTangentMoment.lean)
donne `ℓ(u) = P((v/A − 1/q)u)` dans l’algèbre temporelle.
Dans le [graphe spatial fort](../DufetelleMath/MathematicalFinance/PeriodicTangentSourceSpatial.lean),
la divergence négative des deux courants tangents est l’opposé des
quatre termes spatiaux de la source. La preuve utilise la commutation
de chaque dérivée avec la restriction d’ordre. Sur ce graphe, le
[produit de Sobolev par un jet lisse](../DufetelleMath/MathematicalFinance/PeriodicUnitSobolevProduct.lean)
coïncide avec le multiplicateur borné. Dans l’[espace de Bochner](../DufetelleMath/MathematicalFinance/PeriodicTangentBochner.lean),
le différentiel de la source est presque partout l’opposé du générateur
spatial lorsque les six champs de référence ont les mêmes représentants
que les coefficients tangents. L’égalité ponctuelle suffit à vérifier
cette compatibilité pour les familles de jets continus. Sur le graphe
renormalisé à trace nulle, la dérivée de Fréchet du résidu d’état
`u ↦ uₜ − N(p+u)` à la référence coïncide alors avec l’opérateur
parabolique physique. Pour une [référence physique aux jets joints continus](../DufetelleMath/MathematicalFinance/PeriodicPhysicalReference.lean),
les chemins de Sobolev construisent les six champs primitifs et la
racine positive du coefficient diagonal. Les quatre diviseurs de
référence `a`, `v`, `q` et `A` sont inversibles dans l’algèbre. Les
valeurs des six coefficients recalculés donnent les représentants
physiques requis, et le majorant d’inverse de l’annexe A se transporte
à la dérivée d’état dans la norme de la section 5. Le passage au
théorème de contraction utilise les bornes de la source dans cette
norme somme.

Pour une branche de zéros d’un résidu analytique, le [majorant par résidu et le théorème implicite](../Foundations/Analysis/PreconditionedResidualRadii.lean)
donnent la continuité puis l’analyticité locale. Quand la dérivée d’état
préconditionnée est à distance au plus `1/2` de l’identité, l’inverse de
la dérivée d’état du résidu est borné par `2B`. La formule du différentiel
de la branche donne alors `U₁ = 2BH₁` sous la borne sur la dérivée en
données. La seconde différentiation de l’équation donne
`J D²u[v,w] = −D²F[(v,Du v),(w,Du w)]`. Avec la borne `H₂` du
hessien dans la norme somme sur les directions, on obtient
`U₂ = 2BH₂(1+U₁)²`. La troisième différentiation donne un terme avec
la dérivée troisième du résidu et trois termes qui font intervenir
son hessien et la dérivée seconde de la branche. Les bornes en norme
somme donnent `U₃ = 2B[H₃(1+U₁)³ + 3H₂(1+U₁)U₂]`. Pour une
[source analytique sur le produit en norme somme](../Foundations/Analysis/PreconditionedSourceBranch.lean),
les estimations de la source donnent la variation du résidu et de sa
dérivée d’état dans (4). Sous la borne d’inverse `B` à la référence,
la branche obtenue est unique dans la boule fermée des états pour
chaque donnée de rayon `Rd`. Elle est analytique sur l’intérieur de
la boule des données, y satisfait (5), et conserve le majorant
a posteriori par le résidu sur la boule fermée.

La [branche périodique](../DufetelleMath/MathematicalFinance/PeriodicRecalibrationBranch.lean)
instancie cette construction avec la source recalculée et les cinq
chemins continus en norme somme. La dérivée du résidu centré à la
référence est la dérivée d’état du résidu parabolique. Les constantes
`H_j = (2j/R)^j M_N` donnent les rayons `Rp`, `Rd` et les trois bornes
`U_j` du manuscrit dès que la dérivée d’état à la référence est inversible
et que son inverse est borné par `B`. La branche existe pour le résidu
centré `u_t + N(0) − N(u,e)`. Lorsque la référence satisfait l’équation (1)
au sens de la primitive de Bochner, la densité `p+u` satisfait la même
équation avec les données perturbées et retrouve la trace initiale de `p`.
[Primitive non forcée](../DufetelleMath/MathematicalFinance/PeriodicUnforcedReference.lean)

La [marge physique sur le cylindre](../DufetelleMath/MathematicalFinance/PeriodicPhysicalAdmissibility.lean)
est uniformément positive pour des champs de référence ponctuellement
admissibles. Si la norme somme de l’état et des données est au plus
la moitié de cette marge, la densité, les deux variances et la volatilité
du facteur restent strictement positives et la corrélation reste dans
`(−1, 1)`. Les [conditions sur les quatre inverses](../DufetelleMath/MathematicalFinance/PeriodicNonlinearSourceAnalytic.lean)
admettent un rayon positif sous tout plafond positif. On peut donc choisir
`R` sous la demi-marge en conservant les estimations de Cauchy. Dans les
boules de contraction, la norme somme est au plus `Rp + Rd ≤ R/2`.

Pour une référence lisse du tore unité avec les hypothèses quantitatives
sur la densité conditionnelle, l’inverse au bout du chemin physique
fournit le majorant `B` dans la norme d’état. La construction récupère
les six champs de référence et la racine positive, choisit `R` sous la
demi-marge, puis obtient la branche analytique et les constantes `H_j`
correspondantes. Le certificat conserve les quatre contraintes sur les
inverses, utilisables pour retrouver le quotient physique.
[Branche à la référence physique](../DufetelleMath/MathematicalFinance/PeriodicPhysicalReferenceBranch.lean)

Les [restes intégraux le long d’un segment](../Foundations/Analysis/TaylorSegmentRemainder.lean)
donnent les facteurs `1/2` au premier ordre et `1/6` au second ordre.
On applique le théorème de Taylor à `t ↦ u(e + tv)` sur `[0,1]`, puis
on intègre le poids `(1−t)^n/n!`. Pour la branche analytique, les bornes
`U₂` et `U₃` donnent respectivement `U₂ ‖v‖²/2` et `U₃ ‖v‖³/6` pour
tout segment dans la boule ouverte des données. La translation par la
densité de référence s’annule dans les deux restes.

La [projection du résidu périodique non linéaire](../DufetelleMath/MathematicalFinance/PeriodicNonlinearMarginal.lean)
donne l’équation scalaire centrée. Le flux de prix satisfait exactement
`P(cp) = a Pp` lorsque la variance locale est constante sur les fibres.
Les trois termes contenant une dérivée du facteur disparaissent en
norme de Bochner. À un zéro du résidu centré, le taux marginal est donc
`B* ((a+δa) P(p+u) − a Pp)` lorsque la variance locale perturbée reste
constante sur les fibres et que les hypothèses du quotient sont satisfaites.
La [conservation de la masse](../DufetelleMath/MathematicalFinance/PeriodicNonlinearMass.lean)
utilise le mode de Fourier nul, identifié à l’intégrale spatiale. Les
quatre termes du générateur s’y annulent. Le taux de ce mode est nul et
la trace initiale de l’incrément est nulle. L’intégrale de l’incrément
est ainsi nulle à chaque instant, y compris aux extrémités du cylindre.

Pour le cas forcé de la section 5, le [critère de déplacement au centre](../Foundations/Analysis/PreconditionedResidualRadii.lean)
conserve le rayon d’état `Rp` lorsque le résidu reçoit une source
additive `f`. La condition `‖e‖ ≤ min(Rp, Rp/(4BH₁))` laisse `Rp/4`
au déplacement préconditionné de la source, à savoir `B ‖f‖ ≤ Rp/4`.
Ce critère s’applique au [résidu analytique centré](../Foundations/Analysis/PreconditionedSourceBranch.lean).
Pour une source continue, la [coupure initiale en norme de Bochner](../Foundations/Analysis/ShortTimeSource.lean)
a une norme au plus `√τ ‖f‖∞` et rentre dans tout budget positif
pour un `τ > 0` sur un horizon auxiliaire positif. Le prolongement
constant des données après `τ` conserve leur norme uniforme.
Sur la boule ouverte de rayon réduit, l’inverse préconditionné au point
de la branche donne l’analyticité en présence de la source fixe. Un même
`τ` suffit pour toutes les données du rayon réduit. Lorsque la source
continue représente la valeur du résidu spatial à la référence, sa
coupure annule le terme de centrage presque partout sur `(0,τ]`. Le
raccord fournit une branche analytique pour les champs périodiques
lisses en fixant la densité de référence à sa valeur initiale. La
référence fournit le représentant continu de sa source et la borne
d’inverse. Pour un `τ > 0` commun aux données du rayon réduit, la
perturbation restreinte est analytique et satisfait la primitive de
Bochner non forcée avec la valeur initiale prescrite. La source sur le
court intervalle est la restriction de la source auxiliaire.
[Branche au départ d’une densité lisse](../DufetelleMath/MathematicalFinance/PeriodicStationaryRecalibration.lean)
[Calcul stationnaire](../DufetelleMath/MathematicalFinance/PeriodicUnforcedReference.lean) · [Branche analytique forcée](../Foundations/Analysis/PreconditionedSourceBranch.lean) · [Coupure initiale](../Foundations/Analysis/ShortTimeSource.lean)


Les quatre flux de la source au centre ont des représentants continus
en temps lorsque leurs coefficients sont réalisés par les jets spatiaux
continus de la référence. Les opérateurs spatiaux bornés donnent alors
un représentant continu dans `H^s` de la source de Bochner. Pour une
densité stationnaire positive, la densité conditionnelle hérite d’un
minorant strict sur le tore et se prolonge par constance en temps avec
dérivée nulle.
[Source de référence continue](../DufetelleMath/MathematicalFinance/PeriodicContinuousReferenceSource.lean) · [Densité conditionnelle stationnaire](../DufetelleMath/MathematicalFinance/PeriodicStationaryWeight.lean)

La restriction du graphe aux temps de `(0,τ]` conserve l’identité de
primitive à trace initiale nulle. Les opérateurs paraboliques commutent
avec la restriction lorsque leurs coefficients spatiaux coïncident sur
cet intervalle. Si les deux opérateurs sont inversibles, la solution
courte dépend seulement de la restriction de la source. Le prolongement
par zéro de la source courte est isométrique. Sur le graphe périodique,
la trace continue se restreint à chaque instant et la norme d’état
renormalisée est contractante. La borne d’inverse `B` de l’intervalle
auxiliaire vaut donc aussi sur l’intervalle court.
[Restriction du graphe](../Foundations/Analysis/InitialIntervalGraphRestriction.lean) · [Borne périodique](../DufetelleMath/MathematicalFinance/PeriodicInitialGraphRestriction.lean)

Sur l’intervalle court, la restriction commute avec l’évaluation,
la moyenne de fibre, les inverses de référence, les facteurs binomiaux
et les quatre opérateurs spatiaux. Dans le rayon admissible, la source
restreinte est donc exactement le calcul du quotient physique effectué
sur le cylindre court. La primitive non forcée du résidu compensé
utilise cette source locale et conserve la masse de l’incrément à
chaque instant, trace initiale comprise. Le prolongement constant des
cinq chemins courts réalise leurs valeurs d’origine sur ce cylindre.
Dans les coordonnées renormalisées, sa norme est multipliée par le
rapport des échelles `C(T)/C(τ)`.
[Restriction de l’algèbre et du quotient](../DufetelleMath/MathematicalFinance/PeriodicTimeAlgebraInitialRestriction.lean) · [Primitive locale et conservation](../DufetelleMath/MathematicalFinance/PeriodicShortTimeSourceLocality.lean)

Dans les coordonnées de données du cylindre court, le prolongement est
linéaire continu et préserve exactement les cinq chemins après décodage
et restriction. Une fonction analytique sur la boule auxiliaire de rayon
`d` se compose avec ce prolongement sur la boule de rayon
`d C(τ)/C(T)`. Les composantes valeur et dérivée du graphe renormalisé
se restreignent aux mêmes composantes du graphe court. La construction
de la branche auxiliaire expose le témoin de coupure de la source.
[Coordonnées de données et d’état](../DufetelleMath/MathematicalFinance/PeriodicShortTimeDataExtension.lean) · [Témoin de coupure](../DufetelleMath/MathematicalFinance/PeriodicStationaryRecalibration.lean)

Pour une densité initiale lisse et strictement positive, Lean construit
un intervalle court commun et une branche analytique dont les données
vivent sur cet intervalle. Dans le graphe à trace nulle, la dérivée en
temps de l’incrément satisfait l’équation de source recalculée à partir
des champs restreints. La masse de l’incrément est nulle à chaque instant.
Le rayon des données courtes est celui du problème auxiliaire divisé
par le facteur du prolongement.
[Reconstruction de la source restreinte](../DufetelleMath/MathematicalFinance/PeriodicNativeSourceRestriction.lean) · [Branche sur les données courtes](../DufetelleMath/MathematicalFinance/PeriodicShortTimeBranch.lean)

La demi-marge de la référence se transmet au cylindre court.
Sur toute la boule de données courtes, la densité, la variance locale,
la variance du facteur et sa volatilité sont strictement positives.
La corrélation reste de module strictement inférieur à un.
[Demi-marge sur le cylindre court](../DufetelleMath/MathematicalFinance/PeriodicShortTimeAdmissibility.lean)

## Transposition du payoff terminal au §6

La variation directe à densité fixée vérifie `k = δv/v − P(p δv)/A`.
La variation du coefficient de prix est `c(δa/a + k)`. Dans le flux
mixte, les variations de `ρ`, de `η` et de la racine de `c` interviennent
par la règle du produit, y compris à corrélation nulle. Sur la branche,
le premier différentiel résout l’équation d’état avec cette source
directe. La variation mixte utilise le même opérateur et le hessien de
la source sur les deux directions complètes état et données.
[Source directe](../DufetelleMath/MathematicalFinance/PeriodicNonlinearSourceDerivative.lean) · [Équations des variations](../Foundations/Analysis/PreconditionedSourceBranch.lean)

La [transposition de la trace terminale](../Foundations/Analysis/TerminalTraceTransposition.lean)
associe au payoff `Φ` l’adjoint `Φ ∘ tr ∘ L⁻¹`. Cet adjoint est unique
sur l’espace des sources, dépend linéairement de `Φ` et sa norme est
majorée par `‖Φ‖ ‖tr‖ ‖L⁻¹‖`. La [trace périodique d’ordre supérieur](../DufetelleMath/MathematicalFinance/TangentHigherTerminalAdjoint.lean)
instancie cette construction de `X_s^0` vers `H^(s+1)` au temps terminal.
Quand le générateur passe de `L` à `K`
et le payoff de `Φ` à `Ψ`, la variation appliquée à `Lz` vaut
`(Ψ − Φ)(tr z) − λ_K((K − L)z)`. Le signe suit de `Lz = Kz − (K − L)z`
et correspond à l’identité affichée dans le manuscrit.
Si le générateur est conjugué par des équivalences des espaces d’état
et de source et que la trace commute avec l’équivalence terminale,
l’adjoint se transporte par l’inverse de l’équivalence des sources.
La différence en norme d’opérateur est majorée par
`(‖Ψ−Φ‖ ‖tr‖ + ‖λ_K‖ ‖K−L‖) ‖L⁻¹‖`.

Dans le graphe d’énergie, la valeur dans `L²` possède une représentante
continue nulle à l’origine. Elle est obtenue par l’inverse de la
diffusion constante, et sa restriction au temps terminal est une
application linéaire bornée. Pour une source de Bochner à valeurs
dans le dual d’un espace isomorphe à un Hilbert, le fonctionnel de
transposition est représenté de façon unique par une trajectoire
de Bochner dans l’espace primal. La paire intégrée utilise les
formes linéaires originales et la borne inclut les deux normes du
changement de coordonnées. Le transport du fonctionnel par un
changement de coordonnées sur les tests transporte aussi cette
trajectoire. Les bornes linéaires des incréments du générateur et
du payoff donnent alors la même dépendance au pas de transport.
Pour les jets périodiques d’ordre un, cette construction donne
l’unique adjoint terminal dans `L²ₜH¹` de tout opérateur inversible
du graphe d’énergie vers sa source duale. Le facteur de comparaison
entre les normes de jets est `√3`.
[Adjoint du graphe d’énergie](../DufetelleMath/MathematicalFinance/PeriodicEnergyBochnerAdjoint.lean) · [Trace du graphe d’énergie](../DufetelleMath/MathematicalFinance/PeriodicEnergyPivotTrace.lean) · [Représentation intégrale et transport](../Foundations/Analysis/BochnerDualRepresentation.lean)

La trace pivot faible et la trace d’ordre supérieur ont la même
valeur terminale après projection sur le jet d’ordre zéro. Quand
les opérateurs faible et fort s’entrelacent, la paire intégrale
avec l’adjoint de Bochner évalue donc les sources du problème
d’ordre supérieur pour le même payoff.
[Compatibilité des traces et des sources](../DufetelleMath/MathematicalFinance/PeriodicTerminalTraceCompatibility.lean)

Le prix terminal est analytique sur la branche et sa dérivée vaut
`λ(f_e)` sous la borne d’inversibilité du différentiel d’état. La
composition avec la trace périodique renormalisée donne les restes
`‖Φ‖ ‖tr_T‖ U₂ ‖e‖²/2` et `‖Φ‖ ‖tr_T‖ U₃ ‖e‖³/6`.
[Différentiel par transposition](../Foundations/Analysis/AnalyticTerminalPayoff.lean) · [Restes de prix périodiques](../DufetelleMath/MathematicalFinance/PeriodicAnalyticTerminalPayoff.lean)

Sur les fonctions périodiques lisses, les deux intégrations par parties
identifient le générateur adjoint spatial. L’échange des deux facteurs
intégrés sur chaque fibre transpose le moment conditionnel. La
correction du flux mixte porte le facteur `1/2`. Pour une variation
de variance locale seule, la paire spatiale se réduit exactement à
l’intégrale en prix de `h G_Φ`, avec la densité de l’équation (7).
Les deux multiplications et l’intégrale en fibre définissent un
opérateur borné de `L²ₜ H²` vers `L²ₜ L²ₓ`. Sa norme est majorée
par une borne uniforme sur la somme des normes uniformes des
coefficients `p m` et `p C/(2a)`. Le contrôle du produit intégré
avec une direction de variance locale utilise le même facteur.
Sur les jets lisses, l’opérateur coïncide avec (7) presque partout.
Il reste à établir que l’adjoint de Bochner appartient à `L²ₜ H²`.
[Adjoint spatial et densité de risque](../DufetelleMath/MathematicalFinance/PeriodicTangentSpatialAdjoint.lean) · [Opérateur de densité de risque sur les espaces de Bochner](../DufetelleMath/MathematicalFinance/PeriodicLocalVarianceRiskLp.lean)

La variation d’une phase de Fourier est bornée en norme par
`|δ| |ω|`. Le quotient de différences au carré converge vers `ω²`.
Une même borne pour toutes les sommes finies pondérées se transmet à la
série des modes dérivés. Les poids peuvent inclure les intégrales en
temps des carrés des coefficients. Sur le tore unitaire, la
translation est isométrique et multiplie chaque coefficient par
son caractère au pas choisi. Pour une trajectoire de Bochner,
une borne uniforme sur le quotient de différences spatial
contrôle les sommes finies des modes, puis la série des modes
dérivés avec les poids intégrés en temps.
[Translation et quotients de différences de Bochner](../DufetelleMath/MathematicalFinance/PeriodicFourierTranslation.lean) · [Critère spectral par quotients de différences](../Foundations/Analysis/FourierDifferenceQuotient.lean)

À partir des coefficients dérivés, la synthèse orthogonale construit
un champ de Bochner dont le carré de la norme est la somme des
carrés des coefficients. Les trajectoires des coefficients
déterminent le champ. Sur le rectangle physique, le changement de
coordonnées réel est isométrique. Il reproduit la translation
usuelle des représentants continus périodiques. Après
complexification, la translation du rectangle coïncide avec
celle utilisée dans les estimations de Fourier.
[Synthèse des trajectoires de Fourier](../DufetelleMath/MathematicalFinance/PeriodicBochnerFourierSynthesis.lean) · [Translation sur le rectangle physique](../DufetelleMath/MathematicalFinance/PeriodicRectangleTorusTranslation.lean)

La translation agit isométriquement sur tous les jets de Sobolev
périodiques d’ordre entier. Elle translate chaque coordonnée,
commute avec la restriction d’ordre et s’inverse par le pas
opposé. Une coupure finie sur un jet d’ordre inférieur se relève
dans l’espace de Fourier d’ordre supérieur. Les coefficients du
jet relevé suivent les multiplicateurs de dérivation du manuscrit.
Pour un jet de Bochner à coordonnées en nombre fini, la convergence
forte de chaque coordonnée donne un champ limite dans le même
sous-espace fermé de valeurs.
[Translation des jets](../DufetelleMath/MathematicalFinance/PeriodicSobolevTranslation.lean) · [Relèvement de la coupure](../DufetelleMath/MathematicalFinance/PeriodicFourierSobolevLift.lean) · [Limites de Bochner par coordonnées](../Foundations/Analysis/BochnerFiniteProduct.lean)

Sur le graphe d’énergie faible, la translation simultanée de la
valeur et de la source duale conserve l’identité du primitif
et la trace initiale nulle. Elle commute avec l’évaluation
terminale dans le pivot. Pour un opérateur faible inversible,
son conjugué par cette translation a un adjoint obtenu en
transportant les tests dans l’appariement de Bochner.
[Conjugaison sur le graphe d’énergie](../DufetelleMath/MathematicalFinance/PeriodicWeakEnergyTranslation.lean)


Sur les fibres périodiques complètes, la translation commute avec la
moyenne conditionnelle, sa normalisation et le courant horizontal
différentié. Dans les espaces faibles, les deux coordonnées de
gradient et la divergence négative se transportent par la même
translation que la valeur. Quand les neuf coefficients des courants
sont bornés par `C` et changent d’au plus `ε` en norme uniforme, la
différence des générateurs faibles est bornée par `2(3+6C) ε` en norme
d’opérateur. Les dérivées des coefficients périodiques donnent une
constante de Lipschitz spatiale et donc une borne sur `ε` pour
chaque translation.
[Translation des fibres](../DufetelleMath/MathematicalFinance/TangentFibreTranslation.lean) · [Borne du générateur faible](../DufetelleMath/MathematicalFinance/TangentCoefficientOperators.lean) · [Variation des coefficients](../DufetelleMath/MathematicalFinance/PeriodicCoefficientLipschitz.lean)

Les sommes finies des modes de Fourier d’un champ de Bochner
convergent fortement vers ce champ lorsque les ensembles de modes
croissent par inclusion. La synthèse finie dans le jet réel applique
à chaque coefficient les multiplicateurs de dérivation de la
coordonnée demandée.
[Sommes de Fourier de Bochner](../DufetelleMath/MathematicalFinance/PeriodicBochnerFourierSynthesis.lean) · [Synthèse du jet](../DufetelleMath/MathematicalFinance/PeriodicFourierGraphTruncation.lean)

Sur le chemin physique, des jets primitifs d’ordre deux conjointement
continus bornent uniformément les neuf coefficients et leurs dérivées
spatiales. La projection de fibre et les multiplications commutent
avec la translation selon les coefficients translatés. Le commutateur
de la forme faible se relève au graphe parabolique et contrôle la
variation du générateur conjugué en norme d’opérateur.

L’adjoint terminal associé à l’opérateur d’énergie inversible possède
un représentant dans `L²ₜ H²` pour tout payoff périodique dans `H¹`.
La translation axiale du payoff dans le pivot est bornée par
`|δ| ‖Φ‖_{H¹}`. Les invariances du graphe et de l’appariement dual
donnent la borne de différence de l’adjoint. Le critère de Fourier
assemble alors un jet de Bochner d’ordre deux dont la restriction
coïncide avec l’adjoint faible. La paire de cet adjoint avec la source
d’énergie évalue le payoff terminal.
[Gain de Sobolev sur le chemin physique](../DufetelleMath/MathematicalFinance/PeriodicPhysicalAdjointRegularity.lean) · [Payoffs périodiques dans le pivot](../DufetelleMath/MathematicalFinance/PeriodicTerminalPayoffShift.lean) · [Relèvement de Bochner par quotients de différences](../DufetelleMath/MathematicalFinance/PeriodicBochnerSobolevDifference.lean)

La formule (7) se paire avec un jet périodique quelconque dans
`H²`. Pour une direction lisse de variance locale, l’identité entre
la source forte et la densité de risque passe du cœur lisse au
graphe fermé par continuité des deux formes. Dans le temps, elle
donne la même intégrale que l’appariement avec l’adjoint faible dès
que la source duale et les représentants physiques coïncident
presque partout. Le fonctionnel terminal évalue cette intégrale
avec le même adjoint que celui construit par l’inverse d’énergie.
[Appariement de la source spatiale](../DufetelleMath/MathematicalFinance/PeriodicVarianceSourcePairingH2.lean) · [Appariement de Bochner](../DufetelleMath/MathematicalFinance/PeriodicBochnerVarianceSourcePairing.lean)

Pour le corollaire 6.2, le relèvement d’une donnée initiale suivi de la
correction à trace nulle résout l’équation homogène et conserve la
trace prescrite. L’opérateur qui relie les traces est analytique au
voisinage d’un opérateur à trace nulle inversible. Une suite finie de
propagations et de multiplications bornées donne une observation finale
analytique. Pour une suite d’observations adaptée, le produit des
marques passées sort de l’espérance conditionnelle. Lean identifie
alors l’espérance réelle du produit, y compris pour des marques
signées, à la récurrence des noyaux de transition. Si le propagateur
direct et le noyau ont le même appariement avec les tests mesurables
bornés, le prix sur la loi de trajectoire est analytique. Il reste à
construire les propagateurs gelés du modèle périodique et à établir
cet appariement pour la diffusion correspondante.
[Propagation linéaire](../Foundations/Analysis/AnalyticMarkedPropagation.lean) · [Récurrence de Markov](../Foundations/Probability/MarkovMarkedPayoff.lean) · [Analyticité du prix de trajectoire](../DufetelleMath/MathematicalFinance/MarkedKernelPropagation.lean)

Le corollaire 13.3 dispose en outre d’une borne de norme pour le produit
fini d’opérateurs marqués et du reste de Cauchy de constante `2P/r²`
sur la demi-boule complexe. Avec une enveloppe polynomiale en fréquence
sur un disque commun et les hypothèses de mesurabilité indiquées, les
prix marqués se superposent analytiquement. L’inversion de Fourier et
Fubini identifient la superposition à l’intégrale du paiement lisse
compact sous la loi jointe des fixings lorsque les prix réels des marques
coïncident. Le budget de Cauchy intègre le produit des poids
`(1+|ζᵢ|)^j` contre le module de la transformée. Dans le dual des
sources, la différence de prix tangent est exactement l’adjoint évalué
sur le résidu de la tangente proposée. Restent les estimations des
opérateurs gelés sur la branche non compacte, leur appariement à la loi
de la diffusion et la source directe dans les coordonnées conjuguées.
[Majoration de Cauchy](../Foundations/Analysis/ComplexPriceCauchy.lean) · [Superposition des prix marqués](../Foundations/Analysis/FourierMarkedPayoff.lean) · [Certificat par résidu](../Foundations/Analysis/TerminalTraceTransposition.lean)

Pour le corollaire 17.2, les trois chargements déterministes sont
intégrés sur le driver du prix et une copie indépendante. La véritable
loi jointe est gaussienne et ses blocs sont les intégrales de
`u²`, `η²` et `uηρ`. Sous corrélation intérieure, le complément de
Schur du facteur est minoré par `(1−ρ_*²)∫η²`. La loi conditionnelle
et la densité jointe sont identifiées avec la moyenne conditionnelle
affine. Le prolongement de cette moyenne est lisse et borné à tout ordre
tout en coïncidant sur un voisinage du compact de prix.

La carte des paramètres analytiques utilise la racine dans L∞ sur
les courbes de variance déterministes minorées. L’incrément de covariance
dans la direction `h` est l’intégrale de `ηρ h/(2√a)` sur tout le
préfixe. Une forme quadratique complexe coercive donne une enveloppe
gaussienne pour la trace dans L² à poids polynomial, et la formule de
Cauchy fournit une extension holomorphe le long du disque. Les
dérivations spatiales produisent des amplitudes polynomiales avec
au plus un degré supplémentaire par dérivée d’un exposant quadratique.
La branche implicite abstraite avec trace fournie conserve le
différentiel de ce préfixe dans la source de l’adjoint du payoff. Restent
le raccord au graphe de Sobolev non compact et la construction de son
inverse physique après la trace.
[Trace gaussienne effective](../DufetelleMath/MathematicalFinance/PointStartGaussianTrace.lean) · [Holomorphie pondérée](../Foundations/Analysis/GaussianTraceHolomorphy.lean) · [Branche à trace fournie](../Foundations/Analysis/AnalyticSuppliedTrace.lean)

Pour le corollaire 17.3, les traces conjuguées admettent les marques
boréliennes bornées et leur norme d’opérateur est au plus le majorant
uniforme de la marque. La masse est l’appariement L² avec le poids
inverse. Une indicatrice conserve précisément la masse de l’événement
prescrit, tandis que la norme d’un changement d’état fini est contrôlée
par les sommes des bornes sur ses lignes. Pour la carte relative, la
borne du score logarithmique de la marginale compare le supremum de Q
sur chaque bande unitaire à la masse de la bande. La somme fournit
l’injection L² globale de chaque composante de la trace locale. Sous
appariement des propagateurs et des tests à la loi de Markov, le prix
du produit de coupons boréliens est analytique. Les [propagateurs faibles CIR stationnaires](../DufetelleMath/MathematicalFinance/CIRMarkedPivotPayoff.lean) se composent pour une liste finie de dates. Sous l’analyticité des formes physiques de chaque intervalle et le bilan de Gårding à la référence, leur produit marqué donne un paiement analytique et un reste quadratique du prix. L’appariement de cette propagation faible à la loi de Markov de la diffusion reste à établir.
[Marques boréliennes sur la trace](../Foundations/Analysis/WeightedBorelMarks.lean) · [Borne par bandes](../DufetelleMath/MathematicalFinance/PriceBandWeightEmbedding.lean) · [Prix sous la loi jointe](../DufetelleMath/MathematicalFinance/WeightedBorelMarkedPrice.lean)

## Risque des paiements sur le prix au §7

Pour deux lois dont la marginale du prix est la même, l’espérance
d’un paiement du seul prix est la même. Si cette marginale reste
fixée dans un voisinage des paramètres, le différentiel par rapport
à ces paramètres est nul.

Sous les deux identités de perturbation de Duhamel, l’erreur de
premier ordre se réduit à une intégrale sur `0 ≤ u ≤ t ≤ T`.
Une borne uniforme `M` sur son intégrande donne le majorant
`M T²/2`. Si le premier terme est linéaire continu dans l’incrément
et si `M ≤ C ‖e‖²`, le reste quadratique certifie le différentiel.
Les identités pour la diffusion scalaire sur la droite, la
régularité des propagateurs et la densité du noyau de risque
restent à établir.
[Invariance marginale et reste de Duhamel](../DufetelleMath/MathematicalFinance/ScalarRiskOrderedRemainder.lean) · [Intégrale ordonnée](../Foundations/Analysis/OrderedIntegralRemainder.lean)

## Reconstruction des cotations au §8

Pour un strike positif et une courbure strictement positive, Lean
vérifie le différentiel ponctuel de la variance de Dupire. Avec des
contraintes actives de lignes indépendantes et une forme quadratique
définie positive, le système actif est un isomorphisme linéaire. L’écart
d’objectif est la somme du terme quadratique et des multiplicateurs
pondérant les écarts aux contraintes. Des multiplicateurs non négatifs
certifient ainsi l’unique optimum. Les signes stricts des multiplicateurs
et des écarts inactifs se propagent dans un voisinage pour des chemins
continus. Dans l’exemple scalaire, la projection `max(z,0)` est l’unique
solution et sa différentiabilité échoue en zéro. Le raccord des surfaces
continues admissibles au domaine périodique reste à établir.
[Reconstruction et différentiel de Dupire](../DufetelleMath/MathematicalFinance/ActiveQuoteReconstruction.lean)

Sur une fenêtre compacte, les observations linéaires continues de la dérivée de maturité et de la courbure donnent une variance de Dupire analytique en norme de surface. La différentielle de Fréchet évaluée en chaque point redonne le différentiel ponctuel. Lorsque la perturbation de courbure reste sous la moitié de la marge initiale, le rapport des courbures initiale et perturbée donne l’incrément exact et une borne quadratique en norme uniforme.
[Variance de Dupire sur la fenêtre compacte](../DufetelleMath/MathematicalFinance/CompactDupireSurface.lean) · [Incrément et reste quadratique](../DufetelleMath/MathematicalFinance/CompactDupireRemainder.lean)

Une perturbation de prix localisée en strike a une amplitude uniforme
en `ε/(n+1)²`. Sur le plateau de la coupure, sa courbure varie
exactement de `−ε` au strike central, à toute fréquence. La dérivée en
maturité est conservée. Des marges strictes de décroissance en strike
et de convexité, exprimées par les bornes sur la coupure et ses deux
dérivées, assurent les mêmes signes pour les surfaces perturbées.
Au strike central, la variance de Dupire a un écart strictement
positif et indépendant de la fréquence.
[Contre-exemple à la continuité en prix uniformes](../DufetelleMath/MathematicalFinance/DupireUniformPriceObstruction.lean)

## Sensibilités numériques du §9

Sur un sous-espace conforme de dimension finie, la projection orthogonale
sur l’image de l’opérateur donne l’unique minimiseur du résidu continu.
La borne d’inversion `B` contrôle son erreur dans la norme d’état. La
minimalité borne cette erreur par `B ‖L‖ ‖L⁻¹ f − v‖` pour tout
concurrent conforme `v`. Si une famille de concurrents converge dans
la norme d’état, les minimiseurs convergent vers la même tangente.
[Minimisation et convergence](../Foundations/Analysis/LinearLeastSquaresResidual.lean)

Dans le graphe périodique, la norme hilbertienne s’obtient en sommant
les carrés des normes des coordonnées du jet. L’équivalence de Bochner
conserve chaque coordonnée, et le retour vers la norme initiale est
contractif. Le même `B` certifie ainsi le minimiseur pour le résidu
hilbertien. Le produit scalaire d’assemblage est l’intégrale temporelle
de la somme des produits scalaires spatiaux des jets.
[Sources et moindres carrés périodiques](../DufetelleMath/MathematicalFinance/PeriodicHilbertSource.lean)

Le résidu est orthogonal à chaque image d’un élément de base. Lean
vérifie alors les équations normales, la positivité stricte de la forme
de Gram sur les vecteurs de coefficients non nuls et l’identité de
transposition `payoff · c = z · d`.
[Équations normales et transposition](../Foundations/Analysis/LinearLeastSquaresResidual.lean)

Le certificat pour tout candidat `w` inclut les erreurs de l’opérateur
et de la source. Avec `K` et `g` approchés et leurs erreurs bornées par
`εL` et `εf`, sa borne vaut `B (‖g − K w‖ + εf + εL ‖w‖)`.
Une observation terminale linéaire bornée multiplie le certificat de
résidu par la norme de l’observation.
[Certificats de résidu](../Foundations/Analysis/LinearLeastSquaresResidual.lean)

Hors du carré `|n|∞ ≤ N`, le poids spectral est au moins
`1 + 4π² N²`. La somme d’ordre renforcé contrôle la norme de la queue
avec le facteur `(1 + 4π² N²)^(-j/2)`. Sur une maille de temps, la
moyenne de la dérivée donne la pente de l’interpolant affine qui
retrouve l’incrément entre les deux nœuds. La soustraction de cette
moyenne est contractive dans `L²` hilbertien. Les deux estimations
locales contrôlent l’erreur de valeur et l’erreur de dérivée par la
longueur de la maille, fois la norme `L²` de la dérivée correspondante.
La moyenne par maille conserve le primitif à tous les nœuds et donne
une trajectoire continue affine par morceaux. Les estimations locales
au carré s’additionnent. Sur un maillage uniforme de `[0,T]` à `n+1`
mailles, chacune des deux bornes globales garde le facteur `T/(n+1)`.
L’estimation de la dérivée utilise une dérivée seconde dans `L²`.
La troncature rectangulaire agit sur tous les jets de Sobolev, prend
ses valeurs dans un espace d’essai de dimension finie et préserve
la trace initiale nulle. Les deux coordonnées de Bochner convergent
dans leurs normes respectives lorsque la coupure s’étend. Parseval
transmet le facteur de queue `(1 + 4π²N²)^(-j/2)` aux deux
coordonnées du graphe. Dans la norme du graphe à base de maxima,
la borne multiplie ce facteur par `√(3^(s+j+3))` et par la norme
de la trajectoire dans le graphe d’ordre `s+j`.

Une pente par maille dans l’espace de Fourier d’ordre `s+2` donne
une trajectoire continue, affine sur chaque maille fermée et nulle
en zéro. Les valeurs restent dans le même espace de Fourier. La
dérivée dans le graphe est la restriction de Sobolev de la pente
par morceaux. L’image de cette construction linéaire est un espace
d’essai conforme de dimension finie. Sur cet espace, Lean vérifie
l’unicité du minimiseur et ses deux bornes de résidu pour toute
application périodique inversible du graphe vers la source. Les
estimations temporelles s’appliquent aux coordonnées de Bochner,
y compris avec une norme équivalente à une norme hilbertienne. Le
contrôle du taux dans ce cas fait apparaître la norme du changement
de coordonnées. Sur les maillages uniformes, les taux constants
par morceaux approchent toute donnée de Bochner `L²`. La preuve
utilise la densité des fonctions continues bornées et estime
l’erreur d’échantillonnage par leur module de continuité sur
l’intervalle de temps.

Pour une trajectoire du graphe d’ordre `s+j`, si sa dérivée temporelle
a un représentant dans `L²ₜH^{s+2}` et une dérivée dans `L²ₜH^s`, Lean
construit un élément conforme par moyennes des pentes projetées.
L’erreur est majorée par la somme de la borne spectrale et du pas
`T/(n+1)` multiplié par le maximum des deux normes de dérivées
pondérées par les normes des changements de coordonnées hilbertiens.
Pour une trajectoire quelconque, à coupure spatiale fixée, la
restriction de Sobolev est un isomorphisme entre les espaces d’essai
du même ensemble de modes. La densité des taux temporels donne alors
la convergence vers la trajectoire tronquée. L’espace conforme est
croissant en la coupure spatiale. On peut fixer un seuil pour chacune
des deux résolutions. Au-delà des deux seuils, une trajectoire
conforme se trouve dans le voisinage demandé de toute solution
du graphe. Pour les trajectoires régulières, la majoration
spectrale donne explicitement le taux `N⁻ʲ + k` des candidats lorsque
`N ≥ 1`.

La comparaison d’erreur est également certifiée pour tout
minimiseur exact du résidu hilbertien. Elle multiplie l’erreur de
n’importe quel candidat conforme par `B ‖E L‖`, où `E` est
l’identification de la source avec sa norme hilbertienne.
[Comparaison avec le minimiseur](../DufetelleMath/MathematicalFinance/PeriodicFourierTimeMinimizerBound.lean)
[Erreur combinée](../DufetelleMath/MathematicalFinance/PeriodicFourierTimeRate.lean) · [Densité après coupure](../DufetelleMath/MathematicalFinance/PeriodicFourierTimeDensity.lean)
[Espace d’essai et minimiseur](../DufetelleMath/MathematicalFinance/PeriodicConformingSpaceTime.lean) · [Reconstruction et erreurs de Bochner](../Foundations/Analysis/TimeMeshReconstruction.lean) · [Densité et transport des estimations](../Foundations/Analysis/TimeMeshApproximation.lean) · [Borne spectrale dans le graphe](../DufetelleMath/MathematicalFinance/PeriodicFourierGraphTail.lean) · [Troncature dans le graphe parabolique](../DufetelleMath/MathematicalFinance/PeriodicFourierGraphTruncation.lean)

## Obstacles sur les domaines non compacts au §10

Dans le contre-exemple imprimé, les masses proportionnelles à
`2⁻ⁿ` donnent un premier moment direct divergent, car le terme
`2⁻ⁿ eⁿ/2` est minoré par `1/2`. Les masses proportionnelles à
`exp(−n²)` donnent une loi de probabilité avec deux atomes de même
poids sur chaque fibre. Toute puissance réelle de la variance est
intégrable. Le produit conditionnel `Jₙ = cosh²(n)` dépasse tout
majorant sur une fibre de masse positive. La correction des poids
établit l’obstruction aux bornes déduites des seuls moments.
[Contre-exemple des moments en fibre](../DufetelleMath/MathematicalFinance/FibreMomentObstruction.lean)

Pour la densité gaussienne du départ ponctuel, de moyenne
`x₀ − at/2` et de variance `at`, Lean vérifie le score
`−1/(2a) + (x−x₀)²/(2a²t) − t/8`. Ce score est non borné
en prix à chaque temps strictement positif. L’intégrale spatiale
du carré de la dérivée de la racine de la densité vaut `1/(4at)`,
et cette énergie diverge en temps à l’origine.
[Score et énergie du départ ponctuel](../DufetelleMath/MathematicalFinance/PointStartGaussianScore.lean)

Pour le transfert conditionnel, l’inversion de la dérivée d’état
donne une branche locale `C¹` et l’unicité près du point de référence.
Lean vérifie l’équation différentiée sur une branche de résidu constant.
En prenant `K = 2BL`, la borne sur la variation de la dérivée est
`2B M (1+K)^(1+α)` fois la distance des données à la puissance
`α`, sous les bornes sur l’inverse, la dérivée d’état, le graphe de la
branche et le module `M` du différentiel complet. L’intégration
sur le segment donne le facteur `1/(1+α)` du reste. L’application à
Heston sur la demi-droite demande les prémisses dans les espaces pondérés.
[Transfert implicite et reste höldérien](../Foundations/Analysis/ImplicitHolderTransfer.lean)

## Perte d’exposant et constante optimale au §12.1

Pour un poids de fibre `w` de moyenne un, soit `J = ∫ 1/w`.
Le score `J − 1/w` a une moyenne nulle. Sa moyenne pondérée et sa
variance centrée pondérée valent toutes deux `J − 1`. Si `J > 1`,
ce score réfute toute constante strictement inférieure à `J − 1`.
Les trois intégrandes de l’identification sont intégrables dès que
`w` et `1/w` le sont.

Pour `r ≥ 1`, la borne ponctuelle `d² ≤ (J − 1)V` donne la
borne au carré en `L^(2r/(r+1))` par `‖J − 1‖_Lʳ ∫ V` et la
borne d’appariement par `√(∫ V) √(∫ (J − 1)g²)`. La preuve obtient
également l’intégrabilité des intégrandes. Hölder et Jensen
conditionnelle contrôlent le moment de `J`, produit des espérances
conditionnelles de `v` et `1/v`, par les moments inconditionnels
d’ordres `r l` et `−r l′`. Les conditions sur les moments des
profils non compacts sont traitées séparément.
[Perte centrée en fibre et bornes intégrées](../DufetelleMath/MathematicalFinance/CenteredMomentSharpness.lean)

## Trace gaussienne du facteur au §12.2

La loi jointe combine une normale standard pour `X` et, conditionnellement
à `X = x`, deux normales de variance `σ²` et de moyennes `bx` et `−bx`.
Lean identifie cette désintégration et la marginale du facteur,
une normale centrée de variance `σ² + b²`. La loi jointe a une densité
lisse et strictement positive dès que `σ² > 0`. Elle admet un moment
exponentiel quadratique ainsi que tous les moments réels de `exp(βY)`.

La transformée de Laplace conditionnelle donne
`M(x) = exp(σ² β²/2) cosh(βbx)` et
`J(x) = exp(σ² β²) cosh²(βbx)`. Si `βb ≠ 0`, chaque borne pour `J`
est dépassée sur un ouvert de masse gaussienne positive. La quantité
de Fisher de la densité est finie dans chaque direction, par la borne
quadratique des scores de ses deux composantes et les seconds moments
des marginales. La densité jointe est un élément de l’espace de
Schwartz. Les dérivées des exponentielles sont dominées par un
polynôme fois une gaussienne qui décroît dans toutes les directions.
[Mélange gaussien et mesure conditionnelle](../DufetelleMath/MathematicalFinance/GaussianOUTrace.lean) · [Densité de Schwartz](../DufetelleMath/MathematicalFinance/GaussianOUTraceSchwartz.lean)

## Chemin des sections 53 à 58

| Référence | Dépendances à formaliser ou à raccorder | Difficulté et réemploi |
| --- | --- | --- |
| 53.1 et 57, diamètre et minimax | Théorème, réduction aux couples, monotonicité et séparation non adaptative compilés. | Cadre générique pour les prix et les signaux d'une famille de lois admissibles. |
| 53.2, fermeture | Égalité entre le maximum fermé et le supremum physique, optimum rationnel et approximation par des couples physiques rationnels certifiés. | Élevée. Retour d'un problème fermé aux modèles physiques. |
| (14) et (15), couverture | Bornes avant et après réponse, coût optimal signé et marque affine établis. La formulation équivalente par oscillation du paiement résiduel est établie. Les portefeuilles historiques sont suivis séparément. | Couvertures et prix rapides sur le domaine continu. |
| 53.3, réemploi des témoins | Mélanges de lois physiques, facteur rationnel, certificat de regret et 288 sélections historiques V12 vérifiés. | Élimination d'ensembles concurrents de cotations. |
| 54.1–2, masses des butterflies | Les deux directions à prix exacts et l’existence du certificat rationnel sont établies. La génération des fragments, la formule du supremum atomique et le contre-exemple à sommet commun sont certifiés pour les seuils isolés du corollaire. Le sélecteur mesurable construit les fragments pour des résidus affines par morceaux, avec valeurs ponctuelles et limites latérales indépendantes. Le raccord aux charges et aux deux extrema physiques est établi. Le spline se réplique en cash, sous-jacent et puts de la grille, avec les deux queues affines. | Valorisation robuste à prix exacts. |
| 55, résultats V12 | Les 288 classements sont certifiés avec l’énumération de tous les concurrents. Les 288 intervalles après réponse et leurs deux extrema sont également vérifiés. | Élevée. Validation du vérificateur sur les cas originaux. |
| 56.1, compression | Théorème formalisé. La compression est raccordée aux bandes de marché et de signaux du programme extérieur. Les deux contrats historiques sont instanciés. Les autres familles de contrats restent à raccorder. | Réduction exacte du domaine continu lorsque les paiements ont la forme du théorème. |
| 56.2, réduction des faces | Fermeture réelle et approche par des témoins rationnels physiques établies. Les quatre certificats de face et les deux objectifs du jeu versionné ont été rejoués sous Linux. `faces_v13.json` est nécessaire pour la comparaison à l’archive originale. | Contraintes exactes aux frontières et distinction entre maximum et supremum. |
| (18), couvertures à deux dates | Les 204 décompositions et coûts des portefeuilles d’origine sont certifiés, avec seuils et contrôle continu des queues. Les 204 écarts au primal sont vérifiés sur les lois physiques, y compris les variantes de strikes et de stress. | Portefeuilles semi-statiques sur le domaine continu. |
| 57.1, boîte commune | Proposition et six historiques certifiés. La réplication à trois demandes sous la largeur de 5 points de base est établie. | Certificats d'impossibilité indépendants du modèle. |
| §57–58, diamètres par sélection de jambes | Les 48 sélections et les 24 cas à largeurs variables sont certifiés sur le marché avec bandes de puts. Les 12 cas avec courbes marginales communes et les six contrôles séparables sont également certifiés. | Comparaison des gains de cotation entre sélections. |
| 57.2, enveloppes | Producteur de subdivisions certifié et six enveloppes SPX validées à 0,25 point de base de largeur. La marque de chaque coupon rationnel est calculable. La [borne lipschitzienne](../Examples/ArchivedSPXRibbons/Lipschitz.lean) en coupon vaut le facteur d’actualisation du dernier fixing. | Encadrement paramétrique uniforme. |
| 58, expériences V13 | Témoins historiques et des variantes, 216 duaux, réponses communes, 204 couvertures et six enveloppes vérifiés. Les autres expériences sont suivies dans l’inventaire. | Élevée. Validation empirique de la portée annoncée. |


Dans une cellule de cotation, les seuils d’un portefeuille fini de puts
et de digitales déterminent un nombre fini de fragments. Le sélecteur
mesurable prend le plus grand seuil inférieur ou égal au prix et le plus
petit seuil strictement supérieur, avec les bornes de la cellule.
Dans un fragment ouvert, l’interpolation utilise la limite à droite
au bord inférieur et la limite à gauche au bord supérieur. À une
cassure exacte, le sélecteur utilise la colonne de la valeur ponctuelle.
Ces règles s’appliquent au résidu après soustraction du spline. Chaque
colonne consomme le chapeau coté évalué à sa cassure. L’affinité du
chapeau sur la cellule donne la borne sur tout le fragment. Les cellules
adjacentes utilisent la même ressource au sommet partagé. Le portefeuille
qui représente le spline se déduit des écarts de pente. Soustraire le
put pondéré par un écart de pente rend les deux segments voisins
affines d’une même pente. L’induction conserve les deux queues.
[Fragments et charges](../DufetelleMath/MathematicalFinance/ButterflyLocalFragments.lean) · [Réplication du spline](../DufetelleMath/MathematicalFinance/PutSplineReplication.lean) · [Extrema de la grille](../DufetelleMath/MathematicalFinance/ButterflySplineExtrema.lean)

Le théorème 56.1 couvre les masses et les nœuds réels. La cellule
terminale peut être non bornée et un atome placé exactement sur une
cassure appartient à la cellule qui commence en ce point. Deux lois
initiales aux marginales communes sont compressées ensemble. Leurs
marginales reconstruites sont égales entre elles, comme dans la V13.
Les marginales prescrites indépendamment du couple requièrent un traitement
distinct. Le compilateur vérifie les clauses des deux contrats du panel historique.
