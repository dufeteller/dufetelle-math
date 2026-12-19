# Existence forte et calibration sur un intervalle ouvert

Le corollaire 1 de l’article *LSV, calibration, existence faible et forte* porte sur **une loi choisie**. Une construction auxiliaire donne une estimation de son moment conditionnel. Elle permet de retrouver la trajectoire à partir du départ et des deux bruits prescrits. La variance locale stochastique $V(t,x,y)$ garde sa dépendance en prix.

## Accéder aux résultats

```lean
import LSV.Autonomous

open LSV.Interval MeasureTheory

#check calibrated_weak_existence_log
#check calibrated_strong_existence
#check Selected.same_law_unique
#check Multiplicative.calibrated_existence
```

| Article | Déclaration dans `LSV.Interval` | Module |
| --- | --- | --- |
| Théorème 1, sections 3 à 7 | `Direct.calibrated_weak_existence` | [LSV.Direct.GeneralTheorem](../LSV/Direct/GeneralTheorem.lean) |
| Lemme 3, formule (42), avec le théorème 1 | `calibrated_weak_existence_log` | [LSV.Autonomous.Selection](../LSV/Autonomous/Selection.lean) |
| Comparaison à loi fixée, section 8.2 | `Selected.same_law_unique` | [LSV.Autonomous.Diagonal](../LSV/Autonomous/Diagonal.lean) |
| Corollaire 1, formulation (41) | `calibrated_strong_existence` | [LSV.Autonomous.GeneralTheorem](../LSV/Autonomous/GeneralTheorem.lean) |
| Remarque 1 et application page 16 | `Multiplicative.calibrated_existence` | [LSV.Autonomous.Application](../LSV/Autonomous/Application.lean) |

La [preuve par les moments](PREUVE_DIRECTE.md) donne le contexte des sections 3 à 7. La [première preuve](OPEN_INTERVAL.md) et les spécialisations historiques restent accessibles. La nouvelle construction réutilise les étapes de la preuve par les moments pour garder l’information sur les approximations jusqu’à la sélection de la loi.

## Ce qui change entre les deux énoncés

Le cadre faible est celui de `Model`, `Target`, `Potential`, `Directions`, `Bounds` et `P.Initial μ`. Le départ peut être ponctuel ou singulier. La solution `S : CalibratedSolution A B μ` contient la loi sur les chemins, la densité d’occupation $p$, le moment conditionnel $M$ déterminé par $p$ et les conclusions du théorème 1.

* `Selected S` ajoute la projection $\int_I A(t,x,y)p(t,x,y)\,dy=a(t,x)q(t,x)$ presque partout et la régularité de $\log M$. Ici $A=aV/M$ désigne la variance effective du papier. Dans le code, l’argument `A : Target d` décrit la cible.
* `Autonomous d` impose sur le domaine que $b,\eta,\rho$ dépendent uniquement de $(t,y)$. `FactorUnique d` énonce l’unicité trajectorielle dans $I$ pour le départ et les deux bruits communs. Ces deux hypothèses interviennent dans la réalisation forte. Le lemme 3 conserve les hypothèses faibles.
* `StronglyRealizable S` choisit une application borélienne $G$ avant de quantifier sur les espaces d’entrée. Pour une variable initiale $\xi$ de loi $\mu$ mesurable à la date zéro et un brownien bidimensionnel $(W,W^\perp)$ dans la filtration donnée, $G(\xi,(W,W^\perp))$ est adaptée à la filtration complétée et a exactement la loi de `S`. La condition `BrownianPair` comprend l’indépendance des accroissements vectoriels par rapport au passé, donc au départ.

Sur l’espace canonique, `S.sde` donne l’écriture corrélée (9). Sur l’espace prescrit, [`Realizes`](../LSV/Autonomous/Consequences.lean) donne directement les équations intégrales de (41), avec pour le facteur

$$
dY_t=b(t,Y_t)\,dt+\eta(t,Y_t)\rho(t,Y_t)\,dW_t+
\eta(t,Y_t)\sqrt{1-\rho(t,Y_t)^2}\,dW^\perp_t .
$$

Le champ `factor` encode ces deux intégrales. La définition ne demande pas de fournir en plus un processus $B$ sur cet espace. Les champs `log_price` et `cash` donnent les équations pour $X$ et $\exp X$. Le même témoin assure le départ, la non-sortie, l’identité $M(t,X_t)=\mathbb E[V_t\mid X_t]$ pour presque tout $t$, la calibration **à chaque date**, la vraie martingalité du prix dans la filtration complétée, la densité d’occupation et les deux estimations de (10).

## Du logarithme à la comparaison

### 1. Contrôler le bon dénominateur

Au rang fini, notons $u_n$ la densité conditionnelle et $\widehat u_n=Vu_n/M_n$ sa version pondérée. Avec $\ell=\partial_x\log V$, $f_n=\partial_x\log u_n$ et $H_n=f_n-\mathbb E_{\widehat u_n} f_n$, la dérivée de la différence des deux logarithmes de normalisation donne

$$
\partial_x\log M_n=\mathbb E_{\widehat u_n}\ell-\mathbb E_{u_n}H_n.
$$

[FibreLog](../LSV/Autonomous/FibreLog.lean) établit l’identité faible. [LogPower](../LSV/Autonomous/LogPower.lean) applique Jensen sous les deux lois. Pour la valeur du logarithme, [LogValue](../LSV/Autonomous/LogValue.lean) utilise $|\log z|^r\le 1+4(z+z^{-1})$ pour $z>0$ et $1<r<2$.

La minoration de $q$ sur $[\delta,T]\times[-K,K]$ pour $\delta>0$ permet de retirer le poids dans [StripEnergy](../LSV/Autonomous/StripEnergy.lean). La convergence de la marginale pondérée identifie la limite à $\log M$ pour la densité retenue. [LogRegular](../LSV/Autonomous/LogRegularity.lean) fournit des représentants boréliens absolument continus en $x$ pour presque tout $t$ et les deux intégrales de puissance $r$ finies. Les quantificateurs sur $\delta,K,r$ suivent le choix de `S`. L’exposant vérifie $1<r<2$ et $r/(2-r)<\beta^*$.

### 2. Comparer les prix sans supposer de densité du couple de copies

On compare deux réalisations de loi `S.law` avec le même départ et les mêmes bruits. L’unicité du facteur donne un $Y$ commun. Pour $C=e^x\sqrt A$ et $v\ge w>0$, [Bracket](../LSV/Autonomous/Bracket.lean) utilise

$$
(v-w)^2\le v^2|\log v-\log w|.
$$

La preuve formelle emploie une variante de la section 8.2. Sur un cylindre compact à temps positif, [Maximal](../LSV/Autonomous/Maximal.lean) contrôle l’accroissement de $\log M$ à partir de **chacune** des deux extrémités. L’enveloppe est une constante fois $\mathcal M(|\partial_x\log M|^r)^{1/r}$, avec prolongement par zéro de la dérivée hors du segment et opérateur maximal local en $x$. L’estimation faible de type $(1,1)$ et $r>1$ donnent son intégrabilité locale.

On choisit l’extrémité qui réalise le plus grand $C$. Ainsi le facteur $A$ et l’enveloppe sont évalués sur la même trajectoire. [Occupation](../LSV/Autonomous/Occupation.lean) intègre leur produit par la projection sur $aq$. Chaque copie a sa propre densité d’occupation, ce qui suffit aussi pour les représentants de $\log V$. Après arrêt, on compare les prix à partir de $\delta>0$ et on fait tendre $\delta$ vers zéro. Le départ n’a besoin d’aucune densité.

### 3. Passer de la loi à l’application borélienne

[Drivers](../LSV/Autonomous/Drivers.lean) place le bruit du prix en première coordonnée. [Coupling](../LSV/Autonomous/Coupling.lean) utilise deux tirages conditionnellement indépendants sachant le départ et les deux bruits. La comparaison les confond. La loi conditionnelle est donc une masse de Dirac. La propriété de mesurabilité par rapport au passé et le [transport des équations](../LSV/Autonomous/Transfer.lean) donnent la réalisation adaptée sur chaque espace d’entrée.

**Portée de l’unicité.** Deux lois non linéaires distinctes pourraient définir deux dénominateurs différents. `Selected.same_law_unique` exige la même loi des trajectoires et les équations du facteur et du prix pour les deux copies. La seule égalité des marginales du prix ne suffit pas à appliquer ce résultat.

## Application au facteur multiplicatif

Sur $I=(0,\infty)$, on prend $V=y$, $b=\kappa(\theta-y)$ et $\eta=\sigma y$, avec trois paramètres constants strictement positifs. Pour $m>2$, on suppose $Y_0>0$ presque sûrement et $\mathbb E[e^{X_0}+Y_0^m+Y_0^{-m}]<\infty$.

[MultiplicativeBounds](../LSV/Autonomous/MultiplicativeBounds.lean) vérifie les bornes pour $U=1+y^m+y^{-m}$ et $\beta^*=m/2$. L’existence faible admet une corrélation borélienne $\rho(t,x)$ uniformément séparée de $\pm1$. Pour $\rho(t)$, [MultiplicativeUnique](../LSV/Autonomous/MultiplicativeUnique.lean) démontre l’unicité du facteur et le même témoin admet la réalisation forte. Les estimations valent pour $1<r<2m/(m+2)$. Par exemple, $m=4$ permet $r=5/4$.

## Reproduire les contrôles

Depuis la racine du dépôt, avec les versions fixées par le projet, exécuter

```bash
lake build LSV.Autonomous VerificationImports DufetelleMath Examples
lake env lean verification/AutonomousAxioms.lean
lake env leanchecker -v LSV.Autonomous
```

Le [test](../verification/AutonomousAxioms.lean) contient trois exemples clients. Il examine les axiomes transitifs de toutes les déclarations des nouveaux modules, contrôle les dépendances principales et vérifie que les deux théorèmes faibles historiques restent disponibles sans servir de raccourcis dans la nouvelle preuve.
