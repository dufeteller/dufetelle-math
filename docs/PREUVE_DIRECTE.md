# Deuxième preuve de l’existence faible et de la calibration exacte

**Résultat** · `dfm.calibration.open-interval-weak-existence`

Le théorème 1 du manuscrit *Existence faible et calibration exacte des modèles de volatilité locale stochastique. Un critère de Lyapunov sur un intervalle ouvert* a deux démonstrations dans cette bibliothèque. La seconde pose le problème de moments au temps zéro et teste l’équation sur le plan dès le rang fini. Ces deux choix permettent de traiter une loi initiale singulière et de passer à l’équation de Fokker–Planck sur le plan sans prolonger après coup une équation intérieure.

## Utilisation

```lean
import LSV.Direct

open LSV.Interval MeasureTheory

example {d : Model} {P : Potential d} {D : Directions d}
    (A : Target d) (B : Bounds P D) (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    Nonempty (CalibratedSolution A B μ) :=
  LSV.Interval.Direct.calibrated_weak_existence A B μ hμ
```

La [preuve initiale](../LSV/Interval/GeneralTheorem.lean) reste accessible sous `LSV.Interval.calibrated_weak_existence`. Le [nouveau théorème](../LSV/Direct/GeneralTheorem.lean) a exactement le même type. La [description des hypothèses et des champs de la solution](OPEN_INTERVAL.md) s’applique donc aux deux preuves.

Un témoin `S` fixe la loi des trajectoires, la cible, la densité jointe et les bruits de l’équation. Pour presque tout $t$, le champ `S.exact` identifie le dénominateur de l’équation à $\mathbb E[V_t\mid X_t]$ presque sûrement. La calibration de `S.calibration` vaut à **chaque** date, y compris zéro. La non-sortie, la vraie martingalité du prix et les deux estimations de Sobolev valent pour ce même témoin. Les quantificateurs en $\delta$ et $r$ viennent après son choix. Deux preuves de l’existence ne permettent pas de conclure que les lois choisies coïncident.

## Du manuscrit aux lemmes

Les numéros renvoient à la version de quinze pages. Les étapes ci-dessous indiquent aussi les variantes retenues pour les calculs formels.

### 1. Normaliser sur chaque fibre du facteur · § 3 et § 4.1, (12)–(21)

Pour $p=qu$, notons $M=E_u V$, $w=V/M$ et $\widehat u=wu$. Les deux densités conditionnelles ont masse un. La première fixe la loi de prix, la seconde fixe le flux de diffusion du prix, puisque $\int awp\,dy=aq$. La famille exponentielle de (16) réalise cette normalisation pour tout paramètre. La [projection pénalisée](../LSV/Interval/Projection.lean) inverse le vecteur des moments corrigés.

Les [tests](../LSV/Direct/PlaneTest.lean) appartiennent à $C_c^\infty(\mathbb R^2)$. Leur support peut rencontrer le bord de $\mathbb R\times I$. Les [estimations du générateur](../LSV/Direct/ColumnEstimate.lean) contrôlent séparément $u$, $\widehat u$ et leur moyenne géométrique. L’inégalité $2\eta\sqrt{aw}\leq\eta^2+aw$ traite le terme mixte sans supposer $\eta$ bornée sur tout l’intervalle.

### 2. Commencer au temps zéro · § 4, (22)–(24)

À rang et pénalité fixés, la donnée initiale est $m(0)=\int\phi\,d\mu_0$. Il suffit de définir le paramètre de la famille exponentielle aux temps positifs. Dans [ZeroBound](../LSV/Direct/ZeroBound.lean), `Basis.partition_floor` minore le logarithme de la normalisation multiplié par $t^2$ en restreignant l’intégrale à un segment intérieur fixe. Sur une boule de paramètres, là où $U$ est grand, on obtient

$$
u_\theta(t,x,y)\leq \exp\!\left(-\frac{L U(t,y)}{2T^2}\right).
$$

Sur le complément, $R$ est borné et $u_\theta$ a masse un. Ainsi `Basis.bounded_R` borne $E_{u_\theta}R$ uniformément jusqu’à l’origine, à rang fixé. Cela donne une borne de vitesse qui subsiste lorsque la borne de Lipschitz du champ se dégrade.

L’article applique Schauder. [Origin](../LSV/Direct/Origin.lean) tronque le vecteur des moments et gèle les temps de la famille exponentielle sous un seuil décroissant. Les courbes auxiliaires partent toutes de $m(0)$. [Caratheodory](../LSV/Direct/Caratheodory.lean) applique Ascoli à ces courbes de vitesse bornée. À tout $t>0$, les champs régularisés coïncident finalement avec le champ tronqué. La convergence dominée restitue l’équation intégrale.

Pour (24), [InitialEnergy](../LSV/Direct/InitialEnergy.lean) utilise la convexité de la duale. Écrivons $H_t(m)$ pour l’énergie évaluée en l’inverse du moment $m$. Avec $N$ tests et $\|\theta(t)\|_\infty\le C$,

$$
H_t(m(t))\le H_t(m(0))+N C\|m(t)-m(0)\|_\infty.
$$

Le premier terme relève du [lemme de départ à moment fixé](../LSV/Interval/InitialCoupling.lean). Le second tend vers zéro. `Direct.entry` donne ainsi la majoration de (24) le long de toute suite de temps positifs tendant vers zéro, sans extraire de sous-suite de paramètres. Aucune densité initiale n’intervient.

### 3. Dissiper et prolonger · § 4.4 et § 5, (25)–(31)

L’[identité d’enveloppe](../LSV/Direct/Envelope.lean) compare les valeurs de la duale en deux temps, en figeant successivement le paramètre à chaque extrémité. Elle donne le bilan intégré sur tout intervalle de temps strictement positifs. On évite ainsi de dériver la trajectoire $\theta(t)$.

Les [calculs par sections](../LSV/Direct/Sections.lean) et le [calcul de la dissipation](../LSV/Direct/Work.lean) conservent les deux centrages de (27). Si $f=\partial_x\log u$ et $H=f-E_{\widehat u}f$, alors $E_u f=0$ donne $f=H-E_uH$. Le terme quadratique contrôle $H$ avec poids $aw$ et $\partial_y\log u$ avec poids $\eta^2$. La borne stricte sur la corrélation permet d’absorber le terme croisé.

[Bounds.plane_dissipation](../LSV/Direct/Dissipation.lean) choisit un seul $L$ avant la résolution des systèmes. [Continuation](../LSV/Direct/Continuation.lean) applique Gronwall jusqu’à tout temps antérieur au premier contact avec la limite de troncature. La pénalité contrôle alors $\varepsilon\theta$ et exclut ce contact. [Direct.finite_system](../LSV/Direct/FullRank.lean) fournit une courbe absolument continue sur $[0,T]$, son équation intégrale à toute date et l’équation différentielle presque partout.

### 4. Extraire une sous-suite et identifier les flux · § 6

**Temps courts.** [Direct.sequence](../LSV/Direct/SequenceExistence.lean) restreint les courbes déjà construites à des intervalles $[a_n,T]$ pour les estimations. Avec $n+1$ tests, $\varepsilon_n=1/(n+1)$. Le choix de $a_n$ assure $0<a_n<\varepsilon_n$ et $\|m_n(a_n)-m_n(0)\|_\infty\le\varepsilon_n$. Avant $a_n$, la densité auxiliaire est nulle et la courbe de probabilités vaut $\mu_0$. L’erreur de masse en temps est donc $a_n$. La normalisation donne la cible exacte sur chaque intervalle actif. [PlaneSequence.balance_error](../LSV/Direct/Sequence.lean) additionne l’erreur initiale et la correction d’ordre $\sqrt{\varepsilon_n}$. Cette convention explique la différence entre les objets auxiliaires et les densités du § 6.1.

**Compacité.** La [famille dénombrable](../LSV/Direct/Core.lean) contient des tests intérieurs qui séparent les lois portées par la bande ouverte. Sur cette sous-famille la vitesse de chaque moment est bornée indépendamment du rang. On peut donc [extraire aux dates rationnelles](../LSV/Direct/Compactness.lean), puis passer à toute date positive. Les tests dont le support rencontre le bord restent dans le système et servent à identifier le générateur. L’approximation des tests du plan utilise la convergence ponctuelle des six composantes $(\phi,\phi_x,\phi_y,\phi_{xx},\phi_{xy},\phi_{yy})$ avec bornes uniformes, ce qui suffit pour intégrer contre les flux.

**Dérivées spatiales.** Les [bornes intégrées](../LSV/Direct/Budgets.lean) et [l’estimation des dérivées logarithmiques](../LSV/Direct/Scores.lean) utilisent $\beta=r/(2-r)$. La formule $f=H-E_uH$ et Jensen permettent de revenir de $H$ à $f$. Une première valeur admissible de $r$ suffit pour obtenir la compacité forte dans $L^1$ par lissage spatial. [PlaneSequence.plane_sobolev](../LSV/Direct/Regularity.lean) revient ensuite à tout exposant admissible pour la densité déjà choisie. Les deux conclusions de (10) portent sur son prolongement par zéro. L’exposant critique est exclu.

**Quotient.** La limite forte de $p_n$ ne permettrait pas à elle seule de diviser par un dénominateur arbitraire. On utilise le [contrôle des flux](../LSV/Direct/CurrentLimit.lean) avec le quotient normalisé. Les quatre flux sont $bp$, $\eta^2p$, $awp$ et $\rho\sqrt{awp}\sqrt{\eta^2p}$. La dernière écriture ramène le terme mixte à deux convergences de racines dans $L^2$. Toutes les dérivées du test restent alors des multiplicateurs bornés. Le [dénominateur borélien](../LSV/Interval/Conditioning.lean) est complété par une valeur positive sur les sections exceptionnelles. La formule d’espérance conditionnelle porte sur les sections de pleine mesure.

**Toutes les maturités.** Dans [Curve](../LSV/Direct/Curve.lean), les primitives des flux convergent uniformément sur $[0,T]$. Avec l’erreur de bilan, cela donne `test_uniform`. La tension commune permet alors de démontrer (32) **après** la convergence forte. Si la convergence uniforme échouait pour un test continu borné sur la bande, on extrairait des dates et des lois convergentes qui garderaient un écart strictement positif. Les moments de la famille séparante imposent la même limite aux deux lois. Le passage du plan à la bande ouverte suit du théorème de Portmanteau, même lorsque le test n’a aucune limite au bord. `uniform_laws` exprime (32) et `calibration_of_uniform` projette sur le prix. Au temps zéro, on utilise explicitement $Q_0=\mu_0^X$.

**Équation sur le plan.** [PlaneTest.Core.extend](../LSV/Direct/Planar.lean) passe de la famille dénombrable à tout test lisse à support compact du plan. [Direct.limit_equations](../LSV/Direct/GeneralTheorem.lean) donne (39) et, par restriction des tests, l’équation intérieure pour la même courbe. L’étape de prolongement de l’ancienne preuve devient inutile.

### 5. Passer aux trajectoires · § 7 et annexe A

La [superposition](../LSV/Interval/Superposition.lean) déjà démontrée dans la bibliothèque s’applique à l’équation plane à coefficients désormais fixés. Elle comprend le changement de temps et le contrôle de non-sortie. Cette dernière étape reste nécessaire pour exclure une sortie à une date aléatoire. La [reconstruction des bruits](../LSV/Interval/PathSDE.lean), le [conditionnement](../LSV/Interval/PathConditioning.lean) et la [preuve de martingalité](../LSV/Interval/PathPrice.lean) sont partagés.

Pour la proposition 1, la [construction de la cible](../LSV/Interval/ScalarConstruction.lean), les [estimations de la densité](../LSV/Interval/ScalarDensity.lean) et le [contrôle de sa dérivée logarithmique](../LSV/Interval/ScalarScores.lean) réutilisent les preuves scalaires de la bibliothèque. [Direct.score_moments](../LSV/Direct/Scalar.lean) donne la forme $C_{j,T}t^{-j/2}$ de (11) pour tout réel fini $j\geq1$. Pour $j=1$, on applique $v\leq1+v^2$ à $v=\sqrt t\,|S|$. Ce complément inclut le cas limite de l’estimation scalaire. Le théorème principal utilise les exposants strictement supérieurs à un.

La formalisation vise le théorème 1 et les arguments nécessaires à sa preuve. Elle ne redémontre pas chaque ligne de l’annexe A et ne traite pas la remarque 1 comme un théorème séparé.

## Vérification

Sur une nouvelle copie du dépôt, suivre d’abord les [instructions d’installation](../README.md). À la racine, avec la version de Lean indiquée dans `lean-toolchain`, exécuter

```bash
lake build VerificationImports DufetelleMath Examples
lake env lean verification/DirectAxioms.lean
lake env lean verification/IntervalAxioms.lean
lake env lean verification/CorollaryAxioms.lean
lake env lean verification/Coexistence.lean
```

Le [contrôle de la preuve](../verification/DirectAxioms.lean) compare les types élaborés, vérifie les axiomes transitifs de chaque déclaration de `LSV.Direct` et parcourt les dépendances des termes de preuve dans le projet. Il vérifie la présence des nouvelles étapes et rejette un appel à l’ancienne chaîne de théorèmes d’existence ou à son prolongement au plan. Les seuls axiomes admis sont `propext`, `Classical.choice` et `Quot.sound`.

Le même fichier teste la nouvelle construction sur les [trois corollaires](COROLLAIRES.md) pour les facteurs réels, les facteurs positifs et Heston à paramètres dépendant du temps. Leurs énoncés publics et leurs démonstrations d’origine restent dans leurs modules respectifs.
