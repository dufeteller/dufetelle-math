# Les trois corollaires de l’article dans DufetelleMath

Le théorème général `LSV.Interval.calibrated_weak_existence` de la version 2.1.0 permet de démontrer les trois corollaires des sections 8 à 10 du manuscrit français V9. Les trois corollaires sont disponibles depuis la version 2.2.0. Le [guide en anglais](INTERVAL_COROLLARIES.md) explique les estimations de croissance et donne les liens vers les preuves.

## Les trois énoncés

Le nom commun de l’espace de noms est `LSV.Interval.Corollaries`. Les énoncés ont un import commun.

```lean
import LSV.Corollaries

open LSV.Interval.Corollaries

#check real_calibrated_weak_existence
#check positive_factor_calibrated_weak_existence
#check heston_calibrated_weak_existence
```

| Facteur | Application dans Lean | Plage simultanée de Sobolev |
| --- | --- | --- |
| Réel de classe $\mathcal G_0$ | Le théorème général s’applique avec un potentiel gaussien dépendant du temps. | $1<r<2$ |
| Positif sous (P1)–(P4) | Le théorème général s’applique avec une seule série de puissances et une condition locale de Feller. | $1<r<2\nu/(\nu+g_*)$, où $g_*=\max(1,\gamma+\omega)$ |
| Heston–LSV à paramètres dépendant du temps | Le corollaire positif s’applique avec $V=y$, $\gamma=1$ et $\omega=0$. | $1<r<2\nu/(\nu+1)$ |

Pour chaque cas, on choisit **une solution avant de choisir l’exposant**. Si `S` est le témoin fourni par le théorème, `S.selected` contient la solution faible complète, sa loi et sa densité. Le champ `S.selected.exact` identifie le moment conditionnel pour presque tout temps. Le champ `S.selected.calibration` donne la marginale prescrite à chaque maturité. Les champs `price` et `nonexit` portent sur cette même loi. La méthode `S.regularity` donne les deux conclusions de Sobolev pour tout temps initial de tranche strictement positif et tout exposant admissible. L’existence ainsi établie laisse ouverte l’unicité en loi du problème non linéaire.

## Ce que les preuves utilisent

Les cas réel et positif permettent la dépendance des coefficients en $(t,x,y)$. Les bornes de valeurs sont ponctuelles sur le domaine physique. Les dérivées faibles sont décrites par des représentants localement absolument continus sur presque toute section. Si la corrélation est identiquement nulle, la seconde branche de `Sections.factor` permet de choisir le champ auxiliaire de dérivée en $y$ de $\log V$ égal à zéro sans établir l’existence de cette dérivée. Le flux mixte est alors nul.

Les constantes communes de majoration ou minoration sont obtenues par maximum ou minimum fini. La normalisation de $V$ requise par `Model` résulte des deux bornes de classe $\mathcal G_0$ en $y=0$ ou de (P3) en $y=1$. L’hypothèse scalaire (H) est celle du théorème général. La loi de départ peut être singulière et dépendante.

Sur la droite, le moment initial est $\mathbb E e^{2\lambda Y_0^2}<\infty$ pour un seul $\lambda>0$. Sur la demi-droite, il faut $Y_0>0$ presque sûrement, tous les moments entiers positifs et les moments inverses d’ordres $0<p<\nu-1$. Le lemme `PositiveInitial.moment` retrouve tous les moments positifs réels. L’intégrabilité du prix est requise dans les trois cas.

Le point essentiel pour la demi-droite est le gain d’un ordre dans l’estimation du générateur. Près de zéro,

$$
\mathcal A y^{-p}=-\frac p2s^2 y^{-p-1}\left(\frac{2b}{s^2}-1-p\right).
$$

Pour $p<\nu-1$, la parenthèse est uniformément positive assez près du bord. La condition locale est codée pour tout seuil strictement inférieur à $\nu$. Les estimations sur la demi-droite ne requièrent ni autonomie du facteur ni comparaison affine globale par le bas de sa dérive. Les autres hypothèses de croissance demeurent en vigueur.

### Deux choix de démonstration

1. Dans `LSV/Corollaries/TwoPowers.lean` et `Series.lean`, on pose $p_n=(\nu-1)(1-1/(n+2))$ et $q_n=\nu+2+n$. Le choix $q_n\ge p_n$ assure que $W_n=1+y^{q_n}+y^{-p_n}$ est croissant dès $y=1$. On peut donc utiliser le seul majorant linéaire de la dérive sur toute cette région.
2. On normalise les coefficients de la série à la fois par l’intégrale initiale et par une enveloppe commune des cinq termes à sommer. La même série est intégrable au départ et dérivable terme à terme. On obtient tous les ordres inverses strictement inférieurs à $\nu$ dans la dissipation, sans demander le moment initial critique. Le fichier `docs/INTERVAL_COROLLARIES.md` détaille ce choix ainsi que l’estimation du quotient par les ordres de croissance.

### Heston et l’exemple à deux régimes

L’indice est $\inf_t 2\kappa(t)\theta(t)/\xi(t)^2>1$, sans hypothèse d’atteinte du minimum. Dans [DeuxRegimes.lean](../verification/DeuxRegimes.lean), $\theta=1$ et le couple $(\kappa,\xi)$ passe de $(1,1)$ à $(4,2)$. Le rapport vaut toujours 2. Combiner séparément la plus petite valeur de $\kappa$ et la plus grande de $\xi$ donnerait $1/2$. L’exemple démontre l’existence et la calibration pour tout départ ponctuel admissible avec la plage $1<r<4/3$.

## Anciennes démonstrations et contrôle

La [seconde preuve du théorème général](PREUVE_DIRECTE.md) peut aussi servir de point de départ aux trois corollaires. [DirectAxioms.lean](../verification/DirectAxioms.lean) vérifie les trois déductions avec ce nouveau point de départ, en conservant les preuves publiées.

Les fichiers antérieurs sous `LSV/`, en particulier `LSV/MainTheorems/` et `LSV/Interval/`, sont inchangés. [Coexistence.lean](../verification/Coexistence.lean) vérifie que les sept noms sont accessibles ensemble, dont les trois énoncés historiques. Les types des solutions et les hypothèses des versions historiques et nouvelles peuvent différer. Aucune identité entre deux lois choisies indépendamment n’est revendiquée.

L’[audit ciblé](../verification/CorollaryAxioms.lean) vérifie le lien direct de chaque preuve avec son théorème parent et l’absence des trois anciens théorèmes spécialisés dans l’import ciblé. Il couvre **579 déclarations dans 22 modules**, dont 388 déclarations de théorèmes en comptant les auxiliaires. Les seuls axiomes relevés sont `propext`, `Classical.choice` et `Quot.sound`. La comparaison avec le manuscrit reste une lecture mathématique des types formels. Les signatures affichées par `Coexistence.lean` permettent notamment de comparer les hypothèses de moments.

## Reproduire les vérifications

Les commandes suivantes s’exécutent à la racine du dépôt avec la version de Lean indiquée dans `lean-toolchain`.

```sh
./scripts/bootstrap.sh
lake exe cache get
lake build LSV.Corollaries LSV
lake env lean verification/CorollaryAxioms.lean
lake env lean verification/Coexistence.lean
lake env lean verification/DeuxRegimes.lean
```

La commande `./scripts/verify.sh` exécute aussi ces contrôles au sein de la suite complète.
