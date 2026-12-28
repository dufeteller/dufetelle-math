# Recalibration LSV V13

Cette sélection porte sur **580 fiches** de la branche de travail V13, dont
572 théorèmes et 8 définitions. Le [tableau par section](RECALIBRATION_V13_RESULTS.tsv)
relie chaque identifiant du [catalogue](../science/CATALOGUE.md) au nom Lean et
au module qui le déclare. Le classement retient un renvoi principal par fiche.
Les autres sections figurent dans la deuxième colonne. Une fiche peut porter sur
un outil utilisé dans la démonstration d’un énoncé du manuscrit.

| Renvoi principal | Théorèmes | Définitions | Fiches |
| --- | ---: | ---: | ---: |
| §§1 à 18 | 119 | 2 | 121 |
| §19.1 | 209 | 4 | 213 |
| §19.2 | 42 | 0 | 42 |
| §19.3 | 10 | 1 | 11 |
| §19.4 | 1 | 0 | 1 |
| Put à réinitialisation, p. 41 | 5 | 0 | 5 |
| §§20 à 40 | 78 | 1 | 79 |
| §§41 à 58 | 82 | 0 | 82 |
| Annexe A | 26 | 0 | 26 |
| **Total** | **572** | **8** | **580** |

## Théorème 19.1

Le [linéarisé à trace nulle](../DufetelleMath/MathematicalFinance/CIRHigherPhysicalInverse.lean)
se résout d’abord au poids léger. La solution légère intervient dans le terme
de rang un au poids lourd. La compatibilité des deux poids et des centres de
localisation permet d’assembler les dérivées faibles. La
[famille d’inverses](../DufetelleMath/MathematicalFinance/CIRPhysicalJetInverseFamily.lean)
est linéaire, continue et causale. À ordre fixé, une même borne vaut sur
tous les sous-intervalles initiaux admissibles. Le seuil de variance est
indépendant de l’ordre.

Les [deux énoncés sur les diffusions calibrées](../DufetelleMath/MathematicalFinance/CIRDiffusionBranches.lean)
distinguent les références suivantes.

- Dans le cas stationnaire, la corrélation prescrite est continue en temps
  à chaque prix et satisfait les bornes spatiales de l’énoncé. Pour un ordre
  entier s ≥ 4, les jets sont d’ordres s et s − 1. La durée positive obtenue
  peut être inférieure à l’horizon fixé.
- Pour la référence gaussienne compensée, la corrélation compensatrice reste
  fixée sur tout l’horizon fini. Les jets sont d’ordres n + 1 et n, avec n ≥ 2
  dans le résultat sur les diffusions.

L’unicité locale du point fixe porte sur la boule d’énergie. L’unicité en loi
à coefficients gelés laisse ouverte la question de l’unicité parmi toutes
les lois non linéaires. Les résultats des §§19.2 à 19.4 et du §50.1 ont
chacun la portée indiquée sur leur fiche. Ce décompte ne mesure pas
l’achèvement de toutes les preuves du manuscrit.

## Utilisation

Le module de la fiche `dfm.analysis.zero-trace-spatial-derivative` appartient
à `Foundations`. Le nom public de son théorème appartient à
`DufetelleMath.Analysis`. Cet exemple utilise l’import ciblé.

```lean
import Foundations.Analysis.ZeroTraceSpatialDerivative

#check DufetelleMath.Analysis.exists_zeroTraceTimeGraph_spatialDerivative_of_differenceBound
```

L’[import commun](../DufetelleMath/MathematicalFinance/RecalibrationV13.lean)
donne accès aux 527 modules du tableau. Depuis la racine du dépôt, ces
commandes contrôlent les noms, les modules, la nature des déclarations et
leurs axiomes transitifs.

```sh
lake build DufetelleMath.MathematicalFinance.RecalibrationV13
lake env lean verification/RecalibrationV13.lean
python3 scripts/check_recalibration_v13.py
python3 scripts/render_science_catalogue.py --check
```

## Provenance

Romain Dufetelle, *DufetelleMath*, [version 2.4.0](https://doi.org/10.5281/zenodo.25682936),
[CC BY 4.0](../LICENSE). Les ajouts V13 proviennent du commit de travail
`cfa01520f3c6110bb715ef59aa6e8146c81f7b5b`. La version archivée identifie
la base logicielle antérieure aux ajouts. Pour citer un résultat de ce lot,
indiquer aussi la révision utilisée et l’identifiant permanent de la fiche.
Le manuscrit *Recalibration LSV V13* est identifié par le SHA-256
`d0306764d485a184200512981cf08f6f02e5390abb912dcb35db3d1175ceb188`.
