# Calibration LSV avec facteur CIR sans condition de Feller

Ce guide suit le manuscrit *Calibration LSV avec facteur CIR sans condition de Feller*. Les preuves de ce chapitre se trouvent dans [LSV/Calibration/CIR](../LSV/Calibration/CIR). Les deux résultats d’existence du manuscrit concernent une loi **jointe**. Les propriétés d’une marginale CIR ou d’une densité conditionnelle ne donnent pas à elles seules cette loi.

~~~lean
import LSV.Calibration.CIR
open LSV.Calibration.CIR

#check FactorEquation.transition
#check FactorEquation.small_ball
#check FactorEquation.inverse_moment
#check FactorEquation.occupation
#check FactorEquation.trace
#check Profile.inverse_mean_bound
#check Profile.compensation
#check Profile.compensated_approx
#check Profile.integrated_error
~~~

## Le bord du demi-axe

Les [paramètres](../LSV/Calibration/CIR/Factor.lean) vérifient $\kappa,\theta,\sigma>0$. L’indice $\nu=2\kappa\theta/\sigma^2$ peut être inférieur, égal ou supérieur à un. Le générateur du facteur est
$$
L_Y f=\kappa(\theta-y)f'(y)+\tfrac12\sigma^2y f''(y).
$$
La propriété `FactorEquation` décrit les marginales par leur support dans $[0,\infty)$ et la formule faible pour les tests dépendant du temps. Elle admet un départ en zéro. Elle est distincte de l’ancienne classe [Heston](HESTON_FORMAL_SCOPE.md).

| Énoncé | Preuve Lean | Conclusion |
| --- | --- | --- |
| § 2.1 | [FactorEquation.transition](../LSV/Calibration/CIR/Backward.lean) | Transformée de Laplace intégrée contre la loi initiale |
| § 2.1 | [Transition.inverse_moment](../LSV/Calibration/CIR/InverseMoments.lean) | Pour tout $p\ge0$ et $t>0$, le moment d’ordre $-p$ est fini exactement si $p<\nu$ |
| Proposition 1 | [FactorEquation.trace](../LSV/Calibration/CIR/SmallBall.lean) | Pour $\nu\le1$, aucune dérivée verticale faible intégrable du prolongement par zéro d’une densité jointe |
| (2.1) | [FactorEquation.small_ball](../LSV/Calibration/CIR/SmallBall.lean) | $\Pr(Y_t<r)\le C_T\min(1,(r/t)^\nu)$ |
| Occupation | [FactorEquation.occupation](../LSV/Calibration/CIR/SmallBall.lean) | Pour tout processus mesurable de ces marginales, $Y_t>0$ presque partout en temps, presque sûrement |

Pour $c_t=\sigma^2(1-e^{-\kappa t})/(2\kappa)$ et $d_t=e^{-\kappa t}$, la transformée à la fréquence $s>0$ vaut
$$
L_t(s)=(1+c_t s)^{-\nu}\,L_0\!\left(\frac{d_t s}{1+c_t s}\right).
$$
La notation $d_t$ du code désigne le facteur de décroissance. Le paramètre de Poisson du texte, pour un départ $y_0$, est $y_0 d_t/c_t$. Le test rétrograde est construit avec [les dérivées du noyau affine](../LSV/Heston/CIR/LaplaceEvolution.lean). La positivité de $L_0(d_t/c_t)$ donne un minorant strictement positif après division par $(1+c_t s)^{-\nu}$. [Mellin](../LSV/Calibration/CIR/Mellin.lean) démontre par Fubini l’équivalence d’intégrabilité avec $s^{p-1}L_t(s)$ pour $p>0$. La queue est comparable à $s^{p-1-\nu}$, y compris au seuil critique.

Pour la proposition 1, [TraceProjection](../LSV/Calibration/CIR/TraceProjection.lean) projette l’identité faible testée sur des produits lisses grâce à des coupures en prix. La marginale aurait un représentant continu borné et nul en zéro. Le changement de variable $z=sy$ et la convergence dominée impliqueraient $sL_t(s)\to0$. [LaplaceTrace](../LSV/Calibration/CIR/LaplaceTrace.lean) exclut cette limite dès que $\nu\le1$. Cette démonstration contourne le développement en série de la densité.

## Compensation sur deux intervalles

[Profile](../LSV/Calibration/CIR/Profile.lean) représente la racine $f=\sqrt v$ par une fonction non négative absolument continue sur les compacts de $(0,\infty)$. La probabilité $u=y^{\nu-1}f^2$ a une moyenne $M$ finie et une énergie $I=4\int_0^\infty y^\nu |f'|^2\,dy$ finie. Le score $g=2f'/f$ vaut zéro sur les zéros de $f$. Le lemme 1 donne
$$
 I=E_u(yg^2),\qquad E_u(yg)=-\nu,\qquad \nu^2\le MI.
$$
[Endpoints](../LSV/Calibration/CIR/Endpoints.lean) choisit des extrémités où $yu$ devient arbitrairement petit grâce à la divergence de $dy/y$. On peut donc intégrer sans prescrire une trace de $v$ en zéro.

La [coupure](../LSV/Calibration/CIR/Cutoff.lean) vaut zéro jusqu’à $r$, puis $1+(2^\nu-1)^{-1}$ jusqu’à $2r$, puis un. La convention au point $2r$ est sans effet sur les intégrales. [CompensatedFlux](../LSV/Calibration/CIR/CompensatedFlux.lean) intègre la primitive par morceaux. Pour $e_r=1-E_u\chi_r$, [Compensation](../LSV/Calibration/CIR/Compensation.lean) en déduit (2.3) et (8.3)
$$
 M\left(M^{-1/2}-b_r\right)^2\le |e_r|^2
 \le \frac{2r}{\nu^2}\int_0^{2r} yg^2 u\,dy,\qquad
 b_r^2=\int_0^\infty \frac{\chi_r}y\,\frac{yu}M\,dy.
$$
[EdgeLimit](../LSV/Calibration/CIR/EdgeLimit.lean) démontre que le coût intégré est $o(r)$ pour toute famille de sections dont l’énergie verticale est intégrable et dont les pertes sont mesurables. Le poids de prix peut être inclus dans la mesure des sections.

## Portée et vérification

Ces résultats établissent des propriétés nécessaires de la loi du facteur et la partie verticale de la comparaison. L’occupation nulle ne signifie pas que les trajectoires évitent zéro. Le chapitre ne déduit pas encore les théorèmes d’existence 1 et 2, ni les critères 3 et 4. La [V5](CALIBRATION_V5.md) impose la non-sortie d’un intervalle ouvert, ce qui empêche d’appliquer directement son théorème au bord accessible.

Le [client Lean](../verification/CIRAxioms.lean) vérifie les indices $1$ et $1/2$, la constante de compensation et les dépendances axiomatiques de chaque déclaration.

~~~sh
lake build LSV.Calibration.CIR
lake env lean verification/CIRAxioms.lean
~~~
