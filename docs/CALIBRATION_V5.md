# Calibration LSV par variance relative

Ce guide suit la numérotation de la V5 de *Existence faible et calibration exacte des modèles de volatilité locale stochastique — Existence forte pour un facteur autonome*. Il présente les résultats du manuscrit et indique la portée des preuves Lean. Les guides de la [preuve directe](PREUVE_DIRECTE.md) et de [l’existence forte](EXISTENCE_FORTE.md) conservent leur numérotation antérieure.

**Théorème 1 et corollaire 1.** [weak_existence et strong_existence](../LSV/Calibration/V5/Theorem.lean) construisent une loi faible exactement calibrée sous (H), (L) et (C), puis une réalisation forte de la même loi sous les hypothèses du corollaire. La cible est borélienne en temps et lipschitzienne en espace. L’estimation de score de la proposition 1 est déduite de (H).

## Utilisation

~~~lean
import LSV.Calibration.V5

open LSV.Calibration.V5

#check Target.scalar_proposition
#check Target.unique_prices
#check Elliptic.scores
#check Elliptic.uniform_scores
#check weak_existence
#check strong_existence
#check Logarithmic.strong
#check SABR.existence
#check Solution.call_price
#check Solution.same_calls
#check CIRLoading.Orders.existence
#check CIRLoading.Orders.reciprocal_existence
#check CIRLoading.three_halves
#check CIRLoading.exact_reciprocal
#check CIRLoading.Inputs3.deterministic
#check CIRLoading.Orders.from_reciprocal
#check CIRLoading.start3
#check CIRLoading.canonical3
#check CIRLoading.regular3
#check CIRLoading.deterministic
#check Bergomi.existence
#check Bergomi.unleveraged
#check Bergomi.gaussian
#check Bergomi.forward_curve
#check Bergomi.input_mean
#check Solution.expected_variance
#check Jacobi.Orders.existence
#check Jacobi.Orders.both_drivers
#check Jacobi.original
#check Jacobi.deterministic
#check Solution.moment
#check Solution.fixedMean_conditional
#check Solution.fixedMean_agrees
#check Multiplicative.existence
#check Target.price_density
#check multiscale_comparison
#check Bounds.coefficient_control
#check Stage.optimality
#check Stage.continuous_solution
#check Start.entry
#check finite_rank_local
#check Band.evolution
#check Bounds.integrated_dissipation
#check finite_rank_global
#check finite_rank_global_smooth
#check ScoreData.uniform_powers
#check Sequence.compactness
#check DensityLimit.generator_fluxes
#check equation_exists
#check equation_exists_smooth
#check weak_of_score
#check Parabolic.interior_gradient
#check weak_smooth
#check Sequence.Limit.log_regular
#check strong_of_score
#check strong_smooth
#check Solution.density
#check Sequence.plane_sobolev
#check Equation.physical_conditional
#check relative_existence
#check calibrated_strong_rescaling
~~~

L’import [Analysis](../LSV/Calibration/V5/Analysis.lean) suffit pour les estimations et la reconstruction à rang fini. [Theorem](../LSV/Calibration/V5/Theorem.lean) donne les deux théorèmes d’existence. Le [client de vérification](../verification/V5Axioms.lean) applique `Logarithmic.strong` aux données de la remarque 2.

| Résultat V5 | Preuve Lean sur cette branche | Portée |
| --- | --- | --- |
| Proposition 1, densité | [Target.price_density](../LSV/Calibration/V5/JointDensity.lean), [Elliptic.kernel](../LSV/Calibration/V5/ScalarKernel.lean) | Sous (H), densité continue et positive, bornes du mélange gaussien, minoration sur les bandes compactes et conservation de l’espérance du prix |
| Proposition 1, (15) et (26) | [Target.scalar_proposition](../LSV/Calibration/V5/ScalarProposition.lean), [Elliptic.scores](../LSV/Calibration/V5/ScalarBands.lean), [ScoreBands](../LSV/Calibration/V5/ScoreBands.lean) | Dérivée faible et estimation dyadique sous (H) avec constante indépendante de la loi initiale et commune aux cibles de mêmes bornes, puis sommation |
| Lemme 1 | [multiscale_comparison](../LSV/Calibration/V5/Multiscale.lean) | Comparaison uniforme sous les bornes gaussiennes et la composition des noyaux |
| Lemme 2 | [Bounds.coefficient_control](../LSV/Calibration/V5/Coefficients.lean) | Version conditionnelle de (30) pour toute loi de facteur admissible, avant intégration en prix |
| Proposition 2 | [Problem.gap et Problem.optimality](../LSV/Calibration/V5/Optimality.lean), [Stage.optimality](../LSV/Calibration/V5/Gibbs.lean), [Stage.continuous_solution](../LSV/Calibration/V5/Continuity.lean) | Identité exacte, deux optimiseurs uniques, énergie et continuité pour une réalisation continue de la cible |
| Évolution locale et lemme 3 | [finite_rank_local](../LSV/Calibration/V5/LocalExistence.lean), [Start.entry](../LSV/Calibration/V5/InitialEnergy.lean) | Courbe scalaire construite sous (H), solution de (40) sur un intervalle positif et borne (41) pour la valeur optimale sous les hypothèses V5 |
| Énergie, (43) et (45) | [Band.evolution](../LSV/Calibration/V5/EnergyEvolution.lean), [Stage.energy_rate_average](../LSV/Calibration/V5/EnergyRate.lean) | Identité intégrale sur toute bande de résolution et calcul de la production sous l’identité faible du score |
| (47) et prolongement | [Bounds.integrated_dissipation](../LSV/Calibration/V5/IntegratedRate.lean), [finite_rank_global](../LSV/Calibration/V5/Global.lean), [Target.score_data](../LSV/Calibration/V5/ScalarProposition.lean) | Borne uniforme et existence globale à chaque rang avec le score construit sous (H) |
| Compacité et équation du plan | [Sequence.compactness](../LSV/Calibration/V5/StrongDensity.lean), [equation_exists](../LSV/Calibration/V5/Equation.lean), [equation_exists_smooth](../LSV/Calibration/V5/Physical.lean) | Un seul choix de densité et de courbe pour tous les tests, sous le même contrôle scalaire que ci-dessus |
| (9) et (12) | [Equation.physical_conditional](../LSV/Calibration/V5/Physical.lean) | Identification du moment physique pour toute réalisation des lois marginales, sous (9) |
| (13) et (14) | [Equation.superposition](../LSV/Calibration/V5/PathLaw.lean), [nonexit](../LSV/Calibration/V5/PathConfinement.lean), [sde](../LSV/Calibration/V5/PathSDE.lean), [Sequence.plane_sobolev](../LSV/Calibration/V5/Sobolev.lean) | Reconstruction de la loi sur les chemins et régularité des prolongements par zéro |
| Théorème 1 | [weak_existence](../LSV/Calibration/V5/Theorem.lean) | Même loi pour toutes les conclusions sous (H), (L) et (C) |
| Lemme 4 | [Sequence.Limit.log_regular](../LSV/Calibration/V5/LogRegularity.lean), [Selected](../LSV/Calibration/V5/Selection.lean) | Dérivée faible du logarithme sur les bandes pour la loi limite du théorème 1 |
| Corollaire 1 | [strong_existence](../LSV/Calibration/V5/Theorem.lean) | Même loi, calibration physique et application borélienne commune à toutes les bases prescrites |
| Remarques 1 et 2 | [Multiplicative.existence](../LSV/Calibration/V5/MultiplicativeTheorem.lean), [Logarithmic.strong](../LSV/Calibration/V5/ExampleStrong.lean) | Applications de la V5, y compris les conditions d’unicité du facteur |

## Données et conditions (H), (L), (C)

On fixe $T>0$, un intervalle ouvert non vide $I$, le domaine $O=\mathbb R\times I$ et une loi jointe $\mu_0$ sur $O$. Les champs sont boréliens. Dans [Hypotheses](../LSV/Calibration/V5/Hypotheses.lean), les fonctions sont prolongées à l’espace ambiant et les contraintes portent sur le domaine physique.

**Cible (H).** La variance $a(t,x)$ est comprise entre $a_->0$ et $a_+<\infty$ et lipschitzienne en $x$ uniformément en $t$. On note $Q_t$ la loi de la solution de

$$
dZ_t=-\tfrac12a(t,Z_t)\,dt+\sqrt{a(t,Z_t)}\,dW_t^0,\qquad Z_0\sim\mu_0^X,
$$

avec bruit indépendant du départ. Le générateur est $\mathcal L_t^0=\tfrac12 a(\partial_{xx}-\partial_x)$. Le champ `Target` de la V5 se limite aux bornes de (2).

**Potentiel (L).** Pour $U\in C^{1,2}([0,T]\times I)$, $1\le U\le R$ et

$$
\mathcal A U=U_t+bU_y+\tfrac12\eta^2 U_{yy}\le C_U U-R.
$$

Les sous-niveaux du minimum temporel de $U$ sont compacts dans $I$. On exige $\int(e^x+U(0,y))\,d\mu_0<\infty$. Pour un $\lambda_0>0$, $G_0(y)=\exp(-\lambda_0\min_t U(t,y))$ est intégrable sur $I$. Il suffit de fournir un majorant intégrable commun dans `Potential`. Enfin, pour **un** $\alpha>0$,

$$
\mathcal B=1+R+U+|U_t|+|U_y|+|U_{yy}|\le C_\alpha e^{\alpha U}.
$$

**Coefficients (C).** À $(t,x)$ fixé, $V,\eta>0$, $\omega(y)=1-|\rho(y)|>0$ et $P(y,z)=V(y)/V(z)$. Il existe $1<h<\beta_* \le \infty$ tels que pour $1<\beta<\beta_*$,

$$
(\omega(y)\eta(y)^2)^{-\beta}
+\left(\frac{P(y,z)}{\omega(z)}\right)^\beta
\le C_\beta\big(R(t,y)+R(t,z)\big). \tag{7}
$$

Pour un segment $J_*\Subset I$ de longueur positive, on pose

$$
c_V(t,x)=\exp\left(\frac{1}{|J_*|}\int_{J_*}\log V(t,x,z)\,dz\right),
\qquad \bar V=V/c_V. \tag{8}
$$

Avec $h'=h/(h-1)$, la condition (9) est $c_V(t,\cdot)\in L^{h'}(Q_t)$ pour presque tout $t$. Elle n’impose aucune norme en temps. Les sections de $\log\bar V$ en $x$, de $\eta^2$ et de $\rho\eta\sqrt{\bar V}$ en $y$ admettent presque partout des représentants localement absolument continus. On utilise les versions boréliennes

$$
\ell=\partial_x\log\bar V,\qquad
d=\frac{b-\partial_y(\eta^2)/2}{\eta},\qquad
k=\frac{\partial_y(\rho\eta\sqrt{\bar V})}{\sqrt{\bar V}}.
$$

La borne restante est

$$
(|b|+\eta^2)^h+\frac{d^2+k^2+P(y,z)\ell^2}{\omega(y)}
\le C\big(R(t,y)+R(t,z)\big). \tag{10}
$$

Les bornes de valeurs sont ponctuelles. Pour la partie différentielle, un seul ensemble exceptionnel en $(t,x,y)$ convient à **tous** les $z$. On peut donc poser $z=y$. Les deux tirages de $\omega$ dans (7) et (10) jouent des rôles différents.

**Normalisation.** Sur $J_*$, la continuité de $U$ et (6) bornent $R$. L’inégalité (7) appliquée dans les deux sens y borne les rapports. À $(t,x)$ fixé, cela borne l’oscillation de $\log V$ et justifie la moyenne. On encadre la moyenne du logarithme par deux valeurs du logarithme sur le segment. En comparant chaque $y$ à ces deux points, on obtient

$$
\bar V^\beta+\bar V^{-\beta}\le C_\beta R. \tag{11}
$$

[Normalization](../LSV/Calibration/V5/Normalization.lean) justifie l’intégrabilité et cet encadrement sans sélectionner de point mesurable dépendant du prix. Les rapports et la diffusion effective sont invariants par multiplication commune. Pour $M=c_V\bar M$, on a $V/M=\bar V/\bar M$ partout, y compris sur les sections exceptionnelles lorsque les dénominateurs sont prolongés de façon cohérente.

## Théorème 1 et corollaire 1 du manuscrit

Sous (H), (L), (C), le théorème 1 donne une loi sur les chemins continus de départ $\mu_0$, un moment strictement positif borélien $M$ et deux browniens $W,B$ pour la filtration naturelle complétée. Le facteur reste dans $I$ simultanément à toute date. Avec $A=aV/M$,

$$
dX_t=-\tfrac12 A_t\,dt+\sqrt{A_t}\,dW_t,\qquad
dY_t=b_t\,dt+\eta_t\,dB_t,\qquad d\langle W,B\rangle_t=\rho_t\,dt. \tag{13}
$$

Les identités intégrales valent simultanément à toutes les dates presque sûrement. La dérive et la covariance sont intégrables en temps et en espérance et $W_tB_t-\int_0^t\rho_s\,ds$ est une vraie martingale. Une **même loi** satisfait les trois conclusions suivantes.

1. Pour presque tout $t$, $V_t$ est intégrable et $M(t,X_t)=\mathbb E[V_t\mid X_t]$ presque sûrement.
2. Pour **tout** $t\in[0,T]$, la loi de $X_t$ est $Q_t$. Le prix $e^{X_t}$ est une vraie martingale.
3. La mesure d’occupation $dt\,\mathcal L(X_t,Y_t)$ a une densité $p$. Pour son prolongement par zéro hors de $O$, tout $0<\delta<T$ et tout $1<r<r_*$,

$$
p^{1/r}\in L^r(\delta,T;W^{1,r}(\mathbb R^2)),\qquad
p\in L^r(\delta,T;W^{1,1}(\mathbb R^2)). \tag{14}
$$

Le seuil vaut $r_*=2\beta_* /(1+\beta_*)$ pour $\beta_*<\infty$ et $2$ sinon. `Bounds.Allows` exprime la même condition par $1<r<2$ et $r/(2-r)<\beta_*$. Le cas critique est exclu.

Si $b,\eta,\rho$ sont indépendants du prix, on prescrit deux browniens indépendants $W,W^\perp$ indépendants du départ et on pose $dB=\rho\,dW+\sqrt{1-\rho^2}\,dW^\perp$. Le corollaire 1 suppose l’unicité trajectorielle de l’équation du facteur dans $I$ pour ces deux bruits, y compris dans une filtration commune plus grande où ils restent browniens. On obtient une solution forte adaptée à la filtration complétée du départ et des bruits, de **la loi de chemins sélectionnée** au théorème 1. L’unicité entre lois non linéaires distinctes ne découle pas de ce résultat.

## Proposition 1 et lemme 1 du manuscrit

Pour $t>0$, $Q_t(dx)=q(t,x)\,dx$. La version de $q$ est continue en $(t,x)$, strictement positive, majorée par $C_T/\sqrt t$ et minorée strictement sur les bandes compactes à temps positif. Pour presque tout $t$, $q(t,\cdot)\in W^{1,1}(\mathbb R)$ et $q_x=S q$ pour un seul champ borélien $S$. Pour tout $1\le j<\infty$,

$$
\int_\tau^{2\tau} Q_t(|S|^j)\,dt\le C_{j,T}\tau^{1-j/2},\qquad 0<2\tau\le T. \tag{15}
$$

La constante ne dépend pas de la loi initiale. La preuve du manuscrit régularise $a$ en conservant ses trois bornes, couple les diffusions puis utilise les bornes gaussiennes et la régularité intérieure pour identifier une densité continue aux dates positives. Une masse initiale positive sur un compact suffit à la minoration locale du mélange.

**Preuve Lean sous (H).** [PriceEquation.density](../LSV/Calibration/V5/ScalarDensity.lean) identifie la densité à toute date positive par la formule faible de Duhamel. Le premier terme est un mélange de gaussiennes à coefficient gelé. Le second intègre le défaut du noyau contre les lois antérieures. Les deux sont intégrables en espace, ce qui donne l’égalité des mesures en testant sur des fonctions lisses à support compact.

Pour obtenir une borne uniforme, on applique la formule une seconde fois au défaut lui-même. [Slice.pair](../LSV/Calibration/V5/ScalarSmoothing.lean) combine les deux estimations obtenues en échangeant les rôles des normes $L^1$ et $L^\infty$. [Elliptic.defect_improved](../LSV/Calibration/V5/ScalarBound.lean) en déduit une borne en $s^{-1/4}(t-s)^{-3/4}$. Son intégrale est indépendante de $t$. [Elliptic.restart](../LSV/Calibration/V5/ScalarKernel.lean) applique ce raisonnement à une masse de Dirac à chaque date de départ. Le noyau paramétrix du dépôt fournit alors les bornes bilatérales et la composition.

Pour la continuité conjointe, [continuous_integral_of_moving_bound](../LSV/Calibration/V5/MovingBound.lean) permet à la singularité du majorant de se déplacer avec la date terminale. Le coefficient au départ est évalué à temps fixé et la date d’arrivée n’intervient que dans la variance intégrée. [Target.joint](../LSV/Calibration/V5/JointDensity.lean) identifie ponctuellement les versions continues en espace de la densité. Le client `corner_kernel` vérifie le cas $a(t,x)=1+\min(|x|,1)$.

**Comparaison.** À l’échelle $t=\tau s$, $\xi=z+\sqrt\tau\,x$, on considère la densité rescalée $v$. Le lemme 1 donne pour tout $0<\theta<1$ des constantes $\varepsilon,L>0$ uniformes en la régularisation, le départ et l’échelle telles que

$$
v(t,z)\le L v(s,x)^\theta
\quad\text{si}\quad s,t\in[3/4,9/4],\quad
|s-t|\le\varepsilon^2,\quad |x-z|\le\varepsilon.
$$

La preuve Lean de `multiscale_comparison` utilise la composition et les deux bornes du noyau de `GaussianFlow`. Partant de $V_0=v(s,x)\le1$, elle propage une enveloppe $M V_0^{1-p}\exp(b|y-x|^2/r)$ à la date $s-r$. À chaque réduction du rayon temporel par huit, la minoration gaussienne contrôle la partie proche grâce à la masse revenant en $(s,x)$. La majoration gaussienne contrôle la queue. En équilibrant les puissances on remplace $p$ par $pC/(C+b)$ avec $b=c/16$. Après un nombre fini d’étapes $1-p\ge\theta$. La borne uniforme suffit pour $V_0>1$.

**Gradient et passage à la limite.** Sur un rectangle $Q$ et son agrandissement $Q'$, $b_Q=\sup_{Q'}v\le L(\inf_Q v)^\theta$. Dans l’équation en divergence $v_s=\partial_x(A v_x+Bv)$, une coupure $\chi$ donne

$$
(\chi v)_s-\partial_x(A(\chi v)_x)=
\partial_x((\chi B-2A\chi_x)v)+(\chi_s+\partial_x(A\chi_x)-B\chi_x)v.
$$

Après retournement temporel, l’estimation de Krylov citée au §3.3 de la V5 donne $\int_Q |v_x|^j\le D b_Q^j$. Seule la dérivée de $A$ apparaît hors divergence. Pour $j>1$, choisir $1-1/j<\theta<1$ rend $\gamma=j-(j-1)/\theta$ strictement positif. Alors

$$
\int_Q |v_x|^j/v^{j-1}\le D L^{(j-1)/\theta} b_Q^\gamma .
$$

**Estimation intérieure en Lean.** [Parabolic.interior_gradient](../LSV/Calibration/V5/InteriorGradient.lean) donne une preuve directe en dimension un pour l’équation $u_t=\partial_x(Au_x+F)$ régularisée en espace. Sur le cylindre unité, supposons $|u|,|F|\le B$, $m\le A\le M$ et $A$ lipschitzien en espace de constante $L$. Pour tout réel fini $j\ge1$, l’intégrale de $|u_x|^j$ sur le cylindre arrière de rayon $1/4$ est au plus $D(m,M,L,j)B^j$. La constante est indépendante de la régularisation.

1. [Caccioppoli](../LSV/Calibration/V5/Caccioppoli.lean) intègre le carré contre une coupure polynomiale nulle à la date initiale et aux deux bords. La dérivée temporelle est prise presque partout.
2. On gèle la diffusion en espace. Les [différences spatiales itérées](../LSV/Calibration/V5/HighDifferences.lean) de la dérivée coûtent un facteur $h^{2n}$ en énergie, plus le coût de la force. Pour les [moyennes lissées](../LSV/Calibration/V5/LowOscillation.lean), deux intégrations par parties ramènent la variation en temps au flux. Le choix $n=8$ et du rayon $d^5$ pour une moyenne à l’échelle $d$ donne la [contraction des oscillations](../LSV/Calibration/V5/Campanato.lean).
3. [SpatialFreezing](../LSV/Calibration/V5/SpatialFreezing.lean) absorbe l’écart de coefficient par le produit de $Lr$ et de la borne locale du gradient. L’itération donne une [borne d’oscillation moyenne quadratique](../LSV/Calibration/V5/MeanOscillation.lean) sur tous les sous-cylindres. [JohnNirenberg](../LSV/Calibration/V5/JohnNirenberg.lean) en déduit tous les moments finis par subdivision en huit rectangles. Un changement de centre lorsque le coût quadratique dépasse le seuil permet de poursuivre la descente jusqu’à contredire la continuité uniforme.

`score_cover` prouve cette compensation et la sommation sur un recouvrement dénombrable. La décroissance gaussienne des hauteurs sur la grille donne une somme finie. Le retour aux variables initiales produit $\tau^{1-j/2}$. Pour mélanger les départs, on teste la dérivée contre une fonction lisse, applique Hölder puis la concavité de la puissance $1/j'$. La convergence des lois sur les tests bornés passe cette inégalité à la limite. La dualité $L^{j'}$ représente la dérivée sur chaque bande. L’unicité comme mesure signée recolle les représentants. Des tests séparés et une famille dénombrable dense en norme $C^1$ donnent la dérivée sur presque toute section. Cauchy–Schwarz donne $j=1$ à partir de $j=2$.

Enfin la somme sur les bandes dyadiques donne $\int_0^T t^j Q_t(|S|^j)\,dt<\infty$ et $\int_\delta^T Q_t(|S|^j)\,dt<\infty$ pour $\delta>0$ (26). `ScoreBands.summation` utilise uniquement (15). [Elliptic.scalar_interior](../LSV/Calibration/V5/ScalarInterior.lean) contrôle les régularisations du noyau par la borne intérieure. [Elliptic.dirac_score](../LSV/Calibration/V5/DiracScore.lean) combine le recouvrement mobile et la compensation. [MixtureScore](../LSV/Calibration/V5/MixtureScore.lean) passe aux lois initiales arbitraires par Hölder. Les tests de dérivée et [le passage à la limite par Fatou](../LSV/Calibration/V5/ScalarFatou.lean) donnent le score de la densité elle-même.

## Reconstruction conditionnelle, lemme 2 et proposition 2

À temps positif, écrire $p=q u$ avec $\int_Iu(x,y)\,dy=1$. Pour chaque prix, on introduit

$$
\bar M=E_u\bar V,\quad w=\bar V/\bar M,\quad
\widehat u=wu,\quad F=wp=q\widehat u.
$$

Ainsi $p$ et $F$ ont tous deux pour marginale $q$. La première égalité fixe la calibration. La seconde fixe la masse du flux même quand $\bar M$ est petit.

**Lemme 2.** Pour $1<\beta<\beta_*$ et $\int pR<\infty$,

$$
\int p\left[
(\omega w)^{-\beta}+(\omega\eta^2)^{-\beta}
+\bar V^\beta+\bar V^{-\beta}
+\frac{d^2+k^2+w\ell^2}{\omega}+(|b|+\eta^2)^h
\right]\le C_\beta\int pR. \tag{30}
$$

En effet $\bar M^\beta\le E_u\bar V^\beta$ par Jensen. Avec deux tirages indépendants $y,z$ sous $u$, la borne sur $(\omega w)^{-\beta}$ utilise $[P(z,y)/\omega(y)]^\beta$, d’où l’ordre des variables dans (7). Pour $w\ell^2/\omega$, utiliser $\bar M^{-1}\le E_u(\bar V^{-1})$ puis (10) avec $P(y,z)$. Les autres termes viennent directement de (7), (10) et (11). `Bounds.coefficient_control` établit la positivité du moment, la masse unitaire de $w$, l’intégrabilité et la majoration avant l’intégration contre $Q_t$.

**Famille exponentielle.** Soient $\phi=(\phi_i)_{1\le i\le n}$ des tests bornés continus, $m(p)=\int p\phi$, $\varepsilon>0$, $z=\theta\cdot\phi$. L’entropie conditionnelle est $E(p)=\int p\log u$. On prend

$$
\Psi(t,x,\theta)=t^2\log\int_I e^{(z-LU)/t^2}\,dy,\quad
u_\theta=e^{(z-LU-\Psi)/t^2},\qquad p_\theta=q u_\theta .
$$

Le manuscrit choisit $L/(2T^2)>\lambda_0+4\alpha$ et augmente ensuite $L$ pour l’absorption. Pour $0\le j\le4$ et $\lambda\ge\lambda_0+4\alpha$, $\mathcal B^j e^{-\lambda U}\le C G_0$ par (6). C’est `Potential.dominated_fourth` dans [Dissipation](../LSV/Calibration/V5/Dissipation.lean). La minoration de l’intégrale de partition sur $J_*$ est uniforme en prix à rang fixé et loin de zéro. Dans `Stage`, la mesure de référence est $Q_t(dx)\,dy$ et la densité optimisée est donc $u$. Cette convention incorpore $q$ dans la mesure.

**Dualité exacte.** Pour des moments prescrits $m$, les deux objectifs sont

$$
\mathcal P(p)=t^2 E(p)+L\int pU+\frac{|m-m(p)|^2}{2\varepsilon},
\qquad
\mathcal D(\theta)=\theta\cdot m-Q_t\Psi-\frac{\varepsilon}{2}|\theta|^2 .
$$

En insérant $\log u_\theta$ et en complétant le carré, on trouve

$$
\mathcal P(p)-\mathcal D(\theta)=t^2\int p\log(u/u_\theta)
+\frac{|m-m(p)-\varepsilon\theta|^2}{2\varepsilon}. \tag{G}
$$

L’intégrande d’entropie peut être corrigé par $u_\theta-u$ dont l’intégrale est nulle. Il est alors positif et ne s’annule que pour $u=u_\theta$. Cette preuve autorise les densités nulles sur un ensemble de mesure positive. L’admissibilité abstraite de `Problem` demande entre autres les intégrales des fonctions de partition prescrites par la marginale. `Stage.prescribed` démontre, pour le candidat optimal, l’identité contre **toute** observable intégrable du prix.

La monotonie de $\theta\mapsto m(p_\theta)$ résulte des deux inégalités d’entropie croisées. La correction $\varepsilon\theta$ assure l’unicité. Continuité et bornitude du moment brut donnent la surjectivité de la somme par [MomentInverse](../LSV/Interval/MomentInverse.lean). L’unique paramètre vérifie

$$
m=m(p_\theta)+\varepsilon\theta,\qquad
\varepsilon|\theta|\le |m|+\|\phi\|_\infty. \tag{37–38}
$$

Le carré et l’entropie de (G) s’annulent ensemble. Ceci donne l’unique optimum dual et l’unique densité primale à égalité presque partout près, ainsi que

$$
H_n=\mathcal P(p_\theta)=\mathcal D(\theta)
=t^2 E(p_\theta)+L\int p_\theta U+\frac{\varepsilon}{2}|\theta|^2. \tag{39}
$$

Dans Lean, le carré de pénalisation est la somme des carrés. Pour (38), `Stage.optimality` donne la borne coordonnée avec la norme sup du type fonction et le vecteur des normes des tests. La formulation euclidienne du manuscrit découle de (37) par l’inégalité triangulaire. Les tests peuvent être liés. Pour la continuité en temps et en $m$, on fige l’optimiseur au point limite. L’inégalité d’inversion de la somme monotone contrôle l’écart des optimiseurs par l’erreur du moment corrigé à ce paramètre fixe. La convergence dominée, d’abord en $y$ puis sur les chemins scalaires continus, annule cette erreur.

## Évolution et entrée à l’origine, lemme 3

Le manuscrit prend $\varepsilon_n=1/n$ et les premiers éléments d’une famille dénombrable de tests réguliers à support compact du plan, dense sur chaque compact avec leurs dérivées jusqu’à l’ordre deux. Les restrictions peuvent toucher le bord de $O$. Le vecteur corrigé satisfait

$$
m(0)=\mu_0\phi,\qquad m'(t)=\int p_{\theta(t,m(t))}\mathcal L_{p_{\theta(t,m(t))}}\phi. \tag{40}
$$

Le générateur emploie la variance $aw$, la covariance $\rho\eta\sqrt{aw}$ et la dérive $(-aw/2,b)$. La continuité en $m$ tient à la convergence dominée à temps fixé et à la masse fixée du flux. Pour les tests à support compact, les coefficients de facteur sont bornés localement par (6) et (10). La masse de $F$ contrôle le terme en prix et Cauchy–Schwarz le terme mixte. L’existence locale de Carathéodory part des moments initiaux même si aucune densité ne les réalise.

La preuve Lean de [finite_rank_local](../LSV/Calibration/V5/LocalExistence.lean) choisit la courbe scalaire avant le rang. [ScalarPath](../LSV/Calibration/V5/ScalarPath.lean) obtient son équation faible par la méthode d’Euler sous (H). La désintégration de la loi initiale fournit le couplage. [Stage.envelope](../LSV/Calibration/V5/Tail.lean) contrôle $uR$ uniformément en temps et en prix sur toute boule de paramètres. Sur les grands niveaux de $U$, la borne inférieure de la fonction de partition laisse assez de décroissance pour appliquer (5) et (6). Ailleurs, on utilise la masse unitaire. [Stage.generator_eq](../LSV/Calibration/V5/Generator.lean) identifie le champ avec la moyenne du générateur sur la loi conditionnelle.

[bounded_evolution](../LSV/Calibration/V5/Evolution.lean) construit les trajectoires en évaluant le champ au vecteur retardé, puis fait tendre le retard vers zéro par compacité. [Projection.clipped](../LSV/Calibration/V5/MomentEquation.lean) donne l’équation exacte sur chaque intervalle où la troncature est inactive. Le temps local peut dépendre du rang. Le client `logarithmic_local` applique ce résultat à la loi singulière de la remarque 2.

Pour toute solution locale,

$$
\limsup_{t\downarrow0}H_n(t,m(t))\le L\int U(0,y)\,d\mu_0. \tag{41}
$$

La preuve séquentielle `Start.entry` fonctionne pour des paramètres duaux arbitraires. La moitié de la pénalité absorbe le coût du remplacement de $m(t)$ par $m(0)$, qui tend vers zéro à rang fixé. Coupler le prix scalaire au départ et restreindre l’intégrale exponentielle à un petit intervalle autour de $Y_0$ donne une borne par le maximum local de $LU$ et de l’erreur quadratique sur les tests, moins $t^2$ fois le logarithme de la longueur. La continuité puis la réduction de cet intervalle donnent la limite ponctuelle. Un intervalle intérieur fixe donne un majorant uniforme pour intégrer. Aucune borne préalable sur $\theta$ au départ n’est utilisée.

## Dissipation et compacité du manuscrit

Sur une bande à temps positif, encadrer les accroissements de la valeur duale en figeant tour à tour les deux optimiseurs aux extrémités. Leur continuité et la domination des dérivées à paramètre fixé donnent la dérivée de la valeur sans dériver l’optimiseur. Appliquer l’équation scalaire à $\Psi$ puis (40) à $z$ donne

$$
H_n'=2tE(p)+t^2\int p\,\mathcal L_p\log u+L\int p\,\mathcal A U. \tag{43}
$$

Poser $f=\partial_x\log u$, $g=\partial_y\log u$, $H=f-E_{\widehat u}f$, $J_a=a_x+a+aS$, $D=(\sqrt{aw}H,\eta g)$ et $\mathcal D_\omega=\int p\,\omega |D|^2$. Les deux centrages donnent $E_u f=0$, $E_{\widehat u}H=0$. L’intégration par parties en prix porte sur $aF$, celle du facteur sur $p\eta^2$, celle du terme mixte sur $p\rho\eta\sqrt{\bar V}$ en $y$. La domination exponentielle et la fuite de $U$ aux bords annulent les termes de bord. On obtient

$$
\int p\mathcal L_p\log u
=-\tfrac12\int p(D_1^2+2\rho D_1D_2+D_2^2)
+\int p\,D\cdot\left(\frac{J_a}{2\sqrt{aw}}-\frac{\sqrt{aw}}2\ell-k,\ d\right). \tag{45}
$$

La petite valeur propre $\omega$ reste **dans** l’intégrale. `weighted_dissipation` laisse un quart de la dissipation en contrôlant les erreurs par (30) et $(1+S^2)/(\omega w)$. `scalar_error` applique Young avec $h,h'$ après multiplication par $t^2$. Il reste la source commune $F_a(t)=t^{2h'} Q_t[(1+S^2)^{h'}]$, intégrable par (26). Pour absorber $2tE$, utiliser $E_u\log u\le\|u\|_\infty\le E_u|g|$ puis `entropy_absorption`. Un unique choix de $L$ suffisamment grand donne

$$
H_n'+\int pR+\tfrac18 t^2\mathcal D_\omega
\le LC_U\int pU+C_1 F_a(t). \tag{47}
$$

[`Stage.coercivity`](../LSV/Calibration/V5/Coercivity.lean) prouve la borne (B) pour les densités admissibles. L’entropie relative au poids $e^{-\lambda_0 U}$ minore $H_n$ par $\tfrac L2\int pU+\tfrac{\varepsilon_n}2|\theta|^2-C_T$. Ajouter $1+C_T+C_1\int_t^T F_a$ à l’énergie permet d’appliquer Grönwall à partir de (41). La borne obtenue prolonge chaque système et contrôle uniformément $\sup_t\int p_n U$, $\sup_t\varepsilon_n|\theta_n|^2$, $\int p_nR$ et $\int_0^T t^2\mathcal D_\omega(p_n)\,dt$. En particulier $\varepsilon_n\theta_n$ tend uniformément vers zéro.

### Résultats Lean sur la dissipation et le prolongement

[Band.evolution](../LSV/Calibration/V5/EnergyEvolution.lean) donne l’identité intégrale (43) sur chaque intervalle $[\tau,b]$ de résolution, avec $\tau>0$. À paramètre fixé, [Band.psi_derivative](../LSV/Calibration/V5/Temporal.lean) différencie en temps la partition exponentielle en conservant le taux de (5). [Stage.spatial_test](../LSV/Calibration/V5/Spatial.lean) montre qu’après soustraction d’une constante, la fonction de partition logarithmique est un test lisse à support compact du prix. [Band.frozen_increment](../LSV/Calibration/V5/Frozen.lean) applique l’équation du prix, puis [envelope_along_moments](../LSV/Calibration/V5/Envelope.lean) utilise la maximalité aux deux extrémités. Cette étape accepte une cible lipschitzienne et n’utilise aucun score scalaire.

[Stage.work_identity](../LSV/Calibration/V5/WorkIdentity.lean) justifie les intégrations par parties en $y$. [Grade](../LSV/Calibration/V5/Grade.lean) compte les facteurs à croissance exponentielle dans les produits. [Stage.decays](../LSV/Calibration/V5/WeightedFibre.lean) laisse le taux $\lambda_0$ après absorption de quatre facteurs. [Boundary](../LSV/Calibration/V5/Boundary.lean) choisit des extrémités hors des ensembles exceptionnels. Les tests ambiants peuvent avoir une trace non nulle au bord.

En prix, [Stage.centerings](../LSV/Calibration/V5/Horizontal.lean) vérifie les deux centrages, [Stage.tilted_section](../LSV/Calibration/V5/Shift.lean) dérive le quotient des deux projections et [Target.sections](../LSV/Calibration/V5/PriceParts.lean) construit une version borélienne de $a_x$. À chaque date où $\partial_xq=qS$ au sens faible, [Stage.price_parts](../LSV/Calibration/V5/PriceParts.lean) annule l’intégrale de la dérivée du produit de $qa$ par la différence des deux centrages. [Stage.supply_identity](../LSV/Calibration/V5/EnergyRate.lean) relie ainsi le champ des moments à la production d’entropie de (45).

[Bounds.finite_dissipation](../LSV/Calibration/V5/FibreBudget.lean) prouve l’inégalité conditionnelle en gardant $\omega$ variable. Le seuil sur $L$ précède le temps, le prix, le rang, les tests et les paramètres. [Bounds.integrated_dissipation](../LSV/Calibration/V5/IntegratedRate.lean) donne (47) après intégration en prix sous l’identité faible du score et l’intégrabilité de la source à la date considérée.

[ScoreData](../LSV/Calibration/V5/ScoreRate.lean) regroupe les hypothèses scalaires restantes. [score_data_of_bands](../LSV/Calibration/V5/ScoreSource.lean) utilise (15) au seul ordre $2h'$ avec la dérivée faible et l’intégrabilité par sections. [Stage.Projection.initial_budget](../LSV/Calibration/V5/InitialBudget.lean) applique Grönwall à partir d’une date positive, puis la fait tendre vers zéro avec (41). [finite_rank_global](../LSV/Calibration/V5/Global.lean) exclut le premier instant d’activation de la troncature et donne, pour tout $0<t\le T$,

$$
\frac L2\int p_n(t)U(t)+\frac{\varepsilon_n}2|\theta_n(t)|^2+
\int_0^t\left[\int p_n(s)R(s)+\frac{s^2}8\mathcal D_\omega(p_n(s))\right]ds
\le C.
$$

La constante ne dépend ni du rang ni de la pénalité. [finite_rank_global_smooth](../LSV/Calibration/V5/ScoredCoupling.lean) construit également la loi scalaire et son score sous l’hypothèse supplémentaire de dérivée seconde bornée de la cible. Le test Lean `ConstantPriceTest.global_moments` garde les coefficients du facteur, la variance physique, la corrélation et la loi singulière de la remarque 2 avec $a\equiv1$. Le test `corner_strong` vérifie la réalisation forte avec la cible à angle du manuscrit.

### Puissances des scores

[Bounds.fibre_powers](../LSV/Calibration/V5/ScorePowers.lean) applique (30) à $\beta=r/(2-r)$. Le recentrage de $H$ redonne la dérivée de $\log u$ en prix. [ScoreData.power_budget](../LSV/Calibration/V5/ScoreBudget.lean) rajoute le score de la marginale et intègre en prix. [ScoreData.uniform_powers](../LSV/Calibration/V5/PowerEvolution.lean) prouve alors (50) sur tout l’intervalle de temps,

$$
\int_0^T\int p_n(t,x,y)
\left(|t(S+\partial_x\log u_n)|^r+|t\partial_y\log u_n|^r\right)\,dx\,dy\,dt\le C_r.
$$

Le seuil pour $L$ précède le choix de $r$. Pour chaque exposant autorisé, la constante est commune aux rangs, aux tests et aux pénalités. Dans Lean, le membre de gauche est une intégrale itérée sur la loi scalaire et la loi conditionnelle.

### Passage à la limite du manuscrit

**Retrait des poids et limite.** Les sous-niveaux de $U$ et la tension des $Q_t$ donnent la tension des lois jointes. Les moments corrigés sont équicontinus par les bornes précédentes et Hölder. Une extraction diagonale donne une courbe étroitement continue issue de $\mu_0$. Pour $\beta=r/(2-r)<\beta_*$, `unweighted_scores` utilise $|s|^r\le v s^2+v^{-\beta}$ avec $v=\omega w$ ou $\omega\eta^2$. Les termes inverses sont précisément ceux du lemme 2. Comme $f=H-E_uH$, Jensen et (26) contrôlent le score complet $(S+f,g)$ sur les bandes positives.

Pour $v_n=p_n^{1/r}$, $\nabla v_n=v_n(S+f,g)/r$. Les traces nulles en $y$ permettent le prolongement par zéro. La borne $L^r$ des gradients des racines donne par Hölder celle de $\nabla p_n$ dans $L^r_tL^1_{x,y}$. Lisser seulement en espace permet d’abord de passer à la limite sur les tests. Les translations sont contrôlées uniformément par le gradient. Retirer le lissage, utiliser la tension dans les queues et la masse sur $(0,\delta)$ donne $p_n\to p$ dans $L^1$. L’inégalité $|s^{1/r}-t^{1/r}|^r\le |s-t|$ puis la fermeture faible du gradient donnent (14), en utilisant le même $p$ pour chaque exposant.

**Quotient.** Fatou contrôle $\int pR$. Pour $c=b,\eta^2,\bar V$, la borne de moment d’ordre $h>1$ permet de tronquer $c$ uniformément, puis de passer à la limite dans $cp_n$ dans $L^1$. Extraire de sorte que $N_n=\int\bar V p_n\,dy$ converge presque partout vers $N$. Poser $\bar M=N/q$ lorsque $t>0$ et $0<N<\infty$, et $1$ ailleurs. La convergence presque partout de $F_n$ vers $F$ et leur masse commune $T$ donnent la convergence $L^1$ par Scheffé. Pour le terme mixte, écrire

$$
\rho\eta\sqrt{aw_n}p_n=\rho\sqrt a\sqrt{F_n}\sqrt{\eta^2p_n}.
$$

Les deux racines convergent dans $L^2$. Cela suffit pour passer à la limite dans l’équation de Fokker–Planck sur le plan, par densité des tests et intégrabilité des coefficients. La convergence porte sur les produits avec la densité et ne demande aucune minoration uniforme de $\bar M_n$.

### Résultats Lean sur la limite

[sequence_exists](../LSV/Calibration/V5/Sequence.lean) résout les systèmes sur les préfixes d’une famille dénombrable avec $\varepsilon_n=1/(n+1)$. Le seuil de $L$ est indépendant de l’exposant. [Tests.exists_core](../LSV/Calibration/V5/TestCore.lean) construit une famille dense en contrôlant les six composantes du jet et leurs normes uniformes. Pour chaque test et chaque $\delta>0$, [Bounds.generator_bound](../LSV/Calibration/V5/ActionBound.lean) borne la vitesse conditionnelle par $K_\delta+\delta\int uR$. Le premier terme utilise la normalisation exacte de la variance. Le second s’intègre par (47).

[Sequence.narrow_limit](../LSV/Calibration/V5/Extraction.lean) donne une extraction commune à toutes les dates, y compris zéro. [Sequence.score_budget](../LSV/Calibration/V5/RankScores.lean) identifie la borne itérée (50) sur le cylindre. [Sequence.weak_price et Sequence.weak_factor](../LSV/Calibration/V5/WeakSlices.lean) portent sur les prolongements par zéro. Le contrôle des déplacements spatiaux s’obtient directement à partir de la variation de $p_n$ et d’un seul exposant $2h/(1+h)$. [Sequence.compactness](../LSV/Calibration/V5/StrongDensity.lean) en déduit la convergence forte dans $L^1$, puis [Sequence.limit_slices](../LSV/Calibration/V5/LimitCurve.lean) identifie presque toute section avec la courbe continue.

[Sequence.confinement_budget](../LSV/Calibration/V5/Confinement.lean) et [DensityLimit.generator_fluxes](../LSV/Calibration/V5/FluxLimit.lean) donnent la convergence forte simultanée des quatre produits du générateur. [Sequence.current_rate](../LSV/Calibration/V5/RankCurrent.lean) identifie le champ fini avec leur intégrale. [Sequence.Limit.equation](../LSV/Calibration/V5/Equation.lean) établit l’équation du plan pour tout test ambiant à support compact et toute date. La notation Lean `scalarModel` sert ici à réutiliser les mesures définies par $T$ et $I$. Les coefficients de l’opérateur sont ceux de la V5.

[equation_exists](../LSV/Calibration/V5/Equation.lean) demande les données scalaires `ScoreData`, un couplage initial et l’équation scalaire. [equation_exists_smooth](../LSV/Calibration/V5/Physical.lean) les construit avec l’hypothèse supplémentaire `SecondDerivative`. [Equation.physical_conditional](../LSV/Calibration/V5/Physical.lean) donne (12) sous (9) pour tout processus qui réalise ces marginales presque partout en temps. Le test `ConstantPriceTest.joint` de [l’audit](../verification/V5Axioms.lean) applique ce résultat d’existence sur le plan au facteur de la remarque 2 avec $a=1$.

## Superposition, restauration et preuve forte

La covariance du couple a pour déterminant $A\eta^2(1-\rho^2)>0$ dans $O$. Le manuscrit prolonge dérive et covariance par zéro hors de $O$. La superposition de l’équation du plan fournit une loi de chemins continus de marginales prescrites. En localisant les tests coordonnées, leurs carrés et leur produit, on identifie les parties martingales et les crochets. Appliquer Itô à $e^{-C_U t}U(t,Y_t)$ jusqu’à sortie d’un sous-niveau borne la probabilité d’atteindre le niveau $N$ par $e^{C_U T}\mathbb E U(0,Y_0)/N$. Après exhaustion, le facteur reste dans $I$ même aux dates aléatoires.

Les parties martingales divisées au sens stochastique par $\sqrt A$ et $\eta$ donnent les deux bruits par la caractérisation de Lévy. Les crochets valent $t$ et le crochet croisé $\int_0^t\rho_s\,ds$. La formule du produit et les seconds moments browniens donnent la vraie martingale de (13). La projection $F$ fixe toutes les marginales de prix par la construction de la courbe. Le prix est une martingale locale positive dont les espérances sont constantes, car les marginales sont celles de la cible à variance bornée.

Dans Lean, [la preuve de non-sortie](../LSV/Calibration/V5/MaximalBarrier.lean) utilise des troncatures lisses de $\log U$, après soustraction du plateau. Les tests pondérés par un événement du passé donnent le contrôle maximal sur tout le trajet. L’évaluation en un point intérieur hors de l’intervalle permet ensuite de reconstruire les bruits avec des variances diagonales strictement positives sur l’espace canonique. Cette modification disparaît sur les trajectoires retenues. [Solution](../LSV/Calibration/V5/WeakSolution.lean) réunit les propriétés de cette même loi. [ConstantPriceTest.paths](../verification/V5Axioms.lean) illustre la construction pour la remarque 2 avec la cible remplacée par $a=1$.

**Restauration physique.** Par (11), $\bar V$ a un moment d’ordre $h$ sous l’occupation. Presque tout temps donne donc une section $L^h$. Appliquer Hölder avec (9) à cette date, puis sortir le facteur mesurable en $X_t$ de l’espérance conditionnelle, donne

$$
\mathbb E[V_t\mid X_t]
=c_V(t,X_t)\mathbb E[\bar V_t\mid X_t]
=c_V(t,X_t)\bar M(t,X_t)=M(t,X_t).
$$

[Restoration](../LSV/Calibration/V5/Restoration.lean) vérifie à la fois l’identité et les deux intégrabilités. [Selection](../LSV/Autonomous/Selection.lean) conserve désormais le moment de la variance normalisée de la loi sélectionnée. L’ancien énoncé `calibrated_weak_existence_log` est un corollaire de `calibrated_weak_existence_log_moment` avec la même signature publique.

**Lemme 4.** [Sequence.Limit.log_regular](../LSV/Calibration/V5/LogRegularity.lean) établit le résultat sur la limite des approximations à l’aide du [passage à la limite des moyennes](../LSV/Calibration/V5/MeanLimit.lean). Pour la loi choisie par la preuve du théorème 1, $\log\bar M\in L^r(\delta,T;W^{1,r}(-K,K))$ pour toute bande positive, tout $K>0$ et $1<r<r_*$. À rang fini, la dérivée de la moyenne et les deux centrages donnent

$$
\partial_x\log\bar M_n=E_{\widehat u_n}\ell-E_{u_n} H_n .
$$

Ici $H_n$ dans la dérivée désigne le score centré, distinct de la valeur optimale. Le carré du premier terme est majoré par $E_{u_n}(w_n\ell^2/\omega)$. La puissance $r$ du second est majorée par $E_{u_n}|H_n|^r$. Pour la valeur, Jensen et les puissances positive et négative de $\bar V$ contrôlent $|\log\bar M_n|^r$. La minoration locale de $q$ permet de retirer son poids. La convergence presque partout de $\bar M_n$ identifie la limite par uniformité d’intégrabilité locale et fermeture faible des dérivées. [`strip_log_limit`](../LSV/Calibration/V5/LogLimit.lean) vérifie ce passage pour toute suite de primitives ayant la convergence exponentielle presque partout, un contrôle pondéré uniforme et une minoration locale de la cible. La régularité concerne **le dénominateur normalisé**. Le facteur $c_V$ peut être discontinu.

**Comparaison à loi fixée.** Deux réalisations de la même loi avec le même départ et les mêmes deux bruits ont le même facteur par autonomie et unicité trajectorielle. Pour $P^i=e^{X^i}$, $C^i=P^i\sqrt{A^i}$, la différence de prix $D=P^1-P^2$ satisfait $dD=(C^1-C^2)dW$. Localiser sur $|X^i|<K$ et $Y$ dans un segment compact intérieur. Sur $[\delta,T]$,

$$
\lambda=x+\tfrac12\log a-\tfrac12\log\bar M,\qquad
\lambda_x=1+\frac{a_x}{2a}-\tfrac12\partial_x\log\bar M .
$$

Sur ce segment, (10) avec $z=y$ borne $|\ell|$ par une constante $c_L$. La densité d’occupation rend négligeables les changements de représentants. Étendre $g=|\lambda_x|+c_L/2$ par zéro hors de $[-K,K]$. Si $|D|\le\varepsilon$, alors $|X^1-X^2|\le e^K\varepsilon$. L’intégrale de $g$ sur l’intervalle de rayon $e^K\varepsilon$, tronquée à $1$, donne une fonction $H_\varepsilon$ qui contrôle la différence relative des volatilités. Pour les observables positives, conditionnement et troncature donnent $\mathbb E[A_t^i\psi(X_t^i)]=\int aq\psi\,dx$. Le contrôle du crochet se ramène donc, à une constante locale près, à

$$
\varepsilon^{-1}\int_\delta^T\!\int H_\varepsilon^2
\le (2e^K)^r\,\varepsilon^{r-1}\int_\delta^T\!\int |g|^r\longrightarrow0 .
$$

`oscillation_limit` établit ce passage par Jensen et Tonelli. Appliquer Itô à une régularisation de la valeur absolue de $D$ arrêté, dont la dérivée seconde est concentrée sur cette bande. Envoyer d’abord $\varepsilon$ vers zéro puis $\delta$ vers zéro donne l’égalité des prix arrêtés par continuité et départ commun. L’exhaustion enlève les arrêts.

**Désintégration.** Récupérer $W^\perp$ par orthogonalisation des bruits de la loi faible. Désintégrer la loi jointe des trajectoires et des entrées sachant le départ et les deux bruits. Deux tirages conditionnellement indépendants du noyau préservent la propriété brownienne dans la filtration commune grâce à la compatibilité des passés. La comparaison précédente les rend égaux. Le noyau conditionnel est donc presque partout une masse de Dirac. Son point de support fournit l’application borélienne, adaptée après complétion. Le transfert des identités intégrales donne la solution forte sur chaque base prescrite. [Rotation](../LSV/Calibration/V5/Rotation.lean) utilise le crochet de la martingale résiduelle pour normaliser le bruit sous la seule condition ponctuelle $|\rho|<1$. [Diagonal](../LSV/Calibration/V5/Diagonal.lean) compare les prix par la fonction maximale des dérivées spatiales. [SolutionMap.realizes](../LSV/Calibration/V5/StrongSolution.lean) transfère la loi avec la calibration physique. Le calcul de convolution ci-dessus est disponible indépendamment.

## Exemples et limites

**Remarque 1.** Sur $I=(0,\infty)$, prendre $V=y$, $\eta=\sigma y$, $b=\kappa(\bar y-y)$ et $|\rho(t,x)|\le\rho_*<1$. Pour $m>2$, choisir $U=R=1+y^m+y^{-m}$, $\beta_*=m/2$ et $1<h<m/2$. L’identité

$$
\mathcal A y^s=s\kappa\bar y\, y^{s-1}
+\big(s(s-1)\sigma^2/2-s\kappa\big)y^s
$$

donne pour $s=-m$ un terme dominant négatif au voisinage de zéro. L’échelle est constante, $\ell=0$, $k=3\sigma\rho/2$, $|d|\le C(1+y^{-1})$. La borne $(y/z)^\beta\le(y^{2\beta}+z^{-2\beta})/2$ et $2\beta<m$ donnent les puissances. Le seuil vaut $2m/(m+2)$. Une corrélation déterministe en temps donne l’autonomie et l’unicité du facteur. Pour une corrélation dépendant du prix, le résultat faible subsiste. [Multiplicative.existence](../LSV/Calibration/V5/MultiplicativeTheorem.lean) reprend les bornes polynomiales et la comparaison du facteur de la [preuve antérieure](../LSV/Autonomous/Application.lean) pour appliquer la V5 sous (H).

**Remarque 2.** Sur le même intervalle, prendre $a=1+\min(|x|,1)$, $b=2/y$, $\eta=1$ et

$$
D_0=1+\log(1+y^2),\quad U=D_0+\log(1+1/y),\quad R=U+y^{-2},
\qquad \rho=1-D_0^{-1/2},
$$

$$
V=e^{-x^2}(1+\mathbf 1_{\{x>0\}})(2+\tfrac12\sin x\sin y).
$$

[Logarithmic](../LSV/Calibration/V5/Logarithmic.lean) vérifie $1\le a\le2$, la constante de Lipschitz $1$, les deux dérivées de $U$, $\mathcal AU+R\le8U$, l’intégrabilité de $e^{-U}$, (7), la croissance d’ordre $3/2$ et la partie pondérée de (10) sous les bornes sur $\ell,k$. Il établit aussi $\sup |\rho|=1$ sous forme d’approximation par le bas et l’absence d’ancrage uniforme en prix.

[Example](../LSV/Calibration/V5/Example.lean) construit les données du modèle, la cible et le potentiel de la V5. Il prouve la compacité des sous-niveaux, (6) avec $\alpha=2$ et la condition (9) pour la moyenne géométrique effective et toute marginale de prix. [ExampleBounds](../LSV/Calibration/V5/ExampleBounds.lean) dérive ensuite la moyenne après simplification du facteur discontinu et construit les directions et les bornes (7) et (10) avec $h=3/2$, $\beta_*=2$. Ainsi toutes les conditions sur les coefficients de cet exemple sont instanciées dans Lean.

Dans cet exemple, $U$ diverge aux deux bords et $e^{-U}\le e^{-1}/(1+y^2)$. À zéro, $R$ et les dérivées sont au plus d’ordre $y^{-2}$, absorbé par $e^{2U}$. Pour $\alpha<2$, $R e^{-\alpha U}$ diverge à ce bord. Le multiplicateur discontinu disparaît de $\bar V$. Le facteur oscillant est compris entre $3/2$ et $5/2$, ses dérivées premières sont bornées par $1/2$, donc $c_V$ est borné et $|\ell|\le2/3$. De $\rho'=y/((1+y^2)D_0^{3/2})$ et $k=\rho'+(\rho/2)\partial_y\log\bar V$ résulte $|k|\le2$. On a $\omega^{-\beta}=D_0^{\beta/2}\le R$ pour $1<\beta<2$. Ainsi $\beta_*=2$ convient. Les coefficients du facteur sont localement lipschitziens à l’intérieur.

Avec $X_0=0$ et $Y_0$ de densité $y^{-2}\mathbf 1_{\{y\ge1\}}$, le moment de $U$ est fini par intégrabilité de $(1+\log y)y^{-2}$ à l’infini et le second moment est infini. [ExampleInitial](../LSV/Calibration/V5/ExampleInitial.lean) construit cette loi jointe, vérifie la condition initiale (5) et démontre la divergence du second moment. La dérivée seconde distributionnelle de $a$ est $2\delta_0-\delta_{-1}-\delta_1$. [Logarithmic.strong](../LSV/Calibration/V5/ExampleStrong.lean) démontre l’existence faible et forte avec (14) pour $1<r<4/3$. La [comparaison sur des compacts](../LSV/Calibration/V5/OpenComparison.lean) s’applique malgré la singularité en zéro.

**Deux obstructions.** Si $a=\eta=1$, $b=\rho=0$, $I=\mathbb R$, $U=R=1+y^2$ et le départ est nul, $V=e^{x^4}$ donne $\bar V=1$. Son intégrale sous la cible gaussienne est pourtant infinie à toute date positive. Les seuls rapports ne garantissent donc pas (i). Avec $V=1$ et $\rho=1$, les bruits coïncident et $Y_t=X_t+t/2$. L’occupation est portée par une surface de mesure nulle, ce qui empêche (iii). [Obstructions](../LSV/Calibration/V5/Obstructions.lean) établit la divergence gaussienne et la singularité de toute mesure non nulle portée par ce graphe.

## Applications du texte anglais

Cette section couvre le §2.5 de *Exact Calibration of Local Stochastic Volatility Models*. Le [guide CIR](CALIBRATION_CIR.md) traite séparément le cas où le facteur peut atteindre zéro.

Le théorème 1 et le corollaire 1 du texte anglais général reposent sur les mêmes conditions (H), (L) et (C). Les applications du §2.5 utilisent les mêmes types de solutions.

### Prix des calls (E2)

[Solution.call_integrable](../LSV/Calibration/V5/CallPrices.lean) donne l’intégrabilité du paiement pour chaque prix d’exercice positif. [Solution.call_price](../LSV/Calibration/V5/CallPrices.lean) identifie l’espérance sous la loi des trajectoires à l’intégrale de $(e^x-K)_+$ sous $Q_t$. [Solution.same_calls](../LSV/Calibration/V5/CallPrices.lean) compare deux modèles sur des intervalles de facteur éventuellement différents, avec des lois initiales jointes pouvant différer. Il suffit que la loi initiale du log-prix, la cible et l’horizon coïncident. L’égalité vaut à chaque date, y compris à l’origine.

Le [client commun aux deux articles](../verification/CIRAxioms.lean) prouve aussi cette égalité entre une solution V5 et une solution CIR sur la demi-droite fermée. Il permet donc de comparer les prix des calls lorsque le second facteur peut atteindre zéro.

### SABR lognormal (§2.5.2)

[SABR.existence](../LSV/Calibration/V5/SABRTheorem.lean) donne l’existence faible, la calibration exacte et la réalisation forte de la même loi pour $\sigma>0$ et toute corrélation constante $|\rho|<1$. Le [facteur](../LSV/Calibration/V5/SABR.lean) est la volatilité positive, avec dérive nulle, diffusion $\sigma y$ et variance $V=y^2$. Pour $m>4$, on demande $\mathbb E(e^{X_0}+Y_0^m+Y_0^{-m})<\infty$ et $Y_0>0$ presque sûrement. Les [coefficients d’entropie](../LSV/Calibration/V5/SABRDirections.lean) valent $-\sigma$ et $2\rho\sigma$. Les [bornes de puissance](../LSV/Calibration/V5/SABRBounds.lean) donnent $\beta^*=m/4$, donc $1<r<2m/(m+4)$ dans (14). La [comparaison locale](../LSV/Calibration/V5/ModelComparison.lean) s’applique aux facteurs homogènes de classe $C^1$ sur leur intervalle ouvert. Le prix calibré est une vraie martingale, y compris pour $\rho>0$.

### Heston, 3/2 et 4/2 (§2.5.1)

[CIRLoading.Orders.existence](../LSV/Calibration/V5/CIRLoadingTheorem.lean) donne l’existence faible, la calibration et la réalisation forte de la loi sélectionnée sous (H). Le [facteur CIR](../LSV/Calibration/V5/CIRLoading.lean) reste dans $(0,\infty)$. La variance est $(g_1\sqrt y+g_2/\sqrt y)^2$ avec des coefficients non négatifs de somme positive. Prendre $g_2=0$ donne Heston à un facteur d’échelle près, $g_1=0$ donne la variance réciproque et $g_1g_2>0$ donne le modèle mixte. La corrélation constante vérifie $|\rho|<1$.

Pour $\nu=2\kappa\theta/\sigma^2$, les [ordres](../LSV/Calibration/V5/CIRLoadingOrders.lean) satisfont $0<p<\nu-1$ et $m>(1+p)/p$. On demande $Y_0>0$ presque sûrement et $\mathbb E[e^{X_0}+Y_0^m+Y_0^{-p}]<\infty$. Le [potentiel](../LSV/Calibration/V5/CIRLoadingPotential.lean) fournit une puissance inverse supplémentaire. La [majoration des rapports](../LSV/Calibration/V5/CIRLoadingRatio.lean) dans les deux sens donne $\beta^*=(1/m+1/(1+p))^{-1}$ et la plage $1<r<2\beta^*/(1+\beta^*)$. [CIRLoading.deterministic](../LSV/Calibration/V5/CIRLoadingTheorem.lean) choisit les ordres pour tout $\nu>1$ si $Y_0$ est une constante strictement positive et $\mathbb E e^{X_0}<\infty$.

[ReciprocalCIR](../LSV/Calibration/V5/ReciprocalCIR.lean) établit le minimum de la variance mixte, les dérivées du changement de variable réciproque, les identités de dérive et de diffusion et la correspondance des paramètres.

Pour $g_1=0$, [CIRLoading.Orders.reciprocal_existence](../LSV/Calibration/V5/ThreeHalvesTheorem.lean) réalise la loi choisie sur un couple indépendant prescrit $(\widehat B,B')$. La [réflexion](../LSV/Calibration/V5/ReciprocalSign.lean) porte à la fois sur le brownien et les approximations de l’intégrale. Le prix a pour bruit $-\rho\,d\widehat B+\sqrt{1-\rho^2}\,dB'$. La carte borélienne conserve $Y$ et la transformation $D=g_2^2/Y$ est adaptée et presque sûrement continue.

$$
dD_t=\left(\kappa D_t-\frac{\kappa\theta-\sigma^2}{g_2^2}D_t^2\right)dt
+\frac{\sigma}{g_2}D_t^{3/2}\,d\widehat B_t.
$$

La [preuve par sommes stochastiques](../LSV/Calibration/V5/ReciprocalLimit.lean) contrôle les restes de l’identité réciproque. On [retire les arrêts](../LSV/Calibration/V5/ReciprocalIto.lean) pour établir [l’EDS à toutes les dates simultanément](../LSV/Calibration/V5/ThreeHalves.lean), sans hypothèse de troisième moment. Le [dénominateur physique](../LSV/Calibration/V5/ThreeHalvesDrivers.lean) coïncide avec l’espérance de $D_t$ conditionnelle à $X_t$ à presque toute date. Les estimations globales de Sobolev portent sur la coordonnée CIR.

Le [transport de la densité](../LSV/Calibration/V5/ThreeHalvesDensity.lean) donne, en coordonnée réciproque, pour $v>0$,

$$
p_{X,D}(t,x,v)=\frac{g_2^2}{v^2}\,p_{X,Y}(t,x,g_2^2/v).
$$

La formule vaut pour la loi canonique et pour toute réalisation de cette loi. Sur chaque bande $0<a\le v\le b$, sans restriction sur le prix, [Change.LocalSobolev](../LSV/Calibration/V5/ReciprocalRegularity.lean) fournit des prolongements de la racine dans $L^r_t W^{1,r}$ et de la densité dans $L^r_t W^{1,1}$ après chaque date $\delta>0$. Le [jacobien](../LSV/Calibration/V5/ReciprocalMeasure.lean) intervient dans le transport de la mesure. La dérivée verticale utilise le signe négatif de la dérivée de l’inversion. On le retrouve dans les [tests faibles](../LSV/Calibration/V5/ReciprocalWeak.lean). La [borne des normes](../LSV/Calibration/V5/ReciprocalNorm.lean) dépend de la bande.

#### Partir des paramètres du modèle 3/2

[Inputs3.deterministic](../LSV/Calibration/V5/ThreeHalvesTable.lean) prend directement la dérive $a_3D-b_3D^2$, la diffusion $\sigma_3D^{3/2}$ et la corrélation de rendement $\rho_3$. Pour $a_3,\sigma_3>0$, $b_3>-\sigma_3^2/2$ et $|\rho_3|<1$, toute variance initiale déterministe strictement positive convient. Le prix initial peut être aléatoire et intégrable. Pour une loi initiale jointe aléatoire de $(X_0,D_0)$, [Orders.from_reciprocal](../LSV/Calibration/V5/ThreeHalvesPrice.lean) demande $\mathbb E[e^{X_0}+D_0^{-m}+D_0^p]<\infty$ avec les ordres ci-dessus. La transformation de la loi initiale est inversée par la même application. Le théorème `start3` restitue cette loi exactement.

Les deux conventions réalisent une même loi. Avec [StrongPrice3](../LSV/Calibration/V5/ThreeHalvesPrice.lean), on prescrit $(W,\widehat W^\perp)$ et le [bruit du facteur](../LSV/Calibration/V5/ThreeHalvesPair.lean) est $\widehat B=\rho_3 W+\sqrt{1-\rho_3^2}\widehat W^\perp$. La corrélation du CIR auxiliaire vaut $\rho=-\rho_3$. La [combinaison des intégrales](../LSV/Calibration/V5/ThreeHalvesNoise.lean) est justifiée par leurs crochets et l’unicité de l’intégrale stochastique. Avec [Strong3](../LSV/Calibration/V5/ThreeHalvesTheorem.lean), on prescrit directement le bruit de la variance et son complément.

### Bergomi à un facteur (§2.5.3)

[Bergomi.existence](../LSV/Calibration/V5/BergomiTheorem.lean) donne, sous (H), une loi calibrée faible et sa réalisation forte lorsque $dY_t=-\kappa Y_t\,dt+dB_t$, $Y_0=0$, $\kappa,\gamma>0$, $|\rho|<1$ et $\mathbb E e^{X_0}<\infty$. Pour toute courbe borélienne finie strictement positive $\xi_0$ sur $[0,T]$, [scale_eq et normalized](../LSV/Calibration/V5/Bergomi.lean) calculent l’échelle $\xi_0(t)e^{-\gamma^2 v(t)/2}$ et la variance normalisée $e^{\gamma y}$. La condition (9) se vérifie séparément à chaque date. [unleveraged](../LSV/Calibration/V5/Bergomi.lean) montre que l’intégrabilité temporelle de la variance d’entrée le long de toute trajectoire continue du facteur équivaut à celle de $\xi_0$.

Pour tout $\lambda>2\gamma$, le [potentiel à deux exponentielles](../LSV/Calibration/V5/BergomiPotential.lean) fournit $U=R=1+e^{\lambda y}+e^{-\lambda y}$. Les [coefficients d’entropie](../LSV/Calibration/V5/BergomiDirections.lean) valent $-\kappa y$ et $\rho\gamma/2$. La [borne sur les rapports](../LSV/Calibration/V5/BergomiBounds.lean) donne $\beta^*=\lambda/(2\gamma)$. L’énoncé concerne le noyau exponentiel markovien. [Bergomi.gaussian](../LSV/Calibration/V5/BergomiGaussian.lean) donne, à toute date, la loi gaussienne centrée de variance $v(t)=(1-e^{-2\kappa t})/(2\kappa)$ du facteur issu de zéro.

Pour $0\le s\le t\le T$, [Bergomi.forward_curve](../LSV/Calibration/V5/BergomiForward.lean) donne, sous la loi des trajectoires et pour la filtration naturelle complétée,

$$
\mathbb E[V(t,Y_t)\mid\mathcal F_s]
=\xi_0(t)\exp\left(\gamma e^{-\kappa(t-s)}Y_s
-\tfrac12\gamma^2 e^{-2\kappa(t-s)}v(s)\right).
$$

La preuve utilise [l’équation rétrograde](../LSV/Calibration/V5/BergomiKernel.lean). Pour tout réel $a$, on pose $k(s)=ae^{\kappa s}$. On ajoute au potentiel actualisé un [multiple arbitraire](../LSV/Calibration/V5/BergomiPerturb.lean) de $\exp(k(s)y-k(s)^2/(4\kappa))$ et une constante qui assure la positivité. Une [troncature concave](../LSV/Calibration/V5/BergomiBarrier.lean) permet de [tester l’inégalité sur les événements du passé](../LSV/Calibration/V5/BergomiSuper.lean). Les deux signes donnent [l’égalité de martingale](../LSV/Calibration/V5/BergomiMode.lean). Les moments exponentiels ainsi déterminés identifient la loi par unicité.

[Bergomi.input_mean](../LSV/Calibration/V5/BergomiGaussian.lean) donne $\mathbb E[V(t,Y_t)]=\xi_0(t)$ pour chaque date. Pour le prix calibré, [Solution.expected_variance](../LSV/Calibration/V5/MeanVariance.lean) établit $\mathbb E[A_t]=\int a(t,x)\,Q_t(dx)$ pour presque toute date. Cette dernière identité vaut pour tout modèle calibré de la V5.

### Jacobi sur un intervalle borné (§2.5.4)

[Jacobi.Orders.existence](../LSV/Calibration/V5/JacobiTheorem.lean) donne l’existence faible, la calibration et la réalisation forte sous (H), pour $0\le v_-<\theta<v_+$, $\kappa,\sigma>0$ et $|\rho_J|<1$. Le [modèle](../LSV/Calibration/V5/Jacobi.lean) prend $V=y$, $J=(y-v_-)(v_+-y)/D_J$, $D_J=(\sqrt{v_+}-\sqrt{v_-})^2$ et $\eta=\sigma\sqrt J$. L’identité $D_J(y-J)=(y-\sqrt{v_-v_+})^2$ assure $J\le y$. La corrélation effective $\rho_J\sqrt{J/y}$ intervient dans les [deux composantes du bruit](../LSV/Calibration/V5/JacobiDirections.lean) et dans la comparaison locale.

[Jacobi.Orders.both_drivers](../LSV/Calibration/V5/JacobiDrivers.lean) réalise la même loi choisie pour les deux conventions. Dans la première, le premier brownien pilote le prix. Dans la seconde, on prescrit les browniens indépendants $(B,B')$ du modèle d’origine. Seul $B$ pilote le facteur. Les coefficients du prix sont exactement $e^x\sqrt{a/M}$ multiplié par $\rho_J\sqrt J$ et $\sqrt{y-\rho_J^2 J}$, comme l’établit Jacobi.original. La [rotation stochastique](../LSV/Calibration/V5/FactorRotation.lean) fournit les équations du logarithme et du prix. La [comparaison](../LSV/Calibration/V5/FactorDiagonal.lean) et le [transfert aux entrées prescrites](../LSV/Calibration/V5/FactorRealization.lean) préservent la calibration et la propriété de vraie martingale.

Pour $\delta_-=y-v_-$, $\delta_+=v_+-y$ et $\chi=(v_+-v_-)/D_J$, les [deux indices](../LSV/Calibration/V5/JacobiOrders.lean) vérifient $\nu_i=2\kappa\delta_i(\theta)/(\sigma^2\chi)>1$. Choisir $0<p_i<\nu_i-1$ et $0<c_i<\sigma^2\chi p_i(\nu_i-1-p_i)/2$. On suppose $Y_0$ intérieur presque sûrement et $\mathbb E[e^{X_0}+U(Y_0)]<\infty$ avec $U=1+\sum_i\delta_i^{-p_i}$. Le [générateur](../LSV/Calibration/V5/JacobiGenerator.lean) contrôle $R=U+\sum_i c_i\delta_i^{-1-p_i}$. Les [fractions simples](../LSV/Calibration/V5/JacobiInverse.lean) donnent $\beta^*=\min_i(1+p_i)$ et la plage usuelle de (14). Les trajectoires restent dans l’intervalle ouvert. [Jacobi.deterministic](../LSV/Calibration/V5/JacobiTheorem.lean) choisit les ordres pour toute valeur initiale intérieure fixée.

### Espérance conditionnelle à date fixée (§2.5.5)

[Solution.moment](../LSV/Calibration/V5/DiscountedMoment.lean) donne, à toute date de $[0,T]$, l’intégrabilité de $U(t,Y_t)$ et la majoration $\mathbb E U(t,Y_t)\le e^{Ct}\mathbb E U(0,Y_0)$. On utilise des [tests à support compact](../LSV/Calibration/V5/DiscountedTest.lean) obtenus par troncature concave du potentiel actualisé. Leur dérive est non positive et le passage à la limite utilise le lemme de Fatou.

[Solution.fixedMean](../LSV/Calibration/V5/DateKernel.lean) est une seule fonction borélienne strictement positive de $(t,x)$. Elle est construite par désintégration du noyau des lois jointes. [fixedMean_conditional](../LSV/Calibration/V5/DateMean.lean) donne $M(t,X_t)=\mathbb E[V(t,X_t,Y_t)\mid X_t]$ à **chaque** date où la variable conditionnée est intégrable. [fixedMean_agrees](../LSV/Calibration/V5/DateMean.lean) donne l’égalité avec la version de l’équation pour $dt\,Q_t(dx)$ presque partout. À zéro, [initial_finite](../LSV/Calibration/V5/DateMean.lean) ramène l’hypothèse à la seule loi initiale. Il n’y a pas d’assertion d’égalité pour toutes les dates sur un même événement de probabilité un.

[ModelDates](../LSV/Calibration/V5/ModelDates.lean) vérifie cette intégrabilité sur tout $[0,T]$ pour Heston, SABR, Bergomi et Jacobi sous les hypothèses initiales de chaque modèle.

## Portée exacte de l’API d’existence

- `Target.prices` fixe la marginale à partir du départ. `Target.unique_prices` prouve l’unicité de cette courbe parmi les solutions de l’équation scalaire sur $[0,T]$. `select` construit la loi jointe avant le test (9). `weak_existence` demande (9) uniquement sur cette courbe pour identifier le moment physique. `strong_existence` ajoute l’autonomie et l’unicité trajectorielle du facteur pour la marginale initiale donnée.

Les interfaces spécialisées suivantes restent disponibles.

- `calibrated_weak_rescaling` conserve les données `Interval.Target`, `Interval.Bounds` et `Interval.Potential.Initial` de la classe 2.3 pour la variance de base. Une seule solution sélectionnée fonctionne pour tout `Scale` satisfaisant (9) sur sa cible. `Restored` fournit le dénominateur borélien positif, l’égalité ponctuelle du coefficient et l’identité conditionnelle sur chaque réalisation de cette loi.
- `strong_smooth` et `strong_of_score` ajoutent `Autonomous d` et `FactorUnique d μ` pour la marginale initiale considérée. La rotation des bruits accepte une corrélation arbitrairement proche des extrémités.
- `calibrated_strong_rescaling` ajoute `Interval.Autonomous` et `Interval.FactorUnique`. Le choix de l’application forte précède celui de l’échelle. `Scale.admissible_of_bounded` suffit pour une échelle bornée même si elle tend vers zéro.
- `relative_existence` part de la variance physique V5. La réduction construit elle-même le modèle normalisé et son ancrage. `Restored.physical` fournit directement la formule conditionnelle avec la variance initiale $V$. `AdditionalBounds` demande encore une corrélation uniformément séparée de $\pm1$, une minoration $U\ge1+c y^2$ et le contrôle exponentiel des dérivées et de $R$ pour tout exposant positif. `SecondDerivative` impose les deux dérivées spatiales faibles bornées de la cible. La condition (9) est fournie pour toute réalisation de la cible scalaire. Le cas borné se déduit de `Bounds.scaleIntegrable_of_bounded`. Aucune solution faible jointe n’est fournie en entrée.

La preuve directe de `weak_existence` utilise `Target.score_data` et ne passe pas par la réduction `relative_existence`.

## Vérification locale

~~~sh
lake build LSV.Calibration.V5
lake env lean verification/V5Axioms.lean
./scripts/verify.sh
~~~

L’audit visite les déclarations importées sous `LSV.Calibration.V5`, contrôle leurs axiomes transitifs et exécute des exemples d’utilisation. Le catalogue scientifique décrit uniquement les énoncés Lean associés aux identifiants.
