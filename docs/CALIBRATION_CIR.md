# Calibration LSV avec facteur CIR sans condition de Feller

Ce guide rapproche *Calibration LSV avec facteur CIR sans condition de Feller* et *Exact Calibration of Local Stochastic Volatility Models with a CIR Factor*. Les [preuves Lean](../LSV/Calibration/CIR) construisent une loi jointe du log-prix et de la variance. Le cas d’un facteur confiné dans un intervalle ouvert est traité dans le [guide V5](CALIBRATION_V5.md).

## Choisir un résultat d’existence

On suppose le prix initial intégrable, $Y_0\ge0$ et $\nu=2\kappa\theta/\sigma^2>0$. Les hypothèses de base (H) et (R) de la version anglaise autorisent une corrélation borélienne uniformément séparée de $\pm1$. Pour les résultats forts, on ajoute la régularité en prix (R′). Le tableau indique les conditions supplémentaires.

| Texte et résultat | Hypothèse supplémentaire | Conclusion et entrée Lean |
| --- | --- | --- |
| Anglais, th. 1(i) | $\mathbb E Y_0<\infty$ | [Existence faible, densité d’occupation et vraie martingale](../LSV/Calibration/CIR/FirstDensity.lean) |
| Français, th. 1 et anglais, th. 1(ii) | $\mathbb E Y_0^b<\infty$, $b>1+1/\min(1,\nu)$ | [Existence faible avec énergie pondérée](../LSV/Calibration/CIR/WeakEnergy.lean) |
| Deux textes, th. 2(i) et cor. 1 | Premier moment et condition (T), notamment si $\partial_t a$ ou $\partial_{xx}a$ est bornée | [Réalisation forte et comparaison](../LSV/Calibration/CIR/FixedExistence.lean) |
| Deux textes, th. 2(ii) | Premier moment et $\partial_x a$ uniformément $s$-höldérienne. Le seuil passe de $s>1/2$ à $s>1/(2+\nu)$, avec $s<1$ | [Gain issu de la marginale CIR](../LSV/Calibration/CIR/GainExistence.lean) |
| Français, th. 3 | Loi faible calibrée avec énergie pondérée et, sur chaque bande, (C) ou (8.5) | [Réalisation forte et comparaison à moyenne fixée](../LSV/Calibration/CIR/CurveWeightedCriteria.lean) |
| Français, th. 4 | Second moment et estimation uniforme (M) avec $p_*>2$ | [Construction par régularisation](../LSV/Calibration/CIR/TheoremFour.lean) et [variante du §10.6](../LSV/Calibration/CIR/TheoremDispersion.lean) |
| Anglais, th. 3 | $\mathbb E Y_0^b<\infty$, $b>\max(3,1+1/\nu)$ | [Réalisation forte pour tout indice positif](../LSV/Calibration/CIR/MassExistence.lean) |
| Anglais, cor. 2 | $\nu>1$, $\mathbb E Y_0^b<\infty$, $b>1$ et $1/b+1/\nu<1$ | [Critère direct de réalisation forte](../LSV/Calibration/CIR/DirectCriterion.lean) |

L’[unicité anglaise](../LSV/Calibration/CIR/PrescribedMean.lean) concerne les lois ayant le même champ de moyenne conditionnelle presque partout pour $q(t,x)\,dt\,dx$. Lorsque la corrélation dépend du prix, on prescrit le brownien du facteur et son complément orthogonal. Lorsque la corrélation dépend seulement du temps, on peut aussi prescrire le brownien du prix et son complément.

## Prix des calls européens

Pour toute échéance $t\in[0,T]$ et tout prix d’exercice $K\ge0$, [CIRClient.call_price](../verification/CIRAxioms.lean) vérifie que le paiement est intégrable et que

$$
\mathbb E[(e^{X_t}-K)_+]=\int_{\mathbb R}(e^x-K)_+\,Q_t(dx).
$$

Le théorème 1(i) anglais suffit, même si le facteur commence en zéro. [CIRClient.same_calls](../verification/CIRAxioms.lean) compare ce prix à celui de toute [solution V5](CALIBRATION_V5.md) de même horizon, même variance locale cible et même loi initiale du log-prix. Les facteurs et les lois initiales jointes peuvent différer. La preuve utilise l’unicité de la marginale scalaire. Elle ne requiert aucune égalité des moyennes conditionnelles des deux modèles.

## Utilisation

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
#check Potential.choose_exponents
#check weighted_potential
#check plain_potential
#check Slice.root
#check Slice.optimality
#check Stage.corrected_unique
#check Stage.maximum
#check Stage.moving_optimizer
#check Stage.generator_eq
#check Stage.optimized_energy
#check finite_rank_global
#check Score.moments
#check Center.identities
#check Score.weighted_source
#check Stage.regularity
#check Stage.psi_hessian
#check Curve.root_energy
#check Weighted.barrier
#check Plain.Scales.barrier
#check Scheme.energy_identity
#check Score.weighted_price
#check Score.plain_price
#check Score.TimeScore.flux_derivative
#check Score.TimeScore.price
#check Stage.vertical_parts
#check Stage.weighted_production
#check Stage.plain_production
#check Stage.absorb_cross
#check Stage.time_score_cost
#check Stage.fractional_moment
#check Stage.plain_young
#check Stage.weighted_budget
#check Stage.absorb_source
#check Scheme.initial_discount
#check weighted_uniform
#check Market.Spatial
#check Stage.mixed_integral
#check Stage.spatial_reaction
#check Score.TimeScore.reaction
#check Stage.signed_budget
#check Stage.temporal_budget
#check plain_uniform
#check Stage.joint_integral
#check Sequence.weighted_exists
#check Sequence.plain_exists
#check Sequence.first_tail
#check Sequence.narrow_limit
#check Sequence.strip_budget
#check Sequence.lowMass_strip
#check Slice.recovery
#check Stage.root_translation
#check Sequence.strip_translation
#check Sequence.price_shift_small
#check Sequence.slice_law
#check Sequence.price_gap_small
#check Stage.factor_distance
#check Sequence.factor_gap_small
#check Sequence.gap_small
#check Sequence.smoothing_bound
#check Sequence.compactness
#check Sequence.limit_exists
#check Sequence.Limit.weighted_density
#check Sequence.Limit.mean_subsequence
#check Sequence.Limit.tilted_limit
#check Sequence.Limit.generator_fluxes
#check Sequence.Limit.effective_fluxes
#check Sequence.Limit.balance
#check Sequence.Limit.superposition
#check Sequence.Limit.PathLaw.nonnegative
#check Sequence.Limit.PathLaw.positive_ae
#check Sequence.Limit.PathLaw.sde
#check Sequence.Limit.process_moment
#check Sequence.Limit.WeakSolution
#check weak_weighted
#check weak_plain
#check Probe.smooth
#check Sequence.Limit.root_energy
#check weak_existence
#check weak_time_score
#check factor_unique
#check Sequence.Limit.WeakSDE.price_first
#check Sequence.Limit.WeakSDE.factor_first
#check Sequence.Limit.WeakSolution.realization
#check Sequence.Limit.Approximation.strip_charge
#check Sequence.Limit.comparison
#check Sequence.Limit.approximation_strong
#check Sequence.Limit.Energy.lines
#check Sequence.Limit.Energy.profiles
#check Sequence.Limit.Fibre.loss_bounds
#check Sequence.Limit.Energy.loss_limit
#check Sequence.Limit.Energy.control
#check Sequence.Limit.Energy.slope_decay
#check Sequence.Limit.WeakSolution.strong_plain
#check strong_time_score
#check Sequence.Limit.MassCompensation
#check Sequence.Limit.WeakSolution.strong_compensated
#check Sequence.Limit.ConditionalDecay
#check Sequence.Limit.WeakSolution.strong_weighted
#check Reference.Curve.comparison
#check Reference.Curve.MassCompensation
#check Reference.Curve.ConditionalDecay
#check Reference.Curve.theorem_three
#check Sequence.Limit.BoundaryProfile.compensation
#check Fisher.powers
#check Fisher.Regular.budget
#check Fisher.uniform
#check Fisher.time_score
#check Fisher.spatial_score
#check strong_second
#check Fisher.temporal_score
#check Fisher.lemma_three
#check Fisher.stationary
#check strong_regular
#check Stage.massR_cost
#check Stage.truncation_estimates
#check Stage.motion_cost
#check Flux.lemma_four
#check Flux.Criterion
#check flux_uniform
#check strong_flux
#check Morrey.local_modulus
#check Morrey.representative
#check Morrey.bands
#check Morrey.pair_bounds
#check DensityWindow.estimate_fifteen
#check InteriorLp.estimate_sixteen
#check InteriorLp.rectangles
#check InteriorLp.interior_all
#check InteriorLp.interior_ge_two
#check InteriorLp.Dual.approximate
#check InteriorLp.Dual.bounded_profile
#check InteriorLp.Dual.local_power
#check Morrey.estimate_six_six
#check Morrey.uniform_translations
#check Morrey.approximation
#check Morrey.criterion
#check strong_holder
#check Wave.Frequency.equation
#check Wave.Frequency.action_lower
#check Wave.proposition_two
#check Wave.proposition_three
#check Wave.Controlled
#check Wave.priceTerm
#check Coupling.proposition_four
#check Coupling.Obstruction
#check Coupling.uniform_cost
#check Coupling.no_evolution
#check Dynamic.tuning
#check Dynamic.Tuning.regular_budget
#check Dynamic.dispersion
#check Dynamic.Tuning.pairing
#check Dynamic.Tuning.uniform_of_estimates
#check Chain.weak_slopes
#check Chain.flux_limit
#check Chain.Equations.chain
#check Chain.lemma_six
#check LogApprox.lemma_seven
#check LogApprox.dynamic_split
#check LogApprox.uniform
#check LogApprox.lemma_five
#check Quadratic.Construction.lemma_four
#check LogApprox.sparse_uniform
#check LogApprox.uniform_split
#check Sequence.Limit.signed_extraction
#check Sequence.signed_balance
#check Sequence.Limit.signed_energy
#check Sequence.Limit.WeakSolution.factor_transition
#check Transition.second
#check Sequence.Limit.WeakSolution.cylinder_second
#check Market.initial_inequality
#check Quadratic.uniform
#check Quadratic.Construction.estimate_two
#check Quadratic.Construction.section_derivative
#check Quadratic.Construction.log_parts
#check Quadratic.Construction.separate
#check Quadratic.Construction.uniform_regular
#check SmoothCut.identity
#check Quadratic.Construction.estimate_three
#check Quadratic.Construction.log_ratio
#check Quadratic.Construction.estimate_four
#check Quadratic.Construction.H_square
#check Quadratic.Construction.telescope
#check Quadratic.Construction.estimate_ten
#check Quadratic.Construction.boundary_budget
#check Bin.partition
#check Quadratic.Construction.double_telescope
#check Quadratic.Construction.estimate_eleven
#check Quadratic.Construction.flow_six
#check Quadratic.Construction.reaction_six
#check Quadratic.Construction.estimate_twelve
#check Quadratic.Construction.estimate_thirteen
#check Quadratic.Construction.uniform_estimates
#check Quadratic.Construction.terms
#check Quadratic.Construction.data
#check Quadratic.Construction.estimate_eight
#check Quadratic.Construction.chain_budget
#check Tensor.temporal
#check Quadratic.Construction.balance_five
#check Quadratic.Construction.equations
#check Quadratic.Construction.chain_seven
#check Quadratic.Construction.localized_action
#check Quadratic.Construction.adjacent_balance
#check Quadratic.Construction.global_balance
#check Quadratic.Construction.transferred
#check Quadratic.Construction.uniform_signed
#check Quadratic.Construction.uniform_energy
#check Quadratic.Construction.conditional_energy
#check Quadratic.Construction.smooth_equation
#check Quadratic.Construction.smooth_budget
#check Quadratic.Construction.loss_small
#check Quadratic.Construction.uniform_resolutions
#check Quadratic.Construction.energy_under_M
#check Regularization.second
#check Regularization.select
#check Regularization.Family.strips
#check Regularization.Family.extract
#check Regularization.Family.Narrow.projected
#check Regularization.Family.gap_small
#check Regularization.Family.Narrow.joint
#check Regularization.Family.Narrow.Joint.generator_fluxes
#check Regularization.Family.Narrow.Joint.equation
#check Regularization.Family.Narrow.Joint.price_subsequence
#check Regularization.Family.Narrow.Joint.root_energy
#check Regularization.Family.Narrow.Joint.strip_energy
#check Reference.Curve.weak_solution
#check Reference.Curve.WeakSolution.strong_plain
#check Regularization.Family.realize
#check Regularization.theorem_four
#check Quadratic.Construction.dispersion_control
#check Quadratic.Construction.dispersion_burden
#check Quadratic.Construction.dispersion_twelve
#check Quadratic.Construction.dispersion_energy
#check Regularization.theorem_four_dispersion
#check Reference.Curve.SharedBudget.compare
#check Reference.Curve.SolutionMap.joint_law
#check Reference.Curve.lemma_six
#check Reference.Curve.proposition_four
#check Extension.theorem_two_i
#check Extension.corollary_one
#check Transition.marginal_unique
#check Transition.first_exact
#check Sequence.Limit.WeakSolution.exact_first
#check Quadratic.uniform_linear
#check Regularization.select_linear
#check Regularization.Family.strong
#check Quadratic.Construction.estimate_eighty_two
#check Quadratic.Construction.estimate_eighty_three
#check Quadratic.Construction.signed_square
#check Extension.corollary_two
#check Loading.factor_transition
#check Loading.conditional
#check Loading.initial_iff
#check Loading.first_bound
#check Loading.sharp
#check Loading.uniform
#check Loading.expected_energy
#check Morrey.lemma_three
#check Morrey.lemma_three_all
#check Regularization.Family.smooth_flux
#check Quadratic.Construction.estimate_seventeen
#check Gain.choose
#check Gain.eventually_admissible
#check Quadratic.Construction.estimate_forty_seven
#check Quadratic.Construction.estimate_forty_eight
#check Quadratic.Construction.estimate_forty_nine
#check Regularization.Family.proposition_three
#check Extension.theorem_two_ii
#check Wave.proposition_six
#check Truncated.orders
#check Truncated.estimate_fifty_seven
#check Quadratic.Construction.estimate_fifty_eight
#check Quadratic.Construction.estimate_fifty_nine
#check Quadratic.Construction.estimate_sixty
#check Quadratic.Construction.correction_limit
#check Truncated.compare_layers
#check Truncated.Orders.crossing_mass
#check Quadratic.Construction.estimate_sixty_two
#check Quadratic.Construction.estimate_sixty_three
#check Quadratic.Construction.estimate_sixty_four
#check Quadratic.Construction.estimate_sixty_five
#check Quadratic.Construction.estimate_sixty_seven
#check Quadratic.Construction.local_limit
#check Quadratic.Construction.absolute_step
#check Quadratic.Construction.estimate_sixty_nine
#check Quadratic.Construction.estimate_seventy
#check Quadratic.Construction.estimate_seventy_one
#check Quadratic.Construction.edgeWeight_budget
#check Quadratic.Construction.estimate_seventy_two
#check Quadratic.Construction.estimate_seventy_six_time
#check Quadratic.Construction.partial_bound
#check Quadratic.Construction.transported_initial
#check Quadratic.Construction.variation_bound
#check Quadratic.Construction.estimate_seventy_three
#check Quadratic.Construction.estimate_seventy_six_flux
#check Quadratic.Construction.diffIncrement_good
#check Quadratic.Construction.diffIncrement_value
#check Quadratic.Construction.estimate_seventy_five
#check Quadratic.Construction.estimate_seventy_five_dx
#check Truncated.flux_loss
#check Quadratic.Construction.estimate_seventy_four
#check Chain.Many.combined
#check Chain.Many.Data.side_limit
#check Chain.Many.Bounds.ac
#check Chain.Many.Equations.chain
#check Chain.Many.Equations.balance
#check Quadratic.Construction.vector_equations
#check Quadratic.Construction.mass_balance
#check Truncated.Expr.law
#check Quadratic.Construction.expression_balance
#check Quadratic.Construction.estimate_sixty_eight
#check Quadratic.Construction.mass_resolutions
#check Quadratic.Construction.mass_transfer
#check Quadratic.Construction.localPair_charge
#check Quadratic.Construction.charge_sum
#check Quadratic.Construction.signed_truncated
#check Quadratic.Construction.signedCost_small
#check Regularization.Family.estimate_seventy_seven
#check Extension.theorem_three
#check FirstMoment.steps
#check FirstMoment.Step.estimate_thirty_seven
#check FirstMoment.extract
#check FirstMoment.Narrow.price
#check FirstMoment.Narrow.transition
#check FirstMoment.Narrow.projected_limit
#check FirstMoment.Step.estimate_thirty_nine
#check FirstMoment.Step.mean_tails
#check FirstMoment.approximate
#check Rigidity.Coupled.size_bias
#check Rigidity.Coupled.independent
#check Rigidity.Covariance.rigidity
#check Rigidity.Covariance.dirac
#check Rigidity.covariance_of_tests
#check Rigidity.point_mass
#check FirstMoment.Sample.sublevel
#check FirstMoment.Step.graph_ae
#check FirstMoment.young_limit
#check FirstMoment.Young.equation_thirty_eight
#check FirstMoment.Young.barycentre_eq
#check FirstMoment.Young.no_loss
#check FirstMoment.Young.admissible
#check FirstMoment.Young.mean_integrable
#check FirstMoment.Young.point_mass
#check FirstMoment.Young.calibrated
#check FirstMoment.Young.weighted
#check FirstMoment.Young.weak_R
#check FirstMoment.Young.weak_S
#check FirstMoment.Young.weak_product
#check FirstMoment.Young.weighted_covariance
#check FirstMoment.Young.criterion
#check FirstMoment.Step.equation_forty
#check FirstMoment.Projection.cross_bound
#check FirstMoment.Young.weak_mixed
#check FirstMoment.Young.tested_projection
#check FirstMoment.Young.equation_forty
#check FirstMoment.Young.difference
#check Compensation.Layer.energy
#check Compensation.Layer.identity
#check Compensation.local_compensation
#check Compensation.Window.cancellation
#check FirstMoment.Young.gap_section
#check FirstMoment.Young.equation
#check FirstMoment.Young.equation_forty_one
#check FirstMoment.Young.covariance_zero
#check FirstMoment.Young.concentration
#check FirstMoment.Young.calibration
#check FirstMoment.Young.full_forty_one
#check FirstMoment.Young.equation_forty_two
#check FirstMoment.Young.point_ae
#check FirstMoment.Young.in_measure
#check FirstMoment.Young.strong_mean
#check FirstMoment.Young.strong_observable
#check FirstMoment.Young.generator_limit
#check FirstMoment.Young.time_balance
#check FirstMoment.joint_existence
#check FirstMoment.Young.density_slices
#check FirstMoment.Young.density_mean
#check FirstMoment.Young.curve_balance
#check FirstMoment.Young.paths_of_ac
#check InteriorDensity.vertical
#check InteriorDensity.coercive
#check InteriorDensity.dissipation
#check InteriorDensity.estimate_ac
#check FirstMoment.Young.remove_weights
#check InteriorDensity.formula
#check InteriorDensity.Window.spatial
#check InteriorDensity.Window.operator
#check FirstMoment.Young.avg_rate
#check FirstMoment.Young.date_bary
#check FirstMoment.Young.days
#check FirstMoment.Young.absolute_continuity
#check FirstMoment.Young.paths
#check FirstMoment.theorem_one_i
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

## Potentiels de la section 4.1

[weighted_potential](../LSV/Calibration/CIR/WeightedGrowth.lean) donne, à partir de la seule hypothèse de moment du théorème 1 et du support du facteur, les exposants $\alpha,j$ et un potentiel intégrable. Pour $U=2+(1+y)^b-y^{1-\alpha}$, les [dérivées](../LSV/Calibration/CIR/Weighted.lean) et [l’estimation (4.2)](../LSV/Calibration/CIR/Lyapunov.lean) sont vérifiées pour tout $y>0$
$$
  L_Y U \le C-c(y^{-\alpha}+y^b),\qquad c>0.
$$
Le coefficient du terme singulier est $-\sigma^2(1-\alpha)(\nu-\alpha)/2$. Le choix $\alpha<\min(\nu,1)$ le rend strictement négatif. Le contrôle par $1+y^b$ vaut aussi au bord.

[plain_potential](../LSV/Calibration/CIR/Plain.lean) construit le potentiel de (4.3) pour toute loi initiale dont le facteur non négatif est intégrable. On choisit des [seuils séparés](../LSV/Calibration/CIR/Scales.lean) $R_{n+1}>2R_n$ et on intègre une [transition lisse](../LSV/Calibration/CIR/Ramp.lean) de zéro à un sur chaque intervalle $[R_n,2R_n]$. La [série](../LSV/Calibration/CIR/Series.lean) est localement finie. Le [coût initial](../LSV/Calibration/CIR/TailCost.lean) satisfait $\mu_0 U\le 2+\mathbb E Y_0$. Le potentiel est lisse et surlinéaire. Les [bornes de croissance](../LSV/Calibration/CIR/PlainGrowth.lean) et la séparation des intervalles donnent
$$
 1\le U'(y)\le 2+\frac{\log(1+y)}{\log 2},\qquad
 \sup_{y\ge0}|yU''(y)|<\infty,\qquad \sup_{y\ge0} L_Y U(y)<\infty .
$$
Ce choix dépend de la loi initiale et convient simultanément pour tout triplet de paramètres CIR strictement positifs.

## Normalisation et problème dual

La notation Lean $\tau$ correspond à $\lambda(t)$ et $F$ à $\zeta\cdot\phi-U$. Le [choix des exposants](../LSV/Calibration/CIR/Potential.lean) construit $\alpha$ et $j$ à partir de $b>1+1/\min(\nu,1)$, avec la stricte sous-linéarité requise en (5.2). Pour le poids $w_*=y/(1+y)$, on prend $U=2+(1+y)^b-y^{1-\alpha}$. Pour le poids unité, la normalisation accepte toute fonction continue sur le demi-axe fermé satisfaisant $U\ge1+y$.

[Slice.root](../LSV/Calibration/CIR/Partition.lean) donne l’unique solution admissible de (4.4)
$$
 \int_0^\infty w(y)y^{\nu-1}\exp\left(\frac{F(y)-\Psi}{\tau w(y)}\right)\,dy=1.
$$
Sous le poids $w_*$, [Threshold](../LSV/Calibration/CIR/Threshold.lean) minore l’intégrande au seuil $F(0)$ par $B/y$ sur $(0,1]$ avec $B>0$. Fatou puis la stricte décroissance imposent $\Psi>F(0)$. Le [facteur $L$](../LSV/Calibration/CIR/Gibbs.lean) rend la densité $u$ de masse un et satisfait $L=E_u w$. [Slice.optimality](../LSV/Calibration/CIR/Optimality.lean) prouve l’identité d’écart et le cas d’égalité pour toute concurrente non négative de masse un à gain net intégrable.

[Stage](../LSV/Calibration/CIR/Stage.lean) instancie ce résultat pour toute famille finie de tests lisses ambiants. La [domination locale](../LSV/Calibration/CIR/Variation.lean) fournit la [continuité](../LSV/Calibration/CIR/ContinuousPartition.lean) de $\Psi$, de $L$ et des moyennes à croissance au plus linéaire. Les [plans d’appui](../LSV/Calibration/CIR/Tangent.lean) intégrés donnent la monotonie des [moments](../LSV/Calibration/CIR/Moments.lean). Le résultat [Stage.maximum](../LSV/Calibration/CIR/Projection.lean) identifie l’unique maximiseur par $d=p\phi+\varepsilon\zeta$ et minore la perte duale par $\varepsilon\|\zeta-\zeta_*\|_2^2/2$. [Stage.moving_optimizer](../LSV/Calibration/CIR/Moving.lean) démontre sa continuité pour une température positive, un vecteur de moments continu et une réalisation continue de la loi de prix.

## Dérivées de la normalisation

[Stage.regularity](../LSV/Calibration/CIR/Curvature.lean) vérifie la continuité conjointe de l’entropie et des deux dérivées spatiales pour $\tau>0$. Le long d’une courbe de température dérivable, [la dérivée temporelle](../LSV/Calibration/CIR/Thermal.lean) à paramètre dual fixé est $-\tau' E_u[w\log(v/L)]$. Pour une direction duale $e$ et $D=e\cdot\phi$, la [première variation](../LSV/Calibration/CIR/Lines.lean) et la [hessienne](../LSV/Calibration/CIR/Hessian.lean) donnent
$$
 \partial_e\Psi=E_uD,\qquad
 \partial_e^2\Psi=E_u\!\left[\frac{(D-E_uD)^2}{\tau w}\right].
$$
Les [deux plans d’appui](../LSV/Calibration/CIR/Differential.lean) encadrent le taux d’accroissement et convergent vers la même valeur. Pour dériver une seconde fois, on utilise la [domination locale](../LSV/Calibration/CIR/Suppression.lean) de la densité non normalisée divisée par $(\tau w)^n$ pour tout entier $n$. Elle découle de la marge disponible entre $\Psi$ et un seuil admissible inférieur. Cette domination justifie la [dérivation des intégrales](../LSV/Calibration/CIR/Differentiation.lean) puis la [dérivation de la normalisation](../LSV/Calibration/CIR/NormalizedDerivative.lean).

## Évolution des moments et énergie

Le [marché](../LSV/Calibration/CIR/Model.lean) vérifie (H) et admet une corrélation borélienne uniformément séparée de $\pm1$. Les coefficients restreints à $y>0$ permettent de réutiliser la construction du prix de référence de la V5. La loi initiale reste portée par le demi-plan fermé.

[Stage.generator_eq](../LSV/Calibration/CIR/Action.lean) identifie le champ de moments à l’intégrale du générateur
$$
 \frac{ay}{2M}(\partial_{xx}-\partial_x)+L_Y+\rho\sigma y\sqrt{a/M}\,\partial_{xy}.
$$
La [moyenne pondérée par $y$](../LSV/Calibration/CIR/SizeBias.lean) vaut $\widehat E f=E_u(yf)/M$. La partie prix est donc bornée par $a$ fois la norme du test dérivé. Le terme mixte se contrôle grâce à
$$
 \sqrt{aM}\,|\widehat E f| \le a\|f\|_\infty+\|yf\|_\infty .
$$
Le support compact des tests et de leurs dérivées donne ainsi une [borne globale du générateur](../LSV/Calibration/CIR/Uniform.lean) indépendante de la température et du vecteur dual. Elle dépend du test.

[finite_rank_global](../LSV/Calibration/CIR/Global.lean) résout directement l’équation intégrale des moments corrigés sur $[0,T]$. Le même couplage scalaire convient pour toutes les familles finies de tests, y compris les tests qui traversent le bord. La température est $t^m$ avec $m$ entier strictement positif. Les puissances $m\ge2$ utilisées dans le texte sont donc admises.

[Stage.optimized_energy](../LSV/Calibration/CIR/Energy.lean) établit (4.5). Dans le code, `potential` est la demi-espérance conditionnelle de $U$ et `cost` son espérance totale après multiplication par deux. Avec $\tau\le S$, la constante dans la minoration ne dépend que de $S$ et $\nu$
$$
 H_n=\tau E+\int pU+\tfrac{\varepsilon}{2}|\zeta|^2
 \ge \tfrac12\int pU + \tfrac{\varepsilon}{2}|\zeta|^2
     -S\int_0^\infty y^{\nu-1}e^{-y/(2S)}\,dy .
$$
La [borne d’entrée](../LSV/Calibration/CIR/Entry.lean) donne $\limsup_{t\downarrow0}H_n(t)\le\mu_0 U$ dès que $\mu_0 U$ est finie. Le [contrôle local](../LSV/Calibration/CIR/Trial.lean) choisit un intervalle strictement positif à droite du facteur initial, même lorsque celui-ci vaut zéro. Une moitié de la pénalisation absorbe la variation des moments.

## Bilan d’énergie à rang fini

[Scheme.energy_identity](../LSV/Calibration/CIR/EnergyIdentity.lean) donne l’identité (4.6) sur chaque bande $[s,t]\subset(0,T]$. Pour $p_r(dx,dy)=Q_r(dx)u(r,x,y)\,dy$ et $\ell=\log(u/(L y^{\nu-1}))$, la fonction $H_n$ est absolument continue et vérifie presque partout
$$
H_n'(r)=\lambda'(r) E(r)+\lambda(r)\int L_{p_r}(w\ell)\,dp_r + \int L_Y U\,dp_r.
$$
Le même théorème fournit l’identité intégrée entre les deux extrémités. Les deux instances [pondérée](../LSV/Calibration/CIR/WeightedBarrier.lean) et [sans poids](../LSV/Calibration/CIR/PlainBarrier.lean) vérifient l’intégrabilité du terme $L_YU$ par une borne en valeur absolue. Dans le premier cas, le contrôle du terme $y^{-\alpha}$ utilise $\alpha<\nu$.

1. [Price.equation](../LSV/Calibration/CIR/ScalarTests.lean) étend l’équation du prix aux tests $C^2$ à support compact par convolution. La [différence](../LSV/Calibration/CIR/Deviation.lean) de la partition et de sa valeur hors du support des tests appartient à cette classe.
2. [Scheme.frozen_increment](../LSV/Calibration/CIR/Frozen.lean) fait varier la loi du prix et la température à vecteur dual fixé. Les deux inégalités d’optimalité aux extrémités de chaque sous-intervalle donnent [l’évolution de la valeur](../LSV/Calibration/CIR/Envelope.lean) sans dériver le maximiseur.
3. [Stage.net_eq](../LSV/Calibration/CIR/Supply.lean) utilise la normalisation $\int yu/M=1$. Les [dérivées de $w\ell$](../LSV/Calibration/CIR/EntropyTest.lean) sur le demi-plan ouvert permettent de [séparer les deux générateurs](../LSV/Calibration/CIR/EntropyAction.lean), y compris le terme mixte.

## Flux de prix et centrages

Pour la même densité de prix $q$ à tous les exposants, [Score](../LSV/Calibration/CIR/Score.lean) construit $J=a_x+a+aS$, avec $S=q_x/q$, et vérifie $(aq)_x=qJ-aq$ au sens faible. Les estimations dyadiques de la V5 donnent (3.5) pour tout réel $p\ge1$
$$
 \int_0^T t^p Q_t\bigl(|S|^p+|J|^p\bigr)\,dt<\infty .
$$

Avec $w=y/(1+y)$, [Center.identities](../LSV/Calibration/CIR/Center.lean) donne les trois identités de (5.1) pour tout $H$ centré sous la probabilité de densité $yu/M$ et satisfaisant les conditions d’intégrabilité indiquées. Pour $d_w=E_u(wH)/L$, [PriceSquare](../LSV/Calibration/CIR/PriceSquare.lean) identifie le carré supplémentaire $Z_w=(L/M)d_w^2$ dans l’expression obtenue après intégration par parties. Le prix contribue alors pour $-a(X_w+Z_w)/2+Jd_w/2$. [Recenter](../LSV/Calibration/CIR/Recenter.lean) identifie $H$ à la dérivée logarithmique de $yu/M$ sur les fibres reconstruites. [ActualCenter](../LSV/Calibration/CIR/ActualCenter.lean) vérifie $\partial_x\ell=H-d_w$ et $X_w=4\int w|\partial_x h|^2\,dy$. La [dérivée d’une moyenne sous la loi de densité $yu/M$](../LSV/Calibration/CIR/BiasedProbe.lean) donne un [courant de classe $C^1$ à support compact](../LSV/Calibration/CIR/PriceProbe.lean). [Score.weighted_price](../LSV/Calibration/CIR/PriceParts.lean) justifie ainsi l’intégration par parties pour la contribution en prix de (4.6).

[Score.weighted_source](../LSV/Calibration/CIR/WeightedSource.lean) vérifie (5.2) pour toutes les reconstructions de rang fini, avec un ensemble de dates exceptionnelles commun. Pour $1<j<b\alpha/(1+\alpha)$ et $k=j/(j-1)$, la [perspective de Hölder](../LSV/Calibration/CIR/Perspective.lean) appliquée à $u$ et $yu$ avec densité de référence $wu$ donne
$$
 (M/L)^j\le (2^b\cdot 2)^{j/b}(1+E_u R)^{j(1+1/\alpha)/b}.
$$
Dans le code, `Slice.total` désigne $1+E_u R$. La [continuité des moments](../LSV/Calibration/CIR/Powers.lean) et le [support compact des tests](../LSV/Calibration/CIR/RadialCost.lean) assurent son intégrabilité à chaque température positive. L’exposant strictement inférieur à un permet [d’absorber](../LSV/Calibration/CIR/Absorption.lean) le quotient avec tout $\varepsilon>0$
$$
 t^2 Q_t(J^2 M/L) \le \varepsilon Q_t(E_u R)+C_\varepsilon+Q_t(|tJ|^{2k}).
$$
Les deux derniers termes sont intégrables en temps, indépendamment du rang et du vecteur dual.

## Contribution en prix sans poids

Pour $w=1$, [le courant](../LSV/Calibration/CIR/PlainCurrent.lean) est $\partial_x\log M$. [Score.plain_price](../LSV/Calibration/CIR/PriceParts.lean) identifie le terme de prix à $-Q_t[a X]/2 - Q_t[J\partial_x\log M]/2$ pour presque toute date.

L’hypothèse [(T)](../LSV/Calibration/CIR/TimeScore.lean) impose $\partial_t Q_t=B Q_t$ sur les produits de tests lisses à support compact et l’intégrabilité de $t^2 Q_t[B^2]$. En testant aussi [l’équation du prix en temps](../LSV/Calibration/CIR/TestTime.lean), on obtient [la dérivée faible spatiale](../LSV/Calibration/CIR/TimeDerivative.lean) de $G=qJ$ sur un ensemble de dates indépendant du test. Elle vaut $2qB$. Pour la seconde intégration par parties, [Score.line_parts](../LSV/Calibration/CIR/LineIntegral.lean) élimine les termes à l’infini par intégrabilité. Les [bornes de $\log M$ et de sa dérivée](../LSV/Calibration/CIR/MeanSections.lean) peuvent dépendre du rang à cette étape.

[Score.TimeScore.price](../LSV/Calibration/CIR/TimePrice.lean) en déduit pour presque toute date et pour tous les rangs
$$
 Q_t\left[\int u \frac{ay}{2M}(\partial_{xx}-\partial_x)\ell\,dy\right]
 =-\tfrac12 Q_t[aX]+Q_t[B\log M].
$$
Le terme signé à droite est celui du §6.1 avant la majoration de Young. L’existence d’un score temporel sous d’autres hypothèses sur la cible est une question distincte.

## Facteur et corrélation aux §§5.2 et 6.1

La [domination polynomiale](../LSV/Calibration/CIR/RadiusEnvelope.lean) porte sur les puissances entières de $\max(1+y,1/w)$. Elle autorise les singularités des [dérivées du potentiel pondéré](../LSV/Calibration/CIR/PotentialGrowth.lean) en zéro. Pour $w=1$, elle demande un contrôle borné près de zéro.

Le [score vertical](../LSV/Calibration/CIR/VerticalScore.lean) est $g=\partial_y\ell$. La formule $(yu)'=(\nu+yg)u$ et des extrémités choisies par intégrabilité donnent [Stage.vertical_parts](../LSV/Calibration/CIR/VerticalParts.lean)
$$
 E_u[(\nu+yg)F+yF']=0.
$$
Ainsi, on peut intégrer deux fois le terme du facteur. [Stage.correction_identity](../LSV/Calibration/CIR/FactorCorrection.lean) remplace $-E_u[yw'g\ell]$ par $E_u[(\nu w'+yw'')(\ell-1)]$. Pour la contribution mixte, [Stage.mixed_formula](../LSV/Calibration/CIR/MixedWork.lean) donne
$$
 E_u[y\partial_{xy}(w\ell)]
 = -E_u[ywgH]-d_w\bigl(\nu L+E_u[yw']\bigr).
$$
Quand $w=1$, le centrage vaut $-\partial_x\log M$ et la correction de masse vaut $\nu$. Dans ce cas, la contribution du facteur est $-\sigma^2 I/2+\kappa\nu$. Les [deux décompositions](../LSV/Calibration/CIR/Production.lean) s’appliquent directement au générateur de (4.6).

[Stage.cross_bound](../LSV/Calibration/CIR/CrossBound.lean) donne $|E_u[ywgH]|^2\le M X_w I_w$. La [majoration du terme mixte](../LSV/Calibration/CIR/MixedBound.lean) utilise la borne de $|\rho|$ et, pour le poids dégénéré, une fraction arbitraire de $a Z_w$. Les [estimations de (6.1)](../LSV/Calibration/CIR/MeanCost.lean) donnent sans poids
$$
 M^{-1}\le I/\nu^2,\qquad (\log M)^2\le 4(M+I/\nu^2),\qquad
 |B\log M|\le \epsilon I+\epsilon\nu^2 M+B^2/(\epsilon\nu^2).
$$

## Borne uniforme pondérée (5.3)

[weighted_uniform](../LSV/Calibration/CIR/WeightedUniform.lean) part de $Y_0\ge 0$ et $E[Y_0^b]<\infty$ avec $b>1+1/\min(\nu,1)$. Le théorème choisit un seul couplage des prix, un exposant $\alpha$ et une constante $K$. Pour chaque famille finie de tests et chaque pénalisation $\varepsilon>0$, il fournit une solution de l’équation des moments sur $[0,T]$. Elle vérifie, pour tout $0<t\le T$,
$$
 Q_t(E_u U)+\varepsilon|\zeta(t)|^2+
 \int_0^T Q_s[1+E_u R+s^2(X_w+Z_w+I_w)]\,ds \le K.
$$
Le premier bloc est `Scheme.stock` et l’intégrande en temps est `Scheme.weightedDrain`. L’unité supplémentaire vient de `Slice.total`. La régularité spatiale de $\rho$ n’intervient pas.

1. La [borne sur $yu$](../LSV/Calibration/CIR/DensityHeight.lean), la [majoration des logarithmes](../LSV/Calibration/CIR/EntropyBound.lean) et [Young](../LSV/Calibration/CIR/EntropyAbsorption.lean) contrôlent la dérivée de la température. Dans le cas sans poids, [Stage.fractional_moment](../LSV/Calibration/CIR/SmallMoment.lean) donne $(\nu-\alpha)E_u[y^{-\alpha}]\le\sqrt{(1+M)I}$ pour $0<\alpha<\min(\nu,1/2)$.
2. [Stage.weighted_budget](../LSV/Calibration/CIR/WeightedBudget.lean) utilise la marge $1-\rho_*$ et la dérive du potentiel pour absorber les termes mixtes. La [correction en prix](../LSV/Calibration/CIR/AdjustedRate.lean) a une intégrale nulle. [Stage.absorb_source](../LSV/Calibration/CIR/IntegratedLoss.lean) applique (5.2) et prouve aussi l’intégrabilité de la dissipation en prix.
3. La [mesurabilité conjointe](../LSV/Calibration/CIR/DissipationMeasurable.lean) permet d’intégrer sur les bandes positives. [Scheme.discount](../LSV/Calibration/CIR/Discount.lean) applique le lemme de Grönwall de la V5 à l’énergie décalée de (4.5). [Scheme.initial_discount](../LSV/Calibration/CIR/InitialDiscount.lean) fait tendre la date de départ vers zéro grâce à (4.6). La date d’entrée dépend du rang. La [borne finale](../LSV/Calibration/CIR/Horizon.lean) dépend des données initiales, du marché, du potentiel et de la source intégrée.

## Borne sans poids sous (T)

L’hypothèse spatiale sur la corrélation intervient dans [Market.Spatial](../LSV/Calibration/CIR/Correlation.lean). La fonction $r=\rho\sqrt a$ est lipschitzienne en prix. Le [flux corrélé](../LSV/Calibration/CIR/MixedPrice.lean) vérifie $(qr)_x=q(r_x+rS)$ au sens faible, où $S=q_x/q$. Une [intégration par parties](../LSV/Calibration/CIR/MixedIntegration.lean) donne
$$
 \sigma\nu Q_t[rM^{-1/2}\partial_x\log M]
 = 2\sigma\nu Q_t[(r_x+rS)M^{-1/2}].
$$
La borne $1/M\le I/\nu^2$ absorbe ce dernier terme. Le terme signé du prix admet [deux représentations](../LSV/Calibration/CIR/PriceReaction.lean), $-Q_t[J\partial_x\log M]/2$ et, sous (T), $Q_t[B\log M]$. Pour chaque entier $m\ge 2$, [Stage.signed_budget](../LSV/Calibration/CIR/SignedBudget.lean) prouve (6.2) avec des constantes indépendantes de $B$.

[Stage.temporal_budget](../LSV/Calibration/CIR/TimeAbsorption.lean) utilise ensuite (6.1). Les deux [scores quadratiques](../LSV/Calibration/CIR/ScoreSquare.lean) sont intégrables en temps après multiplication par $t^m$. Le théorème [plain_uniform](../LSV/Calibration/CIR/PlainUniform.lean) établit (6.7) pour tout facteur initial non négatif intégrable et sous (T). Il fixe le couplage et le potentiel superlinéaire avant $m$, puis la constante avant le rang et la pénalisation. Pour chaque famille de tests, la solution vérifie
$$
 Q_t(E_u U)+\varepsilon|\zeta(t)|^2+
 \int_0^T s^m Q_s[I+X]\,ds \le K_m,\qquad 0<t\le T.
$$

## Convergence étroite à toutes les dates (§7.1)

Pour chaque famille dénombrable de tests, [Sequence.weighted_exists et Sequence.plain_exists](../LSV/Calibration/CIR/Sequence.lean) construisent les approximations de rang $n+1$ avec $\varepsilon_n=1/(n+1)$. À date positive, la [loi jointe](../LSV/Calibration/CIR/Joint.lean) a pour mesure $Q_t(dx)u_n(t,x,y)\,dy$ sur $y>0$. À la date initiale on conserve $\mu_0$, même lorsqu’elle charge le bord. La [désintégration du potentiel](../LSV/Calibration/CIR/JointCost.lean) identifie son espérance à la quantité contrôlée par (5.3) ou (6.7).

- [Sequence.first_tail](../LSV/Calibration/CIR/Tail.lean) prouve (7.1) uniformément en rang et en date, en utilisant $U(y)/y\to\infty$.
- Les [accroissements des moments corrigés](../LSV/Calibration/CIR/Increments.lean) sont bornés par une constante propre au test multipliée par la durée. L’écart au vrai moment est au plus $\sqrt{\varepsilon_n K}$.
- La [tension sur le demi-plan fermé](../LSV/Calibration/CIR/Tightness.lean) et le cœur de tests de la V5 donnent [Sequence.narrow_limit](../LSV/Calibration/CIR/Extraction.lean). Une même sous-suite converge à toute date vers une courbe étroitement continue $\mu_t$ avec la loi initiale et les premières marginales $Q_t$.
- [Sequence.strip_budget](../LSV/Calibration/CIR/StripBound.lean) borne l’intégrale sur $[\tau,T]$ du moment d’ordre $-\alpha$ et des deux énergies $X_w+I_w$. Dans le régime sans poids, $w=1$ et $0<\alpha<\min(\nu,1/2)$. [Sequence.lowMass_strip](../LSV/Calibration/CIR/LowMass.lean) en déduit
$$
 \int_\tau^T Q_t\left[\int_0^r u_n(t,x,y)\,dy\right]dt\le C_\tau r^\alpha.
$$
Cette dernière estimation est intégrée en temps. Elle ne donne pas une borne conditionnelle uniforme en $(t,x)$ pour le théorème 3.

## Translations en prix des densités conditionnelles (§7.2)

Si $M_x\le M_z$, avec les indices désignant ici les prix des deux sections, [Slice.recovery](../LSV/Calibration/CIR/Recovery.lean) donne
$$
 \|u_x-u_z\|_1 \le 2\int_0^r u_x(y)\,dy+
 \frac{4M_x}{r}\|h_x-h_z\|_{L^2([r,\infty))},\qquad h_x(y)=\sqrt{yu_x(y)/M_x}.
$$
Seule la partie positive de la différence est à majorer, car les deux masses valent un. Sur $y\ge r$, elle est contrôlée par la différence des carrés. [Le passage aux racines](../LSV/Calibration/CIR/RootDistance.lean) utilise Cauchy–Schwarz.

[Stage.root_translation](../LSV/Calibration/CIR/RootTranslation.lean) borne le carré de la translation de $h$ intégrée sur un intervalle de prix par $d^2/(4w(r))$ fois l’intégrale de $X_w$ sur l’intervalle agrandi. On [tronque les grandes moyennes](../LSV/Calibration/CIR/RemoveLarge.lean) au seuil $L$ et on applique la [minoration de la densité scalaire](../LSV/Calibration/CIR/RemoveDensity.lean) sur le compact. Pour $0\le d\le1$, [Sequence.strip_translation](../LSV/Calibration/CIR/StripTranslation.lean) donne ainsi une borne de la forme
$$
 \int_\tau^T \int_{-R}^R \|u_n(t,x+d,\cdot)-u_n(t,x,\cdot)\|_1\,dx\,dt
 \le C_{\tau,R}(r^\alpha+1/L)+C_{\tau,R,r} Ld.
$$
Le choix $L=1/r$ et la continuité en $d$ à $r$ fixé donnent `Sequence.price_shift_small`, uniformément en rang.

## Convergence forte des densités conjointes (§7.2)

[Sequence.slice_law](../LSV/Calibration/CIR/DensityLaw.lean) identifie la loi approchée à la densité $p_n=q u_n$ pour chaque date positive. Deux estimations contrôlent son prolongement par zéro.

- En prix, on retient la masse $c=1_{(-R,R]}\min(R,q(t,x),q(t,x+d))$. La [distance des produits](../LSV/Calibration/CIR/OverlapCost.lean) est au plus $q(t,x)+q(t,x+d)-2c+c\|u_n(t,x+d)-u_n(t,x)\|_1$. La [convergence dominée](../LSV/Calibration/CIR/CommonLimit.lean) contrôle la perte de masse et la borne précédente sur les fenêtres donne [Sequence.price_gap_small](../LSV/Calibration/CIR/PriceTranslation.lean).
- En facteur, la [dérivée sur $y\ge r$](../LSV/Calibration/CIR/FactorSlope.lean) est bornée en valeur absolue par $C_r u_n(1+ywg_n^2)$. En intégrant la partie positive de la différence et en utilisant la conservation de la masse, [Stage.factor_distance](../LSV/Calibration/CIR/FactorSlide.lean) majore la distance par $2(\int_0^r u_n+C_r d(1+I_w))$ pour $d\ge0$. L’estimation reste valable lorsque la trace en zéro est singulière.

[Sequence.gap_small](../LSV/Calibration/CIR/GlobalGap.lean) enlève la bande initiale de largeur $\delta$ au prix de $2\delta$. La [convolution spatiale](../LSV/Calibration/CIR/KernelGap.lean) approche alors uniformément en rang les densités. À rayon fixé, la convergence étroite et la conservation de la masse permettent d’appliquer le lemme de Scheffé. [Sequence.compactness](../LSV/Calibration/CIR/StrongDensity.lean) donne une même sous-suite qui converge étroitement à toutes les dates et fortement dans $L^1(dt\,dx\,dy)$. Enfin, [Sequence.limit_exists](../LSV/Calibration/CIR/LimitCurve.lean) fournit une densité borélienne positive ou nulle et l’égalité $\mu_t=p(t,x,y)\,dx\,dy$ pour presque toute date. Une éventuelle masse initiale en zéro reste permise.

## Flux et équation intégrée (§7.3 et §7.4)

Le [contrôle du potentiel](../LSV/Calibration/CIR/Confinement.lean) passe à la limite par Fatou. Pour tout multiplicateur borélien $c$ à croissance au plus linéaire en $y$, la superlinéarité donne $|c|\le K_\delta+\delta |U|$ sur $y>0$. En appliquant cette borne à $|p_n-p|$, [Sequence.Limit.linear_limit](../LSV/Calibration/CIR/LinearLimit.lean) prouve $cp_n\to cp$ dans $L^1$. Cela couvre $yp_n$, la dérive du CIR et sa variance.

[Physical.mean](../LSV/Calibration/CIR/Physical.lean) vaut le quotient $\int yp\,dy/\int p\,dy$ lorsqu’il est strictement positif et vaut un ailleurs. [Sequence.Limit.identify](../LSV/Calibration/CIR/MeanLimit.lean) identifie ce quotient à $\int yp\,dy/q$ presque partout. Les premiers moments convergent dans $L^1(dt\,dx)$ et les moyennes conditionnelles convergent presque partout après extraction. Le facteur constant de normalisation de la V5 s’annule dans le flux. On obtient donc
$$
 F_n \longrightarrow F=yp/M,\qquad
 p_n A_n\longrightarrow a F,\qquad
 p_n\,\rho\sigma\sqrt{A_n y}\longrightarrow \rho\sigma\sqrt{aF}\sqrt{yp}
$$
dans $L^1$. [Sequence.Limit.generator_fluxes](../LSV/Calibration/CIR/FluxLimit.lean) utilise la convergence des produits de racines pour le dernier terme. Aucune minoration uniforme de $M_n$ n’intervient.

L’[identité à rang fini](../LSV/Calibration/CIR/RankCurrent.lean) donne l’[équation sur le cœur de tests](../LSV/Calibration/CIR/CoreEquation.lean) à toute date. Les [coefficients intégrables](../LSV/Calibration/CIR/Occupation.lean) permettent ensuite de passer à la limite sur les six composantes du jet des tests. [Sequence.Limit.balance](../LSV/Calibration/CIR/Equation.lean) établit (7.2) pour tout test lisse à support compact du plan, y compris les tests qui ne s’annulent pas sur le bord.

## Superposition et calibration faible (§7.4)

Le [changement de temps](../LSV/Calibration/CIR/Clock.lean) normalise les quatre coefficients intégrés. La [covariance](../LSV/Calibration/CIR/Changed.lean) est positive au sens large jusque sur le bord. La [superposition](../LSV/Calibration/CIR/PathLaw.lean) donne une loi de trajectoires continues résolvant le problème de martingales pour les coefficients physiques.

Les [deux propriétés du bord](../LSV/Calibration/CIR/PathOccupation.lean) ont des justifications différentes. Les lois à date fixée sont portées par le demi-plan fermé. La continuité et un ensemble dénombrable dense de dates donnent $Y_t\ge 0$ simultanément. La densité d’occupation donne $Y_t>0$ pour presque tout temps le long de presque toute trajectoire. Les contacts avec zéro restent possibles.

La [reconstruction brownienne](../LSV/Calibration/CIR/PathSDE.lean) utilise des variances auxiliaires strictement positives hors de $y>0$. Le remplacement est invisible dans les intégrales en temps. Les [équations d’Itô](../LSV/Calibration/CIR/StochasticEquation.lean) finales utilisent les coefficients physiques et la corrélation $\rho(t,X_t)$. La [moyenne conditionnelle](../LSV/Calibration/CIR/Conditioning.lean) est identifiée pour toute réalisation de la courbe. L’[exponentielle du prix](../LSV/Calibration/CIR/PathPrice.lean) est une vraie martingale par la conservation de son espérance issue de la loi scalaire.

[WeakSolution](../LSV/Calibration/CIR/WeakSolution.lean) rassemble les propriétés (a) à (d) du §1.2. Les deux [théorèmes d’existence faible](../LSV/Calibration/CIR/WeakExistence.lean) supposent $E[\exp X_0]<\infty$ et $Y_0\ge0$ presque sûrement.

- **weak_weighted** suppose $E[Y_0^b]<\infty$ pour $b>1+1/\min(\nu,1)$, avec une corrélation borélienne uniformément séparée de $\pm1$.
- **weak_plain** suppose $E[Y_0]<\infty$, la condition spatiale sur la corrélation et (T).

Les deux résultats conservent la suite d’approximation et sa limite dans leur conclusion, pour étudier les énergies de la loi ainsi sélectionnée.

## Les deux dérivées à la limite

Le [théorème 1 et la partie faible du théorème 2(i)](../LSV/Calibration/CIR/WeakEnergy.lean) associent les bornes à **la même loi** que celle de la solution calibrée. Les champs sont définis sur $0<t\le T,\ y>0$. Pour $u=p/q$, leurs racines sont $h=\sqrt{yu/M}$ et $\sqrt v=\sqrt{u/y^{\nu-1}}$. Les deux intégrales contrôlées sont

$$
4\int t^m q\,w\,|\partial_x h|^2\,dt\,dx\,dy,\qquad
4\int t^m q\,w\,y^\nu|\partial_y\sqrt v|^2\,dt\,dx\,dy.
$$

- **weak_existence** donne (1.3) pour $m=2$, $w=y/(1+y)$, sous les hypothèses du théorème 1.
- **weak_time_score** donne ces bornes pour $w=1$ et tout entier $m\ge 2$ sous (T). Sur $t\ge\delta>0$, [StripEnergy](../LSV/Calibration/CIR/StripEnergy.lean) retire $t^m$ et donne (1.4).

La [convergence forte des racines](../LSV/Calibration/CIR/RootConvergence.lean) utilise la convergence des densités et celle des densités biaisées par le facteur. Les [gradients multipliés par la racine du poids](../LSV/Calibration/CIR/GradientLimit.lean) convergent faiblement dans $L^2$ le long d’un ultrafiltre. Sur les supports compacts intérieurs, le poids est minoré strictement. On peut donc tester la limite après division par sa racine. [RootEnergy](../LSV/Calibration/CIR/RootEnergy.lean) identifie les deux dérivées par intégration par parties. La classe de tests inclut [toutes les fonctions lisses à support compact intérieur](../LSV/Calibration/CIR/SmoothProbe.lean). Aucune dérivée de la densité prolongée par zéro n’intervient.

## Bruits et réalisation à loi fixée (§8.1)

Les [deux conventions](../LSV/Calibration/CIR/Convention.lean) prescrivent l’ordre des coordonnées du mouvement brownien bidimensionnel. Les trois équations après rotation sont celles de $X$, $Y$ et $\exp X$. Chacune comporte deux intégrales d’Itô dans la filtration de la base.

| Convention | Hypothèse sur la corrélation | Première coordonnée conservée |
| --- | --- | --- |
| [price](../LSV/Calibration/CIR/PriceDrivers.lean) | $\rho(t,x)=\rho(t,0)$ | $W$ |
| [factor](../LSV/Calibration/CIR/FactorDrivers.lean) | $\rho$ peut dépendre de $x$ | $B_Y$ |

[**factor_unique**](../LSV/Calibration/CIR/FactorComparison.lean) identifie les deux facteurs non négatifs sur la même base. La localisation arrête les trajectoires à la sortie d’une boule. Elle autorise $Y=0$. La [comparaison scalaire](../LSV/Calibration/CIR/ScalarDifference.lean) utilise la dissipativité de la dérive et la borne $\sigma^2|Y^1-Y^2|$ sur la densité de crochet.

Pour une loi de trajectoires fixée, [Unique](../LSV/Calibration/CIR/Transfer.lean) demande l’égalité de deux copies à entrées communes. Sous cette hypothèse, [WeakSolution.realization](../LSV/Calibration/CIR/Realization.lean) construit une seule application borélienne du départ et des deux trajectoires browniennes. La [duplication conditionnelle](../LSV/Calibration/CIR/Decoder.lean) assure la mesurabilité de son passé après complétion. Le [transfert](../LSV/Calibration/CIR/Realizes.lean) conserve la loi de trajectoires, l’espérance conditionnelle, l’occupation et les marginales. Le [prix reste une vraie martingale](../LSV/Calibration/CIR/TransferredPrice.lean) dans la filtration d’arrivée.

## Comparaison par approximation (lemme 5)

[**Reference.Curve.comparison**](../LSV/Calibration/CIR/CurveCriterion.lean) donne l’unicité à loi fixée et la réalisation forte sous (8.1), pour chaque convention. Sur chaque bande $S=[\delta,T]\times[-K,K]$, **Criterion** fournit une suite de fonctions boréliennes $A_j$ à deux composantes, absolument continues en prix pour presque toute date. Avec $B_j=\partial_x A_j$, les intégrales finies requises sont

$$
U_j = \int_S qM |C-A_j|^2,\qquad V_j = \int_S |B_j|^2,\qquad U_j(1+V_j)\longrightarrow0.
$$

Le carré de la norme est la somme des deux carrés. La [forme en différences](../LSV/Calibration/CIR/Approximation.lean) sépare les erreurs aux extrémités de l’intégrale sur le segment des deux prix. Elle peut aussi s’appliquer directement avec des représentants définis presque partout.

- [OccupationCost](../LSV/Calibration/CIR/OccupationCost.lean) intègre $yE(t,x)+G(t,x)$ contre la loi jointe et obtient exactement $qME+qG$.
- [StripWindow](../LSV/Calibration/CIR/StripWindow.lean) majore l’intégrale des fenêtres de rayon $r$ par $2r$ fois celle de la pente au carré. Avec $r=e^K\epsilon$, on obtient (8.2). [StripBand](../LSV/Calibration/CIR/StripBand.lean) choisit une largeur qui équilibre $U/\epsilon$ et $\epsilon V$.
- Les [tests du crochet](../LSV/Calibration/CIR/BandTest.lean) coïncident avec la valeur absolue hors de la bande. Leur dérivée seconde est majorée en valeur absolue par $C/\epsilon$ et s’annule à l’extérieur. [BandZero](../LSV/Calibration/CIR/BandZero.lean) passe à la limite le long des largeurs choisies, puis à la date initiale.
- [BandComparison](../LSV/Calibration/CIR/BandComparison.lean) combine le résultat avec la comparaison du facteur et la réalisation sur les entrées prescrites.

## Compensation sur la loi limite (§8.2)

[Energy.lines](../LSV/Calibration/CIR/RootSections.lean) donne, en prix et en facteur, un représentant absolument continu sur chaque segment intérieur. La preuve teste la dérivée faible sur des produits et utilise une famille dénombrable dense pour obtenir un ensemble de sections indépendant du test. La [constante d’intégration](../LSV/Calibration/CIR/LineRepresentative.lean) est fixée par une moyenne sur $[1,2]$, ce qui rend le représentant mesurable en toutes les variables.

Sur presque toute section $(t,x)$, la [densité conditionnelle](../LSV/Calibration/CIR/PhysicalFibre.lean) est $u=p/q$, sa moyenne est $M$ et $h^2=yu/M$. Pour $b_r^2=\int(\chi_r/y)h^2\,dy$, [Fibre.loss_bounds](../LSV/Calibration/CIR/Residual.lean) donne (8.3) pour les deux énergies.

Sous (1.4), [Energy.profiles](../LSV/Calibration/CIR/FibreProfile.lean) construit les profils du lemme 1 avec cette densité et cette moyenne. Leur énergie est exactement l’intégrale de $4y^\nu|\partial_y\sqrt v|^2$. [Energy.loss_limit](../LSV/Calibration/CIR/VerticalLoss.lean) en déduit par convergence dominée, sur toute bande $S$,

$$
\int_S qM(M^{-1/2}-b_r)^2\,dt\,dx=o(r).
$$

## Réalisation forte sous (T) ou sous (C)

Le [contrôle des différences de racines](../LSV/Calibration/CIR/RootIncrement.lean) s’applique simultanément à toutes les paires de bons prix d’une même date. Par contraction de la norme dans $L^2$, [Energy.control](../LSV/Calibration/CIR/CutMotion.lean) établit la forme intégrée de (8.4),

$$
|b_r(t,x)-b_r(t,z)|^2 \le |x-z|
\int_{[x,z]}\!\!\int_0^\infty \frac{\chi_r(y)}{y}|\partial_x h(t,u,y)|^2\,dy\,du.
$$

Le segment est pris sans orientation. [SlopeDecay](../LSV/Calibration/CIR/SlopeDecay.lean) montre que l’intégrale sur la bande du terme de pente, multipliée par $r$ sous (1.4) ou par $r^2$ sous (1.3), tend vers zéro. Le [produit par le préfacteur](../LSV/Calibration/CIR/CutProduct.lean) ajoute au plus un terme en $1/r$. [SmallCuts.approximation](../LSV/Calibration/CIR/CutComparison.lean) donne alors la forme en différences du critère du lemme 5.

- [**strong_time_score**](../LSV/Calibration/CIR/StrongTimeScore.lean) établit le théorème 2(i) sous (T), avec $\rho$ lipschitzienne en prix et $\mathbb E[e^{X_0}+Y_0]<\infty$. La même loi vérifie (1.4), l’unicité à entrées communes et la réalisation forte, pour chaque convention admissible. La preuve utilise le [produit des deux estimations](../LSV/Calibration/CIR/PlainCuts.lean).
- [**WeakSolution.strong_compensated**](../LSV/Calibration/CIR/MassCompensation.lean) établit le critère du théorème 3(i) pour les lois construites. Sur chaque bande, il suffit d’une suite de rayons tendant vers zéro avec $\int_S q|1-\int\chi_r u|^2\le C_S r^2$. La suite peut changer avec la bande.

## Masse conditionnelle au seuil critique (§8.3)

[**Reference.Curve.theorem_three**](../LSV/Calibration/CIR/CurveWeightedCriteria.lean) s’applique à toute loi faible calibrée décrite par sa courbe de marginales et sa densité d’occupation. On suppose l’énergie pondérée finie sur chaque bande et la corrélation lipschitzienne en prix. Sur chaque bande, on peut choisir entre (C) et (8.5), avec une suite de rayons ou des constantes propres à cette bande. La conclusion comprend la réalisation forte de la loi donnée et la comparaison avec toute autre solution de même moyenne conditionnelle, pour la même loi initiale, la même cible et les mêmes entrées.

Les [deux critères de masse](../LSV/Calibration/CIR/CurveCompensation.lean) s’expriment avec la densité conditionnelle de cette loi. Les [moments inverses tronqués](../LSV/Calibration/CIR/CurveCriticalBound.lean) et le [contrôle des incréments](../LSV/Calibration/CIR/CurveCriticalMotion.lean) donnent le résultat au seuil exact. Le [client CIRClient.critical_mass](../verification/CIRAxioms.lean) vérifie le cas $\lambda=2/3$.

[**WeakSolution.strong_weighted**](../LSV/Calibration/CIR/WeightedCriteria.lean) autorise un choix différent sur chaque bande entre (C) et la borne conditionnelle (8.5), de puissance $\lambda\ge 2/3$. La preuve de (ii) prend $d_n=2^{-n}$ et $r_n=d_n^3$. À ces rayons, [CriticalScale](../LSV/Calibration/CIR/CriticalScale.lean) ramène tous les exposants admis à la borne $C d_n^2$.

- [CriticalLoss](../LSV/Calibration/CIR/CriticalLoss.lean) donne une perte intégrée en $O(d_n^4)$ et une masse retenue au moins égale à $1/2$ pour $n$ assez grand.
- [TruncatedInverse](../LSV/Calibration/CIR/TruncatedInverse.lean) donne $\int_{y\ge r_n} u/y\le 8C/d_n$. La [différence des carrés](../LSV/Calibration/CIR/CriticalPairing.lean) permet alors de majorer les différences de $b_{r_n}$ en ne payant qu’une partie de l’énergie horizontale.
- Le [poids](../LSV/Calibration/CIR/CriticalGate.lean) $\mathbf 1_{y\ge r_n}r_n/(1+y)$ est dominé par $w_*$ et tend vers zéro. [CriticalMotion](../LSV/Calibration/CIR/CriticalMotion.lean) en déduit $d_n^4 V_n\to0$, ce qui suffit aussi à l’égalité $\lambda=2/3$.

Enfin, [BoundaryProfile.compensation](../LSV/Calibration/CIR/RelativeProfile.lean) déduit (C) d’un développement $|v-v_0|\le A(t,x)y^\gamma$ avec $\nu+\gamma\ge 1$ et $A$ de carré intégrable contre $q$. La [compensation exacte de la puissance](../LSV/Calibration/CIR/PowerCancellation.lean) élimine le terme de trace, même lorsque celui-ci varie d’une section à l’autre.

## Estimation régularisée pour le lemme 3

[**Fisher.uniform**](../LSV/Calibration/CIR/FisherUniform.lean) donne une borne indépendante du rayon spatial $\delta$ et du décalage $\epsilon>0$ du dénominateur, pour une équation régularisée satisfaisant **Controlled**. Cette étape utilise les moments de la V5 au lieu d’estimations locales sur des rectangles.

- [ScoreSummability](../LSV/Calibration/CIR/ScoreSummability.lean) somme les bandes dyadiques dès que $b+1-j/2>0$. En particulier, $\int q |S|$ et $\int t^2 q |S|^4$ sont finis.
- Pour $p$ lissé, $X=p_x$ et $V=p_t$, [FisherTime](../LSV/Calibration/CIR/FisherTime.lean) et [FisherParts](../LSV/Calibration/CIR/FisherParts.lean) intègrent la variation de $t^2 X^2/(2(p+\epsilon))$. Le terme initial est nul et le terme terminal est positif.
- Le [noyau normalisé](../LSV/Calibration/CIR/SquaredBump.lean) est le carré d’une fonction lisse à support compact. La [majoration de sa dérivée](../LSV/Calibration/CIR/Shell.lean) donne $(x k_\delta'(x))^2 \le k_\delta(x) L_\delta(x)$ avec $\int L_\delta$ indépendant de $\delta$. Les [bornes de Cauchy](../LSV/Calibration/CIR/ShellEstimates.lean) et [FisherTotal](../LSV/Calibration/CIR/FisherTotal.lean) contrôlent les erreurs linéaires de l’équation en fonction des moments précédents.

**Controlled** précise les inégalités à vérifier pour chaque coefficient. La borne régularisée seule ne donne pas (T).

## Dérivée spatiale seconde bornée (lemme 3 et corollaire 1)

[**Fisher.time_score**](../LSV/Calibration/CIR/ReferenceCriterion.lean) donne (T) à partir des estimations régularisées pour un multiplicateur positif. La [conservation de la masse](../LSV/Calibration/CIR/ReferenceMass.lean) donne la convergence forte dans $L^1$. Les [tests avec la racine](../LSV/Calibration/CIR/RootTestingLimit.lean) convergent alors dans $L^2$. Leur produit avec la limite faible identifie la dérivée temporelle sur tout l’ouvert.

[**Fisher.spatial_score**](../LSV/Calibration/CIR/ReferenceSpatial.lean) vérifie ces hypothèses pour le multiplicateur $1$. Une [dérivée seconde faible bornée](../LSV/Calibration/CIR/ReferenceSecond.lean) donne un représentant lipschitzien de $a_x$. La [soustraction du flux au centre du noyau](../LSV/Calibration/CIR/ReferenceDefectBound.lean) permet de contrôler le terme comportant sa dérivée. [**strong_second**](../LSV/Calibration/CIR/StrongSecond.lean) applique ce résultat à la courbe canonique et fournit (1.4) et la réalisation forte avec le seul premier moment du facteur.

## Dérivée temporelle bornée et corollaire 1

[**Fisher.lemma_three**](../LSV/Calibration/CIR/TemporalTransport.lean) donne (T) sous chacune des deux hypothèses du lemme 3. La [condition temporelle](../LSV/Calibration/CIR/WeakDates.lean) demande une borne uniforme sur la dérivée faible en temps pour presque tout prix. [CommonDates](../LSV/Calibration/CIR/CommonDates.lean) construit un représentant conjointement lipschitzien. Il coïncide avec la cible pour tout prix hors d’un seul ensemble négligeable de dates.

Pour le multiplicateur $a$, la [règle du produit](../LSV/Calibration/CIR/MovingVelocity.lean) prend la forme
$$
\partial_t(aq)*k = [q(a_t-Ja_x/2)]*k + [qJa/2]*k'.
$$
Le passage aux [tests mobiles](../LSV/Calibration/CIR/MovingFlux.lean) utilise la [convergence forte des flux signés](../LSV/Calibration/CIR/SignedSmoothing.lean) et la [convergence aux extrémités](../LSV/Calibration/CIR/SignedEndpoint.lean), y compris pour un prix initial sans densité. Le [commutateur](../LSV/Calibration/CIR/MovingDefect.lean) fait intervenir $a(t,y)-a(t,x)$ contre la dérivée du noyau. La borne lipschitzienne spatiale suffit.

[**strong_regular**](../LSV/Calibration/CIR/Corollary.lean) donne le corollaire 1 avec la disjonction exacte des deux hypothèses. Le client vérifie aussi la cible $1+\min(|x|,1)$, en partant de $(0,0)$ avec $\nu=1/2$. La dérivée temporelle est alors nulle.

## Critère de flux (6.3) et lemme 4

[**Flux.lemma_four**](../LSV/Calibration/CIR/FluxEstimate.lean) donne une version locale en temps. Une même fonction intégrable majore le reste pour presque toute date et pour tous les rangs, tous les tests et tous les paramètres duaux. Son intégrale sur l’horizon fournit la constante commune à tous les intervalles du lemme. Dans [Flux.Approximation](../LSV/Calibration/CIR/FluxApproximation.lean), les champs $U_n$ et $V_n$ représentent respectivement $G_{r_n}/q$ et $\partial_x G_{r_n}/q$ pour $r_n=2^{-n}$.

La preuve emploie la [coupure rationnelle](../LSV/Calibration/CIR/RationalCut.lean)
$$
\chi_r(y)=\frac{y}{r+y}+\frac{yr}{\nu(r+y)^2}.
$$
Elle vérifie $0\le \chi_r\le(1+1/\nu)\min(1,y/r)$. L’[intégration par parties verticale](../LSV/Calibration/CIR/TruncatedMean.lean) avec $r/(r+y)$ donne $(L_r-1)^2\le rI/\nu^2$. Pour $F_r=\log M-\log(L_r+rM)$, [TruncatedEnergy](../LSV/Calibration/CIR/TruncatedEnergy.lean) contrôle l’erreur (6.4) et la dérivée par les deux bornes sur $M/(L_r+rM)$. La [majoration ponctuelle](../LSV/Calibration/CIR/FluxYoung.lean) combine ces bornes avec la puissance $p$ du défaut de flux. Elle remplit le rôle de (6.5).

[FluxPair](../LSV/Calibration/CIR/FluxPair.lean) teste deux échelles voisines contre le même flux régularisé. Après soustraction, les [coefficients sommables](../LSV/Calibration/CIR/FluxScale.lean) sont d’ordre $(1+n)2^{-n(s-1/2-1/p)}$. La [limite des dérivées](../LSV/Calibration/CIR/TruncatedLimit.lean) identifie le télescopage à rang fixé.

[**flux_uniform**](../LSV/Calibration/CIR/FluxUniform.lean) en déduit (6.7) sous (6.3). [**strong_flux**](../LSV/Calibration/CIR/StrongFlux.lean) fournit la loi calibrée, (1.4), la comparaison à loi fixée et la réalisation forte.

## Recouvrement du lemme 2

[DensityWindow.estimate_fifteen](../LSV/Calibration/CIR/DensityCover.lean) donne (3.3) et (15) pour tout $d_0>0$. Pour $R=\sqrt{\tau}$ la densité réduite est $W(\ell,x)=R q(R^2\ell,Rx)$. La [grille](../LSV/Calibration/CIR/DensityGrid.lean) couvre $[1,2]\times\mathbb R$ par des rectangles de côtés $h^2,h$. Chaque point appartient à au plus cinq colonnes élargies et le nombre de lignes dépend seulement de $h$. Les fenêtres sont orientées vers le passé pour inclure la dernière date sans dépasser l’horizon.

Sur chaque rectangle élargi, les [extrema](../LSV/Calibration/CIR/DensityExtrema.lean) sont les vrais supremum $b$ et infimum $a$ de $W$, avec $a>0$. La somme des $b(b/a)^{d_0}$ se contrôle par la [moyenne sur des intervalles disjoints](../LSV/Calibration/CIR/DensityCells.lean) d’une même enveloppe gaussienne intégrée sur la loi initiale. La grille et la borne sont uniformes en la bande et en cette loi.

## Estimation intérieure du lemme 2

[InteriorLp.estimate_sixteen](../LSV/Calibration/CIR/InteriorLp.lean) donne (3.4) et (16) pour tout réel $1<p<\infty$. Pour $\partial_t Z=\partial_x(A\partial_x Z+DZ+F)$, on a
$$
\|\partial_x Z\|_{L^p(Q_1)}\le C\big(\|Z\|_{L^p(Q_2)}+\|F\|_{L^p(Q_2)}\big).
$$
La constante est choisie avant la position des deux rectangles, les coefficients et la solution. Elle dépend des bornes d’ellipticité, de la constante de Lipschitz spatiale de $A$, de la borne de $D$, de $p$, de la taille maximale et de la marge minimale. [Strip et Local](../LSV/Calibration/CIR/InteriorLocal.lean) décrivent les flux réguliers utilisés dans les articles. La dérivée en prix de $Z$ est continue et l’identité temporelle est intégrée sur la bande.

Pour un rectangle de hauteur au plus $R^2$ et de demi-largeur au plus $R$, `rectangles` demande une marge $\eta$ en prix et $\eta^2$ vers le passé. Le bord temporel supérieur est admis. Le [client à $p=3/2$](../verification/CIRAxioms.lean) applique ce résultat à un rectangle translaté de hauteur $1/8$ et de demi-largeur $1/3$. [InteriorLp.interior_all](../LSV/Calibration/CIR/InteriorMargin.lean) donne la forme en puissances sur la fenêtre normalisée de la V5.

La preuve de [l’estimation d’oscillation](../LSV/Calibration/CIR/InteriorSharp.lean) utilise les moyennes quadratiques sur les rectangles plus grands. Le [recouvrement de Vitali](../LSV/Calibration/CIR/InteriorVitali.lean) et la [descente dyadique](../LSV/Calibration/CIR/InteriorDescent.lean) donnent une [inégalité de distribution](../LSV/Calibration/CIR/InteriorDistribution.lean). Son [intégration](../LSV/Calibration/CIR/InteriorAbsorb.lean) traite les exposants strictement supérieurs à deux. Le cas $p=2$ découle de Caccioppoli.

Pour $1<p<2$, l’exposant conjugué $q=p/(p-1)$ est supérieur à deux. [Dual.approximate](../LSV/Calibration/CIR/DualDensity.lean) approche tout test continu par des sommes de cosinus et construit la solution adjointe correspondante, à bord nul. Le coefficient de diffusion gelé peut dépendre mesurablement du temps. [Dual.bounded_profile](../LSV/Calibration/CIR/DualBudget.lean) majore les intégrales de $|V|^q$ et $|V_x|^q$ par celle de la force, avec une constante indépendante du nombre de modes.

La [dualité](../LSV/Calibration/CIR/DualPairing.lean) renverse le temps et multiplie le gradient par un poids polynomial nul au bord. L’intégration par parties en espace utilise une extension lipschitzienne à chaque date. La [limite des tests](../LSV/Calibration/CIR/DualLimit.lean) et l’[absorption](../LSV/Calibration/CIR/DualAbsorb.lean) donnent [Dual.local_power](../LSV/Calibration/CIR/DualWindow.lean) sur une fenêtre où le poids est minoré, sous un seuil de Lipschitz uniforme. Le [changement d’échelle](../LSV/Calibration/CIR/InteriorStrip.lean) multiplie la constante de Lipschitz par le rayon. Le [recouvrement dyadique](../LSV/Calibration/CIR/InteriorPatches.lean) et le [contrôle des marges](../LSV/Calibration/CIR/InteriorMargin.lean) permettent ainsi de traiter toute constante de Lipschitz finie.

## Régularité spatiale du prix et tests d’intégrale nulle (§6.3)

[Morrey.estimate_six_six](../LSV/Calibration/CIR/FluxTranslation.lean) donne (6.6) pour tout $p>1$ et $0<s<1$. Le flux $G=qJ$ est évalué aux prix $x+e\sqrt{\tau}$ et $x$, le dénominateur au seul prix $x$. Les deux signes de $e$ sont permis. La constante et le seuil de déplacement sont uniformes sur les bandes $0<2\tau\le T$ et sur les cibles de mêmes bornes.

La [comparaison des densités](../LSV/Calibration/CIR/DensityComparison.lean) contrôle le rapport de densités à l’ordre $2p-1$. Les estimations dyadiques à l’ordre $2p$ donnent les deux erreurs de lissage et la dérivée de la partie lissée. Le [transfert entre les prix](../LSV/Calibration/CIR/ShiftBand.lean) et l’[intégration de la dérivée sur le segment](../LSV/Calibration/CIR/ShiftSegment.lean) ramènent ces trois termes à l’ordre $p$.

[**Morrey.local_modulus**](../LSV/Calibration/CIR/MorreyPrice.lean) donne, pour $1/2\le s<1$, une borne $CB(|x-y|/r)^s$ sur les oscillations de $q$ à la même date. Ici $B$ majore la densité sur le rectangle élargi. La preuve utilise l’[équation intégrée sur un rectangle](../LSV/Calibration/CIR/MorreyRectangle.lean), une [itération sur les distances](../LSV/Calibration/CIR/MorreyIteration.lean) et l’[estimation intérieure de la V5](../LSV/Calibration/V5/InteriorGradient.lean). La date finale du rectangle est incluse.

Sous l’hypothèse 2(ii), [**Morrey.representative**](../LSV/Calibration/CIR/TaylorDates.lean) choisit une version du coefficient dont la dérivée spatiale est höldérienne à toute date. L’équation du prix est préservée. La preuve de l’estimation de flux travaille directement avec des [tests $k$ d’intégrale nulle](../LSV/Calibration/CIR/ZeroTests.lean) vérifiant
$$
\int |k|\le K,\qquad \int |x k'(x)|\,dx\le K .
$$
La relation $\int xk'(x)\,dx=0$ élimine le terme linéaire du [développement de Taylor](../LSV/Calibration/CIR/TaylorError.lean). Le terme de divergence après changement d’échelle est ainsi borné en norme uniforme.

[**Morrey.bands**](../LSV/Calibration/CIR/TaylorBands.lean) en déduit pour $p>1$ et $0<e\le1/8$, avec $\operatorname{supp}k\subset[-d\sqrt{\tau}e,d\sqrt{\tau}e]$ et $2\tau\le T$,
$$
\int_\tau^{2\tau}\!\int_{\mathbb R}
  \frac{|k*G/(2e^s)|^p}{q^{p-1}}\,dx\,dt
 \le J\tau^{1-p/2}.
$$
Ici $G=(aq)_x+aq$, compris dans la convolution au sens des distributions. La [borne depuis un point](../LSV/Calibration/CIR/TaylorDirac.lean) puis le [mélange](../LSV/Calibration/CIR/TaylorMix.lean) rendent $d$ et $J$ indépendants de la bande et de la loi initiale.

## Construction de (6.3) et théorème 2(ii)

[**Morrey.pair_bounds**](../LSV/Calibration/CIR/RelativeBands.lean) applique la borne précédente à la différence de deux noyaux à des échelles consécutives et à la dérivée d’un noyau multipliée par son rayon. Les [deux profils](../LSV/Calibration/CIR/TestProfiles.lean) ont des constantes indépendantes du rayon. Pour $r_n=2^{-n}$, le rayon physique sur la bande $(\tau,2\tau]$ vaut $d\sqrt{\tau}\,r_n/8$.

La [convexité](../LSV/Calibration/CIR/TaylorConvex.lean) intervient à chaque étape du télescopage avec le coefficient $2^{-s}$. La [convergence forte dans $L^1$](../LSV/Calibration/CIR/SignedSmoothing.lean) reste valable pour toute suite de rayons positifs de limite nulle. Elle identifie une [sous-suite convergente presque partout](../LSV/Calibration/CIR/TrueLimit.lean), ce qui permet d’appliquer Fatou au reste normalisé.

[**Morrey.approximation**](../LSV/Calibration/CIR/HolderCriterion.lean) choisit $p=m$ entier, $m>2$, avec $1/2+1/m<s$. Sur chaque bande, le [coût pondéré par $t^m$](../LSV/Calibration/CIR/RelativeBlock.lean) des deux termes de (6.3) est au plus $B\tau$. On peut donc [réunir les bandes](../LSV/Calibration/CIR/RelativeMerge.lean) avec une borne indépendante de $n$. Les jonctions temporelles ne contribuent pas à la dérivée en prix.

[**strong_holder**](../LSV/Calibration/CIR/StrongHolder.lean) établit le théorème 2(ii) pour une loi initiale jointe avec $\mathbb E[e^{X_0}+Y_0]<\infty$ et $Y_0\ge0$. Les hypothèses sur la corrélation sont celles de la comparaison forte. On obtient (1.4) et la réalisation forte à loi fixée dans chaque convention admissible. L’hypothèse (T) n’intervient pas.

## Une cible sans dérivée temporelle mesure (proposition 2)

[**Wave.proposition_two**](../LSV/Calibration/CIR/WaveObstruction.lean) construit pour chaque $0\le s<1$ un coefficient vérifiant (H), une loi de prix et ses densités à toutes les dates. Le log-prix initial est normal centré réduit. Pour $s>0$ la dérivée spatiale du coefficient est uniformément $s$-höldérienne.

La construction emploie une onde de fréquence croissante près de $t=1/2$. Pour $u=(t-1/2)_+$, on prend deux entiers $m,b$ tels que $ms\le b\le m-2$. Pour $u>0$, le potentiel est
$$
H(t,x)=u^{3m+b}\xi(x)\cos\!\left(x/u^m+u^{1-2m}\right),
$$
avec une coupure égale à un sur $[-1,1]$. Il est nul pour $u=0$. En notant $D=\partial_{xx}+\partial_x$ et $q_0$ la [référence gaussienne](../LSV/Calibration/CIR/WaveGaussian.lean), on pose $q=q_0+aDH$ et on définit la variance par le quotient $(q_0+2a\partial_t H)/q$ pour $a>0$ assez petit. La [régularité des deux perturbations](../LSV/Calibration/CIR/WaveFields.lean), la [positivité](../LSV/Calibration/CIR/WavePerturbation.lean) et l’[équation intégrée du prix](../LSV/Calibration/CIR/WaveEquation.lean) sont vérifiées séparément.

Sur $[1/4,3/4]\times[-1,1]$, les [tests](../LSV/Calibration/CIR/WaveProbe.lean) ont une norme uniforme au plus un. Leur action sur $DH$ après dérivation temporelle du test est [minorée par $1/(36r)-C$](../LSV/Calibration/CIR/WaveBlowup.lean) lorsque $r$ tend vers zéro. La partie gaussienne donne une contribution bornée. Cela exclut toute représentation locale par une différence de deux mesures finies. L’obstruction porte sur la régularité de la référence et reste compatible avec le théorème 2(ii).

## Le terme de prix peut diverger à énergie bornée (proposition 3)

[**Wave.proposition_three**](../LSV/Calibration/CIR/LayerObstruction.lean) donne, pour chaque $0<\nu<1$, une seule cible et une seule suite $p_n=q u_n$. Les densités jointes sont normalisées et ont la bonne marginale de prix à chaque date. Les [bornes conditionnelles](../LSV/Calibration/CIR/LayerSections.lean) sur les moments positifs, l’entropie absolue relative au poids $y^{\nu-1}$ et les deux termes de (1.4) sont uniformes en $n,t,x$. Pourtant pour chaque $m\ge 0$ réel, y compris les exposants $m\ge 2$ de la proposition, on a
$$
-\frac12\int_0^1 t^m\int_{\mathbb R} G\,\partial_x\log M_n\,dx\,dt\longrightarrow+\infty .
$$

La preuve reprend la cible oscillante de la proposition 2 avec $b=0$ et un ordre de fréquence $k$ tel que $k(1-\nu)\ge4$. À l’échelle $r=1/(n+16)$, on pose $\delta=r^k$, $\alpha=\delta^{(1-\nu)/2}$ et $d=(\alpha\delta^\nu/8)\,\mathrm{probe}_r$. La fonction
$$
\phi_\delta(y)=e^{-(1/\delta-1)y}-\delta^{\nu+1}
$$
a une [intégrale nulle contre $y\pi(y)$](../LSV/Calibration/CIR/LayerGamma.lean) pour $\pi$ gamma de forme $\nu$ et de taux un. Son intégrale contre $\pi$ vaut $\delta^\nu(1-\delta)$. Ainsi
$$
u_n=\pi e^{-d}\left(1+\frac{e^d-1}{\delta^\nu(1-\delta)}\phi_\delta\right)
\quad\text{et}\quad M_n=\nu e^{-d}.
$$
Cette [identité exacte](../LSV/Calibration/CIR/LayerLaw.lean) évite un développement asymptotique du logarithme. La compensation $(\alpha/\delta)^2\delta^{\nu+1}=1$ borne [l’énergie](../LSV/Calibration/CIR/LayerEnergy.lean). La [preuve de divergence](../LSV/Calibration/CIR/LayerDivergence.lean) utilise [le flux $G=\partial_x(aq)+aq$ et la vraie moyenne](../LSV/Calibration/CIR/LayerPrice.lean). Aucune équation d’évolution jointe n’est imposée à cette suite. Cela limite les estimations disponibles à partir des seules énergies spatiales et des moments.

## Deux marginales exactes et trois critères en défaut (proposition 4)

[**Coupling.proposition_four**](../LSV/Calibration/CIR/CouplingTheorem.lean) construit explicitement, pour $0<\nu\le1$, une famille satisfaisant (1.3) et les bornes de moments, avec $\nu/2\le M\le 2\nu$. La variance locale est unitaire et la corrélation nulle. La [densité gamma stationnaire](../LSV/Calibration/CIR/CouplingGamma.lean) $\pi$ a pour taux un et pour forme $\nu$. À toute date, [les deux marginales](../LSV/Calibration/CIR/CouplingLaw.lean) sont exactement $\pi$ et la gaussienne de moyenne $-t/2$ et de variance $1+t$. Les moments d’ordre $p>-\nu$ sont calculés explicitement.

La preuve localise les oscillations en temps près de $1$. Pour $15/16<t<1$, posons $s=1-t$ et $\delta=s^2$. Une coupure lisse $\xi$ vaut un sur $[-1/2,1/2]$ et s’annule hors de $[-1,1]$. On définit
$$
f(t,x)=\xi(x/(2\delta))^2(2+\sin(x/s^3)),\qquad
c=(f-Q_tf)/64,\qquad u=(1-c)\pi+c\pi_\delta ,
$$
où $\pi_\delta$ est la loi de $\delta Y$ pour $Y$ de densité $\pi$. Aux autres dates, $u=\pi$. Le [centrage](../LSV/Calibration/CIR/CouplingCentre.lean) préserve la marginale du facteur. Même lorsque $c$ est négatif, la [minoration de la densité relative](../LSV/Calibration/CIR/CouplingRatio.lean) tient jusqu’à $\nu=1$. Après [dérivation des racines](../LSV/Calibration/CIR/CouplingRoots.lean), le surcoût horizontal est au plus d’ordre $1/\delta$ sur une bande de longueur $4\delta$. L’[énergie](../LSV/Calibration/CIR/CouplingIntegrated.lean) et l’[entropie absolue](../LSV/Calibration/CIR/CouplingEntropy.lean) intégrées en prix sont donc uniformément bornées.

Les trois échecs concernent le même compact $[1/2,1]\times[-1,1]$.

* Sur un rectangle de volume $2d^3$, pour $r=8(1+\mathrm{bonus}(\nu))d^2$ assez petit, l’erreur compensée est au moins $1/512$. Cela [exclut (C) sur toute suite et (8.5) pour tout exposant positif](../LSV/Calibration/CIR/CouplingMass.lean).
* Un [test sinusoïdal](../LSV/Calibration/CIR/CouplingTest.lean) donne une minoration de la forme $c_\nu d^3\le C_\nu U+256d^6 V$ pour toute approximation absolument continue en prix. Le [choix de $d^3$ proportionnel à $1/(1+V)$](../LSV/Calibration/CIR/CouplingObstruction.lean) donne une borne strictement positive sur $U(1+V)$, ce qui exclut (8.1).

Enfin, une [fonction test lisse à support compact](../LSV/Calibration/CIR/CouplingObservation.lean) détecte un [saut du moment joint à $t=15/16$](../LSV/Calibration/CIR/CouplingEvolution.lean), même après modification sur un ensemble de dates de mesure nulle. La famille ne résout donc pas l’équation jointe. Cette distinction est essentielle pour la portée du contre-exemple.

## Sommation du critère dynamique (§10.4 et §10.6)

[**Dynamic.Tuning.uniform_of_estimates**](../LSV/Calibration/CIR/DynamicReduction.lean) donne $\sup_k N_k<\infty$ à partir de l’inégalité signée (10.1), d’un budget pour le terme régulier et des estimations locales avec l’identité de transfert. L’énoncé précise les entrées analytiques à démontrer pour les lois approchées.

La [borne du quotient régulier](../LSV/Calibration/CIR/DynamicRegular.lean) utilise le second moment et le moment inverse de $L$. Sous (10.16), [Dynamic.dispersion](../LSV/Calibration/CIR/DynamicDispersion.lean) donne $M/L\le1+cM$ et $E_{\widehat u}w^2\le2cL$. Pour la partie singulière, le [contrôle de la masse d’un niveau](../LSV/Calibration/CIR/DynamicBudget.lean) et l’[inégalité de produit](../LSV/Calibration/CIR/DynamicPair.lean) permettent de tester (10.11) et (10.12) contre les dérivées de (10.9). La [somme des quatre contributions](../LSV/Calibration/CIR/DynamicTransfer.lean) donne (10.15).

Pour le facteur de flux $B^w$, on choisit $p_*>2w$ avec $w=1$ ou $w=1/2$. La [résolution](../LSV/Calibration/CIR/DynamicScale.lean) est $\ell=c(r/B)^{1/2+\eta}$. Ainsi $\ell\sqrt{B/r}=c(r/B)^\eta$. Les [exposants](../LSV/Calibration/CIR/DynamicExponents.lean) donnent une série sommable dans les deux indices, indépendamment du nombre de niveaux actifs. La [sommation](../LSV/Calibration/CIR/DynamicSeries.lean) précède l’[absorption](../LSV/Calibration/CIR/DynamicSummation.lean) de la puissance sous-linéaire de $N$. Le seul télescopage exigé concerne les sommes signées.

## Règle de chaîne homogène (§10.2, lemme 6)

Le [lemme 6](../LSV/Calibration/CIR/ChainLog.lean) donne (10.7) sous la forme intégrée. Pour $P=P_r$, $Q=P_1$ et $B=P/Q$, le coefficient du terme en temps est
$P\alpha(B)+Q\beta(B)=P f(\log B)$, où $\alpha(z)=f(\log z)+f'(\log z)$ et $\beta(z)=-z f'(\log z)$. Le flux $F_r$ est apparié avec $-\partial_x(\psi\alpha(B))$ et $F_1$ avec $-\partial_x(\psi\beta(B))$. Cette écriture conserve les deux termes de produit de (10.7).

Les [équations des deux masses](../LSV/Calibration/CIR/ChainRule.lean) sont testées contre des bosses en prix. Les [représentants en temps](../LSV/Calibration/CIR/ChainTime.lean) peuvent s’annuler ensemble. Le [prolongement homogène](../LSV/Calibration/CIR/ChainCone.lean) reste lipschitzien au sommet du cône. Sur chaque section, le [rapport des moyennes](../LSV/Calibration/CIR/ChainRatio.lean) reste dans l’intervalle des valeurs du rapport. Les [hypothèses locales](../LSV/Calibration/CIR/ChainConvergence.lean) regroupent le contrôle des accroissements de $B$ par une énergie intégrable, la positivité continue du poids $S_1$ en prix et le coût $\int F_i^2/S_1$ sur le compact élargi.

La démonstration remplace la différence de moyennes du texte par une [convolution adjointe](../LSV/Calibration/CIR/ChainAdjoint.lean). La [borne pondérée](../LSV/Calibration/CIR/ChainCost.lean) utilise la longueur des fenêtres et Fubini. On identifie ensuite la [limite faible des dérivées](../LSV/Calibration/CIR/ChainLimit.lean) en testant sur des intervalles. La minoration de $S_1$ sur une section suffit à cette étape. La [domination en temps](../LSV/Calibration/CIR/ChainFlux.lean) utilise le coût pondéré, sans minimum uniforme ni dérivée de $P_1$.

## Approximation du logarithme (§10.3, lemme 7)

Le [lemme 7](../LSV/Calibration/CIR/LogApproximation.lean) construit $b_\ell$ pour tout $0<\ell\le1$. Le [cadre scalaire](../LSV/Calibration/CIR/LogEquation.lean) est une densité lisse strictement positive $q$ et un flux continu $G$ vérifiant $q_t=G_x$. Pour $P>2$, on prend un entier $N\ge4P$. L’entrée quantitative est une borne d’intégrale commune, pour la mesure temporelle choisie et la mesure de Lebesgue en prix, sur un majorant continu de $q$, de $q|q_x/q|^N$ et de $q|G/q|^N$. Pour le prix du papier, $G=qJ/2$. La sortie donne (10.9), y compris pour $\epsilon_0=0$, et [fournit les champs du critère de sommation](../LSV/Calibration/CIR/DynamicTransfer.lean).

La preuve emploie une autre approximation. On lisse en espace aux rayons $\ell 2^{-4n}$ avec une [bosse à la puissance $N$](../LSV/Calibration/CIR/LogKernel.lean). On prend les logarithmes des moyennes normalisées. On ajoute au premier logarithme les écarts successifs après [suppression lisse des petits écarts](../LSV/Calibration/CIR/LogCorrection.lean), de seuil $\ell 2^{-n}$. La [somme est localement finie](../LSV/Calibration/CIR/LogBlend.lean) et l’erreur totale est au plus $2\ell$.

La [borne par quatre intervalles](../LSV/Calibration/CIR/LogCover.lean) contrôle les moyennes rapportées à la masse locale, même si la densité tend vers zéro. L’[équation en flux](../LSV/Calibration/CIR/LogEquation.lean) et une [inégalité de Young](../LSV/Calibration/CIR/LogYoung.lean) donnent les dérivées à rayon fixé. Un [grand écart](../LSV/Calibration/CIR/LogSignal.lean) impose un grand coût local du score. Cette implication permet de [sommer les dérivées](../LSV/Calibration/CIR/LogRates.lean) sous une [majorante intégrable](../LSV/Calibration/CIR/LogEnvelope.lean).

### Uniformité par rapport à la régularisation

Le [théorème uniforme](../LSV/Calibration/CIR/LogFamily.lean) prend comme entrées des cibles lisses de mêmes bornes dans (H), leurs densités classiques et l’équation du prix. Il fournit un entier $N\ge4P$. Pour chaque $m\ge N/2$, la même constante vaut pour toutes ces cibles et toutes les lois initiales. Le [flux est celui de l’équation du prix](../LSV/Calibration/CIR/LogPriceFlow.lean), $G=((a_x+a)q+aq_x)/2$. Le moment nécessaire est déduit de la [sommation sur les bandes](../LSV/Calibration/CIR/LogBands.lean) pour le [poids temporel $t^m$](../LSV/Calibration/CIR/LogWeight.lean). La [preuve du score de la V5](../LSV/Calibration/V5/ScalarBands.lean) rend désormais explicite la dépendance commune en les constantes de (H), depuis les [bornes de transition](../LSV/Calibration/V5/ScalarTransition.lean) et l’[estimation intérieure](../LSV/Calibration/V5/ScalarInterior.lean).

## Approximation du logarithme pour les poids du lemme 5 anglais

[LogApprox.lemma_five](../LSV/Calibration/CIR/LogLemmaFive.lean) établit (55) pour $P>2$, $m>P+2$ et $\epsilon_0>0$. Le résultat [sparse_uniform](../LSV/Calibration/CIR/LogLemmaFive.lean) permet même $m\ge P+1$ et $\epsilon_0=0$ pour les densités classiques. Les fonctions $b_\ell$ et $e_\ell=\log q-b_\ell$ sont lisses sur $(0,T)\times\mathbb R$. La borne uniforme du reste est $2\ell$. Les deux intégrales de puissance $P$ portent sur $|\partial_x e_\ell|$ et $\ell^{1+\epsilon_0}|\partial_t b_\ell|$ sous $t^m q\,dt\,dx$.

La preuve choisit $k=\lceil 2P+1\rceil$ et [retient](../LSV/Calibration/CIR/LogSparse.lean) les rayons $\ell 2^{-4kn}$ en gardant le seuil de correction $\ell 2^{-n}$. La [comparaison locale des moyennes](../LSV/Calibration/CIR/LogSparseSignal.lean) reste valable entre deux rayons successifs. Le [contrôle des dérivées](../LSV/Calibration/CIR/LogSparseDerivatives.lean) coûte alors une puissance $2+2/k$ de l’enveloppe. Comme $(2+2/k)P\le k$ et $k/2\le m$, le [moment d’ordre $k$](../LSV/Calibration/CIR/LogSparsePower.lean) suffit à [intégrer les deux termes](../LSV/Calibration/CIR/LogSparseSplit.lean). Le client `CIRClient.logarithm_test` vérifie $P=5$, $m=8$ et $\epsilon_0=0$.

## Bilan signé après la limite en rang (§10.1)

Pour chaque cible fixée, [**Sequence.Limit.signed_energy**](../LSV/Calibration/CIR/SignedInequality.lean) donne, pour tout $\varepsilon>0$, deux dérivées faibles telles que
$$
 \delta(N-1)\le C_{\mathrm{fixe}}
  + c_{\mathrm{chaleur}}\int q M\,dt\,dx
  + \int \beta\log M\,dQ + \varepsilon.
$$
Ici $\delta>0$ est choisi avec $4\delta$ au plus égal à la constante de coercivité. Les [coûts fixes](../LSV/Calibration/CIR/SignedBalance.lean) incluent la donnée initiale, la minoration de l’énergie et le carré du score **spatial**. Le [bilan terminal](../LSV/Calibration/CIR/SignedHorizon.lean) garde le signe de la source.

La [mesure pondérée](../LSV/Calibration/CIR/SignedLaw.lean) est exactement $dQ=t^m q\,dt\,dx$. La [borne logarithmique](../LSV/Calibration/CIR/SignedLog.lean) et la [convergence contre tout test de carré intégrable](../LSV/Calibration/CIR/SignedLimit.lean) permettent de passer à la limite contre $\beta$ [sur une sous-suite](../LSV/Calibration/CIR/SignedExtraction.lean). La norme de $\beta$ ne figure pas dans le membre de droite. Le [coût total](../LSV/Calibration/CIR/SignedEnergy.lean) vaut $N=1+\int(X+I)\,dQ$. La [nouvelle extraction](../LSV/Calibration/CIR/SignedTail.lean) conserve la densité et toute la courbe de lois.

## Uniformité de (10.1) en la cible

[**Quadratic.uniform**](../LSV/Calibration/CIR/QuadraticConstruction.lean) construit les solutions utilisées au début du §10. Pour $m\ge 2$ entier, les constantes $B,J>0$ sont choisies avant la cible régularisée. On obtient
$$
 N_k\le B+J\int \beta_k\log M_k\,dQ_k .
$$
Cette écriture distingue les deux constantes pour préserver le signe de l’intégrale. La [construction quadratique](../LSV/Calibration/CIR/QuadraticPotential.lean) emploie $2+y^2$ pour assurer $U(y)\ge 1+y$. La constante ajoutée à $1+y^2$ laisse les dérivées et la loi de Gibbs normalisée inchangées.

La [borne scalaire commune](../LSV/Calibration/CIR/RegularizedTarget.lean) utilise la même ellipticité et la même constante de Lipschitz. La dérivée seconde faible de chaque cible a une borne propre. Celle-ci sert à construire le score en temps. Elle n’entre pas dans [les deux constantes](../LSV/Calibration/CIR/InitialInequality.lean).

La [transformée de Laplace du facteur](../LSV/Calibration/CIR/FactorTransform.lean) découle directement de l’équation jointe des lois construites. On enlève les [coupures spatiales](../LSV/Calibration/CIR/FactorColumns.lean) puis on teste le long de la [diagonale temporelle](../LSV/Calibration/CIR/FactorMoving.lean). La [seconde différence de la transformée](../LSV/Calibration/CIR/FactorSquare.lean) contrôle le second moment sans le supposer fini à temps positif. Les [bornes intégrées](../LSV/Calibration/CIR/FactorBudget.lean) ne dépendent que de la loi initiale, des paramètres CIR et de l’horizon.

## Séparation des termes logarithmiques (§10.1)

Pour la [loi conditionnelle](../LSV/Calibration/CIR/DynamicFields.lean), on pose $L=E_u[y/(1+y)]$. L’hypothèse (M) est exactement $\int L^{-p}\,dQ\le K N$. Pour $p>2$ et un entier $m$ au moins égal à l’exposant de Hölder choisi dans la sommation, [la borne (10.2)](../LSV/Calibration/CIR/DynamicQuotient.lean) donne
$$
 \int (1+J^2) M/L\,dQ\le C N^{1/p}\le\varepsilon N+C_\varepsilon .
$$
Ici $J$ est le flux scalaire normalisé, $2q_t=\partial_x(qJ)$. Les constantes dépendent des bornes communes de la cible. La preuve utilise le [second moment de la moyenne](../LSV/Calibration/CIR/DynamicSecond.lean) et les [moments du flux](../LSV/Calibration/CIR/DynamicHigh.lean).

Pour chaque multiplicateur mesurable $0\le b\le B$, la [dérivée en prix](../LSV/Calibration/CIR/DynamicDerivative.lean) de $S_b=\int b h^2\,dy$ est $2\int b h h_x\,dy$ et [son carré](../LSV/Calibration/CIR/DynamicMass.lean) est au plus $B S_b X$. Le choix $b=1/(1+y)$ donne $S_b=L/M$. On teste l’[équation du score](../LSV/Calibration/CIR/DynamicParts.lean) avec $\log(\delta+S_b)$, puis on [retire la régularisation](../LSV/Calibration/CIR/DynamicRemoval.lean). La [séparation](../LSV/Calibration/CIR/DynamicSeparation.lean) donne
$$
 \int\beta\log M\,dQ = R-A,\quad
 R=\tfrac12\int J\frac{\partial_x S_b}{S_b}\,dQ,\quad
 A=\int\beta\log(1/L)\,dQ .
$$
Ainsi $|R|\le\varepsilon N+C_\varepsilon$. La partie $A$ est celle qui fait intervenir les couches du §10.4.

## Masses compensées et rapports (§10.2 et §10.4)

La [primitive explicite](../LSV/Calibration/CIR/SmoothPrimitive.lean) est $\tau(x)=(1-x/3)(1-\mathrm{step}(x))$, avec une transition lisse croissante de 0 à 1 entre 1 et 2. La coupure $1-\tau(x)-x\tau'(x)/\nu$ est linéaire près de zéro et vaut un au-delà de deux. On l’évalue en $x=y/r$. Pour $r=1$, on prend séparément $y/(1+y)$ comme dans le texte.

L’[identité de compensation](../LSV/Calibration/CIR/SmoothBalance.lean) intègre le produit de $\tau(y/r)$ et de $yu(y)$ sans condition de trace au bord. La [borne d’erreur](../LSV/Calibration/CIR/SmoothError.lean) conserve la masse conditionnelle $U_r$ de $0<y\le 2r$. On pose $U_1=1$. Pour chaque profil, [les deux inégalités](../LSV/Calibration/CIR/SmoothDifference.lean) donnent
$$
 |L_{r/2}-L_r|\le C_\nu\sqrt{r(1+I)U_r},\qquad
 |L_{r/2}-L_r|\le C_\nu U_r L_r .
$$
Le [passage aux sections physiques](../LSV/Calibration/CIR/DynamicProfiles.lean) prouve (10.4) avec la dérivée de (10.1). En prix, [le rapport](../LSV/Calibration/CIR/DynamicRatios.lean) $B_r=L_r/L=S_r/S_1$ vérifie [la borne (10.3)](../LSV/Calibration/CIR/DynamicGradient.lean). L’intégrabilité du coût de (10.2) permet la [dérivation du logarithme](../LSV/Calibration/CIR/DynamicPositive.lean) par facteur intégrant.

À cible fixée, $L_r\log B_r$ tend vers $\log(1/L)$ dans $L^2(Q)$. Le [télescopage](../LSV/Calibration/CIR/DynamicTelescope.lean) vaut donc après intégration contre le score en temps. Le même module prouve (10.10) sur tout ensemble où $B\le c B_r$.

## Poids de bord et localisation de la densité (§10.4)

Le [poids de bord](../LSV/Calibration/CIR/DynamicBoundary.lean) est $\omega_r=\sqrt{\max(U_r,V_r)}$ où $V_r$ est la masse de la même fenêtre sous la loi biaisée. Il appartient à $[0,1]$. Pour $m\ge\nu$,
$$
 \int\omega_r^2\,dQ\le C r^{\min(1/2,\nu/2)} .
$$
En effet, [les deux masses](../LSV/Calibration/CIR/DynamicBiased.lean) sont majorées par $\sqrt r + \mathbb{P}(Y_t<4\sqrt r\mid X_t=x)$. La [désintégration à temps fixé](../LSV/Calibration/CIR/DynamicWindow.lean) identifie l’intégrale en prix et la [borne de petite boule](../LSV/Calibration/CIR/DynamicBall.lean) est appliquée à la transition CIR de la solution.

Pour chaque rayon, la [partition lisse](../LSV/Calibration/CIR/BinPartition.lean) est une différence de transitions translatées, avec le premier intervalle prolongé vers la gauche. La [somme finie](../LSV/Calibration/CIR/DynamicBins.lean) reconstitue exactement l’incrément du logarithme, puis la somme sur les rayons converge vers $A$. Sur le [support actif](../LSV/Calibration/CIR/DynamicSupport.lean), $B^p\le (3C_\nu)^p L^{-p}$. La [borne (10.11)](../LSV/Calibration/CIR/DynamicDensity.lean) porte sur $D_{r,B}/q$ avec la majorante commune $\sqrt{1+I+X+J^2}$. Sa norme au carré est contrôlée par $C N$ sous (10.2).

## Flux et sources des couches (§10.2 et §10.4)

Le [flux normalisé](../LSV/Calibration/CIR/DynamicFlow.lean) est construit avec $Z_r=\int\theta_r h^2\,dy$ et la [dérivée centrée](../LSV/Calibration/CIR/DynamicCentered.lean) $2\int(\theta_r-1)hh_x\,dy$. Sa distance à $J/2$ est contrôlée par le [poids de bord](../LSV/Calibration/CIR/DynamicFlowError.lean). La [source normalisée](../LSV/Calibration/CIR/DynamicReaction.lean) est l’espérance conditionnelle du générateur CIR appliqué à $\theta_r$. Une [intégration en facteur](../LSV/Calibration/CIR/SmoothWork.lean) contre le profil donne l’expression en score vertical. Ces deux champs vérifient (10.6).

Pour la différence entre rayons consécutifs, on contrôle les [variations des coefficients](../LSV/Calibration/CIR/DynamicCoefficients.lean) de la règle de chaîne en fonction des masses conditionnelles. On en déduit [la borne de flux (10.12)](../LSV/Calibration/CIR/DynamicFlowJump.lean). Dans la source, la [compensation du dénominateur](../LSV/Calibration/CIR/DynamicCancellation.lean) donne, en notant $F_r$ le flux avant division par $q$,
$$
 \left|\frac{F_r-B_r F_1}{q}\,\partial_x\log B_r\right|
 \le C\sqrt{B_r/r}\left(1+I+X+(1+J^2)M/L\right).
$$
La [borne intégrée (10.13)](../LSV/Calibration/CIR/DynamicSource.lean) en résulte pour la différence des sources. Le [théorème uniforme](../LSV/Calibration/CIR/DynamicEstimates.lean) réunit les six estimations de la sommation sous (M), pour toute la famille de cibles et tous les indices. Ces inégalités portent sur les expressions explicites de (10.5) et (10.7). La vérification des équations en distributions est détaillée ci-dessous.

## Budgets locaux pour la règle de chaîne

Pour $0<c<d\le T$, [terms](../LSV/Calibration/CIR/DynamicTerms.lean) donne l’intégrabilité de $P_r,F_r,R_r$ sur $[c,d]\times\mathbb R$. L’hypothèse utilisée est l’intégrabilité de $(1+J^2)M/L$ sous la loi pondérée, obtenue en (10.2). Les [représentants](../LSV/Calibration/CIR/DynamicRepresentatives.lean) de $B_r$ et $S_1$ résultent de l’intégration des dérivées logarithmiques avec une constante mesurable. Cela donne des sections continues pour presque toute date et une version mesurable sur le produit.

Dans [anchor_cost](../LSV/Calibration/CIR/ChainAnchor.lean), on fixe le point $z$ et on applique Cauchy–Schwarz à la dérivée de $x\mapsto\sqrt{S_1(x)}(B_r(x)-B_r(z))$. La [majoration](../LSV/Calibration/CIR/DynamicAnchor.lean) du carré de cette dérivée par $C_r X$ ne fait intervenir aucune dérivée de $P_1$. L’estimation [estimate_eight](../LSV/Calibration/CIR/DynamicEight.lean) donne l’intégrabilité locale de $F_r^2/S_1$, par la borne de $q$ et le contrôle de l’énergie. Ainsi **chain_budget** vérifie les deux budgets du lemme 6 avec le même majorant des accroissements pour les flux $F_r$ et $F_1$.

## Bilan temporel des masses et règle de chaîne sur la loi construite

L’[extension verticale](../LSV/Calibration/CIR/TensorExtension.lean) modifie $y/(1+y)$ uniquement à gauche du bord. Le [calcul du générateur](../LSV/Calibration/CIR/TensorAction.lean) est effectué sur le produit d’un test de prix, de cette fonction ou d’une coupure dyadique, et d’une troncature compacte. Les [limites dominées](../LSV/Calibration/CIR/TensorLimits.lean) utilisent l’intégrabilité des quatre caractéristiques de la loi jointe. [Tensor.temporal](../LSV/Calibration/CIR/TensorBalance.lean) fournit ainsi le représentant absolument continu sur $[0,T]$ pour tout test de prix lisse à support compact.

La [désintégration](../LSV/Calibration/CIR/DynamicSlices.lean) et le [calcul sur les fibres](../LSV/Calibration/CIR/DynamicGenerator.lean) identifient l’intégrale du générateur. Pour le terme d’ordre deux, on dérive le produit $a q Z_r$ avec $Z_r=\int\theta_r h^2$. La dérivée en prix de $M$ n’intervient pas. Le terme mixte donne le signe négatif dans $F_r$.

Pour chaque test $u$, [balance_five](../LSV/Calibration/CIR/DynamicBalance.lean) établit sur toute bande positive
$$
\frac{d}{dt}\int u P_r=\int u R_r-\int u' F_r.
$$
La [comparaison des deux masses](../LSV/Calibration/CIR/DynamicTrace.lean) après lissage vaut à chaque date, même si la densité jointe n’est identifiée que presque partout. Les [équations et la règle de chaîne](../LSV/Calibration/CIR/DynamicEquations.lean) en découlent pour toute fonction lisse de $\log B_r$ et les tests du lemme 6. Dans cette formulation, la dérivée spatiale porte sur le produit du test et du coefficient.

## Identité signée pour deux échelles voisines

Le [calcul des coefficients](../LSV/Calibration/CIR/DynamicWitness.lean) donne, en notant $\kappa_f=f'+f''$ évalué en $\log B_r$,
$$
\partial_x\alpha=\kappa_f\partial_x\log B_r,\qquad
\partial_x\gamma=-B_r\kappa_f\partial_x\log B_r.
$$
Ici $\gamma$ désigne le second coefficient du lemme 6 pour le distinguer du score temporel. Les [produits avec les flux](../LSV/Calibration/CIR/DynamicProduct.lean) sont intégrables séparément à échelle fixée. Le [regroupement](../LSV/Calibration/CIR/DynamicAction.lean) conserve la différence $F_r-B_r F_1$ dans la source.

Pour les champs normalisés $D,F,R$ des estimations (10.11) à (10.13), [adjacent_balance](../LSV/Calibration/CIR/DynamicIncrement.lean) établit, sur chaque bande intérieure et pour les tests du type [Pulse](../LSV/Calibration/CIR/ChainPulse.lean),
$$
\iint q\,\bigl((\partial_t\psi)D+\psi R-(\partial_x\psi)F\bigr)\,dx\,dt=0.
$$
Les trois champs sont aussi intégrables sous $t^m q\,dt\,dx$ sur tout l’horizon.

## Borne uniforme du théorème 4 sous (M)

[**conditional_energy**](../LSV/Calibration/CIR/DynamicEnergy.lean) donne, pour $p_*>2$, un seuil pour $m$ fixé avant le marché, la loi initiale et la régularisation. On peut prendre $m\ge\max(\nu,2P)$, avec $P$ l’exposant choisi par [tuning](../LSV/Calibration/CIR/DynamicExponents.lean). La construction fournit deux constantes $B,J>0$ dans $N\le B+J\,\mathrm{signed}$. Pour tout $K$, il existe alors une constante commune aux constructions vérifiant cette inégalité, [la condition (M)](../LSV/Calibration/CIR/DynamicFields.lean) avec constante $K$ et [l’hypothèse classique](../LSV/Calibration/CIR/LogPriceFlow.lean) pour la référence. La borne sur la dérivée seconde de la cible peut dépendre de l’indice de régularisation.

Le [score temporel](../LSV/Calibration/CIR/DynamicClassical.lean) est identifié presque partout avec $\partial_t\log q$. Pour le reste $e=\log q-b_\ell$, on teste l’équation des différences par $t^m e$ multiplié par deux coupures temporelles et une coupure spatiale. La [variation totale](../LSV/Calibration/CIR/GateVariation.lean) du poids temporel tronqué est majorée par $2T^m$. Le [terme aux extrémités](../LSV/Calibration/CIR/DynamicEndpoint.lean) ne demande ainsi aucune trace temporelle de la masse conditionnelle. La dérivée de la coupure spatiale tend uniformément vers zéro. Le [passage à la limite](../LSV/Calibration/CIR/DynamicRemovalTest.lean) donne le [transfert](../LSV/Calibration/CIR/DynamicResidual.lean) avec erreur $C\ell(1+|\log r|)$.

Les [données de la sommation](../LSV/Calibration/CIR/DynamicLayerData.lean) en résultent pour les champs construits. En prenant $N_{\rm noyau}=2m$ dans le lemme 7, on obtient [uniform_signed](../LSV/Calibration/CIR/DynamicAbsorption.lean). Pour tout $\varepsilon>0$,
$$
\left|\int \beta\log M\,d\mathcal Q\right|\le \varepsilon N+C_\varepsilon.
$$
Le choix $\varepsilon=1/(2J)$ fournit la borne uniforme en énergie. La condition (M) demeure une hypothèse du critère.

## Borne du théorème 4 à partir de l’équation faible du prix

[**energy_under_M**](../LSV/Calibration/CIR/InteriorEnergy.lean) lève l’hypothèse de régularité classique de la densité. Pour les cibles régularisées dont la dérivée seconde faible en prix est bornée, la construction fournit (10.1) avec des constantes communes. Dès que (M) vaut avec une constante commune, les énergies sont uniformément bornées. Le seuil en $m$ est inchangé.

Sur $[c,d]$ avec $c>0$, les [identités faibles](../LSV/Calibration/CIR/InteriorPrice.lean) donnent $\partial_t q=\beta q=\partial_x(qJ/2)$. Après prolongement par zéro et convolution en temps et prix à un rayon inférieur à $c$, [l’équation](../LSV/Calibration/CIR/InteriorEquation.lean) est classique sur $(2c,d-c)$. L’[inégalité de tangente](../LSV/Calibration/CIR/InteriorJensen.lean) contrôle les deux moments d’ordre $2m$ de la densité régularisée. Sur le support du noyau, la date d’évaluation est au plus le double de la date intégrée. Le [coût pondéré](../LSV/Calibration/CIR/InteriorCost.lean) est donc majoré par $2^m$ fois la borne initiale.

On choisit d’abord les [coupures](../LSV/Calibration/CIR/InteriorTruncation.lean) puis le rayon de convolution. La [convergence uniforme locale](../LSV/Calibration/CIR/InteriorUniform.lean) et la stricte positivité permettent de comparer $q$ à la densité lissée $Q$ sur la boîte retenue. La convergence $L^1$ de la dérivée temporelle donne alors [celle du quotient](../LSV/Calibration/CIR/InteriorError.lean) $\partial_t Q/Q$ vers $\beta$ sur cette boîte pour la mesure pondérée. Les erreurs provenant de la troncature du terme signé, de la dérivée de la coupure de prix et du changement de quotient coûtent chacune au plus $\ell$. Le [transfert](../LSV/Calibration/CIR/InteriorPair.lean) ajoute ces trois erreurs au coût des extrémités. Les [résolutions uniformes](../LSV/Calibration/CIR/InteriorResolutions.lean) permettent ensuite la même sommation et la même absorption.

## Régularisation et extraction au §10.5

[Regularization.select](../LSV/Calibration/CIR/RegularFamily.lean) construit les solutions avant de supposer (M). On peut prendre la moyenne en prix
$$
a_r(t,x)=\frac{1}{r}\int_0^r a(t,x+s)\,ds,\qquad r=2^{-n}.
$$
Elle [conserve les bornes](../LSV/Calibration/CIR/PriceAverage.lean) dans (H) et son erreur uniforme est au plus $Kr$. La [dérivée en prix](../LSV/Calibration/CIR/PriceRegularization.lean) est le quotient des différences de pas $r$. Sa constante de Lipschitz est au plus $2K/r$. La construction quadratique s’applique donc même quand la cible initiale est seulement mesurable en temps.

La [représentation par mélange](../LSV/Calibration/CIR/PriceMixture.lean) fournit des [bornes bilatérales communes](../LSV/Calibration/CIR/FamilyPrice.lean) sur chaque boîte de temps positif et de prix borné. La [coupure scalaire](../LSV/Calibration/CIR/FamilyTail.lean) contrôle les deux queues de prix sans exiger de moment de $|X_0|$. Le [second moment CIR](../LSV/Calibration/CIR/FamilyCompact.lean) contrôle la queue en facteur.

La [borne temporelle](../LSV/Calibration/CIR/FamilyModulus.lean) vaut pour tout test compact lisse. Le [théorème d’extraction](../LSV/Calibration/CIR/FamilyExtraction.lean) donne une courbe continue et une seule sous-suite pour toutes les dates. Le [passage dans l’équation du prix](../LSV/Calibration/CIR/FamilyCalibration.lean) identifie les marginales par unicité. Ces étapes de convergence étroite sont indépendantes de (M).

## Convergence forte et équation jointe au §10.5

Pour $m\ge\max(1,\nu)$, on suppose que les énergies $N_n$ sont uniformément bornées. C’est la conclusion obtenue sous (M). La preuve de [compacité forte](../LSV/Calibration/CIR/FamilyJoint.lean) conserve la sous-suite et la courbe déjà choisies par convergence étroite.

* En facteur, la [variation du profil](../LSV/Calibration/CIR/ProfileVariation.lean) au-dessus de $r$ coûte au plus $(|\nu-1|+1+M+I)/r$. Après prolongement par zéro, on estime la perte de masse dans un seul sens. L’égalité des masses donne la [distance complète](../LSV/Calibration/CIR/TranslationVertical.lean) et fait apparaître la masse sous $r$.
* En prix, on [ordonne les moyennes](../LSV/Calibration/CIR/TranslationDrop.lean) des deux sections. Une moyenne supérieure à $1/s$ est contrôlée par le second moment. Sinon, au-dessus de $r$, on estime la perte par la différence des carrés des racines biaisées, divisée par $rs$. La [borne sur les segments](../LSV/Calibration/CIR/TranslationLines.lean) permet de prendre un pas au plus $(rs^2)^2$. La [variation du prix](../LSV/Calibration/CIR/TranslationPrice.lean) fait intervenir le score spatial.

Sur une boîte de temps positif, le [coût intégré](../LSV/Calibration/CIR/TranslationBudget.lean) des deux translations est d’ordre $r^\nu$ pour $s=r^\nu$. La [tension en prix](../LSV/Calibration/CIR/TranslationTail.lean) contrôle aussi les sections déplacées. La bande initiale de longueur $\delta$ coûte au plus $2\delta$ pour chaque translation. Le [module uniforme](../LSV/Calibration/CIR/FamilyGap.lean) qui en résulte suffit pour la [convolution](../LSV/Calibration/CIR/FamilySmoothing.lean). À rayon fixé, on applique le [lemme de Scheffé](../LSV/Calibration/CIR/FamilySmoothLimit.lean) sur l’espace-temps en réunissant les ensembles de dates exceptionnelles de tous les indices.

La [borne quadratique](../LSV/Calibration/CIR/FamilyWeight.lean) donne ensuite $y p_n\to y p$ dans $L^1$. Le [passage dans le quotient](../LSV/Calibration/CIR/FamilyFlux.lean) utilise la masse exacte de la densité biaisée, sans exiger de borne inférieure uniforme sur la moyenne conditionnelle. Le terme mixte converge par produit des racines des deux flux positifs. On obtient l’[équation jointe](../LSV/Calibration/CIR/FamilyBalance.lean) à toute date pour chaque test lisse compact. La [densité marginale](../LSV/Calibration/CIR/FamilyMarginal.lean) de la courbe limite est celle du prix prescrit. Les densités de prix régularisées convergent dans $L^1$ et, après extraction, presque partout.

## Énergie des racines à la limite au §10.5

Après extraction, $q_n\to q$ presque partout. Sur le support d’un test intérieur, les $q_n$ admettent un minorant strictement positif commun. Pour chacune des deux directions, les [tests divisés par la racine du poids](../LSV/Calibration/CIR/FamilyProbes.lean) convergent donc fortement dans $L^2$ par convergence dominée. Cette preuve utilise la minoration locale et la convergence presque partout.

Les [racines](../LSV/Calibration/CIR/FamilyRoot.lean) se testent grâce à la convergence forte des densités et de leurs versions biaisées. Les [gradients multipliés par la racine du poids](../LSV/Calibration/CIR/FamilyScaled.lean) restent dans une même boule de $L^2$. Leur limite faible donne après division la [dérivée en distributions](../LSV/Calibration/CIR/FamilyEnergy.lean) de la racine limite. Chaque énergie est majorée par la même constante que les $N_n$. En retirant le poids temporel sur $[\delta,T]$, on obtient (1.4) pour la courbe sélectionnée.

## Théorème 4 et construction sur les trajectoires

[Regularization.theorem_four](../LSV/Calibration/CIR/TheoremFour.lean) donne, pour $p_*>2$, un seuil de puissance en temps puis, pour chaque $m$ admissible, une famille explicite de cibles et une solution sélectionnée pour chacune d’elles. Les hypothèses portent sur les bornes du marché, la régularité spatiale de la corrélation, la non-négativité de la variance initiale et l’intégrabilité de $e^{X_0}+Y_0^2$. La condition (M) est imposée **après** cette sélection. Si elle est satisfaite, le théorème donne la borne uniforme, l’extraction, (1.4), l’existence faible calibrée et la réalisation forte de même loi pour chaque convention admissible.

Le type [Reference.Curve](../LSV/Calibration/CIR/PhysicalCurve.lean) sépare les données physiques de la méthode d’approximation. L’[intégrabilité des caractéristiques](../LSV/Calibration/CIR/PhysicalFlux.lean) découle du premier moment. L’équation jointe donne par [superposition](../LSV/Calibration/CIR/CurvePathLaw.lean) une loi sur les chemins continus. La [solution faible](../LSV/Calibration/CIR/CurveWeakSolution.lean) comprend l’EDS, l’espérance conditionnelle, l’occupation nulle du bord, la projection à toute date et le caractère de vraie martingale du prix. La [comparaison](../LSV/Calibration/CIR/CurveStrong.lean) et la [réalisation](../LSV/Calibration/CIR/CurveRealization.lean) s’appliquent à cette loi. [FamilySolution](../LSV/Calibration/CIR/FamilySolution.lean) relie ces résultats à la limite du §10.5.

L’unicité porte sur les solutions de la loi sélectionnée dans la convention fixée. La vérification de (M) pour un marché arbitraire reste une question ouverte dans le texte français.

## Variante du théorème 4 sous dispersion conditionnelle (§10.6)

[Regularization.theorem_four_dispersion](../LSV/Calibration/CIR/TheoremDispersion.lean) abaisse le seuil à $p_*>1$ quand les mêmes approximations vérifient (M) et (10.16). La seconde condition porte sur la densité conditionnelle physique $u$ et exige $\int y^2u(y)\,dy\le c M^2$ presque partout, avec une seule constante $c>0$ pour toute la suite. Les deux constantes sont quantifiées après le choix de la famille.

L’[identité au premier niveau](../LSV/Calibration/CIR/DispersionFibre.lean) donne $Z_1=1-L/M\le cL$ à l’échelle $r=1$, d’indice zéro dans Lean. La borne $M/L\le1+cM$ et le [quatrième moment du flux](../LSV/Calibration/CIR/DispersionBudget.lean) donnent une borne uniforme dans (10.2). La [dérivée de la masse totale](../LSV/Calibration/CIR/DispersionTurn.lean) est nulle. Il en résulte un [facteur $\sqrt L$](../LSV/Calibration/CIR/DispersionFlow.lean) dans le flux à l’échelle un. Sur chaque niveau actif, [l’estimation (10.12)](../LSV/Calibration/CIR/DispersionJump.lean) ne coûte alors que $\sqrt B$. La [sommation et l’absorption](../LSV/Calibration/CIR/DispersionEnergy.lean) donnent la borne d’énergie nécessaire pour appliquer le même passage à la limite qu’au §10.5.

## Texte anglais sur le CIR, unicité à moyenne fixée (§10)

Le [lemme 6 et la proposition 4](../LSV/Calibration/CIR/PrescribedMean.lean) comparent des solutions calibrées dont les lois jointes peuvent être différentes. [SameMean](../LSV/Calibration/CIR/FixedMean.lean) exprime exactement l’égalité des champs $M$ presque partout pour $q(t,x)\,dt\,dx$. La référence scalaire $F$ fixe les données du prix. Chaque concurrent a sa propre courbe, sa densité et sa loi sur les chemins.

Pour le lemme 6, on suppose le critère (78) sur chaque bande. Pour la proposition 4, seule la solution de référence doit vérifier la dissipation (6). L’[égalité des intégrandes d’Itô](../LSV/Calibration/CIR/FixedCash.lean) le long de chaque chemin permet de calculer les deux coefficients avec le même champ. L’[intégrale du coût](../LSV/Calibration/CIR/FixedCharge.lean) ne dépend que de $q$ et $qM$. On peut donc [comparer les trajectoires](../LSV/Calibration/CIR/FixedComparison.lean) sur un même espace filtré complété avant de connaître leurs lois jointes.

La [même application borélienne](../LSV/Calibration/CIR/FixedInput.lean) de l’état initial et des deux browniens restitue toute solution de cette classe. [Determines](../LSV/Calibration/CIR/FixedLaw.lean) identifie la loi conjointe de l’entrée et des trajectoires, ainsi que la loi sur les chemins. La réalisation forte vaut pour chaque convention admissible. Le [théorème 2(i) et le corollaire 1](../LSV/Calibration/CIR/FixedExistence.lean) donnent ces conclusions avec un premier moment du facteur. L’unicité lorsque les champs $M$ diffèrent reste ouverte.

## Texte anglais sur le CIR, premier moment et estimation (44)

Pour deux solutions de mêmes paramètres et de même loi initiale, la [transformée de Laplace identifie la loi du facteur](../LSV/Calibration/CIR/FactorDetermination.lean) à chaque date positive. Les polynômes en $e^{-y}$ distinguent les mesures après transport sur $[0,1]$. Les [quotients de différences à droite](../LSV/Calibration/CIR/FactorFirst.lean) donnent ensuite la [formule exacte](../LSV/Calibration/CIR/FactorFirstBudget.lean)
$$
\mathbb E Y_t=\theta+(\mathbb E Y_0-\theta)e^{-\kappa t}.
$$
Elle vaut pour toute date de $[0,T]$, y compris quand la loi initiale charge zéro.

La [sélection des solutions](../LSV/Calibration/CIR/LinearFamily.lean) fixe un potentiel superlinéaire intégrable pour la loi initiale, puis construit une famille de solutions pour les moyennes spatiales de la cible. [L’estimation (44)](../LSV/Calibration/CIR/LinearConstruction.lean) contrôle leur énergie par $B+J\int t^m(\partial_tq_n)\log M_n$, avec $B,J>0$ indépendants de $n$. Le score temporel de chaque cible lisse suffit pour prendre la limite en rang à $n$ fixé.

[Family.strong](../LSV/Calibration/CIR/LinearFamily.lean) donne l’existence forte et l’unicité à moyenne fixée **si les énergies sont uniformément bornées**, pour $m\ge\max(1,\nu)$. La première puissance de $M$ suffit pour les [translations en prix](../LSV/Calibration/CIR/TranslationCompare.lean). La [loi commune du facteur](../LSV/Calibration/CIR/CommonConfinement.lean) fournit une même borne pour le coût du potentiel, d’où la [convergence forte des densités pondérées par $y$](../LSV/Calibration/CIR/FamilyLinear.lean). La version quadratique reste celle du théorème 4 français.

## Critère direct du corollaire 2 anglais

[Extension.corollary_two](../LSV/Calibration/CIR/DirectCriterion.lean) donne l’existence faible, la dissipation (6), la réalisation forte et l’unicité à moyenne prescrite dès que $\nu>1$, $b>1$, $1/b+1/\nu<1$ et $\mathbb E Y_0^b<\infty$, sous les hypothèses usuelles de la version forte sur le marché et sur le prix initial. Le facteur initial peut être nul. Le cas d’égalité des exposants reste ouvert. Le client Lean applique le résultat avec $\nu=4$, $b=3/2$ et départ en $(0,0)$.

* Pour (82), [la formule de Mellin](../LSV/Calibration/CIR/MellinBound.lean) et [l’intégration en temps](../LSV/Calibration/CIR/MellinTime.lean) contrôlent le moment inverse d’ordre $p<\nu$. Le [potentiel auxiliaire](../LSV/Calibration/CIR/ShiftedPower.lean) $(1+y)^b$ est admissible même pour $1<b<2$. Une [solution témoin](../LSV/Calibration/CIR/ShiftedSequence.lean) et l’[identité des lois du facteur](../LSV/Calibration/CIR/FactorTransfer.lean) suffisent pour le moment positif intégré. On applique [Jensen sur chaque fibre](../LSV/Calibration/CIR/ConditionalPower.lean), puis [l’inégalité à trois exposants](../LSV/Calibration/CIR/DirectExponents.lean). La [borne obtenue](../LSV/Calibration/CIR/DirectBudget.lean) porte sur l’intégrale de $(1+J^2)(1+M)(1+D)$ pour $D=\mathbb E[Y^{-1}\mid X]$.
* Pour (83), soit $B=\int h^2/(y+\varepsilon)$. Les multiplicateurs normalisés $a=M/y$ et $x=1/(B(y+\varepsilon))$ ont même moyenne un sous $h^2\,dy$. L’identité $x-(1-MB)/(\varepsilon B)=(y/\varepsilon)(a-x)$ donne la [contraction des variances](../LSV/Calibration/CIR/ReciprocalVariance.lean). Le [centrage de la dérivée](../LSV/Calibration/CIR/ReciprocalGradient.lean) donne $|\partial_x\log B|^2\le(MD-1)X$.
* La [limite de $B$](../LSV/Calibration/CIR/Reciprocal.lean) vaut $1/M$. L’[intégration par parties et le passage à la limite](../LSV/Calibration/CIR/ReciprocalPairing.lean) donnent $4|\int t^m(\partial_t q)\log M|^2\le C N$ uniformément. L’absorption dans (44) fournit la borne d’énergie de la famille.

## Modèles en coordonnée CIR du texte général anglais (§2.5.5)

Le module [LoadingTransform](../LSV/Calibration/CIR/LoadingTransform.lean) applique l’équation de la [V5](CALIBRATION_V5.md) à des exponentielles tronquées du facteur et établit sa loi de transition pour les trois choix de variance. [Loading.conditional](../LSV/Calibration/CIR/LoadingDates.lean) applique la même version borélienne de l’espérance conditionnelle à **toute date strictement positive**. Pour $g_2>0$, [Loading.initial_iff](../LSV/Calibration/CIR/LoadingDates.lean) donne l’équivalence entre intégrabilité de la variance initiale et $\mathbb E[Y_0^{-1}]<\infty$ sous les hypothèses initiales de la V5.

* [Loading.first_bound](../LSV/Calibration/CIR/LoadingMoments.lean) donne $\mathbb E[Y_t^{-1}]\le 1/(c_t(\nu-1))$ à chaque date positive, avec $c_t=\sigma^2(1-e^{-\kappa t})/(2\kappa)$. On intègre la majoration de la transformée affine, indépendamment de la loi initiale.
* Pour $D_t=g_2^2/Y_t$, $g_2>0$ et $p>0$, [Loading.sharp](../LSV/Calibration/CIR/LoadingMoments.lean) donne $\mathbb E[D_t^p]<\infty$ si et seulement si $p<\nu$. [Loading.uniform](../LSV/Calibration/CIR/LoadingMoments.lean) majore ces moments uniformément pour $0<t\le T$ lorsque $Y_0$ est une constante strictement positive.
* Dans ce dernier cas, [Loading.expected_energy](../LSV/Calibration/CIR/LoadingBracket.lean) donne l’intégrabilité de $\int_0^T ((\sigma/g_2)D_t^{3/2})^2\,dt$ si et seulement si $\nu>3$. [Loading.finite_path](../LSV/Calibration/CIR/LoadingBracket.lean) donne sa finitude trajectorielle presque sûre même en dessous du seuil. Le résultat porte directement sur cette intégrale. Son identification comme crochet du processus transformé demanderait en plus la formule d’Itô pour ce changement de processus.

## Flux du prix et choix des échelles dans le texte anglais sur le CIR

[Morrey.lemma_three_all](../LSV/Calibration/CIR/FluxAllScales.lean) donne les deux estimations du lemme 3 anglais pour **tout** $0<d\le1$, tout réel $P>2$ et tout réel $m\ge P$. La constante est commune aux cibles régularisées, aux lois initiales et aux rayons. Les champs $W,V$ de `AtScale` vérifient $G_d=q W$ et $\partial_x G_d=q V$. Les deux intégrales de (17) sont écrites à la puissance $P$, après division par $d^s$ et $d^{s-1}$ respectivement.

On [choisit](../LSV/Calibration/CIR/FluxInterpolation.lean) un rayon dyadique $r\in[d,2d]$ et un entier $n>P$. Pour chaque erreur normalisée $f$ à cette échelle, l’erreur $g$ à l’échelle demandée vérifie $|g|\le 2|f|$. On intègre $t^m |g|^P\le T^{m-P}2^P(1+|tf|^n)$ contre la [loi d’occupation du prix](../LSV/Calibration/CIR/FluxRealWeight.lean). Cette comparaison couvre aussi $m=P$.

Le [résultat dyadique](../LSV/Calibration/CIR/GainFields.lean) donne les deux estimations de (17) pour les échelles dyadiques, tout entier $m>1$ et $0<s<1$. Les constantes dépendent des bornes communes sur la cible et sa dérivée spatiale höldérienne. La [construction simultanée](../LSV/Calibration/CIR/GainFamily.lean) fournit des versions boréliennes du flux lissé et de sa dérivée, après division par la densité du prix. [estimate_seventeen](../LSV/Calibration/CIR/GainBudget.lean) contrôle les deux moments d’ordre $m$ pour la mesure $t^m q(t,x)\,dt\,dx$.

Si $1/(2+\nu)<s<1$, [Gain.choose](../LSV/Calibration/CIR/GainScales.lean) donne un entier $m>\max(2,\nu)$ et un réel $b$ tels que $bs>\beta$ et $b(1-s)<\eta$, avec $\beta=1/2+\max(1,\nu)/m$ et $\eta=1/2+\nu(1/2-1/m)$. L’échelle de prix d’indice $\lfloor nb\rfloor$ appartient à $[r^b,2r^b]$ pour $r=2^{-n}$. Le client vérifie ce choix pour $\nu=1/2$ et $s=9/20$.

## Théorème 2(ii) anglais et proposition 3

[Extension.theorem_two_ii](../LSV/Calibration/CIR/GainExistence.lean) donne l’existence faible, (6), la réalisation forte et l’unicité **à champ de moyenne conditionnelle fixé** sous (H), (R), (R′), avec $\mathbb E e^{X_0}<\infty$, $Y_0\ge0$ et $\mathbb E Y_0<\infty$. La dérivée en prix de $a$ doit être uniformément $s$-höldérienne pour presque tout temps avec $1/(2+\nu)<s<1$. Le client applique ce théorème à $\nu=1/2$, $s=9/20$, $(X_0,Y_0)=(0,0)$. Aucune estimation sur le score temporel de la cible limite n’est requise.

La [proposition 3](../LSV/Calibration/CIR/GainExistence.lean) établit (45) en valeur absolue, uniformément sur la famille des cibles régularisées. Le [choix reste admissible](../LSV/Calibration/CIR/GainThreshold.lean) quand on augmente la puissance entière $m$. Voici les étapes du passage de (44) à (45).

* On reprend les coupures lisses de la preuve française. La [borne (46)](../LSV/Calibration/CIR/GainCost.lean) contrôle leur masse conditionnelle près du bord, après division par $r^\nu$. Avec le premier moment de $M$ et les deux dissipations normalisées par $N$, on obtient une fonction positive d’intégrale uniformément bornée.
* Les [estimations ponctuelles](../LSV/Calibration/CIR/GainEnvelope.lean) traitent séparément les deux côtés du seuil $\nu=1$ pour le dénominateur. Le [calcul de la dérivée faible](../LSV/Calibration/CIR/GainSections.lean) s’applique à $\log(r^{\max(1,\nu)}+N_r)$, soit $-F_r$ avec les signes de l’article. Les [formes ponctuelles de (47) et (48)](../LSV/Calibration/CIR/GainTests.lean) comportent la puissance $1-1/m$ du même majorant intégrable. On les [couple directement](../LSV/Calibration/CIR/GainPairs.lean) aux deux champs de (17).
* L’[intégration par parties](../LSV/Calibration/CIR/GainIdentity.lean) fait apparaître un terme commun aux deux échelles qui s’annule dans la différence. Les [deux séries](../LSV/Calibration/CIR/GainLoss.lean) de la [borne (49)](../LSV/Calibration/CIR/GainIncrement.lean) convergent. La [sommation](../LSV/Calibration/CIR/GainSum.lean) donne une borne en $N^{1-1/m}$ après passage à la limite contre le score de chaque cible lisse. Le caractère sous-linéaire permet l’absorption dans (44).

## Propositions 5 et 6 du texte anglais sur le CIR

La [proposition 5](../LSV/Calibration/CIR/WaveObstruction.lean) est la proposition 2 française. Pour chaque $0<\nu<1$ et $0\le s<(1-\nu)/2$, [Wave.proposition_six](../LSV/Calibration/CIR/HolderObstruction.lean) choisit **une seule cible** de cette proposition. Sa dérivée en prix est uniformément $s$-höldérienne si $s>0$. La dérivée temporelle de la densité du prix n’est pas une mesure localement finie. La même suite de densités jointes $q u_n$ a les propriétés suivantes.

* Les moments positifs du facteur, l’entropie relative et l’énergie des deux racines sont bornés uniformément en $n$, pour chaque ordre de moment fixé.
* Le terme $-\frac12\int t^m G\,\partial_x\log M_n$ tend vers $+\infty$ pour tout réel $m\ge0$. Les densités ont la marginale de prix exacte. On n’impose aucune équation d’évolution jointe à ces exemples.

On conserve la perturbation conditionnelle du texte français. La [nouvelle amplitude temporelle](../LSV/Calibration/CIR/HolderFlux.lean) ajoute un terme au flux dont la [contribution reste bornée](../LSV/Calibration/CIR/HolderLoss.lean). La [moyenne en prix](../LSV/Calibration/CIR/HolderPair.lean) et l’[intégrale en temps](../LSV/Calibration/CIR/HolderTime.lean) conservent le facteur $r^b$. Le [choix de deux entiers](../LSV/Calibration/CIR/HolderDivergence.lean) $k,b$ avec $ks\le b$ et $b+2\le k(1-\nu)/2$ assure à la fois la régularité de la cible et la divergence. Le client vérifie $\nu=1/2$, $s=1/5$ et $m=2$.

## Théorème 3 anglais, moments tronqués et réduction du §9.3

Les résultats suivants préparent l’estimation de l’énergie sans (M). [Truncated.orders](../LSV/Calibration/CIR/MomentOrders.lean) construit les paramètres de (56) et vérifie que $1/(b-1)<\min(1/2,\nu)$ équivaut à $b>\max(3,1+1/\nu)$ pour $b>1$. Le client vérifie le choix $\nu=1/4$, $b=11/2$.

* Pour (57), [le carré du terme de compensation](../LSV/Calibration/CIR/MomentInverse.lean) est contrôlé par $9rL_r I/\nu^2$ pour les coupures fines. La comparaison de deux échelles voisines donne la borne sur $1/L_r$ y compris pour $r=1$. Une [décomposition de la moyenne](../LSV/Calibration/CIR/MomentCut.lean) au seuil $(Z/L_r)^{1/b}$ permet d’utiliser $Z=C_\nu+\int y^b u(y)\,dy$, avec $C_\nu\ge1$ constant.
* La [loi marginale commune](../LSV/Calibration/CIR/FactorTransfer.lean) borne l’[intégrale de $Z$](../LSV/Calibration/CIR/MomentSupply.lean). La [borne (58)](../LSV/Calibration/CIR/MomentBudget.lean) porte sur $(1+J^2)M/L_r$ à toutes les échelles. Elle donne le [coût de l’échelle initiale (59)](../LSV/Calibration/CIR/MomentCoarse.lean) en $N^{1/2+1/(2b)}$.
* [La somme des corrections](../LSV/Calibration/CIR/MomentTelescope.lean) $\log(L_{r/2}/L_r)$ converge dans $L^2$ vers $\log(1/L_1)$. Le couplage contre le score converge également à cible fixée. Cette réduction (60) laisse à contrôler la somme uniformément lorsque la régularisation de la cible tend vers zéro.

## Franchissements et double télescopage du théorème 3 anglais

Pour $r=2^{-n}$, la [comparaison (61)](../LSV/Calibration/CIR/CrossingLevels.lean) des masses détermine un écart entier entre indices puis une hauteur de coupure. Sur $E_s$ on compare $L_s$ à la masse prise cet écart plus haut. La [borne (62)](../LSV/Calibration/CIR/CrossingRegion.lean) donne séparément $\mathcal Q(E_s)\le C s N$ et $\mathcal Q(E_s)\le C s^\nu$. La seconde utilise $m\ge\nu$.

* On [construit les produits finis](../LSV/Calibration/CIR/CrossingProduct.lean) dans la variable logarithmique. À chaque étape la différence entre les deux produits successifs, multipliée par $f_r$, et sa dérivée en prix [s’annulent hors de $E_s$](../LSV/Calibration/CIR/CrossingSupport.lean). La [borne (63) par différence](../LSV/Calibration/CIR/CrossingParts.lean) et [l’intégrale (64)](../LSV/Calibration/CIR/CrossingBudget.lean) donnent un facteur sommable $s^{\delta_*/2}$, à un facteur logarithmique près.
* À $r$ fixé le [produit se stabilise](../LSV/Calibration/CIR/CrossingLimit.lean) presque partout. On passe à la limite contre le score de la cible lisse. [L’estimation (65)](../LSV/Calibration/CIR/CrossingTotal.lean) contrôle la somme des valeurs absolues pour toutes les échelles par $C N^{1-1/(2b)-1/P}$, avec $P$ l’ordre entier de (56). La preuve conserve ici la plus petite puissance de $N$ de (64).
* Pour la partie conservée, [moving et increment](../LSV/Calibration/CIR/LocalisedMass.lean) représentent $H_s/q$ et $D_s/q$ de (66), avec un zéro initial. Le second télescopage converge vers $\Pi_\infty f_r$ dans $L^2(\mathcal Q)$ conformément à (67). [local_limit](../LSV/Calibration/CIR/LocalisedPair.lean) donne la convergence des couplages à cible fixée. L’estimation uniforme de cette seconde partie reste à établir.

## Taille des incréments localisés dans le théorème 3 anglais

Pour chaque paire $(n,i)$, on prend $r=2^{-n}$ et $s=2^{-(n+i+1)}$. Les indices croissent vers les échelles fines. Les preuves suivantes portent sur les valeurs des incréments. L’équation d’évolution (68) intervient plus tard, pour traiter le reste de l’approximation de $\log q$.

* [Les deux bornes (69)](../LSV/Calibration/CIR/LocalisedStep.lean) comparent la différence des masses à sa taille absolue et à sa taille relative à la plus fine. La première utilise la compensation au bord. Dans la seconde, on applique (57) lorsque $s(1+I)\le1$ et la comparaison des masses voisines ailleurs.
* [La décomposition (70)](../LSV/Calibration/CIR/LocalisedSplit.lean) sépare le changement de masse de la variation du produit. Le premier incrément utilise directement $\Pi_{r/2}=1$. Sur $E_s$ on a une borne inférieure strictement positive pour $\Delta_s$. On en déduit [la majoration de $|D_s|/q$ dans (71)](../LSV/Calibration/CIR/LocalisedValue.lean) avec le poids $\omega_s=\sqrt{U^0_{2s}}+\mathbf1_{E_s}$. Ce poids est compris entre zéro et deux et son [intégrale quadratique](../LSV/Calibration/CIR/LocalisedWeight.lean) est en $O(s^\nu)$.
* [La région active](../LSV/Calibration/CIR/LocalisedRatios.lean) impose toutes les coupures jusqu’à $2s$. Sur cette région, (72) donne les deux bornes simultanées sur $L_s/L_j$, pour chaque $s\le j\le r$. En dehors de la région l’incrément est nul.
* Le [calcul de Hölder à trois facteurs](../LSV/Calibration/CIR/LocalisedHolder.lean) donne [la première ligne de (76)](../LSV/Calibration/CIR/LocalisedTime.lean) pour tout champ $w$ dont $\int(|w|/W)^P\,d\mathcal Q$ est bornée. Avec $w=\partial_t b_l$ et $W=l^{-1-\epsilon_0}$ on obtient $C l^{-1-\epsilon_0}s^{1/2+\nu d}\sqrt N$.

## Flux des incréments dans le théorème 3 anglais

On évalue la variation sur un champ $f$ de directions, avec $v_j=f_j/L_j$ dans les variables logarithmiques. [keptPartial](../LSV/Calibration/CIR/LocalisedDerivative.lean) applique récursivement la règle du produit, puis [transported](../LSV/Calibration/CIR/LocalisedTransport.lean) tient compte de la masse qui multiplie ce produit. Pour $f_j=F_j/q$ on obtient le candidat $F_s^*/q$ de (68), appelé massFlux. Les estimations de cette section n’utilisent pas l’identité de dérivée temporelle de (68).

* [La borne de variation](../LSV/Calibration/CIR/LocalisedVariation.lean) conserve ensemble les deux flux voisins. Les autres termes sont proportionnels à $\Delta_s$ grâce à (69) et au [support des variations de la coupure](../LSV/Calibration/CIR/LocalisedSupport.lean). Le facteur directionFee est affine en $i$, nombre d’étapes après le premier incrément.
* [La majoration (73)](../LSV/Calibration/CIR/LocalisedCurrent.lean) utilise le poids de bord $\sqrt{\max(U^0_{2s},V_{2s})}$ du texte français. Son carré a une intégrale en $O(s^\xi)$. L’autre poids est $\Delta_s$, dont le carré a une [intégrale majorée par $CsN$](../LSV/Calibration/CIR/LocalisedFluxBudget.lean).
* [La seconde ligne de (76)](../LSV/Calibration/CIR/LocalisedFlux.lean) vaut pour tout champ de norme $L^P(\mathcal Q)$ bornée. Les deux puissances de $s$ sont $\xi d$ et $d-\alpha$, celles de $N$ sont $1/2$ et $1-1/P$. Les résultats sur massFlux emploient la construction quadratique du texte français. Elle est disponible ici puisque $b>3$.

## Terme source des incréments dans le théorème 3 anglais

Pour une direction $v$ indépendante du prix, [diffIncrement](../LSV/Calibration/CIR/LocalisedCoefficients.lean) construit une fonction de test de valeur $\sum_j c_j v_j$ et de dérivée $\sum_j (\partial_x c_j)v_j$. La propriété de dérivée faible en prix utilise l’intégrabilité de la charge de l’échelle initiale, donnée par (58). [L’identité de valeur](../LSV/Calibration/CIR/LocalisedRecovery.lean) retrouve transported. On peut alors [évaluer les deux composantes au point courant](../LSV/Calibration/CIR/LocalisedSource.lean), la première en $v_j=R_j/q$, la seconde en $v_j=F_j/q$. Cette construction garde la direction fixe pendant la dérivation.

* [Les deux formes directionnelles de (75)](../LSV/Calibration/CIR/LocalisedBounds.lean) utilisent le même majorant pour chaque rapport $T_j$ multiplié par $|v_j|$, avec en plus le majorant des dérivées logarithmiques dans la seconde forme. La [récurrence](../LSV/Calibration/CIR/LocalisedSecond.lean) donne une perte au plus quadratique en nombre d’échelles. La dérivée du coefficient [s’annule hors de la région active](../LSV/Calibration/CIR/LocalisedJacobian.lean).
* [L’interpolation de (72)](../LSV/Calibration/CIR/LocalisedInterpolation.lean) contrôle $T_j/\sqrt j$ pour une échelle physique $j$. Pour le terme de flux, [le calcul des trois carrés](../LSV/Calibration/CIR/LocalisedSourceTerms.lean) conserve la relation entre les masses avant de majorer. Le [coût commun](../LSV/Calibration/CIR/LocalisedLoss.lean) est intégrable par (58) à l’échelle initiale car $L_1\le 3 L_j$.
* [L’estimation (74)](../LSV/Calibration/CIR/LocalisedSourceBudget.lean) borne l’intégrale de la valeur absolue de massSource par $C(1+|\log s|)^2 s^{-(1+\alpha)/2}N$. La sommation et le passage à la limite sont détaillés ci-dessous.

## Règle de dérivation homogène pour plusieurs masses

[Quadratic.Construction.lemma_four](../LSV/Calibration/CIR/HomogeneousChain.lean) donne (53) du texte anglais pour toute famille finie d’échelles dyadiques, même si elle ne contient pas $1$, et toute fonction homogène de degré un de classe $C^2$ sur l’orthant positif. À régularisation fixée, la seule hypothèse supplémentaire sur les flux est l’intégrabilité de $J^2/S_1$ pour la loi pondérée. Le [contrôle de la masse de référence](../LSV/Calibration/CIR/HomogeneousBudget.lean) découle du confinement quadratique et de la dissipation en facteur.

[actual_coefficients](../LSV/Calibration/CIR/HomogeneousEuler.lean) identifie les coefficients calculés sur les rapports aux dérivées partielles aux masses initiales. [mass_witness](../LSV/Calibration/CIR/HomogeneousFactors.lean) justifie la dérivée spatiale de ces coefficients. La [coordonnée auxiliaire](../LSV/Calibration/CIR/HomogeneousExtension.lean) a une contribution nulle au flux et à la source, y compris dans le terme de dérivée spatiale.

[Chain.Many.Equations.balance](../LSV/Calibration/CIR/ManyBalance.lean) donne une forme locale du lemme 4 anglais pour une famille finie d’équations de bilan. On distingue une masse de référence et on impose un encadrement de chaque rapport sur un intervalle compact. La fonction homogène est décrite par ses valeurs sur les rapports, l’identité d’Euler et sa dérivée sur les courbes de masses positives. Les coefficients sont mesurables, de classe $C^1$ sur la boîte des rapports, avec des représentants spatiaux et des produits intégrables dans les bilans.

* Les [rapports des moyennes spatiales](../LSV/Calibration/CIR/ManyRatios.lean) conservent leurs bornes. La [somme des énergies](../LSV/Calibration/CIR/ManyEnergy.lean) contrôle les oscillations du vecteur dans la norme du maximum. On en déduit [la convergence faible des dérivées](../LSV/Calibration/CIR/ManyFlux.lean) contre chaque flux.
* Le [prolongement lipschitzien au sommet du cône](../LSV/Calibration/CIR/ManyCone.lean) assure la continuité absolue en temps de la composition. On [intègre la dérivée](../LSV/Calibration/CIR/ManyTime.lean) le long des traces simultanées, dont le dénominateur est strictement positif presque partout.
* Pour les masses CIR, [vector_equations](../LSV/Calibration/CIR/ManyMasses.lean) et vector_budget construisent ces données dès que la charge de l’échelle initiale est intégrable. [mass_balance](../LSV/Calibration/CIR/ManyCalibration.lean) s’applique à toute famille finie contenant l’indice zéro. La spécialisation aux coefficients de (66) est détaillée ci-dessous.

## Évolution des corrections localisées du §9.5 anglais

* [Expr](../LSV/Calibration/CIR/MassExpression.lean) construit les coefficients à partir des logarithmes de rapports de masses, de compositions lisses et d’opérations algébriques. Pour une masse multipliée par un tel coefficient, [law](../LSV/Calibration/CIR/MassLaw.lean) vérifie l’identité d’Euler et la règle de dérivation sur l’orthant positif.
* [expression_balance](../LSV/Calibration/CIR/MassBalance.lean) applique le lemme 4 à ces expressions. Les produits des dérivées avec le flux et la source sont intégrables sur le support du test, y compris lorsque les masses approchent zéro.
* [estimate_sixty_eight](../LSV/Calibration/CIR/MassEvolution.lean) soustrait deux corrections successives. Il donne l’équation faible de l’incrément, avec exactement le flux de (73) et la source de (74), pour tout test compact intérieur.

## Transfert de la dérivée temporelle au §9.6 anglais

On fixe les deux indices avant de choisir la longueur $0<l\le1$. [mass_resolutions](../LSV/Calibration/CIR/MassResolutions.lean) construit les approximations locales sous l’équation faible du prix. La constante des deux budgets est uniforme quand on lisse la cible, avec $2k\le m$ et $k$ l’exposant choisi en (56).

[Les coupures](../LSV/Calibration/CIR/MassTrimming.lean) contrôlent séparément le défaut du score, la perte en temps et le flux spatial. [mass_transfer](../LSV/Calibration/CIR/MassTransfer.lean) utilise (68) et la variation du poids temporel pour borner le coût des extrémités par $C l$ sans trace de l’incrément en temps. [localPair_charge](../LSV/Calibration/CIR/MassPairing.lean) rassemble les trois termes de (76), la source de (74) et ce dernier coût.

## Théorème 3 anglais et absorption dans (77)

[Extension.theorem_three](../LSV/Calibration/CIR/MassExistence.lean) donne, pour tout $\nu>0$, une solution calibrée vérifiant (6), sa réalisation forte dans chaque convention applicable et l’unicité en loi et trajectorielle **à moyenne conditionnelle fixée**. Sous (H), (R), (R′), on demande $\mathbb E e^{X_0}<\infty$, $Y_0\ge0$ et $\mathbb E Y_0^b<\infty$ pour un exposant réel

$$b>\max\{3,1+1/\nu\}.$$

Le facteur peut partir de zéro. Ni (M) du texte français, ni (T), ni moment inverse de $Y_0$ ne sont des hypothèses de ce théorème. Pour $\nu=1/4$, le seuil vaut $5$. [Le client](../verification/CIRAxioms.lean) utilise $b=11/2$ depuis $(0,0)$ et laisse le marché arbitraire sous les hypothèses indiquées.

* [charge_sum](../LSV/Calibration/CIR/MassChoice.lean) choisit $l=c s^\gamma$. La sommation sur les deux indices absorbe les facteurs polynomiaux en $n+i+1$ grâce aux cinq exposants strictement positifs.
* [signed_truncated](../LSV/Calibration/CIR/MassRecovery.lean) revient à la correction localisée par (67), réintroduit la partie écartée par (65), puis utilise (60) et la borne grossière (59).
* [signedCost_small](../LSV/Calibration/CIR/MassAbsorption.lean) choisit $c$ à partir de la seule somme des sources, avant de majorer les puissances sous-linéaires. [estimate_seventy_seven](../LSV/Calibration/CIR/MassFamily.lean) donne ainsi $|I_n|\le \varepsilon N_n+C_\varepsilon$ pour tout $\varepsilon>0$, uniformément en lissage. L’inégalité (44) borne alors les énergies et [Family.strong](../LSV/Calibration/CIR/LinearFamily.lean) effectue le passage à la limite.

## Premier moment et troncature de la loi initiale au §7.7 anglais

[FirstMoment.approximate](../LSV/Calibration/CIR/FirstApproximation.lean) suppose (H), (R), $Y_0\ge0$ et $\mathbb E(e^{X_0}+Y_0)<\infty$. La dépendance initiale est arbitraire. On [remplace seulement $Y_0$ par $Y_0\wedge n$](../LSV/Calibration/CIR/FirstInitial.lean). Chaque [Step](../LSV/Calibration/CIR/FirstStep.lean) contient déjà une solution faible exactement calibrée à cette loi initiale. La limite en rang du théorème 1(ii) précède la limite en $n$.

* [L’estimation (37)](../LSV/Calibration/CIR/FirstTails.lean) est uniforme sur $0\le t\le T$ et sur tous les indices. La preuve compare $y$ à $(1-e^{-sy})/s$ pour $s>0$. Pour $y>2/s$, la différence est au moins $y/2$. L’identité du premier moment et la [borne du reste affine](../LSV/Calibration/CIR/FirstPrice.lean) ramènent le contrôle à une convergence dominée sous la loi initiale.
* [extract](../LSV/Calibration/CIR/FirstExtraction.lean) donne une sous-suite commune à toutes les dates et une courbe limite continue pour la convergence étroite. [La projection en prix et la transformée du facteur](../LSV/Calibration/CIR/FirstMarginals.lean) identifient les deux marginales. À toute date positive le facteur n’a aucun atome en zéro. [La convergence de la marginale du facteur](../LSV/Calibration/CIR/FirstLimit.lean) vaut pour la suite entière.
* [La mesure commune](../LSV/Calibration/CIR/FirstBase.lean) est $\beta(dt,dx)=dt\,Q_t(dx)$. [L’estimation (39)](../LSV/Calibration/CIR/FirstConditional.lean) donne $\int_{\{M_n>2r\}}M_n\,d\beta\le2\int_{\{y>r\}}y p_n\,dt\,dx\,dy$ pour $r\ge0$, puis l’intégrabilité uniforme des moyennes conditionnelles.

La convergence étroite des lois jointes et ces estimations de queues ne suffisent pas à identifier les quotients conditionnels dans l’équation limite. Cette étape du théorème 1(i) anglais reste distincte de l’existence avec moment supérieur du théorème 1(ii).

## Rigidité de la loi conditionnelle au §7.8 anglais

[Rigidity.point_mass](../LSV/Calibration/CIR/RigidityState.lean) travaille en un point de base fixé. Soit $\mathcal Y$ une probabilité sur les couples $(K,m)$, avec $K((0,\infty))=1$, $m=K(y)$ presque sûrement et $\int m\,d\mathcal Y<\infty$. Pour $\widehat K(dy)=yK(dy)/m$, on pose $\alpha=\langle K\rangle$, $S=\langle\widehat K\rangle$, $G=\langle\widehat K\otimes K\rangle$. Alors $G$ est la mesure finie $r\Gamma$ de (43), où $r$ désigne la première coordonnée.

* Les [tests lisses](../LSV/Calibration/CIR/RigidityTests.lean) approchent les indicatrices d’intervalles rationnels sur le demi-axe ouvert. L’égalité des intégrales de $f(r)f(s)$ sous $G$ et $S\otimes\alpha$ pour ces tests et leurs sommes donne par [polarisation](../LSV/Calibration/CIR/RigidityPolarization.lean) la version en mesures de (42).
* [L’identité pondérée](../LSV/Calibration/CIR/RigidityCovariance.lean) donne $G=\frac r{r+s}(S\otimes\alpha+\alpha\otimes S)$. On compare les deux orientations du produit de $r\alpha$ et de $S$, pondéré par $1/(r+s)$. Les marginales sont les mêmes. En testant par la densité de $r\alpha$ par rapport à $r\alpha+S$, on obtient une [intégrale de carré nulle](../LSV/Calibration/CIR/RigidityPair.lean). La [proportionnalité](../LSV/Calibration/CIR/RigidityProduct.lean) entraîne $r\alpha=\alpha(y)S$ puis $G=S\otimes\alpha$.
* Sous la mesure $m\,d\mathcal Y$, la [variance](../LSV/Calibration/CIR/RigidityConstant.lean) de chaque probabilité $\widehat K(E)$ est nulle. L’égalité des noyaux vaut presque sûrement simultanément sur tous les boréliens. L’[inversion du biais](../LSV/Calibration/CIR/RigidityInverse.lean) utilise l’absence de masse en zéro pour retrouver $K$ et $m$. On conclut $\mathcal Y=\delta_{(\alpha,\alpha(y))}$.

Ce théorème établit la rigidité sous l’hypothèse des covariances. L’extraction dans (38) est démontrée ci-dessous. La compensation et l’application à cette sous-suite figurent à la fin du §7.8.

## Extraction de la mesure de Young dans (38)

[FirstMoment.young_limit](../LSV/Calibration/CIR/YoungLimit.lean) extrait une même sous-suite pour les lois jointes à toutes les dates et pour les couples $(K_n,m_n)$ sur la base $\beta$. La version intégrale [equation_thirty_eight](../LSV/Calibration/CIR/YoungLimit.lean) vaut pour tout test continu borné de $(t,x,K,m)$. La mesure limite est $\beta(dz)\mathcal Y_z(dK,dm)$.

* On travaille dans [l’ensemble fermé des couples](../LSV/Calibration/CIR/YoungSpace.lean) vérifiant $K(|y|\wedge R)\le m$ pour tout $R\ge0$. Les ensembles $m\le M$ sont compacts par l’inégalité de Markov. La [structure polonaise et la mesurabilité](../LSV/Calibration/CIR/YoungBorel.lean) s’obtiennent en munissant les couples de la distance produit et en codant les fonctions de répartition aux points rationnels.
* [Le choix des sections](../LSV/Calibration/CIR/YoungField.lean) remplace les sections exceptionnelles par $(\delta_1,1)$. Les [graphes normalisés](../LSV/Calibration/CIR/YoungGraph.lean) ont la première marginale $\beta/T$. [La tension](../LSV/Calibration/CIR/YoungTight.lean) résulte de (39). Après désintégration de la limite, le facteur $T$ restitue la masse initiale.

## Identification du premier moment dans (38)

[Young.barycentre_eq](../LSV/Calibration/CIR/YoungBarycentre.lean) donne l’égalité de mesures $\beta(dz)\int K(dy)\,\mathcal Y_z(dK,dm)=dt\,\mu_t(dx,dy)$. On compare [les deux désintégrations avant la limite](../LSV/Calibration/CIR/YoungTransfer.lean) et on utilise [la convergence à toute date](../LSV/Calibration/CIR/YoungTime.lean) sur les produits de tests continus bornés.

Sur l’espace fermé choisi pour (38), la [quantité continue bornée](../LSV/Calibration/CIR/YoungDefect.lean) $\min(1,m-K(|y|\wedge R))$ est positive ou nulle. [Son intégrale sur les graphes](../LSV/Calibration/CIR/YoungControl.lean) est majorée par la queue de premier moment intégrée en temps. Par (37), après passage dans (38) à $R$ fixé, on peut [faire tendre $R$ vers l’infini](../LSV/Calibration/CIR/YoungLoss.lean). La perte est nulle. Comme la marginale CIR est strictement positive à toute date positive presque sûrement, [Young.admissible](../LSV/Calibration/CIR/YoungAdmissible.lean) donne $K((0,\infty))=1$, $m=K(y)$ et $\int m\,d\mathcal Y_z<\infty$ pour $\beta$-presque tout $z$, les deux premières égalités étant $\mathcal Y_z$-presque sûres.

[Young.point_mass et Young.calibrated](../LSV/Calibration/CIR/YoungRigidity.lean) appliquent le §7.8 à cette sous-suite sous l’hypothèse Diagonal. La déduction de ces identités à partir de (40) et (41) est détaillée ci-dessous.

## Poids mesurables et produits centrés au §7.8

Pour $f,g$ continus à support compact, on pose $R_f=K(f)$ et $S_g=K(yg)/m$ aux états admissibles. [Les deux coordonnées et le produit $R_f S_g$](../LSV/Calibration/CIR/YoungCoordinates.lean) convergent faiblement contre tout $w\in L^1(\beta)$ vers leurs moyennes respectives sous $\mathcal Y_z$. La preuve [approche le poids dans $L^1$](../LSV/Calibration/CIR/YoungWeights.lean), puis [compare les intégrales sur les états admissibles](../LSV/Calibration/CIR/YoungCompare.lean). Le remplacement de $m$ par $m+\delta$ dans [le quotient](../LSV/Calibration/CIR/YoungQuotient.lean) coûte au plus $\|g\|_\infty\delta/(m+\delta)$ pour $S_g$. Cette erreur tend vers zéro presque sûrement sous la mesure limite.

[Young.weighted_covariance](../LSV/Calibration/CIR/YoungCross.lean) identifie la limite de l’intégrale du produit centré contre $w$ à l’intégrale de la covariance contre le même poids. [Young.criterion](../LSV/Calibration/CIR/YoungCriterion.lean) établit l’équivalence entre la concentration de $\mathcal Y_z$ en un seul couple presque partout et l’annulation de cette limite pour tous les poids intégrables et tous les tests lisses à support compact. Dans le sens direct, on évalue les moyennes au point de concentration. Dans le sens réciproque, on prend la covariance elle-même comme poids avant [le passage à la famille dénombrable](../LSV/Calibration/CIR/YoungDiagonal.lean). La preuve de (41) à partir de (40) est donnée ci-dessous.

## Équation scalaire (40) et passage à la limite avant la rigidité

Pour les tests lisses à support compact $u(x)$ et $f(y)$, [Step.equation_forty](../LSV/Calibration/CIR/ProjectionBalance.lean) donne, à chaque date $t\in[0,T]$, la variation de $\mu_t^n(uf)$ entre $0$ et $t$. Elle est égale à l’intégrale sur $(0,t]\times\mathbb R$ contre $\beta$ de

$$
u R_{L_Y f,n} + (u''-u')\frac a2 S_{f,n} + u'\rho\sigma\sqrt a\,\frac{R_{yf',n}}{\sqrt{m_n}}.
$$

Le [bilan sur un produit](../LSV/Calibration/CIR/ProjectionTensor.lean) et [l’intégration sur chaque loi conditionnelle](../LSV/Calibration/CIR/ProjectionTerms.lean) expliquent les signes du terme de dérive et du terme mixte. L’identité

$$
\frac{R_{yf'}}{\sqrt m}=\frac{\sqrt m}{1+m}\big(R_{yf'}+S_{f'}\big)
$$

donne [une borne uniforme](../LSV/Calibration/CIR/ProjectionMixed.lean) et [la convergence faible du terme mixte](../LSV/Calibration/CIR/ProjectionWeak.lean). La corrélation intervient comme poids borélien. [Les trois termes intégrés](../LSV/Calibration/CIR/ProjectionSet.lean) convergent sur chaque partie borélienne de la base. [Young.equation_forty et Young.difference](../LSV/Calibration/CIR/ProjectionLimit.lean) donnent le bilan moyenné sous $\mathcal Y_z$ et celui de l’écart entre l’approximation et la limite. À ce stade, le bilan limite peut encore faire intervenir un mélange de couples $(K,m)$.

## Lemme local de compensation pour (41)

[Compensation.local_compensation](../LSV/Calibration/CIR/CompensationCompact.lean) porte sur un rectangle temporel et spatial. Une [couche localisée](../LSV/Calibration/CIR/CompensationLayer.lean) de densité signée $U$ et de coefficients $F,H,V$ vérifie, pour chaque test spatial lisse $\varphi$, le bilan de $\int U\varphi$ de second membre $\int(F\varphi+H\varphi'+V\varphi'')$. Les traces initiale et terminale sont nulles. Les champs sont bornés sur le rectangle. Pour une suite de telles équations, si $U,F,H$ sont uniformément bornés et si les moyennes spatiales lisses de $U$ tendent vers zéro presque partout, alors $\int VU\to0$.

La preuve utilise le noyau de Green spatial $G(x)=|x|/2$. Elle permet de traiter des densités sans dérivée classique en temps.

1. Pour un [potentiel pair lisse](../LSV/Calibration/CIR/CompensationPotential.lean), on fait agir le bilan sur les deux arguments du noyau. [La symétrie](../LSV/Calibration/CIR/CompensationSymmetry.lean) et [l’intégration sur le triangle des temps](../LSV/Calibration/CIR/CompensationTriangle.lean) annulent cette expression. Le bilan au premier temps donne alors [une identité spatiale](../LSV/Calibration/CIR/CompensationIdentity.lean).
2. On prend comme dérivée seconde une bosse normalisée. [La convergence presque partout](../LSV/Calibration/CIR/CompensationSpread.lean) de la convolution et la convergence dominée donnent [l’identité](../LSV/Calibration/CIR/CompensationGreen.lean) $\int VU=-\int F(G*U)-\int H(G'*U)$.
3. Les noyaux $G$ et $G'$ sont bornés sur les différences de prix du rectangle. L’approximation du saut de $G'$ dans $L^1$ et la borne uniforme sur $U$ permettent de [faire tendre les deux erreurs vers zéro](../LSV/Calibration/CIR/CompensationError.lean).

## Annulation de la covariance et concentration dans (41) et (42)

Pour chaque test $f$ lisse à support compact du facteur, [le bilan centré](../LSV/Calibration/CIR/CenteredBalance.lean) porte sur les écarts entre les intégrales sous la loi approchée et la loi limite. [Les tests sur tout borélien de dates](../LSV/Calibration/CIR/CenteredTesting.lean) et [l’unicité des densités en temps](../LSV/Calibration/CIR/CenteredTraces.lean) identifient ces écarts aux sections spatiales de $U_n=q(R_{f,n}-\langle R_f\rangle)$. Le coefficient de dérivée seconde est $V_n=q(a/2)(S_{f,n}-\langle S_f\rangle)$. [Les bornes](../LSV/Calibration/CIR/CenteredBounds.lean) sont uniformes sur toute bande temporelle séparée de zéro.

Le [bilan avec multiplicateur temporel](../LSV/Calibration/CIR/CompensationBalance.lean) permet de [localiser](../LSV/Calibration/CIR/CompensationLocal.lean) avec $\eta(t)\psi(x)$ à support compact dans la bande ouverte. Les coefficients du bilan de $\eta\psi U_n$ sont

$$
\eta(\psi F_n+\psi'H_n+\psi''V_n)+\eta'\psi U_n,\qquad
\eta(\psi H_n+2\psi' V_n),\qquad \eta\psi V_n.
$$

Les deux traces aux extrémités s’annulent. Les [bornes après localisation](../LSV/Calibration/CIR/CompensationWindow.lean) et la [convergence des tests spatiaux](../LSV/Calibration/CIR/CompensationLimit.lean) donnent $\int(\eta\psi)^2 U_n V_n\to0$. [Young.equation_forty_one](../LSV/Calibration/CIR/CenteredEquation.lean) en déduit que l’intégrale de la covariance contre $(\eta\psi)^2 qa/2$ est nulle pour la mesure $\beta$.

On multiplie chaque coupure par deux autres fonctions lisses. En approchant les indicatrices de rectangles à extrémités rationnelles, on [identifie les parties positive et négative](../LSV/Calibration/CIR/CompensationTests.lean) de la mesure signée. Une [famille dénombrable de coupures](../LSV/Calibration/CIR/CompensationSeparation.lean) recouvre la bande ouverte, où $qa>0$. [Young.covariance_zero, Young.concentration et Young.calibration](../LSV/Calibration/CIR/CenteredConcentration.lean) donnent ainsi, avec le seul premier moment du facteur initial, l’annulation de la covariance puis

$$
\mathcal Y_z=\delta_{(K(z),M(z))},\qquad
M(z)=\int y\,K(z,dy)>0,\qquad S(z,dy)=\frac{y}{M(z)}K(z,dy)
$$

pour $\beta$-presque tout $z$. [Young.full_forty_one et Young.equation_forty_two](../LSV/Calibration/CIR/CenteredIdentity.lean) donnent ensuite (41) pour toute coupure continue à support compact en temps strictement positif et (42) simultanément pour tous les tests. La concentration concerne la sous-suite choisie. Elle n’établit pas l’unicité de la loi non linéaire.

## Convergence en mesure et équation non linéaire du §7.9

[FirstMoment.joint_existence](../LSV/Calibration/CIR/JointExistence.lean) construit une courbe de probabilités $\mu_t$ continue pour la convergence étroite, avec la bonne loi initiale, la marginale de prix prescrite à chaque date et une seconde coordonnée strictement positive presque sûrement à chaque date positive. Les hypothèses sur la loi initiale sont $E[e^{X_0}]<\infty$, $Y_0\ge0$ presque sûrement et $E[Y_0]<\infty$. La corrélation peut dépendre de $(t,x)$ de façon borélienne sous (R).

1. [Young.point](../LSV/Calibration/CIR/YoungPoint.lean) fournit une version borélienne de $(K,M)$ à partir du barycentre de la mesure de Young. On pose $(K,M)=(\delta_1,1)$ sur un ensemble exceptionnel mesurable. Pour la mesure commune $\beta$, on a $dt\,\mu_t(dx,dy)=\beta(dt,dx) K(t,x,dy)$ et $M(t,x)=\int y\,K(t,x,dy)$ presque partout.
2. On approche ce couple par des fonctions simples. [Les tests de distance tronquée à chaque valeur](../LSV/Calibration/CIR/YoungDistance.lean), pondérés par les indicatrices des fibres, passent à la limite par (38). L’inégalité triangulaire donne [la convergence en mesure du couple](../LSV/Calibration/CIR/YoungConvergence.lean). La preuve utilise une métrique compatible sur l’espace polonais des couples.
3. [Young.strong_mean](../LSV/Calibration/CIR/YoungStrong.lean) établit $\int |M_n-M|\,d\beta\to0$. On [plafonne cette différence à $r+M$](../LSV/Calibration/CIR/YoungMean.lean). La partie écartée est majorée par $M_n1_{\{M_n>r\}}$, dont l’intégrale est uniformément petite par (39).
4. [Young.strong_observable](../LSV/Calibration/CIR/YoungObservable.lean) donne la convergence dans $L^1(\beta)$ pour les observables bornées et continues le long des états admissibles, avec dépendance borélienne en $(t,x)$. Elle s’applique aux [trois types de tests de la loi conditionnelle](../LSV/Calibration/CIR/JointTests.lean). Dans [le générateur](../LSV/Calibration/CIR/JointGenerator.lean), l’identité du terme mixte du §7.8 donne une borne uniforme parce que $y f(x,y)$ reste borné pour les dérivées des tests à support compact.
5. [Young.generator_limit](../LSV/Calibration/CIR/JointEquation.lean) contrôle l’erreur intégrée sur tout l’horizon. Les [poids $y/M$ et $y/\sqrt M$](../LSV/Calibration/CIR/JointMass.lean) ont pour moyennes conditionnelles $1$ et $\sqrt M$. On en déduit [l’intégrabilité du générateur](../LSV/Calibration/CIR/JointAction.lean) et [Young.time_balance](../LSV/Calibration/CIR/JointEvolution.lean) donne pour chaque $t\in[0,T]$

$$
\mu_t(\varphi)=\mu_0(\varphi)+\int_0^t\int L_{M(s,\cdot)}\varphi(x,y)\,\mu_s(dx,dy)\,ds.
$$

Le test $\varphi$ est lisse à support compact sur tout le plan, y compris au bord $y=0$. Le résultat porte ici sur la courbe de lois. La dernière étape du théorème 1(i) anglais concerne la densité d’occupation et les trajectoires.

## De l’absolue continuité aux trajectoires au §7.9

[Young.paths_of_ac](../LSV/Calibration/CIR/JointPaths.lean) donne une solution faible calibrée de même courbe marginale que la sous-suite limite, à partir de la propriété $dt\,\mu_t(dx,dy)\ll dt\,dx\,dy$ sur le cylindre. La preuve utilise [le représentant de Radon–Nikodym](../LSV/Calibration/CIR/JointRadon.lean) dans les coordonnées $((t,x),y)$. Le changement d’ordre des coordonnées et les rectangles rationnels identifient les lois à presque toute date.

[Young.density_moment](../LSV/Calibration/CIR/JointMoments.lean) compare les deux désintégrations sur tous les ensembles boréliens de la base. Pour les tests $1$ et $y$, il donne $\int p\,dy=q$ et $\int yp\,dy=qM$. La stricte positivité de $q$ permet d’identifier la moyenne conditionnelle calculée à partir de $p$. Le bilan du §7.9 devient ainsi celui de [Reference.Curve](../LSV/Calibration/CIR/PhysicalCurve.lean), ce qui donne accès à la superposition, aux browniens et à la propriété de vraie martingale. Les deux sections suivantes établissent cette absolue continuité sous les hypothèses du théorème 1(i).

## Critère d’absolue continuité pour le §7.9

[InteriorDensity.estimate_ac](../LSV/Calibration/CIR/InteriorEstimate.lean) donne une voie analytique pour traiter l’étape de densité. Pour un poids positif ou nul $w$ et une transformation spatiale $a$, on régularise spatialement l’image de $w(t,z)\,dt\,Q_t(dz)$ par un [produit de deux bosses normalisées](../LSV/Calibration/CIR/InteriorKernel.lean). Ici $Q_t$ représente une loi sur le plan, et le poids est porté par des points transformés à distance au moins un des côtés du carré. On note $f_n$ les densités régularisées.

L’hypothèse Estimate porte sur des champs $U,W,A,V$ pour lesquels $W=2\partial_t U$, $U(0)=0$ et $f_n^2\le AV$. L’estimation spatiale requise est
$$
\int UW+c\int AV\le C
$$
avec $c>0$ et $C$ indépendants de $n$ et de la date. La [formule d’intégration en temps](../LSV/Calibration/CIR/InteriorDissipation.lean) donne $\int UW\ge0$ après intégration sur tout l’horizon. Les [intégrations par parties en prix](../LSV/Calibration/CIR/InteriorCoercive.lean) et [dans la variable verticale](../LSV/Calibration/CIR/InteriorVertical.lean) fournissent des conditions suffisantes pour la borne spatiale. En particulier, [le contrôle par la dérivée verticale](../LSV/Calibration/CIR/InteriorScalar.lean) permet de traiter des termes d’erreur intégrables dans cette variable.

Sur tout compact, la masse de l’image pondérée est [majorée par la masse régularisée de chacun de ses voisinages ouverts](../LSV/Calibration/CIR/InteriorLower.lean) pour $n$ assez grand. On [intègre cette comparaison en temps](../LSV/Calibration/CIR/InteriorSmear.lean). La [borne quadratique uniforme](../LSV/Calibration/CIR/InteriorCriterion.lean) entraîne donc l’absolue continuité. [Young.remove_weights](../LSV/Calibration/CIR/InteriorChange.lean) traite le changement de variable $(x,y)\mapsto(x,2\sqrt y/\sigma)$ et [retire les poids](../LSV/Calibration/CIR/InteriorRemoval.lean) s’ils sont strictement positifs sur un recouvrement dénombrable presque partout. La différentiabilité n’est utilisée que là où $y>0$.

## Théorème 1(i) anglais avec le seul premier moment du facteur

[**FirstMoment.theorem_one_i**](../LSV/Calibration/CIR/FirstDensity.lean) donne, pour tout marché sous (H) et (R) et tout CIR à paramètres strictement positifs, une loi faible calibrée sur les trajectoires. La loi initiale est quelconque sur $\mathbb R\times[0,\infty)$ avec $\mathbb E[e^{X_0}]<\infty$ et $\mathbb E[Y_0]<\infty$. Le facteur peut être nul au départ. La conclusion comprend la densité d’occupation jointe, la moyenne conditionnelle physique, les lois de prix prescrites et la propriété de vraie martingale de $e^X$. La borne d’énergie (4) relève du théorème 1(ii) avec son hypothèse de moment supplémentaire.

La preuve de l’absolue continuité au §7.9 utilise ici une estimation sur les lois régularisées. Le [changement de variable](../LSV/Calibration/CIR/InteriorLamperti.lean) $s=2\sqrt y/\sigma$ donne une diffusion verticale unitaire sur $y>0$. Si $a_*=a(t,x)y/M(t,x)$ et $b_*=\rho(t,x)\sqrt{a_*}$, le [générateur appliqué à un produit](../LSV/Calibration/CIR/InteriorTensor.lean) satisfait
$$
2L(uv)=a_*(u''-u')v+u(2d v'+v'')+2b_*u'v'.
$$
Sur le support vertical fixé, la [dérive transformée](../LSV/Calibration/CIR/InteriorDrift.lean) $d$ est bornée. Les [coupures carrées](../LSV/Calibration/CIR/InteriorWindow.lean) $f(x),h(s)$ contrôlent les carrés de leurs dérivées premières par un multiple de la coupure elle-même.

On fixe une bosse normalisée $k_n$ et une primitive $1\le E_n\le 3$. Avec les arguments $x-X$ et $s-Y$ pour les deux noyaux, la [primitive en prix](../LSV/Calibration/CIR/InteriorComponents.lean) est
$$
U_n(t,X,Y)=t\int f(x)h(s) E_n(x-X) k_n(s-Y)\,\mu_t(dx,dy).
$$
[Le bilan temporel](../LSV/Calibration/CIR/InteriorRegularTime.lean) et [l’identité de générateur](../LSV/Calibration/CIR/InteriorGeneration.lean) donnent [le champ $2\partial_t U_n$](../LSV/Calibration/CIR/InteriorResponse.lean). Le facteur $t$ annule la trace initiale. En remplaçant $E_n$ par $k_n$, on obtient $A_n$. En insérant ensuite $a_*$, $b_*$ ou $\sqrt{a_*}$ sous l’intégrale, on obtient respectivement $V_n,G_n$ et la densité régularisée. [Les comparaisons quadratiques](../LSV/Calibration/CIR/InteriorComparison.lean) majorent son carré par $A_nV_n$ et $G_n^2$ par $\rho_*^2 A_nV_n$.

[La désintégration à date fixée](../LSV/Calibration/CIR/InteriorDates.lean) identifie, sur un même ensemble de dates de mesure pleine, la projection en prix du poids $y/M$ à la loi de prix. La [borne sur la densité en prix](../LSV/Calibration/CIR/InteriorPriceBound.lean) donne alors un [contrôle uniforme](../LSV/Calibration/CIR/InteriorDays.lean) de $t\int(1+a_*)k_n(x-X)\,d\mu_t$, valable pour tout $n,X$. Le [terme de flux dû aux coupures](../LSV/Calibration/CIR/InteriorTilt.lean) se contrôle par $U_n$ et une erreur intégrable en $Y$. Après [intégration verticale](../LSV/Calibration/CIR/InteriorDivergence.lean), la constante $c=(1-\rho_*)/2$ est strictement positive dans [l’estimation spatiale](../LSV/Calibration/CIR/InteriorSpatial.lean).

Le critère précédent s’applique donc au poids $t f(x) h(s)\sqrt{a_*}$. Les [fenêtres dénombrables](../LSV/Calibration/CIR/InteriorCover.lean) recouvrent $y>0$, et la loi limite ne charge pas le bord en temps d’occupation. [Young.absolute_continuity et Young.paths](../LSV/Calibration/CIR/FirstDensity.lean) en déduisent la densité et la réalisation de la courbe sur les trajectoires. Le client weak_quarter_first_moment vérifie la conclusion pour $\nu=1/4$ et toute loi initiale admissible.

## Portée et vérification

Dans le texte français, les théorèmes 1 et 2, dans les deux cas (i) et (ii), sont établis, y compris les estimations (1.3) et (1.4). Le lemme 5 et le théorème 3 s’appliquent à toute loi faible calibrée sous leurs hypothèses respectives. Les trois propositions du §9 sont démontrées. Pour le théorème 4, la construction quadratique, (10.1) et la séparation du terme régulier sous (M) sont établies uniformément sur les cibles régularisées. La sommation et le transfert donnent la borne uniforme en énergie sous (M) à partir de l’équation faible du prix. Le lemme 6 est établi sous ses hypothèses locales et le lemme 7 uniformément pour les densités classiques des cibles lisses. Les bornes (10.2) à (10.8), le double télescopage et les estimations (10.10) à (10.13) sont démontrés. Au §10.5, la convergence étroite, la projection en prix, la convergence forte des densités et le passage dans l’équation jointe sont établis. La borne (1.4) est établie sur la limite. Le théorème 4 est démontré sous (M), y compris la construction sur les trajectoires et la réalisation forte. Sa variante du §10.6 est établie sous (M) et (10.16). Le traitement du §6.3 utilise des noyaux centrés et la borne intérieure à second membre borné de la V5. Les estimations (3.4) et (16) sont établies pour tout $1<p<\infty$ avec des constantes uniformes à tailles et marges fixées. La formule de translation (6.6) est démontrée pour le flux limite. La preuve des bornes de flux utilise directement les noyaux centrés. La [V5](CALIBRATION_V5.md) impose la non-sortie d’un intervalle ouvert, ce qui empêche d’appliquer directement son théorème au bord accessible.

Le [client Lean](../verification/CIRAxioms.lean) vérifie les indices $1$ et $1/2$, la constante de compensation, une évolution à trois tests, les bornes (5.3) et (6.7) sous leurs hypothèses à tout rang et l’existence faible et la réalisation forte sous (T) et sous 2(ii) depuis $(0,0)$ pour $\nu=1/2$. Il contrôle aussi les dépendances axiomatiques de chaque déclaration.

~~~sh
lake build LSV.Calibration.CIR
lake env lean verification/CIRAxioms.lean
~~~
