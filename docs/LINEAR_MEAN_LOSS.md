# A linear loss in the competing exponential scale

> **Scope correction.** [Necessary wing growth](NECESSARY_WING_GROWTH.md) rules out a uniformly bounded reference mean on either wing for the exponential examples under its assumptions. This also excludes an affine log-mean scale. The coefficient checks below do not establish applicability to those examples.

## Conditional result

Take [moving exponential scale](MOVING_EXPONENTIAL_SCALE.md)
and assume also that $\rho$ is uniformly Lipschitz in price.
Retain the reference section assumptions and replace the two
conditional mean tests by the single competitor test
$$
 c_0\le e^{-c(x)}m(t,x)\le C_0(1+|x|). \tag{1}
$$
Then the same one-time comparison and fixed-law path conclusion
hold. Neither a competitor density nor an upper bound uniform in
price on the normalized competitor mean is needed.

Indeed the reference bound $n\asymp e^{c(x)}$ is automatic here.
With $z=y-c(x)$, $B=e^{z/2}$, $w_0,Z$ as in the linked proof,
$|e^z-1|\le C(1+e^z)|Z|$. Since $(1+e^z)/(Bw_0)$ is in
$L^2_z$, (1) of the reference section estimates there gives
$R(e^z)=1+o(1)$ uniformly at zero. On closed positive strips
both $R(e^z)$ and $R(e^{-z})$ are uniformly bounded by the strip
norm and Cauchy-Schwarz, giving the lower bound by Jensen.
The same reasoning applies to $V$ by comparability.

## 1. A fixed elliptic test with a variable gap

Use the conjugated forward equation and notation of section 2 of
the linked proof. Put $g=e^{c(x)}/m$ so $C^{-1}/(1+|x|)\le g\le C$.
We need the following pointwise-in-price estimates on principal
pairs, with norms in the factor and summation over components:
$$
 \|U\|\le Cg\|v\|,\quad \|J\|\le C\sqrt g\|v\|,\qquad
 \langle U,v\rangle-\|J\|^2\ge c_*g\|v\|^2 . \tag{2}
$$
Use the smooth truncations $B_N$ in the linked proof,
$H_N=T^* B_N$, $\mathcal P_N=H_N^*H_N$, and set
$$
 f=(1+K\mathcal P_N-\partial_{yy})^{-1}v,\qquad
 E_N=\langle v,f\rangle=\|f\|^2+K\|H_Nf\|^2+\|f_y\|^2 .
$$
Here norms are now spatial. For fixed $N$ this is a coercive
symmetric form equivalent to $H^1$ with $H^2$ resolvent regularity
by difference quotients. The constants for these two assertions
may depend on $N$. The estimates below do not.

Test $2v_t$ against $f$. First use the truncated principal
operators. Write $a_1=\|H_N f_y\|$, $a_2=\|f_{yy}\|$.
The factor term satisfies
$$
 \langle v,f_{yy}\rangle
 \le -a_2^2-Ka_1^2+C K a_1\|H_Nf\| .
$$
This follows by the commutator identity of the linked proof.
For the price term substitute the resolvent equation exactly:
$$
 -\langle U,\mathcal P_Nf\rangle
 =K^{-1}[-\langle U,v\rangle+\langle U,f-f_{yy}\rangle].
$$
The mixed term has magnitude at most
$2\|J\|(a_1+C\|H_Nf\|)$. Pay for $2\|J\|a_1$ with
$(1-\delta)Ka_1^2+\|J\|^2/((1-\delta)K)$.
Choose $\delta$ small by (2), then choose $K$ large to absorb
$C\|U\|^2/K^2$ from the $f_{yy}$ term. This leaves a fixed
multiple of $\int g|v|^2$ on the favorable side.

Let $F_N(x)=\int (|f|^2+K|H_Nf|^2+|f_y|^2)\,dy$.
The lower order products of the linked calculation are bounded by
$$
 C A(t)\int\|v(x,\cdot)\|_2\sqrt{F_N(x)}\,dx
$$
after integration in price, with the following minor convention.
When $B_N f$ or $\partial_x(B_N f)$ occurs, include their squared
norms in $F_N$ as well. This increases its integral by at most
a structural multiple since $\|H_Nf\|^2=\|\partial_x(B_N f)\|^2+
\|B_N f\|^2/4$. The multipliers involving $B_N f_y$ are supported
where $z$ is bounded above, hence are controlled by $f_y$.
Here $A(t)=C(1+t^{-\alpha})$ for the initial pair with
$1/4<\alpha<1/2$, and a fixed strip constant for continuation.
Damping of the second component is favorable since the resolvent
acts separately on each component.

Young's inequality therefore gives
$$
 E_N'+c\int g|v|^2
 \le C A(t)^2\int(1+|x|)F_N(x)\,dx+\mathcal R . \tag{3}
$$
An additive error $e$ in the normalized price flux costs
$C\int(1+|x|)|e|^2$ by the same resolvent substitution.
Mixed errors cost $C\|e\|^2$ by the retained $a_1^2$ term.
First order errors paired with the indicated trace norms cost
$CE_N+C\|e\|^2$. Constants on a fixed positive interval may
depend on its endpoints for the errors.

## 2. A logarithmic bound for the weighted trace

For small fixed $\lambda>0$ the elliptic equation implies
$$
 \int e^{2\lambda |x|} F_N(x)\,dx
 \le C\left\|e^{\lambda |x|}\int |v(x,y)|\,dy\right\|_{L^2_x}^2 .
 \tag{4}
$$
Test with $a^2 f$ where $a$ is a bounded truncation of
$e^{\lambda|x|}$ with $|a'|\le\lambda a$.
The price form becomes $K\|H_N(af)\|^2-K\|a'B_Nf\|^2$,
and the error is absorbed since $\|B_Naf\|\le2\|H_N(af)\|$.
The right side is bounded by the price norm in (4) times
$\|\sup_y|af|\|_{L^2_x}$, controlled by the factor $H^1$ norm.
The product rule then controls the two extra terms of $F_N$.
Pass to the limit by monotone convergence on the resulting bound.

Use the original difference smoothed in the factor at radius
$\epsilon\le1$ before multiplying, as in moving exponential scale.
Its weighted absolute price marginal in (4) has squared norm at
most $C t^{-1/2}(1+t^{-2\alpha})$ in the initial pair and is
bounded on the remaining fixed strip. This follows by conditional
Cauchy-Schwarz, $\|q_t\|_\infty\le C t^{-1/2}$ and all fixed
exponential moments of price and factor, uniformly in smoothing.
Let $M(t)=C(1+t^{-2})$ dominate these bounds. Splitting at
$|x|=\lambda^{-1}\log^+(M(t)/E_N)$ or using Jensen under
normalized $F_N$ gives
$$
 \int(1+|x|)F_N\le C E_N(1+\log^+(M(t)/E_N)).
$$
Thus the right side of (3) is bounded by
$k(t)E_N(1+\log^+(1/E_N))+\mathcal R$ with
$k(t)=C A(t)^2(1+|\log t|)$ integrable at zero.
This logarithmic modulus has divergent reciprocal integral at zero.

## 3. Principal pairs and limits on fixed positive intervals

In the initial pair use $v=(e^{x/2}Bw d,t^{-\alpha}Ze^{x/2}Bw d)$.
The diagonal normalized price multiplier is comparable to $g$,
and the mixed one is $\rho\sqrt{A_p/W}$ with $A_p=aV/m$.
The two rank corrections are bounded in section norm by
$Cg\epsilon_t\|v\|$ and $C\sqrt g\epsilon_t\|v\|$ respectively,
where $\epsilon_t=t^{\alpha-1/4}+\sup_x\|ZBw_0R\|_2$.
This follows by the same centered functional estimate as in
moving exponential scale: the reference denominator is $n$ and
the mixed rank fraction $\sqrt m/(\sqrt m+\sqrt n)$ stays in
$[0,1]$. Thus (2) holds for a fixed sufficiently short interval.

On positive strips use the common projected pair of section 4
there. Its coercivity constant now contains $e^{c(x)}/m=g$
and the mixed square is still at most $\kappa^2$ times the
price pairing. The replacement errors have relative bounds
$Cg\sqrt\delta,C\sqrt g\sqrt\delta$ with approximation accuracy
$\delta$. The lowered mixed derivative costs at most
$C_\delta\sqrt g\|v\|$ in a section. Thus (2) applies with
small fixed approximation error. All lower order products have
the bounds stated after (2) since $g$ is bounded above.

Here are details justifying the energy argument without assuming
a competitor density. Work on a fixed positive interval $[s,r]$
and convolve in the factor first. For the principal formulas use
the smoothed difference $d^\epsilon$ with the **original**
coefficients and $l^\epsilon=\int Vd^\epsilon\,dy$. Its section
mass is still zero. The true convolved fluxes differ from these
formulas by errors tending to zero in space-time $L^2$ after
normalization, also with the price weight $1+|x|$ in (3).
Indeed diagonal commutators cost $O(\epsilon)$ times the smoothed
positive weighted measures, of norm $O(\epsilon^{-1/2})$ on the
strip. For the rank terms use
$|l^\epsilon-l|\le C\epsilon q(P+R)(e^y)$ and translation
continuity in the weighted section norm for $R$ times the
normalized multipliers. The latter convergence follows by
dominated convergence over price and time: the strip section
norm is bounded, all translated exponential weights are locally
comparable, and every fixed exponential price weight times
$q(P+R)(e^y)$ is square integrable by the marginal and factor
moments. The factor drift commutator has the same diagonal bound.
These arguments apply before lowering the mixed projection
derivative, so errors require no derivative of a smoothed mean.

For fixed $\epsilon$ all smoothed fluxes have every exponential
spatial weight in space-time $L^2$ on the strip by the same
moment argument. Use the actual equation tested with the
truncated resolvent. Terms where $B_N$ differs from $B$ tend
to zero in integrated absolute value as $N\to\infty$.
Indeed the differences and their spatial derivatives up to
order two grow at most exponentially in $|x|+|y|$ and are
supported where $|z|>N$. The resolvent $H^2$ bound costs at
most $Ce^{CN}$ by the difference quotient estimate with
ellipticity inverse and coefficient Lipschitz norms bounded by
$Ce^{CN}$. The weighted tails dominate this loss. The time
chain rule holds for fixed truncation by the $L^2,H^{-2}$
pairing as in negative Sobolev comparison.

## 4. Initial dual trace independent of truncation

For $a_0=B/(1+B)$, $\|a_0 f\|_{H^1}\le C\sqrt{E_N}$
uniformly in $N$, by $a_0\le C B_N$, the relative derivative
bounds and $a_0\le1$. Hence
$E_N(v)\le C\|v/a_0\|_{H^{-1}}^2$ by duality.
For unsmoothed measures this denotes the quadratic form extended
by duality. At each fixed positive endpoint the weighted smoothed
measures converge to the weighted measures in this last norm:
translation of a test in $y$ costs at most $\sqrt\epsilon$
times its factor derivative norm at each price, and weight
differences cost $O(\epsilon)$ times an exponential weight.
The absolute weighted price marginals are in $L^2_x$.

For the first component $v/a_0=F(x,y)d$ where
$F=e^{x/2}(1+B)w$ has at most exponential growth together with
its first derivatives. Its negative norm tends to zero.
To see this, couple each solution to the same frozen law as in
[finite mixtures](FINITE_LABEL_ENERGY.md) at the single label.
The auxiliary price uses scalar variance $a$ and the auxiliary
factor uses the loadings at $(x_0,y_0)$. The estimate
$E|A_p-a|^2\le Ct$ follows from the lower mean bound after
subtracting $V(t,x,c(x))$, using conditional Jensen and
$E[e^{2|z|}|Z|^2]\le Ct$. The same holds for the reference.
The scalar Lipschitz bounds, the strict gap, spatial Lipschitz
correlation and displacement moments give squared coupling error
$O(t^2)$ by isometry and Grönwall. Thus
$|\widehat d(\xi)|\le Ct|\xi|$.
Also the total variation of $(F-F(x_0,y_0))d$ is $O(\sqrt t)$.
Integrating the two bounds in the negative norm below frequency
$t^{-1/2}$ costs $O(t(1+|\log t|))$ for the squared norm.
For the constant part of $F$ use instead cutoff $M/\sqrt t$
for fixed $M$, costing $O(M^2t)$ there. The high-frequency
estimate of finite mixtures for $Fd$ costs $C/M$ above that
cutoff, since its absolute price marginal has squared norm
$O(t^{-1/2})$. The weight-difference low-frequency bound at
the enlarged cutoff costs $O(t(1+|\log t|+\log M))$.
Let $t$ decrease first and then $M$ increase.

For $ZFd$ the total variation is $O(\sqrt t)$ and the absolute
price marginal has squared norm $O(\sqrt t)$ by the fourth
displacement moment and exponential integrability. The cutoff
$t^{-1/2}$ gives squared negative norm $O(t(1+|\log t|))$,
which still tends to zero after multiplication by $t^{-2\alpha}$.

## 5. Conclusion

In (3) compare with the scalar integral inequality starting at
$E_N(s)+\int_s^r|\mathcal R|$. Its upper bound at the right
endpoint tends to zero with that starting value, uniformly in
the length of the initial interval by integrability of $k$ and
Osgood's lemma. First take the upper limit in $N$, then in the
smoothing radius tending to zero, then let $s$ decrease to zero.
Sections 3 and 4 make the starting bound tend to zero in that
order. Pairing with any compact smooth test is controlled by
$\sqrt{E_N}$ times its truncated form norm, eventually fixed on
the test support. Thus the original difference is zero at each
initial date. On the remaining strip start from equality and
repeat with the projection weight. Occupation and the fixed-law
argument finish the proof.

This is an analytical comparison without Lean verification.
The competitor lower bound and at most linear upper loss, the
reference section estimates, unit factor diffusion and bounded
drift are additional restrictions. It does not settle the
primitive (H), (L), (C) question.

[Removing the upper mean test](NO_UPPER_MEAN_TEST.md) avoids the inverse gap on factor terms and gives a fixed-center version without competitor tests.
