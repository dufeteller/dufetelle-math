# Moving tails of a dispersion-weighted joint score

Use the bounded elliptic hypotheses, matched levels, mixed trace,
density power input and strip assumptions of
[moving price tails](MOVING_PRICE_TAIL.md). Keep its mean
regularity condition for now. Replace its score test by (1) there
with the structural constant from the estimate below and
$$
 W=t\{1+N[(V-n)^2 |G|^2]+N[(V-n)^2]N[|G|^2]\},
 \qquad G=\nabla\log r,\quad N=P+R,\quad n=R(V).
$$
Here $r$ is the **joint** reference density and $P,R$ the
conditional probabilities at the same price. In particular this
alternative includes the marginal score, but charges it only with
dispersion. Then the original one-time and trajectory laws agree.
The separate mean regularity condition can be dropped if
$\operatorname{ess\,sup}_t\int q e^{\lambda W}<\infty$ near zero
for any one $\lambda>0$, however small, in addition to the moving
tail test. A sufficiently large parameter implies both conditions.

## Centering before estimating the mean derivative

Let $m=P(V)$, $\sigma^2=N[(V-n)^2]$, $K^2=W/t$,
$H^2=\int(\sqrt P-\sqrt R)^2$, $(X,Y)=\nabla\log(p/r)$.
Write $G_1$ for the price component. Define
$$
 B=\partial_x\log(m/n),\qquad B_0=P[(V/m-1)X].
$$
The marginal identity $PX=-(P-R)G_1$ and differentiation give
$$
 m(B-B_0)=(P-R)V_x+(P-R)[(V-n)G_1]-(m-n)PG_1
                 -(m-n)n_x/n .
$$
Indeed $m_x=P V_x+P[(V-m)(X+G_1)]$, and similarly for $n$
without $X$. Since $n_x=R V_x+R[(V-n)G_1]$, we have
$|n_x|\le C K$. Hellinger Cauchy-Schwarz gives
$|m-n|\le\sqrt2\sigma H$. Bounded contrast and bounded
primitive spatial derivatives now give
$$
 |B-B_0|\le C K H .
$$
In particular a small exponential moment of $W$ gives the scaled
mean estimate by the price lower bound and tail integration in
[local regularity](LOCAL_REFERENCE.md).

## Signed production

Use the exact integrated identity (1) of
[centered entropy](CENTERED_LYAPUNOV.md) with its weight equal to
one. Put $A=aV/m$, $c=\rho\eta\sqrt A$, $d=\eta^2$,
$h=\sqrt{m/n}$. Expanding its first two terms gives
$$
 P[-AX^2-2cXY-dY^2+B(AX+2cY)] .
$$
Replace $B$ by $B_0$. With $L_0=X-B_0$ and
$D^2=P[L_0^2+Y^2]$, one has
$mB_0=P[(V-m)L_0]$, hence $|B_0|\le C\sigma D$
and $P[X^2+Y^2]\le C D^2$. The replacement costs $C K H D$.
The resulting expression equals
$$
 -P[AL_0^2+2cL_0Y+dY^2]-a B_0 PX
 \le -c_0 D^2+C K H D ,
$$
since $P[AL_0]=aPX$ and $|PX|\le\sqrt2 H N[|G|^2]^{1/2}$.
For the remaining flux components in that identity,
$$
 |J_x|+|J_y|\le C(1+|G|+|n_x|).
$$
Thus $|h-1|P[J_x^2+J_y^2]^{1/2}\le C H K$ using
$\sigma\le C$ and the product term in $W$. No derivative of the
competitor mean remains. Young's inequality after the signed
integrations gives
$$
 E'\le C_*\int q H^2 W/t .
$$
The integrations are global, with the same strip cutoff assumptions
as in the cited identity.

The mean estimate supplies the forward bound from Gaussian tilting.
The moving tail proof applies directly with no additive scalar
errors. For the last assertion of the theorem, if the uniform
exponential integral is at most $M$, Jensen on a top fraction
$e^{-v}$ gives its average at most $(v+\log M)/\lambda$.
Hence the limiting upper logarithmic average of the tail coefficient
is at most $1/\lambda$ and $\lambda>13C_*$ suffices.

## A sufficient profile

If $N[|G|^4]^{1/2}\le C(1+u^2)/t$ with
$u=|x-x_0|/\sqrt t$ and $N[(V-n)^4]^{1/2}\le f(u)$
for bounded $f$ tending to zero, then
$W\le t+C'(1+u^2)f(u)$ by Cauchy-Schwarz. Gaussian price tails
give every fixed exponential parameter. The joint score itself
may have full quadratic growth after squaring and scaling.
This is a pair criterion. It neither derives concentration from
the primitive assumptions nor treats unbounded multipliers.
The argument is analytical and has not been checked by Lean.

[Reference variance discount](REFERENCE_VARIANCE_DISCOUNT.md) replaces the pair score and mean tests by one reference integral.
