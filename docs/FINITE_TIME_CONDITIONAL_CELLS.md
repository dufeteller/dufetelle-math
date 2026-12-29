# Conditional concentration on price intervals at positive times

Use exactly the setting of [quadratic comparison](QUADRATIC_LOCAL_FACTOR_SLOPE.md).
There exist $r_0,t_0,c,C>0$ such that for $0<t<t_0$, $|z|\le r_0$,
$I=[x_0+z-\sqrt t,x_0+z+\sqrt t]$, and $h\ge0$,
$$
 \frac1{|I|}\int_I P(t,x)
 [\,|Y-y_0-k_t(x-x_0)|>C(z^2+\sqrt t)+h\,]\,dx
 \le C e^{-c h^2/t}. \tag{1}
$$
This uses the disintegration at the given date. For prescribed
space-time versions use almost every date. In particular for every
finite $p\ge1$ and two solutions,
$$
 \left(\frac1{|I|}\int_I
 [W_p(P_1(t,x),P_2(t,x))^p+|m_1(t,x)-m_2(t,x)|^p]\,dx\right)^{1/p}
 \le C_p(z^2+\sqrt t). \tag{2}
$$
For the multiplier term take $t$ sufficiently small depending on
$p$. All constants are independent of the cell and of the solutions
with the stated common bounds. The price integration is unweighted.

## 1. A lower bound with the full price tilt left in place

Retain the center paths, $\lambda,H_s$ of the linked proof with
terminal displacement $z$. Write $r=|z|$, $a_*=a(s,x_s^*)$ and
$F_t(x)=\exp(\lambda(x-x_0)-\lambda^2 H_t/2)$.
On the whole cell we claim
$$
 F_t(x)q(t,x)\ge c t^{-1/2}\exp(-C(1+r^4/t)). \tag{3}
$$
Use the scalar price diffusion with Brownian volatility $\sqrt a$.
Tilt by the stochastic exponential with integrand $\lambda\sqrt a$,
a true martingale for each fixed $t$. The new drift is
$(\lambda-1/2)a$. Under this law $F_t q$ is the terminal density
weighted by
$$
 \exp\left(\tfrac12\int_0^t
 [\lambda^2(a(s,X_s)-a_*)-\lambda a(s,X_s)]\,ds\right).
$$
On $\sup_{s\le t}|X_s-x_s^*|<R\sqrt t$ this is at least
$\exp(-C_R(r^2/\sqrt t+r))$ by spatial Lipschitz continuity.

For completeness the tilted terminal density restricted to that tube
is at least $c/\sqrt t$ on $I$ for a fixed sufficiently large $R$.
In time $u=s/t$ and space $v=(X_s-x_s^*)/\sqrt t$ the drift has
absolute value at most $C(r|v|+\sqrt t)$ and the variance has the
original ellipticity bounds. Extend the drift by clipping its space
argument to $[-R,R]$. Choose $R$ using Gaussian kernel bounds for
a drift bounded by one, then shrink $r_0,t_0$ to achieve that bound
on the extended drift. The unrestricted time-one density from zero
has a uniform positive lower bound on $[-1,1]$. By the strong
Markov property the contribution after first exit is at most
$\sup_{0<v\le1} C v^{-1/2}\exp(-c(R-1)^2/v)$, smaller than half
that lower bound. The stopped dynamics agree inside the tube.
This proves (3) by $r^2/\sqrt t\le(1+r^4/t)/2$. Keeping $F_t$
inside (3) avoids a loss of order $r/\sqrt t$ across the cell.

## 2. A variable terminal test strength

For $0\le d\le d_0$ put $B=r^2+\sqrt t+d$ and use the same test
$G_s$ and cutoff $\chi$ as in the linked proof with
$\mu_s=(1+L(1-s/t))B/t$. Then
$$
 \mathbb E[\chi G_t]\le C\exp(C B^2/t). \tag{4}
$$
Indeed the projection and conditional cosh estimate there do not
depend on the choice of $\mu$. In the displayed generator expansion
the positive linear displacement coefficient is bounded by
$C(r^2+(1+L)rB)/t^2$. Choose $L$ large and then $r_0$ small so it
is at most $LB/(2t^2)$. The negative derivative of the strength
absorbs it with residual rate $O_L(1/t)$ from the tanh inequality.
The remaining rates are bounded by
$C_L(B^2/t^2+(r+B)/t)$ since $r^2 B\le B^2$.
All tail and cutoff errors are bounded by
$C_L t^{-2}\exp(C_L(r+B)/t-c/s)$, integrable uniformly after
shrinking $r_0,d_0,t_0$. Gronwall gives (4) since $B^2/t\ge1$.
This also covers $z=0$.

## 3. Transfer to unweighted conditional probabilities

Combine (3) and (4). On the cell and $|Y-y_0|\le1/2$ the cutoff
is one for small $r_0,t_0$. For any $u>0$ the normalized integral
of the conditional probability of this event intersected with
$|Y-y_t^*|>u$ is bounded by
$$
 C\exp((C_1 B^2-Bu)/t).
$$
Take $u=K(r^2+\sqrt t)+h$ and $d=\epsilon h$. For $0\le h\le1$
choose $\epsilon>0$ so $\epsilon\le d_0$ and $C_1\epsilon\le1/2$,
then $K>C_1+1$. The exponent is at most $-\epsilon h^2/(2t)$.
The omitted half-unit tail costs $C e^{-c/t}$: (3) gives
$q\ge c t^{-1/2}\exp(-C(1+r^2/t))$ on $I$, and the unconditional
factor tail beyond the fixed radius is exponentially small, so
shrink $r_0$ once more. For $h>1$ use the same density lower bound
and the unconditional factor tail at radius $h/2$, since the center
displacement is uniformly small. Finally
$|y_t^*-y_0-k_t(x-x_0)|\le C(r^2+\sqrt t)$ throughout the cell.
Increasing the threshold constant proves (1).

Integrating the tail proves the conditional moment bound around
the common point $y_0+k_t(x-x_0)$. The triangle inequality through
that point gives the Wasserstein estimate. For $V$ use local
Lipschitz continuity on the half-unit box and the Gaussian factor
tail with the same density lower bound outside. For each fixed
$p$ the latter still gives $O_p(e^{-c/t})$ after multiplication
by $C_p\exp(p C_J Y^2)$ for sufficiently small $t$. Conditional
Jensen and the triangle inequality give (2).

The proof gives neither a pointwise-in-price bound nor an estimate
proportional to a discrepancy of the two laws. In particular the
right side need not vanish at a fixed positive time. This analytical
result does not establish uniqueness and has not been verified in Lean.

[Homogeneous comparison](HELLINGER_CELL_COMPARISON.md) bounds mean differences by the weighted Hellinger distance and its spatial derivative.
