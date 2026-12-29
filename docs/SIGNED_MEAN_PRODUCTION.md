# Retaining the signed mean difference in the production estimate

Use [weighted joint flatness](WEIGHTED_JOINT_FLATNESS.md) and its
assumptions, with no fourth moment test. This note gives a different
coercivity condition and reduces the cross term to the actual mean
difference. It does not show that the remaining cost vanishes.

Write $P=p/q,R=r/q$, $m=P[V], n=R[V], \Delta=m-n$,
$G=\nabla\log r$, $S=t|G|^2$, $Z=(V-n)^2$, $N=P+R$.
Let $H$ be the conditional Hellinger distance and
$(X,Y)=\nabla\log(p/r)$. Set
$$
 A=aV/m,\quad c=\rho\eta\sqrt A,\quad d=\eta^2,\quad
 g=1-\rho^2,\quad B=\partial_x\log(m/n).
$$
Use the additional uniform gap, for some $\gamma>0$,
$$
 \frac{\Delta+\sqrt{m\,P[(V-n)^2/(Vg)]}}{2m}\le1-\gamma .
 \tag{1}
$$
Under this condition, if a difference exists and
$y=1+\log(1/E)$ for the relative entropy, the remaining leading
term can be taken to be
$$
 \int q\Delta^2 N[S]\,dx . \tag{2}
$$
This distinguishes cancellation of positive and negative multiplier
deviations even when their variance is large.

## 1. One mixed integration by parts

In [the exact entropy computation](CENTERED_LYAPUNOV.md) take unit
weight. For the mixed mismatch use just the integration in price
of $2\iint r(c-c_2)\partial_x(f_y)$, $f=p/r$,
$c_2=\rho\eta\sqrt{aV/n}$. Since
$c-c_2=(\sqrt{n/m}-1)c_2$, its contribution to twice the
entropy derivative is
$$
 P[cBY]-2(\sqrt{n/m}-1)P[(\partial_x c_2+c_2G_x)Y]
$$
inside the price integral. Here $G_x$ denotes the price component.
Together with the price mismatch this gives principal terms
$$
 -\mathcal Q+B P[AX+cY],\qquad
 \mathcal Q=P[AX^2+2cXY+dY^2].
$$
The remaining absolute cost is bounded by
$C|\Delta|(1+|n_x|+P[|G|^2]^{1/2})\sqrt{\mathcal Q}$
by bounded primitive spatial derivatives, ellipticity and the
price calculation there. This representation uses a different
mixed coefficient from the signed combination in the earlier notes.

## 2. Center before differentiating

The shared price marginal gives the exact identity
$$
 mB=P[(V-n)X]+(P-R)[V_x+(V-n)G_x]
       -\Delta(\partial_x\log q+n_x/n).
$$
Indeed differentiate $q\Delta=\int(V-n)(p-r)$ and use
$\int(p-r)=0$. This retains the signed difference in front of
the entire marginal score. By Hellinger Cauchy-Schwarz, with
$B_* =P[(V-n)X]/m$,
$$
 |B-B_*|\le C H(1+N[Z|G|^2]^{1/2})
     + C|\Delta|(R[|G|^2]^{1/2}+|n_x|).
$$

In the Hilbert space with squared norm $\mathcal Q$ the two
functionals $B_*$ and $P[AX+cY]$ have squared dual norms
$P[(V-n)^2/(Vg)]/(am)$ and $a$, respectively, and inner product
$\Delta/m$. Indeed the second representer is the constant vector
$(1,0)$ and the first follows by inverting the diffusion matrix.
For any two representers $u,v$ and vector $w$,
$$
 \langle u,w\rangle\langle v,w\rangle
 \le \tfrac12(\langle u,v\rangle+\|u\|\|v\|)\|w\|^2 .
$$
For nonzero vectors normalize both and discard the negative
square in the sum-and-difference identity. Zero cases are immediate.
Thus (1) absorbs the principal product with a uniform gap.
Young's inequality gives
$$
 tE'+c_\gamma t\int q\mathcal Q
 \le C_\gamma(t+t^{1-2\kappa})E+
 C_\gamma\int q\{H^2 N[ZS]+\Delta^2 N[S]\}.
 \tag{3}
$$
Here $|n_x|\le Ct^{-\kappa}$ and $\Delta^2\le C H^2$.
In particular no derivative of the competitor mean appears.

## 3. Quantitative scope

At zero correlation the strict pointwise gap is equivalent to
$$
 n(P[1/V]-1/m)<4 .
$$
Indeed square against the positive quantity $m+n$ in (1) at
$\gamma=0$, with strict inequality. A fixed slack on this last
test gives a uniform gap by the primitive bounds. For
$0<v_-\le V\le v_+$ and $D=v_+/v_-$,
$$
 n(P[1/V]-1/m)\le (\sqrt D-1)^2 .
$$
To see this use $1/V\le(v_-+v_+-V)/(v_-v_+)$ and maximize
the difference with $1/m$ at $m=\sqrt{v_-v_+}$.
Hence $D<9$ suffices for (1) at zero correlation.
For $|\rho|\le\rho_0<1$ a simple sufficient bound is
$$
 (\sqrt D-1)^2+\rho_0^2(D+2+1/D)<4.
$$
Indeed it suffices to have
$n(P[1/V]-1/m)+\rho_0^2(m+n)^2/(mn)<4$
after replacing $g$ by its lower bound. These are thresholds
for this coercivity calculation only, not for uniqueness by themselves.

## 4. What is still needed

Apply the same-draw absorption of weighted joint flatness to (3),
with tolerance small compared with the coercivity constant. On
discarded dates the unrestricted bound is $CE(y+L)$ for the score
terms by the retained exponential moment and $H^2\le2$. Thus a
sufficient additional condition for uniqueness is that (2) divided
by $E y$ have vanishing logarithmic average near zero on dates
where $0<E<1$. Indeed the derivative inequality divided by $Ey$
and integrated against $dt/t$ then contradicts $y\ge c/t$,
sending the same-draw tolerance to zero. The additive terms are
integrable after division since $\kappa<1/2$ and $L$ has bounded
dyadic averages. As before the fixed-coefficient strip argument
identifies path laws once entropy vanishes.

For any fixed $\delta>0$ the part of (2) on factor draws with
$Z>\delta$ is bounded by $C\delta^{-1}\int q H^2 N[ZS]$.
Only the near-mean score remains for this approach. Replacing
$\Delta^2$ by $C H^2 N[Z]$ would lose the cancellation gained
in section 2. No control of (2) from the primitive assumptions
alone or Lean verification is claimed.

[Moving entropy weight](ADAPTIVE_MEAN_COERCIVITY.md) removes the rank threshold while retaining the signed mean difference.
