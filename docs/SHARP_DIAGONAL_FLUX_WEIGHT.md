# Sharp diagonal weight for the monotone cumulative flux

Under the assumptions of [double cumulation](LOG_CONTRAST_DOUBLE_TAIL.md)
replace its numerical restriction by
$$
 \boxed{\log R<\pi(1-\|\rho\|_\infty^2).}
$$
The same nonlinear path uniqueness conclusion follows. In particular
the allowed zero-correlation contrast increases to $R<e^\pi$.
The sharpness assertion below concerns a specific flux inequality only.

## Two endpoint inequalities with one weight

Suppose $R>1$, put $L=\log R$, $\lambda=L/\pi$,
$B(y)=1+(R-1)H(y)$, $u=\log B(y)$ and use the fixed factor weight
$$
 \omega(y)=H'(y)\exp(-u/\lambda).
$$
Its ratio to the previous weight lies in $[e^{-\pi},1]$.
Its logarithmic derivative is bounded, so all regularity, mixed flux,
trace and drift estimates in the parent proof still apply.
In particular no derivative of $\theta(t,x)$ occurs.

For any absolutely continuous $J$ on a subinterval of $[0,L]$
with square integrable derivative and a zero at either endpoint,
$$
 \int e^{-u/\lambda}(\lambda J'^2-J'J)\,du
 =\lambda\int (h'^2-h^2/(4\lambda^2))\,du\ge0,
 \qquad h=e^{-u/(2\lambda)}J.
$$
This is the mixed endpoint Poincaré inequality. Reflect evenly at
the free endpoint and apply the Dirichlet inequality on the doubled
interval of length at most $2L$. The equality of integrands follows
by completing the square.

## Uniformity in price and time

At a fixed price and time, write $\beta=\theta/(R-1)$ and
$V=1-\beta+\beta B$. Use $D$ and $F$ of the parent proof.
For a threshold $z$ in the log coordinate set
$f(u)=B(y)D(y)$ and use the two primitives
$$
 J(u)=\int_0^u f(v)dv\quad(u<z),\qquad
 J(u)=-\int_u^L f(v)dv\quad(u>z).
$$
Apply the endpoint inequality separately, allowing the jump at $z$.
The adverse term of the flux with $F$ replaced by this step is
$$
 \beta\int\omega D J\,dy
 =\frac{\beta}{R-1}\int_0^L e^{-u/\lambda} fJ\,du
 \le\lambda\beta\int\omega B D^2\,dy
 \le\lambda\int\omega V D^2\,dy.
$$
Here $dB=B\,du$ and the signed primitive gives exactly the
subtraction of the total integral on the right of the threshold.
Averaging over thresholds distributed according to the pushforward
of $dF$ gives
$$
 \int\omega D Z_c\,dy\ge(1-\lambda)\int\omega(aV/n_1)D^2\,dy .
$$
Consequently the leading quadratic form in $\sqrt{aV/n_1}D,sP_y$
has determinant at least $1-\lambda-\|\rho\|_\infty^2>0$.
Sections 2–4 of the parent proof finish the argument. For $R=1$
the nonlinear correction vanishes identically.

## Why changing only the diagonal weight cannot improve this constant

For $\beta=1$ consider the abstract inequality
$\int m fJ\le c\int m f^2$ for all thresholds and inputs, with
any fixed positive integrable log-coordinate weight $m$.
At the two extreme thresholds use the respective left and right
primitives
$$
 J_1=e^{\alpha u}\sin(\alpha u),\qquad
 J_2=e^{\alpha u}\cos(\alpha u),\qquad
 \alpha=\pi/(2L),\qquad f_i=J_i'.
$$
Indeed $J_1(0)=J_2(L)=0$. Pointwise
$$
 \sum_i f_iJ_i=\alpha e^{2\alpha u}
 =\lambda\sum_i f_i^2.
$$
Adding the two inequalities forces $c\ge\lambda$ regardless of $m$.
One may approximate the extreme thresholds from inside and cut off
the inputs near the endpoints by dominated convergence. This proves
optimality for a diagonal weight uniform over independent inputs and
thresholds. Actual conditional laws may constrain these inputs.
This is neither a nonuniqueness result nor a sharpness assertion for
the stochastic equation. General (H), (L), (C) remain open.
No Lean certification is claimed.
