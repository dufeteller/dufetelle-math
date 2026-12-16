"""Independent exact four-step instance of the tree in V13, §20.1.

The rational shock below is selected for this replay. All propagation and
comparisons use Fraction. Only the displayed prices are rounded.
"""

from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as Q
import json

N = 4
shock = (Q(1, 1024), Q(-1, 512), Q(3, 2048), Q(-1, 1024), Q(1, 2048), Q(1, 512))
factor_move = ((-1, Q(1, 4)), (0, Q(1, 2)), (1, Q(1, 4)))
price_transition_weights = ((-1, Q(17, 33)), (0, Q(-1)), (1, Q(16, 33)))

def variance(j):
    y = Q(j, 4)
    return 1 + y / (16 * (1 + y*y))

def relative_shock(n, i):
    start = 0 if n < N//2 else 3
    x, y, z = shock[start:start+3]
    b = max(Q(-1), min(Q(1), Q(i, 8)))
    return x + y*b + z*(1-abs(b))

def propagate(lines, n, run):
    total = lines[0]
    mass = defaultdict(Q)
    occupation = defaultdict(Q)
    dmass = defaultdict(Q)
    doccupation = defaultdict(Q)
    for (i, j), (p, dp) in total.items():
        mass[i] += p
        occupation[i] += p*variance(j)
        dmass[i] += dp
        doccupation[i] += dp*variance(j)
    transition = {}
    for i, j in total:
        v = variance(j)
        j_base = v*mass[i]/(4*occupation[i])
        k = relative_shock(n, i)
        if run == 'updated':
            J, dJ = j_base*(1+k), Q(0)
        else:
            J = j_base
            dJ = J*(k+dmass[i]/mass[i]-doccupation[i]/occupation[i])
        if not 0 < J < 1:
            raise ValueError("Invalid movement probability")
        transition[i, j] = (J, dJ)
    result = []
    for line_index, line in enumerate(lines):
        new = defaultdict(lambda: [Q(0), Q(0)])
        for (i, j), (p, dp) in line.items():
            J, dJ = transition[i, j]
            for di, q in price_transition_weights:
                jp = 1-J if di == 0 else J*q
                djp = dJ*q
                for dj, f in factor_move:
                    z = (i+di, j+dj)
                    new[z][0] += p*jp*f
                    new[z][1] += (dp*jp+p*djp)*f
        if line_index == 1 and n+1 == N//2:
            new = {key: v for key, v in new.items() if key[0] >= 0}
        if line_index == 2 and n+1 in {N//3, 2*N//3}:
            new = {key: v for key, v in new.items() if key[0] >= -2}
        result.append(new)
    if sum(v[0] for v in result[0].values()) != 1:
        raise ArithmeticError("The full line lost probability mass")
    if sum(v[1] for v in result[0].values()) != 0:
        raise ArithmeticError("The tangent full line changed probability mass")
    return result

def price(run):
    lines = [{(0,0): (Q(1), Q(0))} for _ in range(3)]
    for n in range(N):
        lines = propagate(lines, n, run)
    weights = (lambda i: Q(i>=1, 2), lambda i: max(Q(0), min(Q(1), Q(i+2,4)))/2)
    return tuple(sum(weights[l-1](i)*v[col] for l in (1,2) for (i,j),v in lines[l].items())
                 for col in (0,1))

def budget():
    D, R, d = Q(0), Q(0), Q(2,31)
    stages = []
    for n in range(N):
        K = max(abs(relative_shock(n, i)) for i in range(-n, n+1))
        if D >= 1:
            raise ValueError("The tangent certificate requires a smaller shock")
        c = K+(1+K)*d*D/(1-D)
        D, R = D+(1+D)*c, (1+d)*R+d*D*(K+D)/(1-D)+D*c
        stages.append({'K': str(K), 'D': str(D), 'R': str(R)})
    return R, stages

def display(value):
    with localcontext() as ctx:
        ctx.prec = 22
        return str(Decimal(value.numerator)/Decimal(value.denominator))

def main():
    reference, tangent = price("reference")
    updated, _ = price("updated")
    remainder_budget, stages = budget()
    error = abs(updated-reference-tangent)
    bound = remainder_budget*reference
    if error > bound:
        raise ArithmeticError("The exact price exceeded the tangent error bound")
    print(json.dumps({
        "steps": N,
        "shock": list(map(str, shock)),
        "reference_price": display(reference),
        "tangent_update": display(tangent),
        "updated_price": display(updated),
        "absolute_tangent_error": display(error),
        "certified_bound": display(bound),
        "exact_bound_holds": True,
        "exact_bound": str(bound),
        "budgets": stages,
    }, indent=2))


if __name__ == "__main__":
    main()
