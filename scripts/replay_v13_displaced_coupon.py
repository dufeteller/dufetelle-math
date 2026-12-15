#!/usr/bin/env python3
"""Independently enclose V13 §42 coupon prices with Arb ball arithmetic."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

from flint import acb, acb_series, arb, ctx

from replay_v13_cboe_quotes import read_public_csv, replay

ctx.prec = 100
ctx.cap = 2
I = acb(0, 1)
xi = arb(1) / 5
rho = -arb(7) / 10
y0 = arb(1) / 25
kappa = 2
nu = 4
damping = arb(1) / 4
cutoff = 512

def exact(x):
    q = Fraction(x)
    return arb(q.numerator) / q.denominator

# Principal affine branch. The integer CIR shape permits an ordinary power
# instead of taking logarithms of the two affine denominator factors.
def core(c,z,h,analytic):
    q = rho*xi*c*z-kappa
    delta_squared = q*q-xi*xi*c*c*z*(z-1)
    if isinstance(delta_squared, acb_series):
        if not delta_squared[0].sqrt(analytic=analytic).is_finite():
            return acb('nan'), acb('nan')
        delta = delta_squared.sqrt()
    else:
        delta = delta_squared.sqrt(analytic=analytic)
    m = (-h*delta).exp()
    g = (delta+q)/(delta-q)
    b = -(delta+q)*(1-m)/(xi*xi*(1+g*m))
    a = (-nu*h*(q+delta)/2).exp()*((1+g)/(1+g*m))**nu
    return a,b

def phi(c,z,reset,analytic):
    h = arb(1)/2 if reset else arb(1)
    a,b = core(c,z,h,analytic)
    if reset:
        e = (-kappa*h).exp()
        s = xi*xi*(1-e)/(2*kappa)
        return a*(y0*e*b/(1-s*b)).exp()/(1-s*b)**nu
    return a*(y0*b).exp()

def real_contour_value(c,d,K=None,derivative=None,tol='1e-18'):
    cs = acb_series([acb(c),int(derivative=='c')],prec=2) if derivative else acb(c)
    ds = acb_series([acb(d),int(derivative=='d')],prec=2) if derivative else acb(d)
    if K is not None:
        weight = K-ds
        log_strike = (weight/(1-ds)).log()
    # Symmetrization gives the real integrand on the real axis and its
    # holomorphic extension on Arb integration boxes.
    def integrand(u,analytic):
        try:
            total = 0
            for sign in (1,-1):
                z = -damping+sign*I*u
                val = phi(cs,z,K is None,analytic)
                if K is None:
                    value = -val/z
                else:
                    value = weight*(-z*log_strike).exp()*val/(z*(z-1))
                if derivative and not isinstance(value,acb_series):
                    return acb('nan')
                total += value[1] if derivative else value
            return total/(2*arb.pi())
        except ValueError:
            return acb('nan')
    width = 32 if arb(tol) < arb('1e-22') else cutoff
    result = sum(acb.integral(integrand, left, min(left+width, cutoff),
                              abs_tol=arb(tol), rel_tol=arb(tol))
                 for left in range(0, cutoff, width)).real
    if not result.is_finite():
        raise ArithmeticError('non-finite finite-frequency enclosure')
    return result

def centered_complex_box(x,halfwidth):
    return acb(x+arb(0,halfwidth),arb(0,halfwidth))

def tail(c,d,K=None):
    """Bound the entire semi-infinite affine tail including the payoff factor."""
    # Normalize the Riccati quantities by frequency and enclose v = 1/u down to zero.
    h = arb(1)/2 if K is None else arb(1)
    v = arb(0.5/cutoff,0.5/cutoff)
    t = I-damping*v
    q0 = rho*xi*c*t-kappa*v
    delta = (q0*q0-xi*xi*c*c*t*(t-v)).sqrt(analytic=True)
    rate = delta.real.lower()
    if not rate > 0:
        raise ArithmeticError('nonpositive tail discriminant')
    mRadius = (-h*cutoff*rate).exp().upper()
    m = acb(arb(0,mRadius),arb(0,mRadius))
    g = (delta+q0)/(delta-q0)
    b = -(delta+q0)*(1-m)/(xi*xi*(1+g*m))
    if not b.real < 0 or not (1+g*m).real > 0 or not (1+g).real > 0:
        raise ArithmeticError('uncontrolled tail branch or B')
    C = (abs(1+g).upper()/abs(1+g*m).lower())**nu
    decay = nu*h*(q0+delta).real.lower()/2
    # For u >= cutoff the damped payoff denominators have modulus above one.
    # For the reset, Re(B) < 0 bounds both CIR transition factors by one.
    if K is not None:
        w = K-d
        l = (w/(1-d)).log(analytic=True)
        decay -= y0*b.real.upper()+abs(l.imag).upper()
        C *= abs(w).upper()*(damping*l.real.upper()).exp()
    if not decay > 0:
        raise ArithmeticError('nonpositive tail decay')
    return (C*(-decay*cutoff).exp()/(arb.pi()*decay)).upper()

def oracle(c,d,K=None,derivative=None,tol='1e-18'):
    radius = exact('0.001')
    if derivative:
        # Cauchy's estimate applies to the tail on the surrounding parameter disk.
        remainder = tail(centered_complex_box(c,radius),centered_complex_box(d,radius),K)/radius
    else:
        remainder = tail(acb(c),acb(d),K)
    return real_contour_value(c,d,K,derivative,tol)+arb(0,remainder.upper())

# The exact dyadic preconditioner is chosen from the interval Jacobian at each
# rational candidate. The test validates it before using the residual.
def certify(guesses, changes, point_tolerance='1e-18'):
    c, d = map(exact, guesses)
    radius = exact('0.000000002')
    box_c, box_d = c + arb(0, radius), d + arb(0, radius)
    strikes = [exact('0.9'), exact('1.1')]
    target = [exact(base) + exact(move)/10000
              for base, move in zip(('0.02142', '0.12141'), changes, strict=True)]
    residual = [oracle(c, d, strike, tol=point_tolerance) - price
                for strike, price in zip(strikes, target, strict=True)]
    jacobian = [
        [oracle(box_c, box_d, strike, derivative=coordinate, tol='1e-7')
         for coordinate in ('c', 'd')]
        for strike in strikes
    ]
    a, b = [entry.mid() for entry in jacobian[0]]
    e, f = [entry.mid() for entry in jacobian[1]]
    determinant = a*f - b*e
    preconditioner = [[(f/determinant).mid(), (-b/determinant).mid()],
                      [(-e/determinant).mid(), (a/determinant).mid()]]
    gamma = max(
        sum(abs(int(i == j) - sum(preconditioner[i][k]*jacobian[k][j] for k in range(2)))
            for j in range(2)).upper()
        for i in range(2)
    )
    center = max(abs(sum(preconditioner[i][j]*residual[j] for j in range(2))).upper() for i in range(2))
    if not gamma < 1 or not center < (1-gamma)*radius:
        raise ArithmeticError(f'Failed contraction at {guesses}: {gamma=}, {center=}')
    error = (center/(1-gamma)).upper()
    coupon_slope = oracle(box_c, box_d, derivative='c', tol='1e-7')
    price = oracle(c, d, tol=point_tolerance) + arb(0, (abs(coupon_slope)*error).upper())
    return price, gamma, error


def midpoint_fraction(value):
    mantissa, exponent = value.mid().man_exp()
    return Fraction(int(mantissa))*Fraction(2)**int(exponent)


def propose_synthetic_root(changes, point_tolerance='1e-15', residual_tolerance='1e-14'):
    strikes = list(map(exact, ('0.9', '1.1')))
    prices = [exact(base)+exact(move)/10000
              for base, move in zip(('0.02142', '0.12141'), changes, strict=True)]
    c, d = map(exact, ('0.99767604510', '0.24811334153'))
    for _ in range(16):
        r0, r1 = [oracle(c, d, strike, tol=point_tolerance)-price
                  for strike, price in zip(strikes, prices, strict=True)]
        if abs(r0) < exact(residual_tolerance) and abs(r1) < exact(residual_tolerance):
            break
        a, b = [oracle(c, d, strikes[0], derivative=k, tol='1e-10').mid() for k in ('c', 'd')]
        e, f = [oracle(c, d, strikes[1], derivative=k, tol='1e-10').mid() for k in ('c', 'd')]
        determinant = a*f-b*e
        c = (c-(f*r0-b*r1)/determinant).mid()
        d = (d-(a*r1-e*r0)/determinant).mid()
    return midpoint_fraction(c), midpoint_fraction(d)


def certify_synthetic_scenario(shocks):
    price, gamma, radius = certify(propose_synthetic_root(shocks), shocks)
    if not price.rad() < exact('0.0000001'):
        raise ArithmeticError(f'Price enclosure exceeds the published tolerance for {shocks}')
    return {
        'shock_bp': list(map(str, shocks)),
        'price_enclosure': str(price),
        'contraction_bound': str(gamma),
        'root_radius': str(radius),
    }


def synthetic_grid(destination):
    independent = tuple(Fraction(i, 5) for i in range(-5, 6))
    scenarios = list(product(independent, repeat=2))
    scenarios += [(Fraction(-20), Fraction(-20)), (Fraction(20), Fraction(20))]
    with ProcessPoolExecutor(max_workers=2) as workers:
        results = list(workers.map(certify_synthetic_scenario, scenarios))
    destination.write_text(json.dumps(results, indent=2)+'\n', encoding='utf-8')
    print(f'Enclosed {len(results)} synthetic scenarios.')


def certify_quote_corner(work):
    endpoints, changes = work
    price, gamma, error = certify(propose_synthetic_root(changes), changes)
    bounds = midpoint_fraction(price.lower()), midpoint_fraction(price.upper())
    return endpoints, bounds, str(price), str(gamma), str(error)


def quote_corners(reports, destination):
    baseline = [sum(band)/2 for band in reports[0]['interpolated_put_bands']]
    labels = ('bid', 'ask')
    results = []
    with ProcessPoolExecutor(max_workers=2) as workers:
        for report in reports:
            bands = report['interpolated_put_bands']
            work = [
                ((i, j), (10000*(bands[0][i]-baseline[0]), 10000*(bands[1][j]-baseline[1])))
                for i, j in product(range(2), repeat=2)
            ]
            corners = {endpoints: (bounds, price, gamma, error)
                       for endpoints, bounds, price, gamma, error in workers.map(certify_quote_corner, work)}
            low, high = corners[1, 0][0], corners[0, 1][0]
            if not all(low[1] < corners[k][0][0] and corners[k][0][1] < high[0]
                       for k in ((0, 0), (1, 1))):
                raise ArithmeticError(f"Unverified corner ordering at {report['time_et']}")
            if report['time_et'] == '10:30' and not (low[0] > Fraction('0.48833860')
                                                      and high[1] < Fraction('0.49241810')):
                raise ArithmeticError('The 10:30 extremal corners exceed the published enclosure')
            results.append({
                'time_et': report['time_et'],
                'corners': [
                    {'endpoints': [labels[i] for i in k], 'shock_bp': list(map(str, changes)),
                     'price_enclosure': corners[k][1], 'contraction_bound': corners[k][2],
                     'root_radius': corners[k][3]}
                    for k, changes in work
                ],
            })
            print(report['time_et'], corners[1, 0][1], corners[0, 1][1], flush=True)
    destination.write_text(json.dumps(results, indent=2)+'\n', encoding='utf-8')


def high_precision_check():
    global cutoff
    cutoff = 1024
    ctx.prec = 180
    changes = (Fraction(1), Fraction(-1))
    root = propose_synthetic_root(changes, point_tolerance='1e-35', residual_tolerance='1e-29')
    price, gamma, radius = certify(root, changes, point_tolerance='1e-35')
    if not price.rad() < exact('1e-19'):
        raise ArithmeticError('High-precision price enclosure exceeds the published tolerance')
    print('Shock (+1, -1) bp:', price, 'contraction bound', gamma, 'root radius', radius)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument('archive', nargs='?', type=Path, help='public Option Quotes ZIP from Cboe DataShop')
    inputs.add_argument('--synthetic-grid', type=Path, help='write the verified V13 §42.1 scenarios as JSON')
    inputs.add_argument('--high-precision', action='store_true', help='check the V13 ±1 bp stress at tolerance 1e-19')
    parser.add_argument('--quote-corners', type=Path, help='write the 28 certified corner prices from the Cboe archive')
    args = parser.parse_args()
    if args.quote_corners is not None and args.archive is None:
        parser.error('--quote-corners requires the Cboe archive')
    if args.high_precision:
        high_precision_check()
        return
    if args.synthetic_grid is not None:
        synthetic_grid(args.synthetic_grid)
        return
    reports = replay(read_public_csv(args.archive))
    if args.quote_corners is not None:
        quote_corners(reports, args.quote_corners)
        return
    seeds = [
        ('0.99767604510', '0.24811334153'), ('1.00413146790', '0.25082016441'),
        ('1.01345480012', '0.25950730012'), ('1.02719689639', '0.27376409838'),
        ('1.01728554804', '0.26370859813'), ('0.97127284285', '0.22623486995'),
        ('0.94431786787', '0.20068271690'),
    ]
    published = ['0.4903815', '0.4905583', '0.4908137', '0.4911900',
                 '0.4909186', '0.4896581', '0.4889194']
    half_unit = exact('0.00000005')
    for market, seed, shown in zip(reports, seeds, published, strict=True):
        price, gamma, error = certify(seed, market['mid_changes_bp'])
        if not abs(price-exact(shown)) < half_unit:
            raise ArithmeticError(f"Published price is outside the verified rounding at {market['time_et']}")
        print(market['time_et'], price, 'contraction bound', gamma, 'root radius', error)

    midday = reports[2]
    printed_moves = [midday['mid_changes_bp'][0], '-0.566']
    negative_price, _, _ = certify(('0.99513566877', '0.24702013988'), printed_moves)
    if not negative_price < exact(published[2])-half_unit:
        raise ArithmeticError('Expected a distinct coupon value with the negative printed change')
    print('12:30 with -0.566 bp for the high-strike move:', negative_price)


if __name__ == '__main__':
    main()
