#!/usr/bin/env python3
"""Independently enclose the V13 §49.1 Heston surface coefficients with Arb."""

import argparse
import json
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
from flint import acb, arb, arb_series, ctx

ctx.prec = 110
I = acb(0, 1)
Y0 = theta = arb(1)/25
kappa = 2
xi = arb(1)/2
rho = -arb(7)/10
nu = arb(16)/25
horizon = arb(1)/2
cutoff = 1024
SPATIAL_ORDER = 4
TAYLOR_ORDER = 12


def exact(value):
    q = Fraction(value)
    return arb(q.numerator)/q.denominator


def affine_log_and_load(z, analytic, duration=horizon):
    q = rho*xi*z-kappa
    delta = (q*q-xi*xi*z*(z-1)).sqrt(analytic=analytic)
    decay = (-duration*delta).exp()
    divided = (1-decay)/delta
    denominator = 1+decay-q*divided
    a = -nu*((q+delta)*duration/2+(denominator/2).log(analytic=analytic))
    b = z*(z-1)*divided/denominator
    return a+Y0*b, decay, divided, denominator


def affine_fibre_moment(z, j, analytic):
    log_phi, decay, divided, denominator = affine_log_and_load(z, analytic)
    phi = log_phi.exp()
    if j == 0:
        return phi
    alpha = 4*decay/denominator**2
    beta = xi**2*divided/denominator
    d1 = nu*beta+Y0*alpha
    if j == 1:
        return phi*d1
    d2 = nu*beta**2+2*Y0*alpha*beta
    if j == 2:
        return phi*(d1**2+d2)
    d3 = 2*nu*beta**3+6*Y0*alpha*beta**2
    return phi*(d1**3+3*d1*d2+d3)


def certify_real_frequency_branches():
    panels = [(0, cutoff)]
    verified = []
    while panels:
        left, right = panels.pop()
        midpoint = (left+right)/2
        half_width = (right-left)/2
        if affine_fibre_moment(I*arb(midpoint, half_width), 0, True).is_finite():
            verified.append((left, right))
            continue
        if half_width < 2**-14:
            raise ArithmeticError(f'Could not verify the affine branch near {midpoint}')
        panels.extend(((left, midpoint), (midpoint, right)))
    return sorted(verified)


@lru_cache(maxsize=1)
def tail_envelope():
    inverse = arb(arb(1)/(2*cutoff), arb(1)/(2*cutoff))
    q = rho*xi*I-kappa*inverse
    delta = (q*q-xi**2*I*(I-inverse)).sqrt(analytic=True)
    if not delta.real > 0:
        raise ArithmeticError('Uncontrolled normalized square root')
    exponential_decay = (-horizon*cutoff*delta.real.lower()).exp().upper()
    exponential = acb(arb(0, exponential_decay), arb(0, exponential_decay))
    divided = (1-exponential)/delta
    denominator = 1+exponential-q*divided
    if not denominator.real > 0:
        raise ArithmeticError('Uncontrolled normalized logarithm')
    b = I*(I-inverse)*divided/denominator
    rate = (nu*horizon*(q+delta).real.lower()/2-Y0*b.real.upper()).lower()
    if not rate > 0:
        raise ArithmeticError('Nonpositive spectral tail rate')
    C = (abs(denominator).lower()/2)**(-nu)
    alpha = 4*exponential_decay/abs(denominator).lower()**2
    beta = xi**2*abs(divided).upper()/(cutoff*abs(denominator).lower())
    d1 = nu*beta+Y0*alpha
    d2 = nu*beta**2+2*Y0*alpha*beta
    d3 = 2*nu*beta**3+6*Y0*alpha*beta**2
    return rate, [C, C*d1, C*(d1**2+d2), C*(d1**3+3*d1*d2+d3)]


def tail(j, derivative):
    rate, weights = tail_envelope()
    factor = (-rate*cutoff).exp()
    integral = factor/rate
    for k in range(1, derivative+1):
        integral = (cutoff**k*factor+k*integral)/rate
    return (weights[j]*integral/arb.pi()).upper()


def fibre_derivative(x, j, derivative):
    def integrand(u, analytic):
        value = 0
        for sign in (-1, 1):
            z = sign*I*u
            value += (-z)**derivative*(-z*x).exp()*affine_fibre_moment(z, j, analytic)
        return value/(2*arb.pi())
    integral = sum(acb.integral(integrand, a, a+32, abs_tol=arb('1e-26'),
                                rel_tol=arb('1e-26')).real
                   for a in range(0, cutoff, 32))
    if not integral.is_finite():
        raise ArithmeticError(f'Non-finite fibre oracle for {j=}, {derivative=}')
    return integral+arb(0, tail(j, derivative))


def spatial_rate(q, variance, leverage, j):
    weighted = variance*q[j+1]
    response = (weighted.derivative().derivative()+weighted.derivative())/2
    return response-j*rho*xi*(leverage*q[j]).derivative() if j else response


def forward_rate(q, variance, leverage, j):
    response = spatial_rate(q, variance, leverage, j)-j*kappa*q[j]
    return response+j*(kappa*theta+(j-1)*xi**2/2)*q[j-1] if j else response


def market_jet(x, q):
    X = arb_series([x, 1], prec=SPATIAL_ORDER+1)
    a0 = exact('0.045')*(1-exact('0.18')*(6*X).sin()+exact('0.08')*(10*X).cos())
    a1 = exact('0.012')+exact('0.006')*(8*X).sin()
    a2 = -exact('0.01')*(6*X).cos()
    v0 = a0*q[0]/q[1]
    l0 = v0.sqrt()
    dq = [forward_rate(q, v0, l0, j) for j in range(3)]
    v1 = (a1*q[0]+a0*dq[0]-v0*dq[1])/q[1]
    l1 = v1/(2*l0)
    d2q = [spatial_rate(q, v1, l1, j)+forward_rate(dq, v0, l0, j) for j in range(2)]
    v2 = (a2*q[0]+2*a1*dq[0]+a0*d2q[0]-2*v1*dq[1]-v0*d2q[1])/q[1]
    return [v[0] for v in (v0, v1, v2)]


def fibre_coefficients(x, order):
    return [[fibre_derivative(x, j, k)/factorial(k) for k in range(order+1)]
            for j in range(4)]


def centre(logstrike):
    x = exact(logstrike)
    q = [arb_series(row, prec=SPATIAL_ORDER+1) for row in fibre_coefficients(x, SPATIAL_ORDER)]
    v = market_jet(x, q)
    if logstrike == '0':
        displayed = ('1.5620843', '1.0477227', '63.4177601')
        if not all(abs(value-exact(shown)) < exact('0.00000005')
                   for value, shown in zip(v, displayed, strict=True)):
            raise ArithmeticError('Unable to verify the centre rounding')
    if logstrike == '0.1' and not abs(v[2]-exact('-530.6')) < exact('0.05'):
        raise ArithmeticError('Unable to verify the curvature near 0.10')
    return {
        'logstrike': logstrike,
        'variance_jet': [str(value) for value in v],
        'fibre_moments': [str(p[0]) for p in q],
    }


def density_bound():
    def integrand(u, analytic):
        forward, *_ = affine_log_and_load(I*u, analytic)
        backward, *_ = affine_log_and_load(-I*u, analytic)
        return ((forward+backward)/2).exp()/arb.pi()
    integral = sum(acb.integral(integrand, a, a+32, abs_tol=arb('1e-22'),
                                rel_tol=arb('1e-22')).real
                   for a in range(0, cutoff, 32))
    bound = (integral+tail(0, 0)).upper()
    if not bound < exact('4.264'):
        raise ArithmeticError(f'Failed the global density budget {bound}')
    return bound


def derivative_majorant(j, degree, panels):
    total = arb(0)
    for left, right in panels:
        u = arb((left+right)/2, (right-left)/2)
        upper = abs(affine_fibre_moment(I*u, j, True)).upper()
        if not upper.is_finite():
            raise ArithmeticError('Uncontrolled Fourier derivative bound')
        total += upper*(arb(right)**(degree+1)-arb(left)**(degree+1))/(degree+1)/arb.pi()
    return (total+tail(j, degree)).upper()


def enclose_fibre_cell(coeffs, delta, majorant, order=SPATIAL_ORDER):
    def derivative_taylor(k):
        center = sum(coeffs[j]*comb(j, k)*delta**(j-k) for j in range(k, TAYLOR_ORDER+1))
        missing_power = TAYLOR_ORDER+1-k
        error = majorant*abs(delta).upper()**missing_power/(factorial(missing_power)*factorial(k))
        return center+arb(0, error.upper())
    return arb_series([derivative_taylor(k) for k in range(order+1)], prec=order+1)


def band_piece(index_and_majorants):
    index, majorants = index_and_majorants
    node = Fraction(index, 100)
    left = max(Fraction(-12, 100), node-Fraction(1, 200))
    right = min(Fraction(12, 100), node+Fraction(1, 200))
    x = exact(node)
    coeffs = fibre_coefficients(x, TAYLOR_ORDER)
    majorants = list(map(exact, majorants))
    limits = ((exact('1.34'), None), (exact('0.043'), None), (exact('0.849'), exact('2.622')),
              (exact('0.217'), exact('10.06')), (exact('-540'), exact('81')))
    pending = [(left, right, 0)]
    ranges = []
    while pending:
        lo, hi, level = pending.pop()
        midpoint = (lo+hi)/2
        radius = exact((hi-lo)/2).upper()
        delta = exact(midpoint-node)+arb(0, radius)
        q = [enclose_fibre_cell(c, delta, m) for c, m in zip(coeffs, majorants, strict=True)]
        try:
            values = [q[0][0], q[1][0], *market_jet(exact(midpoint)+arb(0, radius), q)]
        except ValueError:
            values = []
        if values and all(value > lower and (upper is None or value < upper)
                          for value, (lower, upper) in zip(values, limits, strict=True)):
            ranges.append([(value.lower(), value.upper()) for value in values])
        elif level < 15:
            pending.extend(((lo, midpoint, level+1), (midpoint, hi, level+1)))
        else:
            raise ArithmeticError(f'Unresolved spatial cell {lo, hi}: {values}')
    names = ('q0', 'q1', 'v0', 'v1', 'v2')
    extrema = {
        name: [str(dyadic(min(row[k][0] for row in ranges))),
               str(dyadic(max(row[k][1] for row in ranges)))]
        for k, name in enumerate(names)
    }
    return {'node': str(node), 'logstrike_band': [str(left), str(right)],
            'cells': len(ranges), 'extrema': extrema}


def dyadic(point):
    mantissa, exponent = point.man_exp()
    return Fraction(int(mantissa))*Fraction(2)**int(exponent)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--strike-band', action='store_true', help='also verify the whole disclosed strike band')
    parser.add_argument('--workers', type=int, default=2, help='parallel worker processes')
    parser.add_argument('--report', type=Path, help='save the enclosures as JSON')
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('--workers must be positive')

    panels = certify_real_frequency_branches()
    bound = density_bound()
    report = {'branch_panels': len(panels), 'global_q0_upper_bound': str(dyadic(bound))}
    print('Certified branch panels', len(panels), flush=True)
    print('Global q0 upper bound', bound, flush=True)
    with ProcessPoolExecutor(max_workers=args.workers) as workers:
        report['points'] = list(workers.map(centre, ('0', '0.1')))
        for row in report['points']:
            print(row['logstrike'], *row['variance_jet'], flush=True)
        if args.strike_band:
            # The finite-frequency panels and the analytic tail also give a
            # uniform bound for the Taylor derivative beyond the 25 expansions.
            refined = [(a+(b-a)*i/8, a+(b-a)*(i+1)/8)
                       for a, b in panels for i in range(8)]
            bounds = [dyadic(derivative_majorant(j, TAYLOR_ORDER+1, refined)) for j in range(4)]
            report['uniform_fourier_derivative_majorants'] = list(map(str, bounds))
            work = [(index, bounds) for index in range(-12, 13)]
            report['strike_band'] = []
            for row in workers.map(band_piece, work):
                report['strike_band'].append(row)
                print('Node', row['node'], 'certified cells', row['cells'], flush=True)
    if args.report is not None:
        args.report.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
