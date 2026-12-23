"""Wave inputs and exact lower rows for QS.Lib.ConicRecurrence.

The kernel starts at the pressure recursion. For each column we supply
its reduced polynomial and a quotient by the conic equation. Calculations
with Z use real pairs. Neither the quartic pairs (invisible here) nor
special values of profile parameters are needed.
"""
from fractions import Fraction
from hashlib import sha256
from math import gcd

import pressure_input_tables as b
import pressure_quartic_tables as q4
from pressure_input_tables import cstO, cO, var, digit, pmul, padd, mulO, addO, subO, qO
from quartic_circle import define
from quartic_fixed import mon

RATIO = {'full': (1, 1), 'half': (2, 1), 'third': (4, 3)}
FACE = {2: 1, mon(1, 1): 1, mon(5): -2, mon(6, 6): 1}
SHIFT = 20  # k^20 = K^10


def rotate(u, v):
    x, y = {2: 1, mon(5): -1}, {mon(0, 6): 1}
    return padd(pmul(u, x), pmul(v, y), -1), padd(pmul(v, x), pmul(u, y))


def inputs(speed, m):
    p, q = RATIO[speed]
    first = rotate(var(7), var(8))
    a, bmode = first if speed == 'full' else ({}, {})
    low = first if speed == 'half' else ({}, {})
    high = rotate(*first) if speed == 'third' else ({}, {})
    P = b.PIns()
    P.b = lambda i, j: var(20 + 6*i + j)
    P.I2, P.I4, P.j2, P.j4, P.pp, P.pp2 = map(var, (4, 13, 14, 15, 16, 17))
    P.n, P.ni, P.jn = map(var, (10, 9, 18))
    P.a = lambda j: a if j == 2 else {}
    P.bm = lambda j: bmode if j == 2 else {}
    Q = q4.QIns(P, {mon(4, 14): 2, mon(17): -1}, *low, *high)
    b.RS = [(0, {mon(2, 6): -1}), (1, {mon(1, 1, 2, 6): 1}),
            (6, {mon(0, 2): 1, mon(1, 1, 1, 2): -1})]
    b.ALLOWED = set(range(64))
    I = q4.Ins4(m, Q, b.RS)
    I.sigma = cO({mon(1, 6): -1})
    I.tau = cstO(q, {mon(1, 1, 2): -q, mon(4): q, mon(2, 5): q-p})
    I.speed = addO(addO(cstO(q, {mon(2): p}), mulO(m, cO(P.j2), qO)),
                   mulO(m, cO(P.j4), b.powO(m, qO, 2)))
    I.longitudinal = subO(q4.combined4O(m, Q), mulO(m, mulO(m, I.speed, qO), b.angularO(m, P)))
    prefactor = subO(cstO(p, {mon(3): q}), mulO(3, cstO(p*p, {mon(3, 3, 14): q*q}), qO))
    wave = b.sumO(lambda i: q4.trans4O(Q, 1+i), 4)
    I.radial = addO(mulO(3, prefactor, q4.angInv3O(q4.f3O(P))), wave)
    return I


def advance(speed, m, I, t):
    p, q = RATIO[speed]
    y = b.bfO(m, I, m, t)
    tm = b.terminalO(m, I, y, m)
    f = b.mulR(b.B, cstO(p*m*(m-1), {mon(1, 3): (m+1)*q}), b.coeffO(m-2, 1, tm))
    return y[0], addO(y[1], mulO(b.B, f, b.powO(b.B, b.U, m))), y[2]


def reduce_z(poly):
    """p = r + FACE * q, with z-degree of r at most one."""
    r, q = b.pred(poly), {}
    while True:
        t = {m - mon(6, 6): c for m, c in r.items() if digit(m, 6) >= 2}
        if not t:
            return r, q
        r = b.pred(padd(r, pmul(t, FACE), -1))
        q = padd(q, t)


def read_row(speed, m, j, terminal):
    """D K^10 times Q_m or C_mj. Convert k,z to K,η = kz after conic division."""
    p, q = RATIO[speed]
    den, cols = terminal
    key = m-1-j, j
    idx, factor, divisor = (0, 1, 1) if j else (mon(2), (m-1)*p, q)
    raw = b.pred(pmul(cols[key], {SHIFT + idx: factor}))
    g = gcd(den * divisor, *raw.values())
    D = den * divisor // g
    r, quot = reduce_z({t: c//g for t, c in raw.items()})
    row = {}
    for t, c in r.items():
        k, z = digit(t, 0), digit(t, 6)
        assert digit(t, 1) == 0 and k >= z and (k-z) % 2 == 0
        u = t - k + (1 - 256**5)*digit(t, 5) + mon(5)*((k-z)//2)
        assert u not in row
        row[u] = c
    return row, quot, D, idx, D*factor, divisor


def lower(speed, last=4):
    rows = {}
    for m in range(2, last+1):
        I = inputs(speed, m)
        if m == 2:
            t = b.leadingO(I)
        t = advance(speed, m, I, t)
        terminal = b.terminalO(m, I, t, m)
        for j in [0, *range(2, m)]:
            name = f'C{m}{j}' if j else f'Q{m}'
            row, quot, D, idx, c, divisor = read_row(speed, m, j, terminal)
            rows[name] = m, j, row, quot, D, idx, c, divisor
            print(name, 'terms', len(row), 'quotient', len(quot), 'scale', D, flush=True)
    return rows


def write(module, imports, namespace, doc, body):
    path = b.LP / f'QS/Data/{module}.lean'
    header = '\n'.join('public import QS.' + i for i in imports)
    text = '\n'.join(body)
    path.write_text(f'''module

{header}

/-! {doc} -/

@[expose] public section

namespace QS.{namespace}

open QS.Cert QS.Conic QS.PressureInput

noncomputable section

{text.strip()}

end

end QS.{namespace}
''')
    print(path.name, path.stat().st_size, sha256(path.read_bytes()).hexdigest(), flush=True)


def slots(row, D):
    out = {}
    for t, c in row.items():
        k, e = digit(t, 5), digit(t, 6)
        key = k - SHIFT//2, e
        out.setdefault(key, {})[t - k*mon(5) - e*mon(6)] = Fraction(c, D)
    return out


def write_jets(speed, rows, module, namespace, fourth=None):
    """The shift is already in the row and quotient. Retain all six columns.

    fourth = (table, module): the degree-four columns read a checked table
    of the shape (passed to p5Rows through repT_eqv) instead of `four`.
    """
    out, imports = [], ['Lib.ConicColumns']
    shapes = {m: f'({shape} .{speed})' for m, shape in [(2, 'two'), (3, 'three'), (4, 'four')]}
    if fourth:
        shapes[4] = fourth[0]
        imports.append(fourth[1])
    for m in [2, 3, 4]:
        checks = []
        for name, (degree, j, row, quot, D, idx, c, divisor) in rows.items():
            if degree != m:
                continue
            assert c % divisor == 0
            out.append(f'/-- {D} K¹⁰ times {name}, in K and η. -/')
            out.append(define('p'+name, row))
            out.append(define('quot'+name, quot))
            check = f'columnCheck p{name} quot{name} {c//divisor} {SHIFT+idx} {m} {j}'
            checks.append(check + f' (terminalO {m} (input .{speed} {m}) {shapes[m]} {m})')
        if checks:
            tests = ' &&\n      '.join(checks)
            out.append(f'''-- Share the whole pressure recurrence among the columns of this degree.
set_option maxHeartbeats 240000000 in
set_option maxRecDepth 1000000 in
theorem checks{m} :
    ({tests}) = true := by
  decide +kernel
''')
    write(module, imports, namespace,
          f'Generated by gen/conic_lower.py from the {speed} wave. The conic equation\n'
          'and the two reciprocal relations are the only reductions.', out)


if __name__ == '__main__':
    write_jets('third', lower('third'), 'ThirdSpeedLowerJets', 'ThirdSpeed')
