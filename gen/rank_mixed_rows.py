"""The mixed binormal rows of RankOneSources.lean and RankOneRows.lean
on free jets, checks of the identities used in QS/Proofs/RankMixed*.lean, and the generator of
QS/Data/RankMixedRowData.lean (the rows R31, R42, R43 and the prescription of Df2 after R20 = R30 = 0).

Poly (MvPolynomial (Fin 2) (R -> R)) is a dict {(i, j): coefficient} for u^i v^j, coefficients in a flint
polynomial ring of jets: k0..kN (k and its derivatives), ik = 1/k, T0..TN (torsion tau), s (tilt; Ds by the
tilt law RiccatiOn), f{m}_i (free functions), profile constants. Lean's `D` (deriv of each coefficient) is the
derivation of the jet ring, valid at points of the open set J where the data are smooth and the tilt law holds.
Products are truncated above total degree TOP = 6. Every quantity used is exact through degree 5.

From the repository root, use
  python3 gen/rank_mixed_rows.py --check        (print the identities and pivots)
  python3 gen/rank_mixed_rows.py --emit         (writes QS/Data/RankMixedRowData.lean)
"""
import sys
from flint import fmpq_mpoly_ctx, fmpq

N = 12
TOP = 6
names = [f'k{i}' for i in range(N + 1)] + ['ik'] + [f'T{i}' for i in range(N + 1)] + ['s']
for mm in (2, 3, 4):
    names += [f'f{mm}_{i}' for i in range(N + 1)]
names += ['h', 'b', 'a3', 'd3', 'e', 'j', 'I', 'P', 'P1', 'A1']
names += [f'H{i}{m - i}' for m in (4, 5) for i in range(m + 1)]
ctx = fmpq_mpoly_ctx.get(names)
g = dict(zip(names, ctx.gens()))
idx = {n: i for i, n in enumerate(names)}
ZERO = ctx.constant(0)
ONE = ctx.constant(1)
RULE = g['k0'] * g['ik'] - 1


def red(A):
    return divmod(A, RULE)[1]


def c(v):
    return ctx.constant(fmpq(v) if not isinstance(v, fmpq) else v)


def setup(L=True):
    """Derivative of the generators. In L, b = 0."""
    der = {}
    for i in range(N):
        der[f'k{i}'] = g[f'k{i + 1}']
        der[f'T{i}'] = g[f'T{i + 1}']
        for mm in (2, 3, 4):
            der[f'f{mm}_{i}'] = g[f'f{mm}_{i + 1}']
    der['ik'] = -g['ik'] ** 2 * g['k1']
    b = ZERO if L else g['b']
    der['s'] = red(-g['h'] - b * (g['s'] ** 2 + g['ik'] ** 4) - 2 * (g['T0'] - g['I']) * g['ik'] ** 2)
    return der


DER = setup()
TOPJ = {f'k{N}', f'T{N}', f'f2_{N}', f'f3_{N}', f'f4_{N}'}


def Dc(A):
    """Derivation on a coefficient."""
    deg = A.degrees()
    for n in TOPJ:
        assert deg[idx[n]] <= 0, ('jet depth exceeded', n)
    out = ZERO
    for n, f in DER.items():
        if deg[idx[n]] > 0:
            out += A.derivative(idx[n]) * f
    return red(out)


# ---- bivariate polynomials with jet coefficients ----
def P(d):
    return {k: v for k, v in d.items() if v != 0 and k[0] + k[1] <= TOP}


def add(*ps):
    out = {}
    for p in ps:
        for k, v in p.items():
            out[k] = out.get(k, ZERO) + v
    return P(out)


def neg(p):
    return {k: -v for k, v in p.items()}


def sub(a, b_):
    return add(a, neg(b_))


def mul(a, b_):
    out = {}
    for (i, j), v in a.items():
        for (k, l), w in b_.items():
            if i + j + k + l <= TOP:
                out[(i + k, j + l)] = out.get((i + k, j + l), ZERO) + v * w
    return P({k: red(v) for k, v in out.items()})


def mul_all(*ps):
    out = {(0, 0): ONE}
    for p in ps:
        out = mul(out, p)
    return out


def sc(x):
    """scalar / axial: a coefficient as a constant polynomial."""
    if not hasattr(x, 'degrees'):
        x = c(x)
    return P({(0, 0): x})


def du(p):
    return P({(i - 1, j): i * v for (i, j), v in p.items() if i > 0})


def dv(p):
    return P({(i, j - 1): j * v for (i, j), v in p.items() if j > 0})


def D(p):
    return P({k: Dc(v) for k, v in p.items()})


def part(p, m):
    return {k: v for k, v in p.items() if k[0] + k[1] == m}


def integralV(p):
    return P({(i, j + 1): v * c(fmpq(1, j + 1)) for (i, j), v in p.items()})


def coeff(p, i, j):
    return p.get((i, j), ZERO)


def pw(p, n):
    out = {(0, 0): ONE}
    for _ in range(n):
        out = mul(out, p)
    return out


U = {(1, 0): ONE}
V = {(0, 1): ONE}

# ---- data in L ----
k0, ik, s = g['k0'], g['ik'], g['s']
K = k0 ** 2
iK = ik ** 2
L0 = red(g['k1'] * ik)
tau = g['T0']
Ds = DER['s']


def potential():
    y = sub(V, mul(sc(s), U))
    H = add(mul(sc(g['h'] * fmpq(1, 2)), pw(U, 2)), mul(sc(ZERO), pw(y, 2)),  # b = 0
            mul(sc(g['a3'] * fmpq(1, 6)), pw(U, 3)), mul_all(sc(g['d3'] * fmpq(1, 2)), pw(U, 2), y),
            mul_all(sc(g['e'] * fmpq(1, 2)), U, pw(y, 2)), mul(sc(g['j'] * fmpq(1, 6)), pw(y, 3)))
    for m in (4, 5):
        for i in range(m + 1):
            H = add(H, mul_all(sc(g[f'H{m - i}{i}']), pw(U, m - i), pw(y, i)))
    return H


H = potential()
invF = add(*[sc((-1) ** i * (i + 1)) if i == 0 else mul(sc((-1) ** i * (i + 1)), pw(U, i)) for i in range(5)])


def nextQ(q, Lam, m):
    aTail = add(mul(sc(-2 * g['I'] - g['P']), H), mul(sc(g['A1'] * fmpq(1, 2)), mul(H, H)))
    return add(q, part(sub(neg(mul(aTail, q)), mul(Lam, add(mul(U, du(H)), mul(V, dv(H))))), m))


def sources(n):
    pair = ({(0, 0): ONE}, sc(g['I']))
    for i in range(n):
        q = nextQ(pair[0], pair[1], i + 1)
        pH = add(sc(g['P']), mul(sc(g['P1']), H))
        aH = add(sc(-2 * g['I'] - g['P']), mul(sc(g['A1']), H))
        Lam = add(pair[1], mul(sc(fmpq(1, i + 3)), part(sub(neg(mul(invF, pH)), mul(q, aH)), i + 1)))
        pair = (q, Lam)
    return pair


S3 = sources(3)
q_long = nextQ(S3[0], S3[1], 4)
lam = S3[1]


def metric(a, b_):
    return add(mul_all(sc(iK), a[0], b_[0]), mul_all(sc(K), a[1], b_[1]), mul(a[2], b_[2]))


def advect(a):
    return add(mul(q_long, D(a)), neg(mul(dv(H), du(a))),
               mul(add(du(H), mul_all(q_long, sc(Ds), U)), dv(a)))


def velocity(X):
    q = q_long
    Lx = sc(L0)
    t = sc(tau)
    return (add(advect(X[0]), mul(q, add(neg(mul(Lx, X[0])), neg(mul(sc(red(K * tau)), X[1])), mul(sc(K), X[2])))),
            add(advect(X[1]), mul(q, add(mul(Lx, X[1]), mul(sc(red(tau * iK)), X[0])))),
            add(advect(X[2]), mul(q, sub({(0, 0): ONE}, X[0]))))


def Xu(X):
    return tuple(du(a) for a in X)


def Xv(X):
    return tuple(dv(a) for a in X)


def det(a, b_, c_):
    return add(mul(sub(mul(a[1], b_[2]), mul(a[2], b_[1])), c_[0]),
               mul(sub(mul(a[2], b_[0]), mul(a[0], b_[2])), c_[1]),
               mul(sub(mul(a[0], b_[1]), mul(a[1], b_[0])), c_[2]))


def E1(X, vel=None):
    vel = vel or velocity(X)
    return add(metric(vel, Xu(X)), mul_all(lam, invF, V))


def E2(X, vel=None):
    vel = vel or velocity(X)
    return sub(metric(vel, Xv(X)), mul_all(lam, invF, U))


def residual(X, m):
    vel = velocity(X)
    return part(sub(du(E2(X, vel)), dv(E1(X, vel))), m - 1)


def triangular(m, X):
    vel = velocity(X)
    w = mul(sc(fmpq(1, m)), part(add(mul(U, E1(X, vel)), mul(V, E2(X, vel))), m))
    Vt = (X[0], X[1], sub(X[2], w))
    velV = velocity(Vt)
    n = mul(sc(fmpq(1, 2)), part(sub(metric(velV, velV), invF), m))
    Z = (add(Vt[0], n), Vt[1], Vt[2])
    velZ = velocity(Z)
    area = sub(det(Xu(Z), Xv(Z), velZ), mul(q_long, invF))
    return (Z[0], sub(Z[1], integralV(part(area, m - 1))), Z[2])


def addFree(m, X, f):
    return (X[0], add(X[1], mul(sc(f), pw(U, m))), X[2])


def shapes(top):
    out = {1: (U, V, {})}
    for m in range(2, top + 1):
        Y = triangular(m, out[m - 1])
        out[m] = addFree(m, Y, g[f'f{m}_0'])
        out[('before', m)] = Y
    return out


def rows(top):
    sh = shapes(top)
    R = {}
    for m in range(2, top + 1):
        r = residual(sh[m], m)
        for i in range(m):
            R[(m, i)] = coeff(r, m - 1 - i, i)
    return R, sh


def main(top=4):
    R, sh = rows(top)
    for key in sorted(R):
        print('row', key, 'terms', len(R[key]))
    # RankOneDisk, recentered at b = 0. R21 = 4 D energy + K (d3 - 2 s e + s^2 j) + j / K
    energy = red(L0 ** 2 + (tau - g['I']) ** 2 + K * fmpq(1, 4))
    lhs = red(R[(2, 1)] - 4 * Dc(energy) - K * (g['d3'] - 2 * s * g['e'] + s ** 2 * g['j']) - g['j'] * iK)
    print('RankOneDisk recentered R21 identity:', 'OK' if lhs == 0 else lhs)
    assert lhs == 0
    # free f_m dependence
    for key in sorted(R):
        used = sorted({n for n in names if n.startswith('f') and R[key].degrees()[idx[n]] > 0})
        print('row', key, 'uses', used)
    if top >= 3:
        check32(R)


def specialize(A, **vals):
    gens = [ctx.constant(fmpq(vals[n])) if n in vals else x for n, x in zip(names, ctx.gens())]
    return red(A.compose(*gens))


def check32(R):
    # L with e != 0: h = 1, b = 0, j = 0, d3 = 0
    sp = dict(h=1, j=0, d3=0)
    global DER
    DER = {n: specialize(f, **sp) for n, f in DER.items()}

    def Dq(A):
        return Dc(A)
    e, I, Pp = g['e'], g['I'], g['P']
    H22, H13, v = g['H22'], g['H13'], g['H04']
    w = K
    m = -s
    x = L0
    y = tau - I
    G = red(x * x + y * y)
    Ee = red(G + w * fmpq(1, 4))
    S = red(x * Dq(y) - y * Dq(x) + (Ee + G) * y)
    a = red(Dq(S) + 3 * e * fmpq(1, 2) * (w * m * y - x))
    phi = red(w * (H22 * fmpq(1, 2) + 3 * H13 * m * fmpq(1, 2) + 3 * v * m * m) + 3 * v * iK
              + e * (2 * w * y + w * (2 * I + Pp * fmpq(1, 2) - fmpq(1, 2)) - I ** 2 + G) * fmpq(1, 4))
    Q = red(4 * Dq(Ee) + 2 * e * w * m)
    R21 = specialize(R[(2, 1)], **sp)
    print('R21 = Q:', 'OK' if red(R21 - Q) == 0 else 'FAIL')
    R32 = specialize(R[(3, 2)], **sp)
    ident = red(R32 + 4 * (Dq(a) - phi) + 2 * I * Dq(Q) + (2 * y * Dq(Q) - (2 * x * y - Dq(y)) * Q) * fmpq(1, 3))
    print('R32 identity without the prescription of Df2:', 'holds' if ident == 0 else f'fails ({len(ident)} terms): R32 contains Df2')
    # R20 = A f2' + B: prescribe Df2 and its derivatives
    R20 = specialize(R[(2, 0)], **sp)
    A = R20.derivative(idx['f2_1'])
    B = red(R20 - A * g['f2_1'])
    print('R20 pivot (coefficient of Df2):', A)
    assert red(A - 2 * K) == 0
    fd = red(-B * iK * fmpq(1, 2))
    jets = [fd]
    for _ in range(4):
        jets.append(Dq(jets[-1]))
    sub_f2 = {f'f2_{i + 1}': jets[i] for i in range(5)}
    global PRESCRIBED
    PRESCRIBED = sub_f2
    def presc(Z):
        gens = [sub_f2.get(n, xg) for n, xg in zip(names, ctx.gens())]
        return red(Z.compose(*gens))
    ident2 = presc(ident)
    print('R32 identity after Df2 = prescription:', 'OK' if ident2 == 0 else f'FAIL, {len(ident2)} terms')
    used = sorted({n for n in names if n.startswith('f') and ident2.degrees()[idx[n]] > 0}) if ident2 != 0 else []
    print('  f-jets left:', used)
    assert ident2 == 0




def fjets(A):
    return sorted({n for n in names if n.startswith('f') and A.degrees()[idx[n]] > 0}) if A != 0 else []


def compose(A, table):
    gens = [table.get(n, xg) for n, xg in zip(names, ctx.gens())]
    return red(A.compose(*gens))


def pivots(*, substitutions=None):
    """Prescriptions and pivots on the Lean rows in gauge L with e != 0."""
    global DER
    R, _ = rows(4)
    sp = dict(h=1, j=0, d3=0)
    DER = {n: specialize(f, **sp) for n, f in DER.items()}
    R = {k_: specialize(v_, **sp) for k_, v_ in R.items()}
    w = K
    e = g['e']
    table = {}

    def prescribe(row, mm):
        r = compose(row, table)
        A = r.derivative(idx[f'f{mm}_1'])
        assert A.derivative(idx[f'f{mm}_1']) == 0
        B = red(r - A * g[f'f{mm}_1'])
        return A, B

    A2, B2 = prescribe(R[(2, 0)], 2)
    print('pivot of Df2 in R20:', A2)
    assert red(A2 - 2 * K) == 0
    fd2 = red(-B2 * iK * fmpq(1, 2))
    print('prescribed Df2 uses', fjets(fd2))
    # D f2_i -> derivatives of the prescription (fd2 has no f-jets)
    jets2 = [fd2]
    for _ in range(6):
        jets2.append(Dc(jets2[-1]))
    for i in range(6):
        table[f'f2_{i + 1}'] = jets2[i]
    A3, B3 = prescribe(R[(3, 0)], 3)
    print('pivot of Df3 in R30:', A3, '; rest uses', fjets(B3))
    assert red(A3 - 3 * K) == 0
    fd3 = red(-B3 * iK * fmpq(1, 3))
    jets3 = [fd3]
    for _ in range(5):
        jets3.append(compose(Dc(jets3[-1]), table))
    for i in range(5):
        table[f'f3_{i + 1}'] = jets3[i]
    if substitutions is not None:
        substitutions.update(table)
    out = {}
    for key in [(3, 1), (3, 2), (4, 2), (4, 3)]:
        r = compose(R[key], table)
        assert set(fjets(r)) <= {'f2_0'} and r.degrees()[idx['f2_0']] <= 1
        out[key] = r
        print('after prescriptions row', key, 'terms', len(r), 'uses', fjets(r),
              'deg in f2_0', r.degrees()[idx['f2_0']], 'deg in f3_0', r.degrees()[idx['f3_0']])
    r31 = out[(3, 1)]
    piv = r31.derivative(idx['f2_0'])
    print('pivot of f2 in R31:', piv)
    assert red(piv + 6 * w * e) == 0
    return out, fd2, fd3




# ---- conversion to the mixed-arc state variables and emission ----
SNAMES = ['w', 'iw', 'm', 'f'] + [f'x{i}' for i in range(N + 1)] + [f'y{i}' for i in range(N + 1)]
SNAMES += ['e', 'I', 'P', 'P1', 'A1', 'a3'] + [f'H{i}{m_ - i}' for m_ in (4, 5) for i in range(m_ + 1)]
SNAMES += ['k0', 'ik']
# Unprescribed jets for the common cubic calculation and the value of f₃
# in the degree-four solves. None survives in the final polynomials.
EXTRA = ['f2_1', 'f2_2', 'f2_3', 'f3_0']
SNAMES += EXTRA
sctx = fmpq_mpoly_ctx.get(SNAMES)
sg = dict(zip(SNAMES, sctx.gens()))
sidx = {n: i for i, n in enumerate(SNAMES)}


def to_state(A, *, free=False):
    """Jets (k_i, ik, T_i, s, f2_0) -> (k0, ik, x_i, y_i, m, f); then k0^(2q) -> w^q, ik^(2q) -> iw^q."""
    # k_i = k0 P_i(x), P_1 = x0, P_{i+1} = D P_i + x0 P_i
    Ps = [sctx.constant(1)]
    for i in range(N):
        Pi = Ps[-1]
        DPi = sctx.constant(0)
        for jj in range(N):
            if Pi.degrees()[sidx[f'x{jj}']] > 0:
                DPi += Pi.derivative(sidx[f'x{jj}']) * sg[f'x{jj + 1}']
        Ps.append(DPi + sg['x0'] * Pi)
    table = {}
    for i in range(N + 1):
        table[f'k{i}'] = sg['k0'] * Ps[i]
        table[f'T{i}'] = sg[f'y{i}'] + (sg['I'] if i == 0 else 0)
    table['ik'] = sg['ik']
    table['s'] = -sg['m']
    table['f2_0'] = sg['f']
    if free:
        table.update((n, sg[n]) for n in EXTRA)
    for n in ['e', 'I', 'P', 'P1', 'A1', 'a3'] + [f'H{i}{m_ - i}' for m_ in (4, 5) for i in range(m_ + 1)]:
        table[n] = sg[n]
    for n in names:
        if n not in table:
            assert A.degrees()[idx[n]] <= 0, ('unexpected variable', n)
            table[n] = sctx.constant(0)
    B = A.compose(*[table[n] for n in names], ctx=sctx)
    out = {}
    for mon, cf in B.to_dict().items():
        mon = list(mon)
        p = mon[sidx['k0']] - mon[sidx['ik']]
        assert p % 2 == 0, ('odd power of k', mon)
        mon[sidx['k0']] = mon[sidx['ik']] = 0
        if p > 0:
            mon[sidx['w']] += p // 2
        else:
            mon[sidx['iw']] += (-p) // 2
        key = tuple(mon)
        out[key] = out.get(key, 0) + cf
    # w iw = 1
    res = {}
    for mon, cf in out.items():
        mon = list(mon)
        t = min(mon[sidx['w']], mon[sidx['iw']])
        mon[sidx['w']] -= t
        mon[sidx['iw']] -= t
        key = tuple(mon)
        res[key] = res.get(key, 0) + cf
    return sctx.from_dict({k_: v_ for k_, v_ in res.items() if v_ != 0})


def numeric_check(A, Bs, seed):
    """Evaluate a jet polynomial and its state form at the same random rational data."""
    import random
    rnd = random.Random(seed)
    def q():
        return fmpq(rnd.randint(-9, 9), rnd.randint(1, 5))
    k0v = fmpq(rnd.randint(1, 7), rnd.randint(1, 4))
    xs = [q() for _ in range(N + 1)]
    ys = [q() for _ in range(N + 1)]
    mv, fv = q(), q()
    consts = {n: q() for n in ['e', 'I', 'P', 'P1', 'A1', 'a3'] + [f'H{i}{m_ - i}' for m_ in (4, 5) for i in range(m_ + 1)]}
    # k_i from x jets: k' = k x
    Ps = [{(): fmpq(1)}]
    kv = [k0v]
    # numeric recursion via the symbolic P_i evaluated at xs
    Pi = sctx.constant(1)
    vals_s = {n: fmpq(0) for n in SNAMES}
    vals_s.update({f'x{i}': xs[i] for i in range(N + 1)})
    for i in range(N):
        DPi = sctx.constant(0)
        for jj in range(N):
            if Pi.degrees()[sidx[f'x{jj}']] > 0:
                DPi += Pi.derivative(sidx[f'x{jj}']) * sg[f'x{jj + 1}']
        Pi = DPi + sg['x0'] * Pi
        kv.append(k0v * Pi(*[vals_s[n] for n in SNAMES]))
    jv = {n: fmpq(0) for n in names}
    for i in range(N + 1):
        jv[f'k{i}'] = kv[i]
        jv[f'T{i}'] = ys[i] + (consts['I'] if i == 0 else 0)
    jv['ik'] = 1 / k0v
    jv['s'] = -mv
    jv['f2_0'] = fv
    jv.update(consts)
    sv = dict(vals_s)
    sv.update({f'y{i}': ys[i] for i in range(N + 1)})
    sv.update(consts)
    sv.update(w=k0v ** 2, iw=1 / k0v ** 2, m=mv, f=fv, k0=fmpq(0), ik=fmpq(0))
    a = A(*[jv[n] for n in names])
    b = Bs(*[sv[n] for n in SNAMES])
    assert a == b, (a, b)


LEAN_CONST = {'e': 'c.e', 'I': 'c.I', 'P': 'c.P', 'P1': 'c.P₁', 'A1': 'c.A₁', 'a3': 'c.a₃'}
for m_ in (4, 5):
    for i in range(m_ + 1):
        LEAN_CONST[f'H{i}{m_ - i}'] = f'c.higher {i} {m_ - i}'


def lean_atom(n):
    if n in LEAN_CONST:
        return LEAN_CONST[n]
    if n[0] in 'xy' and n[1:].isdigit():
        return f'{n[0]} {n[1:]}'
    return n


def lean_terms(B):
    """Terms `algebraMap ℝ R (rational * profile constants) * state monomial` for a generic ℝ-algebra R."""
    terms = []
    for mon, cf in sorted(B.to_dict().items()):
        cst, st = [], []
        for n, ex in zip(SNAMES, mon):
            if ex == 0:
                continue
            assert n not in ('k0', 'ik'), 'odd power of k left'
            a = lean_atom(n)
            if ' ' in a:
                a = f'({a})'
            (cst if n in LEAN_CONST else st).append(a if ex == 1 else f'{a} ^ {ex}')
        num, den = int(cf.p), int(cf.q)
        coef = f'({num} : ℝ)' if den == 1 else f'({num} / {den} : ℝ)'
        terms.append(' * '.join(['algebraMap ℝ R (' + ' * '.join([coef] + cst) + ')'] + st))
    return terms


def balanced(items, combine):
    """Use the same addition tree for a row and its order estimates."""
    if len(items) == 1:
        return items[0]
    i = len(items) // 2
    return combine(balanced(items[:i], combine), balanced(items[i:], combine))


def lean_join(terms):
    return balanced(terms, lambda a, b: f'({a}\n    + {b})')


def reduced():
    global DER
    DER = setup()
    out, fd2, fd3 = pivots()
    res = {'fd2': fd2, 'r31': out[(3, 1)], 'r42': out[(4, 2)], 'r43': out[(4, 3)]}
    conv = {}
    for name, A in res.items():
        B = to_state(A)
        for seed in range(3):
            numeric_check(A, B, seed)
        used = sorted({n for n in SNAMES if B.degrees()[sidx[n]] > 0})
        print(f'{name}: {len(B)} terms in the state variables, uses {used}')
        conv[name] = B
    return conv


DOC = {
    'fd2': 'The derivative of `f₂` prescribed by `R₂₀ = 0` (pivot `2k²`).',
    'r31': '`R₃₁` after `R₂₀ = R₃₀ = 0`: affine in `f = f₂` with coefficient `-6 w e`.',
    'r42': '`R₄₂` after `R₂₀ = R₃₀ = 0`: affine in `f = f₂`; `f₃` and `f₄` do not occur.',
    'r43': '`R₄₃` after `R₂₀ = R₃₀ = 0`: affine in `f = f₂`; `f₃` and `f₄` do not occur.',
}


def emit(conv, path):
    import hashlib
    me = __file__
    sha = hashlib.sha256(open(me, 'rb').read()).hexdigest()
    head = f'''module

public import QS.Defs.RankOneSources

/-! The rows of `BinormalMixedRigidity` on a moving arc, after the prescriptions `R₂₀ = R₃₀ = 0` of `Df₂`,
`Df₃`, as polynomials in the state jets over any commutative `ℝ`-algebra `R`: `w = k²`, `iw = 1/w`, `m = -s`,
`f = f₂`, `x i` the `i`-th derivative of `x = Dk/k`, `y i` that of `y = τ - I`, and the profile constants of
`c` (L with `e ≠ 0`: `h = 1`, `b = j = d₃ = 0` substituted). For real data `R = ℝ`; for the formal
statement at one center `R = ℝ⟦X⟧`. The lemmas `*_map` move them along `ℝ`-algebra homomorphisms.
Generated by `gen/rank_mixed_rows.py --emit`.
The generator transcribes `QS.RankOne.Data.row` (RankOneRows, RankOneSources) on free jets and checks
`R₂₁ = 4 DE + K (d₃ - 2 s e + s² j) + j/K` from `RankOneDisk`, the `R₃₂` identity of `RankMixed.Row32Identity`, the pivots
`2k²`, `3k²`, `-6k²e` and the conversion to state jets at random rational points. -/

@[expose] public section

namespace QS.RankMixed.Data

noncomputable section

-- The prescription fd2 uses the common signature but is independent of f.
set_option linter.unusedVariables false

variable {{R S : Type*}} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]

'''
    body = []
    sig = '(c : QS.RankOne.Profile) (w iw m f : R) (x y : ℕ → R) : R'
    args = 'c w iw m f x y'
    margs = 'c (φ w) (φ iw) (φ m) (φ f) (fun i => φ (x i)) (fun i => φ (y i))'
    msig = '(φ : R →ₐ[ℝ] S) (c : QS.RankOne.Profile) (w iw m f : R) (x y : ℕ → R)'
    for name in ['fd2', 'r31', 'r42', 'r43']:
        terms = lean_terms(conv[name])
        large = name in ('r42', 'r43')
        if large:
            body.append('-- Elaborate the whole fourth-degree curl as a single polynomial.\n'
                        'set_option maxHeartbeats 4000000 in')
        body.append(f'/-- {DOC[name]} ({len(terms)} terms) -/\ndef {name} {sig} :=\n  {lean_join(terms)}\n')
        if large:
            body.append('-- Map the homomorphism through every monomial of this row.\n'
                        'set_option maxHeartbeats 4000000 in')
        body.append(f'theorem {name}_map {msig} :\n    φ ({name} {args}) = {name} {margs} := by\n'
                    f'  simp only [{name}, map_add, map_mul, map_pow, AlgHom.commutes]\n')
    tail = '\nend\n\nend QS.RankMixed.Data\n'
    open(path, 'w').write(head + '\n'.join(body) + tail)
    print('wrote', path, hashlib.sha256(open(path, 'rb').read()).hexdigest())


def multipliers():
    """ident(R32) = (w/6) D^2 R20 on free jets (L with e != 0): the multipliers of R20, D R20, D^2 R20
    are found by peeling the pivots f2_3, f2_2, f2_1 (each with coefficient 2k^2)."""
    global DER
    DER = setup()
    R, _ = rows(3)
    sp = dict(h=1, j=0, d3=0)
    DER = {n_: specialize(f, **sp) for n_, f in DER.items()}
    e, I, Pp = g['e'], g['I'], g['P']
    H22, H13, v = g['H22'], g['H13'], g['H04']
    w = K
    mm = -s
    x = L0
    y = tau - I
    G = red(x * x + y * y)
    Ee = red(G + w * fmpq(1, 4))
    S = red(x * Dc(y) - y * Dc(x) + (Ee + G) * y)
    a = red(Dc(S) + 3 * e * fmpq(1, 2) * (w * mm * y - x))
    phi = red(w * (H22 * fmpq(1, 2) + 3 * H13 * mm * fmpq(1, 2) + 3 * v * mm * mm) + 3 * v * iK
              + e * (2 * w * y + w * (2 * I + Pp * fmpq(1, 2) - fmpq(1, 2)) - I ** 2 + G) * fmpq(1, 4))
    Q = red(4 * Dc(Ee) + 2 * e * w * mm)
    R32 = specialize(R[(3, 2)], **sp)
    R20 = specialize(R[(2, 0)], **sp)
    ident = red(R32 + 4 * (Dc(a) - phi) + 2 * I * Dc(Q) + (2 * y * Dc(Q) - (2 * x * y - Dc(y)) * Q) * fmpq(1, 3))
    DR = [R20, Dc(R20), Dc(Dc(R20))]
    cs = [ZERO, ZERO, ZERO]
    rest = ident
    for i, var in [(2, 'f2_3'), (1, 'f2_2'), (0, 'f2_1')]:
        assert red(DR[i].derivative(idx[var]) - 2 * K) == 0 and DR[i].degrees()[idx[var]] == 1
        coef = rest.derivative(idx[var])
        assert coef.degrees()[idx[var]] <= 0, 'ident not affine in ' + var
        cs[i] = red(coef * iK * fmpq(1, 2))
        rest = red(rest - cs[i] * DR[i])
        assert rest.degrees()[idx[var]] <= 0
    assert rest == 0, f'remainder {len(rest)} terms'
    assert cs[0] == 0 and cs[1] == 0 and red(6 * cs[2] - K) == 0
    print('ident(R32) = (w/6) D^2 R20 exactly on free jets: OK')


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else '--check'
    if mode == '--check':
        main(4)
        reduced()
        multipliers()
    elif mode == '--emit':
        import os
        conv = reduced()
        here = os.path.dirname(os.path.abspath(__file__))
        emit(conv, os.path.join(here, '..', 'QS', 'Data', 'RankMixedRowData.lean'))

