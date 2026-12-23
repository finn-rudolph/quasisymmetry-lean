"""Degree-four tables for the pressure row C43, controls and a cost model.

Lean checks the entries used by C43 against the shape recursion (PressureQuarticKeyChecks).
PlaceProjectionTables also uses these literals as the common part of the unrestricted row.

The script mirrors exactly the Lean tables of
  `QS/Lib/PressureQuarticSources.lean` (sources through degree 4: `combined4O`, `density4O`, `longitudinal4O`,
     `f3O`, `angInv3O`, `particular3O`, `transGQ`, `trans3O`, `trans4O`, `radial4O`),
  `QS/Lib/PressureQuarticVars.lean`, `PressureQuarticPilot.lean` (44 variables: 39 B40, 40 b31, 41 b33, 42 P7,
     43 T7; rates4 extends the degree-three rates by D P6 = P7, D T6 = T7; consts4 adds 31-34, 38, 39),
  `QS/Lib/PressureQuarticChain.lean` (`aStage`, `bStage`, `Ft`, `c43O`: the stages of `beforeFree d 4 (shape d 3)`
     with eager `mulR`),
  `QS/Lib/PressureQuarticTrunc.lean` (`ufO`, `mulRU`, `WOf`, `PuOfU`, `PvOfU`). The Python functions
     `puStage`, `pvStage` assemble the entries from F modulo u^2, u^3. The Lean replay in
     `PressureQuarticSplit.lean` checks the components separately.

Stages (F = beforeFree d 4 (shape d 3), X3 = shape d 3, PUX, PVX = Pu, Pv of X3 at degree 3):
  tt4 = 4^-1 hc4(u PUX + v PVX)        (computed in Lean, no literal)
  a4  = (2k)^-1 hc4(long(Y))            Y = (X3.N, X3.L, X3.T - tt4)
  b4  = k intV(hc3(jac(Z)))             Z = (X3.N + a4, X3.L, X3.T - tt4)
  F   = (X3.N + a4, X3.L - b4, X3.T - tt4)
  pu04 = [v^4] Pu(F)  (puStage: W mod u, products filtered at u-degree 0)
  pv13 = [u v^3] Pv(F) (pvStage: W mod u^2, products filtered at u-degree 1)
  C43: 5 C43 = [u v^3] Pv(F) - 4 [v^4] Pu(F) (`five_C43`), and jet_C43_0 = 360 C43 = 72 (5 C43).

Controls (`--check`): the mirror reproduces jet_C43_0 = 72 ([u v^3] Pv(F) - 4 [v^4] Pu(F)) with the full Pu, Pv of
degree 4 and with the truncated stages (whose entries equal the full ones), and 360 C43 from the full terminal
polynomial of shape d 4; the scales 71, 359 fail; corrupted inputs (I2, a31, a33, B31, B22, B13, B04, c4) break
the identity, each one; B40, b31, b33, P7, T7 do not enter C43 (reported).

`--cost`: monomial products formed by each stage (sum of |p| |q| over the entry products that the kernel forms),
for the degree-3 stages (with their measured kernel times) and for the degree-4 stages, eager (`mulR` after
every product), lazy (only the products that reach the compared entries) and u-truncated.

From the repository root, run

    python3 gen/pressure_quartic_tables.py [--check] [--cost] [--emit]
"""
import hashlib
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import pressure_input_tables as m205  # noqa: E402
from pressure_input_tables import (B, LP, ROOT, ONE, ZERO, U, V, addO, subO, negO, mulO, mulR, powO, duO,  # noqa: E402
                                   dvO, hcO, redO, divO, intVO, shiftUO, shiftVO, RO, sumO, coeffO, cstO, cO,
                                   const, var, pscale, padd, pmul, pred, pderiv, variables, tnorm, size, jet,
                                   qO, speedO, angularO, slopeO, strengthO, invO, h2O, densityO, mean2O,
                                   harmonicO, transO, PIns, TAU, SIGMA, NK, emit_tab)

# ---------------------------------------------------------------- the derivative with an explicit rate list

RS3 = m205.rates()
CS3 = m205.consts()
# `rates4`: the new rates inserted in the increasing order of the variables that `compsOk` requires
RS4 = RS3[:9] + [(11, var(42))] + RS3[9:15] + [(18, var(43))] + RS3[15:]
CS4 = CS3 + [31, 32, 33, 34, 38, 39]


def orAll(p):
    r = 0
    for m in p:
        r |= m
    return r


def noCarry(a, b):
    while a or b:
        if a % 256 + b % 256 >= 256:
            return False
        a //= 256
        b //= 256
    return True


def compsOk(p, rs):
    """Lean's `compsOk p rs 0`: strictly increasing rate variables, no carry between `p` and each rate."""
    lo = 0
    for j, F in rs:
        if j < lo or not noCarry(orAll(p), orAll(F)):
            return False
        lo = j + 1
    return True


def Dpoly(rs, p):
    r = {}
    for j, F in rs:
        dp = pderiv(p, j)
        if dp:
            r = padd(r, pmul(dp, F))
    return r


def DO(I, a):
    if a is None:
        return None
    allowed = set(I.cs) | {j for j, _ in I.rs}
    for p in a[1].values():
        if not variables(p) <= allowed or not compsOk(p, I.rs):
            return None
    return (a[0], tnorm({k: Dpoly(I.rs, p) for k, p in a[1].items()}))


def DR(I, a):
    return divO(redO(DO(I, a)))

# ---------------------------------------------------------------- sources through degree 4 (PressureQuarticSources)


class QIns:
    def __init__(self, P, c4, a31, b31, a33, b33):
        self.P, self.c4, self.a31, self.b31, self.a33, self.b33 = P, c4, a31, b31, a33, b33


def mu2O(P):
    return mean2O(mulO(2, invO(2, P), h2O(2, P)))


def combined4O(n, Q):
    return addO(addO(h2O(n, Q.P), mulO(n, mulO(n, cstO(4, const(1)), subO(cO(Q.c4), mulO(n, cO(Q.P.pp), mu2O(Q.P)))),
                                     powO(n, qO, 2))), ZERO)


def density4O(n, Q):
    return mulO(n, invO(n, Q.P), combined4O(n, Q))


def longitudinal4O(n, Q):
    return subO(combined4O(n, Q), mulO(n, mulO(n, speedO(n, Q.P), qO), angularO(n, Q.P)))


def f3O(P):
    return mulO(3, slopeO(3, P), subO(subO(subO(densityO(3, P), ONE), mulO(3, mean2O(densityO(2, P)), qO)), ZERO))


TEN = const(10)


def angInv3O(f):
    return subO(subO(subO(negO(RO(hcO(1, f))), mulO(3, cstO(4, const(1)), RO(hcO(2, f)))),
                     mulO(3, cstO(9, const(1)), addO(mulO(3, cO(TEN), RO(hcO(3, f))), RO(RO(RO(hcO(3, f))))))), ZERO)


def particular3O(P):
    return mulO(3, subO(cO(P.ni), mulO(3, cO(P.jn), qO)), angInv3O(f3O(P)))


def transGQ(A, Bm, j, m):
    if j % 2 == m % 2:
        h = harmonicO(m)
        return mulO(B, powO(B, qO, (j - m) // 2), addO(mulO(B, cO(A(m)), h[0]), mulO(B, cO(Bm(m)), h[1])))
    return ZERO


def trans3O(Q):
    return sumO(lambda i: transGQ(lambda m: Q.a31 if m == 1 else Q.a33, lambda m: Q.b31 if m == 1 else Q.b33,
                                  3, 1 + i), 3)


def trans4O(Q, j):
    if j <= 2:
        return transO(Q.P, j)
    if j == 3:
        return trans3O(Q)
    return ZERO


def radial4O(Q):
    return addO(particular3O(Q.P), sumO(lambda i: trans4O(Q, 1 + i), 4))

# ---------------------------------------------------------------- the quartic pilot (PressureQuarticPilot)


def quarticQ(corrupt=None):
    P = PIns(2 if corrupt == "I2" else 1)
    bb = {(2, 0): 25, (1, 1): 26, (0, 2): 27, (3, 0): 28, (2, 1): 29, (1, 2): 30,
          (4, 0): 39, (3, 1): 31, (2, 2): 32, (1, 3): 33, (0, 4): 34}
    twice = {"B40": (4, 0), "B31": (3, 1), "B22": (2, 2), "B13": (1, 3), "B04": (0, 4)}

    def b(i, j):
        if (i, j) not in bb:
            return {}
        p = var(bb[(i, j)])
        return pscale(p, 2) if twice.get(corrupt) == (i, j) else p
    P.b = b
    sc = lambda name, p: pscale(p, 2) if corrupt == name else p
    return QIns(P, sc("c4", pscale(var(38), -1)), sc("a31", var(23)), sc("b31", var(40)), sc("a33", var(24)),
                sc("b33", var(41)))


class Ins4:
    def __init__(self, n, Q, rs):
        P = Q.P
        self.rs, self.cs = rs, CS4
        self.k, self.tau, self.sigma = cO(var(0)), cO(TAU), cO(SIGMA)
        self.ki, self.k2i, self.nk = cO(var(1)), cstO(2, var(1)), NK
        self.density, self.longitudinal = density4O(n, Q), longitudinal4O(n, Q)
        self.radial, self.angular, self.speed = radial4O(Q), angularO(n - 1, P), speedO(n, P)

# ---------------------------------------------------------------- shape operations with the instance's rates
# `mul` is `mulR` (eager reduction) or `mulO` (lazy: the kernel forms only the needed entry products).


def dotO(n, a, b, mul):
    return addO(addO(mul(n, a[0], b[0]), mul(n, a[1], b[1])), mul(n, a[2], b[2]))


def detO(n, a, b, c, mul):
    return addO(addO(mul(n, subO(mul(n, a[1], b[2]), mul(n, a[2], b[1])), c[0]),
                     mul(n, subO(mul(n, a[2], b[0]), mul(n, a[0], b[2])), c[1])),
                mul(n, subO(mul(n, a[0], b[1]), mul(n, a[1], b[0])), c[2]))


def ufO(a, t):
    """Keep the entries of u-degree at most `a` (`ufO` in Lean)."""
    return None if t is None else (t[0], {k: p for k, p in t[1].items() if k[0] <= a})


def ufT(a, t):
    return tuple(ufO(a, c) for c in t)


def XuO(t):
    return tuple(duO(s) for s in t)


def XvO(t):
    return tuple(dvO(s) for s in t)


def XlO(n, I, t):
    return (subO(addO(DR(I, t[0]), mulR(n, I.k, t[2])), mulR(n, I.tau, t[1])),
            addO(DR(I, t[1]), mulR(n, I.tau, t[0])),
            subO(addO(ONE, DR(I, t[2])), mulR(n, I.k, t[0])))


def WO(n, I, t):
    xl = XlO(n, I, t)
    return tuple(addO(xl[c], mulR(n, I.speed, RO(t[c]))) for c in range(3))


def PuOf(n, I, w, t, mul):
    return subO(dotO(n, w, XuO(t), mul), mul(n, I.density, subO(shiftUO(I.radial), shiftVO(I.angular))))


def PvOf(n, I, w, t, mul):
    return subO(dotO(n, w, XvO(t), mul), mul(n, I.density, addO(shiftVO(I.radial), shiftUO(I.angular))))


def longO(n, I, t, mul):
    return subO(dotO(n, WO(n, I, t), XlO(n, I, t), mul), mulO(n, I.density, I.longitudinal))


def jacO(n, I, t, mul):
    return subO(detO(n, XuO(t), XvO(t), XlO(n, I, t), mul), I.density)

# ---------------------------------------------------------------- modulo powers of u (PressureQuarticTrunc, ChainU)


def mulRU(a, n, t, s):
    """`mulRU`: the product filtered at u-degree `a`, then reduced and normalized."""
    return divO(redO(ufO(a, mulO(n, t, s))))


def dotU(a, n, p, q):
    return addO(addO(mulRU(a, n, p[0], q[0]), mulRU(a, n, p[1], q[1])), mulRU(a, n, p[2], q[2]))


def WOf(n, I, t1, t2):
    """`WOf`: Xl from `t1`, R from `t2`."""
    xl = XlO(n, I, t1)
    return tuple(addO(xl[c], mulR(n, I.speed, RO(t2[c]))) for c in range(3))


def PuOfU(a, n, I, w, t):
    return subO(dotU(a, n, w, XuO(t)), mulR(n, I.density, subO(shiftUO(I.radial), shiftVO(I.angular))))


def PvOfU(a, n, I, w, t):
    return subO(dotU(a, n, w, XvO(t)), mulR(n, I.density, addO(shiftVO(I.radial), shiftUO(I.angular))))


def puStage(I, F):
    """`puStage`: [v^4] Pu d F from F modulo u^2."""
    return coeffO(0, 4, PuOfU(0, 4, I, WOf(4, I, ufT(0, F), ufT(1, F)), ufT(1, F)))


def pvStage(I, F):
    """`pvStage`: [u v^3] Pv d F from F modulo u^3."""
    return coeffO(1, 3, PvOfU(1, 4, I, WOf(4, I, ufT(1, F), ufT(2, F)), ufT(1, F)))

# ---------------------------------------------------------------- the entries by components (PressureQuarticSplit)


def puPieces(I, F):
    """`puPiece c`, `puDen`: the three terms of the dot product and the density term of [v^4] Pu d F, each a
    single entry (the products of `mulO` without reduction: the kernel forms only those of the entry)."""
    w, xu = WOf(4, I, ufT(0, F), ufT(1, F)), XuO(ufT(1, F))
    return ([coeffO(0, 4, mulO(4, w[c], xu[c])) for c in range(3)],
            coeffO(0, 4, mulR(4, I.density, subO(shiftUO(I.radial), shiftVO(I.angular)))))


def WOfU(a, n, I, t1, t2):
    """`WOfU`: as `WOf`, with the product speed * R filtered at u-degree `a` too."""
    xl = XlO(n, I, t1)
    return tuple(addO(xl[c], mulRU(a, n, I.speed, RO(t2[c]))) for c in range(3))


def pvW(I, F):
    """`wPv`: W d F modulo u^2 (entries of u-degree at most 1)."""
    return WOfU(1, 4, I, ufT(1, F), ufT(2, F))


def pvPieces(I, F):
    """`pvPiece c` (= `pvPieceW (comp (wPv a b) c) a b c`), `pvDen`: the same for [u v^3] Pv d F."""
    w, xv = pvW(I, F), XvO(ufT(1, F))
    return ([coeffO(1, 3, mulO(4, w[c], xv[c])) for c in range(3)],
            coeffO(1, 3, mulR(4, I.density, addO(shiftVO(I.radial), shiftUO(I.angular)))))


def pieceSum(ps, dd):
    """`pieceSum`: the dot product's three terms minus the density term."""
    return subO(addO(addO(ps[0], ps[1]), ps[2]), dd)

# ---------------------------------------------------------------- stages


def stages4(corrupt=None, mul=mulO, full=True):
    """The degree-4 stages, each as Lean computes it (`QS/Lib/PressureQuarticChain.lean`, `PressureQuarticChainU.lean`):
    `PU04`, `PV13` the entries by the stages modulo powers of u (`puStage`, `pvStage`, what Lean checks); with
    `full`, also `W`, `PU`, `PV` of degree 4 without truncation (the cross-check)."""
    st3 = m205.stages(2 if corrupt == "I2" else 1)
    Q = quarticQ(corrupt)
    rs = RS4
    if corrupt == "P7":
        rs = [(j, pscale(F, 2) if j == 11 else F) for j, F in RS4]
    if corrupt == "T7":
        rs = [(j, pscale(F, 2) if j == 18 else F) for j, F in RS4]
    I = Ins4(4, Q, rs)
    X3, PUX, PVX = st3["X3"], st3["PUX"], st3["PVX"]
    TT = mulO(B, cstO(4, const(1)), hcO(4, addO(shiftUO(PUX), shiftVO(PVX))))
    Y = (X3[0], X3[1], subO(X3[2], TT))
    A = mulR(B, I.k2i, hcO(4, longO(4, I, Y, mul)))
    Z = (addO(X3[0], A), X3[1], subO(X3[2], TT))
    Bj = mulR(B, I.k, intVO(24, hcO(3, jacO(3, I, Z, mul))))
    F = (Z[0], subO(Z[1], Bj), Z[2])
    r = dict(I=I, Q=Q, X3=X3, TT=TT, A=A, B=Bj, F=F, st3=st3, PU04=puStage(I, F), PV13=pvStage(I, F))
    if full:
        W = WO(4, I, F)
        r.update(W=W, PU=PuOf(4, I, W, F, mul), PV=PvOf(4, I, W, F, mul))
    return r


def same_entry(t1, t2):
    """Two single-entry tables (key (0, 0)) agree up to their scales and the guards (Lean's `eqvO`)."""
    p1, p2 = t1[1].get((0, 0), {}), t2[1].get((0, 0), {})
    return not pred(padd(pscale(p1, t2[0]), pscale(p2, -t1[0])))


def c43_value(PU, PV):
    """[u v^3] Pv - 4 [v^4] Pu as a table with key (0, 0) (`c43O` in Lean)."""
    return subO(coeffO(1, 3, PV), mulO(B, cstO(1, const(4)), coeffO(0, 4, PU)))


def c43O(pu, pv):
    """`c43O` in Lean: from the entry tables `[v^4] Pu`, `[u v^3] Pv` (key (0, 0))."""
    return subO(pv, mulO(B, cstO(1, const(4)), pu))


def entry_ok(tab, key, jet_poly, c, iv=0):
    return m205.entry_ok(tab, key, jet_poly, c, iv)


MODE_RATES = [(23, {256 ** 2 + 256 ** 40: -1}), (40, {256 ** 2 + 256 ** 23: 1}),
              (24, {256 ** 2 + 256 ** 41: -3}), (41, {256 ** 2 + 256 ** 24: 3}),
              (42, var(44)), (43, var(45))]


def check():
    J = jet("C43")
    ok = True
    st = stages4()
    T = c43_value(st["PU"], st["PV"])
    r1, r2 = entry_ok(T, (0, 0), J, 72), entry_ok(T, (0, 0), J, 71)
    print("pilot: jet_C43_0 = 72 ([u v3] Pv(F) - 4 [v4] Pu(F), full Pu, Pv of degree 4):", r1, " scale 71:", r2,
          flush=True)
    ok &= r1 and not r2
    T = c43O(st["PU04"], st["PV13"])
    r1, r2 = entry_ok(T, (0, 0), J, 72), entry_ok(T, (0, 0), J, 71)
    s1 = same_entry(st["PU04"], coeffO(0, 4, st["PU"]))
    s2 = same_entry(st["PV13"], coeffO(1, 3, st["PV"]))
    print("pilot, stages modulo u (puStage), u^2 (pvStage):", r1, " scale 71:", r2,
          " entries equal to the full ones:", s1, s2, flush=True)
    ok &= r1 and not r2 and s1 and s2
    # Cross-check of five_C43 in the mirror: the full terminal polynomial of shape d 4 = advance d 4 F. Its free
    # coefficient contains the cubic modes, so the derivative in the next Xl needs their oscillator rates
    # (D a31 = -n b31, D b31 = n a31, D a33 = -3n b33, D b33 = 3n a33), and it contains P7, T7, whose derivatives
    # P8, T8 (variables 44, 45 here only) are needed too; the shortcut never differentiates any of them.
    I = st["I"]
    I.rs = sorted(I.rs + MODE_RATES, key=lambda c: c[0])
    term_bf = m205.termOf(4, st["PU"], st["PV"], 4)
    X4 = m205.advTOf(I, 4, st["F"], term_bf)
    W4 = WO(4, I, X4)
    T4 = m205.termOf(4, PuOf(4, I, W4, X4, mulR), PvOf(4, I, W4, X4, mulR), 4)
    r3, r4 = entry_ok(T4, (0, 3), J, 360), entry_ok(T4, (0, 3), J, 359)
    print("pilot: jet_C43_0 = 360 C43 from terminal(shape d 4), with the mode rates:", r3, " scale 359:", r4,
          flush=True)
    ok &= r3 and not r4
    # the controls run the route Lean checks (puStage, pvStage)
    for c in ("I2", "a31", "a33", "B31", "B22", "B13", "B04", "c4"):
        sc = stages4(c, full=False)
        r = entry_ok(c43O(sc["PU04"], sc["PV13"]), (0, 0), J, 72)
        print(f"negative control, corrupted {c}: identity holds = {r}", flush=True)
        ok &= not r
    for c in ("B40", "b31", "b33", "P7", "T7"):
        sc = stages4(c, full=False)
        r = entry_ok(c43O(sc["PU04"], sc["PV13"]), (0, 0), J, 72)
        print(f"invariance, {c} doubled: identity holds = {r} (C43 does not depend on it)", flush=True)
    return ok

# ---------------------------------------------------------------- cost model


CNT = [0]


def counting(mul, keep=None):
    """A product that counts the monomial products of the entry pairs it forms (all, or those whose key passes
    `keep`, the entries a lazy kernel evaluation forces)."""
    def f(n, a, b):
        if a is not None and b is not None:
            for (i1, j1), p1 in a[1].items():
                for (i2, j2), p2 in b[1].items():
                    if i1 + i2 + j1 + j2 <= n and (keep is None or keep(i1 + i2, j1 + j2)):
                        CNT[0] += len(p1) * len(p2)
        return mul(n, a, b)
    return f


def run_cost(label, fn):
    CNT[0] = 0
    t0 = time.time()
    r = fn()
    sz = [size(c) for c in r] if isinstance(r, tuple) and len(r) == 3 else size(r)
    print(f"  {label}: products {CNT[0]:,}  (python {time.time() - t0:.1f} s)  size {sz}", flush=True)
    return r


def cost():
    print("degree 3 (eager mulR, with sample kernel times under lake build):")
    P = PIns()
    I3 = m205.Ins(3, P)
    I3.rs, I3.cs = RS3, CS3
    cm = counting(mulR)
    X2 = m205.shapeO(3, I3, 2)
    TT = mulO(B, cstO(3, const(1)), hcO(3, m205.eulerO(3, I3, X2)))
    A = run_cost("a3   (Row3LO 12 s)", lambda: mulR(B, I3.k2i, hcO(3, longO(3, I3, (X2[0], X2[1], subO(X2[2], TT)), cm))))
    Bj = run_cost("b3   (Row3BF 16 s)", lambda: mulR(B, I3.k, intVO(6, hcO(2, jacO(2, I3, (addO(X2[0], A), X2[1],
                                                                                     subO(X2[2], TT)), cm)))))
    BF3 = (addO(X2[0], A), subO(X2[1], Bj), subO(X2[2], TT))
    W3 = run_cost("W bf3", lambda: WO(3, I3, BF3))
    PU3 = run_cost("pu3  (Row3PU 45 s, with W)", lambda: PuOf(3, I3, W3, BF3, cm))
    PV3 = run_cost("pv3  (Row3X3 43 s, with W)", lambda: PvOf(3, I3, W3, BF3, cm))
    print("degree 4 (eager mulR / lazy products reaching the compared entries):")
    for lab, mk in (("eager", lambda keep: counting(mulR)), ("lazy", lambda keep: counting(mulO, keep))):
        Q = quarticQ()
        I = Ins4(4, Q, RS4)
        st3 = m205.stages(1)
        X3, PUX, PVX = st3["X3"], st3["PUX"], st3["PVX"]
        TT = mulO(B, cstO(4, const(1)), hcO(4, addO(shiftUO(PUX), shiftVO(PVX))))
        Y = (X3[0], X3[1], subO(X3[2], TT))
        A = run_cost(f"{lab} a4 (long, degree 4)",
                     lambda: mulR(B, I.k2i, hcO(4, longO(4, I, Y, mk(lambda i, j: i + j == 4)))))
        Z = (addO(X3[0], A), X3[1], subO(X3[2], TT))
        # det: inner 2x2 products feed degree-3 entries only through the outer product
        Bj = run_cost(f"{lab} b4 (jac, degree 3)",
                      lambda: mulR(B, I.k, intVO(24, hcO(3, jacO(3, I, Z, mk(None if lab == "eager" else
                                                                          (lambda i, j: i + j <= 3)))))))
        F = (Z[0], subO(Z[1], Bj), Z[2])
        W = run_cost(f"{lab} W(F)", lambda: WO(4, I, F))
        PU = run_cost(f"{lab} Pu(F) [v4]", lambda: PuOf(4, I, W, F, mk(lambda i, j: (i, j) == (0, 4))))
        PV = run_cost(f"{lab} Pv(F) [u v3]", lambda: PvOf(4, I, W, F, mk(lambda i, j: (i, j) == (1, 3))))
    print("degree 4, u-truncated (eager mulR on factors filtered by u-degree):")
    cm = counting(mulR)
    Q = quarticQ()
    I = Ins4(4, Q, RS4)
    Y3 = ufT(3, Y)
    A3 = run_cost("a4 at u<=3: hc4 long(Y), W, Xl filtered at 3",
                  lambda: mulR(B, I.k2i, ufO(3, hcO(4, subO(dotO(4, ufT(3, WO(4, I, Y)), ufT(3, XlO(4, I, Y)), cm),
                                                           mulO(4, I.density, I.longitudinal))))))
    Z3 = ufT(3, (addO(X3[0], A3), X3[1], subO(X3[2], TT)))
    B2 = run_cost("b4 at u<=2: jac(Z3) factors filtered at 2",
                  lambda: mulR(B, I.k, intVO(24, ufO(2, hcO(3, subO(detO(3, ufT(2, XuO(Z3)), ufT(2, XvO(Z3)),
                                                                          ufT(2, XlO(3, I, Z3)), cm), I.density))))))
    F2 = ufT(2, (Z3[0], subO(Z3[1], B2), Z3[2]))
    W2 = run_cost("W(F2)", lambda: WO(4, I, F2))
    PU0 = run_cost("Pu(F) at u<=0: PuOf(uf0 W2, uf1 F2)", lambda: PuOf(4, I, ufT(0, W2), ufT(1, F2), cm))
    PV1 = run_cost("Pv(F) at u<=1: PvOf(uf1 W2, uf1 F2)", lambda: PvOf(4, I, ufT(1, W2), ufT(1, F2), cm))
    J = jet("C43")
    print("  u-truncated route reproduces the jet:", entry_ok(c43_value(PU0, PV1), (0, 0), J, 72))
    print("  sizes: Y3", [size(c) for c in Y3], "A3", size(A3), "B2", size(B2), "F2", [size(c) for c in F2])
    wl = {c: sum(len(p) for (i, j), p in W[c][1].items() if i <= 1) for c in range(3)}
    fl = {c: sum(len(p) for (i, j), p in F[c][1].items() if i <= 2) for c in range(3)}
    print("  W(F) terms with u-degree <= 1:", wl, " F terms with u-degree <= 2:", fl)

# ---------------------------------------------------------------- emission


def emit_file(fname, doc, tabs):
    me = Path(__file__).resolve()
    srcs = [me, HERE / "pressure_input_tables.py"] + \
        [LP / f"QS/Lib/PressureQuartic{s}.lean" for s in ("Sources", "Vars", "Pilot", "Chain", "Trunc", "ChainU", "Split")] + \
        [LP / f"QS/Lib/PressureInput{s}.lean" for s in ("Table", "Sources", "Shape", "Pilot")] + \
        [LP / "QS/Data/RowLiftBase.lean"]
    sha = "\n".join(f"{p.relative_to(ROOT)} {hashlib.sha256(p.read_bytes()).hexdigest()}" for p in srcs)
    out = ["module\n", "public import QS.Lib.CertPoly\n",
           "/-! " + doc + "\n"
           "Each table has denominator `_N` and numerators `_T`. The entry at `(i, j)` represents\n"
           "the coefficient of `u^i v^j` after division by `_N`. The numerators are polynomials\n"
           "in the 44 variables of `QS/Lib/PressureQuarticVars.lean`.\n"
           "`QS/Lib/PressureQuarticKeyChecks.lean` checks the coefficients needed for C43.\n"
           "Generated by `gen/pressure_quartic_tables.py --emit`. -/\n",
           "@[expose] public section\n", "namespace QS.PressureQuartic.Data\n", "noncomputable section\n",
           "open QS.Cert\n"]
    for name, tab in tabs:
        emit_tab(name, tab, out)
    out += ["end\n", "end QS.PressureQuartic.Data\n"]
    path = LP / f"QS/Data/{fname}.lean"
    path.write_text("\n".join(out))
    data = path.read_bytes()
    print("wrote", path.relative_to(ROOT), len(data), "bytes sha256", hashlib.sha256(data).hexdigest())


def reduced(tab):
    return divO(redO(tab))


def emit():
    st = stages4(mul=mulR, full=False)
    a, b = reduced(st["A"]), reduced(st["B"])
    pu = reduced(st["PU04"])
    pv = reduced(st["PV13"])
    I, F = st["I"], st["F"]
    pieces = []
    for prefix, (dot, density), entry in (("pu", puPieces(I, F), pu), ("pv", pvPieces(I, F), pv)):
        terms = [reduced(t) for t in dot]
        den = reduced(density)
        if not same_entry(reduced(pieceSum(terms, den)), entry):
            raise SystemExit(f"{prefix} pieces do not sum to the entry")
        pieces.extend((prefix + c, t) for c, t in zip("NLTD", [*terms, den], strict=True))
    wv = pvW(I, F)
    J = jet("C43")
    good = entry_ok(c43O(pu, pv), (0, 0), J, 72) and not entry_ok(c43O(pu, pv), (0, 0), J, 71)
    if not good:
        raise SystemExit("C43 scale check failed")
    print("Both piece sums agree. C43 matches at scale 72 and fails at 71.")
    emit_file("PressureQuarticDataA", "Longitudinal correction `a4` of `F = beforeFree d 4 (shape d 3)`.",
              [("a4", a)])
    emit_file("PressureQuarticDataB", "Jacobian correction `b4` computed after applying `a4` to the normal.",
              [("b4", b)])
    emit_file("PressureQuarticDataWv", "Components `N` and `L` of `W d F` modulo `u^2` for `pvPieceW`.\n"
              "`pvPiece` computes the remaining component directly.",
              [("wvN", reduced(wv[0])), ("wvL", reduced(wv[1]))])
    emit_file("PressureQuarticDataS", "Summands of `[v^4] Pu d F` and `[u v^3] Pv d F`. For each entry,\n"
              "`pieceSum` adds the N, L and T terms of the dot product and subtracts the density term D.", pieces)
    emit_file("PressureQuarticDataE", "Literal entries `[v^4] Pu d F` (`pu04`) and `[u v^3] Pv d F` (`pv13`),\n"
              "F = beforeFree d 4 (shape d 3), as tables with the single key (0, 0).", [("pu04", pu), ("pv13", pv)])


if __name__ == "__main__":
    good = True
    if "--check" in sys.argv:
        good = check()
        print("CHECK", "PASS" if good else "FAIL", flush=True)
    if "--cost" in sys.argv:
        cost()
    if "--emit" in sys.argv:
        emit()
    if "--sizes" in sys.argv:
        st = stages4(mul=mulR, full=False)
        I, F = st["I"], st["F"]
        t1, t2 = ufT(1, F), ufT(2, F)
        print("W d F modulo u^2 (wPv): Xl(t1) sizes", [size(c) for c in XlO(4, I, t1)],
              " speed * R(t2) filtered at u-degree 1:", [size(mulRU(1, 4, I.speed, RO(t2[c]))) for c in range(3)])
        print("t1", [size(c) for c in t1], " t2", [size(c) for c in t2], " speed", size(I.speed))
    if not good:
        raise SystemExit(1)
