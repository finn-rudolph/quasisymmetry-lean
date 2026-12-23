"""Degree-three tables for the pressure recursion when j₂ = j₄ = B₀₃ = 0.

Lean recomputes every table from the recursion in `QS/Lib/PressureInputShape.lean`. It compares each
with the literal by `eqvO` or `eqvT` (`decide +kernel`, `QS/Lib/PressureInputRow3.lean`). The checkpoints
split the kernel work into a separate declaration for each stage.

The script mirrors the table operations of `QS/Lib/PressureInputTable.lean`, `PressureInputSources.lean`,
`PressureInputShape.lean` and the pilot instance `PressureInputPilot.lean` exactly (same formulas, same
truncations, same scales `N`), on polynomials in the 39 variables of that instance (base-256 codes, `QS.Cert`), reduced
modulo the guards `k ki = 1`, `nu ni = 1` (Lean's `eqvO` reduces both sides as well).

The `--check` option compares three entries with the jets in `QS/Data/RowLiftJet*.lean`.
Writing C(m) for the terminal table of row m, the expected identities are
`jet_Q2_0 = 3 nu C(2)_{1,0}`, `jet_C32_0 = 24 C(3)_{0,2}` and `jet_Q3_0 = 24 nu C(3)_{2,0}`.
Replacing I2 by 2 I2 should break all three.

From the repository root, run

    python3 gen/pressure_input_tables.py [--check] [--emit]

`--emit` writes `QS/Data/PressureInputRow3Data{,W,X}.lean` (the literal stages of row 3).
"""
import hashlib
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LP = ROOT
B = 64

# ---------------------------------------------------------------- polynomials (dict code -> int)

def digit(m, i):
    return m // 256 ** i % 256


def padd(p, q, c=1):
    r = dict(p)
    for m, a in q.items():
        v = r.get(m, 0) + c * a
        if v:
            r[m] = v
        else:
            r.pop(m, None)
    return r


def pscale(p, c):
    return {m: c * a for m, a in p.items()} if c else {}


def pmul(p, q):
    r = {}
    for m1, a1 in p.items():
        for m2, a2 in q.items():
            m = m1 + m2
            v = r.get(m, 0) + a1 * a2
            if v:
                r[m] = v
            else:
                r.pop(m, None)
    return r


def red_code(m):
    for i, j in ((0, 1), (2, 3)):
        c = min(digit(m, i), digit(m, j))
        m -= c * 256 ** j + c * 256 ** i
    return m


def pred(p):
    r = {}
    for m, a in p.items():
        mm = red_code(m)
        v = r.get(mm, 0) + a
        if v:
            r[mm] = v
        else:
            r.pop(mm, None)
    return r


def var(i):
    return {256 ** i: 1}


def const(c):
    return {0: c} if c else {}


def pderiv(p, j):
    u = 256 ** j
    r = {}
    for m, a in p.items():
        e = digit(m, j)
        if e:
            r[m - u] = r.get(m - u, 0) + a * e
    return {m: a for m, a in r.items() if a}


def variables(p):
    s = set()
    for m in p:
        i = 0
        while m:
            if m % 256:
                s.add(i)
            m //= 256
            i += 1
    return s

# ---------------------------------------------------------------- Lean data

INT = r"\(Int\.(ofNat|negSucc) \(nat_lit (\d+)\), nat_lit (\d+)\)"


def parse_terms(text):
    out = {}
    for kind, a, m in re.findall(INT, text):
        c = int(a) if kind == "ofNat" else -int(a) - 1
        m = int(m)
        out[m] = out.get(m, 0) + c
    return {m: c for m, c in out.items() if c}


def lean_defs(path):
    text = path.read_text()
    defs = {}
    for blk in re.split(r"\n(?=def )", text):
        h = re.match(r"def (\w+)", blk)
        if h:
            defs[h[1]] = blk
    return defs


BASE = lean_defs(LP / "QS/Data/RowLiftBase.lean")


def rates():
    blk = BASE["rates"]
    rs = []
    for j, name in re.findall(r"\((\d+), (rate_\w+)\)", blk):
        rs.append((int(j), parse_terms(BASE[name])))
    return rs


def consts():
    return [int(s) for s in re.findall(r"\d+", BASE["consts"].split(":=")[1])]


def jet(name):
    path = LP / f"QS/Data/RowLiftJet{name}.lean"
    defs = lean_defs(path)
    p = {}
    for d, blk in defs.items():
        if re.fullmatch(f"jet_{name}_0(_c\\d+)?", d) and "flatten" not in blk:
            p = padd(p, parse_terms(blk))
    return p

# ---------------------------------------------------------------- tables: None or (N, {(i, j): poly})

def tnorm(T):
    return {k: p for k, p in T.items() if p}


def cstO(N, P):
    return (N, tnorm({(0, 0): dict(P)}))


ONE = cstO(1, const(1))
ZERO = (1, {})
U = (1, {(1, 0): const(1)})
V = (1, {(0, 1): const(1)})


def cO(P):
    return cstO(1, P)


def addO(a, b):
    if a is None or b is None:
        return None
    (N1, T1), (N2, T2) = a, b
    if N1 == N2:
        N, c1, c2 = N1, 1, 1
    else:
        N = N1 * N2 // math.gcd(N1, N2)
        c1, c2 = N // N1, N // N2
    T = {}
    for k, p in T1.items():
        T[k] = padd(T.get(k, {}), pscale(p, c1))
    for k, p in T2.items():
        T[k] = padd(T.get(k, {}), pscale(p, c2))
    return (N, tnorm(T))


def negO(a):
    return None if a is None else (a[0], {k: pscale(p, -1) for k, p in a[1].items()})


def subO(a, b):
    return addO(a, negO(b))


def mulO(n, a, b):
    if a is None or b is None:
        return None
    (N1, T1), (N2, T2) = a, b
    T = {}
    for (i1, j1), p1 in T1.items():
        for (i2, j2), p2 in T2.items():
            if i1 + i2 + j1 + j2 <= n:
                k = (i1 + i2, j1 + j2)
                T[k] = padd(T.get(k, {}), pmul(p1, p2))
    return (N1 * N2, tnorm(T))


def redO(a):
    return None if a is None else (a[0], tnorm({k: pred(p) for k, p in a[1].items()}))


def divO(a):
    if a is None:
        return None
    N, T = a
    g = N
    for p in T.values():
        for c in p.values():
            g = math.gcd(g, c)
    if g > 1:
        return (N // g, {k: {m: c // g for m, c in p.items()} for k, p in T.items()})
    return a


def mulR(n, a, b):
    return divO(redO(mulO(n, a, b)))


def powO(n, t, k):
    r = (1, {(0, 0): const(1)})
    for _ in range(k):
        r = mulO(n, r, t)
    return r


def duO(a):
    if a is None:
        return None
    return (a[0], tnorm({(i - 1, j): pscale(p, i) for (i, j), p in a[1].items() if i}))


def dvO(a):
    if a is None:
        return None
    return (a[0], tnorm({(i, j - 1): pscale(p, j) for (i, j), p in a[1].items() if j}))


def hcO(m, a):
    return None if a is None else (a[0], {k: p for k, p in a[1].items() if k[0] + k[1] == m})


RS = rates()
CS = consts()
ALLOWED = set(CS) | {j for j, _ in RS}


def Dpoly(p):
    r = {}
    for j, F in RS:
        dp = pderiv(p, j)
        if dp:
            r = padd(r, pmul(dp, F))
    return r


def DO(a):
    if a is None:
        return None
    for p in a[1].values():
        if not variables(p) <= ALLOWED:
            return None
    return (a[0], tnorm({k: Dpoly(p) for k, p in a[1].items()}))


def DR(a):
    return divO(redO(DO(a)))


def intVO(L, a):
    if a is None:
        return None
    N, T = a
    if any(L % (j + 1) for (i, j) in T):
        return None
    return (N * L, tnorm({(i, j + 1): pscale(p, L // (j + 1)) for (i, j), p in T.items()}))


def shiftUO(a):
    return None if a is None else (a[0], {(i + 1, j): p for (i, j), p in a[1].items()})


def shiftVO(a):
    return None if a is None else (a[0], {(i, j + 1): p for (i, j), p in a[1].items()})


def RO(a):
    # u * dv - v * du
    if a is None:
        return None
    return addO(shiftUO(dvO(a)), negO(shiftVO(duO(a))))


def sumO(G, k):
    r = ZERO
    for i in range(k):
        r = addO(r, G(i))
    return r


def coeffO(i, j, a):
    return None if a is None else (a[0], tnorm({(0, 0): dict(a[1].get((i, j), {}))}))

# ---------------------------------------------------------------- sources (PressureInputSources) and pilot


class PIns:
    def __init__(self, scale_I2=1):
        bb = {(2, 0): 25, (1, 1): 26, (0, 2): 27, (3, 0): 28, (2, 1): 29, (1, 2): 30}
        self.b = lambda i, j: var(bb[(i, j)]) if (i, j) in bb else {}
        self.n, self.ni, self.jn = var(2), var(3), {}
        self.I2, self.I4 = pscale(var(35), scale_I2), var(36)
        self.j2, self.j4 = {}, {}
        self.pp, self.pp2 = var(37), var(38)
        self.a = lambda j: var(19) if j == 1 else var(21)
        self.bm = lambda j: var(20) if j == 1 else var(22)


qO = addO(powO(B, U, 2), powO(B, V, 2))


def speedO(n, P):
    return addO(addO(cO(P.n), mulO(n, cO(P.j2), qO)), mulO(n, cO(P.j4), powO(n, qO, 2)))


def angularO(n, P):
    return addO(addO(cO(P.I2), mulO(n, cO(P.I4), qO)), ZERO)


def slopeO(n, P):
    return addO(addO(cO(P.pp), mulO(n, cO(P.pp2), qO)), ZERO)


def strengthG(n, P, m):
    if m <= n:
        return sumO(lambda j: mulO(n, mulO(n, cO(P.b(m - j, j)), powO(n, U, m - j)), powO(n, V, j)), m + 1)
    return ZERO


def strengthO(n, P):
    return addO(addO(ONE, U), sumO(lambda i: strengthG(n, P, 2 + i), 4))


def invO(n, P):
    return sumO(lambda a: mulO(n, cstO(1, const((-1) ** a * (a + 1))), powO(n, subO(strengthO(n, P), ONE), a)), 6)


def h2O(n, P):
    return subO(ONE, mulO(n, cstO(2, P.pp), qO))


def combinedO(n, P):
    return addO(addO(h2O(n, P), ZERO), ZERO)


def densityO(n, P):
    return mulO(n, invO(n, P), combinedO(n, P))


def longitudinalO(n, P):
    return subO(combinedO(n, P), mulO(n, mulO(n, speedO(n, P), qO), angularO(n, P)))


def mean2O(s):
    return mulO(B, cstO(2, const(1)), addO(coeffO(2, 0, s), coeffO(0, 2, s)))


def fO(P):
    return mulO(2, slopeO(2, P),
                subO(subO(subO(densityO(2, P), ONE), mulO(2, mean2O(densityO(2, P)), qO)), ZERO))


def angInvO(f):
    return subO(subO(subO(negO(RO(hcO(1, f))), mulO(2, cstO(4, const(1)), RO(hcO(2, f)))), ZERO), ZERO)


def particularO(P):
    return mulO(2, subO(cO(P.ni), mulO(2, cO(P.jn), qO)), angInvO(fO(P)))


def harmonicO(m):
    h = (ONE, ZERO)
    for _ in range(m):
        h = (subO(mulO(B, U, h[0]), mulO(B, V, h[1])), addO(mulO(B, V, h[0]), mulO(B, U, h[1])))
    return h


def transG(P, j, m):
    if j % 2 == m % 2:
        h = harmonicO(m)
        return mulO(B, powO(B, qO, max(j - m, 0) // 2),
                    addO(mulO(B, cO(P.a(m)), h[0]), mulO(B, cO(P.bm(m)), h[1])))
    return ZERO


def transO(P, j):
    return sumO(lambda i: transG(P, j, 1 + i), j) if j <= 2 else ZERO


def radialO(P):
    return addO(particularO(P), sumO(lambda i: transO(P, 1 + i), 4))


TAU = {256 ** 2 + 2 * 256: -1, 256 ** 12: 1, 256 ** 35: 1}
SIGMA = {256 ** 4 + 256 ** 3: -1}
NK = {256 ** 3 + 256: 1}


class Ins:
    def __init__(self, n, P):
        self.k, self.tau, self.sigma = cO(var(0)), cO(TAU), cO(SIGMA)
        self.ki, self.k2i, self.nk = cO(var(1)), cstO(2, var(1)), NK
        self.density, self.longitudinal = densityO(n, P), longitudinalO(n, P)
        self.radial, self.angular, self.speed = radialO(P), angularO(n - 1, P), speedO(n, P)

# ---------------------------------------------------------------- shape (PressureInputShape)


def dotO(n, a, b):
    return addO(addO(mulR(n, a[0], b[0]), mulR(n, a[1], b[1])), mulR(n, a[2], b[2]))


def detO(n, a, b, c):
    return addO(addO(mulR(n, subO(mulR(n, a[1], b[2]), mulR(n, a[2], b[1])), c[0]),
                     mulR(n, subO(mulR(n, a[2], b[0]), mulR(n, a[0], b[2])), c[1])),
                mulR(n, subO(mulR(n, a[0], b[1]), mulR(n, a[1], b[0])), c[2]))


def XuO(t):
    return tuple(duO(s) for s in t)


def XvO(t):
    return tuple(dvO(s) for s in t)


def XlO(n, I, t):
    return (subO(addO(DR(t[0]), mulR(n, I.k, t[2])), mulR(n, I.tau, t[1])),
            addO(DR(t[1]), mulR(n, I.tau, t[0])),
            subO(addO(ONE, DR(t[2])), mulR(n, I.k, t[0])))


def WO(n, I, t):
    xl = XlO(n, I, t)
    return tuple(addO(xl[c], mulR(n, I.speed, RO(t[c]))) for c in range(3))


def PuOf(n, I, w, t):
    return subO(dotO(n, w, XuO(t)), mulR(n, I.density, subO(shiftUO(I.radial), shiftVO(I.angular))))


def PvOf(n, I, w, t):
    return subO(dotO(n, w, XvO(t)), mulR(n, I.density, addO(shiftVO(I.radial), shiftUO(I.angular))))


def PuO(n, I, t):
    return PuOf(n, I, WO(n, I, t), t)


def PvO(n, I, t):
    return PvOf(n, I, WO(n, I, t), t)


def eulerO(n, I, t):
    return addO(mulO(n, U, PuO(n, I, t)), mulO(n, V, PvO(n, I, t)))


def longO(n, I, t):
    return subO(dotO(n, WO(n, I, t), XlO(n, I, t)), mulO(n, I.density, I.longitudinal))


def jacO(n, I, t):
    return subO(detO(n, XuO(t), XvO(t), XlO(n, I, t)), I.density)


def terminalO(n, I, t, m):
    return mulO(n, cstO(m + 1, const(1)), hcO(m - 1, subO(duO(PvO(n, I, t)), dvO(PuO(n, I, t)))))


def leadingO(I):
    return (mulO(B, I.ki, U), mulO(B, I.k, addO(mulO(B, I.sigma, U), V)), ZERO)


def bfO(n, I, m, t):
    tt = mulO(B, cstO(m, const(1)), hcO(m, eulerO(n, I, t)))
    Y = (t[0], t[1], subO(t[2], tt))
    a = mulR(B, I.k2i, hcO(m, longO(n, I, Y)))
    Z = (addO(Y[0], a), Y[1], Y[2])
    b = mulR(B, I.k, intVO(math.factorial(m), hcO(m - 1, jacO(n, I, Z))))
    return (Z[0], subO(Z[1], b), Z[2])


def freeO(I, m, term):
    return mulR(B, cstO(m * (m - 1), pscale(I.nk, m + 1)), coeffO(max(m - 2, 0), 1, term))


def termOf(n, pu, pv, m):
    return mulO(n, cstO(m + 1, const(1)), hcO(m - 1, subO(duO(pv), dvO(pu))))


def advTOf(I, m, bf, term):
    return (bf[0], addO(bf[1], mulO(B, freeO(I, m, term), powO(B, U, m))), bf[2])


def advTab(n, I, m, bf):
    return advTOf(I, m, bf, terminalO(n, I, bf, m))


def shapeO(n, I, m):
    if m == 0:
        return (ZERO, ZERO, ZERO)
    t = leadingO(I)
    for k in range(2, m + 1):
        t = advTab(n, I, k, bfO(n, I, k, t))
    return t

# ---------------------------------------------------------------- checks


def entry_ok(tab, key, jet_poly, c, iv):
    """N * jet == c * mono(iv) * entry, modulo the guards."""
    if tab is None:
        return False
    N, T = tab
    lhs = pred(pscale(jet_poly, N))
    rhs = pred(pmul(pscale(T.get(key, {}), c), {iv: 1}))
    return padd(lhs, rhs, -1) == {}


def size(t):
    if t is None:
        return None
    return sum(len(p) for p in t[1].values())


def stages(scale_I2=1):
    """The literal stages of `QS/Lib/PressureInputRow3*.lean`, each computed from the previous ones exactly as
    the Lean check of that stage does."""
    P = PIns(scale_I2)
    I2, I3 = Ins(2, P), Ins(3, P)
    term2 = terminalO(2, I2, shapeO(2, I2, 2), 2)
    X2 = shapeO(3, I3, 2)
    TT = mulO(B, cstO(3, const(1)), hcO(3, eulerO(3, I3, X2)))
    A = mulR(B, I3.k2i, hcO(3, longO(3, I3, (X2[0], X2[1], subO(X2[2], TT)))))
    Bj = mulR(B, I3.k, intVO(6, hcO(2, jacO(2, I3, (addO(X2[0], A), X2[1], subO(X2[2], TT))))))
    BF3 = (addO(X2[0], A), subO(X2[1], Bj), subO(X2[2], TT))
    PU3, PV3 = PuO(3, I3, BF3), PvO(3, I3, BF3)
    X3 = advTOf(I3, 3, BF3, termOf(3, PU3, PV3, 3))
    WX = WO(3, I3, X3)
    PUX, PVX = PuOf(3, I3, WX, X3), PvOf(3, I3, WX, X3)
    TERM3 = termOf(3, PUX, PVX, 3)
    return dict(term2=term2, X2=X2, TT=TT, A=A, B=Bj, BF3=BF3, PU3=PU3, PV3=PV3, X3=X3, WX=WX, PUX=PUX, PVX=PVX,
                TERM3=TERM3)


def check():
    jets = {s: jet(s) for s in ("Q2", "C32", "Q3")}
    ok = True
    for label, scale in (("pilot", 1), ("corrupted I2 -> 2 I2", 2)):
        st = stages(scale)
        res = [entry_ok(st["term2"], (1, 0), jets["Q2"], 3, 256 ** 2),
               entry_ok(st["TERM3"], (0, 2), jets["C32"], 24, 0),
               entry_ok(st["TERM3"], (2, 0), jets["Q3"], 24, 256 ** 2)]
        print(label, "Q2, C32, Q3:", res, flush=True)
        if label == "pilot":
            ok &= all(res)
            for k in ("X2", "BF3", "X3"):
                print(" ", k, [size(c) for c in st[k]], "N", [c and c[0] for c in st[k]])
            for k in ("TT", "A", "B", "PU3", "PV3", "PUX", "PVX", "TERM3"):
                print(" ", k, size(st[k]), "N", st[k][0])
        else:
            ok &= not any(res)
    return ok

# ---------------------------------------------------------------- emission


def lean_int(c):
    return f"Int.ofNat (nat_lit {c})" if c >= 0 else f"Int.negSucc (nat_lit {-c - 1})"


def lean_poly(p):
    return [f"({lean_int(p[m])}, nat_lit {m})" for m in sorted(p)]


CHUNK = 256


def emit_tab(name, tab, out):
    N, T = tab
    entries = []
    for (i, j) in sorted(T):
        terms = lean_poly(T[(i, j)])
        chunks = [terms[s:s + CHUNK] for s in range(0, len(terms), CHUNK)]
        cnames = []
        for c, ch in enumerate(chunks):
            cn = f"{name}_{i}_{j}_c{c}"
            cnames.append(cn)
            out.append(f"def {cn} : CPoly :=\n  [" + ",\n    ".join(ch) + "]\n")
        entries.append(f"((nat_lit {i}, nat_lit {j}), List.flatten [{', '.join(cnames)}])")
    out.append(f"def {name}_N : ℕ := nat_lit {N}\n")
    out.append(f"def {name}_T : List ((ℕ × ℕ) × CPoly) :=\n  [" + ",\n    ".join(entries) + "]\n")


def emit_file(fname, doc, tabs):
    me = Path(__file__).resolve()
    srcs = [me] + [LP / f"QS/Lib/PressureInput{s}.lean" for s in ("Table", "Sources", "Shape", "Pilot")] + \
        [LP / "QS/Data/RowLiftBase.lean"]
    sha = "\n".join(f"{p.relative_to(ROOT)} {hashlib.sha256(p.read_bytes()).hexdigest()}" for p in srcs)
    out = ["module\n", "public import QS.Lib.CertPoly\n",
           "/-! " + doc + "\n"
           "Each table has denominator `_N` and numerators `_T`. The entry at `(i, j)` represents\n"
           "the coefficient of `u^i v^j` after division by `_N`. The numerators are polynomials\n"
           "in the 39 variables of `PressureInputPilot`. Lean recomputes each\n"
           "stage from the preceding tables in `QS/Lib/PressureInputRow3*.lean`.\n"
           "Generated by `gen/pressure_input_tables.py --emit`. -/\n",
           "@[expose] public section\n", "namespace QS.PressureInput.Data\n", "noncomputable section\n",
           "open QS.Cert\n"]
    for name, tab in tabs:
        if isinstance(tab, tuple) and len(tab) == 3:
            for comp, c in zip("NLT", tab):
                emit_tab(f"{name}{comp}", c, out)
        else:
            emit_tab(name, tab, out)
    out += ["end\n", "end QS.PressureInput.Data\n"]
    path = LP / f"QS/Data/{fname}.lean"
    path.write_text("\n".join(out))
    print("wrote", path.relative_to(ROOT), path.stat().st_size, "bytes")


def emit():
    st = stages()
    emit_file("PressureInputRow3Data",
              "Degree-three checkpoints for `j₂ = j₄ = B₀₃ = 0`. `x2` (the\n"
              "shape of degree 2), `tt`, `a3`, `b3` (the three corrections of `beforeFree` of degree 3), `pu3`, `pv3`\n"
              "(`Pu`, `Pv` of `beforeFree`).",
              [("x2", st["X2"]), ("tt", st["TT"]), ("a3", st["A"]), ("b3", st["B"]), ("pu3", st["PU3"]),
               ("pv3", st["PV3"])])
    emit_file("PressureInputRow3DataW",
              "Degree-three checkpoints for `j₂ = j₄ = B₀₃ = 0`. `wx` (`W` of\n"
              "the shape of degree 3).",
              [("wx", st["WX"])])
    emit_file("PressureInputRow3DataX",
              "Degree-three checkpoints for `j₂ = j₄ = B₀₃ = 0`. `pux`, `pvx`\n"
              "(`Pu`, `Pv` of the shape of degree 3).",
              [("pux", st["PUX"]), ("pvx", st["PVX"])])


if __name__ == "__main__":
    if "--check" in sys.argv:
        good = check()
        print("CHECK", "PASS" if good else "FAIL")
        if not good:
            raise SystemExit(1)
    if "--emit" in sys.argv:
        emit()
