"""Coefficient checks for the pressure row C43 at degree four, a cost model and controls.

This producer imports `pressure_input_tables.py` and `pressure_quartic_tables.py`.
Lean recomputes every literal coefficient by coefficient from the shape recursion and compares it
(`eqvO` of one key, `decide +kernel`, `QS/Lib/PressureQuarticKey*.lean`); nothing here is trusted.

The quartic tables give the corrections `a4` and `b4` of `F = beforeFree d 4 (shape d 3)` and two components
of `W d F` modulo `u^2`. To verify them one coefficient at a time, compute the same tables modulo the
powers of `u` that `C43` reads (`a4` modulo `u^4`, `b4` modulo `u^3`, `F` modulo `u^3`), one coefficient
`u^i v^j` per kernel check, with three kinds of literal checkpoints:

  xlY  = Xl d Y modulo u^4 (Y = (X3.N, X3.L, X3.T - tt4)), the only arclength derivatives of the a and b stages;
         checked key by key against `XlL` (Xl without the eager reduction, so one key forces only its derivative);
  paK  = [u^i v^(4-i)] W(Y)_c Xl(Y)_c for c = N, L, T and i <= 3 (W(Y) = xlY + speed R(Y), lazily);
  mK   = the 2 x 2 minors of (Zu, Zv) modulo u^3 through degree 3 (Z = (X3.N + a4, X3.L, X3.T - tt4)).

Then a4 at the keys i <= 3 is k2i times the sum of the pieces minus the density term (four small checks against
the literal `a4`), b4 at the keys i <= 2 is k / (4 - i) times the degree-3 Jacobian coefficient (three small
checks against the literal `b4`; through degree 3 `Xl Z` has the coefficients of `xlY`, since `Z - Y = (a4, 0, 0)` with
`a4` homogeneous of degree 4), and the two components of `W d F` modulo `u^2` (`Xl` of `F` modulo `u^2` plus
`speed R` of `F` modulo `u^3`, `F` from the literal `a4`, `b4`) are compared key by key with the literals `wvN`, `wvL`.

From the repository root, run

    python3 gen/pressure_quartic_keys.py [--check] [--cost] [--emit]
"""
import hashlib
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import pressure_input_tables as m205  # noqa: E402
import pressure_quartic_tables as q4  # noqa: E402
from pressure_input_tables import (B, LP, ROOT, ONE, addO, subO, negO, mulO, hcO, redO, divO, RO, coeffO,  # noqa: E402
                                   cstO, const, padd, pscale, pred, size, emit_tab, duO, dvO)

# ---------------------------------------------------------------- the keyed operations (mirror of PressureQuarticKey)


def comp(t, c):
    return t[c]


def DL(I, a):
    """`DO I.rs I.cs` (no reduction)."""
    return q4.DO(I, a)


def XlL(n, I, t):
    """`XlL`: `XlO` with `DO`, `mulO` in place of `DR`, `mulR` (same polynomial, no reduction)."""
    return (subO(addO(DL(I, t[0]), mulO(n, I.k, t[2])), mulO(n, I.tau, t[1])),
            addO(DL(I, t[1]), mulO(n, I.tau, t[0])),
            subO(addO(ONE, DL(I, t[2])), mulO(n, I.k, t[0])))


def wYK(I, xl, Y, c):
    """`wYK c`: W(Y)_c = xlY_c + speed R(Y_c)."""
    return addO(xl[c], mulO(4, I.speed, RO(Y[c])))


def paExpr(I, xl, Y, c, i):
    """`paExpr c i`: [u^i v^(4-i)] (W(Y)_c Xl(Y)_c)."""
    return coeffO(i, 4 - i, mulO(4, wYK(I, xl, Y, c), xl[c]))


def denK(I, i, j):
    """[u^i v^j] density * longitudinal."""
    return coeffO(i, j, mulO(4, I.density, I.longitudinal))


def aKey(I, pa, i):
    """`aKey i`: k2i ([u^i v^(4-i)] long(Y)) from the three pieces."""
    return m205.mulR(B, I.k2i, subO(addO(addO(pa[(0, i)], pa[(1, i)]), pa[(2, i)]), denK(I, i, 4 - i)))


MINORS = [(1, 2), (2, 0), (0, 1)]


def minorExpr(Zt, c):
    """`minorK c`: Zu_p Zv_r - Zu_r Zv_p through degree 3 (c = 0: (L, T), 1: (T, N), 2: (N, L))."""
    p, r = MINORS[c]
    zu, zv = q4.XuO(Zt), q4.XvO(Zt)
    return subO(mulO(3, zu[p], zv[r]), mulO(3, zu[r], zv[p]))


def XlZ(I, xl, a):
    """Xl(Z) = xlY + (D a, tau a, -k a) (Z = Y + (a, 0, 0)), through degree 3: a control only (Lean's `jacKey` uses
    xlY itself, whose coefficients through degree 3 are those of Xl(Z))."""
    return (thO(3, addO(xl[0], DL(I, a))), thO(3, addO(xl[1], mulO(4, I.tau, a))),
            thO(3, subO(xl[2], mulO(4, I.k, a))))


def thO(m, t):
    return None if t is None else (t[0], {k: p for k, p in t[1].items() if k[0] + k[1] <= m})


def jacKey(I, mL, zl, i):
    """[u^i v^(3-i)] jac(Z) from the literal minors and `zl` (Lean: `zl = xlY`)."""
    s = addO(addO(coeffO(i, 3 - i, mulO(3, mL[0], zl[0])), coeffO(i, 3 - i, mulO(3, mL[1], zl[1]))),
             coeffO(i, 3 - i, mulO(3, mL[2], zl[2])))
    return subO(s, coeffO(i, 3 - i, I.density))


def scaleO(m, t):
    """`scaleO m t`: the same entries with the scale times m (represents 1/m times the polynomial)."""
    return None if t is None else (t[0] * m, t[1])


def bKey(I, mL, zl, i):
    """`bKey i`: [u^i v^(4-i)] b4 = k [u^i v^(3-i)] jac(Z) / (4 - i)."""
    return m205.mulR(B, I.k, scaleO(4 - i, jacKey(I, mL, zl, i)))


def wFK(I, Ft, c):
    """`wFK c`: W(F)_c modulo u^2 = Xl of F modulo u^2 (`XlL`) + speed R of F modulo u^3 (Ft from a4L, b4L)."""
    return addO(XlL(4, I, q4.ufT(1, Ft))[c], mulO(4, I.speed, RO(q4.ufO(2, Ft[c]))))

# ---------------------------------------------------------------- literals


def reduced(t):
    return divO(redO(t))


def same(t1, t2):
    """`eqvO t1 t2` of the mirror: every key agrees up to the scales, modulo the guards."""
    if t1 is None or t2 is None:
        return False
    (N1, T1), (N2, T2) = t1, t2
    for k in set(T1) | set(T2):
        if pred(padd(pscale(T1.get(k, {}), N2), pscale(T2.get(k, {}), -N1))):
            return False
    return N1 != 0


def key1(t, i, j):
    return coeffO(i, j, t)


def keys_u(a, n):
    return [(i, j) for i in range(a + 1) for j in range(n + 1 - i)]


def build():
    st = q4.stages4(mul=m205.mulR, full=False)
    I, X3, TT = st["I"], st["X3"], st["TT"]
    Y = (X3[0], X3[1], subO(X3[2], TT))
    A, Bt, F = st["A"], st["B"], st["F"]
    a4L, b4L = reduced(A), reduced(Bt)
    xl_full = XlL(4, I, Y)
    xlY = tuple(reduced(q4.ufO(3, xl_full[c])) for c in range(3))
    pa = {(c, i): reduced(paExpr(I, xlY, Y, c, i)) for c in range(3) for i in range(4)}
    Zt = (addO(X3[0], a4L), X3[1], subO(X3[2], TT))
    mL = tuple(reduced(q4.ufO(2, minorExpr(Zt, c))) for c in range(3))
    zl = xlY
    wv = q4.pvW(I, F)
    Ft = (addO(X3[0], a4L), subO(X3[1], b4L), subO(X3[2], TT))
    return dict(st=st, I=I, Y=Y, Zt=Zt, a4L=a4L, b4L=b4L, xl_full=xl_full, xlY=xlY, pa=pa, mL=mL, zl=zl,
                zlZ=XlZ(I, xlY, a4L), wvN=reduced(wv[0]), wvL=reduced(wv[1]), F=F, Ft=Ft)


def check(r):
    """Every keyed check of the Lean route, in the mirror (the quartic tables for a4, b4, wvN, wvL)."""
    I, Y, xlY, pa, mL, zl = r["I"], r["Y"], r["xlY"], r["pa"], r["mL"], r["zl"]
    a4L, b4L = r["a4L"], r["b4L"]
    ok = True
    xl_full = r["xl_full"]
    for c in range(3):
        for (i, j) in keys_u(3, 4):
            ok &= same(key1(xl_full[c], i, j), key1(xlY[c], i, j))
    print("xlY: every key (u <= 3, degree <= 4) of the three components agrees with XlL(Y):", ok, flush=True)
    good = all(same(paExpr(I, xlY, Y, c, i), pa[(c, i)]) for c in range(3) for i in range(4))
    print("a pieces (W(Y)_c Xl(Y)_c at (i, 4 - i), i <= 3):", good, flush=True)
    ok &= good
    good = all(same(aKey(I, pa, i), key1(a4L, i, 4 - i)) for i in range(4))
    print("a4 at (i, 4 - i), i <= 3, from the pieces:", good, flush=True)
    ok &= good
    good = all(not a4L[1].get((i, j)) for (i, j) in keys_u(3, 5) if i + j != 4)
    print("a4L has no entry at the other keys (u <= 3, degree <= 5):", good, flush=True)
    ok &= good
    Zt = r["Zt"]
    good = all(same(key1(minorExpr(Zt, c), i, j), key1(mL[c], i, j)) for c in range(3) for (i, j) in keys_u(2, 3))
    print("minors (u <= 2, degree <= 3):", good, flush=True)
    ok &= good
    good = all(same(bKey(I, mL, zl, i), key1(b4L, i, 4 - i)) for i in range(3))
    print("b4 at (i, 4 - i), i <= 2, from the minors:", good, flush=True)
    ok &= good
    good = all(not b4L[1].get((i, j)) for (i, j) in keys_u(2, 5) if i + j != 4)
    print("b4L has no entry at the other keys (u <= 2, degree <= 5):", good, flush=True)
    ok &= good
    good = all(same(key1(r["zlZ"][c], i, j), key1(xlY[c], i, j)) for c in range(3) for (i, j) in keys_u(3, 3))
    print("control: Xl(Z) = xlY + (D a, tau a, -k a) agrees with xlY through degree 3:", good, flush=True)
    ok &= good
    Ft = r["Ft"]
    good = tuple(all(same(key1(wFK(I, Ft, c), i, j), key1(w, i, j)) for (i, j) in keys_u(1, 4))
                 for c, w in ((0, r["wvN"]), (1, r["wvL"])))
    print("W(F) modulo u^2, components N, L (keys u <= 1, degree <= 4) against the quartic tables wvN, wvL:", good, flush=True)
    ok &= all(good)
    good = all(not w[1].get((i, j)) for w in (r["wvN"], r["wvL"]) for (i, j) in w[1] if i > 1 or i + j > 4)
    print("wvN, wvL have no entry outside u <= 1, degree <= 4:", good, flush=True)
    ok &= good
    # negative controls: a corrupted literal fails the check that reads it
    bad = dict(xlY=None, pa=None, mL=None)
    t = xlY[2]
    k0 = (2, 2)
    tc = (t[0], dict(t[1]))
    p = dict(tc[1][k0])
    m0 = next(iter(p))
    p[m0] += 1
    tc[1][k0] = p
    bad["xlY"] = not same(key1(xl_full[2], *k0), key1(tc, *k0))
    pc = dict(pa)
    t = pa[(0, 3)]
    p = dict(t[1][(0, 0)])
    m0 = next(iter(p))
    p[m0] *= 2
    pc[(0, 3)] = (t[0], {(0, 0): p})
    bad["pa"] = not same(aKey(I, pc, 3), key1(a4L, 3, 1))
    t = mL[2]
    p = dict(t[1][(2, 1)])
    m0 = next(iter(p))
    p[m0] -= 1
    mc = list(mL)
    mc[2] = (t[0], dict(t[1]))
    mc[2][1][(2, 1)] = p
    bad["mL"] = not same(key1(minorExpr(Zt, 2), 2, 1), key1(mc[2], 2, 1))
    bad["a scale"] = not same(aKey(I, pa, 2), key1((a4L[0] + 1, a4L[1]), 2, 2))
    bad["b scale"] = not same(bKey(I, mL, zl, 1), key1((b4L[0] + 1, b4L[1]), 1, 3))
    print("negative controls (a corrupted literal or scale is rejected):", bad, flush=True)
    ok &= all(bad.values())
    return ok

# ---------------------------------------------------------------- cost model


def prod_count(a, b, keep):
    n = 0
    for (i1, j1), p1 in a[1].items():
        for (i2, j2), p2 in b[1].items():
            if keep(i1 + i2, j1 + j2):
                n += len(p1) * len(p2)
    return n


def cost(r):
    I, Y, xlY, mL, zl, Zt = r["I"], r["Y"], r["xlY"], r["mL"], r["zl"], r["Zt"]
    rt = sum(len(Fj) for _, Fj in I.rs)
    print("XlL(Y) per key: derivative work (|entry| x rate terms) and literal terms:")
    for c, nm in enumerate("NLT"):
        row = {(i, j): (len(Y[c][1].get((i, j), {})) * rt, len(xlY[c][1].get((i, j), {}))) for (i, j) in keys_u(3, 4)}
        print(f"  {nm}:", {k: v for k, v in row.items() if v != (0, 0)})
    print("a pieces: products [c][i] and literal terms:")
    for c, nm in enumerate("NLT"):
        w = wYK(I, xlY, Y, c)
        print(f"  {nm}:", [(prod_count(w, xlY[c], lambda a, b, ii=i: (a, b) == (ii, 4 - ii)),
                           size(r["pa"][(c, i)])) for i in range(4)])
    zu, zv = q4.XuO(Zt), q4.XvO(Zt)
    print("minors: products per key (u <= 2, degree <= 3) and literal terms:")
    for c in range(3):
        p, q = MINORS[c]
        row = {(i, j): (prod_count(zu[p], zv[q], lambda a, b, k=(i, j): (a, b) == k) +
                        prod_count(zu[q], zv[p], lambda a, b, k=(i, j): (a, b) == k),
                        len(mL[c][1].get((i, j), {}))) for (i, j) in keys_u(2, 3)}
        print(f"  c={c}:", row)
    Ft = r["Ft"]
    print("W(F) modulo u^2 per key: derivative work of F modulo u^2 (|entry| x rate terms):")
    for c, nm in ((0, "N"), (1, "L")):
        print(f"  {nm}:", {(i, j): len(Ft[c][1].get((i, j), {})) * rt for (i, j) in keys_u(1, 4)})
    print("b keys: det products per key i <= 2:",
          [sum(prod_count(mL[c], zl[c], lambda a, b, k=(i, 3 - i): (a, b) == k) for c in range(3)) for i in range(3)])
    print("sizes: xlY", [size(t) for t in xlY], " mL", [size(t) for t in mL], " pieces",
          sum(size(t) for t in r["pa"].values()))

# ---------------------------------------------------------------- emission


def emit_file(fname, doc, tabs):
    me = Path(__file__).resolve()
    srcs = [me, HERE / "pressure_quartic_tables.py", HERE / "pressure_input_tables.py"]
    sha = "\n".join(f"{p.relative_to(ROOT)} {hashlib.sha256(p.read_bytes()).hexdigest()}" for p in srcs)
    out = ["module\n", "public import QS.Lib.CertPoly\n",
           "/-! " + doc + "\n"
           "Each table has denominator `_N` and numerators `_T`. The entry at `(i, j)` represents\n"
           "the coefficient of `u^i v^j` after division by `_N`. The numerators are polynomials\n"
           "in the 44 variables of `QS/Lib/PressureQuarticVars.lean`.\n"
           "Lean checks these tables coefficient by coefficient. `QS/Lib/PressureQuarticKeyChecks.lean`\n"
           "combines the results for C43.\n"
           "Generated by `gen/pressure_quartic_keys.py --emit`. -/\n",
           "@[expose] public section\n", "namespace QS.PressureQuartic.KeyData\n", "noncomputable section\n",
           "open QS.Cert\n"]
    for name, tab in tabs:
        emit_tab(name, tab, out)
    out += ["end\n", "end QS.PressureQuartic.KeyData\n"]
    path = LP / f"QS/Data/{fname}.lean"
    path.write_text("\n".join(out))
    data = path.read_bytes()
    print("wrote", path.relative_to(ROOT), len(data), "bytes sha256", hashlib.sha256(data).hexdigest())


def emit(r):
    xlY, pa, mL = r["xlY"], r["pa"], r["mL"]
    emit_file("PressureQuarticKeyDataX", "The three components of `Xl d Y` modulo `u^4`\n"
              "for `Y = (X3.N, X3.L, X3.T - tt4)`.", [(f"xlY{nm}", xlY[c]) for c, nm in enumerate("NLT")])
    emit_file("PressureQuarticKeyDataP", "Terms `pa{c}{i} = [u^i v^(4-i)] W(Y)_c Xl(Y)_c` of the\n"
              "longitudinal dot product (c = 0, 1, 2 for N, L, T and i <= 3).",
              [(f"pa{c}{i}", pa[c, i]) for c in range(3) for i in range(4)])
    emit_file("PressureQuarticKeyDataM", "Literal minors `m_c` of `(Zu, Zv)` modulo `u^3` through degree 3\n"
              "(c = 0: L T - T L, 1: T N - N T, 2: N L - L N).", [(f"mn{c}", mL[c]) for c in range(3)])


if __name__ == "__main__":
    r = build()
    good = True
    if "--check" in sys.argv:
        good = check(r)
        print("CHECK", "PASS" if good else "FAIL", flush=True)
    if "--cost" in sys.argv:
        cost(r)
    if "--emit" in sys.argv:
        if not check(r):
            raise SystemExit(1)
        emit(r)
    if not good:
        raise SystemExit(1)
