"""The Laurent form of a reduced-row certificate on the integer codes of QS.Cert.CPoly.

The certificate writer rowlift_cert.py supplied the rows, jets and multipliers.
This module constructs shifts, groups terms by jet and reproduces the steps of
QS.RowLiftAlt.checkLaurent in QS/Lib/RowLiftAltLaurent.lean. These include the
bounds, elimCode, insertion sort, carry checks for every transformed pair and
the zero sum without guard multipliers. Lean verifies the resulting identity
with decide +kernel.
"""


def digit(m, i):
    return m // 256 ** i % 256


def orall(p):
    r = 0
    for _, m in p:
        r |= m
    return r


def nocarry(a, b):
    while a and b:
        if a % 256 + b % 256 >= 256:
            return False
        a //= 256
        b //= 256
    return True


def mul(q, p):
    assert nocarry(orall(q), orall(p))
    acc = {}
    for c1, m1 in q:
        for c2, m2 in p:
            acc[m1 + m2] = acc.get(m1 + m2, 0) + c1 * c2
    return acc


def addto(acc, d):
    for m, c in d.items():
        acc[m] = acc.get(m, 0) + c


def elim_code(ui, uj, S, m):
    """`elimCode`: remove `min (b, S)` factors of variable j (`uj = 256 ^ j`), add the rest as factors of i."""
    b = m // uj % 256
    c = b - max(b - S, 0)  # min (b, S), as Nat.sub b (Nat.sub b S)
    return (m - c * uj) + (S - c) * ui


def elim_p(ui, uj, S, p):
    return [(c, elim_code(ui, uj, S, m)) for c, m in p]


def insert_sort(p):
    """`lauSort`'s insertion from the right with merging; the result and the number of steps."""
    res, steps = [], 0
    for c, m in reversed(p):
        i = 0
        while i < len(res) and res[i][1] < m:
            i += 1
        steps += i + 1
        if i < len(res) and res[i][1] == m:
            s = res[i][0] + c
            if s == 0:
                del res[i]
            else:
                res[i] = (s, m)
        else:
            res.insert(i, (c, m))
    return res, steps


def sum_all_cost(prods, size=None, names=None):
    """Steps of `sumAll` (balanced rounds of `pairUp`, merge cost |xs| + |ys|) on the products in this order.

    A merged list is the sum of a set of products, so its length depends only on that set: `size` (a frozenset
    of indices -> length) memoizes it across orders."""
    if size is None:
        size = {}
    if names is None:
        names = list(range(len(prods)))
    where = dict(zip(names, prods))

    def length(block):
        if block not in size:
            acc = {}
            for i in block:
                addto(acc, where[i])
            size[block] = sum(1 for c in acc.values() if c)
        return size[block]

    ps, cost = [frozenset([i]) for i in names], 0
    while len(ps) > 1:
        nxt = []
        for i in range(0, len(ps) - 1, 2):
            a, b = ps[i], ps[i + 1]
            cost += length(a) + length(b)
            nxt.append(a | b)
        if len(ps) % 2:
            nxt.append(ps[-1])
        ps = nxt
    assert not ps or length(ps[0]) == 0
    return cost


def best_order(prods):
    """Deterministic local search over swaps for the order of the pairs with the cheapest final `sumAll`."""
    size = {}

    def _cost(o):
        # the blocks are sets of indices into `prods`, so the memo `size` is shared by all orders
        return sum_all_cost([prods[k] for k in o], size, o)

    order = list(range(len(prods)))
    cost = _cost(order)
    first = cost
    while True:
        best = None
        for i in range(len(order)):
            for j in range(i + 1, len(order)):
                o = order[:]
                o[i], o[j] = o[j], o[i]
                c = _cost(o)
                if c < cost and (best is None or c < best[0]):
                    best = (c, o)
        if best is None:
            return order, first, cost
        cost, order = best


def laurent(pairs, polys, idx, log=print):
    """The Laurent certificate of `sum_i mult_i * jet_i = 0 mod (k ki - 1, nu ni - 1)`.

    `pairs`: [(multiplier name, jet name)] in the order of the statement; `polys`: name -> sorted term list
    [(coefficient, code)]; `idx`: the digits of k, ki, nu, ni. Returns `(S, T, rows, stats)`, `rows` the pairs of
    `spec` in the chosen order: (jet, [multiplier names], a, b). Asserts that the emulated `checkLaurent` passes."""
    ik, iki, inu, ini = idx["k"], idx["ki"], idx["nu"], idx["ni"]
    groups = {}
    for a, b in pairs:
        groups.setdefault(b, []).append(a)
    deg = {}
    for j, ms in groups.items():
        M = [t for a in ms for t in polys[a]]
        J = polys[j]
        deg[j] = (max(digit(m, iki) for _, m in M), max(digit(m, ini) for _, m in M),
                  max(digit(m, iki) for _, m in J), max(digit(m, ini) for _, m in J))
    S = max(d[0] + d[2] for d in deg.values())
    T = max(d[1] + d[3] for d in deg.values())
    shifts = {j: (S - d[2], T - d[3]) for j, d in deg.items()}
    for j, (a, b) in shifts.items():
        assert a >= deg[j][0] and b >= deg[j][1]
    uk, uki, unu, uni = (256 ** i for i in (ik, iki, inu, ini))

    def lau(a, b, p):
        return elim_p(unu, uni, b, elim_p(uk, uki, a, p))

    def lau_bound(p):
        """`lauBound ik inu S T (orAll p)`."""
        o = orall(p)
        return digit(o, ik) + S < 256 and digit(o, inu) + T < 256

    acc, nprod, nsort, rows, prods = {}, 0, 0, [], []
    for j, ms in groups.items():
        a, b = shifts[j]
        M = [t for m in ms for t in polys[m]]
        J = polys[j]
        assert a <= S and b <= T and lau_bound(M) and lau_bound(J)
        q = lau(a, b, M)
        p, steps = insert_sort(lau(S - a, T - b, J))
        assert all(p[i][1] < p[i + 1][1] for i in range(len(p) - 1))
        prod = {m: c for m, c in mul(q, p).items() if c}
        prods.append(prod)
        addto(acc, prod)
        nprod += len(q) * len(p)
        nsort += steps
        rows.append((j, ms, a, b))
        log(f"  {j}: {len(ms)} multipliers, {len(M)} terms, shifts ({a}, {b}) / ({S - a}, {T - b}); "
            f"jet {len(J)} -> {len(p)} terms, insertion steps {steps}")
    assert all(c == 0 for c in acc.values()), "the Laurent identity fails"
    order, c0, c1 = best_order(prods)
    rows = [rows[i] for i in order]
    stats = dict(pairs=len(groups), product_terms=nprod, insertion_steps=nsort, merge_natural=c0, merge_best=c1)
    log(f"  Laurent: S = {S}, T = {T}, {len(groups)} pairs, {nprod} product terms, {nsort} insertion steps, "
        f"identity holds without guards; final sumAll merge steps {c0} -> {c1}: " + " ".join(r[0] for r in rows))
    return S, T, rows, stats
