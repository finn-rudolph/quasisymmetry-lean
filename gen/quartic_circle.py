"""Generate the final integer identities when curvature and real norm are constant.

From the repository root, run
    python3 gen/quartic_circle.py
This also regenerates quartic_fixed.py's checkpoints. The only pressure
row polynomials used in the proof are the kernel-checked jq2 and jc32.
"""
from fractions import Fraction

from quartic_fixed import b, emit, jet_tables, mon, poly


def divide(p, rules):
    """Successive monomial division without assuming exactness."""
    qs = []
    for key, r in rules:
        q = {}
        supp = b.variables({key: 1})
        while True:
            step = {m-key: Fraction(c, r[key]) for m, c in p.items()
                    if all(b.digit(m, i) >= b.digit(key, i) for i in supp)}
            if not step:
                break
            p = b.padd(p, b.pmul(step, r), -1)
            q = b.padd(q, step)
        qs.append(q)
    assert all(c.denominator == 1 for q in [p]+qs for c in q.values())
    return p, qs


def define(name, p):
    if len(p) <= 180:
        return f'def {name} : CPoly := {poly(p)}\n'
    out, chunks = [], []
    keys = sorted(p)
    for i in range(0, len(keys), 180):
        chunks.append(f'{name}_{i}')
        out.append(define(chunks[-1], {m: p[m] for m in keys[i:i+180]}))
    out.append(f"def {name} : CPoly := List.flatten [{', '.join(chunks)}]\n")
    return '\n'.join(out)


def vanish(out, name, target, qs, sources):
    out.append(define(name, target))
    eqs, pieces, names = [], [], []
    for i, (q, p) in enumerate(zip(qs, sources, strict=True)):
        if not q:
            continue
        mul = f'{name}_m{i}'
        out.append(define(mul, q))
        eqs.append(f'(h{i} : eval v ({p}) = 0)')
        names.append(f'h{i}')
        pieces.append(f'({mul}, {p})')
    tests = ',\n      '.join([f'([(1, 0)], {name})']+pieces)
    args = '\n    '.join(eqs)
    out.append(f'''theorem {name}_check : checkSum
    [{tests}] = true := by
  decide +kernel

theorem {name}_zero {{v : ℕ → ℝ}}
    {args} : eval v {name} = 0 := by
  apply vanishes_of_sum {name}_check
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with {' | '.join(['rfl']*len(names))}
''' + ''.join(f'  · exact {n}\n' for n in names))


def select(p, e):
    return {m-e*mon(4): c for m, c in p.items() if b.digit(m, 4) == e and b.digit(m, 6) == 0}


def circle():
    q2, c32 = jet_tables()
    ds = [{mon(4, 4): 1, mon(6, 6): 1}]
    for _ in range(4):
        ds.append(b.Dpoly(ds[-1]))
    guards = [(mon(0, 1), {mon(0, 1): 1, 0: -1}), (mon(2, 3), {mon(2, 3): 1, 0: -1})]
    rules = [(mon(4, i), d) for i, d in zip([5, 7, 8, 9], ds[1:])][::-1]
    rules += [(mon(6, 6), {**ds[0], mon(10): -1})]+guards
    out = ['''def norm0 : CPoly := [(1, 256 ^ 4 + 256 ^ 4), (1, 256 ^ 6 + 256 ^ 6)]
def circleEq : CPoly := [(1, 256 ^ 4 + 256 ^ 4), (1, 256 ^ 6 + 256 ^ 6), (-1, 256 ^ 10)]
def guardK : CPoly := [(-1, 0), (1, 256 ^ 0 + 256 ^ 1)]
def guardN : CPoly := [(-1, 0), (1, 256 ^ 2 + 256 ^ 3)]

def circleReduced (p : CPoly) : Bool :=
  p.all fun t => decide (digit t.2 6 ≤ 1 ∧ digit t.2 5 = 0 ∧
    digit t.2 7 = 0 ∧ digit t.2 8 = 0 ∧ digit t.2 9 = 0 ∧ digit t.2 11 = 0)
''']
    for i in range(1, 5):
        out.append(define(f'norm{i}', ds[i]))
        out.append(f'''theorem step{i} : checkDeriv 0 0 jetRates norm{i-1} norm{i} = true := by decide +kernel

theorem supp{i} :
    QS.RowLift.suppOk (fixedConstants ++ jetRates.map Prod.fst) 64 (orAll norm{i-1}) = true := by
  decide +kernel
''')
    names = ['norm4', 'norm3', 'norm2', 'norm1', 'circleEq', 'guardK', 'guardN']
    for source in names[:4]+['jq2', 'jc32']:
        out.append(f'''theorem {source}_free : {source}.all (fun t => digit t.2 10 == 0) = true := by
  decide +kernel
''')
    rem = []
    for p, name, source, e in [(q2, 'rq', 'jq2', 1), (c32, 'rc', 'jc32', 8)]:
        r, qs = divide(b.pmul(p, {e*mon(4): 1}), rules)
        rem.append(r)
        vanish(out, name, r, [{e*mon(4): -1}]+qs, [source]+names)
        out.append(f'''theorem {name}_red : circleReduced {name} = true := by decide +kernel
''')
    # Eliminate the three coefficients at T=1, k ki = n ni = 1.
    target = {mon(0, 0): 66, mon(10): 576}
    # The filtered terms retain the T powers. Include T - 1 to justify evaluation.
    qs = [{0: 18}, {mon(0, 0, 3): 8}, {0: -1}]
    sources = ['Project.select rq 4 6 3', 'Project.select rq 4 6 2', 'Project.select rc 4 6 11']
    r = target
    for p, e, q in zip([*rem[:1]*2, rem[1]], [3, 2, 11], qs):
        r = b.padd(r, b.pmul(b.pmul(select(p, e), {e*mon(4): 1}), q))
    out.append('def guardT : CPoly := [(-1, 0), (1, 256 ^ 4)]\n')
    rem0, mult = divide(r, [(mon(4), {mon(4): 1, 0: -1})]+guards)
    assert not rem0
    vanish(out, 'positive', target, qs+[b.pscale(q, -1) for q in mult],
           sources+['guardT', 'guardK', 'guardN'])
    emit('CircleCert', 'JetRows', '\n'.join(out), 'public import QS.Lib.QuarticRigidityCheck')


if __name__ == '__main__':
    circle()
