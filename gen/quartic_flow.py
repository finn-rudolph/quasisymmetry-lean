"""Eliminate higher T derivatives, then U, without divisions on the arc.
From the repository root, run
    python3 gen/quartic_flow.py
This also regenerates the checkpoints from quartic_fixed.py. The pressure
tables determine all the weighted terms.
"""
from quartic_fixed import jet_tables, b, mon, emit
from quartic_circle import define, divide, vanish


def deriv(out, p, q, name):
    dq = b.Dpoly(p)
    out.append(define(name, dq))
    out.append(f'''theorem {name}_step : checkDeriv 0 0 jetRates {q} {name} = true := by decide +kernel

theorem {name}_supp :
    QS.RowLift.suppOk (fixedConstants ++ jetRates.map Prod.fst) 64 (orAll {q}) = true := by
  decide +kernel
''')
    return dq


def face(out, name, p, N, D):
    out.append(f'''theorem {name}_bound : Face.bounded {name} {N} {D} = true := by decide +kernel
''')
    results = []
    for i in range(D+1):
        top = {m: int(c) for m, c in p.items()
               if b.digit(m, 5) == i and 2*b.digit(m, 6)+b.digit(m, 4) == N-3*i}
        (m, c), = top.items()
        assert b.variables(top) <= {4, 5, 6}
        variables = [j for j in (4, 5, 6) for _ in range(b.digit(m, j))]
        expr = f'256 ^ {variables[0]}'
        rewrites = []
        for k in variables[1:]:
            rewrites.append(f'mono_add_unit v ({expr}) {k} (by decide)')
            expr += f' + 256 ^ {k}'
        hs = ', '.join(f'h{j}' for j in sorted(set(variables)))
        out.append(f'''theorem {name}_lead{i} (v : ℕ → ℝ)
    (h4 : v 4 = 1) ({'h5' if i else '_h5'} : v 5 = 1) (h6 : v 6 = 1) :
    Face.Lead (Face.layer {name} v {i}) {N-3*i} ({c}) := by
  have h := Face.lead_layer {name}_bound v {i}
  have he : Face.leading {name} ({N} - 3 * {i}) {i} = [({c}, {expr})] := by
    decide +kernel
  rw [he] at h
  simp only [eval_cons, eval_nil,
    {(',\n    ').join(reversed(rewrites))}, mono_unit, {hs}] at h
  norm_num at h
  exact h
'''.replace('(h4 :', '(_h4 :' if 4 not in variables else '(h4 :'))
        results.append(c)
    return results


def eliminate(out, N, M, aa, bb):
    def summands(seq, fun=False):
        return ' + '.join(f"{'v ' if fun else ''}{c}" + ('' if i==0 else ' * u' if i==1 else f' * u ^ {i}') for i,c in enumerate(seq))
    terms = {
        'a': (N,[('a'+str(i), x) for i,x in enumerate(aa)]),
        'b': (M,[('b'+str(i), x) for i,x in enumerate(bb)])}
    types = []
    preamble = []
    for key in terms:
        W, l = terms[key]
        types.append('    {' + ' '.join(n for n,_ in l) + ' : Bi}')
        for i, (name,c) in enumerate(l):
            preamble.append(f'    (h{name} : Lead {name} {W-3*i} ({c}))')
        preamble.append(f'    (e{key} : ∀ t ∈ J, let v := atPoint (x t) (T t); let u := U t;\n      {summands([n for n,_ in l],True)} = 0)')
    statements=[]
    for p,q,r in ['bac','cad','ade','edf','dfg','gfh']:
        A, a = terms[p]
        B, b = terms[q]
        gamma=len(a)-len(b)
        # b[-1] * a - a[-1] * U^gamma * b
        m = (A-3*(len(a)-1)) + B + 3*gamma
        b0,ba = b[-1]
        a0,aa0 = a[-1]
        vals=[]
        def poly(l): return summands([n for n,_ in l])
        gen = '    {u '+' '.join(n for n,_ in a+b)+' : ℝ}'
        fr = f'    (ep : {poly(a)} = 0)\n    (eq : {poly(b)} = 0)'
        raw=[]
        for i,(name, c) in enumerate(a[:-1]):
            x = r+str(i)
            v = c*ba
            expr = f'{b0} * {name}'
            proof = f'h{b0}.mul h{name}'
            if i>=gamma:
                y, yy = b[i-gamma]
                v -= yy*aa0
                expr += f' - {a0} * {y}'
                proof = f'({proof}).sub (h{a0}.mul h{y})'
            raw.append('('+expr+')')
            vals.append((x,v))
            statements.append(f'  let {x} := {expr}\n  have h{x} : Lead {x} {m-3*i} ({v}) := by\n    have hl := {proof}\n    norm_num at hl\n    exact hl')
        result = summands(raw)
        out.append(f'private theorem eliminate_{r}\n{gen}\n{fr} :\n    {result} = 0 := by\n  linear_combination {b0} * ep - {a0} * '+('u * ' if gamma else '')+'eq\n')
        statements.append(f'  have e{r} : ∀ t ∈ J, let v := atPoint (x t) (T t); let u := U t;\n      {summands([n for n,_ in vals],True)} = 0 := by\n    intro t ht\n    simp only ['+', '.join(n for n,_ in vals)+', map_mul, map_sub]\n'+f'    exact eliminate_{r} (e{p} t ht) (e{q} t ht)')
        terms[r]=m,vals
    assert terms['h'][1][0][1]
    out.append('theorem polynomial_relation {J : Set ℝ} {x T U : ℝ → ℝ}\n'+'\n'.join(types+preamble)+' :\n    ∃ p : Bi, p ≠ 0 ∧ ∀ t ∈ J, atPoint (x t) (T t) p = 0 := by\n'+'\n'.join(statements)+'\n  exact ⟨h0, hh0.ne_zero (by norm_num), eh⟩')


def flow():
    q, c = jet_tables()
    out = []
    dq = deriv(out, q, 'jq2', 'dq')
    ddq = deriv(out, dq, 'dq', 'ddq')
    guards = [(mon(0, 1), {mon(0, 1): 1, 0: -1}), (mon(2, 3), {mon(2, 3): 1, 0: -1})]
    rules = [(mon(4, 9), ddq), (mon(4, 8), dq), (mon(4, 7), q)]+guards
    r, qs = divide(b.pmul(c, {mon(4, 4): 4}), rules)
    vanish(out, 'flowR', r, [{mon(4, 4): -4}]+qs, ['jc32', 'ddq', 'dq', 'jq2', 'guardK', 'guardN'])
    aa = face(out, 'flowR', r, 11, 3)
    dr = deriv(out, r, 'flowR', 'dr')
    s, qs = divide(b.pmul(dr, {mon(4): 2}), rules[2:])
    vanish(out, 'flowS', s, [{mon(4): -2}]+qs, ['dr', 'jq2', 'guardK', 'guardN'])
    bb = face(out, 'flowS', s, 14, 4)
    emit('Flow', 'Circle', '\n'.join(out), 'public import QS.Lib.QuarticRigidityFace')
    out = ['open Face\n']
    eliminate(out, 11, 14, aa, bb)
    emit('Eliminate', 'Flow', '\n'.join(out), 'import Mathlib.Tactic.LinearCombination')


if __name__ == '__main__':
    flow()
