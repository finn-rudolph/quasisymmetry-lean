"""The constant-curvature balances, from the pressure charts only.
From the repository root, run
    python3 gen/quartic_pole.py
"""
from quartic_fixed import b, mon, emit, jet_tables
from quartic_circle import divide, define


def polynomials():
    q,c = jet_tables()
    dq = b.Dpoly(q)
    ddq = b.Dpoly(dq)
    guards = [(mon(0,1), {mon(0,1):1,0:-1}), (mon(2,3), {mon(2,3):1,0:-1})]
    rules = [(mon(4,9), ddq), (mon(4,8),dq), (mon(4,7),q)] + guards
    r,_ = divide(b.pmul(c,{mon(4,4):4}),rules)
    return q,r


def cost(m,z):
    return b.digit(m,4)*z + b.digit(m,5)*(z+1) + b.digit(m,6) + sum(
          b.digit(m,i)*(z+i-5) for i in range(7,12))


def split(out,src,name,P,z,n):
    top = {m:int(c) for m,c in P.items() if cost(m,z)>=n}
    low = {m:int(c) for m,c in P.items() if m not in top}
    print(src,z,n,len(low))
    assert src=='jq2' or max(cost(m,z) for m in top) == n
    terms, sums, rewrites = [],[],{}
    for m,c in sorted(top.items()):
        slots = sorted(b.variables({m:1}))
        keys = [i for i in slots for _ in range(b.digit(m,i))]
        print(c,keys)
        expr = f'256 ^ {keys[0]}'
        for k in keys[1:]:
            step = f'mono_add_unit a ({expr}) {k} (by decide)'
            expr += f' + 256 ^ {k}'
            rewrites[expr] = step
        terms.append(f'({c}, {expr})')
        sums.append(f'({c}) * ' + ' * '.join(f'a {i}' + (f' ^ {j}' if j>1 else '') for i,j in
                                                [(u,b.digit(m,u)) for u in slots]))
    out.append(define(name+'Rest',low))
    flag = 'limited 1 2' if src=='jq2' else f'small {z} {n}'
    out.append(f'''theorem {name}_weight : {flag} {name}Rest = true := by decide +kernel

def {name}Terms : CPoly := [
  {(',\n  ').join(terms)}]

theorem {name}_sum : checkSum [
    ([(1, 0)], {name}Terms), ([(1, 0)], {name}Rest), ([(-1, 0)], {src})] = true := by
  decide +kernel

theorem {name}_vanish {{K : Type*}} [Field K] (a : ℕ → K)
    (he : eval a {src} = 0) :
    {(' +\n    ').join(sums)} =
      -eval a {name}Rest := by
  have h := checkSum_sound a _ {name}_sum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_cons, eval_nil,
    mono_zero, he, {name}Terms,
    {(',\n    ').join(sorted(rewrites.values(),key=len,reverse=True))}, mono_unit] at h
  push_cast at h
  linear_combination h
'''.replace(', \n',',\n'))


if __name__ == '__main__':
    q,r = polynomials()
    out = ['open Pole.Place\n']
    split(out,'jq2','force',q,1,3)
    for z in (1,2):
        n = max(cost(m,z) for m in r)
        split(out,'flowR',f'edge{z}',r,z,n)
    emit('Edges','Algebraic','\n'.join(out),
      'public import QS.Lib.QuarticRigidityWeight\npublic import Mathlib.Tactic.LinearCombination')
