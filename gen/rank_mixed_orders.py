"""Leading terms of the four mixed rows at poles of the mixed arc.

Run python3 gen/rank_mixed_orders.py [--check].
The order tests use the same coefficient iterator as rank_mixed_rows.
No per-summand values or partial sums are stored. Lean checks the bounds,
including strict inequalities, against the entire polynomial each time.
"""
import argparse
import hashlib
from pathlib import Path
import re

from rank_mixed_rows import balanced, lean_terms, reduced

DATA = Path(__file__).resolve().parents[1] / 'QS/Data'
END = '\nend\nend QS.RankMixed.MixedArc\n'


def parse(line):
    """Split the profile coefficient from the ordered state factors."""
    match = re.fullmatch(r'algebraMap ℝ R (\(.*?\))( \* (?:\([xy] \d+\)|w|iw|m|f).*)?', line)
    coeff, tail = match.groups()
    factors = []
    while tail:
        head = re.match(r'^ \* (\([xy] \d+\)|w|iw|m|f)(?: \^ (\d+))?', tail)
        k, power = head.groups()
        factors.append((k.strip('()').replace(' ', ''), int(power or 1)))
        tail = tail[head.end():]
    return coeff, factors


def row_terms():
    return {key: [parse(t) for t in lean_terms(poly)] for key, poly in reduced().items()}


def emit(name, about, body):
    inputs = 'MixedArcWeightedInputs' if name == 'Weights' else 'MixedArcPoleInputs'
    code = f"""module

public import QS.Proofs.{inputs}
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! {about}
Generated from the disk rows by `gen/rank_mixed_orders.py`. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MixedArc

noncomputable section

variable {{K : Type*}} [Field K] [CharZero K] [Algebra ℝ K]

{body.strip()}
{END}"""
    path = opts.out / f'MixedArc{name}.lean'
    blob = code.encode()
    if opts.check:
        if path.read_bytes() != blob:
            raise SystemExit(f'changed: {path}')
    else:
        path.write_bytes(blob)
    print(hashlib.sha256(blob).hexdigest(), path.name)


def add(items):
    return balanced(items, lambda a, b: f'({a}.add\n    {b})')


def mul(proof, base, n):
    if n > 1:
        base = f'({base}.pow {n})'
    return f'({proof}.mul {base})'


def statement(name, result, why, proof, finish):
    return f"""
-- {why}
set_option maxHeartbeats 22000000 in
theorem {name} :
    {result} := by
  have hh := {add(proof)}
  {finish}
"""


def row(key):
    return f'Data.{key} c w iw m f x y'


MAP = 'map_mul, map_pow, map_neg, map_div₀, map_ofNat, map_one'


def curve(fast, rows):
    cls = 'RegularJets' if fast else 'SlowJets'
    extra = '' if fast else ' W R M F Y'
    out = f"""namespace {cls}

variable {{v : Place K}} {{c : Profile}} {{t w iw m f{extra} : K}} {{x y : ℕ → K}}
  (h : {cls} v c t w iw m f{extra} x y)

include h
"""
    if fast:
        weight = dict(w=2, iw=-2, m=0, f=0)
        weight.update({f'x{i}': i+1 for i in range(6)})
        weight.update({f'y{i}': i for i in range(6)})
        checks = [('fd2', 0, ''), ('r31', 3, 'next31 c m f'),
                  ('r43', 7, '-2 * next31 c m f - 160 * algebraMap ℝ K c.e * m')]
    else:
        weight = dict(w=2, iw=-2, m=1, f=3)
        weight.update({f'x{i}': -i-1 for i in range(4)})
        weight.update({f'y{i}': 2-i for i in range(4)})
        checks = [('fd2', 2, '8 * Y^3 * R^2 - 3 * algebraMap ℝ K c.e * M^2 / 2'),
                  ('r31', 5, '''-6*W*algebraMap ℝ K c.e*F + 24*W*algebraMap ℝ K (c.higher 0 4)*M^3 +
      32*algebraMap ℝ K c.e*M*Y^2 + 288*Y^4*R''')]
    for key, top, value in checks:
        second = fast and key != 'fd2'
        proofs = []
        for coeff, factors in rows[key]:
            deg = sum(weight[k]*n for k, n in factors)
            assert deg <= top
            pair = second and deg == top
            pf = f'(h.ht.{"second" if pair else "first"} (v.real {coeff}))'
            for k, n in factors:
                base = 'h.h' + k
                if fast and not pair and (k in ('w', 'iw') or k.startswith('x')):
                    base += '.first'
                pf = mul(pf, base, n)
            target = top - int(second)
            if deg < target:
                pf = f'({pf}.drop {target} (by decide))'
            if second and not pair:
                pf += '.shift'
            proofs.append(pf)
        if fast and key == 'fd2':
            out += statement('fd_bound', f'v.Bound ({row(key)}) 0',
                             'Bound all terms of the prescribed derivative.', proofs,
                             'exact hh.bound.mono (by norm_num)')
        else:
            result = ('v.Second' if second else 'v.First') + f' t {top} ({row(key)}) '
            result += ('0 ' if second else '') + '(' + value + ')'
            unfold = ('next31, ' if second else '') + MAP
            out += statement(key+'_expansion', result, 'Collect the leading coefficients of the complete row.',
                             proofs, f'apply hh.congr <;> simp only [{unfold}] <;> ring')
    return out + f'\nend {cls}\n\n'


def weights(rows):
    out = """namespace WeightedInputs

variable {s : Scale K} {w iw m f : K} {x y : ℕ → K} (c : Profile)
  (h : WeightedInputs s w iw m x y)

include h
"""
    limits = {
        'fd2': (2, 2, '0'),
        'r31': (3, 2, 'iw * p31 x y + h31 iw x y - 6*w*drift c m f'),
        'r42': (5, 5, '''21*w*(y 1+2*x 0*y 0)*drift c m f +
        24*algebraMap ℝ K c.I*w*x 0*(drift c m f + 3*algebraMap ℝ K (c.higher 1 3)*m^2) -
        72*algebraMap ℝ K (c.higher 0 4)*w*m*f'''),
        'r43': (7, 4, 'p43 x y + h43 x y - (5/9)*w*x 4 - w^2*drift c m f*(x 1+2*x 0^2)')
    }

    def weight(k):
        if k[0] in 'xy':
            return int(k[1:])+1, int(k[1:])
        return dict(w=(2, 0), iw=(-2, 0), m=(1, 0), f=(3, 3))[k]

    for key, (N, J, kept) in limits.items():
        if key == 'r42':
            out += '\nvariable (hf : s.Growth 3 3 f)\ninclude hf\n'
        tag = 'false' if key == 'r42' else 'true'
        proofs = []
        for coeff, fac in rows[key]:
            n, j = (sum(weight(k)[i]*e for k, e in fac) for i in (0, 1))
            prof = 'algebraMap ℝ K ' + coeff
            pf = f'(s.real {coeff})'
            for k, e in fac:
                pf = mul(pf, 'hf' if k == 'f' else 'h.h'+k, e)
                var = f'{k[0]} {k[1:]}' if k[0] in 'xy' else k
                prof += f' * ({var})' + (f'^{e}' if e > 1 else '')
            if n > N or j > J or (tag == 'true' and (n, j) == (N, J)):
                pf = f'(s.keep {tag} {N} {J} ({prof}))'
            else:
                pf = f'({pf}.lower {tag} {N} {J} (by decide) (by decide) (by decide))'
            proofs.append(pf)
        finish = 'apply hh.congr\n  simp only [add_zero]' if key == 'fd2' else (
            'apply hh.congr\n  simp only [drift, p31, h31, h43, p43, ' + MAP + ']\n  ring')
        out += statement(key+'_part', f's.Part {tag} {N} {J} ({row(key)}) ({kept})',
                         'Check both weights in every summand, including the strict drop when tagged.',
                         proofs, finish)
    return out + '\nend WeightedInputs\n'


# Absolute degrees and retained terms at three different poles. A term at
# the limiting degree is negligible if one factor has strict order.
CASES = {
    'Narrow': {
        'fd2': (5, '0'),
        'r31': (9, '32*iw*x 0^5 - 6*algebraMap ℝ K c.e*w*f'),
    },
    'Half': {
        'fd2': (0, '-(algebraMap ℝ K c.a₃)/2-3*algebraMap ℝ K c.e*m^2/2'),
        'r31': (2, '''(8/3-8*algebraMap ℝ K c.P+160*iw*y 0^2)*y 0*y 1 +
       (8*x 0+32*algebraMap ℝ K c.e*m)*y 0^2 - 32*iw*x 0*y 0^4 +
       w*(6*algebraMap ℝ K (c.higher 3 1)+(2/3-2*algebraMap ℝ K c.P)*x 0 -
         6*algebraMap ℝ K c.e*f+12*algebraMap ℝ K (c.higher 2 2)*m +
         (14/3-8*algebraMap ℝ K c.P)*algebraMap ℝ K c.e*m +
         18*algebraMap ℝ K (c.higher 1 3)*m^2+24*algebraMap ℝ K (c.higher 0 4)*m^3)'''),
    },
    'Last': {
        'fd2': (1, '8*iw^2*y 0^3'),
        'r31': (2, '''32*algebraMap ℝ K c.e*m*y 0^2 + 160*iw*y 0^3*y 1 -
     32*iw*x 0*y 0^4 - 6*algebraMap ℝ K c.e*w*f'''),
        'r42': (3, '''-(544/3)*algebraMap ℝ K c.e*y 0^3-(758/3)*algebraMap ℝ K c.e*iw*y 0^4-
     (3040/3)*iw*y 0^4*y 2+128*iw*x 1*y 0^5-288*iw*x 0^2*y 0^5+
     42*algebraMap ℝ K c.e*w*f*x 0*y 0'''),
    },
}


def order(case, k):
    """Weight, proof of order, strictness. Use twice the degree at Half."""
    if k[0] in 'xy':
        i = int(k[1:])
        if case == 'Narrow':
            base = f'(h.hj {i-1})' if k[0] == 'x' and i else 'h.hx' if k == 'x0' else f'(h.hy {i})'
            return 2*(i+1), base, k != 'x0'
        if case == 'Half':
            return int(k[0] == 'y'), f'(h.h{k[0]} {i})', False
        return int(k == 'y0'), ('h.hy' if i == 0 else f'(h.hj {i-1})') if k[0] == 'y' else f'(h.hx {i})', k[0] == 'x'
    d = 2 if case == 'Half' else 1
    deg = dict(w=d, iw=-d, m=0, f={'Half': 0, 'Last': 2, 'Narrow': 8}[case])[k]
    return deg, 'h.h'+k, k == 'f' and case == 'Last'


def orders(case, rows):
    cls = case + 'Inputs'
    extra = '' if case == 'Half' else ' f'
    out = f"""namespace {cls}

variable {{v : Place K}} {{w iw m f : K}} {{x y : ℕ → K}}
    (c : Profile) (h : {cls} v w iw m{extra} x y)

include h
"""
    for key, (top, keep) in CASES[case].items():
        arg = '0' if not top else f'(-{top//2 if case == "Half" else top})'
        proofs = []
        for coeff, fac in rows[key]:
            degree = sum(order(case, k)[0]*e for k, e in fac)
            pf = f'(v.real {coeff})'
            used = False
            for k, n in fac:
                _, base, strict = order(case, k)
                if strict:
                    if degree == top and not used:
                        pf = f'({pf}.mulS {base})'
                        used = True
                        n -= 1
                    base += '.bound'
                if n:
                    pf = mul(pf, base, n)
            if degree < top or used:
                proofs.append(f'({pf}.{"mono" if used else "small"} (q := {arg}) (by norm_num))')
        suffix = '_half' if case == 'Half' else '_sum'
        out += statement(key+suffix, f'v.Small ({row(key)} - ({keep})) {arg}',
                         'Compare the complete row with the retained terms at this pole.', proofs,
                         f'convert hh using 1\n  simp only [Data.{key}, {MAP}]\n  ring')
    return out + f'\nend {cls}\n\n'


def rise(rows):
    out = """namespace RiseInputs

variable {s : Rise K} {b d q : ℚ} {w iw m f : K} {x y : ℕ → K}
    (c : Profile) (h : RiseInputs s b d q w iw m x y)

include h
"""
    for key, name, goal, rest in [('fd2', 'rate', '4*b-2+d+s.r', ''),
                                  ('r31', 'spin', '4*b-1+d', ' + 32*iw*x 0*y 0^4 + 6*algebraMap ℝ K c.e*w*f')]:
        proofs = []
        for coeff, fac in rows[key]:
            if any(k == 'f' for k, n in fac) or fac == [('iw', 1), ('x0', 1), ('y0', 4)]:
                continue
            pf = f'(s.real {coeff})'
            for k, n in fac:
                base = f'(hx {k[1:]})' if k.startswith('x') else ('hy' if k == 'y0' else
                       f'(hj {int(k[1:])-1})') if k.startswith('y') else 'h'+k
                pf = mul(pf, base, n)
            proofs.append(f'({pf}.up (p := {goal}) (by (try push_cast); linarith))')
        block = statement(name, f's.O ({goal}) ({row(key)}{rest})',
                          'Compare growth bounds for all derivatives using the hypotheses on b, d and q.',
                          proofs, 'exact hh' if key == 'fd2' else
                          'convert hh using 1\n  simp only [Data.r31, map_mul, map_neg, map_ofNat]\n  ring')
        out += block.replace('  have hh :=', '  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,hw,hiw,hm,hx,hy,hj⟩ := h\n  have hh :=')
    return out + '\nend RiseInputs\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--out', type=Path, default=DATA)
    opts = parser.parse_args()
    rows = row_terms()
    emit('CurveRows', 'First corrections at the regular pole and leading coefficients at the slow pole.',
         curve(True, rows) + curve(False, rows))
    emit('Weights', 'Two weights at the simultaneous pole.', weights(rows))
    emit('Orders', 'Orders in the surface and line comparisons.',
         ''.join(orders(case, rows) for case in CASES) + rise(rows))
