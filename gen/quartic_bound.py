"""Undivided cubic and quartic pressure columns on the constant-k chart.
From the repository root, run
    python3 gen/quartic_bound.py
"""
from quartic_fixed import inp, b, emit, row, mon
from quartic_circle import define
from quartic_pole import cost
from math import gcd,lcm


class Bound:
    def __init__(self):
        self.dep = 'JetRows'

    def emit(self,name,out,extra=''):
        tag = 'Bound'+name
        body = ['-- Long unspecialized jet tables in the checks.\nset_option maxRecDepth 65536\n'] + out
        emit(tag,self.dep,'\n'.join(body),extra)
        self.dep = tag

    def rows(self):
        I = inp(3)
        tm3 = b.terminalO(3,I,b.shapeO(3,I,3),3)
        # Slots 62 and 63 supply the seventh and eighth derivatives.
        I = inp(4)
        b.RS += [(11,{mon(62):1}), (62,{mon(63):1})]
        tm4 = b.terminalO(4,I,b.shapeO(4,I,4),4)

        def multiplier(tm,key,scale,m):
            den,tab = tm
            p = b.pred(b.pmul(tab[key],{m:scale}))
            return den//gcd(den,*p.values())
        m3 = mon(0,0,2,2)
        m4 = mon(2,2,2,2)
        L = lcm(multiplier(tm3,(2,0),24,m3),multiplier(tm4,(3,0),180,m4))
        print('factor',L)
        q3 = row(tm3,(2,0),L*24,m3)
        q4 = row(tm4,(3,0),L*180,m4)
        mix = b.padd(q4,b.pmul(q3,{mon(6,6,6,6):189}))
        top = {m:c for m,c in mix.items() if cost(m,0)>=10 and
            (cost(m,0)>10 or not b.variables({m:1}) & {5,7,8,9,10,11})}
        print('combined',len(q3),len(q4),len(mix),top)
        assert top == {mon(2)+10*mon(6):-414720*L}
        tail = {m:c for m,c in mix.items() if m not in top}
        self.emit('Q3',[define('bq3',q3),f'''theorem bq3_check :
    finalCheck 64 64 bq3 {24*L} (2 * 256 ^ 0 + 2 * 256 ^ 2) 2 0
      (terminalO 3 (jetIns 3) (shapeO 3 (jetIns 3) 3) 3) = true := by
  decide +kernel'''])
        self.emit('Q4',[define('bq4',q4),f'''-- Evaluate all four steps and the terminal pressure from the defining jet.
set_option maxHeartbeats 240000000 in
set_option maxRecDepth 1000000 in
theorem bq4_check :
    finalCheck 64 64 bq4 {180*L} (4 * 256 ^ 2) 3 0
      (terminalO 4 deepIns (advT 4 deepIns 4 bounded) 4) = true := by
  decide +kernel'''], 'public import QS.Proofs.QuarticRigidityDeepInput')
        p7 = {m-mon(62):c for m,c in tail.items() if b.digit(m,62)}
        p8 = {m-mon(63):c for m,c in tail.items() if b.digit(m,63)}
        tail = {m:c for m,c in tail.items() if not b.digit(m,62) and not b.digit(m,63)}
        assert L==1
        self.emit('Sum',[define('brest',tail),define('bp7',p7),define('bp8',p8),f'''theorem brest_weight :
    Pole.Place.small 0 10 brest = true := by decide +kernel

theorem bp7_weight : Pole.Place.limited 0 3 bp7 = true := by decide +kernel
theorem bp8_weight : Pole.Place.limited 0 2 bp8 = true := by decide +kernel
theorem brest_short : shortP brest && shortP bp7 && shortP bp8 && shortP bq3 := by decide +kernel

theorem bsum_check : checkSum [
    ([(1, 0)], [({-414720*L},Pole.topCode)]), ([(1, 0)], brest),
    (atom 62, bp7), (atom 63, bp8),
    ([(-189, 4 * 256 ^ 6)], bq3),
    ([(-1, 0)], bq4)] = true := by decide +kernel'''],
            'public import QS.Lib.QuarticRigidityWeight\npublic import QS.Proofs.QuarticRigidityArc')


if __name__ == '__main__':
    Bound().rows()
