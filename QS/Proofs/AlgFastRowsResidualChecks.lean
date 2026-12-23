module

public import QS.Proofs.AlgFastRowsChecks

/-! Residual tests at orders 2 and 4. In packed scales, subtract
the indicated multiples of Q to remove the free speed coefficients
and the dependence on the profile relation. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

open ActiveClock Packed

noncomputable section

def iq := times (v 6) (v 35)

def g2 := plus (plus (plus (plus (scale (-832) iq) (scale (-1344) (v 25)))
  (scale 960 (v 27))) (scale (-192) (v 37))) (const (-4))

def g4 := plus (plus (plus (const 96) (scale (-960) iq))
  (scale (-192) (v 27))) (scale (-96) (v 37))

def pressure := minus (minus (v 49) (scale 2 (sq (v 1)))) (sq (v 6))

def factor := minus (plus (v 4) (scale 3 (v 35))) (times (v 3) (v 37))

def n2Test := check ((kill s2 (minus (atRow 2 nr) (times (atRow 2 qr) g2))).subst 39
    (Packed.neg energy)) (scale (4096*2304) pressure)

def n4Square := check (minus (deriv2 s4 4 nr) (times (deriv2 s4 4 qr) g4))
    (scale (4096*18432) (sq (v 49)))

def n4Once := check (minus (deriv1 s5 4 nr) (times (deriv1 s5 4 qr) g4))
    (scale (4096*4608) (times factor (v 53)))

def bCode := times (const (-4096*360*32)) (times (v 0) (v 2))

def verified := check (pick 1 nr) bCode && n2Test && n4Square && n4Once

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ}
  {w : Frame p s F}

theorem first (h : Tests w) (hc : check (pick 1 nr) bCode = true) : w.V.coeff 1 = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have hb : Gives (point w) bCode (((-4096*360*32:ℤ):F) * (point w 0 * point w 2)) :=
    (num _ _).mul ((var _ 0).mul (var _ 2))
  have he := same h.one hb hc
  rw [(vals w).one,one_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)

end

end QS.ParticularAlg.Fast.Rows.Code.Low
