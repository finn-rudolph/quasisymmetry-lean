module

public import QS.Lib.IndependentClockDimensionChecks

/-! The two highest layers of M. Group the first one around the
leading pivot values, and the second around the normal constraint.
All comparisons are checked on the original M polynomial. -/

@[expose] public section

namespace QS.IndependentClock.Pole.Formula

open ActiveClock.Polar Term

noncomputable section

def l := plus s (times (c 2) b)
def tb := times t b

def radial := add [c (-8),times (c 22) a,mul [c (-1),sq a,a],times (c 4) (sq (sq a))]
def quadratic := add [c 8,times (c (-14)) a,times (c 16) (sq a),times (c 2) tb]
def mixed := add [c 14,times (c (-40)) a,times (c 11) (sq a),times (c 4) tb]
def principal := add [radial,times (sq t) quadratic,times tb mixed,
  mul [plus (c (-16)) (times (c 7) a),t,l],times (add [c 4,a,tb]) (sq b),
  mul [c (-5),b,l],sq l]

def coeffL := add [times (c 744) (sq t),c 120,times (c 192) tb,times (c (-72)) (sq a),
  times (c (-240)) a,times (c 24) (sq b)]

def deltaL := plus (v 44) (times (c (-1)) l₀)
def deltaB := plus (v 45) (times (c (-1)) b₀)
def deltaU := plus (v 46) (times (c (-1)) (u₀ l₀))

def factor := times (sq (v 1)) g

def m₀ := times factor (add [times (c 48) principal,mul [c 2,coeffL,deltaL],
  times (c 48) (sq deltaL),mul [c 48,b,deltaB],mul [c 48,a,deltaU]])

def rowX := add [c 20,times (c (-20)) (sq t),times (c (-54)) tb,times (c (-2)) (sq b)]
def rowN := add [mul [c (-88),sq t,b],mul [c (-60),t,sq b],times (c (-424)) t,
  mul [c (-8),sq b,b],times (c (-134)) b]
def rowI := add [mul [c 16,sq t,b],mul [c 8,t,sq b],times (c 64) t,times (c 32) b]

def remA := add [times (add [times (c (-26)) (sq t),times (c 6) tb,times (c (-16)) (sq a),
  times (c (-40)) a,times (c (-16)) (sq b),c 36]) x,
  times (add [mul [c (-114),t,a],times (c 634) t,mul [c (-16),a,b],times (c 130) b]) n,
  times (add [mul [c 24,t,a],times (c (-112)) t,times (c (-32)) b]) (v 35)]
def remL := add [times (plus (times (c (-12)) t) (times (c (-4)) b)) x,
  times (c 112) n,times (c (-24)) (v 35)]

def correction := add [times rowX x,times rowN n,times rowI (v 35),times a remA,times l remL]
def coeffSub := add [times (plus (times (c (-1520)) t) (times (c 24) b)) n,
  mul [plus (times (c 384) (v 27)) (times (c 192) (v 37)),v 3,t],
  times (plus (times (c 72) a) (c (-32))) x,mul [c 1344,t,v 35]]
def corrU := plus (times (c 2) l₁) (u₁ l₀)
def m₁ := times factor (add [times (c 12) correction,mul [c (-1),coeffL,l₁],
  mul [c (-24),b,b₁],mul [c (-24),a,corrU],times deltaL coeffSub])

theorem m_top : test 1 M 6 m₀ = true := by decide +kernel

theorem m_next : test 1 M 5 m₁ = true := by decide +kernel

end
end QS.IndependentClock.Pole.Formula
