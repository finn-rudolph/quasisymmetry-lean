module

public import QS.Lib.IndependentClockExclusionLinearFirst

/-! Moving part of M₂ after the first cosine test has fixed zY.
The second sine term remains present in this calculation. -/

@[expose] public section

namespace QS.ClockExclusion.Linear

open ActiveClock Triple Parameter

noncomputable section

def lock (p : Packed) := p.subst 6 (Packed.neg (Packed.v 35))
def secondM := lock (profile M₂.d)
def moving (p : Packed) : Packed := ⟨modeRow p.terms,p.ok⟩

open Form

def motion := sum [
  prod [num (-6),plus (v 26) (times (num 5) (v 9)),v 19,v 3],
  prod [num 24,sum [times (num 2) E,num (-3),times (num (-40)) J],v 20,v 3],
  prod [num 48,v 22,v 3]]

theorem check_motion : identity (moving secondM) motion = true := by decide +kernel

end
end QS.ClockExclusion.Linear
