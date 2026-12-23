module

public import QS.Lib.IndependentClockExclusionFull
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The other speeds need only Q,C,M. Apply further multiples of Q
to M' to kill the shifted pressure coefficient r. At 2/3 use 9r/32
and 3r/8 for pairs one and two. At 7/16 use 81r/200 and 243r/472.
At half speed use 3r/8. At zero spin Q and M see no spin variation
at any log degree. Insert the auxiliary equation y=0 for a dummy
column, omitting the C equation. -/

@[expose] public section

namespace QS.ClockExclusion.Corner

noncomputable section

variable {K : Type*} [Field K]

def zeroFirst (half : Bool) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : CharZero L),
  if half then
    Col.Response (K := L) ⟨-2,0,4,0⟩ ⟨0,1,0,0⟩ ⟨1,0,-5,0⟩
  else
    Col.Response (K := L) ⟨-4/3,0,1,0⟩ ⟨0,1,0,0⟩ ⟨2/3,0,-2,0⟩

def thirdsFirst (T : K) : Prop :=
  Col.Response ⟨16/3,27*T/2,-359,0⟩
    ⟨32*T/9,-70/9,-2066*T/9,0⟩ ⟨8/9,25*T/12,-213/4,0⟩

def thirdsSecond (T : K) : Prop :=
  Col.Response ⟨6,57*T/4,-387,0⟩
    ⟨20*T/3,-44/3,-2528*T/6,0⟩ ⟨0,-1/2,-12*T,0⟩

def lastFirst (T : K) : Prop :=
  Col.Response ⟨-75/32,-129*T/32,4419/2048,0⟩
    ⟨25*T/6,61/256,2615*T/256,0⟩ ⟨25/24,137*T/64,-201053/51200,0⟩

def lastSecond (T : K) : Prop :=
  Col.Response ⟨-177/64,-651*T/128,6273/4096,0⟩
    ⟨1003*T/96,803/2048,20281*T/2048,0⟩ ⟨0,-1/2,-12*T,0⟩

theorem zeroFirst.absurd {b : Bool} (h : zeroFirst b) : False := by
  obtain ⟨L,_,_,h⟩ := h
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h <;>
    have hm := Col.Response.qcm h <;> norm_num [Col.det] at hm

variable [CharZero K] {T : K}

omit [CharZero K] in
private theorem nz {x : K} (hx : T^2 = x) (hn : x ≠ 0) : T ≠ 0 := by
  intro he
  apply hn
  rw [← hx,he,zero_pow (by decide)]

theorem thirdsFirst.absurd (h : thirdsFirst T) (hg : T^2 = -1) : False := by
  have he := Col.Response.qcm h
  apply (show (308/9:K) ≠ 0 by norm_num)
  convert he using 1
  simp only [Col.det]
  ring_nf
  rw [hg]
  ring

theorem thirdsSecond.absurd (h : thirdsSecond T) (hg : T^2 = -1) : False := by
  have he := Col.Response.qcm h
  apply mul_ne_zero (show (-58:K) ≠ 0 by norm_num) (nz hg (by norm_num))
  convert he using 1
  simp only [Col.det]
  ring_nf
  rw [show T^3 = -T by rw [pow_succ,hg,neg_one_mul]]
  ring

theorem lastFirst.absurd (h : lastFirst T) (hg : T^2 = 1/32) : False := by
  have he := Col.Response.qcm h
  apply (show (3848229/8388608:K) ≠ 0 by norm_num)
  convert he using 1
  simp only [Col.det]
  ring_nf
  rw [hg]
  ring

theorem lastSecond.absurd (h : lastSecond T) (hg : T^2 = 1/32) : False := by
  have he := Col.Response.qcm h
  apply mul_ne_zero (show (-3749745/131072:K) ≠ 0 by norm_num) (nz hg (by norm_num))
  convert he using 1
  simp only [Col.det]
  ring_nf
  rw [show T^3 = T/32 by rw [pow_succ,hg]; ring]
  ring

end
end QS.ClockExclusion.Corner
