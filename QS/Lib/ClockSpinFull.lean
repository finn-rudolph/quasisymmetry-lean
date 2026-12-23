module

public import QS.Lib.ClockSpinFullCheck
public import QS.Lib.ClockSpinSecond
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Full-speed Q and C written in variables independent of the
determination of t. The constant parts are real and common. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {w : EndPlace u} {L r t' l' T' M' : ℂ}

def full (u : Curve) (L t' l' T' M' : ℂ) : Params u :=
  ⟨Complex.I,t',1,2,2-L,2-L,l',T',M'⟩

def H₀ (u : Curve) := 2*(u.d.profiles.b 2 0:ℂ) + u.d.profiles.pp

def q₀ (u : Curve) (L : ℂ) := qConst.val (full u L 0 0 0 0).env
def c₀ (u : Curve) (L : ℂ) := cConst.val (full u L 0 0 0 0).env

def FQ (u : Curve) (L l' T' M' : ℂ) :=
  (H₀ u-6*u.g-1)*l'+2*u.g*M'+(4*u.g+1)*T'+q₀ u L

def FC (u : Curve) (L l' T' M' : ℂ) :=
  (6*H₀ u-44*u.g-8)*l'+(24*u.g+2)*M'+(42*u.g+9)*T'+c₀ u L

theorem h_real (u : Curve) : conj (H₀ u) = H₀ u := by
  simp only [H₀,map_add,map_mul,map_ofNat,Complex.conj_ofReal]

theorem q_real (hg : conj u.g = u.g) (hL : conj L = L) :
    conj (q₀ u L) = q₀ u L := by
  let Z := (full u L 0 0 0 0).env
  have hv : V.val Z = 2-L := rfl
  have hw : W.val Z = u.W := rfl
  have hH : H.val Z = H₀ u := by
    change ((2:ℤ):ℂ)*(u.d.profiles.b 2 0:ℂ)+u.d.profiles.pp = _
    rw [Int.cast_ofNat]; rfl
  have hw' : conj u.W = u.W := by rw [Curve.W,map_mul,u.n_conj,Complex.conj_ofReal]
  change conj (qConst.val Z) = _
  change _ = qConst.val Z
  simp only [qConst,Form.sum,Form.prod,Form.sq,neg,Form.val,hv,hw,hH,
    show g.val Z = u.g from rfl,show pp.val Z = (u.d.profiles.pp:ℂ) from rfl,
    map_add,map_mul,map_intCast,map_sub,map_ofNat,hg,hL,hw',h_real,Complex.conj_ofReal]

theorem c_real (hg : conj u.g = u.g) (hL : conj L = L) :
    conj (c₀ u L) = c₀ u L := by
  let Z := (full u L 0 0 0 0).env
  have hv : V.val Z = 2-L := rfl
  have hw : W.val Z = u.W := rfl
  have hH : H.val Z = H₀ u := by
    change ((2:ℤ):ℂ)*(u.d.profiles.b 2 0:ℂ)+u.d.profiles.pp = _
    rw [Int.cast_ofNat]; rfl
  have hw' : conj u.W = u.W := by rw [Curve.W,map_mul,u.n_conj,Complex.conj_ofReal]
  change conj (cConst.val Z) = cConst.val Z
  simp only [cConst,Form.sum,Form.prod,Form.sq,Form.val,hv,hw,hH,
    show g.val Z = u.g from rfl,show A.val Z = (u.d.profiles.b 2 0:ℂ) from rfl,
    show G.val Z = (u.d.profiles.b 1 2:ℂ) from rfl,
    map_add,map_mul,map_intCast,map_sub,map_ofNat,hg,hL,hw',h_real,Complex.conj_ofReal]

theorem full_rows (h : Second w (full u L t' l' T' M')) (ht : t'^2 = u.g) (hn : t' ≠ 0) :
    FQ u L l' T' M' = 0 ∧ FC u L l' T' M' = 0 := by
  let Z := (full u L t' l' T' M').env
  have he := Params.full_rules h.base rfl rfl rfl ht
  have hq := h.checked fullQ he (eqQ u)
  have hc := h.checked fullC he (eqC u)
  have hH : H.val Z = H₀ u := by
    change ((2:ℤ):ℂ)*(u.d.profiles.b 2 0:ℂ)+u.d.profiles.pp = _
    rw [Int.cast_ofNat]; rfl
  change qFull.val Z = 0 at hq
  change cFull.val Z = 0 at hc
  simp only [qFull,cFull,Form.sum,Form.prod,Form.val,hH,
    show qConst.val Z = q₀ u L from rfl,show cConst.val Z = c₀ u L from rfl,
    show g.val Z = u.g from rfl,show t.val Z = t' from rfl,show l.val Z = l' from rfl,
    show T.val Z = T' from rfl,show M.val Z = M' from rfl] at hq hc
  push_cast at hq hc
  constructor
  · unfold FQ
    linear_combination hq/2
  · apply mul_left_cancel₀ hn
    unfold FC
    linear_combination hc/6

end

end QS.ClockCurve.Curve.SpinJet
