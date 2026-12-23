module

public import QS.Lib.ClockEndBalanceCoupledCode
public import QS.Lib.ClockEndBalanceStationaryEnd
public import QS.Lib.ClockEndBalanceMiddleSingular
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! The expression for the bounded remainders of the two large
rows is the same even when the limiting spin ratio is zero. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Coupled

open ActiveClock Slice.Lift Envelope Cap.Boundary Cert RowLift

noncomputable section

def core (r s g : ℂ) :=
  4560*r^3*g-192*r^3+672*r^2*s*g^2-9792*r^2*s*g+480*r^2*s-
    960*r*g^2+6864*r*g-384*r+288*s*g^2-1632*s*g+96*s

def value (r s t a b : ℂ) := core r s (t^2) + (12*t^2+36)*a - 160*b*t

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b : ℂ}

structure Data (w : EndPlace u) (s : ℚ) (t a b : ℂ) : Prop where
  sign : Signed w s
  spin : AtValue w (u.Y/u.k) t
  pair : Pair w u.k a b
  neg : s = -1 → a = 0 ∧ b = 0

namespace Data

variable (h : Data w s t a b)
include h

theorem fit : (rapid w s t a b).Fits w := fast_point h.sign h.spin h.pair

theorem rule (j : Packed.Rule) (hj : j ∈ rules) : j.Holds (rapid w s t a b).env := by
  let z := rapid w s t a b
  have hs : (s:ℂ)*a = a ∧ (s:ℂ)*b = b := by
    rcases h.sign.sign with e|e
    · simp [e]
    · simp [(h.neg e).1,(h.neg e).2]
  by_cases he : j ∈ reduce u₁
  · exact Point.reduced h.fit (Point.fast_rows h.fit rfl).1 _ he
  have hv : j = Stationary.positiveA ∨ j = Stationary.positiveB ∨
      j = Stationary.halfA ∨ j = matchB := by
    simpa [rules,he,or_assoc] using hj
  rcases hv with rfl|rfl|rfl|rfl
  · change Packed.Gives z.env (asPacked Cap.Boundary.A) (((1:ℤ):ℂ)*((s:ℂ)*(a*1)))
    rw [Int.cast_one,one_mul,mul_one,hs.1]
    exact embed z.env _
  · change Packed.Gives z.env (asPacked Cap.Boundary.B) (((1:ℤ):ℂ)*((s:ℂ)*(b*1)))
    rw [Int.cast_one,one_mul,mul_one,hs.2]
    exact embed z.env _
  · change Packed.Gives z.env (asPacked Cap.Boundary.A) (((2:ℤ):ℂ)*((w.index u.k:ℂ)*(a*1)))
    have hh : 2*(w.index u.k:ℂ)*a = a := by
      by_cases ha : a = 0
      · rw [ha,mul_zero]
      rw [show 2*(w.index u.k:ℂ) = 1 by exact_mod_cast h.pair.ma ha,one_mul]
    rw [Int.cast_ofNat,mul_one,← mul_assoc,hh]
    exact embed z.env _
  · change Packed.Gives z.env (asPacked (.times (.num 2) Cap.Boundary.B))
      (((3:ℤ):ℂ)*((w.index u.k:ℂ)*(b*1)))
    have hh : 3*(w.index u.k:ℂ)*b = 2*b := by
      by_cases hb : b = 0
      · rw [hb,mul_zero,mul_zero]
      rw [show 3*(w.index u.k:ℂ) = 2 by exact_mod_cast (show 3*w.index u.k = 2 by linarith [h.pair.mb hb])]
    rw [Int.cast_ofNat,mul_one,← mul_assoc,hh,← Int.cast_ofNat (R := ℂ) (n := 2)]
    exact embed z.env _

theorem remainderM : AtValue w (eval (jetVars u.d u.s) Middle.tail/u.K)
    (tailM.val (rapid w s t a b).env) := by
  have hs := Point.fast h.fit rfl
  have he := hs.row h.sign.hk M_bound
  rw [Point.masked_value _ _ M_no,show (2:ℤ) = ((2:ℕ):ℤ) from rfl,Cap.scaled_nat] at he
  exact he

theorem remainderN (hc : test = true) : AtValue w (eval (jetVars u.d u.s) tail/u.k^4)
    (tailN.val (rapid w s t a b).env) := by
  have hs := Point.fast h.fit rfl
  obtain ⟨hc,_⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
  have he := hs.row h.sign.hk hb
  rw [Point.masked_value _ _ ha,show (4:ℤ) = ((4:ℕ):ℤ) from rfl,Cap.scaled_nat] at he
  exact he

theorem combined (hc : test = true) :
    let z := rapid w s t a b
    tailN.val z.env - 12*Complex.I*u.n*s*tailM.val z.env =
      Complex.I*u.n^3*value (w.index u.k) s t a b := by
  let z := rapid w s t a b
  have hh := ((Packed.num z.env 864).mul (embed z.env combine)).rewriteAll h.rule
  have he := hh.checked (embed z.env goal) (Bool.and_eq_true_iff.mp hc).2
  have hv : drift.val z.env = value (w.index u.k) s t a b := by
    simp only [drift,Form.prod,Form.sum,Form.sq,Form.cube,Form.val,z.r_val,z.s_val,
      z.t_val,z.a_val,z.b_val,show z.r = w.index u.k from rfl,show z.s = s from rfl,
      show z.a = a from rfl,show z.b = b from rfl,show z.t = t from rfl,value,core]
    push_cast
    ring
  simp only [goal,combine,Form.prod,Form.cube,Form.sq,Form.val,hv,z.j_val,z.n_val,z.s_val] at he
  push_cast at he
  change tailN.val z.env - 12*Complex.I*z.u.n*z.s*tailM.val z.env =
    Complex.I*z.u.n^3*value (w.index u.k) s t a b
  linear_combination he/864

end Data

end

end QS.ClockCurve.Curve.Rates.Coupled
