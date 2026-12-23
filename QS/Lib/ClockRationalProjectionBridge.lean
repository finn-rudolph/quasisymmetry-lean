module

public import QS.Lib.ClockRationalProjectionRates
public import QS.Lib.ClockRationalProjectionCode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Interpretation of the packed expressions for the normalized chart.
The constant term g shows the denominator is nonzero at either end. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection

open ActiveClock Packed Curve

noncomputable section

def End.vars (e : End) : ℕ → ℂ
  | 1 => e.j
  | 2 => e.g
  | 3 => e.t
  | 4 => e.S
  | 5 => e.H
  | 6 => e.P.n^4
  | 7 => A₁ e.D e.S e.g
  | 8 => A₁ e.D e.S e.t
  | 9 => A₂ e.D e.g
  | 10 => A₂ e.D e.t
  | 11 => e.P.b20
  | 12 => e.P.b11
  | 13 => e.P.b02
  | 14 => e.P.c30
  | 15 => e.P.c21
  | 16 => e.P.c12
  | 17 => e.P.n*e.P.I₂
  | 18 => e.P.n*e.P.I₄
  | 19 => e.P.pp
  | 20 => e.D
  | i => e.extra i

def End.pt (e : End) := point e.vars e.y

variable (e : End)

theorem val_times {A : Type*} [CommRing A] (x : ℕ → A) (p q : Packed)
    (h : (times p q).ok = true) :
    val x (times p q) = val x p * val x q :=
  Cert.eval_mulP _ _ _ (Bool.and_eq_true_iff.mp h).2

theorem val_neg {A : Type*} [CommRing A] (x : ℕ → A) (p : Packed) :
    val x (neg p) = -val x p := Cert.eval_negP _ _

theorem val_plus {A : Type*} [CommRing A] (x : ℕ → A) (p q : Packed) :
    val x (Packed.plus p q) = val x p + val x q := Cert.eval_addP _ _ _

theorem val_collect {A : Type*} [CommRing A] (x : ℕ → A) (ps : List Packed)
    (h : (collect ps).ok = true) :
    val x (collect ps) = (ps.map (val x)).sum := collect_val h

theorem End.U_eval : val e.pt U = e.u := by
  simp (disch := decide +kernel) only [U,prod,Packed.sq,val_collect,val_times,val_plus,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fun i => var e.pt i rfl,
    fun i => num e.pt i rfl]
  norm_num [End.pt,point,End.vars,End.u]
  ring

theorem End.V_eval : val e.pt V = e.v := by
  simp (disch := decide +kernel) only [V,prod,Packed.sq,val_collect,val_times,val_plus,val_neg,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fun i => var e.pt i rfl,
    fun i => num e.pt i rfl]
  norm_num [End.pt,point,End.vars,End.v]
  ring

theorem End.P_eval : val e.pt P₀ = e.p := by
  simp (disch := decide +kernel) only [P₀,prod,Packed.sq,val_collect,val_times,val_plus,val_neg,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fun i => var e.pt i rfl]
  norm_num [End.pt,point,End.vars,End.p]
  ring

theorem End.Z_eval : val e.pt Z = e.z := by
  simp (disch := decide +kernel) only [Z,prod,Packed.sq,val_collect,val_times,val_plus,val_neg,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fun i => var e.pt i rfl,
    e.U_eval,e.V_eval,e.P_eval]
  simp only [End.pt,point,End.vars,End.z]
  norm_num
  left
  ring

theorem End.nu : e.u ≠ 0 := by
  intro h
  have he : Approx e.vars e.y 1 U 0 :=
    exact_window (fun _ => e.U_eval.trans h)
  have hc := he.coeff e.tr (by decide +kernel) (Nat.zero_lt_succ 0)
  have eq : takePower 0 U = Packed.v 2 := by rfl
  rw [eq,var _ 2 rfl] at hc
  exact e.ng hc

def End.ctx : Context where
  x := e.vars
  y := e.y
  n := C₀ e.P.n
  U := U
  F := Packed.v 6
  ny := e.ny
  nn := e.cn
  nu := fun h => e.nu (e.U_eval.symm.trans h)
  uok := by decide +kernel
  fourth := by rw [← map_pow]; exact var _ _

def Exact (e : End) (l : Piece) (a : Rat) :=
  l.p.ok = true → a = val e.pt l.p * l.factor e.ctx

theorem factor_formula (a b c : ℤ) (p : Packed) :
    (Piece.mk a b c p).factor e.ctx = e.y^a * e.u^b * C₀ e.P.n^c := by
  change e.y^a * val e.pt U ^ b * C₀ e.P.n^c = _
  rw [e.U_eval]

theorem Exact.fits {e : End} {l : Piece} {a : Rat} (h : Exact e l a) (k : ℕ) :
    Fits e.ctx k l a := by
  intro ho
  rw [h ho,mul_div_cancel_right₀ _ (l.factor_ne e.ctx)]
  exact exact_window (fun _ => rfl) ho

theorem delta_eval (p : Packed) :
    Gives e.pt (delta p) (euler e.j (val e.pt p)) := by
  unfold delta
  apply diff_val p (euler e.j)
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    change Gives e.pt (neg (Packed.v 0)) (euler e.j e.y)
    rw [e.dy]
    exact (var e.pt 0).neg
  · intro i hi
    have hn : i ≠ 0 := by
      intro hi'
      subst i
      exact (by decide : 0 ∉ (List.range 20 |>.drop 1)) hi
    simp only [End.pt,point,ite_eq_right hn,eu_const]

end
end QS.ClockCurve.Rational.Projection
