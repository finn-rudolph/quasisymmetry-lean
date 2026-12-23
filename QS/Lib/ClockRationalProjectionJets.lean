module

public import QS.Lib.ClockRationalProjectionBridge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The column table is the actual input of each packed row.
The same recurrence differentiates all columns of p and Y. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection

open ActiveClock Packed Curve

noncomputable section

variable {e : End} {l : Piece} {x : Rat}

theorem Exact.advance_flow (h : Exact e l x) : Exact e (advance l) (flow e.speed x) := by
  obtain ⟨a,b,c,p⟩ := l
  have hp : Gives e.pt p (val e.pt p) := fun _ => rfl
  have hu : Gives e.pt U e.u := fun _ => e.U_eval
  have hd := delta_eval e U
  rw [e.U_eval] at hd
  have G := (var e.pt 1).mul ((hu.mul ((delta_eval e p).add ((num e.pt (-a)).mul hp))).add
    ((num e.pt b).mul (hd.mul hp)))
  intro ho
  have he := G ho
  have hp' : p.ok = true := by
    simp only [advance,prod,times,Packed.plus,Bool.and_eq_true] at ho
    exact ho.1.2.1.1.2.2.1.2
  have heq := h hp'
  rw [factor_formula] at heq
  change flow (Complex.I*e.P.n) x = _ * (Piece.mk a (b-1) (c+1) _).factor e.ctx
  rw [factor_formula,show val e.pt (advance ⟨a,b,c,p⟩).p = _ from he,
    show e.pt 1 = C₀ e.j from rfl,heq,eu_flow e.nj]
  have hy := e.ny
  have hu' := e.nu
  have hn := e.cn
  simp only [Derivation.leibniz,Derivation.leibniz_zpow,eu_const,e.dy,
    smul_eq_mul,zsmul_eq_mul,Int.cast_neg,zpow_sub₀ hy,zpow_sub₀ hu',
    zpow_add₀ hn,zpow_one,mul_zero]
  field_simp
  ring

theorem Exact.it (h : Exact e l x) (m : ℕ) :
    Exact e (advance^[m] l) ((flow e.speed)^[m] x) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact ih.advance_flow

variable (e)

theorem End.p_column : Exact e colP e.J.p := by
  intro _
  unfold colP
  rw [factor_formula,e.p_eq e.nu]
  simp only [val_times _ _ _ (by decide +kernel : (times (Packed.v 1) P₀).ok = true),
    var e.pt 1 rfl, e.P_eval,zpow_neg_one,zpow_one]
  change _ = C₀ e.j * e.p * _
  ring

theorem End.y_column : Exact e colY e.J.Y := by
  intro _
  unfold colY
  rw [factor_formula,e.Y_eq e.nu]
  simp only [e.Z_eval,zpow_neg_one]
  ring

theorem End.columns (i : ℕ) : Exact e (data i) (inputs e.P e.speed e.J i) := by
  unfold data inputs
  split
  · exact e.p_column.it _
  split
  · exact e.y_column.it _
  have hn := e.cn
  have hu := e.nu
  have hy := e.ny
  split <;> rename_i h
  all_goals intro _
  all_goals
    simp (disch := decide +kernel) only [factor_formula,Piece.num,first,second,prod,Packed.sq,
      val_times,val_plus,val_neg,e.V_eval,fun j => var e.pt j rfl,fun j => num e.pt j rfl,
      zpow_neg,zpow_ofNat,e.a_eq,e.c_eq,e.x_eq hu]
  all_goals
    change RatFunc.C e.P.n ≠ 0 at hn
    norm_num [End.pt,point,End.vars,End.J,jets,End.form,hn,hu,hy]
  all_goals field_simp
  all_goals ring

theorem End.bias (k : ℕ) (a b c : ℤ) :
    Fits e.ctx k ⟨a,b,c,const 1⟩ (e.y^a*e.u^b*C₀ e.P.n^c) :=
  Exact.fits (by intro _; rw [factor_formula]; simp [num _ 1 rfl]) k

theorem End.project {k : ℕ} {a b c : ℤ} {s : Cert.CPoly}
    (h : row (inputs e.P e.speed e.J) s = 0)
    (ho : (pull k U (Packed.v 6) data ⟨a,b,c,const 1⟩ s).ok = true)
    {i : ℕ} (hi : i < k) :
    val (base e.vars) (takePower i (pull k U (Packed.v 6) data ⟨a,b,c,const 1⟩ s)) = 0 :=
  (pull_zero (fun j => (e.columns j).fits k) (e.bias k a b c) h).coeff e.tr ho hi

end
end QS.ClockCurve.Rational.Projection
