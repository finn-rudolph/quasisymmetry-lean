module

public import QS.Lib.IndependentClockExclusionFibreSlots
import Mathlib.Tactic.Ring

/-! The first residues of all four scaled rows, including M and N,
as integer polynomials in the scaled input slots. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre

open ActiveClock MomentField Edge PressurePlace.Face RowLift Cert

noncomputable section

def face (d : ℤ) (p : CPoly) := p.filter (fun e => decide (deg Edge.base.w e.2 = d))

def allowed (d : ℤ) (p : CPoly) := p.all (fun e => decide (deg Edge.base.w e.2 ≤ d))

theorem caps : allowed 2 jet_Q2_0 = true ∧ allowed 3 jet_C_0 = true ∧
    allowed 2 jet_M_0 = true ∧ allowed 4 jet_N_0 = true := by decide +kernel

variable {u : Site} (f : Fibre u)

theorem scaled_mono (m : ℕ) :
    u.germ (mono f.slot m) = mono u.jets m*u.H^deg Edge.base.w m := by
  have hw (i : ℕ) (hi : 19 ≤ i) : Edge.base.w i = 0 := by
    unfold Vertex.w Weight.curvature Weight.rate Weight.spin Edge.base
    split_ifs <;> omega
  have he (k : ℕ) :
      u.germ (∏ i ∈ Finset.range k, f.slot i ^ digit m i) =
        (∏ i ∈ Finset.range k, u.jets i ^ digit m i)*u.H^degN Edge.base.w m k := by
    induction k with
    | zero => simp [degN]
    | succ i ih =>
      rw [Finset.prod_range_succ,Finset.prod_range_succ,map_mul,map_pow,ih,f.slot_eq,
        degN,zpow_add₀ (H_ne u),zpow_mul,zpow_natCast]
      ring
  rw [mono_eq_prod _ (le_max_left m 19),mono_eq_prod _ (le_max_left m 19),he,
    Weight.deg_large _ hw _ _ (le_max_right m 19)]

def param (u : Site) := u.lift u.H (H_good u).1 (H_good u).2

theorem param_zero (u : Site) : u.red (param u) = 0 := by
  rw [u.red_zero,param,u.lift_val]
  exact .inr (by rw [H_ord];norm_num)

def term (d : ℤ) (e : ℤ × ℕ) : u.Loc :=
  e.1 * mono f.slot e.2 * param u^(d-deg Edge.base.w e.2).toNat

variable {p : CPoly} {d : ℤ}

theorem scaled (h : allowed d p = true) :
    u.germ ((p.map (f.term d)).sum) = eval u.jets p*u.H^d := by
  induction p with
  | nil => simp [eval_nil]
  | cons e p ih =>
    simp only [allowed,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.map_cons,List.sum_cons,map_add,ih h.2,eval_cons,add_mul]
    congr 1
    rw [term,map_mul,map_mul,map_intCast,f.scaled_mono,map_pow,param,u.lift_val,
      ← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h.1),mul_assoc,mul_assoc,
      ← zpow_add₀ (H_ne u),add_sub_cancel,mul_assoc]

theorem reduce (h : allowed d p = true) :
    u.red ((p.map (f.term d)).sum) = eval f.coord (face d p) := by
  induction p with
  | nil => simp [face,eval_nil]
  | cons e p ih =>
    simp only [allowed,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.map_cons,List.sum_cons,map_add,ih h.2,term,map_mul,map_mul,map_intCast,
      map_pow,param_zero,face,face,List.filter_cons]
    rcases h.1.eq_or_lt with he|he
    · rw [he,sub_self,Int.toNat_zero,pow_zero,mul_one,decide_eq_true_eq.mpr rfl,
        ite_eq_left rfl,eval_cons]
      simp only [mono,map_prod,map_pow,coord]
    rw [zero_pow (show (d-deg Edge.base.w e.2).toNat ≠ 0 by omega),mul_zero,zero_add]
    simp only [he.ne,decide_false,ite_false,Bool.false_eq_true]

theorem vanish (h : allowed d p = true) (hv : eval u.jets p = 0) :
    eval f.coord (face d p) = 0 := by
  have hz : (p.map (f.term d)).sum = 0 := u.germ_inj (by rw [f.scaled h,hv,zero_mul,map_zero])
  rw [← f.reduce h,hz,map_zero]

theorem q : eval f.coord (face 2 jet_Q2_0) = 0 := f.vanish caps.1 u.data.four_rows.1.q
theorem curl : eval f.coord (face 3 jet_C_0) = 0 := f.vanish caps.2.1 u.data.four_rows.1.c
theorem m : eval f.coord (face 2 jet_M_0) = 0 := f.vanish caps.2.2.1 u.data.four_rows.1.m
theorem n : eval f.coord (face 4 jet_N_0) = 0 := f.vanish caps.2.2.2 u.data.four_rows.2

end
end QS.ClockExclusion.Site.Fibre
