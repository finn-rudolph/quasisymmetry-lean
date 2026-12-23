module

public import QS.Data.TransverseEndBalance
public import QS.Proofs.TransverseEndLarge
public import QS.Proofs.TransverseEndChoose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The spin bounds at infinity, including the exceptional excess-spin exponent c = b+1. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

theorem EndJet.plusInf (d : EndJet z s J b Y) (hk : s.Top z.K 2 1)
    (x : s.Top z.X b X) : s.Top z.p b (X+Y) := by
  simpa only [show z.X+(z.p-z.X) = z.p by ring] using x.add (d.speedInf hk)

theorem EndJet.plusZer (d : EndJet z s J b Y) (hk : s.Top z.K (-2) 1)
    (x : s.Top z.X b X) : s.Top z.p b (X-Y) := by
  simpa only [show z.X+(z.p-z.X) = z.p by ring,sub_eq_add_neg X] using x.add (d.speedZero hk)

theorem EndJet.spinInf (d : EndJet z s J b Y) (h : Correct z) (hk : s.Top z.K 2 1)
    (n : Y ≠ 0) (pb : 0 < b) (x : s.Top z.X b X) :
    ∃ T, s.Top z.T (max b 1) T := by
  obtain ⟨t,r⟩ := d.matched h hk (Or.inl ⟨rfl,by linarith⟩) x
  rcases t.strict_or (max b 1) with f|⟨c,Z,l,u,nz,v⟩
  · exact f
  obtain ⟨bc,pc⟩ := max_lt_iff.mp l
  have p := d.plusInf hk x
  have q := (mul_eq_zero.mp (edge_InfExcessQ pb pc bc u h.Q (d.pair hk x p v))).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ nz))
  exfalso
  rcases r with r|r
  · rw [r] at q
    have eq : Y^2*(c:E)*((b:E)+2*c-2) = 0 := by linear_combination q/2
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n) (Rat.cast_ne_zero.mpr (by linarith)))
      (by exact_mod_cast (show b+2*c-2 ≠ 0 by linarith))) eq
  · rw [r] at q
    have eq : Y^2*((b:E)+4*c)*((c:E)-b-1) = 0 := by linear_combination q
    have ec := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (pow_ne_zero _ n)
      (by exact_mod_cast (show b+4*c ≠ 0 by linarith)))
    have ce : c-b-1 = 0 := by exact_mod_cast ec
    have x' := x.trans (show X = Y*(b:E) by rw [r];ring)
    have p' := p.trans (show X+Y = Y*((b:E)+1) by rw [r];ring)
    have w := edge_ExcessC pb h.C (d.pair hk x' p' (v.change (show c=b+1 by linarith)))
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ nz)) (pow_ne_zero _ n)) (Rat.cast_ne_zero.mpr pb.ne'))
      (by exact_mod_cast (show 18*b+13 ≠ 0 by linarith))) w

theorem EndJet.spinZer (d : EndJet z s J b Y) (h : Correct z) (hk : s.Top z.K (-2) 1)
    (n : Y ≠ 0) (pb : 2 < b) (x : s.Top z.X b ((b:E)*Y)) :
    ∃ T, s.Top z.T b T := by
  obtain ⟨t,_⟩ := d.matched h hk (Or.inr ⟨rfl,pb⟩) x
  rcases t.strict_or b with f|⟨c,Z,l,u,nz,v⟩
  · exact f
  have p := d.plusZer hk x
  have q := (mul_eq_zero.mp (edge_ZerExcessQ pb l u h.Q (d.pair hk x p v))).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ nz))
  have eq : Y^2*((b:E)+4*c)*((c:E)-b+1) = 0 := by linear_combination q
  exfalso
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n)
    (by exact_mod_cast (show b+4*c ≠ 0 by linarith)))
    (by exact_mod_cast (show c-b+1 ≠ 0 by linarith))) eq

theorem EndJet.cancelInf (d : EndJet z s J b Y) (h : Correct z) (hk : s.Top z.K 2 1)
    (n : Y ≠ 0) (pb : 1 < b) (x : s.Top z.X b X) (t : s.Top z.T b T) :
    (X+Y)^2+T^2 = 0 := by
  have w := edge_InfCancelQ pb h.Q (d.pair hk x (d.plusInf hk x) t)
  have r := (d.matched h hk (Or.inl ⟨rfl,by linarith⟩) x).2
  have nb : (b:E) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  rcases r with r|r
  · rw [r] at w ⊢
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (show (8:E) ≠ 0 by norm_num)
      (pow_ne_zero 2 n)) nb) (show (3:E)*b-2 ≠ 0 by exact_mod_cast (show 3*b-2 ≠ 0 by linarith)))
    linear_combination w
  · rw [r] at w ⊢
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (-20:E) ≠ 0 by norm_num)
      (pow_ne_zero 2 n)) nb)
    linear_combination w

theorem EndJet.cancelZer (d : EndJet z s J b Y) (h : Correct z) (hk : s.Top z.K (-2) 1)
    (n : Y ≠ 0) (pb : 2 < b) (x : s.Top z.X b X) (t : s.Top z.T b T) :
    (X-Y)^2+T^2 = 0 := by
  have w := edge_ZerCancelQ pb h.Q (d.pair hk x (d.plusZer hk x) t)
  have r := (d.matched h hk (Or.inr ⟨rfl,pb⟩) x).2
  have nb : (b:E) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  rcases r with r|r
  · rw [r] at w ⊢
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (show (8:E) ≠ 0 by norm_num)
      (pow_ne_zero 2 n)) nb) (show (3:E)*b+2 ≠ 0 by exact_mod_cast (show 3*b+2 ≠ 0 by linarith)))
    linear_combination w
  · rw [r] at w ⊢
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (20:E) ≠ 0 by norm_num)
      (pow_ne_zero 2 n)) nb)
    linear_combination w

end

end QS.RankTransverse.V
