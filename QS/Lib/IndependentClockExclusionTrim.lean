module

public import QS.Lib.IndependentClockExclusionGrowingFace
public import QS.Lib.IndependentClockExclusionLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! Removing the unique excessive weight of M. Its exact coefficient
is -9 Π/n, which is in the field of order-zero constants. The entire
group is a multiple of x³ k² even before taking leading terms. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert MomentField

noncomputable section

def splitBy (t : ℕ → Bool) (p : CPoly) := p.filter (fun e => t e.2)
def rest (t : ℕ → Bool) (p : CPoly) := p.filter (fun e => !(t e.2))

theorem split_eval {R : Type*} [CommRing R] (t : ℕ → Bool) (p : CPoly) (z : ℕ → R) :
    eval z (splitBy t p) + eval z (rest t p) = eval z p := by
  unfold splitBy rest
  induction p with
  | nil => simp [eval_nil]
  | cons e p ih =>
    cases h : t e.2 <;> simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,ite_true,
      Bool.false_eq_true,ite_false,eval_cons] <;> rw [← ih] <;> ring

def excessM (m : ℕ) := decide (4 < deg point.w m)
def tailM := rest excessM jet_M_0
def headM := splitBy excessM jet_M_0

def piFactor := prod [.c (-9),x 3,
  add (mul (sum [mul (.c 10) (x 27),mul (.c (-8)) (x 25),x 37]) (x 26)) (mul (.c 4) (x 29))]

theorem head_m : check Formula.x 39 headM (prod [piFactor,k2,power (x 4) 3]) = true := by
  decide +kernel

theorem tail_m : good base.w point.w 2 4 tailM = true := by decide +kernel
theorem bound_n : good base.w point.w 4 7 jet_N_0 = true := by decide +kernel

variable {u : Site} {a : ℚ}

theorem pi_mem (u : Site) : piFactor.val u.jets ∈ u.F := by
  simp only [piFactor,prod,sum,Formula.val]
  exact mul_mem (intCast_mem _ _) (mul_mem (u.extra 3 (by decide))
    (add_mem (mul_mem (add_mem (mul_mem (intCast_mem _ _) (u.extra 27 (by decide)))
      (add_mem (mul_mem (intCast_mem _ _) (u.extra 25 (by decide))) (u.extra 37 (by decide))))
      (u.extra 26 (by decide))) (mul_mem (intCast_mem _ _) (u.extra 29 (by decide)))))

theorem head_val (u : Site) : eval u.jets headM = piFactor.val u.jets * (u.k^2 * u.x^3) := by
  have he := formula head_m u.jets
  simp only [prod,k2,val_power,Formula.val] at he
  exact he

/-- Non-strict version for a closed cone, also at a=1. -/
theorem closed_bound {p : CPoly} {l r : ℤ} (h : u.Growing a) (ha : a ≤ 1)
    (hk : good base.w point.w l r p = true) :
    OrdGe u.o (eval u.jets p) (-((1-a)*l+a*r)) := by
  have hy := h.speed.spin
  rw [max_eq_left ha] at hy
  have ht := proxy_val h.speed h.tilt hy
  rcases ha.eq_or_lt with rfl|hl
  · have he : Between point point (1/2) (1/2) 1 1 := by
      constructor <;> norm_num [point]
    have hc : good point.w point.w r r p = true := by
      simp only [good,List.all_eq_true,decide_eq_true_eq] at hk ⊢
      exact fun e hm => ⟨(hk e hm).2,(hk e hm).2⟩
    exact (he.face ht hc).bound.mono (by linarith)
  have he : Between base point (1-a) a a 1 :=
    ⟨by linarith,h.speed.positive,by simp [base,point],by simp [base,point],by simp [base,point]⟩
  exact (he.face ht hk).bound

theorem tail_zero (h : u.Growing a) (ha : a ≤ 1) : eval u.jets tailM = 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have he : eval u.jets headM + eval u.jets tailM = 0 :=
    (split_eval excessM jet_M_0 u.jets).trans u.data.four_rows.1.m
  rw [head_val] at he
  have hb := closed_bound h ha tail_m
  have hs : Higher u.o (piFactor.val u.jets * (u.k^2 * u.x^3)) (-(2+3*a)) := by
    rw [eq_neg_of_add_eq_zero_left he]
    exact (Higher.of_ge hb (by push_cast; linarith [h.speed.positive])).neg u.ho
  have hl := ((Site.Lead.refl (u := u) (a := 1) (.of_eq u.ok)).pow 2).mul (h.tilt.pow 3)
  have hh := hs.sub u.ho (((hl.scalar (pi_mem u)).small).mono (by push_cast; linarith))
  rw [sub_sub_cancel] at hh
  have hp := pow_ne_zero 3 (mul_ne_zero (show (a:Ser) ≠ 0 by exact_mod_cast h.speed.positive.ne')
    h.speed.ne)
  have hk := pow_ne_zero 2 u.kn
  have hc := shift u.ho (mul_ne_zero hk hp) hh
  have hz := u.trivial (pi_mem u) (hc.mono (by
    rw [u.ho.mul _ _ hk hp,u.ho.pow u.kn,u.ok,
      u.ho.pow (mul_ne_zero (show (a:Ser) ≠ 0 by exact_mod_cast h.speed.positive.ne') h.speed.ne),
      u.ho.mul _ _ (show (a:Ser) ≠ 0 by exact_mod_cast h.speed.positive.ne') h.speed.ne,
      u.unit (u.rational a) (by exact_mod_cast h.speed.positive.ne'),h.speed.order]
    push_cast
    linarith))
  rwa [hz,zero_mul,zero_add] at he

end
end QS.ClockExclusion.Edge
