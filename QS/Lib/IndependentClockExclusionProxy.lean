module

public import QS.Lib.IndependentClockExclusionEdge
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Free jet substitution on an ordinary face. Slot 4 represents a,
slot 5 represents P, slot 6 represents the spin exponent b, slot 12
represents the actual Y. k, inverse powers and profiles are unchanged. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock TaylorField LaurentSeries MomentField

noncomputable section

def environment (u : Site) (a b : ℚ) (i : ℕ) :=
  if i = 4 then (a:Ser) else if i = 5 then u.P else if i = 6 then (b:Ser) else u.jets i

def number (i : ℕ) := if i = 0 then zeroF else Formula.c i

theorem number_val (z : ℕ → Ser) (i : ℕ) : (number i).val z = (i:Ser) := by
  unfold number; split
  · subst i; simp [zeroF,Formula.val]
  simp [Formula.val]

def factor (A B : Formula) : ℕ → Formula
  | 0 => Formula.c 1
  | i+1 => mul (mul (add B (mul (number i) A)) (x 5)) (factor A B i)

def model (A B : Formula) (hot : Bool) (i : ℕ) :=
  let X := if hot then mul A (x 5) else zeroF
  if i = 4 then X else
    if 5 ≤ i ∧ i < 12 then
      mul (factor A A (i-5)) (add (x 5) X)
    else if 12 ≤ i ∧ i < 19 then
      mul (factor A B (i-12)) (x 12)
    else x i

def proxy := model (x 4) (x 6)

theorem factor_val (z : ℕ → Ser) (A B : Formula) (n : ℕ) :
    (factor A B n).val z = Site.Ordinary.product (z 5) (A.val z) (B.val z) n := by
  induction n with
  | zero => simp [factor,Formula.val,Site.Ordinary.product]
  | succ n ih =>
    simp only [factor,Formula.val,Site.Ordinary.product,ih,number_val]

def value (u : Site) (a : ℚ) (hot : Bool) := if hot then (a:Ser)*u.P else 0

variable {u : Site} {a b : ℚ} {hot : Bool}

theorem extra {i : ℕ} (he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 19 ≤ i) :
    u.Lead (u.jets i) (u.jets i) (Weight.cost a b i) := by
  apply Site.Lead.refl
  rcases he with rfl|rfl|h
  · convert (OrdGe.of_eq u.ok) using 1
    · rfl
    norm_num [Weight.cost,Weight.curvature,Weight.spin,Weight.rate]
  · have hi : u.jets 1 = u.k⁻¹ := jet_k_inv u.data.regular u.data.center
    rw [hi]
    right
    rw [u.ho.inv u.kn,u.ok]
    norm_num [Weight.cost,Weight.curvature,Weight.spin,Weight.rate]
  apply (u.bounded (u.extra i h)).mono
  unfold Weight.cost Weight.curvature Weight.spin Weight.rate
  split_ifs <;> first | omega | simp

theorem iter (f : ℝ → ℝ) (s : ℝ) (i : ℕ) :
    Pressure.taylorAt (deriv^[i] f) s = (derivative ℂ)^[i] (Pressure.taylorAt f s) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ActiveClock.taylor_deriv,ih]

theorem proxy_val (h : u.Ordinary a) (hx : u.Lead u.x (value u a hot) a)
    (hy : OrdGe u.o u.Y (-b)) (i : ℕ) :
    u.Lead (u.jets i) ((proxy hot i).val (environment u a b)) (Weight.cost a b i) := by
  by_cases he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 19 ≤ i
  · have he' : proxy hot i = x i := by unfold proxy model; split_ifs <;> first | omega | rfl
    have hi : environment u a b i = u.jets i := by
      unfold environment; split_ifs <;> first | omega | rfl
    rw [he',Formula.val,hi]
    exact extra he
  have ht : (if hot then mul (x 4) (x 5) else zeroF).val (environment u a b) = value u a hot := by
    cases hot <;> simp [zeroF,Formula.val,value,environment]
  by_cases hi : i = 4
  · subst i
    rw [show proxy hot 4 = _ from
      (show proxy hot 4 = (if hot then mul (x 4) (x 5) else zeroF) by simp [proxy,model]),ht]
    rw [show Weight.cost a b 4 = a by norm_num [Weight.cost,Weight.curvature,Weight.rate,Weight.spin]]
    exact hx
  by_cases hi' : i < 12
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
    have hw : Weight.cost a b (5+j) = a+j*a := by
      unfold Weight.cost Weight.curvature Weight.rate Weight.spin
      split_ifs <;> first | omega | (push_cast; ring)
    have hp : u.Lead u.p (u.P+value u a hot) a := by
      have hh := h.speed.add hx
      rwa [show u.P+u.x = u.p by unfold Site.P; ring] at hh
    rw [hw,Site.jets,jet_p _ _ j (by omega),iter]
    simp only [proxy,model,ite_eq_right (show ¬5+j = 4 by omega),
      ite_eq_left (show 5 ≤ 5+j ∧ 5+j < 12 by omega),Nat.add_sub_cancel_left,
      Formula.val,factor_val,ht]
    exact h.jets hp u.pm j
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
  have hw : Weight.cost a b (12+j) = b+j*a := by
    unfold Weight.cost Weight.curvature Weight.rate Weight.spin
    split_ifs <;> first | omega | (push_cast; ring)
  rw [hw,Site.jets,jet_Y _ _ j (by omega),iter]
  simp only [proxy,model,ite_eq_right (show ¬12+j = 4 by omega),
    ite_eq_right (show ¬(5 ≤ 12+j ∧ 12+j < 12) by omega),
    ite_eq_left (show 12 ≤ 12+j ∧ 12+j < 19 by omega),Nat.add_sub_cancel_left,
    Formula.val,factor_val]
  exact h.jets (Site.Lead.refl hy) u.ym j

theorem agree (z : ℕ → Ser) (A B : Formula) (ha : A.val z = z 4) (hb : B.val z = z 6)
    (hot : Bool) (i : ℕ) : (model A B hot i).val z = (proxy hot i).val z := by
  unfold proxy model
  split_ifs <;> simp only [Formula.val,factor_val,ha,hb]

end
end QS.ClockExclusion.Edge
