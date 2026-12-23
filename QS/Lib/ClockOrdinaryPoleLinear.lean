module

public import QS.Lib.ClockOrdinaryPoleLinearRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Read the two profile equations at the actual residues. The
first cosine can enter the shift in C₀ only through the product
of its residue with y r. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Linear
open Slice.Lift (asPacked embed)

variable {u : Curve} {v : Place} {r y : ℂ}

def env (u : Curve) (v : Place) (r y : ℂ) (Z : ℕ → ℂ) (i : ℕ) :=
  if i = 47 then u.d₀ else (mid (slope u v) (slope u v) r y).env u Z i

theorem slot_eq (Z : ℕ → ℂ) {i : ℕ} (hi : i < 39) :
    (slot i).val (env u v r y Z) =
      (Code.slot i).val ((mid (slope u v) (slope u v) r y).env u Z) := by
  unfold slot Code.slot
  split_ifs <;> simp only [Form.val,Code.jump_val,Int.cast_one,Code.b,Code.a,Code.P,
    Code.Y,Code.X,env,ite_eq_right (by omega : i ≠ 47)] <;> rfl

variable (h : LinearTilt u v r y) (Z : ℕ → ℂ)
  (hz : ∀ i, 25 ≤ i → Z i = (PressureRowModel.vars u.d i u.s : ℂ))
  (ht : ∀ i, 19 ≤ i → i < 39 → Near v (jetVars u.d u.s i) (Z i))

include h ht in
theorem fits (p q : ℤ) :
    (test p q).Fits v (Chart.frame h) (jetVars u.d u.s) (env u v r y Z) := by
  have g : Chart u v u.P u.k (mid (slope u v) (slope u v) r y) := h
  refine ⟨fun _ => rfl,v.small_inv g.pole,g.fast,g.K,g.R,g.E,?_⟩
  intro i hi
  change Near v _ ((slot i).val (env u v r y Z))
  rw [slot_eq Z hi]
  exact g.slots Z ht i hi

include h hz in
theorem holds : ∀ a ∈ rules, Packed.Rule.Holds a (env u v r y Z) := by
  let z := env u v r y Z
  intro a ha
  have hd : a = replacePP ∨ a = replaceD ∨ a = replaceR := by
    simpa [rules,List.mem_replicate] using ha
  rcases hd with rfl | rfl | rfl
  · change Packed.Gives z (asPacked _) (((1:ℤ):ℂ)*(Z 37*1))
    have he : (Code.d.val ((mid (slope u v) (slope u v) r y).env u Z)) = u.d₀ :=
      Values.d_val Z hz
    unfold Packed.Gives
    intro ho
    rw [embed _ _ ho]
    simp only [Code.d,Form.sum,Form.val] at he ⊢
    change ((2:ℤ):ℂ)+((-4:ℤ)*(Z 25)+((2:ℤ)*Z 27+(-1:ℤ)*u.d₀)) = _
    change ((2:ℤ):ℂ)+((-4:ℤ)*(Z 25)+((2:ℤ)*Z 27+(-1:ℤ)*Z 37)) = u.d₀ at he
    push_cast at he ⊢
    linear_combination he
  · change Packed.Gives z (asPacked _) (((1:ℤ):ℂ)*((slope u v:ℂ)*(u.d₀*1)))
    unfold Packed.Gives
    intro ho
    rw [embed _ _ ho]
    change (Form.sum _).val z = ((1:ℤ):ℂ)*((slope u v:ℂ)*(u.d₀*1))
    simp only [Form.sum,Form.prod,Form.val,Form.sq]
    change ((4:ℤ):ℂ)*(slope u v:ℂ)+((4:ℤ)+((4:ℤ)*(((slope u v:ℂ)+(4:ℤ))*(y*y))+
      (80:ℤ)*(r*r))) = _
    push_cast
    linear_combination -h.q
  · change Packed.Gives z (asPacked Code.R) (((1:ℤ):ℂ)*((slope u v:ℂ)*(r*1)))
    rw [Int.cast_one,one_mul,mul_one,h.relation]
    exact embed z Code.R

def profile (u : Curve) (b r y a : ℂ) :=
  -6*u.B^2*b^2 - 6*u.C₀*b^2 + 12*u.Δ^2*b^2 - 12*u.Δ*y^2*b^2 - 48*u.Δ*y^2*b -
    6*u.Δ*b^2 - 12*u.Δ*b - 2*y^4*b^2 + 28*y^4*b + 96*y^4 + 28*y^2*b^2 +
    84*y^2*b + 66*y^2 + 3*b^2 + 8*b + 6 - 240*u.Δ*r^2 + 1274*y^2*r^2 +
    3*y*a*r*u.n⁻¹ + 3144*r^4 + 476*r^2

def obstruction (b r y : ℂ) :=
  5*y^4*b^3 - 36*y^4*b^2 - 70*y^4*b + 52*y^2*b^3 + 186*y^2*b^2 + 221*y^2*b +
    95*y^2 - b^3 - 6*b^2 - 9*b - 4 + 4843*y^2*r^2 + 20988*r^4 + 2152*r^2

include h ht in
theorem row (p q : ℤ) (l : CPoly) (hg : l.all (test p q).guard = true)
    (he : eval (jetVars u.d u.s) l = 0) : ((test p q).top l).val (env u v r y Z) = 0 := by
  have hh := (fits h Z ht p q).face hg
  rw [he,zero_div] at hh
  exact hh.eq (Near.zero.mpr (Or.inl rfl))


include hz in
theorem shift_read :
    shift.val (env u v r y Z) = profile u (slope u v) r y (Z 19) := by
  have hd : Δ.val (env u v r y Z) = u.Δ := by
    change Z 27 + ((-1:ℤ):ℂ)*Z 25 = _
    rw [hz 27 (by decide),hz 25 le_rfl,Int.cast_neg,Int.cast_one,neg_one_mul]
    exact (sub_eq_add_neg _ _).symm
  have hc : C₀.val (env u v r y Z) = u.C₀ := by
    change Z 28 + ((-1:ℤ):ℂ)*Z 30 = _
    rw [hz 28 (by decide),hz 30 (by decide),Int.cast_neg,Int.cast_one,neg_one_mul]
    exact (sub_eq_add_neg _ _).symm
  simp only [shift,Y4,R4,Form.sum,Form.prod,Form.sq,hd,hc,Form.val]
  simp only [Code.b,Code.R,Code.Y,Form.val,env,Values.env,mid,profile]
  norm_num [hz 26 (by decide),Curve.B,PressureRowModel.vars]
  ring

theorem relation_read : relation.val (env u v r y Z) = obstruction (slope u v) r y := by
  simp only [relation,Y4,R4,Form.sum,Form.prod,Form.sq,Form.cube,Form.val,
    Code.b,Code.R,Code.Y,env,Values.env,mid,obstruction]
  norm_num
  ring

include h in
theorem data (hc : checks = true) :
    ∃ a : ℂ, Near v (u.cosMode 1 1) a ∧
      profile u (slope u v) r y a = 0 ∧ equation (slope u v) (r^2) (y^2) = 0 := by
  obtain ⟨z,hz,hp⟩ := (Chart.toOrdinaryPole h).tails
  obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hg,hm⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hm₀,hn₀⟩ := Bool.and_eq_true_iff.mp hg
  have hr := holds h z hp
  have hm' := comparison_sound _ hr hm
  have hn' := comparison_sound _ hr he
  have h₁ : first.val (env u v r y z) = 0 := row h z hz 2 2 Code.lowM hm₀ (Code.low_eq u h.pi)
  have h₂ : (n.top jet_N_0).val (env u v r y z) = 0 := row h z hz 3 4 jet_N_0 hn₀ u.four_rows.2
  rw [h₁,Form.val,Form.val,shift_read z hp] at hm'
  rw [combo,Form.val,h₂,Form.prod,Form.prod,Form.prod,Form.val,Form.val,Form.val,h₁,
    mul_zero,mul_zero,zero_add,Form.val,Form.val,relation_read] at hn'
  refine ⟨z 19,hz 19 le_rfl (by decide),?_,?_⟩
  · exact (mul_eq_zero.mp hm'.symm).resolve_left (by norm_num)
  · have hh := (mul_eq_zero.mp hn'.symm).resolve_left (by norm_num)
    unfold equation
    unfold obstruction at hh
    linear_combination hh

include h in
theorem obtain_rows (hc : checks = true) :
    slope u v = 1 ∧ Options (r^2) y ∧
    u.d₀ = 8+20*y^2+80*r^2 ∧
    ∃ a : ℂ, Near v (u.cosMode 1 1) a ∧ profile u 1 r y a = 0 := by
  obtain ⟨a,ha,hm,hn⟩ := data h hc
  have hh := h.cRow
  have hq := h.q
  have he : slope u v = 1 := by
    rcases Middle.dichotomy h with hr|hr
    · rw [hr] at hn hh
      simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hh hn
      exact (nonzero h.positive hh hn).elim
    exact hr
  rw [he,Rat.cast_one] at hm hn hh hq
  exact ⟨he,roots (by convert hh using 1; ring) hn,by linear_combination hq,a,ha,hm⟩

end Linear
end

end QS.ClockCurve.Curve.OrdinaryPole
