module

public import QS.Lib.ClockEndBalanceEnvelopeEnd
public import QS.Lib.ClockEndBalanceCone
public import QS.Lib.ClockEndBalanceCorrection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Compare the spin pole to the clock and normalize the first two oscillators by Y²,Y³. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Middle

open ActiveClock Envelope LaurentSeries IntermediateField MomentField

noncomputable section

variable {u : Curve} {w : EndPlace u} {s : ℚ}

structure Band (w : EndPlace u) (s : ℚ) : Prop extends Signed w s where
  ny : u.Y ≠ 0
  lt : w.o u.Y < w.o u.k
  gt : 2*w.o u.k < w.o u.Y

namespace Band

variable (h : Band w s)

include h in
theorem neg : w.o u.Y < 0 := h.lt.trans h.hk

include h in
theorem below : w.index u.k < w.index u.Y := (div_lt_div_right_of_neg w.pole).mpr h.lt

def scales : Cone.Scales w where
  a := u.k/u.Y
  b := u.Y/u.K
  na := div_ne_zero u.nk h.ny
  nb := div_ne_zero h.ny u.nK
  sa := Or.inr (by rw [w.law.div u.nk h.ny]; exact sub_pos.mpr h.lt)
  sb := w.Y_over_K h.hk

theorem norm_k (z : Ser) : Cone.norm h.scales 1 1 z = z/u.k := by
  simp only [Cone.norm,scales,zpow_one,K]
  have hk := u.nk
  have hy := h.ny
  field_simp

theorem norm_y (z : Ser) (j : ℕ) :
    Cone.norm h.scales (2*j) j z = z/u.Y^j := by
  have he : Cone.norm h.scales 2 1 1 = 1/u.Y := by
    change 1*(u.k/u.Y)^((2:ℕ):ℤ)*(u.Y/u.K)^(1:ℤ) = _
    rw [zpow_natCast,zpow_one,K]
    have hk := u.nk
    have hy := h.ny
    field_simp
  have hp := Cone.norm_pow h.scales 2 1 1 j
  rw [one_pow,he,one_div,inv_pow,mul_one,mul_comm (j:ℤ)] at hp
  rw [div_eq_mul_inv,← hp,Cone.norm,Cone.norm]
  ring

theorem norm_m (z : Ser) : Cone.norm h.scales 6 2 z = z*u.K/u.Y^4 := by
  change z*(u.k/u.Y)^(6:ℤ)*(u.Y/u.K)^(2:ℤ) = _
  rw [show (6:ℤ) = ((6:ℕ):ℤ) from rfl,show (2:ℤ) = ((2:ℕ):ℤ) from rfl,
    zpow_natCast,zpow_natCast,K]
  have hk := u.nk
  have hy := h.ny
  field_simp

include h

theorem modes : OrdGe w.o (u.cosMode 1 1) (2*w.o u.Y) ∧
    OrdGe w.o (u.cosMode 2 2) (3*w.o u.Y) := by
  let b : Blend := ⟨high,mid,w.o u.Y-w.o u.k,2*w.o u.k-w.o u.Y,
    sub_nonpos.mpr h.lt.le,sub_nonpos.mpr h.gt.le,Or.inr (Or.inr rfl),Or.inr (Or.inl rfl)⟩
  have hy : b.cost Level.y = w.o u.Y := by norm_num [Blend.cost,b,high,mid]; ring
  have ha : b.cost Level.a = 2*w.o u.Y := by norm_num [Blend.cost,b,high,mid]; ring
  have hc : b.cost Level.b = 3*w.o u.Y := by norm_num [Blend.cost,b,high,mid]; ring
  have hh := h.bounds b (by dsimp [b]; ring) (OrdGe.of_eq hy.symm) (by rw [ha]; linarith [h.lt])
  rw [ha,hc] at hh
  exact hh

theorem norm_mode {j m d : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m)
    (hd : 0 < d) (ho : OrdGe w.o (u.cosMode j m) (d*w.o u.Y)) (l : ℕ) :
    ∃ a : ℂ, AtValue w (u.cosMode j m/u.Y^d) (Complex.I*(u.n^l*a)) ∧
      AtValue w (u.sinMode j m/u.Y^d) (u.n^l*a) ∧ (a ≠ 0 → d*w.index u.Y = m) := by
  have hr : u.cosMode j m/u.Y^d ∈ w.reg := by
    by_cases hn : u.cosMode j m = 0
    · rw [hn,zero_div]; exact w.reg.zero_mem
    exact Or.inr (by rw [w.law.div hn (pow_ne_zero _ h.ny),w.law.pow h.ny]
                     exact sub_nonneg.mpr (ho.resolve_left hn))
  obtain ⟨a,ha⟩ := w.regular_value (div_mem (u.modes hj hm).1 (pow_mem u.state.2.2.2.2.2 _)) hr
  have hn := pow_ne_zero l u.nn
  refine ⟨-Complex.I*a/u.n^l,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ hn,show Complex.I*(-Complex.I*a) = a by
      linear_combination -a*Complex.I_sq]
    exact ha
  · rw [mul_div_cancel₀ _ hn]
    have h₂ : w.small ((u.sinMode j m+c Complex.I*u.cosMode j m)/u.Y^d) := by
      rw [div_eq_mul_inv,mul_comm,← inv_pow]
      exact (show w.small ((u.Y⁻¹)^d) by
        simpa only [mul_zero] using! Higher.pow (w.small_inv h.neg) w.law hd).mul (w.return_mode hj hm)
    unfold AtValue at *
    convert h₂.sub (Place.small.mul ha (w.const Complex.I)) using 1
    rw [map_mul,map_neg]
    ring
  · intro hne
    have ha' : a ≠ 0 := by intro e; apply hne; rw [e,mul_zero,zero_div]
    obtain ⟨h₀,he⟩ := Place.small.unit ha ha'
    have hp : u.present j m := by
      by_contra hh
      exact h₀ (by rw [cosMode,(inactive_zero u.hr u.hs hj hm hh).1,zero_div])
    obtain ⟨hc,ho⟩ := (w.phase_exact hj hm hp).1
    rw [w.law.div hc (pow_ne_zero _ h.ny),ho,w.law.pow h.ny] at he
    rw [EndPlace.index,← mul_div_assoc,div_eq_iff w.pole.ne]
    exact (sub_eq_zero.mp he).symm

end Band

end

end QS.ClockCurve.Curve.Middle
