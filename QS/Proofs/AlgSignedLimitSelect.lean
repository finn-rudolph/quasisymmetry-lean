module

public import QS.Proofs.AlgSignedLimitEscape
public import QS.Proofs.AlgSignedLimitNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select the only case still to be tested, an ordinary direction
with both the tilt ratio and the normalized norm of order zero. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open ActiveClock MomentField

variable {R : Type} [Field R] [Algebra ℂ R] {K G a b w v : R} {o : R → ℚ}
  {E : Derivation ℂ R R} {d c : ℂ}

theorem fast_excluded (s : System K E o G 0 1 1 w d c)
    (ex : extra w (radial E G) (accel E G) (normed K G) (direction K c)) : False := by
  have ha : bigA K E G ≠ 0 := s.reg zero_ne_one
  obtain ⟨he,hw⟩ := fast_euler s.toClock s.nonzero s.law ex
  obtain ⟨W,hW,hp⟩ := fast_rate s.toClock ha he hw
  exact escape s.toClock s.nonzero s.law (Tend.zero _) hW hp (by simp)

theorem reciprocal_excluded (s : System K E o G 1 b w w d c)
    (hd : (1-b)*E b = b*(b-w)) (hb : b ≠ 0) (ho : o b < 0) : False := by
  let p := s.toClock
  have hi : Tend p b⁻¹ 0 := Tend.small.mpr (.inr (by rw [p.order.inv hb];linarith))
  have hl := reciprocal hb hd
  have he : b⁻¹*w = (b⁻¹-1)*(E b⁻¹/b⁻¹)+1 := by
    change (b⁻¹-1)*E b⁻¹ = _ at hl
    rw [←mul_div_assoc,hl,mul_div_cancel_left₀ _ (inv_ne_zero hb),sub_add_cancel]
  have hw : Tend p (b⁻¹*w) ((0-1)*(-(o b⁻¹:ℂ))+1) := by
    rw [he]
    exact (((hi.sub (Tend.one p)).mul (p.log (inv_ne_zero hb))).add (Tend.one p))
  refine escape p s.nonzero (rescale hb hd s.law) hi hw ?_ hl
  rw [p.order.inv hb,Rat.cast_neg]
  simp
  have hx : (o b:ℝ) < 0 := by exact_mod_cast ho
  linarith

theorem select (s : System K E o G a b v w d c) :
    a=1 ∧ v=w ∧ (1-b)*E b = b*(b-w) ∧
    ∃ B g : ℂ, B ≠ 0 ∧ g ≠ 0 ∧ Tend s.toClock b B ∧ Tend s.toClock w B ∧
      Tend s.toClock (normed K G) g ∧ Table 1 B B B 2 d g 1 (d*B^2) := by
  rcases s.chart with ⟨rfl,rfl,hd⟩|⟨rfl,rfl,rfl,ex⟩
  · have hb : OrdGe o b 0 := by
      rw [OrdGe,or_iff_not_imp_left]
      exact fun hn => le_of_not_gt (reciprocal_excluded s hd hn)
    obtain ⟨B,hB⟩ := s.toClock.ring_mem hb
    obtain ⟨hn,hw,g,hg,hg',ht⟩ := normal_select s hd hB
    exact ⟨rfl,rfl,hd,B,g,hn,hg',hB,hw,hg,ht⟩
  exact (fast_excluded s ex).elim

end

end QS.ParticularAlg.ConicEnd
