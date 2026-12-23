module

public import QS.Proofs.AlgSignedLimitCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! In the faster chart let A=4EG+2K². The exact γ=0 identity
makes A a sum of Euler weights 1/2 and 2. The second identity reads
2E(Aw)=7EA−2A. In particular w cannot have a pole. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open MomentField ActiveClock

variable {R : Type} [Field R] [Algebra ℂ R] {K G w A : R} {o : R → ℚ}
  {E : Derivation ℂ R R} {d c : ℂ} (p : Clock K E o)

def bigA (K : R) (E : Derivation ℂ R R) (G : R) := 4*E G+2*K^2

theorem numerals (E : Derivation ℂ R R) (n : ℕ) [n.AtLeastTwo] :
    E (OfNat.ofNat n) = 0 := by simpa only [map_ofNat] using E.map_algebraMap (OfNat.ofNat n : ℂ)

include p

theorem fast_euler (hn : G ≠ 0)
    (e : Equations E 0 1 1 w (radial E G) (accel E G) (normed K G)
      (algebraMap ℂ R d) (direction K c))
    (ex : extra w (radial E G) (accel E G) (normed K G) (direction K c)) :
    let B := bigA K E G
    2*E (E B) - 5*E B + 2*B = 0 ∧ 2*E (B*w) = 7*E B-2*B := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  have hk := p.trans.ne_zero
  have hq := e.speed
  unfold extra radial accel normed direction at ex
  unfold Q pq sq radial accel normed direction at hq
  have hγ : 4*E (E G)-2*E G+algebraMap ℂ R d*K^2 = 0 := by
    field_simp at hq
    linear_combination -hq
  have hx : bigA K E G*w = -2*E G+4*G+(6-2*algebraMap ℂ R d)*K^2-4*algebraMap ℂ R c := by
    unfold bigA
    field_simp at ex
    linear_combination ex+2*hγ
  have e₂ : E 2 = 0 := numerals E 2
  have e₃ : E 3 = 0 := numerals E 3
  have e₄ : E 4 = 0 := numerals E 4
  have e₆ : E 6 = 0 := numerals E 6
  have ha : 2*E (bigA K E G) = bigA K E G + 2*(3-algebraMap ℂ R d)*K^2 := by
    unfold bigA
    simp only [map_add,pow_two,E.leibniz,smul_eq_mul,p.euler,e₂,e₄]
    linear_combination 2*hγ
  constructor
  · have hh := congrArg E ha
    simp only [map_add,map_sub,pow_two,E.leibniz,smul_eq_mul,p.euler,e₂,e₃,E.map_algebraMap] at hh
    linear_combination hh-2*ha
  · rw [hx]
    simp only [map_add,map_neg,map_sub,pow_two,E.leibniz,smul_eq_mul,p.euler,e₂,e₄,e₆,
      E.map_algebraMap,bigA]
    linear_combination -8*hγ

theorem rate_roots (ha : A ≠ 0) (he : 2*E (E A) - 5*E A + 2*A = 0) :
    (growth o A:ℂ) = 2 ∨ (growth o A:ℂ) = 1/2 := by
  have h₁ := p.hlim ha
  have h₂ := p.jlim ha
  have hi : 2*accel E A - 5*radial E A + 2 = 0 := by
    unfold accel radial
    field_simp
    linear_combination he
  have hh := ((((Tend.num p 2).mul h₂).sub ((Tend.num p 5).mul h₁)).add
    (Tend.num p 2)).transfer (Tend.zero p) hi
  exact (mul_eq_zero.mp (show ((growth o A:ℂ)-2)*((growth o A:ℂ)-1/2) = 0 by
    linear_combination hh/2)).imp sub_eq_zero.mp sub_eq_zero.mp

theorem fast_rate (ha : A ≠ 0) (he : 2*E (E A) - 5*E A + 2*A = 0)
    (hw : 2*E (A*w) = 7*E A-2*A) :
    ∃ W : ℂ, Tend p w W ∧ 0 < W.re := by
  have ht := rate_roots p ha he
  have h₁ := p.hlim ha
  have hi : 2*(E w + radial E A*w) = 7*radial E A-2 := by
    rw [E.leibniz,smul_eq_mul,smul_eq_mul] at hw
    unfold radial
    field_simp
    linear_combination hw
  have hn : OrdGe o w 0 := by
    by_contra h
    have wn : w ≠ 0 := fun hz => h (.inl hz)
    have wo : o w < 0 := lt_of_not_ge (fun h₀ => h (.inr h₀))
    have hz : Tend p w⁻¹ 0 := Tend.small.mpr (.inr (by rw [p.order.inv wn];linarith))
    have hr : 2*(E w / w + radial E A) = (7*radial E A-2)*w⁻¹ := by
      rw [←div_eq_mul_inv (7*radial E A-2)]
      field_simp
      linear_combination hi
    have hh := ((Tend.num p 2).mul ((p.log wn).add h₁)).transfer
      ((((Tend.num p 7).mul h₁).sub (Tend.num p 2)).mul hz) hr
    rw [mul_zero] at hh
    have hf : (o w:ℂ) = (growth o A:ℂ) := by linear_combination -hh/2
    rw [←hf] at ht
    rcases ht with h₂|h₂
    · have : o w = 2 := by exact_mod_cast h₂
      linarith
    · have : 2*o w = 1 := by
        exact_mod_cast (show (2:ℂ)*o w = 1 by linear_combination 2*h₂)
      linarith
  obtain ⟨W,hW⟩ := p.ring_mem hn
  have hh := ((Tend.num p 2).mul (hW.diff.add (h₁.mul hW))).transfer
    (((Tend.num p 7).mul h₁).sub (Tend.num p 2)) hi
  refine ⟨W,hW,?_⟩
  rcases ht with h|h
  · rw [h] at hh
    rw [show W = 3 by linear_combination hh/4]
    norm_num
  · rw [h] at hh
    rw [show W = 3/2 by linear_combination hh]
    norm_num


end

end QS.ParticularAlg.ConicEnd
