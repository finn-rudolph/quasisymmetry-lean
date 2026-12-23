module

public import QS.Proofs.AlgSignedLimitCompare
public import QS.Proofs.AlgSignedLimitOrdinaryTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The ordinary chart, including the direction b=0.
The logarithmic equation when b vanishes gives the sign of w even if
the coefficient A has positive order relative to K². -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open MomentField ActiveClock

variable {R : Type} [Field R] [Algebra ℂ R] {K G b w : R} {o : R → ℚ}
  {E : Derivation ℂ R R} {B W d c g : ℂ}
  (s : System K E o G 1 b w w d c)

def coeffA (K : R) (E : Derivation ℂ R R) (G : R) :=
  (4*E G+2*K^2)/K^2

theorem coeffA_lim (p : Clock K E o) (hn : G ≠ 0) (hg : Tend p (normed K G) g) :
    Tend p (coeffA K E G) (4*(growth o G:ℂ)*g+2) := by
  have hk := p.trans.ne_zero
  rw [show coeffA K E G = 4*radial E G * normed K G + 2 by
    unfold coeffA radial normed;field_simp]
  exact (((Tend.num p 4).mul (p.hlim hn)).mul hg).add (Tend.num p 2)

theorem zero_log (s : System K E o G 1 0 w w d c) :
    w = -(E (coeffA K E G)/coeffA K E G) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  have hg := s.nonzero
  have hk := s.trans.ne_zero
  have ha := s.reg one_ne_zero
  have hq := s.law.speed
  unfold Q pq sq radial accel normed direction at hq
  have he : (4*E G+2*K^2)*w=8*E G-4*E (E G) := by
    field_simp at hq
    linear_combination -hq
  have h₂ : E 2 = 0 := by simpa only [map_ofNat] using E.map_algebraMap (2:ℂ)
  have h₄ : E 4 = 0 := by simpa only [map_ofNat] using E.map_algebraMap (4:ℂ)
  rw [←neg_div,
    eq_div_iff (show coeffA K E G ≠ 0 from div_ne_zero ha (pow_ne_zero 2 hk))]
  unfold coeffA
  have hi : E (K^2)⁻¹ = -2*(K^2)⁻¹ := by
    simp only [pow_two,E.leibniz_inv,E.leibniz,smul_eq_mul,s.euler]
    field_simp
    ring
  simp only [div_eq_mul_inv,E.leibniz,hi,map_add,smul_eq_mul,h₂,h₄]
  rw [pow_two K,E.leibniz K K,smul_eq_mul,s.euler]
  linear_combination (K*K)⁻¹*he

include s in
theorem normal_rate (hd : (1-b)*E b = b*(b-w)) (hb : Tend s.toClock b B) :
    ∃ W : ℂ, Tend s.toClock w W ∧ (B ≠ 0 → W = B) ∧
      (B = 0 → growth o G = 2 → ∀ g, Tend s.toClock (normed K G) g → 4*g+1=0 → 0 < W.re) := by
  by_cases hn : b = 0
  · subst b
    have hB : B = 0 := hb.unique (Tend.zero _)
    have ha : coeffA K E G ≠ 0 := div_ne_zero (s.reg one_ne_zero) (pow_ne_zero _ s.trans.ne_zero)
    refine ⟨(o (coeffA K E G) : ℂ),?_,fun ne => (ne hB).elim,?_⟩
    · rw [Tend,zero_log s]
      simpa only [Tend,neg_neg] using (s.toClock.log ha).neg
    · intro _ hh g hg he
      have hs := coeffA_lim s.toClock s.nonzero hg
      rw [hh,Rat.cast_ofNat,show 4*(2:ℂ)*g+2 = 0 by linear_combination 2*he] at hs
      have h := (Tend.small.mp hs).resolve_left ha
      exact_mod_cast h
  have he : w = b - (1-b)*(E b/b) := by
    field_simp
    linear_combination hd
  refine ⟨B-(1-B)*(-(o b:ℂ)),?_,?_,?_⟩
  · rw [Tend,he]
    exact hb.sub (((Tend.one _).sub hb).mul (s.toClock.log hn))
  · intro hB
    rw [(hb.order hB).2]
    simp
  · intro hB _ _ _ _
    rw [hB] at hb ⊢
    have h := (Tend.small.mp hb).resolve_left hn
    simp
    exact_mod_cast h

include s in
theorem normal_select (hd : (1-b)*E b = b*(b-w)) (hb : Tend s.toClock b B) :
    B ≠ 0 ∧ Tend s.toClock w B ∧
    ∃ g : ℂ, Tend s.toClock (normed K G) g ∧ g ≠ 0 ∧ Table 1 B B B 2 d g 1 (d*B^2) := by
  let p := s.toClock
  obtain ⟨W,hw,hb',hw'⟩ := normal_rate s hd hb
  have gn := p.gn s.nonzero
  have he := p.ord_normed s.nonzero
  have hj {ρ : R} {F L D : ℂ} := compare_rows (ρ := ρ) (F := F) (L := L) (D := D)
    p s.law s.nonzero (Tend.one p) hb hw hw
  rcases lt_trichotomy (growth o G) 2 with hs|hs|hs
  · have hg : Tend p (normed K G) 0 := Tend.small.mpr (.inr (by linarith))
    have ht := hj (ρ := 1) (by simpa using hg : Tend p (1*normed K G) 0)
      (by simpa using Tend.one p : Tend p (1*1) 1)
      (by simpa using (Tend.const p d).mul (hb.pow 2) :
        Tend p (1*(algebraMap ℂ R d*b^2)) (d*B^2))
    exfalso
    by_cases hB : B = 0
    · subst B
      apply zero_small (w := W) (h := (growth o G : ℂ)) (d := d)
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using ht
    rw [hb' hB] at ht
    exact finite_small hB ht
  · have ho : o (normed K G) = 0 := by linarith
    obtain ⟨g,hg⟩ := p.ring_mem (OrdGe.of_eq ho)
    have ht := hj (ρ := 1) (by simpa using hg : Tend p (1*normed K G) g)
      (by simpa using Tend.one p : Tend p (1*1) 1)
      (by simpa using (Tend.const p d).mul (hb.pow 2) :
        Tend p (1*(algebraMap ℂ R d*b^2)) (d*B^2))
    rw [hs,Rat.cast_ofNat] at ht
    by_cases hB : B = 0
    · subst B
      rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at ht
      obtain ⟨h₁,h₂⟩ := zero_unit ht
      have hp := hw' rfl hs g hg h₁
      rcases mul_eq_zero.mp h₂ with h|h
      · rcases mul_eq_zero.mp h with h|h
        · simp [h] at hp
        · rw [eq_neg_of_add_eq_zero_left h] at hp
          norm_num at hp
      · rw [eq_neg_of_add_eq_zero_left h] at hp
        norm_num at hp
    rw [hb' hB] at hw ht
    exact ⟨hB,hw,g,hg,hg.nonzero gn ho,ht⟩
  · have hi : Tend p (normed K G)⁻¹ 0 := Tend.small.mpr (.inr (by
      rw [p.order.inv gn];linarith))
    have ht := hj (ρ := (normed K G)⁻¹) (F := 1) (L := 0) (D := 0)
      (by rw [inv_mul_cancel₀ gn];exact Tend.one _) (by rw [mul_one];exact hi)
      (by simpa only [zero_mul] using hi.mul ((Tend.const p d).mul (hb.pow 2)))
    exfalso
    by_cases hB : B = 0
    · subst B
      exact zero_grows (Rat.cast_ne_zero.mpr (by linarith)) ht
    rw [hb' hB] at ht
    apply finite_grows _ hB ht
    intro hf
    have : 3*growth o G = 2 := by
      exact_mod_cast (show (3:ℂ)*growth o G = 2 by linear_combination 3*hf)
    linarith


end

end QS.ParticularAlg.ConicEnd
