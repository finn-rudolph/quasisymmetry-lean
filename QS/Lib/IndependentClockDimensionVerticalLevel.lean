module

public import QS.Lib.IndependentClockDimensionLevels
public import QS.Lib.IndependentClockDimensionShellControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In the radial chart let r be the minimum order of X,U,V.
Every derivative of these three elements has order at least r.
Since G has a pole, e has order strictly greater than r. -/

public section

namespace QS.IndependentClock.Vertical

open ActiveClock ActiveClock.Polar MomentField Jets Shell

variable {K : Type*} [Field K] {o : K → ℚ} {D : Derivation ℤ K K}
  {x : ℕ → K} {e a u v : K} {r : ℚ}

theorem rates (ho : IsOrder o) (ha : OrdGe o a r) (hu : OrdGe o u r)
    (hv : OrdGe o v r) (he : Above D o r e)
    {P Q M N W : K} (hp : Control D o P) (hq : Control D o Q) (hm : Control D o M)
    (hn : Control D o N) (hw : Control D o W)
    (da : D a = a*P+e*Q) (du : D u = u*M+v*N) (dv : D v = v*M+u*W) :
    Level D o r a ∧ Level D o r u ∧ Level D o r v := by
  have aux (j : ℕ) : ∀ z, Control D o z →
      OrdGe o (D^[j] (a*z)) r ∧ OrdGe o (D^[j] (u*z)) r ∧ OrdGe o (D^[j] (v*z)) r := by
    induction j with
    | zero =>
      intro z hz
      refine ⟨?_,?_,?_⟩
      · simpa using ho.ge_mul ha hz.bound
      · simpa using ho.ge_mul hu hz.bound
      simpa using ho.ge_mul hv hz.bound
    | succ j ih =>
      intro z hz
      have hz' := ih _ hz.step
      refine ⟨?_,?_,?_⟩
      · rw [iter_mul,da,add_mul,mul_assoc,mul_assoc e,iter_add]
        have hh := product he ho (show Level D o 0 (Q*z) from hq.mul ho hz)
        rw [add_zero] at hh
        exact ho.ge_add (ho.ge_add (ih _ (hp.mul ho hz)).1 (hh j).ge) hz'.1
      · rw [iter_mul,du,add_mul,mul_assoc,mul_assoc v,iter_add]
        exact ho.ge_add (ho.ge_add (ih _ (hm.mul ho hz)).2.1 (ih _ (hn.mul ho hz)).2.2) hz'.2.1
      rw [iter_mul,dv,add_mul,mul_assoc,mul_assoc u,iter_add]
      exact ho.ge_add (ho.ge_add (ih _ (hm.mul ho hz)).2.2 (ih _ (hw.mul ho hz)).2.1) hz'.2.2
  have hh (j : ℕ) := aux j 1 (Control.of_const (OrdGe.of_eq ho.one)
    (Derivation.map_one_eq_zero D))
  simp only [mul_one] at hh
  exact ⟨fun j => (hh j).1,fun j => (hh j).2.1,fun j => (hh j).2.2⟩

theorem select (ho : IsOrder o) (hn : u^2+v^2 ≠ 0) (ht : o (u^2+v^2) < 2*o e)
    (ha : Higher o a 0) (hu : Higher o u 0) (hv : Higher o v 0) :
    ∃ r : ℚ, 0 < r ∧ r < o e ∧ OrdGe o a r ∧ OrdGe o u r ∧ OrdGe o v r ∧
      ¬(Higher o a r ∧ Higher o u r ∧ Higher o v r) := by
  have hh : ∃ z ∈ [a,u,v], z ≠ 0 := by
    by_cases hz : u = 0
    · exact ⟨v,by simp,fun h => hn (by simp [h,hz])⟩
    exact ⟨u,by simp,hz⟩
  obtain ⟨z,hz,hz'⟩ := hh
  obtain ⟨w,hw,hw',hg⟩ := Slice.choose o [a,u,v] hz hz'
  have h₁ := hg a (by simp)
  have h₂ := hg u (by simp)
  have h₃ := hg v (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  refine ⟨o w,?_,?_,h₁,h₂,h₃,?_⟩
  · have h₄ : Higher o w 0 := hw.elim (by rintro rfl;exact ha)
      (fun h => h.elim (by rintro rfl;exact hu) (by rintro rfl;exact hv))
    exact h₄.resolve_left hw'
  · have h₄ := (ho.ge_add (ho.ge_pow h₂ 2) (ho.ge_pow h₃ 2)).resolve_left hn
    norm_num only [Nat.cast_ofNat] at h₄
    linarith
  rintro ⟨ha',hu',hv'⟩
  have h₄ : Higher o w (o w) := by rcases hw with rfl|rfl|rfl <;> assumption
  exact lt_irrefl _ (h₄.resolve_left hw')

variable [Algebra ℝ K] [CharZero K] {B : IntermediateField ℝ K}

theorem levels (w : Site B o D x 40) (he : e = (x 40)⁻¹)
    (ha : Higher o (point e x 4) 0) (hu : Higher o (point e x 5) 0)
    (hv : Higher o (point e x 12) 0) :
    ∃ r : ℚ, 0 < r ∧ Above (e • D) o r e ∧
      Level (e • D) o r (point e x 4) ∧ Level (e • D) o r (point e x 5) ∧
      Level (e • D) o r (point e x 12) ∧
      ¬(Higher o (point e x 4) r ∧ Higher o (point e x 5) r ∧ Higher o (point e x 12) r) := by
  have ho := w.pole.order
  have hn : e ≠ 0 := he.symm ▸ inv_ne_zero w.scale.nz
  have hg : point e x 5^2+point e x 12^2 = e^2*Slice.norm x := by
    simp [point,order,Pole.up,grade,Slice.norm];ring
  have hz := mul_ne_zero (pow_ne_zero 2 hn) w.norm_ne
  have ht : o (point e x 5^2+point e x 12^2) < 2*o e := by
    rw [hg,ho.mul _ _ (pow_ne_zero _ hn) w.norm_ne,ho.pow hn,w.pole.pole,Nat.cast_ofNat]
    linarith
  obtain ⟨r,hr,hr',h₁,h₂,h₃,h₄⟩ := select ho (hg.symm ▸ hz) ht ha hu hv
  obtain ⟨hc,hd,hm⟩ := w.control he
  let R := controlled ho (e • D)
  have hs : Above (e • D) o r e := Above.eigen ho (Or.inr hr') rfl hd
  have hM : point e x 40+D e ∈ R := R.add_mem (hm 40 (by decide)) hd
  have hW : point e x 41 ∈ R := hm 41 (by decide)
  have hQ : 2*point e x 1^2*point e x 2*point e x 12+(-point e x 1^4*point e x 2^2+
      point e x 2^2)*e ∈ R := by
    have h₅ := hm 1 (by decide)
    have h₆ := hm 2 (by decide)
    have h₇ := hm 12 (by decide)
    repeat' first | assumption | apply R.add_mem | apply R.mul_mem | apply R.neg_mem |
      apply ofNat_mem | apply pow_mem
  obtain ⟨l₁,l₂,l₃⟩ := rates ho h₁ h₂ h₃ hs
    (R.add_mem (hm 4 (by decide)) hd) hQ hM (R.neg_mem hW) hW
    (by change e*D _ = _;rw [speed_eq,speed_x w.orbit,show order 4 = 1 by decide,Nat.cast_one];ring)
    (by change e*D _ = _;rw [speed_eq,speed_p w.orbit,show order 5 = 1 by decide,Nat.cast_one];ring)
    (by change e*D _ = _;rw [speed_eq,speed_y w.orbit,show order 12 = 1 by decide,Nat.cast_one];ring)
  exact ⟨r,hr,hs,l₁,l₂,l₃,h₄⟩

end QS.IndependentClock.Vertical
