module

public import QS.Lib.ActiveClockFieldSurfaceTail
public import QS.Lib.ActiveClockFieldLimitRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Control the rescaled flow over the coefficient field. The two
charts are e=1 when V is bounded and e=1/V otherwise. -/

@[expose] public section

namespace QS.ActiveClock.Torsion.Surface

open MomentField

noncomputable section

variable {K : Type*} [Field K]

def velocity (x : ℕ → K) (δ : Derivation ℤ K K) (e : K) := e^2 * (8*x 44*δ (x 46))
def fieldD (x : ℕ → K) (δ : Derivation ℤ K K) (e : K) := (8*e*x 44) • δ

structure Chart (x : ℕ → K) (δ : Derivation ℤ K K) (o : K → ℚ) (A : Subfield K)
    (e l : K) : Prop extends Frame x δ where
  order : IsOrder o
  small : Higher o (x 44) 0
  near : Higher o (x 45 - 1) 0
  trivial : ∀ a ∈ A, a ≠ 0 → o a = 0
  diff : ∀ a ∈ A, δ a ∈ A
  base : ∀ i ∈ baseSlots, x i ∈ A
  zge : OrdGe o (e * x 46) 0
  chart : (e = 1 ∧ l = 0) ∨ (Higher o e 0 ∧ e * x 46 = 1 ∧ l = -velocity x δ e)

variable {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ} {A : Subfield K}
    {e l : K} {R : Subring K}

namespace Chart

variable (p : Chart x δ o A e l)
include p

theorem de : fieldD x δ e e = e*l := by
  change 8*e*x 44*δ e = _
  rcases p.chart with ⟨h,hl⟩ | ⟨_,h,hl⟩
  · rw [h,hl,Derivation.map_one_eq_zero,mul_zero,mul_zero]
  · have he := congrArg δ h
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at he
    rw [hl,velocity]
    linear_combination 8*e^2*x 44 * he - 8*e*x 44*δ e * h

theorem dz : fieldD x δ e (e*x 46) = velocity x δ e + l*(e*x 46) := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,p.de]
  change e*(8*e*x 44*δ (x 46)) + _ = _
  unfold velocity; ring

theorem dh : fieldD x δ e (x 44) = x 44 * (-8*(e*x 46)) := by
  change 8*e*x 44*δ (x 44) = _
  rw [p.h,H_deriv p.model,p.vel]; ring

theorem du : fieldD x δ e (x 45) =
    8*x 45*(e*x 45-e*x 46) + x 44*(8*e*(2*N x+bias x*x 44)) := by
  change 8*e*x 44*δ (x 45) = _
  rw [p.h,p.u,p.vel]
  linear_combination 8*e * U_deriv p.model p.ne

def data (x : ℕ → K) (e : K) (A : Subfield K) : Set K :=
  insert (x 44) (insert (x 45) (insert e (insert (e*x 46) (A : Set K))))

omit p in
theorem hoData (h : data x e A ⊆ R) :
    x 44 ∈ R ∧ x 45 ∈ R ∧ e ∈ R ∧ e*x 46 ∈ R ∧ ∀ a ∈ A, a ∈ R :=
  ⟨h (by simp [data]),h (by simp [data]),h (by simp [data]),h (by simp [data]),
    fun _ ha => h (by simp [data,ha])⟩

theorem zoomed (h : data x e A ⊆ R) : Polar.Contains R (zoom e x) slots := by
  obtain ⟨hh,hu,_,hz,ha⟩ := hoData h
  intro i hi
  rcases List.mem_append.mp hi with hr | hr
  · have hn : i ≠ 46 := by
      simp only [baseSlots,List.mem_cons,List.not_mem_nil,or_false] at hr
      omega
    rw [zoom,ite_eq_right hn]; exact ha _ (p.base i hr)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hh
    · exact hu
    · exact hz

theorem q_mem (h : data x e A ⊆ R) : velocity x δ e ∈ R := by
  obtain ⟨hh,hu,he,hz,_⟩ := hoData h
  obtain ⟨r,hr,hr'⟩ := q_expansion p.toFrame he (p.zoomed h)
  rw [velocity,hr']
  refine R.add_mem (R.sub_mem (R.add_mem ?_ ?_) ?_) (R.mul_mem hh hr)
  · exact R.mul_mem (R.mul_mem (ofNat_mem R 4) (pow_mem hu _)) (pow_mem he _)
  · exact R.mul_mem (R.mul_mem (R.mul_mem (ofNat_mem R 20) hu) hz) he
  · exact R.mul_mem (ofNat_mem R 24) (pow_mem hz _)

theorem l_mem (h : data x e A ⊆ R) : l ∈ R := by
  rcases p.chart with ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · exact R.zero_mem
  · exact R.neg_mem (p.q_mem h)

theorem constants (h : data x e A ⊆ R) : N x ∈ R ∧ bias x ∈ R ∧ x 2 ∈ R := by
  have hb := (hoData h).2.2.2.2
  have hn := hb _ (p.base 2 (by decide))
  have hi := hb _ (p.base 1 (by decide))
  exact ⟨R.mul_mem hn (pow_mem hi 2),
    R.mul_mem (pow_mem hn 2) (R.sub_mem R.one_mem (pow_mem hi 4)),hn⟩

theorem all : data x e A ⊆ controlled p.order (fieldD x δ e) := by
  apply Polar.control_many
  · rintro a (rfl | rfl | rfl | rfl | ha)
    · exact p.small.ge
    · simpa using p.order.ge_add p.near.ge (OrdGe.of_eq p.order.one)
    · rcases p.chart with ⟨he,_⟩ | ⟨he,_⟩
      · rw [he]; exact OrdGe.of_eq p.order.one
      · exact he.ge
    · exact p.zge
    · exact or_iff_not_imp_left.mpr fun hn => (p.trivial _ ha hn).ge
  · intro R h
    obtain ⟨hh,hu,he,hz,ha⟩ := hoData h
    obtain ⟨hN,hB,_⟩ := p.constants h
    have h8 := R.mul_mem (ofNat_mem R 8) he
    rintro a (rfl | rfl | rfl | rfl | hm)
    · rw [p.dh]
      exact R.mul_mem hh (R.mul_mem (R.neg_mem (ofNat_mem R 8)) hz)
    · rw [p.du]
      exact R.add_mem (R.mul_mem (R.mul_mem (ofNat_mem R 8) hu) (R.sub_mem (R.mul_mem he hu) hz))
        (R.mul_mem hh (R.mul_mem h8 (R.add_mem (R.mul_mem (ofNat_mem R 2) hN) (R.mul_mem hB hh))))
    · rw [p.de]; exact R.mul_mem he (p.l_mem h)
    · rw [p.dz]; exact R.add_mem (p.q_mem h) (R.mul_mem (p.l_mem h) hz)
    · exact R.mul_mem (R.mul_mem h8 hh) (ha _ (p.diff a hm))

end Chart

end

end QS.ActiveClock.Torsion.Surface
