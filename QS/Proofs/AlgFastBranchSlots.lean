module

public import QS.Proofs.AlgFastBranchSigned
public import QS.Proofs.AlgFastBranchScaled
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Apply the finite order bounds on the signed coordinate ring.
Only the C row needs the regularity of the second radial jet. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

open LaurentSeries

noncomputable section

variable {w : Polar} (u : Signed w)

def j₀ : u.ring := algebraMap ℂ u.ring u.j
def v : u.ring := -u.j₀*u.T
def β : u.ring := u.j₀*u.B
def σ : u.ring := u.j₀*u.S
def l := u.A-u.β*u.v
def m := u.A*u.v+u.β
def k₂ := u.Y*(1+u.v^2)

theorem v_val : u.v.val = w.v := by
  change -u.J * (u.J*w.v) = w.v
  linear_combination -w.v*u.sign

theorem β_val : u.β.val = w.B := by
  change u.J * (-u.J*w.B) = w.B
  linear_combination -w.B*u.sign

theorem σ_val : u.σ.val = w.S := by
  change u.J * (-u.J*w.S) = w.S
  linear_combination -w.S*u.sign

theorem l_val : u.l.val = w.L := by
  rw [l,Subalgebra.coe_sub,Subalgebra.coe_mul,u.β_val,u.v_val]
  rfl

theorem m_val : u.m.val = w.M := by
  rw [m,Subalgebra.coe_add,Subalgebra.coe_mul,u.β_val,u.v_val]
  rfl

theorem k_val : u.k₂.val = w.coef := by
  rw [k₂,Subalgebra.coe_mul,Subalgebra.coe_add,Subalgebra.coe_pow,u.v_val]
  rfl

theorem xu : u.X ∈ u.coords.J := Ideal.subset_span (by simp [coords])
theorem au : u.A-1 ∈ u.coords.J := Ideal.subset_span (by simp [coords])
theorem tu : u.T ∈ u.coords.J := Ideal.subset_span (by simp [coords])
theorem yu : u.Y+4 ∈ u.coords.J := Ideal.subset_span (by simp [coords])
theorem cu : u.C ∈ u.coords.J := Ideal.subset_span (by simp [coords])
theorem vu : u.v ∈ u.coords.J := Ideal.mul_mem_left _ _ u.tu
theorem bu : u.β ∈ u.coords.J :=
  Ideal.mul_mem_left _ _ (show u.B ∈ u.coords.J from Ideal.subset_span (by simp [coords]))
theorem su : u.σ ∈ u.coords.J :=
  Ideal.mul_mem_left _ _ (show u.S ∈ u.coords.J from Ideal.subset_span (by simp [coords]))
theorem mu : u.m ∈ u.coords.J := add_mem (Ideal.mul_mem_left _ _ u.vu) u.bu

include u in
theorem ik : w.k⁻¹ = w.c*w.r := by
  rw [Polar.r,← mul_div_assoc,w.cp u.hp,one_div]

include u in
theorem ck : w.c*w.k = w.r*w.coef := by
  rw [← w.coefficient u.hp,Polar.r]
  have hk := w.hk.ne_zero
  field_simp [hk]
  linear_combination -w.c*w.cp u.hp

theorem base_slots (hn : w.n ∈ u.ring) (d : ℕ → ℂ) (i : ℕ) (hi : i ∈ Tests.qSlots) :
    Filtered u.coords.J u.C (Tests.weight i) (Tests.vanish i) (w.input d i) := by
  have hk : Filtered u.coords.J u.C 1 0 w.k :=
    ⟨u.R*u.k₂,by simp,by rw [pow_one,Subalgebra.coe_mul,u.k_val]; exact u.ck.symm⟩
  have hi' : Filtered u.coords.J u.C 0 1 w.k⁻¹ :=
    ⟨u.C*u.R,by rw [pow_one]; exact Ideal.mul_mem_right _ _ u.cu,by
      rw [pow_zero,one_mul]; exact u.ik.symm⟩
  have hx : Filtered u.coords.J u.C 1 1 w.X :=
    ⟨u.X,by rw [pow_one]; exact u.xu,by rw [pow_one]; exact mul_comm w.X w.c⟩
  have hp : Filtered u.coords.J u.C 1 0 w.p :=
    ⟨1,by simp,by rw [pow_one]; exact (w.cp u.hp).symm⟩
  have hw : Filtered u.coords.J u.C 2 0 (derivative ℂ w.p) :=
    ⟨u.l,by simp,u.l_val.trans (w.p1 u.hp).symm⟩
  have hv : Filtered u.coords.J u.C 1 1 w.T :=
    ⟨u.v,by rw [pow_one]; exact u.vu,by rw [pow_one]; exact u.v_val.trans (mul_comm w.T w.c)⟩
  have hm : Filtered u.coords.J u.C 2 1 (derivative ℂ w.T) :=
    ⟨u.m,by rw [pow_one]; exact u.mu,u.m_val.trans (w.t1 u.hp).symm⟩
  have hc (i : ℕ) : Filtered u.coords.J u.C 0 0 (algebraMap ℂ Germ (d i)) :=
    .constant (u.ring.algebraMap_mem _)
  simp only [Tests.qSlots,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rest
  · exact hk
  · exact hi'
  · exact Filtered.constant hn
  · exact hc 3
  · exact hx
  · exact hp
  · exact hw
  · exact hv
  · exact hm
  rcases rest with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    <;> exact hc _

theorem higher_slots (hn : w.n ∈ u.ring) (d : ℕ → ℂ) {e : u.ring} (he : e.val = w.e)
    (i : ℕ) (hi : i ∈ Tests.cSlots) :
    Filtered u.coords.J u.C (Tests.weight i) (Tests.vanish i) (w.input d i) := by
  let H := e+u.A^2-u.β^2
  let N := u.σ+2*u.A*u.β
  have hh : H.val = w.H := by
    simp only [H,Subalgebra.coe_sub,Subalgebra.coe_add,Subalgebra.coe_pow,he,u.β_val]
    rfl
  have hh' : N.val = w.N := by
    simp only [N,Subalgebra.coe_add,Subalgebra.coe_mul,u.σ_val,u.β_val]
    rfl
  rcases List.mem_cons.mp hi with rfl|hi
  · refine ⟨H-N*u.v,by change H-N*u.v ∈ u.coords.J^0; simp,?_⟩
    rw [Subalgebra.coe_sub,Subalgebra.coe_mul,hh,hh',u.v_val]
    exact (w.p2 u.hp).symm
  rcases List.mem_cons.mp hi with rfl|hi
  · refine ⟨H*u.v+N,?_,?_⟩
    · change H*u.v+N ∈ u.coords.J^1
      rw [pow_one]
      exact add_mem (Ideal.mul_mem_left _ _ u.vu) (add_mem u.su (Ideal.mul_mem_left _ _ u.bu))
    rw [Subalgebra.coe_add,Subalgebra.coe_mul,hh,hh',u.v_val]
    exact (w.t2 u.hp).symm
  exact u.base_slots hn d i hi

end

end QS.ParticularAlg.Fast.Branch.Signed
