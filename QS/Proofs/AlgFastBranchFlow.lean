module

public import QS.Proofs.AlgFastBranchConstruction
public import QS.Proofs.AlgFastBranchSlots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Solve the two affine equations in succession on the actual
coordinate ring. The pivots are a nonzero scalar times 1+v², with
inverse supplied by the norm identity. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

open Symbols RowLift Cert

noncomputable section

variable {w : Polar} (u : Signed w)

def radial (e : u.ring) :=
  Tests.radial u.k₂ u.X u.l (e+u.A^2-u.β^2) u.v

def angular (e f z : u.ring) :=
  let H := e+u.A^2-u.β^2
  let N := u.σ+2*u.A*u.β
  Tests.angular u.k₂ u.l (H-N*u.v) u.v u.m (H*u.v+N)
    (f+3*e*u.β+3*u.A*u.σ+3*u.A^2*u.β-u.β^3) z

theorem radial_val (e : u.ring) :
    (u.radial e).val = Tests.radial w.coef w.x w.L (e.val+w.a^2-w.B^2) w.v := by
  unfold radial
  simp only [Tests.radial,Subalgebra.coe_add,Subalgebra.coe_sub,Subalgebra.coe_mul,
    Subalgebra.coe_pow,u.k_val,u.l_val,u.v_val,u.β_val]
  rfl

theorem angular_val {e : u.ring} (he : e.val = w.e) (f z : u.ring) :
    (u.angular e f z).val = Tests.angular w.coef w.L w.P w.v w.M w.U
      (f.val+3*w.e*w.B+3*w.a*w.S+3*w.a^2*w.B-w.B^3) z.val := by
  unfold angular
  simp only [Tests.angular,Subalgebra.coe_add,Subalgebra.coe_sub,Subalgebra.coe_mul,
    Subalgebra.coe_neg,Subalgebra.coe_pow,u.k_val,u.l_val,u.v_val,u.β_val,u.m_val,u.σ_val,he]
  rfl

private theorem solve {x : Germ} (n : ℕ) (hn : n ≠ 0) (b : u.ring)
    (h : (n:Germ)*(1+w.v^2)*x = b.val) : ∃ a : u.ring, a.val = x := by
  let a := algebraMap ℂ u.ring (n:ℂ)⁻¹*(u.R^2*u.Y)*b
  have he : (u.R^2*u.Y).val * (1+w.v^2) = 1 := by
    change (w.r^2*w.Y)*(1+w.v^2) = 1
    rw [mul_assoc,w.rq u.hp]
  have hc : algebraMap ℂ Germ (n:ℂ)⁻¹ * (n:Germ) = 1 := by
    rw [← map_natCast (algebraMap ℂ Germ) n,← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),map_one]
  refine ⟨a,?_⟩
  change (algebraMap ℂ Germ (n:ℂ)⁻¹ * (u.R^2*u.Y).val) * b.val = x
  rw [← h,← mul_assoc,mul_mul_mul_comm,hc,he,one_mul,one_mul]

/-- Pass the polynomial identity through the filter while its
polynomial and input are abstract. This avoids normalizing the
entire pressure row in the kernel. -/
private theorem clearRest {p : CPoly} {L : List ℕ} {n : ℕ} {x : ℕ → Germ}
    {y z : Germ} (hp : Filtered.fits Tests.weight Tests.vanish n 2 p = true)
    (hl : suppOk L 39 (orAll p) = true)
    (hs : ∀ i ∈ L, Filtered u.coords.J u.C (Tests.weight i) (Tests.vanish i) (x i))
    (he : Cert.eval x p = -y) (hz : w.c^n*y = z) :
    ∃ r ∈ u.coords.J^2, (r : u.ring).val = -z := by
  obtain ⟨r,hr,hh⟩ := Filtered.eval u.cu hp hl hs
  refine ⟨r,hr,?_⟩
  change r.val = w.c^n * Cert.eval x p at hh
  rw [hh,he,← hz]
  ring

theorem radial_solution (hn : w.n ∈ u.ring) (d : ℕ → ℂ)
    (h : Cert.eval (w.input d) jet_Q2_0 = 0) :
    ∃ e : u.ring, e.val = w.e ∧ u.radial e ∈ u.coords.J^2 := by
  obtain ⟨r,hr,he⟩ := u.clearRest Tests.q_fits Tests.q_slots (u.base_slots hn d)
    (Tests.split_q _ h) (w.q_scaled u.hp d)
  have hlin : (8:Germ)*(1+w.v^2)*w.e = (-r - u.radial 0).val := by
    rw [Subalgebra.coe_sub,Subalgebra.coe_neg,u.radial_val,Subalgebra.coe_zero,he]
    unfold Tests.radial Polar.H
    ring
  obtain ⟨e,he'⟩ := u.solve 8 (by decide) (-r-u.radial 0) (by push_cast; exact hlin)
  refine ⟨e,he',?_⟩
  have hh : u.radial e = -r := by
    apply Subtype.ext
    rw [u.radial_val,he',Subalgebra.coe_neg,he]
    unfold Polar.H
    ring
  rw [hh]
  exact neg_mem hr

theorem profile (d : ℕ → ℂ) :
    ∃ z ∈ u.coords.J, (z : u.ring).val = w.c * Tests.profile (w.input d) := by
  let b := algebraMap ℂ u.ring (Tests.profile d)
  refine ⟨u.C*b,Ideal.mul_mem_right _ _ u.cu,?_⟩
  change w.c * algebraMap ℂ Germ _ = _
  unfold Tests.profile
  rw [map_add,map_mul,map_ofNat,map_mul,map_add,map_mul,map_mul,map_ofNat,map_ofNat]
  rfl

theorem angular_solution (hn : w.n ∈ u.ring) (d : ℕ → ℂ)
    (h : Cert.eval (w.input d) angularRow = 0) {e : u.ring} (he : e.val = w.e) :
    ∃ f : u.ring, f.val = w.f ∧ ∃ z ∈ u.coords.J, u.angular e f z ∈ u.coords.J^2 := by
  obtain ⟨r,hr,hh⟩ := u.clearRest Tests.c_fits Tests.c_slots (u.higher_slots hn d he)
    (Tests.split_c _ h) (w.c_scaled u.hp d)
  obtain ⟨z,hz,he'⟩ := u.profile d
  have hlin : (24:Germ)*(1+w.v^2)*w.f = (r + u.angular e 0 z).val := by
    rw [Subalgebra.coe_add,u.angular_val he,Subalgebra.coe_zero,hh,he']
    unfold Tests.angular Polar.crossTerm
    ring
  obtain ⟨f,hf⟩ := u.solve 24 (by decide) (r+u.angular e 0 z) (by push_cast; exact hlin)
  refine ⟨f,hf,z,hz,?_⟩
  have ha : u.angular e f z = -r := by
    apply Subtype.ext
    rw [u.angular_val he,hf,he',Subalgebra.coe_neg,hh]
    unfold Polar.crossTerm
    ring
  rw [ha]
  exact neg_mem hr

end

end QS.ParticularAlg.Fast.Branch.Signed

/-! Extract the required tangent equations before choosing any
closed point over J. All product reductions take place modulo J². -/

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

private theorem cancel {R : Type} [CommRing R] [Algebra ℂ R] (n : ℕ) (hn : n ≠ 0)
    {x : R} (h : (n:R)*x = 0) : x = 0 := by
  have he : (n:ℂ) • x = 0 := by rw [Algebra.smul_def,map_natCast,h]
  exact (smul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hn)

variable {w : Polar} (u : Signed w)

def q := Ideal.Quotient.mkₐ ℂ (u.coords.J^2)
def q₀ := Ideal.Quotient.mkₐ ℂ u.coords.J

theorem q_eq {x : u.ring} : u.q x = 0 ↔ x ∈ u.coords.J^2 := Ideal.Quotient.eq_zero_iff_mem
theorem q₀_eq {x : u.ring} : u.q₀ x = 0 ↔ x ∈ u.coords.J := Ideal.Quotient.eq_zero_iff_mem

theorem q_sub (x y : u.ring) : u.q (x-y) = u.q x-u.q y := map_sub u.q x y
theorem q₀_sub (x y : u.ring) : u.q₀ (x-y) = u.q₀ x-u.q₀ y := map_sub u.q₀ x y

theorem q_neg (x : u.ring) : u.q (-x) = -u.q x := map_neg u.q x
theorem q₀_neg (x : u.ring) : u.q₀ (-x) = -u.q₀ x := map_neg u.q₀ x

theorem prod {x y : u.ring} (hx : x ∈ u.coords.J) (hy : y ∈ u.coords.J) :
    u.q x*u.q y = 0 := by
  rw [← map_mul,u.q_eq,_root_.sq]
  exact Ideal.mul_mem_mul hx hy

theorem square {x : u.ring} (hx : x ∈ u.coords.J) : u.q x^2 = 0 := by
  rw [_root_.sq (u.q x),u.prod hx hx]

theorem first_l : u.q u.l = u.q u.A := by
  rw [l,u.q_sub,map_mul,u.prod u.bu u.vu,sub_zero]

theorem first_k : u.q u.k₂ = u.q u.Y := by
  rw [k₂,map_mul,map_add,map_one,map_pow,u.square u.vu,add_zero,mul_one]

def deltaA (e : u.ring) := e-u.l*u.A

theorem first_a {e : u.ring} (h : u.radial e ∈ u.coords.J^2) :
    4*u.deltaA e + (8*u.X+12*(u.A-1)+(u.Y+4)) ∈ u.coords.J^2 := by
  have he := u.q_eq.mpr h
  have h₁ := u.prod u.yu u.au
  have h₂ := u.prod u.yu u.xu
  have h₃ := u.prod u.xu u.au
  have h₄ := u.square u.au
  rw [← u.q_eq]
  apply cancel 2 (by decide)
  simp only [radial,Tests.radial,deltaA,map_mul,u.q_sub,map_add,map_pow,map_ofNat,map_one,
    u.first_l,u.first_k,u.square u.vu,u.square u.bu] at he h₁ h₂ h₃ h₄ ⊢
  linear_combination he - 2*h₁ + 6*h₂ + 4*h₃ - 24*h₄

theorem e_at_F {e : u.ring} (h : u.radial e ∈ u.coords.J^2) : u.q₀ e = 1 := by
  have he := u.q₀_eq.mpr (Ideal.pow_le_self (by decide : 2 ≠ 0) h)
  have ha := sub_eq_zero.mp (show u.q₀ u.A-1 = 0 by
    rw [← map_one u.q₀,← u.q₀_sub,u.q₀_eq]; exact u.au)
  have hy := u.q₀_eq.mpr u.yu
  rw [map_add,map_ofNat] at hy
  simp only [radial,Tests.radial,k₂,l,map_add,u.q₀_sub,map_pow,map_one,map_mul,map_ofNat,ha,
    u.q₀_eq.mpr u.xu,u.q₀_eq.mpr u.vu,u.q₀_eq.mpr u.bu] at he
  rw [← sub_eq_zero]
  apply cancel 8 (by decide)
  linear_combination he - 2*hy

private theorem reduce {x y z : u.ring} (hx : x ∈ u.coords.J) (hy : u.q₀ y = u.q₀ z) :
    u.q x*u.q y = u.q x*u.q z := by
  rw [← sub_eq_zero,← mul_sub,← u.q_sub]
  apply u.prod hx
  rw [← u.q₀_eq,u.q₀_sub,hy,sub_self]

private theorem reduce' {x y z : u.ring} (hx : x ∈ u.coords.J) (hy : u.q₀ y = u.q₀ z) :
    u.q y*u.q x = u.q z*u.q x := by
  rw [mul_comm, u.reduce hx hy,mul_comm]

private theorem c_first {e f : u.ring} (he : u.q₀ e = 1) :
    u.q (f+3*e*u.β+3*u.A*u.σ+3*u.A^2*u.β-u.β^3) =
      u.q f+6*u.q u.β+3*u.q u.σ := by
  have ha : u.q₀ u.A = u.q₀ 1 := by rw [← sub_eq_zero,← u.q₀_sub,u.q₀_eq]; exact u.au
  have he' : u.q₀ e = u.q₀ 1 := he.trans (map_one _).symm
  have h₂ : u.q₀ (u.A^2) = u.q₀ 1 := by rw [map_pow,ha,map_one,one_pow]
  rw [u.q_sub,map_add,map_add,map_add,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,
    map_pow u.q u.β,show u.q u.β^3 = u.q u.β^2*u.q u.β from pow_succ _ 2,u.square u.bu,zero_mul]
  have h₂' := u.reduce' u.bu h₂
  rw [map_pow] at h₂'
  rw [map_pow,mul_assoc,u.reduce' u.bu he',mul_assoc,u.reduce' u.su ha,
    mul_assoc,h₂',map_one,map_ofNat]
  ring


-- Four reductions and the polynomial identity on the signed ring.
set_option maxHeartbeats 600000 in
private theorem angular_jet {k l p v m t e z : u.ring}
    (hv : v ∈ u.coords.J) (hm : m ∈ u.coords.J) (ht : t ∈ u.coords.J)
    (hz : z ∈ u.coords.J) (hk : u.q₀ k = -4) (hl : u.q₀ l = 1) (hp : u.q₀ p = 2) :
    u.q (Tests.angular k l p v m t e z) =
      -24*u.q e - 144*u.q v - 48*u.q m - 48*u.q t := by
  let a := k*48*(1+l)-192*l+144*(l^2+p)
  let b := k*12-48*l+24*p
  let c := -(k*6)-48-24*l
  let d := k*l-8*l+4*(l^2+p)
  have ha : u.q₀ a = u.q₀ (-144) := by
    simp only [a,u.q₀_sub,map_add,map_mul,map_pow,map_ofNat,u.q₀_neg,map_one,hk,hl,hp]
    ring
  have hb : u.q₀ b = u.q₀ (-48) := by
    simp only [b,u.q₀_sub,map_add,map_mul,map_ofNat,u.q₀_neg,hk,hl,hp]
    ring
  have hc : u.q₀ c = u.q₀ (-48) := by
    simp only [c,u.q₀_sub,map_mul,map_ofNat,u.q₀_neg,hk,hl]
    ring
  have hd : u.q₀ d = u.q₀ 0 := by
    simp only [d,u.q₀_sub,map_add,map_mul,map_pow,map_ofNat,map_zero,hk,hl,hp]
    ring
  have id : Tests.angular k l p v m t e z =
      -24*(1+v^2)*e + v*a + m*b + t*c + z*d := by
    unfold Tests.angular a b c d
    ring
  rw [id,map_add,map_add,map_add,map_add,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,
    u.reduce hv ha,u.reduce hm hb,u.reduce ht hc,u.reduce hz hd]
  simp only [map_add,map_pow,map_ofNat,u.q_neg,map_one,map_zero,u.square hv]
  ring

theorem first_s {e f z : u.ring} (he : u.q₀ e = 1) (hz : z ∈ u.coords.J)
    (h : u.angular e f z ∈ u.coords.J^2) :
    f-2*u.l*u.σ + (12*u.v+12*u.β+7*u.σ) ∈ u.coords.J^2 := by
  let H := e+u.A^2-u.β^2
  let N := u.σ+2*u.A*u.β
  have ha : u.q₀ u.A = 1 := by
    rw [← map_one u.q₀,← sub_eq_zero,← u.q₀_sub,u.q₀_eq]; exact u.au
  have hy := u.q₀_eq.mpr u.yu
  rw [map_add,map_ofNat] at hy
  have hk : u.q₀ u.k₂ = -4 := by
    rw [k₂,map_mul,map_add,map_one,map_pow,u.q₀_eq.mpr u.vu]
    linear_combination hy
  have hl : u.q₀ u.l = 1 := by rw [l,u.q₀_sub,map_mul,u.q₀_eq.mpr u.vu,mul_zero,sub_zero,ha]
  have hh : u.q₀ H = 2 := by
    rw [u.q₀_sub,map_add,map_pow,map_pow,he,ha,u.q₀_eq.mpr u.bu]
    ring
  have hp : u.q₀ (H-N*u.v) = 2 := by
    rw [u.q₀_sub,map_mul,u.q₀_eq.mpr u.vu,mul_zero,sub_zero,hh]
  have ht : H*u.v+N ∈ u.coords.J :=
    add_mem (Ideal.mul_mem_left _ _ u.vu) (add_mem u.su (Ideal.mul_mem_left _ _ u.bu))
  have hc := u.q_eq.mpr h
  unfold angular at hc
  rw [u.angular_jet u.vu u.mu ht hz hk hl hp,u.c_first he] at hc
  have ha' := ha.trans (map_one u.q₀).symm
  have hh' := hh.trans (map_ofNat u.q₀ 2).symm
  change -24*_-144*_ - 48*u.q (u.A*u.v+u.β) - 48*u.q (H*u.v+(u.σ+2*u.A*u.β)) = 0 at hc
  simp only [map_add,map_mul,u.reduce' u.vu ha',u.reduce' u.vu hh',map_one,map_ofNat] at hc
  rw [mul_assoc (2:_) (u.q u.A),u.reduce' u.bu ha',map_one] at hc
  rw [← u.q_eq]
  apply cancel 24 (by decide)
  simp only [u.q_sub,map_mul,map_add,map_ofNat]
  rw [mul_assoc (2:_) (u.q u.l),u.reduce' u.su (hl.trans (map_one u.q₀).symm),map_one]
  linear_combination -hc

end

end QS.ParticularAlg.Fast.Branch.Signed

/-! The polar field on the p chart is regular at all nine
generators. It has exactly the required linearization at F. -/

namespace QS.ParticularAlg.Fast.Branch.Signed

open Pressure

noncomputable section

variable {w : Polar} (u : Signed w)

def deltaX (n : u.ring) :=
  u.X^2 + u.C^2*(-(u.C*u.R)^4*n^2+n^2) + 2*(u.C*u.R)^2*n*(u.C*u.v)-u.l*u.X

theorem Xval (n : u.ring) (hn : n.val = w.n) : (u.deltaX n).val = w.D w.x := by
  simp only [deltaX,Subalgebra.coe_sub,Subalgebra.coe_add,Subalgebra.coe_mul,
    Subalgebra.coe_neg,Subalgebra.coe_pow,hn,u.v_val,u.l_val]
  rw [Polar.x,w.D.leibniz,smul_eq_mul,smul_eq_mul,w.dc u.hp,w.apply w.X,w.dx,Tilt.W,u.ik]
  change (w.X*w.c)^2 + w.c^2*(-(w.c*w.r)^4*w.n^2+w.n^2) +
    2*(w.c*w.r)^2*w.n*(w.c*w.v) - w.L*(w.X*w.c) = _
  unfold Polar.L Polar.v
  ring

theorem first_x (n : u.ring) : u.deltaX n + u.X ∈ u.coords.J^2 := by
  have he := u.prod u.au u.xu
  rw [u.q_sub,map_one] at he
  rw [← u.q_eq]
  simp only [deltaX,map_add,u.q_sub,map_mul,map_pow,u.q_neg,map_ofNat,u.first_l,
    u.square u.xu,u.square u.cu,u.prod u.cu u.vu]
  linear_combination -he

def deltaS (f : u.ring) := -u.j₀*(f-2*u.l*u.σ)

theorem Sval (f : u.ring) (hf : f.val = w.f) : (u.deltaS f).val = w.D u.s := by
  simp only [deltaS,Subalgebra.coe_mul,Subalgebra.coe_neg,Subalgebra.coe_sub,
    u.σ_val,u.l_val,hf]
  rw [s,w.D.leibniz,J,map_neg,w.D.map_algebraMap,neg_zero,smul_zero,add_zero,smul_eq_mul,
    w.ds u.hp]
  rfl

theorem first_signed {e f z : u.ring} (hr : u.radial e ∈ u.coords.J^2)
    (hz : z ∈ u.coords.J) (ha : u.angular e f z ∈ u.coords.J^2) :
    u.deltaS f + (-12*u.T+12*u.B+7*u.S) ∈ u.coords.J^2 := by
  have h := u.first_s (u.e_at_F hr) hz ha
  have hj : u.j₀^2 = -1 := Subtype.ext u.sign
  have id : u.deltaS f + (-12*u.T+12*u.B+7*u.S) =
      -u.j₀ * (f-2*u.l*u.σ + (12*u.v+12*u.β+7*u.σ)) := by
    unfold deltaS v β σ
    linear_combination (-12*u.T+12*u.B+7*u.S)*hj
  rw [id]
  exact Ideal.mul_mem_left _ _ h

include u in
theorem Ival : w.i^2 * w.D w.x = w.D w.i := by
  have hi : w.i*(1-w.x) = 1 := inv_mul_cancel₀ (w.shift u.hp)
  have hh := congrArg w.D hi
  rw [w.D.leibniz,map_sub,w.D.map_one_eq_zero,smul_eq_mul,smul_eq_mul] at hh
  linear_combination w.D w.i*hi - w.i*hh

/-- Keep the coefficientwise module structure of Laurent series
on the ambient side. Only multiplication is needed to restrict. -/
def chartD (w : Polar) (R : Subalgebra ℂ Germ) (h : ∀ x ∈ R, w.D x ∈ R) :
    Derivation ℂ R R where
  toFun x := ⟨w.D x,h x x.property⟩
  map_add' x y := Subtype.ext (map_add w.D x.val y.val)
  map_smul' c x := by
    apply Subtype.ext
    change w.D (↑(c • x)) = (↑(c • (⟨w.D x,h x x.property⟩ : R)) : Germ)
    rw [Algebra.smul_def,Algebra.smul_def]
    change w.D (algebraMap ℂ Germ c * x.val) = algebraMap ℂ Germ c * w.D x.val
    rw [w.D.leibniz,w.D.map_algebraMap,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := Subtype.ext (w.D.map_one_eq_zero)
  leibniz' x y := Subtype.ext (by
    change w.D (x.val*y.val) = x.val*w.D y.val+y.val*w.D x.val
    rw [w.D.leibniz,smul_eq_mul,smul_eq_mul])

theorem closedOn (w : Polar) {R : Subalgebra ℂ Germ} {S : Set Germ}
    (hg : R = Algebra.adjoin ℂ S) (h : ∀ x ∈ S, w.D x ∈ R) : ∀ x ∈ R, w.D x ∈ R := by
  subst R
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => rw [w.D.map_algebraMap]; exact zero_mem _
  | add _ _ _ _ ih jh => rw [map_add]; exact add_mem ih jh
  | mul _ _ hx hy ih jh =>
    rw [w.D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx jh) (mul_mem hy ih)

theorem stable {e f : u.ring} (he : e.val = w.e) (hf : f.val = w.f) (hn : w.n ∈ u.ring) :
    ∀ x ∈ u.ring, w.D x ∈ u.ring := by
  have hx : w.D w.x ∈ u.ring := u.Xval ⟨w.n,hn⟩ rfl ▸ (u.deltaX ⟨w.n,hn⟩).property
  have hl : w.L ∈ u.ring := u.l_val ▸ u.l.property
  apply closedOn w (show u.ring = Algebra.adjoin ℂ u.gens from rfl)
  intro x h
  simp only [gens,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hx
  · rw [u.dt]
    exact mul_mem u.B.property (sub_mem (pow_mem u.T.property 2) (one_mem _))
  · rw [w.da u.hp,← he]
    exact sub_mem e.property (mul_mem hl u.A.property)
  · rw [u.db,u.rate]
    exact sub_mem u.S.property (mul_mem hl u.B.property)
  · rw [← u.Sval f hf]
    exact (u.deltaS f).property
  · rw [w.dy u.hp]
    exact (2*(1-u.X-u.A)*u.Y).property
  · rw [w.dc u.hp]
    exact mul_mem (neg_mem hl) u.C.property
  · rw [w.dr u.hp]
    exact mul_mem (sub_mem hl (sub_mem (one_mem _) u.X.property)) u.R.property
  · rw [← u.Ival]
    exact mul_mem (pow_mem u.I.property 2) hx

theorem flow (h : ∀ x ∈ u.ring, w.D x ∈ u.ring)
    {e f z : u.ring} (he : e.val = w.e) (hf : f.val = w.f) (hn : w.n ∈ u.ring)
    (hr : u.radial e ∈ u.coords.J^2)
    (hz : z ∈ u.coords.J) (ha : u.angular e f z ∈ u.coords.J^2) :
    u.coords.Flow (chartD w u.ring h) := by
  let δ := chartD w u.ring h
  refine ⟨?_,Subtype.ext u.dt,?_,Subtype.ext u.db,?_,Subtype.ext (w.dy u.hp),?_,?_⟩
  · have hx : δ u.X = u.deltaX ⟨w.n,hn⟩ := Subtype.ext (u.Xval _ rfl).symm
    change δ u.X + u.X ∈ u.coords.J^2
    rw [hx]
    exact u.first_x _
  · have hd : δ u.A = u.deltaA e := by
      apply Subtype.ext
      change w.D w.a = (u.deltaA e).val
      rw [deltaA,Subalgebra.coe_sub,Subalgebra.coe_mul,he,u.l_val,w.da u.hp]
      rfl
    change 4*δ u.A + _ ∈ _
    rw [hd]
    exact u.first_a hr
  · have hd : δ u.S = u.deltaS f := Subtype.ext (u.Sval f hf).symm
    change δ u.S + _ ∈ _
    rw [hd]
    exact u.first_signed hr hz ha
  · apply Subtype.ext
    change w.D w.c = -(w.a-u.b*u.t)*w.c
    rw [u.rate,w.dc u.hp]
  · apply Subtype.ext
    change w.D w.r = (w.a-u.b*u.t-(1-w.x))*w.r
    rw [u.rate,w.dr u.hp]


variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}

theorem invariant (h : Chart d J s) (u : Signed (polar h)) :
    ∃ hD : ∀ x ∈ u.ring, (polar h).D x ∈ u.ring,
      u.coords.Flow (chartD (polar h) u.ring hD) := by
  have hn : (polar h).n ∈ u.ring := u.ring.algebraMap_mem (d.profiles.n : ℂ)
  obtain ⟨hq,ha⟩ := lift_rows h.regular h.center h.particular h.rows
  obtain ⟨e,he,hr⟩ := u.radial_solution hn (constants d s) hq
  obtain ⟨f,hf,z,hz,h₀⟩ := u.angular_solution hn (constants d s) ha he
  exact ⟨u.stable he hf hn,u.flow _ he hf hn hr hz h₀⟩

def chartLift (u : Signed (polar h)) (hD : ∀ x ∈ u.ring, (polar h).D x ∈ u.ring) :
    Coordinates.Lift d s u.coords (chartD (polar h) u.ring hD) where
  ι := u.ring.val
  inj := Subtype.val_injective
  j := u.j
  sign := u.sq
  r := div_mul_cancel₀ _ (polar h).hk.ne_zero
  c := (polar h).cp u.hp
  x := mul_comm _ _
  t := by
    change u.J * ((polar h).T * (polar h).c) = u.J * (polar h).c * (polar h).T
    ring
  deriv := fun a => (polar h).apply a.val

end

end QS.ParticularAlg.Fast.Branch.Signed
