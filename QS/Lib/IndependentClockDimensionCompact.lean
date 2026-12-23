module

public import QS.Lib.IndependentClockDimensionNormal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Compact equations over a differential valuation ring. Discarded
terms carry a factor e², or a factor e times a normal variable in
the scalar constraint. -/

@[expose] public section

namespace QS.IndependentClock.Direction

variable {R K : Type*} [CommRing R] [Field K] [CharZero K]

def angle (t b : R) := (b+2*t)^2-2*(1+t^2)

structure Compact (D : Derivation ℤ R R) (e t a b l x n i : R) : Prop where
  de : D e = (t*b-a)*e
  dt : D t = (1+t^2)*b
  db : D b = l+(-2-a+t*b)*b
  da : ∃ u, 2*D a = 2*a*(2-3*a+t*b)+e*((a+1)*x+(3*t+b)*n)+e^2*u
  dl : ∃ u, 2*D l = 2*(-6*a+2*t*b)*l+
    e*((-13*t*a-12*a*b+b-5*l)*x+(26-10*t^2-9*t*b-2*a^2-21*a-4*b^2)*n)+e^2*u
  dx : ∃ u, D x = 2*t*n+e*u
  dn : ∃ u, D n = -2*n+e*u
  di : D i = 0
  eqn : ∃ u v w, 4*quartic t a b l+
    e*(row t b 0 0 0 x n i+a*u+l*v)+e^2*w = 0

variable {D : Derivation ℤ R R} {δ : Derivation ℤ K K} {π : R →+* K}
  {e t a b l x n i : R}

structure Fiber (D : Derivation ℤ R R) (δ : Derivation ℤ K K)
    (π : R →+* K) (e t n : R) : Prop where
  maps : ∀ x, δ (π x) = π (D x)
  zero : π e = 0
  norm : 1+(π t)^2 ≠ 0
  real : 117*(π t)^2+145 ≠ 0
  nz : π n ≠ 0

namespace Compact

variable (h : Compact D e t a b l x n i) (p : Fiber D δ π e t n)

include h

theorem dc : D (angle t b) = 2*t*b*angle t b+2*(b+2*t)*(l-a*b) := by
  have h₂ : D 2 = 0 := by simpa using D.map_natCast 2
  simp only [angle,map_sub,map_add,sq,Derivation.map_one_eq_zero,Derivation.leibniz,
    smul_eq_mul,h₂,h.dt,h.db]
  ring

include p

theorem principal : Principal δ (π t) (π a) (π b) (π l) := by
  refine ⟨p.norm,p.real,?_,?_,?_,?_,?_⟩
  · simp only [p.maps,h.dt,map_mul,map_add,map_one,map_pow]
  · obtain ⟨u,hu⟩ := h.da
    have hh := congrArg π hu
    simp only [map_add,map_mul,map_sub,map_pow,map_one,map_ofNat,p.zero,zero_mul,add_zero,
      zero_pow (by decide : 2 ≠ 0)] at hh
    rw [p.maps]
    linear_combination hh/2
  · simp only [p.maps,h.db,map_mul,map_add,map_neg,map_sub,map_ofNat]
  · obtain ⟨u,hu⟩ := h.dl
    have hh := congrArg π hu
    simp only [map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat,p.zero,zero_mul,
      add_zero,zero_pow (by decide : 2 ≠ 0)] at hh
    rw [p.maps]
    linear_combination hh/2
  · obtain ⟨u,v,w,hw⟩ := h.eqn
    have hh := congrArg π hw
    unfold quartic constant coeff linear at hh ⊢
    simp only [map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat,p.zero,zero_mul,map_zero,
      add_zero,zero_pow (by decide : 2 ≠ 0)] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

variable [IsDomain R] {r μ A L C E : R}

structure Scale (D : Derivation ℤ R R) (t b a l e r μ A L C E : R) : Prop where
  nz : r ≠ 0
  dr : D r = r*μ
  ha : a = r*A
  hl : l = r*L
  hc : angle t b = r*C
  he : e = r*E

variable (s : Scale D t b a l e r μ A L C E)
include s

omit [CharZero K] in
theorem normalized_a (ha : π a = 0) :
    2*(δ (π A)+π μ*π A) = 2*(2+π t*π b)*π A+π E*π x+
      (3*π t+π b)*(π E*π n) := by
  obtain ⟨u,hu⟩ := h.da
  have h₁ : 2*(D A+μ*A) = 2*A*(2-3*a+t*b)+E*((a+1)*x+(3*t+b)*n)+e*E*u := by
    apply mul_left_cancel₀ s.nz
    rw [s.ha,s.he,Derivation.leibniz,smul_eq_mul,smul_eq_mul,s.dr] at hu
    rw [s.ha,s.he]
    linear_combination hu
  have hh := congrArg π h₁
  simp only [map_add,map_mul,map_sub,map_ofNat,map_one,p.zero,ha] at hh
  rw [p.maps]
  linear_combination hh

omit [CharZero K] in
theorem normalized_l (ha : π a = 0) (hl : π l = 0) :
    2*(δ (π L)+π μ*π L) = 4*π t*π b*π L+π b*(π E*π x)+
      (26-10*(π t)^2-9*π t*π b-4*(π b)^2)*(π E*π n) := by
  obtain ⟨u,hu⟩ := h.dl
  have h₁ : 2*(D L+μ*L) = 2*(-6*a+2*t*b)*L+
      E*((-13*t*a-12*a*b+b-5*l)*x+(26-10*t^2-9*t*b-2*a^2-21*a-4*b^2)*n)+e*E*u := by
    apply mul_left_cancel₀ s.nz
    rw [s.hl,s.he,Derivation.leibniz,smul_eq_mul,smul_eq_mul,s.dr] at hu
    rw [s.hl,s.he]
    linear_combination hu
  have hh := congrArg π h₁
  simp only [map_add,map_mul,map_sub,map_ofNat,map_neg,map_pow,p.zero,ha,hl] at hh
  rw [p.maps]
  linear_combination hh

omit [CharZero K] in
theorem normalized_c :
    δ (π C)+π μ*π C = 2*π t*π b*π C+2*(π b+2*π t)*(π L-π A*π b) := by
  have h₁ : D C+μ*C = 2*t*b*C+2*(b+2*t)*(L-A*b) := by
    apply mul_left_cancel₀ s.nz
    have hu := h.dc
    rw [s.hc,s.ha,s.hl,Derivation.leibniz,smul_eq_mul,smul_eq_mul,s.dr] at hu
    linear_combination hu
  rw [p.maps]
  simpa only [map_add,map_mul,map_sub,map_ofNat] using congrArg π h₁

omit [CharZero K] in
theorem normalized_e (ha : π a = 0) :
    δ (π E)+π μ*π E = π t*π b*π E := by
  have h₁ : D E+μ*E = (t*b-a)*E := by
    apply mul_left_cancel₀ s.nz
    have hu := h.de
    rw [s.he,Derivation.leibniz,smul_eq_mul,smul_eq_mul,s.dr] at hu
    linear_combination hu
  rw [p.maps]
  simpa only [map_add,map_mul,map_sub,ha,sub_zero] using congrArg π h₁

omit h p s [IsDomain R] in
theorem split :
    4*quartic t a b l = row t b a l (angle t b) 0 0 0+
      a^2*(-4*a+16*a^2+64*t^2+44*t*b)+28*a*t*l+4*l^2 := by
  unfold quartic constant coeff linear row angle
  ring

omit [CharZero K] in
theorem normalized_row (ha : π a = 0) (hl : π l = 0) :
    row (π t) (π b) (π A) (π L) (π C) (π E*π x) (π E*π n) (π E*π i) = 0 := by
  obtain ⟨u,v,w,hw⟩ := h.eqn
  have h₁ : row t b A L C (E*x) (E*n) (E*i)+
      A*a*(-4*a+16*a^2+64*t^2+44*t*b)+28*A*t*l+4*L*l+
      E*(a*u+l*v)+e*E*w = 0 := by
    apply mul_left_cancel₀ s.nz
    rw [split,s.hc,s.ha,s.hl,s.he] at hw
    rw [s.ha,s.hl,s.he]
    unfold row at hw ⊢
    linear_combination hw
  have hh := congrArg π h₁
  unfold row at hh ⊢
  simp only [map_add,map_mul,map_sub,map_ofNat,map_neg,map_pow,map_zero,p.zero,ha,hl,
    mul_zero,zero_mul,add_zero] at hh
  exact hh

theorem normalized (ha : π a = 0) (hl : π l = 0)
    (hc : (π b+2*π t)^2 = 2*(1+(π t)^2)) :
    Normal δ (π t) (π b) (π μ) (π A) (π L) (π C) (π E*π x) (π E*π n) (π E*π i) := by
  have he := h.normalized_e p s ha
  refine ⟨hc,(h.principal p).dt,?_,h.normalized_a p s ha,h.normalized_l p s ha hl,
    h.normalized_c p s,?_,?_,?_,h.normalized_row p s ha hl⟩
  · simpa only [ha,hl,sub_zero,zero_add] using (h.principal p).db
  · obtain ⟨u,hu⟩ := h.dx
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,p.maps x,hu]
    simp only [map_add,map_mul,map_ofNat,p.zero,zero_mul,add_zero]
    linear_combination π x*he
  · obtain ⟨u,hu⟩ := h.dn
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,p.maps n,hu]
    simp only [map_add,map_mul,map_ofNat,map_neg,p.zero,zero_mul,add_zero]
    linear_combination π n*he
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,p.maps i,h.di,map_zero]
    linear_combination π i*he

theorem impossible (hor : ∃ o, AtPole.Horizon δ o)
    (hn : π A ≠ 0 ∨ π L ≠ 0 ∨ π C ≠ 0 ∨ π E ≠ 0) : False := by
  obtain ⟨o,ho⟩ := hor
  have q := h.principal p
  obtain ⟨ha,hl,hc⟩ := q.conic ho
  obtain ⟨T,hT,ht,hb⟩ := q.angular ho
  obtain ⟨h₁,h₂⟩ := (h.normalized p s ha hl hc).vanish ho hT ht hb
  have hz := (mul_eq_zero.mp h₁).resolve_right p.nz
  obtain ⟨h₃,h₄,h₅⟩ := h₂ (by rw [hz,zero_mul]) (by rw [hz,zero_mul])
  simp [hz,h₃,h₄,h₅] at hn

end Compact
end QS.IndependentClock.Direction
