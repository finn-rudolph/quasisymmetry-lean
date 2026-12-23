module

public import QS.Proofs.AlgFastBranchNormalize
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Solve the signed pressure rows on the horizon chart and
restrict them to c=ℓ=0. The symbols qForm, sForm are the signed
remainders after removing 8δa and 24δs. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

open Pressure

noncomputable section

section Polynomials

variable {A : Type} [CommRing A]

def qForm (x t a b y d : A) :=
  8*(a-b*t)*a+16*a^2-16*a-4*x*(a+1)+y*(2*(a-b*t)-6*x+d*x^2)

def sForm (x t a b s y d a' : A) :=
  let L := a-b*t
  let e := a'+L*a
  let H := e+a^2+b^2
  let N := s+2*a*b
  let M := b-a*t
  48*L*s + y*(18*d*t*x^2+48*t*(1+L)-12*M+6*x*M+6*(N-H*t)-132*t*x) +
    24*(3*e*b+3*a*s+3*a^2*b+b^3) - 24*(b*H-a*N) + 96*t*(e+2*a^2) +
    48*(L*b+N) - (192*t*a+x*(120*t*a-84*M)-60*(b*x^2+N*x)+t*(48*x+60*x^2))

end Polynomials

variable {w : Polar} (u : Signed w)

def d₀ (d : ℕ → ℂ) : u.horizon := algebraMap ℂ _ (Symbols.Form.value d Symbols.profile)

theorem profile_val (d : ℕ → ℂ) : (u.d₀ d).val = w.profileVal d := by
  change algebraMap ℂ Germ _ = _
  simp only [Symbols.profile,Symbols.Form.value,Symbols.Form.scale,Polar.profileVal,
    Polar.input,Tilt.initial,Tilt.input,map_sub,map_mul,map_add,map_intCast]

theorem q_form (d : ℕ → ℂ) :
    8*w.D w.a + (qForm u.x₀ u.t₀ u.a₀ u.b₀ u.y₀ (u.d₀ d)).val =
      w.qVal d + w.c*(4*w.ell*w.n*(w.B+3*w.v)) := by
  simp only [qForm,Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_pow,Subalgebra.coe_sub,
    u.profile_val]
  change 8*w.D w.a + qForm w.x u.t w.a u.b w.Y (w.profileVal d) = _
  rw [w.da u.hp,qForm,u.rate,Polar.qVal,Polar.shapeVal,Polar.L]
  ring

theorem s_form (d : ℕ → ℂ) {a' : u.horizon} (ha : a'.val = w.D w.a) :
    24*w.D u.s + (sForm u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ (u.d₀ d) a').val =
      u.J * (w.spinVal d - w.c*(w.iVal+w.pVal d)) := by
  have ht : w.v = -u.J*u.t := by unfold t; linear_combination w.v*u.sign
  have hb : w.B = u.J*u.b := by unfold b; linear_combination w.B*u.sign
  have hs : w.S = u.J*u.s := by unfold s; linear_combination w.S*u.sign
  have he : w.D u.s = -u.J*w.f-2*(w.a-u.b*u.t)*u.s := by
    rw [s,w.D.leibniz, J,map_neg,w.D.map_algebraMap,neg_zero,smul_zero,add_zero,
      smul_eq_mul,w.ds u.hp,Polar.L,u.rate]
    ring
  have hl : w.L = w.a-u.b*u.t := by rw [u.rate]; rfl
  have hh : w.H = w.e+w.a^2+u.b^2 := by
    rw [Polar.H,hb,mul_pow,u.sign]; ring
  have hN : w.N = u.J*(u.s+2*w.a*u.b) := by rw [Polar.N,hb,hs]; ring
  have hf : w.crossTerm = w.f+u.J*(3*w.e*u.b+3*w.a*u.s+3*w.a^2*u.b+u.b^3) := by
    rw [Polar.crossTerm,hb,hs,mul_pow,pow_succ u.J 2,u.sign]
    ring
  simp only [sForm,Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_pow,Subalgebra.coe_sub,
    u.profile_val,ha]
  change 24*w.D u.s + sForm w.x u.t w.a u.b u.s w.Y (w.profileVal d) (w.D w.a) = _
  rw [sForm,w.da u.hp,he,Polar.spinVal,add_sub_cancel_right,Polar.kVal,Polar.cVal,
    Polar.U,Polar.M,hl,hf,hh,hN,ht,hb]
  have h := congrArg (fun z => (sForm w.x u.t w.a u.b u.s w.Y (w.profileVal d)
      (w.e-(w.a-u.b*u.t)*w.a) - 48*(w.a-u.b*u.t)*u.s)*z) u.sign
  dsimp only [sForm] at h
  linear_combination h

def Vanish (z : Germ) := ∃ i ∈ u.horizon, ∃ j ∈ u.horizon, z = w.c*i+w.ell*j

theorem Vanish.solve {u : Signed w} {a : Germ} {z : u.horizon} {n : ℕ} (hn : n ≠ 0)
    (h : u.Vanish (n*a+z.val)) : a ∈ u.horizon := by
  obtain ⟨i,hi,j,hj,h⟩ := h
  have he : (n:Germ)*a ∈ u.horizon := by
    rw [eq_sub_of_add_eq h]
    exact sub_mem (add_mem (mul_mem u.c₀.property hi) (mul_mem u.ℓ.property hj)) z.property
  have hh := mul_mem (u.horizon.algebraMap_mem (n:ℂ)⁻¹) he
  have heq : algebraMap ℂ Germ (n:ℂ)⁻¹ * (n:Germ) = 1 := by
    rw [← map_natCast (algebraMap ℂ Germ) n,← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),map_one]
  rwa [← mul_assoc,heq,one_mul] at hh

theorem Vanish.get {u : Signed w} {z : u.horizon} (h : u.Vanish z.val) :
    ∃ i j : u.horizon, z = u.c₀*i+u.ℓ*j := by
  obtain ⟨i,hi,j,hj,h⟩ := h
  exact ⟨⟨i,hi⟩,⟨j,hj⟩,Subtype.ext h⟩

theorem q_zero (hn : w.n ∈ u.horizon) (d : ℕ → ℂ)
    (hq : Cert.eval (w.input d) RowLift.jet_Q2_0 = 0) :
    u.Vanish (8*w.D w.a + (qForm u.x₀ u.t₀ u.a₀ u.b₀ u.y₀ (u.d₀ d)).val) := by
  obtain ⟨a,ha,b,hb,eq⟩ := w.cut d u hn hq
  rw [u.q_form d,eq]
  refine ⟨a+4*w.ell*w.n*(w.B+3*w.v),add_mem ha (mul_mem
    (mul_mem (mul_mem (ofNat_mem _ _) u.ℓ.property) hn)
    (add_mem u.hB (mul_mem (ofNat_mem _ _) u.hv))),b,hb,?_⟩
  ring

theorem e_regular {a' : u.horizon} (ha : a'.val = w.D w.a) : w.e ∈ u.horizon := by
  have he : w.e = a'.val+w.L*w.a := by rw [ha,w.da u.hp,sub_add_cancel]
  rw [he]
  exact add_mem a'.property (mul_mem (sub_mem u.a₀.property (mul_mem u.hB u.hv)) u.a₀.property)

theorem tail_regular (hn : w.n ∈ u.horizon) (d : ℕ → ℂ) (he : w.e ∈ u.horizon) :
    w.iVal+w.pVal d ∈ u.horizon := by
  have ha : w.a ∈ u.horizon := u.a₀.property
  have hv := u.hv
  have hb := u.hB
  have h₁ : w.input d 35 ∈ u.horizon := u.horizon.algebraMap_mem _
  have h₂ : w.input d 3 ∈ u.horizon := u.horizon.algebraMap_mem _
  have h₃ : w.input d 27 ∈ u.horizon := u.horizon.algebraMap_mem _
  have h₄ : w.input d 37 ∈ u.horizon := u.horizon.algebraMap_mem _
  let L : u.horizon := ⟨w.L,sub_mem ha (mul_mem hb hv)⟩
  let e : u.horizon := ⟨w.e,he⟩
  let H : u.horizon := ⟨w.H,sub_mem (add_mem he (pow_mem ha 2)) (pow_mem hb 2)⟩
  let a := u.a₀
  let x := u.x₀
  let v : u.horizon := ⟨w.v,hv⟩
  let B : u.horizon := ⟨w.B,hb⟩
  let n : u.horizon := ⟨w.n,hn⟩
  let i := u.ℓ*n*(92*(a^2+B^2)+116*H+84*L-568*a+
    764*x*a+(312-264*v^2+648*x^2-676*x))
  let sh := 8*(e+2*a^2)-16*a-4*x*(a+1)
  let C : u.horizon := ⟨w.input d 35,h₁⟩
  let p := (6*C+(⟨w.input d 3,h₂⟩ : u.horizon)*
    (6*(⟨w.input d 27,h₃⟩ : u.horizon)+3*(⟨w.input d 37,h₄⟩ : u.horizon)))*sh-C*(192*a*x+120*x^2)
  exact (i+p).property

theorem s_zero (hn : w.n ∈ u.horizon) (d : ℕ → ℂ)
    (hc : Cert.eval (w.input d) Symbols.angularRow = 0)
    {a' : u.horizon} (ha : a'.val = w.D w.a) :
    u.Vanish (24*w.D u.s + (sForm u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ (u.d₀ d) a').val) := by
  have he := u.e_regular ha
  obtain ⟨a,hi,b,hj,eq⟩ := w.spin_cut d u hn he hc
  have hJ : u.J ∈ u.horizon := u.horizon.algebraMap_mem _
  rw [u.s_form d ha,eq]
  refine ⟨u.J*(a-(w.iVal+w.pVal d)),mul_mem hJ (sub_mem hi (u.tail_regular hn d he)),
    u.J*b,mul_mem hJ hj,?_⟩
  ring

section Chart

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {u : Signed (polar h)}

theorem accelerations (u : Signed (polar h)) :
    (polar h).D (polar h).a ∈ u.horizon ∧ (polar h).D u.s ∈ u.horizon := by
  have hn : (polar h).n ∈ u.horizon := u.horizon.algebraMap_mem (d.profiles.n : ℂ)
  obtain ⟨hq,hc⟩ := lift_rows h.regular h.center h.particular h.rows
  have ha := Vanish.solve (n := 8) (by decide) (u.q_zero hn (constants d s) hq)
  exact ⟨ha,Vanish.solve (n := 24) (by decide) (u.s_zero hn (constants d s) hc
    (a' := ⟨_,ha⟩) rfl)⟩

theorem restrictions (f : u.Regular) :
    ∃ D i j k l : u.horizon,
      8*f.δ u.a₀ + qForm u.x₀ u.t₀ u.a₀ u.b₀ u.y₀ D = u.c₀*i+u.ℓ*j ∧
      24*f.δ u.s₀ + sForm u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ D (f.δ u.a₀) = u.c₀*k+u.ℓ*l := by
  obtain ⟨hq,hc⟩ := lift_rows h.regular h.center h.particular h.rows
  let D := u.d₀ (constants d s)
  obtain ⟨i,j,hi⟩ := Vanish.get (z := 8*f.δ u.a₀ + qForm u.x₀ u.t₀ u.a₀ u.b₀ u.y₀ D)
    (u.q_zero f.n (constants d s) hq)
  obtain ⟨k,l,hk⟩ := Vanish.get (z :=
    24*f.δ u.s₀+sForm u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ D (f.δ u.a₀))
    (u.s_zero f.n (constants d s) hc (a' := f.δ u.a₀) rfl)
  exact ⟨D,i,j,k,l,hi,hk⟩

end Chart

end

end QS.ParticularAlg.Fast.Branch.Signed
