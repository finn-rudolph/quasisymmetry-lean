module

public import QS.Lib.ParticularPlaceSubstitute
import QS.Lib.CertSum

/-! Elementary elimination steps for the sinusoid in the spin argument.
A step is just a linear combination of two equations. No leading
coefficient is inverted. Its only removable factors are listed below.
The modules `QS.Data.PlaceMixtureEnd0`, `QS.Data.PlaceMixtureEnd1` and `QS.Data.PlaceMixtureEnd2`
contain the tables and the closed sum checks. -/

@[expose] public section

namespace QS.PressurePlace.SpinEnd

open Formula Cert Face

noncomputable section

def point (v m w : ℂ) : ℕ → ℂ
  | 0 => v
  | 1 => m
  | 2 => w
  | _ => 0

structure Guard (generic : Bool) (v m : ℂ) : Prop where
  nv : v ≠ 0
  nm : m ≠ 0
  v1 : v ≠ 1
  extra : generic = true → 4*v-1 ≠ 0 ∧ 2*v-1 ≠ 0

def lin (b : ℤ) := add (mul (c b) (x 0)) (c (-1))

def factors (generic : Bool) (k : ℤ) (i j l r s : ℕ) :=
  let g := mul (mul (power (x 0) i) (power (x 1) j)) (power (lin 1) l)
  let e := if generic then mul (power (lin 4) r) (power (lin 2) s) else c 1
  mul (c k) (mul g e)

structure Step where
  left : CPoly
  right : CPoly
  k : ℤ
  i : ℕ
  j : ℕ
  l : ℕ
  r : ℕ
  s : ℕ

def Step.test (t : Step) (generic : Bool) (p q f : CPoly) : Bool :=
  let g := factors generic t.k t.i t.j t.l t.r t.s
  decide (t.k ≠ 0) && g.safe && checkSum [(p,t.left),(q,t.right),(f,g.poly)]

variable {g : Bool} {v m w : ℂ}

theorem nonzero (h : Guard g v m) {k : ℤ} (hk : k ≠ 0) (i j l r s : ℕ) :
    (factors g k i j l r s).val (point v m w) ≠ 0 := by
  have hn : v-1 ≠ 0 := sub_ne_zero.mpr h.v1
  cases g
  · simp [factors,lin,val,val_power,point,h.nv,h.nm,hk,← sub_eq_add_neg,hn]
  · obtain ⟨h₁,h₂⟩ := h.extra rfl
    simp [factors,lin,val,val_power,point,h.nv,h.nm,hk,← sub_eq_add_neg,hn,h₁,h₂]

theorem Guard.step (h : Guard g v m) {p q f : CPoly} {t : Step}
    (ht : t.test g p q f = true)
    (hp : eval (point v m w) p = 0) (hq : eval (point v m w) q = 0) :
    eval (point v m w) f = 0 := by
  simp only [Step.test,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hh := checkSum_sound (point v m w) _ ht.2
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hp,hq,zero_mul,zero_add,
    add_zero,eval_poly _ ht.1.2] at hh
  exact (mul_eq_zero.mp hh).resolve_right (nonzero h ht.1.1 _ _ _ _ _)

def Rows (p q r s : CPoly) (v m w : ℂ) : Prop :=
  let u := point v m w
  eval u p = 0 ∧ eval u q = 0 ∧ eval u r = 0 ∧ eval u s = 0

theorem impossible (hh : eval (point v m w) [(1,0)] = 0) : False := by
  simp [mono_zero] at hh

end
end QS.PressurePlace.SpinEnd
