module

public import QS.Proofs.PlaceMixtureCoeff
public import QS.Lib.PlaceMixtureBezout
import QS.Lib.CertSum

/-! The seven scalar combinations in the spin test. Given four vanishing coefficients, use an
arbitrary linear combination of them to recover one equation in V,M,W (or V,M,d). For Q we
cancel (t²−Vt−VM)³ by reading the first four terms of its formal inverse at infinity. For C
and M the multipliers are two-by-two minors. Their only required property is the checked sum
identity. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin.Pull.Branch

open Cert Formula Face

noncomputable section

structure Four where
  f : CPoly
  g : CPoly
  h : CPoly
  k : CPoly

def Four.atZero (p : Four) (u : ℕ → ℂ) :=
  eval u p.f = 0 ∧ eval u p.g = 0 ∧ eval u p.h = 0 ∧ eval u p.k = 0


theorem Four.join {u : ℕ → ℂ} {f g h k : CPoly}
    (hf : eval u f = 0) (hg : eval u g = 0) (hh : eval u h = 0) (hk : eval u k = 0) :
    (Four.mk f g h k).atZero u := ⟨hf,hg,hh,hk⟩

def Four.recover (p m : Four) (D : CPoly) (gen : Bool) (z : ℤ) (i r s : ℕ) :=
  let y := SpinEnd.factors gen (-z) i 0 0 r s
  decide (z ≠ 0) && y.safe && only 3 D &&
    checkSum [(p.f,m.f),(p.g,m.g),(p.h,m.h),(p.k,m.k),(D,y.poly)]

variable {b : Branch} {e : ℕ → ℂ} {V M a g : ℂ}

theorem Four.get {p m : Four} {D : CPoly} {gen : Bool} {z : ℤ} {i r s : ℕ}
    (hg : SpinEnd.Guard gen V M)
    (hp : p.atZero (b.base e V M 1))
    (hr : p.recover m D gen z i r s = true) :
    eval (SpinEnd.point V M (b.third e)) D = 0 := by
  simp only [recover,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨hn,hs⟩,hd⟩,ht⟩ := hr
  have hh := checkSum_sound (b.base e V M 1) _ ht
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hp.1,hp.2.1,hp.2.2.1,
    hp.2.2.2,zero_mul,zero_add,add_zero,eval_poly _ hs] at hh
  have hy : (SpinEnd.factors gen (-z) i 0 0 r s).val (b.base e V M 1) =
      (SpinEnd.factors gen (-z) i 0 0 r s).val (SpinEnd.point V M (b.third e)) := by
    cases gen <;> simp [SpinEnd.factors,SpinEnd.lin,val,val_power,base,SpinEnd.point]
  rw [hy] at hh
  rw [change (v := b.base e V M 1) hd (by intro j hj; interval_cases j <;> rfl)]
  exact (mul_eq_zero.mp hh).resolve_right (SpinEnd.nonzero hg (neg_ne_zero.mpr hn) _ _ _ _ _)

variable {qrow crow mrow : CPoly}

def atQ (b : Branch) (qrow : CPoly) (d : ℕ) : Four :=
  let q := b.normalized qrow
  ⟨part 3 d q,part 3 (d-1) q,part 3 (d-2) q,part 3 (d-3) q⟩

def L₁ : CPoly := [(3,1)]
def L₂ : CPoly := [(6,2),(3,257)]
def L₃ : CPoly := [(10,3),(12,258)]

def Qcheck (b : Branch) (qrow : CPoly) (gen : Bool) (k l : ℤ) (p q r : CPoly) :=
  let A := b.atQ qrow 8
  b.valid qrow && A.recover ⟨[(1,0)],[],[],[]⟩ p gen k 0 0 0 &&
    A.recover ⟨L₁,[(1,0)],[],[]⟩ q gen l 0 0 0 &&
    A.recover ⟨L₂,L₁,[(1,0)],[]⟩ r gen l 1 0 0

def slowCheck (b : Branch) (qrow : CPoly) (k l : ℤ) (p q r s : CPoly) :=
  let A := b.atQ qrow 9
  b.valid qrow && A.recover ⟨[(1,0)],[],[],[]⟩ p false k 0 0 0 &&
    A.recover ⟨L₁,[(1,0)],[],[]⟩ q false l 0 0 0 &&
    A.recover ⟨L₂,L₁,[(1,0)],[]⟩ r false l 0 0 0 &&
    A.recover ⟨L₃,L₂,L₁,[(1,0)]⟩ s false l 0 0 0

theorem atQ_zero (hp : Parameters e b.R g a V M) (h : b.tail e g a V)
    (hq : sample e b.R V a M qrow) (hv : b.valid qrow = true) (d : ℕ) :
    (b.atQ qrow d).atZero (b.base e V M 1) :=
  Four.join (coeff_zero hp h hv hq d) (coeff_zero hp h hv hq (d-1)) (coeff_zero hp h hv hq (d-2))
    (coeff_zero hp h hv hq (d-3))

theorem Qsound (hp : Parameters e b.R g a V M) (h : b.tail e g a V)
    (hq : sample e b.R V a M qrow) {gen : Bool} (hg : SpinEnd.Guard gen V M)
    {k l : ℤ} {p q r : CPoly} (hc : b.Qcheck qrow gen k l p q r = true) :
    let u := SpinEnd.point V M (b.third e)
    eval u p = 0 ∧ eval u q = 0 ∧ eval u r = 0 := by
  simp only [Qcheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hv,h₀⟩,h₁⟩,h₂⟩ := hc
  have hz := atQ_zero hp h hq hv 8
  exact ⟨Four.get hg hz h₀,Four.get hg hz h₁,Four.get hg hz h₂⟩

theorem slowSound (hp : Parameters e b.R g a V M) (h : b.tail e g a V)
    (hq : sample e b.R V a M qrow)
    {k l : ℤ} {p q r s : CPoly} (hc : b.slowCheck qrow k l p q r s = true) :
    SpinEnd.Rows p q r s V M (b.third e) := by
  simp only [slowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hv,h₀⟩,h₁⟩,h₂⟩,h₃⟩ := hc
  have hg : SpinEnd.Guard false V M := ⟨hp.nv,hp.nm,hp.v1,by simp⟩
  have hz := atQ_zero hp h hq hv 9
  exact ⟨Four.get hg hz h₀,Four.get hg hz h₁,Four.get hg hz h₂,Four.get hg hz h₃⟩

def atCM (b : Branch) (crow mrow : CPoly) : Four :=
  let c := b.normalized crow
  ⟨part 3 11 c,part 3 10 c,part 3 14 (b.normalized mrow),[]⟩

def minor (p q : CPoly) :=
  addP (mulP (part 4 1 p) (part 5 1 q)) (negP (mulP (part 5 1 p) (part 4 1 q)))

def detCheck (b : Branch) (crow mrow : CPoly) (gen : Bool) (z : ℤ) (r s : ℕ) (D : CPoly) :=
  let A := b.atCM crow mrow
  let m := Four.mk (minor A.g A.h) (minor A.h A.f) (minor A.f A.g) []
  b.valid crow && b.valid mrow && A.recover m D gen z 0 r s

theorem detSound (hp : Parameters e b.R g a V M) (h : b.tail e g a V)
    (hc : sample e b.R V a M crow) (hm : sample e b.R V a M mrow)
    {gen : Bool} (hg : SpinEnd.Guard gen V M)
    {z : ℤ} {r s : ℕ} {D : CPoly} (ht : b.detCheck crow mrow gen z r s D = true) :
    eval (SpinEnd.point V M (b.third e)) D = 0 := by
  simp only [detCheck,Bool.and_eq_true] at ht
  have hz : (b.atCM crow mrow).atZero (b.base e V M 1) :=
    Four.join (coeff_zero hp h ht.1.1 hc 11) (coeff_zero hp h ht.1.1 hc 10)
      (coeff_zero hp h ht.1.2 hm 14) (eval_nil _)
  exact Four.get hg hz ht.2

end
end QS.PressurePlace.LiftJet.Spin.Pull.Branch
