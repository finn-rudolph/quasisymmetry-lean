module

public import QS.Lib.ParticularAlgM
public import QS.Lib.ParticularAlgDecompose
public import QS.Lib.ParticularAlgMarked
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open Cert Joint Symbols Form EndPoint

def band : ℕ → ℕ
  | 4 | 5 | 12 | 16 => 1
  | 6 | 13 | 17 => 2
  | 7 | 14 | 18 => 3
  | 8 | 15 => 4
  | _ => 0

def relabel : ℕ → Form
  | 9 => add (v 5).sq (v 12).sq
  | 16 => sub (mul (v 5) (v 13)) (mul (v 12) (v 6))
  | 17 => sub (mul (v 5) (v 14)) (mul (v 12) (v 7))
  | 18 => sub (mul (v 5) (v 15)) (mul (v 12) (v 8))
  | i => v i

def grouped (a : ℕ → Germ) (i : ℕ) := value a (relabel i)

variable {R : Type} [CommRing R] [Algebra ℂ R] {A : Subalgebra ℂ Germ}
  {V : ValuationSubring Germ} {D : Germ → Germ} {q : Collapse A V D R}
  {p : Germ} {a : ℕ → Germ} {z z' : ℕ → R}

theorem band_zero {row : CPoly} {m : ℕ} {f g b : Form}
    (hl : (plug relabel f).ok = true)
    (hm : noCarry (orAll (v 5).sq.poly) (orAll row) = true)
    (hf : f.ok = true)
    (hs : Weight.fits band m (addP (mulP (v 5).sq.poly row) (negP (plug relabel f).poly)) = true)
    (hr : Weight.fits band (m+1) f.poly = true)
    (hg : (add g (mul (v 4) b)).checks (Weight.top band (m+1) f.poly) = true)
    (hc : Image q p⁻¹ 0) (hx : z' 4 = 0)
    (ha : ∀ i, Marked q p (band i) (a i) (z i))
    (hz : ∀ i, Marked q p (band i) (grouped a i) (z' i))
    (he : eval a row = 0) : value z' g = 0 := by
  have h₁ := (Marked.row hc hs ha).raise hc (Nat.lt_succ_self m)
  have h₂ := Marked.row hc hr hz
  rw [eval_addP,eval_mulP _ _ _ hm,he,mul_zero,zero_add,eval_negP,sound _ _ hl,
    plug_eval] at h₁
  rw [sound _ _ hf,checked _ hg,value,value,value,hx,zero_mul,add_zero] at h₂
  simpa only [zero_add] using (h₁.add h₂).vanishes (neg_add_cancel _)

end

end QS.ParticularAlg.Signed
