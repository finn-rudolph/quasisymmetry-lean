module

public import QS.Lib.ParticularAlgEqualSpeed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At weight one specialize the full angular equation and simplify
on the two possible radial rates. -/

@[expose] public section

namespace QS.ParticularAlg.Equal

open LaurentSeries Joint Speed Tilt EndPoint

noncomputable section

open Signed Symbols Cert Form

variable {R : Type} [CommRing R] [Algebra ℂ R]

def row (d u y w Q B L Z : R) :=
  y*(-6*d*u^2+44*u-16-20*w+2*u*w+2*Q)+5*u^2+4*u+17*u*w+16*w-8*w^2-8*Q+
    (-5*u^2+10*u-20*w+16)*B+(-5*u-12)*L-2*Z+
    (5*u^2-4*u+3*u*w)*(1+y-(d-3)*y*u)

theorem ang {a : ℕ → R} {K d u y w Q F L Z J G B S N : R}
    (h : value a (add BandC.face (mul (v 4) BandC.rest)) = 0)
    (h0 : a 0 = K) (h4 : a 4 = u) (h5 : a 5 = 1) (h6 : a 6 = w) (h7 : a 7 = Q)
    (h9 : a 9 = G) (h12 : a 12 = -J) (h16 : a 16 = F) (h17 : a 17 = L)
    (h18 : a 18 = Z-w*L+Q*F)
    (hd : d=2-4*a 25+2*a 27-a 37)
    (hc : J*(a 35)^2+3*a 26=J*G*(1+y-(d-3)*y*u))
    (hr : K^2 = 4*G*y) (hg : IsUnit G) (hj : IsUnit J)
    (hf : F = J*G*B) (hl : L = J*G*S) (hz : Z = J*G*N) :
    row d u y w Q B S N = 0 := by
  simp only [BandC.face,BandC.rest,value,scale,h0,h4,h5,h6,h7,h9,h12,h16,h17,h18,
    mul_one,one_mul,← pow_two K,hr,hf,hl,hz] at h
  push_cast at h
  apply (((natUnit R 12).mul hj).mul hg).mul_left_cancel
  unfold row
  linear_combination h - 12*(5*u^2-4*u+3*u*w)*hc - 72*G*y*J*u^2*hd + 18*J*u^2*(2-4*a 25+2*a 27-a 37)*hr

theorem deg_one : deg 1 = band := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | 16 => rfl
  | 17 => rfl
  | 18 => rfl
  | _+19 => rfl

variable {A : Subalgebra ℂ Germ} {V : ValuationSubring Germ}
  {k n x p T : Germ} {q : Collapse A V (relative (p^1)) R}
  {U W F G K J B L Z Y d : R}

theorem slow_eq (o : Sample k n x p T q U W F) {c : ℕ → ℂ}
    (hC : eval (initial c k n x p T) angularRow = 0)
    (hk : Image q k K) (hg : Image q (Tilt.norm p T) G) (ht : Image q (T*p⁻¹) (-J))
    (hd : Image q (Tilt.profile c) d)
    (hc : J*(algebraMap ℂ R (c 35))^2 + 3*algebraMap ℂ R (c 26) =
      J*G*(1+Y-(d-3)*Y*U))
    (hr : K^2=4*G*Y) (hu : IsUnit G) (hj : IsUnit J)
    (hf : F = J*G*B) (hl : turn q W F = J*G*L) (hz : snap q W F = J*G*Z) :
    row d U Y W (acc q W) B L Z = 0 := by
  obtain ⟨z,hz'⟩ := read o c
  obtain ⟨a,ha,h4,h5,h6,h7,h16,h17,h18⟩ := collect o c hz'
  rw [deg_one] at hz' ha
  have h₁ := (Marked.row o.c BandC.lower_fits hz').raise o.c (by decide : 4<5)
  have h₂ := Marked.row o.c BandC.regrouped_fits ha
  rw [BandC.lower,eval_addP,eval_mulP _ _ _ BandC.mul_ok,hC,mul_zero,zero_add,eval_negP,
    sound _ _ BandC.lifted_ok,BandC.lifted,plug_eval] at h₁
  rw [sound _ _ BandC.regrouped_ok,checked _ BandC.face_check] at h₂
  have h := (h₁.add h₂).vanishes (neg_add_cancel _)
  rw [zero_add] at h
  have hp : Marked q p 1 T (-J) := by rw [Marked,pow_one p⁻¹];exact ht
  have h9 : a 9 = G := by
    have he : Image q (p*p+T*T) G := by rw [← pow_two,← pow_two];exact hg
    exact Image.unique (ha 9) (Marked.plain he)
  have h₀ : a 0 = K := Image.unique (ha 0) (Marked.plain hk)
  have h12 : a 12 = -J := Image.unique (ha 12) hp
  refine ang h h₀ h4 h5 h6 h7 h9 h12 h16 h17 h18 ?_ ?_ hr hu hj hf hl hz
  · rw [Image.unique (ha 25) (Marked.plain (Image.scalar q (c 25))),
      Image.unique (ha 27) (Marked.plain (Image.scalar q (c 27))),
      Image.unique (ha 37) (Marked.plain (Image.scalar q (c 37)))]
    exact hd.unique ((((Image.num q 2).sub ((Image.num q 4).mul
      (Image.scalar q (c 25)))).add ((Image.num q 2).mul (Image.scalar q (c 27)))).sub
      (Image.scalar q (c 37)))
  · rwa [Image.unique (ha 35) (Marked.plain (Image.scalar q (c 35))),
      Image.unique (ha 26) (Marked.plain (Image.scalar q (c 26)))]

end

end QS.ParticularAlg.Equal

namespace QS.ParticularAlg.Equal

open LaurentSeries Joint Speed Tilt EndPoint

noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {A : Subalgebra ℂ Germ} {V : ValuationSubring Germ}
  {k x p T j n i b pp d f H : Germ} {q : Collapse A V (relative (p^1)) R}
  {U W F G K J Y M D₀ : R}

def B (u y w : R) := (u-1)*y-w

def L (δ : Derivation ℂ R R) (u y w : R) :=
  δ (B u y w) + (w + 2*(u-1)*y)*B u y w

def N (δ : Derivation ℂ R R) (u y w : R) :=
  δ (L δ u y w) + (2*w + 2*(u-1)*y)*L δ u y w

def reduced (δ : Derivation ℂ R R) (d u y w : R) :=
  row d u y w (δ w + 2*w*w) (B u y w) (L δ u y w) (N δ u y w)

theorem test {c : ℕ → ℂ} (o : Sample k n x p T q U W F)
    (hC : Cert.eval (initial c k n x p T) Symbols.angularRow = 0)
    (hk : Image q k K) (hg : Image q (norm p T) G) (ht : Image q (T*p⁻¹) (-J))
    (hd : Image q (Tilt.profile c) D₀)
    (hc : J*(algebraMap ℂ R (c 35))^2 + 3*algebraMap ℂ R (c 26) =
      J*G*(1+Y-(D₀-3)*Y*U))
    (hr : K^2=4*G*Y) (hu : IsUnit G) (hj : IsUnit J)
    (hj' : q.δ J = 0) (hg' : q.δ G = 2*(U-1)*Y*G)
    (hf : F = J*G*B U Y W) : reduced q.δ D₀ U Y W = 0 := by
  have hl : turn q W F = J*G*L q.δ U Y W := by
    rw [turn,hf,Derivation.leibniz,Derivation.leibniz,hg',hj',L]
    simp only [smul_eq_mul,Nat.cast_one]
    ring
  have hn : snap q W F = J*G*N q.δ U Y W := by
    rw [snap,hl,Derivation.leibniz,Derivation.leibniz,hg',hj',N]
    simp only [smul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  have h := slow_eq o hC hk hg ht hd hc hr hu hj hf hl hn
  unfold reduced
  rw [show (2:R) = ((1+1:ℕ):R) by norm_num]
  exact h

variable (δ : Derivation ℂ R R)
theorem three (hu : δ U = U*(U-((U-12)*Y-2)))
    (hy : δ Y = 2*Y*(Y+1)*(1-U))
    (h : reduced δ 3 U Y ((U-12)*Y-2) = 0)
    (hq : IsUnit Y) :
    10*U^2*Y^2+23*U^2*Y+4*U^2+100*U*Y^2-416*U*Y-2640*Y^2 = 0 := by
  have h₂ : δ 2 = 0 := δ.map_natCast 2
  have h₁₂ : δ 12 = 0 := δ.map_natCast 12
  unfold reduced N L B row at h
  simp only [pow_two,map_add,map_sub,Derivation.leibniz,smul_eq_mul,map_zero,δ.map_one_eq_zero,h₂,
    h₁₂,hu,hy] at h
  apply ((natUnit R 2).mul hq).mul_left_cancel
  linear_combination h

theorem other (hu : δ U = U*(U-(2-U)))
    (hy : δ Y = 2*Y*(Y+1)*(1-U))
    (h : reduced δ D₀ U Y (2-U) = 0) :
    Y*(D₀*U^3+4*D₀*U^2+4*U^3-11*U^2-24*U+16)+7*U^3+4*U-32 = 0 := by
  have h₂ : δ 2 = 0 := δ.map_natCast 2
  unfold reduced N L B row at h
  simp only [pow_two,map_add,map_sub,Derivation.leibniz,smul_eq_mul,map_zero,δ.map_one_eq_zero,h₂,hu,hy] at h
  apply (natUnit R 2).neg.mul_left_cancel
  linear_combination h

end

end QS.ParticularAlg.Equal
