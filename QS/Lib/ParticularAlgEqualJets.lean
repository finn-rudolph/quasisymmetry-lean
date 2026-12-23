module

public import QS.Lib.ParticularAlgEqualStable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Angular jets at derivative weights one and two. Weight two isolates
the second derivative of the determinant after division by the pole. -/

@[expose] public section

namespace QS.ParticularAlg.Equal

open LaurentSeries Joint Speed Tilt EndPoint

noncomputable section

open Signed

variable {R : Type} [CommRing R] [Algebra ℂ R] {A : Subalgebra ℂ Germ}
  {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}
  {m : ℕ} {q : Collapse A V (relative (p^m)) R} {W P U G Y F L Z J : R}

def deg (m : ℕ) : ℕ → ℕ
  | 4 | 5 | 12 => 1
  | 6 | 13 => 1+m
  | 7 | 14 => 1+m+m
  | 8 | 15 => 1+m+m+m
  | 16 => m
  | 17 => m+m
  | 18 => m+m+m
  | _ => 0

theorem factor (p : Germ) (n m : ℕ) :
    relative (p^m) (p⁻¹^n) = -(n:Germ)*p⁻¹^n*(D p*p⁻¹^(1+m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul, Nat.cast_succ,
      Derivation.leibniz_inv, smul_eq_mul, relative_apply, div_eq_mul_inv, ← inv_pow,pow_add,pow_one]
    unfold D
    ring

theorem jet {l : ℕ} {u : Germ} {a : R}
    (hw : Marked q p (1+m) (D p) W) (hu : Marked q p l u a) :
    Marked q p (l+m) (D u) (q.δ a + l*W*a) := by
  have hm : Image q (l:Germ) (l:R) := by simpa only [map_natCast] using Image.scalar q (l:ℂ)
  have hh := (Image.diff hu).add ((hm.mul hw).mul hu)
  change Image q (relative (p^m) (u*p⁻¹^l)+l*(D p*p⁻¹^(1+m))*(u*p⁻¹^l)) _ at hh
  rw [Derivation.leibniz,factor,smul_eq_mul,smul_eq_mul,relative_apply,div_eq_mul_inv,← inv_pow] at hh
  rw [Marked,pow_add]
  convert hh using 1
  unfold D
  ring

def acc (q : Collapse A V (relative (p^m)) R) (W : R) :=
  q.δ W + ((1+m:ℕ):R)*W*W

def turn (q : Collapse A V (relative (p^m)) R) (W F : R) :=
  q.δ F + m*W*F

def snap (q : Collapse A V (relative (p^m)) R) (W F : R) :=
  q.δ (turn q W F) + ((m+m:ℕ):R)*W*turn q W F

theorem crosses (hp : p ≠ 0) (hw : Marked q p (1+m) (D p) W)
    (hf : Marked q p m (spin p T) F) :
    Marked q p (m+m) (cross2 p T) (turn q W F) ∧
    Marked q p (m+m+m) (cross3 p T) (snap q W F-W*turn q W F+acc q W*F) := by
  have h₁ := jet hw hf
  have h : D (spin p T) = cross2 p T := by
    have ht : ∀ z, D z = relative 1 z := fun z => (div_one _).symm
    unfold spin cross2
    simp only [ht,Derivation.leibniz,smul_eq_mul,map_sub]
    ring
  rw [h] at h₁
  refine ⟨h₁,?_⟩
  have h₂ := jet hw h₁
  have h₃ := jet hw hw
  have hj : D (cross2 p T) = cross3 p T + D p*D (D T) - D T*D (D p) := by
    have ht : ∀ z, D z = relative 1 z := fun z => (div_one _).symm
    unfold cross2 cross3
    simp only [ht,Derivation.leibniz,smul_eq_mul,map_sub]
    ring
  rw [hj] at h₂
  have hh := (Image.sub h₂ (Image.mul hw h₁)).add (Image.mul h₃ hf)
  rw [Marked]
  convert hh using 1
  simp only [pow_add,pow_one]
  unfold cross3 cross2 spin
  field_simp
  ring
  rfl

structure Sample (k n x p T : Germ) (q : Collapse A V (relative (p^m)) R)
    (U W F : R) : Prop where
  pos : 0 < m
  base : ∀ a ∈ alg k, a ∈ A
  freq : n ∈ alg k
  pn : p ≠ 0
  c : Image q p⁻¹ 0
  tilt : Image q (x*p⁻¹) U
  t : T*p⁻¹ ∈ A
  g : Tilt.norm p T ∈ alg k
  w : Marked q p (1+m) (D p) W
  spin : Marked q p m (Joint.spin p T) F

open Cert Symbols Rows

variable (o : Sample k n x p T q U W F)
include o

theorem read (c : ℕ → ℂ) :
    ∃ z : ℕ → R, ∀ i, Marked q p (deg m i) (initial c k n x p T i) (z i) := by
  have ht : Marked q p 1 T (q.proj ⟨T*p⁻¹,o.t⟩) := by rw [Marked,pow_one]; exact q.read o.t
  have hp : Marked q p 1 p 1 := by rw [Marked,pow_one,mul_inv_cancel₀ o.pn];exact Image.one q
  have hx : Marked q p 1 x U := by rw [Marked,pow_one];exact o.tilt
  have hm := o.pos
  have h (l : ℕ) : ∃ a : R, Marked q p (deg m l) (initial c k n x p T l) a := by
    match l with
    | 0 => exact ⟨_,.plain (q.read (o.base _ (self_mem k)))⟩
    | 1 => exact ⟨_,.plain (q.read (o.base _ (inv_mem (self_mem k))))⟩
    | 2 => exact ⟨_,.plain (q.read (o.base _ o.freq))⟩
    | 3 => exact ⟨_,.plain (Image.scalar q (c 3))⟩
    | 4 => exact ⟨_,hx⟩
    | 5 => exact ⟨_,hp⟩
    | 6 => exact ⟨_,o.w⟩
    | 7 => exact ⟨_,jet o.w o.w⟩
    | 8 => exact ⟨_,jet o.w (jet o.w o.w)⟩
    | 9 => exact ⟨_,.plain (Image.scalar q (c 9))⟩
    | 10 => exact ⟨_,.plain (Image.scalar q (c 10))⟩
    | 11 => exact ⟨_,.plain (Image.scalar q (c 11))⟩
    | 12 => exact ⟨_,ht⟩
    | 13 => exact ⟨_,jet o.w ht⟩
    | 14 => exact ⟨_,jet o.w (jet o.w ht)⟩
    | 15 => exact ⟨_,jet o.w (jet o.w (jet o.w ht))⟩
    | 16 => exact ⟨_,(Marked.plain (Image.scalar q (c 16))).raise o.c hm⟩
    | 17 => exact ⟨_,(Marked.plain (Image.scalar q (c 17))).raise o.c (by change 0<m+m;omega)⟩
    | 18 => exact ⟨_,(Marked.plain (Image.scalar q (c 18))).raise o.c (by change 0<m+m+m;omega)⟩
    | l+19 => exact ⟨_,.plain (Image.scalar q (c (l+19)))⟩
  exact Classical.axiomOfChoice h

theorem collect (c : ℕ → ℂ) {z : ℕ → R}
    (hz : ∀ l, Marked q p (deg m l) (initial c k n x p T l) (z l)) :
    ∃ u : ℕ → R, (∀ i, Marked q p (deg m i) (grouped (initial c k n x p T) i) (u i)) ∧
      u 4 = U ∧ u 5 = 1 ∧ u 6 = W ∧ u 7 = acc q W ∧
      u 16 = F ∧ u 17 = turn q W F ∧ u 18 = snap q W F - W*turn q W F + acc q W*F := by
  let u : ℕ → R
    | 9 => q.proj ⟨Tilt.norm p T,o.base _ o.g⟩
    | 16 => F
    | 17 => turn q W F
    | 18 => snap q W F - W*turn q W F + acc q W*F
    | a => z a
  have hp : Marked q p 1 p 1 := by rw [Marked,pow_one,mul_inv_cancel₀ o.pn];exact Image.one q
  have hx : Marked q p 1 x U := by rw [Marked,pow_one];exact o.tilt
  refine ⟨u,?_,Image.unique (hz 4) hx,Image.unique (hz 5) hp,Image.unique (hz 6) o.w,
    Image.unique (hz 7) (jet o.w o.w),rfl,rfl,rfl⟩
  intro l
  match l with
  | 0 => exact hz 0
  | 1 => exact hz 1
  | 2 => exact hz 2
  | 3 => exact hz 3
  | 4 => exact hz 4
  | 5 => exact hz 5
  | 6 => exact hz 6
  | 7 => exact hz 7
  | 8 => exact hz 8
  | 9 => exact .plain (by
    change Image q (p*p+T*T) _
    rw [← pow_two,← pow_two]
    exact q.read (o.base _ o.g))
  | 10 => exact hz 10
  | 11 => exact hz 11
  | 12 => exact hz 12
  | 13 => exact hz 13
  | 14 => exact hz 14
  | 15 => exact hz 15
  | 16 => exact o.spin
  | 17 => exact (crosses o.pn o.w o.spin).1
  | 18 => exact (crosses o.pn o.w o.spin).2
  | l+19 => exact hz (l+19)

open Symbols.Form

def quick : Form :=
  add (scale (-24) (mul (v 5).sq (v 18))) (add (scale (-24) (mul (mul (v 5) (v 6)) (v 17)))
    (scale 24 (mul (mul (v 5) (v 7)) (v 16))))

omit o in
theorem low : Weight.fits (deg 2) 7 BandC.lower = true := by decide +kernel

omit o in
theorem high : Weight.fits (deg 2) 8 BandC.regrouped.poly = true := by decide +kernel

omit o in
theorem quick_check : quick.checks (Weight.top (deg 2) 8 BandC.regrouped.poly) = true := by
  decide +kernel

omit o in
theorem quick_eq {q : Collapse A V (relative (p^2)) R}
    (e : Sample k n x p T q U W F)
    {c : ℕ → ℂ} (hC : eval (initial c k n x p T) angularRow = 0) : snap q W F = 0 := by
  obtain ⟨z,hz⟩ := read e c
  obtain ⟨u,hu,_,h5,h6,h7,h16,h17,h18⟩ := collect e c hz
  have h₁ := (Marked.row e.c low hz).raise e.c (by decide : 7<8)
  have h₂ := Marked.row e.c high hu
  rw [BandC.lower,eval_addP,eval_mulP _ _ _ BandC.mul_ok,hC,mul_zero,zero_add,eval_negP,
    sound _ _ BandC.lifted_ok,BandC.lifted,plug_eval] at h₁
  rw [sound _ _ BandC.regrouped_ok,checked _ quick_check] at h₂
  have h : value u quick = 0 := by
    simpa only [zero_add] using (h₁.add h₂).vanishes (neg_add_cancel _)
  simp only [quick,value,scale,Form.sq,h5,h6,h7,h16,h17,h18] at h
  push_cast at h
  apply (natUnit R 24).mul_left_cancel
  linear_combination -h

end

end QS.ParticularAlg.Equal
