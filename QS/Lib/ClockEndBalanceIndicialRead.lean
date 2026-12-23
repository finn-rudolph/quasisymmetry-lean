module

public import QS.Lib.ClockEndBalanceIndicialInput
public import QS.Lib.ClockEndBalanceIndicialPoly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Interpretation of the packed first-variation identities. -/

public section

namespace QS.ClockCurve.Curve.Rates.Indicial

open ActiveClock Slice.Lift Envelope Cert

variable {u : Curve} {w : EndPlace u} {f : Grid w} {s : ℚ} {t a b x v : ℂ}

namespace Sample

variable {y : ℂ} (h : Sample f s t a b x v y)
include h

open Packed in
theorem valid (k : Rule) (hk : k ∈ laws) : k.Holds (env f s t a b x v y) := by
  let Y := env f s t a b x v y
  have hn : Cap.Boundary.nilSlot.val Y = 0 := by simp [Cap.Boundary.nilSlot,Form.val]
  rcases List.mem_append.mp hk with he|he
  swap
  · have hh : k = sign ∨ k = rn ∨ k = rj := by simpa [standard,elementary] using he
    rcases hh with rfl|rfl|rfl
    · change Gives Y (const 1) (((1:ℤ):ℂ)*((s:ℂ)*(s*1)))
      convert num Y 1 using 1
      rcases h.fast.sign.sign with e|e <;> simp [e]
    · change Gives Y (const 1) (((1:ℤ):ℂ)*(u.n*(u.n⁻¹*1)))
      rw [mul_one,mul_inv_cancel₀ u.nn,mul_one]
      exact num Y 1
    · change Gives Y (const (-1)) (((1:ℤ):ℂ)*(Complex.I*(Complex.I*1)))
      rw [mul_one,Int.cast_one,one_mul,← pow_two,Complex.I_sq]
      simpa only [Int.cast_neg,Int.cast_one] using num Y (-1)
  have hh : k = prof u₁ ∨ k = SlowCase.da ∨ k = SlowCase.dc := by simpa using he
  rcases hh with rfl|rfl|rfl
  · change Gives Y (asPacked u₁) (((6:ℤ):ℂ)*(Y 25*1))
    convert embed Y u₁ using 1
    rw [Int.cast_ofNat,mul_one]
    exact (Point.fast_rows h.fast.coupled.fit rfl).1
  · change Gives Y (asPacked Cap.Boundary.nilSlot) (((1:ℤ):ℂ)*(0*1))
    rw [zero_mul,mul_zero,← hn]
    exact embed Y _
  · change Gives Y (asPacked Cap.Boundary.nilSlot) (((1:ℤ):ℂ)*(u.B*1))
    rw [h.real_B,zero_mul,mul_zero,← hn]
    exact embed Y _

open Packed in
theorem plus (hs : s = 1) (k : Rule) (hk : k ∈ positive) : k.Holds (env f s t a b x v y) := by
  rcases List.mem_append.mp hk with he|he
  · exact h.valid k he
  obtain rfl : k = SlowCase.ds := by simpa using he
  let Y := env f s t a b x v y
  change Gives Y (const 1) (((1:ℤ):ℂ)*((s:ℂ)*1))
  rw [show (s:ℂ) = 1 by exact_mod_cast hs,one_mul,mul_one]
  exact num Y 1

theorem read {d : ℤ} {l : CPoly} {rs : List Packed.Rule} {p : Form} {m r : ℂ}
    (hc : check d l rs p = true) (hr : ∀ k ∈ rs, k.Holds (env f s t a b x v y))
    (he : f.Has (Slice.scale u d (eval (rapid w s t 0 y).jets l)) m r) :
    p.val (env f s t a b x v y) = 36*r := by
  obtain ⟨ho,hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb,hp⟩ := Bool.and_eq_true_iff.mp ho
  let Y := env f s t a b x v y
  let z := Layer.reduce pair mid.wt d l
  have hi : f.Has _ (Packed.val Y z.hi) (Packed.val Y z.lo) := h.input.row hb hp
  have hv : Packed.Gives Y z.lo (Packed.val Y z.lo) := fun _ => rfl
  have hh := ((Packed.num Y 36).mul hv).rewriteAll hr
  have hu := hh.checked (embed Y p) hc
  rw [hi.unique he,Int.cast_ofNat] at hu
  exact hu.symm

theorem system : System (w.index u.k) s (t^2) (w.index f.e) a b x v := by
  let z := rapid w s t 0 y
  let Y := env f s t a b x v y
  have h₀ : f.Has 0 0 0 := by simpa using f.const 0
  have hq := h.read (m := 0) (r := 0) checkedQ h.valid (by rw [z.q_zero,Slice.scale,zero_mul]; exact h₀)
  have hc := h.read (m := 0) (r := 0) checkedC h.valid (by rw [z.c_zero,Slice.scale,zero_mul]; exact h₀)
  have hn : Slice.Lift.n.val Y = u.n := rfl
  have ht : T.val Y = t := rfl
  change goalQ.val Y = 36*0 at hq
  change goalC.val Y = 36*0 at hc
  have eq : q.val Y = 0 := by
    simpa [goalQ,Form.prod,Form.val,Form.sq,hn,u.nn] using hq
  have ec : col.val Y = 0 := by
    simpa [goalC,Form.prod,Form.val,Form.sq,hn,u.nn,ht,h.fast.nt] using hc
  constructor
  · rw [← eq]
    simp only [qval,q,Form.prod,Form.sum,Form.val,Form.sq,neg,g,
      show R.val Y = w.index u.k from rfl,show S.val Y = s from rfl,ht,
      show L.val Y = w.index f.e from rfl,show A.val Y = a from rfl,
      show B.val Y = b from rfl,show X.val Y = x from rfl]
    push_cast
    ring
  · rw [← ec]
    simp only [cval,col,Form.prod,Form.sum,Form.val,Form.sq,neg,g,
      show R.val Y = w.index u.k from rfl,show S.val Y = s from rfl,ht,
      show L.val Y = w.index f.e from rfl,show A.val Y = a from rfl,
      show B.val Y = b from rfl,show X.val Y = x from rfl,show Indicial.V.val Y = v from rfl]
    push_cast
    ring

theorem residual (hs : s = 1) {m₀ d : ℂ} (hd : f.Has (Coupled.lowerM u) m₀ d)
    (he : elim (w.index u.k) (t^2) (w.index f.e) a b x = 0) :
    u.n^2*(mval (w.index u.k) (t^2) (w.index f.e) a b x v-96*y*t*b) = d := by
  let Y := env f s t a b x v y
  have hl : f.Has (Slice.scale u 2 (eval (rapid w s t 0 y).jets Middle.tail)) m₀ d := by
    rw [Point.masked_value _ _ Coupled.M_no,show (2:ℤ) = ((2:ℕ):ℤ) from rfl,Cap.scaled_nat]
    exact hd
  have hm := h.read checkedM (h.plus hs) hl
  change goalM.val Y = 36*d at hm
  have hp : pivot.val Y = 0 := by
    rw [← he]
    simp only [pivot,elim,Form.prod,Form.sum,Form.val,Form.sq,neg,g,
      show R.val Y = w.index u.k from rfl,show T.val Y = t from rfl,
      show L.val Y = w.index f.e from rfl,show A.val Y = a from rfl,
      show B.val Y = b from rfl,show X.val Y = x from rfl]
    push_cast
    ring
  have hv : m.val Y = mval (w.index u.k) (t^2) (w.index f.e) a b x v-96*y*t*b := by
    simp only [m,mval,Form.prod,Form.sum,Form.val,Form.sq,neg,g,hp,mul_zero,add_zero,show Y 43 = y from rfl,
      show R.val Y = w.index u.k from rfl,show T.val Y = t from rfl,
      show L.val Y = w.index f.e from rfl,show A.val Y = a from rfl,
      show B.val Y = b from rfl,show X.val Y = x from rfl,show Indicial.V.val Y = v from rfl]
    push_cast
    ring
  have hn : Slice.Lift.n.val Y = u.n := rfl
  simp only [goalM,Form.prod,Form.val,Form.sq,Int.cast_ofNat,hv,hn] at hm
  rw [← pow_two] at hm
  exact mul_left_cancel₀ (by norm_num : (36:ℂ) ≠ 0) hm

end Sample

namespace Fit

variable (h : Fit f s t a b x v)
include h

theorem system : System (w.index u.k) s (t^2) (w.index f.e) a b x v := h.sample.system

theorem residual (hs : s = 1) {d : ℂ} (hd : AtValue w (Coupled.lowerM u/f.e) d)
    (he : elim (w.index u.k) (t^2) (w.index f.e) a b x = 0) :
    u.n^2*mval (w.index u.k) (t^2) (w.index f.e) a b x v = d := by
  simpa only [mul_zero,zero_mul,sub_zero] using h.sample.residual hs (f.lift hd) he

end Fit

end QS.ClockCurve.Curve.Rates.Indicial
