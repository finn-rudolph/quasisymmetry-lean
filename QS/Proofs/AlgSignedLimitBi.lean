module

public import QS.Lib.ParticularAlgCorner
public import QS.Lib.ParticularAlgBandC
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Two weights in a differential quotient, following Signed.Pair. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open Joint Cert RowLift Weight LaurentSeries Signed Symbols Form

variable {V : ValuationSubring Germ} {R : Type} [CommRing R] [Algebra ℂ R]
  {A : Subalgebra ℂ Germ} {D : Germ → Germ} {q : Collapse A V D R}

def Bi (q : Collapse A V D R) (a b : Germ) (l m : ℕ) (f : Germ) (z : R) : Prop :=
  Image q (f*(a^l*b^m)) z

namespace Bi

variable {a b F G : Germ} {y z : R} {i j l m : ℕ}

theorem plain (h : Image q F y) : Bi q a b 0 0 F y := by simpa [Bi] using h

theorem add (h : Bi q a b l m F y) (g : Bi q a b l m G z) :
    Bi q a b l m (F+G) (y+z) := by rw [Bi,add_mul]; exact Image.add h g

theorem mul (h : Bi q a b i j F y) (g : Bi q a b l m G z) :
    Bi q a b (i+l) (j+m) (F*G) (y*z) := by
  rw [Bi,pow_add,pow_add,mul_mul_mul_comm (a^i),mul_mul_mul_comm F]
  exact Image.mul h g

theorem pow (h : Bi q a b i j F y) (l : ℕ) :
    Bi q a b (i*l) (j*l) (F^l) (y^l) := by
  rw [Bi,pow_mul,pow_mul,← mul_pow,← mul_pow]
  exact Image.pow h _

theorem raise (h : Bi q a b i j F y) (ha : Image q a 0)
    (hb : Image q b 0) (hl : i ≤ l) (hm : j ≤ m) (hs : i < l ∨ j < m) :
    Bi q a b l m F 0 := by
  have hh := Image.mul h ((ha.pow (l-i)).mul (hb.pow (m-j)))
  rw [mul_assoc,mul_mul_mul_comm (a^i),← pow_add,← pow_add,Nat.add_sub_of_le hl,
    Nat.add_sub_of_le hm] at hh
  rcases hs with hs|hs
  · rwa [zero_pow (by omega : l-i ≠ 0),zero_mul,mul_zero] at hh
  · rwa [zero_pow (by omega : m-j ≠ 0),mul_zero,mul_zero] at hh

variable {u w : ℕ → ℕ} {Y : ℕ → Germ} {Z : ℕ → R}

private theorem mono_scaled {t : ℕ} (ht : t < 256^39)
    (hs : ∀ i, Bi q a b (u i) (w i) (Y i) (Z i)) :
    Bi q a b (total u t 39) (total w t 39) (mono Y t) (mono Z t) := by
  rw [mono_eq_prod_lt _ ht, mono_eq_prod_lt _ ht]
  suffices ∀ k, Bi q a b (total u t k) (total w t k) (∏ i ∈ Finset.range k, Y i ^ digit t i)
      (∏ i ∈ Finset.range k, Z i ^ digit t i) from this 39
  intro k
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact plain (Image.one q)
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact ih.mul ((hs k).pow _)

theorem row (ha : Image q a 0)
    (hb : Image q b 0) {P : CPoly} (hp : fits u l P = true)
    (hq : fits w m P = true) (hs : ∀ i, Bi q a b (u i) (w i) (Y i) (Z i)) :
    Bi q a b l m (Cert.eval Y P) (Cert.eval Z (top w m (top u l P))) := by
  induction P with
  | nil =>
    change Bi q a b l m (Cert.eval Y []) (Cert.eval Z [])
    simp only [Bi,eval_nil,zero_mul]
    exact Image.zero q
  | cons t P ih =>
    change (Nat.blt t.2 (Nat.pow 256 39) && Nat.ble (total u t.2 39) l && fits u l P) = true at hp
    change (Nat.blt t.2 (Nat.pow 256 39) && Nat.ble (total w t.2 39) m && fits w m P) = true at hq
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hp hq
    have h₁ := mono_scaled hp.1.1 hs
    have h₂ := ih hp.2 hq.2
    have h₃ := (plain (a := a) (b := b) (Image.int q t.1)).mul h₁
    rw [Nat.zero_add,Nat.zero_add] at h₃
    rw [eval_cons, show top u l (t :: P) =
      (bif Nat.beq (total u t.2 39) l then t :: top u l P else top u l P) from rfl]
    rcases hp.1.2.lt_or_eq with he|he
    · have h0 : Nat.beq (total u t.2 39) l = false := Bool.eq_false_iff.mpr
        fun hh => he.ne (Nat.eq_of_beq_eq_true hh)
      rw [h0,Bool.cond_false]
      simpa only [zero_add] using (h₃.raise ha hb he.le hq.1.2 (.inl he)).add h₂
    rw [he,Nat.beq_refl,Bool.cond_true,show top w m (t :: top u l P) =
      (bif Nat.beq (total w t.2 39) m then t :: top w m (top u l P) else top w m (top u l P)) from rfl]
    rcases hq.1.2.lt_or_eq with hf|hf
    · have h0 : Nat.beq (total w t.2 39) m = false := Bool.eq_false_iff.mpr
        fun hh => hf.ne (Nat.eq_of_beq_eq_true hh)
      rw [h0,Bool.cond_false]
      simpa only [zero_add] using (h₃.raise ha hb hp.1.2 hf.le (.inr hf)).add h₂
    rw [he,hf] at h₃
    rw [hf,Nat.beq_refl,Bool.cond_true,eval_cons]
    exact h₃.add h₂


theorem ordinary {p : Germ} (h : Bi q p⁻¹ (p*p⁻¹) l m F y) (hp : p ≠ 0) :
    Marked q p l F y := by
  simpa only [Marked,Bi,mul_inv_cancel₀ hp,one_pow,mul_one] using h

end Bi

variable {p : Germ} {a : ℕ → Germ} {z z' : ℕ → R}

theorem normal_zero {row : CPoly} {m : ℕ} {f g b : Form}
    (hl : (plug relabel f).ok = true)
    (hm : noCarry (orAll (v 5).sq.poly) (orAll row) = true)
    (hf : f.ok = true)
    (hs : fits band m (addP (mulP (v 5).sq.poly row) (negP (plug relabel f).poly)) = true)
    (hr : fits band (m+1) f.poly = true)
    (hg : (add g (mul (v 4) b)).checks (top band (m+1) f.poly) = true)
    (hc : Image q p⁻¹ 0) (hp : p ≠ 0)
    (ha : ∀ i, Bi q p⁻¹ (p*p⁻¹) (band i) (count i) (a i) (z i))
    (hz : ∀ i, Bi q p⁻¹ (p*p⁻¹) (band i) (count i) (grouped a i) (z' i))
    (he : eval a row = 0) : value z' g + z' 4 * value z' b = 0 := by
  have h₁ := (Marked.row hc hs (fun i => (ha i).ordinary hp)).raise hc (Nat.lt_succ_self m)
  have h₂ := Marked.row hc hr (fun i => (hz i).ordinary hp)
  rw [eval_addP,eval_mulP _ _ _ hm,he,mul_zero,zero_add,eval_negP,sound _ _ hl,
    plug_eval] at h₁
  rw [sound _ _ hf,checked _ hg,value,value,value] at h₂
  simpa only [zero_add] using (h₁.add h₂).vanishes (neg_add_cancel _)

theorem huge_zero {row : CPoly} {m j : ℕ} {f g : Form} {x : Germ}
    (hl : (plug relabel f).ok = true)
    (hm : noCarry (orAll (v 5).sq.poly) (orAll row) = true)
    (hf : f.ok = true)
    (hs : fits band m (addP (mulP (v 5).sq.poly row) (negP (plug relabel f).poly)) = true)
    (hr : fits band (m+1) f.poly = true)
    (hs' : fits count j (addP (mulP (v 5).sq.poly row) (negP (plug relabel f).poly)) = true)
    (hr' : fits count j f.poly = true)
    (hg : g.checks (top count j (top band (m+1) f.poly)) = true)
    (hc : Image q p⁻¹ 0) (hx : Image q (p*x⁻¹) 0)
    (ha : ∀ i, Bi q p⁻¹ (p*x⁻¹) (band i) (count i) (a i) (z i))
    (hz : ∀ i, Bi q p⁻¹ (p*x⁻¹) (band i) (count i) (grouped a i) (z' i))
    (he : eval a row = 0) : value z' g = 0 := by
  have h₁ := (Bi.row hc hx hs hs' ha).raise hc hx (Nat.le_succ m) le_rfl (.inl (Nat.lt_succ_self _))
  have h₂ := Bi.row hc hx hr hr' hz
  rw [eval_addP,eval_mulP _ _ _ hm,he,mul_zero,zero_add,eval_negP,sound _ _ hl,
    plug_eval] at h₁
  rw [sound _ _ hf,checked _ hg] at h₂
  have h := h₁.add h₂
  rw [show (fun i => value a (relabel i)) = grouped a from rfl, Bi,zero_add,neg_add_cancel,zero_mul] at h
  exact h.unique (Image.zero q)


end

end QS.ParticularAlg.ConicEnd
