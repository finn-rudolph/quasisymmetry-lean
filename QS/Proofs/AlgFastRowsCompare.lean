module

public import QS.Proofs.AlgFastRowsLift
import Mathlib.Tactic.Ring

/-! Compare two solutions at the first order where their difference
might exceed the budget. The current difference is a dual number's
linear part. Its base point is the common constant term. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

open HahnSeries LaurentSeries TrivSqZeroExt

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {b : Budget F} {i n d : ℤ}
  {f g u v : F⸨X⸩} {a c : DualNumber F} {x : F} {L : Derivation ℂ F F}

omit [Algebra ℂ F] in
private theorem convolution (hf : Regular f) (hg : Regular g) (n : ℕ) :
    (f*g).coeff n = ∑ i ∈ Finset.range (n+1), f.coeff i * g.coeff ((n-i:ℕ):ℤ) := by
  obtain ⟨u,rfl⟩ := (val_le_one_iff_eq_coe F f).mp (Regular.regular_iff.mp hf)
  obtain ⟨v,rfl⟩ := (val_le_one_iff_eq_coe F g).mp (Regular.regular_iff.mp hg)
  rw [← map_mul]
  simp only [PowerSeries.coeff_coe, Int.natAbs_natCast, PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i u * PowerSeries.coeff j v) n

theorem Bound.center_zero (h : Bound b (n-1) d f) (hn : 0 < n) (hd : 0 < d) :
    f.coeff 0 = 0 := (h.coeff 0 (by omega)).eq_zero (by omega)

theorem Bound.product_tip (h : Bound b (n-1) d f) (k : Bound b (n-1) 0 g)
    (hn : 0 < n) (hd : 0 < d) (he : Level b (n-d) (f.coeff n - x)) :
    Level b (n-d) ((f*g).coeff n - x * g.coeff 0) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = ((m+1:ℕ):ℤ) := ⟨n.toNat-1,by omega⟩
  rw [convolution h.reg k.reg, Finset.sum_range_succ, Finset.sum_range_succ',
    Nat.sub_self,Nat.cast_zero,h.center_zero hn hd,zero_mul,add_zero,
    add_sub_assoc,← sub_mul]
  apply Level.add
  · apply Level.sum
    intro i hi
    rw [Finset.mem_range] at hi
    exact ((h.coeff _ (by omega)).mul (k.coeff _ (by omega))).mono (by omega)
  · exact (he.mul (k.coeff 0 (by omega))).mono (by omega)

structure Compare (b : Budget F) (n d : ℤ) (f g : F⸨X⸩) (a : DualNumber F) : Prop where
  hn : 0 < n
  hd : 0 < d
  model : Bound b (n-1) 0 g
  error : Bound b (n-1) d (f-g)
  base : g.coeff 0 = a.fst
  linear : Level b (n-d) ((f-g).coeff n - a.snd)

namespace Compare

theorem real (h : Compare b n d f g a) : Bound b (n-1) 0 f := by
  simpa only [sub_add_cancel] using (h.error.weaken h.hd.le).add h.model

theorem center (h : Compare b n d f g a) : f.coeff 0 = a.fst := by
  have he := h.error.center_zero h.hn h.hd
  rw [coeff_sub,sub_eq_zero,h.base] at he
  exact he

theorem add (h : Compare b n d f g a) (k : Compare b n d u v c) :
    Compare b n d (f+u) (g+v) (a+c) := by
  refine ⟨h.hn,h.hd,h.model.add k.model,?_,?_,?_⟩
  · rw [add_sub_add_comm]
    exact h.error.add k.error
  · rw [coeff_add,h.base,k.base,fst_add]
  · rw [add_sub_add_comm,coeff_add,snd_add,add_sub_add_comm]
    exact h.linear.add k.linear

theorem neg (h : Compare b n d f g a) : Compare b n d (-f) (-g) (-a) := by
  refine ⟨h.hn,h.hd,h.model.neg,?_,?_,?_⟩
  · rw [show -f - -g = -(f-g) by ring]
    exact h.error.neg
  · rw [coeff_neg,h.base,fst_neg]
  · rw [show -f - -g = -(f-g) by ring, coeff_neg,snd_neg,show -(f-g).coeff n - -a.snd =
      -((f-g).coeff n - a.snd) by ring]
    exact h.linear.neg

theorem sub (h : Compare b n d f g a) (k : Compare b n d u v c) :
    Compare b n d (f-u) (g-v) (a-c) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Compare b n d f g a) (k : Compare b n d u v c) :
    Compare b n d (f*u) (g*v) (a*c) := by
  have he : f*u - g*v = (f-g)*u + (u-v)*g := by ring
  refine ⟨h.hn,h.hd,h.model.mul₀ k.model,?_,?_,?_⟩
  · rw [he]
    exact (h.error.mul₀ k.real).add (k.error.mul₀ h.model)
  · rw [h.model.reg.product k.model.reg, h.base, k.base, fst_mul]
  · have h₁ := h.error.product_tip k.real h.hn h.hd h.linear
    have h₂ := k.error.product_tip h.model h.hn h.hd k.linear
    rw [k.center] at h₁
    rw [h.base] at h₂
    rw [he, coeff_add,DualNumber.snd_mul]
    convert h₁.add h₂ using 1
    ring

theorem same (hn : 0 < n) (hd : 0 < d) (hf : Bound b (n-1) 0 f) (hx : f.coeff 0 = x) :
    Compare b n d f f (pair x 0) := by
  refine ⟨hn,hd,hf,?_,hx,?_⟩
  · rw [sub_self]; exact .zero
  · rw [sub_self,coeff_zero,snd_pair,sub_zero]; exact .zero _ _

theorem scalar (hn : 0 < n) (hd : 0 < d) (z : ℂ) :
    Compare b n d (algebraMap ℂ F⸨X⸩ z) (algebraMap ℂ F⸨X⸩ z) (pair (algebraMap ℂ F z) 0) :=
  same hn hd (.scalar z) (by rw [constant_map,coeff_single_same])

theorem int (hn : 0 < n) (hd : 0 < d) (z : ℤ) :
    Compare b n d (z:F⸨X⸩) z z := by
  have h := scalar (F := F) (b := b) hn hd (z:ℂ)
  rw [map_intCast,map_intCast] at h
  rw [show (z:DualNumber F) = pair (z:F) 0 by apply TrivSqZeroExt.ext <;> simp [pair]]
  exact h

theorem one (hn : 0 < n) (hd : 0 < d) : Compare b n d 1 1 (1:DualNumber F) := by
  simpa using int (F := F) (b := b) hn hd 1

theorem zero (hn : 0 < n) (hd : 0 < d) : Compare b n d 0 0 (0:DualNumber F) := by
  simpa using int (F := F) (b := b) hn hd 0

theorem pow (h : Compare b n d f g a) (k : ℕ) : Compare b n d (f^k) (g^k) (a^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact one h.hn h.hd
  | succ k ih => simp only [pow_succ]; exact ih.mul h

theorem z (hn : 0 < n) (hd : 0 < d) (hi : 0 < i) :
    Compare b n d (mon F i) (mon F i) 0 := by
  rw [show (0:DualNumber F) = pair 0 0 from rfl]
  exact same hn hd ((Bound.monomial hi.le).weaken hi.le)
    (by rw [mon,coeff_single_of_ne hi.ne])

theorem finish (h : Compare b n d f g a) (hf : f = 0) (hg : Bound b n d g) :
    Level b (n-d) a.snd := by
  have he := h.linear
  rw [hf,zero_sub,coeff_neg] at he
  simpa using (hg.coeff n le_rfl).neg.sub he

end Compare

end

end QS.ParticularAlg.Fast.Rows
