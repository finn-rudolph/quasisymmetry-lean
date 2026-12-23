module

public import QS.Lib.IndependentClockExclusionTripleModel
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! Normalized derivatives of scalar two-jets. Only scalar
coefficients are differentiated by this recurrence. -/

@[expose] public section

namespace QS.ClockExclusion.Triple

open ActiveClock MomentField Parameter Packed TaylorField LaurentSeries Site

noncomputable section

variable {u : Site} {t : Parameter u} {y : ℕ → Ser} {p q : Triple} {x w : Ser}

def Scalar (t : Parameter u) (y : ℕ → Ser) (x : Ser) (p : Triple) :=
  ∃ a b d : ℂ, Gives y p.a (c a) ∧ Gives y p.b (c b) ∧ Gives y p.d (c d) ∧ t.Fits x (c a) (c b) (c d)

theorem Scalar.valid (h : Scalar t y x p) : Valid t y x p := by
  obtain ⟨a,b,d,ha,hb,hd,h⟩ := h
  intro hp
  simp only [ok,Bool.and_eq_true] at hp
  rwa [ha hp.1.1,hb hp.1.2,hd hp.2]

theorem Scalar.add (h : Scalar t y x p) (k : Scalar t y w q) : Scalar t y (x+w) (p.add q) := by
  obtain ⟨a,b,d,ha,hb,hd,h⟩ := h
  obtain ⟨e,f,g,he,hf,hg,k⟩ := k
  refine ⟨a+e,b+f,d+g,?_⟩
  rw [map_add,map_add,map_add]
  exact ⟨ha.add he,hb.add hf,hd.add hg,h.add k⟩

theorem Scalar.mul (h : Scalar t y x p) (k : Scalar t y w q) : Scalar t y (x*w) (p.mul q) := by
  obtain ⟨a,b,d,ha,hb,hd,h⟩ := h
  obtain ⟨e,f,g,he,hf,hg,k⟩ := k
  refine ⟨a*e,a*f+b*e,a*g+b*f+d*e,?_⟩
  simp only [map_mul,map_add]
  exact ⟨ha.mul he,(ha.mul hf).add (hb.mul he),
    ((ha.mul hg).add (hb.mul hf)).add (hd.mul he),h.mul k⟩

theorem normalize (x : Ser) (n : ℕ) : t.jet x (n+1) =
    t.δ (t.jet x n) + ((n:Ser)+1)*(u.P*t.z*t.jet x n) := by
  rw [t.recur,map_add,map_natCast,map_one]

theorem scaled_error (t : Parameter u) {a b d : ℂ} (h : t.Fits x (c a) (c b) (c d))
    (hm : x ∈ u.E) (n : ℕ) :
    Higher u.o (t.δ x+((n:Ser)+1)*(u.P*t.z*x)-
      u.P*t.z*(((n:Ser)+1)*c a + (n:Ser)*c b*t.z + ((n:Ser)-1)*c d*t.z^2)) 2 := by
  have hp : OrdGe u.o (u.P*t.z) 0 :=
    (u.ho.ge_mul t.ordinary.speed.bound t.ge_z).mono (by norm_num)
  have hd := t.small_deriv h.err (sub_mem hm (t.approx_mem a b d))
  have hh := raise (raise h.err hp) (u.bounded (add_mem (natCast_mem _ n) (one_mem _)))
  convert hd.add u.ho hh using 1
  unfold δ
  simp only [map_sub,map_add,derivative_mul,show derivative ℂ (c a) = 0 from derivative_C _,
    show derivative ℂ (c b) = 0 from derivative_C _,show derivative ℂ (c d) = 0 from derivative_C _,
    pow_two,t.dz]
  ring

theorem Scalar.next (hv : Scalar t y (u.P*t.z) speed) {n : ℕ}
    (h : Scalar t y (t.jet x n) p) (hm : x ∈ u.E) :
    Scalar t y (t.jet x (n+1)) (advance p n) := by
  obtain ⟨a,b,d,ha,hb,hd,h⟩ := h
  let q : Triple := ⟨times (Packed.const (n+1)) p.a,times (Packed.const n) p.b,
    times (Packed.const ((n:ℤ)-1)) p.d⟩
  let A := ((n:ℂ)+1)*a
  let B := (n:ℂ)*b
  let D := ((n:ℂ)-1)*d
  have hh : Scalar t y (t.approx A B D) q := by
    refine ⟨A,B,D,?_,?_,?_,C_mem _ _,C_mem _ _,C_mem _ _,.inl (sub_self _)⟩
    · simpa only [A,q,map_mul,map_add,map_natCast,map_one,Int.cast_add,Int.cast_one,Int.cast_natCast]
        using (num y (n+1)).mul ha
    · simpa only [B,q,map_mul,map_natCast,Int.cast_natCast] using (num y n).mul hb
    simpa only [D,q,map_mul,map_sub,map_natCast,map_one,Int.cast_sub,Int.cast_one,Int.cast_natCast]
      using (num y ((n:ℤ)-1)).mul hd
  have he : Higher u.o (t.jet x (n+1)-u.P*t.z*t.approx A B D) 2 := by
    rw [normalize]
    simpa only [A,B,D,approx,map_mul,map_sub,map_add,map_natCast,map_one] using
      scaled_error t h (t.jet_mem hm n) n
  obtain ⟨l,r,s,hl,hr,hs,hv⟩ := hv.mul hh
  refine ⟨l,r,s,hl,hr,hs,hv.am,hv.bm,hv.dm,?_⟩
  simpa only [sub_add_sub_cancel] using he.add u.ho hv.err

theorem Scalar.jets (hv : Scalar t y (u.P*t.z) speed)
    (h : Scalar t y (x*t.z) p) (hm : x ∈ u.E) (n : ℕ) :
    Scalar t y (t.jet x n) (Triple.jets p n) := by
  induction n with
  | zero => simpa only [jet,Function.iterate_zero_apply,Nat.zero_add,pow_one,Triple.jets] using h
  | succ n ih => exact hv.next ih hm

end
end QS.ClockExclusion.Triple
