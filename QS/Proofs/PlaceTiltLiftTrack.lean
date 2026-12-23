module

public import QS.Proofs.PlaceTiltLiftTaylor
import Mathlib.Tactic.Ring

/-! Simultaneous evaluation in true Taylor series and in the homogeneous
linearization. The d-column of the latter measures the difference from
the proposed series, whether or not its order is integral. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Taylor

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f x y : F} {h : Curve F k} {a b : ℕ → ℂ}
  {X Y : Seq} {L H : J} {m : ℕ} {r : ℚ} {d : ℂ}

structure Track (v : Valuation F ℤᵐ⁰) (z f : F) (m : ℕ) (a b : ℕ → ℂ)
    (x : F) (X : Seq) (L : J) : Prop where
  head : atC a X 0 = L.a.val b
  bound : v (x - (cut z a X (m+1) + algebraMap ℂ F (L.d.val b)*f)) < v f

namespace Track

theorem add (hx : Track v z f m a b x X L) (hy : Track v z f m a b y Y H) :
    Track v z f m a b (x+y) (plus X Y) (J.plus L H) := by
  constructor
  · simp only [atC,plus,J.plus,J.val_sum]; rw [← hx.head,← hy.head]; rfl
  · rw [cut_plus,J.plus,J.val_sum,map_add]
    convert v.map_add_lt hx.bound hy.bound using 2
    ring

variable (l : Step v z f m r d)
include l

theorem const {B C : Formula} (he : B.val a = C.val b) :
    Track v z f m a b (algebraMap ℂ F (B.val a)) (scalar B) (J.const C) := by
  refine ⟨he,?_⟩
  simpa [cut_scalar,J.const,val] using l.fp

theorem num (i : ℤ) : Track v z f m a b (i : F) (scalar (.c i)) (J.const (.c i)) := by
  simpa only [val,map_intCast] using const (a := a) (b := b) l (B := .c i) (C := .c i) rfl

theorem param : Track v z f m a b z Z hom.Z := by
  refine ⟨rfl,?_⟩
  simpa [cut_Z,hom,spec,val] using l.fp

theorem lim (hx : Track v z f m a b x X L) : HasLimit v x (L.a.val b) := by
  rw [← hx.head]
  apply (cut_lim l.place l.sz a X (m+1)).congr
  simpa only [← sub_sub,sub_add_cancel] using v.map_add_lt (hx.bound.trans l.st) (mul_small (l.place.const_le (L.d.val b)) l.st)

theorem mul (hx : Track v z f m a b x X L) (hy : Track v z f m a b y Y H) :
    Track v z f m a b (x*y) (times X Y) (hom.mul L H) := by
  constructor
  · simp only [atC,times,J.val_prod,Spec.mul,J.times]
    rw [← hx.head,← hy.head]; rfl
  · have hs {u : F} (hu : v u < 1) : v (u*f) < v f := by
      rw [map_mul]; exact mul_lt_of_lt_one_left l.fp hu
    have hu : HasLimit v (cut z a Y (m+1)) (H.a.val b) := by
      rw [← hy.head]; exact cut_lim l.place l.sz _ _ _
    have hv := hx.lim l
    have he := v.map_add_lt (v.map_add_lt
      (smaller (hv.reg l.place) hy.bound) (smaller (hu.reg l.place) hx.bound))
      (v.map_add_lt ((error_mul l.place l.sz l.nz a X Y (m+1)).trans_le l.zs)
        (v.map_add_lt (smaller (l.place.const_le (H.d.val b)) (hs hv))
          (smaller (l.place.const_le (L.d.val b)) (hs hu))))
    simp only [hom,spec,Spec.mul,J.times,J.val_sum,J.val_prod,val,Int.cast_zero,
      zero_mul,add_zero,map_add,map_mul]
    convert he using 2
    ring

theorem euler (h : Curve F k) (hr : b 8 = r) (hx : Track v z f m a b x X L) :
    Track v z f m a b (E h z x) (eul X) (J.eul hom.R L) := by
  constructor
  · simp [atC,eul,J.eul,J.val_prod,val]
  · have hd := (E_le h l.place l.nz l.sz _).trans_lt hx.bound
    have he := v.map_add_lt hd (smaller (l.place.const_le (L.d.val b)) (l.ef h))
    have hsub (x y : F) : E h z (x-y) = E h z x - E h z y := by
      rw [E,E,E,h.diff_sub,sub_div]
    rw [hsub,E_add,cut_eul (l.ez h),E_mul,E_const] at he
    simp only [J.eul,hom,spec,J.val_prod,val,hr,map_mul]
    convert he using 2
    ring

theorem last (hx : Track v z f m a b 0 X L) :
    d * atC a X (m+1) + L.d.val b = 0 := by
  have he := hx.bound
  rw [zero_sub,v.map_neg,cut] at he
  let c := algebraMap ℂ F
  have hm := v.map_sub_lt (he.trans l.sf)
    (v.map_add_lt (smaller (l.place.const_le (atC a X (m+1))) (l.zs.trans_lt l.sf))
      (smaller (l.place.const_le (L.d.val b)) l.sf))
  rw [add_assoc,add_sub_cancel_right] at hm
  rw [lower l.place l.sz l.nz hm,zero_add] at he
  have hv := v.map_sub_lt he
    (smaller (l.place.const_le (atC a X (m+1))) ((err l.nf).mp l.limit))
  have hh : v (c (d * atC a X (m+1) + L.d.val b) * f) < v f := by
    convert hv using 2
    simp only [c,map_add,map_mul]; ring
  by_contra hn
  rw [map_mul,l.place.const_eq hn,one_mul] at hh
  exact lt_irrefl _ hh

end Track
end
end QS.PressurePlace.LiftJet.Line.Taylor
