module

public import QS.Lib.ParticularPlaceBalance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A finite expansion at an arbitrary place. The columns are 1, u, w, f.
At the first step u = w = 0. Next u = z and w = 0. Finally u = z and
w = z². The last scale f is the largest of the errors and the next
integral power of z. In particular its order can be fractional relative
to z. Only the two indicated products can feed the last column. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open scoped LaurentSeries WithZero

structure Four (A : Type) where
  a : A
  b : A
  c : A
  d : A

namespace Four

noncomputable section

def scalar (a : ℂ) : Four ℂ := ⟨a,0,0,0⟩
def plus (x y : Four ℂ) : Four ℂ := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def times (μ ν : ℂ) (x y : Four ℂ) : Four ℂ :=
  ⟨x.a*y.a,x.a*y.b+x.b*y.a,x.a*y.c+x.b*y.b+x.c*y.a,
    x.a*y.d+x.d*y.a+μ*(x.b*y.b)+ν*(x.b*y.c+x.c*y.b)⟩
def eul (r : ℂ) (x : Four ℂ) : Four ℂ := ⟨0,x.b,2*x.c,r*x.d⟩

end
end Four

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f u w : F} {h : Curve F k} {μ ν r : ℂ}

noncomputable section

def E (h : Curve F k) (z x : F) := h.diff x / (h.diff z / z)

structure Frame (h : Curve F k) (v : Valuation F ℤᵐ⁰) (z u w f : F)
    (μ ν r : ℂ) : Prop where
  place : IsPlace v
  nz : z ≠ 0
  sz : v z < 1
  nf : f ≠ 0
  sf : v f < 1
  su : v u < 1
  sw : v w < 1
  uf : u = 0 ∨ v f < v u
  uw : u = 0 ∨ v w < v u
  wf : w = 0 ∨ v f < v w
  uu : v (u*u - (w + algebraMap ℂ F μ * f)) < v f
  cross : v (u*w - algebraMap ℂ F ν * f) < v f
  ww : v (w*w) < v f
  eu : E h z u = u
  ew : E h z w = 2*w
  ef : v (E h z f - algebraMap ℂ F r * f) < v f

def vec (u w f : F) (X : Four ℂ) : F :=
  algebraMap ℂ F X.a + algebraMap ℂ F X.b*u +
    algebraMap ℂ F X.c*w + algebraMap ℂ F X.d*f

def Rep (v : Valuation F ℤᵐ⁰) (u w f x : F) (X : Four ℂ) : Prop :=
  v (x - vec u w f X) < v f

variable {x y : F} {X Y : Four ℂ}

theorem smaller (hx : v x ≤ 1) (hy : v y < v f) : v (x*y) < v f := by
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le hx).trans_lt hy

theorem err (nf : f ≠ 0) {b : ℂ} : HasLimit v (x / f) b ↔
    v (x - algebraMap ℂ F b * f) < v f := by
  unfold HasLimit
  rw [← div_lt_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr nf)), ← map_div₀, sub_div,
    mul_div_cancel_right₀ _ nf]

theorem Frame.fp (l : Frame h v z u w f μ ν r) : 0 < v f :=
  pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr l.nf)

theorem Frame.const (l : Frame h v z u w f μ ν r) (a : ℂ) :
    Rep v u w f (algebraMap ℂ F a) (Four.scalar a) := by
  simpa [Rep, vec, Four.scalar] using l.fp

theorem Rep.add (hx : Rep v u w f x X) (hy : Rep v u w f y Y) :
    Rep v u w f (x+y) (X.plus Y) := by
  have he : vec u w f (X.plus Y) = vec u w f X + vec u w f Y := by
    simp only [vec, Four.plus, map_add]; ring
  rw [Rep, he, add_sub_add_comm]
  exact v.map_add_lt hx hy

theorem Frame.vec_limit (l : Frame h v z u w f μ ν r) (X : Four ℂ) :
    HasLimit v (vec u w f X) X.a := by
  unfold HasLimit vec
  rw [show ∀ a b c d : F, a+b+c+d-a = b+c+d by intros; ring]
  exact v.map_add_lt (v.map_add_lt (mul_small (l.place.const_le _) l.su)
    (mul_small (l.place.const_le _) l.sw)) (mul_small (l.place.const_le _) l.sf)

theorem Rep.limit (l : Frame h v z u w f μ ν r) (hx : Rep v u w f x X) :
    HasLimit v x X.a := (l.vec_limit X).congr (lt_trans hx l.sf)

private theorem next (l : Frame h v z u w f μ ν r) {a : ℂ} {b : F}
    (hb : b = 0 ∨ v f < v b) (hs : b = 0 ∨ v y < v b)
    (he : v (algebraMap ℂ F a*b+y) < v f) : v y < v f := by
  rcases hb with rfl | hb
  · simpa using he
  by_cases ha : a = 0
  · simpa [ha] using he
  have hm : v (algebraMap ℂ F a*b) = v b := by rw [map_mul, l.place.const_eq ha, one_mul]
  have hy : v y < v b := hs.resolve_left (by rintro rfl; simp at hb)
  rw [v.map_add_eq_of_lt_left (hy.trans_eq hm.symm), hm] at he
  exact (lt_asymm hb he).elim

theorem Rep.last (l : Frame h v z u w f μ ν r) (hx : Rep v u w f x X)
    (hz : v x < v f) : X.d = 0 := by
  have ha := hx.limit l |>.unique (limit_zero.mpr (hz.trans l.sf)) l.place
  have hv := v.map_sub_lt hz hx
  rw [sub_sub_cancel, vec, ha, map_zero, zero_add, add_assoc] at hv
  have h1 := next l l.uf (a := X.b) (y := algebraMap ℂ F X.c*w + algebraMap ℂ F X.d*f)
    (by
      rcases l.uw with hu | hu
      · exact .inl hu
      right
      exact v.map_add_lt (smaller (l.place.const_le _) hu)
        (smaller (l.place.const_le _) (l.uf.resolve_left (by rintro rfl; simp at hu)))) hv
  have h2 := next l l.wf (a := X.c) (y := algebraMap ℂ F X.d*f)
    (l.wf.imp_right (smaller (l.place.const_le _))) h1
  by_contra hd
  rw [map_mul, l.place.const_eq hd, one_mul] at h2
  exact lt_irrefl _ h2

private theorem product (l : Frame h v z u w f μ ν r) (X Y : Four ℂ) :
    v (vec u w f X * vec u w f Y - vec u w f (Four.times μ ν X Y)) < v f := by
  let c := algebraMap ℂ F
  have he : vec u w f X * vec u w f Y - vec u w f (Four.times μ ν X Y) =
      c (X.b*Y.b) * (u*u - (w+c μ*f)) +
      c (X.b*Y.c+X.c*Y.b) * (u*w - c ν*f) +
      c (X.c*Y.c) * (w*w) + c (X.b*Y.d+X.d*Y.b) * (u*f) +
      c (X.c*Y.d+X.d*Y.c) * (w*f) + c (X.d*Y.d) * (f*f) := by
    simp only [vec, Four.times, c, map_add, map_mul]
    ring
  rw [he]
  have hs {b : F} (hb : v b < 1) : v (b*f) < v f := by
    rw [map_mul]; exact mul_lt_of_lt_one_left l.fp hb
  exact v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
    (smaller (l.place.const_le _) l.uu) (smaller (l.place.const_le _) l.cross))
    (smaller (l.place.const_le _) l.ww)) (smaller (l.place.const_le _) (hs l.su)))
    (smaller (l.place.const_le _) (hs l.sw))) (smaller (l.place.const_le _) (hs l.sf))

theorem Rep.mul (l : Frame h v z u w f μ ν r) (hx : Rep v u w f x X)
    (hy : Rep v u w f y Y) : Rep v u w f (x*y) (Four.times μ ν X Y) := by
  have he := v.map_add_lt (v.map_add_lt (smaller ((hx.limit l).reg l.place) hy)
    (smaller ((l.vec_limit Y).reg l.place) hx)) (product l X Y)
  rw [Rep]
  convert he using 2
  ring

theorem E_mul (h : Curve F k) (z x y : F) :
    E h z (x*y) = E h z x*y + x*E h z y := by
  rw [E, E, E, h.diff_mul]; ring

theorem E_add (h : Curve F k) (z x y : F) :
    E h z (x+y) = E h z x + E h z y := by rw [E, E, E, h.diff_add, add_div]

theorem E_const (h : Curve F k) (z : F) (a : ℂ) :
    E h z (algebraMap ℂ F a) = 0 := by rw [E, h.diff_const, zero_div]

theorem E_le (h : Curve F k) (hv : IsPlace v) (nz : z ≠ 0) (sz : v z < 1) (x : F) :
    v (E h z x) ≤ v x := by
  have h0 := ((ord_pos nz).mpr sz).ne'
  have hn := div_ne_zero (h.euler hv nz h0 nz).1 nz
  rw [E, map_div₀, div_le_iff₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hn)), mul_comm]
  exact h.log_le hv nz h0 x

theorem Rep.euler (l : Frame h v z u w f μ ν r) (hx : Rep v u w f x X) :
    Rep v u w f (E h z x) (Four.eul r X) := by
  have hd := (E_le h l.place l.nz l.sz (x - vec u w f X)).trans_lt hx
  have he := v.map_add_lt hd (smaller (l.place.const_le X.d) l.ef)
  have heq : E h z (x - vec u w f X) = E h z x - E h z (vec u w f X) := by
    rw [E, E, E, h.diff_sub, sub_div]
  rw [heq] at he
  rw [Rep]
  convert he using 2
  simp only [vec, Four.eul, E_add, E_mul, E_const, l.eu, l.ew, map_zero, map_mul, map_ofNat]
  ring

end
end QS.PressurePlace.LiftJet
