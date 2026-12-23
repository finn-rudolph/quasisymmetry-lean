module

public import QS.Lib.ClockCurveBranchLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Arithmetic and differentiation in the window. -/

public section

namespace QS.ClockCurve.Curve.Branch.Layer

open MomentField ActiveClock LaurentSeries TaylorField IntermediateField

variable {u : Curve} {w : EndPlace u} {B : Base w}
variable {l : Layer B} {x y : Ser} {a b d f A C D F : ℂ}

theorem quadTail (l : Layer B) : l.Tail (B.h^2-c l.δ*l.e) := by
  rcases l.quad with ⟨hd,hne⟩|⟨hd,he⟩
  · rw [hd,map_zero,zero_mul,sub_zero]
    rcases lt_or_gt_of_ne hne with hh|hh
    · exact Tail.of_gt (Or.inr (by rw [w.law.pow B.hn]; push_cast; exact hh))
    exact ⟨1,Or.inr hh,by rw [map_one,one_mul,sub_self]; exact Higher.zero _ _⟩
  rw [hd,map_one,one_mul,he,sub_self]
  exact Tail.zero _

theorem J.ord (hx : l.J x a b d f) : OrdGe w.o (x-c a) (w.o B.h) := by
  have hm := largeM B d
  have hh := hx.rem.mono (by linarith [B.pos] : w.o B.h ≤ 3/2*w.o B.h)
  have he := hh.add w.law (Higher.of_ge hm (by linarith [B.pos]))
  have hb := w.law.ge_mul (w.mem.mp (w.const b)) (OrdGe.of_eq (rfl : w.o B.h = _))
  rw [zero_add] at hb
  simpa only [sub_add_cancel] using w.law.ge_add he.ge hb

theorem hide (l : Layer B) (hx : Higher w.o x (3/2*w.o B.h)) (hy : OrdGe w.o y (w.o B.h)) :
    l.Tail (x*y) := Tail.of_gt ((hx.mul_ge w.law hy).mono (by linarith [l.hi]))

theorem J.mul (hx : l.J x a b d f) (hy : l.J y A C D F) :
    l.J (x*y) (a*A) (a*C+b*A) (a*D+d*A)
      (a*F+f*A+l.δ*(b*C)+l.χ*(b*D+d*C)) := by
  have h₁ := l.hide hx.rem hy.ord
  have h₂ := l.hide hy.rem (show OrdGe w.o (c b*B.h+c d*B.m) (w.o B.h) from
    w.law.ge_add (by simpa only [zero_add] using w.law.ge_mul (w.mem.mp (w.const b)) (OrdGe.of_eq (rfl : w.o B.h = _))) (Higher.of_ge (largeM B d) (by linarith [B.pos])).ge)
  have h₃ : l.Tail (B.m*B.m) := by
    have hh : OrdGe w.o B.m (3/2*w.o B.h) := B.mo.imp_right (fun h => h.ge)
    exact Tail.of_gt (Higher.of_ge (w.law.ge_mul hh hh) (by linarith [l.hi,B.pos]))
  have h₄ := (l.quadTail.smul (b*C)).add ((Tail.of_gt l.cross).smul (b*D+d*C))
  unfold Layer.J at *
  convert (((hx.smul A).add (hy.smul a)).add ((h₁.add h₂).add (h₃.smul (d*D)))).add h₄ using 1
  simp only [map_add,map_mul]
  ring

theorem J.inv (hx : l.J x a b d f) (ha : a ≠ 0) :
    l.J x⁻¹ a⁻¹ (-b/a^2) (-d/a^2)
      (-f/a^2 + (l.δ*b^2 + l.χ*(2*b*d))/a^3) := by
  let g := -f/a^2 + (l.δ*b^2 + l.χ*(2*b*d))/a^3
  let y := c a⁻¹ + c (-b/a^2)*B.h + c (-d/a^2)*B.m + c g*l.e
  have hy : l.J y a⁻¹ (-b/a^2) (-d/a^2) g := by
    unfold Layer.J y
    rw [sub_self]
    exact Tail.zero _
  have he : l.J (x*y) 1 0 0 0 := by
    convert hx.mul hy using 1 <;> (try unfold g) <;> field_simp <;> ring
  have hz : l.Tail (1-x*y) := by
    simpa only [Layer.J,map_one,map_zero,sub_zero,sub_self,zero_mul,add_zero] using (J.const l 1).sub he
  have hu : w.small (x-c a) := Higher.of_ge hx.ord B.pos
  obtain ⟨hn,ho⟩ := hu.unit ha
  have hh := w.law.ge_mul hx.ord (w.mem.mp (w.const a⁻¹))
  rw [add_zero] at hh
  have hq : Higher w.o ((1-x*y)*((x-c a)*c a⁻¹)) (w.o l.e) :=
    (hz.large.mul_ge w.law hh).mono (by linarith [l.hi])
  have hj : l.Tail ((1-x*y)*((x-c a)*c a⁻¹)*x⁻¹) :=
    Tail.of_gt (by simpa only [add_zero] using hq.mul_ge w.law (w.mem.mp (w.inv_mem ho.le)))
  change l.Tail (x⁻¹-y)
  convert (hz.smul a⁻¹).sub hj using 1
  rw [map_inv₀]
  have := (map_ne_zero c).mpr ha
  field_simp
  ring

theorem J.Der (hx : l.J x a b d f) (hm : x ∈ u.E) :
    l.J (derivative ℂ x) 0 (rate u*b) (rate u*(3/2)*d) (rate u*l.s*f) := by
  have hr := w.log_near l.em l.ne
  have hq : Higher w.o (derivative ℂ l.e-c (rate u*l.s)*l.e) (w.o l.e) := by
    rw [show rate u*l.s = EndPlace.rate u (w.index l.e) by
      unfold rate s EndPlace.rate; push_cast; ring]
    have hh := Higher.mul_ge hr w.law (OrdGe.of_eq (rfl : w.o l.e = _))
    rwa [sub_mul,div_mul_cancel₀ _ l.ne,zero_add] at hh
  unfold Layer.J at *
  have ht := hx.Der (sub_mem hm (add_mem (add_mem (add_mem (C_mem _ _)
    (mul_mem (C_mem _ _) B.hm)) (mul_mem (C_mem _ _) B.mm)) (mul_mem (C_mem _ _) l.em)))
  convert ht.add ((Tail.of_gt hq).smul f) using 1
  simp only [map_sub,map_add,derivative_mul,derivative_C,B.dh,B.dm,map_zero,map_mul]
  ring

end QS.ClockCurve.Curve.Branch.Layer
