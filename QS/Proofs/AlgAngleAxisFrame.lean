module

public import QS.Proofs.AlgAngleAxisRank
public import QS.Proofs.AlgAngleAxisLayers
public import QS.Proofs.AlgFastConicFrame
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The three polar rows after division by r. The angular acceleration
has quadratic coefficient −5 t X² before the radial coupling is added.
The normalized scalar remainder specializes to −7 X²/2. -/

@[expose] public section

namespace QS.Conic20.Axis

open IndependentClock IndependentClock.Direction IndependentClock.Pole IndependentClock.Pole.Formula

noncomputable section

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [CharZero F]
  {D : Derivation ℤ R R} {π : R →+* F} {r t b μ A L C X N I : R} {y : ℕ → R}

structure Coordinates (D : Derivation ℤ R R) (π : R →+* F)
    (r t b μ A L C X N I : R) (y : ℕ → R) : Prop where
  lim : Limit π r t b μ A L C X N I
  exp : Expansion π r y
  nz : r ≠ 0
  dr : D r = r*μ
  conic : angle t b = r*C
  time : y 12 = t
  velocity : y 41 = b
  radial : y 40 = r*A
  spin : y 42+2*y 41 = r*L
  tilt : y 4 = X
  nu : y 1^2*y 2 = N
  pol : y 35 = I
  da : D (y 40) = y 44-3*y 40^2+y 12*y 41*y 40
  db : D (y 41) = y 42+(y 12*y 41-y 40)*y 41
  ds : D (y 42) = y 45+(-6*y 40+2*y 12*y 41)*y 42

namespace Coordinates

variable (p : Coordinates D π r t b μ A L C X N I y)
include p

theorem acceleration :
    ∃ v, 2*(D A+μ*A) = 2*(2+t*b)*A+X+(3*t+b)*N+r*v ∧
      π v = -6*π A^2+π A*π X := by
  obtain ⟨_,v,_,he,_,hv⟩ := p.exp.radial
  simp [l₀,l₁,Formula.t,a,Formula.b,x,n,value] at he
  refine ⟨-6*A^2+A*X+v,?_,by rw [map_add,hv,add_zero,map_add,map_mul,map_mul,map_neg,
    map_pow,map_ofNat]⟩
  have ha := p.da
  rw [p.time,p.velocity,p.radial,p.tilt,p.nu] at he
  rw [p.time,p.velocity,p.radial,D.leibniz,smul_eq_mul,smul_eq_mul,p.dr] at ha
  apply mul_left_cancel₀ p.nz
  linear_combination 2*ha+he

omit [CharZero F] in
theorem angular :
    ∃ v, 2*(D L+μ*L) = 4*t*b*L+b*X+(26-10*t^2-9*t*b-4*b^2)*N+r*v ∧
      π v = -13*π t*π A*π X-5*π t*π X^2 := by
  obtain ⟨v,he,hv⟩ := p.exp.angular
  simp [b₀,b₁,Formula.t,a,Formula.b,s,x,n,add,mul,value] at he
  have hd : D 2 = 0 := by simpa using D.map_natCast 2
  have hl : 2*D (y 42+2*y 41) = 2*(-6*y 40+2*y 12*y 41)*(y 42+2*y 41)+
      r*((-13*y 12*y 40-12*y 40*y 41+y 41-5*(y 42+2*y 41))*y 4+
        (26-10*y 12^2-9*y 12*y 41-2*y 40^2-21*y 40-4*y 41^2)*(y 1^2*y 2))+r^2*v := by
    rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,p.ds,p.db,hd]
    linear_combination he
  rw [p.spin,p.radial,p.time,p.velocity,p.tilt,p.nu,D.leibniz,smul_eq_mul,smul_eq_mul,p.dr] at hl
  refine ⟨-12*A*L+(-13*t*A-12*A*b-5*L)*X+(-2*r*A^2-21*A)*N+v,?_,?_⟩
  · apply mul_left_cancel₀ p.nz
    linear_combination hl
  rw [p.time,p.tilt] at hv
  simp only [map_add,map_mul,map_sub,map_neg,map_ofNat,p.lim.stop,p.lim.ang,p.lim.nu,hv]
  ring

theorem pressure :
    ∃ v, row t b A L C X N I+r*v = 0 ∧ π v = -7*π X^2/2 := by
  obtain ⟨u,v,w,he,hu,hw⟩ := p.exp.residual
  rw [p.spin,p.radial,p.time,p.velocity,p.tilt,p.nu,p.pol,Compact.split,p.conic] at he
  rw [p.tilt] at hu hw
  refine ⟨A^2*(-4*(r*A)+16*(r*A)^2+64*t^2+44*t*b)+28*A*t*L+4*L^2+(A*u+L*v)+w,?_,?_⟩
  · apply mul_left_cancel₀ p.nz
    unfold row at he ⊢
    linear_combination he
  simp only [map_mul,map_add,map_pow,map_neg,map_ofNat,p.lim.small,p.lim.stop,p.lim.sign,
    p.lim.radial,p.lim.ang,hu,hw]
  ring

end Coordinates
end
end QS.Conic20.Axis

/-! Lift the scaled Laurent germs into the ring where the two
comparisons are made. Here n denotes the original n divided by k²
and j denotes the original n. -/

namespace QS.Conic20.Axis

open IndependentClock IndependentClock.Direction IndependentClock.Pole.Double

noncomputable section

variable {K F : Type*} [Field K] [Field F] [CharZero F] {R : Subring K}
  {x : ℕ → K} {D : Derivation ℤ K K} {d : Derivation ℤ R R}
  {π : R →+* F} {δ : Derivation ℤ F F}
  {r t b μ A L C X E n i j : R} {e : K}

structure Lifted (x : ℕ → K) (D : Derivation ℤ K K) (e : K)
    (d : Derivation ℤ R R) (r t b μ A L C X E n i j : R) : Prop where
  frame : Spin.Frame x D e t.val b.val r.val A.val L.val C.val X.val E.val
  given : Given R x t.val b.val r.val A.val L.val C.val X.val E.val
  extra : ∀ a ∈ Conic20.extra, x a ∈ R
  nval : n.val = x 1^2*x 2
  ival : i.val = x 35
  jval : j.val = x 2
  deriv : ∀ a : R, (d a).val = (e • D) a.val
  dr : d r = r*μ

namespace Lifted

variable (f : Lifted x D e d r t b μ A L C X E n i j)
include f

theorem nz : r ≠ 0 := fun h => f.frame.nz (congrArg Subtype.val h)

theorem conic : angle t b = r*C := by
  apply Subtype.ext
  change R.subtype (angle t b) = _
  unfold angle
  rw [map_sub,map_pow,map_add,map_mul,map_mul,map_add,map_pow,map_one,map_ofNat]
  exact f.frame.c

theorem dt : d t = (1+t^2)*b := by
  apply Subtype.ext
  rw [f.deriv]
  exact f.frame.dt

theorem db : d b = (-2+t*b)*b+r*(L-A*b) := by
  apply Subtype.ext
  rw [f.deriv]
  change e*D b.val = _
  simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_neg,
    show ∀ a b : R, (a-b).val = a.val-b.val from fun _ _ => rfl,
    show (2:R).val = (2:K) from map_ofNat R.subtype 2]
  rw [f.frame.db]
  linear_combination f.frame.l

theorem dc : d C+μ*C = 2*t*b*C+2*(b+2*t)*(L-A*b) := by
  have hh : d (r*C) = r*(2*t*b*C+2*(b+2*t)*(L-A*b)) := by
    apply Subtype.ext
    rw [f.deriv,Subring.coe_mul]
    exact (f.frame.first f.given f.extra).dc
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,f.dr] at hh
  apply mul_left_cancel₀ f.nz
  linear_combination hh

theorem di : d (E*i)+μ*(E*i) = t*b*(E*i)-r*(A*(E*i)) := by
  have hh : d (r*(E*i)) = r*(t*b*(E*i)-r*(A*(E*i))) := by
    apply Subtype.ext
    rw [f.deriv]
    simp only [Subring.coe_mul,show ∀ a b : R, (a-b).val = a.val-b.val from fun _ _ => rfl,f.ival]
    exact (f.frame.first f.given f.extra).di
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,f.dr] at hh
  apply mul_left_cancel₀ f.nz
  linear_combination hh

theorem dx : d X+μ*X = t*b*X+2*t*(E*n)+r*(-A*X+X^2+(E*j)^2-(E*n)^2) := by
  have hh : d (r*X) = r*(t*b*X+2*t*(E*n)+r*(-A*X+X^2+(E*j)^2-(E*n)^2)) := by
    apply Subtype.ext
    rw [f.deriv,Subring.coe_mul]
    change e*D (r.val*X.val) = _
    simp only [Subring.coe_mul,Subring.coe_add,Subring.coe_pow,Subring.coe_neg,
      show ∀ a b : R, (a-b).val = a.val-b.val from fun _ _ => rfl,
      show (2:R).val = (2:K) from map_ofNat R.subtype 2,
      f.nval,f.jval]
    rw [← f.frame.xeq,D.leibniz,smul_eq_mul,smul_eq_mul,f.frame.de,f.frame.orbit.model.d_x]
    have hy := f.frame.teq
    have hx := f.frame.xeq
    rw [f.frame.ee] at hy hx ⊢
    linear_combination (t.val*b.val-r.val*A.val+r.val*E.val*x 4+r.val*X.val)*hx+
      2*r.val*E.val*x 1^2*x 2*hy
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,f.dr] at hh
  apply mul_left_cancel₀ f.nz
  linear_combination hh

theorem dn : d (E*n)+μ*(E*n) = (-2+t*b)*(E*n)+r*((-A+2*X)*(E*n)) := by
  have hh : d (r*(E*n)) = r*((-2+t*b)*(E*n)+r*((-A+2*X)*(E*n))) := by
    apply Subtype.ext
    rw [f.deriv,Subring.coe_mul,Subring.coe_mul]
    change e*D (r.val*(E.val*n.val)) = _
    simp only [Subring.coe_mul,Subring.coe_add,Subring.coe_neg,
      show (2:R).val = (2:K) from map_ofNat R.subtype 2,f.nval]
    rw [← mul_assoc r.val,← f.frame.ee]
    simp only [sq,D.leibniz,smul_eq_mul,f.frame.de,f.frame.orbit.model.d_ki,
      f.frame.orbit.model.d_nu]
    have hp := f.frame.inv
    have hx := f.frame.xeq
    rw [f.frame.ee] at hp hx ⊢
    linear_combination 2*r.val*E.val*x 1^2*x 2*(hx-hp)
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,f.dr] at hh
  apply mul_left_cancel₀ f.nz
  linear_combination hh

end Lifted
end
end QS.Conic20.Axis

/-! The two comparisons on one normal frame. The first takes place
modulo r, the second over a field with r=b=0. -/

namespace QS.Conic20.Axis.Lifted

open IndependentClock IndependentClock.Direction IndependentClock.Pole.Double ActiveClock

noncomputable section

variable {K F : Type*} [Field K] [Field F] [CharZero F] {R : Subring K}
  {x : ℕ → K} {D : Derivation ℤ K K} {d : Derivation ℤ R R}
  {π : R →+* F} {δ : Derivation ℤ F F}
  {r t b μ A L C X E n i j : R} {e : K}

variable (f : Lifted x D e d r t b μ A L C X E n i j)
include f

theorem divides (g : R →+* F) (hu : ∀ a, g a ≠ 0 → IsUnit a)
    (hr : g r = 0) (hb : g b = 0) :
    Divides r t b A L C X (E*n) (E*i) := by
  obtain ⟨δ',hd⟩ := reduce_derivation r d ⟨μ,f.dr⟩
  have p : Specialize (e • D) d δ' (reduce r) r μ :=
    ⟨f.frame.nz,f.deriv,hd,(f.deriv _).symm.trans (congrArg Subtype.val f.dr),reduce_self r⟩
  apply divisibility g hu hr hb (δ := δ') (μ := μ)
  rw [map_mul,map_mul]
  apply p.normal
  rw [f.nval,f.ival]
  exact f.frame.first f.given f.extra

omit [CharZero F] in
theorem nu_unit (π : R →+* F) : π n ≠ 0 := by
  have hk := f.given.fixed 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hi := f.given.fixed 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have he : n*((⟨_,hk⟩:R)^2*⟨_,hi⟩) = 1 := by
    apply Subtype.ext
    rw [Subring.coe_mul,Subring.coe_mul,Subring.coe_pow,Subring.coe_one,f.nval]
    change x 1^2*x 2*(x 0^2*x 3) = 1
    rw [show x 1^2*x 2*(x 0^2*x 3) = (x 0*x 1)^2*(x 2*x 3) by ring,
      f.frame.orbit.model.guard_k,f.frame.orbit.model.guard_nu,one_pow,mul_one]
  exact (isUnit_iff_exists_inv.mpr ⟨_,he⟩).map π |>.ne_zero

theorem limit (hr : π r = 0) (hb : π b = 0)
    (hd : Divides r t b A L C X (E*n) (E*i))
    (comm : ∀ a, δ (π a) = π (d a)) :
    Limit π r t b μ A L C X (E*n) (E*i) := by
  have hi : π (E*n) = 0 → π (E*i) = 0 := by
    rw [map_mul,map_mul]
    intro he
    rw [(mul_eq_zero.mp he).resolve_right (f.nu_unit π),zero_mul]
  have hp : π A = 1 ∨ π L = 1 ∨ π C = 1 ∨ π X = 1 ∨ π (E*n) ≠ 0 := by
    have hu (z : R) (hz : z.val = 1) : π z = 1 := by rw [show z = 1 from Subtype.ext hz,map_one]
    rcases f.frame.pivot with h|h|h|h|h
    · exact .inl (hu A h)
    · exact .inr (.inl (hu L h))
    · exact .inr (.inr (.inl (hu C h)))
    · exact .inr (.inr (.inr (.inl (hu X h))))
    exact .inr (.inr (.inr (.inr (by rw [map_mul,hu E h,one_mul]; exact f.nu_unit π))))
  apply values π hr hb hd hi hp f.conic
  intro hc
  have num (a : ℕ) [a.AtLeastTwo] : δ (OfNat.ofNat a) = 0 := δ.map_natCast a
  have hx : δ (π X) = 0 := by
    rcases hc with h|h|h <;> simp only [h,map_neg,num,neg_zero,Derivation.map_one_eq_zero]
  have dx := congrArg π f.dx
  rw [map_add,← comm,hx,zero_add] at dx
  simpa only [map_mul,map_ofNat,map_add,hr,zero_mul,add_zero] using dx

end
end QS.Conic20.Axis.Lifted

/-! Connect the specialized system to the scaled pressure rows, in
the same differential ring in which r divides the five coordinates. -/

namespace QS.Conic20.Axis.Lifted

open IndependentClock IndependentClock.Direction IndependentClock.Pole.Double

noncomputable section

variable {K F : Type*} [Field K] [Field F] [CharZero F] {R : Subring K}
  {x : ℕ → K} {D : Derivation ℤ K K} {d : Derivation ℤ R R}
  {π : R →+* F} {δ : Derivation ℤ F F}
  {r t b μ A L C X E n i j : R} {e : K}

variable (f : Lifted x D e d r t b μ A L C X E n i j)
include f

theorem point : ∃ w, Point (r*E) r x w quad := by
  obtain ⟨e',r',E',_,hr,hE,g⟩ := f.frame.start f.given
  rw [show r' = r from Subtype.ext hr,show E' = E from Subtype.ext hE] at g
  rw [← g.fact]
  exact Spin.point g f.extra f.frame.orbit.identities

theorem coordinates (hl : Limit π r t b μ A L C X (E*n) (E*i)) :
    ∃ y, Coordinates d π r t b μ A L C X (E*n) (E*i) y := by
  obtain ⟨w,hw⟩ := f.point
  have hw' : Point (r*E) r x w ActiveClock.Polar.quadState :=
    fun a ha => hw a (List.mem_append_left _ ha)
  let y := adjust E w
  have he : (r*E).val = e := f.frame.ee.symm
  have ht : y 12 = t := by
    apply Subtype.ext
    rw [hw'.coord 12 (by decide) (by decide) (by decide) (by decide),he,
      show Pole.up 12 = 1 by decide,pow_one,f.frame.teq]
  have hb : y 41 = b := by
    apply Subtype.ext
    rw [hw'.coord 41 (by decide) (by decide) (by decide) (by decide),he,
      show Pole.up 41 = 1 by decide,pow_one,f.frame.beq]
  have ha : y 40 = r*A := by
    apply Subtype.ext
    rw [hw'.coord 40 (by decide) (by decide) (by decide) (by decide),he,
      show Pole.up 40 = 1 by decide,pow_one,f.frame.a]; rfl
  have hs : (y 42).val = e^2*x 42 := by
    rw [hw'.coord 42 (by decide) (by decide) (by decide) (by decide),he]; rfl
  have hL : y 42+2*y 41 = r*L := by
    apply Subtype.ext
    rw [hb,Subring.coe_add,Subring.coe_mul,Subring.coe_mul,hs,
      show (2:R).val = (2:K) from map_ofNat R.subtype 2]
    exact f.frame.l
  have h₄₄ : (y 44).val = e^2*x 44 := by
    rw [hw'.coord 44 (by decide) (by decide) (by decide) (by decide),he]; rfl
  have h₄₅ : (y 45).val = e^3*x 45 := by
    rw [hw'.coord 45 (by decide) (by decide) (by decide) (by decide),he]; rfl
  have hE := (mul_eq_zero.mp ((map_mul π E n).symm.trans hl.nu)).resolve_right (f.nu_unit π)
  have ex : Expansion π r y := by
    apply pointExpansion hw f.frame.orbit.identities (by rw [he]; exact f.frame.inv)
      rfl hl.small hE
    · simpa [y,adjust,other] using (show π (y 12)^2 = 1 by rw [ht,hl.sign])
    · simpa [y,adjust,other] using (show π (y 40) = 0 by rw [ha,map_mul,hl.small,zero_mul])
    · simpa [y,adjust,other] using (show π (y 41) = 0 by rw [hb,hl.stop])
    · have h₀ : π (y 42) = 0 := by
        rw [eq_sub_of_add_eq hL,hb,map_sub,map_mul,map_mul,hl.small,hl.stop,
          zero_mul,mul_zero,sub_zero]
      simpa [y,adjust,other] using h₀
  refine ⟨y,hl,ex,f.nz,f.dr,f.conic,ht,hb,ha,hL,?_,?_,?_,?_,?_,?_⟩
  · have hu := hw 4 (by decide)
    simp [Relation,Pole.up,Pole.down,tag,ActiveClock.Polar.grade,he,f.frame.xeq] at hu
    simp only [y,adjust,show other 4 = 0 by decide,pow_zero,one_mul]
    exact (hu.resolve_right f.nz).symm
  · have hu := hw 2 (by decide)
    simp [Relation,Pole.up,Pole.down,tag,ActiveClock.Polar.grade] at hu
    have hk : (y 1).val = x 1 := hw'.plain 1 (by decide) (by decide)
      (by decide) (by decide) (by decide)
    apply Subtype.ext
    rw [Subring.coe_mul,Subring.coe_mul,Subring.coe_pow,hk,f.nval]
    simp [y,adjust,other,← hu,mul_left_comm]
  · have hu := hw 35 (by decide)
    simp [Relation,Pole.up,Pole.down,tag,ActiveClock.Polar.grade] at hu
    apply Subtype.ext
    simp [y,adjust,other,f.ival,hu]
  · apply Subtype.ext
    rw [ht,hb,ha,f.deriv,Subring.coe_mul]
    simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_pow,
      show ∀ a b : R, (a-b).val = a.val-b.val from fun _ _ => rfl,
      show (3:R).val = (3:K) from map_ofNat R.subtype 3,h₄₄]
    exact f.frame.da
  · apply Subtype.ext
    rw [ht,hb,ha,f.deriv]
    simp only [Subring.coe_add,Subring.coe_mul,
      show ∀ a b : R, (a-b).val = a.val-b.val from fun _ _ => rfl,hs]
    exact f.frame.db
  apply Subtype.ext
  rw [ht,hb,ha,f.deriv,hs]
  simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_neg,h₄₅,hs,
    show (6:R).val = (6:K) from map_ofNat R.subtype 6,
    show (2:R).val = (2:K) from map_ofNat R.subtype 2]
  exact f.frame.ds

theorem exclude (hr : π r = 0) (hb : π b = 0)
    (hd : Divides r t b A L C X (E*n) (E*i))
    (comm : ∀ a, δ (π a) = π (d a)) : False := by
  have hl := f.limit hr hb hd comm
  obtain ⟨y,g⟩ := f.coordinates hl
  have he := (mul_eq_zero.mp ((map_mul π E n).symm.trans hl.nu)).resolve_right (f.nu_unit π)
  have hx : δ (π X) = 0 := by
    rw [comm,eq_sub_of_add_eq f.dx]
    simp [hl.rate,hl.small,hl.stop,he]
  refine Comparison.exclude (D := d) (δ := δ) ⟨hl,hd,comm,fun _ _ => mul_left_cancel₀ f.nz,
    f.dr,f.conic,f.dt,f.db,f.dc,f.di,g.acceleration,g.angular,⟨_,f.dx,?_⟩,⟨_,f.dn,?_⟩,?_⟩
  · simp [he]
  · simp [he]
  obtain ⟨v,hv,hv'⟩ := g.pressure
  refine ⟨v,hv,?_⟩
  rw [hv',div_eq_mul_inv,sq]
  have h₂ : δ 2 = 0 := δ.map_natCast 2
  have h₇ : δ 7 = 0 := δ.map_natCast 7
  simp [δ.leibniz,δ.leibniz_inv,h₂,h₇,hx]

end
end QS.Conic20.Axis.Lifted
