module

public import QS.Proofs.AngularHOneMag
public import QS.Proofs.AngularHOne
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The three signed laws on the horizon of `ParticularAlgebraicity`. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open Pressure AngularHOne

noncomputable section

namespace Bands

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {p : AngularHOne.Frame A} {D : Derivation ℂ A A} {J n : A} {d : ℕ → A}
  {r : Profile} {W : A}

theorem fromConstants (d : ℕ → ℂ) (j N : ℂ)
    (hj : J^2 = -1) (hj' : J = algebraMap ℂ A j) (hn : n = algebraMap ℂ A N)
    (h19 : d 19 = 0) : Linked J n (fun i => algebraMap ℂ A (d i)) (Signed.profileH d j N) := by
  refine ⟨hj,?_,?_,?_,?_,?_⟩
  · rw [hj',hn]; exact map_mul _ _ _
  · rw [hj']; exact map_mul _ _ _
  · simp only [Signed.profileH,hj',map_sub,map_pow,map_mul,map_ofNat]
  · rw [h19,map_zero]
  simp only [Signed.profileH,Symbols.profile,Symbols.Form.value,Symbols.Form.scale,map_intCast,
    map_sub,map_mul,map_add]
  push_cast
  ring

theorem corrected (e : Linked J n d r) (v : A)
    (F : ℕ → Cert.CPoly → A) (hf : F = coefficient p D J n d)
    (dx : D p.x = p.x^2+p.c^2*(-p.l^2*n^2+n^2)-2*p.l*n*(p.c*J*p.t)-p.L*p.x)
    (dt : D p.t = p.b*(p.t^2-1)) (db : D p.b = p.s-p.L*p.b)
    (dy : D p.y = 2*(1-p.x-p.a)*p.y) (dc : D p.c = -p.L*p.c)
    (dl : D p.l = 2*(p.x-1)*p.l)
    (hq : p.Compare (p.radial D r) (ca p J n) (-(F 1 q)))
    (hs : p.Compare (p.angular D r) (cs p D J n d) (-J*F 2 spin))
    (dw : D W = (4-2*p.a-4*p.L-p.x)*W+p.c*p.y*v)
    (hm : p.Compare (-(W+p.rem D+p.y*(p.x*F 2 MTest.tilt)))
      (cm p D J n d) (F 3 MTest.inv)) :
    p.Laws D r W := by
  subst F
  have move := p.move D r (R := p.l^2*n^2-n^2) (by rw [dx,AngularHOne.Frame.z,e.Z]; ring)
  have f : p.Flow D := ⟨p.velocity D r move,dt,db,dy,dc,dl⟩
  have g := f.core (d := algebraMap ℂ A r.d) hq.zero hs.zero
  refine ⟨⟨dt,db,dy,dc,dl,move,qLaw g e hq,sLaw g e hs⟩,?_,?_⟩
  · rw [dw,map_add,map_mul _ (p.c*p.y),p.cy,zero_mul,add_zero]
  have press := hm.m (redFifth g e) (redInv g e)
  obtain ⟨b,hb⟩ := tiltLaw p D e
  rw [hb] at press
  have sq := p.square
  simp only [map_add,map_mul,map_sub,map_one,map_pow] at sq press ⊢
  linear_combination press-p.proj b*sq

/-- Specialize the ring operations before inserting the Laurent series.
In particular, no reduction of a Laurent derivative is needed here. -/
theorem onHorizon {w : Polar} {u : Signed w} {p : AngularHOne.Frame u.horizon}
    {D : Derivation ℂ u.horizon u.horizon} {J n : u.horizon} {d : ℕ → u.horizon}
    {r : Profile} {W : u.horizon} (e : Linked J n d r) (v : u.horizon)
    (F : ℕ → Cert.CPoly → u.horizon) (hf : F = coefficient p D J n d)
    (dx : D p.x = p.x^2+p.c^2*(-p.l^2*n^2+n^2)-2*p.l*n*(p.c*J*p.t)-p.L*p.x)
    (dt : D p.t = p.b*(p.t^2-1)) (db : D p.b = p.s-p.L*p.b)
    (dy : D p.y = 2*(1-p.x-p.a)*p.y) (dc : D p.c = -p.L*p.c)
    (dl : D p.l = 2*(p.x-1)*p.l)
    (hq : p.Compare (p.radial D r) (ca p J n) (-(F 1 q)))
    (hs : p.Compare (p.angular D r) (cs p D J n d) (-J*F 2 spin))
    (dw : D W = (4-2*p.a-4*p.L-p.x)*W+p.c*p.y*v)
    (hm : p.Compare (-(W+p.rem D+p.y*(p.x*F 2 MTest.tilt)))
      (cm p D J n d) (F 3 MTest.inv)) :
    p.Laws D r W :=
  corrected e v F hf dx dt db dy dc dl hq hs dw hm

end Bands

namespace Signed.Regular

theorem upper_eq {w : Polar} {u : Signed w} (f : u.Regular) (d : ℕ → ℂ) (i : ℕ) (z : Cert.CPoly) :
    f.upper d i z = Bands.coefficient u.frame f.δ u.signI f.num (data (u := u) d) i z := rfl

section Specialization

variable {w : Polar} {u : Signed w} (f : u.Regular) (d : ℕ → ℂ) (N : ℂ)
  {W v : u.horizon}

theorem matched (hn : w.n = algebraMap ℂ Germ N) (h19 : d 19 = 0) :
    Bands.Linked u.signI f.num (data (u := u) d) (profileH d u.j N) :=
  Bands.fromConstants d u.j N u.signI_sq rfl (n := f.num) (Subtype.ext hn) h19

theorem xEquation :
    f.δ u.frame.x = u.frame.x^2+u.frame.c^2*(-u.frame.l^2*f.num^2+f.num^2)-
      2*u.frame.l*f.num*(u.frame.c*u.signI*u.frame.t)-u.frame.L*u.frame.x := f.dx

theorem magFrame (hm : Cert.eval (w.input d) Rows.Mrow = 0)
    (hw : W.val = w.W d) :
    u.frame.Compare (-(W+u.frame.rem f.δ+u.frame.y*(u.frame.x*f.upper d 2 MTest.tilt)))
      (Bands.cm u.frame f.δ u.signI f.num (data (u := u) d)) (f.upper d 3 MTest.inv) := by
  rw [show u.frame.y = u.y₀ from rfl,show u.frame.x = u.x₀ from rfl]
  exact f.magCompare d hm hw

theorem assemble (F : ℕ → Cert.CPoly → u.horizon)
    (hf : F = Bands.coefficient u.frame f.δ u.signI f.num (data (u := u) d))
    (e : Bands.Linked u.signI f.num (data (u := u) d) (profileH d u.j N))
    (q : u.frame.Compare (u.frame.radial f.δ (profileH d u.j N))
      (Bands.ca u.frame u.signI f.num) (-(F 1 Bands.q)))
    (t : u.frame.Compare (u.frame.angular f.δ (profileH d u.j N))
      (Bands.cs u.frame f.δ u.signI f.num (data (u := u) d))
      (-u.signI*F 2 Bands.spin))
    (dw : f.δ W = (4-2*u.a₀-4*u.rate₀-u.x₀)*W + u.c₀*u.y₀*v)
    (m : u.frame.Compare (-(W+u.frame.rem f.δ+u.frame.y*(u.frame.x*F 2 MTest.tilt)))
      (Bands.cm u.frame f.δ u.signI f.num (data (u := u) d)) (F 3 MTest.inv)) :
    u.frame.Laws f.δ (profileH d u.j N) W :=
  Bands.onHorizon (u := u) (p := u.frame) (D := f.δ) (W := W) e v
    F hf f.xEquation f.dt f.db f.dy f.dc f.dl
    q t dw m

end Specialization

theorem fromRows {w : Polar} {u : Signed w} (f : u.Regular)
    (d : ℕ → ℂ) (N : ℂ) (hn : w.n = algebraMap ℂ Germ N) (h19 : d 19 = 0)
    (hq : Cert.eval (w.input d) RowLift.jet_Q2_0 = 0)
    (hc : Cert.eval (w.input d) Symbols.angularRow = 0)
    (hm : Cert.eval (w.input d) Rows.Mrow = 0) :
    ∃ W, u.frame.Laws f.δ (profileH d u.j N) W := by
  obtain ⟨W,v,hw,dw⟩ := f.pole d hm
  exact ⟨W,f.assemble d N (f.upper d) (funext fun i => funext fun z => f.upper_eq d i z)
    (f.matched d N hn h19) (f.qCompare d N hq) (f.sCompare d N hc)
    dw (f.magFrame d hm hw)⟩

variable {d : PressureData} {S : Set ℝ} {s : ℝ} {h : Chart d S s}
    {u : Signed (polar h)} (f : u.Regular)

theorem laws : ∃ W, u.frame.Laws f.δ (profileH (constants d s) u.j (d.profiles.n:ℂ)) W := by
  have h19 : constants d s 19 = 0 := by
    have hc := h.particular 1 1 (by decide) (by exact ⟨by decide,by decide,rfl⟩) s h.center
    change (d.modes.a 1 1 s : ℂ) = 0
    rw [hc.1,Complex.ofReal_zero]
  obtain ⟨hq,hc⟩ := lift_rows h.regular h.center h.particular h.rows
  exact f.fromRows (constants d s) _ rfl h19 hq hc (m_row h)

end Signed.Regular

end
end QS.ParticularAlg.Fast.Branch
