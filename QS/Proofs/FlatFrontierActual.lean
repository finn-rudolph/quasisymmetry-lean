module

public import QS.Proofs.FlatFrontierMatrices
public import QS.Proofs.FlatFrontierVTransport
import Mathlib.Tactic.Abel

/-! Put the measured fields in the strip algebra. Use the actual residuals of the five equations
as the five forcings so all row identities are exact. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) (n : ℤ)

noncomputable section

def y0 := s.name (field_period s.valid s.le (s.valid.regular.smooth_y (smooth_v s.valid)) n)
def d0 := s.name (field_period s.valid s.le (s.valid.regular.smooth_d (smooth_v s.valid)) n)
def u0 := s.name (field_period s.valid s.le (s.valid.regular.smooth_u (smooth_v s.valid)) n)
def e0 := s.P n (s.d0 n)
def s0 := s.X (s.u0 n) - s.g.c*s.g.B*s.iz n*s.d0 n
def h0 := s.name (pulled_period s.valid hG s.valid.source_smooth n)
def sig := s.name (pulled_period s.valid hG s.valid.sigma_smooth n)
def w0 := s.X (s.h0 hG n) + s.g.A*s.X (s.s0 n)
def r0 := s.g.A*s.X (s.h0 hG n)
def drive := s.name (reg_force s.valid hG)

def phi1 := s.P n (s.y0 n) - (s.g.α*s.y0 n + s.g.β*s.d0 n + s.g.ga*s.u0 n)
def phi2 := s.P n (s.u0 n) - (s.g.pd*s.d0 n + s.g.pu*s.u0 n + s.g.py*s.y0 n +
  s.g.B*s.iz n*s.y0 n)
def phi3 := s.X (s.y0 n) - (s.g.c*s.e0 n + s.g.jd*s.d0 n + s.g.δ*s.h0 hG n +
  s.g.ju*s.u0 n + s.g.jy*s.y0 n)
def phi4 := s.X (s.d0 n) - (s.g.ld*s.d0 n + s.g.lu*s.u0 n + s.g.ly*s.y0 n +
  s.iz n*s.g.f*s.u0 n)
def phih := s.P n (s.h0 hG n)

def state : State s.C :=
  ⟨s.y0 n,s.d0 n,s.u0 n,s.e0 n,s.s0 n,s.h0 hG n,s.w0 hG n,s.r0 hG n,
    s.phi1 n,s.phi2 n,s.phi3 hG n,s.phi4 n,s.phih hG n⟩

theorem rows : Rows (s.geo n).frame (s.state hG n) := by
  constructor
  · change s.P n (s.y0 n) = s.phi1 n + s.g.α*s.y0 n + s.g.β*s.d0 n + s.g.ga*s.u0 n
    unfold phi1
    abel
  · change s.P n (s.u0 n) = s.phi2 n + s.g.pd*s.d0 n + s.g.pu*s.u0 n + s.g.py*s.y0 n +
      s.g.B*s.iz n*s.y0 n
    unfold phi2
    abel
  · change s.X (s.y0 n) = s.phi3 hG n + s.g.c*s.e0 n + s.g.jd*s.d0 n + s.g.δ*s.h0 hG n +
      s.g.ju*s.u0 n + s.g.jy*s.y0 n
    unfold phi3
    abel
  · change s.X (s.d0 n) = s.phi4 n + s.g.ld*s.d0 n + s.g.lu*s.u0 n + s.g.ly*s.y0 n +
      s.iz n*s.g.f*s.u0 n
    unfold phi4
    abel
  · rfl
  · exact (sub_add_cancel _ _).symm
  · rfl
  · rfl
  · rfl

variable {y : Plane} (hy : y.1 ∈ Icc 0 ε)

theorem read_y : s.ev y hy (s.y0 n) = d.fieldMode (d.frame.y d.departure) n y := rfl
theorem read_d : s.ev y hy (s.d0 n) = d.fieldMode (d.frame.d d.departure) n y := rfl
theorem read_u : s.ev y hy (s.u0 n) = d.fieldMode (d.frame.u d.departure) n y := rfl
theorem read_h : s.ev y hy (s.h0 hG n) = d.sourceMode G n y := rfl
theorem read_sigma : s.ev y hy (s.sig hG n) = d.sigmaMode G n y := rfl

theorem read_e : s.ev y hy (s.e0 n) = adv d n (d.fieldMode (d.frame.d d.departure) n) y :=
  s.read_P hy _ n

theorem read_s : s.ev y hy (s.s0 n) = Sfield d n y := by
  rw [s0,map_sub,map_mul,map_mul,map_mul,s.read_iz,s.read_d,s.read_B,s.read_c,u0,s.read_X]
  simp [Sfield,coeffField,value,FrontierOrbit.B,D,div_eq_mul_inv]

theorem S_name : s.s0 n = s.name (S_period s.valid s.width s.le n) :=
  s.ext fun _ h => s.read_s _ h

theorem read_w : s.ev y hy (s.w0 hG n) = wField d G n y := by
  have ha : s.ev y hy s.g.A = pairField d y := by
    have hm := (s.valid.chart (y.1,y.2,0) ⟨box_of s.valid s.le hy,trivial⟩).2.2.2.1
    change (d.A (d.mean (d.base y)):ℂ) = d.A y.1
    rw [show d.mean (d.base y) = y.1 from hm]
  rw [w0,map_add,map_mul,ha,s.S_name,s.read_X,h0,s.read_X]
  rfl

end
end QS.FrontierRows.Strip
