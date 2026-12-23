module

public import QS.Proofs.MixedArcComparison
public import QS.Proofs.MixedArcRoughEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! If the jet degree is at least one half, the leading differentiated equations force all three angular bounds to be strict. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

variable {s : Rise K} {b r : ℚ}

variable {j g : ℚ}

namespace Comparison

variable (p : Comparison s I c w iw m f x y F b d j g)
include p


theorem drop (hr : 1/2 ≤ s.r) (hg : g < 4*s.r) : s.v.Small x (-s.r) := by
  have h1 := p.last.bd.small (q := -(6*s.r)) (by linarith)
  have h2 := ((((s.v.num 14).bound.mul p.hx.bd).mul p.next.bd).small
    (q := -(6*s.r)) (by linarith))
  have h3 := (((((s.v.num 8).bound.mul (s.v.real c.e)).mul p.hw.bd).mul
    (p.hx.bd.pow 2)).small (q := -(6*s.r)) (by push_cast;linarith))
  have h4 : s.v.Small (46080*x^6) (-(6*s.r)) := by
    convert (h1.sub h2).add h3 using 1
    ring
  rcases p.hx.bd.cases with hx|hx
  · exact hx
  have hh := (s.v.num 46080).mul (hx.pow 6)
  exact (not_lt_of_ge (show 0+↑(6:ℕ)* -s.r ≤ -(6*s.r) by push_cast; linarith) (hh.lt h4)).elim

theorem missing (hr : 1/2 ≤ s.r) (hg : g < 4*s.r) :
    b ≠ 4*s.r := by
  intro he
  have hn := p.drop hr hg
  have h1 := ((((s.v.num 480).bound.mulS (hn.mul (p.hx.bd.pow 3)))).mono
    (q := -b) (by push_cast;linarith))
  have h2 := (((s.v.num 6).bound.mul p.hw.bd).mulS (hn.mul hn.bound)).mono
    (q := -b) (by linarith)
  have h3 := (((s.v.real c.e).mul p.hw.bd).div (s.v.num 2)).small (q := -b) (by linarith)
  have h4 := p.first.bd.small (q := -b) (by linarith)
  have hu := ((s.v.real_ne p.z.s.sys.he).mul p.z.hy).div (s.v.num 4)
  apply hu.absurd
  convert ((h4.sub h1).sub h2).sub h3 using 1
  · ring
  · ring

end Comparison

namespace Rough

variable (p : Rough s I c w iw m f x y F b)
include p

theorem compare :
    ∃ d g, Comparison s I c w iw m f x y F b d (2*s.r) g ∧ g < 4*s.r := by
  let d := max (3*s.r-2*b) (s.r-b)
  have hl : 3*s.r-2*b ≤ d := le_max_left _ _
  have hx : s.r-b ≤ d := le_max_right _ _
  have hr := p.hr
  have hb := p.hb
  have rb := p.rb
  have br := p.br
  have hd : d < s.r := max_lt (by linarith) (by linarith)
  let g := max (d+3*s.r) (b-1)
  have g1 : d+3*s.r ≤ g := le_max_left _ _
  have g2 : b-1 ≤ g := le_max_right _ _
  refine ⟨d,g,⟨⟨p.sweep,by linarith,hl,hx,hd⟩,by linarith,le_rfl,by linarith,by linarith,?_,
    by linarith⟩,max_lt (by linarith) (by linarith)⟩
  rw [max_eq_right (by linarith : 0 ≤ b-1)]
  linarith

theorem drops : b ≠ 4*s.r ∧ s.v.Small x (-s.r) ∧ s.v.Small (s.v.D x) (-(2*s.r)) ∧
    s.v.Small (fa s.v.D c w m x y) (-(b+3*s.r)) := by
  obtain ⟨d,g,u,hg⟩ := p.compare
  have hx := u.drop p.hr hg
  have hr := p.hr
  have hu : s.v.Small (4*x^2) (-(2*s.r)) := by
    rw [sq]
    exact ((s.v.num 4).bound.mulS (hx.mul p.hx)).mono (by linarith)
  have hb := u.dx4.bd.small (q := -(2*s.r)) (by linarith [u.dh])
  have ha := (u.angular (2*s.r) (by linarith) le_rfl).bd.small (q := -(b+3*s.r))
    (by linarith [u.dh])
  have h1 := ((s.v.num 40).bound.mulS (hx.mul (p.hx.pow 2))).mono
    (q := -(3*s.r)) (by push_cast; linarith)
  have h2 := (p.z.s.hw.bound.mulS hx).mono (q := -(3*s.r)) (by linarith)
  refine ⟨u.missing hr hg,hx,by simpa using hb.add hu,?_⟩
  convert ha.sub ((p.z.hy.bound.mulS (h1.add h2)).mono (by linarith)) using 1
  ring

end Rough

end
end QS.RankMixed.MixedArc
