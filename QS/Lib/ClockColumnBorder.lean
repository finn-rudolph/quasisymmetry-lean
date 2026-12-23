module

public import QS.Lib.ClockColumnSource
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The two borderline terms are tilt responses. At positive Z degree
they have no log derivatives, and their degrees distinguish the pairs. -/

@[expose] public section

namespace QS.ClockExclusion.Column

open Site Site.Fibre Site.Fibre.Watch Support
open Expansion (entry)
open Cert RowLift PressurePlace PressurePlace.Face Corner

noncomputable section

variable {M : Type} [Field M]

def Base.tilt (z : Base M) := 2*z.T / (2-z.R)

def Base.fixM (z : Base M) : Axis → M
  | .free => 0
  | .first => -6*z.tilt*z.T*(2*z.R^2-7*z.R+3)
  | .second => -48*z.T

def Base.fixN (z : Base M) : Axis → M
  | .free => 0
  | .first => -96*z.T^2
  | .second => 192*z.T

def Base.source (z : Base M) (d : Axis) : Col M :=
  let v := z.seed d
  ⟨v.q,v.c,v.m+z.fixM d,v.n+z.fixN d⟩

def pulse (M : Type) [Field M] (k : ℕ) : M := if k = 0 then 1 else 0

variable {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {a : p.Pair M} {c : Chart a} {A B P Q : M}

def extra (c : Chart a) (d : Axis) (k : ℕ) (l : ℤ) (q : CPoly) :=
  entry (slice c l (Harmonic.part Harmonic.first l 1 q)) (d.deg*a.e) a.b k +
  entry (slice c l (Harmonic.part Harmonic.second l 2 q)) (d.deg*a.e) a.b k

theorem no_extra {l : ℤ} {q : CPoly} (c : Chart a) (d : Axis) (k : ℕ)
    (h : Harmonic.Support l 2 q) : extra c d k l q = 0 := by
  obtain ⟨h₁,h₂⟩ := no_border h
  have he : slice c l [] = 0 := rfl
  rw [extra,h₁,h₂,he,read_zero,add_zero]

theorem rate_sq (a : p.Pair M) : rate a ^ 2 = -(incl a u.N)^2 := by
  rw [rate,mul_pow,sign_sq,neg_one_mul]

theorem rate_cube (a : p.Pair M) :
    rate a ^ 3 = -incl a (orientation f.r) * (incl a u.N)^3 := by
  rw [pow_succ,rate_sq,rate]
  ring

theorem scaled_tilt (a : p.Pair M) (ep : u.EndPoint) :
    incl a u.N * tiltResponse a ep = (point a ep).tilt := by
  have hn : incl a u.N * incl a u.N⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ u.N_ne,map_one]
  rw [tiltResponse,← mul_div_assoc,mul_left_comm,hn,mul_one]
  rfl

theorem m_factor (a : p.Pair M) (ep : u.EndPoint) :
    Harmonic.mFactor.val (anchor a ep) = (point a ep).T *
      (2*(point a ep).R^2-7*(point a ep).R+3) := by
  norm_num [Harmonic.mFactor,Harmonic.U,Harmonic.T,Harmonic.X,Harmonic.V,Harmonic.W,
    Edge.sum,Edge.prod,Formula.val,anchor,point]
  ring

theorem n_factors (a : p.Pair M) (ep : u.EndPoint) (hr : (point a ep).R = 1) :
    Harmonic.nFactor.val (anchor a ep) = 2*(point a ep).T ∧
    (Harmonic.beta (-3)).val (anchor a ep) = -1 := by
  change incl a ep.speed = 1 at hr
  norm_num [Harmonic.nFactor,Harmonic.beta,Harmonic.U,Harmonic.T,Harmonic.X,Harmonic.V,
    Harmonic.D,Harmonic.W,Harmonic.Z₃,Edge.sum,Edge.prod,Formula.val,val_power,anchor,point,hr]

variable [CharZero M]

theorem tilt_pivot (g : Given c ep) : 2-(point a ep).R ≠ 0 := by
  have hb : (a.b:M) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
  have he : (a.e:M) ≠ 0 := Nat.cast_ne_zero.mpr a.ep.ne'
  have hq : (a.b:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
  have hp := g.pivot (i := a.e) (n := a.b) (by simp [Support.order,hq])
  apply sub_ne_zero.mpr
  simpa [Support.freq,hb,he,point] using hp.symm


theorem Modes.border_m (h : Modes c A B P Q) (g : Given c ep) (d : Axis) (k : ℕ) :
    extra c d k 2 jet_M_0 =
      rate a ^ 2 * amp a d A P * (point a ep).fixM d * pulse M k := by
  have he := a.ep
  have ht := scaled_tilt a ep
  have hv : (point a ep).tilt * (1-incl a ep.speed+1) = 2*(point a ep).T := by
    change (point a ep).tilt * (1-(point a ep).R+1) = _
    rw [show 1-(point a ep).R+1 = 2-(point a ep).R by ring,Base.tilt,
      div_mul_cancel₀ _ (tilt_pivot g)]
  rw [extra,(g.first_border h.first h.opposite).1.read,(g.second_border h.second h.other).1.read,
    m_factor,rate_sq]
  by_cases hk : k = 0 <;> cases d <;>
    simp only [spot,Axis.deg,amp,Axis.amp,Base.fixM,pulse,mul_left_inj' he.ne',hk] <;>
    norm_num
  · linear_combination 6 * (incl a u.N)^2 * A *
      (point a ep).T * (2*(point a ep).R^2-7*(point a ep).R+3) * ht
  linear_combination 24*(incl a u.N)^2*P*((1-incl a ep.speed+1)*ht + hv)

theorem Modes.border_n (h : Modes c A B P Q) (g : Given c ep) (d : Axis) (k : ℕ)
    (hr : (point a ep).R = 1) :
    extra c d k 4 jet_N_0 =
      rate a ^ 3 * amp a d A P * (point a ep).fixN d * pulse M k := by
  have he := a.ep
  have ht := scaled_tilt a ep
  rw [Base.tilt,hr,show (2:M)-1=1 by ring,div_one] at ht
  obtain ⟨hn,hb⟩ := n_factors a ep hr
  rw [extra,(g.first_border h.first h.opposite).2.read,(g.second_border h.second h.other).2.read,
    hn,hb,rate_cube]
  by_cases hk : k = 0 <;> cases d <;>
    simp only [spot,Axis.deg,amp,Axis.amp,Base.fixN,pulse,mul_left_inj' he.ne',hk] <;>
    norm_num
  · linear_combination 48 * incl a (orientation f.r) *
      (incl a u.N)^3 * A * (point a ep).T * ht
  linear_combination 96 * incl a (orientation f.r) * (incl a u.N)^3 * P * ht

end
end QS.ClockExclusion.Column
