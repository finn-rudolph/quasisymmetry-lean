module

public import QS.Proofs.MixedArcHigher
public import QS.Data.MixedArcCurveRows
public import QS.Proofs.MixedArcSlowBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Rows R₂₀ and R₃₁ at the remaining higher pole. Use t = x as scale. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Pole

variable {v : Place K} {c : Profile} {w iw m f x y : K} (p : Pole v c w iw m f x y)

include p

theorem slow_jets (ht : v.θ = -1/2) (hy : v.Exact y (-1)) (hm : v.Exact m (-1/2))
    {g : K} (hg : v.Bound g (-3/2)) :
    SlowJets v c x w iw m g (w*x^2) (iw*x^(-2:ℤ)) (m*x) (g*x^3) (y*x^2)
      (fun i => v.D^[i] x) (fun i => v.D^[i] y) := by
  have hx : v.Exact x (1/2) := by convert p.hx using 1; linarith
  have dy : v.First x 1 (v.D y) (2*(y*x^2)) := by
    have h := p.lead hy.bound p.my
    rw [ht] at h
    push_cast at h
    refine ⟨hx, (((v.num 2).bound.mul (hy.bound.mul (hx.bound.pow 2))).mono
      (by norm_num)), ?_⟩
    convert (h.mul hx.bound).mono (q := 0) (by norm_num) using 1
    rw [zpow_one]
    ring
  have hxj := hx.bound.deriv p.mx
  have hyj := hy.bound.deriv p.my
  have hxj2 := hxj.deriv (v.power.closed _ p.mx)
  have hyj2 := hyj.deriv (v.power.closed _ p.my)
  have hxj3 := hxj2.deriv (v.power.closed _ (v.power.closed _ p.mx))
  have hyj3 := hyj2.deriv (v.power.closed _ (v.power.closed _ p.my))
  refine ⟨hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, dy, ?_, ?_, ?_, ?_, p.e⟩
  · simpa using hx.scaled 2 (p.hw.bound.mono (by norm_num))
  · exact hx.scaled (-2) (p.hiw.bound.mono (by norm_num))
  · simpa using hx.scaled 1 (hm.bound.mono (by norm_num))
  · simpa using hx.scaled 3 (hg.mono (by norm_num))
  · refine ⟨hx,v.one.bound,?_⟩
    change v.Small (x*x^(-1:ℤ)-1) 0
    rw [zpow_neg_one, mul_inv_cancel₀ hx.ne, sub_self]
    exact v.tiny _
  · simpa using hx.scaled 2 (hy.bound.mono (by norm_num))
  · exact hx.scaled (-2) (hxj.mono (by rw [ht]; norm_num))
  · exact hx.scaled (-3) (hxj2.mono (by rw [ht]; norm_num))
  · exact hx.scaled 0 (hyj2.mono (by rw [ht]; norm_num))
  · exact hx.scaled (-4) (hxj3.mono (by rw [ht]; norm_num))
  · exact hx.scaled (-1) (hyj3.mono (by rw [ht]; norm_num))

theorem slow_f (ht : v.θ = -1/2) (hy : v.Exact y (-1)) (hm : v.Exact m (-1/2)) :
    v.Bound f (-3/2) := by
  have hdf : v.Bound (v.D f) (-1) := by
    rw [p.arc.df]
    exact (p.slow_jets ht hy hm (v.zero _)).fd2_expansion.bound.mono (by norm_num)
  exact (hdf.primitive p.mf (by linarith)).mono (by linarith)

theorem slow_energy (ht : v.θ = -1/2) (hy : v.Exact y (-1)) :
    v.Small (8*((y*x^2)*(y*iw)) + algebraMap ℝ K c.e*(m*x)) 0 := by
  have h := p.lead (p.energy_y hy (by linarith) (by norm_num)).bound p.memE
  rw [p.dE, p.energy, ht] at h
  push_cast at h
  have hx : v.Exact x (1/2) := by convert p.hx using 1; linarith
  have h1 := (h.mul (((v.num 2).bound.mul p.hiw.bound).mul hx.bound)).mono
    (q := 0) (by norm_num)
  have h2 := ((((v.num 8).bound.mul (hx.bound.pow 2)).mul p.hiw.bound).mul
    ((hx.bound.pow 2).mono (q := -1) (by norm_num) |>.add
      ((p.hw.bound.div (v.num 4)).mono (by norm_num)))).small (q := 0) (by norm_num)
  convert h1.neg.sub h2 using 1
  linear_combination -(algebraMap ℝ K c.e * m * x) * p.arc.inv

theorem slow_balance (ht : v.θ = -1/2) (hy : v.Exact y (-1)) (hm : v.Exact m (-1/2)) :
    v.Small (3*algebraMap ℝ K (c.higher 0 4)*(m*x)^2 +
      algebraMap ℝ K c.e*(2*(y*x^2)+y*x^2*(y*iw))/4) 0 := by
  have hb := p.balance (by linarith) hy.bound (by norm_num) hm.bound (k := -2)
    (by norm_num) (by norm_num)
  rw [map_mul, map_ofNat] at hb
  convert (hb.mul (p.hiw.bound.mul (p.hx.bound.pow 2))).mono (q := 0)
    (by rw [ht]; norm_num) using 1
  linear_combination -(3 * algebraMap ℝ K (c.higher 0 4) * (m*x)^2 +
    algebraMap ℝ K c.e * y*x^2/2) * p.arc.inv

theorem slow_false (ht : v.θ ≤ 0) : False := by
  obtain ⟨hθ,hy,hm⟩ := p.slow ht
  have hf := p.slow_f hθ hy hm
  have hj := p.slow_jets hθ hy hm hf
  have hx : v.Exact x (1/2) := by convert p.hx using 1; linarith
  have hM : v.Exact (m*x) 0 := by convert hm.mul hx using 1; norm_num
  have hu : v.Bound (y*iw) 0 := (hy.bound.mul p.hiw.bound).mono (by norm_num)
  have hB := hj.hy0.hb.times hu
  have hd : v.Small (m*x-1-2*(y*iw)) 0 := by
    have h := p.lead hm.bound p.mm
    rw [p.arc.dm, hθ] at h
    push_cast at h
    convert h.neg.mono (q := 0) (by norm_num) using 1
    ring
  have hfd : v.Small (8*(y*x^2*(y*iw))*(y*iw) - 3*algebraMap ℝ K c.e*(m*x)^2/2 -
      3*(f*x^3)) 0 := by
    have h := p.lead hf p.mf
    rw [hθ, p.arc.df] at h
    push_cast at h
    have h1 := (h.mul (hx.bound.pow 2)).mono (q := 0) (by norm_num)
    have h2 := hj.fd2_expansion.err
    convert h1.sub h2 using 1
    norm_num
    have hn := hx.ne
    field_simp
    ring
  have hr : v.Small (-6*algebraMap ℝ K c.e*(f*x^3) +
      24*algebraMap ℝ K (c.higher 0 4)*(m*x)^3 +
      32*algebraMap ℝ K c.e*(m*x)*(y*x^2*(y*iw)) + 288*(y*x^2*(y*iw))^2) 0 := by
    have h := (hj.r31_expansion.coeff p.arc.r31).times hj.hiw.hb
    convert h using 1
    rw [p.inv]
    norm_num
    have hn := hx.ne
    have hw := p.hw.ne
    field_simp
  have ha := p.slow_energy hθ hy
  exact balance_false rfl rfl p.e p.pos hM.bound
    (balance_first p.he.bound hM hu hB hd ha hfd hr)
    (balance_second p.he.bound (v.real _) hM hu hd ha (p.slow_balance hθ hy hm))

end Pole

end
end QS.RankMixed.MixedArc
