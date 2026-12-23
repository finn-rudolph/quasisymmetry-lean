module

public import QS.Proofs.MixedArcFlank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A pole of B of degree l gives two incompatible leading equations for Dx. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y B R U : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d r : ℚ}

open QS.MomentField.Puiseux


structure Wide (v : Place K) (I : K) (c : Profile) (w iw m f x y : K)
    (F : IntermediateField ℝ K) (B R : K) (l : ℚ) : Prop where
  z : LineAt v I c w iw m f x y F B R (x/w^2)
  hl : 0 < l
  hb : v.Exact B (-l)

namespace Wide

variable {l : ℚ} (p : Wide v I c w iw m f x y F B R l)
include p


theorem hy : v.Exact y (-(l+2)) := by
  rw [p.z.s.eq]
  have h : v.Exact (B*x) (-(l+2)) := by convert p.hb.mul p.z.xp using 1; ring
  exact h.sub ((p.z.hw.bound.div (v.num 2)).small (by linarith [p.hl]))

theorem hm : v.Bound m (-(l+1)) := (p.z.infinite p.hl p.hb).1

theorem hr : v.Small (R-2*(l:K)*B) (-l) := (p.z.infinite p.hl p.hb).2

theorem br : v.Bound R (-l) := by
  have h := p.hr.bound.add ((((v.num 2).bound.mul (v.rat l)).mul p.hb.bound).mono (by linarith))
  rwa [sub_add_cancel] at h

theorem q : v.Small (-(w*(x+algebraMap ℝ K c.e*m))/4) (-(2*l+6)) := by
  have hl := p.hl
  have h := (p.z.xp.bound.mono (q := -(l+2)) (by linarith)).add
    (((v.real c.e).mul p.hm).mono (by linarith))
  exact ((p.z.hw.bound.mul h).neg.div (v.num 4)).small (by linarith)

theorem dx : v.Bound (v.D x) (-4) := by
  have hl := p.hl
  have h : v.Exact (x+B*y) (-l+ -(l+2)) := by
    rw [add_comm]
    exact (p.hb.mul p.hy).add (p.z.xp.bound.small (by linarith))
  have h1 := (p.br.mul (p.z.xp.bound.pow 2)).sub
    ((p.z.hw.bound.mul p.z.xp.bound).mono (by push_cast; linarith))
  have h2 := p.q.bound.sub ((p.hy.bound.mul h1).mono (by push_cast; linarith))
  rw [← p.z.s.dx] at h2
  exact (h2.cancel h).mono (by linarith)

theorem ratio : v.Small (v.D x+2*(l:K)*x^2) (-4) := by
  have hl := p.hl
  have h : B*y*(v.D x+2*(l:K)*x^2) =
      -(w*(x+algebraMap ℝ K c.e*m))/4+y*(w*x)-x*v.D x-y*((R-2*(l:K)*B)*x^2) := by
    linear_combination p.z.s.dx
  have h1 := p.q.add ((p.hy.bound.mul (p.z.hw.bound.mul p.z.xp.bound)).small (by linarith))
  have h2 := (h1.sub ((p.z.xp.bound.mul p.dx).small (by linarith))).sub
    ((p.hy.bound.mulS (p.hr.mul (p.z.xp.bound.pow 2))).mono (by push_cast; linarith))
  rw [← h] at h2
  exact (h2.cancel (p.hb.mul p.hy)).mono (by linarith)

theorem window : ∃ d : ℚ, d < 2 ∧ Flank ⟨v,2⟩ I c w iw m f x y F B R (l+2) d := by
  let u : Rise K := ⟨v,2⟩
  have h (a : K) (ma : a ∈ F) {d : ℚ} (ha : v.Bound a (-d)) : u.O d a := by
    intro n
    induction n generalizing a d with
    | zero => exact ha
    | succ n ih =>
      refine ⟨ha,ih _ (p.z.s.field.deriv _ ma) ?_⟩
      exact (p.z.shift p.z.xp.bound (p.z.du p.dx) ma ha).mono (by dsimp [u];linarith)
  have hl := p.hl
  let d := max (2-2*l) (-l)
  have hd : d < 2 := max_lt (by linarith) (by linarith)
  have h1 : 2-2*l ≤ d := le_max_left _ _
  have h2 : -l ≤ d := le_max_right _ _
  have he : max 0 (l+2-1) = l+1 := by rw [max_eq_right (by linarith)]; ring
  refine ⟨d,hd,p.z,p.hy,by norm_num,?_,?_,h _ p.z.s.field.mw p.z.hw.bound,
    h _ p.z.miw (p.z.hiw.bound.mono (by norm_num)),?_,h _ p.z.s.field.mx p.z.xp.bound,
    h _ p.z.s.field.my p.hy.bound,?_,?_,?_,hd,?_,?_,?_⟩
  · change (2:ℚ) < l+2; linarith
  · linarith
  · rw [he]; exact h _ p.z.s.field.mm p.hm
  all_goals try dsimp only
  all_goals try rw [he]
  all_goals linarith

theorem impossible : False := by
  obtain ⟨d,hd,g⟩ := p.window
  have h : v.Bound (v.D x-4*x^2) (-(d+2)) := g.dx4.bd
  have h1 : v.Small ((4+2*(l:K))*x^2) (-4) := by
    convert p.ratio.sub (h.small (by linarith)) using 1
    ring
  have hl : (0:ℝ) < l := by exact_mod_cast p.hl
  have hc : v.Exact (4+2*(l:K)) 0 := by
    simpa only [map_add,map_mul,map_ofNat,map_ratCast] using
      v.real_ne (show (4:ℝ)+2*l ≠ 0 by linarith)
  exact (hc.mul (p.z.xp.pow 2)).absurd (h1.mono (by norm_num))

end Wide

end
end QS.RankMixed.MixedArc
