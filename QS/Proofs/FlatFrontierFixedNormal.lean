module

public import QS.Proofs.FlatFrontierFixedTerms
public import QS.Proofs.FlatFrontierFixedRemainder
import QS.Proofs.ZeroJoinMeridianComponents
import Mathlib.Tactic.Ring

/-! The two transverse strain equations. Resolve a into y and u before any estimates. The e
component is exactly P d, including at the turns, since no inversion of a meridional velocity
component is needed. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip
open scoped ContDiff

noncomputable def fields (d : FlatCollar) (G : E3 → E3) (n : ℤ) : Fields where
  y := d.fieldMode (d.frame.y d.departure) n
  d := d.fieldMode (d.frame.d d.departure) n
  e := d.fieldMode (along d.frame.P (d.frame.d d.departure)) n
  p := d.fieldMode (along d.frame.P (along d.frame.P (d.frame.d d.departure))) n
  s := d.sigmaMode G n
  u := d.fieldMode (d.frame.u d.departure) n
  h := d.sourceMode G n

noncomputable def normalC (d : FlatCollar) :=
  value d (fun x => -d.frame.ℓ x) * (scale d)⁻¹

noncomputable def normalF (d : FlatCollar) :=
  value d (fun x => d.frame.ℓ x * qY d x)

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {n : ℤ} (hn : n ≠ 0) {P : Budget} {δ : ℝ} (hp : Pays d δ P)
    {U : Field → Prop} (hu : Accepts ε d.L P U)

include hv

theorem smooth_e :
    ContDiffOn ℝ ∞ (along d.frame.P (d.frame.d d.departure)) d.regularSet :=
  hv.regular.smooth_along hv.regular.smooth_P (hv.regular.smooth_d (smooth_v hv))

theorem reg_normalC (hε : 0 < ε) (hle : ε ≤ d.ε) :
    SmoothPeriod ε d.L (normalC d) :=
  (reg_value hv hle hv.regular.smooth_ell.neg).mul
    ((reg_scale hv hε hle).inv (fun _ => scale_ne hv hle))

theorem reg_normalF (hle : ε ≤ d.ε) :
    SmoothPeriod ε d.L (normalF d) :=
  reg_value hv hle (hv.regular.smooth_ell.mul (inv_qY hv).smooth)

include hG hu

theorem term_a (hy : U (fields d G n).y) (hv' : U (fields d G n).u) :
    Term d n U (d.frame.a d.departure) := by
  have ty : Term d n U (d.frame.y d.departure) := ⟨hv.regular.smooth_y (smooth_v hv),hy⟩
  have tv : Term d n U (d.frame.u d.departure) := ⟨hv.regular.smooth_u (smooth_v hv),hv'⟩
  have hs := ty.sub hv hG.le_width hu.toLinear (tv.mul hv hG.le_width hu.toLinear (inv_L hv))
  simpa only [Meridian.y,add_sub_cancel_right] using hs

include hn hp

theorem rowXy_split (hx : Quad d (remX d))
    (hy : U (fields d G n).y) (hd : U (fields d G n).d)
    (hv' : U (fields d G n).u) (hh : U (fields d G n).h) :
    U (chartX (fields d G n).y - normalC d * dm (fields d G n).d) := by
  have hl := hG.le_width
  have hc := hu.toLinear
  have ta := term_a hv hG hu hy hv'
  have td : Term d n U (d.frame.d d.departure) := ⟨hv.regular.smooth_d (smooth_v hv),hd⟩
  have te := (td.R hv hl hc hn).mul hv hl hc (inv_ω hv)
  have tv : Term d n U (d.frame.u d.departure) := ⟨hv.regular.smooth_u (smooth_v hv),hv'⟩
  have th : Term d n U d.source :=
    ⟨hv.source_smooth.mono (reg_sub hv),actual hv hG hp hn hv.source_smooth hG.source hu hh⟩
  have t₁ := (te.neg hv hl hc).sub hv hl hc (ta.mul hv hl hc (inv_k hv))
  have t₂ := (t₁.add hv hl hc (td.mul hv hl hc (inv_q hv))).sub hv hl hc
    (th.mul hv hl hc (inv_rho hv))
  have t₃ := (t₂.mul hv hl hc (inv_ell hv)).add hv hl hc (tv.mul hv hl hc (inv_XL hv))
  have t := t₃.add hv hl hc (term_quad hv hp hn hu hx hl)
  have pr := ((projects (hv.regular.smooth_y (smooth_v hv)) n).X hv).sub hv
    (((projects td.smooth n).T hv).mul hv (inv_ell hv).neg)
  have hc' := reg_normalC hv hG.width hl
  have hd' := md.regular hG.width (hu.reg hd)
  unfold normalC at hc' ⊢
  rw [mul_assoc]
  refine t.projects_bound hv hc pr ((xd.regular hG.width (hu.reg hy)).sub
    (by rw [← mul_assoc]; exact hc'.mul hd')) ?_
  intro x hm
  dsimp only
  rw [hv.regular.Xy d.source (smooth_v hv) hm, split_X hv hm,along_P]
  ring

theorem rowXy (hx : Quad d (remX d))
    (hy : U (fields d G n).y) (hd : U (fields d G n).d) (he : U (fields d G n).e)
    (hv' : U (fields d G n).u) (hh : U (fields d G n).h) :
    U (chartX (fields d G n).y) := by
  have hm := (chain_iff hv hG.width hG.le_width (hu.reg hd) (hu.reg he)
    ((projects (hv.regular.smooth_d (smooth_v hv)) n).P hv hn).proj hu.toLinear hd).mpr he
  exact hu.toLinear.restore (rowXy_split hv hG hn hp hu hx hy hd hv' hh)
    (hu.mul (reg_normalC hv hG.width hG.le_width) hm)

theorem rowXd_split (ht : Quad d (remT d))
    (hy : U (fields d G n).y) (hd : U (fields d G n).d)
    (hv' : U (fields d G n).u) :
    U (chartX (fields d G n).d - normalF d * (fields d G n).s) := by
  have hl := hG.le_width
  have hc := hu.toLinear
  have ta := term_a hv hG hu hy hv'
  have td : Term d n U (d.frame.d d.departure) := ⟨hv.regular.smooth_d (smooth_v hv),hd⟩
  have tv : Term d n U (d.frame.u d.departure) := ⟨hv.regular.smooth_u (smooth_v hv),hv'⟩
  have ss := hv.sigma_smooth.mono (reg_sub hv)
  have rs := field_period hv hl ss n
  have rp := pulled_period hv hG hv.sigma_smooth n
  have er := hu.error (rp.sub rs) (pulled_error hv hG hp hn hv.sigma_smooth hG.sigma)
  have tq : Term d n U (d.frame.Q d.departure) :=
    ((ta.mul hv hl hc (inv_t hv)).add hv hl hc
      (td.mul hv hl hc (inv_z hv))).add hv hl hc (tv.R hv hl hc hn)
  have t₁ := (ta.mul hv hl hc (inv_q hv)).add hv hl hc
    (tq.mul hv hl hc ((Invariant.const 1).add (inv_η hv)))
  have t := (t₁.add hv hl hc (term_quad hv hp hn hu ht hl)).mul hv hl hc (inv_ell hv).neg
  have pr := ((projects td.smooth n).X hv).sub hv
    ((projects ss n).mul hv ((inv_ell hv).mul (inv_qY hv)))
  have hf := reg_normalF hv hl
  have h₁ := t.projects_bound hv hc pr
    ((xd.regular hG.width (hu.reg hd)).sub (hf.mul rs)) (by
      intro x hm
      dsimp only
      rw [normal_D hv hm,qT,qY]
      ring)
  rw [show (fields d G n).s = d.fieldMode (d.sigmaA ∘ G) n from rfl]
  have h₂ := hu.sub h₁ (hu.mul hf er)
  unfold normalF at h₂
  rw [mul_sub,sub_sub_sub_cancel_right] at h₂
  exact h₂

theorem rowXd (ht : Quad d (remT d))
    (hy : U (fields d G n).y) (hd : U (fields d G n).d)
    (hv' : U (fields d G n).u) (hs : U (fields d G n).s) :
    U (chartX (fields d G n).d) :=
  hu.toLinear.restore (rowXd_split hv hG hn hp hu ht hy hd hv')
    (hu.mul (reg_normalF hv hG.le_width) hs)

end QS.FlatFixed
