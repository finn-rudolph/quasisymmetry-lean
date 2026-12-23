module

public import QS.Proofs.FlatFrontierFixedNormal
public import QS.Proofs.FlatFrontierFixedAdvance
import Mathlib.Tactic.Ring

/-! The tangential rows. The scalar reaction in the u transport is real. Its imaginary part is
exactly the same shear as for pressure. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip
open scoped ContDiff

noncomputable section

def gain (d : FlatCollar) (x : E3) := 2 * d.frame.pitch x * d.frame.t x * d.frame.L x

def couple (d : FlatCollar) (x : E3) :=
  along d.frame.T d.frame.L x + d.frame.η x * d.frame.t x * d.frame.L x

def pu (d : FlatCollar) (n : ℤ) := scale d * (value d (gain d) - rot d n)

def pivot (d : FlatCollar) := scale d * value d (qY d)
def feed (d : FlatCollar) := scale d * value d (couple d)

end

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {n : ℤ} (hn : n ≠ 0) {P : Budget} {δ : ℝ} (hp : Pays d δ P)
    {U : Field → Prop} (hu : Accepts ε d.L P U)

include hv

theorem inv_gain : Invariant d (gain d) :=
  (((Invariant.const 2).mul (inv_ω hv)).mul (inv_t hv)).mul (inv_L hv)

theorem inv_couple : Invariant d (couple d) :=
  (inv_TL hv).add (((inv_η hv).mul (inv_t hv)).mul (inv_L hv))

theorem reg_pu (hε : 0 < ε) (hle : ε ≤ d.ε) (n : ℤ) :
    SmoothPeriod ε d.L (pu d n) :=
  (reg_scale hv hε hle).mul ((reg_value hv hle (inv_gain hv).smooth).sub (reg_rot hv hle n))

theorem reg_pivot (hε : 0 < ε) (hle : ε ≤ d.ε) : SmoothPeriod ε d.L (pivot d) :=
  (reg_scale hv hε hle).mul (reg_value hv hle (inv_qY hv).smooth)

theorem reg_feed (hε : 0 < ε) (hle : ε ≤ d.ε) : SmoothPeriod ε d.L (feed d) :=
  (reg_scale hv hε hle).mul (reg_value hv hle (inv_couple hv).smooth)

omit hv in
theorem eta_nonneg (x : E3) : 0 ≤ d.frame.η x := by
  rw [η,pitch,← mul_div_assoc,← sq]
  positivity

theorem pivot_ne (hle : ε ≤ d.ε) (y : Plane) (hy : y.1 ∈ Icc 0 ε) : pivot d y ≠ 0 := by
  have hn := eta_nonneg (d := d) (d.base y)
  exact mul_ne_zero (scale_ne hv hle hy) (Complex.ofReal_ne_zero.mpr
    (div_ne_zero (neg_ne_zero.mpr (by linarith)) two_ne_zero))

theorem shear (h : (∫ m in (0:ℝ)..d.L, chartX (d.scaleT * d.omega) (0,m)) ≠ 0)
    (hn : n ≠ 0) : CircuitShear d.L (pu d n) ∧ CircuitShear d.L (ph d n) := by
  constructor
  · apply mode_shear hv hn (reg_pu hv hv.width le_rfl n) h
    intro y
    simp [pu,rot,D,scale,value,omega]
    ring
  · apply mode_shear hv hn (reg_ph hv hv.width le_rfl n) h
    intro y
    simp [ph,rot,D,scale,value,omega]
    ring

include hG hn hp hu

theorem rowPu (ht : Quad d (remU d)) (hy : U (fields d G n).y)
    (hd : U (fields d G n).d) (hs : U (fields d G n).s) :
    U (dm (fields d G n).u - pu d n * (fields d G n).u) := by
  have hl := hG.le_width
  have hc := hu.toLinear
  have hw := hG.width
  have ty : Term d n U (d.frame.y d.departure) := ⟨hv.regular.smooth_y (smooth_v hv),hy⟩
  have td : Term d n U (d.frame.d d.departure) := ⟨hv.regular.smooth_d (smooth_v hv),hd⟩
  have ts : Term d n U d.sigmaA :=
    ⟨hv.sigma_smooth.mono (reg_sub hv),actual hv hG hp hn hv.sigma_smooth hG.sigma hu hs⟩
  have t₀ := ((ty.R hv hl hc hn).neg hv hl hc).mul hv hl hc (inv_rho_sq hv)
  have t₁ := ((ty.mul hv hl hc (inv_t hv)).add hv hl hc (td.mul hv hl hc (inv_z hv))).mul
    hv hl hc ((Invariant.const 2).mul (inv_ω hv))
  have t₂ := (term_quad hv hp hn hu ht hl).sub hv hl hc (ts.mul hv hl hc (inv_ω hv))
  have t := (t₀.sub hv hl hc t₁).add hv hl hc t₂
  have sp := hv.regular.smooth_u (smooth_v hv)
  have sr := field_period hv hl sp n
  have pr := projects sp n
  have he := (pr.P hv hn).sub hv (pr.mul hv (inv_gain hv))
  have h₁ := t.projects_bound hv hc he
    ((reg_adv hv hw hl n sr).sub ((reg_value hv hl (inv_gain hv).smooth).mul sr)) (by
      intro x hx
      dsimp only
      rw [hv.regular.Pu d.source (smooth_v hv) hx,split_U hv hx]
      simp only [gain,Meridian.y]
      ring)
  refine hu.replace (hu.mul (reg_scale hv hw hl) h₁)
    ((md.regular hw sr).sub ((reg_pu hv hw hl n).mul sr)) ?_
  filter_upwards [Ioc_mem_nhdsGT hw] with ψ hψ
  intro m
  have ha := scale_ne hv hl (y := (ψ,m)) ⟨hψ.1.le,hψ.2⟩
  simp only [fields,pu,adv,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.inv_apply]
  field_simp
  ring

theorem rowPy (ht : Quad d (remY d)) (hy : U (fields d G n).y) (hd : U (fields d G n).d) :
    U (dm (fields d G n).y - pivot d * (fields d G n).s - feed d * (fields d G n).u) := by
  have hl := hG.le_width
  have hc := hu.toLinear
  have hw := hG.width
  have ty : Term d n U (d.frame.y d.departure) := ⟨hv.regular.smooth_y (smooth_v hv),hy⟩
  have td : Term d n U (d.frame.d d.departure) := ⟨hv.regular.smooth_d (smooth_v hv),hd⟩
  have t₁ := ((ty.mul hv hl hc (inv_t hv)).add hv hl hc (td.mul hv hl hc (inv_z hv))).mul
    hv hl hc (inv_η hv)
  have t := ((td.mul hv hl hc (inv_k hv)).sub hv hl hc t₁).add hv hl hc
    (term_quad hv hp hn hu ht hl)
  have ss := hv.sigma_smooth.mono (reg_sub hv)
  have su := hv.regular.smooth_u (smooth_v hv)
  have rs := field_period hv hl ss n
  have ru := field_period hv hl su n
  have ry := hu.reg hy
  have rp : SmoothPeriod ε d.L (d.sigmaMode G n) := pulled_period hv hG hv.sigma_smooth n
  have er : U (d.sigmaMode G n - d.fieldMode d.sigmaA n) :=
    hu.error (rp.sub rs) (pulled_error hv hG hp hn hv.sigma_smooth hG.sigma)
  have he := (((projects ty.smooth n).P hv hn).sub hv
    ((projects ss n).mul hv (inv_qY hv))).sub hv ((projects su n).mul hv (inv_couple hv))
  have h₁ := t.projects_bound hv hc he
    (((reg_adv hv hw hl n ry).sub ((reg_value hv hl (inv_qY hv).smooth).mul rs)).sub
      ((reg_value hv hl (inv_couple hv).smooth).mul ru)) (by
      intro x hx
      dsimp only
      rw [hv.regular.Py d.source (smooth_v hv) hx,split_Y hv hx]
      simp only [couple,Meridian.y]
      ring)
  have h₂ := hu.sub (hu.mul (reg_scale hv hw hl)
    (hu.sub h₁ (hu.mul (reg_rot hv hl n) hy))) (hu.mul (reg_pivot hv hw hl) er)
  refine hu.replace h₂ (((md.regular hw ry).sub ((reg_pivot hv hw hl).mul rp)).sub
    ((reg_feed hv hw hl).mul ru)) ?_
  filter_upwards [Ioc_mem_nhdsGT hw] with ψ hψ
  intro m
  have ha := scale_ne hv hl (y := (ψ,m)) ⟨hψ.1.le,hψ.2⟩
  simp only [fields,pivot,feed,adv,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.inv_apply]
  field_simp
  ring

end QS.FlatFixed
