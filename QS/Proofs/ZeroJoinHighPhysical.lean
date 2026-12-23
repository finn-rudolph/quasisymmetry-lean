module

public import QS.Proofs.ZeroJoinHighScalar
public import QS.Proofs.ZeroJoinHighBasic
public import QS.Proofs.ZeroJoinHighQuartic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Physical scalar coefficients in the real differential domain. -/

@[expose] public section
namespace QS.Meridian.High.Point

variable {A₀ : ℝ}
open Set
open scoped ContDiff
noncomputable section

variable (b : Point A₀)

def r := b.ofFun b.reg.smooth_rho
def speed := b.ofFun b.reg.smooth_b
def ell := b.ofFun b.reg.smooth_ell
def k := b.ofFun b.reg.smooth_k
def q := b.ofFun b.reg.smooth_q
def t := b.ofFun b.reg.smooth_t
def n := b.ofFun b.reg.smooth_z
def g := b.ofFun b.reg.smooth_g
def L := b.ofFun b.reg.smooth_L
def pitch := b.ofFun b.reg.smooth_omega
def eta := b.L*b.pitch
def C := b.speed*b.r^2
def ri := b.ofFun (b.reg.smooth_rho.inv fun _ hx => (b.reg.rho_pos hx).ne')

theorem rr : b.Rel b.r b.f.ρ := b.rel _
theorem rs : b.Rel b.speed b.f.b := b.rel _
theorem re : b.Rel b.ell b.f.ℓ := b.rel _
theorem rk : b.Rel b.k b.f.k := b.rel _
theorem rq : b.Rel b.q b.f.q := b.rel _
theorem rt : b.Rel b.t b.f.t := b.rel _
theorem rn : b.Rel b.n b.f.z := b.rel _
theorem rg : b.Rel b.g b.f.g := b.rel _
theorem rL : b.Rel b.L b.f.L := b.rel _
theorem rp : b.Rel b.pitch b.f.pitch := b.rel _
theorem reta : b.Rel b.eta b.f.η := b.rL.mul b.rp
theorem rri : b.Rel b.ri b.f.ρ⁻¹ := b.rel _
theorem rC : b.Rel b.C (b.f.b*b.f.ρ^2) := b.rs.mul (b.rr.pow 2)
theorem rI : b.Rel b.data.I b.f.Iprime := by
  refine b.pair.I.congr b.reg.smooth_Iprime ?_
  intro x hx
  simp only [Data.I,terms,Pi.mul_apply,Pi.neg_apply,Pi.inv_apply,Pi.pow_apply,
    Meridian.Iprime,b.reg.ell_eq hx]
  have hr := (b.reg.rho_pos hx).ne'
  have hb := (b.reg.b_pos hx).ne'
  field_simp

theorem inv_C : b.data.I*b.C = 1 := by
  refine (b.rI.mul b.rC).same Rel.one ?_
  intro x hx
  exact one_div_mul_cancel (mul_ne_zero (b.reg.b_pos hx).ne' (pow_ne_zero _ (b.reg.rho_pos hx).ne'))

theorem inv_e : b.ell*b.speed*b.r = 1 :=
  ((b.re.mul b.rs).mul b.rr).same Rel.one fun _ hx => b.reg.ell_mul_b_rho hx

theorem r_unit : IsUnit b.r := b.rr.unit fun _ hx => (b.reg.rho_pos hx).ne'
theorem speed_ne : b.speed ≠ 0 := b.rs.nonzero (b.reg.b_pos b.inside).ne'
theorem r_ne : b.r ≠ 0 := b.rr.nonzero (b.reg.rho_pos b.inside).ne'
theorem ri_ne : b.ri ≠ 0 := b.rri.nonzero (inv_ne_zero (b.reg.rho_pos b.inside).ne')
theorem ell_ne : b.ell ≠ 0 := b.re.nonzero (b.reg.ell_pos b.inside).ne'
theorem k_ne : b.k ≠ 0 :=
  b.rk.visible.mpr (Join.visible b.join.trace_k b.mem (b.join.curved b.mem))
theorem t_ne : b.t ≠ 0 :=
  b.rt.visible.mpr (Join.visible b.join.trace_t b.mem (b.join.turns b.mem))

theorem gt : b.g = -b.q-b.t :=
  b.rg.same (b.rq.neg.sub b.rt) fun _ hx => b.reg.g_eq hx
theorem Tr : b.T b.r = b.t*b.r :=
  b.rr.T.same (b.rt.mul b.rr) fun _ hx => (div_mul_cancel₀ _ (b.reg.rho_pos hx).ne').symm
theorem Tb : b.T b.speed = b.g*b.speed :=
  b.rs.T.same (b.rg.mul b.rs) fun _ hx => (div_mul_cancel₀ _ (b.reg.b_pos hx).ne').symm
theorem Te : b.T b.ell = b.q*b.ell :=
  b.re.T.same (b.rq.mul b.re) fun _ hx => b.reg.T_ell hx
theorem TL : b.T b.L = -b.g*b.L :=
  b.rL.T.same (b.rg.neg.mul b.rL) fun _ hx => High.TL b.reg hx
theorem TA : b.T b.data.A = 0 :=
  b.pair.A.T.same Rel.zero fun _ hx => b.reg.TA hx

theorem m_eq : b.data.m = b.X b.pitch - b.ell*b.k*b.pitch :=
  b.pair.m.same (b.rp.X.sub ((b.re.mul b.rk).mul b.rp)) fun _ _ => rfl

theorem pitch_eq : b.pitch = b.data.A*b.data.I :=
  b.rp.same (b.pair.A.mul b.rI) fun _ _ => Meridian.pitch_eq _ _

theorem pitch_sq : b.pitch*b.r^2 = b.L :=
  (b.rp.mul (b.rr.pow 2)).same b.rL fun _ hx => div_mul_cancel₀ _
    (pow_ne_zero 2 (b.reg.rho_pos hx).ne')

theorem eta_sq : b.eta*b.r^2 = b.L^2 := by
  rw [eta,mul_assoc,b.pitch_sq,sq]

theorem Trr : b.T (b.r^2) = 2*b.t*b.r^2 := by
  rw [sq,b.prodT,b.Tr]
  ring

theorem Teta : b.T b.eta = 2*b.q*b.eta := by
  let hd := b.j.domain
  have h := congrArg b.T b.eta_sq
  rw [b.prodT,b.Trr,sq b.L,b.prodT,b.TL,b.gt] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 b.r_ne)
  linear_combination h - (2*b.q+2*b.t)*b.eta_sq

theorem TB : b.T b.data.B = -2*b.t*b.data.B := by
  let hd := b.j.domain
  have he : b.data.B * b.r^2 = -1 := by
    refine (b.pair.B.mul (b.rr.pow 2)).same Rel.one.neg ?_
    intro x hx
    simp only [terms,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.inv_apply,Pi.one_apply]
    rw [neg_mul,inv_mul_cancel₀ (pow_ne_zero _ (b.reg.rho_pos hx).ne')]
  have h := congrArg b.T he
  rw [b.prodT,b.Trr,map_neg,show b.T 1 = 0 from b.j.op.d_one false] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 b.r_ne)
  linear_combination h

end
end QS.Meridian.High.Point
