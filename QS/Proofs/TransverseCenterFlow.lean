module

public import QS.Proofs.TransverseCenterCore
public import QS.Proofs.TransverseCenterRows
public import QS.Proofs.AlgFastBranchRestrict
public import QS.Lib.ParticularAlgDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The derivative D/p on the eight coordinates. Q and C also give the
two remaining polynomial rules modulo (c,ℓ). -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Signed

open Projective QS.ParticularAlg QS.ParticularAlg.Fast.Branch

noncomputable section

variable [CharZero LField] {z : Jet LField} (u : Signed z)

def δ (z : Jet LField) := relative z.p
def L := a z-u.b*u.t

include u in
theorem cp : c z*z.p = 1 := inv_mul_cancel₀ u.pn
theorem av (z : Jet LField) : a z = Projective.radial z/z.p := by rw [a,Projective.radial,div_div]

theorem act (h : Path z) (v : LField) : δ z v = z.D v/z.p := by
  obtain ⟨w,_,rfl⟩ := h.origin
  rfl

theorem rate_eq (h : Path z) : u.L = z.D z.p / z.p^2 := by
  have hp := u.pn
  have hs : u.b*u.t = (angular z/z.p)*(z.T/z.p) := by
    change (-u.i*(angular z/z.p))*(u.i*(z.T/z.p)) = _
    linear_combination -(angular z/z.p)*(z.T/z.p)*u.square
  rw [L,hs,av,(component_rates h.toFlow h.spin).1]
  field_simp
  <;> ring

theorem div (h : Path z) (v : LField) :
    δ z (v/z.p) = z.D v/z.p^2-u.L*(v/z.p) := by
  have hp := u.pn
  rw [act h,h.der.div hp,u.rate_eq h]
  field_simp
  <;> ring

theorem dx (h : Path z) :
    δ z (x z) = (x z-u.L)*x z + 2*l z*c z*(-u.i*u.t) - (l z*c z)^2 := by
  have hp := u.pn
  have hr : z.r = l z := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)
    (h.unit.trans (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)).symm)
  rw [x,u.div h,h.dX,hr,t,(u.recover _).1,c]
  field_simp
  <;> ring

theorem dt (h : Path z) : δ z u.t = u.b*(u.t^2-1) := by
  have hp := u.pn
  rw [t,(δ z).leibniz,show δ z u.i = 0 from (δ z).map_algebraMap _,smul_zero,
    add_zero,smul_eq_mul,u.div h,u.rate_eq h,(component_rates h.toFlow h.spin).1,
    (component_rates h.toFlow h.spin).2,mul_pow,u.square]
  change _ = (-u.i*(angular z/z.p))*_
  field_simp
  <;> ring

theorem db (h : Path z) : δ z u.b = u.s-u.L*u.b := by
  change δ z (-u.i*(angular z/z.p)) = -u.i*(second z/z.p^2)-u.L*(-u.i*(angular z/z.p))
  rw [(δ z).leibniz,map_neg,show δ z u.i = 0 from (δ z).map_algebraMap _,neg_zero,
    smul_zero,add_zero,smul_eq_mul,u.div h,second]
  ring

theorem da (h : Path z) : δ z (a z) = z.D (Projective.radial z)/z.p^2-u.L*a z := by
  rw [av,u.div h]

theorem ds (h : Path z) : δ z u.s = -u.i*(z.D (second z)/z.p^3)-2*u.L*u.s := by
  have hp := u.pn
  change δ z (-u.i*(second z/z.p^2)) = _ - 2*u.L*(-u.i*(second z/z.p^2))
  rw [(δ z).leibniz,map_neg,show δ z u.i = 0 from (δ z).map_algebraMap _,neg_zero,
    smul_zero,add_zero,smul_eq_mul,act h,h.der.div (pow_ne_zero _ hp),h.der.sq,u.rate_eq h]
  field_simp
  <;> ring

include u in
theorem dy (h : Path z) : δ z (y z) = 2*(1-x z-a z)*y z := by
  have hp := u.pn
  have hg := h.spin
  rw [y,act h,h.der.div hg,h.dK,normRate hg,x,av]
  field_simp
  <;> ring

theorem dc (h : Path z) : δ z (c z) = -u.L*c z := by
  rw [c,act h,h.der.inv u.pn,u.rate_eq h]
  simp only [div_eq_mul_inv,inv_pow]
  ring

include u in
theorem dl (h : Path z) : δ z (l z) = 2*(x z-1)*l z := by
  have hk := left_ne_zero_of_mul_eq_one h.unit
  have hp := u.pn
  rw [l,act h,h.der.inv hk,h.dK,x]
  field_simp
  <;> ring

theorem q_eq (h : Path z) :
    8*δ z (a z) + QS.ParticularAlg.Fast.Branch.Signed.qForm (x z) u.t (a z) u.b (y z) (Tilt.d z) =
    c z^2*qRaw z := by
  have hp := u.pn
  rw [QS.ParticularAlg.Fast.Branch.Signed.qForm,u.da h,← L,u.rate_eq h,qRaw,qK,
    radialError,principalA,av,x,c]
  field_simp
  <;> ring

def unsigned (x v a B S y d e f L : LField) :=
  let H := e+a^2-B^2
  let N := S+2*a*B
  let M := B+a*v
  12*(2*f-rate x 1 v a B S - (2*e-principalA x 1 a)*(4*v-2*B)) -
    y*(18*d*v*x^2 - 132*v*x - 6*x*M + 48*v + 12*M + 48*L*v - 6*(N+v*H))

-- Clear powers of p through the third derivative and compare both K bands.
set_option maxHeartbeats 1500000 in
theorem s_rescale (h : Path z) :
    c z^3*sRaw z = unsigned (x z) (z.T/z.p) (a z) (angular z/z.p)
      (second z/z.p^2) (y z) (Tilt.d z) (z.D (Projective.radial z)/z.p^2) (z.D (second z)/z.p^3) u.L := by
  have hp := u.pn
  rw [unsigned,sRaw,sTop,sK,(components₂ h.toFlow h.spin).2,(component_rates h.toFlow h.spin).2,
    Projective.radial₂,angular₂,angularError,radialError,rate,rate,principalA,principalA,
    u.rate_eq h,av,x,c]
  field_simp
  <;> ring

-- Expand the signed and unsigned polynomials before reducing i².
set_option maxHeartbeats 1500000 in
theorem s_eq (h : Path z) :
    u.i*(24*δ z u.s + QS.ParticularAlg.Fast.Branch.Signed.sForm
      (x z) u.t (a z) u.b u.s (y z) (Tilt.d z) (δ z (a z))) = c z^3*sRaw z := by
  have ht : z.T/z.p = -u.i*u.t := (u.recover _).1.symm
  have hb : angular z/z.p = u.i*u.b := (u.recover _).2.symm
  have hs : second z/z.p^2 = u.i*u.s := (u.recover _).2.symm
  rw [u.s_rescale h,ht,hb,hs,u.da h,u.ds h,QS.ParticularAlg.Fast.Branch.Signed.sForm,
    unsigned,L,rate,principalA]
  ring_nf
  simp only [show u.i^3 = -u.i by rw [pow_succ,u.square]; ring,u.square]
  ring

def profile : u.R :=
  ⟨Tilt.d z,sub_mem (ofNat_mem _ _) (u.scalar _)⟩

theorem am' (h : Path z) : δ z (a z) ∈ u.R := by
  have e := (u.q h.toCorrect).mem
  rw [← u.q_eq h] at e
  have q := (QS.ParticularAlg.Fast.Branch.Signed.qForm u.chart.x u.chart.t u.chart.a
    u.chart.b u.chart.y u.profile).2
  have eq : 8*δ z (a z) ∈ u.R := by
    simpa only [add_sub_cancel_right] using sub_mem e (show
      QS.ParticularAlg.Fast.Branch.Signed.qForm (x z) u.t (a z) u.b (y z) (Tilt.d z) ∈ u.R from q)
  simpa only [← mul_assoc,inv_mul_cancel₀ (by norm_num : (8:LField) ≠ 0),one_mul]
    using mul_mem (u.invNat 8) eq

theorem dalpha (h : Path z) : u.Bound 2 0 (z.D (Projective.radial z)) := by
  have hl : u.L ∈ u.R := (u.chart.a-u.chart.b*u.chart.t).2
  have ha := add_mem (u.am' h) (mul_mem hl (show a z ∈ u.R from u.chart.a.2))
  rw [u.da h,sub_add_cancel] at ha
  rw [Bound,pow_zero,mul_one,c,inv_pow,← div_eq_inv_mul]
  exact ha

theorem spin (h : Path z) : u.Small (c z^3*sRaw z) := by
  have ha := u.dalpha h
  have tail := (s_tail h.toCorrect).small u h.toCorrect ha
  rw [h.C,mul_zero,zero_add] at tail
  refine u.leading h.toCorrect ?_ ((s_low z).small u h.toCorrect ha)
  rw [sRaw,y,show z.G*(sTop z-z.K/z.G*sK z-sLow z) =
    z.G*(sTop z-sLow z)-z.K*sK z by field_simp [h.spin]; ring]
  exact tail

theorem s_small (h : Path z) :
    u.Small (24*δ z u.s + QS.ParticularAlg.Fast.Branch.Signed.sForm
      (x z) u.t (a z) u.b u.s (y z) (Tilt.d z) (δ z (a z))) := by
  have e := (u.spin h).scale (neg_mem (show u.i ∈ u.R from u.R.algebraMap_mem _))
  rwa [← u.s_eq h,(u.recover _).1] at e

theorem sm' (h : Path z) : δ z u.s ∈ u.R := by
  have q := (QS.ParticularAlg.Fast.Branch.Signed.sForm u.chart.x u.chart.t u.chart.a
    u.chart.b u.chart.s u.chart.y u.profile ⟨_,u.am' h⟩).2
  have eq : 24*δ z u.s ∈ u.R := by
    simpa only [add_sub_cancel_right] using sub_mem (u.s_small h).mem (show
      QS.ParticularAlg.Fast.Branch.Signed.sForm (x z) u.t (a z) u.b u.s (y z)
        (Tilt.d z) (δ z (a z)) ∈ u.R from q)
  simpa only [← mul_assoc,inv_mul_cancel₀ (by norm_num : (24:LField) ≠ 0),one_mul]
    using mul_mem (u.invNat 24) eq

theorem closed (h : Path z) : ∀ v : u.R, δ z v.val ∈ u.R := by
  have μ : u.L ∈ u.R := (u.chart.a-u.chart.b*u.chart.t).2
  refine u.chart.induction (fun v => δ z v.val ∈ u.R) ?_ ?_ ?_ ?_ ?_ (u.am' h) ?_
    (u.sm' h) ?_ ?_ ?_
  · intro x y a b
    rw [Subalgebra.coe_add,map_add]
    exact add_mem a b
  · intro x y a b
    rw [Subalgebra.coe_mul,(δ z).leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem x.2 b) (mul_mem y.2 a)
  · intro k
    change δ z (algebraMap ℂ LField k) ∈ u.R
    rw [(δ z).map_algebraMap]; exact zero_mem _
  · change δ z (x z) ∈ u.R
    rw [u.dx h]
    exact sub_mem (add_mem (mul_mem (sub_mem u.chart.x.2 μ) u.chart.x.2)
      (mul_mem (mul_mem (mul_mem (ofNat_mem _ _) u.lm) u.cm)
        (mul_mem (neg_mem (show u.i ∈ u.R from u.R.algebraMap_mem _)) u.chart.t.2)))
        (pow_mem (mul_mem u.lm u.cm) 2)
  · change δ z u.t ∈ u.R
    rw [u.dt h]; exact (u.chart.b*(u.chart.t^2-1)).2
  · change δ z u.b ∈ u.R
    rw [u.db h]; exact sub_mem u.chart.s.2 (mul_mem μ u.chart.b.2)
  · change δ z (y z) ∈ u.R
    rw [u.dy h]; exact (2*(1-u.chart.x-u.chart.a)*u.chart.y).2
  · change δ z (c z) ∈ u.R
    rw [u.dc h]; exact mul_mem (neg_mem μ) u.cm
  change δ z (l z) ∈ u.R
  rw [u.dl h]; exact (2*(u.chart.x-1)*u.chart.l).2

/-- Express scalar multiplication in the subalgebra by the structure
map. This also handles the coefficientwise action on Laurent series. -/
def D (h : Path z) : Derivation ℂ u.R u.R where
  toFun x := ⟨_,u.closed h x⟩
  map_add' x y := Subtype.ext (map_add (δ z) x.val y.val)
  map_smul' k x := by
    apply Subtype.ext
    change δ z (k • x).val = (k • (⟨_,u.closed h x⟩ : u.R)).val
    rw [Algebra.smul_def,Algebra.smul_def,Subalgebra.coe_mul,Subalgebra.coe_mul]
    change δ z (algebraMap ℂ LField k*x.val) = algebraMap ℂ LField k*δ z x.val
    rw [(δ z).leibniz,(δ z).map_algebraMap,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := Subtype.ext (δ z).map_one_eq_zero
  leibniz' x y := by
    apply Subtype.ext
    change δ z (x.val*y.val) = x.val*δ z y.val+y.val*δ z x.val
    rw [(δ z).leibniz,smul_eq_mul,smul_eq_mul]

theorem val (h : Path z) (v : u.R) : (u.D h v).val = z.D v.val/z.p := act h _

end

end QS.RankTransverse.V.Fast.Angle.Signed

namespace QS.RankTransverse.V.Fast.Angle

open QS.ParticularAlg.Fast.Branch

noncomputable section

namespace Signed

variable [CharZero LField] {z : Jet LField} (u : Signed z)

theorem boundary {v : u.R} (h : u.Small v.val) : u.chart.Boundary v := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨a,b,Subtype.ext e⟩

theorem norm (h : Correct z) : (c z)^2 = l z*y z*(1-u.t^2) := by
  have hp := u.pn
  have hg := h.spin
  rw [t,mul_pow,u.square,← ginv h,c]
  field_simp
  <;> rw [Jet.G]
  <;> ring

theorem spin_image {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (ρ : A →ₐ[ℂ] B) (x t a b s y d v r : A) :
    ρ (24*r + QS.ParticularAlg.Fast.Branch.Signed.sForm x t a b s y d v) =
    24*ρ r + QS.ParticularAlg.Fast.Branch.Signed.sForm (ρ x) (ρ t) (ρ a) (ρ b)
      (ρ s) (ρ y) (ρ d) (ρ v) := by
  simp only [QS.ParticularAlg.Fast.Branch.Signed.sForm,map_add,map_mul,map_sub,map_pow,
    map_one,map_ofNat]

theorem rules (h : Path z) : u.chart.Rules (u.D h) := by
  refine ⟨⟨Subtype.ext (u.dt h),Subtype.ext (u.db h),Subtype.ext (u.dy h)⟩,?_,
    Subtype.ext (u.dc h),Subtype.ext (u.dl h),Subtype.ext (u.norm h.toCorrect),u.profile,?_,?_⟩
  · apply u.boundary
    change u.Small (δ z (x z)-(x z-u.L)*x z)
    rw [u.dx h,show (x z-u.L)*x z + 2*l z*c z*(-u.i*u.t) - (l z*c z)^2 - (x z-u.L)*x z =
        c z*(2*l z*(-u.i*u.t) - l z^2*c z) by ring]
    exact Small.left (sub_mem (mul_mem (mul_mem (ofNat_mem _ _) u.lm)
      (mul_mem (neg_mem (show u.i ∈ u.R from u.R.algebraMap_mem _)) u.chart.t.2))
      (mul_mem (pow_mem u.lm 2) u.cm))
  · apply u.boundary
    have e := u.q h.toCorrect
    rw [← u.q_eq h] at e
    exact e
  apply u.boundary
  have e := spin_image u.R.val u.chart.x u.chart.t u.chart.a u.chart.b u.chart.s
    u.chart.y u.profile (u.D h u.chart.a) (u.D h u.chart.s)
  simp only [Subalgebra.val_apply] at e
  rw [e]
  exact u.s_small h

end Signed
end

end QS.RankTransverse.V.Fast.Angle
