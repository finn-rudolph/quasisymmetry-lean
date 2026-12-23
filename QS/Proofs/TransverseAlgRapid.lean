module

public import QS.Proofs.TransverseAlgCongruence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Faster rotation at the auxiliary pole |p|=|X|³. Keep Xp and XT as leading coordinates and
divide successive derivatives by Xp. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Joint.Rapid

open QS.MixedArc QS.RankMixed.MixedArc Tilt

variable {z : Jet F} {v : QS.MixedArc.Place F} {J j : F} {H : ℝ}

def a (z : Jet F) (H : ℝ) := z.K*((algebraMap ℝ F z.c.I)^2 - algebraMap ℝ F H)
def b (z : Jet F) := z.K*algebraMap ℝ F z.c.j
def c (z : Jet F) := -(algebraMap ℝ F z.c.j)
def f (z : Jet F) := (algebraMap ℝ F z.c.I)^2 - 3*z.G - d z*z.K
def lin (z : Jet F) (H : ℝ) (j : F) := a z H - j*b z

variable (h : SignedPole v z J H 3 j)
include h

def scale (h : SignedPole v z J H 3 j) : Scale v :=
  ⟨z.p*z.X,4,1,by convert h.pole.mul h.pair.pole using 1; norm_num,by norm_num,by norm_num⟩

theorem form :
    area z = a z H*(z.p*z.X)+b z*(z.T*z.X) + c z*z.p + f z*z.T + A z*z.X^2 + rem z := by
  rw [h.split]
  unfold a b c f B line
  ring

theorem coeff :
    a z H ∈ unitBase J z.K ∧ b z ∈ unitBase J z.K ∧
    c z ∈ unitBase J z.K ∧ f z ∈ unitBase J z.K := by
  have k := memK (z := z) (J := J)
  have g := memG (J := J) h.norm
  have t := h.mem_d
  unfold a b c f
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    repeat' first | assumption | apply mul_mem | apply sub_mem | apply neg_mem |
      apply pow_mem | apply ofNat_mem | apply IntermediateField.algebraMap_mem

theorem p : Lead (scale h) 1 z.p 0 :=
  Lead.low (h.pole.bound.mono (by norm_num [scale]))

theorem t : Lead (scale h) 1 z.T 0 :=
  Lead.low (h.big.bound.mono (by norm_num [scale]))

theorem x : Lead (scale h) 1 z.X 0 :=
  Lead.low (h.pair.pole.bound.mono (by norm_num [scale]))

theorem dx : Lead (scale h) 1 (z.D z.X) 0 :=
  Lead.low ((h.dx_bound (by norm_num)).mono (by norm_num [scale]))

theorem x2 : Lead (scale h) 1 (z.X^2) 0 :=
  Lead.low ((h.pair.pole.bound.pow 2).mono (by norm_num [scale]))

theorem px : Lead (scale h) 1 (z.p*z.X) 1 := by
  refine ⟨v.one.bound,?_⟩
  simp only [scale,pow_one,mul_one,sub_self]
  exact v.zero _

theorem tx : Lead (scale h) 1 (z.T*z.X) (-j) := by
  refine ⟨h.j_unit.neg.bound,?_⟩
  simp only [scale,pow_one]
  rw [show z.T*z.X-z.p*z.X*(-j) = (z.T+j*z.p)*z.X by ring]
  exact (h.temp.mul h.pair.pole.bound).mono (by norm_num)

theorem chart : Chart (scale h) z 0 0 0 (lin z H j) := by
  refine ⟨h.pair.pole,h.k,h.r,h.g,p h,t h,Lead.low (h.dot.mono (by norm_num [scale])),?_⟩
  obtain ⟨u,w,y,l⟩ := coeff h
  have m := ((Lead.same (scale h) (h.reg u)).mul (px h)).add
    ((Lead.same (scale h) (h.reg w)).mul (tx h))
  have n := (m.add ((Lead.same (scale h) (h.reg y)).mul (p h))).add
    ((Lead.same (scale h) (h.reg l)).mul (t h))
  have r := n.add ((Lead.same (scale h) (h.reg h.mem_A)).mul (x2 h))
  refine (r.add (Lead.same (scale h) (h.reg h.mem_rem)).lift).replace (form h).symm ?_
  unfold lin
  ring

theorem dp : Lead (scale h) 2 (z.D z.p) 0 := by simpa using (chart h).diff_p
theorem dt : Lead (scale h) 2 (z.D z.T) 0 := by simpa using (chart h).diff_T
theorem dr : Lead (scale h) 2 (z.D (radial z)) 0 := by
  simpa using (chart h).diff_R h.state.toFlow h.fixed (dp h)

theorem ddx : Lead (scale h) 2 (z.D (z.D z.X)) 0 := by
  have r : Lead (scale h) 1 (z.D z.r) 0 := by simpa using h.coeffD (chart h) (memr h.state.toFlow)
  have n := Lead.num (scale h) 2
  have k := Lead.same (scale h) h.r.bound
  have e := ((n.mul (x h)).mul (dx h)).add
    (((n.mul r).mul (t h)).add ((n.mul k).mul (dt h)))
  refine (e.sub ((n.mul k).mul r).lift).replace h.d2X.symm (by ring)

theorem dpx : Lead (scale h) 2 (z.D z.p*z.X) (j*lin z H j/z.G) := by
  have m := (chart h).dot.mul (px h)
  refine ((m.sub ((chart h).det.mul (tx h))).div h.g).replace ?_ (by ring)
  apply (div_eq_iff h.g.ne).mpr
  unfold Jet.G radial area
  ring

theorem dtx : Lead (scale h) 2 (z.D z.T*z.X) (lin z H j/z.G) := by
  have m := (chart h).dot.mul (tx h)
  refine ((m.add ((chart h).det.mul (px h))).div h.g).replace ?_ (by ring)
  apply (div_eq_iff h.g.ne).mpr
  unfold Jet.G radial area
  ring


theorem coeff1 {a : F} (ma : a ∈ unitBase J z.K) : Lead (scale h) 1 (z.D a) 0 := by
  simpa using h.coeffD (chart h) ma

theorem coeff2 {a : F} (ma : a ∈ unitBase J z.K) : Lead (scale h) 2 (z.D (z.D a)) 0 := by
  simpa using h.coeffDD (chart h) (dp h) ma

theorem ds : Lead (scale h) 2 (z.D (area z)) (j*lin z H j^2/z.G) := by
  obtain ⟨u,w,y,l⟩ := coeff h
  have step {a x i k : F} (ma : a ∈ unitBase J z.K) (e : Lead (scale h) 1 x i)
      (f : Lead (scale h) 2 (z.D x) k) : Lead (scale h) 2 (z.D (a*x)) (a*k) := by
    rw [h.state.der.mul]
    simpa using ((coeff1 h ma).mul e).add ((Lead.same (scale h) (h.reg ma)).mul f)
  have p' := (dpx h).add ((p h).mul (dx h))
  have t' := (dtx h).add ((t h).mul (dx h))
  rw [← h.state.der.mul] at p' t'
  have x' : Lead (scale h) 2 (z.D (z.X^2)) 0 := by
    rw [h.state.der.sq]
    simpa using ((Lead.num (scale h) 2).mul (x h)).mul (dx h)
  rw [form h]
  simp only [h.state.der.add]
  have e := (step u (px h) p').add (step w (tx h) t')
  have g := (e.add (step y (p h) (dp h))).add (step l (t h) (dt h))
  refine ((g.add (step h.mem_A (x2 h) x')).add (coeff1 h h.mem_rem).lift).replace rfl ?_
  unfold lin
  field_simp [h.g.ne]
  linear_combination b z*(a z H - j*b z)*h.signed

theorem ddt : Lead (scale h) 3 (z.D (z.D z.T)) 0 := by
  simpa using (chart h).diff2 h.state.toFlow (dp h) (dt h) (dr h) (ds h)

theorem ddp : Lead (scale h) 3 (z.D (z.D z.p)) 0 := by
  have q := ((dr h).mul (p h)).sub ((chart h).dot.mul (dp h))
  refine (((q.sub ((ds h).mul (t h))).sub ((chart h).det.mul (dt h))).div h.g).replace
    ?_ (by simp)
  apply (div_eq_iff h.g.ne).mpr
  simp only [radial,area,Jet.G,h.state.der.mul,h.state.der.add,h.state.der.sub]
  ring

theorem ddpx :
    Lead (scale h) 3 (z.D (z.D z.p)*z.X) (-2*lin z H j^2/z.G^2) := by
  have q := ((dr h).mul (px h)).sub ((chart h).dot.mul (dpx h))
  refine (((q.sub ((ds h).mul (tx h))).sub ((chart h).det.mul (dtx h))).div h.g).replace
    ?_ ?_
  · apply (div_eq_iff h.g.ne).mpr
    simp only [radial,area,Jet.G,h.state.der.mul,h.state.der.add,h.state.der.sub]
    ring
  · field_simp [h.g.ne]
    linear_combination (lin z H j)^2 * h.signed

theorem ddtx :
    Lead (scale h) 3 (z.D (z.D z.T)*z.X) (2*j*lin z H j^2/z.G^2) := by
  have q := ((dr h).mul (tx h)).sub ((chart h).dot.mul (dtx h))
  refine (((q.add ((ds h).mul (px h))).add ((chart h).det.mul (dpx h))).div h.g).replace
    ?_ (by ring)
  apply (div_eq_iff h.g.ne).mpr
  simp only [radial,area,Jet.G,h.state.der.mul,h.state.der.add,h.state.der.sub]
  ring

theorem second_prod (a u : F) :
    z.D (z.D (a*u)) = z.D (z.D a)*u+2*z.D a*z.D u+a*z.D (z.D u) := by
  simp only [h.state.der.mul,h.state.der.add]
  ring

theorem dds : Lead (scale h) 3 (z.D (z.D (area z))) (-2*lin z H j^3/z.G^2) := by
  obtain ⟨u,w,y,l⟩ := coeff h
  have step {a q i k r : F} (ma : a ∈ unitBase J z.K) (e : Lead (scale h) 1 q i)
      (f : Lead (scale h) 2 (z.D q) k) (g : Lead (scale h) 3 (z.D (z.D q)) r) :
      Lead (scale h) 3 (z.D (z.D (a*q))) (a*r) := by
    rw [second_prod h a q]
    have t := ((coeff2 h ma).mul e).add (((Lead.num (scale h) 2).mul (coeff1 h ma)).mul f)
    simpa using t.add ((Lead.same (scale h) (h.reg ma)).mul g)
  have n := Lead.num (scale h) 2
  have p' := (dpx h).add ((p h).mul (dx h))
  have t' := (dtx h).add ((t h).mul (dx h))
  rw [← h.state.der.mul] at p' t'
  have p'' := ((ddpx h).add ((n.mul (dp h)).mul (dx h))).add ((p h).mul (ddx h))
  have t'' := ((ddtx h).add ((n.mul (dt h)).mul (dx h))).add ((t h).mul (ddx h))
  rw [← second_prod h] at p'' t''
  have x' : Lead (scale h) 2 (z.D (z.X^2)) 0 := by
    rw [h.state.der.sq]
    simpa using (n.mul (x h)).mul (dx h)
  have x'' : Lead (scale h) 3 (z.D (z.D (z.X^2))) 0 := by
    have q := ((ddx h).mul (x h)).add (((n.mul (dx h)).mul (dx h)).lift)
    rw [pow_two,second_prod h]
    simpa using q.add ((x h).mul (ddx h))
  have e := (step u (px h) p' p'').add (step w (tx h) t' t'')
  have g := (e.add (step y (p h) (dp h) (ddp h))).add (step l (t h) (dt h) (ddt h))
  rw [form h]
  simp only [h.state.der.add]
  refine ((g.add (step h.mem_A (x2 h) x' x'')).add (coeff2 h h.mem_rem).lift).replace rfl ?_
  unfold lin
  ring

theorem vanish : lin z H j = 0 := by
  have r := (chart h).compare h.state (dp h) (dt h) (ddt h) (dr h) (ds h) (dds h)
  rw [show initial z.K z.G 0 0 0 0 0 0 0 (-2*lin z H j^3/z.G^2) =
      2*lin z H j^3/z.G^2 by unfold initial; ring] at r
  by_contra n
  obtain ⟨u,w,_,_⟩ := coeff h
  have e := h.unit (sub_mem u (mul_mem h.mem w)) n
  have o := ((v.num 2).mul (e.pow 3)).div (h.g.pow 2)
  exact o.absurd (r.small (by norm_num [scale]))

theorem bound : v.Bound (area z) (-3) := by
  have e := (chart h).det.err
  rw [vanish h,mul_zero,sub_zero] at e
  exact e.mono (by norm_num [scale])

end Joint.Rapid

end

end QS.RankTransverse.V
