module

public import QS.Proofs.TransverseAlgSlow
public import QS.Proofs.TransverseAlgNoLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Use the Riccati equation to change pole. Subtract a bounded primitive from X before
multiplying by G², so the new pole has strictly slower logarithmic rate than G. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Conic

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {P : QS.MixedArc.Germ F} {E : R → R} {ψ : regular P →ₐ[ℝ] R} {σ : Reduction ψ E}

variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F} {i : Fin 5}
variable {a : Data z J v} {l : Largest z v i}
variable {φ : regular a.germ →ₐ[ℝ] R} {τ : Reduction φ E}

namespace Direction

variable (s : Direction a l τ)
include s

theorem leading :
    v.Small (v.D z.X + 2*(v.D z.G/z.G)*z.X - 2*z.r*(z.T/z.p)) (v.ord z.X+s.order) := by
  let L := v.D z.G/z.G
  let x := z.X/z.p
  have n : v.Exact (1-x) 0 := v.one.sub a.c.1
  have p := v.exact_ord s.pole.1
  have r : v.Bound z.r 0 := s.pr.reg.bd
  have t : v.Bound (z.T/z.p) 0 := s.pt.reg.bd
  have g : v.Small (x+2*L-x*(2*L)) s.order := by
    refine s.small_sum.sub ?_
    simpa using (show v.Small x 0 from a.c.1).mul ((v.num 2).bound.mul s.exact_log.bound)
  have f : v.Small (2*z.r*(z.T/z.p)*x) (v.ord z.X+s.order) :=
    ((((v.num 2).bound.mul r).mul t).mul s.exactX.bound).small (by linarith [s.pole.2])
  have h : v.Small (z.r^2*(1/z.p)) (v.ord z.X+s.order) :=
    ((r.pow 2).mulS s.zSmall).mono (by linarith [s.pole.2])
  have m := (((g.mul p.bound).mono (le_of_eq (add_comm _ _))).add f).sub h
  rw [show (x+2*L-x*(2*L))*z.X+2*z.r*(z.T/z.p)*x-z.r^2*(1/z.p) =
      (1-x)*(v.D z.X+2*L*z.X-2*z.r*(z.T/z.p)) by
    have pn := a.p.ne
    have kn : z.p-z.X ≠ 0 := fun f => a.moving (by rw [a.state.dK,f,mul_zero])
    unfold x
    rw [a.dv,Jet.euler,a.state.dX]
    field_simp
    <;> ring] at m
  simpa only [sub_zero] using m.cancel n

theorem correction : ∃ U ∈ z.orbit, v.Exact U (v.ord z.X) ∧
    v.Small (v.D U + 2*(v.D z.G/z.G)*U) (v.ord z.X+s.order) := by
  obtain ⟨u,m,h⟩ := s.model.primitive
  have e : v.Bound u 0 := m.bd
  have d : v.Bound (v.D u - 2*z.r*(z.T/z.p)) s.order := h.bd
  refine ⟨z.X-u,sub_mem Data.base.2.2.1 m.mem,(v.exact_ord s.pole.1).sub (e.small s.pole.2),?_⟩
  rw [v.hd.sub]
  convert (s.leading.sub (d.small (by linarith [s.pole.2]))).sub
    ((((v.num 2).bound.mul s.exact_log.bound).mul e).small (by linarith [s.pole.2])) using 1
  ring

theorem slow_pole (q : Generic z J v) :
    ∃ Z ∈ z.orbit, Z ≠ 0 ∧ v.ord Z < 0 ∧ v.Small (v.D Z) (v.ord Z+s.order) := by
  obtain ⟨U,m,u,h⟩ := s.correction
  have g : v.Exact z.G (-1) := ⟨a.state.spin,q.pole⟩
  have p := u.mul (g.pow 2)
  refine ⟨U*z.G^2,mul_mem m (pow_mem a.mg 2),p.ne,by rw [p.ord_eq]; linarith [s.pole.2],?_⟩
  rw [p.ord_eq,v.hd.mul,v.hd.sq]
  convert (h.mul (g.pow 2).bound).mono (by linarith :
    v.ord z.X+↑(2:ℕ)*(-1)+s.order ≤ v.ord z.X+s.order+↑(2:ℕ)*(-1)) using 1
  field_simp [g.ne]
  <;> ring

theorem norm_rate :
    v.Exact (v.D z.G) (v.ord z.G+s.order) ∧ v.Small (v.D (v.D z.G)) (v.ord z.G+s.order) := by
  have g := v.exact_ord a.state.spin
  have e : v.D z.G/z.G*z.G = v.D z.G := div_mul_cancel₀ _ g.ne
  have p := s.exact_log.mul g
  rw [e,add_comm] at p
  refine ⟨p,?_⟩
  have f := s.small_log.mul g.bound
  have t := s.exact_log.bound.mul p.bound
  rw [← e,v.hd.mul]
  exact (f.mono (by linarith)).add (t.small (by linarith [s.positive]))

end Direction

namespace Data

open QS.MomentField.Puiseux

variable (d : Data z J v) (q : Generic z J v)
include d q

/-- Use the new pole Z instead of G as transcendence coordinate. -/
theorem change_pole {Z : F} (m : Z ∈ z.orbit) (n : Z ≠ 0) (g : v.ord Z < 0)
    {f : F} (h : f ∈ z.orbit) :
    IsAlgebraic (IntermediateField.adjoin ℝ ({J,z.K,Z} : Set F)) f := by
  let k := unitBase J z.K
  have p : Z ∉ acl (k : Set F) := by
    rw [mem_acl,IntermediateField.adjoin_self,show k = z.base J from Tilt.base_eq]
    intro e
    exact g.ne (v.ho.ord_eq_zero_of_isAlgebraic_of_mem q.unit n e)
  have t : z.G ∈ acl (insert Z (k : Set F)) :=
    acl_exchange ((mem_acl _ _).mpr (in_closure.mp (d.surface m))) p
  have u : insert z.G (k : Set F) ⊆ acl (insert Z (k : Set F)) := by
    intro x hx
    rcases hx with e|e
    · exact e.symm ▸ t
    exact subset_acl _ (.inr e)
  have a : f ∈ acl (insert z.G (k : Set F)) :=
    (mem_acl _ _).mpr (in_closure.mp (d.surface h))
  have b := (mem_acl _ _).mp (acl_subset_of_subset u a)
  unfold k unitBase at b
  rw [IntermediateField.adjoin_insert_adjoin,show insert Z ({z.K,J} : Set F) =
    {J,z.K,Z} by ext; simp; tauto] at b
  exact b

theorem excludes (hj : J^2 = -1) : False := by
  obtain ⟨j,m⟩ := d.choose
  obtain ⟨S,iS,aS,χ,surj,ker⟩ := Specialize.exists_field d.germ
  let _ : CharZero S := charZero_of_injective_algebraMap (algebraMap ℝ S).injective
  obtain ⟨D,s⟩ := Specialize.lift_deriv χ surj ker
  obtain ⟨p⟩ := d.direction s q m
  obtain ⟨Z,hZ,n,e,r⟩ := p.slow_pole q
  have t : Transcendental ℝ z.K := by
    intro a
    have h : Transcendental (constants d.state.der) z.K :=
      d.state.der.transcendental_of_deriv_ne_zero (fun _ h => h) d.moving
    exact h (a.extendScalars (algebraMap ℝ _).injective)
  have k : v.D z.K = 2*z.K := by rw [d.dv,d.state.eulerK d.moving]
  exact no_log hj t q.unit k n e (d.change_pole q hZ n e d.mg)
    (d.change_pole q hZ n e (d.germ.closed _ d.mg)) d.state.spin p.positive
    r p.norm_rate.1 p.norm_rate.2

end Data

end Fast.Conic

end

end QS.RankTransverse.V
