module

public import QS.Proofs.AlgFastConicPatch
import QS.Lib.AlgVerticalBeta
import Mathlib.Tactic.Ring

/-! In the β chart the inverse-norm guard and each of the three normal coordinates belong to P.
The full compact equations therefore apply in the quotient by (e) + P². This first-order check
suffices for the iteration in `Beta.Point.Law.cycle`. -/

namespace QS.Conic20

open ActiveClock ActiveClock.Polar IndependentClock IndependentClock.Shell MomentField
  ParticularAlg ParticularAlg.Fast.Branch Pressure

noncomputable section

namespace BetaChart

variable {K : Type*} [Field K] {R : Subring K} {D : Derivation ℤ K K}
  {δ : Derivation ℤ R R} {x : ℕ → K} {y : ℕ → R} {e : R}

private def coords (e : R) (y : ℕ → R) : Beta.Point R :=
  ⟨e,y 4,y 5,y 12,y 40,y 42,y 43⟩

private theorem linearized (h : Orbit20 x D) (l : Lift e x y quad) (b : y 41 = 1)
    (hn : Numeric (R ⧸ (coords e y).F 2)) :
    let q := coords e y
    q.π (y 44) = 0 ∧ q.π (y 45) = 0 ∧ q.π (y 12) = 0 := by
  let q := coords e y
  have hk : Kill q.π e y := ⟨q.mod_e,q.pair q.mem_m q.mem_x,q.pair q.mem_m q.mem_p,
    q.pair q.mem_m q.mem_t⟩
  have eq := h.identities.equations l hk hn
  obtain ⟨ha,hs,hr⟩ := q.linear (q.π ∘ y) rfl rfl rfl rfl
    (by rw [Function.comp_apply,b,map_one]) rfl
  have hu : IsUnit (2 : R ⧸ q.F 2) := hn 2 (by decide)
  have ht := (show IsUnit (8 : R ⧸ q.F 2) from hn 8 (by decide)).mul_right_eq_zero.mp
    (hr.symm.trans eq.quartic)
  rw [ht,mul_zero] at hs
  exact ⟨hu.mul_right_eq_zero.mp (eq.radial.trans ha),
    hu.mul_right_eq_zero.mp (eq.angular.trans hs),ht⟩

/-- Subtract the Euler term using the normalized slot 41. -/
private theorem correction (h : Orbit20 x D) (l : Lift e x y quad) (b : y 41 = 1) :
    D e.val = -(y 42).val := by
  have eq := speed_eq e.val x D 41
  rw [h.speed_b,← l 42 (by decide),← l 41 (by decide),b,Subring.coe_one,
    Derivation.map_one_eq_zero,mul_zero,show order 41 = 1 by decide,Nat.cast_one,one_mul,
    mul_one] at eq
  exact eq_neg_of_add_eq_zero_right eq.symm

private theorem laws (h : Orbit20 x D) (l : Lift e x y quad) (b : y 41 = 1)
    (hn : Numeric (R ⧸ (coords e y).F 2))
    (diff : ∀ z, (δ z).val = e.val*D z.val) : (coords e y).Law δ := by
  let q := coords e y
  obtain ⟨ra,rs,rt⟩ := linearized h l b hn
  change q.π (y 44) = 0 at ra
  change q.π (y 45) = 0 at rs
  have de := correction h l b
  have velocity (i : ℕ) (hi : i ∈ quad) (w : R) (hw : speed e.val x D i = w.val) :
      δ (y i) = w + order i * (-(y 42)) * y i := by
    apply Subtype.ext
    rw [diff,l i hi,speed_eq,hw,de]
    simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_neg,Subring.coe_natCast,l i hi]
  have h₁ := l 1 (by decide)
  have h₂ := l 2 (by decide)
  have hx := l 4 (by decide)
  have hp := l 5 (by decide)
  have ht := l 12 (by decide)
  have ha := l 40 (by decide)
  have hb := l 41 (by decide)
  have hs := l 42 (by decide)
  have hc (m : ℕ) [m.AtLeastTwo] : (OfNat.ofNat m:R).val = (OfNat.ofNat m:K) :=
    map_ofNat R.subtype m
  have mx : y 4 ∈ q.P := q.mem_x
  have ma : y 40 ∈ q.P := q.mem_a
  have ms : y 42 ∈ q.P := q.mem_s
  have me : q.π e = 0 := q.mod_e
  refine ⟨?_,?_,?_,?_,?_,?_,?_,rt⟩
  · change δ e = e * (-y 42)
    exact Subtype.ext (by rw [diff,de,Subring.coe_mul,Subring.coe_neg])
  · have eq := velocity 5 (by decide) (y 40*y 5-y 41*y 12)
      (by rw [h.speed_p];simp [ha,hp,hb,ht])
    change δ (y 5) = y 5*(y 40-y 42)-y 12
    rw [eq,b,show order 5 = 1 by decide,Nat.cast_one];ring
  · have eq := velocity 12 (by decide) (y 40*y 12+y 41*y 5)
      (by rw [h.speed_y];simp [ha,hp,hb,ht])
    change δ (y 12) = y 12*(y 40-y 42)+y 5
    rw [eq,b,show order 12 = 1 by decide,Nat.cast_one];ring
  · have eq := velocity 4 (by decide) (y 4^2+2*y 1^2*y 2*y 12*e+(-y 1^4*y 2^2+y 2^2)*e^2)
      (by rw [h.speed_x];simp [hc 2,hx,h₁,h₂,ht])
    change q.π (δ (y 4)) = 0
    rw [eq]
    simp [map_add,map_mul,map_pow,me,q.sq_zero mx,mul_assoc,q.pair ms mx]
  · have eq := velocity 40 (by decide) (-2*y 40^2+y 44)
      (by rw [h.speed_a];simp [hc 2,ha,l 44 (by decide)])
    change q.π (δ (y 40)) = 0
    rw [eq]
    simp [map_add,map_mul,map_pow,q.sq_zero ma,ra,mul_assoc,q.pair ms ma]
  · have eq := velocity 42 (by decide) (-4*y 40*y 42+y 45)
      (by rw [h.speed_s];simp [hc 4,ha,hs,l 45 (by decide)])
    change q.π (δ (y 42)) = 0
    rw [eq]
    simp [map_add,map_mul,rs,mul_assoc,q.pair ma ms,q.pair ms ms]
  have eq : δ (y 43) = y 43*(-2*y 40) := by
    apply Subtype.ext
    rw [diff,l 43 (by decide),Shell.point,show order 43 = 0 by decide,pow_zero,one_mul,h.speed_z]
    simp [l 43 (by decide),Shell.point,show order 43 = 0 by decide,hc 2,ha]
  change q.π (δ (y 43)) = 0
  rw [eq,show y 43*(-2*y 40) = -2*(y 43*y 40) by ring,map_mul,map_mul,
    q.pair (show y 43 ∈ q.P from q.mem_m) ma,mul_zero]

/-- For curvature and its inverse the velocity is a multiple of x−p.
The oscillator slots carry an additional e, and the profiles are constant. -/
private theorem slow_fixed (h : Orbit20 x D) (l : Lift e x y quad)
    (diff : ∀ z, (δ z).val = e.val*D z.val) (extraD : ∀ i ∈ extra, D (x i) = 0)
    (i : ℕ) (hi : i ∈ slow) : δ (y i) ∈ (coords e y).P := by
  let q := coords e y
  have hx : (y 4).val = e.val*x 4 := by rw [l 4 (by decide),Shell.point,order_one _ (by decide),pow_one]
  have hp : (y 5).val = e.val*x 5 := by rw [l 5 (by decide),Shell.point,order_one _ (by decide),pow_one]
  have plain (j : ℕ) (hj : j ∈ slow) : (y j).val = x j := by
    have H : ∀ j ∈ slow, j ∈ quad ∧ order j = 0 := by decide +kernel
    rw [l _ (H j hj).1,Shell.point,(H j hj).2,pow_zero,one_mul]
  have dv : (δ (y i)).val = e.val*D (x i) := by rw [diff,plain i hi]
  have curv : ∀ j ∈ slow, j = 0 ∨ j = 1 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨
      j ∈ RowLift.consts ∨ j ∈ extra := by decide +kernel
  have two : (2:R).val = (2:K) := map_ofNat R.subtype 2
  have mult (w : R) (hw : D (x i) = w.val) : δ (y i) ∈ q.P := by
    rw [show δ (y i) = e*w from Subtype.ext (by rw [dv,hw,Subring.coe_mul])]
    exact q.P.mul_mem_right _ q.mem_e
  rcases curv i hi with rfl|rfl|rfl|rfl|rfl|rfl|hc|hc
  · have eq : δ (y 0) = y 0*(y 5-y 4) := by
      apply Subtype.ext
      rw [dv,h.model.d_k,Subring.coe_mul,plain 0 (by decide)]
      change _ = _*((y 5).val-(y 4).val)
      rw [hp,hx];ring
    rw [eq]; exact q.P.mul_mem_left _ (sub_mem q.mem_p q.mem_x)
  · have eq : δ (y 1) = y 1*(y 4-y 5) := by
      apply Subtype.ext
      rw [dv,h.model.d_ki,Subring.coe_mul,plain 1 (by decide)]
      change _ = _*((y 4).val-(y 5).val)
      rw [hp,hx];ring
    rw [eq]; exact q.P.mul_mem_left _ (sub_mem q.mem_x q.mem_p)
  · exact mult (-y 2*y 20) (by rw [h.model.d_a,Subring.coe_mul,Subring.coe_neg,
      plain 2 (by decide),plain 20 (by decide)])
  · exact mult (y 2*y 19) (by rw [h.model.d_b,Subring.coe_mul,
      plain 2 (by decide),plain 19 (by decide)])
  · exact mult (-2*y 2*y 22) (by rw [h.model.d_c,Subring.coe_mul,Subring.coe_mul,
      Subring.coe_neg,two,plain 2 (by decide),plain 22 (by decide)])
  · exact mult (2*y 2*y 21) (by rw [h.model.d_d,Subring.coe_mul,Subring.coe_mul,two,
      plain 2 (by decide),plain 21 (by decide)])
  · exact mult 0 (h.model.consts_ok _ hc)
  exact mult 0 (extraD _ hc)

private theorem generators (h : Orbit20 x D) (l : Lift e x y quad) (b : y 41 = 1)
    (diff : ∀ z, (δ z).val = e.val*D z.val) (extraD : ∀ i ∈ extra, D (x i) = 0)
    (law : (coords e y).Law δ) (z : R) (hz : z.val = e.val ∨ ∃ i ∈ rates, z.val = Shell.point e.val x i) :
    δ z ∈ (coords e y).P := by
  rcases hz with hh|⟨i,hi,hh⟩
  · rw [show z = e from Subtype.ext hh]
    exact law.on_coords (by simp [Beta.Point.coords,coords])
  rw [show z = y i from Subtype.ext (hh.trans (l i (Identities.rates_quad _ hi)).symm)]
  have split : ∀ i ∈ rates,
      i ∈ slow ∨ i = 41 ∨ i = 4 ∨ i = 5 ∨ i = 12 ∨ i = 40 ∨ i = 42 ∨ i = 43 := by decide +kernel
  rcases split i hi with hs|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slow_fixed h l diff extraD _ hs
  · rw [b,Derivation.map_one_eq_zero]; exact zero_mem _
  all_goals exact law.on_coords (by simp [Beta.Point.coords,coords])

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : ParticularAlg.Chart d J s}
  {v : Place (polar h).k (polar h).G}

private theorem patch (g : ParticularAlg.Fast.Branch.Vertical (polar h) v (polar h).β) :
    Patch h v (polar h).β⁻¹ := by
  refine ⟨g.pole,⟨41,by decide,inv_mul_cancel₀ g.nonzero⟩,
    on_rates (fun _ hi => v.bounded (slow_base h hi)) (guard_small h v).bounded ?_ ?_⟩
  · intro i hi
    rw [← div_eq_inv_mul]
    simp only [Slice.weights,List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact g.x.bounded
    · exact g.p.bounded
    · exact g.t.bounded
    · exact g.a
    exact g.b
  rw [inv_pow,← div_eq_inv_mul]
  exact g.s

/-- On the actual chart of `ParticularAlgebraicity`, no norm pole can have a pure β direction. -/
public theorem exclude (g : ParticularAlg.Fast.Branch.Vertical (polar h) v (polar h).β)
    (ha : v.Small ((polar h).α/(polar h).β)) : False := by
  let c := (polar h).β⁻¹
  let A := algebra h c
  have H := patch g
  obtain ⟨e,he,hm,_,hd⟩ := H.prepared
  let δ := restricted hd
  have diff (z : A.toSubring) : (δ z).val = e.val*laurentD.intDeriv z.val := by
    rw [he];exact restricted_apply hd z
  obtain ⟨y,l⟩ := lift_of (e := e) (x := state h) (is := quad) (by rwa [he])
  have b : y 41 = 1 := by
    apply Subtype.ext
    rw [l 41 (by decide),Shell.point,order_one _ (by decide),pow_one,he]
    exact inv_mul_cancel₀ g.nonzero
  let q := coords e y
  have law := laws (orbit h) l b (Beta.numeric (A := A) q.π) diff
  have df : ∀ z, δ z ∈ q.P := by
    refine Beta.fixed (show A = Algebra.adjoin ℂ (gens e.val (state h)) by rw [he])
      ?_ (generators (orbit h) l b diff (extra_zero h) law)
    intro k
    exact Subtype.ext ((rate c).map_algebraMap k)
  have one (i) (hi : i ∈ Slice.weights) : (y i).val = (state h i)/(polar h).β := by
    have hh : ∀ j ∈ Slice.weights, j ∈ quad := by decide
    rw [l i (hh i hi),Shell.point,order_one _ hi,pow_one,he,div_eq_inv_mul]
  have low : q.Small v.o := by
    change (coords e y).Small v.o
    constructor
    · change Higher v.o e.val 0; rw [he]; exact g.pole
    · change Higher v.o (y 4).val 0; rw [one 4 (by decide)]; exact g.x
    · change Higher v.o (y 5).val 0; rw [one 5 (by decide)]; exact g.p
    · change Higher v.o (y 12).val 0; rw [one 12 (by decide)]; exact g.t
    · change Higher v.o (y 40).val 0; rw [one 40 (by decide)]; exact ha
    · change Higher v.o (y 42).val 0
      rw [l 42 (by decide),Shell.point,show order 42 = 2 by decide,he,inv_pow,← div_eq_inv_mul]
      exact Beta.small_s v.order (v.bounded (ofNat_mem _ _)) ha g.eq
    change Higher v.o (y 43).val 0
    rw [l 43 (by decide),Shell.point,show order 43 = 0 by decide,pow_zero,one_mul]
    exact guard_small h v
  refine law.exclude df v.order (fun z => (v.V.valuation_le_one_iff _).mp
    (H.bounded_all _ z.property)) low ?_ (polar h).hg (by rw [v.pole];decide) ?_
  · change e.val ≠ 0;rw [he]; exact inv_ne_zero g.nonzero
  change (y 5).val^2+(y 12).val^2 = e.val^2*(polar h).G
  rw [one 5 (by decide),one 12 (by decide),he,← state_norm h,div_eq_inv_mul,div_eq_inv_mul]
  ring

end BetaChart

end
end QS.Conic20
