module

public import QS.Proofs.AlgFastConicLayers
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! One additional layer of the full pressure equations. In the
two-scale expansion of IndependentClockDimensionDoubleScale, every term
of the second correction except those quadratic in tilt has a factor E.
Read the surviving terms directly from the packed rows. -/

@[expose] public section

namespace QS.Conic20.Axis

open ActiveClock ActiveClock.Polar ActiveClock.Packed Cert RowLift
  IndependentClock IndependentClock.Pole IndependentClock.Pole.Double

noncomputable section

def pair (p : Packed) (n : ℕ) : Packed :=
  raw (p.terms.filter fun s =>
    Nat.beq (wt s.2) (n + 2*digit s.2 43) && Nat.beq (digit s.2 4) 2)

variable {K F : Type*} [Field K] [Field F] {R : Subring K} {π : R →+* F}
  {e r E : R} {x : ℕ → K} {w : ℕ → R} {is : List ℕ} {n : ℕ}

private theorem lower_term {a : ℕ} (he : e.val ≠ 0) (hf : e = r*E)
    (hr : π r = 0) (hE : π E = 0)
    (h : ∀ i, digit a i ≠ 0 → Relation e r x i (w i))
    (hl : wt a+digit a 4 ≤ n+2+2*digit a 43)
    (hc : wt a+2 ≤ n+2+2*digit a 43) :
    ∃ u : R, e.val^(n+2)*mono x a = (r^2*u).val ∧
      π u = if Nat.beq (wt a) (n+2*digit a 43) && Nat.beq (digit a 4) 2 then
        mono (π ∘ w) a else 0 := by
  let j := n+2+2*digit a 43-wt a
  refine ⟨r^(j-2)*E^(j-digit a 4)*mono w a,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero (2*digit a 43) he)
    rw [← mul_assoc,← pow_add,show 2*digit a 43+(n+2) = j-digit a 4+(wt a+digit a 4) by
      unfold j; omega,pow_add,mul_assoc,Double.scaled a h]
    simp only [Subring.coe_mul,Subring.coe_pow]
    rw [hf,Subring.coe_mul,mul_pow,show r.val^2*(r.val^(j-2)*E.val^(j-digit a 4)*(mono w a).val)
        = (r.val^(2+(j-2))*E.val^(j-digit a 4)*(mono w a).val) by rw [pow_add]; ring,
      show 2+(j-2) = j-digit a 4+digit a 4 by unfold j; omega,pow_add]
    ring
  simp only [map_mul,map_pow,hr,hE,Bool.and_eq_true,Nat.beq_eq]
  split
  · next ha =>
      rw [show j = 2 by unfold j; omega,ha.2]
      simp [mono,map_prod]
  · by_cases hj : 2 < j
    · rw [zero_pow (by omega : j-2 ≠ 0),zero_mul,zero_mul]
    rw [zero_pow (by unfold j at *; omega : j-digit a 4 ≠ 0),mul_zero,zero_mul]

/-- Lift the first two layers, retaining the value of the third coefficient at any specialization
killing r and E. -/
theorem layers3 {p : Packed} (he : e.val ≠ 0) (hf : e = r*E)
    (hr : π r = 0) (hE : π E = 0) (hw : Point e r x w is)
    (hs : uses p is = true) (hd : Double.test (n+2) p = true) :
    ∃ u : R, e.val^(n+2)*val x p =
      (val (adjust E w) (layer p (n+2))+r*val (adjust E w) (layer p (n+1))+r^2*u).val ∧
      π u = val (π ∘ w) (pair p n) := by
  have h (s) (hm : s ∈ p.terms) := by
    have hh := List.all_eq_true.mp hd s hm
    simp only [Bool.and_eq_true,Nat.ble_eq,Bool.or_eq_true,Nat.beq_eq] at hh
    have ha := fun i hi => hw i (suppOk_spec hs i (term_support hm hi))
    have ht := Double.term (d := n+2) (m := s.2) he hf ha hh.1 hh.2
    exact And.intro hh.1 (And.intro ht.1 (And.intro ht.2.1
      (lower_term (n := n) (a := s.2) he hf hr hE ha hh.1)))
  unfold layer pair val raw
  clear hs hd
  generalize p.terms = l at *
  induction l with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons s l ih =>
    obtain ⟨u,hu,hu'⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨hl,ht,hb,hw'⟩ := h s List.mem_cons_self
    unfold wt at *
    simp only [eval_cons,List.filter_cons]
    by_cases h₁ : weight s.2 + positive s.2 = n+2+2*digit s.2 43
    · have h₀ : weight s.2 + positive s.2 ≠ n+1+2*digit s.2 43 := by omega
      have h₂ : weight s.2 + positive s.2 ≠ n+2*digit s.2 43 := by omega
      rw [ite_eq_left (show Nat.beq _ _ = true from Nat.beq_eq.mpr h₁),
        ite_eq_right (fun h => h₀ (Nat.eq_of_beq_eq_true h)),eval_cons]
      refine ⟨u,?_,by simpa only [ite_eq_right (by simp [h₂] :
        ¬(Nat.beq (weight s.2 + positive s.2) (n+2*digit s.2 43) && Nat.beq (digit s.2 4) 2) = true)] using hu'⟩
      rw [mul_add,hu,mul_left_comm,ht h₁]
      simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_intCast]
      ring
    rw [ite_eq_right (fun h => h₁ (Nat.eq_of_beq_eq_true h))]
    by_cases h₀ : weight s.2 + positive s.2 = n+1+2*digit s.2 43
    · have h₂ : weight s.2 + positive s.2 ≠ n+2*digit s.2 43 := by omega
      rw [ite_eq_left (show Nat.beq _ _ = true from Nat.beq_eq.mpr h₀),eval_cons]
      refine ⟨u,?_,?_⟩
      · rw [mul_add,hu,mul_left_comm,hb (by omega)]
        simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_intCast]
        ring
      simp [h₂,hu']
    rw [ite_eq_right (fun h => h₀ (Nat.eq_of_beq_eq_true h))]
    obtain ⟨v,hv,hv'⟩ := hw' (by omega)
    refine ⟨(s.1:R)*v+u,?_,?_⟩
    · rw [mul_add,hu,mul_left_comm,hv]
      simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_intCast,Subring.coe_pow]
      ring
    rw [map_add,map_mul,map_intCast,hv',hu']
    split <;> simp [eval_cons]

def fixedSlots : List (ℕ × Packed) := [(5,const 1),(40,raw []),(41,raw []),(42,raw []),
  (44,raw []),(45,raw []),(46,raw [])]

open Formula Formula.Term in
def spinPair := Formula.mul [c (-60),Term.sq Formula.x,t,g,Term.v 43]

open Formula Formula.Term in
def pressurePair := Formula.mul [Term.sq (Term.v 1),Term.sq Formula.x,Formula.add
  [c 196,Term.times (c (-56)) (Term.sq t),Term.times (c (-252)) (Term.sq (Term.sq t))]]

theorem radial_check : check ((pair L 0).substs fixedSlots) (raw []) = true := by decide +kernel
theorem spin_check : check ((pair fullB 1).substs fixedSlots) (Formula.pack spinPair) = true :=
  by decide +kernel
theorem scalar_check : check ((pair fullM 4).substs fixedSlots) (Formula.pack pressurePair) = true :=
  by decide +kernel

structure FixedSlots (y : ℕ → F) : Prop where
  p : y 5 = 1
  a : y 40 = 0
  b : y 41 = 0
  s : y 42 = 0
  rad : y 44 = 0
  spin : y 45 = 0
  tan : y 46 = 0

theorem FixedSlots.read {y : ℕ → F} (h : FixedSlots y) {p q : Packed}
    (hc : check (p.substs fixedSlots) q = true) {z : F} (hv : Gives y q z) :
    val y p = z := by
  have he := check_eq y hc
  simp only [check,Bool.and_eq_true] at hc
  rw [← he.symm.trans (substs_val p (cs := fixedSlots) ?_ hc.1.1)]
  · exact hv hc.1.2
  intro b hb
  simp only [fixedSlots,List.mem_cons,List.mem_nil_iff,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [h.p] using num y 1
  all_goals intro _; simp [h.a,h.b,h.s,h.rad,h.spin,h.tan,val,raw,eval_nil]

end
end QS.Conic20.Axis

/-! Quadratic corrections in the scaled tilt direction. Retain the
specialized remainders in the elimination of
IndependentClockDimensionEvaluation and IndependentClockDimensionResidue.
The two signs are kept together throughout. -/

namespace QS.Conic20.Axis

open ActiveClock.Polar ActiveClock.Packed IndependentClock IndependentClock.Pole
  IndependentClock.Pole.Formula IndependentClock.Direction

noncomputable section

variable {R F : Type*} [CommRing R] [Field F] [CharZero F] {π : R →+* F} {r : R} {y : ℕ → R}

structure Expansion (π : R →+* F) (r : R) (y : ℕ → R) : Prop where
  input : Input r y
  fixed : FixedSlots (π ∘ y)
  sign : π (y 12)^2 = 1
  small : π r = 0
  nu : π (y 2) = 0
  i2 : π (y 35) = 0
  b02 : π (y 27) = 0
  pp : π (y 37) = 0
  rad : ∃ v, y 44 = val y (layer L 2)+r*val y (layer L 1)+r^2*v ∧ π v = 0
  spin : ∃ v, y 45 = val y (layer B 3)+r*val y (layer B 2)+r^2*v ∧
    2*π v = -5*π (y 12)*π (y 4)^2
  pressure : ∃ v, 0 = val y (layer M 6)+r*val y (layer M 5)+r^2*v ∧
    π v = -112*π (y 1)^2*π (y 4)^2

namespace Expansion

variable (d : Expansion π r y)
include d

theorem radial :
    ∃ P v, y 44-value y l₀ = r*P ∧ 2*(y 44-value y l₀) = r*value y l₁+r^2*v ∧
      π P = π (y 4)/2 ∧ π v = 0 := by
  have h₀ := verified d.input.one l_checks.1
  have h₁ := verified d.input.one l_checks.2
  simp [value,d.input.guard_val] at h₀ h₁
  obtain ⟨v,hv,hv'⟩ := d.rad
  refine ⟨val y (layer L 1)+r*v,2*v,?_,?_,?_,by rw [map_mul,hv',mul_zero]⟩
  · rw [hv,h₀]; ring
  · rw [hv,h₀]; linear_combination r*h₁
  have ha : π (y 40) = 0 := d.fixed.a
  have e := congrArg π h₁
  simp [l₁,value,a,x,n,d.nu,ha,map_ofNat] at e
  rw [map_add,map_mul,hv',mul_zero,add_zero]
  linear_combination e/2

omit [CharZero F] in
theorem angular :
    ∃ v, 2*(y 45-value y b₀) = r*value y b₁+r^2*v ∧
      π v = -5*π (y 12)*π (y 4)^2 := by
  have h₀ := verified d.input.one b_checks.1
  have h₁ := verified d.input.one b_checks.2
  simp [value,mul,d.input.guard_val,d.input.err_val] at h₀ h₁
  obtain ⟨v,hv,hv'⟩ := d.spin
  refine ⟨2*v,?_,by rw [map_mul,map_ofNat,hv']⟩
  rw [hv,h₀]
  linear_combination r*h₁

omit d [CharZero F] in
private theorem eliminate {ic f P v w j k G H cl cs a b L B U l₁ b₁ u₁ : R}
    (hi : ic*(12*f) = 1)
    (hP : L = r*P) (hv : 2*L = r*l₁+r^2*v)
    (hw : 2*B = r*b₁+r^2*w) (hj : 2*U = r*u₁+r^2*j)
    (hk : 0 = f*(48*G+2*cl*L+48*L^2+48*b*B+48*a*U)+
      r*(f*(12*H-cl*l₁-24*b*b₁-24*a*u₁+L*cs))+r^2*k) :
    4*G+r*H+r^2*(ic*(f*(cl*v+48*P^2+24*b*w+24*a*j+P*cs)+k)) = 0 := by
  rw [hP] at hk hv
  linear_combination -ic*hk-(4*G+r*H)*hi-ic*f*cl*hv-24*ic*f*b*hw-24*ic*f*a*hj

theorem residual :
    ∃ u v w, 4*quartic (y 12) (y 40) (y 41) (y 42+2*y 41)+
      r*(row (y 12) (y 41) 0 0 0 (y 4) ((y 1)^2*y 2) (y 35)+y 40*u+(y 42+2*y 41)*v)+
        r^2*w = 0 ∧ π u = 10*π (y 4) ∧ π w = -5*π (y 4)^2 := by
  have h₀ := verified d.input.one m_top
  have h₁ := verified d.input.one m_next
  rw [Nat.cast_one,one_mul,top_val] at h₀
  rw [Nat.cast_one,one_mul,next_val] at h₁
  obtain ⟨k,hk,hk'⟩ := d.pressure
  rw [h₀,h₁] at hk
  obtain ⟨P,v,hP,hv,hP',hv'⟩ := d.radial
  obtain ⟨w,hw,_⟩ := d.angular
  obtain ⟨j,hj⟩ := d.input.deriv_val
  have ha : π (y 40) = 0 := d.fixed.a
  have hb : π (y 41) = 0 := d.fixed.b
  have he := eliminate d.input.unit_val hP hv hw hj hk
  rw [main_val,corr_val] at he
  refine ⟨value y remA,value y remL,_,he,?_,?_⟩
  · norm_num [remA,add,mul,value,t,tb,a,b,n,x,d.nu,d.i2,ha,hb,d.sign,map_ofNat]
  have hf : π (value y factor) = 2*π (y 1)^2 := by
    simp [factor,value,g,t,d.sign]; ring
  have hc : π (value y coeffSub) = -32*π (y 4) := by
    simp [coeffSub,add,mul,value,t,a,b,n,x,d.nu,d.i2,d.b02,d.pp,ha,map_ofNat]
  have hi := congrArg π d.input.unit_val
  simp only [map_mul,map_pow,map_one,map_ofNat,hf] at hi
  simp only [map_mul,map_pow,map_add,map_ofNat,hf,hc,hv',hP',ha,hb,hk']
  linear_combination -5*π (y 4)^2*hi

end Expansion

theorem fixed_of_input (d : Input r y) (hr : π r = 0)
    (ha : π (y 40) = 0) (hb : π (y 41) = 0) (hs : π (y 42) = 0) :
    FixedSlots (π ∘ y) := by
  obtain ⟨P,_,hP,_⟩ := d.radial_val
  obtain ⟨w,hw⟩ := d.angular_val
  obtain ⟨j,hj⟩ := d.deriv_val
  have hh := congrArg π hP
  simp [l₀,a,value,hr,ha] at hh
  refine ⟨by simp [d.one],ha,hb,hs,hh,?_,?_⟩
  · have he := congrArg π hw
    norm_num [map_ofNat,hr,ha,hb,hs,b₀,t,a,b,s,add,mul,value] at he
    exact he
  have he := congrArg π hj
  norm_num [map_ofNat,hr,ha,hb,u₀,l₀,t,a,b,add,mul,value] at he
  exact he

end
end QS.Conic20.Axis

/-! Read the three checked quadratic coefficients at the point of
the full polar frame. Every term in the first correction originating
in a profile slot carries E and vanishes on this specialization. -/

namespace QS.Conic20.Axis

open ActiveClock ActiveClock.Polar ActiveClock.Packed IndependentClock
  IndependentClock.Pole IndependentClock.Pole.Double

noncomputable section

variable {K F : Type*} [Field K] [Field F] [CharZero F] {R : Subring K} {π : R →+* F}
  {e r E : R} {x : ℕ → K} {w : ℕ → R}

theorem pointExpansion (hw : Point e r x w quad) (idn : Identities x)
    (hp : e.val*x 5 = 1) (hf : e = r*E) (hr : π r = 0) (hE : π E = 0)
    (ht : π (w 12)^2 = 1) (ha : π (w 40) = 0) (hb : π (w 41) = 0)
    (hs : π (w 42) = 0) : Expansion π r (adjust E w) := by
  let y := adjust E w
  have he : e.val ≠ 0 := left_ne_zero_of_mul (hp.symm ▸ one_ne_zero)
  have hw' : Point e r x w quadState := fun i hi => hw i (List.mem_append_left _ hi)
  have hv : Formula.Input r y := Spin.expansions hw idn hp hf
  have g : FixedSlots (π ∘ y) :=
    fixed_of_input hv hr (by simpa [y,adjust,other] using ha)
      (by simpa [y,adjust,other] using hb) (by simpa [y,adjust,other] using hs)
  have fg : FixedSlots (π ∘ w) := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := g
    simp [y,adjust,other] at h₁ h₅ h₆ h₇
    exact ⟨h₁,ha,hb,hs,h₅,h₆,h₇⟩
  refine ⟨hv,g,by simpa [adjust,other] using ht,hr,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [adjust,other,hE]
  · simp [adjust,other,hE]
  · simp [adjust,other,hE]
  · simp [adjust,other,hE]
  · obtain ⟨v,hv,hv'⟩ := layers3 (n := 0) he hf hr hE hw'.rates flow_support.1 checkL
    rw [idn.rad] at hv
    refine ⟨v,Subtype.ext ((hw'.coord 44 (by decide) (by decide) (by decide)
      (by decide)).trans hv),?_⟩
    rw [hv']
    exact fg.read radial_check (by intro _; simp [val,Packed.raw])
  · have hh := spin_layers
    simp only [matchesLayers,Bool.and_eq_true] at hh
    have hh' : Point e r x w rates := fun j hj => hw j (Identities.rates_quad j hj)
    obtain ⟨v,hv₁,hv₂⟩ := layers3 (n := 1) he hf hr hE hh' (p := fullB) hh.1.1.1 hh.1.1.2
    rw [idn.spin,check_eq _ hh.1.2,check_eq _ hh.2] at hv₁
    refine ⟨v,Subtype.ext ((hw'.coord 45 (by decide) (by decide) (by decide)
      (by decide)).trans hv₁),?_⟩
    rw [hv₂,fg.read spin_check (Formula.sound _ spinPair)]
    have hg := congrArg π hv.norm
    simp only [spinPair,Formula.mul,Formula.t,Formula.x,Formula.g,Formula.value,
      Function.comp_apply,map_add,map_mul,map_one,map_ofNat,map_pow] at hg ⊢
    simp [y,adjust,other] at hg ⊢
    linear_combination 5*π (w 12)*π (w 4)^2*hg
  have hh := pressure_layers
  simp only [matchesLayers,Bool.and_eq_true] at hh
  obtain ⟨v,hv₁,hv₂⟩ := layers3 (n := 4) he hf hr hE hw (p := fullM) hh.1.1.1 hh.1.1.2
  rw [idn.row,mul_zero,check_eq _ hh.1.2,check_eq _ hh.2] at hv₁
  refine ⟨v,Subtype.ext hv₁,?_⟩
  rw [hv₂,fg.read scalar_check (Formula.sound _ pressurePair)]
  simp [pressurePair,Formula.mul,Formula.add,Formula.t,Formula.x,Formula.value,
    adjust,other,ht]
  ring

end
end QS.Conic20.Axis
