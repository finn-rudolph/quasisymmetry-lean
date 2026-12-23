module

public import QS.Proofs.TransverseVerticalLineRows
public import QS.Proofs.TransverseAlgCompact
import QS.Lib.AlgVerticalLine
import QS.Lib.ShellDirectionCut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Reduce the corrected V equations at the first normal order. We use only the generic order on
the original field. The derivative in the reduced equations comes from the ring of controlled
elements. -/

namespace QS.RankTransverse.V.Fast.Projective.Vertical

open ActiveClock MomentField IndependentClock IndependentClock.Jets

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F] [CharZero F] {z : Jet F}
  {v : MixedArc.Place F} {J e : F} {D : Derivation ℤ F F}
  {o : F → ℚ} {n : ℕ} {f : F} {r : ℚ}

private def deriv (h : Correct z) : Derivation ℤ F F :=
  let d : F →+ F := ⟨⟨z.D,h.der.zero⟩,h.der.add⟩
  Derivation.mk' d.toIntLinearMap fun a b => by
    change z.D (a*b) = a*z.D b+b*z.D a
    rw [h.der.mul]; ring

private def Bounded (z : Jet F) (e : F) (D : Derivation ℤ F F) (o : F → ℚ) :=
  ∀ {n f}, Term z n f → Control D o (e^n*f)

private theorem controlled_terms (h : Correct z) (q : Generic z J v)
    (w : Scale z v (radial z)) (he : e = (radial z)⁻¹) :
    Bounded z e (e • deriv h) v.ord := by
  let S := {y : F | ∃ n f, Term z n f ∧ y = e^n*f}
  have ha : Polar z := ⟨(radial_bound h).lower,(angular_bound h).lower,(quartic_bound h).lower⟩
  have hb : ∀ a ∈ S, OrdGe v.ord a 0 := by
    rintro _ ⟨n,f,hf,rfl⟩
    have hh := hf.bound h.toFlow h.spin q w.pole w.bounds w.second_bound
    rw [he,inv_pow,← div_eq_inv_mul]
    exact (hh.div ((v.exact_ord w.ne).pow _)).mono (by simp)
  have hc : ∀ R : Subring F, S ⊆ R → ∀ a ∈ S, (e • deriv h : Derivation ℤ F F) a ∈ R := by
    rintro R hR _ ⟨n,f,hf,rfl⟩
    have hd : deriv h e ∈ R := by
      change z.D e ∈ R
      rw [he,h.der.inv w.ne]
      have h₂ : e^2*z.D (radial z) ∈ R := hR ⟨_,_,radialTerm h,rfl⟩
      convert R.neg_mem h₂ using 1
      rw [he]
      ring
    change e*deriv h (e^n*f) ∈ R
    rw [Shell.change]
    exact R.add_mem (hR ⟨_,_,hf.diff h.toFlow h.spin ha,rfl⟩)
      (R.mul_mem (R.mul_mem (natCast_mem R n) hd) (hR ⟨_,_,hf,rfl⟩))
  exact fun {_ _} hf => ActiveClock.Polar.control_many v.ho _ hb hc ⟨_,_,hf,rfl⟩

omit [Algebra ℝ F] [CharZero F] in
private theorem level_mul (ho : IsOrder o) {a b : F} (ha : Level D o r a)
    (hb : Control D o b) : Level D o r (a*b) := by
  intro i
  induction i generalizing a b with
  | zero => simpa only [add_zero] using! ho.ge_mul (ha 0) hb.bound
  | succ i ih =>
    rw [iter_mul]
    exact ho.ge_add (ih ha.step hb) (ih ha hb.step)

omit [CharZero F] in
/-- All derivatives of a normal term keep at least the minimum order. -/
private theorem normal_level (ho : IsOrder o) (hc : Bounded z e D o)
    (he : Above D o r e) (lx : Level D o r (e*z.X)) (lp : Level D o r (e*z.p))
    (lt : Level D o r (e*z.T)) (a : Normal z n f) : Level D o r (e^n*f) := by
  induction a with
  | x => rwa [pow_one]
  | p => rwa [pow_one]
  | t => rwa [pow_one]
  | up hm =>
    rw [pow_succ',mul_assoc]
    exact level_mul ho (fun i => (he i).ge) (hc hm)
  | add _ _ h₁ h₂ =>
    rw [mul_add]
    intro i
    rw [iter_add]
    exact ho.ge_add (h₁ i) (h₂ i)
  | sub _ _ h₁ h₂ =>
    rw [mul_sub]
    intro i
    rw [sub_eq_add_neg,iter_add]
    have hn := level_mul ho h₂ (show Control D o (-1) from (controlled ho D).neg_mem (one_mem _))
    simpa only [mul_neg_one] using ho.ge_add (h₁ i) (hn i)
  | mul _ hm h₁ =>
    rw [pow_add,mul_mul_mul_comm]
    exact level_mul ho h₁ (hc hm)

omit [CharZero F] in
private theorem error_above (ho : IsOrder o) (hc : Bounded z e D o)
    (he : Above D o r e) (hg : Vanish D o z.G⁻¹)
    (lx : Level D o r (e*z.X)) (lp : Level D o r (e*z.p))
    (lt : Level D o r (e*z.T)) (a : Error z n f) : Above D o r (e^(n+1)*f) := by
  obtain ⟨u,w,hu,hw,rfl⟩ := a
  have h₁ := product he ho (show Level D o 0 (e^n*u) from hc hu)
  have h₂ := product (show Above D o 0 z.G⁻¹ from hg) ho
    (normal_level ho hc he lx lp lt hw)
  rw [add_zero] at h₁
  rw [zero_add] at h₂
  rw [mul_add,mul_left_comm _ z.G⁻¹,show e^(n+1)*u = e*(e^n*u) by ring]
  intro i
  rw [iter_add]
  exact (h₁ i).add ho (h₂ i)

section
variable {R : Subring F} {S : Type} [CommRing S] {φ : R →+* S} {a b : S}

/-- Homogeneous evaluation through a ring map, before imposing any
relations on the scale. -/
private def Image (φ : R →+* S) (e : F) (n : ℕ) (f : F) (a : S) :=
  ∃ x : R, x.val = e^n*f ∧ φ x = a

omit [Algebra ℝ F] [CharZero F] in
private theorem Image.unique {g : F} (ha : Image φ e n f a)
    (hb : Image φ e n g b) (h : f = g) : a = b := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  exact congrArg φ (Subtype.ext (by rw [hx,hy,h]))

omit [Algebra ℝ F] [CharZero F] in
private theorem ops (φ : R →+* S) (e : F) : Ops (Image φ e) where
  num k _ := ⟨OfNat.ofNat k,by rw [pow_zero,one_mul];exact map_ofNat R.subtype k,map_ofNat φ k⟩
  plus := by
    rintro n f g u w ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,by rw [Subring.coe_add,hx,hy,mul_add],map_add φ _ _⟩
  minus := by
    rintro n f g u w ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x-y,by change x.val-y.val = _;rw [hx,hy,mul_sub],map_sub φ _ _⟩
  times := by
    rintro n m f g u w ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,by rw [Subring.coe_mul,hx,hy,pow_add,mul_mul_mul_comm],map_mul φ _ _⟩
  neg := by
    rintro n f u ⟨x,hx,rfl⟩
    exact ⟨-x,by rw [Subring.coe_neg,hx,mul_neg],map_neg φ _⟩

end

omit [Algebra ℝ F] [CharZero F] in
private theorem Image.diff {ho : IsOrder o} {δ : Derivation ℤ (Layer ho (e • D) r)
    (Layer ho (e • D) r)} {a : Layer ho (e • D) r} {m : controlled ho (e • D)}
    (hδ : ∀ x, δ (cut ho (e • D) r x) = cut ho (e • D) r (controlledD ho (e • D) x))
    (hm : m.val = D e) (hf : Image (cut ho (e • D) r) e n f a) :
    Image (cut ho (e • D) r) e (n+1) (D f) (δ a-n*cut ho (e • D) r m*a) := by
  obtain ⟨x,hx,rfl⟩ := hf
  refine ⟨controlledD ho (e • D) x-n*m*x,?_,?_⟩
  · change (controlledD ho (e • D) x).val - (n*m*x).val = _
    rw [Subring.coe_mul,Subring.coe_mul,Subring.coe_natCast,controlledD_apply,hm,hx]
    change e*D (e^n*f)-_ = _
    rw [Shell.change,add_sub_cancel_right]
  rw [map_sub,map_mul,map_mul,map_natCast,hδ]

open IndependentClock.Pole.Formula in
private theorem quartic_eq {S : Type} [CommRing S] (y : ℕ → S) :
    value y Shell.quartic = quartic (y 4) (y 5) (y 12) (y 40) (y 41) (y 42) := by
  norm_num [Shell.quartic, Shell.cubic, Shell.quadratic, Shell.mixed, Shell.base,
    add, mul, value, Pole.Formula.x, Shell.p, Pole.Formula.t, Pole.Formula.a,
    Pole.Formula.b, Pole.Formula.s, quartic]
  ring

open IndependentClock.Pole.Formula in
private theorem system (h : Correct z) {R : Subring F} {S : Type} [CommRing S]
    {φ : R →+* S} {y : ℕ → S} {δ : Derivation ℤ S S} {m : S}
    (diff : ∀ {n f a}, Image φ e n f a → Image φ e (n+1) (z.D f) (δ a-n*m*a))
    (err : ∀ {n f}, Error z n f → Image φ e (n+1) f 0)
    (hx : Image φ e 1 z.X (y 4)) (hu : Image φ e 1 z.p (y 5))
    (ht : Image φ e 1 z.T (y 12)) (ha : Image φ e 1 (radial z) (y 40))
    (hb : Image φ e 1 (angular z) (y 41)) (hs : Image φ e 2 (second z) (y 42)) :
    Shell.System δ y m := by
  have l := ops φ e
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have ex : Error z 1 (z.D z.X-z.X^2) := by
      rw [h.dX,show z.X^2+2*z.r*z.T-z.r^2-z.X^2 = 2*z.r*z.T-z.r^2 by ring]
      exact Error.of_term ((((Term.num 2).mul .r).mul .t).sub Term.r.sq.up)
    have eq := (diff hx).unique (l.plus (l.pospow hx 1) (err ex)) (by ring)
    simpa using sub_eq_iff_eq_add.mp eq
  · have eq := (diff hu).unique (l.minus (l.times hu ha) (l.times ht hb))
      (component_rates h.toFlow h.spin).1
    rw [Nat.cast_one,one_mul] at eq
    linear_combination eq
  · have eq := (diff ht).unique (l.plus (l.times hu hb) (l.times ht ha))
      (component_rates h.toFlow h.spin).2
    rw [Nat.cast_one,one_mul] at eq
    linear_combination eq
  · have eq := (l.times (l.num 2) (diff ha)).unique
      (l.plus (l.evalA hx hu ha) (err (radial_bound h))) (by unfold radialError;ring)
    norm_num [principalA,Shell.radial,add,mul,value,Pole.Formula.x,Shell.p,Pole.Formula.a] at eq ⊢
    linear_combination eq
  · simpa using sub_eq_iff_eq_add.mp ((diff hb).unique hs rfl)
  · have eq := (l.times (l.num 2) (diff hs)).unique
      (l.plus (l.eval3 hx hu ht ha hb hs) (err (angular_bound h))) (by unfold angularError;ring)
    norm_num [rate,Shell.angular,add,mul,value,Pole.Formula.x,Shell.p,Pole.Formula.a,
      Pole.Formula.t,Pole.Formula.b,Pole.Formula.s] at eq ⊢
    linear_combination eq
  rw [quartic_eq]
  exact (l.eval4 hx hu ht ha hb hs).unique (err (quartic_bound h)) rfl

/-- The projective angular velocity is zero when X, p and T are small
in the radial chart. -/
private theorem radial_fixed (h : Correct z) (q : Generic z J v)
    (w : Scale z v (radial z)) (he : e = (radial z)⁻¹)
    (hx : v.Small (e*z.X) 0) (hp : v.Small (e*z.p) 0) (ht : v.Small (e*z.T) 0) :
    v.Small (e^2*second z+2*(e*angular z)) 0 := by
  let d := deriv h
  let Δ := e • d
  let R := controlled v.ho Δ
  have hc : Bounded z e Δ v.ord := controlled_terms h q w he
  have c₀ : ∀ {a}, Term z 0 a → a ∈ R := by
    intro a ha
    simpa only [pow_zero,one_mul] using! hc ha
  have c₁ : ∀ {a}, Term z 1 a → e*a ∈ R := by
    intro a ha
    simpa only [pow_one] using! hc ha
  have ce : e ∈ R := by simpa only [mul_one] using c₁ Term.one.up
  have cm : d e ∈ R := by
    change z.D e ∈ R
    rw [he,h.der.inv w.ne]
    have h' : e^2*z.D (radial z) ∈ R := hc (radialTerm h)
    convert R.neg_mem h' using 1
    rw [he]; ring
  have cq : 2*z.r*(e*z.T)-e*z.r^2 ∈ R := R.sub_mem
    (R.mul_mem (R.mul_mem (ofNat_mem R 2) (c₀ .r)) (c₁ .t)) (R.mul_mem ce (pow_mem (c₀ .r) _))
  have en : e ≠ 0 := he.symm ▸ inv_ne_zero w.ne
  have norm : (e*z.p)^2+(e*z.T)^2 = e^2*z.G := by unfold Jet.G;ring
  have ea : e*radial z = 1 := by rw [he,inv_mul_cancel₀ w.ne]
  obtain ⟨r,hr,le,lx,lp,lt,hmin⟩ :=
    IndependentClock.Vertical.first_level v.ho en h.spin q.pole norm hx hp ht
      (c₁ .x) cm (c₁ .b) cq rfl
      (by change e*z.D _ = e*z.X*(e*z.X+z.D e)+_; rw [h.der.mul,h.dX];ring)
      (by change e*z.D _ = e*z.p*(1+z.D e)+_
          rw [h.der.mul,(component_rates h.toFlow h.spin).1]
          linear_combination e*z.p*ea)
      (by change e*z.D _ = e*z.T*(1+z.D e)+_
          rw [h.der.mul,(component_rates h.toFlow h.spin).2]
          linear_combination e*z.T*ea)
  have vg : Vanish Δ v.ord z.G⁻¹ := by
    refine vanish_of_eigen v.ho (invnorm q h.spin) (a := -2) ?_ (R.neg_mem (ofNat_mem R 2))
    change e*z.D z.G⁻¹ = _
    rw [dm h.toFlow h.spin]
    linear_combination -2*z.G⁻¹*ea
  obtain ⟨δ,hδ⟩ := cut_deriv v.ho Δ r
  let φ := cut v.ho Δ r
  let m : R := ⟨d e,cm⟩
  let y : ℕ → R := Shell.Direction.slots ⟨_,c₁ .x⟩ ⟨_,c₁ .p⟩ ⟨_,c₁ .t⟩
    ⟨_,c₁ .a⟩ ⟨_,c₁ .b⟩ ⟨_,hc Term.s⟩
  have err : ∀ {n f}, Error z n f → Image φ e (n+1) f 0 := by
    intro n f hf
    exact ⟨⟨_,hc hf.lower.term⟩,rfl,
      (cut_zero v.ho Δ r _).mpr (error_above v.ho hc le vg lx lp lt hf)⟩
  have sys : Shell.System δ (φ ∘ y) (φ m) := by
    refine system h (fun hf => Image.diff (D := d) (m := m) hδ rfl hf) err
      ⟨y 4,?_,rfl⟩ ⟨y 5,?_,rfl⟩ ⟨y 12,?_,rfl⟩ ⟨y 40,?_,rfl⟩ ⟨y 41,?_,rfl⟩ ⟨y 42,rfl,rfl⟩
    all_goals rw [pow_one]; rfl
  have hn : Shell.Numeric (Layer v.ho Δ r) :=
    cut_numeric v.ho Δ r (fun i => q.unit _ (intCast_mem _ i))
  have ha : y 40 = 1 := Subtype.ext ea
  by_contra hb
  exact hmin (IndependentClock.Vertical.gain sys hn hr ha hb lx lp lt)

end
end QS.RankTransverse.V.Fast.Projective.Vertical

namespace QS.RankTransverse.V.Fast

open Projective

variable {F : Type} [Field F] [Algebra ℝ F] [CharZero F] {z : Jet F}
  {v : MixedArc.Place F} {J W : F}

/-- In the vertical case of `Chart.exceptional`, if the radial
coordinate survives, then s+2ab has zero residue. This applies before
`Path.no_other`, for any pivot W of pole order. -/
public theorem vertical_line (h : Correct z) (q : Generic z J v) (hw : W ≠ 0)
    (pole : v.ord W < 0) (hd : (chart z W).bounded v)
    (hx : v.Small (chart z W).x 0) (hu : v.Small (chart z W).u 0)
    (ht : v.Small (chart z W).t 0) (ha : ¬ v.Small (chart z W).a 0) :
    v.Small ((chart z W).s+2*(chart z W).a*(chart z W).b) 0 := by
  have ea : (chart z W).a = radial z/W := (div_div _ _ _).symm
  obtain ⟨mx,mu,mt,ma,mb,ms⟩ := hd
  have qa := ma.cases.resolve_left ha
  rw [ea] at qa
  have qw := v.exact_ord hw
  have qr := qa.mul qw
  rw [div_mul_cancel₀ _ hw,zero_add] at qr
  have bound {f : F} (a : v.Bound (f/W) 0) : v.Bound f (v.ord (radial z)) := by
    have hh := a.mul qw.bound
    rwa [div_mul_cancel₀ _ hw,zero_add,← qr.ord_eq] at hh
  have w : Scale z v (radial z) := by
    refine ⟨qr.ne,by rw [qr.ord_eq];exact pole,
      ⟨bound mx,bound mu,bound mt,v.exact_ord qr.ne |>.bound,bound mb⟩,?_⟩
    change v.Bound (second z/W^2) 0 at ms
    have hh := ms.mul (qw.pow 2).bound
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ hw),zero_add,Nat.cast_ofNat,← qr.ord_eq] at hh
  have norm {f : F} (a : v.Small (f/W) 0) : v.Small ((radial z)⁻¹*f) 0 := by
    have hh := a.mul qa.inv.bound
    rw [zero_add,neg_zero,show f/W*(radial z/W)⁻¹ = (radial z)⁻¹*f by
      field_simp [hw,qr.ne]] at hh
    exact hh
  have h₀ := Projective.Vertical.radial_fixed h q w rfl (norm hx) (norm hu) (norm ht)
  have hh := h₀.mul (qa.pow 2).bound
  rw [mul_zero,add_zero] at hh
  rw [ea]
  change v.Small (second z/W^2+2*(radial z/W)*(angular z/W)) 0
  convert hh using 1
  field_simp [hw,qr.ne]

end QS.RankTransverse.V.Fast
