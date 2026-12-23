module

public import QS.Proofs.AlgFixedVerticalLocal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Common radial chart of `TransverseKernelRigidity` and `ParticularAlgebraicity`. Use the same
scale and angular coordinates in the two equations. The only input
from the higher rows is regularity of the scaled field and the
classification of directions in this chart. -/

@[expose] public section

namespace QS.FixedVertical

open ParticularAlg ParticularAlg.Fast.Branch MomentField LaurentSeries

noncomputable section

structure Frame where
  k : Germ
  G : Germ
  α : Germ
  β : Germ
  x : Germ
  u : Germ
  t : Germ

namespace Frame

variable (f : Frame)

def c := f.α⁻¹
def b := f.c*f.β
def s := f.c^2*derivative ℂ f.β
def D := relative f.α
def gens : Set Germ := {f.c,f.G⁻¹,f.x,f.u,f.t,f.b,f.s}
abbrev R := Algebra.adjoin (base f.k) f.gens

theorem apply (x : Germ) : f.D x = f.c*derivative ℂ x := by
  rw [D,relative_apply,div_eq_inv_mul,c]

theorem mc : f.c ∈ f.R := Algebra.subset_adjoin (by simp [gens])
theorem mm : f.G⁻¹ ∈ f.R := Algebra.subset_adjoin (by simp [gens])
theorem mx : f.x ∈ f.R := Algebra.subset_adjoin (by simp [gens])
theorem mu : f.u ∈ f.R := Algebra.subset_adjoin (by simp [gens])
theorem mt : f.t ∈ f.R := Algebra.subset_adjoin (by simp [gens])
theorem mb : f.b ∈ f.R := Algebra.subset_adjoin (by simp [gens])
theorem ms : f.s ∈ f.R := Algebra.subset_adjoin (by simp [gens])
theorem base_mem {x : Germ} (h : x ∈ base f.k) : x ∈ f.R :=
  f.R.algebraMap_mem (⟨x,h⟩ : base f.k)

structure Bounds (v : Place f.k f.G) : Prop where
  x : OrdGe v.o f.x 0
  u : OrdGe v.o f.u 0
  t : OrdGe v.o f.t 0
  b : OrdGe v.o f.b 0
  s : OrdGe v.o f.s 0

structure Fixed (v : Place f.k f.G) : Prop where
  x : v.Small f.x
  u : v.Small f.u
  t : v.Small f.t
  velocity : v.Small (f.s+2*f.b)
  quartic : v.Small (f.s^2+4)

structure Regular (v : Place f.k f.G) : Prop where
  hg : f.G ≠ 0
  ha : f.α ≠ 0
  norm : f.c^2 = f.G⁻¹*(f.u^2+f.t^2)
  dg : derivative ℂ f.G = 2*f.α*f.G
  dk : f.D f.k ∈ f.R ∧ v.Small (f.D f.k)
  dc : derivative ℂ f.c ∈ f.R
  closed : ∀ a ∈ f.gens, f.D a ∈ f.R

/-- Precisely the local objects used in the two opposite-rate tests. -/
structure Axis (v : Place f.k f.G) (A : Subalgebra ℂ Germ) where
  δ : Derivation ℂ A A
  P : Ideal A
  center : ∀ a, a ∈ P ↔ v.Small a.val
  m : A
  mval : m.val = f.G⁻¹
  e : A
  eval : e.val = f.c
  r : A
  rval : r.val = derivative ℂ f.c - 2
  low : r ∈ P
  diff : ∀ a, (δ a).val = f.D a.val
  fixed : ∀ a, δ a ∈ P
  power : ∃ n : ℕ, P^n ≤ Ideal.span {m}

variable {f} {v w : Place f.k f.G}

theorem inv_small (hg : f.G ≠ 0) : v.Small f.G⁻¹ :=
  .inr (by rw [v.order.inv hg,v.pole]; norm_num)

theorem Regular.small (h : f.Regular v) (q : f.Bounds w) : w.Small f.c := by
  apply Place.Small.square
  rw [h.norm,mul_comm]
  exact (inv_small h.hg).scale (w.order.ge_add
    (by simpa using w.order.ge_pow q.u 2) (by simpa using w.order.ge_pow q.t 2))

theorem Regular.bounded (h : f.Regular v) (q : f.Bounds w) :
    ∀ a ∈ f.R, OrdGe w.o a 0 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    simp only [gens,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.small q).bounded
    · exact (inv_small h.hg).bounded
    · exact q.x
    · exact q.u
    · exact q.t
    · exact q.b
    exact q.s
  | algebraMap a => exact w.bounded a.property
  | add _ _ _ _ g l => exact w.order.ge_add g l
  | mul _ _ _ _ g l => simpa only [add_zero] using w.order.ge_mul g l

theorem Fixed.residue (p : f.Fixed w) (h : f.Regular v) (q : f.Bounds w) :
    ∀ a ∈ f.R, ∃ y ∈ base f.k, w.Small (a-y) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have sq : w.Small (1+f.b^2) := by
    have d := p.velocity.scale (w.order.ge_sub q.s (w.order.ge_add q.b q.b))
    rw [← two_mul] at d
    have e := (p.quartic.sub d).times (4:Germ)⁻¹ (inv_mem (ofNat_mem _ _))
    convert e using 1
    ring
  obtain ⟨j,_,hj⟩ := Place.root sq
  let z := algebraMap ℂ Germ (-j)
  have hz : z ∈ base f.k := (base _).algebraMap_mem _
  have small : w.Small (f.b-z) := hj
  have ss := p.velocity.sub small.two
  rw [show f.s+2*f.b-2*(f.b-z) = f.s- - (2*z) by ring] at ss
  have zero {a} (s : w.Small a) : ∃ y ∈ base f.k, w.Small (a-y) :=
    ⟨0,zero_mem _,by rwa [sub_zero]⟩
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    simp only [gens,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact zero (h.small q)
    · exact zero (inv_small h.hg)
    · exact zero p.x
    · exact zero p.u
    · exact zero p.t
    · exact ⟨z,hz,small⟩
    exact ⟨_,neg_mem (mul_mem (ofNat_mem _ 2) hz),ss⟩
  | algebraMap a => exact ⟨_,a.property,.inl (sub_self _)⟩
  | add a b _ _ ha hb =>
    obtain ⟨x,hx,sx⟩ := ha
    obtain ⟨y,hy,sy⟩ := hb
    exact ⟨x+y,add_mem hx hy,by rw [add_sub_add_comm];exact sx.add sy⟩
  | mul a b ma _ ha hb =>
    obtain ⟨x,hx,sx⟩ := ha
    obtain ⟨y,hy,sy⟩ := hb
    refine ⟨x*y,mul_mem hx hy,?_⟩
    rw [show a*b-x*y = a*(b-y)+y*(a-x) by ring]
    exact (sy.scale (h.bounded q _ ma)).add (sx.times _ hy)

theorem Regular.on_base (h : f.Regular v) : ∀ a ∈ base f.k, f.D a ∈ f.R ∧ v.Small (f.D a) := by
  have scale {x y} (hx : x ∈ base f.k) (hy : y ∈ f.R ∧ v.Small y) :
      x*y ∈ f.R ∧ v.Small (x*y) := ⟨mul_mem (f.base_mem hx) hy.1,hy.2.times _ hx⟩
  intro a ha
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact h.dk
  | algebraMap c => rw [f.D.map_algebraMap]; exact ⟨zero_mem _,.inl rfl⟩
  | add x y _ _ hx hy =>
    rw [map_add]
    exact ⟨add_mem hx.1 hy.1,hx.2.add hy.2⟩
  | mul x y mx my hx hy =>
    rw [f.D.leibniz,smul_eq_mul,smul_eq_mul]
    exact ⟨add_mem (scale mx hy).1 (scale my hx).1,(scale mx hy).2.add (scale my hx).2⟩
  | inv x mx hx =>
    rw [f.D.leibniz_inv,smul_eq_mul]
    exact scale (neg_mem (pow_mem (inv_mem mx) _)) hx

theorem Regular.stable (h : f.Regular v) : ∀ a ∈ f.R, f.D a ∈ f.R := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h.closed x hx
  | algebraMap a => exact (h.on_base _ a.property).1
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y mx my hx hy =>
    rw [f.D.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem mx hy) (mul_mem my hx)

theorem inv_derivative (x : Germ) : derivative ℂ x⁻¹ = -x⁻¹^2*derivative ℂ x := by
  simpa only [relative_apply,div_one,smul_eq_mul] using (relative 1).leibniz_inv x

theorem dm (ha : f.α ≠ 0) (hg : f.G ≠ 0) (dg : derivative ℂ f.G = 2*f.α*f.G) :
    f.D f.G⁻¹ = -2*f.G⁻¹ := by
  rw [f.apply,inv_derivative,dg,c]
  field_simp

theorem db (f : Frame) : f.D f.b = f.s + derivative ℂ f.c*f.b := by
  rw [b,f.D.leibniz,smul_eq_mul,smul_eq_mul,f.apply,f.apply,s]
  ring

/-- At every prime of the norm section specializing to this point
it suffices to recover the three zero coordinates and the two vertical
equations. The residue of Dc follows from the velocity of b. -/
theorem Regular.axis (h : f.Regular v) (q : f.Bounds v) (hb : ¬ v.Small f.b)
    (test : ∀ w, f.Bounds w → ¬ w.Small f.b → f.Fixed w) :
    ∃ (B : Subalgebra ℂ Germ) (_ : IsNoetherianRing B), Nonempty (f.Axis v B) := by
  have res (w : Place f.k f.G) (g : Through f.R v w) : ∀ a ∈ f.R, ∃ y ∈ base f.k, w.Small (a-y) := by
    have r : f.Bounds w := ⟨g.bounded _ f.mx,g.bounded _ f.mu,g.bounded _ f.mt,
      g.bounded _ f.mb,g.bounded _ f.ms⟩
    exact (test w r (_root_.mt (g.through _ f.mb) hb)).residue h r
  let _ : Algebra.FiniteType (base f.k) f.R := Algebra.FiniteType.adjoin_of_finite
    (by simp [gens] : f.gens.Finite)
  obtain ⟨B,hB,P,m,le,hm,hp,pw,hs⟩ := localize h.hg f.mm (h.bounded q) res f.D
    h.stable (dm h.ha h.hg h.dg) (fun _ hx => (h.on_base _ hx).2)
  let δ := EndPoint.restrict (A := B) (EndPoint.laws f.D) (fun _ hx => (hs _ hx).1)
  have low : v.Small (derivative ℂ f.c-2) := by
    have s := (hs _ (le f.mb)).2
    rw [db] at s
    have diff := s.sub (test v q hb).velocity
    rw [show f.s+derivative ℂ f.c*f.b-(f.s+2*f.b) = (derivative ℂ f.c-2)*f.b by ring] at diff
    exact diff.prime.resolve_right hb
  let r : B := ⟨_,sub_mem (le h.dc) (ofNat_mem _ 2)⟩
  exact ⟨B,hB,⟨⟨δ,P,hp,m,hm,⟨_,le f.mc⟩,rfl,r,rfl,(hp r).mpr low,
    fun _ => rfl,fun x => (hp _).mpr (hs _ x.property).2,pw⟩⟩⟩

theorem Axis.exclude {A : Subalgebra ℂ Germ} [IsNoetherianRing A]
    (a : f.Axis v A) (h : f.Regular v) : False := by
  have hm : a.δ a.m = -2*a.m := by
    apply Subtype.ext
    rw [a.diff,Subalgebra.coe_mul,Subalgebra.coe_neg,a.mval]
    exact dm h.ha h.hg h.dg
  have he : a.δ a.e = (2+a.r)*a.e := by
    apply Subtype.ext
    rw [a.diff,Subalgebra.coe_mul,Subalgebra.coe_add,a.eval,a.rval,f.apply]
    change _ = ((2:Germ)+_)*f.c
    ring
  have mn : a.m ≠ 0 := fun e => inv_ne_zero h.hg (a.mval.symm.trans (congrArg Subtype.val e))
  have en : a.e ≠ 0 := fun e => inv_ne_zero h.ha (a.eval.symm.trans (congrArg Subtype.val e))
  have pm : a.m ∈ a.P := (a.center a.m).mpr (by rw [a.mval]; exact inv_small h.hg)
  have pn : a.P ≠ ⊤ := by
    intro ht
    have h₁ : v.Small 1 := (a.center 1).mp (by rw [ht];trivial)
    exact one_ne_zero (h₁.unique (one_mem _))
  obtain ⟨n,hn⟩ := a.power
  exact Opposite.impossible (A := A) hm mn pm pn a.fixed hn he a.low en

end Frame
end
end QS.FixedVertical
