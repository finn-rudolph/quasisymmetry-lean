module

public import QS.Lib.AlgLargeTiltFrame
public import QS.Lib.AlgLargeTiltEuler
public import QS.Proofs.AlgIsotropicArc
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The origin and the second equilibrium on H2. For −2δ all positive
tangent exponents at both points lie between one and seven. No tangent
information about the pressure equation is needed here. -/

@[expose] public section

namespace QS.LargeTilt

open ParticularAlg.Fast.Branch

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {p : Frame A} {D : Derivation ℂ A A} {d h : ℂ} {w : A} {χ : A →ₐ[ℂ] ℂ}

def Generates (p : Frame A) := p.ring = ⊤

theorem Generates.induct (gen : Generates p) (P : A → Prop)
    (scalar : ∀ c, P (algebraMap ℂ A c)) (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ x y, P x → P y → P (x*y))
    (u : P p.u) (v : P p.v) (a : P p.a) (b : P p.b) (s : P p.s)
    (y : P p.y) (c : P p.c) (l : P p.l) (x : A) : P x := by
  have hx : x ∈ Algebra.adjoin ℂ p.coords := by rw [← Frame.ring,gen]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    simp only [Frame.coords,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  | algebraMap z => exact scalar z
  | add x y _ _ hx hy => exact add x y hx hy
  | mul x y _ _ hx hy => exact mul x y hx hy

theorem kill {B : Type} [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (hc : f p.c = 0) (hl : f p.l = 0) {x : A} (hx : x ∈ p.cut) : f x = 0 := by
  have e : p.cut ≤ RingHom.ker f := by
    refine Ideal.span_le.mpr ?_
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact hc
    exact hl
  exact e hx

structure Site (p : Frame A) (d : ℂ) (χ : A →ₐ[ℂ] ℂ) : Prop where
  u : χ p.u = 0
  v : χ p.v = 0
  c : χ p.c = 0
  l : χ p.l = 0
  s : χ p.s = χ p.b
  shape : (χ p.a = 0 ∧ χ p.b = 0 ∧ χ p.y = 0) ∨
    (χ p.a = -1 ∧ χ p.b^2 = -1 ∧ d*χ p.y = -12)

namespace Site

variable (g : Site p d χ) (e : System p D d h w) (gen : Generates p)

include g e gen in
theorem stationary : ∀ x, χ (D x) = 0 := by
  have eq {x y : A} (h : x-y ∈ p.cut) : χ x = χ y := by
    rw [← sub_eq_zero,← map_sub]; exact kill χ g.c g.l h
  have hd : χ (algebraMap ℂ A d) = d := χ.commutes d
  apply gen.induct
  · intro c; rw [D.map_algebraMap,map_zero]
  · intro x y a b; rw [map_add,map_add,a,b,add_zero]
  · intro x y a b; rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,a,b]; ring
  · simp [eq e.du,g.u,g.v]
  · simp [eq e.dv,g.u,g.v]
  · have z := eq e.da
    simp only [Frame.radial,map_mul,map_add,map_sub,map_ofNat,hd,g.u,g.v] at z
    rcases g.shape with ⟨a,_,y⟩|⟨a,_,r⟩
    · rw [a,y] at z; linear_combination z/8
    rw [a] at z
    linear_combination z/8-r/8
  · rw [eq e.db,map_sub,g.s,sub_self]
  · have z := eq e.ds
    simp only [Frame.spin,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,hd,g.u,g.v,g.s,
      zero_mul,mul_zero,zero_add,add_zero,sub_zero] at z
    rcases g.shape with ⟨a,b,y⟩|⟨a,_,r⟩
    · rw [a,b,y] at z; linear_combination z/32
    rw [a] at z
    linear_combination z/32 + χ p.b*r/4
  · rcases g.shape with ⟨_,_,y⟩|⟨a,_,_⟩ <;> simp [e.dy,g.u, *]
  · obtain ⟨r,hr,_⟩ := e.dc
    rw [hr,map_mul,g.c,mul_zero]
  rw [e.dl,map_mul,g.l,mul_zero]

variable [Algebra.FiniteType ℂ A]

def fixed (g : Site p d χ) (e : System p D d h w) (gen : Generates p) : Fixed A where
  m := RingHom.ker χ
  D := (-2:ℂ) • D
  stable := by
    intro x _
    change χ ((-2:ℂ) • D x) = 0
    rw [map_smul,g.stationary e gen,smul_zero]
  residue := fun x => ⟨χ x,by rw [RingHom.mem_ker,map_sub,χ.commutes]; exact sub_self _⟩
  finite := Isotropic.finite χ

def rise (g : Site p d χ) (e : System p D d h w) (gen : Generates p)
    (cn : p.c ≠ 0) : (g.fixed e gen).Rising where
  proper := (RingHom.ker_isPrime χ).ne_top
  f := p.c
  nonzero := cn
  g := 2*e.dc.choose
  a := 2
  pos := by norm_num
  diff := by
    change (-2:ℂ) • D p.c = _
    conv_lhs => rw [e.dc.choose_spec.1]
    rw [Algebra.smul_def,map_neg,map_ofNat]
    ring
  value := by
    have hr := kill χ g.c g.l e.dc.choose_spec.2
    rw [map_sub,map_one,sub_eq_zero] at hr
    change χ (2*e.dc.choose-algebraMap ℂ A 2) = 0
    rw [map_sub,map_mul,map_ofNat,hr,χ.commutes,mul_one]
    exact sub_self _

end Site

namespace Linear

variable {q : Fixed A} {t : ℂ} (v : Isotropic.Tangent q χ t)

include v in
theorem num (n : ℕ) : v.L n = 0 := by simpa only [map_natCast] using v.scalar n

include v in
theorem cut (hc : χ p.c = 0) (hl : χ p.l = 0)
    (vc : v.L p.c = 0) (vl : v.L p.l = 0) {x : A} (hx : x ∈ p.cut) : v.L x = 0 := by
  suffices v.L x = 0 ∧ χ x = 0 from this.1
  unfold Frame.cut at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact ⟨vc,hc⟩
    exact ⟨vl,hl⟩
  | zero => simp
  | add _ _ _ _ a b => simp [a,b]
  | smul a x _ f => rw [smul_eq_mul,v.prod,map_mul]; simp [f]

private theorem pair {x y a b c e : ℂ} (h₁ : a*x+b*y = 0) (h₂ : c*x+e*y = 0)
    (ne : a*e-b*c ≠ 0) : x = 0 ∧ y = 0 := by
  constructor
  · exact (mul_eq_zero.mp (show (a*e-b*c)*x = 0 by linear_combination e*h₁-b*h₂)).resolve_left ne
  exact (mul_eq_zero.mp (show (a*e-b*c)*y = 0 by linear_combination a*h₂-c*h₁)).resolve_left ne

def Avoid (t : ℂ) := ∀ n : ℕ, 1 ≤ n → n ≤ 7 → t ≠ n

private theorem plus (a : ℕ) (ht : 0 < t.re) : t + a ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [Complex.add_re,Complex.natCast_re,Complex.zero_re] at he
  exact (add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg a)).ne' he

private theorem detUV (g : Site p d χ) (f : Avoid t) :
    (t+2*χ p.a-2)*(t+2*χ p.a-2)-(-2*χ p.b)*(2*χ p.b) ≠ 0 := by
  rcases g.shape with ⟨a,b,_⟩|⟨a,b,_⟩
  · rw [a,b]
    convert mul_ne_zero (sub_ne_zero.mpr (f 2 (by decide) (by decide)))
      (sub_ne_zero.mpr (f 2 (by decide) (by decide))) using 1
    push_cast; ring
  rw [a,show (t+2*(-1)-2)*(t+2*(-1)-2)-(-2*χ p.b)*(2*χ p.b) =
    (t-(2:ℕ))*(t-(6:ℕ)) by push_cast; linear_combination 4*b]
  exact mul_ne_zero (sub_ne_zero.mpr (f 2 (by decide) (by decide)))
    (sub_ne_zero.mpr (f 6 (by decide) (by decide)))

private theorem detAY (g : Site p d χ) (f : Avoid t) (ht : 0 < t.re) :
    (t-1-8*χ p.a)*(t-4-4*χ p.a)-(-d/4)*(-4*χ p.y) ≠ 0 := by
  rcases g.shape with ⟨a,_,y⟩|⟨a,_,r⟩
  · rw [a,y]
    convert mul_ne_zero (sub_ne_zero.mpr (f 1 (by decide) (by decide)))
      (sub_ne_zero.mpr (f 4 (by decide) (by decide))) using 1
    push_cast; ring
  rw [a]
  convert mul_ne_zero (plus 3 ht) (plus 4 ht) using 1
  push_cast
  linear_combination -r

private theorem detBS (g : Site p d χ) (f : Avoid t) (ht : 0 < t.re) :
    (t-2)*(t-9-8*χ p.a)-2*(-12*χ p.a-5+d*χ p.y/2) ≠ 0 := by
  rcases g.shape with ⟨a,_,y⟩|⟨a,_,r⟩
  · rw [a,y]
    convert mul_ne_zero (sub_ne_zero.mpr (f 4 (by decide) (by decide)))
      (sub_ne_zero.mpr (f 7 (by decide) (by decide))) using 1
    push_cast; ring
  rw [a]
  convert mul_ne_zero (show t ≠ 0 from fun e => by simp [e] at ht)
    (sub_ne_zero.mpr (f 3 (by decide) (by decide))) using 1
  push_cast
  linear_combination -r

include v in
theorem ofNat (n : ℕ) [n.AtLeastTwo] : v.L (OfNat.ofNat n) = 0 := by
  simpa only [Nat.cast_ofNat] using num v (OfNat.ofNat n)

include v in
theorem one : v.L 1 = 0 := by simpa using v.scalar 1

variable (f : Avoid t) (g : Site p d χ) (e : System p D d h w)
    (diff : ∀ x, -2*v.L (D x) = t*v.L x)

include v f g e diff in
theorem vanish : v.L p.c = 0 ∧ v.L p.l = 0 := by
  obtain ⟨r,hr,hr'⟩ := e.dc
  have he := kill χ g.c g.l hr'
  rw [map_sub,map_one,sub_eq_zero] at he
  have c := diff p.c
  have l := diff p.l
  rw [hr,v.prod,map_neg,he,g.c] at c
  rw [e.dl,v.prod,g.l,map_mul,map_sub,map_one,g.u,map_ofNat] at l
  exact ⟨(mul_eq_zero.mp (show (t-(2:ℕ))*v.L p.c = 0 by push_cast; linear_combination -c)).resolve_left
    (sub_ne_zero.mpr (f 2 (by decide) (by decide))),
    (mul_eq_zero.mp (show (t+(4:ℕ))*v.L p.l = 0 by push_cast; linear_combination -l)).resolve_left
    (plus _ v.pos)⟩

include v f g e diff in
theorem uv : v.L p.u = 0 ∧ v.L p.v = 0 := by
  obtain ⟨c,l⟩ := vanish v f g e diff
  have h₁ := cut v g.c g.l c l e.du
  have h₂ := cut v g.c g.l c l e.dv
  simp only [map_sub,map_add,v.prod,g.u,g.v,map_one,zero_mul,add_zero] at h₁ h₂
  apply pair _ _ (detUV g f)
  · linear_combination -(diff p.u)-2*h₁
  linear_combination -(diff p.v)-2*h₂

include v f g e diff in
theorem ay : v.L p.a = 0 ∧ v.L p.y = 0 := by
  obtain ⟨c,l⟩ := vanish v f g e diff
  obtain ⟨u,v'⟩ := uv v f g e diff
  have h₁ := cut v g.c g.l c l e.da
  have h₂ := diff p.y
  have hd : χ (algebraMap ℂ A d) = d := χ.commutes d
  rw [e.dy] at h₂
  simp only [Frame.radial,map_sub,map_add,v.prod,map_mul,g.u,g.v,u,v',map_one,one v,
    map_ofNat,ofNat v,hd,Isotropic.Tangent.scalar,zero_mul,mul_zero,add_zero,zero_add,sub_zero]
    at h₁ h₂
  apply pair _ _ (detAY g f v.pos)
  · linear_combination -(diff p.a)-h₁/4
  linear_combination -h₂

include v f g e diff in
theorem bs : v.L p.b = 0 ∧ v.L p.s = 0 := by
  obtain ⟨c,l⟩ := vanish v f g e diff
  obtain ⟨u,v'⟩ := uv v f g e diff
  obtain ⟨a,y⟩ := ay v f g e diff
  have h₁ := cut v g.c g.l c l e.db
  have h₂ := cut v g.c g.l c l e.ds
  have hd : χ (algebraMap ℂ A d) = d := χ.commutes d
  rw [map_sub,map_sub] at h₁
  simp only [Frame.spin,sq,map_sub,map_add,map_neg,v.prod,map_mul,g.u,g.v,u,v',a,y,
    map_ofNat,ofNat v,hd,Isotropic.Tangent.scalar,zero_mul,mul_zero,add_zero,zero_add,sub_zero,
    neg_zero] at h₂
  apply pair _ _ (detBS g f v.pos)
  · linear_combination -(diff p.b)-2*h₁
  linear_combination -(diff p.s)-h₂/16

include v f g e diff in
theorem exclude (gen : Generates p) : False := by
  obtain ⟨c,l⟩ := vanish v f g e diff
  obtain ⟨u,v'⟩ := uv v f g e diff
  obtain ⟨a,y⟩ := ay v f g e diff
  obtain ⟨b,s⟩ := bs v f g e diff
  apply v.ne
  apply LinearMap.ext
  exact gen.induct (fun x => v.L x = 0) v.scalar
    (fun x y hx hy => by rw [map_add,hx,hy,add_zero])
    (fun x y hx hy => by rw [v.prod,hx,hy,mul_zero,mul_zero,add_zero])
    u v' a b s y c l

end Linear

namespace Site

variable [Algebra.FiniteType ℂ A] (g : Site p d χ) (e : System p D d h w) (gen : Generates p)

theorem no_tangent {t : ℂ} (ht : 0 < t.re) (f : Linear.Avoid t)
    (z : (g.fixed e gen).Vector t) : False := by
  let v : Isotropic.Tangent (g.fixed e gen) χ t := ⟨z,ht,rfl⟩
  apply Linear.exclude v f g e _ gen
  intro x
  have hz : v.L ((-2:ℂ) • D x) = t*v.L x := v.eigen x
  rwa [map_smul,smul_eq_mul] at hz

theorem arc [IsDomain A] (cn : p.c ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), Nonempty ((g.fixed e gen).Arc K) := by
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A
  have hr : (g.fixed e gen).IntegralRates := by
    refine Fixed.rates_of_vectors χ rfl (fun t ht => g.no_tangent e gen ht.pos ?_)
    exact fun i hi _ => ht.excludes i hi
  refine Fixed.euler_arc hr (g.rise e gen cn) (N := 7) ?_
  intro n hn
  apply g.no_tangent e gen (by simpa using (show 0 < n by omega))
  intro i _ hi
  exact Nat.cast_injective.ne (show n ≠ i by omega)

end Site

end
end QS.LargeTilt
