module

public import QS.Proofs.AlgIsotropicSection
public import QS.Proofs.AlgIsotropicLinear
public import QS.Lib.AlgIsotropicEuler
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A positive arc on the section through the tilted equilibrium.
Use c of rate 2 to force a positive direction. The only possible positive
eigenvectors must move at least one of the multiplicative coordinates. -/

@[expose] public section

namespace QS.Isotropic

open AngularHOne ParticularAlg.Fast.Branch ParticularAlg.Fast.Branch.Signed
  ParticularAlg.Fast.Branch.Signed.StarSeries PressurePlace SeriesJet

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Frame A} {D : Derivation ℂ A A}
  {d h : ℂ} {χ : A →ₐ[ℂ] ℂ}

theorem Point.stationary (g : Point p χ) (e : Motion p D d) : ∀ a, χ (D a) = 0 := by
  have ht : p.tilt ≤ RingHom.ker χ := by
    refine Ideal.span_le.mpr ?_
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [RingHom.mem_ker,map_ofNat,g.x,g.t,g.a,g.b,g.s,g.y,g.c]
  have eq {a b} (r : p.reduce a = p.reduce b) : χ a = χ b := by
    rw [← sub_eq_zero,← map_sub] at r ⊢
    exact ht (Ideal.Quotient.eq_zero_iff_mem.mp r)
  apply e.gen.induct
  · intro c; rw [D.map_algebraMap,map_zero]
  · intro x y a b; rw [map_add,map_add,a,b,add_zero]
  · intro x y a b; rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,a,b]; ring
  · rw [eq (show p.reduce (D p.x) = p.reduce ((p.x+2)*p.x) by
      rw [e.core.dx,map_mul,map_add,map_ofNat])]
    norm_num [map_ofNat,g.x]
  · norm_num [e.core.dt,g.t]
  · rw [eq (show p.reduce (D p.a) = p.reduce (2*p.a*(1-p.a)) by
      rw [e.core.q,map_mul,map_mul,map_sub,map_one,map_ofNat])]
    norm_num [g.a]
  · norm_num [e.core.db,Frame.L,map_ofNat,g.t,g.a,g.b,g.s]
  · rw [eq (show p.reduce (D p.s) = p.reduce (-8*p.a^2*(1-p.a)) by
      rw [e.core.s,map_mul,map_mul,map_sub,map_one,map_pow,map_neg,map_ofNat])]
    norm_num [g.a]
  · simp [e.core.dy,g.y]
  · simp [e.core.dc,g.c]
  simp [e.core.dl,g.l]

theorem finite [Algebra.FiniteType ℂ A] (χ : A →ₐ[ℂ] ℂ) (n : ℕ) :
    FiniteDimensional ℂ (A ⧸ (RingHom.ker χ)^n) := by
  apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
  refine ⟨⟨?_⟩,inferInstance⟩
  intro z
  let I := RingHom.ker χ
  let q := Ideal.Quotient.mkₐ ℂ (I^n)
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (I^n) z
  have hx : x-algebraMap ℂ A (χ x) ∈ I := by
    rw [RingHom.mem_ker,map_sub,χ.commutes]; exact sub_self _
  have he : q ((x-algebraMap ℂ A (χ x))^n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx n)
  refine ⟨(Polynomial.X-Polynomial.C (χ x))^n,(Polynomial.monic_X_sub_C _).pow _,?_⟩
  rw [← Polynomial.aeval_def,map_pow,map_sub,Polynomial.aeval_X,Polynomial.aeval_C]
  rwa [map_pow,map_sub,q.commutes] at he

namespace Point

variable [Algebra.FiniteType ℂ A] (g : Point p χ) (e : Motion p D d)

def fixed : Fixed A where
  m := RingHom.ker χ
  D := D
  stable := fun a _ => g.stationary e a
  residue := fun a => ⟨χ a,by rw [RingHom.mem_ker,map_sub,χ.commutes]; exact sub_self _⟩
  finite := finite χ

def rise : (g.fixed e).Rising where
  proper := (RingHom.ker_isPrime χ).ne_top
  f := p.c
  nonzero := e.cn
  g := -p.L
  a := 2
  pos := by norm_num
  diff := e.core.dc
  value := by
    change χ (_ - _) = 0
    rw [map_sub,map_neg,Frame.L,map_sub,map_mul,g.a,g.b,g.t,χ.commutes]
    change -(1-(3:ℂ)*1)-2 = 0
    norm_num

end Point

variable {q : Fixed A} {r : ℂ}

structure Tangent (q : Fixed A) (χ : A →ₐ[ℂ] ℂ) (r : ℂ) extends q.Vector r where
  pos : 0 < r.re
  m : q.m = RingHom.ker χ

namespace Tangent

variable (v : Tangent q χ r)

theorem scalar (c : ℂ) : v.L (algebraMap ℂ A c) = 0 := by
  have hr : r ≠ 0 := fun h => by simpa [h] using v.pos
  have e := v.eigen (algebraMap ℂ A c)
  rw [q.D.map_algebraMap,map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hr

theorem prod (x y : A) : v.L (x*y) = χ x * v.L y + χ y * v.L x := by
  have hx (z : A) : z-algebraMap ℂ A (χ z) ∈ q.m := by
    rw [v.m,RingHom.mem_ker,map_sub,χ.commutes]; exact sub_self _
  have he := v.zero _ (by rw [pow_two]; exact Ideal.mul_mem_mul (hx x) (hx y))
  rw [show (x-algebraMap ℂ A (χ x)) * (y-algebraMap ℂ A (χ y)) =
    x*y - χ x • y - χ y • x + algebraMap ℂ A (χ x*χ y) by
      rw [map_mul,Algebra.smul_def,Algebra.smul_def]; ring,
    map_add,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,v.scalar,add_zero] at he
  rw [← sub_add_eq_sub_sub,sub_eq_zero] at he
  exact he

theorem eval (u : ℕ → A) (f : Formula) :
    χ (f.val u) = f.val (χ ∘ u) ∧ v.L (f.val u) = variation (χ ∘ u) (v.L ∘ u) f := by
  induction f with
  | c z =>
    simp only [Formula.val,map_intCast,variation,true_and]
    simpa only [map_intCast] using v.scalar z
  | x i => exact ⟨rfl,rfl⟩
  | add s t hs ht => simp only [Formula.val,variation,map_add,hs,ht,and_self]
  | mul s t hs ht => simp only [Formula.val,variation,map_mul,v.prod,hs,ht,and_self]

theorem cut_zero (g : Point p χ) (hc : v.L p.c = 0) (hl : v.L p.l = 0)
    {x : A} (hz : π p x = 0) : v.L x = 0 := by
  have he : x ∈ Ideal.span ({p.c,p.l} : Set A) := Ideal.Quotient.eq_zero_iff_mem.mp hz
  clear hz
  suffices v.L x = 0 ∧ χ x = 0 from this.1
  induction he using Submodule.span_induction with
  | mem z hz =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact ⟨hc,g.c⟩
    exact ⟨hl,g.l⟩
  | zero => simp
  | add _ _ _ _ a b => simp [a,b]
  | smul a x _ f => rw [smul_eq_mul,v.prod,map_mul]; simp [f]

theorem shape (g : Point p χ) (d h : ℂ) : χ ∘ coords p d h = origin d h := by
  funext i
  by_cases hi : i < 7
  · interval_cases i <;> simp only [Function.comp_apply,coords,origin,args,g.x,g.t,g.a,
      g.b,g.s,g.y,χ.commutes]; rfl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
  rw [Nat.add_comm]; exact χ.commutes _

theorem exclude (g : Point p χ) (e : System p q.D d h)
    (hc : v.L p.c = 0) (hl : v.L p.l = 0)
    (ht : v.L p.t = 0) (hy : v.L p.y = 0) : False := by
  let z := coords p d h
  let w := v.L ∘ z
  have hw (i) (hi : i < 6) : variation (origin d h) w (velocity i) = 32*r*w i := by
    have H := v.cut_zero g hc hl (show π p ((velocity i).val z-32*q.D (z i)) = 0 by
      rw [map_sub,map_mul,map_ofNat,e.velocity_eq h i hi,sub_self])
    rw [map_sub,sub_eq_zero,(v.eval z _).2,show χ ∘ z = origin d h from shape g _ _,
      ← map_ofNat (algebraMap ℂ A) 32,← Algebra.smul_def,map_smul,v.eigen,
      smul_eq_mul] at H
    exact H.trans (mul_assoc _ _ _).symm
  have b := block _ _ w hw ht hy
  have vals : w 0 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 := by
    by_cases h₁ : r = 12
    · rw [show r = ((12:ℕ):ℂ) by simpa using h₁] at b
      exact b.natural
    have hn (i : ℕ) : r+(i:ℂ) ≠ 0 := by
      intro he
      have hh := congrArg Complex.re he
      rw [Complex.add_re,Complex.natCast_re,Complex.zero_re] at hh
      exact (add_pos_of_pos_of_nonneg v.pos (Nat.cast_nonneg i)).ne' hh
    apply b.observed (by simpa using hn 2) (by simpa using hn 1)
    have rr : χ (rate p) = 12 := by norm_num [rate,Frame.L,map_ofNat,g.x,g.a,g.b,g.t]
    have zero : χ (pressure p d h) = 0 := by
      have hh := g.stationary e.toMotion (pressure p d h)
      have hs := kill χ g.c g.l (show π p (q.D (pressure p d h) - rate p*pressure p d h) = 0 by
        rw [map_sub,e.pressure_eq,sub_self])
      rw [map_sub,hh,map_mul,rr] at hs
      linear_combination -hs/12
    have z₁ := v.cut_zero g hc hl
      (show π p (q.D (pressure p d h) - rate p*pressure p d h) = 0 by
        rw [map_sub,e.pressure_eq,sub_self])
    rw [map_sub,v.eigen,v.prod,rr,zero,zero_mul,add_zero,← sub_mul] at z₁
    have z₂ := (mul_eq_zero.mp z₁).resolve_left (sub_ne_zero.mpr h₁)
    change v.L (rForm.val z) = 0 at z₂
    rw [(v.eval z _).2,show χ ∘ z = origin d h from shape g _ _,
      linear_pressure d h w ht hy] at z₂
    exact (mul_eq_zero.mp z₂).resolve_left (by norm_num)
  apply v.ne
  apply LinearMap.ext
  exact e.gen.induct (fun a => v.L a = 0) v.scalar
    (fun x y hx hy => by rw [map_add,hx,hy,add_zero])
    (fun x y hx hy => by rw [v.prod,hx,hy,mul_zero,mul_zero,add_zero])
    vals.1 ht vals.2.1 vals.2.2.1 vals.2.2.2 hy hc hl

end Tangent

theorem logs {q : Fixed A} {r : ℂ} (e : System p q.D d h)
    (g : Point p χ) (v : Tangent q χ r) :
    ∃ x ∈ q.m, ∃ b, q.D x = b*x ∧ v.L x ≠ 0 := by
  rw [v.m]
  by_contra! hh
  have hc := hh p.c g.c _ e.core.dc
  have hl := hh p.l g.l _ e.core.dl
  have hy := hh p.y g.y _ e.core.dy
  have ht := hh (p.t-1) (show χ (p.t-1) = 0 by rw [map_sub,map_one,g.t,sub_self])
    (p.b*(p.t+1)) (by rw [map_sub,q.D.map_one_eq_zero,e.core.dt]; ring)
  rw [map_sub,← map_one (algebraMap ℂ A),v.scalar,sub_zero] at ht
  exact v.exclude g e hc hl ht hy

theorem rates {q : Fixed A} (e : System p q.D d h) (g : Point p χ) (hm : q.m = RingHom.ker χ) :
    q.IntegralRates ∧ q.MultiplicativeTangents := by
  refine ⟨Fixed.rates_of_vectors χ hm ?_,fun n hn v => logs e g ⟨v,by simpa using hn,hm⟩⟩
  intro r f v
  let w : Tangent q χ r := ⟨v,f.pos,hm⟩
  have killLog {x b : A} (hx : χ x = 0) (he : q.D x = b*x)
      (hr : r - χ b ≠ 0) : w.L x = 0 := by
    have eq := w.eigen x
    rw [he,w.prod,hx,zero_mul,add_zero] at eq
    exact (mul_eq_zero.mp (show (r-χ b)*w.L x = 0 by rw [sub_mul,eq,sub_self])).resolve_left hr
  have hc := killLog g.c e.core.dc (by
    norm_num [Frame.L,map_ofNat,g.a,g.b,g.t]
    exact f.two)
  have hl := killLog g.l e.core.dl (by
    norm_num [map_ofNat,g.x]
    intro hz
    have h := congrArg Complex.re hz
    norm_num at h
    linarith [f.pos])
  have hy := killLog g.y e.core.dy (by
    norm_num [map_ofNat,g.x,g.a]
    exact f.four)
  have ht := killLog (x := p.t-1) (b := p.b*(p.t+1))
    (by rw [map_sub,map_one,g.t,sub_self]) (by rw [map_sub,q.D.map_one_eq_zero,e.core.dt]; ring)
    (by norm_num [map_ofNat,g.t,g.b]; exact f.six)
  rw [map_sub,← map_one (algebraMap ℂ A),w.scalar,sub_zero] at ht
  exact w.exclude g e hc hl ht hy

end
end QS.Isotropic
