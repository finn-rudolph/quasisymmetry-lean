module

public import QS.Proofs.TransverseCenterStar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The common pressure equation on x = 0. Use the derivative of the polynomial part of R to
remove its W coordinate. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] (w : Chart A) (D : Derivation ℂ A A)

def factorA :=
  let t := w.t
  let a := w.a
  let b := w.b
  let s := w.s
  let y := w.y
  2*(32*a^3 + 4*a^2*y - 8*a^2 - 4*a*b*t*y + 88*a*b*t - 6*a*t^2*y - 128*a*t^2 +
    2*a*y - 8*b^2 - 14*b*t*y - 208*b*t + 2*s*t*y + 56*s*t + 112*t^2 + y^2 + 48*y + 176)

def factorS := 12*w.b-4*w.s-3*w.t*w.y-64*w.t
def factorQ := -(4*w.b*w.t+w.y+16)
def factorB := 2*(w.b-2*w.t)
def factorR := -8*(w.b-2*w.t)*w.b+w.y*((3*w.y+8)*w.t^2-2*(w.y+4))

def pressure := w.factorA*w.errA+w.factorS*w.errS+w.factorQ*w.errQ
def speedP := 4-2*w.a-4*w.rate

def Third := w.AxisIdeal (D w.pressure-w.speedP*w.pressure)

variable {w D} {χ : A →ₐ[ℂ] ℂ}

theorem Third.middle (r : w.Third D) (f : w.Rules D) : w.Middle D := by
  intro χ z v g _ _ _ ht ha hy
  have e : w.Site χ := .inr (.inr (.inr (.inl g)))
  have hp := v.axis e f r
  have hr : χ w.speedP = 6 := by norm_num [speedP,rate,map_ofNat,g.a,g.b,g.t]
  have hz : χ w.pressure = 0 := by
    simp only [pressure,e.err,errS,errQ,factorS,factorQ,map_sub,map_neg,map_add,
      map_pow,map_mul,map_ofNat,g.t,g.b,g.s,g.y]
    ring
  rw [map_sub,v.diff,v.prod,hz,hr] at hp
  have H := (mul_eq_zero.mp (show (z-6)*v.L w.pressure = 0 by linear_combination hp)).resolve_left
    v.bad.six
  have a : v.L w.errA = 0 := by rw [errA,map_add,v.prod,v.num,hy,ha]; ring
  rw [pressure,map_add,map_add,v.prod,a,e.err] at H
  simp only [factorS,factorQ,errS,errQ,pow_two,v.prod,map_sub,map_add,map_neg,map_mul,map_ofNat,
    g.t,g.y,g.b,g.s,hy,ht,v.num] at H
  linear_combination -H/16

theorem Rules.conic (f : w.Rules D) :
    w.AxisIdeal (D w.errQ-(w.speedS*w.errQ+w.factorB*w.errS+w.factorR*w.errA)) := by
  refine ⟨4*w.y*((3*w.y+8)*w.t^2-2*(w.y+4)),0,0,?_⟩
  have h := QS.ParticularAlg.Fast.Branch.Signed.quad_rule D w.x w.t w.a w.b w.s w.y f.dt f.db f.dy
  unfold errQ speedS factorB errS factorR errA
  rw [h]; ring

namespace Trace

variable {K : Type} [Field K] [Algebra ℂ K] (p : Trace w D χ K)
    (f : w.Rules D) (hx : p.φ w.x = 0)

structure Before (n : ℕ) : Prop where
  a : ∀ i < n, p.coeff i w.errA = 0
  s : ∀ i < n, p.coeff i w.errS = 0
  q : ∀ i < n, p.coeff i w.errQ = 0

theorem add (n : ℕ) (u v : A) : p.coeff n (u+v) = p.coeff n u+p.coeff n v := by
  rw [coeff,map_add,map_add]; rfl

theorem sub (n : ℕ) (u v : A) : p.coeff n (u-v) = p.coeff n u-p.coeff n v := by
  rw [coeff,map_sub,map_sub]; rfl

theorem num (k : ℕ) [k.AtLeastTwo] (i : ℕ) (hi : 0 < i) :
    p.coeff i (OfNat.ofNat k) = 0 := by
  rw [coeff,← map_ofNat (algebraMap ℂ A) k,p.φ.commutes,PowerSeries.algebraMap_apply,
    PowerSeries.coeff_C,ite_eq_right hi.ne']

theorem scale (k : ℕ) [k.AtLeastTwo] (i : ℕ) (u : A) :
    p.coeff i (OfNat.ofNat k*u) = OfNat.ofNat k*p.coeff i u := by
  rw [coeff,← map_ofNat (algebraMap ℂ A) k,map_mul,p.φ.commutes,PowerSeries.algebraMap_apply,
    PowerSeries.coeff_C_mul,map_ofNat]; rfl

include hx in
theorem onAxis {z v : A} (h : w.AxisIdeal (D z-v)) (n : ℕ) :
    (n:K)*p.coeff n z = p.coeff n v := by
  have e := p.axis hx h
  rw [map_sub,sub_eq_zero] at e
  rw [coeff,← p.deriv,e]; rfl

include f hx in
theorem leading {n : ℕ} (h : p.Before n) :
    (n:K)*p.coeff n w.errA = algebraMap ℂ K (χ w.speedA)*p.coeff n w.errA ∧
    (n:K)*p.coeff n w.errS = algebraMap ℂ K (χ w.speedS)*p.coeff n w.errS+
      algebraMap ℂ K (χ w.link)*p.coeff n w.errA ∧
    (n:K)*p.coeff n w.errQ = algebraMap ℂ K (χ w.speedS)*p.coeff n w.errQ+
      algebraMap ℂ K (χ w.factorB)*p.coeff n w.errS+algebraMap ℂ K (χ w.factorR)*p.coeff n w.errA := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  obtain ⟨ha,hs⟩ := f.core
  have a := p.axis hx ha
  have s := p.axis hx hs
  rw [map_mul,map_ofNat] at a s
  have ea := (mul_eq_zero.mp a).resolve_left (by norm_num)
  have es := (mul_eq_zero.mp s).resolve_left (by norm_num)
  rw [map_sub,sub_eq_zero] at ea es
  have q := p.onAxis hx f.conic n
  have A₀ : (n:K)*p.coeff n w.errA = p.coeff n (w.speedA*w.errA) := by
    rw [coeff,← p.deriv,ea]; rfl
  have S₀ : (n:K)*p.coeff n w.errS = p.coeff n (w.speedS*w.errS+w.link*w.errA) := by
    rw [coeff,← p.deriv,es]; rfl
  simp only [p.add,p.product _ _ h.a,p.product _ _ h.s,p.product _ _ h.q] at A₀ S₀ q
  exact ⟨A₀,S₀,q⟩

include f hx in
theorem before {n : ℕ} (a : χ w.speedA = n)
    (s : χ w.speedS = n ∨ (χ w.speedS = 0 ∧ χ w.errS = 0 ∧ χ w.errQ = 0)) :
    p.Before n := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have aux (i : ℕ) (hi : i < n) :
      p.coeff i w.errA = 0 ∧ p.coeff i w.errS = 0 ∧ p.coeff i w.errQ = 0 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have h : p.Before i :=
        ⟨fun j hj => (ih j hj (hj.trans hi)).1,fun j hj => (ih j hj (hj.trans hi)).2.1,
          fun j hj => (ih j hj (hj.trans hi)).2.2⟩
      obtain ⟨A₀,S₀,Q₀⟩ := p.leading f hx h
      rw [a,map_natCast] at A₀
      have ha := (mul_eq_mul_right_iff.mp A₀).resolve_left (Nat.cast_injective.ne hi.ne)
      refine ⟨ha,?_⟩
      have hh : (i:K) ≠ algebraMap ℂ K (χ w.speedS) ∨ (i = 0 ∧ χ w.errS = 0 ∧ χ w.errQ = 0) := by
        rcases s with hs|⟨hs,h₁,h₂⟩
        · left; rw [hs,map_natCast]; exact Nat.cast_injective.ne hi.ne
        rcases eq_or_ne i 0 with e|e
        · exact .inr ⟨e,h₁,h₂⟩
        left; rw [hs,map_zero]; exact Nat.cast_ne_zero.mpr e
      rcases hh with hn|⟨rfl,h₁,h₂⟩
      · rw [ha,mul_zero,add_zero] at S₀
        have hs := (mul_eq_mul_right_iff.mp S₀).resolve_left hn
        rw [ha,hs,mul_zero,mul_zero,add_zero,add_zero] at Q₀
        exact ⟨hs,(mul_eq_mul_right_iff.mp Q₀).resolve_left hn⟩
      simp only [coeff,p.value,h₁,h₂,map_zero,and_self]
  exact ⟨fun i hi => (aux i hi).1,fun i hi => (aux i hi).2.1,fun i hi => (aux i hi).2.2⟩

include hx in
theorem firstPressure {n m : ℕ} (t : w.Third D) (hr : χ w.speedP = m)
    (hne : n ≠ m) (h : p.Before n) :
    algebraMap ℂ K (χ w.factorA)*p.coeff n w.errA+
    algebraMap ℂ K (χ w.factorS)*p.coeff n w.errS+
    algebraMap ℂ K (χ w.factorQ)*p.coeff n w.errQ = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have e (i : ℕ) (hi : i ≤ n) : p.coeff i w.pressure =
      algebraMap ℂ K (χ w.factorA)*p.coeff i w.errA+
      algebraMap ℂ K (χ w.factorS)*p.coeff i w.errS+
      algebraMap ℂ K (χ w.factorQ)*p.coeff i w.errQ := by
    rw [pressure,p.add,p.add,p.product _ _ (fun j hj => h.a _ (hj.trans_le hi)),
      p.product _ _ (fun j hj => h.s _ (hj.trans_le hi)),p.product _ _ (fun j hj => h.q _ (hj.trans_le hi))]
  have low (i : ℕ) (hi : i < n) : p.coeff i w.pressure = 0 := by
    rw [e i hi.le,h.a i hi,h.s i hi,h.q i hi]; ring
  have eq := p.onAxis hx t n
  rw [p.product _ _ low,hr,map_natCast] at eq
  rw [← e n le_rfl]
  exact (mul_eq_mul_right_iff.mp eq).resolve_left (Nat.cast_injective.ne hne)

include f hx in
theorem rim_error (t : w.Third D) (g : w.Rim χ) : p.coeff 2 w.errA = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have a : χ w.speedA = ((2:ℕ):ℂ) := by norm_num [speedA,map_ofNat,g.b,g.a]
  have r : χ w.speedP = ((4:ℕ):ℂ) := by norm_num [speedP,rate,map_ofNat,g.b,g.a]
  have h := p.before f hx a (by
    right
    simp only [speedS,errS,errQ,map_sub,map_mul,map_add,map_pow,map_ofNat,g.b,g.y,g.s]
    exact ⟨by ring,by ring,by linear_combination 32*g.t⟩)
  obtain ⟨_,s,q⟩ := p.leading f hx h
  have e := p.firstPressure hx t r (by decide) h
  simp only [speedS,link,factorB,factorR,factorA,factorS,factorQ,map_sub,map_neg,map_add,map_mul,
    map_pow,map_ofNat,g.b,g.a,g.s,g.t,g.y,map_zero,map_one,Nat.cast_ofNat] at s q e
  have hs : p.coeff 2 w.errS = 0 := by linear_combination s/2
  rw [hs] at q e
  have hq : p.coeff 2 w.errQ = 0 := by linear_combination q/2
  rw [hq] at e
  linear_combination e/128

include f hx in
theorem right_errors (t : w.Third D) (g : w.Side χ 3) (hy : p.coeff 2 w.y = 0) :
    p.coeff 2 w.errA = 0 ∧ p.coeff 2 w.errS = 0 ∧ p.coeff 2 w.errQ = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have a : χ w.speedA = ((2:ℕ):ℂ) := by norm_num [speedA,map_ofNat,g.b,g.a,g.t]
  have s : χ w.speedS = ((2:ℕ):ℂ) := by norm_num [speedS,map_ofNat,g.b,g.y,g.t]
  have r : χ w.speedP = ((10:ℕ):ℂ) := by norm_num [speedP,rate,map_ofNat,g.b,g.a,g.t]
  have h := p.before f hx a (.inl s)
  have he : p.φ (D w.y) = p.φ ((-2*w.a)*(w.y+4)+2*w.errA) := by
    rw [f.dy]
    simp only [errA,map_neg,map_sub,map_add,map_mul,hx,map_ofNat,map_one]
    ring
  have key (n : ℕ) : (n:K)*p.coeff n w.y =
      p.coeff n ((-2*w.a)*(w.y+4))+2*p.coeff n w.errA := by
    rw [← p.scale 2,← p.add,coeff,← p.deriv,he]; rfl
  have hz : ∀ i < 2, p.coeff i (w.y+4) = 0 := by
    have hz : p.coeff 0 (w.y+4) = 0 := by
      rw [coeff,p.value,map_add,g.y,map_ofNat,neg_add_cancel,map_zero]
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact hz
    have e := key 1
    rw [p.product _ _ (show ∀ j < 1, p.coeff j (w.y+4) = 0 from fun j hj => by
      rwa [show j = 0 by omega]),h.a 1 (by decide),p.add,map_mul,map_neg,g.a,map_mul,
      map_neg,map_ofNat,map_ofNat,map_one,p.num 4 _ (by decide),Nat.cast_one] at e
    rw [p.add,p.num 4 _ (by decide)]
    linear_combination e/3
  have e := key 2
  rw [p.product _ _ hz,p.add,hy,p.num 4 _ (by decide)] at e
  have ha : p.coeff 2 w.errA = 0 := by linear_combination -e/2
  have eq := (p.leading f hx h).2.2
  simp only [s,factorB,map_mul,map_sub,map_ofNat,g.b,g.t,map_one,ha,Nat.cast_ofNat] at eq
  have hs : p.coeff 2 w.errS = 0 := by linear_combination -eq/2
  have q := p.firstPressure hx t r (by decide) h
  simp only [ha,hs,factorQ,map_neg,map_add,map_mul,map_ofNat,g.b,g.t,g.y,map_one] at q
  exact ⟨ha,hs,by linear_combination -q/24⟩

include f hx in
theorem star_errors (t : w.Third D) (g : w.Star χ) :
    32*p.coeff 4 w.errA + p.coeff 4 w.errS + p.coeff 4 w.errQ = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have a : χ w.speedA = ((4:ℕ):ℂ) := by norm_num [speedA,map_ofNat,g.b,g.a,g.t]
  have s : χ w.speedS = ((4:ℕ):ℂ) := by norm_num [speedS,map_ofNat,g.b,g.y,g.t]
  have r : χ w.speedP = ((12:ℕ):ℂ) := by norm_num [speedP,rate,map_ofNat,g.b,g.a,g.t]
  have h := p.before f hx a (.inl s)
  have e := p.firstPressure hx t r (by decide) h
  simp only [factorA,factorS,factorQ,map_sub,map_neg,map_add,map_mul,
    map_pow,map_ofNat,g.b,g.a,g.s,g.t,g.y,map_zero,map_one] at e
  linear_combination -e/24

end Trace

end
end QS.RankTransverse.V.Fast.Angle.Chart
