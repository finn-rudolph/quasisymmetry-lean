module

public import QS.Proofs.TransverseCenterLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Movement on the angular graph. At a side point Y is fixed and
t moves. At the rim a constant t would force the entire arc to be
constant. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart.Trace

open QS.ParticularAlg.Fast.Branch

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K] (p : Trace w D χ K)
  (f : w.Rules D)

theorem eval {z : A} (h : p.φ z = 0) : χ z = 0 := by
  have e := p.value z
  rw [h,map_zero] at e
  exact (algebraMap ℂ K).injective (e.symm.trans (map_zero _).symm)

theorem constant {z : A} (h : p.φ (D z) = 0) :
    p.φ z = algebraMap ℂ _ (χ z) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  ext n
  rw [PowerSeries.algebraMap_apply,PowerSeries.coeff_C]
  split
  · next hn => subst n; exact p.value _
  next hn =>
    have e := p.deriv z n
    rw [h,map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr hn)

theorem rigid {z : A} {a : ℂ} (h : p.φ z = algebraMap ℂ _ a) :
    p.φ z = algebraMap ℂ _ (χ z) := by
  have e := p.eval (z := z-algebraMap ℂ A a) (by rw [map_sub,p.φ.commutes,h,sub_self])
  rw [map_sub,sub_eq_zero,χ.commutes] at e
  rw [h,e]; rfl

theorem impossible (hx : p.φ w.x = 0) (ht : p.φ w.t = algebraMap ℂ _ (χ w.t))
    (ha : p.φ w.errA = 0) (hb : p.φ w.b = algebraMap ℂ _ (χ w.b))
    (hs : p.φ w.errS = 0) (hy : p.φ w.y = algebraMap ℂ _ (χ w.y)) : False := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have A₀ := p.eval ha
  have S₀ := p.eval hs
  simp only [errA,errS,map_sub,map_add,map_mul,map_ofNat,map_pow,hy,ht,hb] at A₀ S₀ ha hs
  have a : p.φ w.a = algebraMap ℂ _ (χ w.a) := by
    have e := congrArg (algebraMap ℂ (PowerSeries K)) A₀
    rw [map_add,map_mul,map_ofNat,map_zero] at e
    exact mul_left_cancel₀ (by norm_num : (4:PowerSeries K) ≠ 0)
      (add_right_cancel (ha.trans e.symm))
  have s : p.φ w.s = algebraMap ℂ _ (χ w.s) := by
    have e := congrArg (algebraMap ℂ (PowerSeries K)) S₀
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] at e
    exact mul_left_cancel₀ (by norm_num : (16:PowerSeries K) ≠ 0)
      ((sub_eq_zero.mp hs).trans (sub_eq_zero.mp e).symm)
  have he : ∀ z, p.φ z = algebraMap ℂ _ (χ z) := by
    refine w.induction (fun z => p.φ z = algebraMap ℂ _ (χ z)) ?_ ?_ ?_ ?_ ht a hb s hy ?_ ?_
    · intro v w h j; rw [map_add,map_add,map_add,h,j]
    · intro v w h j; rw [map_mul,map_mul,map_mul,h,j]
    · intro c; rw [p.φ.commutes,χ.commutes]; rfl
    · rw [p.eval hx,map_zero,hx]
    · rw [p.eval p.c,map_zero,p.c]
    rw [p.eval p.l,map_zero,p.l]
  obtain ⟨z,n,hn,hne⟩ := p.moves
  exact p.varying hn hne (χ z) (by rw [map_sub,p.φ.commutes,he,sub_self])

theorem negative {z r : A} (hd : p.φ (D z) = p.φ r*p.φ z) (hr : χ r = -2) :
    p.φ z = 0 := by
  apply p.zero hd
  intro n hn
  have e := congrArg Complex.re (hr.symm.trans hn)
  norm_num at e
  linarith [(Nat.cast_nonneg (α := ℝ) n)]

include f in
theorem outer {γ : ℂ} (g : w.Side χ γ) (hx : p.φ w.x = 0)
    (err : p.φ w.errA = 0 ∧ p.φ w.errS = 0 ∧ p.φ w.errQ = 0) :
    w.Landing D (RingHom.ker p.φ) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have hy : p.φ (w.y+4) = 0 := by
    apply p.negative (r := -(2*w.a))
    · have ha := err.1
      rw [errA,map_add,map_mul,map_ofNat] at ha
      rw [map_add,show D 4 = 0 from D.map_natCast 4,add_zero,f.dy]
      simp only [map_neg,map_add,map_mul,map_sub,map_one,map_ofNat,hx]
      linear_combination 2*ha
    rw [map_neg,map_mul,map_ofNat,g.a,mul_one]
  rw [map_add,map_ofNat,add_eq_zero_iff_eq_neg] at hy
  refine p.landing hx ?_ (fun e => by have h := p.eval e; rw [g.y] at h; norm_num at h) err
  intro c hc
  rw [map_sub,sub_eq_zero,p.φ.commutes] at hc
  have ht := p.rigid hc
  have e := err.2.2
  simp only [errQ,map_sub,map_add,map_mul,map_pow,map_ofNat,hy,ht,g.t,map_one] at e
  have prod : (p.φ w.b-1)*(p.φ w.b-3) = 0 := by
    apply mul_left_cancel₀ (by norm_num : (16:PowerSeries K) ≠ 0)
    linear_combination e
  refine p.impossible hx ht err.1 ?_ err.2.1 (by rw [g.y,map_neg,map_ofNat,hy])
  rcases mul_eq_zero.mp prod with h|h
  · exact p.rigid (a := 1) (by rw [map_one]; exact sub_eq_zero.mp h)
  exact p.rigid (a := 3) (by rw [map_ofNat]; exact sub_eq_zero.mp h)

include f in
theorem rim (g : w.Rim χ) (hx : p.φ w.x = 0)
    (err : p.φ w.errA = 0 ∧ p.φ w.errS = 0 ∧ p.φ w.errQ = 0) :
    w.Landing D (RingHom.ker p.φ) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have move : p.φ w.y ≠ 0 := by
    intro hy
    have ha := err.1
    rw [errA,map_add,map_mul,map_ofNat,hy,add_zero] at ha
    have a := (mul_eq_zero.mp ha).resolve_left (by norm_num)
    have b : p.φ w.b = 0 := by
      apply p.negative (r := w.b*w.t-2)
      · have hs := err.2.1
        simp only [errS,map_add,map_sub,map_mul,map_pow,map_ofNat,hy] at hs
        simp only [f.db,map_sub,map_mul,map_ofNat,a]
        apply mul_left_cancel₀ (by norm_num : (16:PowerSeries K) ≠ 0)
        linear_combination hs
      rw [map_sub,map_mul,g.b,zero_mul,zero_sub,map_ofNat]
    exact p.impossible hx (p.constant (by rw [f.dt,map_mul,b,zero_mul])) err.1
      (by rw [g.b,map_zero,b]) err.2.1 (by rw [g.y,map_zero,hy])
  refine p.landing hx ?_ move err
  intro c hc
  have e := p.stable _ hc
  rw [map_sub,D.map_algebraMap,sub_zero,f.dt,map_mul] at e
  have b := (mul_eq_zero.mp e).resolve_right (fun h => by
    have eq := p.eval h
    rw [map_sub,map_pow,map_one,g.t] at eq
    norm_num at eq)
  have s := p.stable _ b
  rw [f.db,map_sub,map_mul,b,mul_zero,sub_zero] at s
  have hh := err.2.1
  rw [errS,map_sub,map_mul,s,mul_zero,map_sub,map_mul,b,mul_zero,zero_sub,
    zero_sub,neg_neg,map_mul] at hh
  have j := (mul_eq_zero.mp hh).resolve_left (fun h => by
    have t := g.t
    rw [p.eval h] at t
    norm_num at t)
  rw [map_add,map_pow,map_mul,map_ofNat,pow_two,← add_mul] at j
  have k := p.eval (z := w.y+16) (by rw [map_add,map_ofNat]; exact (mul_eq_zero.mp j).resolve_right move)
  rw [map_add,map_ofNat,g.y] at k
  norm_num at k

include f in
theorem left (g : w.Side χ 1) : w.Landing D (RingHom.ker p.φ) := by
  have hx : p.φ w.x = 0 := by
    apply p.atRate (p.dx f) _ (show p.coeff 0 w.x = 0 by rw [coeff,p.value,g.x,map_zero])
    norm_num [rate,g.x,g.a,g.b,g.t]
  apply p.outer f g hx
  apply p.errors f hx
  · intro n hn
    have e : χ w.speedA = ((0:ℕ):ℂ) := by norm_num [speedA,map_ofNat,g.t,g.a,g.b]
    have ha : w.Site χ := .inr (.inr (.inl g))
    rw [← Nat.cast_injective (e.symm.trans hn),coeff,p.value,ha.err,map_zero]
  all_goals
    intro n hn
    have e : χ w.speedS = -2 := by norm_num [speedS,map_ofNat,g.t,g.b,g.y]
    have eq := congrArg Complex.re (e.symm.trans hn)
    norm_num at eq
    linarith [(Nat.cast_nonneg (α := ℝ) n)]

end
end QS.RankTransverse.V.Fast.Angle.Chart.Trace
