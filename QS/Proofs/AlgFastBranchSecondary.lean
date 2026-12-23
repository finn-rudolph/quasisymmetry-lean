module

public import QS.Proofs.AlgFastBranchStar
import QS.Proofs.AlgSecondaryEliminate
import QS.Proofs.AlgSecondaryDirect
import QS.Proofs.TransverseCenterRightDirect
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Secondary series. The middle system only requires orders three and four, with the modified
residual D. The two outer systems end on the angular lines. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.Path

open Pressure

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

theorem incompatible {x d : K} (hx : x ≠ 0)
    (h₃ : x^3*(6784*d+5809) = 0)
    (h₄ : x^4*(25346048*d^2+67412224*d+44820351) = 0) : False := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have h := (mul_eq_zero.mp h₃).resolve_left (pow_ne_zero _ hx)
  have e := (mul_eq_zero.mp h₄).resolve_left (pow_ne_zero _ hx)
  have hd : d = -5809/6784 := by linear_combination h/6784
  rw [hd] at e
  norm_num at e

variable {w : Polar} {u : Signed w} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular} {N : Germ}

variable (p : Path f χ N K)

theorem base_zero {z : u.horizon} (h : p.φ z = 0) : χ z = 0 := by
  apply (algebraMap ℂ K).injective
  rw [← p.value,coeff,h,map_zero,map_zero]

theorem at_center {z : u.horizon} (h : ∀ n, 0 < n → p.coeff n z = 0) :
    p.φ z = algebraMap ℂ _ (χ z) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.algebraMap_apply,PowerSeries.coeff_C]
  split
  · subst n; exact p.value _
  exact h _ (Nat.pos_of_ne_zero ‹_›)

theorem const_of_deriv {z : u.horizon} (h : p.φ (f.δ z) = 0) :
    p.φ z = algebraMap ℂ _ (χ z) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  apply p.at_center
  intro n hn
  have he := p.deriv z n
  rw [h,map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

theorem absurd_const
    (hx : p.φ u.x₀ = algebraMap ℂ _ (χ u.x₀)) (ht : p.φ u.t₀ = algebraMap ℂ _ (χ u.t₀))
    (ha : p.φ u.a₀ = algebraMap ℂ _ (χ u.a₀)) (hb : p.φ u.b₀ = algebraMap ℂ _ (χ u.b₀))
    (hy : p.φ u.y₀ = algebraMap ℂ _ (χ u.y₀)) (hc : χ u.c₀ = 0) (hl : χ u.ℓ = 0) : False := by
  have he := (p.kernel _).mp (p.curve.stable (u.b₀-algebraMap ℂ _ (χ u.b₀))
    (by rw [RingHom.mem_ker,sub_image,p.φ.commutes,hb,sub_self]))
  rw [sub_diff,f.δ.map_algebraMap,sub_image,map_zero,sub_zero,f.db] at he
  have hs := p.base_zero he
  rw [rate₀,sub_image,map_mul,sub_image,map_mul,sub_eq_zero] at hs
  rw [rate₀,sub_image,map_mul,sub_image,map_mul,ha,hb,ht,sub_eq_zero] at he
  obtain ⟨z,n,hn,hz⟩ := p.moves
  exact hz (p.only_constants hx ht ha hb (by rw [hs,map_mul,map_sub,map_mul,he]) hy hc hl _ _ hn)

theorem no_neg_two (n : ℕ) : (-2 : ℂ) ≠ n := by
  intro he
  have eq : ((n+2:ℕ):ℂ) = 0 := by push_cast; rw [← he]; ring
  exact (Nat.cast_ne_zero.mpr (by omega)) eq

theorem fix_norm {γ : ℂ} (g : u.Side χ γ) (r : AngularRows u p.P) :
    p.φ u.y₀ = -4 ∧ p.φ u.a₀ = 1 := by
  have hx := (p.kernel _).mp r.x
  have ha := (p.kernel _).mp r.a
  rw [map_add,map_mul,map_ofNat] at ha
  have h : p.φ (f.δ (u.y₀+4)) = p.φ (-(2*u.a₀))*p.φ (u.y₀+4) := by
    rw [map_add,show f.δ 4 = 0 from f.δ.map_natCast 4,add_zero,p.dy]
    simp only [neg_image,map_add,map_mul,sub_image,map_one,map_ofNat,hx]
    linear_combination 2*ha
  have hy := p.log_zero h fun n hn => by
    rw [neg_image,map_mul,map_ofNat,g.a,mul_one] at hn
    exact (no_neg_two n hn).elim
  rw [map_add,map_ofNat,add_eq_zero_iff_eq_neg] at hy
  rw [hy] at ha
  refine ⟨hy,?_⟩
  apply mul_left_cancel₀ (pos (K := K) 4 (by decide))
  push_cast
  linear_combination ha

theorem outer {γ : ℂ} (g : u.Side χ γ) (r : AngularRows u p.P) : u.Landing f.δ p.P := by
  obtain ⟨hy,ha⟩ := p.fix_norm g r
  have hm : ∃ n, 0 < n ∧ p.coeff n u.t₀ ≠ 0 := by
    by_contra! hn
    have ht := p.at_center hn
    have ht' : p.φ u.t₀ = 1 := by rw [ht,g.t,map_one]
    have he := (p.kernel _).mp r.conic
    simp only [sub_image,map_add,map_mul,map_pow,map_ofNat,hy,ht'] at he
    have hp : (p.φ u.b₀-1)*(p.φ u.b₀-3) = 0 := by
      apply mul_left_cancel₀ (pos (K := K) 16 (by decide))
      push_cast
      linear_combination he
    have hb : p.φ u.b₀ = algebraMap ℂ _ (χ u.b₀) := by
      rcases mul_eq_zero.mp hp with h|h
      · have e := p.base_zero (z := u.b₀-1) (by rw [sub_image,map_one,h])
        rw [sub_image,map_one,sub_eq_zero] at e
        rw [e,map_one,sub_eq_zero.mp h]
      have e := p.base_zero (z := u.b₀-3) (by rw [sub_image,map_ofNat,h])
      rw [sub_image,map_ofNat,sub_eq_zero] at e
      rw [e,map_ofNat,sub_eq_zero.mp h]
    exact p.absurd_const (by rw [g.x,map_zero]; exact r.x) ht (by rw [g.a,map_one,ha]) hb
      (by rw [g.y,map_neg,map_ofNat,hy]) g.c g.ell
  obtain ⟨n,hn,ht⟩ := hm
  apply p.landing r _ hn ht
  intro he
  have hz := p.base_zero ((p.kernel _).mp he)
  rw [g.y] at hz
  norm_num at hz

theorem left_series (g : u.Side χ 1) (h : Core f) : u.Landing f.δ p.P := by
  have hx : p.φ u.x₀ = 0 := by
    apply p.at_rate p.dx _ (show p.coeff 0 u.x₀ = 0 by rw [p.value,g.x,map_zero])
    rw [rate₀,sub_image,sub_image,map_mul,g.x,g.a,g.b,g.t]
    norm_num
  have hs : χ u.spinRate = -2 := by
    rw [spinRate,map_add,map_mul,map_mul,map_ofNat,g.t,g.b,g.y]
    norm_num
  apply p.outer g
  apply p.graph h hx
  · intro n hn
    have he : χ u.radialRate = ((0:ℕ):ℂ) := by
      simp only [radialRate,map_add,sub_image,map_mul,map_ofNat,g.t,g.a,g.b]
      norm_num
    rw [← Nat.cast_injective (he.symm.trans hn),p.value,
      Site.a (.inr (.inr (.inl g))),map_zero]
  all_goals intro n hn; exact (no_neg_two n (hs.symm.trans hn)).elim

theorem rim_moving (g : u.Rim χ) (r : AngularRows u p.P) : u.y₀ ∉ p.P := by
  intro hz
  have hy := (p.kernel _).mp hz
  have he := (p.kernel _).mp r.a
  rw [map_add,map_mul,map_ofNat,hy,add_zero] at he
  have ha := (mul_eq_zero.mp he).resolve_left (pos 4 (by decide))
  have hs := (p.kernel _).mp r.s
  simp only [map_add,map_mul,map_pow,map_ofNat,sub_image,hy] at hs
  have h : p.φ (f.δ u.b₀) = p.φ (-2-u.rate₀)*p.φ u.b₀ := by
    rw [f.db,sub_image,map_mul,sub_image,neg_image,map_ofNat]
    apply mul_left_cancel₀ (pos (K := K) 16 (by decide))
    push_cast
    linear_combination hs
  have hb := p.log_zero h fun n hn => by
    rw [rate₀,sub_image,neg_image,map_ofNat,sub_image,map_mul,g.a,g.b,zero_mul,sub_zero,
      sub_zero] at hn
    exact (no_neg_two n hn).elim
  have ht := p.const_of_deriv (z := u.t₀) (by rw [f.dt,map_mul,hb,zero_mul])
  exact p.absurd_const (by rw [g.x,map_zero]; exact r.x) ht (by rw [g.a,map_zero,ha])
    (by rw [g.b,map_zero,hb]) (by rw [g.y,map_zero,hy]) g.c g.ell

theorem rim_land (g : u.Rim χ) (r : AngularRows u p.P) : u.Landing f.δ p.P := by
  have hy := p.rim_moving g r
  suffices ∃ n, 0 < n ∧ p.coeff n u.t₀ ≠ 0 by
    obtain ⟨n,hn,ht⟩ := this
    exact p.landing r hy hn ht
  by_contra! hn
  have ht := p.at_center hn
  have e := (p.kernel _).mp (p.curve.stable (u.t₀-algebraMap ℂ _ (χ u.t₀))
    (by rw [RingHom.mem_ker,sub_image,p.φ.commutes,ht,sub_self]))
  rw [sub_diff,f.δ.map_algebraMap,sub_image,map_zero,sub_zero,f.dt,map_mul] at e
  have hb := (mul_eq_zero.mp e).resolve_right (fun hz => by
    have hh := p.base_zero hz
    rw [sub_image,map_pow,map_one,g.t] at hh
    norm_num at hh)
  have hs := (p.kernel _).mp (p.curve.stable u.b₀ hb)
  rw [f.db,sub_image,map_mul,hb,mul_zero,sub_zero] at hs
  have he := (p.kernel _).mp r.s
  rw [sub_image,map_mul,hs,mul_zero,sub_image,map_mul,hb,mul_zero,
    zero_sub,zero_sub,neg_neg,map_mul] at he
  have hx := (mul_eq_zero.mp he).resolve_left (fun hz => by
    have h := g.t
    rw [p.base_zero hz] at h
    norm_num at h)
  rw [map_add,map_pow,map_mul,map_ofNat,pow_two,add_comm,← add_mul] at hx
  have hh := p.base_zero (z := 16+u.y₀)
    (by rw [map_add,map_ofNat]; exact (mul_eq_zero.mp hx).resolve_right hy)
  rw [map_add,map_ofNat,g.y] at hh
  norm_num at hh

section Recurrence

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {u : Signed (polar h)} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}
  (p : Path f χ (residual d s) K)

theorem rim_series (g : u.Rim χ) : u.Landing f.δ p.P := by
  have hx : p.φ u.x₀ = 0 := by
    apply p.at_rate p.dx _ (show p.coeff 0 u.x₀ = 0 by rw [p.value,g.x,map_zero])
    rw [rate₀,sub_image,sub_image,map_mul,g.x,g.a,g.b]
    norm_num
  have hA := p.rim_pressure g (core f) (third_row f) hx
  have ha := p.at_rate (p.da (core f) hx) (by
    simp only [radialRate,map_add,sub_image,map_mul,map_ofNat,g.b,g.a]
    norm_num) hA
  have hs : χ u.spinRate = ((0:ℕ):ℂ) := by
    rw [spinRate,map_add,map_mul,map_mul,map_ofNat,g.b,g.y]
    norm_num
  have hS := p.at_rate (p.ds (core f) hx ha) hs (by
    rw [p.value]
    simp only [spinError,map_mul,map_add,sub_image,map_pow,map_ofNat,g.b,g.y,g.s]
    norm_num)
  have hQ := p.at_rate (p.dq hx ha hS) hs (by
    have e : χ u.quadError = 0 := by
      simp only [quadError,sub_image,map_mul,map_add,map_pow,map_ofNat,g.b,g.y]
      linear_combination 32*g.t
    rw [p.value,e,map_zero])
  exact p.rim_land g ⟨hx,ha,hS,hQ⟩

theorem middle_series (g : u.Side χ 2) :
    p.coeff 1 u.x₀ ≠ 0 ∧ ∃ D : K,
      p.coeff 1 u.x₀^3*(6784*D+5809) = 0 ∧
      p.coeff 1 u.x₀^4*(25346048*D^2+67412224*D+44820351) = 0 :=
  (p.middle_impossible g).elim

theorem right_coefficients (g : u.Side χ 3) :
    p.coeff 2 u.x₀ = 0 ∧ 51*p.coeff 2 u.y₀^3 = 0 :=
  p.right_of_checks g QS.RankTransverse.V.Fast.Angle.Right.Compute.direct
    QS.RankTransverse.V.Fast.Angle.Right.Compute.extra_checked

theorem right_series (g : u.Side χ 3) (hx : p.coeff 2 u.x₀ = 0)
    (hy : p.coeff 2 u.y₀ = 0) : u.Landing f.δ p.P := by
  have hz := p.at_rate p.dx (by
    rw [rate₀,sub_image,sub_image,map_mul,g.x,g.a,g.b,g.t]
    norm_num) hx
  exact p.outer g (p.right_pressure g (core f) (third_row f) hz hy)

theorem second (g : u.Secondary χ) : u.Landing f.δ p.P := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  rcases g with g|g|g|g
  · exact p.rim_series g
  · exact p.left_series g (core f)
  · obtain ⟨hx,D,h₃,h₄⟩ := p.middle_series g
    exact (incompatible hx h₃ h₄).elim
  obtain ⟨hx,hy⟩ := p.right_coefficients g
  have he := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy).resolve_left (by norm_num))
  exact p.right_series g hx he

end Recurrence

end

end QS.ParticularAlg.Fast.Branch.Signed.Path
