module

public import QS.Proofs.TransverseAlgRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! When the normalized y vanishes at infinity the rotation rate is strictly greater than one.
This includes the case where y already vanished at the first pole. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

namespace Boundary

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt Equal

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {j k q : F}


variable {D : F → F} {g d b x y w l L : F}
variable {p : Edge D j k g d b x y w l}


namespace View

variable {a : View p v L} {ψ : regular a.data.germ →ₐ[ℝ] R}
variable {σ : Reduction ψ (fun _ => (0:R))}
variable {X Y W O G A H B : R}

theorem log_at {c : F} (mc : c ∈ curve j k) (nc : c ≠ 0)
    (hx : Image σ (x/L) 1) (hy : Image σ (y/L) 0) :
    Image σ (D c/c/L) (2*(v.ord c:R)) := by
  exact (drift (a := a) mc nc (sense (a := a) hx hy)).replace rfl (by ring)

theorem strict (a : View p v 1) {ψ : regular a.data.germ →ₐ[ℝ] R}
    {σ : Reduction ψ (fun _ => (0:R))}
    (z : y = 0) (hx : Image σ (x/1) 1) (hy : Image σ (y/1) 0) :
    ∃ r : ℚ, 1 < r ∧ Image σ (w/1) (r:R) := by
  obtain ⟨u,mu,nu,du,dc⟩ := p.narrow z
  have t := log_at (a := a) mu nu hx hy
  simp only [du,div_one] at t
  have n : v.ord u < 0 := by
    by_cases e : 3-d = 0
    · have f : (2:R)*(v.ord u:R) = -(1/2) := t.eq ((Image.one σ).frac 2).neg (by
        rw [e,zero_mul,add_zero]; field_simp)
      have r : 4*(v.ord u:R) = -1 := by linear_combination 2*f
      have l : 4*v.ord u = -1 := by exact_mod_cast r
      linarith
    have md : 3-d ∈ IntermediateField.adjoin ℝ ({j} : Set F) :=
      sub_mem (ofNat_mem _ 3) p.dd
    have b : v.Bound ((3-d)*k/u) 0 := by
      have g := (t.neg.sub ((Image.one σ).frac 2)).reg.bd
      rw [show (3-d)*k/u = -(-(u/2+(3-d)*k)/u)-1/2 by field_simp; ring]
      exact g
    have f := (((a.const_exact md e).mul a.data.pole).div (v.exact_ord nu)).le b
    linarith
  let c := u*w-3*u/2-(3-d)*k
  have mc : c ∈ curve j k :=
    sub_mem (sub_mem (mul_mem mu p.mw) (div_mem (mul_mem (ofNat_mem _ 3) mu) (ofNat_mem _ 2)))
      (mul_mem (sub_mem (ofNat_mem _ 3) (constants p.dd)) inK)
  have bc : v.Bound c 0 := by
    by_cases e : c = 0
    · exact Or.inl e
    have f := log_at (a := a) mc e hx hy
    have l := f.vanish (by rw [show D c = 0 from dc,zero_div,zero_div]; exact v.tiny _)
    have m : 2*v.ord c = 0 := by exact_mod_cast l
    exact Or.inr (by linarith)
  have t₀ : Image σ (c/u) 0 :=
    Image.small σ ⟨div_mem mc mu,(bc.div (v.exact_ord nu)).small (by linarith)⟩
  refine ⟨1-2*v.ord u,by linarith,(((Image.one σ).sub t).add t₀).replace ?_ ?_⟩
  · unfold c
    field_simp
    ring
  · push_cast
    ring

theorem fast (a : View p v L) {ψ : regular a.data.germ →ₐ[ℝ] R}
    {σ : Reduction ψ (fun _ => (0:R))}
    (e : L=x) (hx : Image σ (x/L) 1) (hy : Image σ (y/L) 0) :
    ∃ r : ℚ, 1 < r ∧ Image σ (w/L) (r:R) ∧ (y ≠ 0 → r = 1-2*v.ord L) := by
  rcases p.chart with ⟨u,f⟩|⟨u,f,_⟩
  · have nx := e ▸ a.bn
    have h := log_at (a := a) p.mx nx hx hy
    have r : v.ord L < 0 := by
      have q := vanish (a := a) hy
      rw [u,one_div] at q
      have l := (v.exact_ord a.bn).inv.lt q
      linarith
    refine ⟨1-2*v.ord L,by linarith,(hx.sub h).replace ?_ ?_,fun _ => rfl⟩
    · rw [p.dx,mul_div_cancel_left₀ _ nx,f]; ring
    · rw [e]; push_cast; ring
  have h : L = 1 := e.trans u
  clear e
  subst L
  obtain ⟨r,g,t⟩ := strict a f hx hy
  exact ⟨r,g,t,fun z => (z f).elim⟩

theorem tilt_scale (e : L = x) (hx : Image σ (x/L) 1) :
    Image σ ((D L/L+l)/L) 1 := by
  have n : x ≠ 0 := e ▸ a.bn
  apply hx.replace _ rfl
  rw [e,p.dx,mul_div_cancel_left₀ _ n,sub_add_cancel]

end View

end Boundary

end

end QS.RankTransverse.V
