module

public import QS.Proofs.TransverseAlgPick
public import QS.Proofs.TransverseAlgWide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The case x tending to infinity, and the final exclusion at the second place. All rational sign
arguments are on orders, never on the residue field. -/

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

theorem no_escape {r : ℚ} (h : 1 < r)
    (ng : G ≠ 0 ∨ B ≠ 0 ∨ A ≠ 0)
    (p : Test G B A 1 0 (r:R) 1 H)
    (fa : G ≠ 0 → A = 0 → B = 0 ∨ H = -2)
    (ea : G ≠ 0 → A ≠ 0 → B = 0 ∧ H = r-3) : False := by
  have hw : (r:R)*((r:R)+2) ≠ 0 := by
    exact_mod_cast (show r*(r+2) ≠ 0 by nlinarith)
  by_cases g₀ : G = 0
  · subst G
    by_cases a₀ : A = 0
    · subst A
      have eqQ := p.Q
      simp only [lawQ,zero_mul,zero_add,add_zero,one_pow] at eqQ
      exact ((ng.resolve_left (not_ne_iff.mpr rfl)).resolve_right (not_ne_iff.mpr rfl))
        (by linear_combination 3*eqQ)
    exact p.faint a₀ hw
  by_cases a₀ : A = 0
  · have b := fa g₀ a₀
    subst A
    have t : Test G B 0 1 0 (r:R) 1 (- -H) := by rwa [neg_neg]
    apply t.wide g₀ (b.imp_right (by intro e; rw [e,neg_neg])) hw
    intro z
    have q : (1:R)+4*(r:R) = 0 := by linear_combination 2*z
    have : 1+4*r = 0 := by exact_mod_cast q
    linarith
  obtain ⟨e,t⟩ := ea g₀ a₀
  subst B H
  apply p.escape g₀
  exact_mod_cast (show 2*r^2+2*r-1 ≠ 0 by nlinarith)

theorem narrow (a : View p v L) {ψ : regular a.data.germ →ₐ[ℝ] R}
    (σ : Reduction ψ (fun _ => (0:R))) (e : L=x) (s : v.Small (y/L) 0) : False := by
  have hx : Image σ (x/L) 1 := by simp only [← e,div_self a.bn]; exact Image.one σ
  have hy : Image σ (y/L) 0 := Image.small σ ⟨a.ry.mem,s⟩
  obtain ⟨r,hr,hw,hm⟩ := fast a e hx hy
  obtain ⟨C,G,B,A,n,hg,hd,ha,ng⟩ := pick a σ
  have q := read (a := a) hx hy hw (tilt_scale (a := a) e hx) hg hd ha
  have h (m : G ≠ 0) : v.ord g = v.ord C := by
    have t := ((v.exact_ord p.ng).div (v.exact_ord n)).eq (unit_of_ne (a := a) hg m)
    linarith
  apply no_escape hr ng q
  · intro m _
    by_cases u : B = 0
    · exact Or.inl u
    right
    rw [h m,ordD (a := a) hd u]
    norm_num
  intro m u
  obtain ⟨yu,cu⟩ := ordY (a := a) ha u
  have r' := hm (by rw [yu]; exact one_ne_zero)
  constructor
  · by_contra nb
    have t := ordD (a := a) hd nb
    linarith
  · rw [h m,cu,r']
    push_cast
    ring

theorem excludes (a : View p v L) : False := by
  rcases a.select with ⟨one,scale,e,_⟩|⟨e,s⟩
  · subst L
    obtain ⟨R,iR,aR,ψ,surj,ker⟩ := Specialize.exists_field a.data.germ
    let _ : CharZero R := charZero_of_injective_algebraMap (algebraMap ℝ R).injective
    obtain ⟨E,σ⟩ := Specialize.lift_deriv ψ surj ker
    rw [a.data.zero σ surj] at σ
    exact wide a σ one scale
  obtain ⟨R,iR,aR,ψ,surj,ker⟩ := Specialize.exists_field a.data.germ
  let _ : CharZero R := charZero_of_injective_algebraMap (algebraMap ℝ R).injective
  obtain ⟨E,σ⟩ := Specialize.lift_deriv ψ surj ker
  rw [a.data.zero σ surj] at σ
  exact narrow a σ e s

end View

theorem Edge.excludes (p : Edge D j k g d b x y w l) : False := by
  obtain ⟨_,_,h⟩ := p.view
  exact h.excludes

end Boundary

end

end QS.RankTransverse.V
