module

public import QS.Proofs.TransverseAlgView
public import QS.Data.TransverseAlgEdges
public import QS.Data.TransverseAlgMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Apply the second residue to the four equations. The normalization of the coefficients is
independent of the change of scale L of the jets. -/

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

theorem sense (hx : Image σ (x/L) X) (hy : Image σ (y/L) Y) :
    Image σ ((y-x)/L) (Y-X) := (hy.sub hx).replace (sub_div _ _ _).symm rfl

theorem drift {c : F} (mc : c ∈ curve j k) (nc : c ≠ 0)
    (hq : Image σ ((y-x)/L) H) :
    Image σ (D c/c/L) (-2*(v.ord c:R)*H) := by
  have m : v.D c ∈ curve j k := a.data.closed c mc
  have r : Image σ (v.ord c:F) (v.ord c:R) := by
    simpa only [map_ratCast] using Image.real σ (v.ord c:ℝ)
  have f := ((Image.num σ 2).mul r).mul hq
  have t := Image.small σ ⟨add_mem (div_mem m mc) f.reg.mem,a.data.log mc nc⟩
  refine (t.sub f).replace ?_ (by ring)
  rw [add_sub_cancel_right,a.cd,div_right_comm]

theorem vanish {c : F} (h : Image σ c 0) : v.Small c 0 := by
  rcases h.reg.cases with d|d
  · exact d.sm
  exact (h.ne d rfl).elim

theorem unit_of_ne {c : F} (h : Image σ c G) (e : G ≠ 0) : v.Exact c 0 := by
  rcases h.reg.cases with d|d
  · exact (e (h.vanish d.sm)).elim
  exact d

theorem read {C : F} (hx : Image σ (x/L) X) (hy : Image σ (y/L) Y)
    (hw : Image σ (w/L) W) (ho : Image σ ((D L/L+l)/L) O)
    (hg : Image σ (g/C) G) (hd : Image σ (k*d/C) B)
    (ha : Image σ (k*y/C/L) A) :
    Test G B A X Y W O (-2*(v.ord g:R)*(Y-X)) := by
  have ht := ((drift (a := a) p.mg p.ng (sense (a := a) hx hy)).sub hw).replace
    (sub_div _ _ _).symm rfl
  have hh : Image σ (b*y/C/L) 0 := by
    refine ((Image.small σ a.small_b).mul ha).replace ?_ (by ring)
    field_simp [p.nk]
  have pu := reduce_degree p.der a.bn a.cd (Image.one σ) hw ho
  have pv := reduce_degree p.der a.bn a.cd ((Image.one σ).frac 2) ht ho
  apply p.laws.reduce (σ := σ) (L := L) (B := C) _ _ _ _ _ _ pu pv
  · simpa only [Block,Term,pow_zero,div_one] using hg
  · simpa only [Block,Term,pow_zero,div_one] using hd
  · simpa only [Block,Term,pow_one] using ha
  · simpa only [Block,Term,pow_one] using hh
  · simpa only [Term,pow_one] using hx
  · simpa only [Term,pow_one] using hy

end View

end Boundary

end

end QS.RankTransverse.V
