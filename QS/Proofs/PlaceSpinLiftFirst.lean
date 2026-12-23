module

public import QS.Proofs.PlaceSpinLiftProject
import Mathlib.Tactic.Ring

/-! The projected first coefficient is compatible with every jet
operation used in the normalized pressure rows. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z x y : F} {h : Curve F k} {a b d : ℂ} {X Y : Four ℂ}

theorem Quiet.diff (h : Curve F k) (v : Valuation F ℤᵐ⁰) (z x : F) (hp : 0 < v z) :
    Quiet h v z (E h z x - x) := ⟨x, by simpa using hp⟩

namespace Proj

variable (l : AtZero v z)
include l

theorem limit (hx : Proj h v z x X) : HasLimit v x X.a := by
  by_contra h'
  have he := (show 1 ≤ v (x-algebraMap ℂ F X.a) from le_of_not_gt h')
  exact (not_le_of_gt (lt_trans hx.1 l.sz)) (one_le_pow₀ he)

theorem const (a : ℂ) : Proj h v z (algebraMap ℂ F a) (Four.scalar a) := by
  constructor
  · simpa [High,Four.scalar] using l.pos
  · apply Quiet.small
    simpa [Four.scalar] using l.pos

omit l in
theorem add (hx : Proj h v z x X) (hy : Proj h v z y Y) : Proj h v z (x+y) (X.plus Y) := by
  simp only [Proj,Four.plus,map_add]
  constructor
  · rw [add_sub_add_comm]; exact hx.1.add hy.1
  · convert hx.2.add hy.2 using 1
    ring

theorem prod (hx : Proj h v z x X) (hy : Proj h v z y Y) :
    Proj h v z (x*y) (Four.times 0 0 X Y) := by
  constructor
  · have he := (hy.1.mul ((hx.limit l).reg l.place)).add (hx.1.mul (l.place.const_le Y.a))
    convert he using 1
    simp only [Four.times,map_mul]
    ring
  · have he := ((hy.2.scale l.place X.a).add (hx.2.scale l.place Y.a)).add
      (Quiet.small (hx.1.prod hy.1))
    convert he using 1
    simp only [Four.times,map_mul,map_add,map_zero]
    ring

theorem eul (hx : Proj h v z x X) : Proj h v z (E h z x) (Four.eul 1 X) := by
  have he := hx.1.mono (E_le h l.place l.nz l.sz (x - algebraMap ℂ F X.a))
  rw [E_sub,E_const,sub_zero] at he
  simp only [Proj,Four.eul,map_zero,sub_zero,one_mul]
  refine ⟨he,?_⟩
  have hh := (Quiet.diff h v z (x-algebraMap ℂ F X.a) l.pos).add hx.2
  rw [E_sub,E_const,sub_zero] at hh
  convert hh using 1
  ring

theorem last (hx : Proj h v z 0 X) : X.d = 0 := by
  have he := (hx.limit l).unique (limit_zero.mpr (by simp)) l.place
  have hu := hx.2
  rw [he,map_zero,sub_zero,zero_sub,← neg_mul,←map_neg] at hu
  exact neg_eq_zero.mp (l.unique hu)

theorem short : Spec.Short z (Proj h v z) := by
  intro i hi
  have he : v (z^i) < v z := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    rw [add_comm,pow_add]
    exact smaller (reg_pow l.sz.le _) (by rw [map_pow]; exact l.high)
  constructor
  · simpa [Four.scalar] using l.high.mono he.le
  · apply Quiet.small
    simpa [Four.scalar] using he

theorem param : Proj h v z z ⟨0,0,0,1⟩ := by
  constructor
  · simpa using l.high
  · apply Quiet.small; simpa using l.pos

theorem exists_proj (h : Curve F k) (hx : High v z (x - algebraMap ℂ F a)) :
    ∃ d : ℂ, Proj h v z x ⟨a,0,0,d⟩ := by
  obtain ⟨d,hd⟩ := l.exists_coeff h (x-algebraMap ℂ F a)
  exact ⟨d,hx,hd⟩

def first : Spec :=
  ⟨.c 0,.c 0,.c 1,⟨.c 0,.c 0,.c 0,.c 1⟩⟩

theorem action (a : ℕ → ℂ) : Spec.Action h z first a (Proj h v z) where
  const := const l
  plus := add
  times := by simp only [first,Formula.val,Int.cast_zero]; exact fun hx hy => prod l hx hy
  eul := by simp only [first,Formula.val,Int.cast_one]; exact fun hx => eul l hx
  last := last l
  param := by simpa [J.atC,first,Formula.val] using param (h := h) l

end Proj

end
end QS.PressurePlace.LiftJet
