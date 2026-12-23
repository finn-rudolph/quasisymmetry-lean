module

public import QS.Proofs.TransverseAlgRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The two finite-x comparisons. At x=0 the limiting C row forces positive order of the
coefficient whose logarithmic derivative Q has determined. -/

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

variable {a : View p v 1} {ψ : regular a.data.germ →ₐ[ℝ] R}
variable {σ : Reduction ψ (fun _ => (0:R))}
variable {X Y W O G A H B : R}

theorem speed (scale : l = w)
    (hx : Image σ (x/1) X) (hy : Image σ (y/1) 1) (nx : x ≠ 0) :
    Image σ (w/1) (X+2*(v.ord x:R)*(1-X)) := by
  refine (hx.sub (drift (a := a) p.mx nx (sense (a := a) hx hy))).replace ?_ (by ring)
  rw [p.dx,scale,mul_div_cancel_left₀ _ nx]
  ring

theorem still (scale : l = w) (hx : Image σ (x/1) 0) (hy : Image σ (y/1) 1) :
    ∃ r : ℚ, Image σ (w/1) (r:R) ∧
      (Image σ (g/k) G → 1+4*G = 0 → 0 < r) := by
  by_cases nx : x = 0
  · let B := (4*D g+2*k)/k
    have mB : B ∈ curve j k :=
      div_mem (add_mem (mul_mem (ofNat_mem _ 4) (p.closed _ p.mg))
        (mul_mem (ofNat_mem _ 2) inK)) inK
    have nB : B ≠ 0 := div_ne_zero (p.regular nx) p.nk
    have e := drift (a := a) mB nB (sense (a := a) hx hy)
    have m : D B/B = -w := by rw [show D B = -w*B from p.at_zero nx,mul_div_cancel_right₀ _ nB]
    refine ⟨2*v.ord B,e.neg.replace (by rw [m,neg_div,neg_neg]) (by push_cast; ring),?_⟩
    intro hg n
    have g₀ : G ≠ 0 := by intro e; rw [e] at n; norm_num at n
    have g₁ : v.ord g = -1 := by
      have q := ((v.exact_ord p.ng).div a.data.pole).eq (unit_of_ne (a := a) hg g₀)
      linarith
    have f := drift (a := a) p.mg p.ng (sense (a := a) hx hy)
    have d : Image σ B 0 := by
      refine (((Image.num σ 4).mul (f.mul hg)).add (Image.num σ 2)).replace ?_ ?_
      · unfold B; field_simp [p.ng,p.nk]
      · rw [g₁]
        push_cast
        linear_combination 2*n
    exact mul_pos (by norm_num) (Or.resolve_left (vanish (a := a) d) nB)
  have q := speed (a := a) scale hx hy nx
  simp only [div_one] at hx
  exact ⟨2*v.ord x,q.replace rfl (by push_cast; ring),
    fun _ _ => mul_pos (by norm_num) (Or.resolve_left (vanish (a := a) hx) nx)⟩

theorem speed_neg {R : Type*} [Field R] [CharZero R] {r : ℚ}
    (h : (r:R)*((r:R)+1)*((r:R)+2) = 0) : r ≤ 0 := by
  have q : r*(r+1)*(r+2) = 0 := by exact_mod_cast h
  by_contra! e
  exact (show 0 < r*(r+1)*(r+2) by positivity).ne' q

theorem wide (a : View p v 1) {ψ : regular a.data.germ →ₐ[ℝ] R}
    (σ : Reduction ψ (fun _ => (0:R))) (one : y=1) (scale : l=w) : False := by
  have hx := Image.value σ a.rx
  let X := σ.val (x/1)
  have hy : Image σ (y/1) 1 := by simp only [one,div_one]; exact Image.one σ
  have drive : ∃ W, Image σ (w/1) W ∧ (X ≠ 0 → W = X) := by
    by_cases zero : X = 0
    · rw [show σ.val (x/1) = 0 from zero] at hx
      obtain ⟨r,f,_⟩ := still (a := a) (G := 0) scale hx hy
      exact ⟨_,f,fun e => (e zero).elim⟩
    have unit := unit_of_ne (a := a) hx zero
    rw [div_one] at unit
    exact ⟨_,speed (a := a) scale hx hy unit.ne,fun _ => by rw [unit.ord_eq]; simp [X]⟩
  obtain ⟨W,hw,nw⟩ := drive
  have hl : Image σ ((D 1/1+l)/1) W := by simp only [p.der.one,zero_div,zero_add,scale]; exact hw
  rcases le_or_gt (-1) (v.ord g) with l|l
  · have hg := Image.value σ (x := g/k)
      ⟨div_mem p.mg inK,((v.exact_ord p.ng).bound.div a.data.pole).mono (by linarith)⟩
    have hd := Image.value σ (x := d) ⟨constants p.dd,a.const p.dd⟩
    have ha : Image σ (k*y/k/1) 1 := by
      simp only [one,mul_one,div_self p.nk,div_one]
      exact Image.one σ
    have f := read (a := a) hx hy hw hl hg (hd.replace (mul_div_cancel_left₀ d p.nk).symm rfl) ha
    have t : Test (σ.val (g/k)) (σ.val d) 1 X 1 W W (2*(1-X)) := by
      rcases l.eq_or_lt with e|e
      · rw [← e] at f
        simpa only [X,Rat.cast_neg,Rat.cast_one,neg_mul_neg,mul_one] using f
      have n := hg.vanish (((v.exact_ord p.ng).bound.div a.data.pole).small (by linarith))
      rw [n] at f ⊢
      exact f.replace _
    by_cases zero : X = 0
    · change Image σ _ X at hx
      rw [zero] at hx t
      rw [sub_zero,mul_one] at t
      obtain ⟨e,m⟩ := t.still one_ne_zero
      obtain ⟨r,pr,pos⟩ := still (a := a) (G := σ.val (g/k)) scale hx hy
      rw [hw.eq pr rfl] at m
      exact (pos hg e).not_ge (speed_neg m)
    rw [nw zero] at t
    exact t.meet one_ne_zero zero
  have hg : Image σ (g/g) 1 := by rw [div_self p.ng]; exact Image.one σ
  have hd : Image σ (k*d/g) 0 := Image.small σ
    ⟨div_mem (mul_mem inK (constants p.dd)) p.mg,
      ((a.data.pole.bound.mul (a.const p.dd)).div (v.exact_ord p.ng)).small (by linarith)⟩
  have ha : Image σ (k*y/g/1) 0 := by
    simp only [one,mul_one,div_one]
    exact Image.small σ ⟨div_mem inK p.mg,
      (a.data.pole.bound.div (v.exact_ord p.ng)).small (by linarith)⟩
  have t : Test 1 0 0 X 1 W W (-2*(v.ord g:R)*(1-X)) := read (a := a) hx hy hw hl hg hd ha
  by_cases n : X = 0
  · rw [n,sub_zero,mul_one] at t
    exact t.dominant_zero one_ne_zero
      (mul_ne_zero (by norm_num) (Rat.cast_ne_zero.mpr (by linarith)))
  rw [nw n] at t
  obtain ⟨h,m⟩ := t.dominant one_ne_zero
  rw [m] at h
  have le : -2*v.ord g*(1 - -2) = 2 := by exact_mod_cast h
  linarith

end View

end Boundary

end

end QS.RankTransverse.V
