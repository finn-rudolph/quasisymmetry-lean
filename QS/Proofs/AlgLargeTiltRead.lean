module

public import QS.Proofs.AlgLargeTiltFilter
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two pivots w,A and the scalar obstruction seen at any
selected frequency. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {x y w : A}
  {p : Frame A} {E : Derivation ℂ A A} {h : ℂ}

theorem Observe.num {a m : ℂ} {q : A →ₗ[ℂ] ℂ}
    (e : Observe E q m x a) (n : ℕ) [n.AtLeastTwo] :
    Observe E q m ((ofNat(n):A)*x) ((ofNat(n):ℂ)*a) := by
  simpa only [map_ofNat] using e.scalar (ofNat(n):ℂ)

theorem read_rel (E : Derivation ℂ A A) (q : A →ₗ[ℂ] ℂ) (m : ℂ) :
    Rel (Observe E q m) :=
  ⟨Observe.add,Observe.sub,by intro c x y h; exact h.scale c⟩

namespace Flat

variable (f : Flat p E h w)

theorem r2 : -36*f.radial-12*w ∈ p.normal w^2 := by
  have q : f.rev ∈ p.normal w^2 := p.off_le w f.row.1
  rw [f.rev_eq] at q
  have e := sub_mem (sub_mem (sub_mem q
    (Ideal.pow_le_pow_right (by decide : 2 ≤ 4) (p.f2 w)))
    (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) (p.c3 w))) (p.q2 w h)
  simpa only [add_sub_cancel_right] using e

theorem a2 : E f.radial-f.radial ∈ p.normal w^2 := by
  have q : drift (product2 p.val p.val) ∈ p.normal w^2 := by
    have e (i j) : product2 p.val p.val i j ∈ p.normal w^2 := mul2 (p.nval w i) (p.nval w j)
    unfold drift
    repeat' first | exact e _ _ | apply add_mem | apply sub_mem | apply scale_mem
  simpa only [sub_add_cancel] using add_mem (p.off_le w f.residual.1) q

include f

theorem w_rate : E w-10*w = 2*(2*p.a+(f.ρ-1)-4*p.u)*w := by rw [f.dw]; ring

theorem w_coeff : 2*(2*p.a+(f.ρ-1)-4*p.u) ∈ p.normal w := by
  exact Ideal.mul_mem_left _ _ (sub_mem (add_mem (Ideal.mul_mem_left _ _ (p.na w))
    (offN f.rate)) (Ideal.mul_mem_left _ _ (p.nu w)))

theorem w2 : w ∈ p.normal w^2 := by
  have e := f.stable.pow 2 _ f.r2
  rw [map_sub,E.leibniz,E.leibniz,map_neg,show E 36 = 0 from E.map_natCast 36,
    show E 12 = 0 from E.map_natCast 12,neg_zero,smul_zero,smul_zero,add_zero,add_zero,
    smul_eq_mul,smul_eq_mul] at e
  have b : E w-10*w ∈ p.normal w^2 := by rw [f.w_rate]; exact mul2 f.w_coeff (p.nw w)
  have he := sub_mem (sub_mem (sub_mem f.r2 e) (Ideal.mul_mem_left _ 36 f.a2))
    (Ideal.mul_mem_left _ 12 b)
  apply divided (n := 108)
  convert he using 1
  ring

theorem w3 : E w-10*w ∈ p.normal w^3 := by
  rw [f.w_rate,pow_succ']
  exact Ideal.mul_mem_mul f.w_coeff f.w2

omit f in
theorem radial2 (f : Flat p E h w) : f.radial ∈ p.normal w^2 := by
  have e := add_mem f.r2 (Ideal.mul_mem_left _ 12 f.w2)
  rw [sub_add_cancel,neg_mul,neg_mem_iff] at e
  exact divided e

theorem projected {q : A →ₗ[ℂ] ℂ} {m a b c : ℂ}
    (err : ∀ z, p.error w z → Observe E q m z 0)
    (wo : Observe E q m w 0)
    (r : Observe E q m (quad h (product2 p.val p.val)) a)
    (s : Observe E q m (cube (product3 p.val)) b)
    (u : Observe E q m (fourth (product4 p.val)) 0)
    (v : Observe E q m (drift (product2 p.val p.val)) c) :
    (m-1)*(a+b)-36*c = 0 := by
  have z : Observe E q m f.rev 0 := err _ f.row
  have A := (err _ f.residual).add v
  rw [sub_add_cancel,zero_add] at A
  have B := ((((wo.num 12).neg.add r).add s).add u).sub z
  have B' : Observe E q m (36*f.radial) (a+b) := by
    convert B using 1
    · rw [f.rev_eq]; ring
    ring
  have e := (B'.act.sub B').equal (A.num 36) (by
    rw [E.leibniz,show E 36 = 0 from E.map_natCast 36,smul_zero,add_zero,smul_eq_mul,mul_sub])
  linear_combination e

end Flat
end
end QS.LargeTilt
