module

public import QS.Proofs.AlgLargeTiltQuadratic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! After the weight-seven coefficient vanishes, six is the top
first-order rate. Retain the corresponding coefficients of products. -/

@[expose] public section

namespace QS.LargeTilt

open Polynomial

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {I : Ideal A} {E : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {x y : A} {a b : ℂ} {n i : ℕ} {g : Probe I χ E}

namespace Probe

theorem Band.scalar (e : g.Band i n x a) (c : ℂ) :
    g.Band i n (algebraMap ℂ A c*x) (c*a) := by rw [← Algebra.smul_def]; exact e.scale c

theorem Band.num (e : g.Band i n x a) (k : ℕ) [k.AtLeastTwo] :
    g.Band i n ((ofNat(k):A)*x) ((ofNat(k):ℂ)*a) := by
  simpa only [map_ofNat] using e.scalar (ofNat(k):ℂ)

theorem Band.div (k : ℕ) [k.AtLeastTwo] (e : g.Band i n ((ofNat(k):A)*x) a) :
    g.Band i n x (a/(ofNat(k):ℂ)) := by
  have v := e.scalar (ofNat(k):ℂ)⁻¹
  have inv : algebraMap ℂ A (ofNat(k):ℂ)⁻¹*(ofNat(k):A) = 1 := by
    rw [← map_ofNat (algebraMap ℂ A) k,← map_mul,inv_mul_cancel₀ (by simp),map_one]
  rw [← mul_assoc,inv,one_mul] at v
  rwa [div_eq_mul_inv,mul_comm a]

theorem Band.mem (e : g.Band i n x a) : x ∈ I^i := by
  obtain ⟨_,u,_⟩ := e
  exact u.mem

theorem Lift.num (e : g.Lift x a b) (k : ℕ) [k.AtLeastTwo] :
    g.Lift ((ofNat(k):A)*x) ((ofNat(k):ℂ)*a) ((ofNat(k):ℂ)*b) := by
  simpa only [map_ofNat] using e.scalar (ofNat(k):ℂ)

theorem Lift.div (k : ℕ) [k.AtLeastTwo] (e : g.Lift ((ofNat(k):A)*x) a b) :
    g.Lift x (a/(ofNat(k):ℂ)) (b/(ofNat(k):ℂ)) := by
  have v := e.scalar (ofNat(k):ℂ)⁻¹
  have inv : algebraMap ℂ A (ofNat(k):ℂ)⁻¹*(ofNat(k):A) = 1 := by
    rw [← map_ofNat (algebraMap ℂ A) k,← map_mul,inv_mul_cancel₀ (by simp),map_one]
  rw [← mul_assoc,inv,one_mul] at v
  rwa [div_eq_mul_inv,div_eq_mul_inv,mul_comm a,mul_comm b]

theorem band_rel (g : Probe I χ E) (i n : ℕ) : Rel (g.Band i n) :=
  ⟨Band.add,Band.sub,by intro c x y h; exact h.scale c⟩

end Probe

theorem Lead.monomial (a : ℂ) (i : ℕ) : Lead (C a*X^i) i a := by
  constructor
  · exact natDegree_mul_le.trans (by simp)
  rw [coeff_C_mul_X_pow,if_pos rfl]

theorem Lead.low {i n : ℕ} (a : ℂ) (h : i < n) : Lead (C a*X^i) n 0 :=
  lower ((monomial a i).1.trans_lt h)

def upper (u v : ℂ) : Slot → ℂ
  | .U => u
  | .V => v
  | .a => -3*u/10
  | _ => 0

def upper2 (u v : ℂ) : Slot → ℂ
  | .U => -u^2/10
  | .V => -u*v/10
  | .a => 9*u^2/275
  | .b => -3*u*v/400
  | .s => 3*u*v/80
  | _ => 0

namespace Point

variable {p : Frame A} {h : ℂ} {w : A} {f : Flat p E h w} (q : Point f χ)

def hi := upper q.u q.v
def hi2 := upper2 q.u q.v

theorem top (i : Slot) : q.toProbe.Band 1 6 (p.val i) (q.hi i) := by
  refine ⟨_,q.waves i,?_⟩
  have u := Lead.low q.u (by decide : 2 < 6)
  have v := Lead.low q.v (by decide : 2 < 6)
  have j := Lead.low q.j (by decide : 4 < 6)
  have z : Lead 0 6 0 := by simp [Lead]
  cases i <;> simp only [wave,modes,q.seven,hi,upper,mul_zero,zero_div,map_zero,zero_mul,
    add_zero,sub_zero]
  · exact u
  · exact v
  · exact Lead.monomial _ _
  · exact Lead.monomial _ _
  · have a := (z.sub u).sub (Lead.monomial (3*q.u/10) 6)
    simpa only [zero_sub,sub_zero,neg_mul,neg_div] using a
  · simpa only [zero_sub,sub_zero,neg_zero,add_zero,neg_mul] using (z.sub v).add j
  simpa only [zero_sub,sub_zero,neg_zero,neg_mul] using z.sub j

theorem pr (i j : Slot) :
    q.toProbe.Band 2 12 (p.val i*p.val j) (q.hi i*q.hi j) :=
  (q.top i).mul (q.top j)

theorem spin : q.toProbe.Band 2 12 (spinQ (product2 p.val p.val)) (12*q.u*q.v/5) := by
  have t := (q.toProbe.band_rel 2 12).spin_map (z := product2 p.val p.val)
    (w := product2 q.hi q.hi) q.pr
  convert t using 1
  simp only [spinQ,product2,hi,upper,smul_eq_mul]; ring

theorem drift_top : q.toProbe.Band 2 12 (drift (product2 p.val p.val)) (3*q.u^2/10) := by
  have t := (q.toProbe.band_rel 2 12).drift_map (z := product2 p.val p.val)
    (w := product2 q.hi q.hi) q.pr
  convert t using 1
  simp only [drift,product2,hi,upper,smul_eq_mul]; ring

theorem quiet2 (hx : x ∈ p.rest w 1) : q.toProbe.Band 2 12 x 0 :=
  .silent (q.quiet hx)

theorem off2 (hx : x ∈ p.off w) : q.toProbe.Band 2 12 x 0 :=
  q.quiet2 (p.off_rest w hx)

theorem rho (hx : x ∈ p.normal w) : q.toProbe.Band 2 12 ((f.ρ-1)*x) 0 :=
  .silent (.high (by rw [pow_succ]; exact Ideal.mul_mem_mul (p.off_le w f.rate) hx))

end Point
end
end QS.LargeTilt
