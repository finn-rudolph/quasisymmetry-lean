module

public import QS.Proofs.AlgLargeTiltPoint
public import QS.Proofs.AlgLargeTiltSpin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Initial mode decomposition at the moving y-axis. The angular
eigenvectors have exponents four and seven. -/

@[expose] public section

namespace QS.LargeTilt

open Polynomial

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {p : Frame A} {E : Derivation ℂ A A} {h : ℂ} {w x : A} {χ : A →ₐ[ℂ] ℂ}
  {f : Flat p E h w}

def Frame.j4 (p : Frame A) := 5*(p.b+p.v)+2*p.s
def Frame.j7 (p : Frame A) := p.b+p.v+p.s

theorem Frame.n4 (p : Frame A) (w : A) : p.j4 ∈ p.normal w :=
  add_mem (Ideal.mul_mem_left _ _ (add_mem (p.nb w) (p.nv w))) (Ideal.mul_mem_left _ _ (p.ns w))

theorem Frame.n7 (p : Frame A) (w : A) : p.j7 ∈ p.normal w :=
  add_mem (add_mem (p.nb w) (p.nv w)) (p.ns w)

theorem Frame.bj (p : Frame A) : 3*p.b = p.j4-2*p.j7-3*p.v := by
  rw [j4,j7]; ring

theorem Frame.sj (p : Frame A) : 3*p.s = 5*p.j7-p.j4 := by rw [j4,j7]; ring

theorem Flat.j4 (f : Flat p E h w) :
    E p.j4-4*p.j4 = 5*(E p.b-2*(p.b-p.s))+5*(E p.v-2*p.v)+2*(E p.s-(5*p.b+9*p.s+5*p.v)) := by
  rw [Frame.j4,map_add,E.leibniz,E.leibniz,show E 2 = 0 from E.map_natCast 2,
    show E 5 = 0 from E.map_natCast 5,map_add]
  simp only [smul_eq_mul]; ring

theorem Flat.j7 (f : Flat p E h w) :
    E p.j7-7*p.j7 = (E p.b-2*(p.b-p.s))+(E p.v-2*p.v)+(E p.s-(5*p.b+9*p.s+5*p.v)) := by
  rw [Frame.j7,map_add,map_add]; ring

theorem Flat.four (f : Flat p E h w) : E p.j4-4*p.j4 ∈ p.rest w 0 := by
  rw [f.j4]
  have sub : p.normal w^2 ≤ p.rest w 0 := by rw [p.rest_zero]; exact le_sup_right
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ (sub f.linear_b))
    (Ideal.mul_mem_left _ _ (sub f.linear_v))) (Ideal.mul_mem_left _ _ f.spin_first)

theorem Flat.seven (f : Flat p E h w) : E p.j7-7*p.j7 ∈ p.rest w 0 := by
  rw [f.j7]
  have sub : p.normal w^2 ≤ p.rest w 0 := by rw [p.rest_zero]; exact le_sup_right
  exact add_mem (add_mem (sub f.linear_b) (sub f.linear_v)) f.spin_first

theorem Probe.Waves.div {I : Ideal A} {g : Probe I χ E} {i : ℕ} {u : ℂ[X]}
    (n : ℕ) [n.AtLeastTwo] (e : g.Waves i ((ofNat(n):A)*x) u) :
    g.Waves i x (C (ofNat(n):ℂ)⁻¹*u) := by
  have v := e.scalar (ofNat(n):ℂ)⁻¹
  have inv : algebraMap ℂ A (ofNat(n):ℂ)⁻¹*(ofNat(n):A) = 1 := by
    rw [← map_ofNat (algebraMap ℂ A) n,← map_mul,inv_mul_cancel₀ (by simp),map_one]
  rwa [← mul_assoc,inv,one_mul] at v

theorem Probe.Waves.num {I : Ideal A} {g : Probe I χ E} {i : ℕ} {u : ℂ[X]}
    (e : g.Waves i x u) (n : ℕ) [n.AtLeastTwo] :
    g.Waves i ((ofNat(n):A)*x) ((ofNat(n):ℂ[X])*u) := by
  simpa only [map_ofNat] using e.scalar (ofNat(n):ℂ)

def modes (u v j r : ℂ) : Slot → ℂ[X]
  | .u => C u*X^2
  | .v => C v*X^2
  | .U => C u*X^6
  | .V => C v*X^6
  | .a => -C u*X^2-C (3*u/10)*X^6
  | .b => -C v*X^2+C j*X^4+C r*X^7
  | .s => -C j*X^4-C (5*r/2)*X^7

namespace Point

variable (q : Point f χ)

def u := q.q 1 p.u
def v := q.q 1 p.v
def j := q.q 1 p.j4/3
def r := -2*q.q 1 p.j7/3
def wave := modes q.u q.v q.j q.r

theorem wu : q.toProbe.Waves 1 p.u (C q.u*X^2) := by
  apply q.one (p.nu w)
  rw [p.rest_zero]
  exact Ideal.mem_sup_right (by simpa [Algebra.smul_def,map_ofNat] using f.linear_u)

theorem wv : q.toProbe.Waves 1 p.v (C q.v*X^2) := by
  apply q.one (p.nv w)
  rw [p.rest_zero]
  exact Ideal.mem_sup_right (by simpa [Algebra.smul_def,map_ofNat] using f.linear_v)

theorem wU : q.toProbe.Waves 1 (p.y*p.u) (C q.u*X^6) := by
  have e := q.one (k := 6) (p.nU w) (by
    rw [p.rest_zero]; exact Ideal.mem_sup_right (by simpa [Algebra.smul_def,map_ofNat] using f.linear_U))
  rwa [q.scalar (i := 1) (by rw [pow_one]; exact p.nu w),q.y,one_mul] at e

theorem wV : q.toProbe.Waves 1 (p.y*p.v) (C q.v*X^6) := by
  have e := q.one (k := 6) (p.nV w) (by
    rw [p.rest_zero]; exact Ideal.mem_sup_right (by simpa [Algebra.smul_def,map_ofNat] using f.linear_V))
  rwa [q.scalar (i := 1) (by rw [pow_one]; exact p.nv w),q.y,one_mul] at e

theorem wj : q.toProbe.Waves 1 p.j4 (C (q.q 1 p.j4)*X^4) := by
  apply q.one (p.n4 w)
  simpa [Algebra.smul_def,map_ofNat] using f.four

theorem wr : q.toProbe.Waves 1 p.j7 (C (q.q 1 p.j7)*X^7) := by
  apply q.one (p.n7 w)
  simpa [Algebra.smul_def,map_ofNat] using f.seven

theorem wa : q.toProbe.Waves 1 p.a (q.wave .a) := by
  have hw : q.toProbe.Waves 1 f.radial 0 := .high f.radial2
  have ht := q.quiet (n := 0) (x := f.t) (by rw [p.rest_zero]; exact Ideal.mem_sup_left f.ts)
  have hk := q.quiet (n := 0) (x := f.k₀) (by rw [p.rest_zero]; exact Ideal.mem_sup_left f.ks)
  have e := ((((hw.add (ht.num 10)).add (hk.num 3)).sub (q.wU.num 3)).sub (q.wu.num 10))
  rw [show f.radial+10*f.t+3*f.k₀-3*(p.y*p.u)-10*p.u = 10*p.a by rw [Flat.radial]; ring] at e
  convert Probe.Waves.div 10 e using 1
  simp only [wave,modes,div_eq_mul_inv,map_mul,map_ofNat]
  have h10 : C (10:ℂ)⁻¹ * (10:ℂ[X]) = 1 := by rw [← map_ofNat C 10,← map_mul]; norm_num
  linear_combination C q.u*X^2*h10

theorem wb : q.toProbe.Waves 1 p.b (q.wave .b) := by
  have e := (q.wj.sub (q.wr.num 2)).sub (q.wv.num 3)
  rw [← p.bj] at e
  convert Probe.Waves.div 3 e using 1
  simp only [wave,modes,j,r,div_eq_mul_inv,map_mul,map_neg,map_ofNat]
  have h3 : C (3:ℂ)⁻¹ * (3:ℂ[X]) = 1 := by rw [← map_ofNat C 3,← map_mul]; norm_num
  linear_combination C q.v*X^2*h3

theorem ws : q.toProbe.Waves 1 p.s (q.wave .s) := by
  have e := (q.wr.num 5).sub q.wj
  rw [← p.sj] at e
  convert Probe.Waves.div 3 e using 1
  rw [wave,modes,r,show 5*(-2*q.q 1 p.j7/3)/2 = -5*q.q 1 p.j7/3 by ring]
  simp only [j,div_eq_mul_inv,map_mul,map_neg,map_ofNat]; ring

theorem waves (i : Slot) : q.toProbe.Waves 1 (p.val i) (q.wave i) := by
  cases i
  · exact q.wu
  · exact q.wv
  · exact q.wU
  · exact q.wV
  · exact q.wa
  · exact q.wb
  exact q.ws

end Point
end
end QS.LargeTilt
