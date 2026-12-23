module

public import QS.Proofs.AngularHOneIdeals
public import QS.Proofs.AngularHOnePivot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Interpretation of the seven projected pressure rows in the two
fibre ideals. The normal coordinates first lie in (c,Y)+mJ. Thus
each deviation from its prescribed multiple of Y annihilates J at
the precision of the second comparison. -/

@[expose] public section

namespace QS.AngularHOne

noncomputable section

namespace System

def firstCheck := (List.finRange 5).all fun i =>
    Jet.same (pivots i.val).tangent (.eps (i.castLE (by decide)))
def secondCheck (q : Jet) := Jet.same (Jet.project (pivots 5) (pivots 6) q) q

variable {A : Type} [CommRing A] [Algebra ℂ A] {u : Jet.Env A}

theorem first_relations (h : firstCheck = true) (hr : ∀ n, Jet.val u (row n) = 0)
    (hel : ∀ i : Fin 8, 5 ≤ i.val → u.e i = 0)
    (hy : u.y*u.y = 0) (ht : u.y*u.t = 0) (htt : u.t*u.t = 0) :
    ∀ i, u.e i = 0 := by
  intro i
  by_cases hi : i.val < 5
  · have hh := Jet.same_eq (List.all_eq_true.mp h ⟨i.val,hi⟩ (List.mem_finRange _))
    have he : (pivots i.val).tangent = Jet.eps i := hh
    rw [← Jet.val_eps u i,← he,Jet.tangent_val hel hy ht htt]
    exact vanishes hr _
  exact hel i (Nat.le_of_not_gt hi)

theorem second_relation {a b c : ℚ} (h : secondCheck (.binary a b c) = true)
    (hr : ∀ n, Jet.val u (row n) = 0) {d : ℂ} (ht : u.t = algebraMap ℂ A d * u.y) :
    algebraMap ℂ A ((a:ℂ)+b*d+c*d^2)*(u.y*u.y) = 0 := by
  have he := Jet.project_zero (f := .binary a b c) h (vanishes hr 5) (vanishes hr 6)
  simp [Jet.val,Jet.lin,Jet.binary,Jet.scalar,ht] at he
  rw [map_add,map_add,map_mul,map_mul,map_pow]
  linear_combination he

end System

namespace Frame

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Frame A} {r : Profile}
  {W : A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}

structure Precision (p : Frame A) (χ : A →ₐ[ℂ] ℂ) (r : Profile) (W : A) (B : Ideal A) : Prop where
  x : p.X ≤ B
  err : p.err ≤ B
  ann : ∀ i, ∀ b ∈ p.fibre, p.deviations r W i * b ∈ B
  cube : p.y*p.y*p.y ∈ B

namespace Precision

variable {B : Ideal A} (q : p.Precision χ r W B)

def proj (B : Ideal A) := Ideal.Quotient.mkₐ ℂ B

include q in
theorem mul (i : Fin 8) {t : A} (ht : t ∈ p.fibre) :
    proj B (p.deviations r W i) * proj B t = 0 := by
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (q.ann i t ht)

def env (g : p.Point χ) (hw : W ∈ p.tilt) : Jet.Env (A ⧸ B) where
  e i := proj B (p.deviations r W i)
  y := proj B p.y
  t := proj B (algebraMap ℂ A r.d * p.y)
  ee i j := q.mul i (g.dev_fibre r W hw j)
  ey i := q.mul i ((show p.J ≤ p.fibre from le_sup_right) p.yj)
  et i := q.mul i ((show p.J ≤ p.fibre from le_sup_right) (p.J.mul_mem_left _ p.yj))
  yyy := by rw [← map_mul,← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr q.cube
  yyt := by
    have e : proj B (p.y*p.y*p.y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr q.cube
    rw [map_mul,map_mul] at e
    rw [map_mul]
    linear_combination proj B (algebraMap ℂ A r.d)*e
  ytt := by
    have e : proj B (p.y*p.y*p.y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr q.cube
    rw [map_mul,map_mul] at e
    rw [map_mul]
    linear_combination (proj B (algebraMap ℂ A r.d))^2*e
  ttt := by
    have e : proj B (p.y*p.y*p.y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr q.cube
    rw [map_mul,map_mul] at e
    rw [map_mul]
    linear_combination (proj B (algebraMap ℂ A r.d))^3*e

theorem start (g : p.Point χ) (hw : W ∈ p.tilt) (i : Coord) :
    proj B (p.state r W i) = Jet.val (q.env g hw) (System.origin i) := by
  have ex : proj B (p.x-1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (q.x (Ideal.subset_span (by simp)))
  rw [map_sub,map_one,sub_eq_zero] at ex
  cases i <;> simp only [System.origin,System.base,Jet.val_add,Jet.val_sc,Jet.val_c,Jet.val_eps,
    Jet.val_Y,Jet.val_T,env,ex,state,deviations,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons]
  all_goals
    norm_num [Jet.scalar,map_ofNat] <;> try ring
  all_goals
    simp only [div_eq_mul_inv,map_add,map_sub,map_neg,map_mul,map_ofNat,map_one]
    ring

theorem equations (g : p.Point χ) (f : p.Laws D r W) :
    ∀ n, Jet.val (q.env g f.w_mem) (System.row n) = 0 :=
  f.rows (proj B) _ (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr
    (q.err (Ideal.Quotient.eq_zero_iff_mem.mp h))) (q.start g f.w_mem)

end Precision

theorem Point.fibre_y (g : p.Point χ) : p.y ∈ p.fibre :=
  (show p.J ≤ p.fibre from le_sup_right) p.yj

theorem Point.precision₁ (g : p.Point χ) (f : p.Laws D r W) :
    p.Precision χ r W (p.first χ) := by
  have h : p.y*p.y ∈ p.first χ := g.sq (Ideal.mul_mem_mul g.fibre_y g.fibre_y)
  exact ⟨le_sup_left,(mul_le_mul_left (p.small_le.trans (show p.J ≤ p.fibre from le_sup_right))
    p.tilt).trans ((mul_le_mul_right p.tilt_le _).trans g.sq),
    fun i _ hb => g.sq (Ideal.mul_mem_mul (g.dev_fibre _ _ f.w_mem i) hb),
    (p.first χ).mul_mem_right _ h⟩

theorem Point.linear (g : p.Point χ) (f : p.Laws D r W) (h : System.firstCheck = true)
    (i : Fin 8) : p.deviations r W i ∈ p.first χ := by
  let q := g.precision₁ f
  let π := Precision.proj (p.first χ)
  have he : π (p.y*p.y) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (g.sq (Ideal.mul_mem_mul g.fibre_y g.fibre_y))
  rw [map_mul] at he
  have hh : π p.y * π (algebraMap ℂ A r.d*p.y) = 0 := by
    rw [map_mul,mul_left_comm,he,mul_zero]
  have ht : π (algebraMap ℂ A r.d*p.y)*π (algebraMap ℂ A r.d*p.y) = 0 := by
    rw [map_mul,mul_mul_mul_comm,he,mul_zero]
  have hel (j : Fin 8) (hj : 5 ≤ j.val) : (q.env g f.w_mem).e j = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (g.high r W j hj)
  exact Ideal.Quotient.eq_zero_iff_mem.mp (System.first_relations h (q.equations g f) hel he hh ht i)

theorem Point.precision₂ (g : p.Point χ) (f : p.Laws D r W) (h : System.firstCheck = true) :
    p.Precision χ r W (p.second χ) :=
  ⟨le_sup_left,(mul_le_mul_left g.small_first p.tilt).trans
      ((mul_le_mul_right p.tilt_le _).trans (first_mul p χ)),
    fun i _ hb => first_mul p χ (Ideal.mul_mem_mul (g.linear f h i) hb),
    first_mul p χ (Ideal.mul_mem_mul (g.sq (Ideal.mul_mem_mul g.fibre_y g.fibre_y)) g.fibre_y)⟩

theorem Point.quad (g : p.Point χ) (f : p.Laws D r W) (h : System.firstCheck = true)
    {a b c : ℚ} (ht : System.secondCheck (.binary a b c) = true) :
    algebraMap ℂ A ((a:ℂ)+b*r.d+c*r.d^2)*(p.y*p.y) ∈ p.second χ := by
  let q := g.precision₂ f h
  have he := System.second_relation ht (q.equations g f) (d := r.d) (by
    change Precision.proj _ (algebraMap ℂ A r.d * p.y) = _
    rw [map_mul,AlgHom.commutes]
    rfl)
  let π := Precision.proj (p.second χ)
  apply (show π _ = 0 → _ from Ideal.Quotient.eq_zero_iff_mem.mp)
  rw [map_mul,map_mul,AlgHom.commutes]
  exact he

end Frame
end
end QS.AngularHOne
