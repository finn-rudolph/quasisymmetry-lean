module

public import QS.Lib.ClockProfileMatrix
public import QS.Lib.ClockProfileReplace
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! Test four outer degrees. Substituting (D,W) = (DX,X) measures
total degree. Keeping the original matrix measures W-degree.
At each exceptional D the W-degree must be strictly smaller. -/

@[expose] public section

namespace QS.ClockProfile
open Polynomial (C X)

namespace Kind

variable (s : Kind)

noncomputable def totalMap : s.Biv →+* s.Biv :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (C.comp C) (C X * X)) X

noncomputable def rootMap (a : s.O) : s.Biv →+* s.Biv :=
  Polynomial.mapRingHom (C.comp (Polynomial.evalRingHom a))

variable {s : Kind}

theorem total_monomial (a : s.O) (i j : ℕ) :
    s.totalMap (C (C a * X^i) * X^j) = C (C a * X^i) * X^(i+j) := by
  simp [totalMap,Polynomial.eval₂_pow,mul_pow,pow_add,mul_assoc]

theorem root_monomial (a b : s.O) (i j : ℕ) :
    s.rootMap b (C (C a * X^i) * X^j) = C (C (a*b^i)) * X^j := by
  simp [rootMap]

theorem total_coeff (p : s.Biv) (i j : ℕ) :
    ((s.totalMap p).coeff (i+j)).coeff i = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,Polynomial.coeff_add,hp,hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add,add_mul,Polynomial.coeff_add,ha,hb]
    | monomial k b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,total_monomial,
        Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X_pow]
      by_cases h : i = k
      · subst i
        simp
      · split <;> split <;> simp [h]

theorem total_bound {p : s.Biv} {t : ℕ} (ht : (s.totalMap p).natDegree ≤ t) (j : ℕ) :
    (p.coeff j).natDegree ≤ t - j := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have he : (s.totalMap p).natDegree < i + j := by omega
  rw [← total_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt he,Polynomial.coeff_zero]

theorem vanish {a : s.O} {p : s.Biv} {w : ℕ} (hw : (s.rootMap a p).natDegree < w) :
    (p.coeff w).eval a = 0 := by
  have he := Polynomial.coeff_eq_zero_of_natDegree_lt hw
  simpa [rootMap,Polynomial.coeff_map] using he

theorem top_factor [IsDomain s.O] {p : s.Biv} {w : ℕ}
    (ha : (s.rootMap s.aRoot p).natDegree < w) (hb : (s.rootMap s.bRoot p).natDegree < w) :
    s.factor ∣ p.coeff w := by
  obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr (vanish ha)
  have he := vanish hb
  rw [hq,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at he
  have hv := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr s.distinct.symm)
  obtain ⟨r,hr⟩ := Polynomial.dvd_iff_isRoot.mpr hv
  exact ⟨r,by rw [hq,hr,factor,mul_assoc]⟩

end Kind

inductive Mode (s : Kind) where
  | total
  | height
  | root (a : s.O)

namespace Mode
variable {s : Kind}

noncomputable def hom : Mode s → s.Biv →+* s.Biv
  | total => s.totalMap
  | height => RingHom.id _
  | root a => s.rootMap a

def shift (u : Mode s) (p : Cell s) : Cell s :=
  match u with
  | total => p.map (fun t => (t.1,t.1+t.2.1,t.2.2))
  | height => p
  | root a => p.map (fun t => (0,t.2.1,t.2.2*a^t.1))

theorem poly_shift (u : Mode s) (p : Cell s) :
    Cell.poly (u.shift p) = u.hom (Cell.poly p) := by
  induction p with
  | nil => cases u <;> simp [shift,Cell.poly]
  | cons t l ih =>
    rcases t with ⟨i,j,a⟩
    rw [Cell.poly,map_add,← ih]
    cases u with
    | total => exact congrArg (· + _) (Kind.total_monomial a i j).symm
    | height => rfl
    | root b =>
      simp only [hom,Kind.root_monomial,shift,List.map_cons,Cell.poly,pow_zero,mul_one]

def table (u : Mode s) (m : Minor) : Square s :=
  Matrix.of fun i j => u.shift (P.cell (s.row (m.row i)) j)

private theorem det_map {R : Type} [CommRing R] (f : R →+* R)
    (A : Matrix (Fin 20) (Fin 20) R) : f A.det = (A.map f).det :=
  RingHom.map_det f A

theorem bound [IsDomain s.O] {u : Mode s} {m : Minor} {n : ℕ} {p : Plan s}
    (hv : p.valid n (u.table m) = true) : (u.hom (s.minor m)).natDegree ≤ n := by
  have hd : u.hom (s.minor m) = ((s.mat.submatrix m.row id).map u.hom).det :=
    det_map (R := s.Biv) u.hom (s.mat.submatrix m.row id)
  have he : (s.mat.submatrix m.row id).map u.hom = (u.table m).map Cell.poly := by
    ext i j : 1
    exact (poly_shift u _).symm
  rw [hd,he]
  exact Plan.sound hv

end Mode

structure Trials (s : Kind) where
  total : Plan s
  height : Plan s
  alpha : Plan s
  beta : Plan s

namespace Trials

variable {s : Kind}

def valid (v : Trials s) (m : Minor) : Bool :=
  v.total.valid m.total ((Mode.total : Mode s).table m) &&
  v.height.valid m.height ((Mode.height : Mode s).table m) &&
  v.alpha.valid (m.height-1) ((Mode.root s.aRoot).table m) &&
  v.beta.valid (m.height-1) ((Mode.root s.bRoot).table m)

theorem sound [IsDomain s.O] {v : Trials s} {m : Minor} (h : v.valid m = true) :
    (s.minor m).natDegree ≤ m.height ∧
    (∀ i, ((s.minor m).coeff i).natDegree ≤ m.total - i) ∧
    s.factor ∣ (s.minor m).coeff m.height := by
  unfold valid at h
  obtain ⟨h,hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,ha⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ht,hw⟩ := Bool.and_eq_true_iff.mp h
  have hp : m.height-1 < m.height := by cases m <;> decide
  have e₁ := Mode.bound (u := Mode.total) (m := m) ht
  have e₂ := Mode.bound (u := Mode.height) (m := m) hw
  have e₃ := Mode.bound (u := Mode.root s.aRoot) (m := m) ha
  have e₄ := Mode.bound (u := Mode.root s.bRoot) (m := m) hb
  exact ⟨e₂, Kind.total_bound (p := s.minor m) e₁,
    Kind.top_factor (p := s.minor m) (e₃.trans_lt hp) (e₄.trans_lt hp)⟩

end Trials
end QS.ClockProfile
