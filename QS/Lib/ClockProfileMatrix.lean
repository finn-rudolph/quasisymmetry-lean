module

public import QS.Lib.ClockProfileCells
public import QS.Lib.ClockProfileColumn
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! Twenty multiples of quadratics and two cubics. Each projected
equation is valid with arbitrary complex parameters. The resulting
matrix gives all three minors at once, including at the exceptional D. -/

@[expose] public section

namespace QS.ClockProfile
open ClockCurve.Curve.Mixed

inductive Minor where
  | f
  | h
  | k

namespace Minor

def row : Minor → Fin 20 → Fin 22
  | f, i => ⟨i.val,by omega⟩
  | h, i => ⟨if i.val < 2 then i.val else if i.val < 5 then i.val+1 else i.val+2,by split_ifs <;> omega⟩
  | k, i => ⟨if i.val < 18 then i.val else i.val+1,by split_ifs <;> omega⟩

def total : Minor → ℕ
  | f => 37
  | h => 38
  | k => 36

def height : Minor → ℕ
  | f | h => 25
  | k => 24

end Minor

namespace Kind

variable (s : Kind)

def degreeTest : Prop :=
  (s.rows.take 5).all (fun p => p.all fun t =>
    decide (t.1.R = 0 ∧ t.1.E+t.1.c+t.1.F ≤ 2)) = true ∧
  (s.rows.drop 5).all (fun p => p.all fun t =>
    decide (t.1.R = 0 ∧ t.1.E+t.1.c+t.1.F ≤ 3)) = true

def select (i : Fin 22) : Fin s.rows.length :=
  ⟨if i.val < 20 then i.val / 4 else i.val - 15,by change _ < 7; split <;> omega⟩

def multiplier (i : Fin 22) : Mon :=
  if i.val < 20 then
    match i.val % 4 with
    | 0 => {}
    | 1 => { F := 1 }
    | 2 => { c := 1 }
    | _ => { E := 1 }
  else {}

def row (i : Fin 22) := P.shift (multiplier i) 1 (s.rows.get (s.select i))

def cellTest : Prop := ∀ i, P.test (s.row i)

noncomputable def mat : Matrix (Fin 22) (Fin 20) s.Biv :=
  Matrix.of fun i j => Cell.poly (P.cell (s.row i) j)

noncomputable def minor (m : Minor) : s.Biv := (s.mat.submatrix m.row id).det

variable {s : Kind} {z : ℂ} {hz : s.Root z} {x : Point}

/-- All 22 polynomials vanish after the shear. -/
theorem row_zero (ht : s.pivotTest) (h : Jet.Eight (hz.input x) x.R) (i : Fin 22) :
    P.val hz x.shift (s.row i) = 0 := by
  rw [row,P.val_shift,rows_zero ht h _ (List.get_mem _ _),mul_zero]

/-- At every D, including D = β, the transformed vector has coordinate 0
equal to one. The equations therefore imply singularity of any minor. -/
theorem minor_zero (ht : s.pivotTest) (hc : s.cellTest) (h : Jet.Eight (hz.input x) x.R)
    (m : Minor) : hz.eval x (s.minor m) = 0 := by
  let v : Fin 20 → ℂ := fun j => (basis j).val x.shift
  let b := P.val hz x.shift (P.beta s)
  let N := s.mat.map (hz.eval x)
  let M := Matrix.of fun i j => N i j * (if j = 3 then b else 1)
  have he : M.mulVec v = 0 := by
    funext i
    exact P.annihilate (hc i) (row_zero ht h i)
  have hn := moveColumn M N v 3 b (fun _ _ => rfl) he
  let w : Fin 20 → ℂ := fun j => (if j = 3 then b else 1) * v j
  have hw : w 0 = 1 := by
    change (if (0 : Fin 20) = 3 then b else 1) * Mon.val x.shift {} = 1
    simp
  rw [minor,(hz.eval x).map_det (s.mat.submatrix m.row id)]
  by_contra hd
  have hz' : ((s.mat.submatrix m.row id).map (hz.eval x)).mulVec w = 0 := by
    funext i
    exact congrFun hn (m.row i)
  have he' := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd hz') 0
  exact one_ne_zero (hw.symm.trans he')

end Kind
end QS.ClockProfile
