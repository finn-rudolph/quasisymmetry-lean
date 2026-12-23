module

public import QS.Lib.ClockCurveExclusionWeight
public import QS.Lib.ActiveClockFieldDominant
public import QS.Lib.ActiveClockFieldRewrite

/-! Leading terms of the unreduced P4 jets. The boundary expressions below set p=x before grouping
by powers of Y. They are checked against the respective rows by the kernel. -/

@[expose] public section

namespace QS.ClockCurve.Ray

open ActiveClock Cert RowLift

noncomputable section

open Form in
def qEdge : Form :=
  let ki := v 1
  let n := v 2
  let x := v 4
  let y := v 12
  let a := v 19
  plus (times (plus (sq x) (sq y)) (sum [
    prod [num 8,sq (sq ki),sq n],prod [num (-4),sq x],prod [num (-12),sq ki,n,y]]))
    (prod [num 2,x,a])

open Form in
def mEdge : Form :=
  let k := v 0
  let ki := v 1
  let n := v 2
  let ni := v 3
  let x := v 4
  let y := v 12
  let a := v 19
  let k4 := sq (sq ki)
  let k6 := cube (sq ki)
  let k8 := sq k4
  let x4 := sq (sq x)
  let x6 := cube (sq x)
  sum [times (plus (sq x) (sq y)) (sum [
    prod [num (-848),k8,sq ki,sq (sq n)],
    prod [num 1036,k6,sq n,sq x],prod [num (-132),sq ki,x4],
    prod [num (-8),sq k,sq ni,x6],
    prod [num 3224,k8,cube n,y],prod [num (-1704),k4,n,sq x,y],
    prod [num (-168),ni,x4,y],
    prod [num (-3308),k6,sq n,sq y],prod [num (-4),sq ki,sq x,sq y],
    prod [num 552,k4,n,cube y]]),
    times a (sum [prod [num 36,k6,sq n,x],prod [num (-12),sq ki,cube x],
      prod [num (-108),k4,n,x,y],prod [num 36,ni,cube x,y],
      prod [num 96,sq ki,x,sq y],prod [num 6,sq ki,a]]),
    prod [num 24,x,v 21]]

def gathered (p : CPoly) (n : ℕ) (b : ℤ) (s : Bool) : Packed :=
  (Packed.raw (top s n b p)).subst 5 (.v 4)

def criterion (p : CPoly) (n : ℕ) (b : ℤ) (s : Bool) (f : Form) : Bool :=
  limit b p && Packed.check (gathered p n b s) ⟨f.code,f.ok⟩

theorem qEdge_ok : criterion jet_Q2_0 6 8 false qEdge = true := by decide +kernel

theorem mEdge_ok : criterion jet_Q3_0 10 14 false mEdge = true := by decide +kernel

theorem cEdge_ok (s : Bool) : criterion jet_C32_0 9 12 s Form.column = true := by
  cases s <;> decide +kernel

theorem steep_q : top true 6 8 jet_Q2_0 = leading 6 jet_Q2_0 := by decide +kernel
theorem steep_m : top true 10 14 jet_Q3_0 = leading 10 jet_Q3_0 := by decide +kernel

theorem edge_eval {K : Type*} [CommRing K] {p : CPoly} {n : ℕ} {b : ℤ} {s : Bool}
    {f : Form} (h : criterion p n b s f = true) {y : ℕ → K} (he : y 5 = y 4) :
    limit b p = true ∧ eval y (top s n b p) = f.val y := by
  unfold criterion at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hl,hcheck⟩ := h
  have hx : Packed.Gives y (.v 4) (y 5) := he.symm ▸ Packed.var y 4
  have hp := Packed.subst_val (Packed.raw (top s n b p)) hx
  have hf : Packed.Gives y ⟨f.code,f.ok⟩ (f.val y) := Form.eval_code y f
  exact ⟨hl,hp.checked hf hcheck⟩

end

end QS.ClockCurve.Ray
