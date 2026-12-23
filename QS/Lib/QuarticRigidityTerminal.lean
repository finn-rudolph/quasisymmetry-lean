module

public import QS.Lib.PressureInputEqv
import Mathlib.Tactic.Ring

/-! The last pivot and column need two different entries of the terminal.
Use unreduced products in the final dot product, so that reading a single
entry only forms the products contributing to it. The W components can
be verified in separate checks. -/

@[expose] public section

namespace QS.Quartic.Tables

open QS.Cert PressureInput

noncomputable section

def dotP (n : ℕ) (a b : TTab) : OTab :=
  addO (addO (mulO n a.N b.N) (mulO n a.L b.L)) (mulO n a.T b.T)

def puP (n : ℕ) (I : Ins) (w t : TTab) : OTab :=
  subO (dotP n w (XuO t)) (mulO n I.density (subO (shiftUO I.radial) (shiftVO I.angular)))

def pvP (n : ℕ) (I : Ins) (w t : TTab) : OTab :=
  subO (dotP n w (XvO t)) (mulO n I.density (addO (shiftVO I.radial) (shiftUO I.angular)))

def termP (n : ℕ) (I : Ins) (w t : TTab) (m : ℕ) : OTab :=
  termOf n (puP n I w t) (pvP n I w t) m

def addFree (t : TTab) (m : ℕ) (f : OTab) : TTab :=
  ⟨t.N, addO t.L (mulO B f (powO B uO m)), t.T⟩

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {d : PressureData}
  {n : ℕ} {I : Ins} {X : Pressure.Triple} {w t : TTab}

theorem rep_dotP {a b : Pressure.Triple} {ta tb : TTab} (ha : RepT x J n a ta) (hb : RepT x J n b tb) :
    Rep x J n (Pressure.dot a b) (dotP n ta tb) :=
  rep_add (rep_add (rep_mul ha.1 hb.1) (rep_mul ha.2.1 hb.2.1)) (rep_mul ha.2.2 hb.2.2)

theorem rep_puP (hi : InsOk x J d n I) (hw : RepT x J n (Pressure.W d X) w)
    (hx : RepT x J (n + 1) X t) : Rep x J n (Pressure.Pu d X) (puP n I w t) :=
  rep_sub (rep_dotP hw (rep_Xu hx))
    (rep_mul hi.density (rep_sub ((rep_shiftU hi.radial).mono (by have := hi.pos; omega))
      ((rep_shiftV hi.angular).mono (by have := hi.pos; omega))))

theorem rep_pvP (hi : InsOk x J d n I) (hw : RepT x J n (Pressure.W d X) w)
    (hx : RepT x J (n + 1) X t) : Rep x J n (Pressure.Pv d X) (pvP n I w t) :=
  rep_sub (rep_dotP hw (rep_Xv hx))
    (rep_mul hi.density (rep_add ((rep_shiftV hi.radial).mono (by have := hi.pos; omega))
      ((rep_shiftU hi.angular).mono (by have := hi.pos; omega))))

theorem rep_termP (hi : InsOk x J d n I) (hw : RepT x J n (Pressure.W d X) w)
    (hx : RepT x J (n + 1) X t) {m : ℕ} (hm : m ≤ n) :
    Rep x J n (Pressure.terminal d X m) (termP n I w t m) := by
  have := hi.pos
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact rep_termOf (rep_puP hi hw hx) (rep_pvP hi hw hx) (by omega)

theorem rep_addFree (hi : InsOk x J d n I) {m : ℕ} {f : OTab}
    (hx : RepT x J B (Pressure.beforeFree d m X) t)
    (hw : RepT x J n (Pressure.W d (Pressure.beforeFree d m X)) w)
    (hm : m ≤ n) (h2 : 2 ≤ m) (hb : n + 1 ≤ B)
    (hf : eqvO (freeO I m (termP n I w t m)) f = true) :
    RepT x J B (Pressure.advance d m X) (addFree t m f) :=
  ⟨hx.1, rep_add hx.2.1 (rep_mul (rep_eqv hi.env.guards
    (rep_free hi (rep_termP hi hw (hx.mono hb) hm) (by omega) h2) hf) (rep_pow rep_u m)), hx.2.2⟩

end

end QS.Quartic.Tables
