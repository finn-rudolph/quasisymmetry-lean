module

public import QS.Proofs.TransverseLargeTilt
public import QS.Proofs.AlgLargeTiltInputs
import QS.Proofs.TransverseLargeTiltRows

/-! The third exceptional alternative of Fast.Other in `TransverseKernelRigidity`. -/

public section

namespace QS.RankTransverse.V

open Fast

variable [CharZero LField] {z : Jet LField} {J W : LField} {v : QS.MixedArc.Place LField}

/-- The corrected V equations supply the large tilt chart. -/
theorem PureX.prepared (h : Path z) (hx : z.X ≠ 0) :
    QS.LargeTilt.Prepared (PureX.raw z) := h.largeTiltReady hx

/-- Pure X. No boundedness, orbit algebraicity or surface assumption is needed. -/
theorem Path.pure_x (h : Path z) (hj : J^2 = -1) (q : Generic z J v)
    (hw : W ∈ ({z.X,z.T,z.D z.G/(2*z.G),(z.p*z.D z.T-z.T*z.D z.p)/z.G} : Set LField))
    (nw : W ≠ 0) (pole : v.ord W < 0) (hu : v.Small (chart z W).u 0)
    (ht : v.Small (chart z W).t 0) (ha : v.Small (chart z W).a 0)
    (hb : v.Small (chart z W).b 0) (hs : v.Small (chart z W).s 0) : False :=
  PureX.conditional h hj q hw nw pole hu ht ha hb hs (PureX.prepared h)
    QS.LargeTilt.Inputs.signed QS.LargeTilt.Inputs.origin QS.LargeTilt.Inputs.endpoint

end QS.RankTransverse.V
