module

public import QS.Lib.ClockCurveBranchRational
import QS.Lib.ClockCurveBranchTest
import QS.Lib.ClockCurveBranchLate

/-! The two large direct comparisons are checked by the kernel on
the same rows and in the same model as the smaller pivot tests. -/

public section
namespace QS.ClockCurve.Curve.Branch

theorem checks : Check.EndTests :=
  ⟨⟨Check.vq,Check.vc,Check.vm,Check.vn⟩,Check.P,Check.halfM,Check.halfN⟩

end QS.ClockCurve.Curve.Branch
