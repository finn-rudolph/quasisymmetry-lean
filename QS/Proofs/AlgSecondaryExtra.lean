module

public import QS.Proofs.TransverseCenterSolver

/-! The additional right-site pressure test for `ParticularAlgebraicity`.

Keep the six-slot trial of `TransverseKernelRigidity`. At the right site M has rate ten and N has
rate eight. The existing last test subtracts four times the differentiated
M equation from N at index twelve. Here we add X times the resonant M
coefficient to the differentiated M equation. The profile h again cancels.
When the angular slot is nonzero the pole identity forces M itself to vanish.
The other two checks read the rate of N from the same trial. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Right.Compute

open QS.PressurePlace QS.PressurePlace.SeriesJet
open QS.ParticularAlg.Fast.Branch.Signed.StarSeries

noncomputable section

open Formula

/-- 7200 times the extra pressure test after dividing by X^6. -/
def extraForm : Formula :=
  let v := x 2
  let d := x 3
  let a := line 46475250294 (line (-137726476481) (line 169447466486
    (line (-110783451650) (line 40597403628 (line (-7908498448) (c 639983136))))))
  let b := line (-172673280) (line 228153984 (line (-91627968) (c 11980800)))
  let e := line 4590453836 (line (-8511879028)
    (line 5887701952 (line (-1807548928) (c 207886640))))
  let w := line 26269440 (c (-8254848))
  let g := line 18931760 (line (-21605344) (c 5425664))
  Formula.add a (Formula.add (Formula.mul b v) (Formula.mul d
    (Formula.add (Formula.add e (Formula.mul w v)) (Formula.mul d
      (Formula.add g (Formula.add (sc (-2764800) v) (sc 294912 d)))))))

def speed2 : Formula := line 74 (c (-31))
def speed4 : Formula := Formula.add (line 2766 (line (-2168) (c 387))) (sc (-128) (x 3))

def extraPressure := (weighted 2 (modelM 12)).add
  (((state 0 2).add (rate 2).neg).mul (modelM 10))

def nSpeed := SeriesJet.subst state nRate

def extra : Bool :=
  (weighted 7200 extraPressure).equal (test extraForm 12) &&
  (weighted 2 (nSpeed 2)).equal (test speed2 2) &&
  (weighted 24 (nSpeed 4)).equal (test speed4 4)

end
end QS.RankTransverse.V.Fast.Angle.Right.Compute
